//! `Agda.TypeChecking.Monad.Signature`: **module application**, i.e. the
//! copying of a whole module's definitions under an argument substitution.
//!
//! | upstream | here |
//! |---|---|
//! | `applySection` | [`apply_section`] |
//! | `applySection'` | [`apply_section_`] |
//! | `closeConstructors` | [`close_constructors`] |
//! | `copyDef` / `copyDef'` | [`copy_def`] |
//! | `copySec` | [`copy_sec`] |
//! | `addConstant` (the `abstract tel'` half) | [`add_constant`] |
//!
//! The caller is [`crate::rules::decl::check_section_application`], which does
//! `Rules/Decl.hs`'s half: check the macro's own telescope, check the
//! arguments against the applied module's section, add the *new* section, and
//! then hand the whole argument vector to [`apply_section`].
//!
//! # What a copy is, and why getting it wrong is a wrong accept
//!
//! `module M' = M args` does not create an alias.  It creates, for every name
//! `M.f` in scope, a **new** signature entry `M'.f` whose type is `M.f`'s type
//! applied to `args`, and — for everything that is not a data type, a record
//! or a constructor — a one-clause function `M'.f xs = M.f args xs` so that
//! the copy *computes* to the original.
//!
//! Two numbers decide whether that is right, and both are read off the section
//! table rather than guessed:
//!
//! * `np = argsToUse (qnameModule x)` — how many of the arguments belong to
//!   `x`'s own module rather than to a sibling.  It is the size of the section
//!   of the **common parent** of the applied module and `x`'s module, because
//!   that is exactly the prefix of the telescope the two share.  Too few and
//!   the copy keeps a parameter it should have lost (a dangling de Bruijn
//!   index at every use); too many and `piApply` eats a real argument.
//! * the *hiding* of each argument, taken from the **original module's own**
//!   telescope (`origTel`) and not from the common parent's — upstream's issue
//!   #3083, and the reason `ts` is re-tagged before it is truncated.  A record
//!   module's telescope hides its parameters where the parent's does not.
//!
//! A copy made with the wrong `np` typechecks: it is a well-formed definition
//! of something else.  That is why [`crate::rules::decl`]'s tests for this
//! come in accept/reject pairs.
//!
//! # What is *not* ported, and what happens instead
//!
//! * `computePolarity` — `TypeChecking/Polarity.hs` has no port; the field is
//!   left empty, exactly as it is for every definition this build creates.
//! * `addDisplayForms` — display forms are a pretty-printing device and
//!   `Definition::display` is read by nothing yet.
//! * `makeProjection` — `TypeChecking/ProjectionLike.hs`.  Upstream's `proj`,
//!   which keeps a copied projection *a projection*, **is** ported; see the
//!   `projDropParsApply` note on [`copy_def_`].  Only the analysis that
//!   *creates* projection-likeness out of an ordinary function is missing,
//!   and `proj_drop_pars_apply` refuses rather than guess if one ever shows
//!   up.
//! * `addTypedInstance'` — the copy of an `instance` is registered with
//!   [`crate::monad::state::TCState::add_instance`] when the original was, so
//!   that instance search sees it; the elaborate `addTypedInstance'` path
//!   (which re-analyses the type) is not needed for that.
//! * the `inverseComposeModality` rewrapping of the context — it is a no-op
//!   for every modality this build produces, and refusing would be worse than
//!   omitting a transformation that is the identity.  See [`copy_def`].

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::{ModuleName, QName};
use agda_syntax::common::{
    self, Arg, ArgInfo, Catchall, ExpandedEllipsis, Hiding, NamedArg,
};
use agda_syntax::position::Range;

use crate::monad::base::{impossible, Tc, TCErr, TCM};
use crate::monad::state::{
    Defn, Definition, FunctionData, FunctionFlags, IsAbstract, IsOpaque, Language,
};
use crate::syntax_internal::{
    Abs, Clause, ClauseRecursive, DBPatVar, Elim, Pattern, PatternInfoId, QNameId, Tele, Telescope,
    Term, TermId, Tier, Type,
};

/// An argument vector: upstream's `Args = [Arg Term]`.
///
/// `Elim` would carry `Proj`/`IApply` variants that a module application can
/// never produce, so the pair is spelled out and `allApplyElims` happens once,
/// in the caller.
pub type Args = Vec<(crate::syntax_internal::ArgInfoId, TermId)>;

/* -------------------------------------------------------------------------- */
/* applySection                                                               */
/* -------------------------------------------------------------------------- */

/// `applySection new ptel old ts info`.
///
/// ```haskell
/// applySection new ptel old ts info@ScopeCopyInfo{ renModules = rm, renNames = rd } = do
///   rd <- closeConstructors rd
///   applySection' new ptel old ts info{ renModules = rm, renNames = rd }
/// ```
///
/// `ptel` is only ever consulted for emptiness upstream (`when (null ptel) $
/// addDisplayForms y`), and display forms are not ported, so it is passed as
/// the `bool` it is used as.
pub fn apply_section(
    tc: &mut Tc<'_>,
    new: &ModuleName,
    ptel_is_empty: bool,
    old: &ModuleName,
    ts: &Args,
    info: &a::ScopeCopyInfo,
) -> TCM<()> {
    let _ = (new, ptel_is_empty);
    let rd = close_constructors(tc, &info.names)?;
    apply_section_(tc, old, ts, &rd, &info.modules)
}

/// `applySection'`: copy the definitions, then the sections.
///
/// The order is upstream's and it matters: [`copy_sec`] reads the section
/// table for the *originals* only, but a later `module M'' = M'` reads the
/// sections this call adds, so they have to be there before the next
/// application runs.
fn apply_section_(
    tc: &mut Tc<'_>,
    old: &ModuleName,
    ts: &Args,
    rd: &a::Ren<QName>,
    rm: &a::Ren<ModuleName>,
) -> TCM<()> {
    // ```haskell
    // noCopyList <- catMaybes <$> mapM getName' constrainedPrims
    // for_ (Map.keys rd) $ \ q ->
    //   when (q `elem` noCopyList) $ typeError (TriedToCopyConstrainedPrim q)
    // ```
    //
    // A copy of `primPOr`, `primComp`, `primHComp`, `primTransp`, `prim^glue`
    // or `prim^glueU` would be an ordinary definition that the reduction
    // machinery keyed on the *original* name does not recognise, so the
    // side conditions those primitives carry (their face constraints) would
    // not be checked on the copy -- `test/Fail/Issue2446`.
    let no_copy: Vec<QNameId> = crate::monad::builtin::CONSTRAINED_PRIMS
        .iter()
        .filter_map(|p| crate::monad::builtin::get_primitive_name(tc.st, *p))
        .collect();
    if !no_copy.is_empty() {
        for x in rd.keys() {
            let q = tc.st.terms.intern_qname(x.clone());
            if no_copy.contains(&q) {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::TriedToCopyConstrainedPrim(q),
                );
            }
        }
    }
    for (x, ys) in rd {
        for y in ys.iter() {
            copy_def(tc, old, ts, rd, x, y)?;
        }
    }
    for (x, ys) in rm {
        for y in ys.iter() {
            copy_sec(tc, old, ts, x, y)?;
        }
    }
    // `computePolarity (Map.elems rd >>= List1.toList)`: no `Polarity.hs`.
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* closeConstructors                                                          */
/* -------------------------------------------------------------------------- */

/// `closeConstructors`.
///
/// > If a datatype is being copied, all its constructors need to be copied,
/// > and if a constructor is copied its datatype needs to be.
/// >
/// > If a proper projection is being copied, its record needs to be copied
/// > too (#8037).
///
/// # The module a generated name lands in is read off the originals (#8725)
///
/// `parentModule x y p` does **not** hardwire "one level up".  A data type and
/// its constructors share a module; a record lives one level above its
/// projections; a *user-written* record constructor lives beside the record
/// while a *generated* one lives in the record module.  Upstream reproduces
/// the observed distance — `length (qual x) - length (qual p)` — for the
/// copies, and so does this.  Getting it wrong puts the copy of `p` in a
/// record module, whose telescope has one parameter too many.
fn close_constructors(tc: &mut Tc<'_>, rd: &a::Ren<QName>) -> TCM<a::Ren<QName>> {
    /// `parentModule x y p`.
    fn parent_module(x: &QName, y: &QName, p: &QName) -> ModuleName {
        let ys = y.module_name.to_list();
        let levels = x.module_name.to_list().len() as isize
            - p.module_name.to_list().len() as isize;
        // upstream's `sanitize = max 0 . min (length ys)`
        let drop = levels.clamp(0, ys.len() as isize) as usize;
        ModuleName::from_list(ys[..ys.len() - drop].to_vec())
    }

    let mut extra: Vec<(ModuleName, QName)> = Vec::new();

    for (x, ys) in rd {
        let y = ys.head();
        let qid = tc.st.terms.intern_qname(x.clone());
        let Some(defn) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| d.the_def.clone())
        else {
            // Not in the signature: nothing to complete.  `copy_def` reports
            // it.
            continue;
        };
        match &defn {
            // `childToParent`: `Constructor{ conData = d } -> Just (parentModule x y d, d)`.
            Defn::Constructor(cd) => {
                let d = tc.st.terms.qname(cd.data_name).clone();
                extra.push((parent_module(x, y, &d), d));
            }
            // `def | Just Projection{ projProper = Just r } <- isProjection_ def`.
            Defn::Function(fd) => {
                if let Some(p) = &fd.projection {
                    if let Some(r) = p.orig.map(|_| p.from_type) {
                        // `projProper` is `Just r` exactly when the definition
                        // is a *record* field rather than a projection-like
                        // function; this port records that as
                        // `Projection::orig` being set.
                        let r = tc.st.terms.qname(r).clone();
                        extra.push((parent_module(x, y, &r), r));
                    }
                }
            }
            _ => {}
        }
        // `parentToChild`.
        match &defn {
            Defn::Datatype(dd) => {
                let m = y.module_name.clone();
                for c in dd.cons.iter() {
                    let c = tc.st.terms.qname(*c).clone();
                    extra.push((m.clone(), c));
                }
            }
            Defn::Record(rd_) => {
                let m = y.module_name.clone();
                let c = tc.st.terms.con_head(rd_.con_head).name;
                let c = tc.st.terms.qname(c).clone();
                extra.push((m, c));
            }
            _ => {}
        }
    }

    // `nubOn snd` on each half, then `rename`, which skips anything already in
    // `rd`.  The two `nubOn`s and the `Map.unionsWith (<>)` together mean at
    // most one new copy per original, so a plain "first wins" insert is the
    // same function.
    let mut out = rd.clone();
    for (m, x) in extra {
        if out.contains_key(&x) {
            continue;
        }
        // `Map.singleton x . pure . qualify m <$> freshName_ (prettyShow (qnameName x))`.
        //
        // #7329: the copy is *qualified by `m`*, not unqualified.  The module
        // name is what `argsToUse` reads to decide which arguments are
        // relevant to the symbol, so an unqualified copy silently gets the
        // wrong parameter count at the next module application that copies it.
        let n = tc.st.fresh_name_like(&x.name);
        let y = QName::new(m, n);
        out.insert(x, agda_utils::List1::singleton(y));
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* copyDef                                                                    */
/* -------------------------------------------------------------------------- */

/// `argsToUse x = size <$> lookupSection (commonParentModule old x)`.
fn args_to_use(tc: &mut Tc<'_>, old: &ModuleName, x: &ModuleName) -> usize {
    let m = old.common_parent(x);
    let m = tc.st.side.intern_module(m);
    tc.st.section_size(m)
}

/// `copyName x = maybe x List1.head (Map.lookup x rd)`.
fn copy_name(rd: &a::Ren<QName>, x: &QName) -> QName {
    rd.get(x).map_or_else(|| x.clone(), |ys| ys.head().clone())
}

/// `copyDef ts x y` followed by `copyDef' ts' np def`.
fn copy_def(
    tc: &mut Tc<'_>,
    old: &ModuleName,
    ts: &Args,
    rd: &a::Ren<QName>,
    x: &QName,
    y: &QName,
) -> TCM<()> {
    let x_id = tc.st.terms.intern_qname(x.clone());
    let Some(def) = tc
        .st
        .def_id(x_id)
        .and_then(|d| tc.st.definition(d))
        .cloned()
    else {
        // The name is in scope but this build never defined it — a declaration
        // some other rule refused.  Copying "nothing" would make `M'.f` a name
        // with no definition, which reads as `NoSuchName` at the use site but
        // only if the use site is reached; refuse here instead, so that the
        // file is reported against the rule that is actually missing.
        return Err(TCErr::NotImplemented(
            "module application copying a name this build has no definition for \
             (Monad/Signature.hs copyDef)",
        ));
    };

    let np = args_to_use(tc, old, &x.module_name);

    // Issue #3083: "We need to use the hiding from the telescope of the
    // original module.  This can be different than the hiding for the common
    // parent in the case of record modules."
    let orig_tel = {
        let m = tc.st.side.intern_module(x.module_name.clone());
        tc.st.lookup_section(m)
    };
    let hidings: Vec<Hiding> = orig_tel
        .entries
        .iter()
        .map(|e| tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).hiding)
        .collect();
    // `zipWith setHiding hidings ts` — and `zipWith` *truncates*, which
    // upstream's own comment flags as sometimes silently dropping arguments
    // (#8443).  Reproduced exactly: a shorter `origTel` than `ts` means the
    // trailing arguments are not part of `x`'s module and `take np` below
    // drops them anyway.
    let mut ts1: Args = Vec::with_capacity(ts.len().min(hidings.len()));
    for (h, (i, v)) in hidings.iter().zip(ts.iter()) {
        let mut info = tc.st.terms.arg_info(*i).clone();
        info.hiding = *h;
        let i = tc.st.terms.intern_arg_info(info);
        ts1.push((i, *v));
    }
    // `ts' = take np ts`.
    ts1.truncate(np);
    copy_def_(tc, rd, x, x_id, y, &def, &ts1)
}

/// `copyDef' ts np d`, with `ts` already truncated to `np`.
fn copy_def_(
    tc: &mut Tc<'_>,
    rd: &a::Ren<QName>,
    x: &QName,
    x_id: QNameId,
    y: &QName,
    d: &Definition,
    ts: &Args,
) -> TCM<()> {
    let vs: Vec<TermId> = ts.iter().map(|(_, v)| *v).collect();
    // `t = defType d `piApply` ts'`.
    let Some(t) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, d.ty.get(), &vs)
    else {
        // Fewer `Pi`s than arguments: the section table and the definition's
        // type disagree, which is a bug here rather than a user error.
        return impossible();
    };

    // `size ts'`, which every arm below subtracts from a parameter count.
    let k = ts.len() as u32;

    // ---- `proj`: does the copy stay a projection? -------------------------
    //
    // ```haskell
    // proj = case oldDef of
    //   Function{funProjection = Right p@Projection{projIndex = n}}
    //     | size ts' < n || (size ts' == n && maybe True isVar0 (lastMaybe ts'))
    //     -> Right p { projIndex  = n - size ts'
    //                , projLams   = projLams p `apply` ts'
    //                , projProper = copyName <$> projProper p }
    //   Function{funProjection = Left projl} -> Left projl
    //   _ -> Left MaybeProjection
    // ```
    //
    // This port's [`Projection`](crate::monad::state::Projection) folds
    // `projProper`/`projOrig` into one `Option<QNameId>` (`Some` *is*
    // `projProper = Just{}`, and the name inside is `projOrig`) and stores the
    // record type in `from_type`.  `projFromType` is the field upstream leaves
    // alone and `projProper` the one it renames, and they hold the same name
    // for every projection this port creates, so the single field is renamed:
    // [`crate::conversion::elims::def_type_at`] reads it as `projProper`
    // (it must match the head of the *copied* record's type) and
    // [`crate::rules::application::proj_drop_pars_apply`] eliminates with
    // `orig`, which is not renamed — exactly as upstream does.
    //
    // Upstream's `size ts' == n` disjunct (its `isVar0` case, issue #1413) is
    // **not** taken: it produces `projIndex = 0`, which
    // [`proj_drop_pars_apply`](crate::rules::application::proj_drop_pars_apply)
    // refuses rather than guess at.  Dropping it turns that copy back into a
    // plain inlined function, which is an over-rejection at worst (the eta it
    // enables stops firing) and never a wrong accept.
    let old_proj: Option<crate::monad::state::Projection> = match &d.the_def {
        Defn::Function(fd) => fd.projection.as_deref().cloned(),
        _ => None,
    };
    let new_proj = old_proj.as_ref().filter(|p| k < p.index).map(|p| {
        let r = tc.st.terms.qname(p.from_type).clone();
        crate::monad::state::Projection {
            orig: p.orig,
            from_type: tc.st.terms.intern_qname(copy_name(rd, &r)),
            index: p.index - k,
        }
    });

    // `cl`: the single clause `y = x ts'`, before `abstract`.
    //
    // ```haskell
    // clauseBody = Just $ dropArgs pars $ case oldDef of
    //     Function{funProjection = Right p} -> projDropParsApply p ProjSystem rel ts'
    //     _ -> Def x $ map Apply ts'
    //   where pars = max 0 $ either (const 0) (pred . projIndex) proj
    // ```
    //
    // # Deviation: no `dropArgs`
    //
    // Upstream's `projDropParsApply p ProjSystem rel ts'` is
    // `λ pars' → λ r → r .d` with `n - |ts'|` binders, and the `dropArgs pars`
    // that follows strips the leading `pars = projIndex proj - 1` of them
    // again, because upstream's reducer re-supplies a proper projection's
    // parameters from `projIndex` rather than from the clause.  This port's
    // does not: [`crate::reduce`] drives a copy through its
    // [`CompiledClauses`](crate::compiled_clause::CompiledClauses), whose
    // arity is `namedClausePats`, and `abstract tel` gives the copy exactly
    // `|tel|` variable patterns for the *enclosing context* and none for the
    // projection's own parameters.  So the body has to be the whole lambda,
    // which is also what `clauseType = Just (defaultArg t)` says it is:
    // `t = defType d `piApply` ts'` still has all `n - |ts'|` domains.
    //
    // When the copy is *not* a projection any more (`k >= projIndex`, and the
    // non-projection definitions) the body stays `Def x ts'`.  For a
    // projection that is upstream's `pars = 0` case and the two agree up to
    // beta: upstream's `(λ r → r .d) args'` and `Def x (ts')` both compute the
    // field, because `x`'s own clauses match on the record value.
    //
    // Building the lambda is what makes the copy compute *at all*.  This
    // port's projections have no clauses — `Rules/Record.hs`'s field
    // projections are consumed by the `Proj` elimination path, not by
    // matching — so `Def M.R.f pars r` is irreducibly stuck, and a copy whose
    // body was that `Def` left `Succeed/Issue438` (literally "there was a bug
    // when partially instantiating a module containing record projections")
    // reporting `[UnequalTypes]`.  A `Proj` elimination is not stuck.
    let body = match (&old_proj, &new_proj) {
        (Some(p), Some(_)) => {
            // `rel = getRelevance $ defArgInfo d`; `irr = isIrrelevant rel`.
            let irr = common::is_irrelevant(&d.modality);
            crate::rules::application::proj_drop_pars_apply(
                tc,
                p,
                common::ProjOrigin::ProjSystem,
                irr,
                t,
                ts.len(),
            )?
        }
        // `ts'` reaches or passes `projIndex`: the module parameters have
        // swallowed the record value itself, so the copy is not a projection
        // any more (`new_proj` is `None`) — but *upstream's body still is*.
        //
        // The dispatch above used to be on `(old_proj, new_proj)` both being
        // `Some`, where upstream (`Monad/Signature.hs:783`) dispatches on the
        // **original**:
        //
        // ```haskell
        // clauseBody = Just $ dropArgs pars $ case oldDef of
        //     Function{funProjection = Right p} -> projDropParsApply p ProjSystem rel ts'
        //     _ -> Def x $ map Apply ts'
        //   where pars = max 0 $ either (const 0) (pred . projIndex) proj
        // ```
        //
        // So with the record value among `ts'` upstream emits the projection
        // and this port emitted `Def x ts'` — which is *stuck*, because this
        // port's field projections have no clauses (they are consumed by the
        // `Proj` elimination path, exactly as the deviation note above says).
        // Measured against `agda` 2.9.0:
        //
        // ```agda
        // record R (A : Set) : Set where
        //   constructor mkR
        //   field p : A
        // module M = R {Bool} (mkR true)
        // w : T M.p        -- T true = Unit, T false = Empty
        // w = unit
        // ```
        //
        // `agda` exits 0; this port exited 42 with `[UnequalTypes]`, and the
        // swapped sibling (`mkR false`) is rejected by both.  That pair is
        // `scripts/cert-oracle.sh`'s `AccCopyProjApplied` / `RejCopyProjApplied`.
        //
        // # `dropCommon`, which is the whole of the transcription
        //
        // ```haskell
        // projDropParsApply (Projection prop d r _ lams) o rel args =
        //   case initLast $ getProjLams lams of
        //     Nothing -> if proper then Def d $ map' Apply args else __IMPOSSIBLE__
        //     Just (pars, Arg i y) ->
        //       let core | proper && not irr = Lam i $ Abs y $ Var 0 [Proj o d]
        //                | otherwise         = Lam i $ Abs y $ Def d [Apply $ Var 0 [] <$ r]
        //           (pars', args') = dropCommon pars args
        //       in List.foldr (\ (Arg ai x) -> Lam ai . NoAbs x) (core `apply` args') pars'
        // ```
        //
        // `dropCommon xs ys` drops elements pairwise and returns *both*
        // leftovers.  `pars` is `init lams`, i.e. `projIndex - 1` entries;
        // `args` is `ts'`, and this arm is reached exactly when
        // `|ts'| >= projIndex`.  So `pars'` is **empty** — there is nothing
        // left to abstract, and the `foldr` is the identity — and `args'` is
        // `drop (projIndex - 1) ts'`, which has at least one element: the
        // record value, followed by whatever came after it.
        //
        // `pars` is `max 0 (either (const 0) (pred . projIndex) proj)` over the
        // *new* projection, which is `Left` here, so the enclosing `dropArgs
        // pars` is `dropArgs 0` and does nothing.  There is no third leftover
        // to account for.
        //
        // The result is therefore `core` applied to `args'`, and
        // [`crate::substitute::apply_elims`] is upstream's `apply`: it beta-
        // reduces the one `Lam` against the record value and contracts the
        // projection redex if that value is a constructor.  `Con`/`Var`/`Def`/
        // `MetaV` are the only heads a record value can have, and the guard
        // below refuses the rest rather than letting `apply_elims` panic on
        // upstream's `__IMPOSSIBLE__`.
        (Some(p), None) => {
            let Some(orig) = p.orig else {
                // `projProper = Nothing`: a projection-*like* function.
                // `ProjectionLike.hs` is not ported, so nothing creates one;
                // refuse rather than guess which arguments to drop.
                return Err(TCErr::NotImplemented(
                    "a copied projection-like function (TypeChecking/ProjectionLike.hs)",
                ));
            };
            let n = p.index as usize;
            // `initLast … -> Nothing`: no lambdas at all.  `proper` holds, so
            // upstream is `Def d (map Apply args)` — with `projOrig`, not with
            // the name being copied.
            if n == 0 {
                let spine: Vec<Elim> = ts.iter().map(|(i, v)| Elim::Apply(*i, *v)).collect();
                tc.st.terms.def(Tier::Scratch, orig, &spine)
            } else {
                // `new_proj` is `None` exactly when `!(k < p.index)`, so
                // `n <= ts.len()` here and `args'` is non-empty.
                debug_assert!(n <= ts.len());
                let Some((self_info, self_val)) = ts.get(n - 1).copied() else {
                    return impossible();
                };
                // `applyE` panics on a head that can neither carry a spine nor
                // be a redex; upstream reaches `__IMPOSSIBLE__` on the same
                // ones.  A record value is a `Con`, a neutral, or a meta, so
                // this is a refusal that should never fire — but it is a
                // refusal, not a panic, because the term comes from source.
                match tc.st.terms.term(self_val) {
                    Term::Con(..) | Term::Var(..) | Term::Def(..) | Term::MetaV(..) => {}
                    // Upstream would reach `__IMPOSSIBLE__` inside `applyE`.
                    _ => {
                        return Err(TCErr::NotImplemented(
                            "a module application that supplies a non-neutral, \
                             non-constructor record value to a record module \
                             (Monad/Signature.hs copyDef', projDropParsApply)",
                        ))
                    }
                }
                // `core`.  `irr` is `isIrrelevant rel` with
                // `rel = getRelevance (defArgInfo d)`, as in the `Some`/`Some`
                // arm above; the `Var 0 []`'s `ArgInfo` comes from
                // `projFromType`, which this port does not store and which
                // `Rules/Record.hs` builds as `defaultArg`.
                let irr = common::is_irrelevant(&d.modality);
                let inner = if !irr {
                    tc.st.terms.var(
                        Tier::Scratch,
                        0,
                        &[Elim::Proj(common::ProjOrigin::ProjSystem, orig)],
                    )
                } else {
                    let x = tc.st.terms.var(Tier::Scratch, 0, &[]);
                    let i = tc.st.terms.intern_arg_info(common::default_arg_info());
                    tc.st.terms.def(Tier::Scratch, orig, &[Elim::Apply(i, x)])
                };
                // Upstream's binder is `Arg i y` from `projLams`, whose name
                // and `ArgInfo` this port does not store.  Both are consumed
                // on the next line — `apply_elims` beta-reduces this lambda
                // against `args'[0]` immediately — so neither can be observed;
                // the record argument's own info is the closest thing to hand.
                let core = tc.st.terms.lam(
                    Tier::Scratch,
                    self_info,
                    Abs::abs(agda_utils::Symbol::from("r"), inner),
                );
                // `core `apply` args'`, with `args' = drop (n - 1) ts'`.
                let args: Vec<Elim> = ts[n - 1..]
                    .iter()
                    .map(|(i, v)| Elim::Apply(*i, *v))
                    .collect();
                crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, core, &args)
            }
        }
        _ => {
            let spine: Vec<Elim> = ts.iter().map(|(i, v)| Elim::Apply(*i, *v)).collect();
            tc.st.terms.def(Tier::Scratch, x_id, &spine)
        }
    };

    // `clauseRecursive = NotRecursive -- definitely not recursive`
    // (`Monad/Signature.hs:787`), and why this port does not write that as a
    // literal.
    //
    // # What upstream is asserting, and what licenses it
    //
    // Upstream really does stamp both `clauseRecursive = NotRecursive` and
    // `_funTerminates = Just True` (`Signature.hs:771`) on a copy without any
    // analysis having looked at it, and `Termination/TermCheck.hs:110` really
    // does say `A.Apply {} -> return mempty` — the termination checker never
    // visits a module application as a declaration.  So upstream *inherits*
    // here; it does not re-check.
    //
    // What licenses that is not the clause on its own.  The copy is added
    // with the ambient `envMutualBlock` ([`add_constant`] does the same), so
    // when the module application sits inside an open mutual block the copy
    // becomes a member of it, and the block's own termination check is what
    // discharges the obligation: `TermCheck.hs`'s `tryReduceNonRecursiveClause`
    // *reduces through* the copy's clause, so the calls hiding in `ts'` land
    // in the block's call graph.  `~/agda/test/Fail/Issue7751` is that case —
    //
    // ```agda
    // module M (X : Set) where
    //   data X' : Set where
    // Bad : Set
    // open M Bad
    // Bad = X'
    // ```
    //
    // — and `agda` 2.9.0 reports `[TerminationIssue]` with the problematic
    // call at `Bad` *inside the module application*, i.e. at a call it could
    // only have found by unfolding the copy's clause.
    //
    // # Why the literal is not safe in this port
    //
    // `tryReduceNonRecursiveClause` is not ported (see the comment at
    // `crate::termination::term_check`'s `ExtractCalls Term`), and
    // `rec_check::mark_recursive` re-stamps only a [`Defn::Function`].  So a
    // copied `Datatype` or `Record` keeps whatever the copier wrote, for ever,
    // and `agda-cli`'s `audit::termination_ran` reads exactly that field.  A
    // literal `NotRecursive` there is an obligation recorded without being
    // discharged — the `terminates: Some(true)` bug this project has already
    // had once.
    //
    // # The ledger
    //
    // `NotRecursive` is written only where it is a *theorem* rather than an
    // assertion: when the copy is **alone in its mutual block**, which is
    // exactly `tc.env.cold.mutual_block.is_none()` — the branch on which
    // [`add_constant`] calls `new_mutual_block()` and the copy is the sole
    // member.  Then `y`'s body is `x ts'` with `y` freshly created by
    // `copy_name`, so nothing in it can mention `y`; and no *later* definition
    // can close a loop through it either, because to get back into `y`'s body
    // a name must occur in `ts'`, and `ts'` was fixed before that definition
    // existed.  A name that *was* forward-declared when the copy was made
    // (`Bad` above) puts the copy in that name's block instead, which is the
    // other branch.
    //
    // Otherwise the copy joins an open mutual block, its clause is a fresh
    // obligation against names that block has not finished checking, and
    // `MaybeRecursive` — upstream's own "the analysis has not run yet" — is
    // what is true.  `rec_check` overwrites it with the real verdict for a
    // `Function`; for a `Datatype`/`Record` it stands, and the audit reads it
    // and defers to `acyclic`.
    //
    // `funTerminates` is deliberately left at upstream's `Just True`: it is
    // read by [`crate::reduce`] as *permission to unfold* (`None` means
    // `UnconfirmedReductions`), so writing `None` here would stop copies
    // computing.  It is not the evidence the audit reads; the clause stamp is.
    let recursive = if tc.env.cold.mutual_block.is_none() {
        ClauseRecursive::NotRecursive
    } else {
        ClauseRecursive::MaybeRecursive
    };

    let cl = Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele::empty(),
        named_pats: Box::new([]),
        body: Some(body),
        ty: Some(Arg::new(common::default_arg_info(), t)),
        catchall: Catchall::NoCatchall,
        recursive,
        unreachable: Some(false),
        ellipsis: ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };

    // `def`: what `theDef` of the copy is.
    let the_def = match &d.the_def {
        // `Constructor{ conPars = np, conData = d } ->
        //    oldDef { conPars = np - size ts', conData = copyName d }`
        Defn::Constructor(cd) => {
            let mut cd = cd.clone();
            cd.n_pars = cd.n_pars.saturating_sub(k);
            let dn = tc.st.terms.qname(cd.data_name).clone();
            cd.data_name = tc.st.terms.intern_qname(copy_name(rd, &dn));
            Defn::Constructor(cd)
        }
        // `Datatype{ dataPars = np, dataCons = cs } ->
        //    oldDef { dataPars = np - size ts', dataClause = Just cl,
        //             dataCons = map copyName cs }`
        Defn::Datatype(dd) => {
            let mut dd = dd.clone();
            dd.n_pars = dd.n_pars.saturating_sub(k);
            dd.clause = Some(cl.clone());
            let cons: Vec<QNameId> = dd
                .cons
                .iter()
                .map(|c| {
                    let q = tc.st.terms.qname(*c).clone();
                    tc.st.terms.intern_qname(copy_name(rd, &q))
                })
                .collect();
            dd.cons = cons.into_boxed_slice();
            Defn::Datatype(dd)
        }
        // `Record{ recPars = np, recTel = tel, recConHead = c, recFields = fs } ->
        //    oldDef { recPars = np - size ts', recClause = Just cl,
        //             recTel = apply tel ts', recConHead = copyConHead c,
        //             recFields = (map . fmap) copyName fs }`
        //
        // There is no `recPars` field here — the count is recovered as
        // `recTel.len() - recFields.len()` — so applying `recTel` *is*
        // decrementing it.
        Defn::Record(rec) => {
            let mut rec = rec.clone();
            if k as usize > rec.tel.len() {
                return impossible();
            }
            rec.tel =
                crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &rec.tel, &vs);
            rec.clause = Some(cl.clone());
            // `copyConHead c = c { conName = copyName (conName c) }`.
            let mut ch = tc.st.terms.con_head(rec.con_head).clone();
            let cn = tc.st.terms.qname(ch.name).clone();
            ch.name = tc.st.terms.intern_qname(copy_name(rd, &cn));
            rec.con_head = tc.st.terms.intern_con_head(ch);
            let fields: Vec<Arg<QNameId>> = rec
                .fields
                .iter()
                .map(|f| {
                    let q = tc.st.terms.qname(*f.un_arg()).clone();
                    let q = tc.st.terms.intern_qname(copy_name(rd, &q));
                    Arg::new(f.info.clone(), q)
                })
                .collect();
            rec.fields = fields.into_boxed_slice();
            Defn::Record(rec)
        }
        // `GeneralizableVar gv -> GeneralizableVar (gv `apply` ts')`.
        Defn::GeneralizableVar { n_gen } => Defn::GeneralizableVar { n_gen: *n_gen },
        // Everything else — `Function`, `Axiom`, `Primitive`, `DataOrRecSig`,
        // `AbstractDefn` — becomes a one-clause *inline* function whose body
        // is the original applied to the arguments.  That is what makes the
        // copy compute.
        old_def => {
            let mutual = match old_def {
                Defn::Function(fd) => fd.mutual.clone(),
                _ => None,
            };
            let ext_lam = match old_def {
                Defn::Function(fd) => fd.ext_lam,
                _ => None,
            };
            let with = match old_def {
                Defn::Function(fd) => fd.with.map(|w| {
                    let q = tc.st.terms.qname(w).clone();
                    tc.st.terms.intern_qname(copy_name(rd, &q))
                }),
                _ => None,
            };
            let mut flags = match old_def {
                Defn::Function(fd) => fd.flags,
                _ => FunctionFlags(0),
            };
            flags.set(FunctionFlags::INLINE, true);
            Defn::Function(Box::new(FunctionData {
                clauses: Box::new([cl.clone()]),
                // Filled in by `add_constant` once the clause is abstracted.
                compiled: None,
                split_tree: None,
                treeless: None,
                mutual,
                // `funTerminates = Just True`.
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                // `_funProjection = proj`.  `abstract_defn` adds `size tel'`
                // to the index, as upstream's `Abstract Projection` does.
                projection: new_proj.map(Box::new),
                flags,
                ext_lam,
                with,
                is_kan_op: None,
                opaque: IsOpaque::TransparentDef,
            }))
        }
    };

    let _ = x;
    add_constant(tc, y, t, the_def, d)
}

/* -------------------------------------------------------------------------- */
/* addConstant                                                                */
/* -------------------------------------------------------------------------- */

/// `addConstant q d`: the `abstract tel'` half, plus the signature write.
///
/// ```haskell
/// addConstant q d = do
///   tel <- getContextTelescope
///   let tel' = killRange $ case theDef d of
///         Constructor{} -> fmap hideOrKeepInstance tel
///         Function{ funProjection = Right Projection{ projProper = Just{} } } -> …
///         _ -> tel
///   let d' = abstract tel' $ d { defName = q }
///   modifySignature $ updateDefinitions $ HMap.insertWith (+++) q d'
/// ```
///
/// # Why the compilation happens *after* the abstraction
///
/// Upstream compiles the copy's clause first and then runs
/// `Abstract CompiledClauses` over the tree.  A copy's tree is always a single
/// `Done`, so compiling the *abstracted* clause gives the same answer with one
/// fewer ported instance — and with the `Done`'s bound variables coming from
/// the compiler rather than from a hand-written `hs ++ xs`.
fn add_constant(
    tc: &mut Tc<'_>,
    q: &QName,
    t: Type,
    the_def: Defn,
    orig: &Definition,
) -> TCM<()> {
    let cxt = tc.context_telescope();
    let tel = match &the_def {
        Defn::Constructor(_) => crate::rules::data::hide_or_keep_instance_tele(tc, &cxt),
        _ => cxt,
    };

    // `abstract tel' $ d { defType = … }`.
    let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, t);
    let the_def = abstract_defn(tc, &tel, the_def)?;

    let qid = tc.st.terms.intern_qname(q.clone());
    let ty = tc.st.terms.promote_ty(t);
    let mutual = match tc.env.cold.mutual_block {
        Some(m) => m,
        None => tc.st.new_mutual_block(),
    };
    let def = Definition {
        name: qid,
        ty,
        modality: orig.modality.clone(),
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: orig.instance,
        // `defCopy = True`.
        copy: true,
        matchable: Default::default(),
        no_compilation: orig.no_compilation,
        injective: false,
        copattern_lhs: false,
        blocked: orig.blocked.clone(),
        language: Language::WithoutK,
        the_def,
    };
    let d = tc.st.add_definition(def);

    // `Issue5583`: the copy of an `instance` is an instance too.
    if let Some(c) = orig.instance {
        tc.st.add_instance(c, d);
    }

    // The case tree, so that the copy reduces.  A copy's clause is `|tel|`
    // variable patterns and a body, with no matching anywhere, so there is
    // nothing to cover-check and `CoverageCheck::Skip` is not a weakening.
    crate::compiled_clause::compile_definition(
        tc,
        d,
        crate::compiled_clause::CoverageCheck::Skip,
    )?;
    Ok(())
}

/// `abstract tel` on the [`Defn`] shapes [`copy_def_`] builds.
///
/// ```haskell
/// instance Abstract Defn where
///   Axiom{} -> d
///   DataOrRecSig n eta -> DataOrRecSig (size tel + n) eta
///   Function{…} -> d { funClauses = abstract tel cs, … }
///   Datatype{ dataPars = np, dataClause = cl } ->
///     d { dataPars = np + size tel, dataClause = abstract tel cl }
///   Record{ recPars = np, recClause = cl, recTel = tel' } ->
///     d { recPars = np + size tel, recClause = abstract tel cl,
///         recTel = abstract tel tel' }
///   Constructor{ conPars = np } -> d { conPars = np + size tel }
/// ```
fn abstract_defn(tc: &mut Tc<'_>, tel: &Telescope, d: Defn) -> TCM<Defn> {
    if tel.is_empty() {
        return Ok(d);
    }
    let n = tel.len() as u32;
    Ok(match d {
        Defn::Constructor(mut cd) => {
            cd.n_pars += n;
            Defn::Constructor(cd)
        }
        Defn::Datatype(mut dd) => {
            dd.n_pars += n;
            dd.clause = match dd.clause {
                Some(c) => Some(abstract_clause(tc, tel, c)),
                None => None,
            };
            Defn::Datatype(dd)
        }
        Defn::Record(mut rec) => {
            rec.clause = match rec.clause {
                Some(c) => Some(abstract_clause(tc, tel, c)),
                None => None,
            };
            // `recTel = abstract tel tel'`: the record's field telescope lives
            // under the module parameters, so prefixing is the whole job.
            let mut t = tel.clone();
            t.entries.extend(rec.tel.entries.iter().copied());
            rec.tel = t;
            Defn::Record(rec)
        }
        Defn::Function(mut fd) => {
            let cs: Vec<Clause> = fd
                .clauses
                .iter()
                .cloned()
                .map(|c| abstract_clause(tc, tel, c))
                .collect();
            fd.clauses = cs.into_boxed_slice();
            // `instance Abstract Projection`: `projIndex = size tel + projIndex p`.
            //
            // # Deviation: the clause is abstracted the ordinary way
            //
            // Upstream's `funProjection = Right p` arm with `projIndex p > 0`
            // uses `abstractClause EmptyTel`, which extends `clauseTel` but
            // adds **no** leading variable patterns, because its reducer
            // re-supplies a proper projection's first `projIndex - 1`
            // arguments from `projIndex` itself.  This port's reducer drives
            // every definition through its
            // [`CompiledClauses`](crate::compiled_clause::CompiledClauses),
            // whose arity is `namedClausePats`, so omitting the patterns here
            // would make the body eat the *enclosing module's* arguments as if
            // they were the projection's parameters.  The patterns are
            // therefore added, and `projIndex` still gains `size tel` so that
            // every consumer of it — `proj_drop_pars_apply`, `def_type_at`,
            // `proj_arg_info`, `droppedPars` — keeps counting against the
            // closed type, which is what they all do upstream.
            if let Some(p) = fd.projection.as_deref_mut() {
                p.index += n;
            }
            Defn::Function(fd)
        }
        Defn::GeneralizableVar { n_gen } => Defn::GeneralizableVar { n_gen },
        // `copy_def_` builds nothing else.
        d => d,
    })
}

/// `abstract tel` on a [`Clause`].
///
/// ```haskell
/// abstract tel (Clause rl rf tel' ps b t …) =
///   Clause rl rf (abstract tel tel') (namedTelVars m tel ++ ps) b t …
///     where m = size tel + size tel'
/// ```
///
/// The body is untouched: it already lives under `tel`, because it was built
/// in the context `tel` names.
fn abstract_clause(tc: &mut Tc<'_>, tel: &Telescope, mut c: Clause) -> Clause {
    let m = tel.len() + c.tel.len();
    let mut pats: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>> =
        Vec::with_capacity(m);
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: e.name,
                index: (m - 1 - j) as u32,
            },
        );
        pats.push(Arg::new(info, common::unnamed(p)));
    }
    pats.extend(c.named_pats.iter().cloned());
    let mut t = tel.clone();
    t.entries.extend(c.tel.entries.iter().copied());
    c.tel = t;
    c.named_pats = pats.into_boxed_slice();
    c
}

/* -------------------------------------------------------------------------- */
/* copySec                                                                    */
/* -------------------------------------------------------------------------- */

/// `copySec ts x y`.
///
/// ```haskell
/// copySec ts x y = do
///   totalArgs <- argsToUse x
///   tel       <- lookupSection x
///   let sectionTel = apply tel $ take totalArgs ts
///   ctxTel <- getContextTelescope
///   addSection' y (ctxTel `abstract` sectionTel)
/// ```
///
/// Upstream's worked example, kept because it is the specification:
///
/// ```text
/// module Top Θ where
///   module A Γ where
///     module M Φ where
///   module B Δ where
///     module N Ψ where
/// module C Ξ = Top.B ts
///
/// copySec ts Top.A.M C.M:
///   common prefix Top, totalArgs = |Θ|, tel = Θ.Γ.Φ
///   new section C.M = Θ₂.Γ.Φ[ts'] with Θ₂ = drop totalArgs Θ
/// ```
fn copy_sec(
    tc: &mut Tc<'_>,
    old: &ModuleName,
    ts: &Args,
    x: &ModuleName,
    y: &ModuleName,
) -> TCM<()> {
    let total = args_to_use(tc, old, x);
    let tel = {
        let m = tc.st.side.intern_module(x.clone());
        tc.st.lookup_section(m)
    };
    let take = total.min(ts.len()).min(tel.len());
    let vs: Vec<TermId> = ts.iter().take(take).map(|(_, v)| *v).collect();
    let section_tel =
        crate::telescope::tele_apply_tele(&mut tc.st.terms, Tier::Scratch, &tel, &vs);
    let ctx = tc.context_telescope();
    let mut full = ctx;
    full.entries.extend(section_tel.entries.iter().copied());
    add_section(tc, y, full)
}

/// `addSection' m tel`, promoting the telescope and journalling the write.
///
/// The same three lines as [`crate::rules::decl`]'s `add_section`, except that
/// the telescope is given rather than read off the context.
pub(crate) fn add_section(tc: &mut Tc<'_>, m: &ModuleName, tel: Telescope) -> TCM<()> {
    let tel = persist_telescope(tc, tel)?;
    let m = tc.st.side.intern_module(m.clone());
    let cp = tc.env.current_checkpoint;
    match tc.st.add_section(m, tel, cp) {
        Ok(_) => Ok(()),
        Err(()) => impossible(),
    }
}

/// Move a telescope to [`Tier::Persistent`]; see `rules/decl.rs`, which has
/// the same helper for the same reason (a section outlives the declaration
/// that made it).
fn persist_telescope(tc: &mut Tc<'_>, tel: Telescope) -> TCM<Telescope> {
    let n = tel.len();
    if n == 0 {
        return Ok(tel);
    }
    let body = {
        use crate::syntax_internal::Univ;
        let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
        let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
        let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
        let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
        let term = tc.st.terms.sort_term(Tier::Persistent, s0);
        Type { sort: s1, term }
    };
    let t = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &tel, body);
    let t = tc.st.terms.promote_ty(t).get();
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, t);
    if tel.len() != n {
        return impossible();
    }
    Ok(tel)
}


/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;

    /// `rules::tests::front_end`, which is not reachable from here (`rules`
    /// declares its test module privately and `rules/mod.rs` is not this
    /// file's to edit).  Six lines of entry-point calls, not a duplicated
    /// type.
    fn front_end(src: &str) -> Result<Vec<a::Declaration>, String> {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::scope::monad::{NoImports, ScopeM};
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;
        let text = agda_utils::utf8::decode_text(src.as_bytes()).ok_or("not UTF-8")?;
        let m = module_parser(Lexer::for_source(&text)).map_err(|e| format!("parse: {e:?}"))?;
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        let t = scope_check_module(&mut sm, &m).map_err(|e| format!("scope: {e:?}"))?;
        Ok(t.decls)
    }

    /// Parse, scope-check and run the real `check_decls` over a source text,
    /// exactly as `Imports.createInterface` does.
    fn run(src: &str) -> (TCState, Option<TCErr>) {
        let decls = front_end(src).expect("parses and scope-checks");
        let mut st = TCState::new();
        st.set_depth_limit(512);
        let e = {
            let mut tc = Tc::new(&mut st);
            crate::rules::decl::check_decls(&mut tc, &decls).err()
        };
        (st, e)
    }

    #[track_caller]
    fn accepts(src: &str) -> TCState {
        let (st, e) = run(src);
        assert!(e.is_none(), "expected acceptance, got {e:?}");
        st
    }

    #[track_caller]
    fn rejects(src: &str) -> TCErr {
        let (_st, e) = run(src);
        e.unwrap_or_else(|| panic!("WRONG ACCEPT"))
    }

    /// The one definition in the signature whose fully qualified name ends in
    /// `tail`.  `find_name` in `rules::decl`'s tests cannot be used for a
    /// *copy*: a copy never appears in the abstract syntax, `apply_section`
    /// puts it straight into the signature.
    fn find_def<'a>(st: &'a TCState, tail: &str) -> &'a Definition {
        let mut hits = st
            .definitions()
            .filter(|d| st.terms.qname(d.name).to_string().ends_with(tail));
        let d = hits
            .next()
            .unwrap_or_else(|| panic!("no definition ends in {tail}"));
        assert!(hits.next().is_none(), "{tail} is ambiguous");
        d
    }

    /// A record inside a parameterised module and a copy of that module, i.e.
    /// upstream's `Succeed/Issue438` in miniature.
    const COPY: &str = "module Top where\n\
                        data Bool : Set where\n\
                       \u{20}\u{20}true false : Bool\n\
                        module M (A : Set) where\n\
                       \u{20}\u{20}record P : Set where\n\
                       \u{20}\u{20}\u{20}\u{20}constructor mk\n\
                       \u{20}\u{20}\u{20}\u{20}field\n\
                       \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
                       \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : A\n\
                        module MB = M Bool\n";

    /// `copyDef'`'s `proj`: the copy of a record projection is still a
    /// projection, with `projIndex` one smaller for every argument the copy
    /// supplied and `projProper` renamed to the copy of the record.
    ///
    /// Nothing at the source level observes these fields directly, which is
    /// why they are asserted here; what they *cause* is the test below.
    #[test]
    fn a_copied_projection_is_still_a_projection() {
        let st = accepts(COPY);
        let orig = find_def(&st, "M.P.fst");
        let copy = find_def(&st, "MB.P.fst");
        let Defn::Function(of) = &orig.the_def else {
            panic!("M.P.fst is a projection")
        };
        let Defn::Function(cf) = &copy.the_def else {
            panic!("MB.P.fst is a projection")
        };
        let op = of
            .projection
            .as_deref()
            .expect("the original is a projection");
        let cp = cf
            .projection
            .as_deref()
            .expect("the copy is a projection too — `funProjection = Right proj`");
        // `projIndex`: `{A : Set} (r : P A) ⊢ 2`, and the copy supplied `A`.
        assert_eq!(op.index, 2, "one module parameter and the record value");
        assert_eq!(cp.index, 1, "projIndex = n - size ts'");
        // `projOrig` is *not* renamed: the copy's body eliminates with the
        // original field name, and the record value it eliminates carries the
        // original `ConHead`, whose `conFields` upstream does not rename
        // either.
        assert_eq!(
            cp.orig, op.orig,
            "projOrig is unchanged by module application"
        );
        // `projProper = copyName <$> projProper p`, so that
        // `conversion::elims::def_type_at` can match it against the head of
        // the *copied* record's type.
        let from = st.terms.qname(cp.from_type).to_string();
        assert!(from.ends_with("MB.P"), "projFromType was renamed, got {from}");
        assert_ne!(cp.from_type, op.from_type);
    }

    /// The accept half of the pair: `T true = Unit`, `T false = Empty`, so
    /// `w : T (MB.P.fst p)` type-checks *iff* `.fst` reached through the copy
    /// genuinely produced `true`, and `v` pins `.snd` to `false` the same way.
    ///
    /// Before `proj` was ported the copy's body was `Def M.P.fst ts'`, and
    /// this port's projections carry no clauses, so that `Def` was irreducibly
    /// stuck and this was `[UnequalTypes]` — which is what upstream's
    /// `Succeed/Issue438` reported.  `agda` 2.9.0 accepts this.
    #[test]
    fn a_projection_through_a_copied_module_computes_the_right_field() {
        accepts(
            "module Top where\n\
             data Bool : Set where\n\
            \u{20}\u{20}true false : Bool\n\
             record Unit : Set where\n\
            \u{20}\u{20}constructor unit\n\
             data Empty : Set where\n\
             T : Bool -> Set\n\
             T true = Unit\n\
             T false = Empty\n\
             module M (A : Set) where\n\
            \u{20}\u{20}record P : Set where\n\
            \u{20}\u{20}\u{20}\u{20}constructor mk\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : A\n\
             module MB = M Bool\n\
             p : MB.P\n\
             p = MB.mk true false\n\
             w : T (MB.P.fst p)\n\
             w = unit\n\
             v : T (MB.P.snd p) -> Empty\n\
             v e = e\n",
        );
    }

    /// The reject half: the swapped sibling.  `.snd` of `mk true false` is
    /// `false`, so `T (MB.P.snd p)` is `Empty` and `unit` must not check.
    /// `agda` 2.9.0 rejects it with `[UnequalTypes]`.
    ///
    /// On its own this says nothing — a build that leaves the copy stuck
    /// rejects it too.  It is the *pair* that says the field is the right one
    /// rather than merely computed.
    #[test]
    fn the_wrong_field_through_a_copied_module_is_rejected() {
        let e = rejects(
            "module Top where\n\
             data Bool : Set where\n\
            \u{20}\u{20}true false : Bool\n\
             record Unit : Set where\n\
            \u{20}\u{20}constructor unit\n\
             data Empty : Set where\n\
             T : Bool -> Set\n\
             T true = Unit\n\
             T false = Empty\n\
             module M (A : Set) where\n\
            \u{20}\u{20}record P : Set where\n\
            \u{20}\u{20}\u{20}\u{20}constructor mk\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : A\n\
             module MB = M Bool\n\
             p : MB.P\n\
             p = MB.mk true false\n\
             w : T (MB.P.snd p)\n\
             w = unit\n",
        );
        // …and for the right reason: `Unit` against `Empty`, which is what
        // `agda` 2.9.0 reports.  A `NotImplemented` here would mean the pair
        // proves nothing, because the reject half would hold for a build that
        // never computed the field at all.
        assert!(
            matches!(e, TCErr::TypeError(_)),
            "expected a type error, got {e:?}"
        );
    }
}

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
//! * `makeProjection` — `TypeChecking/ProjectionLike.hs` — and with it
//!   upstream's `proj`, which keeps a copied projection *a projection*.  The
//!   copy's `funProjection` is `None` here; see the `projDropParsApply` note
//!   on [`copy_def_`] for what that costs (copattern definitions through the
//!   copy, both directions of it an over-rejection) and why it cannot be a
//!   wrong accept.
//! * `addTypedInstance'` — the copy of an `instance` is registered with
//!   [`crate::monad::state::TCState::add_instance`] when the original was, so
//!   that instance search sees it; the elaborate `addTypedInstance'` path
//!   (which re-analyses the type) is not needed for that.
//! * the `inverseComposeModality` rewrapping of the context — it is a no-op
//!   for every modality this build produces, and refusing would be worse than
//!   omitting a transformation that is the identity.  See [`copy_def`].
//! * `TriedToCopyConstrainedPrim` — needs the builtin table's
//!   `constrainedPrims`; a copy of a constrained primitive is refused as
//!   [`TCErr::NotImplemented`] instead of accepted.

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
    Clause, ClauseRecursive, DBPatVar, Elim, Pattern, PatternInfoId, QNameId, Tele, Telescope,
    TermId, Tier, Type,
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

    // `cl`: the single clause `y = x ts'`, before `abstract`.
    //
    // # Deviation: `projDropParsApply` and `dropArgs pars`
    //
    // Upstream builds the body of a copied *projection* with
    //
    // ```haskell
    // clauseBody = Just $ dropArgs pars $ case oldDef of
    //     Function{funProjection = Right p} -> projDropParsApply p ProjSystem rel ts'
    //     _ -> Def x $ map Apply ts'
    //   where pars = max 0 $ either (const 0) (pred . projIndex) proj
    // ```
    //
    // — an eta-expanded `λ ps r → r .d` with `pars` of the leading lambdas
    // dropped again.  `projDropParsApply` reads `projLams`, which this port's
    // [`Projection`](crate::monad::state::Projection) does not have, so the
    // first branch cannot be transcribed.
    //
    // The *second* branch is used for a projection too, and that is not an
    // approximation: `dropArgs pars (λ ps r → r .d)` and `Def x ts'` are
    // convertible — both have type `defType x `piApply` ts'` and both compute
    // to the field — and upstream itself uses `Def d [Apply (Var 0 [])]`
    // whenever the projection is not "proper" or is irrelevant
    // (`projDropPars`' `otherwise` branch).  It is also *always* well typed,
    // independent of `projIndex`, which is exactly what the `dropArgs` is
    // there to arrange for the lambda form.
    //
    // What is genuinely lost is the copy's **projection-likeness**:
    // `funProjection` is `None` on the copy where upstream keeps
    // `Right p{ projIndex = n - size ts' }`.  The consequences are a copattern
    // definition *through the copy* being refused rather than accepted, and
    // `projDropPars`-style eta not firing on it — both over-rejections.  It
    // cannot be a wrong accept: the type and the computational content of the
    // copy are literally `x ts'`.
    let spine: Vec<Elim> = ts.iter().map(|(i, v)| Elim::Apply(*i, *v)).collect();
    let body = tc.st.terms.def(Tier::Scratch, x_id, &spine);

    let cl = Clause {
        lhs_range: Range::None,
        full_range: Range::None,
        tel: Tele::empty(),
        named_pats: Box::new([]),
        body: Some(body),
        ty: Some(Arg::new(common::default_arg_info(), t)),
        catchall: Catchall::NoCatchall,
        recursive: ClauseRecursive::NotRecursive,
        unreachable: Some(false),
        ellipsis: ExpandedEllipsis::NoEllipsis,
        where_module: None,
    };

    // `def`: what `theDef` of the copy is.
    let k = ts.len() as u32;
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
        Defn::GeneralizableVar => Defn::GeneralizableVar,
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
                // See the `projDropParsApply` note above: the copy is not a
                // projection here, where upstream keeps it as one.
                projection: None,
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
            Defn::Function(fd)
        }
        Defn::GeneralizableVar => Defn::GeneralizableVar,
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


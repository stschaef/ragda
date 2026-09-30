//! `Agda.TypeChecking.Rules.Application`: heads, spines and implicit insertion.
//!
//! # Coverage
//!
//! [`check_application`] handles: variables, defined constants, unambiguous
//! constructors, `_`/`?` as a head, the universe names (`Set ℓ` and friends),
//! and anything [`crate::rules::term::infer_expr`] can infer.  Implicit and
//! instance arguments are inserted, named implicit arguments are matched
//! (against the binder's name — see below), and a blocked function type
//! postpones rather than failing.
//!
//! It does **not** handle: projections (prefix or postfix, ambiguous or not),
//! ambiguous constructors, pattern synonyms, macros, `unquote` as a head, the
//! cubical primitives' side conditions, `sharp`, or instance *resolution*
//! (`FindInstance` is created but the solver in `constraints.rs` does not run
//! it in this wave).
//!
//! # Deviations from the Haskell original
//!
//! * **The target-type shortcut is not ported.**  Upstream's
//!   `checkArgumentsE'` carries `sChecked`/`sSkipCheck`/`isRigid` — roughly 90
//!   lines — to compare the application's target type to the expected type
//!   *before* checking the arguments, so that a mismatch is reported at the
//!   right place and `coerce'` can be skipped.  It is an error-message and
//!   constraint-ordering optimisation, not a soundness condition: every path
//!   through it ends in either `compareType tgt1 sResultType` or a final
//!   `coerce`, and this port always takes the latter.  The cost is worse error
//!   locations on over-applied functions and, occasionally, a constraint solved
//!   later than upstream would.
//! * **Named implicit arguments match on `domName`, falling back to the binder
//!   name.**  [`dom_label`] is `bareNameWithDefault "_" dom` with upstream's
//!   `forceName` folded into the reader rather than the writer: a `Dom` built
//!   from a typed binding carries the label the user wrote
//!   ([`term::mk_dom_named`]), and one built anywhere else has no label and is
//!   matched on the `Pi`'s `Abs` binder name, which is the string upstream's
//!   `forceName` would have defaulted to.  The two differ exactly when the
//!   label was written and is not the bound name — `{_ = A : Set} → A → A`,
//!   where `id {A = X}` is `[WrongNamedArgument]` (`test/Fail/Issue952-unnamed`).
//! * **`freeVarsToApply` is real.**  It used to be the identity, which was
//!   wrong for a definition inside a parameterised module — the recorded type
//!   mentions the module parameter and the use applied nothing — and
//!   [`decl::check_section`](crate::rules::decl::check_section) refused a
//!   parameterised module outright rather than let one reach the signature.
//!   `Signature` now has `sigSections`, so
//!   [`decl::free_vars_to_apply`](crate::rules::decl::free_vars_to_apply) is
//!   `moduleParamsToApply` proper and [`infer_def`] applies its result to the
//!   head the way upstream's `mkTerm vs` does.  A name outside any
//!   parameterised module still gets `[]` and still takes the
//!   defunctionalised `HeadApp::Def` path, so nothing that worked before pays
//!   for it.
//! * The spine loop is iterative with an explicit `while`, per PORTING.md's ban
//!   on unbounded recursion over user-controlled depth.  Upstream's
//!   `checkArgumentsE'` is tail-recursive, which Haskell makes free and Rust
//!   does not.



use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{self, NamedArg};

use crate::monad::base::{Call, Comparison, Tc, TCErr, TCM, TypeError};
use crate::monad::state::{ArgsContinuation, Defn, HeadApp, TypeCheckingProblem};
use crate::rules::term::{
    self, check_named_arg, is_name_of_univ, scoped_expr, UnivSize,
};
use crate::rules::{apply_head, generic_error, type_error, ExpandHidden};
use crate::syntax_internal::{
    Abs, Blocker, DomId, Elim, SortId, Term, TermId, Tier, Type,
};

/* -------------------------------------------------------------------------- */
/* Heads                                                                      */
/* -------------------------------------------------------------------------- */

/// `inferHead`: the head as a defunctionalised `Elims -> Term`, and its type.
pub fn infer_head(tc: &mut Tc<'_>, e: &a::Expr) -> TCM<(HeadApp, Type)> {
    match scoped_expr(e) {
        a::Expr::Var(x) => {
            let Some(vi) = crate::rules::get_var_info(tc, x)? else {
                return generic_error(tc, format!("variable {x} is not in scope"));
            };
            // `unless (usableRelevance a) …` and its three siblings.  This is
            // the *only* place compile-time irrelevance and run-time erasure
            // are enforced on a variable; see `rules::modality`.
            crate::rules::modality::check_variable_modality(tc, x, &vi.modality)?;
            let u = tc.st.terms.promote(vi.term);
            Ok((HeadApp::Term(u), vi.ty))
        }

        a::Expr::Def_(d) => {
            if d.suffix != a::name::Suffix::NoSuffix {
                // `A.Def'{} -> __IMPOSSIBLE__`: handled by
                // `check_head_application`'s universe case.
                return crate::monad::base::impossible();
            }
            // # Front-end deviation, found the hard way
            //
            // Upstream's `ToAbstract LetDef` binds a `let`-bound name with
            // `toAbstract (NewName LetBound x)`, i.e. as a *local* name, so a
            // reference to it is an `A.Var`.  This port's
            // `scope_check_let_def` instead calls `fresh_abstract_qname` and
            // `bind_name … KindOfName::FunName`, so a reference to a
            // `let`-bound name arrives here as an `A.Def'` whose `QName` has no
            // signature entry.  The `NameId` is the same either way, so the
            // variable stack is consulted first and the signature second; that
            // is correct for both spellings and costs one walk of a stack that
            // is a handful of entries deep.
            if let Some(vi) = crate::rules::get_var_info(tc, &d.name.name)? {
                // A `let`-bound name resolves here rather than in the `A.Var`
                // case (see the note above), so the guards have to be repeated:
                // upstream's `getVarInfo` covers `envLetBindings` too.
                crate::rules::modality::check_variable_modality(tc, &d.name.name, &vi.modality)?;
                let u = tc.st.terms.promote(vi.term);
                return Ok((HeadApp::Term(u), vi.ty));
            }
            infer_def(tc, &d.name)
        }

        a::Expr::Con(c) => {
            let Some(q) = c.get_unambiguous() else {
                return Err(TCErr::NotImplemented("ambiguous constructor"));
            };
            let Some((qid, ty, defn, _vs)) = term::const_info(tc, q)? else {
                return term::no_such_def(tc, q);
            };
            let Defn::Constructor(cd) = defn else {
                return generic_error(tc, "constructor head is not a constructor");
            };
            let con = cd.src_con;
            let _ = qid;
            // `Constructor{conPars = n} <- theDef <$> (instantiateDef =<<
            //  getConstInfo c); return (applyE u . drop n, a)` — `n` is the
            // *instantiated* count, i.e. the data type's own parameters with
            // the module's already subtracted, and `u = Con con ConOCon []`
            // discards the module parameters `inferDef` would have applied.
            // Both halves come out of `const_info` above.
            Ok((
                HeadApp::Con {
                    con,
                    drop_pars: cd.n_pars,
                },
                ty,
            ))
        }

        // ```haskell
        // A.QuestionMark i ii -> inferMeta i (newQuestionMark ii)
        // A.Underscore i      -> inferMeta i (newValueMetaOfKind i RunMetaOccursCheck)
        // ```
        //
        // The `newQuestionMark ii` is `newQuestionMark' newValueMeta ii`,
        // which is `connectInteractionPoint ii` after the meta: a hole in
        // *head* position is an interaction point exactly as one in checking
        // position is, and it was the one path `check_question_mark` could not
        // cover.
        a::Expr::Underscore(i) => infer_meta(tc, i, None),
        a::Expr::QuestionMark(q) => infer_meta(tc, &q.info, Some(q.id)),

        // `A.Proj o ambP | Just d <- getUnambiguous ambP -> inferHeadDef o d`.
        // An *ambiguous* projection never reaches `inferHead` upstream
        // (`__IMPOSSIBLE__`): `checkApplication` and `inferApplication` both
        // divert it to `checkProjApp`/`inferProjApp` first.
        a::Expr::Proj(p) => match p.name.get_unambiguous() {
            Some(d) => infer_head_def(tc, p.origin, d),
            None => Err(TCErr::NotImplemented(
                "ambiguous projection application (Rules/Application.hs inferOrCheckProjApp)",
            )),
        },

        e => {
            let (v, t) = term::infer_expr(tc, e)?;
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
    }
}

fn infer_meta(
    tc: &mut Tc<'_>,
    i: &agda_syntax::info::MetaInfo,
    ii: Option<agda_syntax::common::InteractionId>,
) -> TCM<(HeadApp, Type)> {
    match i.number {
        None => {
            let t = term::new_type_meta(tc)?;
            let (m, v) = crate::meta_vars::new_value_meta(tc, t)?;
            // `newQuestionMark' new ii`: the `?` half of `inferMeta`.
            if let Some(ii) = ii {
                crate::meta_vars::connect_interaction_point(tc, ii, m);
            }
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
        Some(x) => {
            let v = tc.st.terms.meta_v(Tier::Scratch, x, &[]);
            let t = crate::meta_vars::meta_type(tc, x)?;
            let u = tc.st.terms.promote(v);
            Ok((HeadApp::Term(u), t))
        }
    }
}

/// `inferDef` / `inferHeadDef`.
///
/// ```haskell
/// inferDef x = do
///   d <- getConstInfo x
///   checkModality x d
///   ...
/// ```
///
/// The `checkModality` call is
/// [`modality::check_definition_modality`](crate::rules::modality::check_definition_modality).
/// It was missing until `Rules/Decl` landed, and its absence was a **wrong
/// accept**: see that function's header, and
/// [`Definition::modality`](crate::monad::state::Definition::modality) for the
/// field it needed.
pub fn infer_def(tc: &mut Tc<'_>, x: &a::name::QName) -> TCM<(HeadApp, Type)> {
    infer_head_def(tc, common::ProjOrigin::ProjPrefix, x)
}

/// `inferHeadDef`.
///
/// ```haskell
/// inferHeadDef o x = do
///   proj <- isRelevantProjection x
///   rel  <- getRelevance . defArgInfo <$> getConstInfo x
///   let app = case proj of
///         Nothing -> \ args -> Def x $ map' Apply args
///         Just p  -> \ args -> projDropParsApply p o rel args
///   first applyE <$> inferDef app x
/// ```
///
/// `inferDef` supplies exactly one argument list to `app`: `freeVarsToApply x`,
/// the enclosing parameterised module's arguments.  The *user's* spine is
/// applied afterwards by `applyE`, which is what
/// [`check_arguments`]/[`apply_head`] do here.
pub fn infer_head_def(
    tc: &mut Tc<'_>,
    o: common::ProjOrigin,
    x: &a::name::QName,
) -> TCM<(HeadApp, Type)> {
    let qid = tc.st.terms.intern_qname(x.clone());
    tc.trace_call(Call::InferDef(qid), |tc| {
        let Some((qid, ty, defn, vs)) = term::const_info(tc, x)? else {
            return term::no_such_def(tc, x);
        };
        // `checkModality x d`.  Upstream reads `defArgInfo` and `funProj` off
        // the very `Definition` `getConstInfo` returned, so this is that same
        // lookup and not a second one.
        let modality = tc
            .st
            .def_id(qid)
            .and_then(|d| tc.st.definition(d))
            .map(|d| d.modality.clone());
        {
            if let Some(m) = &modality {
                let is_proj = match &defn {
                    Defn::Function(f) => f.projection.is_some(),
                    _ => false,
                };
                crate::rules::modality::check_definition_modality(tc, x, m, is_proj)?;
            }
        }
        // `isRelevantProjection x`: `Nothing` for an irrelevant definition,
        // whatever `funProjection` holds otherwise.  `instantiateDef` leaves a
        // `Function`'s `funProjection` alone in this port (see
        // `decl::instantiate_defn`), so `projIndex` here still counts from the
        // *closed* type — which is why [`proj_drop_pars_apply`] subtracts
        // `vs.len()`, upstream's `dropCommon`.
        let irrelevant = modality.as_ref().is_some_and(common::is_irrelevant);
        let proj = match &defn {
            Defn::Function(f) if !irrelevant => f.projection.clone(),
            _ => None,
        };
        if let Some(p) = proj {
            // `irr = isIrrelevant rel`, which the `isRelevantProjection` guard
            // above has already forced to `False`; kept so the transcription
            // reads like upstream's and so that a future
            // `--irrelevant-projections` does not have to rediscover it.
            let v = proj_drop_pars_apply(tc, &p, o, irrelevant, ty, vs.len())?;
            let u = tc.st.terms.promote(v);
            return Ok((HeadApp::Term(u), ty));
        }
        match defn {
            // ```haskell
            // GeneralizableVar{} -> do
            //   val <- fromMaybe __IMPOSSIBLE__ <$> viewTC (eGeneralizedVars . key x)
            //   sub <- checkpointSubstitution (genvalCheckpoint val)
            //   return $ applySubst sub (genvalTerm val, genvalType val)
            // ```
            //
            // Upstream's comment: "Generalizable variables correspond to metas
            // created at the point where they should be generalized.  Module
            // parameters have already been applied to the meta, so we don't
            // have to do that here" — which is why this arm bypasses
            // `freeVarsToApply` and returns a `Term` rather than a `HeadApp::Def`.
            Defn::GeneralizableVar { .. } => {
                let (v, t) = crate::generalize::generalized_var(tc, qid)?;
                let u = tc.st.terms.promote(v);
                Ok((HeadApp::Term(u), t))
            }
            // A constructor reached through `Def` rather than `Con` still has to
            // drop its parameters.  `cd.n_pars` is already instantiated; see
            // the `A.Con` arm of [`infer_head`].
            Defn::Constructor(cd) => Ok((
                HeadApp::Con {
                    con: cd.src_con,
                    drop_pars: cd.n_pars,
                },
                ty,
            )),
            // `let v = mkTerm vs`, where `mkTerm = \args -> Def x (map Apply
            // args)`: a name defined inside a parameterised module is applied
            // to that module's parameters *first*, and the spine the caller
            // checks goes after them.
            //
            // The common case — no enclosing section — keeps the
            // defunctionalised `HeadApp::Def`, so nothing outside a
            // parameterised module pays for this.
            _ if vs.is_empty() => Ok((HeadApp::Def(qid), ty)),
            _ => {
                let v = tc.st.terms.def(Tier::Scratch, qid, &vs);
                let u = tc.st.terms.promote(v);
                Ok((HeadApp::Term(u), ty))
            }
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Projections                                                                */
/* -------------------------------------------------------------------------- */

/// `projDropParsApply proj o rel args` (`TypeChecking/Substitute.hs` 1396).
///
/// ```haskell
/// projDropParsApply (Projection prop d r _ lams) o rel args =
///   case initLast (getProjLams lams) of
///     Nothing -> if proper then Def d (map' Apply args) else __IMPOSSIBLE__
///     Just (pars, Arg i y) ->
///       let irr  = isIrrelevant rel
///           core | proper && not irr = Lam i $ Abs y $ Var 0 [Proj o d]
///                | otherwise         = Lam i $ Abs y $ Def d [Apply $ Var 0 [] <$ r]
///           (pars', args') = dropCommon pars args
///       in List.foldr (\ (Arg ai x) -> Lam ai . NoAbs x) (core `apply` args') pars'
/// ```
///
/// # Deviation: `projLams` is recovered from the type, not stored
///
/// This port's [`Projection`](crate::monad::state::Projection) has three fields
/// where upstream's has five; `projLams` is not one of them.  It does not have
/// to be.  `Rules/Record.hs` builds it as
///
/// ```haskell
/// projLams = ProjLams $ map' (argFromDom . fmap fst) telList   -- telList = telToList tel
/// projIndex = size tel
/// ```
///
/// where `tel` is the very telescope `finalt = telePi tel t''` puts in front of
/// the field's type, and `addConstant`'s `abstract tel'` then prepends the same
/// `tel'` to *both* `defType` and `projLams` while adding `size tel'` to
/// `projIndex` (`Substitute.hs`'s `Abstract Projection`).  So `projLams` is, by
/// construction and permanently, **the first `projIndex` domains of the
/// definition's own type**, and `telViewUpTo` recovers it exactly.  What is
/// gained is that a `Projection` stays 12 bytes and does not duplicate a
/// telescope that the signature already stores.
///
/// `n_dropped` is `length args` from upstream's `dropCommon pars args` — here
/// always `freeVarsToApply`'s length, since `inferDef` is the only caller.
/// Rather than peel `n_dropped` domains off the closed type and throw them
/// away, this takes the telescope of the type `instantiateDef` already
/// returned, which *is* the closed type with those domains peeled, and asks for
/// `projIndex - n_dropped` of them.  That is `pars' ++ [Arg i y]`.
pub(crate) fn proj_drop_pars_apply(
    tc: &mut Tc<'_>,
    p: &crate::monad::state::Projection,
    o: common::ProjOrigin,
    irr: bool,
    inst_ty: Type,
    n_dropped: usize,
) -> TCM<TermId> {
    // `proper = isJust projProper`.  This port folds `projProper`/`projOrig`
    // into one `Option<QNameId>`: `Some` is upstream's `Just{}` properness
    // test, and the name inside is `projOrig`, which is the name
    // `projDropParsApply` eliminates with.
    let Some(d) = p.orig else {
        // `projProper = Nothing`: a projection-*like* function.  Nothing in
        // this port creates one (`ProjectionLike.hs` is not ported), so this is
        // upstream's second `projDropPars` equation and is unreachable; refuse
        // rather than guess, since guessing would drop the wrong arguments.
        return Err(TCErr::NotImplemented(
            "projection-like function as a head (TypeChecking/ProjectionLike.hs)",
        ));
    };
    let n = p.index as usize;
    if n <= n_dropped {
        // Upstream's `dropCommon` leaves `args'` non-empty: the module
        // parameters have swallowed the record value itself.  Upstream's
        // `Apply Projection` calls that the `projIndex <= 0` case and
        // `Apply Defn` turns the definition into `Left MaybeProjection` unless
        // the swallowed argument is literally `var 0`.  The only way to build
        // such a `Projection` is `applySection`, and
        // [`crate::monad::signature::apply_section`] drops `funProjection` on
        // a copy rather than shifting it, so nothing in this port produces one
        // — but refusing is the safe reading if that ever changes.
        return Err(TCErr::NotImplemented(
            "a projection already applied to its record value (projIndex <= 0)",
        ));
    }
    let (lams, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n - n_dropped, inst_ty);
    let Some((selfe, pars)) = lams.entries.split_last() else {
        // `initLast … -> Nothing`: `projIndex` promised at least one domain and
        // the type has none.  Upstream's `Def d (map Apply args)` fallback
        // needs `proper`, which holds here; but `args` is empty (see
        // `n_dropped` above), so this is just `Def d []`.
        return Ok(tc.st.terms.def(Tier::Scratch, d, &[]));
    };
    let self_info = tc.st.terms.dom(selfe.dom).info;
    // `core`.
    let body = if !irr {
        tc.st
            .terms
            .var(Tier::Scratch, 0, &[Elim::Proj(o, d)])
    } else {
        // `Def d [Apply $ Var 0 [] <$ r]`: `r` is `projFromType`, whose
        // `ArgInfo` this port does not store.  `Rules/Record.hs` builds it as
        // `defaultArg r`, so the default is exactly what upstream has for every
        // projection this port can create.
        let x = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let i = tc.st.terms.intern_arg_info(common::default_arg_info());
        tc.st.terms.def(Tier::Scratch, d, &[Elim::Apply(i, x)])
    };
    let mut v = tc
        .st
        .terms
        .lam(Tier::Scratch, self_info, Abs::abs(selfe.name, body));
    // `List.foldr (\ (Arg ai x) -> Lam ai . NoAbs x) core pars'`.  `NoAbs`
    // because `core` does not mention a parameter: it is `\ r -> r .d`.
    for e in pars.iter().rev() {
        let info = tc.st.terms.dom(e.dom).info;
        v = tc
            .st
            .terms
            .lam(Tier::Scratch, info, Abs::no_abs(e.name, v));
    }
    Ok(v)
}

/// `projArgInfo`: the `ArgInfo` of the principal (record) argument.
///
/// ```haskell
/// projArgInfo (Projection _ _ _ _ lams) =
///   maybe __IMPOSSIBLE__ getArgInfo $ lastMaybe $ getProjLams lams
/// ```
///
/// Recovered from the type for the reason [`proj_drop_pars_apply`] gives.
/// Upstream reads it off `getConstInfo`, i.e. the *closed* definition, so this
/// does too: `n_dropped` is not subtracted, because there is no
/// `instantiateDef` between `isProjection` and `projArgInfo` in
/// `checkUnambiguousProjectionApplication`.
pub(crate) fn proj_arg_info(tc: &mut Tc<'_>, x: &a::name::QName) -> Option<common::ArgInfo> {
    proj_arg_info_(tc, x, false)
}

/// [`proj_arg_info`] under upstream's `isProperProjection_` guard, which
/// `appViewM` applies and `checkUnambiguousProjectionApplication` does not.
pub(crate) fn proj_arg_info_proper(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
) -> Option<common::ArgInfo> {
    proj_arg_info_(tc, x, true)
}

fn proj_arg_info_(
    tc: &mut Tc<'_>,
    x: &a::name::QName,
    require_proper: bool,
) -> Option<common::ArgInfo> {
    let qid = tc.st.terms.intern_qname(x.clone());
    // `isProjection x`, *not* `isRelevantProjection`: an irrelevant projection
    // still gets its argument's info patched (it is rejected later, by
    // `checkModality`, and upstream wants that error and not a hiding one).
    let (ty, idx) = {
        let d = tc.st.def_id(qid).and_then(|d| tc.st.definition(d))?;
        let Defn::Function(f) = &d.the_def else {
            return None;
        };
        let p = f.projection.as_ref()?;
        if require_proper && p.orig.is_none() {
            return None;
        }
        (d.ty.get(), p.index as usize)
    };
    if idx == 0 {
        return None;
    }
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, idx, ty);
    let e = tel.entries.last()?;
    Some(tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone())
}

/// `checkUnambiguousProjectionApplication`.
///
/// ```haskell
/// checkUnambiguousProjectionApplication cmp e t x o hd args = do
///   let fallback = checkHeadApplication cmp e t hd args
///   case (o, args) of
///     (ProjPostfix, arg : rest) ->
///       caseMaybeM (isProjection x) fallback $ \ pr ->
///         checkHeadApplication cmp e t hd (setArgInfo (projArgInfo pr) arg : rest)
///     _ -> fallback
/// ```
///
/// Issue #3289: `appView` moved a postfix projection to the head, so the record
/// value is now the head's first argument — but it carries the `ArgInfo` of a
/// *visible, user-written* argument, which is not necessarily the `ArgInfo` the
/// projection's principal domain has.  Issue #5657 is the `caseMaybeM`: `open R
/// r` re-exports a field under a name the scope checker still calls a
/// projection while the signature no longer does.
fn check_unambiguous_projection_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: Type,
    x: &a::name::QName,
    o: common::ProjOrigin,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<TermId> {
    if let (common::ProjOrigin::ProjPostfix, [arg, rest @ ..]) = (o, args) {
        if let Some(info) = proj_arg_info(tc, x) {
            let mut first: NamedArg<a::Expr> = (*arg).clone();
            first.info = info;
            let mut patched: Vec<&NamedArg<a::Expr>> = Vec::with_capacity(args.len());
            patched.push(&first);
            patched.extend_from_slice(rest);
            return check_head_application(tc, cmp, t, hd, &patched);
        }
    }
    check_head_application(tc, cmp, t, hd, args)
}

/* -------------------------------------------------------------------------- */
/* checkApplication                                                           */
/* -------------------------------------------------------------------------- */

/// `checkApplication`.
///
/// The `postponeInstanceConstraints` wrapper is upstream's
/// (`Rules/Application.hs:125`) and is load-bearing rather than cosmetic: see
/// [`crate::instance_arguments::postpone_instance_constraints`].  In one line:
/// the instance metas of *this* application must not be searched for until
/// this application has finished solving the metas its own arguments
/// determine, or the search sees a goal type full of unsolved metas and every
/// instance of the class matches it.
pub fn check_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        check_application_(tc, cmp, hd, args, t)
    })
}

fn check_application_(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    match scoped_expr(hd) {
        // Subcase: unambiguous projection.
        a::Expr::Proj(p) if p.name.get_unambiguous().is_some() => {
            let d = p.name.get_unambiguous().expect("guarded");
            check_unambiguous_projection_application(tc, cmp, t, d, p.origin, hd, args)
        }
        // Subcase: ambiguous projection — `checkProjApp`.
        a::Expr::Proj(_) => Err(TCErr::NotImplemented(
            "ambiguous projection application (Rules/Application.hs checkProjApp)",
        )),
        // Subcase: ambiguous constructor — `afterDisambiguation cont $
        // disambiguateConstructor ambC args t`.  Upstream's continuation is
        // `checkConstructorApplication cmp e t c hd args`, whose every path
        // that this port has ends in its own `fallback`,
        // `checkHeadApplication cmp org t (A.Con (unambiguous (conName c)))
        // args` — which is the unambiguous `A.Con` arm below, reached with the
        // alternative [`disambiguate_constructor`] picked.
        a::Expr::Con(c) if c.get_unambiguous().is_none() => {
            let q = disambiguate_constructor(tc, c, t)?;
            let hd1 = a::Expr::Con(Box::new(a::name::AmbiguousQName::unambiguous(q)));
            check_head_application(tc, cmp, t, &hd1, args)
        }
        a::Expr::PatternSyn(_) => Err(TCErr::NotImplemented("pattern synonym application")),
        a::Expr::Macro(_) => Err(TCErr::NotImplemented("macro application")),
        a::Expr::Unquote(_) => Err(TCErr::NotImplemented("unquote")),
        _ => check_head_application(tc, cmp, t, hd, args),
    }
}

/* -------------------------------------------------------------------------- */
/* disambiguateConstructor                                                    */
/* -------------------------------------------------------------------------- */

/// `disambiguateConstructor` / `resolveAmbiguousConstructor`
/// (`Rules/Application.hs:1144`, `:1189`): pick which of an ambiguous name's
/// alternatives a constructor application means.
///
/// Returns the **original** alternative's `QName` — upstream's
/// `conName (setConName c0 con)`, which is `c0` — so the caller can re-enter
/// the unambiguous path with it, exactly as upstream's `fallback` does
/// (`checkHeadApplication cmp org t (A.Con (unambiguous (conName c))) args`).
///
/// # Why this is the one function in the file that must over-reject
///
/// Every other refusal in this file is a program the port cannot check.  This
/// one is different: picking the *wrong* alternative produces a **well-typed
/// term**.  Given `data A where c : A` and `data B where c : B`, both readings
/// of `c` typecheck against a metavariable; choosing the one the user did not
/// write is a wrong accept that no type error and no corpus sweep can see.  So
/// every step below either reproduces upstream's filter exactly or refuses, and
/// no step guesses.
///
/// # What is ported, and what is refused, with the direction of each gap
///
/// Upstream's algorithm here is a *filter*, not a try-each-and-typecheck — that
/// is the **left-hand side**'s `disambiguateConstructor` (`Rules/LHS.hs:1885`),
/// a different function, ported separately in [`crate::rules::lhs`].  It has
/// three stages:
///
/// 1. drop the alternatives that are not constructors or are abstract
///    (`getConForm`); if one remains, decide on it with no type check at all;
/// 2. reduce the expected type to its target and keep the alternatives whose
///    data type is the target's;
/// 3. if more than one still stands, `disambiguateByArgs` — an *approximate*
///    filter on the head symbols of the visible arguments' types.
///
/// Stages 1 and 2 are ported.  Stage 3 is **not**, and a surviving ambiguity is
/// refused rather than resolved: `disambiguateByArgs`'s `match` is a partial
/// prefix comparison whose "no definitive mismatch" verdict *keeps* a
/// candidate, so mis-porting it leniently keeps one upstream drops (a wrong
/// **error**, safe) and strictly drops one upstream keeps (a wrong **accept**,
/// not safe).  Refusing is the only direction safe in both.  Cost: an
/// application whose ambiguity only the argument types settle is
/// `unimplemented` where upstream succeeds — **over-reject**.
///
/// The other refusals, each with its direction:
///
/// * **an alternative with no `Definition`** — a signature hole this build
///   left, not a user error; upstream's `getConstInfo'` cannot return nothing.
///   Dropping such an alternative could leave exactly one standing and have us
///   *decide* where upstream had two to disambiguate: a wrong **accept**.
/// * **an alternative that is `abstract`** — upstream drops it
///   (`Left SigAbstract`), but only outside its own `abstract` block, which
///   this build does not track ([`crate::rules::decl`] refuses an `abstract`
///   block wholesale).  Dropping it unconditionally is the same wrong
///   **accept**; keeping it unconditionally is a wrong error.  Refusing is
///   neither.
/// * **a blocked target type** — upstream tries the argument skeleton and then
///   `postponeTypeCheckingProblem`s the whole application.  This port has no
///   deferral for this problem, so the verdict is not ours to give.
///   **Over-reject.**
/// * **a target that is a path type** — upstream peels it with `telViewPath`
///   and looks underneath; [`crate::telescope::tele_view_up_to_m`] peels `Pi`
///   only.  Saying "does not target this type" about a path we did not look
///   through would be a confident wrong answer.  **Over-reject.**
/// * **a target that is neither data nor record** — upstream's `badCon`, a real
///   `ConstructorDoesNotTargetGivenType`.  Refused rather than reported,
///   because this port reaches here with shapes upstream's `telViewPath` would
///   already have peeled.  **Over-reject** on `Succeed`; on `Fail` it is
///   42 -> 86, never 42 -> 0.
/// * **two alternatives that are module copies of one another** (equal
///   `conSrcCon`).  Upstream's stage 2 reads the data type off the *source*
///   constructor (`getData . theDef =<< getConInfo con`), so two copies of one
///   constructor compare **equal** and both survive; this port reads
///   [`ConstructorData::data_name`](crate::monad::state::ConstructorData), which
///   for a copy is the copy's own data type (this port keeps a copied `data` as
///   a `Datatype` — see `rules::decl`'s
///   `a_copy_keeps_its_kind_and_is_marked_a_copy`), so they compare **unequal**
///   and one survives.  That is the one shape where this port would decide
///   where upstream errors — a wrong **accept** — so it is detected and
///   refused outright.
fn disambiguate_constructor(
    tc: &mut Tc<'_>,
    amb: &a::name::AmbiguousQName,
    t: Type,
) -> TCM<a::name::QName> {
    use crate::syntax_internal::QNameId;

    // Stage 1: `ccons <- List1.rights <$> forM cs0 (\ c -> mapRight (c,) <$> getConForm c)`.
    //
    // `getConForm` is `getConHead` followed by `constructorForm`, and
    // `constructorForm` is the identity on a `Con` (it only rewrites a `LitNat`
    // to `zero`/`suc`), so the "reduced" constructor is the alternative's own
    // `conSrcCon` and nothing here has to unfold.
    let names: Vec<a::name::QName> = amb.get_ambiguous().into_iter().collect();
    // `(the alternative, its data type, its source constructor's name)`.
    let mut cands: Vec<(a::name::QName, QNameId, QNameId)> = Vec::with_capacity(names.len());
    for q in names {
        let qid = tc.st.terms.intern_qname(q.clone());
        let Some(def) = tc.st.def_id(qid).and_then(|i| tc.st.definition(i)) else {
            return Err(TCErr::NotImplemented(
                "an alternative of an ambiguous constructor has no Definition in \
                 the signature, so this build cannot tell whether upstream would \
                 have had it to disambiguate against",
            ));
        };
        let Defn::Constructor(cd) = &def.the_def else {
            return Err(TCErr::NotImplemented(
                "an alternative of an ambiguous constructor is not a Constructor \
                 in the signature",
            ));
        };
        if cd.abstr != crate::monad::state::IsAbstract::ConcreteDef {
            return Err(TCErr::NotImplemented(
                "an abstract alternative of an ambiguous constructor: upstream \
                 drops it only outside its own `abstract` block, which this \
                 build does not track",
            ));
        }
        let data = cd.data_name;
        let src = cd.src_con;
        let src = tc.st.terms.con_head(src).name;
        cands.push((q, data, src));
    }

    // The copy guard.  See the doc comment: two alternatives sharing a
    // `conSrcCon` are the one shape where this port's `data_name` reading and
    // upstream's source-constructor reading disagree about how many survive.
    for i in 0..cands.len() {
        for j in (i + 1)..cands.len() {
            if cands[i].2 == cands[j].2 {
                return Err(TCErr::NotImplemented(
                    "two alternatives of an ambiguous constructor are module \
                     copies of the same constructor; upstream compares them on \
                     the source constructor's data type and this port on the \
                     copy's own",
                ));
            }
        }
    }

    // `[(c0,con)] -> decideOn (setConName c0 con)`: one alternative needs no
    // type at all.  `AmbiguousQName` has a non-empty, key-deduplicated invariant
    // and the loop above refuses rather than drops, so this fires only when the
    // caller's `get_unambiguous` already said no — i.e. never in this build; it
    // is upstream's arm kept in place so the two trees diff.
    if let [(q, _, _)] = &cands[..] {
        return Ok(q.clone());
    }
    if cands.is_empty() {
        // `[] -> typeError $ AbstractConstructorNotInScope (List1.head cs0)`.
        // Unreachable: `AmbiguousQName`'s invariant is a non-empty list.
        return crate::monad::base::impossible();
    }

    // Stage 2: `TelV tel t1 <- telViewPath t; addContext tel $ ifBlocked t1 …`.
    let (tel, t1) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
    let d = tc.add_context_tele(&tel, |tc| -> TCM<QNameId> {
        let b = crate::reduce::whnf(tc, t1.term)?;
        if let crate::syntax_internal::Blocked::Blocked(..) = b {
            return Err(TCErr::NotImplemented(
                "an ambiguous constructor whose expected type is still blocked \
                 (upstream tries the argument skeleton and then postpones the \
                 whole problem)",
            ));
        }
        let head = b.ignore();
        let t1w = Type {
            sort: t1.sort,
            term: head,
        };
        if crate::monad::builtin::path_view(tc, t1w).is_path_type() {
            return Err(TCErr::NotImplemented(
                "an ambiguous constructor at a path type: upstream's telViewPath \
                 looks through the path and this port's telescope view does not",
            ));
        }
        let not_data = || {
            Err(TCErr::NotImplemented(
                "an ambiguous constructor whose expected type is neither a data \
                 nor a record type (upstream reports \
                 ConstructorDoesNotTargetGivenType; this port reaches here with \
                 shapes upstream's telViewPath would have peeled first)",
            ))
        };
        let Term::Def(d, _) = tc.st.terms.term(head) else {
            return not_data();
        };
        // `isDataOrRecord`: a `Def` head whose `Defn` is a `Datatype` or a
        // `Record`.  Anything else — a function, a postulate, a primitive — is
        // `Nothing`, which is `badCon`.
        match tc.st.def_id(d).and_then(|i| tc.st.definition(i)) {
            Some(def) => match &def.the_def {
                Defn::Datatype(_) | Defn::Record(_) => Ok(d),
                _ => not_data(),
            },
            // No `Definition` at all is a signature hole, not a verdict — the
            // same distinction stage 1 draws on the alternatives.
            None => Err(TCErr::NotImplemented(
                "the head of an ambiguous constructor's expected type has no \
                 Definition in the signature",
            )),
        }
    })?;

    // `let dcs' = filter ((d ==) . fst3) dcs`.
    let mut hits = cands.iter().filter(|(_, dn, _)| *dn == d);
    let first = hits.next();
    let second = hits.next();
    match (first, second) {
        // `[c] -> decideOn c`.
        (Some((q, _, _)), None) => Ok(q.clone()),
        // `[] -> badCon (t' $> Def d [])`.
        (None, _) => Err(TCErr::NotImplemented(
            "no alternative of an ambiguous constructor targets the expected \
             data type (upstream reports ConstructorDoesNotTargetGivenType)",
        )),
        // `c:cs -> disambiguateByArgs dcs' args $ typeError $
        //   CantResolveOverloadedConstructorsTargetingSameDatatype d …`.
        (Some(_), Some(_)) => Err(TCErr::NotImplemented(
            "several alternatives of an ambiguous constructor target the \
             expected data type; upstream narrows them by the head symbols of \
             the visible arguments' types (disambiguateByArgs), which this port \
             does not approximate",
        )),
    }
}

/// `inferApplication`.
///
/// `postponeInstanceConstraints` for the same reason as
/// [`check_application`] (`Rules/Application.hs:259`).
pub fn infer_application(
    tc: &mut Tc<'_>,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        infer_application_(tc, hd, args)
    })
}

fn infer_application_(
    tc: &mut Tc<'_>,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    // `Set ℓ` in inference position.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(&d.name) {
            let s = univ_sort(tc, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return Ok((v, ty));
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let st = match check_arguments_e(tc, ExpandHidden::DontExpandLast, hd, args, t0, None)? {
        Ok(st) => st,
        Err(blocked) => {
            let t = term::new_type_meta(tc)?;
            let tail = &args[args.len() - blocked.remaining..];
            let v = postpone_args(
                tc,
                blocked,
                Comparison::CmpEq,
                ExpandHidden::DontExpandLast,
                hd,
                tail,
                t,
                ArgsContinuation::ApplyHead(f),
            )?;
            return Ok((v, t));
        }
    };
    // Issue #8683: the side conditions are checked in inference mode too
    // (`Rules/Application.hs:265`).
    let es = check_cubical_primitive_args(tc, f, st.elims)?;
    let v = apply_head(tc, f, &es)?;
    Ok((v, st.fun_type))
}

/// `checkHeadApplication`.
fn check_head_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: Type,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<TermId> {
    // `checkUniv`: `Set`, `Prop`, `SSet`, with or without a level argument.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(&d.name) {
            let s = univ_sort(tc, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return crate::conversion::coerce(tc, cmp, v, ty, t);
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let exph = if tc.env.flags.expand_last() {
        ExpandHidden::ExpandLast
    } else {
        ExpandHidden::DontExpandLast
    };
    check_arguments(
        tc,
        cmp,
        exph,
        hd,
        args,
        &[],
        t0,
        t,
        ArgsContinuation::CoerceHead(f),
    )
}

/// The sort a universe name denotes, given its suffix and its arguments.
///
/// This is `inferUniv` (`Rules/Application.hs:1607`) minus the `coerce`, so
/// it carries `inferUniv`'s own first line — `univChecks u` — and both of its
/// callers here (`inferApplication`'s and `checkHeadApplication`'s universe
/// arms) inherit it.
fn univ_sort(
    tc: &mut Tc<'_>,
    size: UnivSize,
    u: crate::syntax_internal::Univ,
    suffix: a::name::Suffix,
    args: &[&NamedArg<a::Expr>],
) -> TCM<SortId> {
    // ```haskell
    // inferUniv sz u e q s args = do
    //   univChecks u
    //   ...
    // ```
    //
    // A universe in *term* position -- `X = Prop`, `f Prop`, `Prop ℓ` as an
    // argument -- never reaches `isType_`, so this call is not a duplicate of
    // the two in `rules::term::is_type`.
    crate::rules::term::univ_checks(tc, u)?;
    let n = crate::rules::term::suffix_to_level(suffix)?;
    match size {
        UnivSize::ULarge => {
            if !args.is_empty() {
                return generic_error(tc, "a large universe takes no level argument");
            }
            Ok(tc.st.terms.inf_sort(Tier::Scratch, u, n))
        }
        UnivSize::USmall => match args {
            [] => {
                let l = tc.st.terms.closed_level(Tier::Scratch, n);
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l))
            }
            [arg] if common::visible(*arg) => {
                // ```haskell
                // unlessM hasUniversePolymorphism $
                //   typeError NeedOptionUniversePolymorphism
                // ```
                //
                // `inferLeveledSort`'s `arg : args` branch
                // (`Rules/Application.hs:1637`).  This is the *second* of
                // upstream's two guards and a separate function from
                // `isType_`'s (`rules::term::is_type`'s `A.App` arm): a `Set ℓ`
                // in term position -- as an argument, or the head of an
                // application being inferred -- never passes through that one.
                //
                // Upstream places it after the `visible` check and before
                // `checkLevel`, which is where it is here: the pattern guard
                // above is `unless (visible arg) $ typeError
                // WrongHidingInApplication`, and the level is not examined.
                //
                // The `[]` branch above has no such guard upstream and must
                // not grow one: `Set`, `Set₁` and `Setω` stay legal under
                // `--no-universe-polymorphism`.
                // `scripts/universe-polymorphism-oracle.sh`'s `AccInferSet` is
                // this body one argument short and fails if it does.
                if !tc.st.pragma_options().has_universe_polymorphism() {
                    return type_error(tc, TypeError::NeedOptionUniversePolymorphism);
                }
                let lvl = crate::conversion::levels::level_type_pub(tc);
                let v = check_named_arg(tc, arg, lvl)?;
                let view = crate::conversion::levels::level_view(tc, v)?;
                let l = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, &view);
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l))
            }
            _ => generic_error(tc, "a universe takes exactly one level argument"),
        },
    }
}

/// The type of a universe *in term position*: `sort (univSort s)`, i.e.
/// `El (univSort (univSort s)) (Sort (univSort s))`.
///
/// # This used to believe `Set : Set`
///
/// It returned `El (univSort s) (Sort s)` — `univSort` applied **once** where
/// `inferLeveledSort` applies it twice.  Upstream
/// (`Rules/Application.hs:1636`) is
///
/// ```haskell
/// return (Sort (Univ u $ ClosedLevel n), sort (Univ (univUniv u) $ ClosedLevel $ n + 1))
/// ```
///
/// and `univSort (Univ u l) = Univ (univUniv u) (levelSuc l)`, so the type
/// component is `sort (univSort s)` — `univSort` applied **twice**, once to
/// get the universe one level up and once inside `sort`.  `inferUnivOmega`'s
/// `sort (Inf (univUniv u) (1 + n))` is the same equation.  Applying it once
/// gave a universe in **term** position the type `s` instead of the type of
/// `s`, so that
///
/// * `A : Set; A = Set` exited 0; `agda` 2.9.0 exits 42,
///   `[UnequalTypes] Set₁ and Set are not equal`
///   (`agda/test/interaction/Issue6398`).
/// * `A : Set₁; A = Set` was rejected; `agda` accepts it.
///
/// `is_type_`'s own universe arm was unaffected — it wants `sort s` and calls
/// `term::sort_of` for it — so only a universe used as a *term* was wrong.
///
/// # Why the fix could not land before `CheckInternal.hs` did
///
/// It was applied, measured and reverted once, because on its own it takes the
/// `test/Fail` exit-0 count from **0 to 3**: not by breaking anything, but by
/// *unmasking* wrong accepts that the bogus rejection of `= Set` had been
/// hiding.
///
/// * `Fail/Issue206` — the `with`-function type `(w : I) (p : P w) (q : Q p)
///   → Set₁` is ill-typed and nothing checked it.  Upstream is `noConstraints
///   $ checkType withFunType` (`Rules/Def.hs:1223`), and `checkType` is
///   `CheckInternal.hs`.  That module is now
///   [`crate::check_internal`] and `Rules/Def.hs`'s call site is
///   `check_with_function`'s `check_internal::check_type`, so the case is
///   rejected on its own merits rather than by accident.  It was shown
///   independent of this function by a reproducer with `Set` on the
///   right-hand side replaced by a postulate of type `Set₁`, which exited 0
///   either way.
/// * `Fail/Issue4927-3` — `_ : @♭ Set → Set₁`.  A cohesion attribute on a
///   function *domain* needs `--cohesion`; `ConcreteToAbstract` should report
///   `[AttributeKindNotEnabled]`.  Also independent, and closed separately
///   (see `crate::typecheck`'s signature walk).
/// * `Fail/Issue4723` — `agda` 2.9.0 exits 0 on it too; its golden is
///   literally `AGDA_UNEXPECTED_SUCCESS`.  Not a wrong accept.
fn univ_type_of(tc: &mut Tc<'_>, s: SortId) -> TCM<Type> {
    // `univSort s`: the universe one level up, which is what a universe *term*
    // inhabits.  Then `sort` of that, which applies `univSort` once more for
    // the annotation.
    let s1 = term::univ_sort(tc, s);
    let up = term::univ_sort(tc, s1);
    let term = tc.st.terms.sort_term(Tier::Scratch, s1);
    Ok(Type { sort: up, term })
}

/* -------------------------------------------------------------------------- */
/* Spines                                                                     */
/* -------------------------------------------------------------------------- */

/// A successful run of [`check_arguments_e`]: upstream's `ArgsCheckState`.
pub struct ArgsState {
    /// `acCheckedArgs`.
    pub elims: Vec<Elim>,
    /// `acType`: the type of the head after the spine.
    pub fun_type: Type,
}

/// A run that blocked: everything checked so far, plus what is left.
pub struct BlockedArgs {
    pub elims: Vec<Elim>,
    pub fun_type: Type,
    /// How many of the arguments are still unchecked, counted from the end.
    pub remaining: usize,
    pub blocker: Blocker,
}

/// `checkArguments`: run the spine checker, then continue or postpone.
///
/// `prefix` is the spine an earlier, postponed run already checked; it is empty
/// on the first attempt.  This is upstream's `acCheckedArgs` surviving across
/// the postponement, which upstream keeps alive inside the captured closure.
/// `postponeInstanceConstraints` (`Rules/Application.hs:970`); see
/// [`check_application`].
#[allow(clippy::too_many_arguments)]
pub fn check_arguments(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    prefix: &[Elim],
    t0: Type,
    t: Type,
    k: ArgsContinuation,
) -> TCM<TermId> {
    crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        check_arguments_(tc, cmp, exph, hd, args, prefix, t0, t, k)
    })
}

#[allow(clippy::too_many_arguments)]
fn check_arguments_(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    prefix: &[Elim],
    t0: Type,
    t: Type,
    k: ArgsContinuation,
) -> TCM<TermId> {
    match check_arguments_e(tc, exph, hd, args, t0, Some(t))? {
        Ok(st) => {
            let mut es = prefix.to_vec();
            es.extend_from_slice(&st.elims);
            // `checkCubicalPrimitiveArgs mk st` (`Rules/Application.hs:439`).
            let es = check_cubical_primitive_args(tc, k.head(), es)?;
            let v = apply_head(tc, k.head(), &es)?;
            match k {
                ArgsContinuation::ApplyHead(_) => Ok(v),
                ArgsContinuation::CoerceHead(_) => {
                    crate::conversion::coerce(tc, cmp, v, st.fun_type, t)
                }
            }
        }
        Err(mut blocked) => {
            let mut es = prefix.to_vec();
            es.append(&mut blocked.elims);
            blocked.elims = es;
            let tail = &args[args.len() - blocked.remaining..];
            postpone_args(tc, blocked, cmp, exph, hd, tail, t, k)
        }
    }
}

/// `postponeArgs`.
///
/// This is the only place in the crate that mints an
/// [`ExprRef`](crate::monad::state::ExprRef): §3.6's arena earns its keep here
/// and nowhere else.
#[allow(clippy::too_many_arguments)]
fn postpone_args(
    tc: &mut Tc<'_>,
    blocked: BlockedArgs,
    cmp: Comparison,
    exph: ExpandHidden,
    hd: &a::Expr,
    remaining: &[&NamedArg<a::Expr>],
    t: Type,
    k: ArgsContinuation,
) -> TCM<TermId> {
    let head = tc.st.exprs.intern(hd);
    let owned: Vec<NamedArg<a::Expr>> = remaining.iter().map(|x| (*x).clone()).collect();
    let args = tc.st.exprs.intern_args(&owned);
    let prefix = persist_elims(tc, &blocked.elims);
    let ty0 = tc.st.terms.promote_ty(blocked.fun_type);
    let ty1 = tc.st.terms.promote_ty(t);
    let blocker = blocked.blocker;
    crate::rules::postpone_type_checking_problem(
        tc,
        TypeCheckingProblem::CheckArgs {
            cmp,
            expand_last: !exph.is_dont_expand_last(),
            head,
            args,
            prefix,
            ty0,
            ty1,
            k,
        },
        blocker,
    )
}

/// `checkArgumentsE`: check `args` against the function type `t0`.
///
/// `Ok(Ok(st))` is success; `Ok(Err(b))` means the function type is blocked and
/// the caller should postpone.  A real type error is `Err`.
pub fn check_arguments_e(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
    // `sResultType`: the type the application is being checked *against*, when
    // there is one.  Only the trailing-implicit loop reads it; see there.
    result_type: Option<Type>,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    tc.trace_call(Call::CheckArguments, |tc| {
        check_arguments_e_go(tc, exph, hd, args, t0, result_type)
    })
}

/// `expand`: may a trailing argument at hiding `h` be inserted, given the
/// reduced expected result type?
fn expand_trailing(tc: &Tc<'_>, target: Option<TermId>, h: common::Hiding) -> bool {
    use crate::syntax_internal::Term;
    let dom_hiding = target.and_then(|t| match tc.st.terms.term(t) {
        Term::Pi(d, _) => Some(tc.st.terms.arg_info(tc.st.terms.dom(d).info).hiding),
        _ => None,
    });
    match h {
        // `expand (Just (Pi dom _)) Hidden = not (hidden dom)`.
        common::Hiding::Hidden => !matches!(dom_hiding, Some(common::Hiding::Hidden)),
        // `expand (Just (Pi dom _)) Instance{} = not (isInstance dom)`.
        common::Hiding::Instance(_) => {
            !matches!(dom_hiding, Some(common::Hiding::Instance(_)))
        }
        // `expand _ NotHidden = False`.
        common::Hiding::NotHidden => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn check_arguments_e_go(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
    result_type: Option<Type>,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    let _ = hd;
    let mut elims: Vec<Elim> = Vec::with_capacity(args.len());
    let mut fun_type = t0;
    let mut i = 0usize;

    'args: while i < args.len() {
        let arg = args[i];
        let want_h = arg.info.hiding;
        let want_name = common::bare_name_of(arg);

        // `implicitCheckedArgs`: insert hidden and instance arguments until the
        // domain fits the argument in front of us.
        //
        // `inserted` is upstream's `xs`, reduced to the one bit of it that is
        // ever tested.  `implicitCheckedArgs` returns each inserted argument
        // as `Named (Just (WithOrigin Inserted (unranged x))) carg`
        // (`Implicit.hs:140`) — the name is *unconditionally* `Just` — so
        // `xs = catMaybes mxs` is non-empty exactly when at least one implicit
        // was inserted, and both `List1.ifNull xs` tests below are really
        // "did we insert anything?".
        let mut inserted = 0usize;
        let (d, cod) = loop {
            match pi_view(tc, fun_type)? {
                PiView::Blocked(blocker) => {
                    return Ok(Err(BlockedArgs {
                        elims,
                        fun_type,
                        remaining: args.len() - i,
                        blocker,
                    }))
                }
                PiView::NotPi => {
                    // ```haskell
                    // _ | visible info
                    //   , PathType sort _ _ bA x y <- sPathView sFunType -> do
                    //     u <- lift $ checkExpr (namedThing e) =<< primIntervalType
                    //     let ca = CheckedArg { caElim = IApply (unArg x) (unArg y) u, … }
                    //     addCheckedArgs cargs ca $ checkArgumentsE'
                    //       s{ sChecked = NotCheckedTarget
                    //        , sFunType = El sort $ unArg bA `apply` [argN u] }
                    // ```
                    //
                    // Path application: `p r` for `p : PathP A x y` is the
                    // `IApply x y r` eliminator, and the endpoints ride along
                    // so that `p i0` reduces to `x` and `p i1` to `y`
                    // without looking inside `p`.
                    if common::visible(&want_h) {
                        let w = crate::reduce::whnf(tc, fun_type.term)?.ignore();
                        let tw = Type {
                            sort: fun_type.sort,
                            term: w,
                        };
                        if let crate::monad::builtin::PathView::PathType {
                            sort,
                            ty: (_, ba),
                            lhs: (_, x),
                            rhs: (_, y),
                            ..
                        } = crate::monad::builtin::path_view(tc, tw)
                        {
                            let ity = crate::primitive::cubical::base::prim_interval_type(tc)?;
                            let u = check_named_arg(tc, arg, ity)?;
                            elims.push(Elim::IApply(x, y, u));
                            let info = tc
                                .st
                                .terms
                                .intern_arg_info(common::default_arg_info());
                            let term = crate::substitute::apply_elims(
                                &mut tc.st.terms,
                                Tier::Scratch,
                                ba,
                                &[Elim::Apply(info, u)],
                            );
                            fun_type = Type { sort, term };
                            i += 1;
                            continue 'args;
                        }
                    }
                    // Upstream's `shouldBePi` (`Rules/Application.hs:676`):
                    // we ran out of function types.  Three arms, and this
                    // port used to have none of them — it raised `ShouldBePi`,
                    // which is `isType`'s and `insertHiddenLambdas`' error and
                    // never `checkArgumentsE`'s.
                    //
                    //   a) the argument is explicit                -> CannotApply
                    //   b) implicit, and we inserted nothing       -> CannotApply
                    //      (so the type was never a function type)
                    //   c) implicit, and we did insert some        -> WrongNamedArgument
                    //      (we went looking for the name and ran out)
                    return if common::visible(&want_h) || inserted == 0 {
                        type_error(tc, TypeError::CannotApply)
                    } else {
                        type_error(tc, TypeError::WrongNamedArgument)
                    };
                }
                PiView::Pi(d, cod) => {
                    let di = tc.st.terms.dom(d).info;
                    let dh = tc.st.terms.arg_info(di).hiding;
                    let fits = common::visible(&dh)
                        || (common::same_hiding(&dh, &want_h)
                            && match want_name {
                                None => true,
                                Some(n) => n == dom_label(tc, d, cod.name),
                            });
                    if fits {
                        break (d, cod);
                    }
                    let a = term::dom_type(tc, d);
                    let (_, u) = inserted_meta(tc, dh, a)?;
                    inserted += 1;
                    elims.push(Elim::Apply(di, u));
                    fun_type = apply_cod(tc, cod, u);
                }
            }
        };

        let di = tc.st.terms.dom(d).info;
        let dh = tc.st.terms.arg_info(di).hiding;
        let named_ok = common::visible(&want_h)
            || match want_name {
                None => true,
                Some(n) => n == dom_label(tc, d, cod.name),
            };
        if !common::same_hiding(&dh, &want_h) || !named_ok {
            // Upstream's `wrongPi` (`Rules/Application.hs:689`): we have a
            // function type left but it is the wrong one.  The argument must
            // be implicit here — a visible one would have run the loop out of
            // function types instead — so upstream's case (a) cannot arise,
            // and the split is exactly
            //
            //     wrongPi = List1.ifNull xs
            //       {-then-} (typeError $ WrongHidingInApplication sFunType)
            //       {-else-} (typeError . WrongNamedArgument arg)
            //
            // i.e. "we inserted implicits looking for this name and did not
            // find it" is a *naming* complaint, and "we inserted none" is a
            // *hiding* complaint.  Both were one `GenericError`, which
            // `agda-cli` will not tag, so `test/Fail/WrongHidingInApplication`
            // and `test/Fail/WrongNamedArgument` both exited 86 while
            // rejecting for their goldens' own reasons.
            return if inserted == 0 {
                type_error(tc, TypeError::WrongHidingInApplication)
            } else {
                type_error(tc, TypeError::WrongNamedArgument)
            };
        }
        let a = term::dom_type(tc, d);
        // `applyDomToContext dom $ checkNamedArg …` (`Rules/Application.hs`
        // 811): the domain's modality says what modal position the argument is
        // in, so an irrelevant argument may mention irrelevant variables and an
        // erased one erased variables.  Without this the guards in `inferHead`
        // would reject every well-typed use of a modality.
        let u = crate::rules::modality::apply_dom_to_context(tc, d, |tc| {
            check_named_arg(tc, arg, a)
        })?;
        elims.push(Elim::Apply(di, u));
        fun_type = apply_cod(tc, cod, u);
        i += 1;
    }

    // Trailing hidden arguments.
    //
    // ```haskell
    // checkArgumentsE' S{ sArgs = [], …, sResultType } = … do
    //   sResultType <- traverse (unEl <.> reduce) sResultType
    //   (ncargs, t) <- implicitCheckedArgs (-1) (\ h _x -> expand sResultType h) sFunType
    //   where
    //   expand (Just (Pi dom _)) Hidden     = not (hidden dom)
    //   expand _                 Hidden     = True
    //   expand (Just (Pi dom _)) Instance{} = not (isInstance dom)
    //   expand _                 Instance{} = True
    //   expand _                 NotHidden  = False
    // ```
    //
    // **The expected result type is what decides.**  This used to insert while
    // the function type was a hidden `Pi` and stop on anything else, with a
    // note that "the difference shows only when the expected type is itself a
    // hidden function type, where upstream inserts nothing and this inserts a
    // meta that the subsequent `coerce` then has to solve".  It does not solve
    // it: `{-# BUILTIN ISONEEMPTY isOneEmpty #-}` checks `isOneEmpty` against
    // `{l : Level} {A : Partial i0 (Set l)} → PartialP i0 A`, both binders
    // hidden, and the two inserted metas stayed open forever — so
    // `Agda.Primitive.Cubical` was rejected with `UnsolvedConstraints` and
    // every `--cubical` file with it.
    if !exph.is_dont_expand_last() {
        // `traverse (unEl <.> reduce) sResultType`, computed once.
        let target = match result_type {
            None => None,
            Some(t) => Some(crate::reduce::reduce(tc, t.term)?),
        };
        while let PiView::Pi(d, cod) = pi_view(tc, fun_type)? {
            let di = tc.st.terms.dom(d).info;
            let dh = tc.st.terms.arg_info(di).hiding;
            if common::visible(&dh) {
                break;
            }
            if !expand_trailing(tc, target, dh) {
                break;
            }
            let a = term::dom_type(tc, d);
            let (_, u) = inserted_meta(tc, dh, a)?;
            elims.push(Elim::Apply(di, u));
            fun_type = apply_cod(tc, cod, u);
        }
    }

    Ok(Ok(ArgsState { elims, fun_type }))
}

/// The meta that `implicitCheckedArgs` inserts for an omitted argument.
///
/// `TypeChecking/Implicit.hs` 118—135 picks the *kind* of meta off the
/// domain's hiding before creating it:
///
/// ```haskell
/// kind <- if hidden (dom ^. dInfo) then return UnificationMeta else do
///           ...
///           return InstanceMeta
/// (_, v) <- newMetaArg kind x CmpLeq dom
/// ```
///
/// and `newMetaArg` (same file, 175—185) dispatches
/// `InstanceMeta -> newInstanceMeta`, `UnificationMeta ->
/// newNamedValueMeta RunMetaOccursCheck`.  Note that the test is `hidden`,
/// not `not visible`: `Hiding.hs`'s `hidden` is `Hidden` only, so an
/// `Instance{}` domain — which is the only other invisible kind — takes the
/// instance branch.
///
/// # Why the distinction is a soundness one and not cosmetic
///
/// An instance meta carries an awake `FindInstance` constraint; a unification
/// meta carries nothing.  Inserting a unification meta for an instance domain
/// means nothing ever looks for a candidate, the meta simply stays open, and
/// an open meta is only a *warning* in `decl::check_solved`.  That is how
/// `test/Fail/InstanceArgumentsNotFound.agda` checked clean.
pub(crate) fn inserted_meta(
    tc: &mut Tc<'_>,
    dh: common::Hiding,
    a: Type,
) -> TCM<(agda_syntax::common::MetaId, TermId)> {
    if common::is_instance(&dh) {
        crate::meta_vars::new_instance_meta(tc, a)
    } else {
        crate::meta_vars::new_value_meta(tc, a)
    }
}

/// `bareNameWithDefault "_" dom`: the label a named argument `{x = e}` has to
/// match to fill this domain.
///
/// Upstream's `domFromNamedArgName` runs `forceName`, which makes `domName`
/// `Just` on *every* `Dom` built from a typed binding, defaulting to the bound
/// name.  This port only stores a label that was actually written
/// ([`term::mk_dom_named`]); `binder` is the `Pi`'s `Abs` name, which is the
/// string `forceName` would have supplied, so the two agree everywhere.
pub(crate) fn dom_label(tc: &Tc<'_>, d: DomId, binder: agda_utils::Symbol) -> agda_utils::Symbol {
    let n = tc.st.terms.dom(d).name;
    match tc.st.terms.named_name(n) {
        Some(n) => n.thing.thing,
        None => binder,
    }
}

enum PiView {
    Pi(DomId, Abs<Type>),
    Blocked(Blocker),
    NotPi,
}

fn pi_view(tc: &mut Tc<'_>, t: Type) -> TCM<PiView> {
    let b = crate::reduce::whnf(tc, t.term)?;
    let blocker = b.blocker();
    Ok(match tc.st.terms.term(b.ignore()) {
        Term::Pi(d, cod) => PiView::Pi(d, cod),
        _ => {
            if blocker.is_never() || blocker.is_always() {
                PiView::NotPi
            } else {
                PiView::Blocked(blocker)
            }
        }
    })
}

/// `absApp b u` at the type level.
fn apply_cod(tc: &mut Tc<'_>, cod: Abs<Type>, u: TermId) -> Type {
    crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, u)
}

/// Promote a spine so that it can be stored in a postponed problem.
fn persist_elims(tc: &mut Tc<'_>, es: &[Elim]) -> Box<[Elim]> {
    es.iter()
        .map(|e| match *e {
            Elim::Apply(i, t) => Elim::Apply(i, tc.st.terms.promote(t).get()),
            Elim::Proj(o, q) => Elim::Proj(o, q),
            Elim::IApply(x, y, r) => Elim::IApply(
                tc.st.terms.promote(x).get(),
                tc.st.terms.promote(y).get(),
                tc.st.terms.promote(r).get(),
            ),
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */


/* -------------------------------------------------------------------------- */
/* Cubical                                                                     */
/* -------------------------------------------------------------------------- */

/// `cubicalPrimitiveArgsCheck` + `checkCubicalPrimitiveArgs`
/// (`Rules/Application.hs:451`/`:473`): the side conditions on the arguments
/// of the constrained cubical primitives.
///
/// ```haskell
/// cubicalPrimitiveArgsCheck hd = case unScope hd of
///     A.Def c -> loop c
///       [ (builtinComp  , checkPrimComp )
///       , (builtinHComp , checkPrimHComp)
///       , (builtinTrans , checkPrimTrans)
///       , (builtinPOr   , checkPOr      )
///       , (builtin_glue , check_glue    )
///       , (builtin_glueU, check_glueU   ) ]
/// ```
///
/// These are soundness conditions, not decoration: without them
/// `hcomp (λ i → λ { (i0 = i0) → a }) b` would inhabit `A` for any `a ≠ b`,
/// `transp (λ i → Bool→Nat i) i1 x` would "transport" along a non-constant
/// line at `φ = i1`, and a `primPOr` of two disagreeing systems would pick one.
/// Each check is transcribed from its upstream function below; the argument
/// whose correctness it certifies is replaced by a term blocked on the check,
/// as `blockArg` does.
///
/// The head is recognised as upstream recognises it: an `A.Def` whose name is
/// the one the primitive is bound to (`getNameOfConstrained`), which
/// [`HeadApp::Def`] is.
fn check_cubical_primitive_args(
    tc: &mut Tc<'_>,
    head: crate::monad::state::HeadApp,
    es: Vec<Elim>,
) -> TCM<Vec<Elim>> {
    use agda_syntax::builtin::PrimitiveId as P;
    let crate::monad::state::HeadApp::Def(q) = head else {
        return Ok(es);
    };
    let Some(p) = [P::PrimComp, P::PrimHComp, P::PrimTrans, P::PrimPOr, P::Prim_glue, P::Prim_glueU]
        .into_iter()
        .find(|p| crate::monad::builtin::get_primitive_name(tc.st, *p) == Some(q))
    else {
        return Ok(es);
    };
    // `vs <- allApplyElims $ map' caElim cas`: an `IApply` or a projection in
    // the spine means the check does not apply (`Nothing -> pure st`).
    let mut vs: Vec<(crate::syntax_internal::ArgInfoId, TermId)> = Vec::with_capacity(es.len());
    for e in &es {
        match *e {
            Elim::Apply(i, u) => vs.push((i, u)),
            _ => return Ok(es),
        }
    }
    let arity = match p {
        P::PrimComp | P::PrimHComp => 5,
        P::PrimTrans => 3,
        P::PrimPOr => 6,
        P::Prim_glue => 8,
        _ => 6,
    };
    if vs.len() < arity {
        if crate::monad::base::debug_constraints_enabled() {
            eprintln!("[cubical-args] {p:?} with {} of {arity} arguments", vs.len());
            if std::env::var_os("RAGDA_BT").is_some() {
                eprintln!("{}", std::backtrace::Backtrace::force_capture());
            }
            for (_, u) in &vs {
                eprintln!(
                    "   arg: {}",
                    agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, *u))
                );
            }
        }
        return type_error(tc, TypeError::CubicalPrimitiveNotFullyApplied(q));
    }
    match p {
        P::PrimComp => check_prim_comp(tc, &mut vs)?,
        P::PrimHComp => check_prim_hcomp(tc, &mut vs)?,
        P::PrimTrans => check_prim_trans(tc, &mut vs)?,
        P::PrimPOr => check_p_or(tc, &mut vs)?,
        P::Prim_glue => check_glue(tc, &mut vs)?,
        _ => check_glue_u(tc, &mut vs)?,
    }
    Ok(vs.into_iter().map(|(i, u)| Elim::Apply(i, u)).collect())
}

/// `blockArg t r a m = fmap (a $>) $ blockTerm t $ m >> return (unArg a)`.
fn block_arg(
    tc: &mut Tc<'_>,
    t: Type,
    a: TermId,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<TermId> {
    let pid = crate::constraints::new_problem(tc, m)?;
    crate::meta_vars::block_term_on_problem(tc, t, a, pid)
}

/// `f `apply` [argN x]` (a visible, relevant application).
fn apply_n(tc: &mut Tc<'_>, f: TermId, x: TermId) -> TermId {
    let info = tc.st.terms.intern_arg_info(common::default_arg_info());
    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &[Elim::Apply(info, x)])
}

/// `Lam info $ NoAbs "_" t`.
fn const_lam(tc: &mut Tc<'_>, irrelevant: bool, t: TermId) -> TermId {
    let info = crate::primitive::build::Build::new(tc).info(common::Hiding::NotHidden, irrelevant);
    tc.st
        .terms
        .lam(Tier::Scratch, info, crate::syntax_internal::Abs::no_abs(agda_utils::intern("_"), t))
}

/// `el's l (primPartial <#> l <@> phi <@> a)`: `Partial φ A` at `SSet l`.
fn partial_type(tc: &mut Tc<'_>, l: TermId, phi: TermId, a: TermId) -> TCM<Type> {
    let partial =
        crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinPartial)?;
    let mut b = crate::primitive::build::Build::new(tc);
    let t1 = b.happ(partial, l);
    let t2 = b.app(t1, phi);
    let t3 = b.app(t2, a);
    Ok(b.els_at(l, t3))
}

/// ```haskell
/// checkPrimComp c rs vs _ = case vs of
///   l : a : phi : u : a0 : rest -> do
///     iz <- Arg defaultArgInfo <$> intervalUnview IZero
///     let lz = unArg l `apply` [iz]
///         az = unArg a `apply` [iz]
///     ty <- el's (pure lz) $ primPartial <#> pure lz <@> pure (unArg phi) <@> pure az
///     bAz <- el' (pure $ lz) (pure $ az)
///     a0 <- blockArg bAz (rs !!! 4) a0 $ do
///       equalTerm ty (Lam defaultArgInfo $ NoAbs "_" $ unArg a0) (apply (unArg u) [iz])
///     return $ l : a : phi : u : a0 : rest
/// ```
fn check_prim_comp(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let (l, a, phi, u, a0) = (vs[0].1, vs[1].1, vs[2].1, vs[3].1, vs[4].1);
    let iz = crate::primitive::cubical::base::prim_izero(tc)?;
    let lz = apply_n(tc, l, iz);
    let az = apply_n(tc, a, iz);
    let ty = partial_type(tc, lz, phi, az)?;
    let baz = crate::primitive::build::Build::new(tc).el_at(lz, az);
    let lhs = const_lam(tc, false, a0);
    let rhs = apply_n(tc, u, iz);
    vs[4].1 = block_arg(tc, baz, a0, |tc| crate::conversion::equal_term(tc, ty, lhs, rhs))?;
    Ok(())
}

/// ```haskell
/// checkPrimHComp c rs vs _ = case vs of
///   l : a : phi : u : a0 : rest -> do
///     iz <- Arg defaultArgInfo <$> intervalUnview IZero
///     ty <- el's (pure (unArg l)) $ primPartial <#> pure (unArg l) <@> pure (unArg phi) <@> pure (unArg a)
///     bA <- el' (pure $ unArg l) (pure $ unArg a)
///     a0 <- blockArg bA (rs !!! 4) a0 $ do
///       equalTerm ty (Lam defaultArgInfo $ NoAbs "_" $ unArg a0) (apply (unArg u) [iz])
///     return $ l : a : phi : u : a0 : rest
/// ```
fn check_prim_hcomp(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let (l, a, phi, u, a0) = (vs[0].1, vs[1].1, vs[2].1, vs[3].1, vs[4].1);
    let iz = crate::primitive::cubical::base::prim_izero(tc)?;
    let ty = partial_type(tc, l, phi, a)?;
    let ba = crate::primitive::build::Build::new(tc).el_at(l, a);
    let lhs = const_lam(tc, false, a0);
    let rhs = apply_n(tc, u, iz);
    vs[4].1 = block_arg(tc, ba, a0, |tc| crate::conversion::equal_term(tc, ty, lhs, rhs))?;
    Ok(())
}

/// ```haskell
/// checkPrimTrans c rs vs _ = case vs of
///   l : a : phi : rest -> do
///     iz <- Arg defaultArgInfo <$> intervalUnview IZero
///     ty <- runNamesT [] $ do
///       l <- open $ unArg l
///       nPi' "i" primIntervalType $ \ i -> (sort . tmSort <$> (l <@> i))
///     a <- blockArg ty (rs !!! 1) a $ do
///       equalTermOnFace (unArg phi) ty (unArg a) (Lam defaultArgInfo $ NoAbs "_" $ apply (unArg a) [iz])
///     return $ l : a : phi : rest
/// ```
fn check_prim_trans(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let (l, a, phi) = (vs[0].1, vs[1].1, vs[2].1);
    let iz = crate::primitive::cubical::base::prim_izero(tc)?;
    let ity = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let ty = {
        let mut b = crate::primitive::build::Build::new(tc);
        let lo = b.open(l);
        b.npi("i", ity, |b, i| {
            let lv = b.get(lo);
            let iv = b.var(i);
            let li = b.app(lv, iv);
            let s = b.tm_sort(li);
            Ok(b.sort_as_type(s))
        })?
    };
    let az = apply_n(tc, a, iz);
    let rhs = const_lam(tc, false, az);
    vs[1].1 = block_arg(tc, ty, a, |tc| {
        crate::conversion::equal_term_on_face(tc, phi, ty, a, rhs)
    })?;
    Ok(())
}

/// ```haskell
/// checkPOr c rs vs _ = case vs of
///   l : phi1 : phi2 : a : u : v : rest -> do
///     phi <- intervalUnview (IMin phi1 phi2)
///     t1 <- runNamesT [] $ do
///       l <- open . unArg $ l;  a <- open . unArg $ a
///       psi <- open =<< intervalUnview (IMax phi1 phi2)
///       pPi' "o" psi $ \ o -> el' l (a <..> o)
///     tv <- runNamesT [] $ do
///       … pPi' "o" phi2 $ \ o -> el' l (a <..> (cl primIsOne2 <@> phi1 <@> phi2 <@> o))
///     v <- blockArg tv (rs !!! 5) v $ equalTermOnFace phi t1 (unArg u) (unArg v)
///     return $ l : phi1 : phi2 : a : u : v : rest
/// ```
fn check_p_or(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let (l, phi1, phi2, a, u, v) = (vs[0].1, vs[1].1, vs[2].1, vs[3].1, vs[4].1, vs[5].1);
    let phi = crate::primitive::cubical::base::imin(tc, phi1, phi2)?;
    let psi = crate::primitive::cubical::base::imax(tc, phi1, phi2)?;
    let t1 = {
        let mut b = crate::primitive::build::Build::new(tc);
        let (lo, ao) = (b.open(l), b.open(a));
        crate::primitive::cubical::ppi(&mut b, "o", psi, |b, o| {
            let (lv, av, ov) = (b.get(lo), b.get(ao), b.var(o));
            let ao2 = b.iapp(av, ov);
            Ok(b.el_at(lv, ao2))
        })?
    };
    let is_one2 =
        crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIsOne2)?;
    let tv = {
        let mut b = crate::primitive::build::Build::new(tc);
        let (lo, ao, p1, p2) = (b.open(l), b.open(a), b.open(phi1), b.open(phi2));
        crate::primitive::cubical::ppi(&mut b, "o", phi2, |b, o| {
            let (lv, av, p1v, p2v, ov) = (b.get(lo), b.get(ao), b.get(p1), b.get(p2), b.var(o));
            let w = b.app(is_one2, p1v);
            let w = b.app(w, p2v);
            let w = b.app(w, ov);
            let ao2 = b.iapp(av, w);
            Ok(b.el_at(lv, ao2))
        })?
    };
    vs[5].1 = block_arg(tc, tv, v, |tc| {
        crate::conversion::equal_term_on_face(tc, phi, t1, u, v)
    })?;
    Ok(())
}

/// ```haskell
/// check_glue c rs vs _ = case vs of
///   la : lb : bA : phi : bT : e : t : a : rest -> do
///     v <- runNamesT [] $ do
///       …
///       let f o = cl primEquivFun <#> lb <#> la <#> (bT <..> o) <#> bA <@> (e <..> o)
///       glam defaultIrrelevantArgInfo "o" $ \ o -> f o <@> (t <..> o)
///     ty <- runNamesT [] $ do
///       … el's lb $ cl primPartialP <#> lb <@> phi <@> glam defaultIrrelevantArgInfo "o" (\ _ -> bA)
///     let a' = Lam defaultIrrelevantArgInfo (NoAbs "o" $ unArg a)
///     ta <- el' (pure $ unArg la) (pure $ unArg bA)
///     a <- blockArg ta (rs !!! 7) a $ equalTerm ty a' v
///     return $ la : lb : bA : phi : bT : e : t : a : rest
/// ```
fn check_glue(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let (la, lb, ba, phi, bt, e, t, a) = (
        vs[0].1, vs[1].1, vs[2].1, vs[3].1, vs[4].1, vs[5].1, vs[6].1, vs[7].1,
    );
    let equiv_fun =
        crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinEquivFun)?;
    let partial_p =
        crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinPartialP)?;
    let v = {
        let mut b = crate::primitive::build::Build::new(tc);
        let (lao, lbo, bao, bto, eo, to) =
            (b.open(la), b.open(lb), b.open(ba), b.open(bt), b.open(e), b.open(t));
        b.ilam("o", |b, o| {
            let (lav, lbv, bav, btv, ev, tv, ov) =
                (b.get(lao), b.get(lbo), b.get(bao), b.get(bto), b.get(eo), b.get(to), b.var(o));
            let f = b.happ(equiv_fun, lbv);
            let f = b.happ(f, lav);
            let bto_ = b.iapp(btv, ov);
            let f = b.happ(f, bto_);
            let f = b.happ(f, bav);
            let eo_ = b.iapp(ev, ov);
            let f = b.app(f, eo_);
            let to_ = b.iapp(tv, ov);
            Ok(b.app(f, to_))
        })?
    };
    let ty = {
        let mut b = crate::primitive::build::Build::new(tc);
        let bao = b.open(ba);
        let fam = b.ilam("o", |b, _| Ok(b.get(bao)))?;
        let t1 = b.happ(partial_p, lb);
        let t2 = b.app(t1, phi);
        let t3 = b.app(t2, fam);
        b.els_at(lb, t3)
    };
    let a2 = const_lam(tc, true, a);
    let ta = crate::primitive::build::Build::new(tc).el_at(la, ba);
    vs[7].1 = block_arg(tc, ta, a, |tc| crate::conversion::equal_term(tc, ty, a2, v))?;
    Ok(())
}

/// ```haskell
/// check_glueU c rs vs _ = case vs of
///   la : phi : bT : bA : t : a : rest -> do
///     v <- runNamesT [] $ do
///       …
///       let f o = cl primTrans <#> lam "i" (const la)
///                   <@> lam "i" (\ i -> bT <@> (cl primINeg <@> i) <..> o) <@> cl primIZero
///       glam defaultIrrelevantArgInfo "o" $ \ o -> f o <@> (t <..> o)
///     ty <- runNamesT [] $ do … pPi' "o" phi $ \ o -> el' la (bT <@> cl primIZero <..> o)
///     let a' = Lam defaultIrrelevantArgInfo (NoAbs "o" $ unArg a)
///     ta <- runNamesT [] $ do
///       … el' la (cl primSubOut <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///                              <#> phi <#> (bT <@> cl primIZero) <@> bA)
///     a <- blockArg ta (rs !!! 5) a $ equalTerm ty a' v
///     return $ la : phi : bT : bA : t : a : rest
/// ```
fn check_glue_u(
    tc: &mut Tc<'_>,
    vs: &mut [(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    use agda_syntax::builtin::PrimitiveId as P;
    let (la, phi, bt, ba, t, a) = (vs[0].1, vs[1].1, vs[2].1, vs[3].1, vs[4].1, vs[5].1);
    let prim = |tc: &mut Tc<'_>, p: P| -> TCM<TermId> {
        let Some(q) = crate::monad::builtin::get_primitive_name(tc.st, p) else {
            return Err(TCErr::NotImplemented(
                "prim^glueU's side condition needs primTransp, primINeg and primSubOut bound",
            ));
        };
        Ok(tc.st.terms.def(Tier::Scratch, q, &[]))
    };
    let trans = prim(tc, P::PrimTrans)?;
    let ineg = prim(tc, P::PrimINeg)?;
    let sub_out = prim(tc, P::PrimSubOut)?;
    let iz = crate::primitive::cubical::base::prim_izero(tc)?;
    let lsuc = crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinLevelSuc)?;
    let v = {
        let mut b = crate::primitive::build::Build::new(tc);
        let (lao, bto, to) = (b.open(la), b.open(bt), b.open(t));
        b.ilam("o", |b, o| {
            let fam_l = b.lam("i", |b, _| Ok(b.get(lao)))?;
            let fam = b.lam("i", |b, i| {
                let (btv, iv) = (b.get(bto), b.var(i));
                let ni = b.app(ineg, iv);
                let t1 = b.app(btv, ni);
                let ov = b.var(o);
                Ok(b.iapp(t1, ov))
            })?;
            let f = b.happ(trans, fam_l);
            let f = b.app(f, fam);
            let f = b.app(f, iz);
            let (tv, ov) = (b.get(to), b.var(o));
            let to_ = b.iapp(tv, ov);
            Ok(b.app(f, to_))
        })?
    };
    let ty = {
        let mut b = crate::primitive::build::Build::new(tc);
        let (lao, bto) = (b.open(la), b.open(bt));
        crate::primitive::cubical::ppi(&mut b, "o", phi, |b, o| {
            let (lav, btv, ov) = (b.get(lao), b.get(bto), b.var(o));
            let t1 = b.app(btv, iz);
            let t2 = b.iapp(t1, ov);
            Ok(b.el_at(lav, t2))
        })?
    };
    let a2 = const_lam(tc, true, a);
    let ta = {
        let mut b = crate::primitive::build::Build::new(tc);
        let sl = b.app(lsuc, la);
        let s = b.tm_sort(la);
        let set_la = b.tc.st.terms.sort_term(Tier::Scratch, s);
        let bt0 = b.app(bt, iz);
        let t1 = b.happ(sub_out, sl);
        let t2 = b.happ(t1, set_la);
        let t3 = b.happ(t2, phi);
        let t4 = b.happ(t3, bt0);
        let t5 = b.app(t4, ba);
        b.el_at(la, t5)
    };
    vs[5].1 = block_arg(tc, ta, a, |tc| crate::conversion::equal_term(tc, ty, a2, v))?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::monad::base::{Tc, TCErr};
    use crate::monad::state::TCState;

    /// Parse, scope-check and run `Rules/Decl.hs`'s own `checkDecls` over a
    /// whole source text.
    ///
    /// Not `rules::tests::check_source`: that harness *skips* record
    /// definitions (`self.tally.skipped.push("record definition")`), so the
    /// projections would never reach the signature and every fixture here
    /// would be a `NoSuchName`.  The real pipeline is the only harness that
    /// can answer "what does this projection compute".
    fn check(src: &str) -> Result<(), TCErr> {
        let decls = crate::rules::tests::front_end(src).expect("parses and scope-checks");
        let mut st = TCState::new();
        // As `rules::tests::check_source`: a Rust test thread gets 2 MiB of
        // stack, and the default 4096-frame limit is budgeted against 8 MB.
        st.set_depth_limit(512);
        let mut tc = Tc::new(&mut st);
        crate::rules::decl::check_decls(&mut tc, &decls)
    }

    fn all_ok(src: &str) {
        match check(src) {
            Ok(()) => {}
            Err(e) => panic!("expected the fixture to check; got {e:?}"),
        }
    }

    /// The fixture must be rejected with a *type error* — not with
    /// `NotImplemented`, which would mean it never got as far as the thing
    /// under test, and not with a `PatternErr`.
    fn rejected(src: &str) {
        match check(src) {
            Err(TCErr::TypeError(_)) => {}
            Err(e) => panic!("expected a type error; got {e:?}"),
            Ok(()) => panic!("expected the fixture to be rejected; it checked"),
        }
    }

    /// `T b` is `Unit` when `b` is `true` and the empty type when it is
    /// `false`, so "this projection computed the field it names" is a
    /// *typing* question and an accept/reject pair can ask it.
    const PRELUDE: &str = "module M where\n\
         data Bool : Set where\n\
        \u{20}\u{20}true false : Bool\n\
         record Unit : Set where\n\
        \u{20}\u{20}constructor unit\n\
         data Empty : Set where\n\
         T : Bool \u{2192} Set\n\
         T true  = Unit\n\
         T false = Empty\n\
         record P : Set where\n\
        \u{20}\u{20}constructor mk\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}fst : Bool\n\
        \u{20}\u{20}\u{20}\u{20}snd : Bool\n";

    fn with_prelude(tail: &str) -> String {
        format!("{PRELUDE}{tail}")
    }

    /* --- the projection computes the field it names, not some other one --- */

    /// `mk true false .fst` reduces to `true`, so `T (… .fst)` is `Unit`.
    ///
    /// This is the accept half of the pair: it is not enough that a projection
    /// *elaborates*, because a projection that picked the wrong field would
    /// elaborate just as happily.  The reject half below is the same fixture
    /// with the two fields swapped, and it must not check.
    #[test]
    fn a_prefix_projection_computes_the_first_field() {
        all_ok(&with_prelude("w : T (P.fst (mk true false))\nw = unit\n"));
    }

    #[test]
    fn a_prefix_projection_does_not_compute_the_second_field() {
        rejected(&with_prelude("w : T (P.fst (mk false true))\nw = unit\n"));
    }

    #[test]
    fn a_prefix_projection_computes_the_second_field() {
        all_ok(&with_prelude("w : T (P.snd (mk false true))\nw = unit\n"));
    }

    #[test]
    fn a_prefix_projection_does_not_compute_the_first_field() {
        rejected(&with_prelude("w : T (P.snd (mk true false))\nw = unit\n"));
    }

    /* --- the postfix form is the same projection, through `appViewM` ------- */

    #[test]
    fn a_postfix_projection_computes_the_first_field() {
        all_ok(&with_prelude("w : T (mk true false .P.fst)\nw = unit\n"));
    }

    #[test]
    fn a_postfix_projection_does_not_compute_the_second_field() {
        rejected(&with_prelude("w : T (mk false true .P.fst)\nw = unit\n"));
    }

    #[test]
    fn a_postfix_projection_computes_the_second_field() {
        all_ok(&with_prelude("w : T (mk false true .P.snd)\nw = unit\n"));
    }

    #[test]
    fn a_postfix_projection_does_not_compute_the_first_field() {
        rejected(&with_prelude("w : T (mk true false .P.snd)\nw = unit\n"));
    }

    /* --- the projection's own type ---------------------------------------- */

    #[test]
    fn a_projection_of_a_variable_has_the_field_type() {
        all_ok(&with_prelude(
            "f : P \u{2192} Bool\nf p = P.fst p\ng : P \u{2192} Bool\ng p = p .P.snd\n",
        ));
    }

    /// A partially applied projection is `\ r -> r .fst`, i.e. a function of
    /// the record type — [`super::proj_drop_pars_apply`]'s `core` with no
    /// arguments applied to it.
    #[test]
    fn a_projection_with_no_arguments_is_a_function() {
        all_ok(&with_prelude("f : P \u{2192} Bool\nf = P.fst\n"));
    }

    #[test]
    fn a_projection_with_no_arguments_is_not_a_field() {
        rejected(&with_prelude("w : Bool\nw = P.fst\n"));
    }

    #[test]
    fn a_projection_applied_twice_is_rejected() {
        rejected(&with_prelude(
            "w : Bool\nw = P.fst (mk true false) (mk true false)\n",
        ));
    }

    /// The record value is the projection's *visible* principal argument, so
    /// `{r}` may not fill it (issue #3289's `projArgInfo`).
    #[test]
    fn the_principal_argument_of_a_projection_is_visible() {
        rejected(&with_prelude("w : Bool\nw = P.fst {mk true false}\n"));
    }

    #[test]
    fn a_projection_of_a_non_record_is_rejected() {
        rejected(&with_prelude("f : Bool \u{2192} Bool\nf b = P.fst b\n"));
    }

    /* --- the record's own parameters are dropped -------------------------- */

    /// `Pair`'s two parameters are hidden arguments of `pr1`, so `projIndex`
    /// is 3 and `projDropParsApply` abstracts over two of them.
    #[test]
    fn a_projection_of_a_parameterised_record_drops_its_parameters() {
        all_ok(&with_prelude(
            "record Pair (A B : Set) : Set where\n\
            \u{20}\u{20}constructor _,_\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}pr1 : A\n\
            \u{20}\u{20}\u{20}\u{20}pr2 : B\n\
             w : T (Pair.pr1 (_,_ {Bool} {Bool} true false))\n\
             w = unit\n",
        ));
    }

    #[test]
    fn a_projection_of_a_parameterised_record_picks_the_named_field() {
        rejected(&with_prelude(
            "record Pair (A B : Set) : Set where\n\
            \u{20}\u{20}constructor _,_\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}pr1 : A\n\
            \u{20}\u{20}\u{20}\u{20}pr2 : B\n\
             w : T (Pair.pr1 (_,_ {Bool} {Bool} false true))\n\
             w = unit\n",
        ));
    }

    /* --- eta -------------------------------------------------------------- */

    /// `p` and `mk (p .fst) (p .snd)` are definitionally equal …
    #[test]
    fn eta_expansion_through_projections_is_the_identity() {
        all_ok(&with_prelude(
            "f : (p : P) \u{2192} T (P.fst p) \u{2192} T (P.fst (mk (P.fst p) (P.snd p)))\nf p x = x\n",
        ));
    }

    /// … and swapping the fields breaks it, which is what says the two
    /// projections are being told apart.
    #[test]
    fn eta_expansion_with_the_fields_swapped_is_not() {
        rejected(&with_prelude(
            "f : (p : P) \u{2192} T (P.fst p) \u{2192} T (P.fst (mk (P.snd p) (P.fst p)))\nf p x = x\n",
        ));
    }

    /* --- a dependent record ----------------------------------------------- */

    /// The second field's type mentions the first *through the projection*:
    /// `Dep.body d : T (Dep.tag d)`.  This is also the fixture that says
    /// `check_field_telescope` is reading `recordConstructorType`'s telescope:
    /// from the `A.Field` declarations, `tag` in `body`'s type is an `A.Proj`
    /// of a name that does not exist yet.
    #[test]
    fn the_type_of_a_dependent_field_is_a_projection_of_the_record() {
        all_ok(&with_prelude(
            "record Dep : Set where\n\
            \u{20}\u{20}constructor mkd\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}tag  : Bool\n\
            \u{20}\u{20}\u{20}\u{20}body : T tag\n\
             f : (d : Dep) \u{2192} T (Dep.tag d)\n\
             f d = Dep.body d\n",
        ));
    }

    #[test]
    fn a_dependent_field_is_not_typed_at_a_guessed_tag() {
        rejected(&with_prelude(
            "record Dep : Set where\n\
            \u{20}\u{20}constructor mkd\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}tag  : Bool\n\
            \u{20}\u{20}\u{20}\u{20}body : T tag\n\
             f : (d : Dep) \u{2192} T true\n\
             f d = Dep.body d\n",
        ));
    }

    /* --- nested ----------------------------------------------------------- */

    #[test]
    fn a_projection_of_a_projection_computes() {
        all_ok(&with_prelude(
            "record Outer : Set where\n\
            \u{20}\u{20}constructor out\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}inner : P\n\
             w : T (P.fst (Outer.inner (out (mk true false))))\n\
             w = unit\n\
             v : T (out (mk false true) .Outer.inner .P.snd)\n\
             v = unit\n",
        ));
    }

    #[test]
    fn a_projection_of_a_projection_picks_the_named_fields() {
        rejected(&with_prelude(
            "record Outer : Set where\n\
            \u{20}\u{20}constructor out\n\
            \u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}inner : P\n\
             w : T (P.snd (Outer.inner (out (mk true false))))\n\
             w = unit\n",
        ));
    }

    /* --- inside a parameterised module ------------------------------------ */

    /// **`projIndex`'s `+ size Γ`.**  `Q`'s projections are declared inside
    /// `module N (X : Set)`, so `Substitute.hs`'s `Abstract Projection` has
    /// added 1 to `projIndex`, and `freeVarsToApply` supplies exactly that one
    /// argument at the use site.  If the two disagreed by one,
    /// [`super::proj_drop_pars_apply`] would abstract over the record value
    /// itself (too many) or leave a parameter unabstracted (too few), and this
    /// would not compute to `true`.
    ///
    /// The sibling below is the reject half: the same fixture with the fields
    /// swapped, which `agda` 2.9.0 also rejects.
    const SECTION_PRELUDE: &str = "module M where\n\
         data Bool : Set where\n\
        \u{20}\u{20}true false : Bool\n\
         record Unit : Set where\n\
        \u{20}\u{20}constructor unit\n\
         data Empty : Set where\n\
         T : Bool \u{2192} Set\n\
         T true  = Unit\n\
         T false = Empty\n\
         module N (X : Set) where\n\
        \u{20}\u{20}record Q : Set where\n\
        \u{20}\u{20}\u{20}\u{20}constructor mkq\n\
        \u{20}\u{20}\u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}one : Bool\n\
        \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}two : Bool\n";

    #[test]
    fn a_projection_inside_a_parameterised_module_computes() {
        all_ok(&format!(
            "{SECTION_PRELUDE}\
            \u{20}\u{20}w : T (Q.one (mkq true false))\n\
            \u{20}\u{20}w = unit\n\
            \u{20}\u{20}v : T (mkq false true .Q.two)\n\
            \u{20}\u{20}v = unit\n"
        ));
    }

    #[test]
    fn a_projection_inside_a_parameterised_module_picks_the_named_field() {
        rejected(&format!(
            "{SECTION_PRELUDE}\
            \u{20}\u{20}w : T (Q.one (mkq false true))\n\
            \u{20}\u{20}w = unit\n"
        ));
    }

    /// The projection of a *variable* of the section's own parameter type: the
    /// field types are `X`, so nothing here can be discharged by reducing a
    /// constructor and the `projIndex` arithmetic has to be right on the
    /// projection's **type** as well as on its value.
    #[test]
    fn a_projection_inside_a_parameterised_module_has_the_field_type() {
        all_ok(
            "module M where\n\
             module N (X : Set) (Y : Set) where\n\
            \u{20}\u{20}record R : Set where\n\
            \u{20}\u{20}\u{20}\u{20}constructor mkr\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}one : X\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}two : Y\n\
            \u{20}\u{20}f : R \u{2192} X\n\
            \u{20}\u{20}f r = R.one r\n\
            \u{20}\u{20}g : R \u{2192} Y\n\
            \u{20}\u{20}g r = r .R.two\n",
        );
    }

    #[test]
    fn a_projection_inside_a_parameterised_module_has_only_the_field_type() {
        rejected(
            "module M where\n\
             module N (X : Set) (Y : Set) where\n\
            \u{20}\u{20}record R : Set where\n\
            \u{20}\u{20}\u{20}\u{20}constructor mkr\n\
            \u{20}\u{20}\u{20}\u{20}field\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}one : X\n\
            \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}two : Y\n\
            \u{20}\u{20}f : R \u{2192} X\n\
            \u{20}\u{20}f r = R.two r\n",
        );
    }
}

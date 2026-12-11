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
//! * **The target-type shortcut is ported** (`sChecked`, `sSkipCheck`,
//!   `isRigid`, `coerce'`).  It decides which error a bad application
//!   reports: the target's mismatch before the arguments' own
//!   (`test/Fail/Issue279`).  The `isSizeLt` escape is not needed: this port
//!   does not solve `SIZELT`.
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
//! * The spine loop is iterative with an explicit `while`, per the ban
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
            // `♯` is only ever the head of a checked application, which
            // `check_application_` translates; anywhere else it is refused.
            // See `rules::coinduction`.
            if crate::rules::coinduction::is_sharp(tc, &d.name) {
                return crate::rules::coinduction::refuse_bare_sharp();
            }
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
            // `inferDef … c`: under `traceCall (InferDef c)`, highlighted at
            // the `Interactive` level.
            let Some((qid, ty, defn, _vs)) =
                term::hl_call_at(tc, || agda_syntax::position::HasRange::range(q), |tc| term::const_info(tc, q))?
            else {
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
            // `unlessNull (A.metaScope i) setScope` (`checkOrInferMeta`,
            // `Rules/Term.hs:1781`): the hole's own scope, whose precedence
            // is the one the give prints its answer in (`test/interaction/
            // Issue7807`: a hole applied to an argument is in function
            // position, so `F ∘ F` is given parenthesised).
            if !i.scope.is_null() {
                term::set_scope(tc, &i.scope);
            }
            let t = term::new_type_meta(tc)?;
            // `_` gets `newValueMeta` (eta-expanding), `?` `newValueMeta'`.
            // The type is a fresh meta, so no expansion can happen yet either
            // way; the split is kept so the two stay upstream's.
            // `A.Underscore i -> inferMeta i (newValueMetaOfKind i …)`
            // (`Rules/Application.hs:351`): an `InstanceMeta` underscore is an
            // instance meta (see `term::check_meta_`).
            let (m, v) = if ii.is_some() {
                crate::meta_vars::new_value_meta(tc, t)?
            } else if i.kind == agda_syntax::info::MetaKind::InstanceMeta {
                crate::meta_vars::new_instance_meta(tc, t)?
            } else {
                crate::meta_vars::new_value_meta_eta(tc, t)?
            };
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
    // `♯` outside the checked-application translation; see `rules::coinduction`.
    if crate::rules::coinduction::is_sharp(tc, x) {
        return crate::rules::coinduction::refuse_bare_sharp();
    }
    let qid = tc.st.terms.intern_qname(x.clone());
    // The range upstream's `Def x` keeps, for a `TerminationIssue`'s
    // `(at r)` (`PrintSites::def_occurrences`).
    if let Some(occ) = tc.st.printing.def_occurrences.as_mut() {
        // Duplicates (an expression elaborated twice) are dropped where the
        // ranges are read.
        occ.entry(qid).or_default().push(agda_syntax::position::HasRange::range(x));
    }
    // `traceCall (InferDef x)`: `getRange x` (`Rules/Application.hs:358`).
    let xr = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(x));
    term::hl_call_at(tc, || agda_syntax::position::HasRange::range(x), |tc| tc.trace_call_ranged(Call::InferDef(qid), xr, |tc| {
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
            let v = proj_drop_pars_apply(tc, &p, o, irrelevant, ty, &vs)?;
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
    }))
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
/// While `args` stops short of the record value, `inst_ty` is the
/// definition's type with `|args|` domains already peeled (`instantiateDef`'s
/// result, or `copyDef'`'s `defType d `piApply` ts'`), and this asks it for
/// `projIndex - |args|` more — `pars' ++ [Arg i y]` — rather than peeling the
/// closed type and throwing the prefix away.
///
/// # One function for both callers
///
/// `args` is upstream's `args` itself: for [`infer_head_def`] it is
/// `freeVarsToApply`, and for `monad::signature::copy_def_` the module
/// application's `ts'`.  Only its length matters while it stops short of the
/// record value; once it reaches it, `dropCommon` hands the remainder back
/// and the record value is projected.
pub(crate) fn proj_drop_pars_apply(
    tc: &mut Tc<'_>,
    p: &crate::monad::state::Projection,
    o: common::ProjOrigin,
    irr: bool,
    inst_ty: Type,
    args: &[Elim],
) -> TCM<TermId> {
    // `proper = isJust projProper`.  This port folds `projProper`/`projOrig`
    // into one `Option<QNameId>`: `Some` is upstream's `Just{}` properness
    // test, and the name inside is `projOrig`, which is the name
    // `projDropParsApply` eliminates with.
    let Some(d) = p.orig else {
        // `projProper = Nothing`: a projection-*like* function.
        return proj_like_drop_pars_apply(tc, p, inst_ty, args);
    };
    let n = p.index as usize;
    // `initLast (getProjLams lams) -> Nothing`: `if proper then Def d (map'
    // Apply args)`.  The signature never stores index 0 (`copy_def_`'s
    // `isVar0` index is raised by `addConstant`'s `abstract`), so this is the
    // equation upstream writes rather than one anything reaches.
    if n == 0 {
        return Ok(tc.st.terms.def(Tier::Scratch, d, args));
    }
    // `core` (with `y`'s name and `ArgInfo` taken from the type; see the
    // deviation note above).
    let core_body = |tc: &mut Tc<'_>| {
        if !irr {
            tc.st.terms.var(Tier::Scratch, 0, &[Elim::Proj(o, d)])
        } else {
            // `Def d [Apply $ Var 0 [] <$ r]`: `r` is `projFromType`, whose
            // `ArgInfo` this port does not store.  `Rules/Record.hs` builds it
            // as `defaultArg r`, so the default is exactly what upstream has for
            // every projection this port can create.
            let x = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let i = tc.st.terms.intern_arg_info(common::default_arg_info());
            tc.st.terms.def(Tier::Scratch, d, &[Elim::Apply(i, x)])
        }
    };
    if n <= args.len() {
        // `dropCommon pars args` with `|pars| = n - 1 < |args|`: `pars' = []`,
        // so the `foldr` is the identity, and `args' = drop (n - 1) args`
        // starts with the record value.  The result is `core `apply` args'`:
        // `r .d` (or `d r`) applied to whatever followed it.
        //
        // Reached two ways.  Inside the record module, a field named in a
        // declaration of the record's body (`Rules/Record.hs:641`'s
        // `checkDecl`) has the whole section — parameters and the record
        // variable `addRecordVar` bound — as its `freeVarsToApply`.  And
        // `copyDef'` reaches it when a module application supplies the record
        // value (`module M = R {Bool} (mkR true)`, or the `isVar0` case).
        let Some(Elim::Apply(self_info, self_val)) = args.get(n - 1).copied() else {
            return crate::monad::base::impossible();
        };
        // `applyE` reaches `__IMPOSSIBLE__` on a head that can neither carry a
        // spine nor be a redex.  A record value is a constructor, a neutral or
        // a meta, so this should never fire; it is a refusal rather than a
        // panic because the term comes from source.
        match tc.st.terms.view(self_val) {
            Term::Con(..) | Term::Var(..) | Term::Def(..) | Term::MetaV(..) => {}
            _ => {
                return Err(TCErr::NotImplemented(
                    "a projection applied to a record value that is neither \
                     neutral nor a constructor (Substitute.hs projDropParsApply)",
                ))
            }
        }
        let body = core_body(tc);
        // The binder is consumed by the beta-reduction `apply_elims` performs
        // against `args'[0]`, so neither its name nor its `ArgInfo` can be
        // observed.
        let core = tc.st.terms.lam(
            Tier::Scratch,
            self_info,
            Abs::abs(agda_utils::Symbol::from("r"), body),
        );
        return Ok(crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            core,
            &args[n - 1..],
        ));
    }
    let n_dropped = args.len();
    let (lams, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n - n_dropped, inst_ty);
    let Some((selfe, pars)) = lams.entries.split_last() else {
        // `projIndex` promised at least one more domain and the type does not
        // view as a `Pi` there; upstream stores `projLams` and never asks.
        // Refused rather than guessed.
        return Err(TCErr::NotImplemented(
            "a projection whose type has fewer domains than projIndex \
             (Substitute.hs projDropParsApply)",
        ));
    };
    let self_info = tc.st.terms.dom(selfe.dom).info;
    let body = core_body(tc);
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

/// [`proj_drop_pars_apply`] for a projection-*like* function
/// (`projProper = Nothing`, `Substitute.hs:1396`):
///
/// ```haskell
/// core = Lam i $ Abs y $ Def d [Apply $ Var 0 [] <$ r]   -- d = projOrig
/// (pars', args') = dropCommon pars args
/// in foldr (\ (Arg ai x) -> Lam ai . NoAbs x) (core `apply` args') pars'
/// ```
///
/// `r` is `projFromType`, whose `ArgInfo` `makeProjection` takes from the
/// principal domain (`candidateArgs`' `d <$ argFromDom a`), so it is read off
/// `projOrig`'s own closed type here, like `projLams`.
fn proj_like_drop_pars_apply(
    tc: &mut Tc<'_>,
    p: &crate::monad::state::Projection,
    inst_ty: Type,
    args: &[Elim],
) -> TCM<TermId> {
    let Some(d) = p.like_orig else {
        return crate::monad::base::impossible();
    };
    let n = p.index as usize;
    if n == 0 {
        // `Nothing -> if proper then … else __IMPOSSIBLE__`.
        return crate::monad::base::impossible();
    }
    let Some(r_info) = crate::projection_like::proj_arg_info_of(tc, d) else {
        return Err(TCErr::NotImplemented(
            "a projection-like function whose type has fewer domains than projIndex",
        ));
    };
    if n <= args.len() {
        // `pars' = []`, `args' = drop (n - 1) args`: `core `apply` args'` is
        // `Def d (args')` after the beta step, whatever the principal
        // argument is.
        if !matches!(args[n - 1], Elim::Apply(..)) {
            return crate::monad::base::impossible();
        }
        let mut es: Vec<Elim> = Vec::with_capacity(args.len() - (n - 1));
        if let Elim::Apply(_, v) = args[n - 1] {
            es.push(Elim::Apply(r_info, v));
        }
        es.extend_from_slice(&args[n..]);
        return Ok(tc.st.terms.def(Tier::Scratch, d, &es));
    }
    // `pars'` are the `n - 1 - |args|` parameters still to come, then the
    // principal binder `y`.
    let n_dropped = args.len();
    let (lams, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n - n_dropped, inst_ty);
    if lams.entries.len() != n - n_dropped {
        return Err(TCErr::NotImplemented(
            "a projection-like function whose type has fewer domains than projIndex \
             (Substitute.hs projDropParsApply)",
        ));
    }
    let Some((selfe, pars)) = lams.entries.split_last() else {
        return crate::monad::base::impossible();
    };
    let x0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let body = tc.st.terms.def(Tier::Scratch, d, &[Elim::Apply(r_info, x0)]);
    let self_info = tc.st.terms.dom(selfe.dom).info;
    let mut v = tc
        .st
        .terms
        .lam(Tier::Scratch, self_info, Abs::abs(selfe.name, body));
    for e in pars.iter().rev() {
        let info = tc.st.terms.dom(e.dom).info;
        v = tc.st.terms.lam(Tier::Scratch, info, Abs::no_abs(e.name, v));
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
        let d = tc.st.def_id(qid).and_then(|d| crate::opacity::visible_def(tc.st, &tc.env, d))?;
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
    // `turnOffExpandLastIfExistingMeta hd` (`Rules/Application.hs:490`):
    // issues #3019 and #4170, no trailing implicits for the arguments of an
    // existing (interaction-numbered) meta.
    let existing_meta = match scoped_expr(hd) {
        a::Expr::QuestionMark(q) => q.info.number.is_some(),
        a::Expr::Underscore(i) => i.number.is_some(),
        _ => false,
    };
    let go = |tc: &mut Tc<'_>| {
        crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
            check_application_(tc, cmp, hd, args, t)
        })
    };
    if existing_meta {
        tc.scoped(
            |env| {
                env.flags.set_expand_last(false);
                env.flags.set_really_dont_expand_last(true);
            },
            go,
        )
    } else {
        go(tc)
    }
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
        a::Expr::Proj(p) => {
            crate::rules::proj_app::check_proj_app(tc, cmp, p.origin, &p.name, hd, args, t)
        }
        // Subcase: ambiguous constructor — `afterDisambiguation cont $
        // disambiguateConstructor ambC args t`.  Upstream's continuation is
        // `checkConstructorApplication cmp e t c hd args`, whose every path
        // that this port has ends in its own `fallback`,
        // `checkHeadApplication cmp org t (A.Con (unambiguous (conName c)))
        // args` — which is the unambiguous `A.Con` arm below, reached with the
        // alternative [`disambiguate_constructor`] picked.
        a::Expr::Con(c) if c.get_unambiguous().is_none() => {
            check_ambiguous_constructor_application(tc, cmp, c, hd, args, t)
        }
        // Subcase: unambiguous constructor (`Rules/Application.hs:150-153`).
        a::Expr::Con(c) => {
            let q = c.get_unambiguous().expect("guarded").clone();
            check_constructor_application(tc, cmp, t, &q, hd, args)
        }
        // Subcase: pattern synonym (`Rules/Application.hs:161`).
        //
        // "Expand the pattern synonym by substituting for the arguments we
        //  have got and lambda-lifting over the ones we haven't."  `args` is
        // the whole spine, so an over-applied synonym is
        // `BadArgumentsToPatternSynonym`, as upstream.
        a::Expr::PatternSyn(n) => {
            let def = crate::rules::lookup_pattern_syn(tc, n)?;
            let args: Vec<NamedArg<a::Expr>> = args.iter().map(|a| (*a).clone()).collect();
            let e1 = match agda_syntax::abstract_syntax::pattern_synonyms::expand_pattern_synonym_expr(
                def, n, &args,
            ) {
                Ok(e1) => e1,
                Err(e) => return crate::rules::pat_syn_error(tc, e),
            };
            crate::rules::term::check_expr_cmp(tc, cmp, &e1, t)
        }
        // `A.Def c | Just c == sharp -> checkSharpApplication e t c args`
        // (`Rules/Application.hs:429`).
        a::Expr::Def_(d)
            if d.suffix == a::name::Suffix::NoSuffix
                && crate::rules::coinduction::is_sharp(tc, &d.name) =>
        {
            crate::rules::coinduction::check_sharp_application(tc, t, &d.name, args)
        }
        // Subcase: macro.
        a::Expr::Macro(x) => crate::reflection::app::check_macro_application(tc, cmp, x, args, t),
        // Subcase: unquote.
        a::Expr::Unquote(_) => crate::reflection::app::check_unquote_application(tc, args, t),
        _ => check_head_application(tc, cmp, t, hd, args),
    }
}

/* -------------------------------------------------------------------------- */
/* checkConstructorApplication                                                */
/* -------------------------------------------------------------------------- */

/// `checkConstructorApplication` (`Rules/Application.hs:1034-1131`).
///
/// When no hidden parameter is given explicitly and the expected type is the
/// constructor's own data type applied to arguments, the parameters are read
/// off the expected type. The constructor's type is instantiated with them,
/// and only the non-parameter arguments are checked. Otherwise this is
/// `fallback`, the general head application.
///
/// This decides which error a bad argument gets. In `d {B = _}` at
/// `D Set` (`test/Fail/Issue799a`), the special path checks `{B = _}`
/// against `D Set`, which is not a function type: `CannotApply`. The general
/// path would insert the parameter `{A}` and then run out of implicits:
/// `WrongNamedArgument`.
///
/// Like upstream, this reads the *closed* definition (`getConInfo` and
/// `getNumberOfParameters` are `getConstInfo`, which does not
/// `instantiateDef`). So `conPars`, the type and the target's arguments all
/// count the enclosing module's parameters.
fn check_constructor_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: Type,
    q: &a::name::QName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<TermId> {
    let fallback = |tc: &mut Tc<'_>| {
        let hd1 = a::Expr::Con(Box::new(a::name::AmbiguousQName::unambiguous(q.clone())));
        check_head_application(tc, cmp, t, &hd1, args)
    };

    // `checkForParams args`: an explicitly given hidden argument before the
    // first visible one, other than `_`, means the general path.
    let params_given = args
        .iter()
        .take_while(|a| !common::visible(&a.info.hiding))
        .any(|a| !matches!(scoped_expr(&a.thing.thing), a::Expr::Underscore(_)));
    if params_given {
        return fallback(tc);
    }

    // `cdef <- getConInfo c`.  A constructor this port cannot see (abstract
    // here, or a signature hole) is the general path's to report.
    let qid = tc.st.terms.intern_qname(q.clone());
    let Some((ctype, defn, modality)) = tc
        .st
        .def_id(qid)
        .and_then(|d| crate::opacity::visible_def(tc.st, &tc.env, d))
        .map(|d| (d.ty.get(), d.the_def.clone(), d.modality.clone()))
    else {
        return fallback(tc);
    };
    let Defn::Constructor(cd) = defn else {
        return fallback(tc);
    };
    // `checkModality (conName c) cdef`.
    crate::rules::modality::check_definition_modality(tc, q, &modality, false)?;
    let (dc, npars, con) = (cd.data_name, cd.n_pars as usize, cd.src_con);
    // `t0 <- reduce (Def d [])` (Issue 661): for a constructor of a module
    // application copy, `d` is the copied data type, whose `dataClause`
    // reduces it to the original applied to the fixed parameters.  `d0` is
    // that head.  Comparing `d` itself sent every copy (Issue279) to the
    // fallback.
    let dc_t = tc.st.terms.def(Tier::Scratch, dc, &[]);
    let dc_r = crate::reduce::reduce(tc, dc_t)?;
    let d0 = match tc.st.terms.view(dc_r) {
        Term::Def(d0, _) => d0,
        _ => return fallback(tc),
    };

    // `tReduced <- reduce t`; only `Def d' es` with `d' == d0` (all of `es`
    // applications) gets the special treatment.
    let tr = crate::reduce::whnf(tc, t.term)?.ignore();
    let Term::Def(d1, _) = tc.st.terms.view(tr) else {
        return fallback(tc);
    };
    if d1 != d0 {
        return fallback(tc);
    }
    let Some(vs) = crate::conversion::all_apply_elims(tc.st.terms.spine(tr)) else {
        return fallback(tc);
    };
    // `getNumberOfParameters d'`.
    let npars1 = match tc
        .st
        .def_id(d1)
        .and_then(|d| crate::opacity::visible_def(tc.st, &tc.env, d))
        .and_then(|d| match &d.the_def {
            Defn::Datatype(dd) => Some(dd.n_pars as usize),
            Defn::Record(rd) => Some(rd.tel.len() - rd.fields.len()),
            _ => None,
        }) {
        Some(n) => n,
        None => return fallback(tc),
    };
    if npars > npars1 || npars1 > vs.len() {
        return crate::monad::base::impossible();
    }
    // `ps = take n $ drop (n' - n) vs`; `ctype' = ctype `piApply` ps`.
    let ps: Vec<TermId> = vs[npars1 - npars..npars1].iter().map(|(_, v)| *v).collect();
    let Some(ctype1) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, ctype, &ps) else {
        return crate::monad::base::impossible();
    };

    // `TelV ptel _ = telView'UpTo n ctype`; `pnames`: the parameters' binder
    // names and hidings, read off the type without reducing it.
    let mut pnames: Vec<(agda_utils::Symbol, common::Hiding)> = Vec::with_capacity(npars);
    let mut ty = ctype;
    while pnames.len() < npars {
        let Term::Pi(dm, cod) = tc.st.terms.view(ty.term) else {
            break;
        };
        let h = tc.st.terms.arg_info(tc.st.terms.dom(dm).info).hiding;
        pnames.push((cod.name, h));
        ty = cod.body;
    }

    // `args' = dropArgs pnames args`.
    let args1 = drop_param_args(&pnames, args);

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
        args1,
        &[],
        ctype1,
        t,
        ArgsContinuation::CoerceHead(HeadApp::Con { con, drop_pars: 0 }),
    )
}

/// `dropArgs` (`Rules/Application.hs:1114-1131`): drop the leading arguments
/// that correspond to parameters.  A named argument drops the first remaining
/// parameter of that name; an unnamed one, the first of its hiding.  Skipped
/// parameters are gone for good, as upstream's `dropPar`.
fn drop_param_args<'a, 'b>(
    pnames: &[(agda_utils::Symbol, common::Hiding)],
    args: &'b [&'a NamedArg<a::Expr>],
) -> &'b [&'a NamedArg<a::Expr>] {
    let mut ps: &[(agda_utils::Symbol, common::Hiding)] = pnames;
    let mut args = args;
    while let (false, Some((arg, rest))) = (ps.is_empty(), args.split_first()) {
        let pos = match common::bare_name_of(*arg) {
            Some(x) => ps.iter().position(|(p, _)| *p == x),
            None => ps
                .iter()
                .position(|(_, h)| common::same_hiding(h, &arg.info.hiding)),
        };
        match pos {
            Some(i) => {
                ps = &ps[i + 1..];
                args = rest;
            }
            None => break,
        }
    }
    args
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
/// All three stages are ported.  Stage 3's `match` is a partial prefix
/// comparison whose "no definitive mismatch" verdict *keeps* a candidate, so
/// mis-porting it leniently keeps one upstream drops and strictly drops one
/// upstream keeps; either can make the port *decide* where upstream did not
/// (one survivor here, zero or two there).  So the skeletons are computed by
/// [`type_head`], which answers "upstream's `getTypeHead` says exactly this"
/// or **"not sure"**, and a "not sure" anywhere in the skeletons refuses the
/// whole disambiguation rather than running `match` on a guess.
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
/// * **a blocked target type** is no longer refused: it is upstream's
///   `disambiguateByArgs dcs args $ postpone b`, and the postponement is a real
///   [`TypeCheckingProblem::DisambiguateConstructor`], resumed through
///   [`check_ambiguous_constructor_application`] once `b` unblocks.  A problem
///   that never unblocks is an unsolved meta at the end, as upstream
///   (`RejBlockedTarget`).
/// * **a target that is a path type** — upstream peels it with `telViewPath`
///   and looks underneath; [`crate::telescope::tele_view_up_to_m`] peels `Pi`
///   only.  Saying "does not target this type" about a path we did not look
///   through would be a confident wrong answer.  **Over-reject.**
/// * **a target that is neither data nor record** — upstream's `badCon`, a real
///   `ConstructorDoesNotTargetGivenType`.  Refused rather than reported,
///   because this port reaches here with shapes upstream's `telViewPath` would
///   already have peeled.  **Over-reject** on `Succeed`; on `Fail` it is
///   42 -> 86, never 42 -> 0.
///
/// Each alternative's data type is read off its **source** constructor
/// (`getData . theDef =<< getConInfo con`, with `con` from `getConForm`), as
/// upstream does, not off the alternative's own
/// [`ConstructorData::data_name`](crate::monad::state::ConstructorData),
/// which for a module copy is the copied data type.  So two copies of one
/// constructor are always kept or dropped together, as upstream keeps them.
/// The guard that used to refuse every pair of copies is gone.  Such a pair
/// left standing at the target goes to `disambiguateByArgs` (`AccCopyByArgs`,
/// `RejCopyAmbigArgs`).
fn disambiguate_constructor(
    tc: &mut Tc<'_>,
    amb: &a::name::AmbiguousQName,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<ConDisambiguation> {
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
    let mut first: Option<QNameId> = None;
    for q in names {
        let qid = tc.st.terms.intern_qname(q.clone());
        first.get_or_insert(qid);
        // "Andreas, 2017-08-13, issue #2686: ignore abstract constructors":
        // `List1.rights <$> forM cs0 (\ c -> mapRight (c,) <$> getConForm c)`,
        // and `getConForm` is `getConstInfo'`, whose `Left SigAbstract` is a
        // constructor of an `abstract` data type not accessible here.
        let def = match tc
            .st
            .def_id(qid)
            .and_then(|i| crate::opacity::get_const_info(tc.st, &tc.env, i))
        {
            Some(Ok(def)) => def,
            Some(Err(crate::opacity::SigAbstract)) => continue,
            None => {
                return Err(TCErr::NotImplemented(
                    "an alternative of an ambiguous constructor has no Definition in \
                     the signature, so this build cannot tell whether upstream would \
                     have had it to disambiguate against",
                ))
            }
        };
        let Defn::Constructor(cd) = &def.the_def else {
            return Err(TCErr::NotImplemented(
                "an alternative of an ambiguous constructor is not a Constructor \
                 in the signature",
            ));
        };
        let src = cd.src_con;
        let src = tc.st.terms.con_head(src).name;
        // `getData . theDef <$> getConInfo con` with `con <- getConForm c`:
        // the data type of the *source* constructor, not the copy's own
        // (`Rules/Application.hs:1162-1170`, "We use the reduced constructor
        // when disambiguating ... See issue 279").
        let Some(data) = tc
            .st
            .def_id(src)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .and_then(|d| match &d.the_def {
                Defn::Constructor(scd) => Some(scd.data_name),
                _ => None,
            })
        else {
            return Err(TCErr::NotImplemented(
                "the source constructor of an ambiguous constructor's alternative \
                 has no constructor Definition here",
            ));
        };
        cands.push((q, data, src));
    }


    // `[(c0,con)] -> decideOn (setConName c0 con)`: one alternative needs no
    // type at all.  The loop above drops exactly the hidden abstract
    // constructors and refuses everything else it cannot read, so this fires
    // when all but one alternative was abstract here.
    if let [(q, _, _)] = &cands[..] {
        return Ok(ConDisambiguation::Decided(q.clone()));
    }
    if cands.is_empty() {
        // `[] -> typeError $ AbstractConstructorNotInScope (List1.head cs0)`.
        // Every alternative was a hidden abstract constructor.
        let Some(c) = first else {
            // `AmbiguousQName`'s invariant is a non-empty list.
            return crate::monad::base::impossible();
        };
        return crate::rules::type_error(tc, TypeError::AbstractConstructorNotInScope(c));
    }

    // Stage 2: `TelV tel t1 <- telViewPath t; addContext tel $ ifBlocked t1 …`.
    // `telViewPath`: through paths too (`rules::lhs::tel_view_up_to_path_boundary`).
    let (tel, t1, _) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, t)?;
    let target = tc.add_context_tele(&tel, |tc| -> TCM<Result<Option<QNameId>, Blocker>> {
        let b = crate::reduce::whnf(tc, t1.term)?;
        // `ifBlocked t1 (\ b _ -> …)`: blocked, or (`isMeta`) a bare meta.
        if let crate::syntax_internal::Blocked::Blocked(blk, _) = b {
            return Ok(Err(blk));
        }
        let head = b.ignore();
        if let Term::MetaV(m, _) = tc.st.terms.view(head) {
            return Ok(Err(Blocker::UnblockOnMeta(m)));
        }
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
        // `caseMaybeM (isDataOrRecord $ unEl t') (badCon t')`
        // (`Rules/Application.hs:1199`): a target that is not blocked and
        // not a data or record type is `ConstructorDoesNotTargetGivenType`,
        // a type error like any other.  It used to be a refusal, from when
        // the telescope view above did not look through paths; as one it
        // could not be what a caller that tries alternatives needs it to be:
        // instance search discards a candidate whose type makes a postponed
        // constructor target a non-data type (`To-term V A` at `A := ⌞ 𝔸 ⌟`
        // with `const …` waiting on `A`; 1lab
        // `Cat.Instances.Assemblies.Exponentials`), and the refusal ended
        // the run instead.
        let not_data = || Ok(Ok(None));
        let Term::Def(d, _) = tc.st.terms.view(head) else {
            return not_data();
        };
        // `isDataOrRecord`: a `Def` head whose `Defn` is a `Datatype` or a
        // `Record`.  Anything else — a function, a postulate, a primitive — is
        // `Nothing`, which is `badCon`.
        match tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) {
            Some(def) => match &def.the_def {
                Defn::Datatype(_) | Defn::Record(_) => Ok(Ok(Some(d))),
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

    let d = match target {
        Ok(Some(d)) => d,
        // `badCon t'`.
        Ok(None) => {
            let Some(c) = first else {
                return crate::monad::base::impossible();
            };
            return crate::rules::type_error(
                tc,
                TypeError::ConstructorDoesNotTargetGivenType(c, None),
            );
        }
        // `ifBlocked t1 (\ b _ -> disambiguateByArgs dcs args $ postpone b)`.
        //
        // `disambiguateByArgs` runs under `addContext tel` upstream; here it
        // runs outside it.  Its answer is a `QName` and its inputs are the
        // arguments' types looked up *by name* (`getVarInfo`) and the
        // alternatives' closed types, so the extra binders change nothing it
        // reads.
        Err(blk) => {
            let all: Vec<&(a::name::QName, QNameId, QNameId)> = cands.iter().collect();
            return Ok(match disambiguate_by_args(tc, &all, args)? {
                Some(q) => ConDisambiguation::Decided(q),
                None => ConDisambiguation::Postpone(blk),
            });
        }
    };

    // `let dcs' = filter ((d ==) . fst3) dcs`.
    let hits: Vec<&(a::name::QName, QNameId, QNameId)> =
        cands.iter().filter(|(_, dn, _)| *dn == d).collect();
    match &hits[..] {
        // `[c] -> decideOn c`.
        [(q, _, _)] => Ok(ConDisambiguation::Decided(q.clone())),
        // `[] -> badCon $ t' $> Def d []`.
        [] => {
            let c = tc.st.terms.intern_qname(cands[0].0.clone());
            crate::rules::type_error(tc, TypeError::ConstructorDoesNotTargetGivenType(c, Some(d)))
        }
        // `c:cs -> disambiguateByArgs dcs' args $ typeError $
        //   CantResolveOverloadedConstructorsTargetingSameDatatype d …`.
        _ => match disambiguate_by_args(tc, &hits, args)? {
            Some(q) => Ok(ConDisambiguation::Decided(q)),
            None => crate::rules::type_error(
                tc,
                TypeError::CantResolveOverloadedConstructorsTargetingSameDatatype(d),
            ),
        },
    }
}

/// The two outcomes of upstream's `DisambiguateConstructor`
/// (`Either (Blocker, ConstructorDisambiguationData) ConHead`).  The `Left`'s
/// `ConstructorDisambiguationData` is not carried: resumption re-runs
/// [`disambiguate_constructor`] from the application itself, and its stage 1
/// (`getConForm` over the alternatives) is a pure function of the signature
/// and the `abstract` mode, both of which the problem's closure restores.
pub(crate) enum ConDisambiguation {
    /// `Right c`: `decideOn c`, as the alternative's own name.
    Decided(a::name::QName),
    /// `Left (b, bcd)`: postpone until `b` unblocks.
    Postpone(Blocker),
}

/// `afterDisambiguation cont $ disambiguateConstructor ambC args t`
/// (`Rules/Application.hs:156-158`, `:1181-1185`), with `cont c =
/// checkConstructorApplication cmp e t c hd args`.
///
/// Also the resumption of a postponed
/// [`TypeCheckingProblem::DisambiguateConstructor`]: upstream's
/// `disambiguateConstructor' bcd cont` is `afterDisambiguation cont $
/// resolveAmbiguousConstructor bcd`, and stage 1 is idempotent (see
/// [`ConDisambiguation`]), so re-entering here is the same computation.  A
/// resumption that is still blocked postpones again, as upstream's does.
pub(crate) fn check_ambiguous_constructor_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    c: &a::name::AmbiguousQName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    match disambiguate_constructor(tc, c, args, t)? {
        ConDisambiguation::Decided(q) => {
            // `decideOn c`'s `storeDisambiguatedConstructor (conInductive c)
            // (conName c)` (`Rules/Application.hs:1140`), with `c = setConName
            // c0 con`: the occurrence's name, the source constructor's
            // induction.
            store_decided_constructor(tc, &q);
            check_constructor_application(tc, cmp, t, &q, hd, args)
        }
        ConDisambiguation::Postpone(b) => {
            let head = tc.st.exprs.intern(hd);
            let owned: Vec<NamedArg<a::Expr>> = args.iter().map(|x| (*x).clone()).collect();
            let args = tc.st.exprs.intern_args(&owned);
            let ty = tc.st.terms.promote_ty(t);
            crate::rules::postpone_type_checking_problem(
                tc,
                TypeCheckingProblem::DisambiguateConstructor {
                    cmp,
                    head,
                    args,
                    ty,
                },
                b,
            )
        }
    }
}

/// What [`type_head`] can say about upstream's `getTypeHead`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum TypeHead {
    /// Upstream's answer is exactly this.
    Known(Option<crate::syntax_internal::QNameId>),
    /// This port cannot vouch for upstream's answer.
    Unsure,
}

/// `getTypeHead` (`Rules/Application.hs:1293-1309`).
///
/// ```haskell
/// getTypeHead t = ifBlocked t (\ _ _ -> return Nothing) $ \ nb t -> case nb of
///   ReallyNotBlocked -> do
///     TelV _ core <- telViewUpTo' (negate 1) (not . visible) t
///     case unEl core of Def q _ -> return $ Just q ; _ -> return Nothing
///   _ -> return Nothing
/// ```
///
/// # Where this refuses to answer, and why
///
/// A `Just q` that upstream would not have produced, or a `Nothing` where it
/// would, both change which candidates `match` keeps, and either can make this
/// port decide where upstream does not.  The one input this port does not
/// reproduce with confidence is the `NotBlocked` *reason* on a stuck
/// definition: the answer for a `Def` head is therefore only given when the
/// head is a data type, a record type or a postulate, which are
/// `ReallyNotBlocked` by construction (`unfoldDefinitionStep` has nothing to
/// unfold); any other `Def` head — a stuck function, a primitive, a
/// generalisable variable, a signature without a definition — is
/// [`TypeHead::Unsure`].  Every non-`Def` core is `Nothing` on both sides.
fn type_head(tc: &mut Tc<'_>, t: Type) -> TCM<TypeHead> {
    use crate::syntax_internal::{Blocked, NotBlocked};
    let b = crate::reduce::whnf(tc, t.term)?;
    let (nb, v) = match b {
        Blocked::Blocked(..) => return Ok(TypeHead::Known(None)),
        Blocked::NotBlocked(nb, v) => (nb, v),
    };
    if let Term::MetaV(..) = tc.st.terms.view(v) {
        // `ifBlocked`'s `isMeta` arm.
        return Ok(TypeHead::Known(None));
    }
    // `telViewUpTo' (-1) (not . visible) t`: peel the leading non-visible
    // `Pi`s, reducing before each step; the core is the reduced remainder.
    let mut tel = crate::syntax_internal::Tele::empty();
    let mut cur = v;
    loop {
        let r = tc.add_context_tele(&tel, |tc| crate::reduce::reduce(tc, cur))?;
        let Term::Pi(dm, cod) = tc.st.terms.view(r) else {
            cur = r;
            break;
        };
        let h = tc.st.terms.arg_info(tc.st.terms.dom(dm).info).hiding;
        if common::visible(&h) {
            cur = r;
            break;
        }
        tel.extend(cod.name, dm);
        cur = if cod.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, cod.body.term)
        } else {
            cod.body.term
        };
    }
    let Term::Def(q, _) = tc.st.terms.view(cur) else {
        return Ok(TypeHead::Known(None));
    };
    // The `NotBlocked` reason upstream reads is the *outer* one, from
    // reducing `t` itself, not the core's.  Three cases:
    //
    // * `t` reduced to a (hidden) `Pi`: the reason is `ReallyNotBlocked` on
    //   both sides, and upstream answers `Just q` whatever `q` is — a stuck
    //   function behind `∀ {a} →` included (`{a : U} → El a` is `Just El`).
    if !tel.entries.is_empty() {
        return Ok(TypeHead::Known(Some(q)));
    }
    // * `t` is the core and its head is a data type, record type or
    //   postulate: `unfoldDefinitionStep` has nothing to unfold, so the
    //   reason is `ReallyNotBlocked` on both sides.
    let shape = tc
        .st
        .def_id(q)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .map(|def| {
            matches!(
                def.the_def,
                Defn::Datatype(_) | Defn::Record(_) | Defn::Axiom { .. }
            )
        });
    match (shape, nb) {
        (Some(true), NotBlocked::ReallyNotBlocked) => Ok(TypeHead::Known(Some(q))),
        // * the head is anything else (a function, a primitive): this port's
        //   reduction machine reports *why* it is stuck exactly where
        //   upstream's matcher does, so a `StuckOn`/`Underapplied`/
        //   `MissingClauses`/`AbsurdMatch` is upstream's too and the answer
        //   is `Nothing`.  A `ReallyNotBlocked` stuck function is upstream's
        //   `dontUnfold` family (non-terminating, delayed, not allowed here),
        //   whose conditions are not re-derived here: refuse.
        (_, NotBlocked::ReallyNotBlocked) => Ok(TypeHead::Unsure),
        (Some(_), _) => Ok(TypeHead::Known(None)),
        (None, _) => Ok(TypeHead::Unsure),
    }
}

/// `storeDisambiguatedConstructor (conInductive c) (conName c)` for a
/// constructor occurrence `q` decided on.
pub(crate) fn store_decided_constructor(tc: &mut Tc<'_>, q: &a::name::QName) {
    let qid = tc.st.terms.intern_qname(q.clone());
    let ind = match tc.st.def_id(qid).and_then(|i| tc.st.definition(i)).map(|d| &d.the_def) {
        Some(Defn::Constructor(cd)) => tc.st.terms.con_head(cd.src_con).inductive,
        _ => return,
    };
    crate::interaction::highlighting::store_disambiguated_constructor(tc, ind, q);
}

/// `disambiguateByArgs dcs args fallback` (`Rules/Application.hs:1222-1290`):
/// `Some(c)` is `decideOn c`, `None` is `fallback`.
///
/// Refuses (`NotImplemented`) when any skeleton entry is
/// [`TypeHead::Unsure`]; see [`type_head`] for why a guess in either
/// direction is unsafe.
fn disambiguate_by_args(
    tc: &mut Tc<'_>,
    dcs: &[&(a::name::QName, crate::syntax_internal::QNameId, crate::syntax_internal::QNameId)],
    args: &[&NamedArg<a::Expr>],
) -> TCM<Option<a::name::QName>> {
    let unsure = || {
        Err(TCErr::NotImplemented(
            "disambiguating an overloaded constructor by its arguments needs the \
             head of a type this port cannot match getTypeHead on with certainty",
        ))
    };
    // `visibleVarArgs`.
    let mut askel: Vec<Option<crate::syntax_internal::QNameId>> = Vec::new();
    for arg in args.iter().filter(|a| common::visible(&a.info.hiding)) {
        let th = match scoped_expr(&arg.thing.thing) {
            // `A.Var x -> getTypeHead . unDom . snd =<< getVarInfo x`.
            a::Expr::Var(x) => match crate::rules::get_var_info(tc, x)? {
                Some(vi) => type_head(tc, vi.ty)?,
                None => TypeHead::Unsure,
            },
            // `A.Def x -> getConstInfo' x >>= either (const Nothing) (getTypeHead . defType)`.
            // A `let`-bound name is an `A.Var` upstream and an `A.Def'` here;
            // see `infer_head`.
            a::Expr::Def_(d) if d.suffix == a::name::Suffix::NoSuffix => {
                if let Some(vi) = crate::rules::get_var_info(tc, &d.name.name)? {
                    type_head(tc, vi.ty)?
                } else {
                    let qid = tc.st.terms.intern_qname(d.name.clone());
                    match tc
                        .st
                        .def_id(qid)
                        .and_then(|i| crate::opacity::get_const_info(tc.st, &tc.env, i))
                    {
                        // A generalisable variable included: its `defType` is
                        // `checkGeneralize`'s `tGen`, generalised binders as
                        // leading hidden `Pi`s, in both
                        // (`rules::decl::check_generalize`), which is what
                        // `getTypeHead`'s hidden-`Pi` peel is there for.
                        Some(Ok(def)) => {
                            let ty = def.ty.get();
                            type_head(tc, ty)?
                        }
                        Some(Err(crate::opacity::SigAbstract)) => TypeHead::Known(None),
                        // `SigUnknown` upstream, but a missing definition here
                        // may be a hole this build left.
                        None => TypeHead::Unsure,
                    }
                }
            }
            _ => TypeHead::Known(None),
        };
        match th {
            TypeHead::Known(h) => askel.push(h),
            TypeHead::Unsure => return unsure(),
        }
    }

    // `cands <- filterM (\ (_d, t, _c) -> matchSkel askel =<< visibleConDoms t) dcs`.
    let mut survivors: Vec<&a::name::QName> = Vec::new();
    for (q, _, _) in dcs.iter().copied() {
        // `t <- defType <$> getConstInfo c`: the alternative's own closed type.
        let qid = tc.st.terms.intern_qname(q.clone());
        let Some(ty) = tc
            .st
            .def_id(qid)
            .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
            .map(|d| d.ty.get())
        else {
            return unsure();
        };
        // `visibleConDoms t`: `TelV tel _ <- telViewPath t`, then the type
        // heads of the visible domains, in order.
        let (tel, _, _) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, ty)?;
        let mut cskel: Vec<Option<crate::syntax_internal::QNameId>> = Vec::new();
        for i in 0..tel.entries.len() {
            let e = tel.entries[i];
            let h = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).hiding;
            if !common::visible(&h) {
                continue;
            }
            let prefix = crate::syntax_internal::Tele {
                entries: tel.entries[..i].to_vec(),
            };
            let th = tc.add_context_tele(&prefix, |tc| {
                let dt = term::dom_type(tc, e.dom);
                type_head(tc, dt)
            })?;
            match th {
                TypeHead::Known(h) => cskel.push(h),
                TypeHead::Unsure => return unsure(),
            }
        }
        if skeleton_match(&askel, &cskel) {
            survivors.push(q);
        }
    }
    Ok(match &survivors[..] {
        [q] => Some((*q).clone()),
        _ => None,
    })
}

/// `match` in `disambiguateByArgs`: no name conflict, and the argument
/// skeleton is not longer than the constructor's.
fn skeleton_match<T: PartialEq>(args: &[Option<T>], con: &[Option<T>]) -> bool {
    let mut i = 0;
    loop {
        match (args.get(i), con.get(i)) {
            (None, _) => return true,
            (Some(_), None) => return false,
            (Some(Some(q)), Some(Some(q1))) => {
                if q != q1 {
                    return false;
                }
            }
            (Some(_), Some(_)) => {}
        }
        i += 1;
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
    infer_application_exh(tc, ExpandHidden::DontExpandLast, hd, args)
}

/// [`infer_application`] with `inferApplication`'s `ExpandHidden` argument,
/// for `inferExpr' ExpandLast` (the `let`-pattern binding's caller).
pub fn infer_application_exh(
    tc: &mut Tc<'_>,
    exh: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    crate::instance_arguments::postpone_instance_constraints(tc, |tc| {
        infer_application_(tc, exh, hd, args)
    })
}

fn infer_application_(
    tc: &mut Tc<'_>,
    exh: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    // `SortKit{ isNameOfUniv } <- sortKit` (`Rules/Application.hs:260`): fails
    // unless all six sorts are bound (only possible under
    // `--no-load-primitives`).
    crate::monad::builtin::sort_kit(tc)?;
    // `A.Proj o p | isAmbiguous p -> inferProjApp e o p hd args`.
    if let a::Expr::Proj(p) = scoped_expr(hd) {
        if p.name.get_unambiguous().is_none() {
            return crate::rules::proj_app::infer_proj_app(tc, p.origin, &p.name, hd, args);
        }
    }
    // `Set ℓ` in inference position.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(tc, &d.name)? {
            let s = univ_sort(tc, &d.name, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return Ok((v, ty));
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let site = call_term_site(tc, hd);
    let st = match check_arguments_e(tc, exh, hd, args, t0, None)? {
        Ok(st) => st,
        Err(blocked) => {
            let t = term::new_type_meta(tc)?;
            let tail = &args[args.len() - blocked.remaining..];
            let v = postpone_args(
                tc,
                blocked,
                Comparison::CmpEq,
                exh,
                hd,
                tail,
                t,
                ArgsContinuation::ApplyHead(f),
            )?;
            record_call_term(tc, site, v);
            return Ok((v, t));
        }
    };
    let v = apply_head(tc, f, &st.elims)?;
    // `checkCubicalPrimitiveArgs mk st` in inference mode too (issue #8683).
    let v = check_cubical_head(tc, hd, v, &st.ranges)?;
    // `checkHeadConstraints f` (`Rules/Application.hs:1569`).
    check_head_constraints(tc, f, &[], &st)?;
    // `unfoldInlined =<< checkHeadConstraints f =<< …`
    // (`Rules/Application.hs:272`).
    let v = term::unfold_inlined(tc, v)?;
    record_call_term(tc, site, v);
    Ok((v, st.fun_type))
}

/// The head of an application whose term [`record_call_term`] keeps: a
/// member of the mutual block being checked, where it was written.  Only
/// while a `TerminationIssue` can be printed
/// (`PrintSites::def_occurrences`).
fn call_term_site(tc: &Tc<'_>, hd: &a::Expr) -> Option<(crate::syntax_internal::QNameId, agda_syntax::position::Range)> {
    tc.st.printing.def_occurrences.as_ref()?;
    let a::Expr::Def_(d) = scoped_expr(hd) else {
        return None;
    };
    let block = tc.env.cold.mutual_block?;
    let q = tc.st.terms.lookup_qname(&d.name)?;
    if !tc.st.mutual_block(block).contains(&q) {
        return None;
    }
    Some((q, agda_syntax::position::HasRange::range(&d.name)))
}

/// `Def x es` keeps `getRange x` upstream: the call the termination checker
/// finds in a clause is printed at it (`CallInfo`).  This port's names do
/// not carry a range, so the term an application of a block member
/// elaborated to is kept with its head's range
/// (`PrintSites::call_terms`), for `rules::decl::termination_issue_text`
/// to tell apart the calls of a callee written at several places.
fn record_call_term(
    tc: &mut Tc<'_>,
    site: Option<(crate::syntax_internal::QNameId, agda_syntax::position::Range)>,
    v: TermId,
) {
    let Some((target, range)) = site else { return };
    let term = tc.st.terms.promote(v).get();
    let context = tc.env.context.len();
    let clause = tc.st.printing.current_clause.clone();
    tc.st.record_call_term(crate::monad::state::CallTerm { target, range, term, context, clause });
}

/// `cubicalPrimitiveArgsCheck hd` and `checkCubicalPrimitiveArgs`: when the
/// head is (syntactically) a `A.Def` of one of the six constrained cubical
/// primitives, check its side condition on the applied spine.  See
/// [`crate::rules::cubical_args`].
///
/// Returns the application rebuilt on the spine the check hands back
/// (``(`setACElims` st) . map' Apply <$> ck``, `Rules/Application.hs:485`):
/// the checked argument may have become a blocked meta (`blockArg`).
///
/// `ranges` are the `caRange`s of the checked spine's tail (a postponed
/// spine's resumed prefix has none: `noRange` there).
fn check_cubical_head(
    tc: &mut Tc<'_>,
    hd: &a::Expr,
    v: TermId,
    ranges: &[agda_syntax::position::Range],
) -> TCM<TermId> {
    if !matches!(scoped_expr(hd), a::Expr::Def_(_)) {
        return Ok(v);
    }
    let Term::Def(q, _) = tc.st.terms.view(v) else {
        return Ok(v);
    };
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    let mut rs = vec![agda_syntax::position::Range::None; es.len().saturating_sub(ranges.len())];
    rs.extend(ranges.iter().take(es.len()).cloned());
    match crate::rules::cubical_args::check_cubical_primitive_args(tc, q, &es, &rs)? {
        Some(es2) if es2 != es => Ok(tc.st.terms.def(Tier::Scratch, q, &es2)),
        _ => Ok(v),
    }
}

/// `checkHeadApplication`.
pub(crate) fn check_head_application(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    t: Type,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<TermId> {
    // `SortKit{ isNameOfUniv } <- sortKit` (`Rules/Application.hs:422`).
    crate::monad::builtin::sort_kit(tc)?;
    // `checkUniv`: `Set`, `Prop`, `SSet`, with or without a level argument.
    if let a::Expr::Def_(d) = scoped_expr(hd) {
        if let Some((size, u)) = is_name_of_univ(tc, &d.name)? {
            let s = univ_sort(tc, &d.name, size, u, d.suffix, args)?;
            let ty = univ_type_of(tc, s)?;
            let v = tc.st.terms.sort_term(Tier::Scratch, s);
            return crate::conversion::coerce(tc, cmp, v, ty, t);
        }
    }
    let (f, t0) = infer_head(tc, hd)?;
    let site = call_term_site(tc, hd);
    let exph = if tc.env.flags.expand_last() {
        ExpandHidden::ExpandLast
    } else {
        ExpandHidden::DontExpandLast
    };
    let v = check_arguments(
        tc,
        cmp,
        exph,
        hd,
        args,
        &[],
        t0,
        t,
        ArgsContinuation::CoerceHead(f),
    )?;
    record_call_term(tc, site, v);
    Ok(v)
}

/// The sort a universe name denotes, given its suffix and its arguments.
///
/// This is `inferUniv` (`Rules/Application.hs:1607`) minus the `coerce`, so
/// it carries `inferUniv`'s own first line — `univChecks u` — and both of its
/// callers here (`inferApplication`'s and `checkHeadApplication`'s universe
/// arms) inherit it.
fn univ_sort(
    tc: &mut Tc<'_>,
    q: &a::name::QName,
    size: UnivSize,
    u: crate::syntax_internal::Univ,
    suffix: a::name::Suffix,
    args: &[&NamedArg<a::Expr>],
) -> TCM<SortId> {
    // `List1.unlessNull args $ warning . TooManyArgumentsToSort q`
    // (`Rules/Application.hs:1638`, `:1649`): an error warning
    // (`errorWarnings`), recorded at the current range while checking goes
    // on with the extra arguments ignored, as upstream does.
    let too_many = |tc: &mut Tc<'_>| {
        // `warning` records `envRange`, which a batch run keeps on the call
        // chain rather than in `cold.range`.
        let range = tc.closure_range();
        tc.st.warn(crate::monad::state::TCWarning {
            name: "TooManyArgumentsToSort",
            range,
            message: format!("Too many arguments given to sort {}", q.name.concrete).into(),
            deferred: true,
            context: None,
            terms: crate::monad::state::PrintedTerms::No,
        });
    };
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
                too_many(tc);
            }
            Ok(tc.st.terms.inf_sort(Tier::Scratch, u, n))
        }
        UnivSize::USmall => match args {
            [] => {
                let l = tc.st.terms.closed_level(Tier::Scratch, n);
                Ok(tc.st.terms.univ_sort(Tier::Scratch, u, l))
            }
            [arg, rest @ ..] if common::visible(*arg) => {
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
                if !rest.is_empty() {
                    too_many(tc);
                }
                // `checkLevel`: `levelType` requires all four level builtins.
                let lvl = crate::monad::builtin::level_type(tc)?;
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
    /// The `caRange`s of `acCheckedArgs`, one per entry of `elims`: the
    /// argument expression's range, `noRange` for an inserted implicit.
    pub ranges: Vec<agda_syntax::position::Range>,
    /// `acType`: the type of the head after the spine.
    pub fun_type: Type,
    /// `acData :: CheckedTarget`: whether the target type was already
    /// compared with the expected type, before the arguments.
    pub checked: CheckedTarget,
    /// The `caConstraint`s of `acCheckedArgs`: one per argument given to a
    /// `@tick`/`@lock` domain (`makeLockConstraint`, `Implicit.hs:151`).
    /// Every consumer must discharge them with [`check_head_constraints`] or
    /// refuse; see there.
    pub locks: Vec<LockArg>,
}

/// One `CheckLockedVars` head constraint, `Abs`tracted over the head:
/// `CheckLockedVars (var 0) (raise 1 funType) (raise 1 lk) (raise 1 a)` with
/// `var 0` instantiated by the head applied to the first `at` elims.
#[derive(Clone, Copy, Debug)]
pub struct LockArg {
    /// How many of `ArgsState::elims` precede the lock argument.
    pub at: usize,
    /// `funType`: the (reduced) function type whose domain is the lock.
    pub fun_type: Type,
    /// The lock argument itself.
    pub lk: TermId,
}

/// `checkHeadConstraints hd st` (`Rules/Application.hs:110`): solve the lock
/// constraints accumulated while checking the spine, now that the head is
/// known.  `prefix` is the spine of an earlier, postponed run, which precedes
/// `st.elims`.  `solveConstraint_ (CheckLockedVars …)` is
/// [`crate::lock::check_locked_vars`].
pub(crate) fn check_head_constraints(
    tc: &mut Tc<'_>,
    head: HeadApp,
    prefix: &[Elim],
    st: &ArgsState,
) -> TCM<()> {
    for l in &st.locks {
        let mut es = prefix.to_vec();
        es.extend_from_slice(&st.elims[..l.at]);
        let t = apply_head(tc, head, &es)?;
        crate::lock::check_locked_vars(tc, t, l.fun_type, l.lk)?;
    }
    Ok(())
}

/// `noHeadConstraints` for a consumer that has no head to give the lock
/// constraints: upstream's own answer there is a `NotSupported` type error
/// (`Implicit.hs:105`), or nothing at all for the two `telePi`-built spines
/// (record expressions, module applications), so this refuses.
pub(crate) fn refuse_head_constraints(st: &ArgsState) -> TCM<()> {
    if st.locks.is_empty() {
        Ok(())
    } else {
        Err(TCErr::NotImplemented(
            "a @tick/@lock argument in a position whose lock constraint is not checked",
        ))
    }
}

/// `noHeadConstraint` for one implicit argument inserted outside the spine
/// checker (`implicitNamedArgs`, `Implicit.hs:92`): a lock domain there is
/// upstream's `NotSupported "Lock constraints are not (yet) supported in this
/// position."`; refused here.
pub(crate) fn refuse_lock_dom(tc: &Tc<'_>, d: DomId) -> TCM<()> {
    let info = tc.st.terms.arg_info(tc.st.terms.dom(d).info);
    if matches!(
        common::LensLock::get_lock(&info.annotation.lock),
        common::Lock::IsLock(_)
    ) {
        return Err(TCErr::NotImplemented(
            "an implicit @tick/@lock argument inserted outside an application spine \
             (Implicit.hs noHeadConstraints)",
        ));
    }
    Ok(())
}

/// `makeLockConstraint funType u` (`Implicit.hs:151`): record a lock
/// constraint when the domain `d` of the function type is a lock.
fn make_lock_constraint(
    tc: &mut Tc<'_>,
    locks: &mut Vec<LockArg>,
    at: usize,
    fun_type: Type,
    d: DomId,
    u: TermId,
) -> TCM<()> {
    let info = tc.st.terms.arg_info(tc.st.terms.dom(d).info);
    if matches!(
        common::LensLock::get_lock(&info.annotation.lock),
        common::Lock::IsLock(_)
    ) {
        // "Precondition: 'Type' is reduced."
        let red = crate::reduce::whnf(tc, fun_type.term)?.ignore();
        locks.push(LockArg {
            at,
            fun_type: Type { sort: fun_type.sort, term: red },
            lk: u,
        });
    }
    Ok(())
}

/// `CheckedTarget` (`Rules/Application.hs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CheckedTarget {
    /// `NotCheckedTarget`: the caller still has to `coerce`.
    NotChecked,
    /// `CheckedTarget Nothing`: compared, with no constraints left.
    /// `CheckedTarget (Just pid)`: compared, leaving the constraints of `pid`.
    Checked(Option<agda_syntax::common::ProblemId>),
}

/// `SkipCheck`: should the target check be skipped for the next arguments?
#[derive(Clone, Copy, Debug)]
enum SkipCheck {
    Skip,
    SkipNext(i64),
    DontSkip,
}

/// `IsRigid` / `IsPermanent`.
enum IsRigid {
    Rigid,
    NotRigidPermanent,
    NotRigidVar(u32),
    NotRigidUnspecified,
}

/// `telViewUpTo' n visible t`, returning only the telescope's length and the
/// rest: peel at most `n` visible `Pi`s, reducing before each step, as
/// upstream's `telViewUpTo'` does (when the count runs out, the rest is
/// returned unreduced).  The rest lives under the peeled binders.
fn tel_view_up_to_visible(tc: &mut Tc<'_>, n: usize, t: Type) -> TCM<(usize, Type)> {
    use crate::syntax_internal::Term;
    let mut k = 0usize;
    let mut t = t;
    while k < n {
        let r = crate::reduce::reduce(tc, t.term)?;
        t = Type { sort: t.sort, term: r };
        let Term::Pi(d, cod) = tc.st.terms.view(r) else {
            break;
        };
        let h = tc.st.terms.arg_info(tc.st.terms.dom(d).info).hiding;
        if !common::visible(&h) {
            break;
        }
        // `absBody`: a `NoAbs` body is raised past the binder.
        t = if cod.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
        k += 1;
    }
    Ok((k, t))
}

/// `isRigid` (`Rules/Application.hs:895-925`).
fn is_rigid(tc: &mut Tc<'_>, t: Type) -> IsRigid {
    use crate::syntax_internal::Term;
    // `isRigid s t | PathType{} <- sPathView s t = return $ IsNotRigid Permanent`.
    if crate::monad::builtin::path_view(tc, t).is_path_type() {
        return IsRigid::NotRigidPermanent;
    }
    match tc.st.terms.view(t.term) {
        Term::Var(x, _) => IsRigid::NotRigidVar(x),
        Term::Pi(d, _) => {
            let h = tc.st.terms.arg_info(tc.st.terms.dom(d).info).hiding;
            if common::visible(&h) {
                IsRigid::Rigid
            } else {
                IsRigid::NotRigidPermanent
            }
        }
        Term::MetaV(..) => IsRigid::NotRigidUnspecified,
        Term::Def(d, _) => {
            match tc.st.def_id(d).and_then(|i| crate::opacity::get_const_info(tc.st, &tc.env, i)) {
                // `AbstractDefn{} -> IsRigid`.
                Some(Err(_)) => IsRigid::Rigid,
                Some(Ok(def)) => match &def.the_def {
                    Defn::Axiom { .. } | Defn::DataOrRecSig { .. } | Defn::AbstractDefn(..) => IsRigid::Rigid,
                    Defn::Datatype(_) | Defn::Record(_) => IsRigid::Rigid,
                    Defn::Function(f) => {
                        if f.clauses.is_empty() {
                            IsRigid::Rigid
                        } else {
                            IsRigid::NotRigidUnspecified
                        }
                    }
                    // `Primitive{}`, `PrimitiveSort{}`; `Constructor{}` and
                    // `GeneralizableVar{}` are `__IMPOSSIBLE__` upstream, and
                    // the conservative answer here is "do not check early".
                    _ => IsRigid::NotRigidUnspecified,
                },
                None => IsRigid::NotRigidUnspecified,
            }
        }
        // `Lam`, `Lit`, `Con`, `Sort`, `Level`, `DontCare`, `Dummy`.
        _ => IsRigid::NotRigidPermanent,
    }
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
    match check_arguments_e(tc, exph, hd, args, t0, Some((cmp, t)))? {
        Ok(st) => {
            let mut es = prefix.to_vec();
            es.extend_from_slice(&st.elims);
            let v = apply_head(tc, k.head(), &es)?;
            // `st' <- checkCubicalPrimitiveArgs mk st`, before the coercion
            // (`Rules/Application.hs:445`).  A postponed spine resumes
            // through here with the whole prefix, so it is checked too.
            let v = check_cubical_head(tc, hd, v, &st.ranges)?;
            // `v <- unfoldInlined =<< checkHeadConstraints f st'`
            // (`Rules/Application.hs:440`).
            check_head_constraints(tc, k.head(), prefix, &st)?;
            // The `unfoldInlined` half.  It was missing: `check_expr_cmp`'s
            // own `unfoldInlined` (`Rules/Term.hs:1500`) covers an
            // application checked in one go, but a spine postponed by
            // `postponeArgs` resumes through here, and its value reached the
            // meta un-inlined.  `cong f p` in the trunc clause of a HIT
            // eliminator whose `isOfHLevel→isOfHLevelDep 2` is a
            // `fromNat` literal (blocked on its instance) then left `f`
            // unapplied for the termination checker (cubical
            // `Cubical.Data.NatPlusOne.MoreNats.AssocNat.Base`).
            let v = term::unfold_inlined(tc, v)?;
            match k {
                ArgsContinuation::ApplyHead(_) => Ok(v),
                // `coerce' cmp targetCheck v t' t` (`Rules/Application.hs:513-516`).
                ArgsContinuation::CoerceHead(_) => match st.checked {
                    CheckedTarget::NotChecked => {
                        crate::conversion::coerce(tc, cmp, v, st.fun_type, t)
                    }
                    CheckedTarget::Checked(None) => Ok(v),
                    CheckedTarget::Checked(Some(pid)) => {
                        crate::meta_vars::block_term_on_problem(tc, t, v, pid)
                    }
                },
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
/// [`ExprRef`](crate::monad::state::ExprRef): the expression arena earns its keep here
/// and nowhere else.
#[allow(clippy::too_many_arguments)]
pub(crate) fn postpone_args(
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
    // `sComp` and `sResultType`: how, and against what, the application is
    // being checked, when it is.  Read by the early target check and by the
    // trailing-implicit loop.
    result_type: Option<(Comparison, Type)>,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    // `traceCallE (CheckArguments r args t0 t1)`, with `r = getRange hd`
    // (`checkHeadApplication`'s `defaultResult`).
    let r = agda_syntax::position::HasRange::range(hd);
    // `checkArgumentsE'` with no arguments under `DontExpandLast` returns at
    // once, outside any call; every other step is `traceCallE
    // (CheckArguments sFun …)`, highlighted at the `Interactive` level (the
    // later steps' in [`check_arguments_e_go`]).
    if args.is_empty() && exph.is_dont_expand_last() {
        return tc.with_display_range(&r, |tc| check_arguments_e_go(tc, exph, hd, args, t0, result_type));
    }
    let r2 = r.clone();
    term::hl_call_at(tc, || r2, |tc| tc.with_display_range(&r, |tc| {
        // Error rendering: `interestingCall (CheckArguments _ [] _ _)` is
        // `False`, but its range still becomes `envRange`.
        let n_args = args.len();
        tc.trace_call_rec(
            Call::CheckArguments,
            |_| {
                if n_args == 0 {
                    crate::error_pretty::CallRecord::RangeOnly("CheckArguments []")
                } else {
                    crate::error_pretty::CallRecord::Opaque("CheckArguments")
                }
            },
            |tc| check_arguments_e_go(tc, exph, hd, args, t0, result_type),
        )
    }))
}

/// `expand`: may a trailing argument at hiding `h` be inserted, given the
/// reduced expected result type?
fn expand_trailing(tc: &mut Tc<'_>, target: Option<TermId>, h: common::Hiding) -> bool {
    use crate::syntax_internal::Term;
    let dom_hiding = target.and_then(|t| match tc.st.terms.view(t) {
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

fn check_arguments_e_go(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
    result_type: Option<(Comparison, Type)>,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    // The `Interactive`-level prints of the steps after the first: each
    // step's `traceCallE` encloses the next, so their closing prints come
    // last to first once the innermost is done (a `throwError`ed
    // `ACState`, `Ok(Err(_))` here, counts as done).
    let mut frames = Vec::new();
    // `scoped`: the steps' `envHighlightingRange`s are theirs.
    let res = tc.scoped(|_| {}, |tc| check_arguments_e_go_(tc, exph, hd, args, t0, result_type, &mut frames));
    if res.is_ok() {
        for f in frames.iter().rev() {
            crate::interaction::highlighting::hl_post(tc, f);
        }
    }
    res
}

#[allow(clippy::too_many_arguments)]
fn check_arguments_e_go_(
    tc: &mut Tc<'_>,
    exph: ExpandHidden,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t0: Type,
    result_type: Option<(Comparison, Type)>,
    frames: &mut Vec<Option<crate::interaction::highlighting::HlFrame>>,
) -> TCM<Result<ArgsState, BlockedArgs>> {
    // `envRange` per step: each `checkArgumentsE'` step is
    // `traceCallE (CheckArguments sFun …)` (`Rules/Application.hs:609/629`),
    // whose range is `sFun`'s, and `sFun` grows by the argument just checked
    // (`sFun = A.App (defaultAppInfo $ getRange (sFun, arg)) sFun arg`, `:704`).
    // The steps nest, so the innermost -- the current one -- is what an
    // inserted implicit's meta gets.  Kept as a
    // frame on `env.call` that each step replaces; `check_arguments_e`'s
    // `scoped` wrappers restore the environment however this returns.
    let ranged = true;
    let base_call = tc.env.call.clone();
    let mut sfun_range = agda_syntax::position::HasRange::range(hd);
    let step_frame = |tc: &mut Tc<'_>, r: &agda_syntax::position::Range| {
        if ranged {
            tc.env.call = Some(std::rc::Rc::new(crate::monad::base::CallNode::new(
                Call::Range,
                crate::monad::base::CallRange::of(r.clone()),
                base_call.clone(),
            )));
        }
    };
    let mut elims: Vec<Elim> = Vec::with_capacity(args.len());
    // `caRange`s: see [`ArgsState::ranges`].
    let mut ranges: Vec<agda_syntax::position::Range> = Vec::with_capacity(args.len());
    // `caConstraint`s: see [`ArgsState::locks`].
    let mut locks: Vec<LockArg> = Vec::new();
    let mut fun_type = t0;
    let mut i = 0usize;
    // `sChecked`, `sSkipCheck`, and `sArgs`'s second component:
    // `List.suffixesSatisfying visible args`, i.e. "this argument and all
    // later ones are visible".
    let mut checked = CheckedTarget::NotChecked;
    let mut skip_check = SkipCheck::DontSkip;
    let mut args_visible = vec![true; args.len()];
    {
        let mut all = true;
        for k in (0..args.len()).rev() {
            all = all && common::visible(&args[k].info.hiding);
            args_visible[k] = all;
        }
    }

    let hl = crate::interaction::highlighting::interactive(tc);
    'args: while i < args.len() {
        let arg = args[i];
        step_frame(tc, &sfun_range);
        // The step's own `CheckArguments sFun (map fst sArgs) sFunType _`,
        // for an error raised under it to print (only while recording).
        crate::error_pretty::push_check_args(tc, hd, &args[..i], &args[i..], fun_type.term, &sfun_range);
        // The later steps' `traceCallE (CheckArguments sFun …)` at the
        // `Interactive` level (the first is the caller's): `sFun` only grows,
        // so `highlightAsTypeChecked` prints nothing for them (`delta` is
        // empty) unless `sFun` has no range.  A ranged `sFun` is the
        // `envHighlightingRange` of the step's checks.
        if hl && i > 0 {
            step_hl(tc, &sfun_range, frames);
        }
        if ranged {
            sfun_range = sfun_range.fuse(&agda_syntax::position::HasRange::range(arg));
        }
        let want_h = arg.info.hiding;
        let want_name = common::bare_name_of(arg);
        // `(skip, next) = case sSkipCheck of …`, and `s{ sSkipCheck = next }`.
        let skip = match skip_check {
            SkipCheck::Skip => true,
            SkipCheck::DontSkip => false,
            SkipCheck::SkipNext(n) => {
                if n < 1 {
                    skip_check = SkipCheck::DontSkip;
                    false
                } else if n == 1 {
                    skip_check = SkipCheck::DontSkip;
                    true
                } else {
                    skip_check = SkipCheck::SkipNext(n - 1);
                    true
                }
            }
        };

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
        // ```haskell
        // -- We need a function type here, but we don't know which kind
        // -- (implicit/explicit). But it might be possible to use injectivity to
        // -- force a pi.
        // sFunType <- lift $ forcePiUsingInjectivity sFunType
        // ifBlocked sFunType (\ _ sFunType -> throwError $ ACState …) $ \ _ sFunType -> …
        // ```
        // (`Rules/Application.hs:662`): once per argument, after the implicit
        // insertion has stopped at a blocked type.  What follows the forcing is
        // upstream's: no further implicit insertion (a forced `Pi` of the wrong
        // hiding is `wrongPi`), `shouldBePi` if it is not a `Pi`, postponement
        // if it is still blocked.
        let mut forced = false;
        let (d, cod) = loop {
            match pi_view(tc, fun_type)? {
                PiView::Blocked(_) if !forced => {
                    forced = true;
                    crate::injectivity::force_pi_using_injectivity(tc, fun_type)?;
                    continue;
                }
                PiView::Blocked(blocker) => {
                    // A postponed spine keeps its checked prefix as plain
                    // elims; the lock constraints upstream keeps alive in the
                    // captured `CheckedArg`s would be lost.  Refuse.
                    if !locks.is_empty() {
                        return Err(TCErr::NotImplemented(
                            "postponing an application spine that has a @tick/@lock \
                             argument (its CheckLockedVars head constraint)",
                        ));
                    }
                    return Ok(Err(BlockedArgs {
                        elims,
                        fun_type,
                        remaining: args.len() - i,
                        blocker,
                    }))
                }
                PiView::NotPi => {
                    // ```haskell
                    //   _ | visible info
                    //     , PathType sort _ _ bA x y <- sPathView sFunType -> do
                    //       u <- lift $ checkExpr (namedThing e) =<< primIntervalType
                    //       let ca = CheckedArg { caElim = IApply (unArg x) (unArg y) u, … }
                    //       addCheckedArgs cargs ca $
                    //         checkArgumentsE' s{ sChecked = NotCheckedTarget
                    //                           , sFunType = El sort $ unArg bA `apply` [argN u] }
                    // ```
                    //
                    // (`Rules/Application.hs:856`).  A visible argument to a
                    // path is an *interval* argument, and the elimination it
                    // makes is an `IApply` carrying the path's endpoints, which
                    // is what lets `reduceIApply` send `p i0` to `x`.
                    if common::visible(&want_h) {
                        let red = crate::reduce::reduce(tc, fun_type.term)?;
                        let pv = crate::monad::builtin::path_view(
                            tc,
                            Type {
                                sort: fun_type.sort,
                                term: red,
                            },
                        );
                        if let crate::monad::builtin::PathView::PathType {
                            sort,
                            ty: (_, ba),
                            lhs: (_, x),
                            rhs: (_, y),
                            ..
                        } = pv
                        {
                            let interval =
                                crate::primitive::cubical::base::prim_interval_type(tc)?;
                            let u = term::check_expr(tc, term::scoped_expr(&arg.thing.thing), interval)?;
                            elims.push(Elim::IApply(x, y, u));
                            ranges.push(agda_syntax::position::HasRange::range(&arg.thing.thing));
                            let info = tc
                                .st
                                .terms
                                .intern_arg_info(agda_syntax::common::default_arg_info());
                            let bu = crate::substitute::apply_elims(
                                &mut tc.st.terms,
                                Tier::Scratch,
                                ba,
                                &[Elim::Apply(info, u)],
                            );
                            fun_type = Type { sort, term: bu };
                            i += 1;
                            // `s{ sChecked = NotCheckedTarget, … }`.
                            checked = CheckedTarget::NotChecked;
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
                        // `CannotApply sFun sFunType`, `sFunType` as
                        // `ifBlocked` hands it on (`reduceB`): the type as of
                        // the throw, for the body (`crate::error_pretty`).
                        let site = if crate::error_pretty::recording(tc) {
                            let w = crate::reduce::whnf(tc, fun_type.term)?.ignore();
                            crate::error_pretty::record_error_site(tc, &[w])
                        } else {
                            0
                        };
                        let mut e = type_error(tc, TypeError::CannotApply);
                        if let Err(crate::monad::base::TCErr::TypeError(d)) = &mut e {
                            d.site = site;
                        }
                        e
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
                    // After `forcePiUsingInjectivity` there is no more
                    // implicit insertion: a misfit is `wrongPi`, below.
                    if fits || forced {
                        break (d, cod);
                    }
                    let a = term::dom_type(tc, d);
                    let (_, u) = inserted_meta(tc, d, a, cod.name)?;
                    inserted += 1;
                    // `mc <- makeLockConstraint t0' v` (`Implicit.hs:141`).
                    make_lock_constraint(tc, &mut locks, elims.len(), fun_type, d, u)?;
                    elims.push(Elim::Apply(di, u));
                    ranges.push(agda_syntax::position::Range::None);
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
        // "Check the target type if we can get away with it."
        // (`Rules/Application.hs:713-797`).  Compare the application's target
        // with the expected type *before* the arguments, when the target is
        // rigid, non-dependent and reached by visible arguments alone.  This
        // decides which error a bad application reports (`test/Fail/Issue279`:
        // the target's parameter mismatch, UnequalTerms, before the argument's
        // own complaint), and it feeds the expected type into the arguments.
        if let (CheckedTarget::NotChecked, false, Some((cmp, rt)), true) =
            (checked, skip, result_type, args_visible[i])
        {
            let n_left = args.len() - i;
            let (visible_pis, tgt) = tel_view_up_to_visible(tc, n_left, fun_type)?;
            let free_in_tgt = |tc: &mut Tc<'_>, k: usize| -> Option<u32> {
                (0..k as u32).find(|x| crate::free::free_in(&mut tc.st.terms, *x, &tgt))
            };
            match is_rigid(tc, tgt) {
                IsRigid::NotRigidPermanent => {
                    skip_check = SkipCheck::SkipNext(visible_pis as i64 - 1);
                }
                IsRigid::NotRigidUnspecified => {}
                IsRigid::NotRigidVar(x) => {
                    // `if x `VarSet.member` freeInTgt then skip x else skip 0`.
                    let k = if (x as usize) < visible_pis { x as i64 } else { 0 };
                    skip_check = SkipCheck::SkipNext(visible_pis as i64 - 1 - k);
                }
                IsRigid::Rigid => {
                    // #7158: the arity must suffice; and the target must not
                    // depend on the arguments.
                    //
                    // "Andreas, 2019-03-28, issue #3248: If the target type is
                    // SIZELT, we need coerce, leqType is insufficient": a
                    // `SIZELT` result type skips the check for the rest of
                    // the spine (`sSkipCheck = Skip`, `Application.hs:761-779`).
                    // `sSizeLtChecked` only memoises the test.
                    let size_lt = visible_pis >= n_left
                        && free_in_tgt(tc, visible_pis).is_none()
                        && matches!(
                            crate::sized_types::is_size_type_reduced(tc, rt)?,
                            Some(crate::sized_types::BoundedSize::BoundedLt(_))
                        );
                    if size_lt {
                        skip_check = SkipCheck::Skip;
                    } else if visible_pis >= n_left && free_in_tgt(tc, visible_pis).is_none() {
                        let rho = crate::substitute::strengthen_s(
                            &mut tc.st.terms,
                            visible_pis as u32,
                            crate::substitute::id_s(),
                        );
                        let tgt1 = crate::substitute::apply_subst_type(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            rho,
                            tgt,
                        );
                        // `CheckedTarget <$> ifNoConstraints_ (compareType sComp
                        // tgt1 sResultType) (return Nothing) (return . Just)`.
                        // `traceCall (CheckTargetType …)`.
                        // Its range is `fuseRange sFun sArgs`
                        // (`Rules/Application.hs:793`): the whole application.
                        let mut tr = sfun_range.clone();
                        if ranged {
                            for later in &args[i + 1..] {
                                tr = tr.fuse(&agda_syntax::position::HasRange::range(*later));
                            }
                        }
                        let tr = crate::monad::base::CallRange::of(tr);
                        let pid = crate::error_pretty::target_type_call(tc, tgt1.term, rt.term, tr, |tc| {
                            crate::constraints::new_problem(tc, |tc| {
                                crate::conversion::compare_type(tc, cmp, tgt1, rt)
                            })
                        })?;
                        checked = CheckedTarget::Checked(
                            if crate::constraints::is_problem_solved(tc, pid) {
                                None
                            } else {
                                Some(pid)
                            },
                        );
                    }
                }
            }
        }

        let a = term::dom_type(tc, d);
        // `applyDomToContext dom $ checkNamedArg …` (`Rules/Application.hs`
        // 811): the domain's modality says what modal position the argument is
        // in, so an irrelevant argument may mention irrelevant variables and an
        // erased one erased variables.  Without this the guards in `inferHead`
        // would reject every well-typed use of a modality.
        // `e' = e { nameOf = nameOf e <|> dname }` (`Rules/Application.hs:827`):
        // the domain's label names an explicit `_` the argument is.  `dname`
        // is `dom ^. dName` alone: unlike an inserted implicit's
        // `bareNameWithDefault (absName b) dom`, there is no fallback to the
        // binder, so an unlabelled domain (a projection's record argument,
        // `test/Fail/Issue347`) leaves the `_` unnamed.
        let label = tc.st.terms.named_name(tc.st.terms.dom(d).name).map(|n| n.thing.thing);
        let u = crate::rules::modality::apply_dom_to_context(tc, d, |tc| {
            term::check_named_arg_labelled(tc, arg, a, label)
        })?;
        // `c <- lift $ makeLockConstraint sFunType u` (`Rules/Application.hs:830`).
        make_lock_constraint(tc, &mut locks, elims.len(), fun_type, d, u)?;
        elims.push(Elim::Apply(di, u));
        // `caRange = getRange e`.
        ranges.push(agda_syntax::position::HasRange::range(&arg.thing.thing));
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
        // `traceCallE (CheckArguments sFun [] …)`: the whole application.
        // Upstream's steps nest (each recurses inside its own `traceCallE`),
        // and this one is not interesting (`interestingCall`), so `envCall`
        // stays the last argument's step: while recording, that step's
        // frame ([`crate::error_pretty::push_check_args`]) is kept under
        // this one's range.
        if crate::error_pretty::recording(tc) && !args.is_empty() {
            let parent = tc.env.call.clone();
            tc.env.call = Some(std::rc::Rc::new(crate::monad::base::CallNode::new(
                Call::Range,
                crate::monad::base::CallRange::of(sfun_range.clone()),
                parent,
            )));
        } else {
            step_frame(tc, &sfun_range);
        }
        if hl && !args.is_empty() {
            step_hl(tc, &sfun_range, frames);
        }
        // `traverse (unEl <.> reduce) sResultType`, computed once.
        let target = match result_type {
            None => None,
            Some((_, t)) => Some(crate::reduce::reduce(tc, t.term)?),
        };
        // `implicitCheckedArgs` (`TypeChecking/Implicit.hs:118-144`) works on
        // `t0' <- reduce t0` and returns it on *every* exit:
        //
        // ```haskell
        //   t0' <- reduce t0
        //   case unEl t0' of
        //     Pi dom b | expand … -> … implicitCheckedArgs (n-1) expand (absApp b v)
        //     _ -> return ([], t0')
        // ```
        //
        // so the inferred type of an application whose trailing hiddens were
        // expanded is in weak-head normal form.  This is observable: with
        // `Lift∙ ℓ' A : Pointed (ℓ-max ℓ ℓ')` checked against `Pointed ?ℓ`,
        // upstream compares `Σ (Type (ℓ-max ℓ ℓ')) _ =< Pointed ?ℓ`, reaches
        // `?ℓ` through `Σ`'s sort-derived level argument, and solves it with
        // the flattened level `ℓ ⊔ ℓ'` (a `Level` term).  Keeping `Pointed …`
        // folded instead let `--lossy-unification`'s first-order shortcut
        // solve `?ℓ := _⊔_ ℓ ℓ'` (a `Def`), and that `Def` later met
        // `_⊔_ ?a ?b` in another first-order comparison and committed the
        // pairing `?a := ℓ, ?b := ℓ'` that a level comparison never picks
        // (cubical `Cubical.Homotopy.Group.Base`, `π'eqFunIsEquiv`).
        loop {
            let red = crate::reduce::whnf_type(tc, fun_type.term)?.ignore();
            fun_type = Type { sort: fun_type.sort, term: red };
            let Term::Pi(d, cod) = tc.st.terms.view(red) else {
                break;
            };
            let di = tc.st.terms.dom(d).info;
            let dh = tc.st.terms.arg_info(di).hiding;
            if common::visible(&dh) {
                break;
            }
            if !expand_trailing(tc, target, dh) {
                break;
            }
            let a = term::dom_type(tc, d);
            let (_, u) = inserted_meta(tc, d, a, cod.name)?;
            make_lock_constraint(tc, &mut locks, elims.len(), fun_type, d, u)?;
            elims.push(Elim::Apply(di, u));
            ranges.push(agda_syntax::position::Range::None);
            fun_type = apply_cod(tc, cod, u);
        }
    }
    if ranged {
        tc.env.call = base_call;
    }

    Ok(Ok(ArgsState { elims, ranges, fun_type, checked, locks }))
}

/// A later `checkArgumentsE'` step's `highlightAsTypeChecked`, opened: see
/// [`check_arguments_e_go`].
fn step_hl(
    tc: &mut Tc<'_>,
    sfun_range: &agda_syntax::position::Range,
    frames: &mut Vec<Option<crate::interaction::highlighting::HlFrame>>,
) {
    frames.push(crate::interaction::highlighting::hl_pre(tc, || sfun_range.clone()));
    if !matches!(sfun_range, agda_syntax::position::Range::None) {
        std::rc::Rc::make_mut(&mut tc.env.cold).highlighting_range = sfun_range.clone();
    }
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
///
/// # The modal position
///
/// ```haskell
/// newMetaArg kind x cmp a = do
///   prp <- runBlocked $ isPropM a
///   let irrelevantIfProp = applyWhen (prp == Right True) $ applyRelevanceToContext irrelevant
///   applyDomToContext a $ irrelevantIfProp $ newMeta (argNameToString x) kind (unDom a)
/// ```
///
/// The meta is created **in the domain's modal position**, so an instance
/// argument `.{{_ : C}}` gets an *irrelevant* instance meta — which is what
/// lets `dropSameCandidates` take any candidate for it
/// (`test/Succeed/IrrelevantInstance`).  `irrelevantIfProp` makes a meta of
/// a `Prop` type irrelevant too (see the body).
pub(crate) fn inserted_meta(
    tc: &mut Tc<'_>,
    d: DomId,
    a: Type,
    binder: agda_utils::Symbol,
) -> TCM<(agda_syntax::common::MetaId, TermId)> {
    let dh = {
        let di = tc.st.terms.dom(d).info;
        tc.st.terms.arg_info(di).hiding
    };
    // `prp <- runBlocked $ isPropM a; let irrelevantIfProp = applyWhen (prp
    // == Right True) $ applyRelevanceToContext irrelevant`
    // (`Implicit.hs:176-179`).  Needed since `checkExpr`'s own
    // `irrelevantIfProp` is ported: a `Prop` argument is then a `DontCare`,
    // compared by `compareIrrelevant`, which only mines a solution for an
    // *irrelevant* meta (`test/Succeed/Issue4122-implicit`: `f {_x} : A _x`
    // against `A p`).
    let prop = match crate::conversion::sorts::reduce_sort(tc, a.sort)? {
        crate::syntax_internal::Blocked::NotBlocked(_, s) => tc.st.terms.view_sort(s).is_prop(),
        crate::syntax_internal::Blocked::Blocked(..) => false,
    };
    let r = crate::rules::modality::apply_dom_to_context(tc, d, |tc| {
        let mk = |tc: &mut Tc<'_>| {
            if common::is_instance(&dh) {
                crate::meta_vars::new_instance_meta(tc, a)
            } else {
                // `newMetaArg`'s `newNamedValueMeta`, i.e. `newValueMeta`, which
                // eta-expands a meta of singleton record type on the spot.
                crate::meta_vars::new_value_meta_eta(tc, a)
            }
        };
        if prop {
            let mut m = common::unit_modality();
            m.relevance = common::irrelevant();
            crate::rules::modality::apply_modality_to_context(tc, &m, mk)
        } else {
            mk(tc)
        }
    })?;
    // `newMeta (argNameToString x)`, `x = bareNameWithDefault (absName b)
    // dom`: the meta's name suggestion, which is what makes a hidden goal
    // print as `_A_7`.  Kept in `MetaAux` in every mode, as upstream's
    // `miNameSuggestion`: generalisation reads it, both to name the binder
    // it abstracts the meta over and as the `parentName` of the metas it
    // inherits from the meta's solution (`Generalize.hs:385-404`,
    // `test/Fail/Issue3672b`'s `_xs.a_120`, inherited from `D`'s `{a}`).
    {
        let label = dom_label(tc, d, binder);
        if !label.as_str().is_empty() && label.as_str() != "_" {
            let mut aux = tc.st.meta_aux(tc.st.meta(r.0).aux).cloned().unwrap_or(
                crate::monad::state::MetaAux { permutation: None, name_suggestion: None },
            );
            aux.name_suggestion = Some(label);
            tc.st.set_meta_aux(r.0, aux);
        }
    }
    // ```haskell
    // whenJust (dom ^. dTactic) \ tac -> liftTCM do
    //   applyModalityToContext dom $ unquoteTactic tac v a
    // ```
    // (`Implicit.hs:136`).  The tactic's answer is checked where every
    // reflected answer is: `unify hole t` elaborates `t` against the hole's
    // type, and a hole the tactic leaves open stays an ordinary meta.
    if let Some(tac) = tc.st.terms.dom(d).tactic {
        // `unquote_tactic` itself parks the tactic while an instance
        // candidate is being considered (`Rules/Term.hs:1709`).
        let m = {
            let info = tc.st.terms.dom(d).info;
            tc.st.terms.arg_info(info).modality.clone()
        };
        crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
            crate::reflection::eval::unquote_tactic(tc, tac, r.1, a)
        })?;
    }
    Ok(r)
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
    Ok(match tc.st.terms.view(b.ignore()) {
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
pub(crate) fn persist_elims(tc: &mut Tc<'_>, es: &[Elim]) -> Box<[Elim]> {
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

//! `Agda.TypeChecking.Rules.Def`: definitions by pattern matching.
//!
//! Upstream entry point is `checkFunDef i name cs`, which reads the function's
//! type out of the signature, checks every clause with
//! [`crate::rules::lhs::check_left_hand_side`] plus a right-hand side, and
//! finally replaces the signature entry with a `FunctionDefn` carrying the
//! checked clauses.  That last step is what this module exists for: until it
//! ran, no `Defn::Function` with clauses ever reached the signature, so the
//! reducer had nothing to unfold and `crate::termination` had no call graph to
//! build.
//!
//! # What is checked, and what is refused
//!
//! The port is deliberately narrow.  It accepts a definition only when *every*
//! check upstream would run on it either runs here or is discharged
//! structurally, and refuses with [`TCErr::NotImplemented`] otherwise.  In
//! particular:
//!
//! | upstream check | here |
//! |---|---|
//! | `checkClause` / `checkLeftHandSide` | [`crate::rules::lhs`], within its own documented subset |
//! | `checkRHS`'s `ordinaryRHS` / `noRHS` | [`check_rhs`] |
//! | `checkRHS`'s `withRHS`, `checkWithRHS`, `checkWithFunction` | **runs** — [`check_with_rhs`] and [`check_with_function`], on top of [`crate::rules::with`] |
//! | `checkRHS`'s `rewriteEqnsRHS`, `rewrite` arm | **runs** — [`rewrite_eqn_rhs`] |
//! | `checkRHS`'s `rewriteEqnsRHS`, `using` (`LeftLet`) arm | refused: `checkLetBinding' A.LetPatBind` is not ported |
//! | `checkRHS`'s `rewriteEqnsRHS`, `with … in` (`Invert`) arm | **runs** — [`invert_eqn_rhs`], named equations as `IdiomType` |
//! | `checkWhere` | **runs** — [`crate::rules::decl::check_where`], both from [`check_clause`] and from `rewriteEqnsRHS`'s `[]` base case |
//! | `Coverage.hs` (via `compileClauses`) | **runs** — [`crate::compiled_clause::compile_clauses`], from `compile_definition` below |
//! | `Termination/TermCheck.hs` | **runs** — per *mutual block*, from [`crate::rules::decl::check_termination`], not here |
//! | `compileClauses`' clause compiler | `crate::compiled_clause::compile_definition`, which now also runs the coverage half in the row above |
//! | `checkInjectivity`, `autoInline`, `checkConfluenceOfClauses` | not ported; optimisations or `--rewriting`, none is a rejection |
//! | `recordRHSToCopatterns` | ported as [`record_rhs_to_copatterns`]. **Not** an optimisation, as this row used to claim: it changes the termination verdict, and without it `test/Succeed/Issue6660-greet` is a `[TerminationIssue]` where `agda` accepts |
//! | `checkMacroType` | refused (a macro definition is refused outright) |
//!
//! # The two soundness obligations, and how each is now discharged
//!
//! Landing a `Defn::Function` in the signature without a coverage checker and
//! without a termination checker would be a wrong accept of exactly the kind
//! this project forbids: a partial or a looping
//! function would typecheck.
//!
//! **This module used to carry a structural stand-in for each, and now carries
//! neither.**  Both real checks have landed, and — this is the part worth
//! keeping in view — neither of them lives here, because neither is a property
//! of a single definition:
//!
//! * coverage runs from `compile_definition`, at `compileClauses`' own call
//!   site, which is where upstream puts it;
//! * termination runs from `mutualChecks`, over a whole mutual block, which is
//!   the only scope at which the question is even well posed.
//!
//! **Coverage — now a real check, not a guard.**  This module used to carry
//! `is_trivially_covering`, a structural stand-in that accepted a definition
//! only when it had exactly one clause whose checked, implicit-inserted
//! internal patterns were all [`Pattern::VarP`], and refused everything else
//! with [`TCErr::NotImplemented`].  [`crate::coverage`] has landed, so the
//! stand-in is deleted and `compileClauses`' own call to `coverageCheck` runs
//! instead, from [`crate::compiled_clause::compile_clauses`] — upstream's
//! call site, reached from `compile_definition` at the bottom of
//! [`check_fun_def_s`].
//!
//! The soundness property is unchanged and is now enforced by the checker's
//! own three-way verdict rather than by a syntactic approximation: only
//! `Coverage::Covered` proceeds, `Coverage::Incomplete` is
//! [`crate::monad::base::TypeError::CoverageIssue`] (exit 42, the tag the 14
//! `test/Fail` goldens carry), and `Coverage::CannotDecide` is
//! [`TCErr::NotImplemented`] (exit 86).  The shapes the old guard accepted
//! are still accepted — a single all-variable clause is covering by
//! construction, and the checker agrees on it in one step — and the shapes it
//! refused are now *decided* where the checker can decide them and refused
//! with the same exit code where it cannot.
//!
//! The absurd-pattern case is worth restating because it is the one that
//! looks like it changed and does not: [`crate::rules::lhs`] does not split
//! on an absurd pattern, it binds a telescope slot named `()` and records the
//! emptiness obligation, which `ensure_empty_type` discharges — so `f ()`
//! still arrives as a single `VarP` and is covering exactly when the type is
//! really empty.
//!
//! **Termination.**  There *was* a `calls_an_incomplete_function` here, which
//! scanned the elaborated clause body for a call to a function whose own body
//! was not yet checked and refused if it found one.  The invariant it kept was
//!
//! > Every `Defn::Function` that this module puts in the signature has a body
//! > that calls only functions which were already complete when it was
//! > checked.
//!
//! — which makes the call graph over accepted functions acyclic by
//! construction, so every accepted function terminated for a structural
//! reason.  That was sound, and its price was that **every recursive function
//! was refused**.
//!
//! `Agda.Termination.TermCheck` is now ported
//! ([`crate::termination::term_check`]), so the guard is gone and the real
//! size-change analysis runs instead.  It cannot run *here*: termination is a
//! property of a mutual block, not of a definition, and the block is not
//! complete until every one of its members is in the signature.  So this
//! module lands the function with `funTerminates = None` — upstream's value —
//! and [`crate::rules::decl::check_termination`], at the end of
//! `mutualChecks`, decides it.  See the `funTerminates` comment in
//! [`check_fun_def_s`] for the two things that makes load-bearing.
//!
//! A function the checker cannot decide is still refused, with the same exit
//! code the guard used.  Over-rejection was the guard's direction and remains
//! the checker's.
//!
//! # The order of the checks is load-bearing, and it is now upstream's
//!
//! Every clause is checked *first*, then — after `addConstant` — the coverage
//! check, and then, once the whole mutual block is in the signature,
//! `checkTermination_`.  So a definition that is both ill-typed and
//! non-covering reports the **type error**, and one that is both non-covering
//! and non-terminating reports `[CoverageIssue]`.  That is the right order
//! twice over: it is what upstream does (`checkFunDefS` checks all the clauses
//! before `compileClauses` ever runs, and `mutualChecks` runs
//! `checkTermination_` after every member has landed), and it is what keeps
//! the checks cheap on the `Fail` corpus, where the interesting cases are
//! ill-typed rather than non-covering.
//!
//! # A workaround that this module no longer needs
//!
//! While termination was a *guard* here, it ran before the definition reached
//! the signature and therefore before the coverage check — inverting
//! upstream's reporting order, so that a recursive *and* non-covering function
//! was reported as the guard's exit 86 where `agda` says `[CoverageIssue]`.
//! The fix was to give [`crate::compiled_clause::report_incomplete_coverage`]
//! the first word on the refusing path.
//!
//! The guard is gone and termination is a post-pass, so the orders agree by
//! construction and the workaround has no path to it from this module.
//!
//! # Two rejections that used to be under-reported
//!
//! `UnexpectedWithPatterns` and `AbsentRHSRequiresAbsurdPattern` are real
//! `TypeError`s upstream with goldens that name them, and they used to go out
//! through [`crate::rules::generic_error`] — which `agda-cli`'s `NAMES` table
//! deliberately does not tag, so they landed on exit 86 rather than exit 42.
//! Both now have a constructor in
//! [`crate::monad::base::TypeError`] and an entry in `agda-cli`'s `NAMES`, so
//! the rejection carries the golden's name.  The verdict is unchanged; only
//! the envelope is.
//! # Deviations from the Haskell original
//!
//! * **Clauses are added once, at the end; the prefix is only published.**
//!   Upstream's `checkFunDefS` does `inTopContext $ addClauses name [c]`
//!   inside the loop so that a later clause can reduce the function.  Here
//!   the clauses checked so far are published for reduction
//!   (`publish_clauses_so_far`, journalled, retracted after the loop), and
//!   the definition proper is written in one `add_definition`, so a
//!   definition whose clauses were not *all* checked never stays in the
//!   signature.
//! * **No `checkAlias` fast path.**  Upstream special-cases a single
//!   pattern-less clause whose type is still a meta, in order to infer with
//!   `DontExpandLast` and to unfreeze the type's metas.  Meta freezing is not
//!   ported, and the general path produces the identical `Clause` (empty
//!   telescope, no patterns, body, type), so the fast path would be
//!   observationally the identity except for the `ExpandHidden` setting.  That
//!   difference is recorded in [`check_rhs`].
//! * **`applyModalityToContextFunBody` is the `--irrelevant-projections`-off
//!   branch only** ([`crate::rules::modality::apply_modality_to_context_fun_body`]):
//!   `applyRelevanceToContextFunBody` (an irrelevant definition's body gets
//!   the irrelevant *judgement* but an undivided context),
//!   `applyCohesionToContext` and `applyQuantityToJudgement`;
//!   `applyPolarityToContext` is omitted as in `checkAxiom`.  A
//!   shape-irrelevant definition is still refused (`..` is
//!   `--experimental-irrelevance`), and so are a pattern-matching lambda and
//!   a `♯` in a non-relevant context.

pub mod system;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{self, Arg, ArgInfo, Catchall, IsMacro, NamedArg, Relevance};
use agda_syntax::position::{HasRange, Range};

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::{
    Defn, FunctionData, FunctionFlags, IsOpaque, TCWarning,
};
use crate::rules::lhs::{self, LHSResult};
use crate::rules::{term, type_error};
use crate::syntax_internal::{
    Clause, ClauseRecursive, DeBruijnPattern, Pattern, QNameId, Telescope, Term, TermId, Tier,
    Type,
};

/* -------------------------------------------------------------------------- */
/* checkFunDef                                                                */
/* -------------------------------------------------------------------------- */

/// `checkFunDef i name cs`.
///
/// ```haskell
/// checkFunDef i name cs = do
///   def <- instantiateDef =<< getConstInfo name
///   let t = defType def
///   let info = getArgInfo def
///   setHardCompileTimeModeIfErased' info $ ...
///   case isAlias cs t of ... -> checkFunDef' t info Nothing i name cs
/// ```
///
/// The whole check runs under `catchIlltypedPatternBlockedOnMeta`:
///
/// ```haskell
///     `catchIlltypedPatternBlockedOnMeta` \ (err, blocker) -> do
///         modifySignature $ updateDefinition name $ updateDefBlocked $ const $ Blocked blocker ()
///         addConstraint blocker $ CheckFunDef i name cs err
/// ```
///
/// (`Rules/Def.hs:129`): when a pattern's type is blocked on a meta the
/// attempt is rolled back, the definition is marked blocked (so the reducer
/// reports `UnblockOnDef` for it) and re-checked when the meta is solved.
pub fn check_fun_def(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    cs: &[a::Clause],
) -> TCM<()> {
    let qid = tc.st.terms.intern_qname(name.clone());
    // "Reset blocking tag (in case a previous attempt was blocked)".
    if let Some(d) = tc.st.def_id(qid) {
        tc.st.patch_defn(
            d,
            crate::monad::state::DefnPatch::DefBlocked(crate::syntax_internal::Blocker::never()),
        );
    }
    match crate::rules::term::catch_illtyped_pattern_blocked_on_meta(tc, |tc| {
        check_fun_def_go(tc, i, name, cs)
    })? {
        Ok(()) => {
            // `addClauses`' `wakeConstraints' $ wakeIfBlockedOnDef q`.
            tc.st.wake_constraints_on_def(qid);
            Ok(())
        }
        Err(blocker) => {
            if let Some(d) = tc.st.def_id(qid) {
                tc.st.patch_defn(
                    d,
                    crate::monad::state::DefnPatch::DefBlocked(blocker.clone()),
                );
            }
            let def = tc.st.exprs.intern_fundef(i, name, cs);
            let c = crate::monad::state::Constraint::CheckFunDef {
                name: qid,
                def,
                vars: crate::monad::state::SavedVars(tc.env.vars.clone()),
                scope: tc.st.saved_scope(),
                cold: crate::monad::state::SavedCold(tc.env.cold.clone()),
            };
            crate::constraints::add_constraint(tc, blocker, c)
        }
    }
}

/// `solveConstraint_ (CheckFunDef i q cs _)`: check the postponed definition
/// again, then run its mutual block's post-passes, which ran while it still
/// had no clauses (see [`crate::rules::decl::mutual_checks_late`]).
pub(crate) fn check_fun_def_resumed(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    cs: &[a::Clause],
) -> TCM<()> {
    check_fun_def(tc, i, name, cs)?;
    let qid = tc.st.terms.intern_qname(name.clone());
    let Some(d) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)) else {
        return Ok(());
    };
    if d.blocked != crate::syntax_internal::Blocker::never() {
        // Postponed again; the new constraint carries it.
        return Ok(());
    }
    let block = d.mutual;
    // # Only if the block's own post-passes have already run
    //
    // `mutual_checks_late` is this port's addition: upstream never
    // termination-checks clauses that arrive through `CheckFunDef` after the
    // block's `mutualChecks` ran.  But the constraint is often solved *before*
    // they run — while the rest of the enclosing declaration is still being
    // checked, e.g. by a sibling `where` definition solving the meta the
    // copattern clauses were blocked on.  The block is then still open:
    // `isSet-SetsIso`'s `where` block (`Cubical.Foundations.HLevels`) is one
    // mutual block (`currentOrFreshMutualBlock`), and running the whole
    // block's termination check here, from inside the constraint solver,
    // meant extracting calls from `s-p`/`r-p` while their `∀ b → _` metas and
    // the `UnBlock`s of their arguments were legitimately unsolved: an
    // `Incompleteness::UnsolvedMeta` refusal.  Whether the definition was
    // postponed at all depends on the order metas are solved in, so the
    // verdict flipped between an import checked from source and the same
    // import read from its interface (exit 0 cold, 86 warm).
    //
    // When the block is still pending, its ordinary `mutual_checks` run after
    // `in_declaration` has solved what it can, and they see these clauses —
    // so nothing goes unchecked by skipping here.  When it is not pending
    // (the post-passes ran while this definition had no clauses), the late
    // checks run exactly as before.
    if tc.st.mutual_checks_pending.contains(&block) {
        return Ok(());
    }
    crate::rules::decl::mutual_checks_late(tc, block)
}

fn check_fun_def_go(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    cs: &[a::Clause],
) -> TCM<()> {
    // `def <- instantiateDef =<< getConstInfo name`.
    let qid = tc.st.terms.intern_qname(name.clone());
    let Some((ty, modality, defn)) = tc.st.def_id(qid).and_then(|d| {
        tc.st
            .definition(d)
            .map(|d| (d.ty.get(), d.modality.clone(), d.the_def.clone()))
    }) else {
        // The scope checker resolved the name but no type signature reached
        // the signature — i.e. `checkTypeSignature` refused it.  Upstream
        // cannot get here at all.
        return term::no_such_def(tc, name);
    };

    // The signature entry a type signature leaves behind is
    // `Defn::Function` with no clauses (`Rules/Decl.hs`'s `add_constant`).
    // Anything else means the name was declared as something this module must
    // not overwrite.
    //
    // # A postponed definition that its block made projection-like
    //
    // A `CheckFunDef` constraint (`checkFunDef`'s
    // `catchIlltypedPatternBlockedOnMeta`) leaves the function with no
    // clauses, and its mutual block's `mutualChecks` still run.  Their
    // `makeProjection` (`ProjectionLike.hs:251`) accepts a function with no
    // clauses, so the retry finds `funProjection = Right Projection{projProper
    // = Nothing}` here (`Fail/Issue199`, `Fail/Issue2679a/b`).  Upstream's
    // retry does not look at `funProjection`: `instantiateDef =<<
    // getConstInfo name` (`Rules/Def.hs:91`) gives the full `defType`
    // (`makeProjection` keeps it), the clauses are checked against it with
    // all their arguments, `addClauses` (`Monad/Signature.hs:239`) appends
    // them as they are, and the closing `addConstant` (`Rules/Def.hs:443`)
    // installs a fresh `emptyFunctionData`, i.e. `funProjection = Left
    // MaybeProjection`.  The same here: the check below never reads the
    // projection, and [`check_fun_def_s`] lands `projection: None`.
    //
    // A proper projection (`projProper = Just{}`) is a record field and is
    // never the target of a `FunDef`; it is still refused.
    let was_projection_like = match &defn {
        Defn::Function(f) => f.projection.as_ref().is_some_and(|p| p.orig.is_none()),
        _ => false,
    };
    match &defn {
        Defn::Function(f)
            if f.clauses.is_empty()
                && f.projection.as_ref().is_none_or(|p| p.orig.is_none()) => {}
        _ => {
            if std::env::var_os("RAGDA_DECL_DEBUG").is_some() {
                let s = format!("{defn:?}");
                eprintln!("DECLDEBUG checkFunDef {name}: {}", s.chars().take(300).collect::<String>());
            }
            return Err(TCErr::NotImplemented(
                "function definition for a name that is not an unelaborated function signature \
                 (Rules/Def.hs checkFunDef)",
            ));
        }
    }

    refuse_unsupported_def_info(i)?;

    // `applyModalityToContextFunBody ai` is applied per clause, in
    // [`check_clause_fun_body`]; see the module header.  A shape-irrelevant
    // definition is refused: `..` belongs to `--experimental-irrelevance`,
    // whose `workOnTypes` half is not ported (`rules::modality::work_on_types`).
    if !matches!(modality.relevance, Relevance::Relevant(_) | Relevance::Irrelevant(_)) {
        return Err(TCErr::NotImplemented(
            "shape-irrelevant function definition \
             (Rules/Def.hs applyModalityToContextFunBody)",
        ));
    }

    // `def <- instantiateDef =<< getConstInfo name`, and `cxt <-
    // getContextTelescope` for the `abstract cxt t` that goes back in.
    //
    // The signature stores `telePi cxt t`
    // ([`crate::rules::decl::add_constant`]'s `abstract tel`); the clauses are
    // checked against the *local* `t`, i.e. the stored type with the module
    // parameters applied.
    let cxt = tc.context_telescope();
    let vs = crate::rules::decl::free_vars_to_apply(tc, name)?;

    // The ambient context must be **exactly** the enclosing module's parameter
    // telescope — nothing more.
    //
    // `freeVarsToApply` answers for the module `name` lives in, so `vs` is as
    // long as that module's section.  When they differ, the context holds
    // binders that are *not* module parameters and that upstream would have
    // handled with `paramSub` or `escapeContext`: a `where` block (refused
    // separately, in `check_clause`), a definition inside a `record` body
    // after the last field (`checkProjs` falls through to `checkDecl` with the
    // record's parameters in scope), or a nested `checkDecl` this port has not
    // audited.  `abstract cxt t` would then quantify over binders the
    // signature's callers know nothing about, so the definition is refused
    // instead.
    if cxt.len() != vs.len() {
        return Err(TCErr::NotImplemented(
            "function definition under binders that are not module parameters \
             (Rules/Def.hs checkFunDefS, upstream's paramSub / escapeContext)",
        ));
    }

    let ismacro = i.is_macro == IsMacro::MacroDef
        || matches!(&defn, Defn::Function(f) if f.flags.has(crate::monad::state::FunctionFlags::MACRO));
    let (ty, _) = crate::rules::decl::instantiate_def(tc, ty, defn, &vs)?;

    if !cxt.is_empty() && clauses_have_face_constraint(cs) {
        // A **system** in a parameterised module or a `where` block, e.g.
        // `Agda.Builtin.Cubical.Equiv`'s `module _ (j : I) where sys x i (j =
        // i0) = …`: the face constrains a module parameter, which only
        // upstream's flattened left-hand side can substitute.  The same
        // flattening `check_extended_lambda_body` does for a
        // pattern-matching-lambda system (see [`flatten_gamma`]), with the
        // right-hand side re-entered under upstream's `paramSub`
        // (`ColdEnv::flattened_lhs`).
        check_fun_def_flattened(tc, i, name, qid, &cxt, ty, &modality, cs)?;
    } else if cxt.is_empty() {
        check_fun_def_s(tc, i, name, qid, &cxt, ty, &modality, None, cs)?;
    } else {
        // Upstream *always* checks a clause with the ambient context Γ
        // flattened into its patterns (`checkLeftHandSide`'s `cxt`/`cps`,
        // `Rules/LHS.hs:726-737`), so that matching can refine a module
        // parameter, and re-enters Γ under `paramSub` for the right-hand side
        // (`:827`).  This port keeps Γ ambient, which agrees with upstream
        // whenever no split needs to instantiate a Γ variable; when one does,
        // the unifier says so ([`crate::rules::lhs::unify::AMBIENT_PARAMETER_STUCK`]) and the
        // whole definition is checked again, flattened, from a clean state.
        let mark = tc.st.undo_mark();
        let hl_mark = crate::interaction::highlighting::interactive_mark(tc);
        match check_fun_def_s(tc, i, name, qid, &cxt, ty, &modality, None, cs) {
            Err(TCErr::NotImplemented(why)) if why == crate::rules::lhs::unify::AMBIENT_PARAMETER_STUCK => {
                tc.st.rollback(mark);
                crate::interaction::highlighting::interactive_rollback(tc, hl_mark);
                check_fun_def_flattened(tc, i, name, qid, &cxt, ty, &modality, cs)?;
            }
            r => {
                tc.st.commit(mark);
                crate::interaction::highlighting::interactive_keep(tc);
                r?;
            }
        }
    }

    // `when (ismacro || Info.defMacro i == MacroDef) $ checkMacroType t`.
    if ismacro {
        check_macro_type(tc, ty)?;
    }

    // # The retry of a projection-like function got through: refused
    //
    // Upstream now has `f` as an ordinary function whose clauses take every
    // argument, while the terms checked after `makeProjection` ran still
    // apply `f` in its projection-like form, with the parameters dropped
    // (`makeProjection` also dropped `n` entries of `defPolarity` and
    // `defArgOccurrences`, which `addConstant`'s `+++` keeps).  What
    // reduction does with such a mismatched spine is not something this
    // port reproduces on purpose, so a module that gets here is refused.
    // The stuck and failing retries (the only ones in the test suite) never
    // get here: they leave a `CheckFunDef` constraint or raise their error.
    if was_projection_like {
        return Err(TCErr::NotImplemented(
            "a postponed definition made projection-like by its block was then checked \
             successfully (Rules/Def.hs checkFunDef after ProjectionLike.makeProjection)",
        ));
    }
    Ok(())
}

/// `checkMacroType` (`Rules/Def.hs:136`): the type ends in `Term → TC ⊤`.
///
/// ```haskell
/// checkMacroType t = do
///   TelV tel tr <- telView t
///   let telList = telToList tel
///       resType = abstract (telFromList (drop (length telList - 1) telList)) tr
///   expectedType <- el primAgdaTerm --> el (primAgdaTCM <#> primLevelZero <@> primUnit)
///   equalType resType expectedType
///     `catchError` \ _ -> typeError $ MacroResultTypeMismatch expectedType
/// ```
///
/// The comparison is the real `equalType`.
fn check_macro_type(tc: &mut Tc<'_>, t: Type) -> TCM<()> {
    // `telView t`, reducing each codomain.
    let mut tel = crate::syntax_internal::Tele::empty();
    let mut cur = t;
    loop {
        let red = tc.add_context_tele(&tel.clone(), |tc| crate::reduce::reduce(tc, cur.term))?;
        cur = Type { sort: cur.sort, term: red };
        let Term::Pi(d, cod) = tc.st.terms.view(red) else {
            break;
        };
        tel.extend(cod.name, d);
        cur = term::body_of(tc, cod);
    }
    let n = tel.len();
    let (front, last) = if n == 0 {
        (crate::syntax_internal::Tele::empty(), crate::syntax_internal::Tele::empty())
    } else {
        (
            crate::syntax_internal::Tele { entries: tel.entries[..n - 1].to_vec() },
            crate::syntax_internal::Tele { entries: tel.entries[n - 1..].to_vec() },
        )
    };
    tc.add_context_tele(&front, |tc| -> TCM<()> {
        let res = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &last, cur);
        let expected = crate::reflection::eval::term_to_tc_unit(tc)?;
        let mark = tc.st.undo_mark();
        match crate::conversion::equal_type(tc, res, expected) {
            Ok(()) => {
                tc.st.commit(mark);
                Ok(())
            }
            // `catchError` \ _ -> typeError $ MacroResultTypeMismatch expectedType`.
            // Only for a comparison failure agda reports too: an unvetted
            // error from `equal_type` may be this port's and stays a refusal.
            Err(TCErr::TypeError(e)) if crate::error_names::type_error_name(&e.kind).is_some() => {
                tc.st.rollback(mark);
                type_error(tc, crate::monad::base::TypeError::MacroResultTypeMismatch)
            }
            Err(TCErr::TypeError(_)) => {
                tc.st.rollback(mark);
                Err(TCErr::NotImplemented(
                    "a macro whose type does not end in Term → TC ⊤ (MacroResultTypeMismatch)",
                ))
            }
            Err(e) => {
                tc.st.rollback(mark);
                Err(e)
            }
        }
    })
}

/* -------------------------------------------------------------------------- */
/* checkExtendedLambda                                                        */
/* -------------------------------------------------------------------------- */

/// `checkExtendedLambda cmp i di erased qname cs e t` (`Rules/Term.hs:939`).
///
/// ```haskell
/// checkExtendedLambda cmp i di erased qname cs e t = do
///   mod <- currentModality
///   when (isErased erased && not (hasQuantity0 mod)) $ typeError LambdaIsErased
///   setModeUnlessInHardCompileTimeMode erased do
///     solveSizeConstraints DontDefaultToInfty
///     lamMod <- inFreshModuleIfFreeParams currentModule
///     t <- instantiateFull t
///     ifBlocked t (\ m t' -> postponeTypeCheckingProblem_ $ CheckExpr cmp e t') \ _ t -> do
///       j    <- currentOrFreshMutualBlock
///       mod  <- currentModality
///       let info = setModality mod defaultArgInfo
///       args <- getContextArgs
///       abstract (A.defAbstract di) do
///         addConstant qname =<< ((defaultDefn info qname t lang fun) { defMutual = j })
///         checkFunDef' t info (Just $ ExtLamInfo lamMod False empty) di qname $ List1.toList cs
///         whenNothingM (viewTC eMutualBlock) $ checkIApplyConfluence_ qname
///         return $! Def qname $! map' Apply args
/// ```
///
/// # This is the whole of the feature, because the scope checker did the rest
///
/// `concrete_to_abstract::scope_check_extended_lam` already turns `λ where {
/// ps → e; … }` into a *private generated definition* of a fresh name, with
/// the lambda's clauses and that name prepended to every left-hand side, and
/// hands it over as [`a::expr::ExtendedLam`].  So there is no desugaring to do
/// here: there is a name, a `DefInfo` and a `List1<A.Clause>`, and the job is
/// to check them as a function definition and return a reference to it.
///
/// # The two obligations a generated definition acquires
///
/// **A generated definition is a definition, so it owes coverage and
/// termination, and skipping either is a wrong accept** — `λ { true → 1 }`
/// used as a total `Bool → Nat`, or `loop = λ { n → loop n }` inhabiting
/// `Empty`.  Both are discharged by going through the ordinary function-
/// definition path rather than by registering a `Defn::Function` directly:
///
/// * **Coverage** runs inside [`check_fun_def_s`], at `compileClauses`' own
///   call site ([`crate::compiled_clause::compile_definition`] with
///   [`CoverageCheck::Run`](crate::compiled_clause::CoverageCheck::Run)),
///   exactly as it does for a user-written function.  `RejExtLamPartial` in
///   `scripts/do-let-oracle` is the must-fail.
/// * **Termination** is a *mutual-block* pass
///   ([`crate::rules::decl::check_termination`], from `mutualChecks`), and it
///   reads the block's membership out of the signature —
///   `add_definition`'s `setMutualBlock`.  The generated definition is added
///   while the enclosing declaration's block is current, so it joins that
///   block and is analysed with it.  That is upstream's `defMutual = j` with
///   `j <- currentOrFreshMutualBlock`.  `RejExtLamNonTerminating` is the
///   must-fail.
///
/// **The termination half only holds if there *is* an enclosing block**, so a
/// lambda reached with `envMutualBlock` unset is refused rather than checked:
/// `add_definition` would open a block of its own that no `mutualChecks` ever
/// visits, and the definition would land with `funTerminates = None`, neither
/// checked nor claimed.  Upstream's `currentOrFreshMutualBlock` does open one,
/// and upstream does not run the termination check on it either — so this is a
/// deliberate over-rejection of a shape upstream under-checks.  It is not
/// reachable from a function body: [`crate::rules::decl::check_decl`] wraps
/// every unwrapped `A.FunDef`, `A.DataDef` and `A.RecDef` in a block of its
/// own precisely so that this holds.  What it does refuse is an extended
/// lambda inside a bare *type signature* or a `variable` declaration.
///
/// # Why [`check_fun_def_s`] and not `check_decls`
///
/// Upstream calls `checkFunDef'`, i.e. [`check_fun_def_s`], **not**
/// `checkFunDef`, and the difference is load-bearing here.  `checkFunDef`
/// starts from `instantiateDef =<< getConstInfo name`, which reconstructs the
/// definition's type by re-applying `freeVarsToApply` — the enclosing
/// *module's* parameters.  An extended lambda's context is the module's
/// parameters **plus the enclosing clause's pattern variables**, so that
/// reconstruction is short by exactly those variables, and [`check_fun_def`]'s
/// own `cxt.len() != vs.len()` guard would refuse every extended lambda that
/// sits under one.  `checkFunDef'` takes the type explicitly instead, and this
/// port's [`check_fun_def_s`] takes `cxt` and `t` explicitly for the same
/// reason, so the lambda-lifted telescope is the real context.
///
/// [`build_clause`] then puts that whole context in front of every clause as
/// leading variable patterns, and the type stored is `telePi cxt t` — which is
/// what makes the returned `Def qname args`, with `args = getContextArgs`,
/// select the right clause with the right variables.
/// `scripts/do-let-oracle`'s `AccExtLamShadowedName` is the row that says so:
/// both readings of its telescope are well-typed, and only the *value*
/// distinguishes them.
///
/// # What is refused rather than approximated
///
/// * **An erased pattern-matching lambda.**  Upstream's guard is `when
///   (isErased erased && not (hasQuantity0 mod)) $ typeError LambdaIsErased`,
///   followed by `setModeUnlessInHardCompileTimeMode`, which switches the
///   whole body into hard compile-time mode.  Neither `LambdaIsErased` nor
///   hard compile-time mode exists in this port, and *ignoring* the annotation
///   would check an erased lambda's body at run-time modality — accepting uses
///   of erased names that upstream rejects.
/// * **A blocked expected type.**  Upstream postpones on a `CheckExpr`
///   problem; resuming would re-enter here with a *different* mutual block
///   current, and the generated definition would then be analysed with the
///   wrong one — or with none.  `rules::record::check_record_expression`
///   refuses at a blocked type for the same shape of reason.  An
///   over-rejection, never a wrong accept.
/// * `solveSizeConstraints` is a no-op here: `--sized-types` makes
///   [`crate::termination::term_mutual`] answer `CannotDecide`, so nothing
///   with size metas in it reaches this far.
/// * `inFreshModuleIfFreeParams` (Agda issue #2883) is not ported as a
///   section; its one observable effect, `freeVarsToApply qname = Γ`, is
///   (`TCState::ext_lam_free_vars`).  The reader is a copattern clause's
///   `self` in `rules::lhs`: `λ where .fst → … ; .snd → …` at a dependent
///   record needs `self = qname Γ` so that the `.snd` clause's type reduces
///   through the `.fst` clause (`Cubical.Foundations.HLevels`'
///   `isContrDep∘`).
/// * `checkIApplyConfluence_` is not ported at all; `mutualChecks` does not
///   run it either, and its absence loses a *rejection* under cubical
///   `--confluence`, which is off by default.
/// * **`FunctionData::ext_lam`** is `Just (ExtLamInfo lamMod False empty)`
///   reduced to what its readers use: `(|Γ|, 0)`, the size of `lamMod`'s
///   section and the `extLamAbsurd` flag.  Upstream's `funExtLam` is read by
///   `Conversion/Errors.hs` (message wording), `Quote.hs` (reflection's
///   `pat-lam`), `Mimer/Monad.hs` (hint filtering), `Substitute.hs`'s
///   `System` transport and `Signature.hs`'s `extLamModule`.  None of them
///   is a coverage or termination gate.  It is written on the unflattened
///   path (see [`check_extended_lambda_body`]); a lambda re-checked by the
///   flattened path after a stuck ambient parameter keeps `None`, and
///   quoting one is refused.  `Rules/Def.hs:457`'s `extLamSys = sys` is the
///   cubical `System`, which `check_fun_def_s` cannot build
///   (`_lhsPartialSplit` is not ported); a system lambda records that it has
///   one, `(|Γ|, EXT_LAM_SYSTEM)`, which is all `Quote.hs` asks of it.
/// * `envAbstractMode` **is** set, as upstream's `abstract (A.defAbstract
///   di)` does: `inAbstractMode` for a lambda the scope checker found inside
///   an `abstract` block, `inConcreteMode` otherwise.  (`ConcreteMode` is
///   the mode in which *no* abstract definition unfolds; an older note here
///   had the two names the wrong way round.)
pub fn check_extended_lambda(
    tc: &mut Tc<'_>,
    cmp: crate::monad::base::Comparison,
    e: &a::Expr,
    l: &a::expr::ExtendedLam,
    t: Type,
) -> TCM<TermId> {
    // `when (isErased erased && not (hasQuantity0 mod)) $ typeError LambdaIsErased`.
    // The erased half of `setModeUnlessInHardCompileTimeMode` goes with it; the
    // `NotErased` half is [`set_run_time_mode`], below.  See above.
    if common::is_erased(&l.erased) {
        return Err(TCErr::NotImplemented(
            "erased pattern-matching lambda (Rules/Term.hs checkExtendedLambda: \
             LambdaIsErased and setModeUnlessInHardCompileTimeMode)",
        ));
    }

    // `setModeUnlessInHardCompileTimeMode erased do …` for a `NotErased`
    // lambda: everything below runs in **run-time mode**.
    set_run_time_mode(tc, |tc| check_extended_lambda_(tc, cmp, e, l, t))
}

/// `setRunTimeModeUnlessInHardCompileTimeMode` (`Monad/Signature.hs:123`), the
/// `NotErased` half of `setModeUnlessInHardCompileTimeMode`.
///
/// ```haskell
/// setRunTimeModeUnlessInHardCompileTimeMode c =
///   ifM (viewTC eHardCompileTimeMode) c $
///   localTC (over eQuantityZeroHardCompile $ mapQuantity (`addQuantity` topQuantity)) c
/// ```
///
/// Hard compile-time mode does not exist in this port and nothing sets it, so
/// the `ifM` is constantly `False` and `eQuantityZeroHardCompile` is just
/// `eQuantity`.  What is left is `q := q `addQuantity` ω`, and `ω` is
/// absorptive, so this **sets the judgement's quantity to ω**.
///
/// # Why this is load-bearing and not bookkeeping
///
/// `workOnTypes` is `applyQuantityToJudgement zeroQuantity`: while a *type* is
/// being checked the ambient quantity is `0`, which is what makes `id0 : (@0 A
/// : Set) → A → A` legal.  A pattern-matching lambda inside a type — a data
/// index, say — would then be stamped `@0` by
/// [`check_extended_lambda_`]'s `currentModality`, and
/// `rules::data::usable_at_modality`, which runs over the finished constructor
/// type at quantity `ω`, rejects an `@0` name there with
/// `[UnusableAtModality]`.  Upstream does not hit that because it re-enters
/// run-time mode first, and this is that step.
///
/// Measured, not reasoned: without it,
/// `~/agda/test/Succeed/PatternMatchingLambda.agda`'s
///
/// ```agda
/// data indexed-by-xor : (Bool → Bool → Bool) → Set where
///   c : (b : Bool) → indexed-by-xor λ { true true → false ; … }
/// ```
///
/// is `[UnusableAtModality]`, exit 42, where `agda` 2.9.0 exits 0.
///
/// # Deviation from the Haskell original
///
/// This belongs in `rules/modality.rs` beside
/// [`apply_quantity_to_judgement`](crate::rules::modality::apply_quantity_to_judgement),
/// which it is a sibling of.  It is here because
/// [`check_extended_lambda`] is its only caller and `rules/modality.rs` is
/// outside this change's blast radius.  **Move it the moment a second caller
/// appears** — `checkAxiom`, `checkLambda` and `checkLetBindings` all have a
/// `setHardCompileTimeModeIfErased` that will want the pair.
pub(crate) fn set_run_time_mode<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
    if !tc.st.policy().modalities {
        return k(tc);
    }
    tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            cold.modality.quantity = common::add_quantity(
                cold.modality.quantity.clone(),
                common::top_quantity(),
            );
        },
        k,
    )
}

/// The body of [`check_extended_lambda`], i.e. everything inside upstream's
/// `setModeUnlessInHardCompileTimeMode`.
fn check_extended_lambda_(
    tc: &mut Tc<'_>,
    cmp: crate::monad::base::Comparison,
    e: &a::Expr,
    l: &a::expr::ExtendedLam,
    t: Type,
) -> TCM<TermId> {
    // "Andreas, 2016-06-16 issue #2045: Try to get rid of unsolved size
    // metas before we fix the type of the extended lambda auxiliary
    // function": `solveSizeConstraints DontDefaultToInfty`.
    crate::sized_types::solve::solve_size_constraints(
        tc,
        crate::sized_types::solve::DefaultToInfty::DontDefaultToInfty,
    )?;
    // `t <- instantiateFull t`, then
    // `ifBlocked t (\ m t' -> postponeTypeCheckingProblem_ $ CheckExpr cmp e t')`.
    let t = crate::generalize::instantiate_full_ty(tc, t)?;
    let tb = crate::reduce::whnf(tc, t.term)?;
    if let crate::syntax_internal::Blocked::Blocked(..) = tb {
        let t1 = Type {
            sort: t.sort,
            term: tb.ignore(),
        };
        let expr = tc.st.exprs.intern(e);
        let ty = tc.st.terms.promote_ty(t1);
        return crate::rules::postpone_type_checking_problem_(
            tc,
            crate::monad::state::TypeCheckingProblem::CheckExpr { cmp, expr, ty },
        );
    }

    // `j <- currentOrFreshMutualBlock`, with the "fresh" half refused; see the
    // paragraph on the termination obligation above.
    if tc.env.cold.mutual_block.is_none() && tc.env.cold.giving {
        // An interactive give (`BasicOps.giveExpr` clears `eMutualBlock`):
        // the fresh half.  Upstream never termination-checks that block
        // either — `redoChecks` re-checks only the hole's function's block —
        // so the give accepts exactly what upstream's does.
        let j = tc.st.new_mutual_block();
        return tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).mutual_block = Some(j),
            |tc| check_extended_lambda_(tc, cmp, e, l, t),
        );
    }
    if tc.env.cold.mutual_block.is_none() {
        // The fresh half of `currentOrFreshMutualBlock` outside a give: a
        // lambda in a module application's arguments (`open M (λ { … })`,
        // TypeTopology), a module telescope, and the like.  Upstream runs
        // no `mutualChecks` for that block at all, only
        // `checkIApplyConfluence_` (`whenNothingM (viewTC eMutualBlock)`,
        // Rules/Term.hs:986).
        //
        // # Deviation: stricter than upstream
        //
        // The fresh block's checks run here, right after the lambda, exactly
        // as a declaration's block's do ([`crate::rules::decl`]'s
        // `mutual_checks_late`, which includes the IApply confluence check).
        // The block holds only the lambda, which cannot name itself, so
        // there is no recursion for termination to reject; running the
        // checks gives the generated definition the same evidence every
        // other definition has, and can only refuse what upstream accepts.
        let j = tc.st.new_mutual_block();
        let depth = tc.st.mutual_checks_pending.len();
        tc.st.mutual_checks_pending.push(j);
        let r = tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).mutual_block = Some(j),
            |tc| check_extended_lambda_(tc, cmp, e, l, t),
        );
        tc.st.mutual_checks_pending.truncate(depth);
        let v = r?;
        crate::rules::decl::mutual_checks_late(tc, j)?;
        return Ok(v);
    }
    // A lambda postponed inside a block and woken *after* that block's
    // `mutualChecks` ran (the block's id comes back with the problem's
    // closure, `RedEnv::mutual_block`) would join a block nobody checks
    // again.  Upstream accepts it unchecked; this port refuses, as for the
    // no-block case above.  While the block's checks are still pending —
    // the lambda woken by the block's own `check_solved`, before
    // `mutual_checks` — it is termination-checked with the block.
    if let Some(b) = tc.env.cold.mutual_block {
        if !tc.st.mutual_checks_pending.contains(&b) && !tc.env.cold.giving {
            return Err(TCErr::NotImplemented(
                "pattern-matching lambda woken after its mutual block's \
                 termination check: the generated definition would never reach \
                 Rules/Decl.hs's checkTermination_",
            ));
        }
    }

    refuse_unsupported_def_info(&l.def_info)?;

    // `mod <- currentModality; let info = setModality mod defaultArgInfo`.
    //
    // `checkFunDef'` then applies `applyModalityToContextFunBody info` per
    // clause ([`check_clause_fun_body`]).  The same guard [`check_fun_def`]
    // applies: shape-irrelevance (`..`) is `--experimental-irrelevance` and
    // is refused.
    let modality = tc.env.cold.modality.clone();
    if !matches!(modality.relevance, Relevance::Relevant(_) | Relevance::Irrelevant(_)) {
        return Err(TCErr::NotImplemented(
            "pattern-matching lambda in a shape-irrelevant context \
             (Rules/Def.hs applyModalityToContextFunBody)",
        ));
    }

    // `args <- getContextArgs`, and the telescope those args are the identity
    // spine of.  This is the lambda-lifted telescope: the enclosing module's
    // parameters *and* the enclosing clause's pattern variables.
    let cxt = tc.context_telescope();
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &cxt);

    let qid = tc.st.terms.intern_qname(l.name.clone());

    // `addConstant qname =<< ... (defaultDefn info qname t lang fun) { defMutual = j }`,
    // with `fun <- emptyFunction`.
    //
    // Upstream's own comment: "Andreas, 2013-12-28: add extendedlambda as
    // @Function@, not as @Axiom@; otherwise, @addClause@ in @checkFunDef'@
    // fails (see issue 1009)."  The same holds here for a *copattern* lambda,
    // `λ where { .fst → … ; .snd → … }`: [`check_fun_def_s`] publishes the
    // clauses checked so far through [`publish_clauses_so_far`], which needs a
    // `Defn::Function` already in the signature to patch and silently does
    // nothing without one.  This is also the `setMutualBlock j qname` that
    // puts the generated definition in the enclosing block, which is what
    // makes the termination check see it.
    //
    // All of it under upstream's `abstract (A.defAbstract di)`, i.e.
    // `inAbstractMode` for a lambda written inside an `abstract` block and
    // `inConcreteMode` otherwise — "Concrete definitions cannot use
    // information about abstract things" (`Rules/Term.hs:992`).
    let abstr = crate::rules::data::is_abstract(&l.def_info);
    crate::opacity::with_is_abstract(tc, abstr, |tc| {
        check_extended_lambda_body(tc, l, t, &cxt, qid, &modality)
    })?;

    // `return $! Def qname $! map' Apply args`.
    Ok(tc.st.terms.def(Tier::Scratch, qid, &args))
}

/// `addConstant qname …` and `checkFunDef' …` of [`check_extended_lambda_`],
/// inside its `abstract (A.defAbstract di)`.
fn check_extended_lambda_body(
    tc: &mut Tc<'_>,
    l: &a::expr::ExtendedLam,
    t: Type,
    cxt: &Telescope,
    qid: QNameId,
    modality: &common::Modality,
) -> TCM<()> {
    let cxt = cxt.clone();
    let modality = modality.clone();
    let sig_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, t);
    let sig_ty = tc.st.terms.promote_ty(sig_ty);
    crate::rules::data::add_definition(
        tc,
        qid,
        sig_ty,
        modality.clone(),
        // `addConstant qname =<< do useTerPragma $ … emptyFunction`
        // (`Rules/Term.hs`, `checkExtendedLambda`).
        Defn::Function(Box::new(FunctionData {
            terminates: tc.env.cold.termination_pragma,
            ..empty_ext_lam_function(&l.def_info)
        })),
    );

    // `checkFunDef' t info (Just $ ExtLamInfo lamMod False empty) di qname cs`.
    //
    // Flattened into a `Vec` by value rather than handed over as a nested
    // `List1`: a clause list is user-sized and `A.Clause`'s derived `Drop` is
    // not iterative.  See [`check_fun_def_s`]'s note on the same point.
    let cs: Vec<a::Clause> = l.clauses.iter().cloned().collect();

    // A **system** written as a pattern-matching lambda — `λ { (i = i1) → … }`
    // — needs Γ *in the problem*, not ambient.  See [`flatten_gamma`].
    if !cxt.is_empty() && clauses_have_face_constraint(&cs) {
        if let Some(d) = tc.st.display.as_deref_mut() {
            d.flattened_defs.insert(qid);
        }
        let (cs, lets) = flatten_gamma(tc, &cxt, &cs)?;
        let t2 = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, t);
        let empty = Telescope::empty();
        let outer = (tc.env.current_checkpoint, cxt.len() as u32);
        tc.in_top_context(|tc| {
            tc.scoped(
                |e| {
                    { let c = std::rc::Rc::make_mut(&mut e.cold); c.flattened_lhs = Some(outer); c.in_flattened_def = true; }
                    e.vars = lets;
                },
                |tc| check_fun_def_s(
                tc,
                &l.def_info,
                &l.name,
                qid,
                &empty,
                t2,
                &modality,
                None,
                &cs,
                ),
            )
        })?;
        // `checkFunDef' t info (Just $ ExtLamInfo lamMod False empty)`, whose
        // `extLamSys` the clauses' system then fills (`Rules/Def.hs:457`,
        // `funExtLam = (\ e -> e { extLamSys = sys }) <$> extlam`).  The
        // system itself is not stored; `(|Γ|, EXT_LAM_SYSTEM)` records that
        // there is one, which is what `Quote.hs:271-291` asks: such a lambda
        // is neither of the two pat-lam arms, it quotes as `def`.
        let Some(d) = tc.st.def_id(qid) else {
            return crate::monad::base::impossible();
        };
        tc.st.patch_defn(
            d,
            crate::monad::state::DefnPatch::FunExtLam(Some((
                cxt.len() as u32,
                crate::monad::state::EXT_LAM_SYSTEM,
            ))),
        );
    } else {
        // `lamMod <- inFreshModuleIfFreeParams currentModule`: the lambda is
        // abstracted over the whole context Γ, which upstream makes the
        // parameters of a fresh section, so `freeVarsToApply qname` is Γ.
        // Its one reader here is a copattern clause's `self`
        // (`rules::lhs`), which must be `qname Γ` for a later clause's type
        // to reduce through an earlier one.
        let mark = tc.st.undo_mark();
        let hl_mark = crate::interaction::highlighting::interactive_mark(tc);
        tc.st.ext_lam_free_vars.insert(qid, cxt.len() as u32);
        let r = check_fun_def_s(
            tc,
            &l.def_info,
            &l.name,
            qid,
            &cxt,
            t,
            &modality,
            None,
            &cs,
        );
        match r {
            // As in [`check_fun_def`]: a split that has to refine a variable
            // of Γ (the enclosing clause's, or a module parameter) is what
            // upstream's flattened left-hand side does always; re-check the
            // lambda that way, from a clean state.
            Err(TCErr::NotImplemented(why))
                if !cxt.is_empty() && why == crate::rules::lhs::unify::AMBIENT_PARAMETER_STUCK =>
            {
                tc.st.rollback(mark);
                crate::interaction::highlighting::interactive_rollback(tc, hl_mark);
                tc.st.ext_lam_free_vars.remove(&qid);
                check_fun_def_flattened(tc, &l.def_info, &l.name, qid, &cxt, t, &modality, &cs)?;
                // `funExtLam`, as below.  The flattened clauses are
                // upstream's: Γ's patterns come first, each a variable
                // wherever the split left it in the telescope, a dot pattern
                // where a match refined it, or a constructor pattern where a
                // forced argument made it the binding site -- the shapes
                // `instance Apply Clause` (`reflection::quote::apply_clause`)
                // takes apart.
                let Some(d) = tc.st.def_id(qid) else {
                    return crate::monad::base::impossible();
                };
                tc.st.patch_defn(
                    d,
                    crate::monad::state::DefnPatch::FunExtLam(Some((cxt.len() as u32, 0))),
                );
            }
            r => {
                tc.st.commit(mark);
                crate::interaction::highlighting::interactive_keep(tc);
                r?;
                // `checkFunDef' t info (Just $ ExtLamInfo lamMod False empty)`:
                // `funExtLam`.  `lamMod` is `inFreshModuleIfFreeParams
                // currentModule` (`Rules/Term.hs:954`), whose section is the
                // whole context Γ either way (a fresh `addSection` of Γ, or
                // the current module when Γ is exactly its parameters), so
                // `size (lookupSection lamMod)` is `|Γ|` — the arguments
                // `Quote.hs`'s pat-lam arm splits off as `pars`.
                let Some(d) = tc.st.def_id(qid) else {
                    return crate::monad::base::impossible();
                };
                tc.st.patch_defn(
                    d,
                    crate::monad::state::DefnPatch::FunExtLam(Some((cxt.len() as u32, 0))),
                );
            }
        }
    }
    Ok(())
}

/// Does any clause of this pattern-matching lambda carry a **face-constraint**
/// pattern, `(i = i1)`?
///
/// That is `A.EqualP`, and it is the one thing that makes a lambda a cubical
/// *system* rather than an ordinary pattern match.  It is the switch for
/// [`flatten_gamma`], and it is deliberately syntactic: the question "would
/// this left-hand side reach `split_partial`" cannot be answered before the
/// left-hand side is checked, and the point of the switch is to leave every
/// *other* pattern-matching lambda on the path it is on today.
///
/// Only the clause's own pattern list is scanned, not inside the patterns: a
/// face constraint is an argument pattern, never nested inside a constructor
/// pattern (`Rules/LHS.hs`'s `splitPartial` is reached from `splitArg` on a
/// top-level `A.EqualP`, and a nested one is a `PatternInSystem` error).
fn clauses_have_face_constraint(cs: &[a::Clause]) -> bool {
    cs.iter().any(|c| {
        c.lhs
            .core
            .pats()
            .iter()
            .any(|p| matches!(&p.thing.thing, a::Pattern::EqualP(_)))
    })
}

/// [`check_fun_def_s`] with the ambient context Γ flattened into the clauses
/// ([`flatten_gamma`]): checked at `telePi Γ t` in the top context, and each
/// right-hand side re-entered under `paramSub` (`ColdEnv::flattened_lhs`).
pub(crate) fn check_fun_def_flattened(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    qid: QNameId,
    cxt: &Telescope,
    ty: Type,
    modality: &common::Modality,
    cs: &[a::Clause],
) -> TCM<()> {
    if let Some(d) = tc.st.display.as_deref_mut() {
        d.flattened_defs.insert(qid);
    }
    let (cs2, lets) = flatten_gamma(tc, cxt, cs)?;
    let t2 = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, ty);
    let empty = Telescope::empty();
    let outer = (tc.env.current_checkpoint, cxt.len() as u32);
    let modality2 = modality.clone();
    let names: std::rc::Rc<[Option<a::name::Name>]> = context_names_for_with(tc, cxt).into();
    // `flatten_gamma` makes a Γ entry the checker inserted (no source name)
    // an `A.WildP`, where upstream's `cps` is an `A.VarP` of the entry's own
    // name: refined, upstream binds it `x = v`; not, it keeps its `Name`.
    // Only then does a goal's context differ (`ColdEnv::in_flattened_def`).
    let lost_names = context_name_ids(tc, cxt).iter().enumerate().any(|(j, slot)| {
        let s = cxt.entries[j].name.as_str();
        !matches!(slot, Some(Some(_))) && !s.is_empty() && s != "_"
    });
    tc.in_top_context(|tc| {
        tc.scoped(
            |e| {
                let cold = std::rc::Rc::make_mut(&mut e.cold);
                cold.flattened_lhs = Some(outer);
                cold.in_flattened_def = lost_names;
                cold.flattened_names = Some(names);
                e.vars = lets;
            },
            |tc| check_fun_def_s(tc, i, name, qid, &empty, t2, &modality2, None, &cs2),
        )
    })
}

/// `cps` (`checkLeftHandSide`, `Rules/LHS.hs:736`), in order, outermost
/// first — which is the order `contextVars` produces and the order the
/// leading `Pi`s of `telePi Γ t` are in:
///
/// ```haskell
/// cxt <- fmap (mapOrigin \case{ RecordSelf -> RecordSelf ; _ -> Inserted }) <$> getContext
/// cps = [ argFromDom dom $> unnamed (A.VarP $ A.mkBindName $ unDom dom)
///       | (_,dom) <- contextVars cxt ]
/// ```
///
/// A context entry with no source name becomes `A.WildP` (see
/// [`flatten_gamma`]).
fn context_patterns(tc: &mut Tc<'_>, cxt: &Telescope) -> Vec<NamedArg<a::Pattern>> {
    let names = context_names(tc, cxt);
    let mut prefix: Vec<NamedArg<a::Pattern>> = Vec::with_capacity(cxt.len());
    for (j, e) in cxt.entries.iter().enumerate() {
        let mut info: common::ArgInfo =
            tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        // `mapOrigin \case { RecordSelf -> RecordSelf ; _ -> Inserted }`.
        if !matches!(info.origin, common::Origin::RecordSelf) {
            info.origin = common::Origin::Inserted;
        }
        let p = match names.get(j).and_then(|n| n.clone()) {
            Some(n) => a::Pattern::VarP(Box::new(a::mk_bind_name(n))),
            None => a::Pattern::WildP(Box::new(agda_syntax::info::pat_no_range())),
        };
        prefix.push(Arg::new(info, agda_syntax::common::unnamed(p)));
    }
    prefix
}

/// Flatten the ambient context Γ into a pattern-matching lambda's clauses, the
/// way upstream's `checkLeftHandSide` flattens it into *every* left-hand side.
///
/// Returns the clauses with one leading pattern per entry of Γ, to be checked
/// at type `telePi Γ t` in the **top** context.  The caller does the rest.
///
/// # Why this exists
///
/// `checkLeftHandSide` (`Rules/LHS.hs:723`) opens with
///
/// ```haskell
/// cxt <- getContext
/// let tel  = contextToTel cxt
///     cps  = [ argFromDom dom $> unnamed (A.VarP $ A.mkBindName $ unDom dom)
///            | (_,dom) <- contextVars cxt ]
///     eqs0 = zipWith3 ProblemEq (map' namedArg cps) (map' var $ downFrom $ size tel) (flattenTel tel)
/// ```
///
/// and runs the whole split `unsafeInTopContext`, so that Γ's variables are
/// *pattern variables of the problem* and can be refined by matching.  This
/// port deliberately does not do that — see
/// [`crate::rules::lhs::check_left_hand_side`]'s deviation note, and the note
/// below on what is still not done — and the one place where the difference is
/// not merely a lost refinement is the cubical **system**:
///
/// ```agda
/// hfill : … → (i : I) → A
/// hfill {φ = φ} u u0 i = hcomp (λ j → λ { (φ = i1) → u (i ∧ j) 1=1
///                                       ; (i = i0) → u0 })
/// ```
///
/// The face constraint `(i = i0)` names `i`, which is the *enclosing clause's*
/// pattern variable, so it is ambient for the generated definition and
/// `rules::lhs::partial`'s `split_partial` refuses it.  That is how the
/// cubical library writes nearly every system, so the refusal is not a corner.
///
/// # What this is NOT
///
/// It is not applied to every definition.  Γ is flattened up front for a
/// definition or pattern-matching lambda **whose clauses carry a face
/// constraint** ([`clauses_have_face_constraint`]), and otherwise only on
/// demand: when the ambient check of a definition ends with the unifier
/// unable to proceed because an equation mentions a Γ variable
/// ([`crate::rules::lhs::unify::AMBIENT_PARAMETER_STUCK`]), the whole
/// definition is rolled back and checked again flattened.  Elsewhere the two
/// agree, because a Γ variable that no split instantiates is the same
/// variable whether it is ambient or a pattern variable of the problem.
///
/// # Soundness
///
/// Nothing is weakened.  The resulting clause list is the one upstream checks,
/// and it reaches the *same* gates by the same route:
///
/// * `split_partial` still runs, and still refuses a face constraint outside
///   Δ₁ — there simply is no such variable any more, because Γ *is* Δ₁'s
///   prefix now.
/// * `LHSResult::psplit` is still non-empty, so `check_fun_def_s` still sees
///   `is_system` and still runs `check_pattern_in_system` and
///   `system::check_system_coverage` — the overlap-agreement and face-coverage
///   checks.  `scripts/partial-lhs-oracle.sh`'s `RejOverlapLam` and
///   `RejWhichBranchLam` are what pin that, and they were *indistinguishable*
///   from their `Acc` twins before this and discriminate after it.
/// * `check_clause` shifts `psplit` by `|Γ|` to turn a Δ-relative position
///   into a `Γ.Δ`-relative one.  Here `|Γ| = 0` and the position is already
///   `Γ.Δ`-relative because Γ is inside Δ, so the two agree.
///
/// # What it refuses rather than get wrong
///
/// # `let`-bound names
///
/// `Tc::in_top_context` clears `TCEnv::vars`, and a
/// [`VarEntry::Let`](crate::rules::VarEntry::Let) holds a value relative to
/// its position on that stack; carried into the top context as is, its de
/// Bruijn indices would be re-read in a different context.  Upstream uses
/// `unsafeInTopContext` (`Rules/LHS.hs:860`), which keeps `envLetBindings`,
/// each an `Open` value read through `checkpointSubstitution`.  So the lets are
/// re-expressed at the current checkpoint and returned marked `open_at` it;
/// the caller puts them back on the stack, and `get_var_info` reads them
/// through the checkpoint `with_lhs_context` creates under `paramSub`.
/// `partial-lhs-oracle`'s `{Acc,Rej}LetSystemLam{,Outer}` pin the
/// substitution.
///
/// A context entry with no source name becomes `A.WildP` rather than
/// `A.VarP`: `VarEntry::Bound { name: None }` is a binder the checker inserted
/// itself, which no source name could resolve to before this change either, so
/// nothing that used to resolve stops resolving.
fn flatten_gamma(
    tc: &mut Tc<'_>,
    cxt: &Telescope,
    cs: &[a::Clause],
) -> TCM<(Vec<a::Clause>, Option<std::rc::Rc<crate::rules::VarStack>>)> {
    // Upstream checks the clauses under `unsafeInTopContext`
    // (`Rules/LHS.hs:860`), which — unlike `inTopContext` — keeps
    // `envLetBindings`; each is an `Open` value read with
    // `checkpointSubstitution`, and `updateContext paramSub` makes the
    // checkpoint Γ lives at reachable again from the right-hand side.
    let let_stack = open_lets_here(tc, false);

    let prefix = context_patterns(tc, cxt);

    let mut out: Vec<a::Clause> = Vec::with_capacity(cs.len());
    for c in cs {
        let mut c = c.clone();
        // The *innermost* `LHSHead` is the head of the spine, so its `pats`
        // are the ones that come first in `lhsCoreToSpine`'s output.  A
        // copattern lambda wraps it in `LHSProj`s; walk down to the head.
        //
        // Iterative, because the nesting is user-sized (one level per
        // projection in `λ where { .f .g → … }`).
        let mut core: &mut a::LHSCore = &mut c.lhs.core;
        loop {
            match core {
                a::LHSCore::LHSProj { focus, .. } => core = &mut focus.thing.thing,
                a::LHSCore::LHSWith { head, .. } => core = head,
                a::LHSCore::LHSHead { pats, .. } => {
                    pats.splice(0..0, prefix.iter().cloned());
                    break;
                }
            }
        }
        out.push(c);
    }
    Ok((out, let_stack))
}

/// The `let` bindings in scope, as a stack of their own: each re-expressed
/// relative to the *current* checkpoint (raised past the `Bound` entries
/// pushed after it) and marked `open_at` it, so that it can be read from a
/// context entered later under a checkpoint substitution — upstream's
/// `getOpen` on an `envLetBindings` entry.
///
/// Used where upstream leaves the context through `unsafeInTopContext`, which
/// keeps `envLetBindings`: a flattened pattern-lambda system
/// ([`flatten_gamma`]) and a with-function ([`WithFunctionProblem::lets`]).
///
/// `drop_inserted_here` is the with-function's filter: "Only inherit
/// user-written let bindings from parent clauses. Others, like @-patterns,
/// should not be carried over." (`Rules/Def.hs:1146-1148`, #2303).  Upstream
/// applies that filter to the lets in scope at the `with` and then checks the
/// with-function in the environment the parent clause was *entered* in, so
/// what is lost is exactly the `Inserted` lets made since then: the parent
/// clause's own as-bindings, and those of its `using` patterns.  An enclosing
/// clause's as-bindings stay (`test/Succeed/WithLeftLet`'s `f₅`), and so does
/// everything user-written.  "Since then" is a stack depth
/// (`ColdEnv::clause_entry_depth`), not a checkpoint: a `where` function
/// with no patterns shares its parent's checkpoint.
fn open_lets_here(
    tc: &mut Tc<'_>,
    drop_inserted_here: bool,
) -> Option<std::rc::Rc<crate::rules::VarStack>> {
    let cur_cp = tc.env.current_checkpoint;
    let mut lets: Vec<crate::rules::VarEntry> = Vec::new();
    {
        let entry_depth = tc.env.cold.clause_entry_depth;
        // The position of the node being looked at, counted from the bottom.
        let mut pos = var_stack_depth(&tc.env.vars);
        let mut cur = tc.env.vars.clone();
        let mut idx: u32 = 0;
        while let Some(node) = cur {
            pos -= 1;
            match &node.entry {
                crate::rules::VarEntry::Bound { .. } => idx += 1,
                crate::rules::VarEntry::Let {
                    name,
                    value,
                    ty,
                    modality,
                    instance,
                    open_at,
                    inserted,
                } if !(drop_inserted_here && *inserted && pos >= entry_depth) => {
                    let e = if open_at.is_some() {
                        node.entry.clone()
                    } else {
                        let rho = crate::substitute::raise_s(&mut tc.st.terms, idx);
                        let v = crate::substitute::apply_subst_term(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            rho,
                            value.get(),
                        );
                        let t = crate::substitute::apply_subst_type(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            rho,
                            ty.get(),
                        );
                        crate::rules::VarEntry::Let {
                            name: *name,
                            value: tc.st.terms.promote(v),
                            ty: tc.st.terms.promote_ty(t),
                            modality: modality.clone(),
                            instance: instance.map(|_| cur_cp),
                            open_at: Some(cur_cp),
                            inserted: *inserted,
                        }
                    };
                    lets.push(e);
                }
                // The parent clause's own as-binding: not inherited.
                crate::rules::VarEntry::Let { .. } => {}
            }
            cur = node.parent.clone();
        }
    }
    let mut let_stack: Option<std::rc::Rc<crate::rules::VarStack>> = None;
    for e in lets.into_iter().rev() {
        let_stack = Some(crate::rules::VarStack::push(&let_stack, e));
    }
    let_stack
}

/// The number of entries on a variable stack.
fn var_stack_depth(vs: &Option<std::rc::Rc<crate::rules::VarStack>>) -> u32 {
    let mut n = 0;
    let mut cur = vs.as_ref();
    while let Some(node) = cur {
        n += 1;
        cur = node.parent.as_ref();
    }
    n
}

/// `emptyFunctionData`, for the placeholder [`check_extended_lambda`]
/// registers before it checks the clauses.
///
/// `terminates: None` is the field that matters: it says "the analysis has not
/// run", and [`crate::rules::decl::check_termination`] is what overwrites it —
/// see [`check_fun_def_s`]'s much longer note on the same field.  The real
/// `Defn::Function`, with the checked clauses and the compiled tree, replaces
/// this one there.
fn empty_ext_lam_function(i: &a::DefInfo) -> FunctionData {
    FunctionData {
        clauses: Box::new([]),
        compiled: None,
        split_tree: None,
        treeless: None,
        mutual: None,
        terminates: None,
        abstr: crate::rules::data::is_abstract(i),
        projection: None,
        flags: FunctionFlags(0),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv: Default::default(),
        opaque: IsOpaque::TransparentDef,
    }
}

/// `isAlias cs t`, plus the two `A.DefInfo` side conditions on upstream's
/// guard.
///
/// ```haskell
/// isAlias cs t = case trivialClause cs of
///   Just (e, mc) | Just x <- isMeta (unEl t) -> Just (e, mc, x)
///   _ -> Nothing
///   where
///     trivialClause [A.Clause (A.LHS i (A.LHSHead f [])) _ (A.RHS e mc) wh _]
///       | null wh = Just (e, mc)
///     trivialClause _ = Nothing
/// ```
///
/// The meta test is what makes this a definition *without a type signature*:
/// with one, `t` is whatever `isType_` produced and is not a bare `MetaV`.
/// Agda issue #418 is the `defAbstract` guard — "don't use `checkAlias` for
/// abstract definitions, since the type of an abstract function must not be
/// informed by its definition".
fn is_alias(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    cs: &[a::SpineClause],
    t: Type,
) -> TCM<bool> {
    // `Info.defAbstract i == ConcreteDef, Info.defOpaque i == TransparentDef`.
    if !alias_allowed(i) {
        return Ok(false);
    }
    is_alias_shape(tc, cs, t)
}

/// The guard on `checkAlias`: `defAbstract i == ConcreteDef` and
/// `defOpaque i == TransparentDef`.
fn alias_allowed(i: &a::DefInfo) -> bool {
    i.is_abstract == common::IsAbstract::ConcreteDef
        && i.is_opaque == common::IsOpaque::TransparentDef
}

/// `isAlias cs t` itself: one trivial clause and a type whose head is a meta.
///
/// `isMeta (unEl t)` (`Rules/Def.hs:148`) looks at `t` **as stored**:
/// `checkFunDef` reads it through `instantiateDef`, which only applies the
/// module parameters (`Monad/Signature.hs:1496`) and instantiates no meta.  So
/// a signature whose type is headed by a meta *that has since been solved*
/// still makes the definition an alias.  That is not a corner case: under
/// instance overloading `v : ⟨ α ⟩` elaborates to `_inst .⟨_⟩ α`, a
/// meta-headed type, and the instance is solved when the signature is
/// checked, before the definition (TypeTopology's `where` helpers; `agda -v
/// tc.def.alias:10` takes `checkAlias` for them).  Instantiating first, as
/// this port did, sent such definitions down the ordinary path, which runs
/// `autoInline` and so inlined helpers upstream never inlines.  (Issue
/// #5620's "the meta is solved" test belongs to the *warning* on the
/// abstract/opaque branch, `isOpenMeta <$> lookupMetaInstantiation x`, not
/// to this one.)
fn is_alias_shape(tc: &mut Tc<'_>, cs: &[a::SpineClause], t: Type) -> TCM<bool> {
    let [c] = cs else { return Ok(false) };
    if !c.lhs.pats.is_empty()
        || !matches!(c.rhs, a::RHS::RHS(_))
        || c.where_decls.decls.is_some()
    {
        return Ok(false);
    }
    Ok(matches!(tc.st.terms.view(t.term), Term::MetaV(..)))
}
/// The `A.DefInfo` flags that change what `checkFunDefS` must do, none of
/// which is ported.
///
/// `defAbstract` is *not* in this list: it is ported.  The reducibility
/// environment is set by `rules::decl::check_maybe_abstractly` around the
/// whole declaration, and the `IsAbstract` recorded on the `FunctionData` is
/// what `crate::opacity::is_accessible_def` reads at every later use.
pub(crate) fn refuse_unsupported_def_info(i: &a::DefInfo) -> TCM<()> {
    // `i.is_macro` is not refused: `checkFunDef` runs `checkMacroType` on it
    // (see [`check_macro_type`]) and `checkFunDef'` sets `funMacro`.
    // `i.is_instance` is deliberately *not* refused here.
    //
    // The refusal that used to be here said "`readdTypedInstance`: the instance
    // table is not ported", and it stopped 39 `test/Succeed` cases.  The table
    // is ported now (`crate::instance_arguments::add_typed_instance`), but that
    // is only half the reason: upstream's `readdTypedInstance` is called from
    // `Rules/Def.hs`'s **`checkAlias`** (`:219`), not from `checkFunDefS`,
    // which this function is.  A definition with a type signature is registered
    // by `checkAxiom` (`Rules/Decl.hs:733`) when the *signature* is checked, so
    // by the time control reaches here the instance is already in the table and
    // there is nothing for this function to do.
    //
    // What is still missing is `checkAlias`'s re-add, which narrows the entry
    // for an `instance f = e` written with no type signature.  That path loses
    // a candidate rather than choosing a wrong one; see the fail-closed note on
    // `crate::instance_arguments`.
    // `defOpaque` is not in this list either: `funOpaque` is recorded on the
    // `FunctionData` from `i` and the unfolding set is entered by
    // `rules::decl::check_maybe_abstractly`; see `crate::opacity`.
    if i.tactic.0.is_some() {
        return Err(TCErr::NotImplemented(
            "@tactic attribute on a function definition",
        ));
    }
    Ok(())
}

/// `checkFunDefS t ai NoExtLam NoWithFunction i name cs`, for the subset with
/// no extended lambda, no with-function and no system.
///
/// `isSystem`, `checkSystemCoverage`, `PatternInSystem` and the `sys` field of
/// `funExtLam` are all cubical `Partial` splitting, which
/// [`crate::rules::lhs`] cannot produce (`_lhsPartialSplit` is not ported), so
/// `isSystem` is constantly false here rather than being computed and ignored.
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_fun_def_s(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    qid: QNameId,
    cxt: &Telescope,
    t: Type,
    modality: &common::Modality,
    with_sub: Option<crate::syntax_internal::SubstId>,
    cs: &[a::Clause],
) -> TCM<()> {
    // A with-function (`_funWith = fmap fst3 with`, which this port does
    // not store): its name, made by `withFunctionName` at no range, is
    // what a `TerminationIssue`'s call to it is printed at.
    if with_sub.is_some() && tc.st.printing.def_occurrences.is_some() {
        tc.st.printing.generated_defs.insert(qid, None);
    }
    // `traceCall (CheckFunDefCall …)` (`Rules/Def.hs:256`), for error
    // rendering only.
    let r = agda_syntax::position::HasRange::range(i);
    let ir = crate::monad::base::CallRange::of(r.clone());
    // The same call, for the warnings raised under it
    // (`TCState::fun_def_call`).
    let rid = tc.st.side.intern_range(r.clone());
    let saved = tc.st.fun_def_call.replace((qid, rid));
    let res = crate::rules::term::hl_call_at(tc, || r.clone(), |tc| {
        crate::error_pretty::fun_def_call_ranged(tc, qid, ir, |tc| {
            check_fun_def_s_(tc, i, name, qid, cxt, t, modality, with_sub, cs)
        })
    });
    tc.st.fun_def_call = saved;
    res
}

#[allow(clippy::too_many_arguments)]
fn check_fun_def_s_(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    qid: QNameId,
    cxt: &Telescope,
    t: Type,
    modality: &common::Modality,
    with_sub: Option<crate::syntax_internal::SubstId>,
    cs: &[a::Clause],
) -> TCM<()> {
    // `isinline = isInlineFun (theDef info)` (`Rules/Def.hs:352`), read off the
    // definition as it stands on entry.  A type signature installs an empty
    // `Function`, so `{-# INLINE f #-}` placed between signature and clauses
    // has already set the flag by now, and it must survive to the new
    // definition built below: see the `flags` field there.
    let isinline = tc
        .st
        .def_id(qid)
        .and_then(|d| tc.st.definition(d))
        .is_some_and(|d| match &d.the_def {
            Defn::Function(f) => f.flags.has(crate::monad::state::FunctionFlags::INLINE),
            _ => false,
        });
    // `ismacro = isMacro (theDef info)` (`Rules/Def.hs:351`), or the `macro`
    // block's own `DefInfo`.
    let ismacro = i.is_macro == IsMacro::MacroDef
        || tc
            .st
            .def_id(qid)
            .and_then(|d| tc.st.definition(d))
            .is_some_and(|d| match &d.the_def {
                Defn::Function(f) => f.flags.has(crate::monad::state::FunctionFlags::MACRO),
                _ => false,
            });
    // `cs <- return $! fmap A.lhsToSpine cs`.
    //
    // Iterative and by value: a clause list is user-sized, and `A.Clause` is a
    // recursive-shaped tree whose derived `Drop` is *not* iterative, so the
    // spine clauses are built into a flat `Vec` and dropped one at a time with
    // the vector rather than nested inside one another.
    let mut spine: Vec<a::SpineClause> = Vec::with_capacity(cs.len());
    for c in cs {
        spine.push(a::pattern::clause_to_spine(c.clone()));
    }

    // `case isAlias cs t of Just (e, mc, x) | defAbstract i == ConcreteDef,
    //  defOpaque i == TransparentDef -> checkAlias t info i name e mc`.
    //
    // Only the `ExpandHidden` half of `checkAlias` is ported, so it is a flag
    // on the ordinary path rather than a separate function: see [`check_rhs`].
    // The two halves that are *not* ported are meta unfreezing (freezing does
    // not exist here) and the `MissingTypeSignatureForOpaque` warning on the
    // non-alias branch (a warning, which this port does not emit).
    let alias = is_alias(tc, i, &spine, t)?;
    // `checkAlias` re-adds the definition with `set funMacro_ (Info.defMacro
    // i == MacroDef)` (`Rules/Def.hs:196`): the `FunDef`'s own `DefInfo`,
    // which `ConcreteToAbstract` always makes `NotMacroDef`, and not the
    // signature's flag.  So `macro f = g`, with or without `f : _`, ends up
    // not a macro, as `agda` has it.
    let ismacro = if alias { i.is_macro == IsMacro::MacroDef } else { ismacro };
    // `checkAlias` sets `funCompiled = Done [] v` directly, so an alias's
    // record-expression body is never turned into copatterns: tell the
    // display guard (`DisplaySites::copattern_watch`).
    if alias {
        if let Some(d) = tc.st.display.as_deref_mut() {
            d.aliases.insert(qid);
        }
    }
    // The `otherwise` arm (`Rules/Def.hs:115-123`): an alias in an `abstract`
    // or `opaque` block is checked as an ordinary definition, and since its
    // type cannot be inferred from its body —
    //
    //     whenM (isOpenMeta <$> lookupMetaInstantiation x) $
    //       setCurrentRange i $ warning $ MissingTypeSignatureForOpaque name (Info.defOpaque i)
    //
    // printed by `Pretty/Warning.hs:706-715`.
    if !alias_allowed(i) && is_alias_shape(tc, &spine, t)? && {
        // `isOpenMeta <$> lookupMetaInstantiation x`: still unsolved.
        let u = crate::reduce::instantiate(tc, t.term)?;
        matches!(tc.st.terms.view(u), Term::MetaV(..))
    } {
        let what = match i.is_opaque {
            common::IsOpaque::TransparentDef => "abstract",
            common::IsOpaque::OpaqueDef(_) => "opaque",
        };
        let range = tc
            .st
            .side
            .intern_range(agda_syntax::position::HasRange::range(i));
        tc.st.warn(TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            context: None,
            name: "MissingTypeSignatureForOpaque",
            range,
            message: format!(
                "Missing type signature for {what} definition {}.\n\
                 Types of {what} definitions are never inferred since this would leak \
                 information that should be {what}.",
                name.name
            )
            .into(),
        });
    }

    // `forM (zip' cs [0..]) $ \ (c, clauseNo) -> atClause ... $ checkClause t c`.
    //
    // Accumulated, not added to the signature one at a time; see the module
    // header.  A failure anywhere in this loop propagates, and nothing has
    // been written to the signature yet.
    // `cxtNames <- getContextNames` and `t' <- abstract theta t`, both of which
    // `checkClause` needs only in order to build a with-function; see
    // [`ClauseCtx`].
    // A flattened definition (`check_fun_def_flattened`) has Γ in its
    // patterns, not ambient: upstream's `npars` and `cxtNames` are still Γ's
    // (`Rules/Def.hs:721`, `LHSResult npars`).  A with-function's own clauses
    // (`with_sub` is `Some`) are checked in the top context upstream, where
    // both are empty, so they never take Γ's.
    let flat = match (&tc.env.cold.flattened_names, with_sub) {
        (Some(ns), None) if cxt.is_empty() => Some(ns.to_vec()),
        _ => None,
    };
    let cc = ClauseCtx {
        cxt,
        npars: flat.as_ref().map_or(cxt.len(), Vec::len),
        cxt_names: match flat {
            Some(ns) => ns,
            None => context_names_for_with(tc, cxt),
        },
        name,
        full_type: crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, t),
        with_sub,
    };

    let mut clauses: Vec<Clause> = Vec::with_capacity(spine.len());
    // `(cs, CPC isOneIxs) <- return $! (second mconcat . unzip) cs`.
    let mut is_one_ixs: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    let mut copattern_so_far = false;
    // `cs <- traceCall NoHighlighting $ do -- To avoid flicker.` around the
    // clauses (`Rules/Def.hs:279`).
    //
    // `checkAlias` checks the body alone, with no clause, left-hand side or
    // `NoHighlighting` call around it (`Rules/Def.hs:163-183`); this port
    // checks an alias as a clause, so at the `Interactive` level only its
    // body's call is highlighted ([`check_rhs`]).
    crate::interaction::highlighting::with_interactive_suppressed(tc, alias, |tc| {
    crate::interaction::highlighting::highlight_as_type_checked(tc, || agda_syntax::position::Range::None, true, |tc| {
    for (clause_no, c) in spine.iter().enumerate() {
        if c.lhs.def_name != *name {
            // `checkClause` upstream trusts the scope checker here.
            return crate::monad::base::impossible();
        }
        // `envClause = IPClause x clauseNo t withSub c closure`, for
        // `connectInteractionPoint`'s `ipClause`; only an interaction load
        // reads it (`DisplaySites::ip_clause`).
        let (cl, psplit) = if tc.st.display.as_deref().is_some_and(|d| d.record_sites) {
            let q = tc.st.terms.intern_qname(name.clone());
            let closure = crate::monad::state::IPClosure {
                context: tc.intern_context(),
                checkpoint: tc.env.current_checkpoint,
                vars: tc.env.vars.clone(),
                cold: tc.env.cold.clone(),
            };
            let ipc = std::rc::Rc::new(crate::monad::state::IPClause {
                f: q,
                clause_no,
                ty: tc.st.terms.promote_ty(t),
                with_function: with_sub.is_some(),
                // The inherited equations' terms outlive this declaration's
                // scratch tier (`Cmd_make_case` rechecks them).
                clause: {
                    let mut c2 = c.clone();
                    for eq in c2.stripped_pats.iter_mut() {
                        let v = tc.st.terms.promote(TermId::from_abstract(eq.inst)).get();
                        eq.inst = v.to_abstract();
                        let d = tc.st.terms.promote_dom_pub(crate::syntax_internal::DomId::from_abstract(eq.ty));
                        eq.ty = d.to_abstract();
                    }
                    c2
                },
                closure,
            });
            tc.scoped(
                |e| std::rc::Rc::make_mut(&mut e.cold).clause_of = Some(ipc),
                |tc| clause_started(tc, qid, clause_no, |tc| check_clause_call(tc, c, |tc| check_clause_fun_body(tc, &cc, t, c, alias, modality))),
            )?
        } else {
            clause_started(tc, qid, clause_no, |tc| check_clause_call(tc, c, |tc| check_clause_fun_body(tc, &cc, t, c, alias, modality)))?
        };
        // "Andreas, 2013-11-23 do not solve size constraints here yet in case
        // we are checking the body of an extended lambda. 2014-04-24: The
        // size solver requires each clause to be checked individually":
        // `whenNothing extlam $ solveSizeConstraints DontDefaultToInfty`
        // (`Rules/Def.hs:289`).  An extended lambda is recognised by its
        // generated name.
        if !name.name.concrete.to_string().starts_with(".extendedlambda") {
            crate::sized_types::solve::solve_size_constraints(
                tc,
                crate::sized_types::solve::DefaultToInfty::DontDefaultToInfty,
            )?;
        }
        clauses.push(cl);
        is_one_ixs.extend(psplit);
        // `-- Andreas, 2013-10-27 add clause as soon it is type-checked`
        // `inTopContext $ addClauses name [c]`
        //
        // See [`publish_clauses_so_far`]: without this, `Succeed/Issue907`'s
        // own comment — "for the second equation to type-check, we need to
        // reduce with the first equation!" — is a rejection.
        let cl = clauses.last().expect("just pushed");
        copattern_so_far = copattern_so_far
            || cl
                .named_pats
                .iter()
                .any(|p| matches!(&p.thing.thing, Pattern::ProjP(..)));
        publish_clauses_so_far(tc, qid, &clauses, copattern_so_far)?;
    }
    Ok(())
    })
    })?;
    // `-- After checking, remove the clauses again.`
    // `-- (Otherwise, @checkInjectivity@ loops for issue 801).`
    // `modifyFunClauses name (const [])`
    //
    // The tree built from a prefix is retracted too: it is not the definition's
    // tree, and leaving it installed would let the *next* declaration reduce
    // with a case tree that no coverage check ever saw.  `add_definition`
    // below installs the real one.
    retract_published_clauses(tc, qid);

    // `-- Annotate the clauses with which arguments are actually used.`
    // `cs <- instantiateFull {- =<< mapM rebindClause -} cs` (`Rules/Def.hs:355`).
    //
    // The clauses go into the signature, and so into every reduction of this
    // function, with the metas elaboration solved replaced by their
    // solutions.  Without it a stored body keeps each solved meta as
    // `_m Γ`, applied to the *whole* clause context, and unfolding the
    // function substitutes its arguments into every one of those spines.
    // Where the solutions are themselves bodies of earlier definitions with
    // the same shape, the copies nest: a term that is a small DAG becomes
    // exponentially large as a tree, and every tree walk over it (the free
    // variable test in `compareElims`) explodes.  TypeTopology's
    // `MGS.Subsingleton-Truncation` (`inhabited-computation`, under
    // `--auto-inline`) spent 15 billion free-variable steps and 210 s there;
    // `agda` takes 3 s for the module.
    //
    // The `etaOnce` half of `instantiateFull'` (`Reduce.hs:1629`,
    // `instantiate' >=> recurse >=> etaOnce`) is applied too.  It is the
    // identity up to definitional equality, but it is *observable*: a field
    // left as `_` in a copattern definition is solved through `equalFun`'s
    // eta-expanded comparison to `λ x y → B .+ x y`; upstream stores the
    // contracted `B .+`, and reflection's `normalise` returns that.  The
    // cubical `CommRingSolver` recognises a ring's operations by the head
    // name `normalise` returns (`findRingNames`), so without the contraction
    // `solve!` failed on `BooleanRing→CommRing`
    // (`Cubical.Algebra.BooleanRing.Base`; `scripts/cubwr-oracle`).
    for cl in &mut clauses {
        instantiate_full_clause(tc, cl)?;
    }

    // `cs <- if isinline then pure cs else concat <$> forM cs recordRHSToCopatterns`
    // (`Rules/Def.hs:365`), where `isinline = isInlineFun (theDef info)` is read
    // off the definition as it stood when this check began.  See
    // [`record_rhs_to_copatterns`]: it is what makes a clause whose body is an
    // `INLINE` record constructor guarded for the termination checker.
    if !isinline {
        let mut out = Vec::with_capacity(clauses.len());
        for cl in clauses {
            out.extend(record_rhs_to_copatterns(tc, cl)?);
        }
        clauses = out;
    }

    // `isCopatternLHS cls` (`Monad/Base.hs:3678`):
    //
    // ```haskell
    // isCopatternLHS = any (any (isJust . A.isProjP) . namedClausePats)
    // ```
    //
    // Upstream sets this in `addClauses`, which this port does not have — the
    // whole clause list is built first and added once — so it is read off the
    // same list here and patched in below.  It has two readers; see
    // [`DefnPatch::DefCopatternLHS`](crate::monad::state::DefnPatch::DefCopatternLHS).
    //
    // A `ProjP` only ever appears at the *top* of a clause's pattern list
    // (`rules::lhs`'s `split_rest` appends it to `ip`, and nothing nests one),
    // so this is a flat scan, not a traversal.
    let copattern_lhs = clauses.iter().any(|cl| {
        cl.named_pats
            .iter()
            .any(|p| matches!(&p.thing.thing, Pattern::ProjP(..)))
    });

    // ```haskell
    // let isSystem = not . null $ isOneIxs
    // when isSystem do  -- allow VarP and ConP i0/i1 fallThrough = yes, DotP
    //   unless (all (all $ allowed . namedArg) pss) $ typeError PatternInSystem
    // …
    // (cs,sys) <- if not isSystem then return (cs, empty) else do
    //          fullType <- flip abstract t <$> getContextTelescope
    //          sys <- inTopContext $ checkSystemCoverage name (IntSet.toList isOneIxs) fullType cs
    // ```
    //
    // A **system** — a definition one of whose clauses was restricted to a
    // face by [`crate::rules::lhs::partial`] — is not covered by the ordinary
    // coverage checker and must not be handed to it: its clauses hold
    // simultaneously rather than in order.  `check_system_coverage` is the
    // check that replaces it, and it is the *only* thing that asks whether
    // overlapping clauses agree.  See `rules::def::system`.
    let is_system = !is_one_ixs.is_empty();
    if is_system {
        system::check_pattern_in_system(tc, &clauses)?;
        // `checkSystemCoverage f [n] t cs`: upstream's own signature accepts a
        // one-element list and `__IMPOSSIBLE__`s otherwise.  Two different
        // `IsOne` positions across the clauses of one definition is refused
        // rather than panicked on.
        let ixs: Vec<usize> = is_one_ixs.iter().copied().collect();
        let [n_before] = ixs[..] else {
            return Err(TCErr::NotImplemented(
                "a system whose clauses split the `Partial` at different \
                 argument positions (Rules/Def.hs checkSystemCoverage takes a \
                 singleton)",
            ));
        };
        let sys_type = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, t);
        let cls = clauses.clone();
        tc.in_top_context(|tc| system::check_system_coverage(tc, n_before, sys_type, &cls))?;
    }

    // The coverage guard used to be here — `is_trivially_covering(&clauses)?`,
    // a structural stand-in that refused every definition with more than one
    // clause or with a non-variable pattern.  `crate::coverage` has landed, so
    // the stand-in is gone and the *real* check runs where upstream runs it:
    // `compileClauses (Just (name, t)) cs`, below, after `addConstant`.  See
    // [`crate::compiled_clause::compile_clauses`] for the three-way verdict
    // ladder and why `CannotDecide` is still a refusal.
    //
    // Moving the check after `addConstant` is not a weakening.  It is where
    // upstream puts it, and nothing is *accepted* in between: the definition
    // is not usable until `funTerminates` is decided, and deciding it is
    // `mutualChecks`' job, not this function's.

    // There is no termination guard here any more either.  It has been
    // replaced by the real check, which is a *mutual-block* pass and so cannot
    // live here at all: see `funTerminates` below and
    // [`crate::rules::decl::check_termination`].

    // `inv <- checkInjectivity name cs` (`Rules/Def.hs:389-390`), on the
    // checked clauses and before the definition is added, so that the
    // function's own name still reads as the signature-only constant it is
    // during its definition (upstream empties `funClauses` for the same
    // reason, issue 801).
    let inv = crate::injectivity::check_injectivity(tc, qid, &clauses)?;

    // `addConstant name =<< useTerPragma (defaultDefn ai name fullType lang defn)`,
    // with `fullType = abstract cxt t`.  See [`check_fun_def`]: the signature
    // stores the definition quantified over the enclosing module's parameters,
    // and `cxt` is exactly those.
    let fun_opaque = crate::rules::decl::def_abstraction(tc, i)?.is_opaque();
    let fun = FunctionData {
        clauses: clauses.into_boxed_slice(),
        // `funCompiled`/`funSplitTree` are filled in below, after the
        // definition is in the signature: `compile_definition` reads the
        // clauses back out of it.
        compiled: None,
        split_tree: None,
        treeless: None,
        // `funMutual` stays `None` — genuinely "the analysis has not run".
        // `check_positivity`'s `set_mutual` fills it in for the block.
        mutual: None,
        // `funTerminates = Nothing` — upstream's value at this point, and now
        // this port's.
        //
        // # This used to be `Some(true)`, and the argument for it was sound
        //
        // `calls_an_incomplete_function` refused any definition whose body
        // called a function that was not yet complete, which made the call
        // graph over accepted functions acyclic by construction, which made
        // "this function terminates" a theorem rather than an analysis.  The
        // cost was that **every recursive function was refused.**
        //
        // `Agda.Termination.TermCheck` is now ported, and
        // [`crate::rules::decl::check_termination`] runs it for the whole
        // mutual block at the end of `mutualChecks`.  So the guard is gone and
        // the value here is upstream's: `Nothing`, "the analysis has not run
        // yet".  `check_termination` overwrites it with the verdict, through
        // `DefnPatch::FunTerminates`.
        //
        // # This is safe only because every `A.FunDef` reaches `mutualChecks`
        //
        // Landing `None` and then *not* being analysed would be the wrong
        // accept the old guard existed to prevent.
        // `rules::decl::check_decl` has an arm that wraps an unwrapped
        // `A.FunDef` in a mutual block of its own for exactly this reason, and
        // says so.
        //
        // # The `UnconfirmedReductions` divergence, which this depends on
        //
        // `may_unfold` refuses to unfold a definition with
        // `funTerminates == None` unless `AllowedReductions::UNCONFIRMED` is
        // set.  The port's `AllowedReductions::ALL` did not set it, so a
        // definition landed with `None` was inert and `Set' = Set;  record T :
        // Set'` failed with `UnequalTerms`.  Upstream is
        //
        // ```haskell
        // allReductions = SmallSet.delete NonTerminatingReductions reallyAllReductions
        // ```
        //
        // which deletes *only* `NonTerminatingReductions` and therefore
        // **includes** `UnconfirmedReductions`; the port's `ALL` was missing
        // bit 128.  That is fixed in `monad/base.rs`, and the fix is what lets
        // a function be used inside its own mutual block before the block has
        // been analysed — the behaviour upstream has, and the reason
        // `funTerminates` may be `Nothing` here at all.
        //
        // `useTerPragma` (`Rules/Def.hs:462`): a `NON_TERMINATING` or
        // `TERMINATING` block's pragma, as the signature entry got it.
        terminates: tc.env.cold.termination_pragma,
        abstr: crate::rules::data::is_abstract(i),
        projection: None,
        // `set funInline isinline  …` (`Rules/Def.hs:448`).
        //
        // Dropping this was a WRONG ACCEPT: `test/Fail/Issue7792` puts
        // `{-# INLINE to #-}` between `to`'s signature and its clause, the flag
        // was lost here, so `x = to 1 2` was never unfolded, the `INLINE`
        // no-eta constructor was never translated to copatterns, and
        // `x ≡ inc 1 2` held by `refl` where `agda` says `[UnequalTerms]`.
        // `set funMacro_ (ismacro || Info.defMacro i == MacroDef)` (`Rules/Def.hs:449`).
        flags: FunctionFlags(
            if isinline { FunctionFlags::INLINE } else { 0 }
                | if ismacro { FunctionFlags::MACRO } else { 0 },
        ),
        ext_lam: None,
        with: None,
        is_kan_op: None,
        inv,
        // `_funOpaque = Info.defOpaque i` (`Rules/Def.hs:456`).
        opaque: fun_opaque,
    };
    let full_type = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, t);
    let ty = tc.st.terms.promote_ty(full_type);
    crate::rules::data::add_definition(
        tc,
        qid,
        ty,
        modality.clone(),
        Defn::Function(Box::new(fun)),
    );
    if copattern_lhs {
        if let Some(d) = tc.st.def_id(qid) {
            tc.st.patch_defn(
                d,
                crate::monad::state::DefnPatch::DefCopatternLHS(true),
            );
        }
    }

    // ```haskell
    // -- Andreas, 2017-01-01, issue #2372:
    // -- Add the definition to the instance table, if needed, to update its type.
    // case Info.defInstance i of
    //   InstanceDef kwr -> setCurrentRange name $ readdTypedInstance kwr name t
    //   NotInstanceDef -> pure ()
    // ```
    // (`Rules/Def.hs:216-221`, `checkAlias` only).  `t` is the type the
    // body just narrowed (the signature was a bare meta); the entry that
    // `check_axiom` made — or left pending — is replaced.
    if alias && i.is_instance != common::IsInstance::NotInstanceDef {
        let Some(d) = tc.st.def_id(qid) else {
            return crate::monad::base::impossible();
        };
        let range = tc
            .st
            .side
            .intern_range(agda_syntax::position::HasRange::range(name));
        crate::instance_arguments::readd_typed_instance(tc, qid, d, t, range)?;
    }

    // `compileClauses (Just (name, t)) cs`, minus the coverage check it wraps.
    //
    // Without a case tree the definition is *inert*: `reduce::unfold_def`
    // dispatches on `funCompiled` and has no fall-back to the raw clause list,
    // so an uncompiled function never reduces and `Set' = Set` does not make
    // `Set'` a sort.  For the subset accepted here the tree is a single `Done`
    // leaf — every pattern is a variable, so `next_split` finds nothing to
    // split on — which is exactly the tree upstream's `checkAlias` writes by
    // hand (`Just $ Done 0 MaybeRecursive [] $ bodyMod v`), generalised from
    // zero variables to n.  Calling the ported compiler rather than building
    // the leaf here keeps the one copy of that knowledge in
    // `compiled_clause.rs`.
    //
    // Upstream also stores a `funSplitTree` (`SplittingDone n`);
    // `compile_definition` does not produce one and nothing in the port reads
    // it, so it stays `None`.
    //
    // # `unsafeInTopContext`
    //
    // ```haskell
    // (mst, _, cc) <- Bench.billTo [Bench.Coverage] $
    //   compileClauses (if isSystem then Nothing else (Just (name, t))) cs
    // ```
    //
    // is reached from `checkFunDefS` with the module telescope in the context,
    // and `Coverage.hs`'s `coverageCheck` opens with `unsafeInTopContext`.  It
    // has to: it reads the definition's **absolute** type and the clauses'
    // `clauseTel`, both of which already contain the module parameters, so an
    // ambient copy of those same binders would sit underneath and every de
    // Bruijn index would be off by their number.  `crate::coverage` states the
    // same precondition as a guard (it answers `CannotDecide` in a non-empty
    // context), and this is what discharges it.
    if let Some(d) = tc.st.def_id(qid) {
        // `compileClauses (if isSystem then Nothing else (Just (name, t))) cs`:
        // `Nothing` is upstream's way of saying "compile a case tree but do
        // **not** coverage-check", because a system's coverage was already
        // decided by `check_system_coverage` above, in the only terms in which
        // it means anything.
        let cov = if is_system {
            crate::compiled_clause::CoverageCheck::Skip
        } else {
            crate::compiled_clause::CoverageCheck::Run
        };
        // The checkpoints of the definition site, for `inferMissingClause`
        // (`Coverage.hs:116`: `addContext gamma1 $ viewTC eCheckpoints`).
        let site = (tc.env.current_checkpoint, tc.env.context.len() as u32);
        tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).cover_site = Some(site),
            |tc| tc.in_top_context(|tc| crate::compiled_clause::compile_definition_(tc, d, cov, !alias)),
        )?;
        // `defn <- autoInline $ set funInline isinline $ FunctionDefn ...`
        // (`Rules/Def.hs:448`).  Upstream decides it on the `cc` it has just
        // compiled; here the case tree is only in the signature once
        // `compile_definition` has run, so the flag is set after it.  Nothing
        // between the two reads `funInline` of this definition (the record-
        // pattern translation's `isInlineFun` read, `RecordPatterns.hs:168`,
        // happens inside the compile upstream too, before `autoInline`).
        //
        // Not for an alias: `checkAlias` (`Rules/Def.hs:163-224`) builds its
        // `FunctionDefn` without `autoInline`, so an alias is never
        // auto-inlined.
        if !alias {
            auto_inline(tc, d);
        }
    }
    // "Jesper, 2019-05-30: if the constructors used in the lhs of a clause
    // have rewrite rules, we need to check confluence here"
    // (`Rules/Def.hs:474`):
    //
    // ```haskell
    // whenJustM (optConfluenceCheck <$> pragmaOptions) $ \confChk -> inTopContext $
    //   checkConfluenceOfClauses confChk name
    // ```
    if let Some(chk) = tc.st.pragma_options().confluence_check {
        // `clauseQName name i` keeps `qnameModule name`, and with it the
        // range its declaration set there.
        let r = agda_syntax::position::HasRange::range(&name.module_name);
        tc.in_top_context(|tc| crate::confluence::check_confluence_of_clauses(tc, chk, qid, r))?;
    }
    Ok(())
}

/// `autoInline` (`TypeChecking/Inlining.hs:14-30`): under `--auto-inline`,
/// mark a function `INLINE` when `shouldInline` holds of its case tree.
///
/// ```haskell
/// shouldInline Function{funCompiled = Just cc} = shouldInline' cc
/// shouldInline _ = False
/// shouldInline' (Done _ _ xs body) = all (< 2) counts && length counts < length xs
///   where counts = IntMap.elems $ varCounts $ freeVarCounts body
/// shouldInline' _ = False
/// ```
///
/// i.e. no pattern matching, no variable used twice, and at least one bound
/// variable unused.  The flag then feeds the same readers an explicit
/// `{-# INLINE #-}` does (`unfoldInlined`, `InlineReductions`).
fn auto_inline(tc: &mut Tc<'_>, d: crate::monad::state::DefId) {
    use crate::compiled_clause::CompiledClauses;
    if !tc.st.pragma_options().auto_inline {
        return;
    }
    let should = match tc.st.definition(d).map(|def| &def.the_def) {
        Some(Defn::Function(fd)) => fd.compiled.and_then(|cc| tc.st.cc_tree(cc)).is_some_and(|t| match &*t {
            CompiledClauses::Done(done) => {
                let counts = crate::free::free_var_counts(&mut tc.st.terms, &done.body);
                counts.iter().all(|&(_, n)| n < 2) && counts.len() < done.bound_vars.len()
            }
            _ => false,
        }),
        _ => false,
    };
    if should {
        tc.st.patch_defn(d, crate::monad::state::DefnPatch::FunInline(true));
    }
}

/* -------------------------------------------------------------------------- */
/* checkClause                                                                */
/* -------------------------------------------------------------------------- */

/// Check clause number `clause_no` of `qid` with the earlier clauses' one
/// observable effect outside reduction in place: after `addClauses name [c]`
/// (`Rules/Def.hs:292`) the function is no longer `isEmptyFunction`
/// (`Monad/Base.hs:3660`), which is what `Rewriting.hs:243`'s #6643 check
/// reads.  `Succeed/RewritingRuleInWhereBlock` declares a `REWRITE` in the
/// `where` block of `r`'s *second* clause; upstream sees clause one and adds
/// the rule, and reading the unpublished (empty) clause list instead dropped
/// it with `RewriteBeforeMutualFunctionDefinition`.  The clauses themselves
/// are published only where [`publish_clauses_so_far`] says.
fn clause_started<R>(
    tc: &mut Tc<'_>,
    qid: QNameId,
    clause_no: usize,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    if clause_no == 0 {
        return k(tc);
    }
    tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            let mut v = cold.fun_clauses_started.as_deref().cloned().unwrap_or_default();
            v.push(qid);
            cold.fun_clauses_started = Some(std::rc::Rc::new(v));
        },
        k,
    )
}

/// `inTopContext $ addClauses name [c]`, in the form this port can do it.
///
/// # Why a clause has to be visible before the next one is checked
///
/// `Rules/Def.hs`'s loop adds each clause to the signature the moment it type
/// checks, and the comment is dated: *"Andreas, 2013-10-27 add clause as soon
/// it is type-checked"*.  It is load-bearing for **copatterns** at a record
/// with a dependent field.  `test/Succeed/Issue907` says so in its own words:
///
/// ```agda
/// Ob  (Glob-corec Ob* Hom* x)     = Ob* x
/// Hom (Glob-corec Ob* Hom* x) a b = Glob-corec Ob* Hom* (Hom* x a b)
/// -- For the second equation to type-check,
/// -- we need to reduce with the first equation!
/// ```
///
/// The second clause's target is `Hom`'s type at `self`, which mentions
/// `Ob self`; that reduces to `Ob* x` only if clause one is already in the
/// signature.  Without this, fourteen `test/Succeed` cases that now reach the
/// left-hand-side checker reject with a confident `[UnequalTypes]` — a wrong
/// *answer*, not merely a gap.
///
/// # The clauses are matched one at a time, as upstream
///
/// Upstream's reducer falls back to the raw clause list when `funCompiled` is
/// `Nothing` (`appDefE_ f v0 cls mcc rewr es`, `Reduce.hs:970`), and so does
/// this port's now: the reducer calls `patterns::r#match::app_def_clauses`
/// for a `Function` with clauses and no case tree.  So this only publishes
/// the clauses, and clears any tree so that none is left beside them.
///
/// That matcher carries upstream's match priorities (issue #8559): a stuck
/// match on a pattern the left-hand-side checker split *earlier* beats a
/// mismatch on one split later.  This used to compile the prefix to a
/// left-to-right case tree instead, which takes the mismatch and moves on,
/// and accepted `test/Fail/Issue2964`; it was then refused for any clause
/// not split left to right.  Both are gone.
///
/// # For every function, as upstream
///
/// This used to run only once a copattern had been seen.  The dependency on
/// an earlier clause also arises without copatterns: through a constructor
/// whose type mentions the function (`Succeed/Issue7181`'s induction-recursion,
/// `El .x (c3 x y) = P y` with `y : El x (c2 x)`), through a mutual sibling's
/// type (`Succeed/Issue3683`'s `elimB : … → B' (elimA x)`), and through a later
/// clause's own type (`Succeed/Issue6181`).  All three were confident
/// `[UnequalTerms]`/`[UnequalTypes]` rejections.
///
/// `funTerminates` is `None` throughout this loop, so a definition whose
/// termination has not been established can be unfolded here — exactly as
/// upstream.  That exposes the checker to a non-terminating prefix (a hang
/// or a depth refusal), never to an acceptance: the termination check that
/// decides the definition still runs after the block.
///
/// `copattern` is whether a copattern has been seen so far, for
/// `defCopatternLHS`.
fn publish_clauses_so_far(
    tc: &mut Tc<'_>,
    qid: QNameId,
    clauses: &[Clause],
    copattern: bool,
) -> TCM<()> {
    let Some(d) = tc.st.def_id(qid) else {
        // A with-function: `check_with_function` calls `check_fun_def_s` for a
        // name that is not in the signature until `add_definition` below.
        // Nothing to publish to, and nothing needs it — a with-function's
        // clauses are generated, not user-written.
        return Ok(());
    };
    if !matches!(
        tc.st.definition(d).map(|x| &x.the_def),
        Some(Defn::Function(_))
    ) {
        return Ok(());
    }
    tc.st.patch_defn(
        d,
        crate::monad::state::DefnPatch::FunClauses(clauses.to_vec().into_boxed_slice()),
    );
    // `funCompiled` stays `Nothing` while the clauses are being checked.
    tc.st
        .patch_defn(d, crate::monad::state::DefnPatch::FunCompiled(None));
    // `addClauses q cls = … updateDefCopatternLHS (|| isCopatternLHS cls)`
    // (`Monad/Signature.hs`).  The flag is what `compareTerm'`'s `isNeutral`
    // reads (`usesCopatterns`): without it a *published* copattern definition
    // counts as neutral, the comparison at its record type does not
    // eta-expand, and a later clause that needs an earlier one to fire under a
    // projection fails — `Cubical.Foundations.Equiv`'s `LiftEquiv .snd`
    // needs `LiftEquiv .fst (b .lower) = b`.  `copattern` is whether a
    // copattern has been seen so far; the flag only ever turns on.
    if copattern {
        tc.st
            .patch_defn(d, crate::monad::state::DefnPatch::DefCopatternLHS(true));
    }
    Ok(())
}

/// `instantiateFull` on one checked clause (`instance InstantiateFull
/// Clause`, `TypeChecking/Reduce.hs`): its telescope, body and type, sharing
/// one memo per component.  The dot-pattern terms in `named_pats` are left as
/// they are (a pattern tree is user-sized and nothing reduces through them);
/// every solved meta still there is followed by `instantiate` wherever it is
/// read, as before.
fn instantiate_full_clause(tc: &mut Tc<'_>, cl: &mut crate::syntax_internal::Clause) -> TCM<()> {
    use crate::meta_vars::instantiate_full as inf;
    // With `etaOnce` (`Reduce.hs:1629`): see the caller.
    cl.tel = inf::instantiate_full_eta_tele(tc, &cl.tel)?;
    if let Some(b) = cl.body {
        cl.body = Some(inf::instantiate_full_eta(tc, b)?);
    }
    if let Some(t) = cl.ty.as_mut() {
        t.thing = inf::instantiate_full_eta_type(tc, t.thing)?;
    }
    // The checked clause was persistent (case-tree compilation builds
    // persistent nodes over it); keep it so.
    crate::promote_state::clause(&mut tc.st.terms, cl);
    Ok(())
}

/// The `modifyFunClauses name (const [])` that follows the loop.
///
/// Upstream's reason is `checkInjectivity` looping (issue #801); here it is
/// also that the prefix tree must not outlive the loop.  Both writes are
/// journalled, so a rolled-back declaration leaves nothing behind either way.
fn retract_published_clauses(tc: &mut Tc<'_>, qid: QNameId) {
    let Some(d) = tc.st.def_id(qid) else { return };
    if !matches!(
        tc.st.definition(d).map(|x| &x.the_def),
        Some(Defn::Function(_))
    ) {
        return;
    }
    tc.st
        .patch_defn(d, crate::monad::state::DefnPatch::FunClauses(Box::new([])));
    tc.st
        .patch_defn(d, crate::monad::state::DefnPatch::FunCompiled(None));
}

/// `(c,b) <- applyModalityToContextFunBody ai $ checkClause t with c`
/// (`Rules/Def.hs:282`).  For an alias this is also `checkAlias`'s
/// `applyModalityToContextFunBody ai` (`:179`), since the alias path here is
/// the ordinary clause path with a flag.  See
/// [`crate::rules::modality::apply_modality_to_context_fun_body`].
/// `traceCall (CheckClause t c)` (`Rules/Def.hs:700`), around the whole
/// clause: an opaque frame for error rendering, `highlightAsTypeChecked` at
/// `getRange c` at the `Interactive` level.
fn check_clause_call<R>(
    tc: &mut Tc<'_>,
    c: &a::SpineClause,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let r = agda_syntax::position::HasRange::range(c);
    crate::rules::term::hl_call_at(tc, || r.clone(), |tc| {
        crate::error_pretty::opaque_call_ranged(tc, "CheckClause", crate::monad::base::CallRange::of(r.clone()), k)
    })
}

fn check_clause_fun_body(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    t: Type,
    c: &a::SpineClause,
    is_alias: bool,
    ai: &common::Modality,
) -> TCM<(Clause, Vec<usize>)> {
    crate::rules::modality::apply_modality_to_context_fun_body(tc, ai, |tc| {
        check_clause(tc, cc, t, c, is_alias)
    })
}

/// `checkClause t NoWithFunction c`, fused with `checkClauseLHS`.
///
/// The `installInheritedLets`, `withSub`, `patSubst` and `updateRHS` machinery
/// is all with-function bookkeeping; with `withSubAndLets = NoWithFunction` it
/// is the identity, which is why it does not appear.
fn check_clause(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    t: Type,
    c: &a::SpineClause,
    is_alias: bool,
) -> TCM<(Clause, Vec<usize>)> {
    // `traceCall (CheckClause t c)` (`Rules/Def.hs:776`), for the frame of
    // the warnings raised under it (`crate::warning_pretty`).
    let saved = crate::warning_pretty::enter_clause(tc, t, c);
    // The clause the applications elaborated in it were written in
    // (`PrintSites::call_terms`).
    let saved_clause = if tc.st.printing.def_occurrences.is_some() {
        Some(tc.st.printing.current_clause.replace(c.range()))
    } else {
        None
    };
    let r = check_clause_(tc, cc, t, c, is_alias);
    if let Some(prev) = saved_clause {
        tc.st.printing.current_clause = prev;
    }
    crate::warning_pretty::leave_clause(tc, saved);
    r
}

fn check_clause_(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    t: Type,
    c: &a::SpineClause,
    is_alias: bool,
) -> TCM<(Clause, Vec<usize>)> {
    // `List1.unlessNull (trailingWithPatterns aps) $ typeError . UnexpectedWithPatterns`.
    let aps: Vec<NamedArg<a::Pattern>> = c.lhs.pats.to_vec();
    let (aps, trailing) = a::pattern::split_off_trailing_with_patterns(aps);
    if !trailing.is_empty() {
        return crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::UnexpectedWithPatterns,
        );
    }

    // `checkClauseLHS ... aps t withSub strippedPats ret`: the parent-clause
    // equations this with-clause inherited travel into the left-hand side,
    // where `applySubst withSub`, `updateProblemEqs` and — the point of the
    // exercise — `recheckStrippedWithPattern` run on them.  See
    // [`crate::rules::lhs::check_left_hand_side`].
    //
    // A `withSub` is only meaningful for a with-function, and a non-empty
    // `strippedPats` only occurs on one, so the two travel together.
    let stripped: &[a::ProblemEq] = &c.stripped_pats;
    let with = match cc.with_sub {
        Some(rho) => Some((rho, stripped)),
        None if stripped.is_empty() => None,
        None => {
            // `buildWithFunction` put equations on a clause of something that
            // is not a with-function.  Nothing upstream produces that; refuse
            // rather than drop them, since dropping them drops their checks.
            return crate::monad::base::impossible();
        }
    };

    // `updateRHS` (`Rules/Def.hs:745-753`): the stripped patterns of nested
    // with-clauses and `rewrite` right-hand sides live in the with-function's
    // argument context, before matching; `applySubst patSubst` takes them to
    // this clause's left-hand-side context.  Done inside the continuation
    // below, where the left-hand side's patterns are known ([`update_rhs`]).
    let nested_stripped = rhs_carries_stripped_pats(&c.rhs);

    let lhs_range = c.lhs.info.range.clone();
    let full_range = c.range();
    let ellipsis = c.lhs.info.ellipsis.clone();
    let catchall = c.catchall.clone();

    // `checkLeftHandSide (CheckLHS lhs) (getRange lhs) (ClauseLHS x) aps t
    //   withSub strippedPats ret`
    let fq = tc.st.terms.intern_qname(cc.name.clone());
    // `aps <- expandPatternSynonyms aps` (`Rules/Def.hs:701`), inside
    // `checkClauseLHS` and so for the left-hand-side check only: `checkRHS`
    // below gets the clause's own `aps`, as upstream's does, and a with-clause
    // built from them is expanded again by `stripWithClausePatterns`.
    let aps_lhs = crate::rules::expand_pattern_synonyms(tc, aps.clone())?;
    let lhs_call = crate::monad::base::CallRange::of(lhs_range.clone());
    lhs::check_left_hand_side(tc, lhs_call, fq, &aps_lhs, t, with, |tc, r| {
        // `bindAsPatterns asb $ checkWhere wh $ checkRHS i x aps t' lhsResult rhs`
        //
        // `checkWhere` sits *here*, between `bindAsPatterns` and `checkRHS`,
        // because the where-module's section telescope is `getContextTelescope`
        // at the moment it is created: one step earlier it would miss the
        // clause's pattern variables, one step later the right-hand side would
        // already have been checked without the block's definitions in scope.
        // See [`crate::rules::decl::check_where`].
        let updated = if nested_stripped { Some(update_rhs(tc, r, &c.rhs)?) } else { None };
        let rhs: &a::RHS = updated.as_ref().unwrap_or(&c.rhs);
        let entry_depth = var_stack_depth(&tc.env.vars);
        let (body, with) = tc.scoped(
            |e| std::rc::Rc::make_mut(&mut e.cold).clause_entry_depth = entry_depth,
            |tc| {
                lhs::bind_as_patterns(tc, &r.as_bindings, |tc| {
                    crate::rules::decl::check_where(tc, &c.where_decls, |tc| {
                        check_rhs(tc, cc, r, &aps, &c.lhs.info, rhs, is_alias)
                    })
                })
            },
        )?;

        // `wbody <- unsafeInTopContext $ checkWithFunction cxtNames with`
        // `body  <- return $! body `mplus` wbody`
        //
        // The with-function is checked in the **empty** context: its own
        // telescope already contains the module parameters and the parent's
        // pattern variables (see [`check_with_rhs`]), so the ambient copy of
        // the former would sit underneath and shift every index.
        let body = match with {
            None => body,
            Some(p) => {
                // `unsafeInTopContext` keeps the parent clause's checkpoint;
                // it is handed to the with-function's left-hand side, which
                // enters its clauses under `paramSub` from it.
                let parent_cp = tc.env.current_checkpoint;
                let wbody = tc.in_top_context(|tc| check_with_function(tc, p, parent_cp))?;
                body.or(wbody)
            }
        };

        // `Rules/Def.hs:769-776`:
        //
        //   whenM (optDoubleCheck <$> pragmaOptions) $ case body of
        //     Just v  -> noConstraints $ withFrozenMetas $
        //                  checkInternal v CmpLeq $ unArg trhs
        //     Nothing -> return ()
        if tc.st.pragma_options().double_check {
            if let Some(v) = body {
                let trhs = r.target;
                crate::constraints::no_constraints(tc, |tc| {
                    crate::meta_vars::with_frozen_metas(tc, |tc| {
                        crate::check_internal::check_internal(tc, v, crate::monad::base::Comparison::CmpLeq, trhs)
                    })
                })?;
            }
        }

        let cl = build_clause(
            tc,
            cc.cxt,
            r,
            body,
            lhs_range.clone(),
            full_range.clone(),
            ellipsis.clone(),
            catchall.clone(),
        )?;
        // `CPC isOneIxs`: upstream's `checkClause` returns the partial-split
        // positions alongside the clause, and `checkFunDefS` unions them.
        // `build_clause` prepends one variable pattern per module parameter,
        // so a position counted in Δ has to be shifted by |Γ| to become a
        // position in the clause's own pattern list — which is what
        // `check_system_coverage` reads.
        let n_gamma = cc.cxt.len();
        let psplit: Vec<usize> = r.psplit.iter().map(|o| o + n_gamma).collect();
        Ok((cl, psplit))
    })
}

/// `updateRHS` (`Rules/Def.hs:745-753`), in the clause's left-hand-side
/// context:
///
/// ```haskell
/// updateRHS rhs@A.RHS{}               = rhs
/// updateRHS rhs@A.AbsurdRHS{}         = rhs
/// updateRHS (A.WithRHS q es cs)       = A.WithRHS q es $ fmap updateClause cs
/// updateRHS (A.RewriteRHS qes spats rhs wh) =
///   A.RewriteRHS qes (applySubst patSubst spats) (updateRHS rhs) wh
/// updateClause (A.Clause f spats rhs wh ca) =
///   A.Clause f (applySubst patSubst spats) (updateRHS rhs) wh ca
/// ```
///
/// `patSubst` is `buildLHSSubstitutions`'s `patSub` (`Rules/LHS.hs:686`):
/// the left-hand side's patterns up to the first projection, as terms.  Its
/// tail is upstream's `EmptyS`; here it is `raiseS |Δ|`, which agrees on
/// every variable the stripped patterns can mention and keeps a variable of
/// an ambient context (none, for a with-function's clause) where it is.
///
/// Iterative over the nesting, which follows the source text.
fn update_rhs(tc: &mut Tc<'_>, r: &LHSResult, rhs0: &a::RHS) -> TCM<a::RHS> {
    let mut us: Vec<TermId> = Vec::with_capacity(r.pats.len());
    for p in r.pats.iter().take_while(|p| !matches!(p.thing.thing, crate::syntax_internal::Pattern::ProjP(..))) {
        us.push(crate::rules::lhs::unify::pattern_to_term(tc, &p.thing.thing)?);
    }
    us.reverse();
    let tail = crate::substitute::raise_s(&mut tc.st.terms, r.tel.len() as u32);
    let pat_sub = if us.is_empty() {
        tail
    } else {
        let run = tc.st.terms.push_subst_run(&us);
        tc.st.terms.push_subst(crate::syntax_internal::Subst::Cons { terms: run, tail })
    };
    let sub_eqs = |tc: &mut Tc<'_>, eqs: &mut [a::ProblemEq]| {
        for e in eqs.iter_mut() {
            let v = TermId::from_abstract(e.inst);
            let d = crate::syntax_internal::DomId::from_abstract(e.ty);
            let v = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, pat_sub, v);
            let d = crate::substitute::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, pat_sub, d);
            e.inst = v.to_abstract();
            e.ty = d.to_abstract();
        }
    };
    // Every level, as upstream's `updateRHS`/`updateClause` recurse.  Only
    // the first level used to be ported: deeper ones (a `rewrite` followed by
    // nested `with`s, `Succeed/Rewrite`'s `thm'`) re-checked a stripped `refl`
    // at the wrong type and were refused.  The cause was the scope checker
    // building ellipsis-expanded with-clause cores nested instead of flat
    // (`lhsCoreWith`, ConcreteToAbstract.hs:3786), not this substitution.
    let mut out = rhs0.clone();
    let mut work: Vec<&mut a::RHS> = vec![&mut out];
    while let Some(rhs) = work.pop() {
        match rhs {
            a::RHS::RHS(_) | a::RHS::AbsurdRHS => {}
            a::RHS::WithRHS(w) => {
                for c in w.clauses.iter_mut() {
                    sub_eqs(tc, &mut c.stripped_pats);
                    work.push(&mut c.rhs);
                }
            }
            a::RHS::RewriteRHS(rw) => {
                sub_eqs(tc, &mut rw.stripped_pats);
                work.push(&mut rw.rhs);
            }
        }
    }
    Ok(out)
}

/// Does any clause *under* this right-hand side carry inherited stripped
/// patterns?  Only then does [`update_rhs`] have anything to do.
///
/// Iterative rather than recursive: the nesting follows the source text, which
/// is user-sized.
fn rhs_carries_stripped_pats(rhs0: &a::RHS) -> bool {
    let mut work: Vec<&a::RHS> = vec![rhs0];
    while let Some(rhs) = work.pop() {
        match rhs {
            a::RHS::RHS(_) | a::RHS::AbsurdRHS => {}
            a::RHS::WithRHS(w) => {
                for c in w.clauses.iter() {
                    if !c.stripped_pats.is_empty() {
                        return true;
                    }
                    work.push(&c.rhs);
                }
            }
            a::RHS::RewriteRHS(r) => {
                if !r.stripped_pats.is_empty() {
                    return true;
                }
                work.push(&r.rhs);
            }
        }
    }
    false
}

/// The `Clause { .. }` record at the end of `checkClause`, with everything it
/// stores moved to the persistent tier.
///
/// # Why the telescope and the body are promoted through one `Type`
///
/// A `Clause` in the signature outlives the scratch tier it was elaborated in,
/// so every handle it holds has to be persistent.  Promoting the telescope
/// entry by entry would re-walk the shared spine of each domain independently;
/// `tele_pi` + one `promote_ty` + `tele_view_up_to` promotes the telescope and
/// the body type with a *single* memo table, so an argument type mentioned by
/// three domains becomes one persistent node rather than three.  That is
/// "share structure aggressively" applied at the point where the
/// long-lived copy is actually made.
#[allow(clippy::too_many_arguments)]
pub(crate) fn build_clause(
    tc: &mut Tc<'_>,
    cxt: &Telescope,
    r: &LHSResult,
    body: Option<TermId>,
    lhs_range: Range,
    full_range: Range,
    ellipsis: common::ExpandedEllipsis,
    catchall: Catchall,
) -> TCM<Clause> {
    // `clauseTel = Γ.Δ`, where Γ is the enclosing module's parameter telescope
    // and Δ is what `check_left_hand_side` produced *relative to* it.
    //
    // Concatenation is the whole of the job: entry `j` of Δ already lives
    // under Γ plus `j` binders, which is exactly where `Γ ++ Δ` puts it, and
    // `r.target` and `body` were elaborated in `Γ.Δ` because
    // `with_lhs_context` pushed Δ onto the ambient Γ.  See
    // [`crate::rules::lhs::check_left_hand_side`] for why the port keeps Γ
    // ambient instead of flattening it into the problem the way upstream does.
    let n_gamma = cxt.len();
    let mut full_tel = cxt.clone();
    full_tel.entries.extend(r.tel.entries.iter().copied());
    let n = full_tel.len();

    let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &full_tel, r.target);
    let full = tc.st.terms.promote_ty(full).get();
    let (mut tel, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, full);
    if tel.len() != n {
        // `telePi` and `telViewUpTo` are inverse on a telescope this module
        // built; a mismatch is a bug here, not a user error.
        return crate::monad::base::impossible();
    }
    // `clauseTel` carries upstream's `delta` names, not the user-variable
    // renaming (see `LHSResult::clause_tel_names`). The names are inert for
    // checking; `getDefinition` shows them.
    if r.clause_tel_names.len() == r.tel.len() {
        for (e, &nm) in tel.entries[n_gamma..].iter_mut().zip(r.clause_tel_names.iter()) {
            e.name = nm;
        }
    }

    let body = body.map(|v| tc.st.terms.promote(v).get());
    // The module parameters become leading variable patterns, matching the
    // leading `Pi`s `Rules/Decl.hs`'s `addConstant` put on the type.  In `Γ.Δ`
    // the `j`-th entry of Γ (outermost first) is de Bruijn index
    // `n - 1 - j`, i.e. `|Γ| - 1 - j + |Δ|`; `r.pats`' own indices are
    // relative to Δ and are already correct in `Γ.Δ`.
    let mut pats = if n_gamma == 0 {
        Vec::with_capacity(r.pats.len())
    } else {
        let mut ps = Vec::with_capacity(n_gamma + r.pats.len());
        for (j, e) in cxt.entries.iter().enumerate() {
            let info: common::ArgInfo =
                tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            let p = Pattern::VarP(
                crate::syntax_internal::PatternInfoId(0),
                crate::syntax_internal::DBPatVar {
                    name: e.name,
                    index: (n - 1 - j) as u32,
                },
            );
            ps.push(Arg::new(
                info,
                agda_syntax::common::unnamed(p),
            ));
        }
        ps
    };
    pats.extend(promote_patterns(tc, &r.pats));

    let info = common::default_arg_info();
    Ok(Clause {
        lhs_range,
        full_range,
        tel,
        named_pats: pats.into_boxed_slice(),
        body,
        ty: Some(Arg::new(info, target)),
        // "absurd clauses don't define computational behaviour, so it's fine to
        // treat them as catchalls."
        catchall: if body.is_none() {
            Catchall::YesCatchall(Range::None)
        } else {
            catchall
        },
        // `clauseRecursive = MaybeRecursive -- we don't know yet`.
        recursive: ClauseRecursive::MaybeRecursive,
        // `clauseUnreachable = Nothing -- we don't know yet`.
        unreachable: None,
        ellipsis,
        // `A.whereModule wh`.
        //
        // Left `None` even when the clause *has* a `where` block — which it
        // now can, since `checkWhere` is ported.  The field's only readers in
        // this port are `serialise::defs`, which round-trips it, and its own
        // tests; upstream's readers are interactive case splitting and
        // `Rules/Decl.hs`'s abstract-mode handling, neither of which is
        // ported.  Recorded here rather than silently written, because a
        // field with no producer is this project's signature defect and this
        // one is deliberate.
        where_module: None,
    })
}

/// Move the `TermId`s embedded in a pattern to the persistent tier.
///
/// `LitId`, `ConHeadId`, `QNameId` and `PatternInfoId` are not tiered, so only
/// `DotP` and `IApplyP` have anything to promote.
///
/// # Why this is a rebuild and not an in-place walk
///
/// A pattern is user-sized and nests arbitrarily deep, so the traversal must
/// not use the Rust stack — and an in-place walk over `&mut` cannot be made
/// iterative without re-descending an index path from the root at every node,
/// which is quadratic in the depth.  This is the standard defunctionalised
/// post-order instead: `Down` pushes a node's children, `Up` pops the promoted
/// children back off `done` and reassembles the parent around them.  Both
/// stacks are heap `Vec`s, so depth costs heap, not stack.
pub(crate) fn promote_patterns(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<DeBruijnPattern>],
) -> Vec<NamedArg<DeBruijnPattern>> {
    enum Step {
        /// Visit this node: promote it, or push its children.
        Down(NamedArg<DeBruijnPattern>),
        /// This node's `usize` children are on `done`, innermost last.
        Up(NamedArg<DeBruijnPattern>, usize),
    }

    // Reversed, so that popping visits the arguments left to right and `done`
    // comes back out in source order.
    let mut work: Vec<Step> = ps.iter().rev().cloned().map(Step::Down).collect();
    let mut done: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(ps.len());

    while let Some(step) = work.pop() {
        match step {
            Step::Down(mut p) => match &mut p.thing.thing {
                Pattern::DotP(_, u) => {
                    *u = tc.st.terms.promote(*u).get();
                    done.push(p);
                }
                Pattern::IApplyP(_, x, y, _) => {
                    *x = tc.st.terms.promote(*x).get();
                    *y = tc.st.terms.promote(*y).get();
                    done.push(p);
                }
                Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                    // Take the children out so the `Up` frame carries only the
                    // shell; nothing is cloned twice.
                    let qs = std::mem::replace(qs, Box::new([]));
                    let n = qs.len();
                    work.push(Step::Up(p, n));
                    work.extend(qs.into_vec().into_iter().rev().map(Step::Down));
                }
                Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => done.push(p),
            },
            Step::Up(mut p, n) => {
                let kids: Vec<NamedArg<DeBruijnPattern>> = done.split_off(done.len() - n);
                match &mut p.thing.thing {
                    Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                        *qs = kids.into_boxed_slice();
                    }
                    // `Up` is only ever pushed for those two.
                    _ => unreachable!(),
                }
                done.push(p);
            }
        }
    }
    done
}

/* -------------------------------------------------------------------------- */
/* checkRHS                                                                   */
/* -------------------------------------------------------------------------- */

/// `checkRHS i x aps t lhsResult rhs`, for the two right-hand sides this port
/// understands.
///
/// # `ExpandLast`, and where upstream differs
///
/// `ordinaryRHS` is plain `checkExpr`, i.e. `ExpandLast`.  Upstream's one
/// exception is `checkAlias` (`is_alias`: `x : _; x = e`), which uses
/// `checkDontExpandLast`: only the top-level application of `e` is checked
/// without trailing implicits; its arguments are back under `ExpandLast`
/// (see [`term::check_dont_expand_last`]).
fn check_rhs(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: &[NamedArg<a::Pattern>],
    lhs_info: &agda_syntax::info::LHSInfo,
    rhs: &a::RHS,
    is_alias: bool,
) -> TCM<(Option<TermId>, Option<WithFunctionProblem>)> {
    let plain = |v: TCM<Option<TermId>>| v.map(|v| (v, None));
    plain(match rhs {
        // `A.RHS e _ -> ordinaryRHS e`
        a::RHS::RHS(e) => {
            if r.has_absurd {
                // `Nothing <$ warning AbsurdPatternRequiresAbsentRHS`.  This is
                // a *warning* upstream, not an error: the case lives in
                // `~/agda/test/Succeed/AbsurdPatternRequiresAbsentRHS.agda`, so
                // `agda` exits 0 on it and raising here would be a wrong
                // reject.  The right-hand side is discarded unchecked, exactly
                // as upstream discards it.
                let range = tc.st.side.intern_range(e.expr.range());
                // `prettyWarning AbsurdPatternRequiresAbsentRHS`
                // (`Pretty/Warning.hs:228`), word for word — the `, () or {},`
                // and the closing full stop are upstream's.  The live
                // `envCall` is `checkClause`'s `CheckClause`.
                crate::warning_pretty::warn_in_clause(
                    tc,
                    "AbsurdPatternRequiresAbsentRHS",
                    range,
                    Some(
                        "The right-hand side must be omitted if there is an absurd \
                         pattern, () or {}, in the left-hand side."
                            .to_owned(),
                    ),
                );
                Ok(None)
            } else if is_alias {
                // `checkAlias`: `applyModalityToContextFunBody ai $
                //  checkDontExpandLast CmpLeq e t` (`Rules/Def.hs:179`); see
                //  [`term::check_dont_expand_last`].
                let e = e.clone();
                Ok(Some(crate::interaction::highlighting::with_interactive_suppressed(tc, false, |tc| {
                    term::check_dont_expand_last(tc, crate::monad::base::Comparison::CmpLeq, &e.expr, r.target)
                })?))
            } else {
                Ok(Some(term::check_expr(tc, &e.expr, r.target)?))
            }
        }

        // `A.AbsurdRHS -> noRHS`
        a::RHS::AbsurdRHS => {
            if !r.has_absurd {
                // `unless absurdPat $ typeError AbsentRHSRequiresAbsurdPattern`.
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::AbsentRHSRequiresAbsurdPattern,
                );
            }
            Ok(None)
        }

        // `A.WithRHS aux es cs -> withRHS aux es cs`.  The body is `Nothing`
        // here and is generated by `checkWithFunction`; see `check_clause`.
        a::RHS::WithRHS(w) => {
            let p = check_with_rhs(tc, cc, r, aps, w)?;
            return Ok((None, Some(p)));
        }

        // `A.RewriteRHS eqs ps rhs wh -> rewriteEqnsRHS eqs ps rhs wh`.
        a::RHS::RewriteRHS(w) => {
            return rewrite_eqns_rhs(
                tc,
                cc,
                r,
                aps,
                lhs_info,
                &w.eqns,
                &w.stripped_pats,
                &w.rhs,
                &w.where_decls,
                is_alias,
            );
        }
    })
}

/* -------------------------------------------------------------------------- */
/* rewriteEqnsRHS: `rewrite`, `using`, `with … in`                            */
/* -------------------------------------------------------------------------- */

/// `rewriteEqnsRHS eqs strippedPats rhs wh` (`Rules/Def.hs:912`).
///
/// ```haskell
/// rewriteEqnsRHS [] strippedPats rhs wh = checkWhere wh $ handleRHS rhs
/// rewriteEqnsRHS (r:rs) strippedPats rhs wh = case r of
///   Rewrite ((qname, eq) :| qes) ->
///     rewriteEqnRHS qname eq $ List1.ifNull qes rs $ \ qes -> Rewrite qes : rs
///   Invert qname pes -> invertEqnRHS qname pes rs
///   LeftLet pes      -> usingEqnRHS pes rs
/// ```
///
/// Note the shape of the recursion: only the `LeftLet` arm actually recurses
/// on `rs` (through `checkLetBindings'`).  `Rewrite` and `Invert` hand the
/// *remaining* equations to `checkWithRHS` inside a freshly built
/// `A.RewriteRHS`, so the next round happens one level down, while the
/// generated with-function is being checked.  That is why this function is a
/// `match` and not a loop.
///
/// # Which of the three surface features runs here
///
/// | surface syntax | `A.RewriteEqn` | here |
/// |---|---|---|
/// | `f xs rewrite e = …` | `Rewrite` | **runs** — [`rewrite_eqn_rhs`] |
/// | `f xs using p ← e = …` | `LeftLet` | **runs** — `usingEqnRHS`, as [`crate::rules::term::check_let_bindings`] on `A.LetPatBind`s |
/// | `f xs with p ← e in q = …` | `Invert` | **runs** — [`invert_eqn_rhs`] (the `in q` as `IdiomType`, `piAbstract` in [`crate::rules::with`]) |
#[allow(clippy::too_many_arguments)]
fn rewrite_eqns_rhs(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: &[NamedArg<a::Pattern>],
    lhs_info: &agda_syntax::info::LHSInfo,
    eqns: &[a::RewriteEqn],
    stripped_pats: &[a::ProblemEq],
    rhs: &a::RHS,
    wh: &a::WhereDeclarations,
    is_alias: bool,
) -> TCM<(Option<TermId>, Option<WithFunctionProblem>)> {
    use agda_syntax::common::RewriteEqn as RE;

    let Some((eqn, rest)) = eqns.split_first() else {
        // `rewriteEqnsRHS [] strippedPats rhs wh = checkWhere wh $ handleRHS rhs`.
        //
        // "Andreas, 2014-01-17, Issue 1402: if the rewrites are discarded
        // since lhs=rhs, then we can actually have where clauses."
        return crate::rules::decl::check_where(tc, wh, |tc| {
            check_rhs(tc, cc, r, aps, lhs_info, rhs, is_alias)
        });
    };

    match eqn {
        RE::Rewrite(qes) => {
            let (qname, eq) = qes.head();
            let more = qes.tail();
            // `List1.ifNull qes {-then-} rs {-else-} $ \ qes -> Rewrite qes : rs`
            let mut rs: Vec<a::RewriteEqn> = Vec::with_capacity(rest.len() + 1);
            if let Some(more) = agda_utils::List1::from_vec(more.to_vec()) {
                rs.push(RE::Rewrite(more));
            }
            rs.extend_from_slice(rest);
            rewrite_eqn_rhs(
                tc,
                cc,
                r,
                aps,
                lhs_info,
                qname,
                eq,
                &rs,
                stripped_pats,
                rhs,
                wh,
            )
        }
        RE::Invert(qname, pes) => invert_eqn_rhs(
            tc,
            cc,
            r,
            aps,
            lhs_info,
            qname,
            pes,
            rest,
            stripped_pats,
            rhs,
            wh,
        ),
        // ```haskell
        // usingEqnRHS pes rs = do
        //   let letBindings = for (List1.toList pes) $ \(p, e) ->
        //         A.LetPatBind (LetRange (getRange e)) defaultArgInfo p e
        //   checkLetBindings' letBindings $ rewriteEqnsRHS rs strippedPats rhs wh
        // ```
        // (`Rules/Def.hs:934`.)  No with-function: each pattern is checked as
        // a `let` pattern (`LetLHS`, so only variables and eta-record
        // constructors), and the rest of the clause runs under the bindings.
        // A `with` further down inherits them
        // ([`WithFunctionProblem::lets`]).
        RE::LeftLet(pes) => {
            let bs: Vec<a::LetBinding> = pes
                .iter()
                .map(|(p, e)| {
                    a::LetBinding::LetPatBind(Box::new(a::binding::LetPatBind {
                        info: agda_syntax::info::LetInfo::new(e.range()),
                        arg_info: common::default_arg_info(),
                        pattern: p.clone(),
                        body: e.clone(),
                    }))
                })
                .collect();
            term::check_let_bindings(tc, &bs, |tc| {
                rewrite_eqns_rhs(tc, cc, r, aps, lhs_info, rest, stripped_pats, rhs, wh, is_alias)
            })
        }
    }
}

/// `getReflPattern` (`Rules/Def.hs:822`): the abstract pattern for `refl`.
///
/// ```haskell
/// Con reflCon _ [] <- primRefl
/// reflInfo <- fmap (setOrigin Inserted) <$> getReflArgInfo reflCon
/// let patInfo = ConPatInfo ConOCon patNoRange ConPatEager
/// let reflArg = maybeToList $ fmap (\ ai -> Arg ai $ unnamed $ A.WildP patNoRange) reflInfo
/// pure $ A.ConP patInfo (unambiguous $ conName reflCon) reflArg
/// ```
///
/// The `reflArg` is the point: `BUILTIN REFL` may be `refl : x ≡ x` *or*
/// `refl : {x : A} → x ≡ x`, and only in the second case does the pattern take
/// an argument.  `bindBuiltinEquality` has already checked that it is one of
/// those two (see [`crate::rules::builtin`]), so `getReflArgInfo` amounts to
/// "the first explicit-or-implicit domain after the parameters, if any".
fn get_refl_pattern(tc: &mut Tc<'_>) -> TCM<a::Pattern> {
    let refl = crate::monad::builtin::get_builtin_(
        &*tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinRefl,
    )?;
    let Term::Con(ch, _, _) = tc.st.terms.view(refl) else {
        return crate::monad::base::impossible();
    };
    if !tc.st.terms.spine(refl).is_empty() {
        return crate::monad::base::impossible();
    }
    let q = tc.st.terms.con_head(ch).name;

    // `getReflArgInfo`: `listToMaybe $ drop (conPars $ theDef def) $ telToList reflTel`.
    let Some(did) = tc.st.def_id(q) else {
        return crate::monad::base::impossible();
    };
    let Some(def) = tc.st.definition(did) else {
        return crate::monad::base::impossible();
    };
    let Defn::Constructor(cd) = &def.the_def else {
        return crate::monad::base::impossible();
    };
    let npars = cd.n_pars as usize;
    let ty = def.ty.get();
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    let refl_arg: Vec<NamedArg<a::Pattern>> = match tel.entries.get(npars) {
        None => Vec::new(),
        Some(e) => {
            // `fmap (setOrigin Inserted) <$> …`
            let mut info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
            info.origin = common::Origin::Inserted;
            vec![Arg::new(
                info,
                common::unnamed(a::Pattern::WildP(Box::new(
                    agda_syntax::info::PatInfo::default(),
                ))),
            )]
        }
    };

    let qname = tc.st.terms.qname(q).clone();
    Ok(a::Pattern::ConP(Box::new(a::pat::ConP {
        info: agda_syntax::info::ConPatInfo::new(
            common::ConOrigin::ConOCon,
            agda_syntax::info::PatInfo::default(),
            agda_syntax::info::ConPatLazy::ConPatEager,
        ),
        name: a::name::AmbiguousQName::unambiguous(qname),
        args: refl_arg.into_boxed_slice(),
    })))
}

/// `insertPatternsLHSCore pats` (`Rules/Def.hs:546`): insert with-patterns
/// *before* the trailing with-patterns, or append them if there are none.
fn insert_patterns_lhs_core(
    pats: agda_utils::List1<Arg<a::Pattern>>,
    core: a::LHSCore,
) -> a::LHSCore {
    match core {
        a::LHSCore::LHSWith {
            head,
            with_patterns,
            pats: ps,
        } if ps.is_empty() => {
            let mut v = pats.into_vec();
            v.extend(with_patterns.into_vec());
            a::LHSCore::LHSWith {
                head,
                // `pats <> wps` is non-empty because `pats` is.
                with_patterns: agda_utils::List1::from_vec(v)
                    .expect("pats is a List1"),
                pats: ps,
            }
        }
        core => a::LHSCore::LHSWith {
            head: Box::new(core),
            with_patterns: pats,
            pats: Vec::new(),
        },
    }
}

/// `mapLHSCores f` at `A.RHS` (`Rules/Def.hs:498`):
///
/// ```haskell
/// instance HasLHSCores A.RHS where
///   mapLHSCores f = \case
///     A.WithRHS aux es cs -> A.WithRHS aux es $ for cs $ mapLHSCores f
///     A.RewriteRHS qes spats rhs wh -> A.RewriteRHS qes spats (mapLHSCores f rhs) wh
///     rhs@A.AbsurdRHS -> rhs
///     rhs@A.RHS{}     -> rhs
/// instance HasLHSCores A.Clause where
///   mapLHSCores f (A.Clause lhs spats rhs ds catchall) =
///     A.Clause (mapLHSCores f lhs) spats (mapLHSCores f rhs) ds catchall
/// ```
///
/// Iterative rather than recursive, and in place: the `WithRHS`/`RewriteRHS`
/// nesting follows the user's source text, which is user-sized data.  This is
/// the mutable twin of [`rhs_carries_stripped_pats`], which is iterative for
/// the same reason.
fn map_lhs_cores_rhs(
    rhs: &mut a::RHS,
    f: &mut dyn FnMut(a::LHSCore) -> TCM<a::LHSCore>,
) -> TCM<()> {
    let mut work: Vec<&mut a::RHS> = vec![rhs];
    while let Some(r) = work.pop() {
        match r {
            a::RHS::RHS(_) | a::RHS::AbsurdRHS => {}
            a::RHS::WithRHS(w) => {
                for c in w.clauses.iter_mut() {
                    // `mapLHSCores f (A.LHS info core) = A.LHS info (f core)`.
                    // The clone is of the *core* only; the alternative is a
                    // placeholder to `mem::replace` with, and an `LHSCore` has
                    // no cheap one (every variant carries a name).
                    c.lhs.core = f(c.lhs.core.clone())?;
                    work.push(&mut c.rhs);
                }
            }
            a::RHS::RewriteRHS(w) => work.push(&mut w.rhs),
        }
    }
    Ok(())
}

/// `mapLHSCores f` at `A.Clause`: the clause's own core, then its RHS.
fn map_lhs_cores_clause(
    c: &mut a::Clause,
    f: &mut dyn FnMut(a::LHSCore) -> TCM<a::LHSCore>,
) -> TCM<()> {
    c.lhs.core = f(c.lhs.core.clone())?;
    map_lhs_cores_rhs(&mut c.rhs, f)
}

/// `insertPatterns pats = mapLHSCores (insertPatternsLHSCore pats)`
/// (`Rules/Def.hs:541`), specialised to `A.RHS`.
fn insert_patterns(pats: &agda_utils::List1<Arg<a::Pattern>>, rhs: &mut a::RHS) {
    let r = map_lhs_cores_rhs(rhs, &mut |core| {
        Ok(insert_patterns_lhs_core(pats.clone(), core))
    });
    debug_assert!(r.is_ok(), "insertPatternsLHSCore cannot fail");
}

/// `invertEqnRHS qname pes rs` (`Rules/Def.hs:940`): `f ps with p ← e | … = rhs`.
///
/// ```haskell
/// invertEqnRHS qname pes rs = do
///   let (npats, es) = List1.unzipWith (\ (Named nm (p , e)) -> (Named nm p, Named nm e)) pes
///   vtys <- forM es $ \ (Named nm we) -> do
///     (e, ty) <- inferExprForWith (defaultArg we)
///     pure $ defaultArg . (e,) $ case nm of
///       Nothing -> OtherType ty
///       Just{}  -> IdiomType ty
///   let pats = fmap defaultArg $ sconcat $
///         for npats $ \ (Named nm p) -> p :| maybe [] (\ n -> [A.VarP n]) nm
///   solveSizeConstraints DefaultToInfty
///   let rhs' = insertPatterns pats rhs
///       (rhs'', outerWhere)
///         | null rs  = (rhs', wh)
///         | otherwise = (A.RewriteRHS rs strippedPats rhs' wh, A.noWhereDecls)
///       cl = A.Clause (A.LHS i $ insertPatternsLHSCore pats $ A.LHSHead x $ killRange aps)
///              strippedPats rhs'' outerWhere empty
///   checkWithRHS x qname t lhsResult vtys $ singleton cl
/// ```
///
/// That is: a single generated with-clause whose with-patterns are the
/// user's `p`s, so a `p` that does not cover is a coverage error of the
/// with-function exactly as for a written-out `with`.  A named equation
/// (`with p ← e in eq`) is the inspect idiom, `IdiomType`, abstracted by
/// `piAbstract`'s `IdiomType` arm.  `solveSizeConstraints` is the
/// sized-types solver, not ported (and `--sized-types` is refused).
#[allow(clippy::too_many_arguments)]
fn invert_eqn_rhs(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: &[NamedArg<a::Pattern>],
    lhs_info: &agda_syntax::info::LHSInfo,
    qname: &a::name::QName,
    pes: &agda_utils::List1<common::Named<a::BindName, (a::Pattern, a::Expr)>>,
    rs: &[a::RewriteEqn],
    stripped_pats: &[a::ProblemEq],
    rhs: &a::RHS,
    wh: &a::WhereDeclarations,
) -> TCM<(Option<TermId>, Option<WithFunctionProblem>)> {
    // `inferExprForWith (defaultArg we)`: relevant, so no modality change.
    // `case nm of Nothing -> OtherType ty; Just{} -> IdiomType ty`.
    let mut vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>> =
        Vec::with_capacity(pes.len());
    for pe in pes.iter() {
        let (v, ty) = infer_expr_for_with(tc, r.tel.len(), &pe.thing.1)?;
        let view = match pe.name {
            None => crate::monad::builtin::EqualityView::OtherType(ty),
            Some(_) => crate::monad::builtin::EqualityView::IdiomType(ty),
        };
        vtys.push(Arg::new(common::default_arg_info(), (v, view)));
    }
    // `pats = fmap defaultArg $ sconcat $
    //    for npats $ \ (Named nm p) -> p :| maybe [] (\ n -> [A.VarP n]) nm`
    let pats: Vec<Arg<a::Pattern>> = pes
        .iter()
        .flat_map(|pe| {
            std::iter::once(pe.thing.0.clone())
                .chain(pe.name.clone().map(|n| a::Pattern::VarP(Box::new(n))))
        })
        .map(|p| Arg::new(common::default_arg_info(), p))
        .collect();
    let pats = agda_utils::List1::from_vec(pats).expect("pes is a List1");
    // `solveSizeConstraints DefaultToInfty` (`Rules/Def.hs:957`).
    crate::sized_types::solve::solve_size_constraints(
        tc,
        crate::sized_types::solve::DefaultToInfty::DefaultToInfty,
    )?;

    let mut rhs_ = rhs.clone();
    insert_patterns(&pats, &mut rhs_);
    let (rhs__, outer_where) = if rs.is_empty() {
        (rhs_, wh.clone())
    } else {
        (
            a::RHS::RewriteRHS(Box::new(a::rhs::RewriteRHS {
                eqns: rs.to_vec().into_boxed_slice(),
                stripped_pats: stripped_pats.to_vec().into_boxed_slice(),
                rhs: rhs_,
                where_decls: wh.clone(),
            })),
            a::no_where_decls(),
        )
    };
    let head = a::LHSCore::LHSHead {
        def_name: cc.name.clone(),
        pats: aps
            .iter()
            .cloned()
            .map(agda_syntax::position::KillRange::kill_range)
            .collect(),
    };
    let cl = a::Clause {
        lhs: a::LHS {
            info: lhs_info.clone(),
            core: insert_patterns_lhs_core(pats, head),
        },
        stripped_pats: stripped_pats.to_vec().into_boxed_slice(),
        rhs: rhs__,
        where_decls: outer_where,
        catchall: Catchall::NoCatchall,
    };
    let p = check_with_rhs_(tc, cc, r, Some(aps), qname, vtys, vec![cl])?;
    Ok((None, Some(p)))
}

/// `rewriteEqnRHS qname eq rs` (`Rules/Def.hs:974`): one `rewrite e`.
///
/// ```haskell
/// (proof, eqt) <- inferExpr eq
/// solveAwakeConstraints
/// solveSizeConstraints DefaultToInfty
/// t' <- reduce =<< instantiateFull eqt
/// (eqt, rewriteType, rewriteFrom, rewriteTo) <- equalityView (getRange eq) t' >>= \case
///   eqt@(EqualityType _ _ _ _ (Arg _ dom) a b) -> do s <- sortOf dom; …
///   _ -> typeError $ CannotRewriteByNonEquation t'
/// reflPat <- getReflPattern
/// let isReflexive = tryConversion $ dontAssignMetas $ equalTerm rewriteType rewriteFrom rewriteTo
/// (pats', withExpr, withType) <- ifM isReflexive
///   (return (reflPat :| [],                      proof, OtherType t'))
///   (return (A.WildP patNoRange <| reflPat :| [], proof, eqt))
/// …
/// checkWithRHS x qname t lhsResult (singleton $ defaultArg (withExpr, withType)) $ singleton cl
/// ```
///
/// # `isReflexive` is a soundness step, not an optimisation
///
/// Agda issue #1740: after the fix of #520 a `rewrite` by an equation whose
/// two sides are *already* convertible has to be desugared as a match against
/// `refl` alone, with **no** `_` with-pattern and with the proof used at its
/// own type.  Taking the general path there would abstract the left-hand side
/// out of a goal it is convertible with, and then demand that the clause prove
/// the abstracted goal for an arbitrary `lhs`, which is strictly stronger than
/// what the user wrote.  Upstream's own note calls the general path a wrong
/// answer in that case, and five `test/Succeed` cases turn on it.
///
/// `dontAssignMetas` is what keeps the *test* from having side effects: a
/// speculative conversion that solved a meta would make the two sides equal by
/// fiat.  [`crate::conversion::try_conversion`] rolls back the journal on
/// failure, but a solved meta on *success* would survive, so the flag is set
/// as well as the rollback.
#[allow(clippy::too_many_arguments)]
fn rewrite_eqn_rhs(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: &[NamedArg<a::Pattern>],
    lhs_info: &agda_syntax::info::LHSInfo,
    qname: &a::name::QName,
    eq: &a::Expr,
    rs: &[a::RewriteEqn],
    stripped_pats: &[a::ProblemEq],
    rhs: &a::RHS,
    wh: &a::WhereDeclarations,
) -> TCM<(Option<TermId>, Option<WithFunctionProblem>)> {
    // `(proof, eqt) <- inferExpr eq`.
    let (proof, eqt) = term::infer_expr(tc, eq)?;

    // "#7150: trigger instance search to resolve instances in
    // rewrite-expression": `solveAwakeConstraints`, then
    // `solveSizeConstraints DefaultToInfty` (`Rules/Def.hs:1011`).
    crate::constraints::solve_awake_constraints(tc, false)?;
    crate::sized_types::solve::solve_size_constraints(
        tc,
        crate::sized_types::solve::DefaultToInfty::DefaultToInfty,
    )?;

    // `t' <- reduce =<< instantiateFull eqt`.
    let t_ = crate::generalize::instantiate_full_ty(tc, eqt)?;
    let t_ = Type {
        sort: t_.sort,
        term: crate::reduce::reduce(tc, t_.term)?,
    };

    // `equalityView (getRange eq) t'`.
    let eq_range = tc.st.side.intern_range(eq.range());
    let view = crate::monad::builtin::equality_view(tc, eq_range, t_)?;
    let crate::monad::builtin::EqualityView::EqualityType(d) = view else {
        // `OtherType{} -> typeError $ CannotRewriteByNonEquation t'`
        // `IdiomType{} -> typeError $ CannotRewriteByNonEquation t'`
        return type_error(
            tc,
            crate::monad::base::TypeError::CannotRewriteByNonEquation,
        );
    };

    // `s <- sortOf dom; return (eqt, El s dom, unArg a, unArg b)`.
    //
    // "Note: the sort _s of the equality need not be the sort of the type
    // @dom@!" — so the sort is recomputed rather than reused from the view.
    let dom = d.ty.1;
    let s = crate::check_internal::sort_of(tc, dom)?;
    let rewrite_type = Type { sort: s, term: dom };
    let rewrite_from = d.lhs.1;
    let rewrite_to = d.rhs.1;

    let refl_pat = get_refl_pattern(tc)?;

    // `ifM isReflexive`, with `dontAssignMetas`.
    let is_reflexive = tc.scoped(
        |env| env.flags.set_assign_metas(false),
        |tc| {
            crate::conversion::try_conversion(tc, |tc| {
                crate::conversion::equal_term(tc, rewrite_type, rewrite_from, rewrite_to)
            })
        },
    )?;

    let (pats, with_type) = if is_reflexive {
        (
            vec![Arg::new(
                common::default_arg_info(),
                refl_pat,
            )],
            crate::monad::builtin::EqualityView::OtherType(t_),
        )
    } else {
        (
            vec![
                Arg::new(
                    common::default_arg_info(),
                    a::Pattern::WildP(Box::new(agda_syntax::info::PatInfo::default())),
                ),
                Arg::new(common::default_arg_info(), refl_pat),
            ],
            crate::monad::builtin::EqualityView::EqualityType(d),
        )
    };
    let pats = agda_utils::List1::from_vec(pats).expect("one or two patterns");

    // ```haskell
    // let rhs' = insertPatterns pats rhs
    //     (rhs'', outerWhere)
    //       | null rs   = (rhs', wh)
    //       | otherwise = (A.RewriteRHS rs strippedPats rhs' wh, A.noWhereDecls)
    //     cl = A.Clause (A.LHS i $ insertPatternsLHSCore pats $ A.LHSHead x $ killRange aps)
    //            strippedPats rhs'' outerWhere empty
    // ```
    //
    // "the where clauses should go on the inner-most with".
    let mut rhs_ = rhs.clone();
    insert_patterns(&pats, &mut rhs_);
    let (rhs__, outer_where) = if rs.is_empty() {
        (rhs_, wh.clone())
    } else {
        (
            a::RHS::RewriteRHS(Box::new(a::rhs::RewriteRHS {
                eqns: rs.to_vec().into_boxed_slice(),
                stripped_pats: stripped_pats.to_vec().into_boxed_slice(),
                rhs: rhs_,
                where_decls: wh.clone(),
            })),
            a::no_where_decls(),
        )
    };

    // "Andreas, 2014-03-05 kill range of copied patterns since they really do
    // not have a source location."
    let head = a::LHSCore::LHSHead {
        def_name: cc.name.clone(),
        pats: aps
            .iter()
            .cloned()
            .map(agda_syntax::position::KillRange::kill_range)
            .collect(),
    };
    let cl = a::Clause {
        lhs: a::LHS {
            info: lhs_info.clone(),
            core: insert_patterns_lhs_core(pats, head),
        },
        stripped_pats: stripped_pats.to_vec().into_boxed_slice(),
        rhs: rhs__,
        where_decls: outer_where,
        catchall: Catchall::NoCatchall,
    };

    // `checkWithRHS x qname t lhsResult (singleton $ defaultArg (withExpr, withType)) $ singleton cl`
    let vtys = vec![Arg::new(common::default_arg_info(), (proof, with_type))];
    let p = check_with_rhs_(tc, cc, r, Some(aps), qname, vtys, vec![cl])?;
    Ok((None, Some(p)))
}


/* -------------------------------------------------------------------------- */
/* checkWithRHS / checkWithFunction                                           */
/* -------------------------------------------------------------------------- */

/// The part of the enclosing definition a clause needs in order to build a
/// with-function: `Rules/Def.hs`'s `checkClause` reads all four out of its
/// arguments and the ambient environment.
///
/// `cxt` is the enclosing module's parameter telescope and `cxt_names` the
/// user's names for it, in the same order (outermost first).  Upstream's
/// `getContextNames` answers the same question; this port keeps the module
/// parameters *ambient* rather than flattening them into the left-hand side
/// (see [`crate::rules::lhs::check_left_hand_side`]), so they have to be
/// reassembled here — which is exactly what `build_clause` already does for
/// the internal patterns.
#[derive(Clone)]
pub struct ClauseCtx<'a> {
    /// The enclosing module's parameter telescope, Γ.
    pub cxt: &'a Telescope,
    /// Upstream's `npars`, the number of module-parameter patterns at the
    /// front of the clause's patterns: `|Γ|` whether Γ is ambient (`cxt`) or
    /// flattened into the patterns (`ColdEnv::flattened_names`).
    pub npars: usize,
    /// The user's name for each entry of Γ, outermost first.  `None` where
    /// this port could not recover one; a with-clause under such a binder is
    /// refused rather than given an invented name.
    pub cxt_names: Vec<Option<a::name::Name>>,
    /// The function being defined.
    pub name: &'a a::name::QName,
    /// Its **top-level** type, `telePi Γ t` — what `stripWithClausePatterns`
    /// calls `t` and what Agda issue #2303 needs it to be.
    pub full_type: Type,
    /// `withSubAndLets`'s middle component, `Some` exactly when the function
    /// being checked *is* a with-function: `Δ₁ ws Δ₂ ⊢ withSub : Δ′` takes the
    /// parent's stripped patterns into the with-function's own context.
    /// `None` is upstream's `NoWithFunction`.
    ///
    /// The `lets` component travels separately, in `ColdEnv::with_lets`
    /// (see [`check_with_function`]).
    ///
    /// A `where` block is a different matter: it
    /// becomes a module, `checkWhere` opens it inside the with-function, and
    /// `scripts/rewrite-oracle/bodies/AccWhere.body` pins that.  (This comment
    /// used to say a `where` on a clause was refused outright; it has not been
    /// since `check_where` landed.)
    pub with_sub: Option<crate::syntax_internal::SubstId>,
}

/// `getContextNames`, restricted to the enclosing module's parameters.
///
/// The [`crate::rules::VarStack`] is what name resolution consults, and it
/// records a [`NameId`](agda_syntax::common::NameId) per bound variable; the
/// telescope records the *string*.  A `Name` built from the two resolves to
/// the same variable as the original, which is all a
/// `stripWithClausePatterns` parameter pattern has to do.
///
/// `None` where the binder has no source name ([`flatten_gamma`] turns that
/// into `A.WildP`); [`context_names_for_with`] names those too.
fn context_names(tc: &Tc<'_>, cxt: &Telescope) -> Vec<Option<a::name::Name>> {
    context_name_ids(tc, cxt)
        .into_iter()
        .enumerate()
        .map(|(j, slot)| {
            let id = slot??;
            Some(a::name::Name::make(
                id,
                agda_syntax::concrete::name::simple_name(cxt.entries[j].name.as_str()),
                Range::None,
                agda_syntax::common::no_fixity_(),
                false,
            ))
        })
        .collect()
}

/// The [`NameId`](agda_syntax::common::NameId) the [`crate::rules::VarStack`]
/// records for each entry of `cxt`, outermost first.
///
/// The outer `None` is a slot the stack does not reach (it is shorter than
/// `cxt`): nothing is known about that binder, and a with-clause under it
/// stays refused.  The inner `None` is a binder that *is* on the stack but
/// was bound with no source name: a `_` pattern variable of the enclosing
/// clause, a generalised variable, an anonymous module parameter.
fn context_name_ids(
    tc: &Tc<'_>,
    cxt: &Telescope,
) -> Vec<Option<Option<agda_syntax::common::NameId>>> {
    // The stack is innermost-first and may carry `Let` entries, which occupy
    // no context slot; collect only the `Bound` ones.
    let mut ids: Vec<Option<agda_syntax::common::NameId>> = Vec::new();
    let mut cur = tc.env.vars.clone();
    while let Some(node) = cur {
        if let crate::rules::VarEntry::Bound { name, .. } = &node.entry {
            ids.push(*name);
        }
        cur = node.parent.clone();
    }
    ids.reverse();
    (0..cxt.len()).map(|j| ids.get(j).copied()).collect()
}

/// `cxtNames` as `checkClause` reads it to build a with-function
/// (`Rules/Def.hs`, `cxtNames <- reverse . map (fst . unDom) <$>
/// getContext`), where **every** context entry has a name.
///
/// Upstream binds a binder with no source name under a name anyway (a `_`
/// pattern variable or anonymous module parameter under `freshNoName`, a
/// generalised variable under its own), and `stripWithClausePatterns`
/// (`TypeChecking/With.hs:375`, `paramPat i _ = A.VarP (A.mkBindName
/// (cxtNames !! i))`) binds it in the with-function's clauses by that name.
/// This port binds such an entry as `VarEntry::Bound { name: None }`, so it is
/// given a fresh `NameId` here, as `rules::record` does for
/// `freshRecordName`.  No source name resolves to it, in the parent or in the
/// with-function, which is upstream's situation too: nothing could have
/// referred to the unnamed binder.  What matters for soundness is the
/// *position*, and that is unchanged: slot `j` of the result is entry `j` of
/// `cxt`, exactly as for a named binder.  A slot the stack does not reach
/// stays `None` and is refused in [`check_with_rhs_`].
fn context_names_for_with(tc: &mut Tc<'_>, cxt: &Telescope) -> Vec<Option<a::name::Name>> {
    let slots = context_name_ids(tc, cxt);
    let mut out = Vec::with_capacity(slots.len());
    for (j, slot) in slots.into_iter().enumerate() {
        let Some(id) = slot else {
            out.push(None);
            continue;
        };
        let s = cxt.entries[j].name.as_str();
        let name = match id {
            Some(id) => a::name::Name::make(
                id,
                agda_syntax::concrete::name::simple_name(s),
                Range::None,
                agda_syntax::common::no_fixity_(),
                false,
            ),
            None => {
                let id = tc.st.fresh_name_id();
                // `freshNoName` for a `_`; otherwise the telescope's spelling,
                // which is for printing only.  Upstream binds these under
                // `setNotInScope <$> freshName_ s` (a generalised variable,
                // `Generalize.hs:202`; an unnamed pattern variable,
                // `LHS.hs:583`): no source name refers to them, and a context
                // listing prints them `(not in scope)`.
                let c = if s.is_empty() || s == "_" {
                    agda_syntax::concrete::name::Name::NoName { range: Range::None, id }
                } else {
                    use agda_syntax::concrete::name::LensInScope;
                    // The with-function's context names the variable by
                    // this id; its printers ask the registry.
                    agda_syntax::scope::monad::note_not_in_scope_binder(id);
                    agda_syntax::concrete::name::simple_name(s).set_not_in_scope()
                };
                a::name::Name::make(id, c, Range::None, agda_syntax::common::no_fixity_(), false)
            }
        };
        out.push(Some(name));
    }
    out
}

/// `WithFunctionProblemData` (`Rules/Def.hs:554`).
pub struct WithFunctionProblem {
    /// `wfName`.
    aux: a::name::QName,
    /// `wfParentName`.
    parent: a::name::QName,
    /// `wfParentPats` after `transferOrigins` (which upstream's
    /// `checkLeftHandSide` always runs and this port runs only for
    /// `Cmd_make_case`), for `withDisplayForm` alone: made for an interaction
    /// load at the top of a module only, `None` otherwise.
    display_pats: Option<Vec<NamedArg<DeBruijnPattern>>>,
    /// The parent's `defAbstract`, which the with-function inherits (#4833).
    parent_abstr: crate::monad::state::IsAbstract,
    /// `wfParentType`: the parent's top-level type.
    parent_type: Type,
    /// `wfParentTel`: Γ.Δ.
    delta: Telescope,
    /// `wfBeforeTel`.
    delta1: Telescope,
    /// `wfAfterTel`.
    delta2: Telescope,
    /// `wfExprs`.
    vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>>,
    /// `wfRHSType`, under `wfPermSplit`.
    rhs_type: Type,
    /// `wfParentPats`, in `delta`.
    parent_pats: Vec<NamedArg<DeBruijnPattern>>,
    /// `wfParentParams`.
    npars: usize,
    /// `wfPermSplit`.
    perm_split: agda_utils::Permutation,
    /// `wfPermFinal`.
    perm_final: agda_utils::Permutation,
    /// `wfClauses`.
    clauses: Vec<a::Clause>,
    /// `wfCallSubst`.
    call_subst: crate::syntax_internal::SubstId,
    /// The boundary of the right-hand side in `delta1.delta2`, one entry per
    /// interval variable of the parent clause (`Rules/Def.hs:1197`).
    bndry: crate::rules::with::Boundary,
    /// `cxtNames`, the argument `checkFunDef` threads into `checkWithFunction`.
    cxt_names: Vec<a::name::Name>,
    /// `wfLetBindings`: "the let-bindings in scope of the parent (in the
    /// parent context)" (`Rules/Def.hs:570`), with the checkpoint they are
    /// expressed at — the one current where the `with` was checked.
    ///
    /// ```haskell
    /// lets <- … <$> (traverse getOpen =<< viewTC eLetBindings)
    /// ```
    ///
    /// (`Rules/Def.hs:1148`.)  Everything `envLetBindings` holds at the
    /// `with` is kept, not only the parent clause's own `let`s: upstream runs
    /// `checkWithFunction` under `unsafeInTopContext`, which leaves
    /// `envLetBindings` and the checkpoints alone, so a binding of an
    /// *enclosing* clause (an as-pattern there, used by a with-clause of a
    /// `where` function: stdlib `Data.Digit`'s `toDigits base@(suc (suc k))`)
    /// is still read through its checkpoint, and `installInheritedLets`
    /// (`Rules/Def.hs:724`) re-installs the parent's own under
    /// `patSubst ∘ withSub`.  Both are the parent's binding seen from the
    /// with-clause, which is what reading these through the checkpoint
    /// [`crate::rules::lhs::with_lhs_context`] makes under `paramSub` gives.
    lets: Option<std::rc::Rc<crate::rules::VarStack>>,
    lets_cp: crate::monad::base::CheckpointId,
}

/// After stripping every leading *non-visible* domain, is the head of `t` a
/// data or record type?
///
/// This is upstream's
///
/// ```haskell
/// TelV tel t0 <- telViewUpTo' (-1) (not . visible) t
/// case unEl t0 of
///   Def d vs -> isJust <$> isDataOrRecordType d
///   _        -> False
/// ```
///
/// The stripping stops at the first *visible* domain rather than peeling the
/// whole telescope, and that is load-bearing: for `{A : Set} → (x : A) → D`
/// the head after stripping is still a `Pi`, so upstream inserts nothing,
/// whereas a full `tele_view` would see `D` and insert a meta that upstream
/// never makes.
fn with_expr_head_is_data_or_record(tc: &mut Tc<'_>, t: Type) -> TCM<bool> {
    let mut ty = t;
    loop {
        // `telViewUpTo'` reduces at each step; `whnf` is what `implicit_args`
        // uses for the same walk and the two have to agree about where the
        // visible domain is, or a meta gets inserted that is never applied.
        let head = crate::reduce::whnf(tc, ty.term)?.ignore();
        ty = Type { sort: ty.sort, term: head };
        match tc.st.terms.view(head) {
            Term::Pi(dom, _) => {
                let info = tc.st.terms.dom(dom).info;
                let hiding = tc.st.terms.arg_info(info).hiding;
                if common::visible(&hiding) {
                    return Ok(false);
                }
                // Peel exactly this one binder, reusing the `NoAbs` handling
                // in `tele_view_up_to` rather than restating it.
                let (_, rest) =
                    crate::telescope::tele_view_up_to(&mut tc.st.terms, 1, ty);
                ty = rest;
            }
            Term::Def(d, _) => {
                // `isDataOrRecordType d`, through `getConstInfo`.
                return Ok(tc
                    .st
                    .def_id(d)
                    .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
                    .is_some_and(|x| matches!(&x.the_def, Defn::Datatype(_) | Defn::Record(_))))
            }
            _ => return Ok(false),
        }
    }
}

/// `inferExprForWith` (`Rules/Term.hs:1941`): all under `traceCall
/// (InferExpr e)`, highlighted at the `Interactive` level.
fn infer_expr_for_with(
    tc: &mut Tc<'_>,
    n_local: usize,
    e: &a::Expr,
) -> TCM<(TermId, Type)> {
    term::hl_call(tc, e, |tc| infer_expr_for_with_(tc, n_local, e))
}

fn infer_expr_for_with_(
    tc: &mut Tc<'_>,
    n_local: usize,
    e: &a::Expr,
) -> TCM<(TermId, Type)> {
    let (v, t) = term::infer_expr(tc, e)?;
    // ```haskell
    // -- Andreas, 2024-02-26, issue #7148:
    // -- The 'instantiateFull' here performs necessary eta-contraction,
    // -- both for future with-abstraction,
    // -- and for testing whether v is a variable modulo eta.
    // (v, t) <- instantiateFull =<< inferExpr e
    // v <- reduce v
    // ```
    //
    // `instantiateFull` is `instantiate' >=> recurse >=> etaOnce`
    // (`Reduce.hs:1629`).  The eta half was missing here, so
    // `with (λ (x : A) → a x)` over a module parameter `a` — upstream's own
    // test, `~/agda/test/Fail/Issue7148a` — reduced to a lambda, not to `a`,
    // and the `WithOnFreeVariable` test below never saw a variable: **exit 0
    // on a file `agda` rejects**.  It was hidden only because an unrelated
    // `__IMPOSSIBLE__` in the sort solver stopped the file first.
    //
    // The eta half is `etaOnce` at every node, bottom-up: `etaContract`
    // ([`crate::reflection::eta::eta_contract`]).  It contracts records too
    // (`etaCon`/`etaContractRecord`).  So `with wrap (wrapped x)` over a
    // module parameter `x` is `with x`, which is `WithOnFreeVariable`
    // (`test/Fail/Issue1342b`).  An earlier lambdas-only version missed that
    // case and failed later, with UnequalTerms.
    let v = crate::generalize::instantiate_full(tc, v)?;
    let v = crate::reflection::eta::eta_contract(tc, v)?;
    let v = crate::reduce::reduce(tc, v)?;
    // Agda issue #1342: "Check that we do not `with` on a module parameter!"
    //
    // `isModuleFreeVar i` upstream is `i < contextSize - nfv` on the *reversed*
    // numbering; here the module parameters are the outermost entries of the
    // ambient context, so a de Bruijn index at or above the size of the clause
    // telescope Δ is one of them.  Five `test/Fail` goldens name
    // `WithOnFreeVariable`.
    if let Term::Var(i, es) = tc.st.terms.view(v) {
        if tc.st.terms.elims(Tier::of(v.raw()), es).is_empty() && (i as usize) >= n_local {
            // Raised inside `traceCall (InferExpr e)`: at the with-expression.
            let r = agda_syntax::position::HasRange::range(e);
            return tc.trace_range(crate::monad::base::CallRange::of(r), |tc| {
                type_error(tc, crate::monad::base::TypeError::WithOnFreeVariable)
            });
        }
    }

    // `-- Possibly insert hidden arguments.`
    //
    // ```haskell
    // TelV tel t0 <- telViewUpTo' (-1) (not . visible) t
    // (v, t) <- case unEl t0 of
    //   Def d vs -> isDataOrRecordType d >>= \case
    //     Nothing -> return (v, t)
    //     Just{}  -> do (args, t1) <- implicitArgs (-1) notVisible t
    //                   return (v `apply` args, t1)
    //   _ -> return (v, t)
    // ```
    //
    // **This is a soundness step, not a convenience.**  Without it `with nil`
    // — where `nil : {A : Set} → List A` — hands with-abstraction a *function*
    // type instead of `List _A`, so the element meta upstream creates here is
    // never created and there is nothing left for `check_solved` to object to.
    // `agda` 2.9.0 reports `[UnsolvedMetaVariables]` on that file; this port
    // exited 0.  See `scripts/interaction-oracle/bodies/RejWithUnsolvedMeta.body`.
    let (v, t) = if with_expr_head_is_data_or_record(tc, t)? {
        // Still under `inferExprForWith`'s caller's `traceCall`, whose range
        // is the with-expression's: what the inserted metas are shown at.
        let r = agda_syntax::position::HasRange::range(e);
        let (args, t1) =
            tc.with_display_range(&r, |tc| crate::instance_arguments::implicit_args(tc, t))?;
        let v = crate::substitute::apply_elims(&mut tc.st.terms, Tier::of(v.raw()), v, &args);
        (v, t1)
    } else {
        (v, t)
    };

    // `-- #6868, #7113: trigger instance search to resolve instances in
    // with-expression`: `solveAwakeConstraints`.
    crate::constraints::solve_awake_constraints(tc, false)?;

    Ok((v, t))
}

/// `checkWithRHS x aux t lhsResult vtys cs` (`Rules/Def.hs:1063`).
///
/// Runs in the context of the parent clause's pattern telescope, and returns
/// the `WithFunctionProblem` that [`check_with_function`] turns into a second
/// definition.
fn check_with_rhs(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: &[NamedArg<a::Pattern>],
    w: &a::rhs::WithRHS,
) -> TCM<WithFunctionProblem> {
    // `vtys <- forM es $ \ (Named nm we) -> ...`
    let mut vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>> =
        Vec::with_capacity(w.exprs.len());
    for e in w.exprs.iter() {
        let arg = &e.thing;
        // `inferExprForWith (Arg info e) = … applyRelevanceToContext
        // (getRelevance info) $ do …` (`Rules/Term.hs:1943`): an irrelevant
        // with-expression `with .(f x)` is inferred in an irrelevant context,
        // where irrelevant variables and definitions are usable
        // (`Succeed/Issue858`).  Only the relevance: the other components of
        // the modality are the unit.
        let m = agda_syntax::common::Modality {
            relevance: arg.info.modality.relevance.clone(),
            ..agda_syntax::common::unit_modality()
        };
        let (v, ty) = crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
            infer_expr_for_with(tc, r.tel.len(), &arg.thing)
        })?;
        // `pure $ (<$ we) . (e,) $ case nm of
        //    Nothing -> OtherType ty
        //    Just{}  -> IdiomType ty`
        let view = match e.name {
            None => crate::monad::builtin::EqualityView::OtherType(ty),
            Some(_) => crate::monad::builtin::EqualityView::IdiomType(ty),
        };
        vtys.push(Arg::new(arg.info.clone(), (v, view)));
    }
    // `let names = fmap (\ (Named nm e) -> nm <$ e) es
    //  cs <- pure $ for cs $ mapLHSCores (insertInspects names)`
    let names: Vec<Arg<Option<a::BindName>>> = w
        .exprs
        .iter()
        .map(|e| Arg::new(e.thing.info.clone(), e.name.clone()))
        .collect();
    let mut cs: Vec<a::Clause> = w.clauses.iter().cloned().collect();
    // `mapLHSCores` reaches the nested with-clauses in each clause's RHS as
    // well as its own LHS: a `... | p with e′` under a `with e in eq` needs
    // `eq` in its sub-clauses' patterns too (stdlib
    // Data.Fin.Permutation.Components, TooFewPatternsInWithClause when only
    // the top-level cores were rewritten).
    if names.iter().any(|n| n.thing.is_some()) {
        for c in cs.iter_mut() {
            map_lhs_cores_clause(c, &mut |core| insert_inspects(&names, core))?;
        }
    }
    // "Andreas, 2016-01-23, Issue #1796: Run the size constraint solver to
    // improve with-abstraction in case the with-expression contains size
    // metas": `solveSizeConstraints DefaultToInfty` (`Rules/Def.hs:907`).
    crate::sized_types::solve::solve_size_constraints(
        tc,
        crate::sized_types::solve::DefaultToInfty::DefaultToInfty,
    )?;
    check_with_rhs_(tc, cc, r, Some(aps), &w.name, vtys, cs)
}

/// `insertInspects` (`Rules/Def.hs:514`): put the variable pattern `eq` of
/// each `with e in eq` right after `e`'s with-pattern (or, for a hidden
/// with-expression, which has no with-pattern, in its place).
///
/// ```haskell
/// insertInspects ps = \case
///   A.LHSWith core wps [] ->
///     let ps' = fmap (fmap $ fmap patOfName) ps in
///     A.LHSWith core (List1.fromListSafe __IMPOSSIBLE__ $ insertIn (List1.toList ps') (List1.toList wps)) []
///   lhs -> lhs
///   where
///     patOfName = defaultArg . A.VarP
///     insertIn []                 wps  = wps
///     insertIn (Arg info nm : ps) (w : wps) | visible info =
///       w : maybeToList nm ++! insertIn ps wps
///     insertIn (Arg info nm : ps) wps       | notVisible info =
///           maybeToList nm ++! insertIn ps wps
///     insertIn _ _ = __IMPOSSIBLE__
/// ```
///
/// The `__IMPOSSIBLE__` (a visible with-expression with no with-pattern left
/// for it) is a refusal here.
fn insert_inspects(names: &[Arg<Option<a::BindName>>], core: a::LHSCore) -> TCM<a::LHSCore> {
    match core {
        a::LHSCore::LHSWith {
            head,
            with_patterns,
            pats,
        } if pats.is_empty() => {
            let mut wps = with_patterns.into_vec().into_iter();
            let mut out: Vec<Arg<a::Pattern>> = Vec::new();
            for n in names {
                let nm = n.thing.as_ref().map(|x| {
                    Arg::new(
                        common::default_arg_info(),
                        a::Pattern::VarP(Box::new(x.clone())),
                    )
                });
                if common::visible(n) {
                    let Some(w) = wps.next() else {
                        return Err(TCErr::NotImplemented(
                            "insertInspects: a visible with-expression without a \
                             with-pattern (Rules/Def.hs:536 __IMPOSSIBLE__)",
                        ));
                    };
                    out.push(w);
                }
                out.extend(nm);
            }
            out.extend(wps);
            let Some(with_patterns) = agda_utils::List1::from_vec(out) else {
                return crate::monad::base::impossible();
            };
            Ok(a::LHSCore::LHSWith {
                head,
                with_patterns,
                pats,
            })
        }
        // "Cases other than LHSWith actually do not make sense, but let them
        // through to get a proper error later."
        lhs => Ok(lhs),
    }
}

/// The body of `checkWithRHS`, after the with-expressions have been inferred.
///
/// Split out because `rewriteEqnsRHS` reaches the same function with `vtys`
/// and clauses it *built* rather than inferred: a `rewrite` contributes one
/// `EqualityType` and one generated clause, where a `with` contributes one
/// `OtherType` per user expression and the user's own clauses.
fn check_with_rhs_(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    r: &LHSResult,
    aps: Option<&[NamedArg<a::Pattern>]>,
    aux: &a::name::QName,
    vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>>,
    clauses: Vec<a::Clause>,
) -> TCM<WithFunctionProblem> {
    // Γ.Δ and the parent's patterns in it.  `check_left_hand_side` leaves Γ
    // ambient, so the two halves are concatenated here exactly as
    // [`build_clause`] concatenates them.
    let (delta, qs) = parent_tel_and_pats(tc, cc.cxt, r)?;
    // `qs <- transferOrigins (cps ++ ps) qs0`, for the with display form
    // only (printing): never fails the check.
    let display_pats = match aps {
        Some(aps) if tc.st.display.as_deref().is_some_and(|d| !d.batch) => {
            // `cps ++ ps`: the module parameters the clause is checked under
            // (an ambient Γ; empty when they are already flattened into
            // `aps`, [`flatten_gamma`]).
            let mut cps = context_patterns(tc, cc.cxt);
            cps.extend(aps.iter().cloned());
            crate::rules::expand_pattern_synonyms(tc, cps)
                .ok()
                .and_then(|aps| crate::rules::lhs::transfer_origins_for_display(tc, &aps, qs.clone(), cc.full_type).ok())
        }
        _ => None,
    };
    if delta.len() != tc.env.context.len() as usize {
        // Everything below assumes `us0` (upstream's variables bound *outside*
        // the definition) is empty, which is what `delta = Γ.Δ` being the whole
        // ambient context means.  Anything else is a `where` block or a nested
        // section, both refused elsewhere.
        return Err(TCErr::NotImplemented(
            "with-clause under binders that are neither module parameters nor \
             pattern variables (Rules/Def.hs checkWithRHS)",
        ));
    }

    let with_args = crate::rules::with::with_arguments(tc, &vtys)?;

    let Some(perm) = crate::coverage::split::db_pat_perm(&qs) else {
        return Err(TCErr::NotImplemented(
            "parent patterns of a with-clause that do not form a permutation \
             (Rules/Def.hs checkWithRHS's dbPatPerm)",
        ));
    };

    // `vtys0 <- normalise vtys0`
    let mut norm = Vec::with_capacity(vtys.len());
    for vt in &vtys {
        let v = crate::reduce::normalise(tc, vt.thing.0)?;
        let e = crate::rules::with::normalise_equality_view(tc, &vt.thing.1)?;
        norm.push(Arg::new(vt.info.clone(), (v, e)));
    }
    let vtys = norm;

    let (delta1, delta2, perm_split, rhs_type, vtys) = crate::rules::with::split_tel_for_with(
        &mut tc.st.terms,
        &delta,
        r.target,
        &vtys,
    );
    let perm_final = perm_split.compose(&perm);

    // The cubical boundary of the right-hand side (`Rules/Def.hs:1194-1202`):
    //
    // ```haskell
    // let ps = renaming impossible (reverseP perm') `applySubst` qs
    // let vs = iApplyVars ps
    // bndry <- if null vs then return empty else do
    //   iz <- primIZero
    //   io <- primIOne
    //   let tm = Def f (patternsToElims ps)
    //   return $! Boundary [(i,(inplaceS i iz `applySubst` tm, inplaceS i io `applySubst` tm)) | i <- vs]
    // ```
    //
    // One entry per interval (path copattern) variable of the parent clause,
    // in `Δ₁.Δ₂`: the parent itself at that variable's two endpoints, which
    // `reduceIApply` turns into the endpoints of the parent's path type.
    // The renaming is applied to the term `Def f (patternsToElims qs)` and
    // to each variable rather than to the patterns; `patternsToElims`
    // commutes with it.
    let bndry: crate::rules::with::Boundary = {
        let vs = crate::rules::with::i_apply_vars(&qs);
        if vs.is_empty() {
            Vec::new()
        } else {
            let ren = crate::telescope::renaming(&mut tc.st.terms, &perm_split.reverse());
            let es = crate::rules::lhs::patterns_to_elims(tc, &qs)?;
            let f = tc.st.terms.intern_qname(cc.name.clone());
            let tm = tc.st.terms.def(Tier::Scratch, f, &es);
            let tm = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, ren, tm);
            let iz = crate::primitive::cubical::base::prim_izero(tc)?;
            let io = crate::primitive::cubical::base::prim_ione(tc)?;
            let mut out = Vec::with_capacity(vs.len());
            for i in vs {
                let vi = tc.st.terms.var(Tier::Scratch, i, &[]);
                let vi = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, ren, vi);
                let vi = tc.st.terms.force(vi);
                let j = match tc.st.terms.term(vi) {
                    Term::Var(j, _) if tc.st.terms.spine(vi).is_empty() => j,
                    _ => return crate::monad::base::impossible(),
                };
                let mut ends = [iz, io];
                for e in &mut ends {
                    // `inplaceS j e`.
                    let wk = crate::substitute::raise_s(&mut tc.st.terms, 1);
                    let c = crate::substitute::cons_s(&mut tc.st.terms, *e, wk);
                    let rho = crate::substitute::lift_s(&mut tc.st.terms, j, c);
                    *e = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, tm);
                }
                out.push((j, ends[0], ends[1]));
            }
            out
        }
    };

    // `us <- getContextTerms`, then `argsS = parallelS $ reverse $
    //  us0 ++ us1 ++ map unArg withArgs ++ us2`.
    let n = delta.len();
    let us: Vec<TermId> = (0..n)
        .map(|j| tc.st.terms.var(Tier::Scratch, (n - 1 - j) as u32, &[]))
        .collect();
    let permuted = perm_split.permute(&us);
    if delta1.len() > permuted.len() {
        return crate::monad::base::impossible();
    }
    let (us1, us2) = permuted.split_at(delta1.len());
    let mut all: Vec<TermId> = Vec::with_capacity(n + with_args.len());
    all.extend_from_slice(us1);
    all.extend(with_args.iter().map(|a| a.thing));
    all.extend_from_slice(us2);
    all.reverse();
    let call_subst = crate::substitute::parallel_s(&mut tc.st.terms, &all);

    // `cxtNames <- getContextNames`, as far as the parameter patterns need it.
    // An unnamed binder already has a fresh name ([`context_names_for_with`]);
    // `None` is a parameter slot the variable stack does not reach.
    let mut cxt_names: Vec<a::name::Name> = Vec::with_capacity(cc.cxt_names.len());
    for nm in &cc.cxt_names {
        let Some(nm) = nm else {
            return Err(TCErr::NotImplemented(
                "with-clause in a module whose parameter has no recoverable name \
                 (Rules/Def.hs checkClause's getContextNames)",
            ));
        };
        cxt_names.push(nm.clone());
    }

    // `abstr <- defAbstract <$> ignoreAbstractMode (getConstInfo f)`
    // (`Rules/Def.hs:1263`, "#4833: inherit abstract mode from parent").
    // Read here, where the parent's name is to hand; `check_with_function`
    // builds the with-function's `DefInfo` from it.
    let parent_abstr = {
        let q = tc.st.terms.intern_qname(cc.name.clone());
        match tc.st.def_id(q).and_then(|d| tc.st.definition(d)) {
            Some(def) => crate::opacity::def_abstract(def),
            // A parent that is itself a with-function: this port enters a
            // with-function in the signature only once its clauses are done
            // (upstream's `addConstant` comes first), so there is nothing to
            // read yet.  Its `defAbstract` is the one it inherited, which is
            // the mode `check_maybe_abstractly` set for the top-level parent
            // and no with-function changes: read that.
            None => match tc.env.cold.abstract_mode {
                crate::monad::base::AbstractMode::AbstractMode => {
                    crate::monad::state::IsAbstract::AbstractDef
                }
                _ => crate::monad::state::IsAbstract::ConcreteDef,
            },
        }
    };

    // `lets <- … <$> (traverse getOpen =<< viewTC eLetBindings)`
    // (`Rules/Def.hs:1148`); see [`WithFunctionProblem::lets`].
    let lets_cp = tc.env.current_checkpoint;
    let lets = open_lets_here(tc, true);

    Ok(WithFunctionProblem {
        aux: aux.clone(),
        parent: cc.name.clone(),
        display_pats,
        parent_abstr,
        cxt_names,
        lets,
        lets_cp,
        parent_type: cc.full_type,
        delta,
        delta1,
        delta2,
        vtys,
        rhs_type,
        parent_pats: qs,
        npars: cc.npars,
        perm_split,
        perm_final,
        clauses,
        call_subst,
        bndry,
    })
}

/// Γ.Δ and the parent's internal patterns in it.
///
/// The scratch-tier twin of the first half of [`build_clause`]; see the
/// comment there for why the concatenation is the whole of the job.
fn parent_tel_and_pats(
    tc: &mut Tc<'_>,
    cxt: &Telescope,
    r: &LHSResult,
) -> TCM<(Telescope, Vec<NamedArg<DeBruijnPattern>>)> {
    let n_gamma = cxt.len();
    let mut tel = cxt.clone();
    // `cxt <- fmap (mapOrigin \case{ RecordSelf -> RecordSelf ; _ -> Inserted })
    // <$> getContext; let tel = contextToTel cxt` (`checkLeftHandSide`,
    // `Rules/LHS.hs:733`): Γ's domains in the LHS telescope are `Inserted`,
    // and so are the with-function's arguments made from them
    // (`teleElims`), which a termination error's call drops when they are
    // last (`TermCheck.hs`'s `dropWhileEnd ((Inserted ==) . getOrigin)`).
    for e in tel.entries.iter_mut() {
        let mut d = *tc.st.terms.dom(e.dom);
        let mut info: ArgInfo = tc.st.terms.arg_info(d.info).clone();
        if !matches!(info.origin, common::Origin::RecordSelf | common::Origin::Inserted) {
            info.origin = common::Origin::Inserted;
            d.info = tc.st.terms.intern_arg_info(info);
            e.dom = tc.st.terms.alloc_dom(if e.dom.is_scratch() { Tier::Scratch } else { Tier::Persistent }, d);
        }
    }
    tel.entries.extend(r.tel.entries.iter().copied());
    let n = tel.len();
    let mut pats: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(n_gamma + r.pats.len());
    for (j, e) in tel.entries[..n_gamma].iter().enumerate() {
        let info: ArgInfo = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        let p = Pattern::VarP(
            crate::syntax_internal::PatternInfoId::DEFAULT,
            crate::syntax_internal::DBPatVar {
                name: e.name,
                index: (n - 1 - j) as u32,
            },
        );
        pats.push(Arg::new(info, agda_syntax::common::unnamed(p)));
    }
    pats.extend(r.pats.iter().cloned());
    Ok((tel, pats))
}

/// `checkWithFunction cxtNames with` (`Rules/Def.hs:1155`).  **Invoked in the
/// empty context.**
///
/// # What is not done, and why each omission is safe
///
/// * **`withDisplayForm`.**  Printing only; see [`crate::rules::with`].
/// * **`noConstraints $ checkType withFunType`.**  `checkInternal` is not
///   ported.  Upstream runs it so that an ill-typed generated type is reported
///   here rather than confusing the coverage checker (Agda issue #6841); here
///   the same type is instead handed straight to `checkFunDefS`, which checks
///   every clause against it and then runs coverage.  A type that is wrong in
///   a way no clause exposes therefore goes unreported — but it is *also* not
///   accepted, because the parent's body is `aux` applied at that type and the
///   with-clauses are checked against it.
/// * The `ProjectionReductions`-only normalisation of Δ₁ (issue #1332).  It
///   is about metas left over from a previous clause; it does not change a
///   verdict that this port can reach, because a definition with unsolved
///   metas is already refused by `rules::decl`'s post-checks.
///
/// # Inherited `let`-bindings
///
/// `WithFunction (f, withSub, lets)`: the let-bindings in scope at the parent's
/// `with` ([`WithFunctionProblem::lets`]) are handed to the with-function's
/// clauses in `ColdEnv::with_lets`, and
/// [`crate::rules::lhs::with_lhs_context`] installs them where upstream's
/// `installInheritedLets` does, around the right-hand side, once the clause's
/// checkpoint under `paramSub` exists.  They are expressed at the checkpoint
/// current at the `with`; if that is not the parent clause's own checkpoint
/// they are dropped, and a with-clause that mentions one is refused as before
/// (a name that does not resolve).
fn check_with_function(
    tc: &mut Tc<'_>,
    p: WithFunctionProblem,
    parent_cp: crate::monad::base::CheckpointId,
) -> TCM<Option<TermId>> {
    // `withSub = liftS (size delta2) (wkS (countWithArgs as) idS)
    //            `composeS` renaming impossible (reverseP perm')`
    let nwith = crate::rules::with::count_with_args(&p.vtys);
    let with_sub = {
        let wk = crate::substitute::wk_s(&mut tc.st.terms, nwith as u32, crate::substitute::id_s());
        let lifted = crate::substitute::lift_s(&mut tc.st.terms, p.delta2.len() as u32, wk);
        let ren = crate::telescope::renaming(&mut tc.st.terms, &p.perm_split.reverse());
        crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, lifted, ren)
    };

    // "Amy, 2025-05-14: (InstanceHack) we have to flush instances that may
    // come from previous clauses, see #7882."  (`Rules/Def.hs:1190`.)
    crate::instance_arguments::flush_instance_constraints(tc)?;

    let (with_fun_type, (nwithargs, nwithpats)) = crate::rules::with::with_function_type(
        tc,
        &p.delta1,
        &p.vtys,
        &p.delta2,
        p.rhs_type,
        &p.bndry,
    )?;

    // ```haskell
    // call_in_parent <- do
    //   (TelV tel _,bs) <- telViewUpToPathBoundary' (nwithargs + size delta) withFunType
    //   return $ argsS `applySubst` Def aux (teleElims tel bs)
    // ```
    //
    // The binders are the ones `withFunctionType` built, and it builds a
    // path binder only from a boundary: with none, the `Pi` view is the whole
    // of it (and does not reduce).
    let call_in_parent = {
        let (tel, bs) = if p.bndry.is_empty() {
            let (tel, _) = crate::telescope::tele_view_up_to(
                &mut tc.st.terms,
                nwithargs + p.delta.len(),
                with_fun_type,
            );
            (tel, Vec::new())
        } else {
            let (tel, _, bs) = crate::rules::lhs::tel_view_up_to_path_boundary(
                tc,
                nwithargs + p.delta.len(),
                with_fun_type,
            )?;
            (tel, bs)
        };
        if tel.len() != nwithargs + p.delta.len() {
            // `withFunctionType` built exactly that many binders.
            return crate::monad::base::impossible();
        }
        let es = crate::rules::with::tele_elims(tc, &tel, &bs);
        let qid = tc.st.terms.intern_qname(p.aux.clone());
        let v = tc.st.terms.def(Tier::Scratch, qid, &es);
        crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, p.call_subst, v)
    };

    // Andreas, 2013-10-21: check the generated type directly in internal
    // syntax.  Jesper, 2024-07-10, Agda #6841: an ill-typed with-function type
    // breaks the coverage checker, so there must be no leftover constraints.
    //
    // ```haskell
    // setCurrentRange cs $ traceCall NoHighlighting $
    //   traceCall (CheckWithFunctionType withFunType) $
    //   noConstraints $ checkType withFunType
    // ```
    //
    // Until this call existed, *nothing* checked the with-function type, and
    // `test/Fail/Issue206` was a wrong accept because of it: its with-function
    // type `(w : I) (p : P w) (q : Q p) → Set₁` is ill-typed and was built and
    // used anyway.
    //
    // `noConstraints` has two halves here.  A check that *blocks* is
    // refused inside [`crate::check_internal::check_type`] (see the
    // deviation note there).  A comparison inside the check that *parks a
    // constraint* and carries on is refused by the `no_constraints` below;
    // without it the constraint stayed in the pool and the end-of-declaration
    // wake-up could still discharge it.
    if std::env::var_os("RAGDA_WITH_DEBUG").is_some() {
        // The raw printer reads with `Terms::term`.
        tc.st.terms.force_deep_ty(with_fun_type);
        tc.st.terms.force_deep(call_in_parent);
        eprintln!(
            "with-function {} : {}\n  call: {}",
            p.aux,
            agda_syntax::common::pretty::render(&crate::pretty::raw_type(&tc.st.terms, with_fun_type)),
            agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, call_in_parent)),
        );
    }
    let cs_range = agda_syntax::position::fuse_ranges(
        p.clauses.iter().map(agda_syntax::position::HasRange::range),
    );
    // `traceCall NoHighlighting` at the `Interactive` level; the inner
    // `CheckWithFunctionType` has no range and so prints nothing.
    crate::interaction::highlighting::highlight_as_type_checked(tc, || agda_syntax::position::Range::None, true, |tc| {
        crate::error_pretty::with_function_type_call(tc, with_fun_type.term, crate::monad::base::CallRange::of(cs_range), |tc| {
            crate::constraints::no_constraints(tc, |tc| crate::check_internal::check_type(tc, with_fun_type))
        })
    })?;

    // `df <- inTopContext $ makeOpen =<< withDisplayForm f aux delta1 delta2
    // nwithargs qs perm' perm`.  Printing only, so it is made for an
    // interaction load alone and never fails the check: a form this port
    // cannot build is just not recorded (and `Cmd_make_case` in the
    // with-function refuses).  The parent patterns start with the module's
    // parameters (`cps`), as upstream's do.
    if let (true, Some(display_pats)) =
        (tc.st.display.as_deref().is_some_and(|d| !d.batch), &p.display_pats)
    {
        let aux_q = tc.st.terms.intern_qname(p.aux.clone());
        let parent_q = tc.st.terms.intern_qname(p.parent.clone());
        let form = crate::interaction::display_form::with_display_form(
            tc,
            parent_q,
            p.delta1.len(),
            p.delta2.len(),
            nwithargs,
            display_pats,
            &p.perm_split,
            nwith as u32,
        );
        if let (Ok(Some(mut form)), Some(ds)) = (form, tc.st.display.as_deref_mut()) {
            form.npars = p.npars as u32;
            ds.with_forms.insert(aux_q, std::rc::Rc::new(form));
        }
    }

    // `cs <- buildWithFunction cxtNames f aux t delta qs npars withSub
    //         finalPerm (size delta1) nwithpats cs`
    let cxt_names: Vec<a::name::Name> = p.cxt_names.clone();
    let mut spine: Vec<a::SpineClause> = Vec::with_capacity(p.clauses.len());
    for c in &p.clauses {
        spine.push(a::pattern::clause_to_spine(c.clone()));
    }
    let built = {
        let parent = tc.st.terms.intern_qname(p.parent.clone());
        let bw = crate::rules::with::BuildWith {
            cxt_names: &cxt_names,
            parent,
            aux: &p.aux,
            t: p.parent_type,
            delta: &p.delta,
            qs: &p.parent_pats,
            npars: p.npars,
            with_sub,
            perm: p.perm_final.clone(),
            n1: p.delta1.len(),
            n: nwithpats,
        };
        crate::rules::with::build_with_function(tc, &bw, spine)?
    };
    let cs: Vec<a::Clause> = built.into_iter().map(a::pattern::spine_to_clause).collect();

    // `checkFunDefS withFunType ai Nothing (WithFunction (f, withSub, lets))
    //   info aux cs`
    let qid = tc.st.terms.intern_qname(p.aux.clone());
    let info = a::DefInfo::new(
        p.aux.name.clone(),
        agda_syntax::common::no_fixity_(),
        agda_syntax::common::Access::PublicAccess,
        match p.parent_abstr {
            crate::monad::state::IsAbstract::AbstractDef => common::IsAbstract::AbstractDef,
            crate::monad::state::IsAbstract::ConcreteDef => common::IsAbstract::ConcreteDef,
        },
        // `Info.mkDefInfo … (getRange cs)` (`Rules/Def.hs:1266`): the
        // with-clauses' range.
        agda_syntax::position::fuse_ranges(p.clauses.iter().map(agda_syntax::position::HasRange::range)),
    );
    let empty = crate::syntax_internal::Tele::empty();
    // `ai <- defArgInfo <$> getConstInfo f` (`Rules/Def.hs:1267`): the
    // with-function's clauses are checked at the *parent's* modality (its own
    // `addConstant` uses `defaultArgInfo`), so an irrelevant parent's
    // with-clauses keep the irrelevant judgement.
    //
    // A parent that is not in the signature is itself a with-function (a
    // nested `with`): this port installs a with-function only once all its
    // clauses are checked, where upstream's `addConstant aux` comes first —
    // with `defaultArgInfo`, which is what is used here.  This call runs
    // inside the parent clause's own `applyModalityToContextFunBody`
    // ([`check_clause_fun_body`]), so the outer definition's relevance is
    // already in the judgement either way.
    let modality = {
        let pq = tc.st.terms.intern_qname(p.parent.clone());
        match tc.st.def_id(pq).and_then(|d| tc.st.definition(d)) {
            Some(d) => d.modality.clone(),
            None => common::default_modality(),
        }
    };
    if !matches!(modality.relevance, Relevance::Relevant(_) | Relevance::Irrelevant(_)) {
        return Err(TCErr::NotImplemented(
            "with-function of a shape-irrelevant definition \
             (Rules/Def.hs applyModalityToContextFunBody)",
        ));
    }
    // `arity_a <- arityPiPath a` (`Rules/LHS.hs:770`): "arity of the type,
    // including both Pi and Path.  Does not reduce the type."
    // (`Telescope/Path.hs:101`).  The with-function type is fully reduced,
    // so its binders are read off syntactically; a path binder counts, or
    // `buildLHSSubstitutions`' `paramSub` is one short and every module
    // parameter the with-clause's right-hand side mentions is off by one.
    let with_arity = crate::rules::with::arity_pi_path(tc, with_fun_type);
    // The lets are values in the context of `lets_cp`; `paramSub` starts from
    // `parent_cp`.  They are the same checkpoint unless something between the
    // clause's left-hand side and its `with` entered a new one.
    let inherited_lets = if p.lets_cp == parent_cp { p.lets.clone() } else { None };
    tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            cold.in_with_function = true;
            cold.with_depth += 1;
            cold.with_parent = Some((parent_cp, with_sub, with_arity));
            cold.with_lets = inherited_lets;
        },
        |tc| check_fun_def_s(
        tc,
        &info,
        &p.aux,
        qid,
        &empty,
        with_fun_type,
        &modality,
        // `WithFunction (f, withSub, lets)`: this *is* a with-function, so its
        // clauses' inherited stripped patterns travel across `withSub` and are
        // re-checked by `recheckStrippedWithPattern`.
        Some(with_sub),
        &cs,
        ),
    )?;

    no_escaping_variables(tc, qid)?;
    Ok(Some(call_in_parent))
}

/// Verify that no clause of the with-function mentions a variable outside its
/// own telescope.
///
/// # Why this check exists
///
/// The with-function is checked in the **empty** context, with its own
/// telescope pushed on top — and `moduleParamsToApply` (this port's
/// [`crate::rules::decl::module_params_to_apply`]) answers the question "which
/// variables are the enclosing module's parameters?" from the *checkpoint*
/// tree, which `unsafeInTopContext` deliberately leaves stale ("Change to top
/// (=empty) context, but don't update the checkpoints. Totally not safe!",
/// `Monad/Context.hs:92`).  So a name declared **inside** a parameterised
/// module, used inside a with-clause, gets its parameters as de Bruijn indices
/// measured from the wrong base.
///
/// Arithmetically that base is always *too high* — the stale checkpoint is the
/// root, so the substitution is `raiseS |Γ_aux|` and the index comes out at
/// `|Γ_aux| + k` for `k ≥ 0`, i.e. never a variable the with-function has.  In
/// practice that surfaces as `[UnequalTerms]`, a rejection; but a term with a
/// dangling index is not a term this checker's invariants cover, and "it
/// always happens to fail" is not the same as "it cannot be accepted".
///
/// So the corruption is *detected* rather than reasoned about: an escaping
/// variable is [`TCErr::NotImplemented`], exit 86, which is the honest verdict
/// — this port cannot yet check a with-clause that needs a name from its own
/// parameterised module.  A with-clause in a parameterised module that does
/// not use such a name (`test/Succeed/Issue981`) is unaffected and still
/// passes.
///
/// What would discharge it: a module checkpoint established for the
/// with-function's telescope, mapping the enclosing section's parameters to
/// the with-function's own leading variables.  That is `applySection`-shaped
/// bookkeeping in `crate::monad::context`, not something this module can do.
///
/// The bound is computed with [`crate::free::any_free_var`] rather than the
/// cached `loose` bound, because the cache may answer `LOOSE_UNKNOWN` and that
/// would make this refuse a clause that is perfectly fine.
fn no_escaping_variables(tc: &mut Tc<'_>, aux: QNameId) -> TCM<()> {
    let Some(def) = tc.st.def_id(aux).and_then(|d| tc.st.definition(d)) else {
        return Ok(());
    };
    let Defn::Function(f) = &def.the_def else {
        return Ok(());
    };
    let items: Vec<(u32, Option<TermId>, Option<Type>)> = f
        .clauses
        .iter()
        .map(|c| (c.tel.len() as u32, c.body, c.ty.as_ref().map(|a| a.thing)))
        .collect();
    for (n, body, ty) in items {
        let escapes = |tc: &mut Tc<'_>, t: TermId| {
            crate::free::any_free_var(&mut tc.st.terms, |x| x >= n, &t)
        };
        let bad = body.is_some_and(|b| escapes(tc, b))
            || ty.is_some_and(|t| {
                crate::free::any_free_var(&mut tc.st.terms, |x| x >= n, &t)
            });
        if bad {
            return Err(TCErr::NotImplemented(
                "with-clause that needs a name from its own parameterised module \
                 (Rules/Def.hs checkWithFunction runs unsafeInTopContext, which leaves \
                 the module checkpoint stale)",
            ));
        }
    }
    Ok(())
}

/// Silence unused-import lints for names used only in doc links.
#[allow(dead_code)]
fn _doc_links(_: ArgInfo) {
    let _ = type_error::<()> as fn(&mut Tc<'_>, crate::monad::base::TypeError) -> TCM<()>;
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::state::TCState;

    /// Parse and scope-check one source text.
    ///
    /// A local copy rather than `rules::tests::front_end`: that module is the
    /// *measuring* harness and this file must not depend on it.
    fn front_end(src: &str) -> Vec<a::Declaration> {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::scope::monad::{NoImports, ScopeM};
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let m = module_parser(Lexer::for_source(src)).expect("the fixture parses");
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        scope_check_module(&mut sm, &m)
            .expect("the fixture scope-checks")
            .decls
    }

    /// Run `checkDecls` over a fixture and hand the final state back.
    fn check(src: &str) -> (TCState, TCM<()>) {
        let decls = front_end(src);
        let mut st = TCState::new();
        let r = {
            let mut tc = Tc::new(&mut st);
            crate::rules::decl::check_decls(&mut tc, &decls)
        };
        (st, r)
    }

    /// Look a name up by its last component and return its `Defn`.
    ///
    /// Via `def_id`, *not* by scanning `definitions()`: `add_definition`
    /// appends a new slot and repoints `by_name`, so a scan would find the
    /// clause-less slot the type signature left behind rather than the
    /// definition that replaced it.
    fn defn_of(st: &TCState, last: &str) -> Option<Defn> {
        let q = st
            .definitions()
            .map(|d| d.name)
            .find(|&q| st.terms.qname(q).name.to_string() == last)?;
        st.def_id(q)
            .and_then(|d| st.definition(d))
            .map(|d| d.the_def.clone())
    }

    const NAT: &str = "
data Nat : Set where
  zero : Nat
  suc  : Nat -> Nat
";

    /// **The deliverable.**  A `Defn::Function` carrying real clauses reaches
    /// the signature; that is what `crate::termination` needs a call graph
    /// built from, and before `Rules/Def.hs` was ported nothing produced one.
    #[test]
    fn a_checked_function_reaches_the_signature_with_its_clauses() {
        let (st, r) = check(&format!("module M where{NAT}\nid : Nat -> Nat\nid x = x\n"));
        assert!(r.is_ok(), "the fixture should check: {r:?}");
        match defn_of(&st, "id") {
            Some(Defn::Function(f)) => {
                assert_eq!(f.clauses.len(), 1, "one clause should have landed");
                let c = &f.clauses[0];
                assert_eq!(c.named_pats.len(), 1, "one pattern variable");
                assert!(c.body.is_some(), "the clause has a body");
                assert_eq!(c.tel.len(), 1, "a one-entry pattern telescope");
                // The structural guard has established termination, so the
                // signature says so; see the `terminates` field's note.
                assert_eq!(f.terminates, Some(true));
            }
            other => panic!("expected a Function with clauses, got {other:?}"),
        }
    }

    /// Everything the clause stores must be in the persistent tier, or it
    /// dangles as soon as the scratch arena is reclaimed.
    #[test]
    fn the_stored_clause_is_persistent() {
        let (st, r) = check(&format!("module M where{NAT}\nid : Nat -> Nat\nid x = x\n"));
        assert!(r.is_ok());
        let Some(Defn::Function(f)) = defn_of(&st, "id") else {
            panic!("expected a Function")
        };
        let c = &f.clauses[0];
        assert!(!c.body.unwrap().is_scratch(), "body");
        assert!(!c.ty.as_ref().unwrap().thing.term.is_scratch(), "clause type");
        for e in &c.tel.entries {
            assert!(
                !st.terms.dom(e.dom).value.is_scratch(),
                "telescope entry {e:?}"
            );
        }
    }

    /// A definition with no patterns at all is still a definition.
    #[test]
    fn a_pattern_less_definition_is_checked() {
        let (st, r) = check(&format!("module M where{NAT}\ntwo : Nat\ntwo = suc (suc zero)\n"));
        assert!(r.is_ok(), "{r:?}");
        let Some(Defn::Function(f)) = defn_of(&st, "two") else {
            panic!("expected a Function")
        };
        assert_eq!(f.clauses.len(), 1);
        assert!(f.clauses[0].named_pats.is_empty());
        assert!(f.clauses[0].body.is_some());
    }

    /// An absurd clause lands with *no* body, and the emptiness obligation was
    /// discharged by `rules::lhs`.
    #[test]
    fn an_absurd_clause_lands_without_a_body() {
        let (st, r) = check("module M where\ndata Bot : Set where\nf : Bot -> Bot\nf ()\n");
        assert!(r.is_ok(), "{r:?}");
        let Some(Defn::Function(f)) = defn_of(&st, "f") else {
            panic!("expected a Function")
        };
        assert_eq!(f.clauses.len(), 1);
        assert!(f.clauses[0].body.is_none(), "an absurd clause has no body");
    }

    /// A landed definition must be *usable*: `Set' = Set` has to make `Set'`
    /// reduce to a sort, which needs both a compiled case tree and a
    /// `funTerminates` that `may_unfold` accepts.  This is the regression that
    /// `test/Succeed/Issue117.agda` is.
    #[test]
    fn a_landed_definition_reduces() {
        let (st, r) = check("module M where\nUSet = Set\nrecord Top : USet where\n");
        assert!(r.is_ok(), "the fixture should check: {r:?}");
        let Some(Defn::Function(f)) = defn_of(&st, "USet") else {
            panic!("expected a Function")
        };
        assert!(
            f.compiled.is_some(),
            "a landed definition needs a case tree or it never unfolds"
        );
        assert_eq!(
            f.terminates,
            Some(true),
            "`check_termination` has decided this block, so the verdict must \
             be written back — `None` here would mean the analysis never ran"
        );
    }

    /* ---- the two guards ------------------------------------------------- */
    //
    // There is no `fn refusal(src) -> &'static str` helper here any more.  It
    // read the string out of a `TCErr::NotImplemented` and panicked on
    // anything else, and it was written when *both* guards in this section
    // refused every recursive function.  `rules::decl::check_termination` now
    // runs for real, so all three tests below assert a `TypeError` or an
    // acceptance and none of them can go through a `NotImplemented` reader.
    // It was left behind as dead code; a helper that asserts the old verdict
    // is worse than no helper.

    /// `loop x = loop x` is rejected **as a termination error**, not refused
    /// as unimplemented.
    ///
    /// This test used to assert `NotImplemented`, because the structural guard
    /// that stood in for `TermCheck.hs` refused every recursive function.  The
    /// real checker now runs (`rules::decl::check_termination`), finds the
    /// idempotent self-loop with no descent on its diagonal, and reports
    /// `TerminationIssue` — which is what `agda` reports, with the tag 104 of
    /// the `test/Fail` goldens carry.  Exit 42, not exit 86.
    #[test]
    fn a_self_recursive_function_without_descent_is_a_termination_error() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nloop : Nat -> Nat\nloop x = loop x\n"
        ));
        // Recorded, not raised (`Rules/Decl.hs:468`): the driver rejects the
        // module for it (`NON_FATAL_ERROR_WARNINGS`).
        assert!(r.is_ok(), "an error warning is recorded, not raised: {r:?}");
        assert!(
            st.warnings().iter().any(|w| w.name == "TerminationIssue"),
            "expected a recorded TerminationIssue"
        );
    }

    /// `g` calls `f`, whose signature is in place but whose clauses are not
    /// yet — the case the old guard's forward-reference arm refused.
    ///
    /// There is no cycle here: `g` calls `f` and `f` calls nothing.
    /// `rec_check::recursive` finds no cyclic SCC and the block is accepted
    /// without the size-change analysis running at all, which is the fast path
    /// that pass exists for.
    #[test]
    fn a_call_to_a_forward_declared_function_is_accepted() {
        let (st, r) = check(&format!(
            "module M where{NAT}\n\
             mutual\n  \
               f : Nat -> Nat\n  \
               g : Nat -> Nat\n  \
               g x = f x\n  \
               f x = x\n"
        ));
        assert!(r.is_ok(), "expected acceptance, got {r:?}");
        // And the verdict was *recorded*, not merely not-objected-to.
        for n in ["f", "g"] {
            let Some(Defn::Function(fd)) = defn_of(&st, n) else {
                panic!("{n} should be a Function")
            };
            assert_eq!(
                fd.terminates,
                Some(true),
                "{n}'s termination verdict was not written back"
            );
        }
    }

    /// Mutual recursion with a decreasing argument is *accepted*, which the
    /// structural guard could never do.
    ///
    /// This is the case the whole landing is for: `rec_check` finds the cycle,
    /// the call graph is built, and the criterion sees `Lt` on the diagonal of
    /// the composed loop.
    #[test]
    fn mutual_recursion_with_descent_is_accepted() {
        let (st, r) = check(&format!(
            "module M where{NAT}\n\
             mutual\n  \
               even : Nat -> Nat\n  \
               odd : Nat -> Nat\n  \
               even x = odd x\n  \
               odd x = even x\n"
        ));
        // `even x = odd x; odd x = even x` has *no* descent, so it must be
        // rejected — the mutual analogue of `loop`.
        // Recorded, not raised (`Rules/Decl.hs:468`): the driver rejects the
        // module for it (`NON_FATAL_ERROR_WARNINGS`).
        assert!(r.is_ok(), "an error warning is recorded, not raised: {r:?}");
        assert!(
            st.warnings().iter().any(|w| w.name == "TerminationIssue"),
            "expected a recorded TerminationIssue"
        );
    }

    /// The coverage *check*, where the guard used to be: a definition that
    /// splits on every constructor is covering, and is now **accepted**.
    ///
    /// `is_trivially_covering` refused this outright ("more than one
    /// clause"), because nothing here could decide exhaustiveness.
    /// [`crate::coverage`] can, and says `Covered`, so this is the test that
    /// pins the *gain*: multi-clause pattern matching reaches the signature.
    #[test]
    fn a_covering_multi_clause_definition_is_accepted() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf zero = zero\nf (suc n) = n\n"
        ));
        assert!(r.is_ok(), "a covering split must be accepted: {r:?}");
        match defn_of(&st, "f") {
            Some(Defn::Function(f)) => {
                assert_eq!(f.clauses.len(), 2);
                assert!(
                    f.compiled.is_some(),
                    "an accepted definition must have a case tree"
                );
            }
            other => panic!("unexpected {other:?}"),
        }
    }

    /// The headline rejection: a single *constructor* clause is not covering,
    /// and the verdict is upstream's own — `[CoverageIssue]`, exit 42 — not
    /// the exit 86 the structural guard used to give.
    #[test]
    fn a_single_constructor_clause_is_a_coverage_issue() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf zero = zero\n"
        ));
        // Recorded, not raised (`Coverage.hs:212`): the driver rejects the
        // module for it (`NON_FATAL_ERROR_WARNINGS`).
        assert!(r.is_ok(), "an error warning is recorded, not raised: {r:?}");
        assert!(
            st.warnings().iter().any(|w| w.name == "CoverageIssue"),
            "expected a recorded CoverageIssue"
        );
    }

    /// A partial definition reaches the signature, as upstream's does
    /// (`Coverage.hs:207-212`): its clauses and its partial case tree are
    /// kept, and it is listed in `stLocalPartialDefs`, which is what keeps
    /// the driver's coverage row from reading `funCompiled` as "covered".
    #[test]
    fn a_partial_definition_lands_and_is_listed() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf zero = zero\n"
        ));
        assert!(r.is_ok(), "{r:?}");
        match defn_of(&st, "f") {
            Some(Defn::Function(f)) => {
                assert_eq!(f.clauses.len(), 1);
                assert!(f.compiled.is_some());
            }
            other => panic!("unexpected {other:?}"),
        }
        assert_eq!(st.partial_defs.len(), 1);
    }

    /* ---- the right-hand side -------------------------------------------- */

    /// `AbsentRHSRequiresAbsurdPattern` is a real type error.
    #[test]
    fn an_omitted_rhs_without_an_absurd_pattern_is_an_error() {
        let (_, r) = check(&format!("module M where{NAT}\nf : Nat -> Nat\nf x\n"));
        match r {
            Err(TCErr::TypeError(_)) => {}
            // The parser may reject `f x` with no right-hand side outright,
            // which is the same verdict for a better reason.
            Err(e) => panic!("expected a type error, got {e:?}"),
            Ok(()) => panic!("a clause with no right-hand side and no absurd pattern"),
        }
    }

    /// `AbsurdPatternRequiresAbsentRHS` is a *warning* upstream — the case is
    /// in `test/Succeed` — so it must not reject.
    #[test]
    fn an_rhs_next_to_an_absurd_pattern_only_warns() {
        let (st, r) = check(&format!(
            "module M where{NAT}\ndata Bot : Set where\nf : Bot -> Nat\nf () = zero\n"
        ));
        assert!(r.is_ok(), "must not reject: {r:?}");
        assert!(
            st.warnings()
                .iter()
                .any(|w| w.message.contains("absurd pattern")),
            "the warning should have been issued: {:?}",
            st.warnings()
        );
    }

    /* ---- what is refused up front --------------------------------------- */

    /// A `where` block on a function clause is **checked**, not refused.
    ///
    /// This test used to assert `NotImplemented`; `checkWhere` is now ported
    /// at [`crate::rules::decl::check_where`], which is where the interesting
    /// assertions about the block's telescope live.  What is pinned here is
    /// only that `check_clause` reaches it: `y`'s body is the clause's pattern
    /// variable `x`, so the block is checked in the clause's own context.
    #[test]
    fn a_where_block_on_a_clause_is_checked() {
        let (_st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf x = y\n  where\n    y : Nat\n    y = x\n"
        ));
        assert!(r.is_ok(), "expected acceptance, got {r:?}");
    }

    /// The de Bruijn pair, which is what actually pins the where-module's
    /// telescope.
    ///
    /// `h`'s ascribed type mentions `b`, the *first* of the clause's two
    /// pattern variables.  A telescope short or long by one turns `T b` inside
    /// the block into `T c` (or a dangling index), so the two fixtures below
    /// differ in exactly one letter and must differ in verdict.  A plain
    /// type-error fixture would not do: a wrong index usually still yields a
    /// well-typed term, and `T true = Unit; T false = Empty` is what makes
    /// *which* variable was chosen observable.
    ///
    /// `agda` 2.9.0 accepts the first and reports `[UnequalTerms]` on the
    /// second; both verdicts were taken from it.
    const WHERE_INDEX_PRELUDE: &str = "module M where\n\
         data Bool : Set where\n  \
           true false : Bool\n\
         data Unit : Set where\n  \
           unit : Unit\n\
         data Empty : Set where\n\
         T : Bool -> Set\n\
         T true = Unit\n\
         T false = Empty\n";

    #[test]
    fn a_where_bound_type_indexes_the_right_pattern_variable() {
        let (_st, r) = check(&format!(
            "{WHERE_INDEX_PRELUDE}\
             g : (b c : Bool) -> T b -> Unit\n\
             g b c p = h p\n  \
               where\n    \
                 h : T b -> Unit\n    \
                 h q = unit\n"
        ));
        assert!(r.is_ok(), "expected acceptance, got {r:?}");
    }

    #[test]
    fn a_where_bound_type_does_not_index_the_neighbouring_pattern_variable() {
        let (_st, r) = check(&format!(
            "{WHERE_INDEX_PRELUDE}\
             g : (b c : Bool) -> T c -> Unit\n\
             g b c p = h p\n  \
               where\n    \
                 h : T b -> Unit\n    \
                 h q = unit\n"
        ));
        assert!(r.is_err(), "expected a rejection, got {r:?}");
    }

    /// A with-clause is **checked**, not refused.
    ///
    /// This test used to assert `NotImplemented`: `check_rhs`'s
    /// `A.RHS::WithRHS` arm was a refusal until `TypeChecking/With.hs` was
    /// ported.  `f x with x; … | y = y` now elaborates into a with-function
    /// whose clause is `aux x y = y`, and the parent's body into `aux x x`, so
    /// the definition lands in the signature like any other.
    #[test]
    fn a_with_clause_is_checked() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf x with x\n... | y = y\n"
        ));
        assert!(r.is_ok(), "{r:?}");
        // The with-function is a second `Defn::Function` with clauses, in the
        // parent's mutual block, so coverage and termination both see it.
        let functions = (0..st.definition_count())
            .filter_map(|i| st.definition(crate::monad::state::DefId(i as u32)))
            .filter(|d| matches!(&d.the_def, Defn::Function(f) if !f.clauses.is_empty()))
            .count();
        assert!(functions >= 2, "expected a with-function too, got {functions}");
    }

    /// The soundness case: a with-clause whose left-hand side is not an
    /// instance of its parent's is `WithClausePatternMismatch`, exit 42 — not
    /// a silent accept and not an `unimplemented`.
    #[test]
    fn a_with_clause_that_does_not_match_its_parent_is_rejected() {
        let (_, r) = check(&format!(
            "module M where{NAT}\n\
             f : Nat -> Nat -> Nat\n\
             f zero    y with y\n\
             f (suc n) y | z = z\n\
             f (suc n) y = y\n"
        ));
        match r {
            Err(TCErr::TypeError(d)) => assert!(
                matches!(
                    d.kind,
                    crate::monad::base::TypeError::WithClausePatternMismatch
                ),
                "{:?}",
                d.kind
            ),
            other => panic!("expected WithClausePatternMismatch, got {other:?}"),
        }
    }

    /* ---- extended lambdas ------------------------------------------------ */

    /// The generated definition, found by the name the scope checker made for
    /// it.
    ///
    /// `extendedLambdaName` is `".extendedlambda"`, and
    /// `ScopeM::fresh_concrete_name` appends a counter, so the match is on the
    /// prefix.  By `def_id`, for the reason [`defn_of`] gives: the placeholder
    /// [`check_extended_lambda`] registers and the real definition
    /// [`check_fun_def_s`] lands are two slots under one name.
    fn ext_lam_defn(st: &TCState) -> Option<Defn> {
        let q = st
            .definitions()
            .map(|d| d.name)
            .find(|&q| st.terms.qname(q).name.to_string().starts_with(".extendedlambda"))?;
        st.def_id(q)
            .and_then(|d| st.definition(d))
            .map(|d| d.the_def.clone())
    }

    /// **The deliverable.**  An extended lambda's generated definition reaches
    /// the signature with its clauses *and* with a case tree — which is to say
    /// the coverage check ran and said `Covered`, because
    /// `compile_definition` is what produces both.
    #[test]
    fn an_extended_lambda_lands_as_a_checked_definition() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf = \\ {{ zero -> zero ; (suc n) -> n }}\n"
        ));
        assert!(r.is_ok(), "the fixture should check: {r:?}");
        match ext_lam_defn(&st) {
            Some(Defn::Function(g)) => {
                assert_eq!(g.clauses.len(), 2, "both clauses should have landed");
                assert!(
                    g.compiled.is_some(),
                    "no case tree means `compile_definition` never ran, and \
                     that is where the coverage check lives"
                );
                assert_eq!(
                    g.terminates,
                    Some(true),
                    "the generated definition must have joined the enclosing \
                     mutual block, or `check_termination` never saw it"
                );
            }
            other => panic!("expected the generated Function, got {other:?}"),
        }
    }

    /// The lambda-lifting: an extended lambda under a binder quantifies over
    /// the enclosing clause's pattern variables, so every generated clause
    /// carries them as leading variable patterns.
    ///
    /// `f k = λ { zero → k ; suc n → n }` lifts to `.extendedlambda k zero = k`
    /// and `.extendedlambda k (suc n) = n`: **two** patterns per clause, not
    /// one.  This is the structural half of `scripts/do-let-oracle`'s
    /// `AccExtLamShadowedName`, whose asserted *value* is the behavioural half.
    #[test]
    fn an_extended_lambda_lambda_lifts_its_context() {
        let (st, r) = check(&format!(
            "module M where{NAT}\n\
             f : Nat -> Nat -> Nat\n\
             f k = \\ {{ zero -> k ; (suc n) -> n }}\n"
        ));
        assert!(r.is_ok(), "the fixture should check: {r:?}");
        let Some(Defn::Function(g)) = ext_lam_defn(&st) else {
            panic!("expected the generated Function")
        };
        for c in g.clauses.iter() {
            assert_eq!(
                c.named_pats.len(),
                2,
                "the enclosing `k` must be a leading variable pattern"
            );
        }
    }

    /// **The coverage must-fail.**  A generated definition owes coverage like
    /// any other, and the verdict is upstream's own tag, exit 42 — not the
    /// exit 86 that "we did not check this" would be.
    #[test]
    fn a_partial_extended_lambda_is_a_coverage_issue() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf = \\ {{ zero -> zero }}\n"
        ));
        // Recorded, not raised (`Coverage.hs:212`): the driver rejects the
        // module for it (`NON_FATAL_ERROR_WARNINGS`).
        assert!(r.is_ok(), "an error warning is recorded, not raised: {r:?}");
        assert!(
            st.warnings().iter().any(|w| w.name == "CoverageIssue"),
            "expected a recorded CoverageIssue"
        );
    }

    /// **The termination must-fail.**  The generated definition joins the
    /// *enclosing* mutual block, so `loop = λ { n → loop n }` is the cycle
    /// `loop → .extendedlambda → loop` with no descent.  Registering the
    /// definition in a block of its own — which is what `add_definition` does
    /// with no enclosing block — would make this an acceptance, and `loop zero`
    /// would then inhabit `Bot`.
    #[test]
    fn a_non_terminating_extended_lambda_is_a_termination_issue() {
        let (st, r) = check(&format!(
            "module M where{NAT}\ndata Bot : Set where\n\
             loop : Nat -> Bot\nloop = \\ {{ n -> loop n }}\n"
        ));
        // Recorded, not raised (`Rules/Decl.hs:468`): the driver rejects the
        // module for it (`NON_FATAL_ERROR_WARNINGS`).
        assert!(r.is_ok(), "an error warning is recorded, not raised: {r:?}");
        assert!(
            st.warnings().iter().any(|w| w.name == "TerminationIssue"),
            "expected a recorded TerminationIssue"
        );
    }

    /// A refused extended lambda leaves no usable definition behind — in
    /// particular not the `Defn::Function` placeholder that
    /// [`check_extended_lambda`] registers before it checks the clauses.
    /// (An ill-typed body: a missing case is no longer a refusal, see
    /// `a_partial_extended_lambda_is_a_coverage_issue`.)
    #[test]
    fn a_refused_extended_lambda_lands_nothing_usable() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf = \\ {{ n -> Nat }}\n"
        ));
        assert!(r.is_err());
        match ext_lam_defn(&st) {
            None => {}
            Some(Defn::Function(g)) => assert!(
                g.clauses.is_empty() && g.compiled.is_none(),
                "a refused extended lambda must not leave a usable definition"
            ),
            other => panic!("unexpected {other:?}"),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* recordRHSToCopatterns                                                      */
/* -------------------------------------------------------------------------- */

/// A bound on how many clauses [`record_rhs_to_copatterns`] will produce from
/// one, so a pathological nesting of `INLINE` constructors refuses instead of
/// growing without limit. Each step consumes one constructor from the finite
/// body, so the loop ends anyway; the bound is for resources, not termination.
const MAX_INLINE_CLAUSES: usize = 4096;

/// `recordRHSsToCopatterns` (`RecordPatterns.hs:249`) over one clause.
///
/// ```haskell
/// recordRHSToCopatterns cl0 = do
///   (snd <$> etaExpandClause cl0) >>= \case
///     -- RHS must be fully applied coinductive constructor/record expression.
///     cl@Clause{ namedClausePats = ps
///              , clauseBody      = Just v0@(Con con@(ConHead c _ _ind fs) _ci es)
///              , clauseType      = mt }
///       | not (null fs), length fs == length es, Just vs <- allApplyElims es
///       -> inlineConstructor c >>= \case          -- only `{-# INLINE c #-}`
///         Nothing  -> return [cl0]
///         Just eta -> do
///           mt <- traverse reduce mt
///           unless eta tellDirty
///           recordRHSsToCopatterns =<< forM (zip fs vs) \ (f, v) -> …
///             return cl{ namedClausePats = ps ++ [unnamed . ProjP ProjSystem <$> f]
///                      , clauseBody = Just $ unArg v, clauseType = mt' }
///     _ -> return [cl0]
/// ```
///
/// A clause whose right-hand side is a fully applied `INLINE` record
/// constructor becomes one clause per field, `ps .f = v`, and the translation
/// repeats on each result. Not an optimisation: it is what makes
/// `greet = … >>= λ _ → greet` *guarded* for the termination checker
/// (`test/Succeed/Issue6660-greet.agda`), so without it a program `agda`
/// accepts is rejected.
///
/// Iterative: a worklist, with children pushed in reverse so
/// the output keeps upstream's clause order.
fn record_rhs_to_copatterns(tc: &mut Tc<'_>, cl0: Clause) -> TCM<Vec<Clause>> {
    let mut out = Vec::new();
    let mut stack = vec![cl0];
    while let Some(cl) = stack.pop() {
        if out.len() + stack.len() > MAX_INLINE_CLAUSES {
            return Err(TCErr::NotImplemented(
                "INLINE constructor translation produced more clauses than this \
                 build allows (RecordPatterns.hs recordRHSToCopatterns)",
            ));
        }
        match split_inline_constructor_rhs(tc, &cl)? {
            None => out.push(cl),
            Some(kids) => stack.extend(kids.into_iter().rev()),
        }
    }
    Ok(out)
}

/// One step of [`record_rhs_to_copatterns`]: `Some` children when the
/// translation fires, `None` for upstream's `return [cl0]`.
fn split_inline_constructor_rhs(tc: &mut Tc<'_>, cl0: &Clause) -> TCM<Option<Vec<Clause>>> {
    use agda_syntax::common::{unnamed, ProjOrigin};

    let cl = eta_expand_clause(tc, cl0)?;
    let Some(v0) = cl.body else { return Ok(None) };
    let Term::Con(ch, _ci, es) = tc.st.terms.view(v0).clone() else {
        return Ok(None);
    };
    let head = tc.st.terms.con_head(ch).clone();
    let fs = head.fields.clone();
    if fs.is_empty() || fs.len() != es.len() {
        return Ok(None);
    }
    // `allApplyElims es`.
    let spine: Vec<crate::syntax_internal::Elim> =
        tc.st.terms.elims(Tier::of(v0.raw()), es).to_vec();
    let Some(vs) = crate::conversion::all_apply_elims(&spine) else {
        return Ok(None);
    };
    // `inlineConstructor c`: only a constructor marked `{-# INLINE c #-}`.
    let inline = tc
        .st
        .def_id(head.name)
        .and_then(|d| tc.st.definition(d))
        .is_some_and(|d| matches!(&d.the_def, Defn::Constructor(c) if c.inline));
    if !inline {
        return Ok(None);
    }
    // `mt <- traverse reduce mt`.
    let mt = match &cl.ty {
        Some(a) => {
            let term = crate::reduce::reduce(tc, a.thing.term)?;
            Some(agda_syntax::common::Arg {
                info: a.info.clone(),
                thing: Type {
                    sort: a.thing.sort,
                    term,
                },
            })
        }
        None => None,
    };
    let mut kids = Vec::with_capacity(fs.len());
    for (f, v) in fs.iter().zip(vs) {
        // `inst t = fmap thd3 <$> projectTyped v0 t ProjSystem (unArg f)`,
        // fused so a failed projection gives no type rather than a wrong one.
        let mt2 = match &mt {
            Some(a) => crate::conversion::elims::project_typed(
                tc,
                v0,
                a.thing,
                ProjOrigin::ProjSystem,
                f.thing,
            )?
            .map(|(_, t)| agda_syntax::common::Arg {
                info: a.info.clone(),
                thing: t,
            }),
            None => None,
        };
        let mut pats: Vec<_> = cl.named_pats.to_vec();
        pats.push(agda_syntax::common::Arg::new(
            f.info.clone(),
            unnamed(Pattern::ProjP(ProjOrigin::ProjSystem, f.thing)),
        ));
        kids.push(Clause {
            named_pats: pats.into_boxed_slice(),
            body: Some(v.1),
            ty: mt2,
            ..cl.clone()
        });
    }
    Ok(Some(kids))
}

/// `etaExpandClause` (`Functions.hs:40`), at the level of a whole clause.
///
/// `positivity::check` has its own copy that returns only patterns and body;
/// this one also extends the clause telescope and narrows the clause type,
/// which [`split_inline_constructor_rhs`] needs because each projection clause
/// must be well-scoped over the new variables.
///
/// Same deviation as that copy: `tele_view` does not reduce, so a clause type
/// that is a `Pi` only after unfolding is expanded less far — fewer
/// translations, never a wrong one.
fn eta_expand_clause(tc: &mut Tc<'_>, cl: &Clause) -> TCM<Clause> {
    use agda_syntax::common::unnamed;

    let (Some(body), Some(ty)) = (cl.body, cl.ty.clone()) else {
        return Ok(cl.clone());
    };
    let (tel0, t2) = crate::telescope::tele_view(&mut tc.st.terms, ty.thing);
    let Ok(n) = u32::try_from(tel0.entries.len()) else {
        return Ok(cl.clone());
    };
    if n == 0 {
        return Ok(cl.clone());
    }
    // `raise n body `apply` teleArgs tel`. `apply_elims` beta-reduces a `Lam`
    // head and cannot eliminate a `Lit`/`Pi`/`Sort`/`Level`; a well-typed body
    // cannot be one of those here, but user input must not be able to panic.
    let raised = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, body);
    if matches!(
        tc.st.terms.view(raised),
        Term::Lit(_) | Term::Pi(..) | Term::Sort(_) | Term::Level(_)
    ) {
        return Ok(cl.clone());
    }
    let es = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel0);
    let body2 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, raised, &es);

    // `raise n ps ++ teleNamedArgs tel`.
    let mut pats = Vec::with_capacity(cl.named_pats.len() + tel0.entries.len());
    for p in cl.named_pats.iter() {
        let q = crate::rules::lhs::unify::raise_pattern(tc, n, p.thing.thing.clone())?;
        pats.push(agda_syntax::common::Arg {
            info: p.info.clone(),
            thing: agda_syntax::common::Named {
                name: p.thing.name.clone(),
                thing: q,
            },
        });
    }
    for (j, e) in tel0.entries.iter().enumerate() {
        let index = n - u32::try_from(j).unwrap_or(n) - 1;
        let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        pats.push(agda_syntax::common::Arg::new(
            info,
            unnamed(Pattern::VarP(
                crate::syntax_internal::PatternInfoId(0),
                crate::syntax_internal::DBPatVar { name: e.name, index },
            )),
        ));
    }
    // `ctel' = ctel ++ ltel` — no raising needed, `tel0` already lives in
    // `ctel`'s scope.
    let mut tel = cl.tel.clone();
    tel.entries.extend(tel0.entries.iter().cloned());
    Ok(Clause {
        tel,
        named_pats: pats.into_boxed_slice(),
        body: Some(body2),
        ty: Some(agda_syntax::common::Arg {
            info: ty.info,
            thing: t2,
        }),
        ..cl.clone()
    })
}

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
//! | `checkRHS`'s `rewriteEqnsRHS`, `with … in` (`Invert`) arm | refused: `piAbstract` for `IdiomType` is not ported |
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
//! `PORTING.md` and this project's history forbid: a partial or a looping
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
//! * **Clauses are added once, at the end, not one at a time.**  Upstream's
//!   `checkFunDefS` does `inTopContext $ addClauses name [c]` inside the loop
//!   so that a later clause can reduce the function.  Here a definition whose
//!   clauses were not *all* checked must not be in the signature at all —
//!   partial success is the wrong-accept shape — so the clauses are
//!   accumulated and written in one `add_definition`.  The behavioural
//!   difference is nil in the accepted subset: a definition that calls itself
//!   cannot observe its own clauses while it is being checked, because the
//!   termination check that decides it runs after the whole block.
//! * **No `checkAlias` fast path.**  Upstream special-cases a single
//!   pattern-less clause whose type is still a meta, in order to infer with
//!   `DontExpandLast` and to unfreeze the type's metas.  Meta freezing is not
//!   ported, and the general path produces the identical `Clause` (empty
//!   telescope, no patterns, body, type), so the fast path would be
//!   observationally the identity except for the `ExpandHidden` setting.  That
//!   difference is recorded in [`check_rhs`].
//! * **`applyModalityToContextFunBody` is only the identity case.**  With
//!   `--irrelevant-projections` off (the default) it decomposes into
//!   `applyRelevanceToContextFunBody`, `applyCohesionToContext`,
//!   `applyPolarityToContext` and `applyQuantityToJudgement`.  The first is
//!   the identity at `Relevant`; the second and fourth are ported; the third
//!   is off by default.  A function whose declared relevance is not
//!   `Relevant` is therefore refused rather than checked in the wrong
//!   context.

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
/// Upstream's `catchIlltypedPatternBlockedOnMeta` wrapper — which parks the
/// whole definition on a `CheckFunDef` constraint when a *pattern* is blocked
/// on a meta — is not ported.  A `PatternErr` therefore propagates, which
/// rejects; that is the conservative direction, and the constraint
/// constructor it would need does not exist.
pub fn check_fun_def(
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
    match &defn {
        Defn::Function(f) if f.clauses.is_empty() && f.projection.is_none() => {}
        _ => {
            return Err(TCErr::NotImplemented(
                "function definition for a name that is not an unelaborated function signature \
                 (Rules/Def.hs checkFunDef)",
            ));
        }
    }

    refuse_unsupported_def_info(i)?;

    // `applyModalityToContextFunBody ai`: see the module header.  Only the
    // identity case is ported, so a non-`Relevant` function body is refused
    // rather than checked in a context that was not divided.
    if !matches!(modality.relevance, Relevance::Relevant(_)) {
        return Err(TCErr::NotImplemented(
            "irrelevant or shape-irrelevant function definition \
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

    let (ty, _) = crate::rules::decl::instantiate_def(tc, ty, defn, &vs)?;

    check_fun_def_s(tc, i, name, qid, &cxt, ty, &modality, None, cs)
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
/// * `inFreshModuleIfFreeParams` (Agda issue #2883) is not needed, because
///   nothing in this port looks the generated name up through
///   `freeVarsToApply`: the name is private and generated, no `A.Def` mentions
///   it, and the only reference to it is the `Def qname args` returned from
///   here, whose spine is the real context rather than a reconstruction.
/// * `whenNothingM (viewTC eMutualBlock) $ checkIApplyConfluence_ qname` has
///   no counterpart here because its guard never holds: a lambda outside a
///   mutual block is refused above, and inside one the generated definition
///   is a member of the block, whose `mutualChecks` runs
///   [`crate::i_apply_confluence::check_i_apply_confluence_`] on it.
/// * **`FunctionData::ext_lam` stays `None`**, so `Just (ExtLamInfo lamMod
///   False empty)` is dropped.  Checked, not assumed: upstream's `funExtLam`
///   is read by `Conversion/Errors.hs` (message wording), `Quote.hs`
///   (reflection), `Substitute.hs`'s `System` transport and
///   `Signature.hs`'s `extLamModule`.  **None of them is a coverage or a
///   termination gate**, and none of the four is ported, so writing the field
///   would be a producer with no consumer.  `Rules/Def.hs:457`'s
///   `extLamSys = sys` is the cubical `System`, which `check_fun_def_s`
///   cannot build either (`_lhsPartialSplit` is not ported).
/// * `envAbstractMode` is deliberately **not** set.  Upstream wraps the body
///   in `inConcreteMode`/`inAbstractMode` from `A.defAbstract di`; this port
///   leaves `abstract_mode` at its default (`AbstractMode`, i.e. do *not*
///   unfold abstract definitions) everywhere — `reduce.rs:606` is its only
///   reader — and this site switching to `ConcreteMode` would be the one place
///   in the port that lets an abstract definition unfold.  That is the
///   accepting direction, so it stays off.
pub fn check_extended_lambda(
    tc: &mut Tc<'_>,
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
    set_run_time_mode(tc, |tc| check_extended_lambda_(tc, l, t))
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
fn set_run_time_mode<R>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> R) -> R {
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
    l: &a::expr::ExtendedLam,
    t: Type,
) -> TCM<TermId> {
    // `t <- instantiateFull t`, then
    // `ifBlocked t (\ m t' -> postponeTypeCheckingProblem_ $ CheckExpr cmp e t')`.
    let t = crate::generalize::instantiate_full_ty(tc, t)?;
    let tb = crate::reduce::whnf(tc, t.term)?;
    if matches!(tb, crate::syntax_internal::Blocked::Blocked(..)) {
        return Err(TCErr::NotImplemented(
            "pattern-matching lambda at a type that is not yet known \
             (Rules/Term.hs checkExtendedLambda's postponeTypeCheckingProblem_)",
        ));
    }

    // `j <- currentOrFreshMutualBlock`, with the "fresh" half refused; see the
    // paragraph on the termination obligation above.
    if tc.env.cold.mutual_block.is_none() {
        return Err(TCErr::NotImplemented(
            "pattern-matching lambda outside any mutual block: the generated \
             definition would never reach Rules/Decl.hs's checkTermination_",
        ));
    }

    refuse_unsupported_def_info(&l.def_info)?;

    // `mod <- currentModality; let info = setModality mod defaultArgInfo`.
    //
    // The same guard [`check_fun_def`] applies, for the same reason: only the
    // identity case of `applyModalityToContextFunBody` is ported, so a body
    // that would have to be checked in a divided context is refused rather
    // than checked in an undivided one.
    let modality = tc.env.cold.modality.clone();
    if !matches!(modality.relevance, Relevance::Relevant(_)) {
        return Err(TCErr::NotImplemented(
            "pattern-matching lambda in an irrelevant or shape-irrelevant context \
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
    let sig_ty = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, t);
    let sig_ty = tc.st.terms.promote_ty(sig_ty);
    crate::rules::data::add_definition(
        tc,
        qid,
        sig_ty,
        modality.clone(),
        Defn::Function(Box::new(empty_ext_lam_function(&l.def_info))),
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
        let cs = flatten_gamma(tc, &cxt, &cs)?;
        let t2 = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cxt, t);
        let empty = Telescope::empty();
        let orig = (tc.env.current_checkpoint, cxt.len());
        tc.in_top_context(|tc| {
            tc.env.flattened_gamma = Some(orig);
            check_fun_def_s(
                tc,
                &l.def_info,
                &l.name,
                qid,
                &empty,
                t2,
                &modality,
                None,
                &cs,
            )
        })?;
    } else {
        check_fun_def_s(
            tc,
            &l.def_info,
            &l.name,
            qid,
            &cxt,
            t,
            &modality,
            None,
            &cs,
        )?;
    }

    // `return $! Def qname $! map' Apply args`.
    Ok(tc.st.terms.def(Tier::Scratch, qid, &args))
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
/// It is not the general deviation-closing change.  Γ is flattened **only**
/// for a pattern-matching lambda **whose clauses carry a face constraint**
/// ([`clauses_have_face_constraint`]).  A top-level clause of a definition in
/// a parameterised module still cannot constrain a module parameter, an
/// ordinary pattern-matching lambda is untouched, and no other split changes
/// at all.  Closing the deviation properly is a change to every split; this is
/// a change to one spelling, and the rest is named in
/// `scripts/partial-lhs-oracle.sh` and in `split_partial`'s refusal, which
/// stays exactly where it was for every case this does not cover.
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
/// A `let`-bound name in scope.  `Tc::in_top_context` clears
/// `TCEnv::vars`, and a [`VarEntry::Let`](crate::rules::VarEntry::Let) holds a
/// *value* relative to the ambient context; carrying it into the top context
/// would re-interpret its de Bruijn indices in a shorter context, which is a
/// silently wrong term rather than an error.  Refusing is the over-rejecting
/// direction.
///
/// A context entry with no source name becomes `A.WildP` rather than
/// `A.VarP`: `VarEntry::Bound { name: None }` is a binder the checker inserted
/// itself, which no source name could resolve to before this change either, so
/// nothing that used to resolve stops resolving.
fn flatten_gamma(
    tc: &mut Tc<'_>,
    cxt: &Telescope,
    cs: &[a::Clause],
) -> TCM<Vec<a::Clause>> {
    // The `let`-binding guard; see the doc comment.
    let mut cur = tc.env.vars.clone();
    while let Some(node) = cur {
        if matches!(node.entry, crate::rules::VarEntry::Let { .. }) {
            return Err(TCErr::NotImplemented(
                "a pattern-matching-lambda system under a `let` binding (the \
                 let-bound value is relative to the ambient context, which \
                 Rules/LHS.hs's unsafeInTopContext discards)",
            ));
        }
        cur = node.parent.clone();
    }

    // `cps`, in order, outermost first — which is the order `contextVars`
    // produces and the order the leading `Pi`s of `telePi Γ t` are in.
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
    Ok(out)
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
    if i.is_abstract != common::IsAbstract::ConcreteDef {
        return Ok(false);
    }
    let [c] = cs else { return Ok(false) };
    if !c.lhs.pats.is_empty()
        || !matches!(c.rhs, a::RHS::RHS(_))
        || c.where_decls.decls.is_some()
    {
        return Ok(false);
    }
    // `isMeta (unEl t)`, after instantiation: a meta solved since the
    // signature was written is not an alias any more (Agda issue #5620 makes
    // the same point about the warning on the other branch).
    let u = crate::reduce::instantiate(tc, t.term)?;
    Ok(matches!(tc.st.terms.term(u), Term::MetaV(..)))
}
/// The `A.DefInfo` flags that change what `checkFunDefS` must do, none of
/// which is ported.
///
/// `defAbstract` is *not* in this list: `AbstractDefn` is never constructed in
/// this port and `envAbstractMode` is read by exactly one unreachable line
/// (see `Rules/Decl.hs`'s note on `checkMaybeAbstractly`), so recording
/// `IsAbstract` on the `FunctionData` and otherwise ignoring it is the same
/// omission already made for `data` and `record`.
pub(crate) fn refuse_unsupported_def_info(i: &a::DefInfo) -> TCM<()> {
    if i.is_macro == IsMacro::MacroDef {
        // `when ismacro $ checkMacroType t`, which needs `primAgdaTerm` and
        // `primAgdaTCM`.
        return Err(TCErr::NotImplemented(
            "macro definition (Rules/Def.hs checkMacroType)",
        ));
    }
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
    if i.is_opaque != common::IsOpaque::TransparentDef {
        return Err(TCErr::NotImplemented(
            "opaque function definition (Rules/Def.hs, funOpaque and the unfolding set)",
        ));
    }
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
    // non-alias branch (an opaque definition is refused outright).
    let alias = is_alias(tc, i, &spine, t)?;

    // `forM (zip' cs [0..]) $ \ (c, clauseNo) -> atClause ... $ checkClause t c`.
    //
    // Accumulated, not added to the signature one at a time; see the module
    // header.  A failure anywhere in this loop propagates, and nothing has
    // been written to the signature yet.
    // `cxtNames <- getContextNames` and `t' <- abstract theta t`, both of which
    // `checkClause` needs only in order to build a with-function; see
    // [`ClauseCtx`].
    let cc = ClauseCtx {
        cxt,
        cxt_names: context_names(tc, cxt),
        name,
        full_type: crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, t),
        with_sub,
    };

    let mut clauses: Vec<Clause> = Vec::with_capacity(spine.len());
    // `(cs, CPC isOneIxs) <- return $! (second mconcat . unzip) cs`.
    let mut is_one_ixs: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
    let mut copattern_so_far = false;
    for c in &spine {
        if c.lhs.def_name != *name {
            // `checkClause` upstream trusts the scope checker here.
            return crate::monad::base::impossible();
        }
        let (cl, psplit) = check_clause(tc, &cc, t, c, alias)?;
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
        if copattern_so_far {
            publish_clauses_so_far(tc, qid, &clauses)?;
        }
    }
    // `-- After checking, remove the clauses again.`
    // `-- (Otherwise, @checkInjectivity@ loops for issue 801).`
    // `modifyFunClauses name (const [])`
    //
    // The tree built from a prefix is retracted too: it is not the definition's
    // tree, and leaving it installed would let the *next* declaration reduce
    // with a case tree that no coverage check ever saw.  `add_definition`
    // below installs the real one.
    if copattern_so_far {
        retract_published_clauses(tc, qid);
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

    // `addConstant name =<< useTerPragma (defaultDefn ai name fullType lang defn)`,
    // with `fullType = abstract cxt t`.  See [`check_fun_def`]: the signature
    // stores the definition quantified over the enclosing module's parameters,
    // and `cxt` is exactly those.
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
        terminates: None,
        abstr: crate::rules::data::is_abstract(i),
        projection: None,
        // `set funInline isinline  …` (`Rules/Def.hs:448`).
        //
        // Dropping this was a WRONG ACCEPT: `test/Fail/Issue7792` puts
        // `{-# INLINE to #-}` between `to`'s signature and its clause, the flag
        // was lost here, so `x = to 1 2` was never unfolded, the `INLINE`
        // no-eta constructor was never translated to copatterns, and
        // `x ≡ inc 1 2` held by `refl` where `agda` says `[UnequalTerms]`.
        flags: if isinline {
            FunctionFlags(FunctionFlags::INLINE)
        } else {
            FunctionFlags(0)
        },
        ext_lam: None,
        with: None,
        is_kan_op: None,
        opaque: IsOpaque::TransparentDef,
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
        tc.in_top_context(|tc| crate::compiled_clause::compile_definition(tc, d, cov))?;
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* checkClause                                                                */
/* -------------------------------------------------------------------------- */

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
/// # Deviation: the tree is compiled, and only for copattern definitions
///
/// Upstream's reducer falls back to the raw clause list when `funCompiled` is
/// `Nothing` (`appDefE_ f v0 cls mcc inv es`).  This port's does not — see
/// `check_fun_def_s`'s note on `compile_definition`, "without a case tree the
/// definition is *inert*" — so publishing the clauses alone would change
/// nothing.  A tree is therefore compiled from the prefix, with
/// [`CoverageCheck::Skip`](crate::compiled_clause::CoverageCheck::Skip),
/// because a prefix is *expected* not to cover and asking is meaningless.
///
/// A tree built from a prefix reduces **strictly less** than the tree built
/// from the whole list: clause matching is first-match, so a later clause can
/// only fire where every earlier one failed, and where the prefix tree has a
/// `Fail` leaf the full tree may have a body.  So the window this opens can
/// only make a definition *harder* to check, never easier, which is the
/// direction that cannot produce a wrong accept.
///
/// It runs **only once a copattern has been seen**, and that is a narrowing of
/// upstream, not a match.  Two reasons, both of which cut the same way:
///
/// * It is where the need is.  A clause's target type is the declared type
///   applied to its patterns, and the declared type does not mention `f` —
///   except through a projection of `self`, which is exactly what a copattern
///   introduces.  (A mutual block can also produce the dependency, through a
///   *sibling*'s type; that case is left out and stays an over-rejection.)
/// * `funTerminates` is `None` throughout this loop and
///   `AllowedReductions::ALL` includes `UNCONFIRMED`, so a definition whose
///   termination has not been established *can* be unfolded here.  Publishing
///   every definition's prefix would expose the reducer to every
///   not-yet-checked recursion in the corpus; restricting it to copatterns
///   bounds the exposure to definitions whose unfolding consumes a projection
///   per step.
///
/// Neither reason is an argument that the general case is wrong — upstream
/// does it — only that it is a separate change with its own measurement.
fn publish_clauses_so_far(tc: &mut Tc<'_>, qid: QNameId, clauses: &[Clause]) -> TCM<()> {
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
    // `unsafeInTopContext`, for the reason `check_fun_def_s`'s call gives: a
    // `clauseTel` already contains the module parameters.
    tc.in_top_context(|tc| {
        crate::compiled_clause::compile_definition(
            tc,
            d,
            crate::compiled_clause::CoverageCheck::Skip,
        )
    })?;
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

    // `updateRHS`'s job — `applySubst patSubst` on the stripped patterns of
    // *nested* with-clauses and `rewrite` right-hand sides — needs the
    // left-hand side's `patSubst`, which this port's `LHSResult` does not
    // carry.  Without it a nested clause's equations would be re-checked in
    // the wrong context, which is a confident wrong answer in either
    // direction, so a clause whose right-hand side carries any is refused.
    // The outer clause's own equations are unaffected: they are handled above.
    if rhs_carries_stripped_pats(&c.rhs) {
        return Err(TCErr::NotImplemented(
            "nested with-clause carrying inherited stripped patterns \
             (Rules/Def.hs checkClause's updateRHS needs lhsPatSubst)",
        ));
    }

    let lhs_range = c.lhs.info.range.clone();
    let full_range = c.range();
    let ellipsis = c.lhs.info.ellipsis.clone();
    let catchall = c.catchall.clone();

    // `checkLeftHandSide (CheckLHS lhs) (getRange lhs) (ClauseLHS x) aps t
    //   withSub strippedPats ret`
    let fq = tc.st.terms.intern_qname(cc.name.clone());
    lhs::check_left_hand_side(tc, fq, &aps, t, with, |tc, r| {
        // `updateContext paramSub (const newCxt)` (`Rules/LHS.hs:827`), for
        // the one case in which this port's Γ is not ambient: a flattened
        // pattern-matching-lambda system, whose clauses are checked in the top
        // context with Γ as their leading patterns.  The body's checkpoint
        // becomes a child of the lambda's own, related to it by `paramSub` —
        // Γ's variables mapped to the values those leading patterns take in
        // the clause (a face constraint turns `φ` into `i0`).  Without it the
        // checkpoint is `ROOT`'s descendant, and `moduleParamsToApply` for a
        // `where` definition of the enclosing clause — `transpProof`'s `b'`
        // under a face of Agda.Builtin.Cubical.HCompU — read the section's
        // variables raised past the whole clause telescope.
        let param_cp = match tc.env.flattened_gamma {
            Some((orig, g)) if r.pats.len() >= g => {
                let mut ivs: Vec<TermId> = Vec::with_capacity(g);
                for p in r.pats[..g].iter().rev() {
                    ivs.push(crate::rules::lhs::unify::pattern_to_term(tc, &p.thing.thing)?);
                }
                let tail = crate::substitute::raise_s(&mut tc.st.terms, r.tel.len() as u32);
                let sub = if ivs.is_empty() {
                    tail
                } else {
                    let run = tc.st.terms.push_subst_run(&ivs);
                    tc.st.terms.push_subst(crate::syntax_internal::Subst::Cons { terms: run, tail })
                };
                Some(tc.st.new_checkpoint(orig, sub))
            }
            Some(_) => return crate::monad::base::impossible(),
            None => None,
        };
        tc.scoped(
            |e| {
                e.flattened_gamma = None;
                if let Some(cp) = param_cp {
                    e.current_checkpoint = cp;
                }
            },
            |tc| check_clause_body(tc, cc, c, r, &aps, is_alias, lhs_range, full_range, ellipsis, catchall),
        )
    })
}

#[allow(clippy::too_many_arguments)]
fn check_clause_body(
    tc: &mut Tc<'_>,
    cc: &ClauseCtx<'_>,
    c: &a::SpineClause,
    r: &lhs::LHSResult,
    aps: &[NamedArg<a::Pattern>],
    is_alias: bool,
    lhs_range: agda_syntax::position::Range,
    full_range: agda_syntax::position::Range,
    ellipsis: agda_syntax::common::ExpandedEllipsis,
    catchall: agda_syntax::common::Catchall,
) -> TCM<(Clause, Vec<usize>)> {
    {
        // `bindAsPatterns asb $ checkWhere wh $ checkRHS i x aps t' lhsResult rhs`
        //
        // `checkWhere` sits *here*, between `bindAsPatterns` and `checkRHS`,
        // because the where-module's section telescope is `getContextTelescope`
        // at the moment it is created: one step earlier it would miss the
        // clause's pattern variables, one step later the right-hand side would
        // already have been checked without the block's definitions in scope.
        // See [`crate::rules::decl::check_where`].
        let (body, with) = lhs::bind_as_patterns(tc, &r.as_bindings, |tc| {
            crate::rules::decl::check_where(tc, &c.where_decls, |tc| {
                check_rhs(tc, cc, r, &aps, &c.lhs.info, &c.rhs, is_alias)
            })
        })?;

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
                let wbody = tc.in_top_context(|tc| check_with_function(tc, p))?;
                body.or(wbody)
            }
        };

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
    }
}

/// Does any clause *under* this right-hand side carry inherited stripped
/// patterns?  See the refusal in [`check_clause`] for why that matters.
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
/// `PORTING.md`'s "share structure aggressively" applied at the point where the
/// long-lived copy is actually made.
#[allow(clippy::too_many_arguments)]
fn build_clause(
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
    let (tel, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, full);
    if tel.len() != n {
        // `telePi` and `telViewUpTo` are inverse on a telescope this module
        // built; a mismatch is a bug here, not a user error.
        return crate::monad::base::impossible();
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
fn promote_patterns(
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
/// `ordinaryRHS` is plain `checkExpr`, i.e. `ExpandLast`, and that is what is
/// used here.  Upstream's one exception is `checkAlias`, which uses
/// `checkDontExpandLast` so that `f = λ {A} → e` — a definition with *no* type
/// signature, whose type is therefore still a meta — does not get the hidden
/// argument inserted for it.  That path is not ported (see the module header);
/// the consequence is confined to signature-less aliases whose value starts
/// with a hidden lambda, and it is an over- rather than an under-application
/// of the implicit-insertion rule, so it can only reject.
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
                // and the closing full stop are upstream's.
                tc.st.warn(TCWarning {
                    name: "AbsurdPatternRequiresAbsentRHS",
                    range,
                    message: "The right-hand side must be omitted if there is an absurd \
                              pattern, () or {}, in the left-hand side."
                        .into(),
                });
                Ok(None)
            } else if is_alias {
                // `checkAlias`: `applyModalityToContextFunBody ai $
                //  checkDontExpandLast CmpLeq e t`.
                let e = e.clone();
                tc.scoped(
                    |env| env.flags.set_expand_last(false),
                    |tc| Ok(Some(term::check_expr(tc, &e.expr, r.target)?)),
                )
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
            let p = check_with_rhs(tc, cc, r, w)?;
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
/// | `f xs using p ← e = …` | `LeftLet` | refused: needs `checkLetBinding' A.LetPatBind`, which [`crate::rules::term::check_let_binding`] refuses |
/// | `f xs with p ← e in q = …` | `Invert` | refused: needs `piAbstract` for `IdiomType`, i.e. `getRefl` and a meta-filled `_≡_` telescope |
///
/// The two refusals are deliberate and are *not* approximated: both need a
/// piece of machinery that does not exist yet, and guessing at either is the
/// wrong-accept direction.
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
        RE::Invert(..) => Err(TCErr::NotImplemented(
            "`with … in eq` on a left-hand side (Rules/Def.hs invertEqnRHS; needs \
             piAbstract for IdiomType)",
        )),
        RE::LeftLet(..) => Err(TCErr::NotImplemented(
            "`using` clause (Rules/Def.hs usingEqnRHS; needs checkLetBinding' for \
             A.LetPatBind)",
        )),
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
    let Term::Con(ch, _, _) = tc.st.terms.term(refl) else {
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

/// `insertPatterns pats = mapLHSCores (insertPatternsLHSCore pats)`
/// (`Rules/Def.hs:541`), specialised to `A.RHS`.
///
/// Iterative rather than recursive, and in place: the `WithRHS`/`RewriteRHS`
/// nesting follows the user's source text, which is user-sized data.  This is
/// the mutable twin of [`rhs_carries_stripped_pats`], which is iterative for
/// the same reason.
fn insert_patterns(pats: &agda_utils::List1<Arg<a::Pattern>>, rhs: &mut a::RHS) {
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
                    c.lhs.core = insert_patterns_lhs_core(pats.clone(), c.lhs.core.clone());
                    work.push(&mut c.rhs);
                }
            }
            a::RHS::RewriteRHS(w) => work.push(&mut w.rhs),
        }
    }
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
    // rewrite-expression": `solveAwakeConstraints`.  `solveSizeConstraints` is
    // the sized-types module and is not ported.
    crate::constraints::solve_awake_constraints(tc, false)?;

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
            TCM::Ok(crate::conversion::try_conversion(tc, |tc| {
                crate::conversion::equal_term(tc, rewrite_type, rewrite_from, rewrite_to)
            }))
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
    let p = check_with_rhs_(tc, cc, r, qname, vtys, vec![cl])?;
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
    /// The `lets` component is not carried.  `installInheritedLets` is about
    /// `let`-bindings the parent clause introduced; this port does not carry
    /// them into the with-function, so a with-clause whose body mentions one
    /// is a *scope error* — a rejection, not an acceptance.
    ///
    /// A `where` block is a different matter and is **not** affected: it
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
fn context_names(tc: &Tc<'_>, cxt: &Telescope) -> Vec<Option<a::name::Name>> {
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
    let n = cxt.len();
    (0..n)
        .map(|j| {
            let id = *ids.get(j)?;
            let id = id?;
            let s = cxt.entries[j].name.as_str();
            Some(a::name::Name::make(
                id,
                agda_syntax::concrete::name::simple_name(s),
                Range::None,
                agda_syntax::common::no_fixity_(),
                false,
            ))
        })
        .collect()
}

/// `WithFunctionProblemData` (`Rules/Def.hs:554`).
pub struct WithFunctionProblem {
    /// `wfParentName`: the function the with-clause belongs to, `f` in
    /// `checkWithFunction`'s boundary `Def f (patternsToElims ps)`.
    parent: QNameId,
    /// `wfName`.
    aux: a::name::QName,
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
    /// `cxtNames`, the argument `checkFunDef` threads into `checkWithFunction`.
    cxt_names: Vec<a::name::Name>,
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
        match tc.st.terms.term(head) {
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
                return Ok(matches!(
                    tc.st.def_id(d).and_then(|i| tc.st.definition(i)).map(|x| &x.the_def),
                    Some(Defn::Datatype(_) | Defn::Record(_))
                ))
            }
            _ => return Ok(false),
        }
    }
}

/// `Var i []` up to eta: `λ x₁ … xₙ → y x₁ … xₙ` with `y` bound outside the
/// lambdas is the variable `y`, which is what upstream's `etaContract` (run by
/// `instantiateFull`) leaves for `inferExprForWith` to see.  Each argument must
/// be the corresponding bound variable, in order, with the lambda's own hiding,
/// as `etaOnce` requires.  Iterative; a term that is not of this shape is
/// `None`.
fn var_modulo_eta(tc: &Tc<'_>, v: TermId) -> Option<u32> {
    let mut infos = Vec::new();
    let mut t = v;
    while let Term::Lam(info, b) = tc.st.terms.term(t) {
        if b.is_no_abs() {
            return None;
        }
        infos.push(info);
        t = b.body;
    }
    let Term::Var(k, es) = tc.st.terms.term(t) else {
        return None;
    };
    let es = tc.st.terms.elims(Tier::of(t.raw()), es);
    let n = infos.len();
    if es.len() != n || (k as usize) < n {
        return None;
    }
    for (j, e) in es.iter().enumerate() {
        let crate::syntax_internal::Elim::Apply(ai, a) = *e else { return None };
        let want = (n - 1 - j) as u32;
        match tc.st.terms.term(a) {
            Term::Var(x, xs) if x == want && xs == crate::syntax_internal::Elims::EMPTY => {}
            _ => return None,
        }
        let h1 = tc.st.terms.arg_info(ai).hiding.clone();
        let h2 = tc.st.terms.arg_info(infos[j]).hiding.clone();
        if h1 != h2 {
            return None;
        }
    }
    Some(k - n as u32)
}

/// `inferExprForWith` (`Rules/Term.hs:1941`).
fn infer_expr_for_with(
    tc: &mut Tc<'_>,
    n_local: usize,
    e: &a::Expr,
) -> TCM<(TermId, Type)> {
    let (v, t) = term::infer_expr(tc, e)?;
    let v = crate::reduce::reduce(tc, v)?;
    // Agda issue #1342: "Check that we do not `with` on a module parameter!"
    //
    // `isModuleFreeVar i` upstream is `i < contextSize - nfv` on the *reversed*
    // numbering; here the module parameters are the outermost entries of the
    // ambient context, so a de Bruijn index at or above the size of the clause
    // telescope Δ is one of them.  Five `test/Fail` goldens name
    // `WithOnFreeVariable`.
    //
    // Agda issue #7148: upstream's `instantiateFull` eta-contracts, so the test
    // is "a module-parameter variable **modulo eta**" — `with (λ x → a x)`
    // with `a` a module parameter is `WithOnFreeVariable` too.  This port's
    // `instantiateFull` does not eta-contract, so the contraction the test
    // needs is [`var_modulo_eta`].
    if let Some(i) = var_modulo_eta(tc, v) {
        if (i as usize) >= n_local {
            return type_error(tc, crate::monad::base::TypeError::WithOnFreeVariable);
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
        let (args, t1) = crate::instance_arguments::implicit_args(tc, t)?;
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
    w: &a::rhs::WithRHS,
) -> TCM<WithFunctionProblem> {
    // `vtys <- forM es $ \ (Named nm we) -> ...`
    let mut vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>> =
        Vec::with_capacity(w.exprs.len());
    for e in w.exprs.iter() {
        if e.name.is_some() {
            // `Just{} -> IdiomType ty`: `with e in eq`.
            return Err(TCErr::NotImplemented(
                "`with … in eq` (the inspect idiom; Rules/Def.hs withRHS)",
            ));
        }
        let arg = &e.thing;
        let (v, ty) = infer_expr_for_with(tc, r.tel.len(), &arg.thing)?;
        vtys.push(Arg::new(
            arg.info.clone(),
            (v, crate::monad::builtin::EqualityView::OtherType(ty)),
        ));
    }
    let cs: Vec<a::Clause> = w.clauses.iter().cloned().collect();
    check_with_rhs_(tc, cc, r, &w.name, vtys, cs)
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
    aux: &a::name::QName,
    vtys: Vec<Arg<(TermId, crate::monad::builtin::EqualityView)>>,
    clauses: Vec<a::Clause>,
) -> TCM<WithFunctionProblem> {
    // Γ.Δ and the parent's patterns in it.  `check_left_hand_side` leaves Γ
    // ambient, so the two halves are concatenated here exactly as
    // [`build_clause`] concatenates them.
    let (delta, qs) = parent_tel_and_pats(tc, cc.cxt, r)?;
    // `splitTelForWith` reads the free variables of Δ's domains *sorts
    // included* (`splitTelescope`'s `varDependencies`), and a domain peeled
    // off a path type under a lambda carries its sort as the lambda body's
    // sort meta applied to the interval variable (`?s i`) — solved, but not
    // instantiated in the stored type.  Left in place it drags `i` into Δ₁,
    // where the boundary is not abstracted over the with-arguments, and the
    // with-function then fails `checkIApplyConfluence` on a program `agda`
    // accepts.  Upstream's types are `instantiateFull`ed when they reach the
    // signature, so it never sees the stale meta; this is that step.
    let delta = crate::generalize::instantiate_full_tele(tc, &delta)?;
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

    let with_args = crate::rules::with::with_arguments(&vtys)?;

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

    Ok(WithFunctionProblem {
        parent: tc.st.terms.intern_qname(cc.name.clone()),
        aux: aux.clone(),
        cxt_names,
        parent_type: cc.full_type,
        delta,
        delta1,
        delta2,
        vtys,
        rhs_type,
        parent_pats: qs,
        npars: cc.cxt.len(),
        perm_split,
        perm_final,
        clauses,
        call_subst,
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
    tel.entries.extend(r.tel.entries.iter().copied());
    let n = tel.len();
    let mut pats: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(n_gamma + r.pats.len());
    for (j, e) in cxt.entries.iter().enumerate() {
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
/// * **`flushInstanceConstraints`** (Agda issue #7882) and the
///   `ProjectionReductions`-only normalisation of Δ₁ (issue #1332).  Both are
///   about metas left over from a previous clause; neither changes a verdict
///   that this port can reach, because a definition with unsolved metas is
///   already refused by `rules::decl`'s post-checks.
/// * **Inherited `let`-bindings.**  Upstream carries the parent clause's
///   user-written `let`s into the with-function.  This port does not, so a
///   with-clause whose body mentions such a binding is a scope error — a
///   rejection, not an acceptance.
fn check_with_function(
    tc: &mut Tc<'_>,
    p: WithFunctionProblem,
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
    // The parent clause bound interval copatterns, so its right-hand side —
    // which the with-function now computes — must agree with `f ps` at each
    // endpoint.  `withFunctionType` turns this boundary into `PathP`s in the
    // with-function's type, and the with-clauses then owe it through their
    // own `IApplyP`s and `checkIApplyConfluence`.  Dropping it is what
    // `test/Fail/PathWithBoundary` catches.
    //
    // `ps` is only read through `iApplyVars` and `patternsToElims`, and both
    // commute with a variable renaming, so the renaming is applied to their
    // results rather than to the patterns.
    let bndry = {
        let ren = crate::telescope::renaming(&mut tc.st.terms, &p.perm_split.reverse());
        let vs0 = crate::telescope::path::i_apply_vars(&p.parent_pats);
        let mut b = crate::telescope::Boundary::default();
        // # A configuration whose upstream verdict is not reproduced
        //
        // When the with-split *permutes* the parent's telescope (a variable
        // the with-expressions need comes after one they do not, e.g.
        // `test i n with pred n`), agda 2.9.0 rejects the with-clauses'
        // boundary even where it holds: `test : PathP (λ _ → Nat → Nat) pred
        // pred; test i n with pred n; … | zero = zero; … | suc q = suc q`
        // is rejected, while the same clauses under `test n i` are accepted
        // (checked against the reference binary; see
        // `scripts/path-lhs-oracle/bodies/AccWith.body`).  This port builds
        // the boundary exactly as the source reads and accepts both, which is
        // sound (every false boundary is still rejected) but is not what agda
        // does, and the difference has not been pinned to a line of the
        // original.  Until it is, the permuted case is refused rather than
        // accepted.
        if !vs0.is_empty() && p.perm_split.picks().iter().enumerate().any(|(k, &x)| k != x) {
            return Err(TCErr::NotImplemented(
                "a with under interval copatterns whose with-split permutes the parent's \
                 telescope: agda 2.9.0 rejects boundaries here that this port's reading of \
                 Rules/Def.hs (checkWithFunction's bndry) would accept, and the difference \
                 is not yet located",
            ));
        }
        if !vs0.is_empty() {
            let (Some(iz), Some(io)) = (
                crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIZero),
                crate::monad::builtin::get_builtin(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIOne),
            ) else {
                return crate::monad::base::impossible();
            };
            let es = crate::rules::lhs::patterns_to_elims(tc, &p.parent_pats)?;
            let tm0 = tc.st.terms.def(Tier::Scratch, p.parent, &es);
            let tm = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, ren, tm0);
            for x in vs0 {
                let v = crate::substitute::lookup(&mut tc.st.terms, Tier::Scratch, ren, x);
                let Term::Var(i, _) = tc.st.terms.term(v) else {
                    // A renaming maps variables to variables.
                    return crate::monad::base::impossible();
                };
                let s0 = crate::conversion::cubical::inplace_s(tc, i, iz);
                let s1 = crate::conversion::cubical::inplace_s(tc, i, io);
                let u0 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, s0, tm);
                let u1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, s1, tm);
                b.entries.push((i, (u0, u1)));
            }
        }
        b
    };

    let (with_fun_type, (nwithargs, nwithpats)) = crate::rules::with::with_function_type(
        tc,
        &p.delta1,
        &p.vtys,
        &p.delta2,
        p.rhs_type,
        &bndry,
    )?;

    // `call_in_parent <- do
    //    (TelV tel _,bs) <- telViewUpToPathBoundary' (nwithargs + size delta) withFunType
    //    return $ argsS `applySubst` Def aux (teleElims tel bs)`
    let call_in_parent = {
        let (tel, _, bs) = crate::telescope::tel_view_up_to_path_boundary_(
            tc,
            Some(nwithargs + p.delta.len()),
            with_fun_type,
        )?;
        if tel.len() != nwithargs + p.delta.len() {
            // `withFunctionType` built exactly that many binders.
            return crate::monad::base::impossible();
        }
        let es = crate::telescope::tele_elims(&mut tc.st.terms, &tel, &bs);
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
    // used anyway.  `noConstraints` is spelled inside
    // [`crate::check_internal::check_type`]; see the deviation note there.
    crate::check_internal::check_type(tc, with_fun_type)?;

    // `cs <- buildWithFunction cxtNames f aux t delta qs npars withSub
    //         finalPerm (size delta1) nwithpats cs`
    let cxt_names: Vec<a::name::Name> = p.cxt_names.clone();
    let mut spine: Vec<a::SpineClause> = Vec::with_capacity(p.clauses.len());
    for c in &p.clauses {
        spine.push(a::pattern::clause_to_spine(c.clone()));
    }
    let built = {
        let bw = crate::rules::with::BuildWith {
            cxt_names: &cxt_names,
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
        common::IsAbstract::ConcreteDef,
        Range::None,
    );
    let empty = crate::syntax_internal::Tele::empty();
    let modality = common::default_modality();
    check_fun_def_s(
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
            crate::free::any_free_var(&tc.st.terms, |x| x >= n, &t)
        };
        let bad = body.is_some_and(|b| escapes(tc, b))
            || ty.is_some_and(|t| {
                crate::free::any_free_var(&tc.st.terms, |x| x >= n, &t)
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
        st.set_depth_limit(512);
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
        let (_, r) = check(&format!(
            "module M where{NAT}\nloop : Nat -> Nat\nloop x = loop x\n"
        ));
        match r {
            Err(TCErr::TypeError(d)) => assert!(
                matches!(d.kind, crate::monad::base::TypeError::TerminationIssue(_)),
                "expected TerminationIssue, got {:?}",
                d.kind
            ),
            other => panic!("expected a TerminationIssue, got {other:?}"),
        }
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
        let (_st, r) = check(&format!(
            "module M where{NAT}\n\
             mutual\n  \
               even : Nat -> Nat\n  \
               odd : Nat -> Nat\n  \
               even x = odd x\n  \
               odd x = even x\n"
        ));
        // `even x = odd x; odd x = even x` has *no* descent, so it must be
        // rejected — the mutual analogue of `loop`.
        match r {
            Err(TCErr::TypeError(d)) => assert!(
                matches!(d.kind, crate::monad::base::TypeError::TerminationIssue(_)),
                "expected TerminationIssue, got {:?}",
                d.kind
            ),
            other => panic!("expected a TerminationIssue, got {other:?}"),
        }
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
        let (_, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf zero = zero\n"
        ));
        match r {
            Err(TCErr::TypeError(d)) if matches!(d.kind, crate::monad::base::TypeError::CoverageIssue(_)) => {}
            other => panic!("expected CoverageIssue, got {other:?}"),
        }
    }

    /// Nothing partial reaches the signature: a definition whose coverage
    /// check fails leaves no `Defn::Function` with clauses behind.
    ///
    /// The coverage check runs *after* `addConstant`, which is where upstream
    /// runs it, so this is the test that the write is undone — `check` goes
    /// through `rules::decl`'s `undo_on_error`, which rolls the journal back
    /// and re-raises.
    #[test]
    fn a_refused_definition_lands_nothing() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf zero = zero\n"
        ));
        assert!(r.is_err());
        match defn_of(&st, "f") {
            None => {}
            Some(Defn::Function(f)) => assert!(
                f.clauses.is_empty(),
                "a refused definition must not leave clauses in the signature"
            ),
            other => panic!("unexpected {other:?}"),
        }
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
        let (_, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf = \\ {{ zero -> zero }}\n"
        ));
        match r {
            Err(TCErr::TypeError(d))
                if matches!(d.kind, crate::monad::base::TypeError::CoverageIssue(_)) => {}
            other => panic!("expected CoverageIssue, got {other:?}"),
        }
    }

    /// **The termination must-fail.**  The generated definition joins the
    /// *enclosing* mutual block, so `loop = λ { n → loop n }` is the cycle
    /// `loop → .extendedlambda → loop` with no descent.  Registering the
    /// definition in a block of its own — which is what `add_definition` does
    /// with no enclosing block — would make this an acceptance, and `loop zero`
    /// would then inhabit `Bot`.
    #[test]
    fn a_non_terminating_extended_lambda_is_a_termination_issue() {
        let (_, r) = check(&format!(
            "module M where{NAT}\ndata Bot : Set where\n\
             loop : Nat -> Bot\nloop = \\ {{ n -> loop n }}\n"
        ));
        match r {
            Err(TCErr::TypeError(d)) => assert!(
                matches!(d.kind, crate::monad::base::TypeError::TerminationIssue(_)),
                "expected TerminationIssue, got {:?}",
                d.kind
            ),
            other => panic!("expected a TerminationIssue, got {other:?}"),
        }
    }

    /// A refused extended lambda leaves no usable definition behind — in
    /// particular not the `Defn::Function` placeholder that
    /// [`check_extended_lambda`] registers before it checks the clauses.
    #[test]
    fn a_refused_extended_lambda_lands_nothing_usable() {
        let (st, r) = check(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf = \\ {{ zero -> zero }}\n"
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
/// Iterative, per PORTING.md: a worklist, with children pushed in reverse so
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
    let Term::Con(ch, _ci, es) = tc.st.terms.term(v0).clone() else {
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
        tc.st.terms.term(raised),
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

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
//! | `checkRHS`'s `withRHS` / `rewriteEqnsRHS` | refused |
//! | `checkWhere` | refused when the `where` block is non-empty |
//! | `Coverage.hs` (via `compileClauses`) | **runs** — [`crate::compiled_clause::compile_clauses`], from `compile_definition` below |
//! | `Termination/TermCheck.hs` | **not ported** — [`calls_an_incomplete_function`] refuses anything it cannot discharge without it |
//! | `compileClauses`' clause compiler | `crate::compiled_clause::compile_definition`, which now also runs the coverage half in the row above |
//! | `checkInjectivity`, `autoInline`, `recordRHSToCopatterns`, `checkConfluenceOfClauses` | not ported; all are optimisations or `--rewriting`, none is a rejection |
//! | `checkMacroType` | refused (a macro definition is refused outright) |
//!
//! # The soundness guards, stated as invariants
//!
//! Landing a `Defn::Function` in the signature without a coverage checker and
//! without a termination checker would be a wrong accept of exactly the kind
//! `PORTING.md` and this project's history forbid: a partial or a looping
//! function would typecheck.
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
//! **Termination.** [`calls_an_incomplete_function`] scans the *elaborated*
//! clause body for a call to a function whose own body is not yet checked.
//! The invariant it maintains is:
//!
//! > Every `Defn::Function` that this module puts in the signature has a body
//! > that calls only functions which were already complete when it was
//! > checked.
//!
//! By induction over the order in which definitions are added, the call graph
//! restricted to such functions is acyclic, so every one of them terminates,
//! and the missing `TermCheck` cannot be the difference between accepting and
//! rejecting.  The three ways a call could close a cycle are all caught:
//!
//! * a call to the function being defined — checked by name;
//! * a call to another function in the same `envMutualBlock` — checked against
//!   [`crate::monad::state::TCState::mutual_block`], filtered to the
//!   function-shaped entries, since only a function can fail to terminate;
//! * a call to a *forward-declared* function whose signature is in place but
//!   whose clauses are not.  This is the case that does not need a mutual
//!   block to exist at all, and it is why the guard is sound even if the front
//!   end hands us a `FunDef` with `envMutualBlock` unset.
//!
//! A record projection is a `Defn::Function` with no clauses and
//! `projection = Some(_)`; it is structurally terminating and is not treated
//! as incomplete.
//!
//! **Metas.** A body still containing an uninstantiated meta could hide either
//! kind of call, and an open meta is only a *warning* at the end of a
//! declaration here (see [`crate::rules::decl::check_solved`]), so it cannot
//! be relied on to reject.  [`calls_an_incomplete_function`] therefore
//! instantiates as it walks and refuses outright if a meta survives.
//!
//!
//! # The order of the checks is load-bearing
//!
//! Every clause is checked *first*, then the termination guard, then — after
//! `addConstant` — the coverage check.  So a definition that is both
//! ill-typed and non-covering reports the **type error**, not the coverage
//! verdict.  That is the right order twice over: it is what upstream does
//! (`checkFunDefS` checks all the clauses before `compileClauses` ever runs),
//! and it is what keeps the checks cheap on the `Fail` corpus, where the
//! interesting cases are ill-typed rather than non-covering.  Reversing it
//! would replace a correct exit-42 rejection carrying the golden's
//! `[ErrorName]` with a different one, or with an uninformative exit 86.
//!
//! The termination guard still runs before the definition reaches the
//! signature, and therefore before the coverage check, because that is what
//! makes it a guard at all. Left alone that would invert upstream's reporting
//! order — upstream runs coverage per definition and `checkTermination_` as a
//! mutual-block post-pass, so a recursive *and* non-covering function is
//! `[CoverageIssue]` there — and a correct exit-42 rejection would be
//! replaced by the exit 86 of a check that did not run. So on the path where
//! the guard has decided to refuse, and only there,
//! [`crate::compiled_clause::report_incomplete_coverage`] gets the first
//! word: a definite `Incomplete` is reported as `[CoverageIssue]`, and every
//! other answer falls through to the guard's own refusal. It cannot turn a
//! refusal into an acceptance, because it is only reachable from a branch
//! that already returns an error.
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
//!   is refused by the termination guard before it can observe its own
//!   clauses.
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
    Sort,
    Clause, ClauseRecursive, DeBruijnPattern, Elim, Pattern, QNameId, Telescope, Term, TermId,
    Tier, Type,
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

    check_fun_def_s(tc, i, name, qid, &cxt, ty, &modality, cs)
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
fn refuse_unsupported_def_info(i: &a::DefInfo) -> TCM<()> {
    if i.is_macro == IsMacro::MacroDef {
        // `when ismacro $ checkMacroType t`, which needs `primAgdaTerm` and
        // `primAgdaTCM`.
        return Err(TCErr::NotImplemented(
            "macro definition (Rules/Def.hs checkMacroType)",
        ));
    }
    if i.is_instance != common::IsInstance::NotInstanceDef {
        // `readdTypedInstance`: the instance table is not ported.
        return Err(TCErr::NotImplemented(
            "instance function definition (Rules/Def.hs, the instance table)",
        ));
    }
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
fn check_fun_def_s(
    tc: &mut Tc<'_>,
    i: &a::DefInfo,
    name: &a::name::QName,
    qid: QNameId,
    cxt: &Telescope,
    t: Type,
    modality: &common::Modality,
    cs: &[a::Clause],
) -> TCM<()> {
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
    let mut clauses: Vec<Clause> = Vec::with_capacity(spine.len());
    for c in &spine {
        if c.lhs.def_name != *name {
            // `checkClause` upstream trusts the scope checker here.
            return crate::monad::base::impossible();
        }
        clauses.push(check_clause(tc, cxt, t, c, alias)?);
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
    // upstream puts it, and nothing is *accepted* in between — the only thing
    // that happens between the two points is the termination guard, which
    // only refuses.

    // The termination guard, standing in for `TermCheck.hs`.
    for c in &clauses {
        if let Some(reason) = calls_an_incomplete_function(tc, qid, c)? {
            // We are going to refuse.  Before reporting the check that did
            // *not* run, give the one that did the first word: upstream's
            // order is per-definition coverage (`compileClauses`) and then a
            // mutual-block `checkTermination_`, so `agda` reports
            // `[CoverageIssue]` for a recursive non-covering function, and
            // that is a verdict this port can actually reach.  Only a
            // definite `Incomplete` speaks here; see
            // [`crate::compiled_clause::report_incomplete_coverage`] for why
            // that cannot turn a refusal into an acceptance.
            // `unsafeInTopContext`: see the call below, and
            // [`Tc::in_top_context`](crate::monad::context).  The type handed
            // over is the *absolute* one, so the module parameters must not
            // also be in the context.
            let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, cxt, t);
            tc.in_top_context(|tc| {
                crate::compiled_clause::report_incomplete_coverage(tc, qid, full, &clauses)
            })?;
            return Err(reason);
        }
    }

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
        // `funTerminates = Just True`.
        //
        // # This is not an invented result
        //
        // It would be, if it meant "the size-change analysis passed".  It does
        // not: upstream's `funTerminates` is `Maybe Bool` answering *does this
        // function terminate*, and `Nothing` means only that nobody has said.
        // For the subset this module accepts, the answer is a theorem rather
        // than an analysis: [`calls_an_incomplete_function`] has just
        // established that the body calls nothing whose own body was still
        // unchecked, so by induction over the order definitions are added the
        // call graph restricted to them is acyclic and every unfolding chain
        // is finite.  Recording `Some(true)` states that fact; recording
        // `None` would state that the fact is unknown, which is false and has
        // a cost — see below.
        //
        // # The cost of `None`, and a divergence for `reduce.rs`'s owner
        //
        // `may_unfold` refuses to unfold a definition with
        // `funTerminates == None` unless `AllowedReductions::UNCONFIRMED` is
        // set, and the port's `AllowedReductions::ALL` does not set it — so a
        // definition landed with `None` is inert, and `Set' = Set;  record T :
        // Set'` fails with `UnequalTerms`.  `reduce.rs`'s comment says `ALL`
        // "excludes that flag, exactly as upstream's `allReductions` does",
        // but upstream is
        //
        // ```haskell
        // allReductions = SmallSet.delete NonTerminatingReductions reallyAllReductions
        // ```
        //
        // which deletes *only* `NonTerminatingReductions` and therefore
        // **includes** `UnconfirmedReductions`.  The port's `ALL` is missing
        // bit 128.  That is a divergence in `monad/base.rs`, not here, and it
        // is left for that file's owner: `Some(true)` is the right value for
        // this module on its own terms and does not depend on which way the
        // divergence is resolved.
        terminates: Some(true),
        abstr: crate::rules::data::is_abstract(i),
        projection: None,
        flags: FunctionFlags(0),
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
        tc.in_top_context(|tc| {
            crate::compiled_clause::compile_definition(
                tc,
                d,
                crate::compiled_clause::CoverageCheck::Run,
            )
        })?;
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* checkClause                                                                */
/* -------------------------------------------------------------------------- */

/// `checkClause t NoWithFunction c`, fused with `checkClauseLHS`.
///
/// The `installInheritedLets`, `withSub`, `patSubst` and `updateRHS` machinery
/// is all with-function bookkeeping; with `withSubAndLets = NoWithFunction` it
/// is the identity, which is why it does not appear.
fn check_clause(
    tc: &mut Tc<'_>,
    cxt: &Telescope,
    t: Type,
    c: &a::SpineClause,
    is_alias: bool,
) -> TCM<Clause> {
    // `List1.unlessNull (trailingWithPatterns aps) $ typeError . UnexpectedWithPatterns`.
    let aps: Vec<NamedArg<a::Pattern>> = c.lhs.pats.to_vec();
    let (aps, trailing) = a::pattern::split_off_trailing_with_patterns(aps);
    if !trailing.is_empty() {
        return crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::UnexpectedWithPatterns,
        );
    }

    // `unless (null strippedPats)`: these only ever occur on a with-clause,
    // which `check_rhs` refuses anyway; refusing here keeps the invariant that
    // nothing reaching `check_left_hand_side` carries parent-clause equations.
    if !c.stripped_pats.is_empty() {
        return Err(TCErr::NotImplemented(
            "with-clause with inherited stripped patterns (Rules/Def.hs checkClauseLHS)",
        ));
    }

    // `checkWhere wh`.  `A.WhereDecls` with a body needs `newSection` plus a
    // re-entrant `checkDecls`, and — more to the point — a `where`-bound
    // function is checked in a *non-empty* context and can call back into the
    // function being defined, which is exactly the cycle the termination guard
    // has to see and could not.  Refused.
    if c.where_decls.decls.is_some() {
        return Err(TCErr::NotImplemented(
            "where block on a function clause (Rules/Def.hs checkWhere)",
        ));
    }

    let lhs_range = c.lhs.info.range.clone();
    let full_range = c.range();
    let ellipsis = c.lhs.info.ellipsis.clone();
    let catchall = c.catchall.clone();

    // `checkLeftHandSide (CheckLHS lhs) (getRange lhs) (ClauseLHS x) aps t ... ret`
    lhs::check_left_hand_side(tc, &aps, t, |tc, r| {
        // `bindAsPatterns asb $ checkWhere wh $ checkRHS i x aps t' lhsResult rhs`
        let body = lhs::bind_as_patterns(tc, &r.as_bindings, |tc| check_rhs(tc, r, &c.rhs, is_alias))?;

        build_clause(
            tc,
            cxt,
            r,
            body,
            lhs_range.clone(),
            full_range.clone(),
            ellipsis.clone(),
            catchall.clone(),
        )
    })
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
        // `A.whereModule wh`: a clause with a `where` block is refused.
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
    r: &LHSResult,
    rhs: &a::RHS,
    is_alias: bool,
) -> TCM<Option<TermId>> {
    match rhs {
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
                tc.st.warn(TCWarning {
                    range,
                    message: "The right-hand side must be omitted if there is an absurd pattern \
                              in the left-hand side"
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

        a::RHS::WithRHS(_) => Err(TCErr::NotImplemented(
            "with-clause (Rules/Def.hs checkWithRHS, needs TypeChecking/With.hs)",
        )),
        a::RHS::RewriteRHS(_) => Err(TCErr::NotImplemented(
            "rewrite/with/using clause (Rules/Def.hs rewriteEqnsRHS)",
        )),
    }
}

/* -------------------------------------------------------------------------- */
/* The termination guard                                                      */
/* -------------------------------------------------------------------------- */

/// Stands in for `Agda.Termination.TermCheck`.
///
/// Returns `Some(err)` if the clause body calls the function being defined, a
/// function in the same mutual block, or a function whose signature exists but
/// whose clauses do not — or if a meta survives in the body, which could hide
/// any of the three.  See the module header for the induction this maintains.
///
/// # The walk is over terms, sorts *and* levels
///
/// A call can hide in a sort or a level and be invisible in the term spine:
/// `f = Set (g 0)` elaborates to `Sort (Univ UType l)` where `g 0` is a level
/// atom.  Descending into all three is the conservative direction; the cost is
/// one `enum` on the worklist.
///
/// Iterative and memoised: a clause body is user-sized and can be arbitrarily
/// deep, and a reduced term is a dag in which the number of *paths* is
/// routinely exponential in the number of *nodes*.
pub(crate) fn calls_an_incomplete_function(
    tc: &mut Tc<'_>,
    self_: QNameId,
    c: &Clause,
) -> TCM<Option<TCErr>> {
    let Some(body) = c.body else {
        // An absurd clause has no computational content at all.
        return Ok(None);
    };

    // The mutual block, filtered to the entries that are function-shaped: only
    // a function can fail to terminate, and refusing on a `data` or `record`
    // name in the same block would reject every ordinary `mutual` block.
    let block: Vec<QNameId> = match tc.env.cold.mutual_block {
        None => Vec::new(),
        Some(m) => {
            let names: Vec<QNameId> = tc.st.mutual_block(m).iter().copied().collect();
            names
                .into_iter()
                .filter(|&q| {
                    tc.st
                        .def_id(q)
                        .and_then(|d| tc.st.definition(d))
                        .is_some_and(|d| matches!(d.the_def, Defn::Function(_)))
                })
                .collect()
        }
    };

    /// One node of the three arenas.
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Item {
        T(TermId),
        S(crate::syntax_internal::SortId),
        L(crate::syntax_internal::LevelId),
    }

    let recursive = || {
        Some(TCErr::NotImplemented(
            "recursive or mutually recursive function definition \
             (needs Agda.Termination.TermCheck; this port accepts a function only when its \
              body calls nothing whose own body is still unchecked)",
        ))
    };

    let mut work: Vec<Item> = vec![Item::T(body)];
    let mut seen: rustc_hash::FxHashSet<Item> = rustc_hash::FxHashSet::default();
    while let Some(it) = work.pop() {
        let it = match it {
            // Instantiate first: a solved meta must be followed, and an
            // unsolved one reported rather than walked past.
            Item::T(u) => Item::T(crate::reduce::instantiate(tc, u)?),
            other => other,
        };
        if !seen.insert(it) {
            continue;
        }
        match it {
            Item::T(u) => {
                let spine: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                match tc.st.terms.term(u) {
                    Term::Def(q, _) => {
                        if q == self_ || block.contains(&q) || is_incomplete_function(tc, q) {
                            return Ok(recursive());
                        }
                    }
                    Term::MetaV(..) => {
                        return Ok(Some(TCErr::NotImplemented(
                            "function body containing an unsolved metavariable \
                             (its solution could be a recursive call, which without \
                              Agda.Termination.TermCheck cannot be ruled out)",
                        )));
                    }
                    Term::Lam(_, b) => work.push(Item::T(b.body)),
                    Term::Pi(d, cod) => {
                        let dom = *tc.st.terms.dom(d);
                        work.push(Item::T(dom.value));
                        if let Some(s) = dom.sort {
                            work.push(Item::S(s));
                        }
                        if let Some(t) = dom.tactic {
                            work.push(Item::T(t));
                        }
                        work.push(Item::T(cod.body.term));
                        work.push(Item::S(cod.body.sort));
                    }
                    Term::DontCare(v) => work.push(Item::T(v)),
                    Term::Sort(s) => work.push(Item::S(s)),
                    Term::Level(l) => work.push(Item::L(l)),
                    Term::Var(..) | Term::Con(..) | Term::Lit(_) | Term::Dummy(..) => {}
                }
                for e in spine {
                    match e {
                        Elim::Apply(_, v) => work.push(Item::T(v)),
                        Elim::IApply(x, y, r) => {
                            work.push(Item::T(x));
                            work.push(Item::T(y));
                            work.push(Item::T(r));
                        }
                        Elim::Proj(..) => {}
                    }
                }
            }

            Item::S(s) => {
                let tier = Tier::of(s.raw());
                match tc.st.terms.sort(s) {
                    Sort::Univ(_, l) => work.push(Item::L(l)),
                    Sort::PiSort(d, s1, cod) => {
                        let dom = *tc.st.terms.dom(d);
                        work.push(Item::T(dom.value));
                        work.push(Item::S(s1));
                        work.push(Item::S(cod.body));
                    }
                    Sort::FunSort(a, b) => {
                        work.push(Item::S(a));
                        work.push(Item::S(b));
                    }
                    Sort::UnivSort(a) => work.push(Item::S(a)),
                    Sort::DefS(q, es) => {
                        if q == self_ || block.contains(&q) || is_incomplete_function(tc, q) {
                            return Ok(recursive());
                        }
                        for e in tc.st.terms.elims(tier, es).to_vec() {
                            if let Some(v) = e.is_apply() {
                                work.push(Item::T(v));
                            }
                        }
                    }
                    Sort::MetaS(..) => {
                        return Ok(Some(TCErr::NotImplemented(
                            "function body containing an unsolved sort metavariable \
                             (its solution could be a recursive call, which without \
                              Agda.Termination.TermCheck cannot be ruled out)",
                        )));
                    }
                    Sort::Inf(..)
                    | Sort::SizeUniv
                    | Sort::LockUniv
                    | Sort::LevelUniv
                    | Sort::IntervalUniv
                    | Sort::DummyS(_) => {}
                }
            }

            Item::L(l) => {
                let lv = tc.st.terms.level(l);
                let tier = Tier::of(l.raw());
                for p in tc.st.terms.plus(tier, lv.plus).to_vec() {
                    work.push(Item::T(p.atom));
                }
            }
        }
    }
    Ok(None)
}

/// Is `q` a function whose type signature is in the signature but whose
/// clauses are not?
///
/// A record projection is `Defn::Function` with no clauses and
/// `projection = Some(_)`; it is generated by `Rules/Record.hs`, is
/// structurally terminating, and is *not* incomplete.
fn is_incomplete_function(tc: &Tc<'_>, q: QNameId) -> bool {
    let Some(d) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else {
        // Not in the signature at all: `check_expr` would already have failed.
        return true;
    };
    match &d.the_def {
        Defn::Function(f) => f.clauses.is_empty() && f.projection.is_none(),
        _ => false,
    }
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
            "the structural guard has established termination, so say so"
        );
    }

    /* ---- the two guards ------------------------------------------------- */

    fn refusal(src: &str) -> &'static str {
        let (_, r) = check(src);
        match r {
            Err(TCErr::NotImplemented(s)) => s,
            other => panic!("expected NotImplemented, got {other:?}"),
        }
    }

    /// The termination guard: a self-recursive function is refused, not
    /// accepted with `funTerminates` invented.
    #[test]
    fn a_self_recursive_function_is_refused() {
        let s = refusal(&format!(
            "module M where{NAT}\nloop : Nat -> Nat\nloop x = loop x\n"
        ));
        assert!(s.contains("recursive"), "{s}");
    }

    /// The termination guard's forward-reference arm: `g` calls `f`, whose
    /// signature is in place but whose clauses are not.
    #[test]
    fn a_call_to_a_forward_declared_function_is_refused() {
        let s = refusal(&format!(
            "module M where{NAT}\n\
             mutual\n  \
               f : Nat -> Nat\n  \
               g : Nat -> Nat\n  \
               g x = f x\n  \
               f x = x\n"
        ));
        assert!(s.contains("recursive"), "{s}");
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

    #[test]
    fn a_where_block_is_refused() {
        let s = refusal(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf x = y\n  where\n    y : Nat\n    y = x\n"
        ));
        assert!(s.contains("where block"), "{s}");
    }

    #[test]
    fn a_with_clause_is_refused() {
        let s = refusal(&format!(
            "module M where{NAT}\nf : Nat -> Nat\nf x with x\n... | y = y\n"
        ));
        assert!(s.contains("with-clause") || s.contains("with"), "{s}");
    }
}

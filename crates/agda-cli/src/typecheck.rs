//! The typecheck stage: `agda_tc`, driven over the scope checker's output.
//!
//! Upstream this is `Agda.Interaction.Imports.createInterface`'s second half —
//! `checkDecls` — which is `Agda.TypeChecking.Rules.Decl.checkDecl` over the
//! `TopLevelInfo`'s declarations.  **That is now literally what this module
//! does**: it calls [`agda_tc::rules::decl::check_decls`] and reports what
//! comes back.
//!
//! # This module used to have a declaration driver of its own
//!
//! It had a private `Driver` that walked `[A.Declaration]`, checked the
//! fragments `Rules/Term.hs` and `Rules/Application.hs` could support (type
//! signatures, and clauses whose left-hand side was nothing but variables),
//! and *counted* everything else as a "gap".  That was the right shape while
//! `Rules/Decl.hs` did not exist.  It is the wrong shape now, and it was
//! actively harmful: every improvement to `agda_tc::rules::decl` — the
//! `Rules/Data.hs` and `Rules/Record.hs` wiring, the `checkModality` fix that
//! closed `Fail/Issue5920a`/`b`, and now `mutualChecks` — was invisible from
//! the binary, because the binary never called it.  Two declaration drivers,
//! and the shipped one was the weaker.
//!
//! The difference in kind, not just in coverage: the old driver **skipped**
//! what it could not check and carried on; `rules::decl` **raises**
//! [`TCErr::NotImplemented`] instead.  So there is no "gap" bookkeeping here
//! any more.  A declaration is either checked or reported, and `check_decls`
//! stops at the first thing that is not checked — which is `mapM_ checkDecl`'s
//! own behaviour.
//!
//! # The contract: this stage still has no success arm
//!
//! Two outcomes, and only two:
//!
//! 1. `check_decls` raised a [`TypeError`] whose constructor is one this crate
//!    has vetted → [`Verdict::Error`], exit 42.
//! 2. Anything else — including `Ok(())` → [`Verdict::Unsupported`], exit 86.
//!
//! **There is still no `Ok` arm, and adding one is still not this change's
//! to make.**  An earlier revision of this module did have one, guarded by
//! "nothing was skipped"; a sweep of `~/agda/test/Fail` put **64 of the 1850
//! cases at exit 0** — `UnsolvedMetas`, `TerminationLambda`, `Negative1`,
//! `Negative4`, `NotStrictlyPositiveInMutual`, `MetaCannotDependOn` — every
//! one of them gated on a post-pass that a *declaration-level* guard
//! structurally cannot see.  It was deleted, not repaired.
//!
//! Of the six passes that measurement named, this wave closes three:
//!
//! | missing pass | the `errorWarnings` member it raises | state |
//! |---|---|---|
//! | `checkSolvedMetas` | `UnsolvedMetaVariables`, `UnsolvedInteractionMetas`, `UnsolvedConstraints` | **runs** (`decl::check_solved`, per declaration) |
//! | `Rules.Positivity` | `NotStrictlyPositive`, `RecursiveRecordNeedsInductivity` | **runs** (`decl::check_positivity`) |
//! | `Rules.Data`'s universe check | `ConstructorDoesNotFitInData` | **runs** (`rules::data::fits_in`) |
//! | `Termination.TermCheck` | `TerminationIssue` | **does not run**: needs `Rules/LHS.hs` |
//! | `Coverage` | `CoverageIssue` | **runs** (`agda_tc::compiled_clause::compile_clauses`, per function definition), but only *decides* for the fragment `Rules/LHS` elaborates; anything else is `NotImplemented`, exit 86 |
//! | `Rewriting.Confluence` | `RewriteNonConfluent` and four more | does not run |
//!
//! Three of six is not six.  `agda_tc::rules::data::warn_checks_not_run`
//! emits one warning per data and record type saying the termination checker
//! did not run, and [`Driverless::why`] repeats the count of those warnings in
//! the `unimplemented` line, so the reason the answer is 86 and not 0 is
//! visible rather than folklore.  The arm comes back when the bottom three
//! rows do — one row at a time, and with a sweep each time.

#![cfg(feature = "typecheck")]

use agda_syntax::abstract_syntax as a;
use agda_tc::monad::base::{Tc, TCErr, TCM};
use agda_tc::monad::state::TCState;

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// What checking a file came to.  See the module documentation.
pub enum Verdict {
    /// A real type error, with the name of the `TypeError` constructor and
    /// the message, ready to be rendered as `error: [Name]`.
    Error {
        name: &'static str,
        message: String,
        range: agda_syntax::position::Range,
    },
    /// Something was not checked.  One line of English for the
    /// `unimplemented` marker.
    Unsupported(String),
}

/// Check a scope-checked file.
///
/// `Imports.createInterface`'s `checkDecls`, and nothing else: no filtering,
/// no skipping, no pre-walk deciding what `agda_tc` is up to.  Deciding that
/// is `rules::decl`'s job and it does it by raising.
pub fn check(decls: &[a::Declaration]) -> Verdict {
    check_keeping_state(decls).0
}

/// As [`check`], but hands back the `TCState` it built.
///
/// `check` drops the state, which is right for the binary: a `Verdict` is all
/// the exit code needs.  `Cmd_load` and the interface writer need the
/// signature that was built, and rebuilding it by checking twice would be both
/// slow and a second chance to disagree with the first run.
///
/// **The verdict is still the verdict.**  A caller that gets an
/// `Unsupported` back must not read the returned state as "here is a checked
/// module" — `Ok(())` out of `check_decls` deliberately becomes `Unsupported`,
/// because termination and coverage do not run yet.  The state is the
/// *evidence*, not a licence.
pub fn check_keeping_state(decls: &[a::Declaration]) -> (Verdict, TCState) {
    let mut st = TCState::new();
    // `check_expr` recurses with the source text, and `agda-tc`'s guard is a
    // counter rather than a stack probe, so the budget has to be one the main
    // thread's stack can actually absorb.  8 MiB is the default main-thread
    // stack on Linux and 4096 is what `TCState::new` budgets against it.
    st.set_depth_limit(4096);
    let outcome: TCM<()> = {
        let mut tc = Tc::new(&mut st);
        agda_tc::rules::decl::check_decls(&mut tc, decls)
    };
    let v = verdict(&st, outcome, decls.len());
    (v, st)
}

/// Everything the `Unsupported` line says about a run that finished without
/// raising — kept as a named type so the "no success arm" reasoning has one
/// place to live.
struct Driverless {
    /// Metavariables still open at the end.  `decl::check_solved` rejects a
    /// *declaration* that leaves one behind, so this should be zero; if it is
    /// not, something created a meta outside any declaration.
    open_metas: usize,
    /// `warn_checks_not_run` warnings: one per data or record type whose
    /// termination check did not run.
    unrun_checks: usize,
    /// Declarations handed to `check_decls`.
    decls: usize,
}

impl Driverless {
    fn why(&self) -> String {
        let mut why = format!(
            "{} declaration(s) checked and nothing objected, but two of the \
             six post-passes `errorWarnings` covers are still missing",
            self.decls
        );
        if self.unrun_checks > 0 {
            why.push_str(&format!(
                "; the termination checker did not run for {} data/record \
                 type(s)",
                self.unrun_checks
            ));
        }
        if self.open_metas > 0 {
            why.push_str(&format!(
                "; {} metavariable(s) still open",
                self.open_metas
            ));
        }
        format!(
            "{why} (Termination/TermCheck.hs and Rewriting/Confluence.hs are \
             not ported, and each raises a member of errorWarnings; \
             Coverage.hs now runs, and a definition it could not decide has \
             already been reported as NotImplemented rather than reaching \
             here)"
        )
    }
}

fn verdict(st: &TCState, outcome: TCM<()>, n_decls: usize) -> Verdict {
    let err = match outcome {
        Ok(()) => {
            // No `Ok` arm; see the module documentation for the three passes
            // whose absence makes one unsound, and for the 64 `test/Fail`
            // cases that measured it.
            return Verdict::Unsupported(
                Driverless {
                    open_metas: st.open_metas().count(),
                    unrun_checks: st.warnings().len(),
                    decls: n_decls,
                }
                .why(),
            );
        }
        Err(e) => e,
    };

    // `GenericError` is deliberately *not* reportable.  It is `agda-tc`'s own
    // catch-all — its words: "the catch-all this wave uses for most of
    // upstream's ~290 constructors" — so it conflates a real type error with a
    // construct the rules have not been taught, and there is no way to tell
    // which from the outside.  Measured against the goldens: **no `.err` file
    // in all 1850 `test/Fail` cases contains `[GenericError]`**, so emitting
    // the tag is a guaranteed mismatch — and the three cases sampled by hand
    // (`IrrelevantVar`, `IrrelevantFamilyIndex`, `ExistentialsProjections`,
    // all of them "invalid dotted expression") were a missing feature, not the
    // error Agda reports, which for all three is `VariableIsIrrelevant`.  It
    // becomes `Unsupported` instead, which is what a catch-all is entitled to
    // conclude.
    //
    // For the same reason, a constructor whose name is not in [`NAMES`] is not
    // reported either: the name is recovered from `Debug`, so "not in the
    // table" means "this crate has not checked that the spelling is
    // upstream's", and printing an `ErrorName` that no golden contains is the
    // same mistake in a different place.
    if let TCErr::TypeError(data) = &err {
        if let Some(name) = type_error_name(&data.kind) {
            return Verdict::Error {
                name,
                message: type_error_message(&data.kind),
                range: st.side.range(data.range).clone(),
            };
        }
    }
    Verdict::Unsupported(unfinished(st, &err))
}

/// The `unimplemented` detail for a run that failed for a reason we cannot
/// attribute to the program.
fn unfinished(st: &TCState, e: &TCErr) -> String {
    let why = match e {
        TCErr::NotImplemented(s) => format!("{s} is not implemented"),
        TCErr::PatternErr(_) => "a constraint was never unblocked".to_owned(),
        TCErr::DepthExceeded(_) => "the recursion budget ran out".to_owned(),
        TCErr::TypeError(d) => format!(
            "reported {}, but it is not a verdict this build will stand behind \
             (the constructor is not in agda-cli's vetted table, so printing \
             its name would be a guess at the golden's tag)",
            // `constructor_head`, not `type_error_name`: the point of this
            // line is to say *which* constructor was refused, so that a sweep
            // can rank the refusals and the next variant to vet is a measured
            // choice rather than a guess.  `type_error_name` returns `None`
            // for exactly the constructors this arm reports, so it printed
            // "a type error" for every one of them and the line answered no
            // question at all.
            constructor_head(&d.kind),
        ),
        e => format!("{e:?}"),
    };
    let open = st.open_metas().count();
    if open > 0 {
        format!("{why}; {open} metavariable(s) still open (agda_tc::rules::decl)")
    } else {
        format!("{why} (agda_tc::rules::decl)")
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

/// The `TypeError` constructor's name, which is the tag `test/Fail`'s goldens
/// carry in `error: [...]`.
///
/// `None` when it is not a name this crate has vetted; the caller then
/// reports `Unsupported` rather than inventing a tag.
fn type_error_name(k: &agda_tc::monad::base::TypeError) -> Option<&'static str> {
    let head = constructor_head(k);
    NAMES.iter().copied().find(|n| **n == *head)
}

/// The `TypeError` constructor's spelling, vetted or not.
///
/// `Debug` derives the constructor name, and the port keeps the Haskell
/// spelling, so the leading identifier is the upstream constructor.  The leak
/// is that it is not `&'static`, which is what [`NAMES`] is for.
///
/// Outside [`type_error_name`] this is only used in the exit-86
/// `unimplemented` line, which is this port's own diagnostic channel and is
/// not compared against any golden, so an unvetted spelling is safe there in
/// a way it is not in `error: [...]`.
fn constructor_head(k: &agda_tc::monad::base::TypeError) -> String {
    let s = format!("{k:?}");
    s.split(['(', ' ', '{']).next().unwrap_or("").to_owned()
}

/// The `TypeError` constructors this crate is willing to print, spelled as
/// the goldens spell them.
///
/// A table rather than a `match` for two reasons: a constructor added to
/// `agda-tc` does not break the build of a crate whose author cannot edit
/// it, and a constructor *removed* from this list stops being printed rather
/// than being printed wrongly.  `GenericError` is deliberately absent — see
/// [`verdict`].
///
/// `UnsolvedMetas` and `UnsolvedConstraints` are also deliberately absent,
/// and for a *different* reason: `decl::check_solved` raises them at the end
/// of every declaration where upstream reports them once at the end of the
/// module, so the port raises them strictly more often than `agda` does.
/// That is the safe direction for a verdict but the wrong one for a *tag*,
/// so they stay `Unsupported` until the reporting is module-scoped.
const NAMES: &[&str] = &[
    "ShouldBePi",
    "ShouldBeASort",
    "ShouldBeRecordType",
    "UnequalTerms",
    // The `FailAsTypes` half of upstream's `ConversionError_`, split out in
    // `agda_tc::conversion::fail_conversion`.  `test/Fail` has 148 goldens
    // naming it against 162 naming `UnequalTerms`, and they were all one
    // constructor here, so half of every conversion failure was mislabelled.
    "UnequalTypes",
    "UnequalSorts",
    "UnequalLevel",
    "UnequalRelevance",
    "UnequalQuantity",
    "UnequalCohesion",
    "UnequalHiding",
    "NotAValidLetBinding",
    "NotInScope",
    "NoSuchModule",
    "AmbiguousName",
    "VariableIsIrrelevant",
    "VariableIsErased",
    "WrongHidingInApplication",
    "WrongHidingInLambda",
    "WrongHidingInLHS",
    "WrongNamedArgument",
    "SortOfSplitVarError",
    "SplitError",
    "MetaCannotDependOn",
    "MetaOccursInItself",
    "MetaIrrelevantSolution",
    "InstanceNoCandidate",
    "FunctionTypeInSizeUniv",
    "InvalidTypeSort",
    "CannotEliminateWithPattern",
    "DoesNotConstructAnElementOf",
    "ShouldBeEmpty",
    "AbstractConstructorNotInScope",
    "NotAnExpression",
    "NotAProperTerm",
    "SetOmegaNotValidType",
    // `Irrelevance.hs`'s `usableMod`.  A real `TypeError` upstream, and the tag
    // `Fail/Issue5920a`/`b` and the rest of the modality goldens carry.
    "UnusableAtModality",
    // `mutualChecks`.  Both are `errorWarnings` members upstream, so `agda`
    // exits 42 on them and the goldens carry these exact tags.
    "NotStrictlyPositive",
    "RecursiveRecordNeedsInductivity",
    // `compileClauses`' call to `Coverage.hs`, ported in
    // `agda_tc::coverage` and wired in
    // `agda_tc::compiled_clause::compile_clauses`.  Also an `errorWarnings`
    // member, so `agda` exits 42 on it; 14 `test/Fail` goldens carry
    // `[CoverageIssue]` (17 occurrences).  Raised only for
    // `Coverage::Incomplete`; `Coverage::CannotDecide` stays exit 86.
    "CoverageIssue",
    // `Rules/Term.hs`'s modality guards, ported in `rules/modality.rs`:
    // `checkVariableModality`, `checkDefinitionModality` and
    // `lambdaModalityCheck`.  Each was a `GenericError` carrying upstream's
    // message text and is now upstream's own constructor.  The goldens for
    // these are `[VariableIsIrrelevant]` (19 in `test/Fail`),
    // `[VariableIsErased]` (24) and `[DefinitionIsErased]` (30).
    "VariableIsIrrelevant",
    "VariableIsErased",
    "VariableIsOfUnusableCohesion",
    "VariableIsOfUnusablePolarity",
    "DefinitionIsIrrelevant",
    "DefinitionIsErased",
    "ProjectionIsIrrelevant",
    "WrongIrrelevanceInLambda",
    "WrongQuantityInLambda",
    "WrongCohesionInLambda",
    "WrongPolarityInLambda",
    // `Rules/Data.hs`'s `bindParameters`, `checkDataSort`,
    // `checkDataTargetSort` and `fitSort`.  `ConstructorDoesNotFitInData` is
    // an `errorWarnings` member (`Interaction/Options/Warnings.hs:174`), the
    // rest are ordinary `TypeError`s.
    "UnexpectedParameter",
    "NoParameterOfName",
    "UnexpectedModalityAnnotationInParameter",
    "ExpectedBindingForParameter",
    "UnexpectedTypeSignatureForParameter",
    "SortDoesNotAdmitDataDefinitions",
    "SortCannotDependOnItsIndex",
    "ConstructorDoesNotFitInData",
    // `Rules/Decl.hs`: `A.Field{} -> typeError FieldOutsideRecord`.
    "FieldOutsideRecord",
    // `Rules/Def.hs`'s `checkClause` and `checkRHS`.  Both were
    // `GenericError`s, so both exited 86 while rejecting for the golden's own
    // reason; `rules/def.rs`'s module documentation asked for exactly this.
    "AbsentRHSRequiresAbsurdPattern",
    "UnexpectedWithPatterns",
];

/// The body under the `error: [Name]` header.
///
/// Always empty, and deliberately: none of the constructors in [`NAMES`] has
/// a `Pretty` instance in this port, and printing the `Debug` form would not
/// be Agda's wording — it would corrupt exactly the stdout comparison the
/// header exists to make possible.  The tag carries the information until the
/// printers land.  Same reasoning as `crate::pipeline`'s note on `ScopeError`
/// bodies; kept as a function so that adding one printer is a one-line change
/// here rather than a change at the call site.
fn type_error_message(_k: &agda_tc::monad::base::TypeError) -> String {
    String::new()
}

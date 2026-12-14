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
//! # The contract: a success arm that has to be earned, row by row
//!
//! Three outcomes:
//!
//! 1. `check_decls` raised a [`TypeError`] whose constructor is one this crate
//!    has vetted → [`Verdict::Error`], exit 42.
//! 2. `check_decls` returned `Ok(())` **and** [`audit::audit`] certified all
//!    six post-passes → [`Verdict::Checked`], exit 0.
//! 3. Anything else → [`Verdict::Unsupported`], exit 86.
//!
//! ## Why arm 2 is not the arm that was deleted
//!
//! An earlier revision of this module had a success arm guarded by "nothing
//! was skipped"; a sweep of `~/agda/test/Fail` put **64 of the 1850 cases at
//! exit 0** — `UnsolvedMetas`, `TerminationLambda`, `Negative1`, `Negative4`,
//! `NotStrictlyPositiveInMutual`, `MetaCannotDependOn` — every one of them
//! gated on a post-pass that a *declaration-level* guard structurally cannot
//! see.  It was deleted, not repaired.
//!
//! The difference is the direction of the evidence.  That arm asked whether
//! anything had **objected**; this one asks each of the six passes for
//! **positive evidence that its obligation is discharged**, and the answer has
//! to be one of exactly two things:
//!
//! * `Ran` — the pass ran and left its own footprint in the `TCState`
//!   (`recMutual` from `setMutual`, `funCompiled` from `compile_clauses`,
//!   `Clause::recursive` from the size-change analysis).
//! * `Vacuous` — **this module** re-derived, from the signature in front of
//!   it, that the pass had nothing to do: the call graph is acyclic, or there
//!   is no rewrite rule.  It does not ask `rules::def`'s guards whether they
//!   are happy; an audit that consults the thing it is auditing is not an
//!   audit.
//!
//! ## What this file does *not* certify
//!
//! Six post-passes are six post-passes, and a module can be wrong for reasons
//! that are none of them.  `pipeline::certifiable` carries the front-end half
//! — imports, pragmas, `abstract`, `open`, the module name, attributes — and
//! the sweep that made each of those necessary is documented there.  Exit 0
//! needs both halves.  The two are deliberately not merged: this one is
//! handed `[A.Declaration]` and a `TCState` and cannot see a pragma, and that
//! one is handed concrete syntax and cannot see a call graph.
//!
//! And the arm is unrepresentable without them.  [`Verdict::Checked`] carries
//! an [`audit::Certificate`] whose only field is private to `mod audit`, so
//! **no code in this module can build one**; the sole constructor is
//! [`audit::Ledger::certify`], which destructures its six rows exhaustively
//! under `#[deny(unused_variables)]` and returns `Err` unless every one is
//! `Ok`.  Adding a seventh pass to the ledger without certifying it is a
//! compile error, not a silent accept.
//!
//! ## Where the six stand
//!
//! | pass | the `errorWarnings` member it raises | how it is discharged today |
//! |---|---|---|
//! | `checkSolvedMetas` | `UnsolvedMetaVariables`, `UnsolvedInteractionMetas`, `UnsolvedConstraints` | **`Ran`** — re-derived here: every meta `InstV`, no live constraint |
//! | `Rules.Positivity` | `NotStrictlyPositive`, `RecursiveRecordNeedsInductivity` | **`Ran`** — `decl::check_positivity`, evidenced by `dataMutual`/`recMutual` |
//! | `Rules.Data`'s `fitsIn` | `ConstructorDoesNotFitInData` | **`Ran`** — the weakest row; see [`audit`]'s note |
//! | `Termination.TermCheck` | `TerminationIssue` | **`Ran`** — `agda_tc::rules::decl::check_termination`, per mutual block. This row was `Vacuous` when the ledger was written, discharged by proving the call graph acyclic; `TermCheck.hs` landed afterwards and the row flipped **without this arm being touched**, which is the property the ledger was built for |
//! | `Coverage` | `CoverageIssue` | **`Ran`** — `compiled_clause::compile_clauses`, evidenced by `funCompiled` |
//! | `Rewriting.Confluence` | `RewriteNonConfluent` and four more | **`Vacuous`** — the signature has no rewrite rule |
//!
//! One of the six is still `Vacuous`, and it is the cheap one: `--rewriting`
//! is the only way to put a rewrite rule in the signature. The other five
//! genuinely run.
//!
//! **But `Ran` is not the same as "decided everything".** Coverage and
//! termination each decide only for the fragment they can see and answer
//! `NotImplemented` (exit 86) otherwise, so a module that certifies is one
//! where every pass had something to say and said it — not one where the
//! passes were silent. That distinction is the whole point of `Ran` versus
//! an absence of objections.

#![cfg(feature = "typecheck")]

use agda_syntax::abstract_syntax as a;
use agda_tc::monad::base::{Tc, TCErr, TCM};
use agda_tc::error_names::type_error_name;
use agda_tc::monad::options::PragmaOptions;
use agda_tc::monad::state::TCState;

/* -------------------------------------------------------------------------- */
/* The options, from the driver's record to the type checker's                */
/* -------------------------------------------------------------------------- */

/// `agda-driver`'s `PragmaOptions` projected onto `agda-tc`'s.
///
/// This is the join in the wire that runs from the command line and the file's
/// `{-# OPTIONS #-}` header to `TCState::set_pragma_options`, and this crate is
/// where it has to live: `agda-driver` depends on `agda-tc`, so `agda-tc`
/// cannot name the driver's record and the driver has no reason to know about
/// the type checker's. See `agda_tc::monad::options`' deviation note.
///
/// Every line is `field: <the driver accessor of the same name>`, and the
/// accessors are `collapseDefault . _optX` — *not* the raw `WithDefault`, so
/// `impliedPragmaOptions` (`--cubical` implies `--without-K`, `--erasure`
/// implies `--erased-matches`, …) has already been applied by
/// `checkPragmaOptions` by the time this runs. `opt_import_sorts` is the one
/// accessor that is not a plain collapse (`&& opt_load_primitives`), so the
/// raw field and `opt_load_primitives` are read separately instead.
#[cfg(feature = "pragma-options")]
#[must_use]
pub fn tc_pragma_options(
    o: &agda_driver::interaction::options::PragmaOptions,
) -> PragmaOptions {
    PragmaOptions {
        prop: o.opt_prop(),
        two_level: o.opt_two_level(),
        universe_check: o.opt_universe_check(),
        omega_in_omega: o.opt_omega_in_omega(),
        cumulativity: o.opt_cumulativity(),
        level_universe: o.opt_level_universe(),
        universe_polymorphism: o.opt_universe_polymorphism(),
        pattern_matching: o.opt_pattern_matching(),
        copatterns: o.opt_copatterns(),
        forcing: o.opt_forcing(),
        irrelevance: o.opt_irrelevance(),
        allow_unsolved: o.opt_allow_unsolved(),
        allow_incomplete_matches: o.opt_allow_incomplete_match(),
        positivity_check: o.opt_positivity_check(),
        termination_check: o.opt_termination_check(),
        sized_types: o.opt_sized_types(),
        irrelevant_projections: o.opt_irrelevant_projections(),
        guardedness: o.opt_guardedness(),
        guardedness_off: matches!(
            o.guardedness,
            agda_driver::interaction::options::with_default::WithDefault::Value(false)
        ),
        termination_depth: o.opt_termination_depth(),
        without_k: o.opt_without_k(),
        safe: o.opt_safe(),
        allow_exec: o.opt_allow_exec(),
        cubical_compatible: o.opt_cubical_compatible(),
        // `agda-driver`'s `Cubical` is still a stand-in for
        // `agda_syntax::common::Cubical` (its `types.rs` deviation note says
        // so); the two have the same three variants, so this is a rename.
        // Unlike `CutOff`, repointing it would change the type of an inherent
        // `option_string` method, which is a separate change.
        cubical: o.opt_cubical().map(|c| {
            use agda_driver::interaction::options::Cubical as D;
            use agda_syntax::common::Cubical as S;
            match c {
                D::CWithoutGlue => S::CWithoutGlue,
                D::CErased => S::CErased,
                D::CFull => S::CFull,
            }
        }),
        guarded: o.opt_guarded(),
        first_order: o.opt_first_order(),
        double_check: o.opt_double_check(),
        rewriting: o.opt_rewriting(),
        occurrence_analysis: o.opt_occurrence(),
        infer_absurd_clauses: o.opt_infer_absurd_clauses(),
        auto_inline: o.opt_auto_inline(),
        eta: o.opt_eta(),
        // `--[no-]projection-like`, read by `make_projection`.
        projection_like: o.opt_projection_like(),
        backtracking_instances: o.opt_backtracking_instances(),
        qualified_instances: o.opt_qualified_instances(),
        experimental_lazy_instances: o.experimental_lazy_instances.collapse(),
        import_sorts: o.import_sorts.collapse(),
        load_primitives: o.opt_load_primitives(),
        confluence_check: o.opt_confluence_check().map(|c| {
            use agda_driver::interaction::options::ConfluenceCheck as D;
            use agda_tc::monad::options::ConfluenceCheck as T;
            match c {
                D::LocalConfluenceCheck => T::LocalConfluenceCheck,
                D::GlobalConfluenceCheck => T::GlobalConfluenceCheck,
            }
        }),
        // Upstream's are `Int`s.  A depth below zero behaves as zero (the
        // readers test `d > maxDepth` on a `d` that starts at one, and
        // `depth > maxDepth` on a `depth` that is never negative), and the
        // flag parser admits only a natural number of fuel.
        instance_search_depth: u32::try_from(o.opt_instance_search_depth().max(0)).unwrap_or(u32::MAX),
        inversion_max_depth: u32::try_from(o.opt_inversion_max_depth().max(0)).unwrap_or(u32::MAX),
        syntactic_equality: o
            .opt_syntactic_equality()
            .map(|n| u32::try_from(n.max(0)).unwrap_or(u32::MAX)),
        injective_type_constructors: o.opt_injective_type_constructors(),
        require_unique_meta_solutions: o.opt_require_unique_meta_solutions(),
        // Set from the final verbosity by `crate::pragma::read`'s callers
        // (`FileOptions::crash_when`), which see the command line's `-v`s
        // too; this record's own `verbose` trie does not have them.
        crash_proj_like: false,
        crash_iapply_confluence: false,
        use_unicode: o.use_unicode.collapse()
            == agda_driver::interaction::options::types::UnicodeOrAscii::UnicodeOk,
    }
}

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// What checking a file came to.  See the module documentation.
pub enum Verdict {
    /// The module checks, and every post-pass `errorWarnings` covers has been
    /// discharged.  Exit 0.
    ///
    /// The payload is the proof obligation: an [`audit::Certificate`] can only
    /// be made by [`audit::Ledger::certify`], so this variant cannot be
    /// constructed — here or anywhere else — without one.
    Checked(audit::Certificate),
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
    /// **[`AuditMode::Interaction`] only.**  Every declaration was checked and
    /// every post-pass row other than `checkSolvedMetas` is discharged, but
    /// the module still has unsolved interaction points or metavariables.
    ///
    /// This is upstream's `Cmd_load` on a file with holes: `typeCheckMain`
    /// returns, the unsolved metas become `UnsolvedInteractionMetas` /
    /// `UnsolvedMetaVariables` *warnings*, and `cmd_load'`'s continuation
    /// (`Cmd_metas`) lists them as goals.  It is **not** a success: the batch
    /// driver raises those same warnings (`Main.hs`'s `raiseNonFatalErrors`)
    /// and exits 42, and nothing that consumes this variant may write an
    /// interface or report `"Checked"`.  The certificate is carried because it
    /// is the evidence that the goal list is *complete*: every declaration was
    /// reached, so no hole is missing from it (the argument
    /// `crate::interaction`'s module docs make against a goal list drawn from
    /// a check that stopped early).
    Goals(audit::Certificate),
}

/// Which driver the post-pass audit answers to.
///
/// The two differ in exactly one row.  `Main.hs` ends a batch run in
/// `raiseNonFatalErrors`, so an unsolved meta is fatal; `cmd_load'` for
/// `Cmd_load` ends in `Cmd_metas` instead, so the same metas are *goals*.
/// Every other row — positivity, termination, coverage, `fitsIn`, confluence
/// — is an `errorWarnings` member either way and is audited identically.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AuditMode {
    Batch,
    Interaction,
}

/// The verdict a **validated** interface image licenses.
///
/// The single door between `crate::iface` and the certificate.  `mod audit`
/// stays private, so this is the only way anything outside this file can
/// produce a [`Verdict::Checked`] without running a check — and it can only do
/// so by handing over an `agda_tc::serialise::CertificateRecord`, which
/// `decode_module` alone can mint and only after the format id, the shape hash
/// and every section checksum have passed.  See
/// [`audit::Certificate::replayed`] for the full argument and for what is
/// still trusted.
///
/// **This function checks nothing about freshness.**  The source hash, the
/// option fingerprint and the cone are the caller's job, because they are
/// facts about the world and not about the file; `crate::iface::load` is where
/// they live, and it is the only caller.
pub fn verdict_from_interface(rec: &agda_tc::serialise::CertificateRecord) -> Verdict {
    Verdict::Checked(audit::Certificate::replayed(rec))
}

/// Check a scope-checked file.
///
/// `Imports.createInterface`'s `checkDecls`, and nothing else: no filtering,
/// no skipping, no pre-walk deciding what `agda_tc` is up to.  Deciding that
/// is `rules::decl`'s job and it does it by raising.
///
/// The pipeline calls [`check_cone`] instead, which is this with the import
/// cone in front of it; this is kept because it is the single-module entry
/// point the interface writer and `Cmd_load` are written against, and because
/// `check_cone(&[], decls)` is not quite it (the cone note on the end of the
/// `Unsupported` line would be missing here and present there for the same
/// input, which is a difference a golden could see).
#[allow(dead_code)]
pub fn check(decls: &[a::Declaration]) -> Verdict {
    check_keeping_state(decls, PragmaOptions::default()).0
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
#[allow(dead_code)] // The interface writer's entry point; see `check`.
pub fn check_keeping_state(
    decls: &[a::Declaration],
    opts: PragmaOptions,
) -> (Verdict, TCState) {
    let mut st = TCState::new();
    st.set_pragma_options(opts);
    agda_tc::opacity::register_opaque_blocks(&mut st, decls);
    let outcome: TCM<()> = {
        let mut tc = Tc::new(&mut st);
        agda_tc::rules::decl::check_decls(&mut tc, decls)
    };
    let v = verdict(&mut st, outcome, decls.len(), opts);
    (v, st)
}

/* -------------------------------------------------------------------------- */
/* The import cone                                                            */
/* -------------------------------------------------------------------------- */

/// What checking one imported module came to.
///
/// Deliberately **not** a `Verdict`, and deliberately with no "certified" arm.
/// See [`check_cone`].
struct ConeEntry {
    /// The module name as the `import` spelled it.
    name: String,
    /// Why the first declaration this build could not check was refused.
    /// `Some` means the signature this module contributed is *incomplete* as
    /// well as uncertified: some of its names still have no `Definition` and
    /// will raise `NoSuchName` in the importer.
    incomplete: Option<String>,
    /// `incomplete`'s first failure was a type error (`TCErr::TypeError`)
    /// rather than a declaration this build could not check.  See
    /// [`verdict_in_cone`]: when it is the *first* hole of the cone it is the
    /// one hole that leaves an importer's rejection trustworthy.
    incomplete_rejected: bool,
    /// [`Seed::first_failure_error`]: the import's own error, named.
    incomplete_error: Option<(&'static str, String, agda_syntax::position::Range)>,
    /// How many of its declarations were rolled back.
    skipped: usize,
    /// `Definition`s the module put in the shared signature.
    definitions: usize,
    /// [`crate::imports::Imported::refusal`], carried through so that
    /// [`verdict_in_cone`] can revoke the certificate for it.
    ///
    /// The type-checking half of "this module is sound" is `incomplete` above;
    /// this is the front-end half, and a certificate needs both to be clear
    /// for every module in the cone.  `check_cone_keeping_state` adds one more
    /// reason of its own after the whole cone is in; see [`ConeEntry::metas`].
    refusal: Option<String>,
    /// [`crate::imports::Imported::incompatibility`].
    incompatibility: Option<(Option<String>, String)>,
    /// [`crate::imports::Imported::import_range`]: where an error this
    /// import raises at its importer is reported.
    import_range: agda_syntax::position::Range,
    /// The module is one of the distribution's own (`lib/prim`,
    /// `isBuiltinModule`).
    builtin: bool,
    /// The metavariables this module's `seed_decls` created: `meta_count()`
    /// before it, to `meta_count()` after it.
    ///
    /// Read once, at the end of [`check_cone_keeping_state`], to decide
    /// whether an importer's `--allow-unsolved-metas` is about to excuse a
    /// meta of *this* module's — which upstream's per-module `checkSolvedMetas`
    /// would have reported.  It has to be a range recorded now and consulted
    /// then, rather than a count taken in the loop: a meta this module opened
    /// can be solved by a *later* module or by the importing file, and one
    /// that is solved is not a hole.
    metas: std::ops::Range<usize>,
    /// The sink positions of the warnings this module raised (`reportWarningsForModule`
    /// prints them as the module finishes).
    warnings: std::ops::Range<usize>,
}

/// What [`seed_decls`] accumulated over one module.
#[derive(Default)]
struct Seed {
    first_failure: Option<String>,
    /// Whether `first_failure` was a `TCErr::TypeError` -- a rejection, not a
    /// declaration this build could not check.  Read by [`verdict_in_cone`].
    first_failure_rejected: bool,
    /// `first_failure` as the error upstream reports, when it is a type
    /// error with a vetted name: `getInterface` raises the import's own error
    /// and stops there (`Interaction/Imports.hs`), so when this module is the
    /// cone's first hole this is the run's verdict ([`verdict_in_cone`]).
    /// Taken before the rollback, while the range is in the side table.
    first_failure_error: Option<(&'static str, String, agda_syntax::position::Range)>,
    skipped: usize,
}

impl Seed {
    /// Record `e` as this module's failure if it is the first.
    fn fail(&mut self, st: &TCState, e: &TCErr) {
        if self.first_failure.is_some() {
            return;
        }
        self.first_failure = Some(cone_why(e));
        self.first_failure_rejected = matches!(e, TCErr::TypeError(_));
        self.first_failure_error = match e {
            // The unsolved-state errors are reported at the end of the
            // module upstream, after any later hard error, and their tag
            // depends on the whole module's leftovers ([`audit::unsolved_tag`]),
            // so they are not named here.
            TCErr::TypeError(d)
                if !matches!(
                    d.kind,
                    agda_tc::monad::base::TypeError::UnsolvedConstraints(_)
                        | agda_tc::monad::base::TypeError::UnsolvedMetas(_)
                ) =>
            {
                type_error_name(&d.kind).map(|name| {
                    (name, type_error_message(&d.kind), error_range(st, d))
                })
            }
            _ => None,
        };
    }
}

/// Elaborate an imported module's declarations into `st`, **recovering from a
/// declaration this build cannot check instead of stopping at it**.
///
/// # Why this is not `check_decls`
///
/// `check_decls` is `mapM_ checkDecl`: it stops at the first raise, which is
/// upstream's behaviour and is right for the file being checked.  It is wrong
/// for an *import*, because this build's coverage is partial in a way
/// upstream's is not.  Measured: with `check_decls` driving the cone,
/// `Agda.Primitive` stops at its first `{-# BUILTIN #-}` pragma
/// (`Rules/Decl.hs checkPragma`, unported) and contributes **zero**
/// definitions, so `Level`, `lzero`, `lsuc` and `_⊔_` are all still missing
/// and every one of the ~500 blocked files is blocked in exactly the same
/// place, one message later.  A cone driver that gives up on a module the
/// moment it meets an unported pragma is not a cone driver.
///
/// # Why skipping is not an accept
///
/// Because nothing here can accept anything.  What a skip does is leave a
/// *hole*: a name with a scope entry and no `Definition`, which is the
/// condition that raises `NoSuchName`.  So the failure mode of skipping too
/// much is the importing file failing to check — the same failure it has
/// today, not a new success.  [`ConeEntry::incomplete`] records that it
/// happened and [`check_cone`] puts it in the `unimplemented` line, so the
/// next census ranks the *pass* that was missing rather than the name that
/// went with it.
///
/// # Rollback, not truncation
///
/// A declaration that raises half-way has already added a `Definition` with a
/// type and no body, opened metas and posted constraints.  Keeping those is
/// how a partial definition becomes a wrong reduction, so each declaration
/// runs under a [`TCState::undo_mark`] and a raise rolls it back whole.  The
/// mark is per declaration, so the journal is committed and cleared between
/// them rather than growing over the module.
///
/// # The only structure this walks
///
/// `ScopedDecl` and a `Section` with an empty telescope, and nothing else.
/// Those are the two constructs `rules::decl::check_decl` handles by calling
/// `check_decls` on their contents and doing nothing else, so descending into
/// them is behaviour-preserving by inspection.  Everything else — including a
/// `Mutual` block, which has to stay atomic because `mutualChecks` is defined
/// over the whole block — is handed to `check_decl` unchanged.  **This is not
/// a second declaration driver** (see the module header on why there must not
/// be one): it decides nothing about any declaration, it only decides where a
/// retry boundary is.  A `Section` *with* a telescope is left whole and will
/// raise, because `check_section` refuses a parameterised module.
///
/// The walk is **iterative**, for the same reason `rules::decl::check_decls`
/// is: `ScopedDecl` and `Section` nest with the source text, which is
/// user-controlled depth, and the port bans unbounded recursion over that.
/// The stack holds *slices*, and each entry is the tail of a run still to be
/// visited, so the declarations are seen in source order — which they have to
/// be, because a module's later definitions depend on its earlier ones.
fn seed_decls(st: &mut TCState, ds: &[a::Declaration], seed: &mut Seed) {
    // Each entry is a run of declarations still to visit, with the module its
    // declarations are checked in; the top of the stack is the innermost one.
    //
    // The module is `checkSection`'s `withCurrentModule m cont`
    // (`Rules/Decl.hs`, `checkSection`), which this walk skips by descending
    // into a parameterless `Section` instead of handing it to `check_decl`.
    // Without it every imported declaration was checked with no current
    // module (upstream's initial `noModuleName`), while the main module's own
    // were checked inside their section: `isAccessibleDef`'s
    // ``current `isLeChildModuleOf` modname`` then failed for an imported
    // module's *own* abstract definitions.  `pointed-sip⁻-refl` in
    // `Cubical.Structures.Pointed`, which unfolds `pointed-sip⁻` inside the
    // same `abstract` block, checked when that module was the one named on
    // the command line and was skipped with UnequalTerms when it was
    // imported.  Upstream checks both through the same `checkDecls` in a
    // fresh state (`Interaction/Imports.hs`, `createInterface`), so a verdict
    // cannot depend on which of the two it is.
    let mut stack: Vec<(&[a::Declaration], Option<agda_tc::monad::base::ModuleId>)> =
        vec![(ds, None)];
    while let Some((run, cur)) = stack.pop() {
        let Some((d, rest)) = run.split_first() else {
            continue;
        };
        // What is left of this run is resumed after whatever `d` pushes.
        if !rest.is_empty() {
            stack.push((rest, cur));
        }
        match d {
            // `checkDecl (A.ScopedDecl scope ds)`'s `setScope scope`, which
            // persists, exactly as it does when `check_decl` runs it.
            a::Declaration::ScopedDecl(s) => {
                st.install_scope(&s.scope);
                stack.push((s.decls.as_slice(), cur));
            }
            a::Declaration::Section(s) if s.telescope.telescope.is_empty() => {
                // `checkSection`'s `addSection m` (`Rules/Decl.hs`), which the
                // walk skipped by descending: a parameterless imported module
                // had no section, so an application of it read
                // `lookupSection`'s EmptyTel *by accident*
                // (`module Helpers = HCompU.Helpers` in
                // `Agda.Builtin.Cubical.Equiv`).  The walk is only ever in the
                // top context here, under parameterless sections, so the
                // section is the empty telescope, as upstream records it.
                let m = st.side.intern_module(s.name.clone());
                let mark = st.undo_mark();
                let r = {
                    let mut tc = Tc::new(st);
                    in_module(&mut tc, cur, |tc| {
                        agda_tc::rules::decl::add_section_for(tc, s.name.clone())
                    })
                };
                match r {
                    Ok(()) => st.commit(mark),
                    Err(e) => {
                        seed.fail(st, &e);
                        st.rollback(mark);
                        seed.skipped += 1;
                    }
                }
                // `withCurrentModule m cont`.
                stack.push((&s.decls, Some(m)));
            }
            d => seed_one(st, cur, d, seed),
        }
    }
}

/// `withCurrentModule m` when the walk is inside a section, and nothing at
/// the top of a module's declaration list (above its own `Section`).
fn in_module<R>(
    tc: &mut Tc<'_>,
    cur: Option<agda_tc::monad::base::ModuleId>,
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    match cur {
        Some(m) => agda_tc::rules::decl::with_current_module(tc, m, k),
        None => k(tc),
    }
}

/// One declaration of an imported module, under an undo mark, checked in the
/// module `cur` (see [`seed_decls`]).
fn seed_one(
    st: &mut TCState,
    cur: Option<agda_tc::monad::base::ModuleId>,
    d: &a::Declaration,
    seed: &mut Seed,
) {
    // A scratch-reclamation point, as between the declarations of
    // `rules::decl::check_decls`: an imported module's declarations are
    // checked here one by one, and without it the scratch of the whole cone
    // stayed live (4.4M nodes on `Cubical.Foundations.Equiv`).  After a
    // rollback too: what the failed declaration added is gone, and
    // `promote_since` promotes the monotone tables (context cells) it left.
    let smark = st.terms.scratch_mark();
    let rmark = st.reclaim_watermark();
    let mark = st.undo_mark();
    let census = agda_tc::promote_state::census_on()
        .then(|| (st.terms.scratch_nodes_hw(), st.meta_count()));
    let outcome: TCM<()> = {
        let mut tc = Tc::new(st);
        in_module(&mut tc, cur, |tc| agda_tc::rules::decl::check_decl(tc, d))
    };
    if let Some(before) = census {
        agda_tc::promote_state::decl_census(st, before, d, outcome.is_ok());
    }
    // `RAGDA_META_DEBUG`: an imported declaration that checked but left a
    // metavariable open, by line, so a cone-wide "N still unsolved" can be
    // traced to the declaration that made it.
    if outcome.is_ok() && std::env::var_os("RAGDA_META_DEBUG").is_some() {
        if let Some((_, m0)) = census {
            if audit::any_open_meta_in(st, m0..st.meta_count()) {
                use agda_syntax::position::HasRange;
                let start = match d {
                    a::Declaration::Mutual(mb) => {
                        mb.decls.iter().find_map(|x| x.range().start())
                    }
                    _ => d.range().start(),
                };
                eprintln!(
                    "METADEBUG decl at {:?} left open metas in {}..{}",
                    start,
                    m0,
                    st.meta_count()
                );
            }
        }
    }
    match outcome {
        Ok(()) => st.commit(mark),
        Err(e) => {
            // `RAGDA_CONE_DEBUG`: which imported declaration was skipped, and
            // why.  A `Mutual` block has no range of its own, so the
            // declaration's syntax (truncated) follows; its `line:` fields
            // locate it.
            if std::env::var_os("RAGDA_CONE_DEBUG").is_some() {
                use agda_syntax::position::HasRange;
                let syn: String = format!("{d:?}").chars().take(20000).collect();
                eprintln!("CONEDEBUG skipped decl at {:?}: {e:?}\nDECL {syn}", d.range().start());
            }
            seed.fail(st, &e);
            st.rollback(mark);
            seed.skipped += 1;
        }
    }
    if agda_tc::promote_state::reclaim_enabled() {
        st.promote_since(&rmark);
        st.terms.reclaim_scratch(smark);
    }
}

/// `Imports.typeCheckMain`: elaborate the import cone into one signature, then
/// check this module against it.
///
/// # The bug this exists to fix
///
/// `crate::imports` scope-checks an imported module and keeps its *scope*.
/// Nothing kept its *signature*, so every name from `open import Common.Level`
/// had a scope entry and no `Definition`, and the first use of one reached
/// `agda_tc::rules::term::no_such_def`.  A first-blocker census put **322 of
/// 1994 `Succeed` files and 172 of 1849 `Fail` files** on that single raise
/// site — the largest blocker in either corpus, and plumbing rather than a
/// missing rule, because the elaborator already handled these declarations
/// perfectly well when they were in the file being checked.
///
/// # Why the imports are re-checked rather than read from a `.agdai`
///
/// `agda_driver::interaction::imports` has a working writer and reader, and
/// 41 real modules round-trip through one.  It is not used here, and must not
/// be: **writing an interface is an assertion that the module passed**, and
/// this build cannot make that assertion about anything — `check_decls`
/// returning `Ok(())` becomes [`Verdict::Unsupported`] precisely because
/// termination and confluence do not run.  An interface written on the
/// strength of "nothing objected" would be read back next run as evidence, and
/// that is a wrong accept with a cache in front of it.  So the cone is
/// re-elaborated every time.  That is work upstream does not do; it is the
/// price of not being able to certify, and it goes away when the certificate
/// does not have to be a lie.
///
/// # What an import that does not certify costs the importer
///
/// Nothing is certified, so the question is only what *evidence* survives:
///
/// * an import every one of whose declarations checked contributed every
///   definition it has, and is *still* not certified, for exactly the reason
///   the module header gives: `Ok(())` is not an accept in this build;
/// * an import some of whose declarations [`seed_decls`] had to skip
///   contributed the rest and no more, so the importer is checked against a
///   signature with real holes in it.
///
/// Either way the importing module cannot be accepted, and [`verdict`] is what
/// guarantees it: there is no `Ok` arm, so the only outcomes are
/// [`Verdict::Error`] and [`Verdict::Unsupported`].  **If an `Ok` arm is ever
/// added it must consult `ConeEntry::incomplete` before it fires** — a module
/// checked against a cone with holes in it has not been checked.  The final
/// `match` in this function is exhaustive over `Verdict` by variant name, so
/// adding that arm stops this function compiling until somebody says here what
/// an uncertified cone does to it.
///
/// The `Error` arm *is* passed through, and that is not a new hazard: the
/// alternative to a partial import signature is today's behaviour, which is an
/// *empty* one.  Seeding strictly increases the set of names the elaborator
/// can resolve, so any exit-42 it now reaches it could have reached before
/// with less information, not more.
///
/// # Known under-report: an error *in* an import is not this file's verdict
///
/// Upstream, a type error in an imported module aborts the whole run and is
/// reported with the import's own range.  Here a raise inside the cone is
/// recorded and skipped, never promoted to a [`Verdict::Error`].  That is
/// deliberate and it is the safe direction — the file still cannot be
/// accepted, it exits 86 — but it is a real difference and `test/Fail` cases
/// whose error lives in an imported module will not be rejected for it.
/// Promoting it needs the elaborator to be complete enough that a raise inside
/// an import means the program is wrong rather than that this build is short a
/// rule; today it overwhelmingly means the latter, and promoting would
/// manufacture wrong rejections at the rate `seed_decls` skips.
// The pipeline calls `check_cone_keeping_state`, because writing an interface
// is precisely the act of keeping the signature. This is kept as the verdict-
// only entry point the tests in `crate::imports` use and the one a caller that
// does not want a `TCState` should reach for.
#[allow(dead_code)]
pub fn check_cone(
    imported: &mut [crate::imports::Imported],
    own: &[a::Declaration],
    opts: PragmaOptions,
) -> Verdict {
    check_cone_keeping_state(imported, own, &[], &Default::default(), opts, AuditMode::Batch).0
}

/// What [`check_cone_keeping_state`] hands back beside the verdict.
///
/// The state is the *evidence*, not a licence — the same warning
/// [`check_keeping_state`] carries, and it bites harder here because the only
/// caller writes an interface out of it.  Read [`Verdict`] first; a
/// `Verdict::Unsupported` with a fat `TCState` beside it is still an
/// `Unsupported`.
pub struct ConeState {
    pub state: TCState,
    /// The body of the type error this module's declarations stopped on and
    /// the error's range, when the failing declaration could render them
    /// (`agda_tc::error_pretty::render_in_place`).  Words for the verdict's
    /// error, never a verdict.
    pub error_body: Option<(String, Option<agda_syntax::position::Range>)>,
    /// How many definitions were in the signature *before* this module's own
    /// declarations were checked.
    ///
    /// Everything from here on is this module's, which is what an interface
    /// for this module is entitled to contain.  Writing the whole signature
    /// instead would put the cone's definitions in the image under this
    /// module's certificate — and the cone's modules are, by construction,
    /// uncertified (see [`verdict_in_cone`]).
    pub cone_definitions: usize,
    /// How many warnings were in the sink *before* this module's own
    /// declarations were checked.
    ///
    /// The same boundary as [`ConeState::cone_definitions`], for the same
    /// reason and with more teeth: the cone is elaborated into this one
    /// `TCState`, so the sink holds every warning every imported module
    /// raised, and printing the lot under this file's name would report an
    /// import's warning as this file's.  Upstream cannot make that mistake —
    /// `reportWarningsForModule` runs once per module, inside that module's
    /// own `createInterface`.
    ///
    /// It also keeps a *false* claim out: the cone's modules are seeded by
    /// `seed_decls`, which **skips** what it cannot elaborate
    /// ([`ConeEntry::skipped`]), so an import is in general only partly
    /// checked.  A warning that survived from such a module says something
    /// about a check this run did not finish.
    pub cone_warnings: usize,
    /// Each import's slice of the sink, in cone order.
    pub import_warning_ranges: Vec<std::ops::Range<usize>>,
    /// Each cone module's image identity in this run (installed from it, or
    /// written by [`check_cone_writing`]); what this module's own interface
    /// records for its direct imports.
    pub image_ids: std::collections::HashMap<String, u64>,
    /// The builtin table before this module's own declarations; see
    /// [`ConeState::own_builtins`].
    builtins_before_own: Vec<(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)>,
}

impl ConeState {
    /// [`instantiated_surface`] of this module: its own definitions, the
    /// builtin bindings its own declarations made on top of the cone's, and
    /// its sections, instantiated.
    #[allow(clippy::type_complexity)]
    pub fn own_surface(
        &mut self,
        own_name: &str,
    ) -> Option<(
        agda_tc::serialise::instantiate::Instantiated,
        Vec<(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)>,
        Vec<(a::name::ModuleName, agda_tc::syntax_internal::Telescope)>,
    )> {
        instantiated_surface(
            &mut self.state,
            self.cone_definitions,
            &self.builtins_before_own,
            own_name,
        )
    }

    /// The definitions this module itself contributed, live ones only.
    ///
    /// What `crate::iface` puts in the image.  See
    /// [`audit::live_from`] for why the liveness filter is not optional and
    /// [`ConeState::cone_definitions`] for why the cone is excluded.
    #[must_use]
    pub fn own_definitions(&self) -> Vec<&agda_tc::monad::state::Definition> {
        audit::live_from(&self.state, self.cone_definitions)
    }

    /// The warnings *this* module raised, in the order it raised them.
    ///
    /// See [`ConeState::cone_warnings`] for why the cone's are excluded.  The
    /// slice is taken rather than filtered because the sink is append-only
    /// within a run and the cone is elaborated strictly before this module's
    /// own declarations; `saturating_sub`-free indexing would still be safe,
    /// but the `min` keeps this total if a future caller reorders the two.
    #[must_use]
    pub fn own_warnings(&self) -> &[agda_tc::monad::state::TCWarning] {
        let ws = self.state.warnings();
        &ws[self.cone_warnings.min(ws.len())..]
    }
}

thread_local! {
    /// An interaction load's highlighting log, handed in by the pipeline
    /// before [`check_cone_keeping_state`] (with the module name and the
    /// file table filled in) and handed back after it with the events.  Only
    /// an interaction load that asked for highlighting sets it; a batch run
    /// never does.  See `agda_tc::interaction::highlighting`.
    static HIGHLIGHT_LOG: std::cell::RefCell<Option<agda_tc::interaction::highlighting::HighlightLog>> =
        const { std::cell::RefCell::new(None) };
}

/// Tell the next [`check_cone_keeping_state`] what its module's warnings are
/// printed from: a warning is rendered where it is raised
/// (`agda_tc::warning_pretty`), in the same run that decides the verdict.
///
/// `top` is the file's top-level module, `print` the printing options terms
/// and clauses are printed under (`PrintSites::print_opts`; `None`: only the
/// warnings that print names alone are rendered), and `whole` answers the
/// whole scopes of the module's scope annotations
/// (`PrintSites::whole_scopes`), and `enabled` whether a warning is switched
/// on (`PrintSites::enabled`).  `error_print` is what the body of a type
/// error is printed under (`PrintSites::error_print_opts`; `None`: no body).
pub fn request_warning_printing(
    top: agda_syntax::abstract_syntax::name::ModuleName,
    print: Option<agda_tc::interaction::reify::PrintOptions>,
    whole: Option<agda_tc::monad::state::WholeScopesFn>,
    enabled: Option<std::rc::Rc<dyn Fn(&str) -> bool>>,
    error_print: Option<agda_tc::interaction::reify::PrintOptions>,
) {
    WARNING_PRINT.with(|c| *c.borrow_mut() = Some((top, print, whole, enabled, error_print)));
}

/// [`request_warning_printing`]'s arguments.
type WarningPrint = (
    agda_syntax::abstract_syntax::name::ModuleName,
    Option<agda_tc::interaction::reify::PrintOptions>,
    Option<agda_tc::monad::state::WholeScopesFn>,
    Option<std::rc::Rc<dyn Fn(&str) -> bool>>,
    Option<agda_tc::interaction::reify::PrintOptions>,
);

thread_local! {
    /// [`request_warning_printing`]'s arguments.  Taken by the next
    /// [`check_cone_continuing`], once the file's own scope check is done.
    static WARNING_PRINT: std::cell::RefCell<Option<WarningPrint>> =
        const { std::cell::RefCell::new(None) };
}

/// Ask the next [`check_cone_keeping_state`] to log highlighting events.
pub fn request_highlighting(log: agda_tc::interaction::highlighting::HighlightLog) {
    HIGHLIGHT_LOG.with(|c| *c.borrow_mut() = Some(log));
}

/// Amend the log the last [`check_cone_keeping_state`] filled, if any.
pub fn with_highlighting(f: impl FnOnce(&mut agda_tc::interaction::highlighting::HighlightLog)) {
    HIGHLIGHT_LOG.with(|c| {
        if let Some(l) = c.borrow_mut().as_mut() {
            f(l)
        }
    });
}

/// The log the last [`check_cone_keeping_state`] filled, if one was asked for.
pub fn take_highlighting() -> Option<agda_tc::interaction::highlighting::HighlightLog> {
    HIGHLIGHT_LOG.with(|c| c.borrow_mut().take())
}

/// What an interface writer is handed for one module of the cone that
/// certified on its own (`createInterface` for a non-main module, followed by
/// `writeInterface`).  See [`check_cone_keeping_state`]'s `writer`.
pub struct ImportWrite<'a> {
    /// The module, as the resolver loaded it.
    pub module: &'a crate::imports::Imported,
    /// The state, holding this module's definitions and its cone's.
    pub state: &'a TCState,
    /// This module's own live definitions, instantiated
    /// (`agda_tc::serialise::instantiate`), with the case trees they name.
    pub inst: agda_tc::serialise::instantiate::Instantiated,
    /// `iBuiltin`: the bindings this module made.
    pub builtins: Vec<(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)>,
    /// `sigSections` of this module's own modules.
    pub sections: Vec<(a::name::ModuleName, agda_tc::syntax_internal::Telescope)>,
    /// Each direct import with the identity of its image in this run.
    pub deps: Vec<(String, u64)>,
    /// This module's own slice of `state`'s type-checker warnings.
    pub warnings: std::ops::Range<usize>,
}

/// An image a writer put out importable: its identity, and its bytes, from
/// which the cone check installs the module for its importers.
pub struct WrittenImage {
    pub id: u64,
    pub bytes: Vec<u8>,
}

/// A writer for the modules of a cone; returns the written image when it
/// went out importable.
pub type ImportWriter<'w> = &'w mut dyn FnMut(ImportWrite<'_>) -> Option<WrittenImage>;

/// The builtin bindings in `st`'s local table that `before` did not have, in
/// [`agda_tc::serialise::builtins::ordered`] order: the `iBuiltin` of the
/// module checked in between.
fn builtins_since(
    st: &TCState,
    before: &[(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)],
) -> Vec<(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)> {
    agda_tc::serialise::builtins::ordered(st.builtins())
        .into_iter()
        .filter(|b| !before.contains(b))
        .collect()
}

/// What an interface of the module whose definitions start at slot `from`
/// holds, with every solved metavariable replaced by its solution
/// (`buildInterface`'s `instantiateFull'`, `Imports.hs:1712`): its live
/// definitions, its own builtin bindings and its sections.  `None` if
/// instantiating raised, and then nothing is written.
#[allow(clippy::type_complexity)]
pub fn instantiated_surface(
    st: &mut TCState,
    from: usize,
    builtins_before: &[(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)],
    dotted: &str,
) -> Option<(
    agda_tc::serialise::instantiate::Instantiated,
    Vec<(agda_syntax::builtin::SomeBuiltin, agda_tc::monad::builtin::Builtin)>,
    Vec<(a::name::ModuleName, agda_tc::syntax_internal::Telescope)>,
)> {
    use agda_tc::serialise::instantiate;
    let defs: Vec<agda_tc::monad::state::Definition> =
        audit::live_from(st, from).into_iter().cloned().collect();
    let mut inst = instantiate::definitions(st, defs).ok()?;
    let forms = st.module_display_forms();
    inst.display_forms = Some(instantiate::display_forms(st, forms).ok()?);
    let mut builtins = Vec::new();
    for (k, b) in builtins_since(st, builtins_before) {
        builtins.push((k, instantiate::builtin(st, b).ok()?));
    }
    let mut sections = Vec::new();
    for (m, tel) in sections_under(st, dotted) {
        sections.push((m, instantiate::telescope(st, &tel).ok()?));
    }
    Some((inst, builtins, sections))
}

/// `sigSections` restricted to the modules under the top-level module named
/// `dotted`, sorted by module name so that the image is a function of the
/// module and not of hash-map order.
pub fn sections_under(
    st: &TCState,
    dotted: &str,
) -> Vec<(a::name::ModuleName, agda_tc::syntax_internal::Telescope)> {
    let prefix = format!("{dotted}.");
    // Spelled under `dotted` is not enough: `Algebra.Bundles.Raw` is another
    // top-level module, whose sections are in the state when the cone checked
    // it here, and are not `Algebra`'s.  A section of this module is named by
    // a name this module minted: its last name's `NameId` is in this
    // module's name space (the scope checker's, `hashRawTopLevelModuleName`,
    // or the type checker's, `tc_name_space_for`).  Taking the others made
    // the image a function of what else the run had checked.
    let own = agda_syntax::top_level_module_name::hash_dotted_module_name(dotted);
    let own_tc = agda_tc::monad::state::tc_name_space_for(own);
    let mut v: Vec<(a::name::ModuleName, agda_tc::syntax_internal::Telescope)> = st
        .sections()
        .filter_map(|(m, s)| {
            let name = st.side.module(m);
            // The cheap test first: the state holds every section of the
            // run, and printing each one per written module was a cost that
            // grew with the run (1.3% of late TypeTopology modules).
            let minted_here = name
                .to_list()
                .last()
                .is_some_and(|n| n.id.1 == own || n.id.1 == own_tc);
            if !minted_here {
                return None;
            }
            let shown = name.to_string();
            (shown == dotted || shown.starts_with(&prefix))
                .then(|| (name.clone(), s.telescope.clone()))
        })
        .collect();
    v.sort_by(|x, y| x.0.cmp(&y.0));
    v
}

/// One `checkConfluenceOfRules` that `mergeInterface` runs
/// (`Interaction/Imports.hs:354-377`): the rules of `module`, checked in the
/// state of the module ("world") it is being merged into.
struct MergeCheck {
    /// The module merged, whose own options have a confluence check.
    module: String,
    /// The modules whose rules are in scope: the world's
    /// `stImportedModulesTransitive` with `locallyAddImport module`
    /// (`Monad/Imports.hs:46-55`), `module` included.
    visible: Vec<String>,
    /// The world's `stImports` in merge order at that point, `module` last:
    /// the order its rules are tried in (`getFilteredGlobalRewriteRulesFor`).
    order: Vec<String>,
}

/// Which worlds merge which modules, and in what state: a replay of
/// `getInterface` / `createInterfaceIsolated` / `loadDecodedModule` over
/// the import graph (`Interaction/Imports.hs:766-880`, `1125-1170`,
/// `1185-1250`), keeping only what `mergeInterface`'s confluence check reads.
///
/// * A module not yet decoded is checked in a fresh world that starts with
///   the current world's visited modules and imported signature
///   (`setVisitedModules vs`, `addImportedThings isig …`) and an empty
///   `stImportedModulesTransitive`; its imports are resolved there in order,
///   each one then added to that world's transitive imports (`addImport`).
/// * A decoded module (one checked before, or answered from its interface)
///   is loaded by `loadDecodedModule`: `moduleHash` of each of its imports
///   (`getNonMainInterface`) first, then `mergeInterface`, then `visitModule`.
/// * A module already visited in the world is not merged again.
///
/// The key is the world: `None` for the file on the command line, else the
/// module whose own check runs in it.  Each list is in the order upstream
/// runs the checks.  `conf` says which modules' own options have a
/// confluence check; no check is scheduled for any other.  Explicit work
/// stack, no recursion.
fn merge_confluence_schedule(
    imported: &[crate::imports::Imported],
    root: &[String],
    conf: &std::collections::HashSet<String>,
) -> std::collections::HashMap<Option<String>, Vec<MergeCheck>> {
    use std::collections::{HashMap, HashSet};
    let deps_of: HashMap<&str, &[String]> =
        imported.iter().map(|m| (m.name.as_str(), m.deps.as_slice())).collect();
    let from_iface: HashSet<&str> =
        imported.iter().filter(|m| m.from_image.is_some()).map(|m| m.name.as_str()).collect();
    // `completeTransitiveImports`: in dependency order, so each module's
    // imports are closed before it.
    let mut closure: HashMap<&str, HashSet<String>> = HashMap::new();
    for m in imported {
        let mut t: HashSet<String> = HashSet::new();
        for d in &m.deps {
            t.insert(d.clone());
            if let Some(c) = closure.get(d.as_str()) {
                t.extend(c.iter().cloned());
            }
        }
        closure.insert(m.name.as_str(), t);
    }
    struct World {
        name: Option<String>,
        visited: HashSet<String>,
        trans: HashSet<String>,
        order: Vec<String>,
    }
    enum Task {
        Get(usize, String),
        AddImport(usize, String),
        Decoded(usize, String),
        Load(usize, String),
        Merge(usize, String),
    }
    let mut worlds = vec![World {
        name: None,
        visited: HashSet::new(),
        trans: HashSet::new(),
        order: Vec::new(),
    }];
    let mut decoded: HashSet<String> = from_iface.iter().map(|s| (*s).to_owned()).collect();
    let mut out: HashMap<Option<String>, Vec<MergeCheck>> = HashMap::new();
    let mut stack: Vec<Task> = Vec::new();
    for d in root.iter().rev() {
        stack.push(Task::AddImport(0, d.clone()));
        stack.push(Task::Get(0, d.clone()));
    }
    let no_deps: &[String] = &[];
    while let Some(t) = stack.pop() {
        match t {
            Task::Get(w, x) => {
                if worlds[w].visited.contains(&x) {
                    continue;
                }
                if decoded.contains(&x) {
                    stack.push(Task::Load(w, x));
                    continue;
                }
                let nw = worlds.len();
                worlds.push(World {
                    name: Some(x.clone()),
                    visited: worlds[w].visited.clone(),
                    trans: HashSet::new(),
                    order: worlds[w].order.clone(),
                });
                stack.push(Task::Decoded(w, x.clone()));
                for d in deps_of.get(x.as_str()).copied().unwrap_or(no_deps).iter().rev() {
                    stack.push(Task::AddImport(nw, d.clone()));
                    stack.push(Task::Get(nw, d.clone()));
                }
            }
            Task::AddImport(w, x) => {
                let c = closure.get(x.as_str()).cloned().unwrap_or_default();
                let wd = &mut worlds[w];
                wd.trans.insert(x);
                wd.trans.extend(c);
            }
            Task::Decoded(w, x) => {
                decoded.insert(x.clone());
                stack.push(Task::Load(w, x));
            }
            Task::Load(w, x) => {
                stack.push(Task::Merge(w, x.clone()));
                for d in deps_of.get(x.as_str()).copied().unwrap_or(no_deps).iter().rev() {
                    stack.push(Task::Get(w, d.clone()));
                }
            }
            Task::Merge(w, x) => {
                if worlds[w].visited.contains(&x) {
                    continue;
                }
                let wd = &mut worlds[w];
                wd.order.push(x.clone());
                if conf.contains(&x) {
                    let mut visible: Vec<String> = wd.trans.iter().cloned().collect();
                    visible.push(x.clone());
                    if let Some(c) = closure.get(x.as_str()) {
                        visible.extend(c.iter().cloned());
                    }
                    visible.sort();
                    visible.dedup();
                    let check = MergeCheck { module: x.clone(), visible, order: wd.order.clone() };
                    out.entry(wd.name.clone()).or_default().push(check);
                }
                wd.visited.insert(x);
            }
        }
    }
    out
}

/// Run the merge-time confluence checks of one world ([`MergeCheck`]).
///
/// Each runs under the merged module's own options, as upstream's do
/// (`loadDecodedModule` sets them before `mergeInterface`,
/// `Imports.hs:1146`), with the world's visible rules; the module's rules are
/// checked as `addRewriteRules` checks new ones.  Two things are refused
/// rather than approximated:
///
/// * `GlobalConfluenceCheck`'s `sortRulesOfSymbol` at the merge
///   (`Imports.hs:367`) writes every rule of the symbol, from any module,
///   into the *world's* own signature (`Confluence.hs:463-471`, #7969),
///   which this port's per-module rule table cannot hold;
/// * a visible module set whose rules this state would try in an order
///   other than the world's `stImports` order: the table keeps the cone's
///   global order, and the rule tried first decides a rewrite.
fn run_merge_checks(
    st: &mut TCState,
    checks: &[MergeCheck],
    cone_order: &[String],
    options_of: &std::collections::HashMap<String, PragmaOptions>,
) -> TCM<()> {
    use agda_syntax::top_level_module_name::hash_dotted_module_name;
    use agda_tc::monad::options::ConfluenceCheck;
    use agda_tc::monad::state::tc_name_space_for;
    for c in checks {
        let ns = tc_name_space_for(hash_dotted_module_name(&c.module));
        let rules = st.rewrite_rules_of_module(ns);
        if rules.is_empty() {
            continue;
        }
        let Some(opts) = options_of.get(&c.module) else {
            return Err(TCErr::NotImplemented(
                "mergeInterface's confluence check for a module with no recorded options",
            ));
        };
        let Some(chk) = opts.confluence_check else { continue };
        if chk == ConfluenceCheck::GlobalConfluenceCheck {
            return Err(TCErr::NotImplemented(
                "mergeInterface's sortRulesOfSymbol over imported rules \
                 (Interaction/Imports.hs:367, Confluence.hs:463, #7969)",
            ));
        }
        let in_world: Vec<&String> = c.order.iter().filter(|m| c.visible.contains(m)).collect();
        let in_cone: Vec<&String> = cone_order.iter().filter(|m| c.visible.contains(m)).collect();
        if in_world != in_cone {
            return Err(TCErr::NotImplemented(
                "mergeInterface's confluence check in a world that merged its imports \
                 in another order than the cone (Interaction/Imports.hs:354)",
            ));
        }
        let vis: agda_tc::monad::state::ModuleSet = c
            .visible
            .iter()
            .map(|m| tc_name_space_for(hash_dotted_module_name(m)))
            .collect();
        let saved_opts = st.pragma_options().clone();
        let saved_vis = st.rewrite_visible.replace(std::rc::Rc::new(vis));
        st.set_pragma_options(opts.clone());
        st.bump_reduce_generation();
        let r = {
            let mut tc = Tc::new(st);
            agda_tc::confluence::check_confluence_of_new_rules(&mut tc, chk, &rules)
        };
        st.set_pragma_options(saved_opts);
        st.rewrite_visible = saved_vis;
        st.bump_reduce_generation();
        r?;
    }
    Ok(())
}

/// [`check_cone`], keeping the state it built.
///
/// Split out for `crate::iface`: writing an interface is precisely the act of
/// keeping the signature, and `check_cone` dropping it is why no interface
/// could be written before.
pub fn check_cone_keeping_state(
    imported: &mut [crate::imports::Imported],
    own: &[a::Declaration],
    interaction_points: &[agda_syntax::position::Range],
    pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns,
    opts: PragmaOptions,
    mode: AuditMode,
) -> (Verdict, ConeState) {
    check_cone_writing(imported, own, interaction_points, pattern_syns, opts, mode, "", None, None)
}

/// [`check_cone_keeping_state`], writing an interface for every module of the
/// cone that certifies on its own when `writer` is given, and installing
/// every module the resolver answered out of its interface.
///
/// `own_name` is the dotted name of the module whose declarations are `own`:
/// the name space its type checker mints in (see
/// `agda_tc::monad::state::TCState::tc_name_space`).
#[allow(clippy::too_many_arguments)]
pub fn check_cone_writing(
    imported: &mut [crate::imports::Imported],
    own: &[a::Declaration],
    interaction_points: &[agda_syntax::position::Range],
    pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns,
    opts: PragmaOptions,
    mode: AuditMode,
    own_name: &str,
    own_deps: Option<&[String]>,
    writer: Option<ImportWriter<'_>>,
) -> (Verdict, ConeState) {
    check_cone_continuing(
        None,
        imported,
        own,
        interaction_points,
        pattern_syns,
        opts,
        mode,
        own_name,
        own_deps,
        writer,
    )
}

/// The writer a [`ConeCheck`] keeps for the modules it checks while the
/// file on the command line is still being scope checked.
pub type OwnedImportWriter = Box<dyn FnMut(ImportWrite<'_>) -> Option<WrittenImage>>;

/// The cone's type check, one module at a time, **as each module's scope
/// check finishes**.
///
/// Upstream checks an import inside `getInterface`, called from the
/// importer's `scopeCheckImport` (`ConcreteToAbstract.hs:2605`): the import
/// is scope checked, type checked and its interface written
/// (`createInterfaceIsolated`, `Interaction/Imports.hs:1184`) before the
/// importer's scope check goes on, and only the `Interface` is kept.  This
/// port used to scope check the whole cone first and type check it
/// afterwards, so every module's abstract syntax (and the scope answers
/// behind it) was alive at once: 4.6 GB of TypeTopology's 7.2 GB peak.
///
/// `crate::imports::FileImports` owns one of these during the scope check of
/// the file on the command line and calls [`ConeCheck::advance`] after each
/// load; [`check_cone_continuing`] finishes the cone (anything not checked
/// yet, in the same order) and checks the file itself.  The modules are
/// checked in the same order, in the same `TCState`, by the same code
/// ([`ConeCheck::check_module`]) as before; only *when* changes.
///
/// One case is left to the end, as before: once a module whose own options
/// ask for a confluence check has been loaded, nothing more is checked
/// early ([`ConeCheck::held`]), because `mergeInterface`'s confluence checks
/// ([`merge_confluence_schedule`]) are scheduled over the whole import graph.
/// A module checked before that cannot have such a module in its cone (each
/// module is loaded before any of its importers), so it has no merge-time
/// checks; [`check_cone_continuing`] verifies that rather than assuming it.
pub struct ConeCheck {
    st: TCState,
    cone: Vec<ConeEntry>,
    /// `stDecodedModules`' identities, as far as an importer that is itself
    /// written needs them: each cone module's image in *this* run, whether
    /// it was installed from one or wrote one.  A module whose image is not
    /// here cannot be a dependency of an importable interface.
    image_ids: std::collections::HashMap<String, u64>,
    /// The modules taken out of the state and installed from the images
    /// just written, with those images, for the resolver to answer their
    /// importers from ([`ConeCheck::take_written_images`]).
    written_images: Vec<(String, u64, Vec<u8>)>,
    /// `stImportedModulesTransitive` of each cone module, for the rewrite
    /// rules it may use (#4343): the cone shares one `TCState`, so without
    /// this a module would rewrite with a sibling's rules that it never
    /// imports, and accept what `agda` rejects when it checks that module.
    transitive: std::collections::HashMap<String, std::rc::Rc<agda_tc::monad::state::ModuleSet>>,
    /// How many modules still to be checked from source import each answer
    /// the resolver kept for their second scope check
    /// (`crate::imports::whole_scopes_of_import`): an answer nobody will ask
    /// for again is dropped, so the cache shrinks as the cone is checked.
    /// Empty while checking early: the answers are then kept to the end.
    stash_uses: std::collections::HashMap<String, usize>,
    merge_checks: std::collections::HashMap<Option<String>, Vec<MergeCheck>>,
    cone_order: Vec<String>,
    options_of: std::collections::HashMap<String, PragmaOptions>,
    /// `imported[..next]` have been checked.
    next: usize,
    /// A module with a confluence check of its own was loaded: everything
    /// from it on waits for [`check_cone_continuing`].
    held: bool,
    writer: Option<OwnedImportWriter>,
}

impl ConeCheck {
    /// A cone check for a batch run.  `writer` writes the import images, as
    /// the `ImportWriter` handed to [`check_cone_writing`] does.
    pub fn new(mode: AuditMode, writer: Option<OwnedImportWriter>) -> ConeCheck {
        let mut st = TCState::new();
        // An interaction load prints goals; see
        // `agda_tc::monad::state::DisplaySites`.  On for the whole cone so that
        // module applications in imports are seen, but recording no meta sites
        // until this module's own declarations (below).  A batch run keeps
        // it too, for the unsolved constraints it may be rejected with
        // (`DisplaySites::batch`).
        st.display = Some(Box::new(agda_tc::monad::state::DisplaySites {
            batch: mode == AuditMode::Batch,
            ..Default::default()
        }));
        ConeCheck {
            st,
            cone: Vec::new(),
            image_ids: Default::default(),
            written_images: Vec::new(),
            transitive: Default::default(),
            stash_uses: Default::default(),
            merge_checks: Default::default(),
            cone_order: Vec::new(),
            options_of: Default::default(),
            next: 0,
            held: false,
            writer,
        }
    }

    /// `stPatternSyns`: the synonyms a module about to be checked can see
    /// (its own and its imports'), added before it is checked.  The names are
    /// distinct across modules, so one map serves the whole cone.
    pub fn add_pattern_syns(&mut self, ps: &agda_syntax::abstract_syntax::PatternSynDefns) {
        for (k, v) in ps {
            self.st.pattern_syns.entry(k.clone()).or_insert_with(|| v.clone());
        }
    }

    /// How many modules of the cone have been checked: `imported[..next]`.
    #[must_use]
    pub fn next(&self) -> usize {
        self.next
    }

    /// Whether a module with a confluence check of its own stopped the check
    /// ([`ConeCheck::held`]).
    #[must_use]
    pub fn is_held(&self) -> bool {
        self.held
    }

    /// The identity of `name`'s image in this check: installed from it, or
    /// written by it.
    #[must_use]
    pub fn image_id(&self, name: &str) -> Option<u64> {
        self.image_ids.get(name).copied()
    }

    /// The state the cone is checked in (diagnostics).
    #[must_use]
    pub fn state(&self) -> &TCState {
        &self.st
    }

    /// The modules installed from the images this check wrote since the last
    /// call, with the images: `(name, identity, bytes)`.
    pub fn take_written_images(&mut self) -> Vec<(String, u64, Vec<u8>)> {
        std::mem::take(&mut self.written_images)
    }

    /// The warnings the check of the cone module `name` raised, with the
    /// tables they are rendered through.
    #[must_use]
    pub fn module_warnings(
        &self,
        name: &str,
    ) -> Option<(&[agda_tc::monad::state::TCWarning], &TCState)> {
        let c = self.cone.iter().rev().find(|c| c.name == name)?;
        let ws = self.st.warnings();
        Some((&ws[c.warnings.start.min(ws.len())..c.warnings.end.min(ws.len())], &self.st))
    }

    /// What upstream's import chase met in the first `k` modules of the cone,
    /// which it checks in full, in this order, before it reaches the next.
    ///
    /// [`ConePrefix::Clean`] only when every one of them was checked here and
    /// has an image in this run: front end, elaboration and the module's own
    /// post-passes all cleared it, which is what upstream's `getInterface`
    /// returning means.  [`ConePrefix::Error`] when the first that has not is
    /// a type error of its own, with every module before it clean
    /// ([`verdict_in_cone`]'s first hole).  Anything else is
    /// [`ConePrefix::Unknown`].
    #[must_use]
    pub fn prefix(&self, k: usize) -> ConePrefix {
        if self.cone.len() < k {
            return ConePrefix::Unknown;
        }
        for c in &self.cone[..k] {
            if c.refusal.is_none() && c.incomplete.is_none() && self.image_ids.contains_key(&c.name) {
                continue;
            }
            return match (&c.refusal, c.incomplete_rejected, &c.incomplete_error) {
                (None, true, Some((name, message, range))) => ConePrefix::Error {
                    name,
                    message: message.clone(),
                    range: range.clone(),
                },
                _ => ConePrefix::Unknown,
            };
        }
        ConePrefix::Clean
    }

    /// Check every module of `imported` not checked yet, in order, unless a
    /// module with a confluence check of its own is among them; see the type.
    pub fn advance(&mut self, imported: &mut [crate::imports::Imported]) {
        while !self.held && self.next < imported.len() {
            let m = &mut imported[self.next];
            if m.options.confluence_check.is_some() {
                self.held = true;
                break;
            }
            let mut w = self.writer.take();
            self.check_module(m, owned_writer(&mut w));
            self.writer = w;
            self.next += 1;
        }
    }
}

/// [`ConeCheck::prefix`]'s answer.
#[derive(Clone, Debug)]
pub enum ConePrefix {
    /// Every module checked, and each certified on its own.
    Clean,
    /// The first module that is not is rejected with this type error.
    Error {
        name: &'static str,
        message: String,
        range: agda_syntax::position::Range,
    },
    /// Not checked here, or refused: what upstream met there is unknown.
    Unknown,
}

/// `w`, borrowed as the writer [`ConeCheck::check_module`] takes.
fn owned_writer(
    w: &mut Option<OwnedImportWriter>,
) -> Option<&mut dyn FnMut(ImportWrite<'_>) -> Option<WrittenImage>> {
    match w {
        Some(b) => Some(&mut **b),
        None => None,
    }
}

/// [`check_cone_writing`], starting from a [`ConeCheck`] that may already
/// have checked a prefix of `imported` while the file was scope checked.
#[allow(clippy::too_many_arguments)]
pub fn check_cone_continuing(
    early: Option<ConeCheck>,
    imported: &mut [crate::imports::Imported],
    own: &[a::Declaration],
    interaction_points: &[agda_syntax::position::Range],
    pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns,
    opts: PragmaOptions,
    mode: AuditMode,
    own_name: &str,
    own_deps: Option<&[String]>,
    mut writer: Option<ImportWriter<'_>>,
) -> (Verdict, ConeState) {
    let mut cc = early.unwrap_or_else(|| ConeCheck::new(mode, None));
    let checked_early = cc.next;
    // What this module's warnings print terms under
    // ([`request_warning_printing`]).
    let warning_print = WARNING_PRINT.with(|c| c.borrow_mut().take());
    // `stPatternSyns`/`stPatternSynImports`, which upstream's scope checker
    // filled in the same `TCState` before the first declaration was checked.
    // The importing module's set includes every imported module's
    // (`TopLevelInfo::pattern_syns`), and the names are distinct across
    // modules, so one map serves the whole cone.
    cc.add_pattern_syns(pattern_syns);

    // **Each module of the cone is elaborated under its own
    // `{-# OPTIONS #-}`**, which is `createInterface`'s
    // `setOptionsFromSourcePragmas` — `crate::imports::load` reads them and
    // `Imported::options` carries them here.
    //
    // This used to be one `set_pragma_options(opts)` for the whole run, and
    // that was a wrong accept in *both* directions, not merely a deviation.
    // An imported `{-# OPTIONS --safe #-}` module was checked without
    // `--safe`, so `agda` rejected it and this build did not; and an importing
    // file's `--type-in-type` leaked into an import that never asked for one,
    // so a definition `agda` refuses to admit in that module was admitted
    // here.  What keeps the *combination* of two modules with different
    // options honest is `crate::imports::options_compatible`, upstream's
    // `checkOptionsCompatible`, which refuses across an import exactly the
    // pairs upstream errors on.
    //
    // `set_pragma_options`' own note says to call it before the first
    // declaration is checked, on the grounds that upstream has nothing to
    // invalidate — it checks each module in its own `TCState`.  This loop
    // calls it once per module instead, so the grounds have to be re-made
    // here.  They hold for the reduce cache today (`reduce.rs` reads no
    // option; `pragma_options()`'s readers are `conversion::{mod,levels}`,
    // `coverage::split`, `positivity::check`, `primitive::cubical::base`,
    // `rules::modality`, `rules::lhs::unify` and `rules::decl`, none of which
    // memoises) — but that is a property of another crate, and a cache that
    // starts reading an option would make this silently wrong.  (The list
    // gained `coverage::split` and `positivity::check` when
    // `--cubical-compatible` was honoured, and was not updated then; it is a
    // `grep -rl 'pragma_options()' crates/agda-tc/src` and nothing else, so
    // re-run it rather than trusting this line.)  So the generation is bumped
    // with the options, which is
    // exactly the invalidation `reduce_generation` exists for and costs one
    // increment per imported module.
    if std::env::var_os("RAGDA_MEM_CENSUS").is_some() {
        eprintln!("[cone] start modules={} checked_early={checked_early} rss_kb={}", imported.len(), agda_tc::promote_state::rss_kb());
    }
    // How many of the modules still to be checked from source import each
    // answer the resolver kept for their second scope check.
    cc.stash_uses.clear();
    for m in imported[checked_early..].iter().filter(|m| m.whole.is_some()) {
        for d in &m.deps {
            *cc.stash_uses.entry(d.clone()).or_insert(0) += 1;
        }
    }
    {
        let uses = &cc.stash_uses;
        crate::imports::retain_stashed_scopes(|k| uses.contains_key(k));
    }
    // `mergeInterface`'s confluence check of each imported module's rules,
    // under that module's own options (`Interaction/Imports.hs:354-377`),
    // in every world it is merged into ([`merge_confluence_schedule`]).
    let conf: std::collections::HashSet<String> = imported
        .iter()
        .filter(|m| m.options.confluence_check.is_some())
        .map(|m| m.name.clone())
        .collect();
    cc.merge_checks = match (conf.is_empty(), own_deps) {
        (true, _) => Default::default(),
        (false, Some(root)) => merge_confluence_schedule(imported, root, &conf),
        (false, None) => {
            cc.st.merge_confluence_gap = Some(
                "this driver does not know the file's own imports, so mergeInterface's \
                 confluence check of imported rules (Interaction/Imports.hs:354) was not run",
            );
            Default::default()
        }
    };
    // A module checked early had no merge-time confluence check to run
    // ([`ConeCheck`]); if the schedule says otherwise, that check was not
    // run, and nothing may certify.
    if imported[..checked_early].iter().any(|m| cc.merge_checks.contains_key(&Some(m.name.clone()))) {
        cc.st.merge_confluence_gap = Some(
            "a module checked before the rest of the cone was loaded has a merge-time \
             confluence check (Interaction/Imports.hs:354) that was not run",
        );
    }
    cc.cone_order = imported.iter().map(|m| m.name.clone()).collect();
    cc.options_of = if conf.is_empty() {
        Default::default()
    } else {
        imported.iter().map(|m| (m.name.clone(), m.options.clone())).collect()
    };
    let mut early_writer = cc.writer.take();
    for m in imported[checked_early..].iter_mut() {
        match writer.as_deref_mut() {
            Some(w) => cc.check_module(m, Some(w)),
            None => cc.check_module(m, owned_writer(&mut early_writer)),
        }
    }
    finish_cone(cc, imported, own, interaction_points, opts, mode, own_name, warning_print)
}

/// `RAGDA_MODULE_TIMES`: on drop, one stderr line for a cone module, its
/// wall and thread CPU time and the size of the state it was checked in
/// (diagnostics only; nothing reads it).
struct ModuleTimer(Option<(String, std::time::Instant, u64, String)>);

impl ModuleTimer {
    fn start(name: &str, st: &TCState) -> ModuleTimer {
        if std::env::var_os("RAGDA_MODULE_TIMES").is_none() {
            return ModuleTimer(None);
        }
        let sizes = format!(
            "defs={} constraints={} sleeping={} metas={}",
            st.definition_count(),
            st.constraint_watermark(),
            st.sleeping_constraints().count(),
            st.meta_count(),
        );
        ModuleTimer(Some((name.to_owned(), std::time::Instant::now(), Self::thread_cpu_ns(), sizes)))
    }

    /// This thread's CPU time in ns (`/proc/thread-self/schedstat`), which a
    /// loaded machine perturbs less than the wall clock.
    fn thread_cpu_ns() -> u64 {
        std::fs::read_to_string("/proc/thread-self/schedstat")
            .ok()
            .and_then(|s| s.split_whitespace().next().and_then(|w| w.parse().ok()))
            .unwrap_or(0)
    }
}

impl Drop for ModuleTimer {
    fn drop(&mut self) {
        if let Some((name, t0, c0, sizes)) = self.0.take() {
            eprintln!(
                "[modtime] {:.3} {} cpu={:.3} rss_kb={} before: {}",
                t0.elapsed().as_secs_f64(),
                name,
                Self::thread_cpu_ns().saturating_sub(c0) as f64 / 1e9,
                agda_tc::promote_state::rss_kb(),
                sizes,
            );
        }
    }
}

impl ConeCheck {
    /// One module of the cone: installed from its image, or elaborated and,
    /// when it certifies on its own, written.
    fn check_module(
        &mut self,
        m: &mut crate::imports::Imported,
        mut writer: Option<&mut dyn FnMut(ImportWrite<'_>) -> Option<WrittenImage>>,
    ) {
        use agda_syntax::top_level_module_name::hash_dotted_module_name;
        use agda_tc::monad::state::tc_name_space_for;
        let ConeCheck {
            st,
            cone,
            image_ids,
            written_images,
            transitive,
            stash_uses,
            merge_checks,
            cone_order,
            options_of,
            ..
        } = self;
        #[allow(unused_mut)]
        let mut st: &mut TCState = st;
        let _timer = ModuleTimer::start(&m.name, st);
        let before = st.definition_count();
        st.begin_module_rewrite_rules();
        st.begin_module_display_forms();
        let metas_before = st.meta_count();
        let warnings_before_module = st.warnings().len();
        st.top_level_meta_start = metas_before;
        st.set_pragma_options(m.options.clone());
        st.bump_reduce_generation();
        st.enter_tc_name_space(tc_name_space_for(hash_dotted_module_name(&m.name)));
        {
            let mut vis = agda_tc::monad::state::ModuleSet::default();
            for d in &m.deps {
                vis.insert(tc_name_space_for(hash_dotted_module_name(d)));
                if let Some(t) = transitive.get(d) {
                    vis.extend(t.iter().copied());
                }
            }
            let vis = std::rc::Rc::new(vis);
            transitive.insert(m.name.clone(), vis.clone());
            st.rewrite_visible = Some(vis);
        }
        // A module checked from source that may be written: everything it
        // adds from here on can be taken back out once its image is written,
        // and the image installed in its place (below).
        let checkpoint = (m.iface.is_none() && writer.is_some()).then(|| st.begin_module_checkpoint());        // This module's world merges its imports while it is scope checked,
        // before any of its declarations is (`getInterface` from
        // `toAbstract` of each `import`); a failure there is its error.
        let merge_failure: Option<TCErr> = match merge_checks.remove(&Some(m.name.clone())) {
            Some(cs) if m.iface.is_none() => {
                run_merge_checks(&mut st, &cs, &cone_order, &options_of).err()
            }
            _ => None,
        };
        // `mergeInterface`: a module the resolver answered out of its
        // interface has no declarations to elaborate; its image is installed.
        // Taken, not borrowed: once installed, nothing reads the image again
        // (this is `m.iface`'s only reader), and its bytes -- every image of
        // the cone, read at scope-check time -- would otherwise stay live
        // for the rest of the run.  Upstream drops the serialised interface
        // once `decodeFile` has decoded it (`Agda.TypeChecking.Serialise`).
        if let Some(fi) = m.iface.take() {
            let installed = fi
                .image
                .force(&mut st.terms)
                .and_then(|d| d.install_imported(&mut st));
            drop(fi.image);
            let incomplete = match installed {
                Ok(_) => {
                    image_ids.insert(m.name.clone(), fi.image_id);
                    None
                }
                // Not expected -- every checksum passed at load -- and
                // never an accept: an incomplete cone revokes the certificate.
                Err(e) => Some(format!("its interface could not be installed: {e}")),
            };
            cone.push(ConeEntry {
                name: m.name.clone(),
                incomplete,
                incomplete_rejected: false,
                incomplete_error: None,
                skipped: 0,
                definitions: st.definition_count().saturating_sub(before),
                refusal: m.refusal.clone(),
                incompatibility: m.incompatibility.clone(),
                import_range: m.import_range.clone(),
                builtin: m.path.as_ref().is_some_and(|p| crate::pipeline::is_builtin_module_path(p.as_path())),
                metas: metas_before..st.meta_count(),
                warnings: warnings_before_module..st.warnings().len(),
            });
            settle_report_event(m, st, warnings_before_module);
            if std::env::var_os("RAGDA_STATE_DIGEST").is_some() {
                eprintln!("[digest] {} {}", m.name, st.module_digest());
            }
            return;
        }
        let builtins_before = if writer.is_some() {
            agda_tc::serialise::builtins::ordered(st.builtins())
        } else {
            Vec::new()
        };
        // `imported` is in dependency order (see `crate::imports::FileImports`
        // `imported`), so every name this module mentions is already in `st`.
        let mut seed = Seed::default();
        // This module's reclamation point, as `check_decls` makes one per
        // declaration: what the module leaves in the scratch tier outside its
        // declarations (its audit, instantiated surface and interface write)
        // is promoted where long-lived and reclaimed otherwise, below.
        let module_scratch = st.terms.scratch_mark();
        let module_undo = st.reclaim_watermark();
        // `saturateOpaqueBlocks` ran at the end of this module's scope check
        // upstream; here the blocks travel in the abstract syntax.
        agda_tc::opacity::register_opaque_blocks(&mut st, &m.decls);
        // The previous module's scope means nothing here; this module's
        // `ScopedDecl`s install its own (`setScope`).
        st.clear_scope();
        // `getScope`, whole, on demand, for this module as for the one named
        // on the command line (`PrintSites::whole_scopes`): a module checks
        // the same in either role.  Without it a metaprogram that prints in
        // the scope (`formatErrorParts`) was refused in the import role
        // only, and the module's image came out incomplete (1lab
        // `1Lab.Truncation`, and every importer behind it).
        st.printing.whole_scopes = m.whole.take();
        st.printing.whole_scopes_of_import = true;
        st.printing.collected = Default::default();
        match &merge_failure {
            Some(e) => {
                seed.fail(&st, e);
                seed.skipped = m.decls.len();
            }
            None => seed_decls(&mut st, &m.decls, &mut seed),
        }
        if st.printing.whole_scopes.take().is_some() {
            // This module's share of the kept answers.
            for d in &m.deps {
                if let Some(n) = stash_uses.get_mut(d) {
                    *n -= 1;
                    if *n == 0 {
                        stash_uses.remove(d);
                        crate::imports::drop_stashed_scope(d);
                    }
                }
            }
        }
        st.printing.whole_scopes_of_import = false;
        st.printing.collected = Default::default();
        // `whenM (optAllowUnsolved <$> pragmaOptions) $ withCurrentModule …
        // openMetasToPostulates` (`Interaction/Imports.hs:1521-1534`), for an
        // import only (`unless (includeStateChanges isMain)`): this loop.
        // Before the interface is written ("this will enable
        // serialization"), and whether or not one is, so that an importer
        // sees the same constants cold as it does out of the image.  Only a
        // module that checked completely; one that did not has no image and
        // revokes the run's certificate anyway.
        if m.options.allow_unsolved && m.refusal.is_none() && seed.first_failure.is_none() {
            let metas_now = st.meta_count();
            let mut tc = Tc::new(&mut st);
            let turned = agda_tc::meta_vars::postulate::open_metas_to_postulates(
                &mut tc,
                &m.module_name,
                metas_before..metas_now,
            );
            if std::env::var_os("RAGDA_IFACE_DEBUG").is_some() {
                eprintln!("IFACEDEBUG {}: open metas to postulates: {turned:?}", m.name);
            }
        }
        if std::env::var_os("RAGDA_MEM_CENSUS").is_some() {
            eprintln!("[cone] {} defs={} metas={} rss_kb={} {}", m.name, st.definition_count(), st.meta_count(), agda_tc::promote_state::rss_kb(), st.terms.census());
            let bytes = st.mem_bytes();
            let total: usize = bytes.iter().map(|(_, b)| b).sum();
            let parts: Vec<String> = bytes.iter().map(|(k, b)| format!("{k}={}", b >> 20)).collect();
            eprintln!("[cone-mb] {} flat_total={} {}", m.name, total >> 20, parts.join(" "));
        }
        // `createInterface` + `writeInterface` for this module of the cone, when
        // it certifies on its own: nothing refused by its front end, nothing
        // skipped by its elaboration, its own six post-passes discharged over
        // its own definitions and metas, and every direct import an image in
        // this run.  The last is certificate chaining: an image is only ever
        // written on top of images, so an import whose cone held a refusal
        // has no image, and neither does anything above it.
        let mut written: Option<Vec<u8>> = None;
        if let Some(w) = writer.as_deref_mut() {
            let deps: Option<Vec<(String, u64)>> = m
                .deps
                .iter()
                .map(|d| image_ids.get(d).map(|id| (d.clone(), *id)))
                .collect();
            if std::env::var_os("RAGDA_IFACE_DEBUG").is_some() {
                eprintln!(
                    "IFACEDEBUG {}: refusal={} incomplete={} scope={} deps={}",
                    m.name,
                    m.refusal.is_some(),
                    seed.first_failure.is_some(),
                    m.scope_payload.is_some(),
                    deps.is_some()
                );
            }
            if let (None, None, Some(_), Some(deps)) =
                (&m.refusal, &seed.first_failure, &m.scope_payload, deps)
            {
                let metas_now = st.meta_count();
                let audited =
                    audit::audit_module(&mut st, m.options.clone(), before, metas_before..metas_now);
                if let (Err(why), true) =
                    (&audited, std::env::var_os("RAGDA_IFACE_DEBUG").is_some())
                {
                    eprintln!("IFACEDEBUG {}: audit: {why}", m.name);
                }
                if audited.is_ok() {
                    if let Some((inst, builtins, sections)) =
                        instantiated_surface(&mut st, before, &builtins_before, &m.name)
                    {
                        if let Some(img) = w(ImportWrite {
                            module: m,
                            state: &st,
                            warnings: warnings_before_module..st.warnings().len(),
                            inst,
                            builtins,
                            sections,
                            deps,
                        }) {
                            image_ids.insert(m.name.clone(), img.id);
                            written = Some(img.bytes);
                        }
                    }
                }
            }
        }
        // **Its importers see the module as its image**, as upstream's do: a
        // module is checked in `createInterfaceIsolated`'s `freshTCM`
        // (`Interaction/Imports.hs:1218`), and what an importer merges is
        // the interface (`mergeInterface`), never the state the check left.
        // So once the image is written, everything the check added is taken
        // back out of the state and the image is installed instead, exactly
        // as for a module the resolver answered out of its interface (above).
        // This is also what lets the module's working state go: its metas,
        // constraints, source-form definitions and postponed expressions.
        let mut incomplete_install: Option<String> = None;
        match (checkpoint, written) {
            (Some(cp), Some(bytes)) if seed.first_failure.is_none() => {
                st.restore_module_checkpoint(cp);
                let installed = agda_tc::serialise::decode_module(&bytes, &mut st.terms)
                    .and_then(|d| d.install_imported(&mut st));
                match installed {
                    Ok(_) => {
                        if let Some(&id) = image_ids.get(&m.name) {
                            written_images.push((m.name.clone(), id, bytes));
                        }
                    }
                    Err(e) => {
                        // Not expected: the image is the one just written.
                        // Never an accept: an incomplete cone revokes the
                        // certificate.
                        image_ids.remove(&m.name);
                        incomplete_install = Some(format!("its interface could not be installed: {e}"));
                    }
                }
            }
            (cp, _) => {
                if let Some(cp) = cp {
                    st.keep_module_checkpoint(cp);
                }
                // Upstream checks this module's metas (`checkSolvedMetas`)
                // under its own options when it checks the module; with
                // `--allow-unsolved-metas` its leftovers are not an error
                // there, and the importer is never charged with them.
                if m.options.allow_unsolved {
                    st.audit_excused_metas.push(metas_before..st.meta_count());
                    // And its leftover constraints are its own: upstream's
                    // module was checked in its own `TCState`, so what it
                    // left unsolved is in no importer's (nor in the state of
                    // any module checked after it).  Here they would stay on
                    // the queues of the one state, where the next module's
                    // audit (`checkSolvedMetas`'s "no constraint is live")
                    // counted them as its own: 1lab's `Topoi.Base`, checked
                    // after `Talks.Topos2024` in a whole-library build, had
                    // no image because of six constraints of that talk.
                    if seed.first_failure.is_none() {
                        drop(st.hold_constraints_where(|_| true));
                    }
                }
            }
        }
        // The reclamation point opened above.  Only for a module that checked
        // completely: a failed one revokes the run's certificate, and its
        // error may still be rendered from what it left.
        if seed.first_failure.is_none() && agda_tc::promote_state::reclaim_enabled() {
            st.promote_since(&module_undo);
            st.terms.reclaim_scratch(module_scratch);
            // And the storage that reclamation leaves: the scratch tier's
            // capacity is otherwise the high-water mark of the largest module
            // this state ever checked, kept for the rest of the run, in every
            // `-j` session's state at once (1lab -j4: 343 MB per session).
            // Upstream's per-module `freshTCM` starts each module from none.
            st.terms.release_scratch_capacity(1 << 16);
        }
        let incomplete = seed.first_failure.or(incomplete_install);
        cone.push(ConeEntry {
            name: m.name.clone(),
            incomplete,
            incomplete_rejected: seed.first_failure_rejected,
            incomplete_error: seed.first_failure_error,
            skipped: seed.skipped,
            definitions: st.definition_count().saturating_sub(before),
            refusal: m.refusal.clone(),
            incompatibility: m.incompatibility.clone(),
            import_range: m.import_range.clone(),
            builtin: m.path.as_ref().is_some_and(|p| crate::pipeline::is_builtin_module_path(p.as_path())),
            metas: metas_before..st.meta_count(),
            warnings: warnings_before_module..st.warnings().len(),
        });
        settle_report_event(m, st, warnings_before_module);
        if std::env::var_os("RAGDA_STATE_DIGEST").is_some() {
            eprintln!("[digest] {} {}", m.name, st.module_digest());
        }
        // **The abstract syntax goes once the module is checked.**  Upstream
        // checks each import in `createInterfaceIsolated`
        // (`Interaction/Imports.hs:1184`), inside `freshTCM`: the module's
        // `TopLevelInfo` lives only for that call, and what the importer
        // keeps is the `Interface`.  Here every cone module's declarations
        // used to stay alive until the whole run ended, and measured on
        // `Cubical.Homotopy.EilenbergMacLane.Properties` (239 modules) they
        // were 670 MB of the 834 MB held when its cone check started.
        // Nothing reads them again (an error body is rendered from this
        // module's own declarations, never an import's), and
        // `&mut` here is what proves no borrow of them outlives this line.
        m.decls = Vec::new();
    }
}

/// An interaction load's cone module `m`, just checked (or installed), whose
/// warnings are `st`'s from `from` on: when the report the load will put
/// among its running info for it (`crate::pipeline`'s `CONE_REPORTS`, from
/// this same slice) is empty, its report event inserts nothing, and the
/// running info it held back may go out (`crate::InfoStream`).
///
/// The report is rendered as `crate::chase::import_report` renders it, with
/// only `m`'s own file known: a warning in another file then has no key,
/// which counts as a report, so this never settles one the load prints.
fn settle_report_event(m: &crate::imports::Imported, st: &TCState, from: usize) {
    let Some(words) = crate::stream_report_words(&m.name) else { return };
    let slice = &st.warnings()[from.min(st.warnings().len())..];
    let empty = if slice.is_empty() && m.scope_warnings.is_empty() {
        true
    } else {
        #[cfg(all(feature = "scope", feature = "warnings", feature = "pragma-options"))]
        {
            let entries = crate::chase::import_report(&words, m, slice, st, None);
            let key = agda_syntax::top_level_module_name::hash_dotted_module_name(&m.name).0;
            matches!(crate::warnings::report_message(&entries, key), Ok(None))
        }
        #[cfg(not(all(feature = "scope", feature = "warnings", feature = "pragma-options")))]
        {
            let _ = words;
            false
        }
    };
    if empty {
        crate::stream_unblock(&m.name);
    }
}

/// The rest of [`check_cone_continuing`]: the file's own declarations,
/// once every module of its cone is in the state.
#[allow(clippy::too_many_arguments)]
fn finish_cone(
    cc: ConeCheck,
    imported: &mut [crate::imports::Imported],
    own: &[a::Declaration],
    interaction_points: &[agda_syntax::position::Range],
    opts: PragmaOptions,
    mode: AuditMode,
    own_name: &str,
    warning_print: Option<WarningPrint>,
) -> (Verdict, ConeState) {
    use agda_syntax::top_level_module_name::hash_dotted_module_name;
    use agda_tc::monad::state::tc_name_space_for;
    let ConeCheck { mut st, mut cone, image_ids, mut merge_checks, cone_order, options_of, .. } = cc;
    // Back to this file's own options for its own declarations and for the
    // post-pass audit, which is about *this* module.  Same invalidation.
    st.set_pragma_options(opts);
    st.top_level_meta_start = st.meta_count();
    st.bump_reduce_generation();
    // This file's module imports the whole cone (transitively): every rule.
    st.rewrite_visible = None;
    if !own_name.is_empty() {
        st.enter_tc_name_space(tc_name_space_for(hash_dotted_module_name(own_name)));
    } else {
        // Still a module of its own for the occurrence spellings
        // (`QNames::occurrence_spelling`), apart from the last import's.
        st.terms.begin_module_qnames();
    }
    // `iBuiltin` of this module alone, for its own interface: the bindings it
    // adds to the ones the cone made.
    let builtins_before_own = agda_tc::serialise::builtins::ordered(st.builtins());

    // The importing module's own warnings and metas, so that the `Unsupported`
    // line describes *this* file rather than the whole cone.
    let warnings_before = st.warnings().len();
    // `stDisambiguatedNames` is per module: positions of the cone's files must not
    // be read as this file's.
    st.disambiguated_names.clear();
    let cone_definitions = st.definition_count();
    // This module's own `REWRITE` rules are those logged from here on.
    st.begin_module_rewrite_rules();
    st.begin_module_display_forms();
    // `registerInteractionPoint`'s replay, **after** the cone and before this
    // module's own declarations.  Both halves of that ordering are deliberate:
    //
    //  * after the cone, because an imported module's `?` was numbered by a
    //    *different* scope check and its `InteractionId`s mean nothing here.
    //    With the registry still empty while `seed_decls` runs,
    //    `connect_interaction_point` is a no-op for all of them, so an
    //    import's hole cannot be filed against one of this file's points.
    //    (An import with a hole cannot be certified anyway — `verdict_in_cone`
    //    revokes the certificate for a cone with holes — but this keeps the
    //    numbering honest rather than relying on that.)
    //  * before `check_decls`, because `check_question_mark` connects a meta
    //    to a point that must already exist, and because the points must be
    //    there even for the declarations the elaborator never reaches.
    {
        let mut tc = Tc::new(&mut st);
        agda_tc::meta_vars::register_interaction_points(&mut tc, interaction_points);
    }
    agda_tc::opacity::register_opaque_blocks(&mut st, own);
    st.clear_scope();
    // A goal is printed in the scope and context its meta was made in, which
    // a batch run never needs; see `agda_tc::monad::state::DisplaySites`.
    // Recorded from here, because only this module's metas are goals.
    let metas_now = st.meta_count();
    // No imported module is checked after this: its second scope check has
    // nothing left to answer (`crate::imports::whole_scopes_of_import`).
    crate::imports::clear_stashed_scopes();
    // From here on (this module's own declarations) only: a warning of an
    // imported module is never printed.
    if let Some((top, print, whole, enabled, error_print)) = warning_print {
        // `unicodeOrAsciiEffect` (`Options/Base.hs:1149`): upstream switches
        // the concrete printer's glyphs as the module's options are set, so
        // a body printed while the module is checked already uses them.
        if let Some(o) = error_print.or(print) {
            agda_syntax::concrete::glyph::unsafe_set_unicode_or_ascii(if o.unicode {
                agda_syntax::concrete::glyph::UnicodeOk
            } else {
                agda_syntax::concrete::glyph::AsciiOnly
            });
        }
        st.printing.error_print_opts = error_print;
        st.printing.top_module = Some(st.side.intern_module(top));
        st.printing.def_occurrences = print.map(|_| Default::default());
        st.printing.constructor_ranges = print.map(|_| Default::default());
        st.printing.def_name_ranges = print.map(|_| Default::default());
        st.printing.print_opts = print;
        st.printing.whole_scopes = whole;
        st.printing.enabled = enabled;
    }
    // The loaded module's metas are the ones a body may print by number,
    // counted from here (`PrintSites::meta_numbers_base`), with their name
    // suggestions (`PrintSites::meta_suggestions`).
    st.printing.record_meta_suggestions = true;
    st.printing.meta_numbers_base = Some(metas_now as u64);
    st.printing.meta_numbers_unsure = None;
    // Likewise its problems (`PrintSites::problem_numbers_base`).
    st.start_problem_numbers();
    if let Some(d) = st.display.as_deref_mut() {
        d.record_sites = mode == AuditMode::Interaction;
        d.print_sites = true;
        // A declaration's leftover constraints are kept for the goal
        // buffer's `[UnsolvedConstraints]` block (see
        // `DisplaySites::defer_unsolved_constraints`); the main interaction
        // run only, never a batch run.
        d.defer_unsolved_constraints = mode == AuditMode::Interaction;
        d.meta_base = metas_now;
        // `ifTopLevelAndHighlightingLevelIs NonInteractive`: from here on
        // (the loaded module itself), never for the cone.
        if mode == AuditMode::Interaction {
            if let Some(mut log) = HIGHLIGHT_LOG.with(|c| c.borrow_mut().take()) {
                log.active = true;
                log.interactive_trivial =
                    agda_tc::interaction::highlighting::interactive_trivial(own);
                d.highlight = Some(Box::new(log));
            }
        }
    }
    {
        // `mapM_ (\ d -> generateAndPrintSyntaxInfo d Partial onlyScope) ds`
        // (`Imports.hs:1430`): after scope checking, before the first
        // declaration is checked, so the signature holds the imports only.
        let mut tc = Tc::new(&mut st);
        if agda_tc::interaction::highlighting::logging(&tc) {
            for d in own {
                agda_tc::interaction::highlighting::generate_syntax_info(
                    &mut tc,
                    d,
                    agda_tc::interaction::highlighting::HlLevel::Partial,
                );
            }
        }
    }
    // A batch run keeps a declaration's leftover constraints and goes on, as
    // upstream's `checkDecl` does; they are reported at the end
    // (`TCState::defer_unsolved_batch`).
    st.defer_unsolved_batch = mode == AuditMode::Batch;
    // This file's world merges the cone while it is scope checked, before its
    // first declaration is type-checked ([`merge_confluence_schedule`]).
    let merged: TCM<()> = match merge_checks.remove(&None) {
        Some(cs) => {
            let saved = st.rewrite_visible.take();
            let r = run_merge_checks(&mut st, &cs, &cone_order, &options_of);
            st.rewrite_visible = saved;
            r
        }
        None => Ok(()),
    };
    let outcome: TCM<()> = merged.and_then(|()| {
        let mut tc = Tc::new(&mut st);
        // `activateLoadedFileCache; cachingStarts; ...; writeToCurrentLog $
        // Pragmas opts` and `mapM_ checkDeclCached ds` (`Imports.hs:1438-1458`).
        agda_tc::interaction::highlighting::cache_pragmas(&mut tc);
        agda_tc::rules::decl::check_decls_cached(&mut tc, own)
    });
    st.defer_unsolved_batch = false;
    // The body of the type error the declarations stopped on, if the
    // failing declaration rendered one when it was checked again
    // (`agda_tc::error_pretty::render_in_place`).  Bodies are rendered for
    // this module's declarations only, and not by anything a later command
    // of an interaction session checks.
    st.printing.error_print_opts = None;
    let error_body = match (&outcome, st.printing.error_body.take()) {
        (Err(TCErr::TypeError(d)), Some(b)) if b.is_for(d) => b.body,
        _ => None,
    };
    // `highlightWarning` is `warningHighlighting' False`, which is `mempty`
    // for the unsolved warnings (`Generate.hs`: `UnsolvedConstraints`,
    // `UnsolvedMetaVariables`, `UnsolvedInteractionMetas`); this port raises
    // the first two per mutual block (`rules::decl::warn`), where upstream
    // computes them at report time, and neither prints highlighting.
    //
    // Only what `highlightWarning` sees counts: `warning'_` drops a disabled
    // warning before anything else happens (`applyWarningMode`), except the
    // exact-split ones, which are highlighted whatever the options
    // (`TypeChecking/Warnings.hs:146-152`, issue #6994).  The logged events
    // are filtered the same way, and the two multisets compared.
    let highlighted = |n: &str, en: &Option<std::rc::Rc<dyn Fn(&str) -> bool>>| {
        matches!(n, "CoverageNoExactSplit" | "InlineNoExactSplit") || en.as_ref().is_none_or(|f| f(n))
    };
    let mut raised_warnings: Vec<&'static str> = st.warnings()[warnings_before.min(st.warnings().len())..]
        .iter()
        .map(|w| w.name)
        .filter(|n| {
            // `warningHighlighting'` is `mempty` for these
            // (`Generate.hs:450-511`), and `printHighlightingInfo` sends
            // nothing for an empty map.
            !matches!(
                *n,
                "UnsolvedConstraints"
                    | "UnsolvedMetaVariables"
                    | "UnsolvedInteractionMetas"
                    | "CantGeneralizeOverSorts"
                    | "InteractionMetaBoundaries"
                    | "BuiltinDeclaresIdentifier"
                    | "UselessInline"
                    | "InversionDepthReached"
                    | "WithoutKFlagPrimEraseEquality"
                    | "ConflictingPragmaOptions"
                    | "DeprecationWarning"
                    | "UserWarning"
                    | "LibraryWarning"
                    | "ConfluenceForCubicalNotSupported"
            )
        })
        .filter(|n| highlighted(n, &st.printing.enabled))
        .collect();
    raised_warnings.sort_unstable();
    if let Some(mut log) = st.display.as_deref_mut().and_then(|d| d.highlight.take()) {
        // `highlightWarning` prints a warning's highlighting where it is
        // raised, and does so for `CoverageNoExactSplit` even when the
        // warning is off (`TypeChecking/Warnings.hs:154`, issue #6994) — so a
        // warning that is never *reported* can still change the transcript.
        // This port raises its warnings whatever the options and filters at
        // the reporting boundary; the raise sites whose highlighting is
        // ported log it (`agda_tc::interaction::highlighting::log_warning`)
        // and the pipeline drops a disabled one's.  Any other warning
        // refuses, as does a count that disagrees either way (a logged
        // warning rolled back from the sink, which upstream's IO would
        // still have printed).
        let enabled = st.printing.enabled.clone();
        let mut logged: Vec<&'static str> =
            log.events.iter().filter_map(|e| e.warning).filter(|n| highlighted(n, &enabled)).collect();
        logged.sort_unstable();
        if raised_warnings != logged {
            let mut names: Vec<&str> = raised_warnings.iter().chain(logged.iter()).copied().collect();
            names.sort_unstable();
            names.dedup();
            log.refuse(format!(
                "highlighting a load that raised a warning (highlightWarning: {}) is not ported",
                names.join(", ")
            ));
        }
        // `printUnsolvedInfo` after a load, or `handleErr`'s
        // `computeUnsolvedInfo` after a rejection: both read the state the
        // declarations left (`catchErr` keeps the failing command's state).
        let mut log = *log;
        match agda_tc::interaction::highlighting::compute_unsolved_info(&st) {
            Ok(info) => log.unsolved = info,
            Err(why) => log.refuse(why),
        }
        HIGHLIGHT_LOG.with(|c| *c.borrow_mut() = Some(log));
    }
    // `createInterface`'s `unfreezeMetas` (`Imports.hs:1469`), after the
    // module's declarations: every open meta is thawed, which is what lets a
    // later `Cmd_give` assign a hole that `checkDecl`'s `freezeMetas` froze.
    // Only an interaction load can observe it, so only one does it.
    if mode == AuditMode::Interaction {
        for i in metas_now..st.meta_count() {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            if !matches!(st.meta(m).instantiation, agda_tc::monad::base::MetaInstantiation::InstV(_)) {
                st.set_frozen(m, agda_tc::monad::base::Frozen::Instantiable);
            }
        }
    }
    // **`--allow-unsolved-metas` does not reach across an import.**
    //
    // It is the one option the post-pass audit itself reads, and the one place
    // per-module options are not enough on their own: `audit::solved_metas`
    // excuses an open meta *anywhere in the shared state* when the flag is on,
    // and the flag it reads is this file's.  Upstream runs `checkSolvedMetas`
    // once per module, under that module's own options, so an import that did
    // not ask for the flag is reported whatever the importer asked for.
    //
    // Asked here rather than in the loop above, and asked about *this
    // module's* metas rather than about the flag alone.  Both halves were
    // measured: asking in the loop is wrong because a meta an import opens can
    // be solved by a later module or by this file, and asking about the flag
    // alone refused `Agda.Primitive` — which has no metavariables at all — and
    // with it `test/Succeed/Issue1998` and `Issue2131`.
    //
    // What this does **not** cover is a live *constraint* an import left
    // behind: `audit::solved_metas` excuses those under the same flag and a
    // constraint carries no module.  In practice a live constraint comes with
    // an open meta, which is caught here; the gap is stated rather than
    // papered over.
    //
    // The converse needs nothing: an importer *without* the flag inherits the
    // import's leftovers and the audit refuses, which is an over-rejection and
    // is the direction this build is allowed to be wrong in.
    //
    // [`AuditMode::Interaction`] excuses this module's open metas exactly as
    // the flag does (they are goals, not errors), so it needs exactly the
    // same guard: an imported module's leftover meta is still the import's
    // `UnsolvedMetaVariables`, which `agda` reports when it checks that
    // import, and it must not be listed as a goal of the importing file.
    // `scripts/interaction-oracle.sh`'s `RejHoleInImportedModule` holds it.
    if opts.allow_unsolved || mode == AuditMode::Interaction {
        for (c, m) in cone.iter_mut().zip(imported.iter()) {
            if c.refusal.is_none()
                && !m.options.allow_unsolved
                && audit::any_open_meta_in(&st, c.metas.clone())
            {
                c.refusal = Some(if opts.allow_unsolved {
                    "it left a metavariable unsolved and does not use \
                     --allow-unsolved-metas, which the importing module does, \
                     so this run's post-pass audit would excuse a meta agda \
                     reports"
                        .to_owned()
                } else {
                    "it left a metavariable unsolved, which agda reports when \
                     it checks the import; an interaction load lists only the \
                     loaded module's own metas as goals"
                        .to_owned()
                });
            }
        }
    }
    // The guard promised above is discharged inside `verdict_in_cone`: an
    // uncertified cone revokes the certificate there, so every variant is
    // already decided by the time it returns.
    let stopped_on_type_error = matches!(outcome, Err(TCErr::TypeError(_)));
    let import_warning_ranges: Vec<std::ops::Range<usize>> = cone.iter().map(|c| c.warnings.clone()).collect();
    let v = verdict_in_cone(&mut st, outcome, own.len(), &cone, opts, mode);
    // `errorHighlighting e`'s `getRange e`, for the rejected load's
    // highlighting: only when the declarations themselves stopped on it.
    if let (true, Verdict::Error { range, .. }) = (stopped_on_type_error, &v) {
        HIGHLIGHT_LOG.with(|c| {
            if let Some(l) = c.borrow_mut().as_mut() {
                l.error_range = Some(range.clone());
            }
        });
    }
    (
        v,
        ConeState {
            state: st,
            cone_definitions,
            cone_warnings: warnings_before,
            import_warning_ranges,
            image_ids,
            builtins_before_own,
            error_body,
        },
    )
}

/// One line of English for why an imported module's check stopped.
fn cone_why(e: &TCErr) -> String {
    match e {
        TCErr::NotImplemented(s) => format!("{s} is not implemented"),
        TCErr::TypeError(d) => constructor_head(&d.kind),
        e => format!("{e:?}"),
    }
}

/// [`verdict`], plus the cone's own bookkeeping in the `Unsupported` detail.
///
/// Split from [`verdict`] rather than folded into it so that the single-module
/// path (`check`, `check_keeping_state`) is byte-for-byte what it was.
/// The warning `checkOptionsCompatible` raises for one of
/// `crate::imports::options_compatible`'s refusals: `CoInfectiveImport` for a
/// coinfective row ("… is not used by the import"), `InfectiveImport` for an
/// infective one.  `None` for the rows that are not a plain infective or
/// coinfective option (the erased-cubical row), which stay refusals.
fn option_incompatibility_warning(refusal: &str) -> Option<&'static str> {
    let why = refusal.strip_prefix("its options are incompatible with this module's: ")?;
    if why.ends_with("is not used by the import") {
        Some("CoInfectiveImport")
    } else if why.starts_with("the import uses --")
        || why == "this module is --cubical=no-glue and the import might contain glue"
    {
        Some("InfectiveImport")
    } else {
        None
    }
}

/// The error agda stops at when the cone's first hole `c` is an import whose
/// options clash with its importer's.
///
/// `getNonMainInterface` (`Interaction/Imports.hs:766-770`) checks the
/// imported module, then `addOptionsCompatibilityWarnings` (`:866`, `:941-976`)
/// raises `InfectiveImport` / `CoInfectiveImport` and `tcWarningsToError`
/// turns the importer's error warnings into the error, at the `import`.
/// Imports are resolved while the importer is scope checked, so nothing the
/// importer type-checks comes first; and the cone is in dependency order, so
/// every module agda checks before that `import` is ahead of `c` and clean.
///
/// What this needs of `c` itself is that agda's check of it succeeds, since
/// otherwise that module's own error is the verdict (still a rejection):
///
///  * its declarations all checked here (`incomplete` is `None`), and the
///    clash is the only thing the front end objects to; or
///  * it is one of the distribution's own modules (`lib/prim`), which agda
///    checks by construction, and what the front end objects to first is a
///    flag this build does not honour (`Agda.Builtin.Erased.Funext`'s
///    `--erased-funext`): a limit of this build, not an error of the module,
///    and so are the declarations of it this build could not check
///    (`Agda.Builtin.Erased.Quotient` under `--erased-quotients`).
///
/// And of the importer, that it raised no error warning of its own before
/// the `import` (those come first, `Fail/Issue3517`): it is the file on the
/// command line, or a cone module the front end cleared.
///
/// Every answer here is a rejection, as every answer upstream is; what the
/// conditions buy is that it is agda's error and not some other one.
fn incompatible_import_error(c: &ConeEntry, cone: &[ConeEntry]) -> Option<Verdict> {
    let (importer, why) = c.incompatibility.as_ref()?;
    let name = option_incompatibility_warning(why)?;
    let checks = match c.refusal.as_deref() {
        Some(r) if r == why => c.incomplete.is_none(),
        Some(r) => c.builtin && r.starts_with("its OPTIONS pragma asks for "),
        None => false,
    };
    let importer_clean = match importer {
        None => true,
        Some(i) => cone.iter().any(|e| &e.name == i && e.refusal.is_none()),
    };
    if !(checks && importer_clean) {
        return None;
    }
    let what = why.strip_prefix("its options are incompatible with this module's: ").unwrap_or(why);
    Some(Verdict::Error {
        name,
        message: format!(
            "Importing module {} with options incompatible with {}'s: {what}",
            c.name,
            importer.as_deref().unwrap_or("this module")
        ),
        // `getOptionsCompatibilityWarnings` runs in the importer's
        // `scopeCheckImport`, at the import statement.
        range: c.import_range.clone(),
    })
}

/// Is `refusal` the one `imports.rs` records for an import with interaction
/// points of its own and no `--allow-unsolved-metas` (`SolvedButOpenHoles`
/// upstream)?
fn is_open_holes_refusal(refusal: &str) -> bool {
    refusal.contains("interaction point(s) — holes — of its own")
        && refusal.ends_with("[SolvedButOpenHoles] for an import in that state")
}

/// `SolvedButOpenHoles x` (`Pretty/Errors.hs`), raised at the import of `x`
/// (`range`, the import statement).
fn open_holes_error(x: &str, range: agda_syntax::position::Range) -> Verdict {
    Verdict::Error {
        name: "SolvedButOpenHoles",
        message: format!(
            "{x}\ncannot be imported since it has open interaction points\n\
             (consider adding {{-# OPTIONS --allow-unsolved-metas #-}} to that module)"
        ),
        range,
    }
}

/// What a batch run rejected only for its unsolved warnings
/// (`raiseNonFatalErrors`, `Main.hs:349`) leaves for the printer: the
/// verdict's tag and range, and the ranges `getUnsolvedInteractionMetas` and
/// `getUnsolvedMetas` (`Monad/MetaVars.hs:662-669`) list, taken from the
/// same state and the same meta slice [`audit::unsolved_tag`] named the tag
/// from.  `crate::pipeline` renders the `NonFatalErrors` body from it.
#[derive(Clone, Debug)]
pub struct UnsolvedAtEnd {
    pub name: &'static str,
    pub range: agda_syntax::position::Range,
    /// The unsolved interaction points' meta ranges, `None` when one has
    /// no position or differs from its point's.
    pub holes: Option<Vec<agda_syntax::position::Range>>,
    /// The other open metas' ranges, `None` when one has no position.
    pub metas: Option<Vec<agda_syntax::position::Range>>,
}

thread_local! {
    static UNSOLVED_AT_END: std::cell::RefCell<Option<UnsolvedAtEnd>> = const { std::cell::RefCell::new(None) };
}

/// Take (and clear) the [`UnsolvedAtEnd`] of the last batch verdict.
pub fn take_unsolved_at_end() -> Option<UnsolvedAtEnd> {
    UNSOLVED_AT_END.with(|c| c.borrow_mut().take())
}

fn set_unsolved_at_end(u: Option<UnsolvedAtEnd>) {
    UNSOLVED_AT_END.with(|c| *c.borrow_mut() = u);
}

fn verdict_in_cone(
    st: &mut TCState,
    outcome: TCM<()>,
    n_decls: usize,
    cone: &[ConeEntry],
    opts: PragmaOptions,
    mode: AuditMode,
) -> Verdict {
    let v = verdict_with(st, outcome, n_decls, opts, mode);
    // **The cone's first hole is an import's type error: that is agda's
    // verdict, whatever this module did.**  `getInterface` type-checks each
    // import before the importer and raises its error, so agda stops there
    // (`Fail/Issue8454`: `[UnequalTypes]` in `Issue8454.B`).  Every module
    // before it was complete and cleared by the front end, and every
    // declaration of it before the failing one checked, so the import was
    // checked against what agda checks it against.  Batch only: the
    // interaction load renders errors through its own channel.
    if mode == AuditMode::Batch {
        let first_hole = cone.iter().find(|c| c.incomplete.is_some() || c.refusal.is_some());
        if let Some(v) = first_hole.and_then(|c| incompatible_import_error(c, cone)) {
            set_unsolved_at_end(None);
            return v;
        }
        if let Some(ConeEntry { refusal: None, incomplete_error: Some((name, message, range)), .. }) =
            first_hole
        {
            set_unsolved_at_end(None);
            return Verdict::Error { name, message: message.clone(), range: range.clone() };
        }
    }
    let detail = match v {
        Verdict::Unsupported(d) => d,
        // **An uncertified cone revokes the certificate.**  A certificate says
        // *this* module's post-passes are discharged; it says nothing about its
        // imports, and `check_decls` returning `Ok(())` over an import is not a
        // certification of that import.  There are two ways a module of the
        // cone can fail to be one, and **both** revoke:
        //
        //  * [`ConeEntry::incomplete`] — a declaration this build could not
        //    check.  The module was checked against a signature with
        //    definitions missing from it, so a name that resolved may have
        //    resolved to nothing.
        //  * [`ConeEntry::refusal`] — `crate::imports::load`'s front-end
        //    verdict on that module: its own `{-# OPTIONS #-}`, its name, its
        //    header, its declaration forms and its `errorWarnings`.  This is
        //    the half that catches a `{-# REWRITE #-}` one import away, which
        //    `scope_check_pragma` drops in silence and which no amount of
        //    type-checking the cone would have noticed.
        //
        // An empty cone is not a hole, and neither is a cone every declaration
        // of which checked *and* whose every module the front end cleared.
        //
        // The revocation goes through this function's own note below rather
        // than returning early, so the cone bookkeeping a caller reads is the
        // same either way.
        //
        // `Verdict::Goals` is revoked by exactly the same rule: its certificate
        // is the evidence that the goal list is complete, and a cone with a
        // hole in it is a signature this module was checked against with
        // definitions missing.
        v @ (Verdict::Checked(_) | Verdict::Goals(_)) => {
            let refused: Vec<&ConeEntry> =
                cone.iter().filter(|c| c.refusal.is_some()).collect();
            if cone.iter().all(|c| c.incomplete.is_none()) && refused.is_empty() {
                return v;
            }
            // `checkOptionsCompatible` (`Imports.hs:941`) raises
            // `InfectiveImport` / `CoInfectiveImport`, which are in
            // `errorWarnings`: the module is rejected for that, as agda
            // rejects it.  Only when it is the cone's one problem: every
            // module type-checked in full and every front-end refusal is one, so
            // nothing this build could not check stands between the import
            // and agda's verdict.  It is reported at the offending `import`
            // ([`ConeEntry::import_range`]).
            let all_incompatible = refused
                .iter()
                .all(|c| c.refusal.as_deref().and_then(option_incompatibility_warning).is_some());
            if let (true, true, Some(c)) =
                (cone.iter().all(|c| c.incomplete.is_none()), all_incompatible, refused.first())
            {
                if let Some(name) = c.refusal.as_deref().and_then(option_incompatibility_warning) {
                    return Verdict::Error {
                        name,
                        message: format!(
                            "Importing module {} with options incompatible with this \
                             module's: {}",
                            c.name,
                            c.refusal.as_deref().unwrap_or("?")
                        ),
                        range: c.import_range.clone(),
                    };
                }
            }
            // `tcWarningsToError`'s `(_unsolvedHoles@(_:_), []) -> typeError $
            // SolvedButOpenHoles x` (`Pretty/Warning.hs:932`): an import whose
            // only problem is its own interaction points is upstream's error
            // at the `import` (`test/Fail/Issue1296`).  Taken only when the
            // whole cone was checked and every refused member is refused for
            // exactly that, as the option-incompatibility arm above.
            let all_holes = refused
                .iter()
                .all(|c| c.refusal.as_deref().is_some_and(is_open_holes_refusal));
            if let (true, true, Some(c)) =
                (cone.iter().all(|c| c.incomplete.is_none()), all_holes, refused.first())
            {
                return open_holes_error(&c.name, c.import_range.clone());
            }
            if let Some(c) = refused.first() {
                format!(
                    "this module's own post-passes are all discharged, but the \
                     imported module {} is not certifiable by this build: {}",
                    c.name,
                    c.refusal.as_deref().unwrap_or("?")
                )
            } else {
                "this module's own post-passes are all discharged, but it was \
                 checked against an import cone with holes in it"
                    .to_owned()
            }
        }
        // **A rejection against a holey cone is not agda's rejection.**
        //
        // `Issue1550a` imports `Issue1550`, whose `{-# REWRITE x+0 #-}` this
        // build refuses (a primitive rule head).  The importer's `refl` then
        // fails with `UnequalTerms` -- because the rule it depends on is
        // missing, not because agda would fail there.  Upstream has no such
        // state to be in: `Imports.hs`'s `getInterface` either typechecks the
        // import or raises *its* error, so an importer is only ever checked
        // against a complete signature.  An error found against a signature
        // with holes in it is evidence of the hole, so it is an exit-86
        // `unimplemented`, never a 42.
        //
        // The one hole that leaves the rejection trustworthy is the cone's
        // **first**, when it is a type error: every module before it was
        // complete and cleared by the front end, so the import that raised is
        // checked against exactly what agda checks it against, and agda stops
        // at that import with an error of its own (`getInterface` raising).
        // The importer's verdict is a rejection either way, so 42 stands --
        // the same trust a 42 on that import's own file gets.  `cone` is in
        // dependency order (`crate::imports::FileImports`), so "first" is
        // conservative: a hole in a module the raising import does not even
        // import still demotes.
        Verdict::Error { name, message, range } => {
            let first_hole = cone
                .iter()
                .find(|c| c.incomplete.is_some() || c.refusal.is_some());
            match first_hole {
                None => return Verdict::Error { name, message, range },
                Some(c) if c.refusal.is_none() && c.incomplete_rejected => {
                    return Verdict::Error { name, message, range }
                }
                // The first hole is an import whose only problem is its own
                // interaction points: agda stops there, before this module,
                // with `SolvedButOpenHoles` (`tcWarningsToError`), as in the
                // post-pass arm below.
                Some(c)
                    if c.incomplete.is_none()
                        && c.refusal.as_deref().is_some_and(is_open_holes_refusal) =>
                {
                    return open_holes_error(&c.name, c.import_range.clone())
                }
                Some(c) => format!(
                    "this module raised [{name}], but against an import cone \
                     with holes in it, so the error may be the hole's rather \
                     than agda's (the first hole is {}: {})",
                    c.name,
                    c.refusal
                        .as_deref()
                        .or(c.incomplete.as_deref())
                        .unwrap_or("?")
                ),
            }
        }
    };
    if cone.is_empty() {
        return Verdict::Unsupported(detail);
    }
    let holed: Vec<&ConeEntry> = cone.iter().filter(|c| c.incomplete.is_some()).collect();
    let refused: Vec<&ConeEntry> = cone.iter().filter(|c| c.refusal.is_some()).collect();
    let defs: usize = cone.iter().map(|c| c.definitions).sum();
    // The old wording here was "none of them is certified (checkDecls
    // returning Ok is not an accept in this build, so an import cannot be one
    // either)", and a first-blocker census found it on **643 of the 1410
    // measured `Succeed` cases** — as a suffix on almost every other bucket,
    // because it was appended to *every* cone whatever was wrong with it.  It
    // is no longer true: an import cone with nothing outstanding about it now
    // certifies, so this line has to say what is outstanding about *this* one
    // or a census cannot rank anything.
    let mut note = format!(
        "{detail}; the {} imported module(s) contributed {defs} definition(s), \
         {} of them with declarations this build could not check and {} \
         refused by the front end",
        cone.len(),
        holed.len(),
        refused.len()
    );
    if let Some(c) = refused.first() {
        note.push_str(&format!(
            "; the first refusal is {}: {}",
            c.name,
            c.refusal.as_deref().unwrap_or("?")
        ));
    }
    if !holed.is_empty() {
        // Name at most three: this is one line, and the first is the one a
        // census wants to bucket on.
        let list = holed
            .iter()
            .take(3)
            .map(|c| {
                format!(
                    "{} ({} decl(s) skipped, first: {})",
                    c.name,
                    c.skipped,
                    c.incomplete.as_deref().unwrap_or("raised")
                )
            })
            .collect::<Vec<_>>()
            .join(", ");
        note.push_str(&format!(
            "; {} of them had declarations this build could not check, so the \
             signature this file was checked against has holes in it: {list}",
            holed.len()
        ));
    }
    Verdict::Unsupported(note)
}

/// Everything the `Unsupported` line says about a run that finished without
/// raising but whose post-pass ledger is not complete — kept as a named type
/// so the "what still stops this being a success" reasoning has one place to
/// live.
struct Driverless {
    /// The rows of [`audit::Ledger`] that were not discharged, joined.
    missing: String,
    /// Metavariables still open at the end.
    open_metas: usize,
    /// Declarations handed to `check_decls`.
    decls: usize,
}

impl Driverless {
    fn why(&self) -> String {
        let mut why = format!(
            "{} declaration(s) checked and nothing objected, but the post-pass \
             audit could not discharge {}",
            self.decls, self.missing
        );
        if self.open_metas > 0 {
            why.push_str(&format!("; {} metavariable(s) still open", self.open_metas));
        }
        why
    }
}

#[allow(dead_code)] // Reached through `check_keeping_state`; see `check`.
fn verdict(st: &mut TCState, outcome: TCM<()>, n_decls: usize, opts: PragmaOptions) -> Verdict {
    verdict_with(st, outcome, n_decls, opts, AuditMode::Batch)
}

/// The verdict for one module: the certificate, or why there is none.
///
/// # A parameter that was removed
///
/// This used to take `warnings_before`, documented as the reason "an imported
/// module's warnings are not reported as this file's".  It was spelled
/// `_warnings_before` and read by nothing, so the sentence was not merely
/// stale — it described a property no code had.  The boundary is real and it
/// is now kept where it is used: [`ConeState::cone_warnings`], which
/// [`ConeState::own_warnings`] slices at and `crate::pipeline` prints from.
fn verdict_with(
    st: &mut TCState,
    outcome: TCM<()>,
    n_decls: usize,
    opts: PragmaOptions,
    mode: AuditMode,
) -> Verdict {
    set_unsolved_at_end(None);
    let err = match outcome {
        Ok(()) => {
            // `tcWarningsToError` (`Pretty/Warning.hs:926`,
            // `Imports.hs:769`): an error warning the type checker recorded
            // and went on from is the rejection, named after the least one.
            // The ledger below is poisoned by the same state
            // ([`audit::audit_in`]), so this only names what could not be
            // certified anyway.
            //
            // An interaction load lists such warnings in the goal buffer's
            // `———— Error ———` block (`getAllWarnings`, `Info_AllGoalsWarnings`)
            // and goes on to its goals.  This build does that for the two it
            // can tie to the definitions they are about
            // ([`audit::error_warning_excuses`]): every other row of the
            // ledger is still audited, those definitions are excused from the
            // one row their warning reports, and the answer is goals, never
            // `Checked`.
            let mut excuses: Option<audit::Excuses> = None;
            if let Some((name, range, message)) = audit::recorded_error_warning(st) {
                match mode {
                    AuditMode::Batch => {
                        crate::warnings::mark_non_fatal_failure();
                        return Verdict::Error {
                            name,
                            message: audit::non_fatal_errors_message(st, message),
                            range,
                        }
                    }
                    AuditMode::Interaction => match audit::error_warning_excuses(st) {
                        Ok(x) => excuses = Some(x),
                        Err(why) => {
                            return Verdict::Unsupported(format!(
                                "the load recorded the error warning {name}, which the goal \
                                 buffers list as a non-fatal error, and {why}"
                            ))
                        }
                    },
                }
            }
            // The success arm.  `Ok(())` out of `check_decls` is necessary and
            // *not* sufficient: what decides is whether all six post-passes
            // `errorWarnings` covers have positive evidence behind them.  See
            // the module documentation, and the 64 `test/Fail` cases the
            // previous "nothing objected" arm accepted.
            // A load that kept a declaration's leftover constraints
            // (`DisplaySites::defer_unsolved_constraints`) stands behind one
            // answer only: goals plus those constraints.  If a later
            // declaration solved them all, the batch run (which rejects at
            // the declaration) and the load would disagree; say nothing.
            // A batch run that kept a declaration's constraints
            // (`TCState::defer_unsolved_batch`) says the same: a later
            // declaration solving them is upstream's behaviour too, but
            // this build stood behind rejecting them before it went on, and
            // an accept it reaches only by going on is not one it vouches for.
            if std::env::var_os("RAGDA_UNSOLVED_DUMP").is_some() {
                dump_unsolved(st);
            }
            let deferred = st.display.as_deref().is_some_and(|d| d.deferred_constraints)
                || st.batch_deferred_constraints;
            if deferred && audit::live_constraints(st) == 0 {
                return Verdict::Unsupported(
                    "a declaration's unsolved constraints were kept for the goal buffer and \
                     a later declaration solved them, which the batch run never gets to"
                        .to_owned(),
                );
            }
            // Under `--allow-unsolved-metas` the batch run carries leftovers
            // on as well, and the audit's `checkSolvedMetas` row discharges
            // live constraints there (upstream accepts with warnings).  This
            // build does not vouch that its leftover constraints are
            // upstream's: such a run ends
            // in a hard error later, or here, never in an accept.
            //
            // Except where all it carried on, and all that is live now, are
            // holes' boundary faces (`?0 i0 = base`,
            // `agda_tc::constraints::inert_boundary_constraint`): upstream
            // postpones those for good (`isFaceConstraint`, `MetaVars.hs:1830`)
            // and accepts with them under the flag (1lab `Talks.Topos2024`).
            let inert_only = !st.batch_deferred_not_inert && {
                let live: Vec<_> = st.live_constraints().collect();
                let mut tc = Tc::new(st);
                live.into_iter()
                    .all(|c| agda_tc::constraints::inert_boundary_constraint(&mut tc, c))
            };
            if st.batch_deferred_constraints && opts.allow_unsolved && !inert_only {
                return Verdict::Unsupported(
                    "--allow-unsolved-metas: a declaration's unsolved constraints were \
                     carried on, and this build does not vouch that they are upstream's"
                        .to_owned(),
                );
            }
            let ledger = match &excuses {
                None => audit::audit_in(st, opts, mode),
                Some(x) => audit::audit_excusing(st, opts, mode, x),
            };
            if excuses.is_some() {
                // The error block is what upstream prints in place of a
                // success, beside the goals, or alone as `*All Errors*` when
                // the module has none (`Info_AllGoalsWarnings` with no goals:
                // `formatWarningsAndErrors` titles it " Errors").
                return match ledger.certify() {
                    Ok(cert) => Verdict::Goals(cert),
                    Err(missing) => Verdict::Unsupported(format!(
                        "the load recorded error warnings, and with their definitions \
                         excused the audit could not discharge {missing}"
                    )),
                };
            }
            // `checkSolvedMetas` is the only row left, in a batch run without
            // `--allow-unsolved-metas`: every other post-pass is discharged,
            // and what remains is exactly what `getAllUnsolvedWarnings` turns
            // into warnings and `raiseNonFatalErrors` (`Main.hs:349`) into the
            // rejection.  It is a rejection, so it cannot be a wrong accept;
            // the tag is the first of the three in `NonFatalErrors`' order
            // ([`audit::unsolved_tag`]).  A cone with holes still demotes it
            // to `Unsupported` in [`verdict_in_cone`].
            // Two failures of other rows are the unsolved state itself, not a
            // separate verdict upstream would report: a termination walk that
            // stopped at an unsolved metavariable (upstream's checker reads it
            // as no call, `TermCheck.hs:1214`, and the module is rejected for
            // the meta), and a function whose definition upstream postponed as
            // a live `CheckFunDef` constraint (never checked there either, and
            // reported as `[UnsolvedConstraints]`).  Both rows still fail, so
            // nothing here can certify; they only let the rejection be named.
            let termination_ok = match &ledger.termination {
                Ok(_) => true,
                Err(m) => m == audit::UNSOLVED_META_HIDES_CALL || m == audit::UNSOLVED_SORT_META_HIDES_CALL,
            };
            let coverage_ok = match &ledger.coverage {
                Ok(_) => true,
                Err(m) => m.starts_with(audit::PENDING_DEFINITION),
            };
            let only_unsolved = mode == AuditMode::Batch
                && !opts.allow_unsolved
                && ledger.solved_metas.is_err()
                && ledger.positivity.is_ok()
                && ledger.data_universe.is_ok()
                && termination_ok
                && coverage_ok
                && ledger.confluence.is_ok();
            if only_unsolved {
                let rs = audit::live_constraint_ranges(st);
                if let Some((name, range)) =
                    audit::unsolved_tag(st, rs)
                        .or_else(|| audit::instance_tie_tag(st, &[]))
                {
                    // The unsolved warnings are error warnings: upstream
                    // rejects with `NonFatalErrors` at the end of the module.
                    if mode == AuditMode::Batch {
                        crate::warnings::mark_non_fatal_failure();
                        let (holes, metas) = audit::unsolved_meta_ranges(st);
                        set_unsolved_at_end(Some(UnsolvedAtEnd { name, range: range.clone(), holes, metas }));
                    }
                    return Verdict::Error { name, message: String::new(), range };
                }
            }
            return match ledger.certify() {
                // `Cmd_load` with holes: the same certificate, but the metas
                // it excused are goals and the module is not a success.  See
                // [`Verdict::Goals`].  `--allow-unsolved-metas` keeps its own
                // meaning (exit 0) in either mode, which is upstream's: the
                // flag removes the three names from the warning set, so
                // `Cmd_load` lists the metas *and* the batch run accepts.
                Ok(cert)
                    if mode == AuditMode::Interaction
                        && (audit::has_unsolved(st) || audit::live_constraints(st) > 0) =>
                {
                    Verdict::Goals(cert)
                }
                Ok(cert) => Verdict::Checked(cert),
                Err(missing) => Verdict::Unsupported(
                    Driverless {
                        missing,
                        open_metas: st.open_metas().count(),
                        decls: n_decls,
                    }
                    .why(),
                ),
            };
        }
        Err(e) => e,
    };
    // A load that kept a declaration's unsolved constraints and then failed:
    // upstream prints them as warnings beside the error, which the rejected
    // load's report does not render.
    if st.display.as_deref().is_some_and(|d| d.deferred_constraints) {
        return Verdict::Unsupported(format!(
            "a declaration's unsolved constraints were kept for the goal buffer and the \
             load then failed ({}); the error's warnings block is not rendered",
            unfinished(st, &err)
        ));
    }

    // An error after a recorded error warning: upstream prints the warnings
    // of the state first (`Main.hs:462`, `getAllWarningsOfTCErr`), so the
    // first `error: [...]` is the warning's.
    //
    // For a refusal too.  The warning is in the state, so no enclosing
    // `catchTC` or speculation dropped it, here or upstream; whatever
    // upstream does where this build refused, it ends in a rejection that
    // prints this warning.  The name can be off (upstream may go on to
    // record a warning with a smaller range), which is the name this build
    // gave before the site went on from its warning.  Without this, a
    // converted site followed by a refusal would turn a 42 into an 86.
    // The warnings of a declaration that then failed survive its undo
    // (`TCState::rollback_keeping_error_warnings`).
    if mode == AuditMode::Batch {
        if let Some((name, range, message)) = audit::recorded_error_warning(st) {
            return Verdict::Error { name, message, range };
        }
    }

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
        // `UnsolvedConstraints` / `UnsolvedMetas` out of
        // `rules::decl::check_solved` (or an escaping `noConstraints`): in a
        // batch run without `--allow-unsolved-metas` this is a rejection
        // upstream too -- the leftover constraint becomes the
        // `UnsolvedConstraints` warning that `raiseNonFatalErrors` raises.
        // `UnsolvedMetas` carries the metas of postponed type-checking
        // problems, which upstream are still-live `UnBlock` constraints, whose
        // range is `noRange` (`Monad/Base.hs:1739`).  The tag is whichever of the
        // three unsolved warnings `NonFatalErrors` prints first
        // ([`audit::unsolved_tag`]).  Known imprecision: upstream reports
        // these at the end of the module, so a later declaration's hard
        // error would be reported instead, and a constraint this port fails
        // to solve becomes a rejection agda does not make (a Succeed case
        // moving 86 -> 42, never to 0).
        if let agda_tc::monad::base::TypeError::UnsolvedConstraints(cs) = &data.kind {
            dump_constraints(st, cs);
        }
        // `RAGDA_DUMP_CONSTRAINTS` also shows the raw error, for triage.
        if std::env::var_os("RAGDA_DUMP_CONSTRAINTS").is_some() {
            use agda_syntax::common::pretty::render;
            let t = |x: agda_tc::syntax_internal::TermId| render(&agda_tc::pretty::raw_term(&st.terms, x));
            match &data.kind {
                agda_tc::monad::base::TypeError::UnequalTerms { cmp, lhs, rhs, ty, .. } => {
                    let ty = ty.as_ref().map(|y| t(y.get().term)).unwrap_or_default();
                    eprintln!("[error] UnequalTerms {cmp:?} {} =?= {} : {ty}", t(lhs.get()), t(rhs.get()));
                }
                agda_tc::monad::base::TypeError::InstanceNoCandidate(ty, cands) => {
                    let names: Vec<String> =
                        cands.iter().map(|q| st.terms.qname(*q).to_string()).collect();
                    eprintln!("[error] InstanceNoCandidate {} candidates {names:?}", t(ty.get().term));
                }
                agda_tc::monad::base::TypeError::UnsolvedMetas(ms) => {
                    for m in ms {
                        let mv = st.meta(*m);
                        let what = match &mv.instantiation {
                            agda_tc::monad::base::MetaInstantiation::PostponedTypeCheckingProblem(p) => {
                                let c = st.problem_closure(*p);
                                let e = match &c.value {
                                    agda_tc::monad::state::TypeCheckingProblem::CheckExpr { expr, ty, .. } => format!(
                                        " expr {:?} : {}",
                                        st.exprs.get(*expr),
                                        render(&agda_tc::pretty::raw_term(&st.terms, ty.get().term))
                                    ),
                                    _ => String::new(),
                                };
                                format!("{:?}{e}", c.value).chars().take(3000).collect::<String>()
                            }
                            other => format!("{other:?}"),
                        };
                        eprintln!(
                            "[error] unsolved {m:?} at {:?} frozen {:?}: {what}",
                            st.side.range(mv.info.range),
                            mv.frozen
                        );
                    }
                }
                k => eprintln!("[error] {}", format!("{k:?}").chars().take(2000).collect::<String>()),
            }
        }
        if mode == AuditMode::Batch && !opts.allow_unsolved {
            let ranges: Option<Vec<Option<agda_syntax::position::Range>>> = match &data.kind {
                agda_tc::monad::base::TypeError::UnsolvedConstraints(cs) => {
                    Some(cs.iter().map(|c| audit::constraint_range(st, *c)).collect())
                }
                agda_tc::monad::base::TypeError::UnsolvedMetas(ms) => {
                    Some(ms.iter().map(|_| Some(agda_syntax::position::Range::None)).collect())
                }
                _ => None,
            };
            if let Some(mut rs) = ranges {
                rs.extend(audit::live_constraint_ranges(st));
                let cs: &[agda_tc::monad::state::ConstraintId] = match &data.kind {
                    agda_tc::monad::base::TypeError::UnsolvedConstraints(cs) => cs,
                    _ => &[],
                };
                if let Some((name, range)) =
                    audit::unsolved_tag(st, rs).or_else(|| audit::instance_tie_tag(st, cs))
                {
                    return Verdict::Error { name, message: String::new(), range };
                }
            }
        }
        // The one `UnsolvedConstraints` shape this crate does vet: every
        // leftover constraint is an `IsEmpty` blocked on `neverUnblock`.
        // `agda_tc::empty` posts that only for an absurd pattern whose split
        // the unifier certified as upstream's `UnificationStuck` with no meta
        // in sight (`Empty.hs:94-96`), which upstream can never discharge
        // either, so the module is rejected there with this tag.  The one
        // imprecision is the reporting scope (per declaration here, per
        // module upstream): a later declaration's hard error would be
        // reported instead upstream.  It is a rejection either way.
        if let agda_tc::monad::base::TypeError::UnsolvedConstraints(cs) = &data.kind {
            // The error names constraints of the state it was raised in; a
            // rollback since may have taken them out of this one.
            if cs.iter().any(|c| st.try_constraint(*c).is_none()) {
                return Verdict::Unsupported(
                    "the unsolved constraints this error names were rolled back with the declaration".into(),
                );
            }
            // Not under `--allow-unsolved-metas`, where upstream reports the
            // leftover as a warning and accepts (`Succeed/Issue2849`).
            //
            // Nor while a metavariable or interaction point is open anywhere
            // in the state.  Upstream reports the three unsolved warnings
            // together at the end of the module, in range order
            // ([`audit::unsolved_tag`], `Ord TCWarning`, Monad/Base.hs:5583),
            // so an open meta of an earlier declaration puts
            // `[UnsolvedMetaVariables]` first (`Fail/Issue452`; twin
            // `scripts/fail-reason-oracle/cases/RejEarlierMetaThenStuckAbsurd`),
            // and the batch path records no meta ranges to compare.
            let all_never_empty = !st.pragma_options().allow_unsolved
                && !audit::has_unsolved(st)
                && !cs.is_empty()
                && cs.iter().all(|c| {
                    let pc = st.constraint(*c);
                    matches!(pc.constraint.value, agda_tc::monad::state::Constraint::IsEmpty(..))
                        && pc.unblocker.is_never()
                });
            if all_never_empty {
                return Verdict::Error {
                    name: "UnsolvedConstraints",
                    message: type_error_message(&data.kind),
                    range: error_range(st, data),
                };
            }
        }
        if let Some(name) = type_error_name(&data.kind) {
            return Verdict::Error {
                name,
                message: type_error_message(&data.kind),
                range: error_range(st, data),
            };
        }
    }
    Verdict::Unsupported(unfinished(st, &err))
}

/// `getRange` of a type error: `envRange` where it was raised.  A batch run
/// keeps that in `cold.range` only at the few sites that set it; elsewhere it
/// is the range of the call chain the error carries
/// ([`agda_tc::monad::base::call_chain_range`]).  `noRange` when a frame of
/// that chain has a range this port does not compute.
fn error_range(st: &TCState, data: &agda_tc::monad::base::TypeErrorData) -> agda_syntax::position::Range {
    let own = st.side.range(data.range);
    if !matches!(own, agda_syntax::position::Range::None) {
        return own.clone();
    }
    agda_tc::monad::base::call_chain_range(st, data.call.as_deref()).unwrap_or(agda_syntax::position::Range::None)
}

/// The `unimplemented` detail for a run that failed for a reason we cannot
/// attribute to the program.
fn unfinished(st: &TCState, e: &TCErr) -> String {
    let why = match e {
        TCErr::NotImplemented(s) => format!("{s} is not implemented"),
        TCErr::PatternErr(_) => "a constraint was never unblocked".to_owned(),
        TCErr::DepthExceeded(_) => "the recursion budget ran out".to_owned(),
        // `NoSuchName` is not an upstream `TypeError` constructor at all (see
        // its doc comment in `agda_tc::monad::base`), and it is not a type
        // error: it means the scope checker resolved a name that the signature
        // has no `Definition` for.  A first-blocker census of `~/agda/test` put
        // **322 of 1994 `Succeed` files and 172 of 1849 `Fail` files** on this
        // one raise site — the largest single blocker in either corpus — and
        // attributed all 494 of them to a naming gap they had nothing to do
        // with.  The cause was that an imported module contributed no
        // signature at all; [`check_cone`] is the fix, and what survives it is
        // a genuinely missing *definition*, which is why the name is printed.
        TCErr::TypeError(d) => match &d.kind {
            // The import cone is now elaborated (`check_cone`), so the old
            // wording — "agda-cli::imports never type-checks an import" — is
            // no longer the reason, and the *name* is: what is left here is a
            // declaration of an imported module that this build skipped, or a
            // name of this file's own that no rule defined.  Printing it is
            // what lets a census rank the missing pass rather than the
            // symptom; `Terms::qname` is the only place the spelling survives,
            // and this line is compared against no golden (see the note on
            // `constructor_head`).
            agda_tc::monad::base::TypeError::NoSuchName(q) => format!(
                "the name {} is in scope but has no definition in the \
                 signature: either a rule that would have defined it is not \
                 ported, or it belongs to an imported module whose own check \
                 skipped the declaration that defines it",
                st.terms.qname(*q)
            ),
            k => other_type_error(st, k),
        },
        e => format!("{e:?}"),
    };
    let open = st.open_metas().count();
    if open > 0 {
        format!("{why}; {open} metavariable(s) still open (agda_tc::rules::decl)")
    } else {
        format!("{why} (agda_tc::rules::decl)")
    }
}

/// The `unimplemented` detail for a `TypeError` that is neither `NoSuchName`
/// nor a constructor [`NAMES`] vets.
///
/// Split out of [`unfinished`] when the `NoSuchName` arm grew a body of its
/// own; the text and the reasoning behind it are unchanged.
///
/// `GenericError` carries the *text* of the rejection, and that text is the
/// only thing that says which of `agda-tc`'s ~25 remaining catch-all raise
/// sites fired.  Without it a census can rank "GenericError" but cannot act on
/// the ranking: every one of the 64 `test/Fail` cases blocked here looked
/// identical from the outside, and identifying them meant cross-referencing
/// goldens by hand.  This line is `ragda`'s own diagnostic channel and is
/// compared against no golden (see the note on [`constructor_head`]), so
/// quoting the text is safe here in a way that printing a *tag* would not be.
///
/// `UnsolvedConstraints` gets the same treatment for the same reason, and it
/// was measured before it was written: a first-blocker census over both
/// corpora put **51 `test/Fail` and 60 `test/Succeed` cases** on that one
/// constructor, all of them indistinguishable from the outside.  The
/// constructor alone cannot say whether the leftover constraint is upstream's
/// own verdict (a `ValueCmp` re-parked by the occurs check — see
/// `agda_tc::rules::decl::check_solved`) or this port parking a comparison it
/// has not been taught, and those are the two cases a census has to separate
/// before a name can be vetted.  So the line carries the *shape* of every
/// stuck constraint: its `Constraint` constructor and its `Blocker`.
fn other_type_error(st: &TCState, k: &agda_tc::monad::base::TypeError) -> String {
    match k {
        agda_tc::monad::base::TypeError::GenericError(m) => format!(
            "reported GenericError({m:?}), which is agda-tc's catch-all: no \
             `.err` in test/Fail contains [GenericError], so the constructor \
             carries no verdict this build will stand behind"
        ),
        agda_tc::monad::base::TypeError::UnsolvedConstraints(cs) => {
            dump_constraints(st, cs);
            format!(
            "reported UnsolvedConstraints{{{}}}, but it is not a verdict this \
             build will stand behind (the constructor is not in agda-cli's \
             vetted table, so printing its name would be a guess at the \
             golden's tag)",
            stuck_shapes(st, cs),
            )
        }
        // `__IMPOSSIBLE__` carries the source location that raised it — that
        // is the whole point of `#[track_caller]` on
        // `monad::base::impossible` — and "Impossible" alone answers no
        // question at all, which is the defect this function's own note
        // complains of for the other constructors.  Upstream prints the same
        // thing ("Location of the error: src/full/…").  It is spelled here
        // rather than in [`constructor_head`] so that it cannot reach
        // [`type_error_name`]'s lookup against [`NAMES`].
        agda_tc::monad::base::TypeError::Impossible(loc) => format!(
            "reported Impossible at {}:{}, which is this port's \
             `__IMPOSSIBLE__`: a case its author argued was unreachable",
            loc.file(),
            loc.line(),
        ),
        k => format!(
            "reported {}, but it is not a verdict this build will stand behind \
             (the constructor is not in agda-cli's vetted table, so printing \
             its name would be a guess at the golden's tag)",
            // `constructor_head`, not `type_error_name`: the point of this
            // line is to say *which* constructor was refused, so that a sweep
            // can rank the refusals and the next variant to vet is a measured
            // choice rather than a guess.  `type_error_name` returns `None`
            // for exactly the constructors this arm reports, so it printed "a
            // type error" for every one of them and the line answered no
            // question at all.
            constructor_head(k),
        ),
    }
}

/* -------------------------------------------------------------------------- */
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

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
    head_of(k)
}

/// [`constructor_head`], for any `Debug` enum.
///
/// The same trick, and the same limitation: it is only the *spelling*, so it
/// belongs in the `unimplemented` line and never in `error: [...]`.
fn head_of<T: std::fmt::Debug>(x: &T) -> String {
    let s = format!("{x:?}");
    s.split(['(', ' ', '{']).next().unwrap_or("").to_owned()
}

/// `RAGDA_DUMP_CONSTRAINTS=1`: print every stuck constraint to stderr in the
/// raw debug syntax (`agda_tc::pretty::raw_term`).  A triage aid only; it
/// never touches stdout, which is compared against goldens.
fn dump_constraints(st: &TCState, cs: &[agda_tc::monad::state::ConstraintId]) {
    if std::env::var_os("RAGDA_DUMP_CONSTRAINTS").is_none() {
        return;
    }
    use agda_syntax::common::pretty::render;
    use agda_tc::monad::state::Constraint as C;
    use agda_tc::pretty::raw_term;
    let t = |x: agda_tc::syntax_internal::TermId| render(&raw_term(&st.terms, x));
    for c in cs {
        // A rollback since the error was raised may have removed it.
        if !st.constraint_is_live(*c) {
            eprintln!("[constraint] {c:?} is gone (rolled back)");
            continue;
        }
        let pc = st.constraint(*c);
        let body = match &pc.constraint.value {
            C::ValueCmp { cmp, lhs, rhs, ty, .. } => format!(
                "ValueCmp {cmp:?} {} =?= {} : {}",
                t(lhs.get()),
                t(rhs.get()),
                t(ty.get().term)
            ),
            C::SortCmp { cmp, lhs, rhs } | C::LevelCmp { cmp, lhs, rhs } => {
                format!("Sort/LevelCmp {cmp:?} {} =?= {}", t(lhs.get()), t(rhs.get()))
            }
            other => format!("{other:?}"),
        };
        eprintln!("[constraint] {c:?} in {:?} {body}  -- blocked {:?}", pc.problems, pc.unblocker);
    }
    // The raw printer does not instantiate, so say which metas are still open.
    let open: Vec<u64> = st.open_metas().map(|m| m.id).collect();
    eprintln!("[open metas] {open:?}");
}

/// `RAGDA_UNSOLVED_DUMP`: what the end of a run leaves unsolved, one line
/// per item (open metas, unsolved interaction points, live constraints),
/// for comparing with `agda`'s unsolved warnings.  Diagnostic only.
fn dump_unsolved(st: &TCState) {
    // `getUnsolvedMetas = getUniqueMetasRanges (openMetas \\ interactionMetas)`.
    let ims: Vec<agda_syntax::common::MetaId> = st
        .interaction_points()
        .filter(|(_, ip)| !ip.solved)
        .filter_map(|(_, ip)| ip.meta)
        .collect();
    for m in st.open_metas() {
        if ims.contains(&m) {
            continue;
        }
        let mv = st.meta(m);
        eprintln!(
            "UNSOLVED meta {} {:?} {:?}",
            st.side.range(mv.info.range),
            mv.kind,
            std::mem::discriminant(&mv.instantiation)
        );
    }
    for (_, ip) in st.interaction_points() {
        if !ip.solved {
            eprintln!("UNSOLVED ip {}", st.side.range(ip.range));
        }
    }
    // With `RAGDA_DUMP_CONSTRAINTS` as well: each constraint's body.
    let live: Vec<_> = st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
    dump_constraints(st, &live);
    for c in live {
        let pc = st.constraint(c);
        // `interestingConstraint`: an `UnBlock` is printed only for a
        // postponed `DisambiguateConstructor`, which is not told apart here.
        let kind = match &pc.constraint.value {
            agda_tc::monad::state::Constraint::UnBlock(m) => match &st.meta(*m).instantiation {
                agda_tc::monad::base::MetaInstantiation::PostponedTypeCheckingProblem(_) => "constraint-unblock-postponed",
                _ => continue,
            },
            _ => "constraint",
        };
        let r = audit::constraint_range(st, c)
            .map_or_else(|| "-".to_owned(), |r| r.to_string());
        eprintln!(
            "UNSOLVED {kind} {}/{} {r}",
            head_of(&pc.constraint.value),
            head_of(&pc.unblocker)
        );
    }
}

/// The constructor and blocker of every constraint an `UnsolvedConstraints`
/// names, as `Kind/Blocker` pairs joined by `, `.
///
/// Diagnostic only — see [`other_type_error`].  Both halves matter: the
/// `Constraint` constructor says *what* was parked and the `Blocker` says
/// whether anything could ever have woken it.  `agda_tc::rules::decl`'s note
/// on `check_solved` turns on exactly that distinction (upstream's occurs
/// check parks a `ValueCmp` on an ordinary meta, not on `neverUnblock`), so a
/// census that cannot see it cannot check the note.
fn stuck_shapes(st: &TCState, cs: &[agda_tc::monad::state::ConstraintId]) -> String {
    let mut v: Vec<String> = cs
        .iter()
        .map(|c| {
            // A rollback since the error was raised may have taken it out of
            // the arena (`dump_constraints` checks the same); indexing it
            // panicked on a cubical-categorical-logic load.
            if !st.constraint_is_live(*c) {
                return "rolled-back".to_owned();
            }
            let pc = st.constraint(*c);
            format!("{}/{}", head_of(&pc.constraint.value), head_of(&pc.unblocker))
        })
        .collect();
    v.sort();
    v.dedup();
    v.join(", ")
}


/// The body under the `error: [Name]` header, as far as it can be printed
/// from the error alone.
///
/// Always empty, and deliberately: printing the `Debug` form would not be
/// Agda's wording — it would corrupt exactly the stdout comparison the header
/// exists to make possible.  A body needs the error's closure (context,
/// scope, the innermost call), which a batch run does not record; the
/// constructors `agda_tc::error_pretty` renders (`UnequalTerms`,
/// `UnequalTypes`) get theirs from a second check of the failing declaration
/// (`ConeState::error_body`), which `crate::pipeline`'s `error_body` fills
/// this empty message in with.  Same reasoning as
/// `crate::pipeline`'s note on `ScopeError` bodies.
///
/// The one exception is [`TypeError::Rendered`](agda_tc::monad::base::TypeError::Rendered),
/// whose body was rendered, as upstream prints it, where it was raised.
fn type_error_message(k: &agda_tc::monad::base::TypeError) -> String {
    match k {
        agda_tc::monad::base::TypeError::Rendered { body, .. } => body.to_string(),
        _ => String::new(),
    }
}

/* -------------------------------------------------------------------------- */
/* The post-pass audit                                                        */
/* -------------------------------------------------------------------------- */

/// Whether every post-pass `errorWarnings` covers has actually been discharged
/// for the module that was just checked.
///
/// A separate `mod` rather than a handful of free functions, and that is
/// load-bearing: [`Certificate`]'s field is private *to this module*, so
/// nothing in `crate::typecheck` — not even [`verdict`] — can build one.  The
/// only way to get a `Certificate`, and therefore the only way to get a
/// [`Verdict::Checked`], is to hand [`Ledger::certify`] a ledger whose six
/// rows are all `Ok`.
mod audit {
    use agda_tc::monad::base::{MetaInstantiation, Tc};
    use agda_tc::monad::state::{DefId, Definition, Defn, FunctionFlags, TCState};
    use agda_tc::syntax_internal::{
        ClauseRecursive, Elim, LevelId, Pattern, QNameId, Sort, SortId, Term, TermId, Tier,
    };
    use std::collections::{HashMap, HashSet};

    /* ---------------------------------------------------------------------- */
    /* The certificate                                                        */
    /* ---------------------------------------------------------------------- */

    /// Evidence that all six post-passes are discharged for one module.
    ///
    /// The field is private to `mod audit` and there is no public constructor,
    /// no `Default` and no `Clone`, so a `Certificate` **cannot be produced
    /// outside [`Ledger::certify`]**.  That is the structural half of "a false
    /// success is unrepresentable": `Verdict::Checked` takes one by value,
    /// `pipeline::typecheck` is the only reader, and there is no path from
    /// "a pass did not run" to a value of this type.
    pub struct Certificate {
        /// One line per pass, for `-v1` and for the tests.
        rows: Vec<String>,
    }

    impl Certificate {
        /// The six rows, for tracing.  Deliberately not `Display`: this is a
        /// diagnostic, never part of Agda's stdout.
        pub fn rows(&self) -> &[String] {
            &self.rows
        }

        /// Replay a certificate that a **validated** interface image recorded.
        ///
        /// # Why this is not a hole in the argument above
        ///
        /// The claim this module makes is that a `Certificate` cannot exist
        /// unless six post-passes were discharged.  This function does not
        /// weaken it, because of what its argument is.  A
        /// [`CertificateRecord`] has a private field, no public constructor
        /// and no `From<Vec<String>>`; the sole way to obtain one is
        /// `agda_tc::serialise::decode_module`, which yields it only after
        ///
        /// * the 24-byte prefix carries this build's `FORMAT_ID`,
        /// * the `HEADER` section's shape hash equals this build's
        ///   `SHAPE_HASH`, and
        /// * **every** section body hashes to what the header's checksum table
        ///   says it does.
        ///
        /// So possessing one is evidence that some run of a binary with this
        /// format id and this shape hash held a real `Certificate` and asked
        /// for it to be written down.  The caller (`crate::iface`) adds the
        /// facts the image cannot check about itself — the source hash, the
        /// option fingerprint, and the hash of every module in the recorded
        /// cone — before it gets here.
        ///
        /// What this is emphatically *not* is a constructor from rows.  It
        /// takes no `Vec<String>`, and `rows` stays private, so no caller can
        /// assemble the six lines and hand them over.  The rows are carried
        /// through verbatim because they are the audit trail: `-v1` on a warm
        /// run prints the *original* check's rows, not a re-derivation, which
        /// is the only honest thing it could print.
        ///
        /// The remaining trust is in the bytes on disk: someone who can write
        /// the cache directory can forge an interface.  That is the same trust
        /// model upstream has — an `.agdai` is a local cache, not a signed
        /// artefact — and it is stated here rather than left implicit.
        pub fn replayed(rec: &agda_tc::serialise::CertificateRecord) -> Certificate {
            Certificate {
                rows: rec.rows().to_vec(),
            }
        }
    }

    /// How one post-pass's obligation was discharged.
    ///
    /// Two ways, and **both are positive**: either the pass ran and left its
    /// result in the `TCState`, or this auditor proved by its own
    /// re-derivation that the pass had nothing to do.  "Nothing objected" is
    /// not one of them.
    pub enum Discharge {
        /// The pass ran and recorded a passing result in the state.  The
        /// string names what the result was read out of.
        Ran(&'static str),
        /// The pass did not run, and the auditor established here — not
        /// elsewhere, and not by trusting another module's guard — that its
        /// obligation is empty for this module.  The string is the theorem.
        Vacuous(&'static str),
        /// The pass did not run because the **user cancelled it** with a
        /// pragma, and `agda` accepts that.
        ///
        /// This is neither [`Discharge::Ran`] nor [`Discharge::Vacuous`] and
        /// must not be spelled as either.  `Ran` would claim a check that did
        /// not happen — the `terminates: Some(true)`-as-a-literal shape.
        /// `Vacuous` would claim the obligation was empty, when in fact it was
        /// waived: `{-# NO_POSITIVITY_CHECK #-}` on a genuinely non-positive
        /// datatype is exactly the case where the obligation is *not* empty and
        /// the module is still accepted.
        ///
        /// Certifying it is right because it is what `agda` does (measured
        /// 2026-09-26: exit 0 plain, exit 42 under `--safe` with
        /// `SafeFlagNoPositivityCheck`, and ragda already matches the `--safe`
        /// half).  What the certificate must not do is *lie about which* it
        /// was, which is the whole reason this variant exists.
        Cancelled(&'static str),
    }

    impl Discharge {
        fn describe(&self) -> &'static str {
            match self {
                Discharge::Ran(s) | Discharge::Vacuous(s) | Discharge::Cancelled(s) => s,
            }
        }
        fn how(&self) -> &'static str {
            match self {
                Discharge::Ran(_) => "ran",
                Discharge::Vacuous(_) => "vacuous",
                Discharge::Cancelled(_) => "cancelled by pragma",
            }
        }
    }

    /// The six passes `Agda.Interaction.Options.Warnings.errorWarnings`
    /// covers, one row each.
    ///
    /// A `struct` of named rows rather than a `Vec` or a bitset, because
    /// [`Ledger::certify`] destructures it exhaustively: **adding a pass here
    /// without adding it to `certify` is a compile error**, which is the other
    /// half of "unrepresentable".  A bitset would have silently read as
    /// "complete" for the new bit.
    pub struct Ledger {
        /// `checkSolvedMetas` → `UnsolvedMetaVariables`,
        /// `UnsolvedInteractionMetas`, `UnsolvedConstraints`.
        pub solved_metas: Result<Discharge, String>,
        /// `Rules.Positivity.checkPositivity_` → `NotStrictlyPositive`,
        /// `RecursiveRecordNeedsInductivity`.
        pub positivity: Result<Discharge, String>,
        /// `Rules.Data`'s `fitsIn` → `ConstructorDoesNotFitInData`.
        pub data_universe: Result<Discharge, String>,
        /// `Termination.TermCheck.termMutual` → `TerminationIssue`.
        pub termination: Result<Discharge, String>,
        /// `TypeChecking.Coverage.checkCoverage` → `CoverageIssue`.
        pub coverage: Result<Discharge, String>,
        /// `Rewriting.Confluence` → `RewriteNonConfluent` and four more.
        pub confluence: Result<Discharge, String>,
    }

    impl Ledger {
        /// All six rows `Ok`, or the reason the module is still `Unsupported`.
        ///
        /// `#[deny(unused_variables)]` is load-bearing and not decoration: the
        /// `let Ledger { .. }` below is exhaustive (no `..`), so a seventh
        /// pass added to the struct fails to compile here; and if one were
        /// destructured but left out of `table` the `deny` turns that warning
        /// into the same compile error.  Between them a pass cannot be added
        /// to the ledger and forgotten by the certifier.
        #[deny(unused_variables)]
        pub fn certify(self) -> Result<Certificate, String> {
            let Ledger {
                solved_metas,
                positivity,
                data_universe,
                termination,
                coverage,
                confluence,
            } = self;
            let table = [
                ("checkSolvedMetas", solved_metas),
                ("Rules.Positivity", positivity),
                ("Rules.Data fitsIn", data_universe),
                ("Termination.TermCheck", termination),
                ("TypeChecking.Coverage", coverage),
                ("Rewriting.Confluence", confluence),
            ];
            let mut rows = Vec::with_capacity(table.len());
            let mut missing = Vec::new();
            for (name, row) in table {
                match row {
                    Ok(d) => rows.push(format!("{name}: {} ({})", d.how(), d.describe())),
                    Err(why) => missing.push(format!("{name}: {why}")),
                }
            }
            if !missing.is_empty() {
                return Err(missing.join("; "));
            }
            Ok(Certificate { rows })
        }
    }

    /* ---------------------------------------------------------------------- */
    /* The audit                                                              */
    /* ---------------------------------------------------------------------- */

    /// Walk the state `check_decls` left behind and fill in the ledger.
    ///
    /// Takes `&mut TCState` because the call-graph walk has to instantiate as
    /// it goes: a solved meta standing in the middle of a body hides every
    /// name underneath it, and reading past one would be exactly the blind
    /// spot this audit exists to close.
    #[cfg(test)]
    pub fn audit(st: &mut TCState, opts: super::PragmaOptions) -> Ledger {
        audit_in(st, opts, super::AuditMode::Batch)
    }

    /// Does the module have anything a `Cmd_metas` would list: an unsolved
    /// interaction point, or an uninstantiated metavariable?
    ///
    /// The same two counts [`solved_metas`] makes (points by `ipSolved`,
    /// metas by `InstV`), asked as a yes/no.
    /// How many sleeping constraints are still live (the count
    /// [`solved_metas`] makes).
    /// Which of the three unsolved-warnings `agda` prints first, as the tag of
    /// the batch run's rejection.
    ///
    /// `getAllUnsolvedWarnings` (`TypeChecking/Pretty/Warning.hs:983-998`)
    /// makes at most one warning of each kind -- `UnsolvedInteractionMetas`,
    /// `UnsolvedMetaVariables`, `UnsolvedConstraints` -- whose range is the
    /// union of its items' ranges (`warning'_`, `TypeChecking/Warnings.hs:
    /// 103-110`).  `tcWarningsToError` (`Pretty/Warning.hs:932`) raises them
    /// as `NonFatalErrors`, which prints them in `Set` order, and `Ord
    /// TCWarning` is `tcWarningRange &&& tcWarningString`
    /// (`Monad/Base.hs:5583`): the earliest range first, ties broken by the
    /// rendered text, whose first difference is the tag itself
    /// (`[UnsolvedConstraints]` < `[UnsolvedInteractionMetas]` <
    /// `[UnsolvedMetaVariables]`).  A union range orders as its interval
    /// sequence, and a union of `NoRange`s is `NoRange`, which sorts first
    /// -- hence `Option<Range>` with `None` least.  Meta ranges are
    /// `envRange` at creation, which a batch run reads off the call chain.
    ///
    /// (When only unsolved interaction points remain, `tcWarningsToError`
    /// says `SolvedButOpenHoles` for an *import*; for the file itself
    /// `NonFatalErrors` names the warning, which is what this returns.)
    ///
    /// `constraint_ranges` is the constraint kind's items (`None`: a range
    /// upstream has and this port lost).  `None` in the result means either
    /// nothing is unsolved, or more than one kind is and the order between
    /// them turns on a range this port did not record (a meta or interaction
    /// point without a position, which upstream's always have) -- then the
    /// caller refuses rather than guess the tag.
    pub fn unsolved_tag(
        st: &TCState,
        constraint_ranges: Vec<Option<agda_syntax::position::Range>>,
    ) -> Option<(&'static str, agda_syntax::position::Range)> {
        use agda_syntax::position::Range;
        // `None`: no item; `Some(Err(()))`: an item whose range is unknown;
        // `Some(Ok(r))`: the warning's range, `getRange` of the item set,
        // i.e. their fusion (`None` = `noRange`, least).  The whole fused
        // interval sequence is the key, as derived `Ord (Range' a)` compares
        // it, not just its first interval: `Fail/InstanceErrorMessageMultiple`
        // has a constraint at `32.16-17` and metas at `32.16-17` and
        // `32.22-26`, and the shorter sequence is the lesser.
        #[allow(clippy::type_complexity)]
        fn key(rs: impl Iterator<Item = Option<Range>>) -> Option<Result<Option<Range>, ()>> {
            let mut any = false;
            let mut unknown = false;
            let mut fused = Range::None;
            for r in rs {
                any = true;
                match r {
                    None => unknown = true,
                    Some(r) => fused = fused.fuse(&r),
                }
            }
            let fused = (!matches!(fused, Range::None)).then_some(fused);
            any.then_some(if unknown { Err(()) } else { Ok(fused) })
        }
        // A meta or point upstream always positions; a `NoRange` here is
        // this port's loss (or `RangeId::UNKNOWN`: a meta made under a call
        // whose range this port does not compute), not upstream's `noRange`.
        let positioned = |r: &Range| (!matches!(r, Range::None)).then(|| r.clone());
        let ip_metas: HashSet<agda_syntax::common::MetaId> =
            st.interaction_points().filter_map(|(_, ip)| ip.meta).collect();
        // `getInteractionIdsAndMetas` (`Monad/MetaVars.hs:672-675`): the
        // unsolved points *with a meta* (`mapMaybe f`, `f (ii, ip) = (ii,) <$>
        // ipMeta ip`).  A point the scope checker registered for a `?` the
        // type checker never reached — the right-hand side of a DISPLAY
        // pragma (`Succeed/InvalidDisplayForm`) — has none and is not a hole.
        let holes = key(
            st.interaction_points()
                .filter(|(_, ip)| !ip.solved && ip.meta.is_some())
                .map(|(_, ip)| positioned(st.side.range(ip.range))),
        );
        let (lo, hi) = RESTRICT.with(|r| r.get()).map_or((0, st.meta_count()), |(_, lo, hi)| {
            (lo, hi.min(st.meta_count()))
        });
        let metas = key((lo..hi).filter_map(|i| {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            let mv = st.meta(m);
            if matches!(mv.instantiation, MetaInstantiation::InstV(_)) || ip_metas.contains(&m) {
                return None;
            }
            // `solved_metas`' excuse: a frozen meta of an import checked
            // under `--allow-unsolved-metas` is that import's.
            if mv.frozen == agda_tc::monad::base::Frozen::Frozen
                && st.audit_excused_metas.iter().any(|r| r.contains(&i))
            {
                return None;
            }
            Some(positioned(st.side.range(mv.info.range)))
        }));
        let cons = key(constraint_ranges.into_iter());
        #[allow(clippy::type_complexity)]
        let present: Vec<(Result<Option<Range>, ()>, u8, &'static str)> = [
            (cons, 0u8, "UnsolvedConstraints"),
            (holes, 1, "UnsolvedInteractionMetas"),
            (metas, 2, "UnsolvedMetaVariables"),
        ]
        .into_iter()
        .filter_map(|(k, o, n)| k.map(|k| (k, o, n)))
        .collect();
        if let [(k, _, n)] = present.as_slice() {
            return Some((n, k.clone().ok().flatten().unwrap_or(Range::None)));
        }
        // An all-`noRange` constraint set is the least key there is, and it
        // wins a tie on the text: whatever the other kinds' ranges are.
        if present.iter().any(|(k, o, _)| *o == 0 && matches!(k, Ok(None))) {
            return Some(("UnsolvedConstraints", Range::None));
        }
        // Declarations after the one that failed were never checked; their
        // leftovers are in upstream's report and could move any kind's
        // fused range (a `noRange` constraint, an earlier-starting
        // interval), so the order between kinds is not this state's to
        // decide.
        if st.decls_skipped_after_error {
            return None;
        }
        let mut known = Vec::with_capacity(present.len());
        for (k, o, n) in present {
            known.push((k.ok()?, o, n));
        }
        known
            .into_iter()
            .min_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)))
            .map(|(k, _, n)| (n, k.unwrap_or(Range::None)))
    }

    /// The ranges `getUnsolvedInteractionMetas` and `getUnsolvedMetas`
    /// (`Monad/MetaVars.hs:662-669`, `getUniqueMetasRanges`: `getMetaRange`
    /// of each) list, over the metas [`unsolved_tag`] reads: the unsolved
    /// interaction points' metas, and the other open metas of the slice.
    /// A list is `None` when one of its ranges has no position (this port's
    /// loss, see [`unsolved_tag`]), or, for a point, when its meta's range is
    /// not the point's, which is the range [`unsolved_tag`] ordered by.
    #[allow(clippy::type_complexity)]
    pub fn unsolved_meta_ranges(
        st: &TCState,
    ) -> (Option<Vec<agda_syntax::position::Range>>, Option<Vec<agda_syntax::position::Range>>) {
        use agda_syntax::position::Range;
        let ip_metas: HashSet<agda_syntax::common::MetaId> =
            st.interaction_points().filter_map(|(_, ip)| ip.meta).collect();
        let holes: Option<Vec<Range>> = st
            .interaction_points()
            .filter(|(_, ip)| !ip.solved)
            .filter_map(|(_, ip)| ip.meta.map(|m| (ip, m)))
            .map(|(ip, m)| {
                let r = st.side.range(st.meta(m).info.range).clone();
                (!matches!(r, Range::None) && &r == st.side.range(ip.range)).then_some(r)
            })
            .collect();
        let (lo, hi) = RESTRICT.with(|r| r.get()).map_or((0, st.meta_count()), |(_, lo, hi)| {
            (lo, hi.min(st.meta_count()))
        });
        let metas: Option<Vec<Range>> = (lo..hi)
            .filter_map(|i| {
                let m = agda_syntax::common::MetaId::new(
                    i as u64,
                    agda_syntax::top_level_module_name::ModuleNameHash::NONE,
                );
                let mv = st.meta(m);
                if matches!(mv.instantiation, MetaInstantiation::InstV(_)) || ip_metas.contains(&m) {
                    return None;
                }
                if mv.frozen == agda_tc::monad::base::Frozen::Frozen
                    && st.audit_excused_metas.iter().any(|r| r.contains(&i))
                {
                    return None;
                }
                let r = st.side.range(mv.info.range).clone();
                Some((!matches!(r, Range::None)).then_some(r))
            })
            .collect();
        (holes, metas)
    }

    /// [`unsolved_tag`]'s order when the only ranges it lacks are those of
    /// instance metas, and the unsolved metas are *exactly* the instance
    /// metas of the unsolved `FindInstance` constraints.
    ///
    /// Then `getAllUnsolvedWarnings`' `UnsolvedConstraints` warning has the
    /// union of those metas' ranges (a `FindInstance r _ _`'s range is its
    /// meta's, every other constraint's is `noRange`, which adds nothing to
    /// a union), and the `UnsolvedMetaVariables` warning has the union of
    /// the same metas' ranges: the same key, whatever the ranges are, so the
    /// tie is broken by the text and `[UnsolvedConstraints]` comes first
    /// (`Ord TCWarning`, `Monad/Base.hs:5583`).  `test/Fail/Overlap1`,
    /// `NonUniqueInstance1` and kin: an ambiguous instance search left both.
    /// `None` unless there is at least one such constraint, no unsolved
    /// interaction point, and every other constraint's range is `noRange`.
    pub fn instance_tie_tag(
        st: &TCState,
        cs: &[agda_tc::monad::state::ConstraintId],
    ) -> Option<(&'static str, agda_syntax::position::Range)> {
        use agda_tc::monad::state::Constraint as C;
        if st.interaction_points().any(|(_, ip)| !ip.solved) {
            return None;
        }
        let mut inst: HashSet<agda_syntax::common::MetaId> = HashSet::new();
        for c in cs.iter().copied().chain(st.sleeping_constraints().filter(|c| st.constraint_is_live(*c))) {
            match &st.constraint(c).constraint.value {
                C::FindInstance { meta, .. } => {
                    inst.insert(*meta);
                }
                C::IsEmpty(..) => return None,
                _ => {}
            }
        }
        if inst.is_empty() {
            return None;
        }
        let (lo, hi) = RESTRICT.with(|r| r.get()).map_or((0, st.meta_count()), |(_, lo, hi)| {
            (lo, hi.min(st.meta_count()))
        });
        let mut open: HashSet<agda_syntax::common::MetaId> = HashSet::new();
        for i in lo..hi {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            let mv = st.meta(m);
            if matches!(mv.instantiation, MetaInstantiation::InstV(_)) {
                continue;
            }
            // `unsolved_tag`'s excuse for an import's frozen metas.
            if mv.frozen == agda_tc::monad::base::Frozen::Frozen
                && st.audit_excused_metas.iter().any(|r| r.contains(&i))
            {
                continue;
            }
            open.insert(m);
        }
        (open == inst).then_some(("UnsolvedConstraints", agda_syntax::position::Range::None))
    }

    /// The ranges of the live sleeping constraints (the ones
    /// [`live_constraints`] counts).
    ///
    /// `getAllUnsolvedWarnings`' `filterM (fmap isNothing .
    /// isBoundaryConstraint)`: a constraint on an interaction point's face
    /// is an `InteractionMetaBoundaries` warning, not one of these.  One
    /// this port cannot decide (`isInteractionMetaB` through a blocked
    /// meta) is kept.
    pub fn live_constraint_ranges(st: &mut TCState) -> Vec<Option<agda_syntax::position::Range>> {
        let live: Vec<_> = st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
        let mut out = Vec::with_capacity(live.len());
        for c in live {
            let boundary = {
                let mut tc = agda_tc::monad::base::Tc::new(st);
                matches!(
                    agda_tc::meta_vars::boundary::is_boundary_constraint(&mut tc, c),
                    Ok(Ok(Some(_)))
                )
            };
            if !boundary {
                out.push(constraint_range(st, c));
            }
        }
        out
    }

    /// `getRange` of a `ProblemConstraint` (`Monad/Base.hs:1666`, `:1732-
    /// 1752`): `getRange . clValue`, i.e. the *constraint's* range, not the
    /// closure's -- and that is `noRange` for every constructor but `IsEmpty
    /// r _` and `FindInstance r _ _`.  (So `test/Fail/OccursCheck1` prints
    /// its `ValueCmp`'s `[UnsolvedConstraints]` with no position, ahead of
    /// the positioned `[UnsolvedMetaVariables]`.)  `IsEmpty r _` carries its
    /// `r`; for `FindInstance` the instance meta's range stands in (upstream's
    /// `r` is `getMetaRange x`, `newInstanceMetaCtx`).  `None` when that has
    /// no position, which upstream's `r` would.
    pub fn constraint_range(
        st: &TCState,
        c: agda_tc::monad::state::ConstraintId,
    ) -> Option<agda_syntax::position::Range> {
        use agda_syntax::position::Range;
        use agda_tc::monad::state::Constraint as C;
        // The ids of an `UnsolvedConstraints` error outlive a rollback that
        // removed the constraints (a `noConstraints` inside a `catchTC`, an
        // instance candidate): such a constraint has no range to give.
        if !st.constraint_is_live(c) {
            return Some(Range::None);
        }
        let pc = st.constraint(c);
        let r = match &pc.constraint.value {
            C::IsEmpty(r, _) => st.side.range(*r).clone(),
            C::FindInstance { meta, .. } => st.side.range(st.meta(*meta).info.range).clone(),
            _ => return Some(Range::None),
        };
        (!matches!(r, Range::None)).then_some(r)
    }

    pub fn live_constraints(st: &TCState) -> usize {
        st.sleeping_constraints()
            .filter(|c| st.constraint_is_live(*c))
            .count()
    }

    pub fn has_unsolved(st: &TCState) -> bool {
        st.interaction_points().any(|(_, ip)| !ip.solved)
            || (0..st.meta_count()).any(|i| {
                let m = agda_syntax::common::MetaId::new(
                    i as u64,
                    agda_syntax::top_level_module_name::ModuleNameHash::NONE,
                );
                !matches!(st.meta(m).instantiation, MetaInstantiation::InstV(_))
            })
    }

    /// [`audit`], for the driver `mode` names.  See [`super::AuditMode`]: only
    /// the `checkSolvedMetas` row differs.
    pub fn audit_in(st: &mut TCState, opts: super::PragmaOptions, mode: super::AuditMode) -> Ledger {
        // The whole signature, or nothing.  `definitions()` skips
        // `DefSlot::Undecoded`, and auditing a signature with a slot we never
        // looked inside would be an audit with a hole in it.
        //
        // The two preconditions below poison *every* row rather than one,
        // because neither is about a particular post-pass: they are states in
        // which no row's evidence means what it says.
        let precondition = if st.definitions().count() != st.definition_count() {
            Some(
                "the signature has an undecoded interface slot, which this \
                 audit did not look inside"
                    .to_owned(),
            )
        } else {
            any_abstract(st).or_else(|| any_awake_constraint(st)).or_else(|| {
                // A third state in which no row means what it says: the type
                // checker recorded an error warning and went on
                // (`NON_FATAL_ERROR_WARNINGS`).  Upstream rejects the module
                // at its end, so nothing may certify it: not this module's
                // verdict, and not [`audit_module`]'s licence to write an
                // importable image.  The whole sink is read, the cone's part
                // included.
                recorded_error_warning(st).map(|(name, _, _)| {
                    format!(
                        "the type checker recorded the error warning {name} and went on \
                         (upstream rejects the module at its end)"
                    )
                })
            })
        };
        if let Some(why) = precondition {
            return Ledger {
                solved_metas: Err(why.clone()),
                positivity: Err(why.clone()),
                data_universe: Err(why.clone()),
                termination: Err(why.clone()),
                coverage: Err(why.clone()),
                confluence: Err(why),
            };
        }

        Ledger {
            solved_metas: solved_metas(st, opts, mode),
            positivity: positivity(st),
            data_universe: data_universe(st),
            coverage: coverage(st),
            confluence: confluence(st, &opts),
            termination: termination(st, mode),
        }
    }

    /// The definitions an interaction load's recorded error warnings are
    /// about, each excused from the one ledger row its warning reports.
    pub struct Excuses {
        /// `TerminationIssue`: the functions whose block the termination
        /// checker said no to (`funTerminates = Just False`, no pragma).
        termination: HashSet<QNameId>,
        /// `CoverageIssue`: the partial definitions (`stLocalPartialDefs`).
        coverage: HashSet<QNameId>,
    }

    thread_local! {
        /// [`audit_excusing`]'s excuses, while it runs.
        static EXCUSED: std::cell::RefCell<Option<(HashSet<QNameId>, HashSet<QNameId>)>> =
            const { std::cell::RefCell::new(None) };
    }

    fn excused_termination(q: QNameId) -> bool {
        EXCUSED.with(|e| e.borrow().as_ref().is_some_and(|(t, _)| t.contains(&q)))
    }

    fn excused_coverage(q: QNameId) -> bool {
        EXCUSED.with(|e| e.borrow().as_ref().is_some_and(|(_, c)| c.contains(&q)))
    }

    /// The [`Excuses`] for an interaction load's recorded error warnings, or
    /// why there are none.
    ///
    /// Only `TerminationIssue` and `CoverageIssue` are tied to definitions:
    /// the termination checker's `funTerminates = Just False` and the
    /// coverage checker's `stLocalPartialDefs` entry are written at the same
    /// sites as the warnings (`checkTermination_`, `Rules/Decl.hs:468`;
    /// `coverageCheck`, `Coverage.hs:212`).
    ///
    /// `NotStrictlyPositive` needs no excuse: upstream goes on with the type
    /// as declared (`Positivity.hs:187` only warns), as `check_positivity`
    /// does, and the positivity row reads such a type as one whose check did
    /// not decide (`positivity_checked = false`, which it does not fail on).
    /// It must have such a type to be about.
    ///
    /// `ConstructorDoesNotFitInData` needs none either: `fitSort` catches the
    /// failed comparison and goes on (`Rules/Data.hs:1823`), as
    /// `rules::data`'s `fit_sort` does, and the data-universe row asks only
    /// that `fitsIn` ran for each constructor, not that it passed.  Each
    /// recorded name must have
    /// definitions to excuse and each kind of excuse a recorded warning, so
    /// an excuse is never made for a failure no warning reports.  The cone's
    /// warnings are refused before this ([`crate::pipeline`]), so every
    /// recorded warning is this module's.
    pub fn error_warning_excuses(st: &TCState) -> Result<Excuses, String> {
        use agda_tc::monad::state::NON_FATAL_ERROR_WARNINGS;
        let names: HashSet<&'static str> = st
            .warnings()
            .iter()
            .filter(|w| NON_FATAL_ERROR_WARNINGS.contains(&w.name))
            .map(|w| w.name)
            .collect();
        if let Some(n) = names
            .iter()
            .find(|n| {
                !matches!(
                    **n,
                    "TerminationIssue" | "CoverageIssue" | "NotStrictlyPositive" | "ConstructorDoesNotFitInData"
                )
            })
        {
            return Err(format!("{n} is not tied to the definitions it is about"));
        }
        // The block prints each warning's body (`prettyWarning`); a body the
        // raise site did not render (the termination checker's problematic
        // calls, the coverage checker's missing clauses) cannot be listed.
        if let Some(w) = st
            .warnings()
            .iter()
            .find(|w| NON_FATAL_ERROR_WARNINGS.contains(&w.name) && w.message.is_empty())
        {
            return Err(format!("the body of its {} is not rendered", w.name));
        }
        let mut termination = HashSet::new();
        let mut coverage = HashSet::new();
        for d in live(st) {
            if let Defn::Function(f) = concrete(&d.the_def) {
                if !f.clauses.is_empty()
                    && f.terminates == Some(false)
                    && !f.flags.has(FunctionFlags::TERMINATION_CANCELLED)
                {
                    termination.insert(d.name);
                }
                if st.partial_defs.get(&d.name) == Some(&true) {
                    coverage.insert(d.name);
                }
            }
        }
        if names.contains("TerminationIssue") != !termination.is_empty() {
            return Err("its termination failures and TerminationIssue warnings do not line up".to_owned());
        }
        if names.contains("CoverageIssue") != !coverage.is_empty() {
            return Err("its partial definitions and CoverageIssue warnings do not line up".to_owned());
        }
        let not_positive = st.warnings().iter().filter(|w| w.name == "NotStrictlyPositive").count();
        let undecided = live(st)
            .into_iter()
            .filter(|d| match concrete(&d.the_def) {
                Defn::Datatype(dt) => dt.clause.is_none() && !dt.positivity_checked,
                Defn::Record(r) => r.clause.is_none() && !r.positivity_checked,
                _ => false,
            })
            .count();
        if not_positive > undecided {
            return Err("its NotStrictlyPositive warnings outnumber the types whose positivity \
                        check did not decide"
                .to_owned());
        }
        Ok(Excuses { termination, coverage })
    }

    /// [`audit_in`] for an interaction load whose error warnings
    /// [`error_warning_excuses`] tied to definitions: the error-warning
    /// precondition is lifted, and each excused definition is left out of
    /// the one row its warning reports.  Every other row, and every other
    /// definition of those two rows, is audited as before.
    pub fn audit_excusing(
        st: &mut TCState,
        opts: super::PragmaOptions,
        mode: super::AuditMode,
        x: &Excuses,
    ) -> Ledger {
        let precondition = if st.definitions().count() != st.definition_count() {
            Some(
                "the signature has an undecoded interface slot, which this \
                 audit did not look inside"
                    .to_owned(),
            )
        } else {
            any_abstract(st).or_else(|| any_awake_constraint(st))
        };
        if let Some(why) = precondition {
            return Ledger {
                solved_metas: Err(why.clone()),
                positivity: Err(why.clone()),
                data_universe: Err(why.clone()),
                termination: Err(why.clone()),
                coverage: Err(why.clone()),
                confluence: Err(why),
            };
        }
        EXCUSED.with(|e| *e.borrow_mut() = Some((x.termination.clone(), x.coverage.clone())));
        let ledger = Ledger {
            solved_metas: solved_metas(st, opts, mode),
            positivity: positivity(st),
            data_universe: data_universe(st),
            coverage: coverage(st),
            confluence: confluence(st, &opts),
            termination: termination(st, mode),
        };
        EXCUSED.with(|e| *e.borrow_mut() = None);
        ledger
    }

    /// The definitions that are actually *in* the signature.
    ///
    /// # Why `definitions()` is the wrong iterator for an audit
    ///
    /// `TCState::add_definition` appends a slot and re-points `by_name`; it
    /// does not overwrite.  So re-registering a name — which
    /// `rules::data::check_data_def` does for every single `data` declaration,
    /// turning the `Defn::DataOrRecSig` that `checkAxiom` installed into a
    /// `Defn::Datatype` — leaves the **old slot in `defs`**, and
    /// `TCState::definitions` yields it.  Nothing reads it: `def_id` resolves
    /// the name to the new slot, and the undo log keeps the old one only so a
    /// rolled-back mutual block can restore it.
    ///
    /// Auditing it anyway was a bug, and a loud one: the coverage row refuses
    /// a `Defn::DataOrRecSig` as "declared and never defined" — which is
    /// right, `agda` reports `MissingDefinitions` for a real one — so **every
    /// module with a data or record type was refused**, for a definition that
    /// had been superseded microseconds earlier.  `crates/agda-cli/tests/
    /// exit_codes.rs::a_fully_checked_module_exits_zero_and_is_silent` is the
    /// regression test; it was written to assert the milestone and caught this
    /// instead.
    ///
    /// The filter is `def_id(name) == this slot`, which is exactly "`by_name`
    /// still points here".  Auditing dead slots would also be wrong in the
    /// other direction — a superseded definition's clauses have no `funCompiled`
    /// and its type is stale — so this is not merely a way to quieten a
    /// refusal.
    fn live(st: &TCState) -> Vec<&Definition> {
        live_from(st, RESTRICT.with(|r| r.get().map_or(0, |(from, _, _)| from)))
    }

    thread_local! {
        /// [`audit_module`]'s restriction, while it runs: the first signature
        /// slot and the meta range of the one module being audited.  `None` --
        /// the whole state -- everywhere else.
        static RESTRICT: std::cell::Cell<Option<(usize, usize, usize)>> =
            const { std::cell::Cell::new(None) };
    }

    /// The six post-passes for **one module of a cone**, as upstream runs them
    /// once per module inside that module's own `createInterface`.
    ///
    /// This port checks the cone in one `TCState`, so "the module" is a
    /// suffix of it: the signature slots from `from` on and the metas it
    /// opened.  Every row that walks definitions walks those only; everything
    /// that is not about a definition -- an awake or live constraint, an
    /// undecoded slot, an unsolved interaction point -- is still asked of the
    /// whole state, so a leftover from anywhere refuses rather than being
    /// excused.  Restricting the call-graph walk is sound for the reason a
    /// module is a unit upstream: an earlier module cannot call into a later
    /// one, so no cycle crosses the boundary.
    ///
    /// What this licenses is narrow: that this module may be *written as an
    /// importable interface*.  An importer installs it and audits the whole
    /// state again at its own end, installed definitions included.
    pub fn audit_module(
        st: &mut TCState,
        opts: super::PragmaOptions,
        from: usize,
        metas: std::ops::Range<usize>,
    ) -> Result<Certificate, String> {
        struct Reset;
        impl Drop for Reset {
            fn drop(&mut self) {
                RESTRICT.with(|r| r.set(None));
            }
        }
        RESTRICT.with(|r| r.set(Some((from, metas.start, metas.end))));
        let _reset = Reset;
        audit_in(st, opts, super::AuditMode::Batch).certify()
    }

    /// [`live`], restricted to the slots added at or after `from`.
    ///
    /// `crate::iface` uses it with `ConeState::cone_definitions` to write an
    /// interface holding this module's definitions and not its imports'.  The
    /// liveness filter is the same one and for the same reason: a superseded
    /// `Defn::DataOrRecSig` in the image would be read back next run as a
    /// datatype that was declared and never defined.
    pub fn live_from(st: &TCState, from: usize) -> Vec<&Definition> {
        (from..st.definition_count())
            .filter_map(|i| {
                let id = DefId(i as u32);
                let d = st.definition(id)?;
                (st.def_id(d.name) == Some(id)).then_some(d)
            })
            .collect()
    }

    /// The `Defn` a definition really is, with `AbstractDefn` peeled.
    ///
    /// `abstract` wraps the real `Defn`; every obligation below is about the
    /// thing inside, and upstream's post-passes all run in
    /// `ignoreAbstractMode`.
    fn concrete(d: &Defn) -> &Defn {
        match d {
            Defn::AbstractDefn(inner) => concrete(inner),
            other => other,
        }
    }

    /// Is any definition in the signature `abstract`?
    ///
    /// `pipeline::certifiable` refuses an `abstract` *block* in the concrete
    /// syntax, which is where the five `~/agda/test/Fail` cases that reached
    /// exit 0 come from.  This is the same refusal read off the *signature*,
    /// so that a route into `Defn::AbstractDefn` which does not go through a
    /// concrete `abstract` block — a `private abstract` nested somewhere the
    /// concrete walk does not reach, or a future `unquoteDecl` — cannot
    /// certify either.  Two independent guards for one hole, because
    /// `ignoreAbstractMode` is not ported at all and the failure mode is a
    /// wrong *accept*.
    fn any_abstract(st: &TCState) -> Option<String> {
        live(st).into_iter().find_map(|d| {
            matches!(d.the_def, Defn::AbstractDefn(_)).then(|| {
                format!(
                    "{} is abstract, and ignoreAbstractMode is not ported: \
                     conversion unfolds an abstract definition and rules::lhs \
                     splits on an abstract constructor",
                    st.terms.qname(d.name)
                )
            })
        })
    }

    /// Did this module finish with a constraint still **awake**?
    ///
    /// # History: this row used to be "did the module create an instance meta"
    ///
    /// `TypeChecking/InstanceArguments.hs`'s `findInstance` is not ported, and
    /// `constraints::solve_constraint` says so by refusing the `FindInstance`
    /// constraint. That refusal is not enough on its own, because it only
    /// fires if the constraint is still there to be dispatched — and an
    /// instance meta can be **solved by unification** before the awake queue is
    /// drained, at which point nothing is left to refuse and the module checks
    /// clean.
    ///
    /// Upstream does not let that happen. `newInstanceMetaCtx`
    /// (`MetaVars.hs:265`) files the constraint with `addAwakeConstraint
    /// alwaysUnblock`, and `findInstance m Nothing`
    /// (`InstanceArguments.hs:386`) runs `initialInstanceCandidates` **before**
    /// it ever asks whether `m` is instantiated — `findInstance'`'s
    /// `isInstantiatedMeta` check is one level further in. So
    /// `initialInstanceCandidates` runs for every instance meta, and it is what
    /// raises `InvalidInstanceHeadType` (`InstanceArguments.hs:80`).
    ///
    /// `test/Fail/Issue1003.agda` is exactly that: the instance argument of
    /// `typeof : ∀ {{T : Set}} → T → Set` *is* solvable by unification, and its
    /// comment says in so many words that it must not be — Agda rejects it with
    /// `[InvalidInstanceHeadType]`.
    ///
    /// # What changed, and what this row now demands instead
    ///
    /// `agda_tc::instance_arguments` is ported, and it reproduces exactly the
    /// ordering the paragraph above turns on:
    /// `agda_tc::instance_arguments::find_instance` computes the goal type and
    /// calls `initial_instance_candidates` **before** looking at whether `m`
    /// has a solution, so `InvalidInstanceHeadType` is raised for an instance
    /// meta that unification had already filled in. So "an instance meta
    /// exists" is no longer evidence of anything missing.
    ///
    /// What *is* still evidence of something missing is a `FindInstance`
    /// constraint that was never **dispatched**. `newInstanceMetaCtx` files it
    /// with `alwaysUnblock`, which puts it straight on the awake queue, and the
    /// `solved_metas` row below counts only *sleeping* live constraints — so an
    /// instance goal whose search never ran would slip through both. This
    /// closes that: if anything is left on the awake queue when the audit runs,
    /// no row's evidence means what it says, because the last
    /// `solveAwakeConstraints` did not finish the queue.
    ///
    /// Read off the queue rather than off the meta store because *that* is now
    /// where the thing being certified lives: the search having run, not the
    /// meta having been created.
    /// The least error warning the type checker recorded and went on from
    /// (`agda_tc::monad::state::NON_FATAL_ERROR_WARNINGS`), in upstream's
    /// `Ord TCWarning` (`Monad/Base.hs:5583`): by range, then by the rendered
    /// text, whose first difference is the name.  `noRange` sorts first.
    pub fn recorded_error_warning(
        st: &TCState,
    ) -> Option<(&'static str, agda_syntax::position::Range, String)> {
        use agda_tc::monad::state::NON_FATAL_ERROR_WARNINGS;
        st.warnings()
            .iter()
            .filter(|w| NON_FATAL_ERROR_WARNINGS.contains(&w.name))
            // The body, then the call frame the warning was raised under
            // (`warning'_`'s third document), as upstream prints an error
            // warning.
            .map(|w| {
                let text = match &w.context {
                    Some(c) => format!("{}\n{}", w.message, c),
                    None => w.message.to_string(),
                };
                (w.name, st.side.range(w.range).clone(), text)
            })
            .min_by(|a, b| {
                let key = |r: &agda_syntax::position::Range| {
                    (r.start().map(|p| p.pos), r.end().map(|p| p.pos))
                };
                key(&a.1).cmp(&key(&b.1)).then(a.0.cmp(b.0))
            })
    }

    /// Every error warning the type checker recorded and went on from, in
    /// upstream's `Ord TCWarning` (see [`recorded_error_warning`], the least
    /// of them), one of each.
    fn recorded_error_warnings(
        st: &TCState,
    ) -> Vec<(&'static str, agda_syntax::position::Range, String)> {
        use agda_tc::monad::state::NON_FATAL_ERROR_WARNINGS;
        let mut ws: Vec<_> = st
            .warnings()
            .iter()
            .filter(|w| NON_FATAL_ERROR_WARNINGS.contains(&w.name))
            .map(|w| {
                let text = match &w.context {
                    Some(c) => format!("{}\n{}", w.message, c),
                    None => w.message.to_string(),
                };
                (w.name, st.side.range(w.range).clone(), text)
            })
            .collect();
        let key = |r: &agda_syntax::position::Range| (r.start().map(|p| p.pos), r.end().map(|p| p.pos));
        ws.sort_by(|a, b| key(&a.1).cmp(&key(&b.1)).then(a.0.cmp(b.0)).then_with(|| a.2.cmp(&b.2)));
        ws.dedup_by(|a, b| key(&a.1) == key(&b.1) && a.0 == b.0 && a.2 == b.2);
        ws
    }

    /// The body of the batch rejection for a module whose check went to the
    /// end with error warnings recorded: `raiseNonFatalErrors`
    /// (`Imports.hs:907`) raises them all as `NonFatalErrors`, which prints
    /// `vsep $ fmap prettyTCM $ Set1.toAscList ws` (`Errors.hs:1472`), each
    /// under its own `RANGE: error: [Name]` header.  The verdict's own header
    /// is the least one's ([`recorded_error_warning`], whose body is `first`);
    /// the others follow it, a blank line apart.
    pub fn non_fatal_errors_message(st: &TCState, first: String) -> String {
        let ws = recorded_error_warnings(st);
        let rest: Vec<String> = ws
            .into_iter()
            .skip(1)
            .map(|(name, range, text)| {
                let loc = crate::report::src_range(&range)
                    .map_or(crate::report::Location::NoRange, crate::report::Location::Range);
                crate::report::Diagnostic::new(loc, name, text).to_string()
            })
            .collect();
        if rest.is_empty() {
            return first;
        }
        let rest = rest.join("\n\n");
        // `Diagnostic`'s `Display` puts the body under the header with one
        // newline, and none for an empty body.
        if first.is_empty() {
            format!("\n{rest}")
        } else {
            format!("{first}\n\n{rest}")
        }
    }

    fn any_awake_constraint(st: &TCState) -> Option<String> {
        let n = st.awake_constraint_count();
        (n > 0).then(|| {
            // One short line: the `precondition` mechanism repeats it once per
            // ledger row, and a census buckets on the head of the reason.
            format!(
                "{n} constraint(s) were still on the awake queue when the \
                 module finished, so a check that solveAwakeConstraints would \
                 have run did not run"
            )
        })
    }

    /* ---------------------------------------------------------------------- */
    /* 1. checkSolvedMetas                                                    */
    /* ---------------------------------------------------------------------- */

    /// `checkSolvedMetas`: every meta is solved and no constraint is left.
    ///
    /// This is a **re-derivation, not a report**.
    /// `agda_tc::rules::decl::check_solved` runs per declaration and
    /// deliberately downgrades a plain `OpenMeta` to a *warning*, because the
    /// port leaks level metas the unported level solver would have closed.
    /// `agda` 2.9.0 does not: a module with an unsolved meta is exit 42,
    /// `[UnsolvedMetaVariables]`.  So the success arm cannot inherit that
    /// warning — it has to insist on the thing upstream insists on, which is
    /// what this does.  A file that needs `--allow-unsolved-metas` is
    /// therefore `Unsupported` here rather than accepted **unless the file
    /// asked for it**; see the next section.
    ///
    /// # `--allow-unsolved-metas`, and exactly how far it goes
    ///
    /// This is a leniency flag: honouring it means accepting programs that are
    /// otherwise rejected, so it is honoured only in the shape upstream gives
    /// it, and that shape is a *warning-set* change, not a check that stops
    /// running.  Three upstream facts, in the order they apply:
    ///
    /// 1. `checkPragmaOptions` (`Options/Base.hs:816`) ends with
    ///    `conformWarningsToOption unsolvedWarnings (not . optAllowUnsolved)`.
    ///    With the flag on, the three names in `unsolvedWarnings`
    ///    (`Options/Warnings.hs:156`) — `UnsolvedMetaVariables_`,
    ///    `UnsolvedInteractionMetas_`, `UnsolvedConstraints_` — are *removed*
    ///    from `optWarningMode`'s set. Those three and no others.
    /// 2. The metas are still found and still turned into warnings:
    ///    `getAllUnsolvedWarnings` runs unconditionally, and
    ///    `createInterface` uses `getAllWarningsPreserving unsolvedWarnings`
    ///    (`Imports.hs:1609`) so they survive into `miWarnings` even with the
    ///    flag on — which is why **no interface is written** for a file with
    ///    unsolved metas whether or not the flag was given.
    /// 3. What the flag changes is the last step: `Main.hs:349` calls
    ///    `raiseNonFatalErrors`, whose `applyFlagsToTCWarnings` is
    ///    `applyFlagsToTCWarningsPreserving Set.empty` — it keeps only what is
    ///    in `optWarningMode`'s set. The three names are not in it, so nothing
    ///    is left to raise and the run exits 0.
    ///
    /// So: still tracked, still counted, still reported by this row's message,
    /// but not fatal. This function reproduces (1) and (3) — it is the one
    /// place the verdict is decided — and what it must *not* do is skip the
    /// count, because the count is what (2) preserves. Nothing about the
    /// check changes when the flag is absent: the `Err` arms below are
    /// verbatim what they were.
    ///
    /// The four other rows are untouched. `--allow-unsolved-metas` removes
    /// three warning names and only those; `CoverageIssue_`,
    /// `NotStrictlyPositive_`, `TerminationIssue_` and
    /// `ConstructorDoesNotFitInData_` stay in `errorWarnings` and stay fatal,
    /// which is why `unsafePragmaOptions` lists this flag separately from
    /// `--allow-incomplete-matches`, `--no-positivity-check` and
    /// `--no-termination-check`.
    /// Is any metavariable numbered in `range` still uninstantiated?
    ///
    /// The per-module half of [`solved_metas`], for
    /// [`super::check_cone_keeping_state`]: the same `InstV`-or-not test, over
    /// a slice of the meta store rather than over all of it.  Metavariables
    /// are numbered in creation order and never renumbered, so a contiguous
    /// range is exactly "the metas one module's `seed_decls` created".
    ///
    /// `ModuleNameHash::NONE` is what `TCState` mints them under, which is why
    /// the index alone identifies one; the same assumption is in
    /// [`solved_metas`] and there is one meta store.
    pub fn any_open_meta_in(st: &TCState, range: std::ops::Range<usize>) -> bool {
        // Clamped, because a rolled-back declaration can leave `meta_count`
        // lower than the `end` recorded for a module that ran before it.
        let end = range.end.min(st.meta_count());
        (range.start..end).any(|i| {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            !matches!(st.meta(m).instantiation, MetaInstantiation::InstV(_))
        })
    }

    fn solved_metas(
        st: &TCState,
        opts: super::PragmaOptions,
        mode: super::AuditMode,
    ) -> Result<Discharge, String> {
        let mut open = 0usize;
        // The whole store, or one module's slice of it under [`audit_module`].
        let (lo, hi) = RESTRICT.with(|r| r.get()).map_or((0, st.meta_count()), |(_, lo, hi)| {
            (lo, hi.min(st.meta_count()))
        });
        for i in lo..hi {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            match &st.meta(m).instantiation {
                MetaInstantiation::InstV(_) => {}
                // An open meta of an import checked under
                // `--allow-unsolved-metas` is that import's business, as it
                // is upstream's (`checkSolvedMetas` is per module).  Only
                // while it is still *frozen*: frozen means nothing after its
                // own declaration could have touched it, so this module saw
                // it exactly as `agda` sees an imported open meta — a
                // constant it cannot solve.  A constraint left on it is still
                // counted below.
                MetaInstantiation::OpenMeta(_)
                | MetaInstantiation::BlockedConst(_)
                | MetaInstantiation::PostponedTypeCheckingProblem(_)
                    if st.meta(m).frozen == agda_tc::monad::base::Frozen::Frozen
                        && st.audit_excused_metas.iter().any(|r| r.contains(&i)) => {}
                MetaInstantiation::OpenMeta(_)
                | MetaInstantiation::BlockedConst(_)
                | MetaInstantiation::PostponedTypeCheckingProblem(_) => {
                    open += 1;
                    // `RAGDA_META_DEBUG`: the same env-gated shape as
                    // `RAGDA_TERM_DEBUG`, so "N metavariable(s) are still
                    // unsolved" names *which* ones without a rebuild.
                    if std::env::var_os("RAGDA_META_DEBUG").is_some() {
                        let mv = st.meta(m);
                        let ty = match &mv.judgement {
                            agda_tc::monad::base::Judgement::HasType { ty, .. }
                            | agda_tc::monad::base::Judgement::IsSort { ty } => {
                                agda_syntax::common::pretty::render(&agda_tc::pretty::raw_type(&st.terms, ty.ty))
                            }
                        };
                        eprintln!(
                            "METADEBUG _{i} {:?} {:?} at {} : {ty}",
                            mv.kind,
                            std::mem::discriminant(&mv.instantiation),
                            st.side.range(mv.info.range),
                        );
                    }
                }
            }
        }
        let live = st
            .sleeping_constraints()
            .filter(|c| st.constraint_is_live(*c))
            .count();
        // `getUnsolvedInteractionMetas`, and the reason a hole is not a proof.
        //
        // ```haskell
        // getInteractionMetas = mapMaybe ipMeta . filter (not . ipSolved) . BiMap.elems
        //                         <$> useR stInteractionPoints
        // getUnsolvedInteractionMetas = getUniqueMetasRanges =<< getInteractionMetas
        // ```
        //
        // Note what is **not** in that filter: whether the meta has a
        // solution.  `Set1.fromList <$> List1.nonEmpty unsolvedInteractions`
        // (`Pretty/Warning.hs:994`) raises `UnsolvedInteractionMetas` for
        // every `?` in the file, even one unification filled in — which is
        // why `agda/test/interaction/Issue1073` is exit 42 although its hole
        // is completely determined by the argument beside it.  So the count
        // here is of *points*, not of open metas, and `ipSolved` is the only
        // thing that takes one out: `removeInteractionPoint`, i.e. `Cmd_give`
        // and `refine`, neither of which a batch run performs.
        //
        // Counting points rather than metas is also what makes a hole the
        // elaborator never *reached* visible.  `?` in a `where` block of a
        // clause that was skipped makes no metavariable at all, so `open`
        // above is 0 for an honest reason and an empty goal list would still
        // be a lie about the file.  The points come from the scope checker
        // (`ScopeM::register_interaction_point`), so they are there whether or
        // not anything looked at them.
        let holes = st.interaction_points().filter(|(_, ip)| !ip.solved).count();
        // Step (3) of the note above: with `--allow-unsolved-metas` the three
        // `unsolvedWarnings` names are not in the warning set, so
        // `raiseNonFatalErrors` has nothing to raise.  The count above still
        // ran; only its verdict changes, and only for these three conditions.
        // `UnsolvedInteractionMetas_` is one of the three names
        // `conformWarningsToOption unsolvedWarnings` removes, so a hole is
        // covered by the flag exactly as an unsolved `_` is — verified
        // against `agda` 2.9.0, which exits 0 on a file whose only defect is
        // a `?` when given `--allow-unsolved-metas`.
        if opts.allow_unsolved && (open > 0 || live > 0 || holes > 0) {
            return Ok(Discharge::Ran(
                "--allow-unsolved-metas: the unsolved metavariables, \
                 interaction points and constraints were found and counted, \
                 and checkPragmaOptions has removed unsolvedWarnings from the \
                 warning set, so raiseNonFatalErrors has nothing to raise",
            ));
        }
        // `Cmd_load`: `cmd_load'`'s continuation is `Cmd_metas`, not
        // `raiseNonFatalErrors`, so an unsolved interaction point or meta is
        // a *goal* (`Verdict::Goals`), never a reason to refuse.
        //
        // A live constraint is still refused, and that is a choice, not
        // upstream: `getWarningsAndNonFatalErrors` drops `UnsolvedConstraints`
        // from the goal buffer as a meta warning, so upstream would just list
        // the goals.  But a constraint this build leaves live is a constraint
        // upstream may have *solved — or failed on*, and in the second case
        // `agda` answers the load with an error where a goal list from here
        // would answer with goals.  Refusing keeps that case "cannot say".
        // The exception: a load that kept its declarations' leftover
        // constraints (`DisplaySites::defer_unsolved_constraints`) answers
        // with goals *and* those constraints, as upstream's goal buffer does
        // (`getAllUnsolvedWarnings`).  Whether each printed piece is
        // upstream's is `goals::render_unsolved_constraints`'s question, and
        // it refuses otherwise.  Never `Checked`: the verdict is `Goals`.
        if mode == super::AuditMode::Interaction
            && live > 0
            && st.display.as_deref().is_some_and(|d| d.deferred_constraints)
        {
            return Ok(Discharge::Ran(
                "interaction load: the unsolved constraints are reported as \
                 [UnsolvedConstraints] in the goal buffer, as getAllUnsolvedWarnings does",
            ));
        }
        if mode == super::AuditMode::Interaction && live == 0 {
            return Ok(Discharge::Ran(
                "interaction load: unsolved metavariables and interaction \
                 points are goals (cmd_load' continues with Cmd_metas), and \
                 no constraint is live",
            ));
        }
        if holes > 0 {
            return Err(format!(
                "{holes} interaction point(s) — holes — are unsolved; `agda` \
                 reports [UnsolvedInteractionMetas] for that"
            ));
        }
        if open > 0 {
            return Err(format!(
                "{open} of the {} metavariable(s) are still unsolved; `agda` \
                 reports [UnsolvedMetaVariables] for that",
                st.meta_count()
            ));
        }
        if live > 0 {
            if std::env::var_os("RAGDA_UNSOLVED_DUMP").is_some() {
                super::dump_unsolved(st);
            }
            return Err(format!(
                "{live} constraint(s) were never solved; `agda` reports \
                 [UnsolvedConstraints] for that"
            ));
        }
        Ok(Discharge::Ran(
            "every metavariable is InstV and no constraint is live",
        ))
    }

    /* ---------------------------------------------------------------------- */
    /* 2. Rules.Positivity                                                    */
    /* ---------------------------------------------------------------------- */

    /// `checkPositivity_` ran for every data and record type.
    ///
    /// The evidence is `dataMutual`/`recMutual`.  Both start as `None` —
    /// `rules/data.rs` and `rules/record.rs` write `mutual: None` when they
    /// build the `Defn` — and the **only** thing in the crate that writes
    /// `Some` is `rules::decl::set_mutual`, which runs inside
    /// `check_positivity` after the occurrence graph has been built, from that
    /// graph's own strongly connected components.  So `Some(_)` on a data or
    /// record type means the positivity checker built a graph containing it,
    /// which is the thing that has to be true.
    ///
    /// A *copy* (`dataClause`/`recClause` set) is skipped, and that is
    /// upstream's own behaviour rather than a gap: `Positivity.hs`'s
    /// `isDatatype` matches only `Datatype{dataClause = Nothing}` and
    /// `Record{recClause = Nothing}`, so `checkPositivity_` never puts a copy
    /// in an occurrence graph either.  It is sound because a copy's positivity
    /// is the *original's* positivity — `M'.D` is `M.D args` — and the
    /// original was checked where it was declared.
    ///
    /// This used to be a refusal, on the grounds that module application was
    /// not ported and a copy was therefore a state the audit had never seen.
    /// [`agda_tc::monad::signature::apply_section`] now produces them, and
    /// refusing would turn every `module M' = M args` over a `data` into an
    /// exit 86.
    fn positivity(st: &TCState) -> Result<Discharge, String> {
        let mut seen = 0usize;
        let mut cancelled = 0usize;
        for d in live(st) {
            let (kind, mutual, is_copy, decided) = match concrete(&d.the_def) {
                Defn::Datatype(dt) => (
                    "data type",
                    dt.mutual.is_some(),
                    dt.clause.is_some(),
                    dt.positivity_checked,
                ),
                Defn::Record(r) => (
                    "record type",
                    r.mutual.is_some(),
                    r.clause.is_some(),
                    r.positivity_checked,
                ),
                _ => continue,
            };
            // `isDatatype` returns `Nothing` for a copy, so upstream's
            // `checkPositivity_` skips it too; it is not in the denominator.
            if is_copy {
                continue;
            }
            seen += 1;
            if !decided {
                cancelled += 1;
            }
            let name = st.terms.qname(d.name).to_string();
            if !mutual {
                return Err(format!(
                    "the {kind} {name} has no dataMutual/recMutual, so \\
                     checkPositivity_ never put it in an occurrence graph"
                ));
            }
        }
        // `mutual.is_some()` alone is NOT evidence the check decided anything:
        // `set_mutual` runs for a cancelled check too, exactly as upstream's
        // does.  `positivity_checked` is the field that tells them apart, and
        // without consulting it this row would say `Ran` for a module whose
        // check a pragma switched off.
        Ok(if seen == 0 {
            Discharge::Vacuous("the module declares no data or record type")
        } else if cancelled > 0 {
            Discharge::Cancelled(
                "at least one data or record type carries {-# NO_POSITIVITY_CHECK #-}, \
                 so decide_positivity returned NotChecked for it",
            )
        } else {
            Discharge::Ran("every data and record type has a mutual block from setMutual")
        })
    }

    /* ---------------------------------------------------------------------- */
    /* 3. Rules.Data's universe check                                         */
    /* ---------------------------------------------------------------------- */

    /// `fitsIn`, whose failure is `ConstructorDoesNotFitInData`.
    ///
    /// # This row is the weakest of the six, and here is exactly how weak
    ///
    /// `fitsIn` leaves nothing behind in the state that could not also have
    /// been computed without it: its result is the constructor's arity, which
    /// is just the length of the type's `Pi` spine.  So there is no field to
    /// read the way [`positivity`] reads `recMutual`.  What is checked here
    /// instead is the *shape* that only its two call sites can produce — a
    /// `Defn::Constructor` whose `data_name` resolves to a `Defn::Datatype` or
    /// `Defn::Record` in this same signature — because
    /// `rules::data::check_constructor` and `rules::record::check_rec_def` are
    /// the only two places in the crate that build a `Defn::Constructor` from
    /// source, and both call `fits_in` unconditionally, before
    /// `add_definition`, on a path where its failure propagates.
    ///
    /// That is an argument about the code, not about the state, and it is the
    /// one row of the six for which that is true.  It is pinned from the
    /// outside instead: `~/agda/test/Fail` has goldens naming
    /// `[ConstructorDoesNotFitInData]`, and the `Fail` column of
    /// `scripts/score.sh` is what keeps them exiting 42.
    fn data_universe(st: &TCState) -> Result<Discharge, String> {
        let mut seen = 0usize;
        // Constructors of a type checked under `{-# NO_UNIVERSE_CHECK #-}`:
        // `fitsIn` ran for them, but with its `fitSort` switched off
        // (`Rules/Data.hs:1813`), so they are counted as cancelled.
        let mut cancelled = 0usize;
        for d in live(st) {
            let Defn::Constructor(c) = concrete(&d.the_def) else {
                continue;
            };
            seen += 1;
            let parent = st
                .def_id(c.data_name)
                .and_then(|i| st.definition(i))
                .map(|p| concrete(&p.the_def));
            // `DatatypeData::universe_check_off` / its `RecordData` twin:
            // serialised, so an imported such type counts here too.
            if matches!(
                parent,
                Some(Defn::Datatype(dt)) if dt.universe_check_off
            ) || matches!(parent, Some(Defn::Record(r)) if r.universe_check_off)
            {
                cancelled += 1;
            }
            if !matches!(parent, Some(Defn::Datatype(_) | Defn::Record(_))) {
                return Err(format!(
                    "the constructor {} has no data or record type in this \
                     signature, so it did not come from checkConstructor and \
                     fitsIn cannot be known to have run for it",
                    st.terms.qname(d.name)
                ));
            }
        }
        Ok(if seen == 0 {
            Discharge::Vacuous("the module declares no constructor")
        } else if cancelled > 0 {
            Discharge::Cancelled(
                "every constructor came from checkConstructor, which calls \
                 fitsIn; at least one type carries {-# NO_UNIVERSE_CHECK #-}, \
                 so its fitSort and checkIndexSorts were skipped",
            )
        } else {
            Discharge::Ran("every constructor came from checkConstructor, which calls fitsIn")
        })
    }

    /* ---------------------------------------------------------------------- */
    /* 6. Rewriting.Confluence                                                */
    /* ---------------------------------------------------------------------- */

    /// `checkConfluenceOfRules`, whose failure is `RewriteNonConfluent` and
    /// four more.
    ///
    /// Vacuous exactly when there is no rewrite rule to be confluent about.
    /// Rules are keyed by their head symbol and a head is always a definition,
    /// so scanning every definition's `sigRewriteRules` entry sees all of
    /// them; `defMatchable` is checked too, since a definition some rule
    /// matches on is a definition a rule exists for.
    ///
    /// With rules present the row is still `Vacuous`, for a different
    /// reason: `addRewriteRules` runs `checkConfluenceOfRules` only under
    /// `whenJustM (optConfluenceCheck <$> pragmaOptions)` (`Rewriting.hs:152`),
    /// and the import merge likewise (`Imports.hs:354`).  Both
    /// `--confluence-check` and `--local-confluence-check` are
    /// `Effect::Unhonoured` in `crate::options`, so no module that reaches
    /// this audit has either, and upstream checks nothing.
    fn confluence(st: &TCState, opts: &super::PragmaOptions) -> Result<Discharge, String> {
        use agda_tc::monad::options::ConfluenceCheck;
        // `mergeInterface`'s `checkConfluenceOfRules confChk rews` over each
        // imported module's rules, under *that* module's options
        // (`Imports.hs:354-377`), runs in `check_cone_writing`
        // (`merge_confluence_schedule`); a failure there is the run's error.
        // This row only has to know it ran.
        if let Some(why) = st.merge_confluence_gap {
            return Err(why.to_owned());
        }
        match opts.confluence_check {
            None => {}
            Some(ConfluenceCheck::GlobalConfluenceCheck | ConfluenceCheck::LocalConfluenceCheck) => {
                // Every own rule went through `add_rewrite_rules`, which runs
                // `checkConfluenceOfRules` (`Rewriting.hs:155`), and every
                // function through `check_fun_def_s`, which runs
                // `checkConfluenceOfClauses` (`Rules/Def.hs:474`); each
                // refuses what it does not port, and its failures are
                // `errorWarnings`.
                return Ok(Discharge::Ran(
                    "crate::confluence ran checkConfluenceOfRules on every REWRITE rule and \
                     checkConfluenceOfClauses on every function",
                ));
            }
        }
        let mut any_rule = false;
        for d in live(st) {
            if !st.rewrite_rules(d.name).is_empty() {
                any_rule = true;
                continue;
            }
            // A symbol some rule matches on: a rule exists, and the same
            // reasoning applies.
            if !d.matchable.is_empty() {
                any_rule = true;
            }
        }
        if any_rule {
            return Ok(Discharge::Vacuous(
                "--confluence-check is off (the option table refuses it), so \
                 checkConfluenceOfRules does not run (Rewriting.hs:152)",
            ));
        }
        Ok(Discharge::Vacuous("the signature has no rewrite rule"))
    }

    /* ---------------------------------------------------------------------- */
    /* 5. TypeChecking.Coverage                                               */
    /* ---------------------------------------------------------------------- */

    /// `checkCoverage`, whose failure is `CoverageIssue`.
    ///
    /// **This row is `Ran`, and it was not when this module was written.**
    /// `agda_tc::compiled_clause::compile_clauses` is now wired at upstream's
    /// own call site and consumes `crate::coverage::coverage_check`'s
    /// three-way verdict: `Covered` proceeds, `Incomplete` is exit 42
    /// `[CoverageIssue]`, `CannotDecide` is exit 86.  The evidence read here is
    /// `funCompiled`, which `compile_definition` writes **after** that ladder
    /// and only on the `Covered` branch.
    ///
    /// The row needed no redesign when that landed, which was the point of the
    /// `Ran`/`Vacuous` split: it asks "did the pass run and pass", not "is the
    /// pass missing".  The `Vacuous` arm that used to carry it — one
    /// all-variable clause per function, `rules::def::is_trivially_covering`'s
    /// theorem re-derived — is gone, because `funCompiled` is strictly
    /// stronger and reading a weaker proof when a stronger one is present is
    /// how an audit goes stale.
    ///
    /// # The known false positive
    ///
    /// `agda_tc::coverage` over-rejects `~/agda/test/Succeed/Issue3407`:
    /// upstream filters the missing case with `checkEmptyTel`
    /// (`TypeChecking/Empty.hs`), which is not ported, so the port answers
    /// `Incomplete` where `agda` answers covered.  `coverage/tests.rs`'s
    /// `no_clauses_at_an_uninhabited_type_is_over_rejected` pins it.  That was
    /// harmless while there was no success arm; with one it is a **wrong
    /// rejection of valid code**, exit 42 with a tag `agda` does not print.
    /// It is a bug in `agda_tc::coverage`, not here — this row can only read
    /// the verdict it is given — and it is over-rejection, which is the
    /// permitted direction, but it is the one case in this file's blast radius
    /// that got *worse* rather than better when the arm landed.
    /// The [`coverage`] failure for functions whose definition is a live
    /// `CheckFunDef` constraint (upstream's postponed definition), as opposed
    /// to one that never arrived.  Read by the batch verdict.
    pub const PENDING_DEFINITION: &str =
        "a function's definition is postponed as a live CheckFunDef constraint";
    /// The two [`termination`] failures that are about an unsolved
    /// metavariable only.  Read by the batch verdict.
    pub const UNSOLVED_META_HIDES_CALL: &str =
        "a term still contains an unsolved metavariable, which could hide a recursive call";
    pub const UNSOLVED_SORT_META_HIDES_CALL: &str =
        "a sort still contains an unsolved metavariable, which could hide a recursive call";

    fn coverage(st: &TCState) -> Result<Discharge, String> {
        let mut covered = 0usize;
        let mut cancelled = 0usize;
        // Functions whose definition upstream postponed as a live
        // `CheckFunDef` constraint (`Rules/Def.hs` `checkFunDef`'s
        // `addConstraint … CheckFunDef`): they have no clauses because they
        // were never checked, in `agda` too, which reports the constraint as
        // `[UnsolvedConstraints]` (`Fail/FrozenMVar2`: "Check definition of
        // +-assoc").  Still a failure of this row -- nothing was covered --
        // but one that [`PENDING_DEFINITION`] names, so that the batch verdict
        // can tell it from a definition that never arrived.
        let pending: HashSet<QNameId> = st
            .sleeping_constraints()
            .filter(|c| st.constraint_is_live(*c))
            .filter_map(|c| match &st.constraint(c).constraint.value {
                agda_tc::monad::state::Constraint::CheckFunDef { name, .. } => Some(*name),
                _ => None,
            })
            .collect();
        let mut first_pending: Option<String> = None;
        for d in live(st) {
            let name = || st.terms.qname(d.name).to_string();
            match concrete(&d.the_def) {
                Defn::Function(f) => {
                    if f.clauses.is_empty() {
                        // Nothing to cover.  A record projection is a
                        // `Defn::Function` with no clauses — `rules/record.rs`
                        // generates it and the evaluator projects rather than
                        // reduces — and `compile_definition` returns early
                        // without writing `funCompiled` for it, so it must not
                        // be asked for the pass's footprint.  Anything *else*
                        // with no clauses is a definition that never arrived,
                        // which `agda` reports as `MissingDefinitions`.
                        if f.projection.is_none() && pending.contains(&d.name) {
                            first_pending.get_or_insert_with(|| {
                                format!("{PENDING_DEFINITION}: {}", name())
                            });
                            continue;
                        }
                        if f.projection.is_none() {
                            return Err(format!(
                                "{} is a function with no clauses and is not a \
                                 projection",
                                name()
                            ));
                        }
                        continue;
                    }
                    // A copy is `CoverageCheck::Skip`, so `funCompiled` says
                    // nothing about it — and the theorem is re-derived here
                    // rather than trusted.
                    //
                    // `monad::signature::add_constant` compiles a copy's
                    // clause with `CoverageCheck::Skip`, on the stated grounds
                    // that "a copy's clause is `|tel|` variable patterns and a
                    // body, with no matching anywhere, so there is nothing to
                    // cover-check".  That is true of what `copy_def_` builds
                    // today, and it is exactly the shape of evidence the
                    // termination row was reading when `Fail/Issue7751` reached
                    // exit 0: a field written by the copier, read as though the
                    // pass had written it.  So the auditor checks the theorem
                    // itself — every pattern a variable — instead of taking
                    // `Skip`'s word for it.  If `copy_def_` ever grows a clause
                    // that matches, this refuses rather than certifies.
                    //
                    // (The comment that used to stand here said `Skip` was
                    // "not reachable from source".  It is: `apply_section` →
                    // `copy_def` → `add_constant` is reachable from every
                    // `module M' = M args`, and `certifiable_decl`'s
                    // `D::ModuleMacro` arm no longer refuses those.)
                    if d.copy {
                        if let Some(c) = f.clauses.iter().find(|c| {
                            c.named_pats
                                .iter()
                                .any(|p| !matches!(p.thing.thing, Pattern::VarP(..)))
                        }) {
                            let _ = c;
                            return Err(format!(
                                "{} is a copy whose clause matches on something, \
                                 and monad::signature::add_constant compiled it \
                                 with CoverageCheck::Skip",
                                name()
                            ));
                        }
                        continue;
                    }
                    // The footprint.  `compile_definition` writes
                    // `DefnPatch::FunCompiled(Some(_))` only *after*
                    // `compile_clauses` has returned `Ok`, and
                    // `compile_clauses` runs `coverage_verdict` first and
                    // refuses on `CannotDecide`.  So `funCompiled = Some(_)`
                    // on a function with clauses says the coverage checker
                    // ran on those clauses and answered `Covered` or
                    // `Incomplete`; the latter is told apart below.
                    //
                    // Copatterns need no separate refusal any more: a
                    // copattern definition reaches `compile_clauses` like any
                    // other and either gets a verdict or is `CannotDecide`,
                    // which is exit 86 before this audit runs.
                    if f.compiled.is_none() {
                        return Err(format!(
                            "{} has {} clause(s) but no funCompiled, so \
                             compile_clauses never ran the coverage check on it",
                            name(),
                            f.clauses.len()
                        ));
                    }
                    // `Coverage::Incomplete` compiles and keeps the partial
                    // case tree too, as upstream does (`Coverage.hs:207-212`),
                    // and lists the function in `stLocalPartialDefs`.  The
                    // recorded `CoverageIssue` already poisons the whole
                    // ledger ([`audit_in`]'s precondition); this is the row's
                    // own evidence, so that it does not rest on that list.
                    //
                    // Under `{-# NON_COVERING #-}` upstream lists the function
                    // and raises nothing (`Coverage.hs:211`): the pragma took
                    // the check off the table, which is `Cancelled`, never
                    // `Ran`.  So it is under `--allow-incomplete-matches`,
                    // whose warning mode holds no `CoverageIssue`
                    // (`Options/Base.hs:819`), and for an imported module's
                    // partial function, which the list holds whether the
                    // import was checked in this run or loaded
                    // (`iPartialDefs`, `TCState::import_partial_defs`).
                    match st.partial_defs.get(&d.name) {
                        // An interaction load's `CoverageIssue`, which the
                        // goal buffer reports ([`audit_excusing`]): the
                        // checker ran on the clauses and found the gap.
                        Some(true) if excused_coverage(d.name) => {}
                        Some(true) => {
                            return Err(format!(
                                "{} is a partial definition: its coverage check \
                                 found a missing case",
                                name()
                            ));
                        }
                        Some(false) => cancelled += 1,
                        None => {}
                    }
                    covered += 1;
                }
                // `checkPrimitive` installs a primitive's clauses from the
                // primitive table, not from source, and `compile_definition`
                // passes them `mt = None` — so a primitive's case tree is one
                // that *no* coverage check stands behind.  None of the
                // primitive table is ported, so this is a state the audit has
                // never seen; refuse it rather than read its case tree as
                // evidence.
                Defn::Primitive(p) => {
                    if !p.clauses.is_empty() {
                        // Two ways a `Defn::Primitive` can have clauses, and
                        // only one of them is a coverage check that ran.
                        //
                        // * `checkPrimitive` installs a primitive's clauses
                        //   from `Primitive.hs`'s table, and
                        //   `compile_definition` passes them `mt = None` — so
                        //   its case tree is one that *no* coverage check
                        //   stands behind.  None of the primitive table is
                        //   ported, so this is a state the audit has never
                        //   seen; refuse it rather than read the tree as
                        //   evidence.
                        // * `Rules/Builtin.hs`'s `BuiltinPrim` arm
                        //   *reclassifies* a definition the user wrote:
                        //   `{-# BUILTIN NATPLUS _+_ #-}` turns the
                        //   `Defn::Function` `checkFunDef` built into a
                        //   `Defn::Primitive` carrying the same clauses.  The
                        //   coverage checker ran on those clauses, under the
                        //   `Function` arm's own rule — and
                        //   [`PrimitiveData::covered`] is that rule's answer,
                        //   recorded at the reclassification and travelling
                        //   with the clause list it is about.  Refusing here
                        //   refused every signature that transitively imports
                        //   `Agda.Builtin.Nat`, for a check that had passed.
                        //
                        // `d.copy` is belt and braces: `covered` is already
                        // `false` for a copy, because a copy's tree is
                        // `CoverageCheck::Skip`.
                        if !p.covered || d.copy {
                            return Err(format!(
                                "the primitive {} has clauses, which compile_definition \
                                 compiles without a coverage check",
                                name()
                            ));
                        }
                        covered += 1;
                    }
                }
                Defn::Axiom { .. }
                | Defn::GeneralizableVar { .. }
                | Defn::Datatype(_)
                | Defn::Record(_)
                | Defn::Constructor(_) => {}
                // A forward-declared data or record type that never got a
                // definition.  `agda` reports `MissingDefinitions`.
                //
                // Unless the reflection `declareData` made it in this module
                // (`TCState::reflected_data_sigs`): no nicifier saw that
                // signature, and upstream accepts the module
                // (`test/Succeed/Issue7576b`).  Nothing can match on it or
                // construct it, so it has no clause to cover.  An importer's
                // audit does not have the set and refuses.
                Defn::DataOrRecSig { .. } => {
                    if st.reflected_data_sigs.contains(&d.name) {
                        continue;
                    }
                    return Err(format!("{} was declared and never defined", name()));
                }
                // `concrete` peels these, so this arm is dead; it is spelled
                // out rather than wildcarded so that a new `Defn` variant is a
                // compile error here.
                Defn::AbstractDefn(_) => {
                    return Err("AbstractDefn survived concrete()".to_owned());
                }
            }
        }
        if let Some(why) = first_pending {
            return Err(why);
        }
        Ok(if covered == 0 {
            Discharge::Vacuous("the module defines no function clause")
        } else if cancelled > 0 {
            Discharge::Cancelled(
                "at least one function with a missing case carries \
                 {-# NON_COVERING #-} or was checked under \
                 --allow-incomplete-matches, so coverageCheck raised no \
                 CoverageIssue for it; every other function with clauses carries a \
                 funCompiled from compile_clauses",
            )
        } else {
            Discharge::Ran("every function with clauses carries a funCompiled from compile_clauses")
        })
    }

    /* ---------------------------------------------------------------------- */
    /* 4. Termination.TermCheck                                               */
    /* ---------------------------------------------------------------------- */

    /// `termMutual`, whose failure is `TerminationIssue`.
    ///
    /// Two routes, in this order:
    ///
    /// * **Ran.**  `Clause::recursive` is
    ///   [`ClauseRecursive::MaybeRecursive`] until the size-change analysis
    ///   has looked at the clause — its own doc-comment says "the analysis has
    ///   not run yet" — and `recTerminates` is `None` until `setTerminates`
    ///   writes it.  Those two are the termination checker's footprint, and
    ///   they are what this route reads.
    ///
    ///   **`funTerminates` is deliberately not the evidence.**
    ///   `rules/def.rs` writes `Some(true)` into it *unconditionally*, from a
    ///   theorem rather than from an analysis, so reading it as "termination
    ///   ran" would be reading a constant.  It is consulted only to reject
    ///   `Some(false)`, which is a recorded *failure* and can only have come
    ///   from a real run.
    ///
    /// * **Vacuous.**  [`acyclic`] re-derives, from the signature this audit
    ///   is holding, that the call graph has no cycle.  That is not a
    ///   weakening of upstream: `termMutual` computes `sccs <- recursive
    ///   allNames` and, when there are none, reports *"Trivially terminating"*
    ///   and returns `mempty` without running the size-change analysis at all
    ///   (`TermCheck.hs:191–200`).  A module whose call graph is acyclic takes
    ///   exactly that branch, so the pass and the proof agree by construction.
    ///
    /// The `Vacuous` route deliberately does **not** consult
    /// `rules::def::calls_an_incomplete_function`, which maintains the same
    /// invariant one definition at a time.  An audit that asked the guard
    /// whether the guard was happy would be the "absence of an objection" this
    /// arm exists to stop being.
    fn termination(st: &mut TCState, mode: super::AuditMode) -> Result<Discharge, String> {
        // Before either route, and on **both** of them: see
        // [`domain_attributes`].
        domain_attributes(st)?;
        // A function the termination checker said no to, with no pragma
        // taking the block off the table: upstream's `TerminationIssue`,
        // which `rules::decl::check_termination` records and goes on from.
        // The recorded warning already poisons the whole ledger
        // ([`audit_in`]'s precondition); this is the row's own refusal, so
        // that neither a verdict nor an importable image ([`audit_module`])
        // rests on that list alone.  (It used to be left to [`acyclic`],
        // which refuses the cycle such a function is on.)
        if let Some(d) = live(st).into_iter().find(|d| match concrete(&d.the_def) {
            Defn::Function(f) => {
                !f.clauses.is_empty()
                    && f.terminates == Some(false)
                    && !f.flags.has(FunctionFlags::TERMINATION_CANCELLED)
                    && !excused_termination(d.name)
            }
            _ => false,
        }) {
            return Err(format!(
                "{} failed the termination check (funTerminates = Just False) \
                 and carries no TERMINATING or NON_TERMINATING pragma",
                st.terms.qname(d.name)
            ));
        }
        if let Some(d) = termination_ran(st) {
            return Ok(d);
        }
        acyclic(st, mode)
    }

    /// The two attributes `ConcreteToAbstract` should reject on a function
    /// domain and does not: `@lock`/`@tick` (needs `--guarded`) and `@♭`/`@♯`
    /// (needs `--cohesion`).
    ///
    /// Upstream both are `[AttributeKindNotEnabled]`, raised on the *concrete*
    /// syntax.  [`crate::pipeline::certifiable`] catches the spelling that
    /// annotates a whole declaration (`postulate @lock A : Set`,
    /// `~/agda/test/Fail/Issue4927-1`, `Issue4927-6`, `Issue5034-1`,
    /// `Issue5034-2`); nothing short of a full concrete-`Expr` walker sees the
    /// one that annotates a *domain inside a type* (`_ : @lock Set → Set`,
    /// `Issue5034-3`, `Issue5034-4`; `_ : @♭ Set → Set₁`, `Issue4927-3`), so it
    /// is caught here, on the elaborated type, where it is a single field
    /// comparison.
    ///
    /// # Why this is its own walk
    ///
    /// It used to live inside [`mentions`], the call-graph extractor, on the
    /// grounds that that walk visits every type in the signature.  It does —
    /// but [`termination`] only *reaches* it on the `Vacuous` route, and takes
    /// the `Ran` route as soon as the real termination checker has left a
    /// footprint.  So the guard silently stopped running for any module
    /// containing a function definition with clauses:
    ///
    /// ```agda
    /// postulate Z : Set₁
    /// f : @lock Set → Set₁
    /// f _ = Z
    /// ```
    ///
    /// reached **exit 0** while `postulate f : @lock Set → Set` was correctly
    /// refused — measured, both ways.  A guard whose coverage depends on which
    /// branch an unrelated row takes is not a guard, so it runs on its own now
    /// and unconditionally.
    ///
    /// Relevance and quantity are deliberately not tested: `.A → B` and `@0`
    /// are ordinary, are handled, and are all over the corpus.  This is the
    /// two *unported* modalities only.
    fn domain_attributes(st: &mut TCState) -> Result<(), String> {
        let roots: Vec<agda_tc::syntax_internal::TermId> =
            live(st).into_iter().map(|d| d.ty.get().term).collect();
        let mut tc = Tc::new(st);
        let mut work = roots;
        let mut seen: HashSet<agda_tc::syntax_internal::TermId> = HashSet::new();
        while let Some(u) = work.pop() {
            // As in `mentions`: a solved meta standing in the middle of a type
            // hides everything underneath it.  An *unsolved* one has already
            // cost the module its certificate in `solved_metas`.
            let u = agda_tc::reduce::instantiate(&mut tc, u)
                .map_err(|e| format!("instantiating a type for the attribute scan: {e:?}"))?;
            if !seen.insert(u) {
                continue;
            }
            match tc.st.terms.view(u) {
                Term::Pi(d, cod) => {
                    let dom = *tc.st.terms.dom(d);
                    let info = tc.st.terms.arg_info(dom.info);
                    // The lock half of the annotation is no longer this
                    // guard's business: `crate::pragma::check_attributes`
                    // reports `[AttributeKindNotEnabled]` for every `@lock`
                    // and `@tick` the parser saw unless `--guarded` is on, and
                    // under `--guarded` they are checked by the type checker
                    // (`agda_tc::lock`, `rules::term::check_domain`,
                    // `rules::modality::lambda_modality_check`).  `@rewrite`
                    // is still unported.
                    if agda_syntax::common::is_rewrite(&info.annotation.rewrite) {
                        return Err(
                            "a @rewrite annotation appears on a function domain, \
                             and local rewriting is not ported"
                                .to_owned(),
                        );
                    }
                    if info.modality.cohesion != agda_syntax::common::default_cohesion() {
                        return Err(
                            "a cohesion attribute (@♭ / @♯) appears on a function domain; \
                             it needs --cohesion, and ConcreteToAbstract does not report \
                             [AttributeKindNotEnabled] for it"
                                .to_owned(),
                        );
                    }
                    work.push(dom.value);
                    work.push(cod.body.term);
                }
                Term::Lam(_, b) => work.push(b.body),
                Term::DontCare(v) => work.push(v),
                Term::Dummy(agda_tc::syntax_internal::DummyKind::DummyBrave(t), _) => {
                    work.push(t);
                }
                // A type's remaining shapes carry no `Dom`: the arguments of a
                // `Def`/`Con`/`Var` spine are terms, and a domain attribute
                // can only be written where a binder is.
                Term::Def(..)
                | Term::Con(..)
                | Term::Var(..)
                | Term::MetaV(..)
                | Term::Sort(_)
                | Term::Level(_)
                | Term::Lit(_)
                | Term::Dummy(..) => {}
            }
        }
        Ok(())
    }

    /// The `Ran` route: did the real pass leave its footprint on everything it
    /// would have had to visit?
    ///
    /// Is a copied `Datatype`/`Record`'s synthesised clause one whose
    /// termination obligation has been discharged?
    ///
    /// `None` — no clause at all — is vacuous: `copy_def_` gives every copied
    /// data and record type a clause, so this is a definition that came from
    /// somewhere else and has no copier's stamp to distrust.
    ///
    /// `MaybeRecursive` is `copy_def_`'s honest ledger entry for a copy that
    /// joined an *open* mutual block, where `ts'` can name something that block
    /// has not finished checking.  Nothing re-stamps a data or record clause
    /// afterwards, so it is still the copier speaking, and the answer is no.
    fn copy_clause_discharged(cl: Option<&agda_tc::syntax_internal::Clause>) -> bool {
        match cl {
            None => true,
            Some(c) => c.recursive != ClauseRecursive::MaybeRecursive,
        }
    }

    /// # A copy's footprint is not a footprint, and what replaced the blanket
    ///
    /// This route used to open with `if d.copy { return None; }` — one copied
    /// definition anywhere in the signature and the whole route declined, for
    /// every definition in the file.  The hazard it was holding back is
    /// `~/agda/test/Fail/Issue7751`:
    ///
    /// ```agda
    /// module M (X : Set) where
    ///   data X' : Set where
    /// Bad : Set
    /// open M Bad
    /// Bad = X'
    /// ```
    ///
    /// `agda` 2.9.0 reports `[TerminationIssue]` naming the call `Bad` *at the
    /// module application*.  The cycle runs `Bad → X' → Bad` through the copy's
    /// `dataClause`, this route looked at no `Defn::Datatype` at all, and it
    /// still answered `Ran` on the strength of `Bad` — a signature whose one
    /// interesting definition it had never visited.
    ///
    /// The blanket is gone because the stamp it could not trust is now written
    /// honestly.  `monad::signature::copy_def_` used to put
    /// `ClauseRecursive::NotRecursive` on a copy's synthesised clause as a
    /// literal; it now writes `NotRecursive` only when the copy is alone in its
    /// mutual block — where it is a theorem about a freshly created name — and
    /// `MaybeRecursive` otherwise.  See the ledger comment at that clause for
    /// the argument, and for what upstream does instead
    /// (`Termination/TermCheck.hs:110`'s `A.Apply {} -> return mempty` plus
    /// `tryReduceNonRecursiveClause`, which this port does not have).
    ///
    /// So the `Function` arm below needs no copy test: a copy that is a fresh
    /// inline function presents the same `MaybeRecursive` any unchecked
    /// function does.  What *did* need an arm is the copied `Datatype` and the
    /// copied `Record`, because `rec_check::mark_recursive` re-stamps only a
    /// `Defn::Function` — so a copied data or record clause keeps the copier's
    /// stamp for ever, and nothing else in this route would ever read it.
    /// That is the `Issue7751` shape, and it is now refused one definition at a
    /// time rather than by refusing the file.
    ///
    /// Deferring to [`acyclic`] is a strict weakening of what this route
    /// claims and can only make the audit refuse more often: `acyclic` either
    /// re-derives the theorem from the signature in front of it or says why it
    /// could not.
    fn termination_ran(st: &TCState) -> Option<Discharge> {
        let mut relevant = 0usize;
        let mut cancelled = 0usize;
        for d in live(st) {
            match concrete(&d.the_def) {
                // # A pragma that took the block off the table
                //
                // `termMutual` (`TermCheck.hs:180-188`):
                //
                // ```haskell
                // if (Info.mutualTerminationCheck i `elem` [ NoTerminationCheck, Terminating ]) then do
                //     forM_ allNames $ \ q -> setTerminates q $ Just True -- considered terminating!
                //     return mempty
                // else if (Info.mutualTerminationCheck i == NonTerminating) then do
                //     forM_ allNames $ \ q -> setTerminates q $ Just False
                //     return mempty
                // ```
                //
                // Neither arm runs the size-change analysis and both return
                // `mempty`: no `TerminationIssue` can come out of the block,
                // whatever its clauses are, and `agda` exits 0 (measured on
                // `{-# TERMINATING #-} f = f` and `{-# NON_TERMINATING #-}
                // f = f`; both are `SafeFlag*` errors under `--safe`, which
                // the nicifier raises here too).  So the clauses carry no
                // `rec_check` stamp and `funTerminates` is the pragma's
                // literal — neither is evidence, and this definition is
                // counted as *cancelled*, never as `Ran`.
                // `FunctionFlags::TERMINATION_CANCELLED` is written only by
                // those two arms, so it cannot be set on a definition whose
                // block was analysed.
                Defn::Function(f)
                    if !f.clauses.is_empty()
                        && f.flags.has(FunctionFlags::TERMINATION_CANCELLED) =>
                {
                    relevant += 1;
                    cancelled += 1;
                }
                // # A generated Kan operation (`funIsKanOp`)
                //
                // `defineCompData`'s `hcomp-D` (`rules::data_comp`) is
                // generated, never seen by `termMutual`, and recorded as
                // upstream records it: `setTerminates name (Just True)` and
                // a `MaybeRecursive` clause (`Rules/Data.hs:614`, "Or:
                // NotRecursive; is it known to be non-recursive?").  Its
                // only recursion is through its own filler under the
                // projections, at the lattice-smaller face `φ ∨ ~ i`, which
                // is the construction's own argument and not a user's.  So
                // it carries no evidence for this row and is skipped, as a
                // definition with no clauses would be; reading its
                // `MaybeRecursive` as "the pass did not run" sent every
                // module importing a `--cubical-compatible` data type down
                // the acyclicity route.
                Defn::Function(f) if f.is_kan_op.is_some() && f.terminates == Some(true) => {}
                Defn::Function(f) if !f.clauses.is_empty() => {
                    relevant += 1;
                    // A recorded failure: the pass ran and said no.  It should
                    // have been an error before it got here, so treat it as
                    // "not discharged" and let `acyclic` have its say.
                    if f.terminates == Some(false) {
                        // An interaction load's `TerminationIssue`, which the
                        // goal buffer reports ([`audit_excusing`]): the pass
                        // ran, and its answer is the warning.
                        if excused_termination(d.name) {
                            continue;
                        }
                        return None;
                    }
                    if f
                        .clauses
                        .iter()
                        .any(|c| c.recursive == ClauseRecursive::MaybeRecursive)
                    {
                        return None;
                    }
                }
                // # Why a record's footprint is `is_some`, not `Some(true)`
                //
                // `termFunction` (`TermCheck.hs:430-447`) writes
                // `setTerminates name (Just False)` for a failing record and
                // then **discards the error**:
                //
                // ```haskell
                // case theDef def of
                //   -- Records need not terminate, so we just put the error
                //   -- on the debug log.
                //   Record{} -> do reportSDoc "term.warn.no" 10 …; mempty
                //   _        -> return $ singleton err
                // ```
                //
                // So `Just False` on a record is not "the pass ran and said
                // no, and that should have been an error" — the reading that
                // justifies the `Function` arm above.  It is upstream's own
                // exemption, and the reason for it is that a record type is
                // not a function: a bad recursion through one is refused by
                // `checkPositivity_`, which this build runs and audits
                // separately.  What this route needs from a record is the
                // *footprint* — that `termMutual` reached it at all — and
                // `Some(_)` is exactly that.
                //
                // # It was `Some(true)` for a while, and why it no longer is
                //
                // An earlier relaxation to `is_some()` was **measured and
                // reverted**: it took `test/Fail`'s exit-0 row from 1 to 4 —
                // `Issue121`, `Issue4447False` and `UnguardedEtaRecord`. None
                // is a termination case; the strict test was masking real
                // positivity and eta gaps, because every signature contains a
                // record and so this arm refused *every* file.
                //
                // **Re-measured 2026-09-26: two of the three are closed.**
                // `Issue121` and `Issue4447False` stay refused under `is_some()`,
                // the positivity fixes since having closed them. The third was
                // a real gap: `rules::decl::unguarded_record` still had the
                // pre-2.9 behaviour — silently switch eta off — where Agda 2.9.0
                // raises `[UnguardedEtaRecord]` (PR #8533). That is now ported,
                // and with it the `Fail` sweep's exit-0 row is back to the two
                // agda-parity cases under the relaxed test.
                //
                // So the test is upstream's own: the footprint is
                // `is_some()` — `termMutual` reached the record — and
                // `Some(false)` is upstream's exemption, not a failure. This is
                // what lets a coinductive record (`tl : S`) be certified at
                // all, which `{-# INLINE c #-}` constructors need.
                // A record whose block `termMutual` left through its
                // `--no-termination-check` exit keeps upstream's
                // `recTerminates = Nothing`; `term_mutual` records *that* exit
                // in the serialised `RecordData::termination_off`, and only
                // that bit turns `None` into "cancelled" rather than "never
                // reached".
                Defn::Record(r) if r.terminates.is_none() && r.termination_off => {
                    relevant += 1;
                    cancelled += 1;
                }
                Defn::Record(r) => {
                    relevant += 1;
                    if r.terminates.is_none() {
                        return None;
                    }
                    // A copy's `recClause` is a *new* obligation that the
                    // source's `recTerminates` says nothing about: it is the
                    // clause `R' = R ts'`, and everything interesting about it
                    // is in `ts'`, which did not exist when the source was
                    // checked.  `copy_def_` stamps it `NotRecursive` only when
                    // the copy is alone in its mutual block; otherwise it is
                    // `MaybeRecursive` and this is the reader that sees so.
                    if d.copy && !copy_clause_discharged(r.clause.as_ref()) {
                        return None;
                    }
                }
                // A copied `Datatype`'s `dataClause`, which nothing else in
                // this route reads.  `rec_check::mark_recursive` re-stamps a
                // `Defn::Function` and `mark_non_recursive` a `Function` or a
                // `Record`; neither touches a `Datatype`, so this clause
                // carries the copier's stamp and no one else's.  It is
                // `~/agda/test/Fail/Issue7751`'s cycle, and it is counted as
                // *relevant* for the same reason the `Defn::Primitive` arm
                // below is: a definition this route does not count is a
                // definition a neighbour can answer `Ran` on behalf of.
                //
                // A non-copy `Defn::Datatype` is still not counted.  Upstream's
                // `termDef` extracts nothing from one (`TermCheck.hs:520`'s
                // `_ -> return empty`), so there is no footprint to read, and
                // asking for one would refuse every file with a data type in
                // it.
                Defn::Datatype(dt) if d.copy => {
                    relevant += 1;
                    if !copy_clause_discharged(dt.clause.as_ref()) {
                        return None;
                    }
                }
                // # Why a `Defn::Primitive` with clauses is *relevant*
                //
                // `Rules/Builtin.hs`'s `BuiltinPrim` arm reclassifies the
                // `Defn::Function` `checkFunDef` built into a
                // `Defn::Primitive` carrying the same clauses.  This arm used
                // not to exist, and its absence was wrong in both directions.
                //
                // *Refusing.*  `Agda/Builtin/Nat.agda` defines nothing but
                // functions that a `BUILTIN` pragma then reclassifies, so
                // after the pragmas the signature held no definition this
                // route counted at all: `relevant` stayed 0, the route
                // declined, and `acyclic` refused the file on the cycle
                // `_+_ -> _+_`.  Every module in the corpus that transitively
                // imports `Agda.Builtin.Nat` died there.
                //
                // *Accepting.*  Worse, the skip was not neutral.  A file that
                // held one ordinary non-recursive function beside the
                // reclassified one — `three = suc zero + suc (suc zero)`,
                // which is `scripts/cert-oracle.sh`'s `AccBuiltinPrimCover` —
                // made `relevant` 1 on the strength of `three` and answered
                // `Ran` over a signature whose one interesting definition this
                // route had never looked at.  That is the same shape as the
                // `Definition::copy` bug recorded above.
                //
                // [`PrimitiveData::terminates`] is the evidence, and it is the
                // footprint the source `Defn::Function` carried — its clauses'
                // `ClauseRecursive` stamps, which only `rec_check` writes and
                // only after the size-change analysis ran — copied across in
                // the same expression that copies the clauses.  A
                // `Defn::Primitive` from any other source carries `false` and
                // sends the audit to `acyclic`, which is the safe direction.
                Defn::Primitive(p) if !p.clauses.is_empty() => {
                    relevant += 1;
                    if !p.terminates {
                        return None;
                    }
                }
                _ => {}
            }
        }
        if relevant == 0 {
            return None;
        }
        Some(if cancelled > 0 {
            Discharge::Cancelled(
                "at least one mutual block carries {-# TERMINATING #-} or \
                 {-# NON_TERMINATING #-}, or was checked under \
                 --no-termination-check, so termMutual skipped it; every \
                 other clause has a ClauseRecursive verdict, every record has \
                 recTerminates, and every reclassified primitive carries the \
                 one its clauses were given",
            )
        } else {
            Discharge::Ran(
                "every clause has a ClauseRecursive verdict, every record has \
                 recTerminates, and every reclassified primitive carries the one \
                 its clauses were given",
            )
        })
    }

    /* ---------------------------------------------------------------------- */
    /* The call graph                                                         */
    /* ---------------------------------------------------------------------- */

    /// One node of the three arenas, so the walk can be an explicit worklist
    /// rather than recursion over user-controlled depth.
    #[derive(Clone, Copy, PartialEq, Eq, Hash)]
    enum Item {
        T(TermId),
        S(SortId),
        L(LevelId),
    }

    /// The `Vacuous` route: the call graph over this signature has no cycle,
    /// so every unfolding chain is finite and nothing can fail to terminate.
    ///
    /// # What the edges are, and why they are upstream's
    ///
    /// `TermCheck.hs`'s `termDef` extracts calls from `termType (defType def)`
    /// for *every* name, and then from
    ///
    /// * `Function{ funClauses }` — each clause, via `termClause`;
    /// * `Record{ recPars, recTel }` — the field telescope, via `termRecTel`,
    ///   which is why a recursive record is a real termination question and
    ///   not only a positivity one;
    /// * everything else — `_ -> return empty`.  A data type contributes no
    ///   calls at all; its danger is positivity's, not termination's.
    ///
    /// The edges below are that list, plus two deliberate over-approximations:
    /// a `Con` head and a `Proj` eliminator also make an edge, though upstream
    /// does not turn them into calls.  Both only ever *add* edges, so they can
    /// only make this refuse more often.
    ///
    /// An edge to a name with no definition in this signature is dropped: a
    /// module's imports cannot mention the module importing them —
    /// `CyclicModuleDependency` is rejected before checking starts — so no
    /// cycle can run out through one and back.
    fn acyclic(st: &mut TCState, mode: super::AuditMode) -> Result<Discharge, String> {
        let roots = call_graph_roots(st);
        if roots.is_empty() {
            return Ok(Discharge::Vacuous("the signature is empty"));
        }

        // A definition an interaction load's `TerminationIssue` names
        // ([`excused_termination`]) is reported as not terminating, and so is
        // every cycle through it: its own calls are not followed.  A cycle
        // that avoids every such definition is still found below
        // (`test/Fail/Issue7751`: `Bad` reaches the copied `X'`, whose
        // clause reaches `Bad`).
        let mut cut = false;
        let mut edges: HashMap<QNameId, Vec<QNameId>> = HashMap::new();
        {
            let mut tc = Tc::new(st);
            for (q, items) in roots {
                if excused_termination(q) {
                    cut = true;
                    edges.insert(q, Vec::new());
                    continue;
                }
                let out = mentions(&mut tc, items, mode)?;
                edges.insert(q, out);
            }
        }

        // Iterative three-colour DFS.  `grey` is the current path, so the
        // cycle can be named in the refusal.
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum Colour {
            Grey,
            Black,
        }
        let mut colour: HashMap<QNameId, Colour> = HashMap::new();
        let mut starts: Vec<QNameId> = edges.keys().copied().collect();
        starts.sort_unstable();
        for start in starts {
            if colour.contains_key(&start) {
                continue;
            }
            // `(node, how many of its edges have been walked)`.
            let mut path: Vec<(QNameId, usize)> = vec![(start, 0)];
            colour.insert(start, Colour::Grey);
            loop {
                let Some(&(q, i)) = path.last() else { break };
                let out = edges.get(&q).map_or(&[][..], |v| &v[..]);
                if i >= out.len() {
                    colour.insert(q, Colour::Black);
                    path.pop();
                    continue;
                }
                let next = out[i];
                path.last_mut().expect("just read").1 = i + 1;
                match colour.get(&next) {
                    Some(Colour::Black) => {}
                    Some(Colour::Grey) => {
                        let cycle: Vec<String> = path
                            .iter()
                            .skip_while(|(p, _)| *p != next)
                            .map(|(p, _)| st.terms.qname(*p).to_string())
                            .collect();
                        return Err(format!(
                            "the call graph has a cycle ({} -> {}), and \
                             Agda.Termination.TermCheck is not ported, so \
                             whether it terminates is undecided here",
                            cycle.join(" -> "),
                            st.terms.qname(next)
                        ));
                    }
                    None => {
                        colour.insert(next, Colour::Grey);
                        path.push((next, 0));
                    }
                }
            }
        }
        if cut {
            return Ok(Discharge::Vacuous(
                "the call graph over the whole signature is acyclic once the \
                 calls of the definitions the load's TerminationIssue reports \
                 are dropped",
            ));
        }
        Ok(Discharge::Vacuous(
            "the call graph over the whole signature is acyclic, which is \
             termMutual's own `null sccs` branch",
        ))
    }

    /// Every definition's `termDef` roots: what the call extractor would walk.
    fn call_graph_roots(st: &TCState) -> Vec<(QNameId, Vec<Item>)> {
        let mut out = Vec::with_capacity(st.definition_count());
        for d in live(st) {
            let ty = d.ty.get();
            // `termType (defType def)`, for every name whatever it is.
            let mut items = vec![Item::T(ty.term), Item::S(ty.sort)];
            match concrete(&d.the_def) {
                Defn::Function(f) => {
                    for c in f.clauses.iter() {
                        for e in &c.tel.entries {
                            items.push(Item::T(st.terms.dom(e.dom).value));
                        }
                        if let Some(b) = c.body {
                            items.push(Item::T(b));
                        }
                        if let Some(t) = &c.ty {
                            items.push(Item::T(t.thing.term));
                            items.push(Item::S(t.thing.sort));
                        }
                        // Patterns carry terms in `DotP` and in the endpoints
                        // of `IApplyP`; upstream's `termClause` looks at them
                        // too.
                        for p in c.named_pats.iter() {
                            pattern_items(&p.thing.thing, &mut items);
                        }
                    }
                }
                // `termRecTel recPars recTel`.  The parameters are included
                // as well as the fields: upstream treats them as the pattern
                // variables, which cannot add a call, so keeping them can only
                // over-approximate.
                Defn::Record(r) => {
                    for e in &r.tel.entries {
                        items.push(Item::T(st.terms.dom(e.dom).value));
                    }
                    if let Some(c) = &r.clause {
                        if let Some(b) = c.body {
                            items.push(Item::T(b));
                        }
                    }
                }
                Defn::Datatype(dt) => {
                    items.push(Item::T(dt.sort.get().term));
                    items.push(Item::S(dt.sort.get().sort));
                    if let Some(c) = &dt.clause {
                        if let Some(b) = c.body {
                            items.push(Item::T(b));
                        }
                    }
                }
                Defn::Primitive(p) => {
                    for c in p.clauses.iter() {
                        if let Some(b) = c.body {
                            items.push(Item::T(b));
                        }
                    }
                }
                // `_ -> return empty`: the type, already pushed, is all there
                // is.  Spelled out so a new `Defn` variant is a compile error.
                Defn::Axiom { .. }
                | Defn::DataOrRecSig { .. }
                | Defn::GeneralizableVar { .. }
                | Defn::Constructor(_)
                | Defn::AbstractDefn(_) => {}
            }
            out.push((d.name, items));
        }
        out
    }

    /// The terms a pattern carries.
    fn pattern_items(p: &agda_tc::syntax_internal::DeBruijnPattern, items: &mut Vec<Item>) {
        match p {
            Pattern::VarP(..) => {}
            Pattern::DotP(_, t) => items.push(Item::T(*t)),
            Pattern::LitP(..) => {}
            Pattern::ProjP(..) => {}
            Pattern::IApplyP(_, x, y, _) => {
                items.push(Item::T(*x));
                items.push(Item::T(*y));
            }
            Pattern::ConP(_, _, ps) | Pattern::DefP(_, _, ps) => {
                for q in ps.iter() {
                    pattern_items(&q.thing.thing, items);
                }
            }
        }
    }

    /// Every `QName` mentioned anywhere under `roots`.
    ///
    /// Instantiates as it walks, for the reason `rules/def.rs`'s own walk
    /// does: an assigned meta standing in the middle of a body hides every
    /// name underneath it.  An *un*assigned one is refused — though
    /// [`solved_metas`] has already rejected the module if there is one, so
    /// this arm is belt and braces rather than the only guard.
    fn mentions(tc: &mut Tc<'_>, roots: Vec<Item>, mode: super::AuditMode) -> Result<Vec<QNameId>, String> {
        // `MetaV`/`MetaS` -> `return empty` (`TermCheck.hs:1212-1214`, and
        // the `Sort` instance): see the `Term::MetaV` arm.
        let metas_are_no_calls =
            tc.st.pragma_options().allow_unsolved || mode == super::AuditMode::Interaction;
        let mut work = roots;
        let mut seen: HashSet<Item> = HashSet::new();
        let mut names: HashSet<QNameId> = HashSet::new();
        while let Some(it) = work.pop() {
            let it = match it {
                Item::T(u) => Item::T(
                    agda_tc::reduce::instantiate(tc, u)
                        .map_err(|e| format!("instantiating a term for the call graph: {e:?}"))?,
                ),
                // Sorts have to be instantiated too, and the first draft did
                // not: `Sort::MetaS` was refused on sight, so a *solved* sort
                // meta — which every `Set` gets, and which the level solver
                // fills in immediately — read as "an unsolved metavariable
                // that could hide a recursive call".  Every module mentioning
                // `Set` was refused.  `instantiate_sort` is
                // `instantiate`'s sort half and follows the assignment.
                Item::S(s) => Item::S(
                    agda_tc::reduce::instantiate_sort(tc, s)
                        .map_err(|e| format!("instantiating a sort for the call graph: {e:?}"))?,
                ),
                other => other,
            };
            if !seen.insert(it) {
                continue;
            }
            match it {
                Item::T(u) => {
                    let spine: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                    match tc.st.terms.view(u) {
                        Term::Def(q, _) => {
                            names.insert(q);
                        }
                        Term::Con(ch, _, _) => {
                            names.insert(tc.st.terms.con_head(ch).name);
                        }
                        // `MetaV x args -> return empty` (`TermCheck.hs:1212-1214`):
                        // "Unsolved metas are not considered termination
                        // problems, there will be a warning for them anyway."
                        // Without `--allow-unsolved-metas` that warning is the
                        // rejection, and this row's failure only names it
                        // (the batch verdict's `termination_ok`).  With the
                        // flag the module's metas stay unsolved for good, so
                        // nothing can unfold through one; the spine is still
                        // walked below, which only adds edges.  An
                        // interaction load reads it as upstream's checker
                        // does: its metas are goals, the load is not a
                        // success, and a later give re-runs the termination
                        // check of the hole's clause (`redoChecks`,
                        // `agda_tc::interaction::give::redo_checks`) exactly
                        // where upstream does.
                        Term::MetaV(..) if !metas_are_no_calls => {
                            return Err(UNSOLVED_META_HIDES_CALL.to_owned());
                        }
                        Term::MetaV(..) => {}
                        Term::Lam(_, b) => work.push(Item::T(b.body)),
                        Term::Pi(d, cod) => {
                            let dom = *tc.st.terms.dom(d);
                            // The `@lock`/`@tick` and `@♭`/`@♯` checks used to
                            // be here, because this walk visits every type in
                            // the signature.  It does — but only on
                            // `termination`'s `Vacuous` route, so they stopped
                            // running the moment a module had a function
                            // definition in it.  They are now
                            // [`domain_attributes`], which runs first and on
                            // both routes.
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
                        Term::Dummy(k, _) => {
                            if let agda_tc::syntax_internal::DummyKind::DummyBrave(t) = k {
                                work.push(Item::T(t));
                            }
                        }
                        Term::Var(..) | Term::Lit(_) => {}
                    }
                    for e in spine {
                        match e {
                            Elim::Apply(_, v) => work.push(Item::T(v)),
                            Elim::IApply(x, y, r) => {
                                work.push(Item::T(x));
                                work.push(Item::T(y));
                                work.push(Item::T(r));
                            }
                            Elim::Proj(_, q) => {
                                names.insert(q);
                            }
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
                            names.insert(q);
                            for e in tc.st.terms.elims(tier, es).to_vec() {
                                if let Some(v) = e.is_apply() {
                                    work.push(Item::T(v));
                                }
                            }
                        }
                        Sort::MetaS(..) if !metas_are_no_calls => {
                            return Err(UNSOLVED_SORT_META_HIDES_CALL.to_owned());
                        }
                        // As `Term::MetaV`, whose spine is still walked: that
                        // only adds edges.
                        Sort::MetaS(_, es) => {
                            for e in tc.st.terms.elims(tier, es).to_vec() {
                                if let Some(v) = e.is_apply() {
                                    work.push(Item::T(v));
                                }
                            }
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
        let mut out: Vec<QNameId> = names.into_iter().collect();
        out.sort_unstable();
        Ok(out)
    }
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::audit::{self, Discharge, Ledger};
    use super::PragmaOptions;

    /// Every vetted tag is a name `agda` 2.9.0 actually has.
    ///
    /// [`super::NAMES`] is the list of constructor heads
    /// [`super::type_error_name`] will print as `error: [...]`, which is the
    /// string `test/Fail`'s goldens are compared against.  An entry that is
    /// not an Agda error name is therefore a *confident wrong tag*: the run
    /// rejects for what may well be the right reason and then labels it with
    /// something no golden can ever match and no user can look up.
    ///
    /// That has happened once already — the table carried `UnequalSorts`,
    /// which is not an Agda 2.9.0 name — and it was found by hand.
    /// [`agda_driver::interaction::options::errors::ALL_ERROR_NAMES`] is
    /// transcribed from the running `agda --help=error`, so the check is a
    /// containment test against ground truth rather than against another
    /// transcription of the same Haskell.
    ///
    /// Dotted sub-errors (`SplitError.NotADatatype`) are matched on their
    /// **top-level** component, because that is what a `TypeError`
    /// constructor head can be: upstream nests a second enum inside the
    /// constructor and `errorNameString` joins the two with a dot.
    ///
    /// Two catalogues, not one, and that is upstream's shape rather than a
    /// widening to make the test pass.  A golden's `error: [...]` tag is
    /// `errorNameString` for a `TypeError` *or* `warningNameToString` for a
    /// member of `errorWarnings` — `test/Fail/BadInductionRecursion1.err` is
    /// `error: [NotStrictlyPositive]`, and `NotStrictlyPositive_` lives in
    /// `Options/Warnings.hs:338`, not in `Options/Errors.hs`.  So a vetted tag
    /// must be in one of the two lists; being in neither is the defect.
    #[test]
    fn every_vetted_error_tag_is_a_real_agda_error_name() {
        use agda_driver::interaction::options::errors::ALL_ERROR_NAMES;
        use agda_driver::interaction::options::warnings::ALL_WARNING_NAMES;
        let warnings: Vec<String> =
            ALL_WARNING_NAMES.iter().map(|w| w.to_flag_name()).collect();
        for n in agda_tc::error_names::NAMES.iter().chain(agda_tc::error_names::GENERIC_NAMED) {
            let is_error = ALL_ERROR_NAMES
                .iter()
                .any(|a| *a == *n || a.split('.').next() == Some(*n));
            let is_warning = warnings.iter().any(|w| w == *n);
            assert!(
                is_error || is_warning,
                "`{n}` is in typecheck::NAMES but neither `agda --help=error` nor \
                 the errorWarnings catalogue lists it.  Printing it would put a tag \
                 in `error: [...]` that no golden can match; either it is \
                 misspelled, or it is a name from a different Agda version."
            );
        }
    }

    /// No tag is vetted twice.
    ///
    /// [`super::type_error_name`] takes the *first* match, so a duplicate is
    /// silent — and the table is edited by hand, one commit at a time, with a
    /// paragraph of prose between most entries.
    #[test]
    fn the_vetted_tags_are_distinct() {
        let mut seen = std::collections::HashSet::new();
        for n in agda_tc::error_names::NAMES {
            assert!(seen.insert(*n), "`{n}` appears twice in typecheck::NAMES");
        }
    }

    fn full() -> Ledger {
        Ledger {
            solved_metas: Ok(Discharge::Ran("metas")),
            positivity: Ok(Discharge::Ran("positivity")),
            data_universe: Ok(Discharge::Ran("fitsIn")),
            termination: Ok(Discharge::Vacuous("acyclic")),
            coverage: Ok(Discharge::Ran("funCompiled")),
            confluence: Ok(Discharge::Vacuous("no rewrite rules")),
        }
    }

    /// Six rows in, six rows out.  The count is the assertion: `certify` is the
    /// only constructor of a [`audit::Certificate`], so if it ever reported
    /// fewer rows than the ledger has, a pass would be going unmentioned in the
    /// one place that is supposed to enumerate them.
    #[test]
    fn a_complete_ledger_certifies_and_names_every_pass() {
        let c = full().certify().expect("all six rows are Ok");
        assert_eq!(c.rows().len(), 6);
        for needle in [
            "checkSolvedMetas",
            "Rules.Positivity",
            "Rules.Data fitsIn",
            "Termination.TermCheck",
            "TypeChecking.Coverage",
            "Rewriting.Confluence",
        ] {
            assert!(
                c.rows().iter().any(|r| r.contains(needle)),
                "no row names {needle}: {:?}",
                c.rows()
            );
        }
    }

    /// A cancelled pass certifies, and the certificate **says it was
    /// cancelled** rather than claiming it ran.
    ///
    /// # Why this is a unit test and not an oracle row
    ///
    /// `certify` accepts `Ran` and `Cancelled` alike, because `agda` accepts a
    /// module carrying `{-# NO_POSITIVITY_CHECK #-}`.  So the two are
    /// **indistinguishable by exit code**, and a `scripts/*-oracle.sh` row —
    /// which compares exit codes — cannot tell a truthful `Cancelled` from a
    /// spurious `Ran`.  Measured 2026-09-26: stubbing the write site to
    /// `let decided = true` leaves every exit code in the corpus unchanged.
    ///
    /// The certificate's *text* is therefore the only observable that
    /// distinguishes them, which is what this asserts.  Same lesson as
    /// `scripts/ctor-scope-oracle.sh`'s `tag` column: an exit-code-only check
    /// passes the wrong build clean.
    #[test]
    fn a_cancelled_pass_certifies_but_does_not_claim_to_have_run() {
        let mut l = full();
        l.positivity = Ok(Discharge::Cancelled("NO_POSITIVITY_CHECK was given"));
        let c = l.certify().expect("a cancelled pass still certifies, as agda accepts it");
        let text = c.rows().join(" | ");
        assert!(
            text.contains("cancelled by pragma"),
            "the certificate must say the pass was cancelled; got: {text}"
        );
        assert!(
            !text.contains("Rules.Positivity: ran"),
            "the certificate must NOT claim positivity ran; got: {text}"
        );
    }

    /// The rows say *how* each pass was discharged, not merely that it was.
    /// A reader of `-v1` has to be able to tell a pass that ran from an
    /// obligation this binary proved empty, because the second is a statement
    /// about the fragment and the first is a statement about the checker.
    #[test]
    fn a_certificate_distinguishes_a_pass_that_ran_from_one_that_was_vacuous() {
        let c = full().certify().expect("all six rows are Ok");
        let termination = c
            .rows()
            .iter()
            .find(|r| r.contains("Termination.TermCheck"))
            .expect("there is a termination row");
        assert!(termination.contains("vacuous"), "{termination}");
        let coverage = c
            .rows()
            .iter()
            .find(|r| r.contains("TypeChecking.Coverage"))
            .expect("there is a coverage row");
        assert!(coverage.contains("ran"), "{coverage}");
    }

    /// One undischarged row refuses the whole module, and the refusal names
    /// which row it was.  This is the property the deleted "nothing was
    /// skipped" arm did not have.
    #[test]
    fn one_undischarged_pass_refuses_the_whole_module() {
        let mut l = full();
        l.termination = Err("the call graph has a cycle (f -> f)".to_owned());
        let why = l.certify().err().expect("an Err row must refuse");
        assert!(why.contains("Termination.TermCheck"), "{why}");
        assert!(why.contains("cycle"), "{why}");
    }

    /// Every row, one at a time: none of the six is decorative.
    #[test]
    fn each_of_the_six_rows_can_refuse_on_its_own() {
        for i in 0..6 {
            let mut l = full();
            match i {
                0 => l.solved_metas = Err("x".to_owned()),
                1 => l.positivity = Err("x".to_owned()),
                2 => l.data_universe = Err("x".to_owned()),
                3 => l.termination = Err("x".to_owned()),
                4 => l.coverage = Err("x".to_owned()),
                _ => l.confluence = Err("x".to_owned()),
            }
            assert!(
                l.certify().is_err(),
                "row {i} did not refuse on its own"
            );
        }
    }

    /// A state nothing was checked in has nothing for any pass to do, and the
    /// audit says so with six `Vacuous` rows rather than silently.
    ///
    /// The point is not that an empty module is interesting; it is that
    /// `audit` fills in all six rows for *every* input, so a row cannot be
    /// left unset and read as `Ok` by omission.
    #[test]
    fn an_empty_signature_audits_to_a_complete_ledger() {
        let mut st = agda_tc::monad::state::TCState::new();
        let c = audit::audit(&mut st, Default::default())
            .certify()
            .expect("an empty signature discharges every pass");
        assert_eq!(c.rows().len(), 6);
    }

    /* ---------------------------------------------------------------------- */
    /* The wire                                                               */
    /* ---------------------------------------------------------------------- */

    /// Parse a command line's worth of pragma options the way the driver does.
    #[cfg(feature = "pragma-options")]
    fn parsed(words: &[&str]) -> PragmaOptions {
        use agda_driver::interaction::options::{parse_pragma_options, CommandLineOptions};
        let ws: Vec<String> = words.iter().map(|s| (*s).to_owned()).collect();
        let (r, _) = parse_pragma_options(&ws, &CommandLineOptions::default());
        super::tc_pragma_options(&r.expect("the driver knows these flags"))
    }

    /// **Every field `agda-tc` reads is actually wired to the flag that sets
    /// it, in both polarities.**
    ///
    /// This is what keeps `agda_tc::monad::options::PragmaOptions` honest
    /// about being a *projection* of the driver's record rather than a second
    /// copy of it that drifts.  A field that stops being filled in — or that
    /// is filled from the wrong accessor, which is the failure a field-by-field
    /// transcription invites — fails here rather than silently reverting the
    /// option to its default, which is exactly how `conversion::opts` came to
    /// hard-code eight switches to `false`.
    ///
    /// The defaults are checked too, because "the flag works" and "the absence
    /// of the flag leaves the default" are different claims and the second is
    /// the one that stops a leniency becoming global.
    #[cfg(feature = "pragma-options")]
    #[test]
    fn every_field_comes_from_the_driver_accessor() {
        let d = parsed(&[]);
        assert_eq!(d, PragmaOptions::default(), "no flags must be the defaults");

        assert!(parsed(&["--prop"]).prop && !d.prop);
        assert!(parsed(&["--two-level"]).two_level && !d.two_level);
        // `--type-in-type` switches `_optUniverseCheck` *off*; the accessor is
        // the positive one and `type_in_type()` is its negation.
        assert!(!parsed(&["--type-in-type"]).universe_check && d.universe_check);
        assert!(parsed(&["--type-in-type"]).type_in_type() && !d.type_in_type());
        assert!(parsed(&["--omega-in-omega"]).omega_in_omega && !d.omega_in_omega);
        assert!(parsed(&["--cumulativity"]).cumulativity && !d.cumulativity);
        assert!(parsed(&["--level-universe"]).level_universe && !d.level_universe);
        // `_optUniversePolymorphism :: WithDefault 'True`, so the flag that
        // moves it is the negative one, and `has_universe_polymorphism()` is
        // the accessor the three readers call.
        assert!(
            !parsed(&["--no-universe-polymorphism"]).universe_polymorphism
                && d.universe_polymorphism
        );
        assert!(
            !parsed(&["--no-universe-polymorphism"]).has_universe_polymorphism()
                && d.has_universe_polymorphism()
        );
        // `_optIrrelevance :: WithDefault 'True`, so the flag that moves it is
        // the negative one.
        assert!(!parsed(&["--no-irrelevance"]).irrelevance && d.irrelevance);
        assert!(parsed(&["--allow-unsolved-metas"]).allow_unsolved && !d.allow_unsolved);
        assert!(!parsed(&["--no-positivity-check"]).positivity_check && d.positivity_check);
        assert!(!parsed(&["--no-termination-check"]).termination_check && d.termination_check);
        assert!(parsed(&["--sized-types"]).sized_types && !d.sized_types);
        assert!(parsed(&["--guardedness"]).guardedness && !d.guardedness);
        assert!(parsed(&["--without-K"]).without_k && !d.without_k);
        assert!(parsed(&["--safe"]).safe && !d.safe);
        assert!(parsed(&["--cubical-compatible"]).cubical_compatible && !d.cubical_compatible);
        assert!(parsed(&["--guarded"]).guarded && !d.guarded);
        assert!(parsed(&["--lossy-unification"]).first_order && !d.first_order);
        assert!(parsed(&["--double-check"]).double_check && !d.double_check);
        assert!(parsed(&["--rewriting"]).rewriting && !d.rewriting);
        // `_optInferAbsurdClauses :: WithDefault 'True`: the negative flag moves it.
        assert!(
            !parsed(&["--no-infer-absurd-clauses"]).infer_absurd_clauses
                && d.infer_absurd_clauses
        );
        // `_optProjectionLike :: WithDefault 'True`.
        assert!(!parsed(&["--no-projection-like"]).projection_like && d.projection_like);

        // `--termination-depth=N` is `CutOff (N - 1)`, and the two `CutOff`
        // types are now one type, so this is the value the termination
        // checker's `TerEnv` takes.
        assert_eq!(
            parsed(&["--termination-depth=4"]).termination_depth,
            agda_tc::termination::CutOff::CutOff(3)
        );

        // `impliedPragmaOptions`: `--cubical` implies `--without-K` and
        // `--cubical-compatible`, so this also checks that the accessors are
        // the collapsed ones and not the raw `WithDefault`s.
        let c = parsed(&["--cubical"]);
        assert!(c.cubical.is_some());
        assert!(c.without_k, "--cubical implies --without-K");
        assert!(c.two_level_enabled(), "--cubical implies isTwoLevelEnabled");
    }

    /// A `TCState` whose only content is one uninstantiated metavariable.
    fn state_with_one_open_meta() -> agda_tc::monad::state::TCState {
        use agda_syntax::top_level_module_name::ModuleNameHash;
        use agda_tc::monad::base::{
            Frozen, Judgement, MetaAuxId, MetaInfo, MetaInstantiation, MetaKind, MetaVariable,
            RangeId, ScopeId,
        };
        use agda_tc::monad::{CheckpointId, ContextId};
        use agda_tc::syntax_internal::{Tier, Type, Univ};
        use agda_tc::telescope::Teletype;

        let mut st = agda_tc::monad::state::TCState::new();
        let ty = {
            let l = st.terms.closed_level(Tier::Persistent, 0);
            let sort = st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
            let term = st.terms.sort_term(Tier::Persistent, sort);
            Type { sort, term }
        };
        st.new_meta(
            ModuleNameHash::default(),
            MetaVariable {
                info: MetaInfo {
                    context: ContextId::default(),
                    checkpoint: CheckpointId::ROOT,
                    scope: ScopeId::default(),
                    range: RangeId::default(),
                    modality: agda_syntax::common::default_modality(),
                    env_modality: agda_syntax::common::default_modality(),
                    generalizable: false,
                    run_occurs_check: true,
                },
                judgement: Judgement::IsSort { ty: Teletype::plain(ty) },
                instantiation: MetaInstantiation::OpenMeta(MetaKind::Normal),
                priority: 0,
                frozen: Frozen::Instantiable,
                kind: MetaKind::Normal,
                twin: None,
                aux: MetaAuxId::NONE,
            },
        );
        st
    }

    /// An unsolved metavariable refuses the module — **unless**
    /// `--allow-unsolved-metas` was given, in which case it does not.
    ///
    /// The default half is the one that must not regress: the leniency lives
    /// inside the option read, so with the flag absent nothing about the check
    /// changes.  See `solved_metas`' comment for the three upstream steps.
    #[test]
    fn an_unsolved_meta_refuses_unless_the_flag_asks_otherwise() {
        let mut st = state_with_one_open_meta();
        assert_eq!(st.open_metas().count(), 1);

        let why = match audit::audit(&mut st, PragmaOptions::default()).certify() {
            Err(why) => why,
            Ok(_) => panic!("an unsolved meta must refuse by default"),
        };
        assert!(why.contains("checkSolvedMetas"), "{why}");
        assert!(why.contains("UnsolvedMetaVariables"), "{why}");

        let lenient = PragmaOptions { allow_unsolved: true, ..Default::default() };
        let cert = audit::audit(&mut st, lenient)
            .certify()
            .expect("--allow-unsolved-metas must discharge the metas row");
        // Still six rows: the flag changes a verdict, not the shape of the
        // audit, and the row it changes still says what happened.
        assert_eq!(cert.rows().len(), 6);
        assert!(
            cert.rows().iter().any(|r| r.contains("--allow-unsolved-metas")),
            "the certificate must record why the row was discharged: {:?}",
            cert.rows()
        );

        // The meta is still there and still open.  Upstream keeps it too
        // (`getAllWarningsPreserving unsolvedWarnings`), which is why it never
        // writes an interface for such a file; "allow" is not "ignore".
        assert_eq!(st.open_metas().count(), 1);
    }

    /// `--allow-unsolved-metas` forgives the metas row **and nothing else**.
    ///
    /// Upstream removes exactly the three names in `unsolvedWarnings` from the
    /// warning set, so `CoverageIssue_`, `NotStrictlyPositive_`,
    /// `TerminationIssue_` and `ConstructorDoesNotFitInData_` stay in
    /// `errorWarnings` and stay fatal.
    #[test]
    fn allow_unsolved_metas_forgives_only_the_metas_row() {
        let lenient = PragmaOptions { allow_unsolved: true, ..Default::default() };
        for i in 1..6 {
            let mut st = state_with_one_open_meta();
            let mut l = audit::audit(&mut st, lenient);
            match i {
                1 => l.positivity = Err("x".to_owned()),
                2 => l.data_universe = Err("x".to_owned()),
                3 => l.termination = Err("x".to_owned()),
                4 => l.coverage = Err("x".to_owned()),
                _ => l.confluence = Err("x".to_owned()),
            }
            assert!(
                l.certify().is_err(),
                "row {i} must still refuse under --allow-unsolved-metas"
            );
        }
    }
}

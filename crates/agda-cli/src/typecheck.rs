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
/// accessor that is not a plain collapse (`&& opt_load_primitives`), and it is
/// not read here.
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
        irrelevance: o.opt_irrelevance(),
        allow_unsolved: o.opt_allow_unsolved(),
        positivity_check: o.opt_positivity_check(),
        termination_check: o.opt_termination_check(),
        sized_types: o.opt_sized_types(),
        guardedness: o.opt_guardedness(),
        termination_depth: o.opt_termination_depth(),
        without_k: o.opt_without_k(),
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
    // `check_expr` recurses with the source text, and `agda-tc`'s guard is a
    // counter rather than a stack probe, so the budget has to be one the main
    // thread's stack can actually absorb.  8 MiB is the default main-thread
    // stack on Linux and 4096 is what `TCState::new` budgets against it.
    st.set_depth_limit(4096);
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
}

/// What [`seed_decls`] accumulated over one module.
#[derive(Default)]
struct Seed {
    first_failure: Option<String>,
    skipped: usize,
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
/// user-controlled depth, and PORTING.md bans unbounded recursion over that.
/// The stack holds *slices*, and each entry is the tail of a run still to be
/// visited, so the declarations are seen in source order — which they have to
/// be, because a module's later definitions depend on its earlier ones.
fn seed_decls(st: &mut TCState, ds: &[a::Declaration], seed: &mut Seed) {
    // Each entry is a run of declarations still to visit; the top of the stack
    // is the innermost one.
    let mut stack: Vec<&[a::Declaration]> = vec![ds];
    while let Some(run) = stack.pop() {
        let Some((d, rest)) = run.split_first() else {
            continue;
        };
        // What is left of this run is resumed after whatever `d` pushes.
        if !rest.is_empty() {
            stack.push(rest);
        }
        match d {
            a::Declaration::ScopedDecl(s) => stack.push(s.decls.as_slice()),
            a::Declaration::Section(s) if s.telescope.telescope.is_empty() => {
                stack.push(&s.decls);
            }
            d => seed_one(st, d, seed),
        }
    }
}

/// One declaration of an imported module, under an undo mark.
fn seed_one(st: &mut TCState, d: &a::Declaration, seed: &mut Seed) {
    let mark = st.undo_mark();
    let outcome: TCM<()> = {
        let mut tc = Tc::new(st);
        agda_tc::rules::decl::check_decl(&mut tc, d)
    };
    match outcome {
        Ok(()) => st.commit(mark),
        Err(e) => {
            let why = cone_why(&e);
            st.rollback(mark);
            seed.skipped += 1;
            if seed.first_failure.is_none() {
                seed.first_failure = Some(why);
            }
        }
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
    imported: &[crate::imports::Imported],
    own: &[a::Declaration],
    opts: PragmaOptions,
) -> Verdict {
    check_cone_keeping_state(imported, own, &[], opts).0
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
}

impl ConeState {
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

/// [`check_cone`], keeping the state it built.
///
/// Split out for `crate::iface`: writing an interface is precisely the act of
/// keeping the signature, and `check_cone` dropping it is why no interface
/// could be written before.
pub fn check_cone_keeping_state(
    imported: &[crate::imports::Imported],
    own: &[a::Declaration],
    interaction_points: &[agda_syntax::position::Range],
    opts: PragmaOptions,
) -> (Verdict, ConeState) {
    let mut st = TCState::new();
    st.set_depth_limit(4096);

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
    let mut cone: Vec<ConeEntry> = Vec::with_capacity(imported.len());
    for m in imported {
        let before = st.definition_count();
        let metas_before = st.meta_count();
        st.set_pragma_options(m.options.clone());
        st.bump_reduce_generation();
        // `imported` is in dependency order (see `crate::imports::FileImports`
        // `imported`), so every name this module mentions is already in `st`.
        let mut seed = Seed::default();
        seed_decls(&mut st, &m.decls, &mut seed);
        cone.push(ConeEntry {
            name: m.name.clone(),
            incomplete: seed.first_failure,
            skipped: seed.skipped,
            definitions: st.definition_count().saturating_sub(before),
            refusal: m.refusal.clone(),
            metas: metas_before..st.meta_count(),
        });
    }
    // Back to this file's own options for its own declarations and for the
    // post-pass audit, which is about *this* module.  Same invalidation.
    st.set_pragma_options(opts);
    st.bump_reduce_generation();

    // The importing module's own warnings and metas, so that the `Unsupported`
    // line describes *this* file rather than the whole cone.
    let warnings_before = st.warnings().len();
    let cone_definitions = st.definition_count();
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
    let outcome: TCM<()> = {
        let mut tc = Tc::new(&mut st);
        agda_tc::rules::decl::check_decls(&mut tc, own)
    };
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
    if opts.allow_unsolved {
        for (c, m) in cone.iter_mut().zip(imported) {
            if c.refusal.is_none()
                && !m.options.allow_unsolved
                && audit::any_open_meta_in(&st, c.metas.clone())
            {
                c.refusal = Some(
                    "it left a metavariable unsolved and does not use \
                     --allow-unsolved-metas, which the importing module does, \
                     so this run's post-pass audit would excuse a meta agda \
                     reports"
                        .to_owned(),
                );
            }
        }
    }
    // The guard promised above is discharged inside `verdict_in_cone`: an
    // uncertified cone revokes the certificate there, so every variant is
    // already decided by the time it returns.
    let v = verdict_in_cone(&mut st, outcome, own.len(), &cone, opts);
    (
        v,
        ConeState {
            state: st,
            cone_definitions,
            cone_warnings: warnings_before,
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
fn verdict_in_cone(
    st: &mut TCState,
    outcome: TCM<()>,
    n_decls: usize,
    cone: &[ConeEntry],
    opts: PragmaOptions,
) -> Verdict {
    let v = verdict_with(st, outcome, n_decls, opts);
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
        Verdict::Checked(cert) => {
            let refused: Vec<&ConeEntry> =
                cone.iter().filter(|c| c.refusal.is_some()).collect();
            if cone.iter().all(|c| c.incomplete.is_none()) && refused.is_empty() {
                return Verdict::Checked(cert);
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
        v => return v,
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
    verdict_with(st, outcome, n_decls, opts)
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
) -> Verdict {
    let err = match outcome {
        Ok(()) => {
            // The success arm.  `Ok(())` out of `check_decls` is necessary and
            // *not* sufficient: what decides is whether all six post-passes
            // `errorWarnings` covers have positive evidence behind them.  See
            // the module documentation, and the 64 `test/Fail` cases the
            // previous "nothing objected" arm accepted.
            return match audit::audit(st, opts).certify() {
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
        if agda_tc::monad::base::debug_constraints_enabled() {
            eprintln!(
                "[type error] {:?} at {:?}\n  call: {}",
                data.kind,
                st.side.range(data.range),
                format!("{:?}", data.call).chars().take(2000).collect::<String>()
            );
            if let agda_tc::monad::base::TypeError::UnequalTerms { lhs, rhs, ty, .. } = &data.kind {
                let raw = |t: agda_tc::syntax_internal::TermId| {
                    agda_syntax::common::pretty::render(&agda_tc::pretty::raw_term(&st.terms, t))
                };
                eprintln!("  lhs: {}\n  rhs: {}", raw(lhs.get()), raw(rhs.get()));
                if let Some(t) = ty {
                    eprintln!("  ty:  {}", raw(t.get().term));
                }
            }
            if let agda_tc::monad::base::TypeError::UnequalTypes { lhs, rhs, .. } = &data.kind {
                let raw = |t: agda_tc::syntax_internal::TermId| {
                    agda_syntax::common::pretty::render(&agda_tc::pretty::raw_term(&st.terms, t))
                };
                eprintln!("  lhs: {}\n  rhs: {}", raw(lhs.get()), raw(rhs.get()));
            }
        }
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
            debug_constraints(st);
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

/// The `TypeError` constructor's name, which is the tag `test/Fail`'s goldens
/// carry in `error: [...]`.
///
/// `None` when it is not a name this crate has vetted; the caller then
/// reports `Unsupported` rather than inventing a tag.
fn type_error_name(k: &agda_tc::monad::base::TypeError) -> Option<&'static str> {
    // A *dotted* tag, and the only one that has to be computed rather than
    // looked up: upstream's `errorNameString` joins `CannotQuote` to the
    // constructor of the nested `CannotQuote` enum, so the constructor head
    // alone (`CannotQuote`) is not a name any golden carries — all sixteen of
    // them say `CannotQuote.Expression`, `.Hidden`, `.Ambiguous`, `.Nothing`
    // or `.Pattern`.  Looking the *result* up in `NAMES` rather than
    // returning it directly keeps the invariant that every printed tag is a
    // vetted one, so the two table tests still cover these five.
    if let agda_tc::monad::base::TypeError::CannotQuote(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    if let agda_tc::monad::base::TypeError::SplitError(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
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

/// `RAGDA_DEBUG_CONSTRAINTS=1`: dump every live constraint to stderr, with its
/// blocker and the raw terms it compares.  A diagnostic for this port's
/// developers only; nothing reads its output.
fn debug_constraints(st: &TCState) {
    if !agda_tc::monad::base::debug_constraints_enabled() {
        return;
    }
    use agda_tc::monad::state::Constraint as C;
    let raw = |t: agda_tc::syntax_internal::TermId| {
        agda_syntax::common::pretty::render(&agda_tc::pretty::raw_term(&st.terms, t))
    };
    for c in st.live_constraints() {
        let pc = st.constraint(c);
        let body = match &pc.constraint.value {
            C::ValueCmp { cmp, ty, lhs, rhs, .. } => format!(
                "ValueCmp {cmp:?} {} =?= {} : {}",
                raw(lhs.get()),
                raw(rhs.get()),
                raw(ty.get().term)
            ),
            C::LevelCmp { cmp, lhs, rhs } => format!(
                "LevelCmp {cmp:?} {} =?= {}",
                raw(lhs.get()),
                raw(rhs.get())
            ),
            other => format!("{other:?}"),
        };
        eprintln!("[constraint {c:?}] problems {:?} blocked on {:?}: {body}", pc.problems, pc.unblocker);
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
            let pc = st.constraint(*c);
            format!("{}/{}", head_of(&pc.constraint.value), head_of(&pc.unblocker))
        })
        .collect();
    v.sort();
    v.dedup();
    v.join(", ")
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
///
/// **That was an argument; here is the measurement.**  A first-blocker census
/// over both corpora, joined against `scripts/score.sh`'s own `golden_key`
/// applied to all 1850 goldens:
///
/// | constructor | `Fail` cases reaching it | goldens the tag would match | `Succeed` cases (files `agda` accepts) |
/// |---|---|---|---|
/// | `UnsolvedConstraints` | 51 | **32** | **60** |
/// | `UnsolvedMetas` | 7 | 0 — all seven goldens say `[UnsolvedConstraints]`, which is not this constructor's spelling | 4 |
/// | `NotLeqSort` | 13 | **0** | **29** |
/// | `Impossible` | 6 | 0 | 5 |
/// | `InvalidInstanceHeadType` | 2 | **2** | **0** |
///
/// Only the last has a clean record, and it is the only one this table gained.
/// Naming `UnsolvedConstraints` would buy 32 scored cases and pay with 19
/// `Fail` cases given a name their golden contradicts plus 60 `Succeed` files
/// rejected under a confident tag — which is the trade this table exists to
/// refuse.  The `unimplemented` line now carries the `Constraint` constructor
/// and `Blocker` of each stuck constraint ([`stuck_shapes`]) so that a future
/// attempt starts from a shape rather than from a count; the shapes were
/// looked at, and the best of them (`{ValueCmp/UnblockOnMeta}` alone) is 17
/// goldens matched against 3 contradicted and 22 `Succeed` files, which is not
/// clean either.
///
/// The five rows above are the *whole* census: `agda_tc`'s `TypeError` has 60
/// variants, 52 of them are vetted here, and the eight that are not are the
/// four still-refused rows above plus `GenericError` and `NoSuchName` (each
/// with its own arm in [`unfinished`]), `ScopeError` — whose only
/// constructions in the entire workspace are inside a `#[cfg(test)]` test in
/// `agda_tc::monad::base`, so it cannot reach this table from the binary — and
/// `UnequalSorts`, which has no raise site at all and is not an Agda 2.9.0
/// name either (see the removal note at the end of the table).
///
/// A number of the entries name a `TypeError` constructor `agda-tc` does not
/// have yet.  Those are inert by construction — [`type_error_name`] looks a
/// *constructor head* up in this table, so an entry with no constructor is
/// never reached — and are left in deliberately; see the four hiding errors
/// below for what that is for.  (`MetaIrrelevantSolution`, `NotAnExpression`,
/// `NotAValidLetBinding` and `ShouldBeEmpty` are the ones with no
/// `agda_tc::monad::base::TypeError` variant at all today.
/// `SortOfSplitVarError` left this list when `agda_tc::rules::lhs`'s
/// `check_fibrant_split` gave it a raise site.)
///
/// This paragraph used to give an exact count of the table and of the inert
/// half.  It had drifted by four, which is what a hand-maintained count does,
/// so it is gone; what is *asserted* instead is the pair of properties that
/// can actually go wrong:
///
///   * [`tests::every_vetted_error_tag_is_a_real_agda_error_name`] — every
///     entry is a name `agda --help=error` or the `errorWarnings` catalogue
///     lists, so no entry can put an invented tag in `error: [...]`.  The
///     table carried `UnequalSorts`, which is neither, until that was noticed
///     by hand.
///   * [`tests::the_vetted_tags_are_distinct`] — no entry appears twice.
///     `VariableIsIrrelevant` and `VariableIsErased` each did, silently,
///     because [`type_error_name`] takes the first match.
const NAMES: &[&str] = &[
    // `quote`, both halves.  These five are reached from *two* raise sites —
    // `agda_tc::rules::term::check_quote` for a term and
    // `ScopeError::CannotQuote` for a pattern — and `type_error_name` has the
    // only arm in this file that computes a tag instead of matching a
    // constructor head, because upstream's name for them is dotted.  Every
    // one of the five has at least one `test/Fail` golden: `QuoteNothing` and
    // `QuoteMustBeAppliedToIdentifier` (`.Nothing`), `QuoteHidden` and
    // `QuotePatternHidden` (`.Hidden`), `AmbiguousQuote` (`.Ambiguous`),
    // `QuoteLiteral`/`QuoteMeta`/`QuoteSet1`/`Issue4534`/`QuotePatternSynonym`
    // (`.Expression`), and `QuotePattern`/`QuotePatternAbsurd`/
    // `QuotePatternLiteral`/`QuotePatternWildcard` (`.Pattern`).
    "CannotQuote.Nothing",
    "CannotQuote.Hidden",
    "CannotQuote.Ambiguous",
    "CannotQuote.Expression",
    "CannotQuote.Pattern",
    "ShouldBePi",
    "ShouldBeASort",
    "ShouldBeRecordType",
    "UnequalTerms",
    // The `FailAsTypes` half of upstream's `ConversionError_`, split out in
    // `agda_tc::conversion::fail_conversion`.  `test/Fail` has 148 goldens
    // naming it against 162 naming `UnequalTerms`, and they were all one
    // constructor here, so half of every conversion failure was mislabelled.
    "UnequalTypes",
    // `UnequalSorts`, `UnequalLevel`, `UnequalRelevance`, `UnequalQuantity`,
    // `UnequalCohesion` and `UnequalHiding` **used to be listed here and are
    // not upstream names**; see the note at the end of this table.
    "NotAValidLetBinding",
    "NotInScope",
    "NoSuchModule",
    "AmbiguousName",
    // `VariableIsIrrelevant` and `VariableIsErased` were listed here *and*
    // again in the `rules/modality.rs` block below, where the raise sites are
    // documented.  `type_error_name` takes the first match, so the duplicates
    // were silent; `tests::the_vetted_tags_are_distinct` is what found them,
    // and the copies with the provenance are the ones kept.
    // The four hiding errors.  All four were listed here before `agda-tc` had
    // a constructor for any of them, so all four were inert; they now have
    // raise sites, each ported from a named upstream one:
    //
    // | name | upstream raise site | `test/Fail` goldens it unblocks |
    // |---|---|---|
    // | `WrongHidingInApplication` | `Rules/Application.hs:691` (`wrongPi`, no implicits inserted) | `WrongHidingInApplication` |
    // | `WrongNamedArgument`       | `Rules/Application.hs:693` (`wrongPi`, implicits inserted)    | `WrongNamedArgument` |
    // | `WrongHidingInLambda`      | `Rules/Term.hs:660`/`857`                                     | `WrongHidingInLambda` |
    // | `WrongHidingInLHS`         | `Rules/LHS.hs:244`, `ProblemRest.hs:126`, `Implicit.hs:102`   | `WrongHidingInLHS`, `Issue2075`, `Issue3074` |
    "WrongHidingInApplication",
    "WrongHidingInLambda",
    "WrongHidingInLHS",
    "WrongNamedArgument",
    "SortOfSplitVarError",
    // Dotted, like `CannotQuote.*`: `type_error_name` looks the joined name
    // up.  Raised from `rules::lhs::split_con` for a split on `I`
    // (`test/Fail/NoSplitInterval`) and on a type that is rigidly not a
    // data type (a function space, a sort, a postulate, a primitive).
    "SplitError.NotADatatype",
    // `agda_tc::monad::signature::apply_section_`, `applySection'`'s guard
    // (`Monad/Signature.hs:565`) -- `test/Fail/Issue2446`.
    "TriedToCopyConstrainedPrim",
    // `rules::application::check_cubical_primitive_args`, upstream's
    // `checkPrimComp` & co.'s `_ ->` arm.
    "CubicalPrimitiveNotFullyApplied",
    "MetaCannotDependOn",
    // `MetaOccursInItself` was here; upstream deleted the error in 2024 (see
    // the note at the end of this table).
    "MetaIrrelevantSolution",
    // `TypeChecking/InstanceArguments.hs`, ported in
    // `agda_tc::instance_arguments`.  Both are raised from exactly one site
    // each, at upstream's own: `InstanceNoCandidate` from `findInstance'`'s
    // `Just (errs, [])` arm (`:571`), `InstanceSearchDepthExhausted` from
    // `checkCandidates`' `checkDepth` (`:920`).  Verified against real `agda`
    // 2.9.0 on `scripts/instance-oracle.sh`'s `RejNoCand` and `RejDepth`,
    // which it tags `[InstanceNoCandidate]` and
    // `[InstanceSearchDepthExhausted]`.
    "InstanceNoCandidate",
    "InstanceSearchDepthExhausted",
    // `InstanceArguments.hs:80`/`:81` — `initialInstanceCandidates`'
    // `NoOutputTypeName` and `OutputTypeVisiblePi` arms, ported verbatim at
    // `agda_tc::instance_arguments::initial_instance_candidates`.  Named in
    // `Errors/Names.hs:239` (`InvalidInstanceHeadType {} ->
    // InvalidInstanceHeadType_`).
    //
    // Three `test/Fail` goldens carry `[InvalidInstanceHeadType]` as their
    // first `error: [...]`: `Issue1003`, `Issue1322` and
    // `UnknownImplicitInstance`.  A first-blocker census over both corpora
    // reaches the raise site in **two** of them (`Issue1003`,
    // `UnknownImplicitInstance`) and in **no `test/Succeed` case at all**, so
    // this entry moves two cases from exit 86 to exit 42 with the golden's own
    // tag and mis-names nothing.  It is the only one of the five constructors
    // in the "not a verdict this build will stand behind" census with a clean
    // record; the other four are documented where they are raised.
    //
    // The condition is syntactic — the goal's output type is a sort, or a
    // visible `Pi` is left — so unlike a conversion or a constraint verdict it
    // does not depend on how complete this port's solver is.
    "InvalidInstanceHeadType",
    "FunctionTypeInSizeUniv",
    "InvalidTypeSort",
    // Projection (copattern) patterns, all five raised by `agda_tc::rules::lhs`
    // and each corresponding to **exactly one** raise site in all of
    // `~/agda/src/full/Agda/`, so the constructor is not a judgement call:
    //
    //   IllformedProjectionPatternAbstract  Rules/LHS.hs:206  Names.hs:142
    //   CannotEliminateWithPattern          Rules/LHS.hs:1104 Names.hs:77
    //   ComatchingDisabledForRecord         Rules/LHS.hs:1113 Names.hs:89
    //   WrongHidingInProjection             Rules/LHS.hs:1866 Names.hs:262
    //   CannotEliminateWithProjection       Rules/LHS.hs:1816 Names.hs:78
    //
    // Each was already a rejection with upstream's own message text going out
    // as `GenericError`, hence exit 86; only the name was missing.  Goldens in
    // `test/Fail` carrying the tag as their first `error: [...]`: 10, 3, 2 and
    // 8 `.err` files respectively, plus `Issue3491` for the first.
    //
    // `CannotEliminateWithPattern` was already in this table with **no
    // `TypeError` variant spelled that way**, so it vetted a name nothing
    // could raise; `agda_tc::monad::base::TypeError::CannotEliminateWithPattern`
    // is the missing half.  The spelling was checked and is upstream's.
    //
    // `AmbiguousProjection` (`Names.hs:63`, 2 goldens) is **not** here.  Its
    // only upstream raise site is `disambiguateProjection`'s *second* pass,
    // which this port does not run; the port's own "more than one candidate"
    // arm is a place upstream's first pass **succeeds** (its guard
    // `constraintsOk <= null disambs` is vacuous when `constraintsOk` is
    // `False`).  Naming it would be a confident tag on a rejection Agda does
    // not make, so that arm stays `NotImplemented` and exit 86.
    //
    // # What each one actually moves, measured
    //
    // A census over `test/Fail` on this tip, cross-referenced against the
    // goldens, prints exactly ten `error: [...]` lines from these five, and
    // every one matches its golden:
    //
    //   CannotEliminateWithProjection  5  CopatternsSplitErrorWithUnboundDBIndex,
    //                                     Issue2332, Issue2928, Issue950, Issue950a
    //   CannotEliminateWithPattern     4  Issue3130ParenthesizedProjectionPattern,
    //                                     Issue7722, RepeatedVariableInPattern,
    //                                     TooManyArgumentsInLHS
    //   WrongHidingInProjection        1  Issue1413WrongHiding
    //   ComatchingDisabledForRecord    0
    //   IllformedProjectionPatternAbstract 0
    //
    // The last two are vetted but **unreached**: their four goldens are all
    // blocked earlier (`--sized-types` for `Issue1015a` and
    // `Issue1015OnlyRecord`, record patterns for
    // `Issue4560NoCopatternMatchingWithoutEta` and `Issue3491`).  They are
    // kept because each is tied to both halves of the bar — a golden that
    // names it and an `Errors/Names.hs` entry — and their raise sites are
    // upstream's own; but nothing in either corpus exercises them, so treat
    // them as unverified end to end.
    "IllformedProjectionPatternAbstract",
    "CannotEliminateWithPattern",
    "CannotEliminateWithProjection",
    "ComatchingDisabledForRecord",
    "WrongHidingInProjection",
    "ShouldBeEmpty",
    "AbstractConstructorNotInScope",
    "NotAnExpression",
    // `DoesNotConstructAnElementOf`, `NotAProperTerm` and
    // `SetOmegaNotValidType` were here; they are pre-2.9.0 names (see the note
    // at the end of this table).
    // `Irrelevance.hs`'s `usableMod`.  A real `TypeError` upstream, and the tag
    // `Fail/Issue5920a`/`b` and the rest of the modality goldens carry.
    "UnusableAtModality",
    // `mutualChecks`.  Both are `errorWarnings` members upstream, so `agda`
    // exits 42 on them and the goldens carry these exact tags.
    "NotStrictlyPositive",
    "RecursiveRecordNeedsInductivity",
    "UnguardedEtaRecord",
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
    // `Rules/Decl.hs`'s `checkModuleArity`, reached from
    // `checkSectionApplication`.  Three `test/Fail` goldens name it:
    // `ModuleArityMismatch`, `ModuleArityMismatchEmptyTel` and
    // `InstanceArgumentsModNotParameterised`.
    "ModuleArityMismatch",
    // `Rules/Def.hs`'s `checkClause` and `checkRHS`.  Both were
    // `GenericError`s, so both exited 86 while rejecting for the golden's own
    // reason; `rules/def.rs`'s module documentation asked for exactly this.
    "AbsentRHSRequiresAbsurdPattern",
    "UnexpectedWithPatterns",
    // `TypeChecking/With.hs`'s `stripWithClausePatterns` and
    // `Rules/Term.hs`'s `inferExprForWith`.  `test/Fail` goldens: five name
    // `WithClausePatternMismatch`, three `TooFewPatternsInWithClause`, one
    // `TooManyPatternsInWithClause` and five `WithOnFreeVariable`.
    "WithClausePatternMismatch",
    "TooFewPatternsInWithClause",
    "TooManyPatternsInWithClause",
    "WithOnFreeVariable",
    // `Rules/Def.hs`'s `rewriteEqnRHS`.  Two `test/Fail` goldens name it.
    "CannotRewriteByNonEquation",
    // `Rules/LHS.hs`'s `recheckStrippedWithPattern`, via
    // `agda_tc::check_internal`.  Two `test/Fail` goldens name it:
    // `Issue2892` and `Issue2998-illtyped`.  It is raised only for a genuine
    // type error from the re-check; a port gap comes back as
    // `NotImplemented` and still exits 86, because relabelling a gap as a
    // statement about the user's program is exactly what this table exists to
    // prevent.
    "IllTypedPatternAfterWithAbstraction",
    // `mutualChecks`'s `checkTermination_`, via
    // `agda_tc::termination::term_check`.  Also an `errorWarnings` member, and
    // the first tag of 104 of the 1850 `test/Fail` goldens.
    "TerminationIssue",
    // `Rules/LHS.hs`'s `updateProblemEqs` (`checkArgs`, `Rules/LHS.hs:245`)
    // and `disambiguateConstructor`'s `wrongDatatype` (`Rules/LHS.hs:1968`).
    // Both were `GenericError`s spelling out upstream's wording by hand.
    // `test/Fail` goldens: three name `WrongNumberOfConstructorArguments`
    // (`WrongNumberOfConstructorArguments`, `Issue1202`, `Issue2935`) and one
    // names `ConstructorPatternInWrongDatatype` (`ShouldBeApplicationOf`).
    //
    // `ConstructorPatternInWrongDatatype` is only raised when *every*
    // alternative was found in the signature and rejected for upstream's own
    // reason; see the raise site, which keeps the `GenericError` when a
    // candidate was discarded because this port had no definition for it.
    "WrongNumberOfConstructorArguments",
    "ConstructorPatternInWrongDatatype",
    // `Rules/LHS.hs:1310`/`:1363`, `splitLit` and `splitCon`'s
    // `unless (usableRelevance info)`.  Ten `test/Fail` goldens name it; nine
    // are behind the `--experimental-irrelevance` option gate, so
    // `IrrelevantRecordMatching` is the one this unblocks today.
    "SplitOnIrrelevant",
    // The cubical `Partial` left-hand side (`rules/lhs/partial.rs` and
    // `rules/def/system.rs`).  One `test/Fail` golden names each, and the
    // first three are **measured** to reach exit 42 with the golden's tag:
    // `Issue4768` (SplitOnPartial), `FaceConstraintUnsatisfiable` and
    // `FaceConstraintDisjunction`, all three of which were exit 86
    // `GenericError` before the constructors existed.
    //
    // `ExpectedIntervalLiteral` and `PatternInSystem` are vetted alongside
    // them and are **not** reachable today: their goldens stop earlier, on a
    // path-typed target and on `NotInScope` for a higher-inductive
    // constructor respectively.  They are here because their raise sites are
    // upstream's own, so the tag they would print is upstream's own too.
    "SplitOnPartial",
    "FaceConstraintUnsatisfiable",
    "FaceConstraintDisjunction",
    "ExpectedIntervalLiteral",
    "PatternInSystem",
    // `Irrelevance.hs:95`'s `checkIrrelevanceAllowed`, ported in
    // `rules/modality.rs` and called at five of upstream's six sites (the
    // sixth is the `LetPatBind` arm, which is `NotImplemented` here).  Ten
    // `test/Fail` goldens name it, `NoIrrelevance1` .. `NoIrrelevance10`, and
    // they are the *whole* corpus for `--no-irrelevance`: no `Succeed` case
    // passes the flag, so the raise site can only reject.
    "NeedOptionIrrelevance",
    // `Rules/Term.hs:161` and `Rules/Application.hs:1637`, the two
    // `unlessM hasUniversePolymorphism` guards, ported in
    // `agda_tc::rules::term::is_type` and
    // `agda_tc::rules::application::univ_sort`.  Exactly one `test/Fail`
    // golden names it, `NeedOptionUniversePolymorphism.err`, and it is the
    // *whole* corpus for the raise site: the only other `test/Fail` case
    // carrying `--no-universe-polymorphism` is `Issue202`, whose golden is
    // `[CoInfectiveImport]` and which never reaches the type checker.  No
    // `test/Succeed` case can reach it either -- with the flag the guard
    // always fires, and `agda` accepts those files, so a `Succeed` case
    // reaching this raise site would be `agda` disagreeing with itself.
    "NeedOptionUniversePolymorphism",
    // `Rules/Application.hs:1616`'s `univChecks`, called at all three of
    // upstream's sites and ported in `agda_tc::rules::term::univ_checks`.
    // Exactly one `test/Fail` golden names each -- `NeedOptionProp.err` and
    // `NeedOptionTwoLevel.err` -- and those two files are the whole corpus for
    // the raise site, because the only way to name `Prop` or `SSet` without
    // the option that enables it is to write `open import Agda.Primitive`
    // yourself; `importPrimitives` leaves both out of the implicit using-list
    // otherwise, so every other spelling stops at `NotInScope`.  No
    // `test/Succeed` case can reach either: with the option off the guard
    // always fires, so a `Succeed` file reaching it would be `agda`
    // disagreeing with itself.
    "NeedOptionProp",
    "NeedOptionTwoLevel",
    // `Rules/Term.hs:1596`, `checkExpr'`'s `A.Dot{}` arm.  The scope checker's
    // two `InvalidDottedExpression` sites already reach the tag through
    // `ScopeError`; this is the type checker's, and `Issue8119` is its golden.
    "InvalidDottedExpression",
    // `Rules/Record.hs:203`: an `ETA_EQUALITY` pragma on a record that also
    // says `no-eta-equality`.  Golden: `EtaPragmaVsNoEtaEquality`.
    "EtaPragmaVsNoEtaEquality",
    // `Rules/Application.hs:678`/`681`, `checkArgumentsE`'s `shouldBePi`.
    // Seven `test/Fail` goldens name it; `Issue799` is the one that reaches
    // the raise site.  Before this the site raised `ShouldBePi` — a vetted
    // name, printed confidently, and wrong for all four cases that reached it.
    "CannotApply",
    // ---------------------------------------------------------------------
    // Ten names removed: they are not names Agda 2.9.0 can print
    // ---------------------------------------------------------------------
    //
    // This table was checked, entry by entry, against upstream's two name
    // enumerations — `Interaction/Options/Errors.hs`'s `ErrorName` (299
    // constructors) and `Interaction/Options/Warnings.hs`'s `WarningName` —
    // and against every `error: [...]` and `warning: -W[no]...` in all 1850
    // `test/Fail` goldens.  Ten entries matched **none** of the three:
    //
    // | removed | what 2.9.0 prints instead | evidence |
    // |---|---|---|
    // | `UnequalSorts` | `[UnequalTypes]` | `Fail/UnequalSorts.err` line 1 |
    // | `UnequalHiding` | `[UnequalTypes]` | `Fail/UnequalHiding.err` line 1.  The constructor still exists, but as a `ConversionErrorHint` (`Conversion/Errors.hs:115`), and `Errors/Names.hs:39` maps the whole `ConversionError_` wrapper to `UnequalTypes_`/`UnequalTerms_` |
    // | `UnequalRelevance` | `[UnequalTypes]` | `Fail/UnequalRelevance.err` line 1 |
    // | `UnequalLevel`, `UnequalQuantity`, `UnequalCohesion` | — | the spelling occurs nowhere in `src/full/Agda` and in no golden |
    // | `MetaOccursInItself` | `[UnsolvedMetaVariables]` | `Fail/MetaOccursInItself.err:5`.  `MetaVars/Occurs.hs:243-244` is the deletion: "Andreas, 2024-09-28: removed error MetaOccursInItself from code base" |
    // | `SetOmegaNotValidType`, `NotAProperTerm`, `DoesNotConstructAnElementOf` | — | pre-2.9.0 names, absent from `src/full/Agda` and from every golden.  The nearest live names are `InvalidTypeSort`/`SortDoesNotAdmitDataDefinitions` and `ConstructorDoesNotTargetGivenType`, which are *different* errors and not aliases to substitute |
    //
    // Printing any of the ten was a guaranteed mismatch — the same mistake
    // `GenericError` is excluded for, one step earlier: a name no golden
    // contains cannot be the golden's tag.  Nine were inert, in that `agda-tc`
    // has no `TypeError` constructor of that name, so the entry could never be
    // selected.  `UnequalSorts` is the exception: `TypeError::UnequalSorts`
    // exists, but grep finds **no raise site for it anywhere in the crate**,
    // so it could not fire either.
    //
    // Measured delta, over `~/agda/test/Fail` (1849) and `~/agda/test/Succeed`
    // (1994) with `scripts/census.sh`: **zero**.  None of the ten was printed
    // for any case in either corpus before the removal, which is what "could
    // never be selected" predicts.  So this is not a score change; it closes a
    // latent wrong-name.  It is written down rather than done silently because
    // the four hiding errors above show that an entry ahead of its raise site
    // is sometimes deliberate.  These ten are not that: no raise site is
    // coming, because there is no upstream error of that name to port.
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
    use agda_tc::monad::state::{DefId, Definition, Defn, TCState};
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
    pub fn audit(st: &mut TCState, opts: super::PragmaOptions) -> Ledger {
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

        Ledger {
            solved_metas: solved_metas(st, opts),
            positivity: positivity(st),
            data_universe: data_universe(st),
            coverage: coverage(st),
            confluence: confluence(st),
            termination: termination(st),
        }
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
        live_from(st, 0)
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

    fn solved_metas(st: &TCState, opts: super::PragmaOptions) -> Result<Discharge, String> {
        let mut open = 0usize;
        for i in 0..st.meta_count() {
            let m = agda_syntax::common::MetaId::new(
                i as u64,
                agda_syntax::top_level_module_name::ModuleNameHash::NONE,
            );
            match &st.meta(m).instantiation {
                MetaInstantiation::InstV(_) => {}
                MetaInstantiation::OpenMeta(_)
                | MetaInstantiation::BlockedConst(_)
                | MetaInstantiation::PostponedTypeCheckingProblem(_) => {
                    open += 1;
                    if agda_tc::monad::base::debug_constraints_enabled() {
                        eprintln!("[unsolved] {m:?} {:?}", st.meta(m).judgement);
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
        for d in live(st) {
            let Defn::Constructor(c) = concrete(&d.the_def) else {
                continue;
            };
            seen += 1;
            let parent = st
                .def_id(c.data_name)
                .and_then(|i| st.definition(i))
                .map(|p| concrete(&p.the_def));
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
    fn confluence(st: &TCState) -> Result<Discharge, String> {
        for d in live(st) {
            if !st.rewrite_rules(d.name).is_empty() {
                return Err(format!(
                    "{} has rewrite rules, and Rewriting/Confluence.hs is not \
                     ported",
                    st.terms.qname(d.name)
                ));
            }
            if !d.matchable.is_empty() {
                return Err(format!(
                    "{} is matched on by a rewrite rule, and \
                     Rewriting/Confluence.hs is not ported",
                    st.terms.qname(d.name)
                ));
            }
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
    fn coverage(st: &TCState) -> Result<Discharge, String> {
        let mut covered = 0usize;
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
                    // propagates every answer but `Coverage::Covered`.  So
                    // `funCompiled = Some(_)` on a function with clauses says
                    // the coverage checker ran on those clauses and answered
                    // `Covered`.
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
                Defn::DataOrRecSig { .. } => {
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
        Ok(if covered == 0 {
            Discharge::Vacuous("the module defines no function clause")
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
    fn termination(st: &mut TCState) -> Result<Discharge, String> {
        // Before either route, and on **both** of them: see
        // [`domain_attributes`].
        domain_attributes(st)?;
        if let Some(d) = termination_ran(st) {
            return Ok(d);
        }
        acyclic(st)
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
            match tc.st.terms.term(u) {
                Term::Pi(d, cod) => {
                    let dom = *tc.st.terms.dom(d);
                    let info = tc.st.terms.arg_info(dom.info);
                    if info.annotation != agda_syntax::common::default_annotation() {
                        return Err(
                            "a @lock or @tick annotation appears on a function domain, \
                             and ConcreteToAbstract does not report \
                             [AttributeKindNotEnabled] for it"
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
        for d in live(st) {
            match concrete(&d.the_def) {
                Defn::Function(f) if !f.clauses.is_empty() => {
                    relevant += 1;
                    // A recorded failure: the pass ran and said no.  It should
                    // have been an error before it got here, so treat it as
                    // "not discharged" and let `acyclic` have its say.
                    if f.terminates == Some(false) {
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
        (relevant > 0).then_some(Discharge::Ran(
            "every clause has a ClauseRecursive verdict, every record has \
             recTerminates, and every reclassified primitive carries the one \
             its clauses were given",
        ))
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
    fn acyclic(st: &mut TCState) -> Result<Discharge, String> {
        let roots = call_graph_roots(st);
        if roots.is_empty() {
            return Ok(Discharge::Vacuous("the signature is empty"));
        }

        let mut edges: HashMap<QNameId, Vec<QNameId>> = HashMap::new();
        {
            let mut tc = Tc::new(st);
            for (q, items) in roots {
                let out = mentions(&mut tc, items)?;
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
    fn mentions(tc: &mut Tc<'_>, roots: Vec<Item>) -> Result<Vec<QNameId>, String> {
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
                    match tc.st.terms.term(u) {
                        Term::Def(q, _) => {
                            names.insert(q);
                        }
                        Term::Con(ch, _, _) => {
                            names.insert(tc.st.terms.con_head(ch).name);
                        }
                        Term::MetaV(..) => {
                            return Err(
                                "a term still contains an unsolved metavariable, which could \
                                 hide a recursive call"
                                    .to_owned(),
                            );
                        }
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
                        Sort::MetaS(..) => {
                            return Err("a sort still contains an unsolved metavariable, which \
                                        could hide a recursive call"
                                .to_owned());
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
        for n in super::NAMES {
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
        for n in super::NAMES {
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
        assert!(parsed(&["--cubical-compatible"]).cubical_compatible && !d.cubical_compatible);
        assert!(parsed(&["--guarded"]).guarded && !d.guarded);
        assert!(parsed(&["--lossy-unification"]).first_order && !d.first_order);
        assert!(parsed(&["--double-check"]).double_check && !d.double_check);
        assert!(parsed(&["--rewriting"]).rewriting && !d.rewriting);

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
                    generalizable: false,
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

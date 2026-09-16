//! Mirrors `Agda.Termination.TermCheck`: the pass that turns a mutual block's
//! clauses into the call graph that the rest of this subtree already knows how
//! to analyse.
//!
//! Everything else under [`super`] is a pure data structure over hand-built
//! call graphs.  This is the module that *produces* one, and it is therefore
//! the module where the type checker and the size-change machinery meet.
//!
//! # The pipeline
//!
//! ```text
//!   term_mutual                    one mutual block
//!     └ rec_check::recursive       which members are actually recursive
//!        └ for each cyclic SCC:
//!            build_node_map        (name, [projection]) -> Node   (issue #8596)
//!            term_def              one definition ->
//!              term_clause           one clause ->
//!                extract               one body -> calls
//!                  function              one `Def g es` -> a call matrix
//!                    compare_args          es x patterns -> [[Order]]
//!            termination::terminates_within
//! ```
//!
//! # Soundness: three rules, and which code obeys which
//!
//! ## 1. `Order::Unknown` is the bottom of the comparison, and it always exists
//!
//! Every function that produces an [`Order`] — [`compare_elim`],
//! [`compare_term`], [`sub_term`], [`compare_var`] — has a total, sound answer
//! available for input it does not understand: `Unknown`, the zero of the
//! semiring.  An `Unknown` on the diagonal is not `is_decr`, so it is *not*
//! evidence of termination, so a matrix full of them can only make the block
//! be rejected.  These functions therefore never need to fail: they degrade.
//!
//! That is why the depth budget in [`compare_term`] returns `Unknown` rather
//! than recording an incompleteness.  Running out of budget is not "we did not
//! check"; it is "we checked and found no evidence", which is a real and sound
//! verdict.
//!
//! ## 2. A *missing call* is the unsound direction, and it does record
//!
//! The opposite is true of call extraction.  A call that never reaches the
//! graph is a call the analysis will never see decrease, and a graph missing
//! its only problematic edge reports `Terminates`.  So every place
//! [`extract`] cannot see a body — a `Defn` variant whose clauses this port
//! cannot enumerate, a projection in a spine it cannot attribute — calls
//! [`TerM::give_up`], and [`term_mutual`] turns a non-empty incompleteness
//! list into [`TerminationResult::CannotDecide`] *before* it looks at the
//! graph's verdict at all.  This mirrors `positivity::decide_positivity`,
//! which checks `OccGraph::is_complete` before it looks at the closure.
//!
//! ### The exception, which is about what "cannot see a body" means
//!
//! An **uninstantiated meta in term position** used to be on that list and no
//! longer is: `ExtractCalls Term`'s `MetaV` arm returns `empty`, as upstream.
//! The rule above is about a body this port cannot *read*; an unsolved meta is
//! a body that does not *exist*.  `extract_one_term` opens with
//! `crate::reduce::instantiate`, so a `MetaV` that reaches the arm has no
//! solution; `rules::decl::check_mutual_block` freezes the block's metas
//! before `mutual_checks` runs the checker, so it will never acquire one; and
//! `agda-cli`'s `typecheck.rs` `solved_metas` refuses to certify a module that
//! still has one.  The full argument is at the arm, the must-fail is
//! `scripts/term-hole-oracle.sh`, and the *sort* case is still a give-up for a
//! different reason — see [`super::monad::TerM`]'s `follow_solved_sorts`,
//! which is about **solved** links.
//!
//! The meta arm of [`compare_term`] is **not** covered by this exception and
//! still records: there, upstream manufactures evidence of descent out of a
//! meta (`Order.decr True`, issue #1281), and inventing evidence is the
//! unsound direction where declining to invent a call is not.
//!
//! Both halves are belt and braces, exactly as positivity does it: a give-up
//! site that also has an `Order` to return returns `Unknown`, so a caller that
//! ignored the verdict entirely would still be told "no evidence" rather than
//! "fine".
//!
//! ## 3. Options whose machinery is missing make the answer `CannotDecide`,
//!    not a guess
//!
//! `TCState` now carries
//! [`PragmaOptions`](crate::monad::options::PragmaOptions), so `--without-K`,
//! `--sized-types`, `--guardedness` and `--termination-depth` are all
//! *readable* here, and [`TerminationPolicy::from_options`] reads them.  Three
//! of the four would change the verdict in the *accepting* direction if the
//! analysis simply ran:
//!
//! * `--without-K` disregards arguments and results that are not of data or
//!   record type (issue #1023), so ignoring it finds structural descent that
//!   Agda does not, i.e. accepts programs Agda rejects.  **This one is now
//!   obeyed rather than refused**: see [`masks`], which ports `setResultMask`
//!   and `argumentMasksForPath`, and whose header carries the argument for
//!   why every gap in it masks (rejects) rather than guesses.  That matters
//!   beyond `--without-K` itself, because `--cubical` implies it and so *no*
//!   cubical file containing a definition could be accepted while this row
//!   was a refusal.
//! * `--sized-types` supplies the `SIZELT` bounds that `compareVarVar` uses;
//!   ignoring those only *rejects* more, but it produces a
//!   `[TerminationIssue]` on a program that is fine, which is a different lie.
//! * `--guardedness` lets the guardedness column alone prove termination.
//!   **This one is now obeyed too**: [`term_function`] ports `terSetTarget`
//!   and `termMutual`'s dispatch (`TermCheck.hs:233, 391-400`), which is the
//!   whole of what the three target-reading sites needed.  Its header states
//!   the direction of every remaining gap, and they all reject rather than
//!   accept — which is the *opposite* discipline from [`masks`], because
//!   guardedness is an input that licenses acceptance: where the masks mask
//!   when unsure, guardedness withholds when unsure.
//!
//! So all three are fields of [`TerminationPolicy`], all three default to
//! "off", and turning the one that is still unported (`--sized-types`)
//! **on** makes [`term_mutual`] answer `CannotDecide`
//! immediately rather than run an analysis it knows is wrong.
//! Reading the option is what makes that answer *accurate*: the
//! `unimplemented` line names the upstream function that is missing
//! (`Monad/SizedTypes.hs`) instead of saying
//! the option could not be seen.  The fourth, `--termination-depth`, is
//! obeyed: a cut-off only ever collapses more orders to `Unknown`, so getting
//! it wrong rejects rather than accepts.  See [`TerminationPolicy`].

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use agda_syntax::common::{DataOrRecord, Induction};

use crate::dialect::DialectPolicy;
use crate::monad::base::{RangeId, Tc};
use crate::monad::options::PragmaOptions;
use crate::monad::state::{
    ConstructorData, Defn, DefnPatch, EtaEquality, IsForced, MutualId, Projection,
    RecordData,
};
use crate::syntax_internal::{
    Clause, ConHeadId, DBPatVar, DeBruijnPattern, Dom, Elim, Elims, LevelId, Pattern, QNameId,
    Sort, SortId, Telescope, Term, TermId, Tier, Type,
};

mod masks;

use super::call_graph::{CallGraph, Node};
use super::call_matrix::CallMatrix;
use super::cut_off::{CutOff, DEFAULT_CUT_OFF};
use super::monad::{MaskArgs, Masked, MaskedDeBruijnPatterns, Target, TerEnv, TerM};
use super::order::{self, Order};
use super::rec_check::{self, MutualNames};
use super::sparse_matrix::{self, Matrix};
use super::termination::{
    GuardednessHelps, Terminates, TerminationResult, Undecided, terminates_filter,
};

/* -------------------------------------------------------------------------- */
/* Call info                                                                  */
/* -------------------------------------------------------------------------- */

/// `Agda.Termination.CallGraph.CallInfo`, minus the pretty-printed closure.
///
/// Upstream's `callInfoCall` is a `Closure Term` built so that the offending
/// call can be *printed* in the error.  This port has no term printer wired to
/// errors (see `agda-cli`'s `type_error_message`, which is deliberately
/// empty), so carrying the closure would retain a term and a whole environment
/// per call — §1.8's retention list item 5 — to print nothing.  The range is
/// kept, because that is what a golden's error position needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallInfoData {
    /// `callInfoTarget`.
    pub target: QNameId,
    /// The range of the call.
    pub range: RangeId,
}

/// `Agda.Termination.CallGraph.CallPath`'s `callPathSteps`.
///
/// A `Vec`, which already has the `CallInfo` (i.e. `Monoid`) instance the call
/// graph needs.  `callPathStart` is not carried: the source function is
/// recoverable from the call-graph node, and duplicating it in every composed
/// path costs 4 bytes per step for information the node already has.
pub type CallPath = Vec<CallInfoData>;

/// `type Calls = CallGraph CallPath`.
pub type Calls = CallGraph<CallPath>;

/* -------------------------------------------------------------------------- */
/* Incompleteness                                                             */
/* -------------------------------------------------------------------------- */

/// Why the extraction could not see the whole program.
///
/// Every variant means the call graph is **missing calls**, which is the one
/// direction that can turn a non-terminating program into a `Terminates`.
/// [`term_mutual`] therefore refuses to report a verdict at all when this list
/// is non-empty.  Compare `positivity::graph::Incompleteness`, which plays the
/// same role for the occurrence graph.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Incompleteness {
    /// A construct this port does not analyse.
    Unported(&'static str),
    /// A definition in the mutual block is not in the signature, so its
    /// clauses — and therefore its calls — cannot be enumerated.
    NoSuchDefinition(QNameId),
    /// A `Defn` variant that may hold clauses this port cannot reach.
    OpaqueDefn(QNameId),
    /// A meta that is still uninstantiated when call extraction runs.  Its
    /// solution could contain a recursive call.
    ///
    /// The `&'static str` names the *site*, not the meta.  It was added
    /// because this is, measurably, the only variant that ever fires: over
    /// `~/agda/test/Succeed`, every one of the 40540 incompleteness records
    /// this module produced was an `UnsolvedMeta`, so the variant on its own
    /// carries no information and "which give-up site" cost a rebuild to
    /// answer.  Reader: [`term_mutual`]'s `RAGDA_TERM_DEBUG` line.
    UnsolvedMeta(&'static str),
    /// An option that changes the verdict is on and does not reach this crate.
    /// See the module header, rule 3.
    UnreadableOption(&'static str),
}

/* -------------------------------------------------------------------------- */
/* Policy                                                                     */
/* -------------------------------------------------------------------------- */

/// The knobs the termination checker reads.
///
/// Modelled on `positivity::PositivityPolicy`, and a separate struct for the
/// same reason: `dialect.rs` is not this module's file, and most of these are
/// *option* state rather than dialect state.
///
/// # The two that are closed rather than wired
///
/// [`Self::without_k`] and [`Self::sized_types`] both default to `false` and
/// both make [`term_mutual`] answer [`TerminationResult::CannotDecide`] when
/// set, because this crate cannot read `PragmaOptions` and must not guess.
/// See the module header, rule 3.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TerminationPolicy {
    /// Is the check run at all?  `--termination-check`, `NO_TERMINATION_CHECK`
    /// and `TERMINATING` all switch it off — but switching it off yields
    /// [`BlockVerdict::NotChecked`], never `Terminates`.
    pub enabled: bool,
    /// `guardednessOption`, i.e. `--guardedness`.
    ///
    /// Off by default in Agda 2.9.0 (`PragmaOptions.guardedness` is
    /// `WithDefault<bool, false>`).  With it *off* the checker demands
    /// structural descent and refuses to accept a block on guardedness alone —
    /// the conservative direction.
    ///
    /// # What it grants, and what is still refused
    ///
    /// Guardedness is the one input to the criterion that makes it **accept**
    /// more: with it on, a decrease in the (0,0) corner alone is evidence of
    /// termination, where otherwise the corner is skipped
    /// (`terminationCounterexample` splits it off the diagonal).  So getting
    /// the corner wrong in the lenient direction accepts a non-productive
    /// corecursive definition, which is a proof of `⊥`.  Everything below is
    /// about which way each gap goes.
    ///
    /// The *flag read* reaches exactly one place upstream (`TermCheck.hs:255`,
    /// feeding `terminatesFilter`) and exactly one here
    /// ([`super::termination::terminates_filter`]).  What used to be missing
    /// was `terSetTarget`; [`term_function`] ports it, together with
    /// `termMutual`'s dispatch, so all three target-reading sites now agree
    /// with upstream:
    ///
    /// * `TermCheck.hs:956` ([`function`]) — a call to a record type is
    ///   guarding unless we are checking a record.  **Was accepting-wrong**
    ///   (`TargetOther` always took the guarding branch); now correct.
    /// * `TermCheck.hs:1181` ([`constructor`]) — a coinductive constructor is
    ///   guarding when `targetElem` says its record is mutual with the target.
    ///   **Was rejecting-wrong** (never granted); now granted exactly when
    ///   `recMutual` says so.
    /// * `TermCheck.hs:491-494` ([`term_def`]) — a record contributes no calls
    ///   unless the target is a record.  **Was accepting-wrong** (a missing
    ///   call); now [`term_rec_tel`] runs under `TargetRecord`.
    ///
    /// ## Still not granted, all in the rejecting direction
    ///
    /// * **`terGetSharp` is always `None`.**  `♯` (musical coinduction) is
    ///   guarding upstream.  Binding it goes through
    ///   `Rules/Builtin/Coinduction.hs`, which is **absent from Mikan** and
    ///   refused outright by [`crate::rules::builtin::bind_builtin`], so no
    ///   file that uses `♯` reaches this pass at all.  Nothing is granted
    ///   where upstream would grant; the file is rejected earlier.
    /// * **`etaExpandClause` is not ported** ([`term_clause`]), so a clause
    ///   has *fewer* copattern projections than upstream, hence a smaller
    ///   `projsCaller` in [`compare_args`], hence less guardedness.
    /// * **`recMutual` is `None`** until `positivity`'s `set_mutual` has run;
    ///   [`constructor`] reads `None` as the empty list, which makes
    ///   `targetElem` `false`, i.e. *not* guarding.
    /// * **`type_ends_in_def` answers `None`** on every shape it cannot
    ///   reduce, giving [`Target::TargetOther`], under which `targetElem` can
    ///   never fire.
    pub use_guardedness: bool,
    /// `--without-K` (and, through `impliedPragmaOptions`, `--cubical` and
    /// `--cubical-compatible`).
    ///
    /// With it on, arguments and results that are not of data or record type
    /// are disregarded for structural descent (issue #1023).  This is
    /// *obeyed*, not refused: [`masks::argument_masks_for_path`] and
    /// [`masks::set_result_mask`] compute the masks, and everything they
    /// cannot work out is masked, which is the rejecting direction.  Read by
    /// [`build_node_map`] (which precomputes the per-clause masks) and by
    /// [`term_def`] (the result mask).
    pub without_k: bool,
    /// `--sized-types`.  See the type-level note.
    pub sized_types: bool,
    /// `optTerminationDepth`, i.e. `--termination-depth=N`, which is
    /// `CutOff (N - 1)`.
    ///
    /// Unlike the three above, a stale value here is *not* a soundness
    /// problem — a smaller cut-off collapses more orders to `Unknown`, i.e.
    /// rejects more — so it is merely incomplete.  [`DEFAULT_CUT_OFF`] is
    /// upstream's own default (`CutOff 2`).
    pub cut_off: CutOff,
}

impl TerminationPolicy {
    /// Resolve the dialect-dependent knobs; the option-dependent ones take
    /// their Agda 2.9.0 defaults.
    ///
    /// Prefer [`TerminationPolicy::from_options`], which reads the options the
    /// run was actually given.  This is kept for callers that have a dialect
    /// and no state (the tests, and `positivity`'s sibling constructor).
    pub fn from_dialect(d: DialectPolicy) -> TerminationPolicy {
        TerminationPolicy::from_options(d, PragmaOptions::default())
    }

    /// The policy for a dialect *and* the run's pragma options.
    ///
    /// Every field is a named option read, and the three that can change the
    /// answer in the accepting direction go through
    /// [`TerminationPolicy::unreadable`] rather than being obeyed; see the
    /// field docs for which and why.
    pub fn from_options(d: DialectPolicy, o: PragmaOptions) -> TerminationPolicy {
        TerminationPolicy {
            // `--termination-check` is `WithDefault 'True`; `NO_TERMINATION_CHECK`
            // and `TERMINATING` narrow it per block through `with_check`.
            enabled: o.termination_check,
            // `DialectPolicy::guardedness` is "is guardedness / musical
            // coinduction checked at all", which Mikan switches off wholesale;
            // a flag cannot re-enable what the dialect deleted, so the two
            // conjoin.
            use_guardedness: o.guardedness_option() && d.guardedness,
            // `--cubical` and `--cubical-compatible` both imply `--without-K`
            // upstream (`impliedPragmaOptions`), and `LHS.hs:1601` reads the
            // disjunction, so the disjunction is what is asked here.
            without_k: o.without_k_option() || o.cubical_compatible_option(),
            sized_types: o.sized_types_option() && d.sized_types,
            cut_off: o.termination_depth,
        }
    }

    /// `NO_TERMINATION_CHECK` / `--no-termination-check`.
    #[must_use]
    pub fn with_check(mut self, on: bool) -> TerminationPolicy {
        self.enabled = on;
        self
    }

    /// The options that are on, whose machinery is not ported, and which would
    /// change the answer in the accepting direction.  Empty in the default
    /// configuration.
    ///
    /// These are read now (they were not, before `TCState` carried
    /// `PragmaOptions`), which is what lets this list be *accurate*: the
    /// message names the upstream function that is missing rather than saying
    /// the option could not be seen.
    fn unreadable(self) -> Vec<Incompleteness> {
        let mut v = Vec::new();
        // `--without-K` is **not** here any more: `setResultMask` and
        // `argumentMasksForPath` are ported in [`masks`], and every shape that
        // module cannot work out masks rather than guesses.  See its header
        // for the direction argument, and [`TerminationPolicy::without_k`].
        if self.sized_types {
            v.push(Incompleteness::UnreadableOption(
                "--sized-types supplies the SIZELT bounds compareVarVar reads; \
                 TypeChecking/Monad/SizedTypes.hs is not ported",
            ));
        }
        // `--guardedness` is **not** here any more: [`term_function`] ports
        // `terSetTarget` and `termMutual`'s dispatch, so the guardedness column
        // is computed under the definition's own [`Target`] rather than under
        // `TargetOther`.  See that function's header for the three sites and
        // the direction of each, and [`TerminationPolicy::use_guardedness`]
        // for what is still not granted.
        v
    }
}

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// `Info.mutualTerminationCheck`, as the three behaviours `termMutual`
/// distinguishes.
///
/// Upstream's `TerminationCheck M` has five constructors and `termMutual`
/// groups them into exactly these three:
///
/// ```haskell
/// if (Info.mutualTerminationCheck i `elem` [ NoTerminationCheck, Terminating ]) then …
/// else if (Info.mutualTerminationCheck i == NonTerminating) then …
/// else …
/// ```
///
/// `TerminationMeasure` falls through to the third arm upstream — the measure
/// is not otherwise consulted by `TermCheck` — so it maps to [`Self::Check`]
/// here.
///
/// This is a local enum rather than `agda_syntax::common::TerminationCheck`
/// because that type is parameterised by the *abstract* `Name` of a
/// termination measure, and `crate::termination` should not depend on the
/// abstract syntax to learn a three-way flag.  `rules::decl` maps it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum TerminationCheckMode {
    /// `TerminationCheck` and `TerminationMeasure`: run the analysis.
    #[default]
    Check,
    /// `NO_TERMINATION_CHECK` / `TERMINATING`: do not run it, and mark every
    /// member as terminating.  Upstream: "considered terminating!"
    SkipAsTerminating,
    /// `NON_TERMINATING`: do not run it, and mark every member as *not*
    /// terminating — which makes the reducer refuse to unfold them without
    /// `NonTerminatingReductions`, and is the whole point of the pragma.
    SkipAsNonTerminating,
}

/// `Agda.Termination.TermCheck.TerminationError`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct TerminationError {
    /// `termErrFunctions`: the user-written names the error is about.
    pub functions: Vec<QNameId>,
    /// `termErrCalls`.
    pub calls: Vec<CallInfoData>,
    /// `termErrGuardedness`.
    pub guardedness_helps: GuardednessHelps,
}

/// What [`term_mutual`] concluded about one mutual block.
///
/// Four cases, and [`BlockVerdict::accepts`] is `true` for exactly one of
/// them.  This is the shape `positivity::Positivity` has, for the same reason:
/// a caller must not be able to pattern-match "not a failure" and conclude
/// "accepted".
#[must_use]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum BlockVerdict {
    /// Every member terminates.  **The only variant that accepts.**
    Terminates,
    /// A counterexample was found; `errors` is non-empty.
    TerminatesNot(Vec<TerminationError>),
    /// The analysis did not run to completion.  Never means "terminates".
    CannotDecide(Undecided, Vec<Incompleteness>),
    /// The user switched the check off.  The user has taken responsibility;
    /// this is *not* a statement that the block terminates.
    NotChecked,
}

impl BlockVerdict {
    /// Does this verdict license accepting the block?  True for exactly one
    /// variant.
    pub fn accepts(&self) -> bool {
        matches!(self, BlockVerdict::Terminates)
    }
}

/* -------------------------------------------------------------------------- */
/* The node map (issue #8596)                                                 */
/* -------------------------------------------------------------------------- */

/// `buildNodeAndProjectionMaps`'s result: call-graph nodes are
/// `(name, [projection])` pairs, not bare names.
///
/// A definition by copatterns has one "mode" per leading projection path, and
/// a recursive call at `x .foo` also routes through `x .foo .bar`; conflating
/// them loses the distinction the criterion needs.
#[derive(Clone, Debug, Default)]
pub struct NodeMap {
    /// `terProjectedNameToNode`.
    to_node: BTreeMap<(QNameId, Vec<QNameId>), Node>,
    /// `terNodeToName`.
    to_name: BTreeMap<Node, QNameId>,
    /// `terNameToProjections`.
    name_to_projs: BTreeMap<QNameId, Vec<Vec<QNameId>>>,
    /// `terProjectedNameToMaskArgs`: the precomputed `--without-K` argument
    /// mask per `(name, [projection])` pair.  **Empty unless `--without-K`**,
    /// exactly as upstream's `if withoutK then … else return Map.empty`.
    ///
    /// Read by [`term_clause`], through [`NodeMap::mask_args`].
    to_mask_args: BTreeMap<(QNameId, Vec<QNameId>), MaskArgs>,
    /// `withoutKOption`, carried so that [`term_def`] can decide whether to
    /// apply `setResultMask`.
    ///
    /// The mask *map* above answers "which arguments", and its emptiness
    /// already encodes "`--with-K`"; the result mask has no map to be empty,
    /// so the flag itself has to travel.  Read by [`term_def`].
    without_k: bool,
}

impl NodeMap {
    /// `Map.lookup (f, path) =<< terGetProjectedNameToMaskArgs`, with
    /// upstream's fallback.
    ///
    /// ```haskell
    /// case Map.lookup (f, path) modeMasks of
    ///   Just m  -> return m
    ///   Nothing -> terGetMaskArgs  -- --with-K: map is empty; fallback is "mask nothing"
    /// ```
    ///
    /// `None` here *is* that fallback: [`term_clause`] then uses the
    /// environment's `mask_args`, which is `ListInf.repeat False`.
    fn mask_args(&self, f: QNameId, path: &[QNameId]) -> Option<&MaskArgs> {
        self.to_mask_args.get(&(f, path.to_vec()))
    }
}

impl NodeMap {
    /// `projNode f path`.
    ///
    /// Upstream is `fromMaybe __IMPOSSIBLE__`.  Here a miss is `None` and the
    /// caller records an incompleteness: an `__IMPOSSIBLE__` that is merely
    /// *probably* impossible is not a good enough reason to drop a call.
    fn node(&self, f: QNameId, path: &[QNameId]) -> Option<Node> {
        self.to_node.get(&(f, path.to_vec())).copied()
    }

    /// `terGetNodeToName`.
    pub fn name(&self, n: Node) -> Option<QNameId> {
        self.to_name.get(&n).copied()
    }

    /// `comparableProjPath xs ys`: one is a prefix of the other.
    fn comparable(xs: &[QNameId], ys: &[QNameId]) -> bool {
        xs.starts_with(ys) || ys.starts_with(xs)
    }
}

/// `buildNodeAndProjectionMaps allNames`.
fn build_node_map(
    tc: &mut Tc<'_>,
    all_names: &MutualNames,
    without_k: bool,
) -> (NodeMap, Vec<Incompleteness>) {
    let mut incomplete = Vec::new();
    // (name, its type, its distinct leading copattern projection paths)
    let mut pairs: Vec<(QNameId, Option<Type>, Vec<Vec<QNameId>>)> = Vec::new();
    for &g in all_names {
        let Some(def) = tc.st.def_id(g).and_then(|i| tc.st.definition(i)).cloned() else {
            incomplete.push(Incompleteness::NoSuchDefinition(g));
            pairs.push((g, None, Vec::new()));
            continue;
        };
        let mut ms: Vec<Vec<QNameId>> = Vec::new();
        for cl in def_clauses(&def.the_def) {
            let path = clause_proj_path_of(tc, &cl);
            if !ms.contains(&path) {
                ms.push(path);
            }
        }
        // #4256: `defType`, *not* `typeOfConst`, which would instantiate the
        // module parameters that termination checking deliberately leaves in
        // place.
        pairs.push((g, Some(def.ty.get()), ms));
    }

    // `projectionsOf (g, _, ps) = if null ps then [(g, [])] else map (g,) ps`.
    let mut all_lists: Vec<(QNameId, Vec<QNameId>)> = Vec::new();
    let mut name_to_projs: BTreeMap<QNameId, Vec<Vec<QNameId>>> = BTreeMap::new();
    let mut type_of: BTreeMap<QNameId, Option<Type>> = BTreeMap::new();
    for (g, ty, ms) in pairs {
        let ms = if ms.is_empty() { vec![Vec::new()] } else { ms };
        for p in &ms {
            all_lists.push((g, p.clone()));
        }
        name_to_projs.insert(g, ms);
        type_of.insert(g, ty);
    }

    // ```haskell
    // projectedNameToMaskArgs <- if withoutK then … else return Map.empty
    // ```
    let mut to_mask_args: BTreeMap<(QNameId, Vec<QNameId>), MaskArgs> = BTreeMap::new();
    if without_k {
        for (g, path) in &all_lists {
            // A definition whose type we could not find is already an
            // `Incompleteness::NoSuchDefinition` above; mask everything so the
            // masks agree with the verdict rather than quietly permitting
            // descent through a type nobody read.
            let m = match type_of.get(g).copied().flatten() {
                Some(t) => masks::argument_masks_for_path(tc, t, path),
                None => MaskArgs::repeat(true),
            };
            to_mask_args.insert((*g, path.clone()), m);
        }
    }

    let mut to_node = BTreeMap::new();
    let mut to_name = BTreeMap::new();
    for (i, key) in all_lists.into_iter().enumerate() {
        // `Node` is `i32` upstream; the cast is checked because a block with
        // two billion copattern modes would silently alias nodes.
        let Ok(n) = i32::try_from(i) else {
            incomplete.push(Incompleteness::Unported(
                "a mutual block with more copattern modes than a Node can index",
            ));
            break;
        };
        to_name.insert(n, key.0);
        to_node.insert(key, n);
    }

    (
        NodeMap {
            to_node,
            to_name,
            name_to_projs,
            to_mask_args,
            without_k,
        },
        incomplete,
    )
}

/// The leading copattern projection path of a clause, in *original*
/// projection names.
fn clause_proj_path_of(tc: &Tc<'_>, cl: &Clause) -> Vec<QNameId> {
    cl.named_pats
        .iter()
        .filter_map(|p| p.thing.thing.is_proj())
        .map(|(_, d)| get_original_projection(tc, d))
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Signature queries                                                          */
/* -------------------------------------------------------------------------- */

/// `defClauses`.
fn def_clauses(d: &Defn) -> Vec<Clause> {
    let mut d = d;
    while let Defn::AbstractDefn(inner) = d {
        d = inner;
    }
    match d {
        Defn::Function(f) => f.clauses.to_vec(),
        Defn::Primitive(p) => p.clauses.to_vec(),
        Defn::Datatype(dt) => dt.clause.iter().cloned().collect(),
        Defn::Record(r) => r.clause.iter().cloned().collect(),
        _ => Vec::new(),
    }
}

/// `theDef`, with `AbstractDefn` stripped: upstream's `ignoreAbstractMode`.
fn the_def(tc: &Tc<'_>, q: QNameId) -> Option<Defn> {
    let def = tc.st.def_id(q).and_then(|i| tc.st.definition(i))?;
    let mut d = &def.the_def;
    while let Defn::AbstractDefn(inner) = d {
        d = inner;
    }
    Some(d.clone())
}

/// `isRecord q`.
fn record_data(tc: &Tc<'_>, q: QNameId) -> Option<RecordData> {
    match the_def(tc, q)? {
        Defn::Record(r) => Some(*r),
        _ => None,
    }
}

/// `isProjection q`.
fn projection_of(tc: &Tc<'_>, q: QNameId) -> Option<Projection> {
    match the_def(tc, q)? {
        Defn::Function(f) => f.projection.map(|p| *p),
        _ => None,
    }
}

/// `getOriginalProjection q`.
///
/// Upstream is `projOrig . fromMaybe __IMPOSSIBLE__ <$> isProjection q`, i.e.
/// it insists the name *is* a projection.  Here a non-projection is its own
/// original, which is the identity on every input upstream would accept and
/// total on the rest.
fn get_original_projection(tc: &Tc<'_>, q: QNameId) -> QNameId {
    projection_of(tc, q).and_then(|p| p.orig).unwrap_or(q)
}

/// `getRecordOfField d`.
fn record_of_field(tc: &Tc<'_>, d: QNameId) -> Option<QNameId> {
    let p = projection_of(tc, d)?;
    // `projFromType` can name a data type for a *projection-like* function,
    // which is not a field of a record; upstream's `getRecordOfField` filters
    // on `isRecord`.
    record_data(tc, p.from_type).map(|_| p.from_type)
}

/// `isProjectionButNotCoinductive g`.
fn is_projection_but_not_coinductive(tc: &Tc<'_>, g: QNameId) -> bool {
    let Some(p) = projection_of(tc, g) else {
        return false;
    };
    match record_data(tc, p.from_type) {
        Some(r) => r.induction != Some(Induction::CoInductive),
        // Projection-like but not from a record: not coinductive.
        None => true,
    }
}

/// `usesCopatterns q`.
///
/// Upstream is `defCopatternLHS q =<< getConstInfo q`, a `Definition` flag set
/// by `Rules/Def.hs:463` and `Rules/Record.hs:626` from
/// `hasProjectionPatterns cc` — "do the *compiled* clauses case on a
/// projection".
///
/// # Deviation, and why it is not the field
///
/// [`crate::monad::state::Definition::copattern_lhs`] exists in this port and
/// **is never written `true`**: every initialiser in `crates/` spells it
/// `copattern_lhs: false`, and the only reader is `conversion`'s
/// `is_copattern_lhs`.  Reading it here would make this predicate constantly
/// `false`, which would send every copattern definition down [`term_mutual`]'s
/// old-check branch — the branch that cannot set a [`Target`] — and that is
/// the branch whose missing calls this whole function exists to avoid.
///
/// So the predicate is computed from the clauses, which is the same question
/// one compilation step earlier: a compiled clause tree cases on a projection
/// exactly when some clause has a `ProjP` in its pattern list.  The one shape
/// that differs is a definition whose clauses were *erased* (an `AbstractDefn`
/// this port cannot see through, a `Primitive`), where this answers `false`
/// and upstream might answer `true`; that sends the block to the old check,
/// i.e. to today's behaviour, which is the direction that already holds.
fn uses_copatterns(tc: &Tc<'_>, q: QNameId) -> bool {
    let Some(d) = the_def(tc, q) else { return false };
    def_clauses(&d)
        .iter()
        .any(|cl| cl.named_pats.iter().any(|p| p.thing.thing.is_proj().is_some()))
}

/// `typeEndsInDef t`.
///
/// ```haskell
/// typeEndsInDef t = do
///   TelV _ core <- telViewPath t
///   case unEl core of
///     Def d vs -> return $ Just d
///     _        -> return Nothing
/// ```
///
/// # Which way a wrong answer goes
///
/// The only thing [`Target::TargetDef`] does that [`Target::TargetOther`] does
/// not is make [`TerM::target_elem`](super::monad::TerM::target_elem) able to
/// succeed, and `targetElem` succeeding is what lets a **coinductive
/// constructor count as guarding** ([`constructor`], `TermCheck.hs:1181`).
/// That is the accepting direction.  Everywhere else in this module the two
/// are indistinguishable: `function`'s issue-#5823 arm tests only for
/// [`Target::TargetRecord`], and so does [`term_def`]'s record skip.
///
/// Therefore **`None` is the conservative answer**, and every failure path
/// here returns it: [`tele_view`](masks) raising, a core that is not a `Def`,
/// a type whose path view this port does not compute.  `pi_view` is
/// `telViewUpTo (-1)` *with* reduction and *without* the path case, so
/// `PathP A x y` presents here as `Def PATHP …` where upstream presents it as
/// `(i : I) → A i`; the answer is then `TargetDef PATHP`, and `PATHP` is in no
/// record's `recMutual`, so `targetElem` is `false` either way.
fn type_ends_in_def(tc: &mut Tc<'_>, t: Type) -> Option<QNameId> {
    let (_tel, core) = crate::coverage::split::pi_view(tc, t).ok()?;
    match tc.st.terms.term(core.term) {
        Term::Def(d, _) => Some(d),
        _ => None,
    }
}

/// `isCoinductiveProjection True q`.
fn is_coinductive_projection(tc: &Tc<'_>, q: QNameId) -> bool {
    let Some(p) = projection_of(tc, q) else {
        return false;
    };
    match record_data(tc, p.from_type) {
        Some(r) => r.induction == Some(Induction::CoInductive),
        None => false,
    }
}

/// The `ConstructorData` of a constructor name.
fn constructor_data(tc: &Tc<'_>, c: QNameId) -> Option<ConstructorData> {
    match the_def(tc, c)? {
        Defn::Constructor(cd) => Some(*cd),
        _ => None,
    }
}

/// `isRecordConstructor c`: the record a constructor belongs to, if any.
fn record_constructor(tc: &Tc<'_>, c: QNameId) -> Option<(QNameId, RecordData)> {
    let cd = constructor_data(tc, c)?;
    record_data(tc, cd.data_name).map(|r| (cd.data_name, r))
}

/// `isEtaOrCoinductiveRecordConstructor c`.
fn is_eta_or_coinductive_record_constructor(tc: &Tc<'_>, c: QNameId) -> bool {
    match record_constructor(tc, c) {
        None => false,
        Some((_, r)) => {
            let eta = match r.eta_equality {
                EtaEquality::Specified(b) | EtaEquality::Inferred(b) => b,
            };
            eta || r.induction == Some(Induction::CoInductive)
        }
    }
}

/// `offsetFromConstructor c`: a record constructor increases/decreases by 0, a
/// data constructor by 1.
fn offset_from_constructor(tc: &Tc<'_>, c: QNameId) -> i32 {
    if is_eta_or_coinductive_record_constructor(tc, c) {
        0
    } else {
        1
    }
}

/// `getForcedArgs c`.
fn forced_args(tc: &Tc<'_>, c: QNameId) -> Vec<IsForced> {
    constructor_data(tc, c).map_or_else(Vec::new, |cd| cd.forced.to_vec())
}

/// `conName`.
fn con_name(tc: &Tc<'_>, c: ConHeadId) -> QNameId {
    tc.st.terms.con_head(c).name
}

/* -------------------------------------------------------------------------- */
/* Entry point                                                                */
/* -------------------------------------------------------------------------- */

/// `termMutual names0`: termination-check the current mutual block.
///
/// `names0` are the names the *user* wrote, for error reporting; the names
/// actually checked come from the mutual block, because the type checker adds
/// members of its own (with-functions, extended lambdas, coinduction helpers).
///
/// Upstream splits into `termMutual'` (all names at once) and `termFunction`
/// (one at a time, for copatterns and record types), on
/// `existsM allNames (usesCopatterns q || isJust <$> isRecord q)`.  **Both are
/// now ported and the dispatch is upstream's own**; see [`term_function`] for
/// why the split is not merely a performance choice — it is the only path that
/// calls `terSetTarget`, and three sites in this module read the target.
pub fn term_mutual(
    tc: &mut Tc<'_>,
    policy: TerminationPolicy,
    mode: TerminationCheckMode,
    names0: &[QNameId],
    block: MutualId,
) -> BlockVerdict {
    // `ifNotM (optTerminationCheck <$> pragmaOptions) (return mempty)`.
    if !policy.enabled {
        return BlockVerdict::NotChecked;
    }

    // `mutualBlock <- lookupMutualBlock mid; allNames = mutualNames mutualBlock`.
    let all_names: MutualNames = tc.st.mutual_block(block).iter().copied().collect();

    // The `NO_TERMINATION_CHECK` / `TERMINATING` / `NON_TERMINATING` arms.
    //
    // These come *before* rule 3's unreadable-option test, because they mean
    // the user has taken the question off the table entirely: refusing a block
    // the user marked `TERMINATING` because `--without-K` might be on would be
    // refusing to honour an explicit instruction.  Upstream orders them the
    // same way — the pragma test is the first thing after the option test.
    //
    // Both write the signature and *neither* returns `Terminates`:
    // `setTerminates` is a fact about what the reducer may unfold, and this
    // pass verified nothing.
    match mode {
        TerminationCheckMode::SkipAsTerminating => {
            // `forM_ allNames $ \q -> setTerminates q $ Just True`
            for &q in &all_names {
                set_terminates(tc, q, Some(true));
            }
            return BlockVerdict::NotChecked;
        }
        TerminationCheckMode::SkipAsNonTerminating => {
            // `forM_ allNames $ \q -> setTerminates q $ Just False`
            for &q in &all_names {
                set_terminates(tc, q, Some(false));
            }
            return BlockVerdict::NotChecked;
        }
        TerminationCheckMode::Check => {}
    }

    // Rule 3: an option that would change the answer and cannot be read here.
    let unreadable = policy.unreadable();
    if !unreadable.is_empty() {
        return BlockVerdict::CannotDecide(Undecided::CallMatrixNotComputable, unreadable);
    }

    if all_names.is_empty() {
        return BlockVerdict::Terminates;
    }
    // `names = if null names0 then allNames else Set.fromList names0`.
    let user_names: MutualNames = if names0.is_empty() {
        all_names.clone()
    } else {
        names0.iter().copied().collect()
    };

    // `forM_ allNames $ \q -> setTerminates q Nothing` (issue #7906): clear
    // stale information so the checker cannot loop on its own conclusions.
    for &q in &all_names {
        set_terminates(tc, q, None);
    }

    // `sccs <- recursive allNames`.  Non-recursive members are marked
    // terminating by `recursive` itself and do not appear in any SCC.
    let sccs = rec_check::recursive(tc, &all_names);

    // "Trivially terminating (non-recursive)?"
    if sccs.is_empty() {
        return BlockVerdict::Terminates;
    }

    let mut errors: Vec<TerminationError> = Vec::new();
    let mut incomplete: Vec<Incompleteness> = Vec::new();

    for scc in sccs {
        // `forM_ allNames $ \q -> setTerminates q Nothing`, per SCC.
        for &q in &scc {
            set_terminates(tc, q, None);
        }
        let names_scc: MutualNames = user_names.intersection(&scc).copied().collect();

        let (nodes, mut inc) = build_node_map(tc, &scc, policy.without_k);
        incomplete.append(&mut inc);

        // ```haskell
        // ifM (existsM allNames $ \ q -> usesCopatterns q `or2M` (isJust <$> isRecord q))
        //     (runTerm $ forM' allNames $ termFunction)   -- new check
        //     (runTerm $ termMutual')                     -- old check
        // ```
        //
        // Upstream calls this a performance choice — "the new check is slow,
        // only invoke it if any of the definitions uses copatterns or is a
        // record type" — but it is not only that: the new check is the *only*
        // one that calls `terSetTarget`, and three things in this module read
        // the target.  See [`term_function`].
        let new_check = scc
            .iter()
            .any(|&q| uses_copatterns(tc, q) || record_data(tc, q).is_some());

        if new_check {
            // `forM' allNames termFunction`.
            for &name in &scc {
                if let Some(u) =
                    term_function(tc, policy, &nodes, &scc, &names_scc, name,
                                  &mut incomplete, &mut errors)
                {
                    return BlockVerdict::CannotDecide(u, incomplete);
                }
            }
            continue;
        }

        // `runTerDefault`: assemble the environment from the options.
        let first = *scc.iter().next().expect("a cyclic SCC is non-empty");
        let env = TerEnv {
            mutual: Rc::new(scc.clone()),
            user_names: Rc::new(names_scc.clone()),
            ..TerEnv::new(first, policy.cut_off)
        };

        let (calls, mut inc, skipped) = {
            let mut m = TerM::new(tc, env);
            // `collect = forM' allNames termDef`.
            let mut calls = Calls::default();
            for &q in &scc {
                let c = term_def(&mut m, &nodes, q);
                calls = calls.union(c);
            }
            let inc = m.take_incompleteness();
            let skipped = m.take_skipped_records();
            (calls, inc, skipped)
        };
        incomplete.append(&mut inc);

        // The reader of [`TerM::skip_record`].  A record whose field telescope
        // would have called into the block had its calls dropped by
        // `term_def`'s `isRecord_ && notTargetRecord` arm — see the long
        // comment there.  That is a *missing edge out of* the record's node,
        // and a missing outgoing edge can only close a cycle if something
        // reaches that node in the first place.  So it is an incompleteness
        // exactly when the node is a target in the graph that was built.
        //
        // Necessary, not sufficient: an incoming call does not prove the
        // missing edge would have closed a cycle.  That is the right way
        // round — the test over-triggers rather than under-triggers, and an
        // over-trigger is exit 86.
        if !skipped.is_empty() {
            let targets = calls.target_nodes();
            for q in skipped {
                let called = nodes
                    .name_to_projs
                    .get(&q)
                    .map(|paths| {
                        paths.iter().any(|p| {
                            nodes.node(q, p).is_some_and(|n| targets.contains(&n))
                        })
                    })
                    // No entry at all: cannot rule the cycle out, so do not.
                    .unwrap_or(true);
                if called {
                    incomplete.push(Incompleteness::Unported(
                        "a record in a cyclic mutual block whose field telescope \
                         calls into that block, and which the block calls back: \
                         upstream termination-checks the telescope under \
                         termFunction's TargetRecord (TermCheck.hs:391-400, \
                         491-494), and this port never calls terSetTarget, so \
                         termRecTel's calls are missing from the graph",
                    ));
                }
            }
        }

        // `runTerminationCheck Nothing collect`.
        let r = run_termination_check(policy, &calls, |_| true);

        match r {
            TerminationResult::Terminates => {
                for &q in &scc {
                    set_terminates(tc, q, Some(true));
                }
            }
            TerminationResult::TerminatesNot(gh, path) => {
                for &q in &scc {
                    set_terminates(tc, q, Some(false));
                }
                errors.push(termination_error(&names_scc, path, gh));
            }
            TerminationResult::CannotDecide(u) => {
                // The completion never finished, so the graph is missing
                // composed calls.  Not a verdict.
                return BlockVerdict::CannotDecide(u, incomplete);
            }
        }
    }

    // Rule 2: incompleteness outranks the graph's answer.  Checked *after* the
    // loop so that a block which is both incomplete and demonstrably
    // non-terminating still reports the honest rejection — but *before*
    // `Terminates` can be returned.
    if !incomplete.is_empty() && errors.is_empty() {
        // Upstream's `reportSLn "term.…"` verbosity, which this port has no
        // wiring for, and `TCErr::NotImplemented` carries a `&'static str`, so
        // the *reason* the graph was incomplete cannot reach the user's
        // message.  Without this, "could not extract the whole call graph" is
        // indistinguishable from every other incompleteness, and working out
        // which one fired costs a rebuild — it cost one while this module was
        // being written, and the answer (`[UnsolvedMeta, UnsolvedMeta]`, from
        // sort metas in a `mutual data`/type-alias block) is the reason three
        // rows of `scripts/term-mask-oracle.sh` stop at exit 86 rather than
        // 42.  Env-gated, so it costs one `var_os` on the failing path only.
        if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
            eprintln!("TERMDEBUG incomplete: {incomplete:?}");
        }
        return BlockVerdict::CannotDecide(Undecided::CallMatrixNotComputable, incomplete);
    }

    if errors.is_empty() {
        BlockVerdict::Terminates
    } else {
        BlockVerdict::TerminatesNot(errors)
    }
}

/// `setTerminates q b`.
fn set_terminates(tc: &mut Tc<'_>, q: QNameId, b: Option<bool>) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    // ```haskell
    // setTerminates q b = modifySignature $ updateDefinition q $ updateTheDef $ \case
    //   y@Function{} -> y { funTerminates = b }
    //   y@Record{}   -> y { recTerminates = b }
    //   y -> y
    // ```
    //
    // The `Record` arm is new.  It was written as "nothing consumes it yet",
    // and that was wrong: `agda-cli`'s post-pass audit (`typecheck::audit`'s
    // `termination_ran`) reads `r.terminates != Some(true)` and defers to
    // `acyclic` when it is not, so a `None` that could never become
    // `Some(true)` meant every recursive record in the signature was refused.
    //
    // It is only reachable at all because [`term_function`] exists: under
    // `termMutual'` the target is `TargetOther`, `term_def` skips every record
    // before it can conclude anything, and the value written here would be a
    // verdict about a definition whose calls were never extracted.  Now it is
    // written exactly where upstream writes it — after
    // `runTerminationCheck (Just name)` over a graph that includes
    // `termRecTel`'s own calls.
    match def.the_def {
        Defn::Function(_) => tc.st.patch_defn(did, DefnPatch::FunTerminates(b)),
        Defn::Record(_) => tc.st.patch_defn(did, DefnPatch::RecTerminates(b)),
        _ => {}
    }
}

/// `runTerminationCheck`, with the cut-off loop.
///
/// Upstream extracts the calls at full precision (`?cutoff = DontCutOff`) and
/// then re-runs the criterion at `cutoff = 0, 1, 2, ...` up to the configured
/// maximum, keeping the best counterexample.  The loop is a *completeness*
/// device: a smaller cut-off collapses more orders and so rejects more, and
/// stopping early can only reject.
fn run_termination_check(
    policy: TerminationPolicy,
    calls: &Calls,
    filt: impl Fn(Node) -> bool,
) -> TerminationResult<CallPath> {
    let max = match policy.cut_off {
        CutOff::CutOff(k) => k,
        // Upstream's `DontCutOff` makes the order domain infinite and the
        // completion's fixed point may not exist; `call_graph`'s header says
        // nothing in the compiler passes it.  Treat it as the default rather
        // than looping forever.
        CutOff::DontCutOff => match DEFAULT_CUT_OFF {
            CutOff::CutOff(k) => k,
            CutOff::DontCutOff => 2,
        },
    };

    let mut best: Option<(GuardednessHelps, CallPath)> = None;
    let mut k = 0;
    loop {
        let cutoff = CutOff::CutOff(k);
        match terminates_filter(cutoff, policy.use_guardedness, &filt, calls) {
            Terminates::Terminates => return TerminationResult::Terminates,
            Terminates::TerminatesNot(gh, path) => {
                // `bestResult`: prefer a counterexample that guardedness would
                // have rescued, because that is the more informative message.
                best = Some(match best {
                    None => (gh, path),
                    Some((GuardednessHelps::GuardednessHelpsNot, _))
                        if gh == GuardednessHelps::GuardednessHelpsYes =>
                    {
                        (gh, path)
                    }
                    Some(b) => b,
                });
                if k >= max {
                    let (gh, path) = best.expect("just assigned");
                    return TerminationResult::TerminatesNot(gh, path);
                }
                k += 1;
            }
        }
    }
}

/// `terminationError names calls guardednessHelps`: drop the functions that
/// are not mentioned in the offending call path.
fn termination_error(
    names: &MutualNames,
    calls: CallPath,
    guardedness_helps: GuardednessHelps,
) -> TerminationError {
    let mentioned: BTreeSet<QNameId> = calls.iter().map(|c| c.target).collect();
    TerminationError {
        functions: names
            .iter()
            .copied()
            .filter(|q| mentioned.contains(q))
            .collect(),
        calls,
        guardedness_helps,
    }
}

/* -------------------------------------------------------------------------- */
/* termFunction: the "new check", and the only one that sets a Target          */
/* -------------------------------------------------------------------------- */

/// `termFunction name`: termination-check one member of an SCC, under **its
/// own** [`Target`].
///
/// ```haskell
/// termFunction name = inConcreteOrAbstractMode name $ \ def -> do
///   target <- case theDef def of
///     Record{} -> return TargetRecord
///     _        -> typeEndsInDef (defType def) <&> \case
///                   Just d  -> TargetDef d
///                   Nothing -> TargetOther
///   terSetTarget target $ do
///     let collect = (`trampolineM` (Set.singleton name, mempty, mempty)) $ …
///     r <- runTerminationCheck (Just name) collect
///     …
/// ```
///
/// # Why this function is what `--guardedness` was waiting on
///
/// Guardedness is the one input to the criterion that makes it **accept**
/// more: with `--guardedness` on, a decrease in the (0,0) corner alone is
/// evidence of termination, where otherwise `terminationCounterexample` splits
/// that corner off the diagonal and ignores it.  Three places compute that
/// corner, and all three read [`TerEnv::target`], which only this function
/// ever sets:
///
/// * `TermCheck.hs:956` ([`function`]): a call to a record type is guarding
///   *unless we are termination-checking a record*.  With the target stuck at
///   [`Target::TargetOther`] the guarding branch is taken unconditionally —
///   the **accepting** direction, and the one outright unsoundness this
///   function removes.
/// * `TermCheck.hs:1181` ([`constructor`]): a coinductive record constructor
///   is guarding when `targetElem` says its record is mutual with the target.
///   With `TargetOther`, `targetElem` is always `false`, so a corecursive
///   definition guarded by its own constructor was never granted guardedness
///   — the **rejecting** direction, and the one that costs the `Succeed`
///   cases.
/// * `TermCheck.hs:491-494` ([`term_def`]): a record contributes no calls
///   unless the target *is* a record, so with `TargetOther` no record's field
///   telescope was ever extracted and [`term_rec_tel`] had never once run.  A
///   **missing call**, i.e. the accepting direction again; see `term_def`'s
///   long comment for the partial mitigation that used to stand in for this.
///
/// # The dispatch is upstream's, not a heuristic
///
/// [`term_mutual`] runs this only when some member of the SCC uses copatterns
/// or is a record, exactly as `TermCheck.hs:233` does.  Everything else still
/// goes through `termMutual'`, where upstream's own target is `TargetOther`
/// too — so on those blocks the two implementations agree by construction, and
/// this change cannot move them.
///
/// [`uses_copatterns`] is a *reconstruction* of `defCopatternLHS` rather than
/// a read of it, so it is worth saying why disagreeing with upstream about the
/// dispatch cannot be unsound either way.  On an SCC with **no record**, the
/// two checks give the same verdict: `termMutual'` asks for a decrease in
/// every idempotent loop at every node, and running this function once per
/// name asks for a decrease in every idempotent loop at *that name's* nodes —
/// and the union over the SCC is the same set of nodes, over the same graph,
/// because in a cyclic SCC every member is transitively reachable from every
/// other and no edge is dropped.  What differs is only error attribution.  On
/// an SCC that **does** contain a record, upstream's own `isRecord` disjunct
/// fires whatever this predicate says.  So the only shape where the predicate
/// can disagree with upstream is the one where the disagreement does not
/// matter.
///
/// # Records need not terminate
///
/// Upstream reports no error when a `Record{}` fails the check; it logs to
/// `term.warn.no` and returns `mempty`.  That is reproduced here.  It is not
/// this pass's soundness to give away: a record type is not a function, and a
/// bad recursion through one is `positivity`'s to refuse.
///
/// # What it moved, measured on `~/agda/test`
///
/// `scripts/sweep-corpora.sh`, before and after, machine quiet:
///
/// | row | before | after |
/// |---|---|---|
/// | `Fail` exit 0 (**the bar**) | 1 (`Issue4723`) | 1 (`Issue4723`) |
/// | `Fail` exit 42 | 776 | 786 |
/// | `Succeed` exit 0 | 200 | 200 |
/// | `Succeed` exit 42 | 175 | 191 |
///
/// Every one of the 26 cases that moved is a `--guardedness` file that used to
/// stop at the options-table gate with exit 86.  None of the 16 `Succeed` ones
/// reaches exit 0: fourteen hit `[NotStrictlyPositive]` — a *positivity*
/// over-rejection on coinductive records, not this pass — and the other two
/// (`Issue616`, `Issue6660-Stream`) hit `[TerminationIssue]` for the two
/// named gaps, `terGetSharp` and `{-# INLINE #-}` on a coinductive record
/// constructor.  All of those are over-rejections, i.e. the safe direction.
///
/// Returns `Some(undecided)` when the completion did not finish, which
/// [`term_mutual`] turns into [`BlockVerdict::CannotDecide`]; `None` otherwise,
/// having pushed onto `errors` and `incomplete`.
#[allow(clippy::too_many_arguments)]
fn term_function(
    tc: &mut Tc<'_>,
    policy: TerminationPolicy,
    nodes: &NodeMap,
    scc: &MutualNames,
    names_scc: &MutualNames,
    name: QNameId,
    incomplete: &mut Vec<Incompleteness>,
    errors: &mut Vec<TerminationError>,
) -> Option<Undecided> {
    // #4256: `defType`, *not* `typeOfConst`.
    let Some(ty) = tc
        .st
        .def_id(name)
        .and_then(|i| tc.st.definition(i))
        .map(|d| d.ty.get())
    else {
        incomplete.push(Incompleteness::NoSuchDefinition(name));
        return None;
    };
    // `theDef def`, with `AbstractDefn` stripped — `ignoreAbstractMode` rather
    // than `inConcreteOrAbstractMode`, which is what every other signature
    // query in this module does.  The direction: stripping can only turn
    // `TargetOther` into `TargetRecord` for an `abstract record`, and
    // `TargetRecord` is the value that makes record calls *not* guarding and
    // makes [`term_rec_tel`] run.  Both reject more.
    let is_record = matches!(the_def(tc, name), Some(Defn::Record(_)));
    let target = if is_record {
        Target::TargetRecord
    } else {
        match type_ends_in_def(tc, ty) {
            Some(d) => Target::TargetDef(d),
            None => Target::TargetOther,
        }
    };

    let env = TerEnv {
        mutual: Rc::new(scc.clone()),
        user_names: Rc::new(names_scc.clone()),
        target,
        ..TerEnv::new(name, policy.cut_off)
    };

    // The `trampolineM` over `(todo, done, calls)`.  Iterative, and bounded:
    // `done` only grows and `todo` is always a subset of `scc \ done`, so there
    // are at most `|scc|` rounds.  A `while` rather than recursion, per
    // PORTING.md's rule on user-sized data — an SCC is user-sized.
    let (calls, inc) = {
        let mut m = TerM::new(tc, env);
        let mut todo: BTreeSet<QNameId> = BTreeSet::new();
        todo.insert(name);
        let mut done: BTreeSet<QNameId> = BTreeSet::new();
        let mut calls = Calls::default();
        while !todo.is_empty() {
            let mut new = Calls::default();
            for &q in &todo {
                let c = term_def(&mut m, nodes, q);
                new = new.union(c);
            }
            // "call-graph nodes correspond to (name, [projection]) pairs, so we
            // need to do a step of processing to translate node numbers into
            // the corresponding function name (see #8596)."
            let new_names: BTreeSet<QNameId> = new
                .target_nodes()
                .iter()
                .filter_map(|n| nodes.name(*n))
                .collect();
            done.append(&mut todo);
            calls = calls.union(new);
            todo = new_names.difference(&done).copied().collect();
        }
        // `take_skipped_records` is *not* consulted here, and must not be: the
        // skip it records is upstream's own `isRecord_ && notTargetRecord`
        // arm, which fires under `termFunction` too for every record that is
        // not the one being checked.  Those calls are not missing from the
        // analysis — they are extracted under that record's own
        // `termFunction`, which is the run where the target is `TargetRecord`.
        // The list is drained so it cannot leak into a later name's run.
        let _ = m.take_skipped_records();
        (calls, m.take_incompleteness())
    };
    incomplete.extend(inc);

    // `runTerminationCheck (Just name)`: only loops whose node belongs to
    // `name` are counterexamples *for* `name`.  Every other node is covered by
    // its own call to this function, so the union over the SCC still sees
    // every loop.
    let r = run_termination_check(policy, &calls, |n| nodes.name(n) == Some(name));

    match r {
        TerminationResult::Terminates => {
            set_terminates(tc, name, Some(true));
            None
        }
        TerminationResult::TerminatesNot(gh, path) => {
            set_terminates(tc, name, Some(false));
            // "Records need not terminate, so we just put the error on the
            // debug log."
            if !is_record {
                // `TerminationError [name | name `elem` names] calls gh`.
                errors.push(TerminationError {
                    functions: if names_scc.contains(&name) {
                        vec![name]
                    } else {
                        Vec::new()
                    },
                    calls: path,
                    guardedness_helps: gh,
                });
            }
            None
        }
        TerminationResult::CannotDecide(u) => Some(u),
    }
}

/* -------------------------------------------------------------------------- */
/* termDef                                                                    */
/* -------------------------------------------------------------------------- */

/// `termDef name`: extract the calls of one definition.
fn term_def(m: &mut TerM<'_, '_>, nodes: &NodeMap, name: QNameId) -> Calls {
    let Some(defn) = the_def(m.tc, name) else {
        m.give_up(Incompleteness::NoSuchDefinition(name));
        return Calls::default();
    };

    // ```haskell
    // let isRecord_ = case theDef def of { Record{} -> True; _ -> False }
    // let notTargetRecord = terGetTarget <&> \case
    //       TargetRecord -> False
    //       _            -> True
    // ifM (pure isRecord_ `and2M` notTargetRecord) mempty {-else-} $ do …
    // ```
    //
    // # The skip is upstream's, and it now fires where upstream's does
    //
    // Upstream reaches this arm with a *target that was set*.  `termMutual`
    // dispatches on `existsM allNames (usesCopatterns q `or2M` isRecord q)`:
    // when the SCC contains a record or a copattern definition it runs the
    // **new** check, `forM' allNames termFunction`, and `termFunction`
    // (`TermCheck.hs:391-400`) sets `TargetRecord` for a record.  So upstream
    // does extract a record's field telescope — under that record's own
    // `termFunction` — and skips it only under the *other* members'.
    //
    // [`term_function`] and that dispatch are ported, so the same is true
    // here: a cyclic SCC containing a record takes the new check, every
    // member gets a run of its own, and the record's run has
    // [`Target::TargetRecord`] and reaches [`term_rec_tel`].
    //
    // # What is left of the old mitigation, and why it stays
    //
    // Everything below this line is reachable only from the *old* check, and
    // the dispatch makes it unreachable by construction: `termMutual'` runs
    // only when no member of the SCC is a record, and then `is_record_` is
    // `false` for every name in it.  It is kept as a backstop rather than
    // deleted, because the thing it guards against — a `Defn` this port
    // classifies as something other than `Record` while `record_data` says
    // otherwise — would otherwise drop the telescope's calls silently, and a
    // missing call is the direction that turns a non-terminating program into
    // `Terminates` (this module's header, rule 2).
    //
    // # The mitigation itself
    //
    // The skip is only a *missing call* when [`term_rec_tel`] would have
    // produced one.  Most records in a cyclic SCC have field types that
    // mention nothing else in the block — they are dragged into it by a `data`
    // sibling — and refusing those would be paying for a hole that is not
    // there.  Measured: refusing every record in a cyclic SCC takes the
    // `Succeed` exit-0 row from 168 to 153 and `Fail`'s rejections from 785 to
    // 745.
    //
    // So the telescope *is* extracted, and **only the emptiness of the result
    // is used**: non-empty means calls really are missing, and the record's
    // name goes on [`TerM::skip_record`]'s list.  It becomes an
    // `Incompleteness` in [`term_mutual`] only if the record's node is also a
    // *target* in the graph that got built — a missing outgoing edge from a
    // node nothing calls cannot close a cycle, and in the common shape
    //
    // ```agda
    // mutual
    //   data E : Set where e : F -> E
    //   record F : Set where field f : E
    // ```
    //
    // nothing calls `F`, because `termDef` gives a `Datatype` no calls either.
    // Measured, on `~/agda/test`: refusing every record in a cyclic SCC costs
    // 15 `Succeed` exit-0 cases and 40 `Fail` rejections; refusing only those
    // whose telescope calls costs 11 and 37; refusing only those that are also
    // called costs nothing.
    //
    // The calls themselves are deliberately **thrown away** rather than unioned
    // in.  Adding them would reject more, which is the safe direction for the
    // *edges* — but their matrix *entries* come from [`term_rec_tel`]'s de
    // Bruijn arithmetic, whose own doc says that getting it backwards "would
    // silently put each parameter in the wrong column of the call matrix, and
    // the criterion reads the diagonal".  A wrong `Decr 1` on a diagonal is an
    // acceptance.  Whether the call set is *empty* does not depend on that
    // arithmetic; every entry in it does.  So the predicate is used and the
    // payload is not, which is the most that can honestly be got out of a
    // function which, until this line, had never run at all.
    //
    // Porting `terSetTarget` plus `termFunction` and `termMutual`'s dispatch is
    // what turned this back into a verdict; [`term_function`] is that, and
    // this whole arm is now the unreachable backstop described above.
    let is_record_ = matches!(defn, Defn::Record(_));
    let not_target_record = !matches!(m.target(), Target::TargetRecord);
    if is_record_ && not_target_record {
        if let Defn::Record(r) = &defn {
            let n_fields = r.fields.len();
            let tel = r.tel.clone();
            // `Null`'s `is_null`, not "has no edges": an edge with no call
            // matrix on it is not a call.
            //
            // Inside [`TerM::probe`], because `extract` records an
            // `UnsolvedMeta` for every meta it meets and this probe's answer is
            // discarded — letting it make the *block* undecidable through a
            // meta in a telescope the analysis never consults is how a
            // `record Prod (A B : Set)` with no recursion in it at all went
            // from exit 0 to exit 86.
            let would_have_called = m.probe(|m| {
                !agda_utils::Null::is_null(
                    &m.set_current(name, |m| term_rec_tel(m, nodes, &tel, n_fields)),
                )
            });
            if would_have_called {
                m.skip_record(name);
            }
        }
        return Calls::default();
    }

    // `termType t` is `return mempty` upstream (deactivated 2019-04-10 for
    // backwards compatibility, issue #1556), so the type contributes nothing.

    // ```haskell
    // withoutKEnabled <- liftTCM withoutKOption
    // applyWhen withoutKEnabled (setResultMask t) $
    //   applyWhenM terGetMaskResult terUnguarded $ …
    // ```
    //
    // `t` is `defType def` — the *unstripped* definition's type, which is what
    // upstream's `let t = defType def` reads before it looks at `theDef`.
    let mask_result = nodes.without_k
        && match m.tc.st.def_id(name).and_then(|i| m.tc.st.definition(i)) {
            Some(d) => {
                let t = d.ty.get();
                masks::set_result_mask(m.tc, t)
            }
            // No signature entry: already an `Incompleteness` above.  Masking
            // the result only removes guardedness, which rejects more.
            None => true,
        };

    m.set_current(name, |m| {
        m.local(
            |e| {
                e.mask_result = mask_result;
                if mask_result {
                    // `terUnguarded`.
                    e.guarded = order::unknown();
                }
            },
            |m| term_def_body(m, nodes, name, defn),
        )
    })
}

/// The body of [`term_def`], under `setResultMask`/`terUnguarded`.
fn term_def_body(
    m: &mut TerM<'_, '_>,
    nodes: &NodeMap,
    name: QNameId,
    defn: Defn,
) -> Calls {
    match defn {
        Defn::Function(f) => {
            let mut calls = Calls::default();
            for cl in f.clauses.iter() {
                // `hasDefP (namedClausePats cl)`: a generated `hcomp` clause,
                // which upstream skips as "should be safe".
                if clause_has_def_p(cl) {
                    continue;
                }
                let c = term_clause(m, nodes, cl);
                calls = calls.union(c);
            }
            calls
        }
        // `record R pars : Set where field tel` is treated like `R pars = tel`.
        Defn::Record(r) => {
            let n_fields = r.fields.len();
            term_rec_tel(m, nodes, &r.tel, n_fields)
        }
        Defn::Datatype(_)
        | Defn::Axiom { .. }
        | Defn::DataOrRecSig { .. }
        | Defn::GeneralizableVar { .. }
        | Defn::Constructor(_) => Calls::default(),
        // A primitive's clauses are the compiler's; upstream's `_` arm covers
        // it and it cannot call into the user's block.
        Defn::Primitive(_) => Calls::default(),
        // Unreachable: `the_def` strips every `AbstractDefn` layer.  Recorded
        // rather than ignored, because ignoring it would drop a whole
        // definition's calls.
        Defn::AbstractDefn(_) => {
            m.give_up(Incompleteness::OpaqueDefn(name));
            Calls::default()
        }
    }
}

/// `hasDefP`: does any pattern contain a `DefP`?
fn clause_has_def_p(cl: &Clause) -> bool {
    let mut stack: Vec<&DeBruijnPattern> =
        cl.named_pats.iter().map(|p| &p.thing.thing).collect();
    while let Some(p) = stack.pop() {
        match p {
            Pattern::DefP(..) => return true,
            Pattern::ConP(_, _, ps) => stack.extend(ps.iter().map(|q| &q.thing.thing)),
            _ => {}
        }
    }
    false
}

/// `termRecTel npars tel`: extract calls to the field types from a record
/// telescope, treating the parameters as the "pattern variables".
///
/// ```haskell
/// termRecTel npars tel = do
///   let (pars, fields) = splitAt' npars $ telToList tel
///   addContext pars $ do
///     ps <- mkPats npars
///     terSetPatterns ps $ terSetSizeDepth pars $ extract $ telFromList fields
/// ```
///
/// # Where `npars` comes from
///
/// `RecordData` has no `recPars` field, but `recTel` is built as
/// `telh `abstract` ftel` (`rules::record`), i.e. parameters followed by one
/// entry per field, and `RecordData::fields` has exactly one entry per field.
/// So `npars = |recTel| - |fields|`, which is derived from the two things that
/// must agree rather than from a third that could disagree with both.
///
/// # The de Bruijn indices of the patterns
///
/// `mkPats` uses `getContextVars`, which is `reverse . contextVars'`, i.e.
/// **outermost first**: parameter `j` in declaration order is at position `j`
/// of the pattern list and carries de Bruijn index `npars - 1 - j`.  Getting
/// this backwards would not crash — it would silently put each parameter in
/// the wrong *column* of the call matrix, and the criterion reads the
/// diagonal.
fn term_rec_tel(
    m: &mut TerM<'_, '_>,
    nodes: &NodeMap,
    tel: &Telescope,
    n_fields: usize,
) -> Calls {
    let n_pars = tel.entries.len().saturating_sub(n_fields);
    let ps: MaskedDeBruijnPatterns = (0..n_pars)
        .map(|j| {
            let idx = (n_pars - 1 - j) as u32;
            Masked::not_masked(Pattern::VarP(
                crate::syntax_internal::PatternInfoId(0),
                DBPatVar {
                    name: tel.entries[j].name,
                    index: idx,
                },
            ))
        })
        .collect();
    // `extract $ telFromList fields`, with the raise starting at 0: the first
    // field's type lives directly under the parameters, which is where the
    // patterns are.
    let fields = Telescope {
        entries: tel.entries[n_pars..].to_vec(),
    };
    // The writer of [`TerM::follow_solved_sorts`]: a record's stored telescope
    // is the one place whose sorts are `MetaS` links the solver has already
    // filled in, and without following them this function reports
    // `[UnsolvedMeta]` on every record it sees.  See [`extract_sort`] for why
    // the correct behaviour is scoped here rather than made unconditional.
    m.following_solved_sorts(|m| m.set_patterns(Rc::new(ps), |m| extract_tele(m, nodes, &fields)))
}

/* -------------------------------------------------------------------------- */
/* termClause                                                                 */
/* -------------------------------------------------------------------------- */

/// `termClause clause`: extract the recursive calls of one clause.
///
/// # What is not done, and which direction each omission goes
///
/// * **`etaExpandClause`** is not ported.  It inserts the copattern
///   projections a clause left implicit; without it a clause has *fewer*
///   projection patterns, hence a smaller `projsCaller` in [`compare_args`],
///   hence less guardedness.  Less guardedness rejects more.
/// * **`parseDotP`** (`termToPattern`, which reinterprets a dot pattern's term
///   as a pattern) is not ported.  A `DotP` compares as `Unknown` in
///   [`compare_var`] and as an identity test in [`sub_term`], so not parsing it
///   loses structural descent.  Rejects more.
/// * **`stripCoCon`** (blanking coinductive constructor patterns) *is*
///   ported, and must be: leaving a coinductive constructor in place would
///   find descent through it, which is the accepting direction.
/// * **`--without-K` argument masking** is applied here, from the masks
///   [`build_node_map`] precomputed per `(name, [projection])` pair; see
///   [`masks`] for what is and is not computed, and which direction each gap
///   errs in.
fn term_clause(m: &mut TerM<'_, '_>, nodes: &NodeMap, cl: &Clause) -> Calls {
    let Some(body) = cl.body else {
        // An absurd clause has no body and therefore no calls.  This is
        // upstream's `forM' body`, which is `mempty` for `Nothing`.
        return Calls::default();
    };

    // ```haskell
    // maskArgs <- do
    //   f    <- terGetCurrent
    //   path <- … the clause's projection patterns …
    //   modeMasks <- terGetProjectedNameToMaskArgs
    //   case Map.lookup (f, path) modeMasks of
    //     Just m  -> return m
    //     Nothing -> terGetMaskArgs
    // ```
    //
    // The map is empty under `--with-K`, so the fallback is the environment's
    // `ListInf.repeat False` — "mask nothing" — which is what it was before
    // `--without-K` was wired.
    let path = clause_proj_path_of(m.tc, cl);
    let mask = match nodes.mask_args(m.env.current, &path) {
        Some(m) => m.clone(),
        None => m.env.mask_args.clone(),
    };
    let pats: MaskedDeBruijnPatterns = cl
        .named_pats
        .iter()
        .enumerate()
        .map(|(i, p)| {
            let p = strip_co_con(m.tc, &p.thing.thing);
            // `mask p@ProjP{} _ = Masked False p`.
            let masked = if matches!(p, Pattern::ProjP(..)) {
                false
            } else {
                mask.at(i)
            };
            Masked::new(masked, p)
        })
        .collect();

    m.set_patterns(Rc::new(pats), |m| extract_term(m, nodes, body))
}

/// `stripCoCon`: blank out a coinductive constructor pattern.
///
/// ```haskell
/// stripCoCon = \case
///   ConP (ConHead c _ CoInductive _) _ _ -> return unusedVar
///   p -> return p
/// ```
///
/// `unusedVar` is a variable pattern with a de Bruijn index that matches
/// nothing, which is how upstream makes the pattern contribute no descent.
/// Here that is a `VarP` at [`u32::MAX`]: a real index can never reach it (the
/// context would have to have four billion entries), and `compare_var_var`'s
/// equality test therefore always fails, giving `Unknown`.
///
/// This is a *pre*-order traversal upstream (`preTraversePatternM`), so only
/// the outermost coinductive constructor is replaced; its subpatterns go with
/// it.
///
/// Bounded by [`MAX_PATTERN_DEPTH`], and the bound degrades to `unusedVar` —
/// the pattern that matches nothing.  That is the *same* direction as the
/// stripping itself, so running out of depth cannot leave a coinductive
/// constructor in place.
fn strip_co_con(tc: &Tc<'_>, p: &DeBruijnPattern) -> DeBruijnPattern {
    strip_co_con_at(tc, p, 0)
}

/// The pattern that matches nothing: upstream's `unusedVar`.
///
/// A `VarP` at [`u32::MAX`].  A real de Bruijn index can never reach it — the
/// context would need four billion entries — so [`compare_var_var`]'s equality
/// test always fails and the pattern contributes `Unknown`.
fn unused_var() -> DeBruijnPattern {
    Pattern::VarP(
        crate::syntax_internal::PatternInfoId(0),
        DBPatVar {
            name: agda_utils::intern("_"),
            index: u32::MAX,
        },
    )
}

fn strip_co_con_at(tc: &Tc<'_>, p: &DeBruijnPattern, depth: u32) -> DeBruijnPattern {
    if depth >= MAX_PATTERN_DEPTH {
        return unused_var();
    }
    match p {
        Pattern::ConP(c, _, _) if tc.st.terms.con_head(*c).inductive == Induction::CoInductive => {
            unused_var()
        }
        Pattern::ConP(c, i, ps) => Pattern::ConP(
            *c,
            i.clone(),
            ps.iter()
                .map(|q| {
                    let mut q2 = q.clone();
                    q2.thing.thing = strip_co_con_at(tc, &q.thing.thing, depth + 1);
                    q2
                })
                .collect(),
        ),
        Pattern::DefP(i, d, ps) => Pattern::DefP(
            *i,
            *d,
            ps.iter()
                .map(|q| {
                    let mut q2 = q.clone();
                    q2.thing.thing = strip_co_con_at(tc, &q.thing.thing, depth + 1);
                    q2
                })
                .collect(),
        ),
        other => other.clone(),
    }
}

/* -------------------------------------------------------------------------- */
/* extract                                                                    */
/* -------------------------------------------------------------------------- */

/// One unit of work for [`extract_term`]'s explicit stack.
///
/// The guardedness and the pattern-raise travel *with* the item rather than in
/// the environment, because they are the only two `TerEnv` fields the
/// `ExtractCalls` instances change and both are `Copy`.  That is what lets the
/// traversal be a loop: upstream's `terRaise`/`terSetGuarded` are scoped
/// wrappers around a recursive call, and a clause body is user-sized, so a
/// recursive traversal here is a stack overflow waiting for a large
/// development.  PORTING.md's ground rule, and `positivity::analysis` does the
/// same with its `Ctx`.
#[derive(Clone)]
struct Item {
    what: What,
    /// `terGuarded`.
    guarded: Order,
    /// `terPatternsRaise`.
    raise: u32,
}

#[derive(Clone, Copy)]
enum What {
    Term(TermId),
    Type(Type),
    Sort(SortId),
    Level(LevelId),
    Dom(crate::syntax_internal::DomId),
    Elim(Elim),
}

/// `extract` on a `Tele a`.
///
/// ```haskell
/// instance ExtractCalls a => ExtractCalls (Tele a) where
///   extract = \case
///     EmptyTel        -> mempty
///     ExtendTel a tel -> extract a <> extract tel
/// ```
///
/// The tail is an `Abs (Tele a)`, so `extract tel` goes through
/// `ExtractCalls (Abs a)`, which is `addContext x $ terRaise $ extract a`.
/// **Every entry therefore adds one to the raise**: entry `k`'s type lives
/// under the `k` entries before it, and comparing it against the patterns at
/// raise 0 would match the wrong variables.
fn extract_tele(m: &mut TerM<'_, '_>, nodes: &NodeMap, tel: &Telescope) -> Calls {
    let mut stack: Vec<Item> = Vec::new();
    let guarded = m.guarded();
    let base = m.env.patterns_raise;
    for (k, e) in tel.entries.iter().enumerate() {
        stack.push(Item {
            what: What::Dom(e.dom),
            guarded: guarded.clone(),
            raise: base + k as u32,
        });
    }
    run(m, nodes, stack)
}

/// `extract` on a `Term`.
fn extract_term(m: &mut TerM<'_, '_>, nodes: &NodeMap, t: TermId) -> Calls {
    let stack = vec![Item {
        what: What::Term(t),
        guarded: m.guarded(),
        raise: m.env.patterns_raise,
    }];
    run(m, nodes, stack)
}

/// The extraction loop.
fn run(m: &mut TerM<'_, '_>, nodes: &NodeMap, mut stack: Vec<Item>) -> Calls {
    let mut calls = Calls::default();
    // The arena is hash-consed, so a normal form that repeats a subterm is the
    // *same* id; without memoisation the traversal is exponential in the
    // sharing.  Keyed on the guardedness too, because the same subterm under a
    // different guardedness yields a different call matrix.
    let mut seen: BTreeSet<(u32, Order, u32)> = BTreeSet::new();

    while let Some(item) = stack.pop() {
        let Item { what, guarded, raise } = item;
        match what {
            What::Type(t) => {
                // `extract (El s t) = extract (s, t)`.
                stack.push(Item {
                    what: What::Sort(t.sort),
                    guarded: guarded.clone(),
                    raise,
                });
                stack.push(Item {
                    what: What::Term(t.term),
                    guarded: guarded.clone(),
                    raise,
                });
            }
            What::Dom(d) => {
                let dom: Dom = *m.tc.st.terms.dom(d);
                stack.push(Item {
                    what: What::Type(dom.as_type()),
                    guarded: guarded.clone(),
                    raise,
                });
            }
            What::Elim(e) => match e {
                // `extract Proj{} = return empty`.
                Elim::Proj(..) => {}
                Elim::Apply(_, t) => stack.push(Item {
                    what: What::Term(t),
                    guarded: guarded.clone(),
                    raise,
                }),
                // "TODO Andrea: conservative" — all three subterms.
                Elim::IApply(x, y, a) => {
                    for t in [x, y, a] {
                        stack.push(Item {
                            what: What::Term(t),
                            guarded: guarded.clone(),
                            raise,
                        });
                    }
                }
            },
            What::Level(l) => {
                // `extract (Max n as) = extract as`; `extract (Plus n l) = extract l`.
                let lv = m.tc.st.terms.level(l);
                let tier = Tier::of(l.raw());
                let atoms: Vec<TermId> = m
                    .tc
                    .st
                    .terms
                    .plus(tier, lv.plus)
                    .iter()
                    .map(|p| p.atom)
                    .collect();
                for a in atoms {
                    stack.push(Item {
                        what: What::Term(a),
                        guarded: guarded.clone(),
                        raise,
                    });
                }
            }
            What::Sort(s) => extract_sort(m, s, &guarded, raise, &mut stack),
            What::Term(t) => {
                if !seen.insert((t.raw(), guarded.clone(), raise)) {
                    continue;
                }
                extract_one_term(m, nodes, t, &guarded, raise, &mut stack, &mut calls);
            }
        }
    }
    calls
}

/// `instance ExtractCalls Sort`.
fn extract_sort(
    m: &mut TerM<'_, '_>,
    s: SortId,
    guarded: &Order,
    raise: u32,
    stack: &mut Vec<Item>,
) {
    // "Instantiate top-level MetaVar", for sorts — on the one path that asks
    // for it.
    //
    // Upstream's `ExtractCalls Term` opens with `instantiate t`; its
    // `ExtractCalls Sort` does not, because upstream's `MetaS` arm is
    // `return empty` and a solved meta and an unsolved one are both dropped.
    // This port records the unsolved case instead (rule 2), so it has to be
    // able to tell the two apart — and every sort in a stored telescope is a
    // `MetaS` link that the solver has long since filled in.  Without
    // following it, [`term_rec_tel`] reports `[UnsolvedMeta]` on every record
    // it looks at, which is why the call that reached it used to be a
    // [`TerM::probe`](super::monad::TerM::probe), and why twelve `Succeed`
    // cases (`IrrelevantApplication`, `Issue312`, `Issue443`, `UncurryMeta`, …)
    // go from exit 0 to exit 86 the moment `term_function` makes it run for
    // real.
    //
    // The direction of the fix is safe — following a solved link can only
    // *add* calls, and a genuinely unsolved meta still reaches the give-up
    // below — but it is gated all the same.  See
    // [`TerM::follow_solved_sorts`](super::monad::TerM) for the measurement
    // that decided that: globally it takes `test/Fail`'s exit-0 row from 1 to
    // 3, and the two extra are positivity gaps, not termination ones.
    let s = if m.follows_solved_sorts() {
        crate::reduce::instantiate_sort(m.tc, s).unwrap_or(s)
    } else {
        s
    };
    let tier = Tier::of(s.raw());
    match m.tc.st.terms.sort(s) {
        Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DummyS(_) => {}
        // `Univ _ t -> terUnguarded $ extract t` — no guarded levels.
        Sort::Univ(_, l) => stack.push(Item {
            what: What::Level(l),
            guarded: order::unknown(),
            raise,
        }),
        // `PiSort a s1 s2 -> extract (a, s1, s2)`.  `s2` is an `Abs Sort`, so
        // it goes through `ExtractCalls (Abs a)` and raises; `a` and `s1` do
        // not.  Same trap as [`extract_tele`].
        Sort::PiSort(d, s1, s2) => {
            stack.push(Item {
                what: What::Dom(d),
                guarded: guarded.clone(),
                raise,
            });
            stack.push(Item {
                what: What::Sort(s1),
                guarded: guarded.clone(),
                raise,
            });
            stack.push(Item {
                what: What::Sort(s2.body),
                guarded: guarded.clone(),
                raise: raise + u32::from(!s2.is_no_abs()),
            });
        }
        Sort::FunSort(a, b) => {
            for x in [a, b] {
                stack.push(Item {
                    what: What::Sort(x),
                    guarded: guarded.clone(),
                    raise,
                });
            }
        }
        Sort::UnivSort(a) => stack.push(Item {
            what: What::Sort(a),
            guarded: guarded.clone(),
            raise,
        }),
        // `MetaS x es -> return empty` and `DefS d es -> return empty`.
        //
        // Upstream really does drop both.  A `MetaS` is recorded all the same:
        // if it is uninstantiated its solution could hold a call, and dropping
        // that is the unsound direction (rule 2).  A `DefS` is a *postulated*
        // sort and has no clauses, so there is nothing to miss.
        Sort::MetaS(..) => {
            let _ = tier;
            m.give_up(Incompleteness::UnsolvedMeta("ExtractCalls Sort: MetaS"));
        }
        Sort::DefS(..) => {}
    }
}

/// `instance ExtractCalls Term`, one node.
fn extract_one_term(
    m: &mut TerM<'_, '_>,
    nodes: &NodeMap,
    t: TermId,
    guarded: &Order,
    raise: u32,
    stack: &mut Vec<Item>,
    calls: &mut Calls,
) {
    // "Instantiate top-level MetaVar."
    let t = match crate::reduce::instantiate(m.tc, t) {
        Ok(t) => t,
        Err(_) => {
            m.give_up(Incompleteness::UnsolvedMeta(
                "ExtractCalls Term: instantiate raised",
            ));
            return;
        }
    };
    let tier = Tier::of(t.raw());
    match m.tc.st.terms.term(t) {
        Term::Con(c, _, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            constructor(m, c, &es_v, guarded, raise, stack);
        }
        // `Def g es -> tryReduceNonRecursiveClause g es extract $ function g es`.
        //
        // `tryReduceNonRecursiveClause` is not ported.
        //
        // # The sentence that used to stand here was false
        //
        // It said: "It exists to make a call *disappear* by reducing it away
        // with a non-recursive clause, so skipping it leaves the call in the
        // graph: strictly more edges, strictly more rejection."  That is not
        // what it does.  Upstream is
        //
        // ```haskell
        // Def g es -> tryReduceNonRecursiveClause g es extract $ function g es
        // ```
        //
        // and the success continuation is `extract` **on the reduct**, not a
        // discard.  When the reduct mentions names the unreduced spine did
        // not, skipping the reduction loses those edges.
        //
        // `~/agda/test/Fail/Issue7751` is the witness, measured against `agda`
        // 2.9.0:
        //
        // ```agda
        // module M (X : Set) where
        //   data X' : Set where
        // Bad : Set
        // open M Bad
        // Bad = X'
        // ```
        //
        // Checking `Bad`'s clause reaches `Def X' []`.  `X'` is the copy
        // `open M Bad` made, it is in `Bad`'s mutual block, and its spine is
        // empty — so `function X' []` records `Bad → X'` and extracts nothing
        // else.  Upstream instead reduces `Def X' []` through the copy's
        // `dataClause` to `Def M.X' [Apply Bad]` and extracts *that*, which
        // yields `Bad → Bad`; its error names the call at the `Bad` inside the
        // module application, a position only the reduct contains.  This build
        // finds no such call, and rejects the file through `agda-cli`'s
        // `audit::acyclic` instead.
        //
        // So the missing edges are real, they are exactly the ones a module
        // application hides in its arguments, and what stands in for them is
        // the ledger `monad::signature::copy_def_` writes on a copy's clause:
        // a copy that joined an open mutual block is stamped `MaybeRecursive`,
        // and `audit::termination_ran` refuses to answer `Ran` over it.  Do
        // not restore the claim that skipping this is conservative.
        Term::Def(g, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            function(m, nodes, g, &es_v, guarded, raise, stack, calls);
        }
        // "Abstraction. Preserves guardedness."
        Term::Lam(_, b) => stack.push(Item {
            what: What::Term(b.body),
            guarded: guarded.clone(),
            // `extract (Abs x a) = addContext x $ terRaise $ extract a`;
            // `NoAbs` binds nothing and does not raise.
            raise: raise + u32::from(!b.is_no_abs()),
        }),
        // "Neutral term. Destroys guardedness."
        Term::Var(_, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            for e in es_v {
                stack.push(Item {
                    what: What::Elim(e),
                    guarded: order::unknown(),
                    raise,
                });
            }
        }
        Term::Pi(d, b) => {
            stack.push(Item {
                what: What::Dom(d),
                guarded: guarded.clone(),
                raise,
            });
            // `maskSizeLt` rewrites `Size< u` to `Size` before adding the
            // domain to the context; with sized types closed off at the policy
            // there is nothing for it to rewrite.
            stack.push(Item {
                what: What::Type(b.body),
                guarded: guarded.clone(),
                raise: raise + u32::from(!b.is_no_abs()),
            });
        }
        Term::Lit(_) => {}
        Term::Sort(s) => stack.push(Item {
            what: What::Sort(s),
            guarded: guarded.clone(),
            raise,
        }),
        // "Unsolved metas are not considered termination problems, there will
        // be a warning for them anyway."  `return empty`, as upstream.
        //
        // # This is the accepting direction, so here is the argument
        //
        // This arm used to record
        // `Incompleteness::UnsolvedMeta("ExtractCalls Term: MetaV")`, which
        // made the enclosing block `CannotDecide` and refused the module.
        // The header's rule 2 — a meta whose solution could hold the call
        // that decides the block must not be dropped — is the right rule, and
        // the reason it does not apply here is that **the meta has no
        // solution and can never acquire one**.  Three steps, each with the
        // code that carries it:
        //
        // 1. *It is unsolved now.*  This function opens with
        //    `crate::reduce::instantiate` (upstream's "Instantiate top-level
        //    MetaVar", `TermCheck.hs:1153`), which follows every solved link.
        //    A `MetaV` that survives it is an unsolved meta, not a solved one
        //    standing in front of a term.  That is the whole disanalogy with
        //    the sibling deviation in `ExtractCalls Sort`, which is about
        //    *solved* `MetaS` links and is gated on
        //    [`TerM::follow_solved_sorts`](super::monad::TerM) because
        //    following them is measured to cost `test/Fail` exit-0 rows.
        //    Here there is nothing behind the meta to drop.
        //
        // 2. *It stays unsolved.*  `rules::decl::check_mutual_block` runs
        //    `in_declaration` — whose last act is `freeze_metas`, upstream's
        //    `void $ freezeMetas $ MapS.keys $ openMetas metas` — and only
        //    then `mutual_checks`, which is what calls the termination
        //    checker.  So every meta this block created is `Frozen::Frozen`
        //    before extraction runs, and `meta_vars::assign_go` refuses a
        //    frozen meta.  The hole is still a hole when the module ends;
        //    there is no later solution for this arm to have missed.
        //
        // 3. *A module with a live meta is not certified.*  `agda-cli`'s
        //    `typecheck.rs` `solved_metas` — the `checkSolvedMetas` row of
        //    the `Ledger`, which is the sole gate on `Verdict::Checked` —
        //    refuses when any meta is not `InstV` or any interaction point is
        //    unsolved.  So "I dropped the calls inside a hole" cannot become
        //    "exit 0" *except* on the one branch that returns `Ran` with
        //    `open > 0`, namely `--allow-unsolved-metas`.  On that branch
        //    upstream accepts too, for the same reason and by the same
        //    mechanism (`conformWarningsToOption unsolvedWarnings` removes
        //    the three unsolved warnings and leaves `TerminationIssue_` in
        //    `errorWarnings`), so this is parity rather than leniency.
        //
        // Note what is *not* changed: the `MetaV` arm of `compare_term_inner`
        // below still answers `Unknown` and still records
        // `UnsolvedMeta("compareTerm: MetaV argument")`, where upstream is
        // deliberately optimistic (`Order.decr True`, issue #1281).  That arm
        // manufactures *evidence of descent* out of a meta; this one only
        // declines to invent a *call* that is not there.  The two are
        // opposite directions and only the second one is safe.
        //
        // Must-fail: `scripts/term-hole-oracle.sh`, ten cases, each carrying
        // `--allow-unsolved-metas` so that step 3 is out of the way and this
        // arm is what the verdict turns on.  `RejHoleLoop`, `RejHoleGrow`,
        // `RejHoleMutual` and `RejHoleInType` each end in a closed inhabitant
        // of the empty type.
        Term::MetaV(..) => {}
        Term::DontCare(v) => stack.push(Item {
            what: What::Term(v),
            guarded: guarded.clone(),
            raise,
        }),
        Term::Level(l) => stack.push(Item {
            what: What::Level(l),
            guarded: guarded.clone(),
            raise,
        }),
        Term::Dummy(..) => {}
    }
}

/// `constructor c ind args`.
fn constructor(
    m: &mut TerM<'_, '_>,
    c: ConHeadId,
    es: &[Elim],
    guarded: &Order,
    raise: u32,
    stack: &mut Vec<Item>,
) {
    let cutoff = m.cut_off();
    let head = m.tc.st.terms.con_head(c).clone();
    let cname = head.name;

    // "A higher constructor does not [preserve guardedness]" (issue #6108):
    // check for an `IApply` among the eliminations.
    let no_i_apply = es.iter().all(|e| e.is_proper_apply());

    // Which induction does this constructor count as?
    //
    // `♯` is guarding; a data constructor is not; an inductive record
    // constructor is not; a coinductive record constructor is guarding only if
    // its record is mutual with the current target.
    let ind = if m.env.sharp == Some(cname) {
        Induction::CoInductive
    } else if matches!(head.data_record, DataOrRecord::IsData) {
        Induction::Inductive
    } else {
        match record_constructor(m.tc, cname) {
            None => Induction::Inductive,
            Some((_, r)) => {
                if r.induction != Some(Induction::CoInductive) {
                    Induction::Inductive
                } else {
                    // `ifM (targetElem . fromMaybe __IMPOSSIBLE__ $ _recMutual def)`.
                    //
                    // `recMutual` is `None` until the positivity checker has
                    // run `setMutual`.  Upstream's `__IMPOSSIBLE__` says that
                    // cannot happen; here `None` means "no known mutual
                    // block", and the empty list makes `targetElem` false,
                    // i.e. *not* guarding — the conservative reading.
                    let mutual: Vec<QNameId> =
                        r.mutual.as_deref().unwrap_or_default().to_vec();
                    if m.target_elem(&mutual) {
                        Induction::CoInductive
                    } else {
                        Induction::Inductive
                    }
                }
            }
        }
    };

    for e in es {
        let Some(t) = e.is_apply() else { continue };
        // `mustAllApplyElims`: a constructor spine is only `Apply`/`IApply`.
        let g2 = match (no_i_apply, ind) {
            (true, Induction::Inductive) => guarded.clone(),
            (true, Induction::CoInductive) => order::times(cutoff, &order::lt(), guarded),
            (false, _) => order::unknown(),
        };
        stack.push(Item {
            what: What::Term(t),
            guarded: g2,
            raise,
        });
    }
}

/* -------------------------------------------------------------------------- */
/* function: the call itself                                                  */
/* -------------------------------------------------------------------------- */

/// `function g es0`: handle an application `g es`.
#[allow(clippy::too_many_arguments)]
fn function(
    m: &mut TerM<'_, '_>,
    nodes: &NodeMap,
    g: QNameId,
    es: &[Elim],
    guarded: &Order,
    raise: u32,
    stack: &mut Vec<Item>,
    calls: &mut Calls,
) {
    let cutoff = m.cut_off();

    // "If the function is a projection but not for a coinductive record, then
    // preserve guardedness for its principal argument."
    let is_proj = is_projection_but_not_coinductive(m.tc, g);

    // `guards = applyWhen isProj (guarded :<) unguards`: the principal
    // argument keeps the guardedness, every other argument loses it.
    let mut arg_ix = 0usize;
    for e in es {
        let Some(t) = e.is_apply() else { continue };
        let g2 = if is_proj && arg_ix == 0 {
            guarded.clone()
        } else {
            order::unknown()
        };
        arg_ix += 1;
        stack.push(Item {
            what: What::Term(t),
            guarded: g2,
            raise,
        });
    }

    // "call leads outside the mutual block and can be ignored"
    if !m.env.mutual.contains(&g) {
        return;
    }

    // `compareArgs es`.
    let (nrows, ncols, matrix) = compare_args(m, es, raise);

    // Issue #5823: calling a record type is guarding unless we are *checking*
    // a record type.
    let guarded2 = if record_data(m.tc, g).is_some() {
        match m.target() {
            Target::TargetRecord => guarded.clone(),
            _ => order::times(cutoff, guarded, &order::lt()),
        }
    } else if order::decreasing(guarded) {
        // "only a delayed definition can be guarded"
        order::le()
    } else {
        guarded.clone()
    };

    // `composeGuardedness guarded' matrix`: compose with the (0,0) corner.
    let matrix = compose_guardedness(cutoff, guarded2, matrix);

    // `makeCM ncols nrows matrix'`, i.e. `Matrix.fromLists (Size nrows ncols)`.
    let Ok(r) = sparse_matrix::Index::try_from(nrows) else {
        m.give_up(Incompleteness::Unported("a call with more arguments than an Index"));
        return;
    };
    let Ok(c) = sparse_matrix::Index::try_from(ncols) else {
        m.give_up(Incompleteness::Unported("a clause with more patterns than an Index"));
        return;
    };
    let cm = CallMatrix::new(Matrix::from_lists(sparse_matrix::Size::new(r, c), matrix));

    // Issue #8596: the source node is the caller's `(name, [projection])`, and
    // the target fans out to every callee mode with a comparable path.
    let src_path = clause_proj_path(m);
    let Some(src) = nodes.node(m.env.current, &src_path) else {
        // Upstream's `__IMPOSSIBLE__`.  Dropping the call here would remove an
        // edge from the graph, so it is recorded instead (rule 2).
        m.give_up(Incompleteness::Unported(
            "a clause whose copattern mode was not registered by buildNodeAndProjectionMaps",
        ));
        return;
    };
    let tgts = call_target_nodes(m, nodes, g, es);
    if tgts.is_empty() {
        m.give_up(Incompleteness::Unported(
            "a call whose target has no registered copattern mode",
        ));
        return;
    }

    let info: CallPath = vec![CallInfoData {
        target: g,
        range: m.tc.env.cold.range,
    }];
    for t in tgts {
        calls.insert(src, t, cm.clone(), info.clone());
    }
}

/// `clauseProjPath`: the leading copattern projection path of the clause being
/// checked, read off the patterns currently in scope.
fn clause_proj_path(m: &TerM<'_, '_>) -> Vec<QNameId> {
    let (pats, _) = m.patterns();
    pats.iter()
        .filter_map(|p| p.thing.is_proj())
        .map(|(_, d)| get_original_projection(m.tc, d))
        .collect()
}

/// `callTargetNodes g es`.
fn call_target_nodes(
    m: &TerM<'_, '_>,
    nodes: &NodeMap,
    g: QNameId,
    es: &[Elim],
) -> Vec<Node> {
    let given: Vec<QNameId> = es
        .iter()
        .filter_map(|e| e.is_proj())
        .map(|(_, d)| get_original_projection(m.tc, d))
        .collect();
    let known: Vec<Vec<QNameId>> = nodes
        .name_to_projs
        .get(&g)
        .cloned()
        .unwrap_or_else(|| vec![Vec::new()]);
    let comparable: Vec<&Vec<QNameId>> = known
        .iter()
        .filter(|p| NodeMap::comparable(&given, p))
        .collect();
    // "incomparable: conservatively connect to all"
    let leaves: Vec<&Vec<QNameId>> = if comparable.is_empty() {
        known.iter().collect()
    } else {
        comparable
    };
    leaves.into_iter().filter_map(|p| nodes.node(g, p)).collect()
}

/* -------------------------------------------------------------------------- */
/* compareArgs and friends                                                    */
/* -------------------------------------------------------------------------- */

/// `compareArgs es`: compare the call's eliminations against the clause's
/// patterns and build the call matrix's entries.
///
/// Returns `(nrows, ncols, matrix)` *after* `addGuardedness`, which is
/// `(|es| + 1, |pats| + 1, ...)`.
fn compare_args(
    m: &mut TerM<'_, '_>,
    es: &[Elim],
    raise: u32,
) -> (usize, usize, Vec<Vec<Order>>) {
    let cutoff = m.cut_off();
    let (pats, _) = m.patterns();

    let mut matrix: Vec<Vec<Order>> = Vec::with_capacity(es.len());
    for e in es {
        let mut row = Vec::with_capacity(pats.len());
        for p in pats.iter() {
            row.push(compare_elim(m, *e, p, raise));
        }
        matrix.push(row);
    }

    // "Count the number of coinductive projection(pattern)s in caller and
    // callee.  Only recursive coinductive projections are eligible (#1209)."
    let projs_caller = pats
        .iter()
        .filter_map(|p| p.thing.is_proj())
        .filter(|(_, d)| is_coinductive_projection(m.tc, *d))
        .count();
    let projs_callee = es
        .iter()
        .filter_map(|e| e.is_proj())
        .filter(|(_, d)| is_coinductive_projection(m.tc, *d))
        .count();

    let guardedness = order::decr(
        cutoff,
        true,
        projs_caller as i32 - projs_callee as i32,
    );
    add_guardedness(guardedness, es.len(), pats.len(), matrix)
}

/// `addGuardedness o (nrows, ncols, m)`: put the guardedness in the (0,0)
/// corner, growing the matrix by one row and one column.
fn add_guardedness(
    o: Order,
    nrows: usize,
    ncols: usize,
    m: Vec<Vec<Order>>,
) -> (usize, usize, Vec<Vec<Order>>) {
    let mut rows: Vec<Vec<Order>> = Vec::with_capacity(nrows + 1);
    let mut first = Vec::with_capacity(ncols + 1);
    first.push(o);
    first.extend(std::iter::repeat_n(order::unknown(), ncols));
    rows.push(first);
    for r in m {
        let mut nr = Vec::with_capacity(ncols + 1);
        nr.push(order::unknown());
        nr.extend(r);
        rows.push(nr);
    }
    (nrows + 1, ncols + 1, rows)
}

/// `composeGuardedness o ((corner : row) : rows)`.
///
/// Upstream's other arm is `__IMPOSSIBLE__`; here an empty matrix is returned
/// unchanged, which cannot arise because [`add_guardedness`] always puts a row
/// in front.
fn compose_guardedness(cutoff: CutOff, o: Order, mut m: Vec<Vec<Order>>) -> Vec<Vec<Order>> {
    if let Some(first) = m.first_mut() {
        if let Some(corner) = first.first_mut() {
            *corner = order::times(cutoff, &o, corner);
        }
    }
    m
}

/// `compareElim e dbpat`.
fn compare_elim(
    m: &mut TerM<'_, '_>,
    e: Elim,
    p: &Masked<DeBruijnPattern>,
    raise: u32,
) -> Order {
    match (e, &p.thing) {
        (Elim::Proj(_, d), Pattern::ProjP(_, d2)) => {
            let d = get_original_projection(m.tc, d);
            let d2 = get_original_projection(m.tc, *d2);
            compare_proj(m.tc, d, d2)
        }
        (Elim::Proj(..), _) => order::unknown(),
        (Elim::Apply(..) | Elim::IApply(..), Pattern::ProjP(..)) => order::unknown(),
        (Elim::Apply(_, t), _) | (Elim::IApply(_, _, t), _) => compare_term(m, t, p, raise),
    }
}

/// `compareProj d d'`.
///
/// "In dependent records, the types of later fields may depend on the values
/// of earlier fields ... Thus, earlier projections are considered 'smaller'
/// when comparing copattern spines."  Issues 906 and 942.
fn compare_proj(tc: &Tc<'_>, d: QNameId, d2: QNameId) -> Order {
    if d == d2 {
        return order::le();
    }
    let (Some(r), Some(r2)) = (record_of_field(tc, d), record_of_field(tc, d2)) else {
        return order::unknown();
    };
    if r != r2 {
        return order::unknown();
    }
    let Some(rec) = record_data(tc, r) else {
        return order::unknown();
    };
    let fs: Vec<QNameId> = rec.fields.iter().map(|f| f.thing).collect();
    let (Some(i), Some(i2)) = (
        fs.iter().position(|f| *f == d),
        fs.iter().position(|f| *f == d2),
    ) else {
        // Upstream's `__IMPOSSIBLE__`: a field of a record that is not in its
        // own field list.  `Unknown` is the sound answer to "I do not know
        // which is earlier".
        return order::unknown();
    };
    if i < i2 {
        order::lt()
    } else {
        // `i == i'` is upstream's `__IMPOSSIBLE__` (the names differ, so the
        // positions must); `i > i'` is `unknown`.  Both land here, and
        // `unknown` is right for both.
        order::unknown()
    }
}

/* -------------------------------------------------------------------------- */
/* compareTerm                                                                */
/* -------------------------------------------------------------------------- */

/// How deep [`compare_term`] may recurse before answering `Unknown`.
///
/// This is a *bound on recursion*, not a work budget, and it is deliberately
/// not a give-up site.  See the module header, rule 1: `Unknown` is a total,
/// sound answer for a comparison, so a comparison that runs out of depth has
/// found no evidence of descent, which is exactly what `Unknown` means.
///
/// The bound exists because [`compare_term_inner`] recurses over a *term*,
/// whose depth is user-controlled, and PORTING.md forbids unbounded recursion
/// on user-controlled depth.  With the bound, the recursion depth is a
/// constant, so a hand-written iterative traversal would buy nothing but
/// complexity.  256 is far past any real constructor nesting — the standard
/// library's deepest is under 20 — so it costs no completeness in practice.
const MAX_COMPARE_DEPTH: u32 = 256;

/// How deep the pattern-recursive helpers ([`strip_co_con`], [`sub_term`]) may
/// recurse.
///
/// Same argument as [`MAX_COMPARE_DEPTH`], with a different conservative
/// bottom: for a comparison it is `Unknown`, for a pattern rewrite it is
/// [`unused_var`], the pattern that matches nothing.  Both reject.
///
/// A pattern's depth is bounded by the nesting the user wrote in one
/// left-hand side, which is far shallower than a term's, but it is still
/// user-controlled and PORTING.md does not make exceptions for "shallow in
/// practice".
const MAX_PATTERN_DEPTH: u32 = 256;

/// `compareTerm t p`.
///
/// `reduceConPattern` (normalising the outermost constructor name of a
/// pattern) is not ported: it matters only for a re-exported constructor whose
/// `QName` differs from its canonical one, and failing to identify two names
/// makes the comparison *fail* rather than succeed.
fn compare_term(
    m: &mut TerM<'_, '_>,
    t: TermId,
    p: &Masked<DeBruijnPattern>,
    raise: u32,
) -> Order {
    compare_term_inner(m, t, p, raise, 0)
}

fn compare_term_inner(
    m: &mut TerM<'_, '_>,
    v: TermId,
    mp: &Masked<DeBruijnPattern>,
    raise: u32,
    depth: u32,
) -> Order {
    if depth >= MAX_COMPARE_DEPTH {
        return order::unknown();
    }
    let cutoff = m.cut_off();
    let masked = mp.mask;
    // `etaContract`: see the function's own docs for why this is here and not
    // in `function`, where upstream's comment says `instantiateFull` has
    // already done it.
    let v = eta_contract_head(m.tc, v);
    let tier = Tier::of(v.raw());
    let term = m.tc.st.terms.term(v);

    let fallback = |m: &mut TerM<'_, '_>| sub_term(m, cutoff, v, &mp.thing, raise);

    match term {
        // "we may drop all eliminations that are not coinductive projections"
        Term::Var(i, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            let all_ok = es_v.iter().all(|e| elim_not_coinductive(m.tc, *e));
            if all_ok {
                compare_var(m, i, mp, raise, depth)
            } else {
                fallback(m)
            }
        }
        Term::DontCare(t) => compare_term_inner(m, t, mp, raise, depth + 1),

        // Upstream is *optimistic* here: it assumes the meta will be
        // instantiated with the deepest variable in the pattern, which can
        // produce `Lt` — i.e. evidence of descent — out of thin air.
        //
        // This port answers `Unknown` instead, and records the meta.  The
        // optimism is only safe when `instantiateFull` has already run over
        // the call's arguments (upstream does that in `function`); this port
        // has no `instantiateFull`, so reproducing the optimism would be
        // manufacturing evidence.  Rejecting more is the required direction.
        Term::MetaV(..) => {
            // Upstream's `function` has `instantiateFull`'d the call's
            // arguments before this runs, so a meta that *has* a solution is
            // never seen here.  This port has no `instantiateFull`, and
            // following the top-level instantiation is the part of it this
            // comparison needs: the solution is precisely the term upstream
            // would have compared, so this is not the optimism described
            // above.  Without it, every with-abstraction whose with-expression
            // took an inserted hidden argument (`with nil`, where
            // `inferExprForWith` applies `nil {_A}`) gives up on its own
            // parent call even though `_A` is solved by the time the
            // termination checker runs.
            //
            // The recursion is bounded by `depth`; no `TermId` is compared for
            // identity, because after `instantiate` that would be allocation
            // identity rather than structure.
            match crate::reduce::instantiate(m.tc, v) {
                Ok(w) if !matches!(m.tc.st.terms.term(w), Term::MetaV(..)) => {
                    compare_term_inner(m, w, mp, raise, depth + 1)
                }
                _ => {
                    m.give_up(Incompleteness::UnsolvedMeta("compareTerm: MetaV argument"));
                    order::unknown()
                }
            }
        }

        // Successor on both sides cancels; size increase registers.  Both arms
        // need `terSizeSuc`, which is `None` in this port (sized types are
        // closed off at the policy), so neither fires and the general
        // constructor arms below take over.
        _ if masked => {
            // "In all cases that do not concern sizes, we cannot continue if
            // the pattern is masked."
            order::unknown()
        }

        Term::Lit(l) => match &mp.thing {
            Pattern::LitP(_, l2) if l == *l2 => order::le(),
            Pattern::LitP(..) => order::unknown(),
            _ => {
                // `constructorForm v`: a literal `suc n` becomes a real
                // constructor application, which the arms below can compare.
                let v2 = crate::monad::builtin::constructor_form(m.tc, v);
                if v2 == v || matches!(m.tc.st.terms.term(v2), Term::Lit(_)) {
                    order::unknown()
                } else {
                    compare_term_inner(m, v2, mp, raise, depth + 1)
                }
            }
        },

        Term::Con(c, _, es) => {
            let cname = con_name(m.tc, c);
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            let ts: Vec<TermId> = es_v.iter().filter_map(|e| e.is_apply()).collect();
            match &mp.thing {
                // "Andreas, 2011-04-19 give subterm priority over matrix order"
                Pattern::ConP(c2, _, ps)
                    if ps
                        .iter()
                        .any(|q| is_sub_term(m, cutoff, v, &q.thing.thing, raise)) =>
                {
                    let off = offset_from_constructor(m.tc, con_name(m.tc, *c2));
                    order::decr(cutoff, true, off)
                }
                Pattern::ConP(c2, _, ps) if cname == con_name(m.tc, *c2) => {
                    let ps: Vec<DeBruijnPattern> =
                        ps.iter().map(|q| q.thing.thing.clone()).collect();
                    compare_con_args(m, &ts, &ps, raise, depth)
                }
                _ if ts.is_empty() => order::le(),
                // "new case for counting constructors / projections; register
                // also increase"
                _ => {
                    let off = offset_from_constructor(m.tc, cname);
                    let os: Vec<Order> = ts
                        .iter()
                        .map(|t| compare_term_inner(m, *t, mp, raise, depth + 1))
                        .collect();
                    let inf = order::infimum(cutoff, os.iter()).unwrap_or_else(order::unknown);
                    order::increase(off, &inf)
                }
            }
        }
        _ => fallback(m),
    }
}

/// `etaContract`, for the one shape the termination checker needs: repeatedly
/// rewrite `λ x → h x` to `h`.
///
/// # Why the termination checker needs this at all
///
/// Upstream's `function` has a comment where an eta-contraction used to be:
///
/// > The eta-contraction that was here does not seem necessary to make
/// > structural order comparison not having to worry about eta. … However,
/// > eta-contraction is already performed by `instantiateFull`.
/// > See `test/Succeed/Issue2732-termination.agda`.
///
/// This port has no `instantiateFull`, so nothing was contracting, and
/// `test/Succeed/Issue2732-termination.agda` — whose header reads
/// "eta-contraction needed in termination checker" — was reported as a
/// `[TerminationIssue]`.  Its recursive call is
/// `test1 (node λ x → f x) (g a)` against the pattern `test1 (node f) (node g)`:
/// with the lambda left alone, `equal` fails, `sub_term` answers `Unknown`,
/// and a terminating program is rejected.  That is over-rejection of the worst
/// kind — a confident wrong verdict on a correct program, rather than an
/// honest "not implemented".
///
/// # Why contracting is sound rather than a loosening
///
/// Function eta is a definitional equality in Agda, unconditionally: `h` and
/// `λ x → h x` are the same term, so identifying them is not an approximation
/// in either direction.  It can only let the comparison *see* a descent that is
/// really there, which is the direction that matters here.
///
/// # The narrow shape, and why it is narrow
///
/// Only `Lam (Abs _ (h [Apply (Var 0)]))` with a spine of exactly one
/// elimination is contracted, to `h` with an empty spine.  A general
/// `etaContract` has to check that `Var 0` is free nowhere else in the body and
/// then *strengthen* what remains, which needs a substitution this module has
/// no business performing.  With a one-element spine there is nowhere else for
/// `Var 0` to occur and nothing to strengthen but the head, so the rewrite is a
/// decrement of a de Bruijn index.
///
/// Anything wider is left alone, which returns the checker to exactly the
/// behaviour it had before this function existed: conservative.
fn eta_contract_head(tc: &mut Tc<'_>, t: TermId) -> TermId {
    let mut t = t;
    // `λ x → λ y → h x y` needs two passes.  Bounded, because each pass strips
    // one binder and a term has finitely many.
    for _ in 0..MAX_COMPARE_DEPTH {
        let Some(t2) = eta_contract_step(tc, t) else {
            return t;
        };
        t = t2;
    }
    t
}

/// One rewrite of [`eta_contract_head`]; `None` if the term is not of the
/// shape.
fn eta_contract_step(tc: &mut Tc<'_>, t: TermId) -> Option<TermId> {
    let Term::Lam(_, b) = tc.st.terms.term(t) else {
        return None;
    };
    // A `NoAbs` binds nothing, so its body cannot mention `Var 0` and this is
    // not an eta redex in the first place.
    if b.is_no_abs() {
        return None;
    }
    let body = b.body;
    let btier = Tier::of(body.raw());
    let (head, es) = match tc.st.terms.term(body) {
        Term::Var(i, es) => (EtaHead::Var(i), es),
        Term::Def(f, es) => (EtaHead::Def(f), es),
        // A constructor is deliberately *not* contracted: `Con` is compared by
        // `compare_con_args`, which wants the spine, and a partially applied
        // constructor cannot be an eta redex anyway.
        _ => return None,
    };
    let es: Vec<Elim> = tc.st.terms.elims(btier, es).to_vec();
    // Exactly one elimination; see the doc comment for why not more.
    let [Elim::Apply(_, arg)] = es[..] else {
        return None;
    };
    // The argument must be the bound variable itself, unapplied.
    match tc.st.terms.term(arg) {
        Term::Var(0, e) if e == Elims::EMPTY => {}
        _ => return None,
    }
    Some(match head {
        // `λ x → f x` with `f` a variable: `f` is `Var (i)` under the binder,
        // so it is `Var (i - 1)` outside it.  `i == 0` would mean `λ x → x x`,
        // which is not an eta redex.
        EtaHead::Var(i) => {
            let j = i.checked_sub(1)?;
            tc.st.terms.var(Tier::Scratch, j, &[])
        }
        // A `Def` head has no de Bruijn index to strengthen.
        EtaHead::Def(f) => tc.st.terms.def(Tier::Scratch, f, &[]),
    })
}

enum EtaHead {
    Var(u32),
    Def(QNameId),
}

/// `elimNotCoinductive`: an elimination that is not a coinductive projection.
fn elim_not_coinductive(tc: &Tc<'_>, e: Elim) -> bool {
    match e.is_proj() {
        None => true,
        Some((_, d)) => !is_coinductive_projection(tc, d),
    }
}

/// `compareConArgs ts ps`.
fn compare_con_args(
    m: &mut TerM<'_, '_>,
    ts: &[TermId],
    ps: &[DeBruijnPattern],
    raise: u32,
    depth: u32,
) -> Order {
    let cutoff = m.cut_off();
    match ts.len().cmp(&ps.len()) {
        // "We may assume |ps| >= |ts|, otherwise c ps would be of functional
        // type which is impossible."  Upstream's `__IMPOSSIBLE__`.
        std::cmp::Ordering::Greater => order::unknown(),
        // Issue #6059: "doing anything smarter than @unknown@ here can lead to
        // non-termination."
        std::cmp::Ordering::Less => order::unknown(),
        std::cmp::Ordering::Equal => {
            let mut acc = order::le();
            for (t, p) in ts.iter().zip(ps.iter()) {
                let o = compare_term_inner(m, *t, &Masked::not_masked(p.clone()), raise, depth + 1);
                acc = order::times(cutoff, &acc, &o);
            }
            acc
        }
    }
}

/// `compareVar i p`: compare a term variable against a pattern.
fn compare_var(
    m: &mut TerM<'_, '_>,
    i: u32,
    mp: &Masked<DeBruijnPattern>,
    raise: u32,
    depth: u32,
) -> Order {
    if depth >= MAX_COMPARE_DEPTH {
        return order::unknown();
    }
    let cutoff = m.cut_off();
    let masked = mp.mask;
    match &mp.thing {
        Pattern::ProjP(..) | Pattern::LitP(..) | Pattern::DotP(..) => order::unknown(),
        Pattern::IApplyP(_, _, _, x) | Pattern::VarP(_, x) => {
            compare_var_var(i, &Masked::new(masked, *x), raise)
        }
        // `ConP s _ [p] | Just (conName s) == suc` needs `terSizeSuc`, which is
        // `None` here.
        Pattern::ConP(c, _, ps) => {
            if masked {
                return order::unknown();
            }
            let cname = con_name(m.tc, *c);
            // Issue: forced constructor arguments carry no information unless
            // `--forced-argument-recursion` is on.  That option does not reach
            // this crate; dropping the forced arguments is what Agda does by
            // *default* (the option defaults to on upstream — `pure ps` — but
            // keeping them can only find *more* descent, so dropping them is
            // the conservative choice and is what this port does).
            let forced = forced_args(m.tc, cname);
            let kept: Vec<DeBruijnPattern> = ps
                .iter()
                .enumerate()
                .filter(|(k, _)| !matches!(forced.get(*k), Some(IsForced::Forced)))
                .map(|(_, q)| q.thing.thing.clone())
                .collect();
            let off = offset_from_constructor(m.tc, cname);
            let os: Vec<Order> = kept
                .iter()
                .map(|q| compare_var(m, i, &Masked::not_masked(q.clone()), raise, depth + 1))
                .collect();
            let sup = order::supremum(cutoff, os.iter());
            order::set_usability(true, &order::decrease(off, &sup))
        }
        Pattern::DefP(_, c, ps) => {
            if masked {
                return order::unknown();
            }
            let off = offset_from_constructor(m.tc, *c);
            let ps: Vec<DeBruijnPattern> =
                ps.iter().map(|q| q.thing.thing.clone()).collect();
            let os: Vec<Order> = ps
                .iter()
                .map(|q| compare_var(m, i, &Masked::not_masked(q.clone()), raise, depth + 1))
                .collect();
            let sup = order::supremum(cutoff, os.iter());
            order::set_usability(true, &order::decrease(off, &sup))
        }
    }
}

/// `compareVarVar i x`: the term's variable against the pattern's.
///
/// # Deviation from the Haskell original
///
/// Upstream's `otherwise` branch consults `terUsableVars` and `isBounded`, both
/// of which are `SIZELT` machinery: without sized types `isBounded` is always
/// `BoundedNo` and the branch is `unknown`.  Sized types are closed off at
/// [`TerminationPolicy`], so the branch is written as `unknown` directly.
///
/// The `i == j` case with a *masked* pattern is likewise `unknown`: upstream
/// answers `le` there only when `j` is a size variable.
///
/// `raise` implements `terPatternsRaise` — see this subtree's `monad` module.
fn compare_var_var(i: u32, x: &Masked<DBPatVar>, raise: u32) -> Order {
    // `raise n p` matches `Var i` exactly when `p` matches `Var (i - n)`.
    // A term variable bound *inside* the raised region (i < n) is not a
    // pattern variable at all, so it cannot match.
    let Some(i) = i.checked_sub(raise) else {
        return order::unknown();
    };
    if i == x.thing.index && !x.mask {
        order::le()
    } else {
        order::unknown()
    }
}

/* -------------------------------------------------------------------------- */
/* subTerm                                                                    */
/* -------------------------------------------------------------------------- */

/// `subTerm t p`: the size difference between a term and a pattern.
///
/// Iterative, with an explicit stack: `properSubTerm` descends a `ConP`'s
/// subpatterns, which is user-controlled depth.
pub(super) fn sub_term(
    m: &mut TerM<'_, '_>,
    cutoff: CutOff,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
) -> Order {
    sub_term_at(m, cutoff, t, p, raise, 0)
}

fn sub_term_at(
    m: &mut TerM<'_, '_>,
    cutoff: CutOff,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
    depth: u32,
) -> Order {
    if depth >= MAX_PATTERN_DEPTH {
        return order::unknown();
    }
    if equal_term_pattern(m, t, p, raise) {
        return order::le();
    }
    // `properSubTerm t (ConP _ _ ps) = setUsability True $ decrease 1 $
    // supremum $ map (subTerm t) ps`; everything else is `unknown`.
    let Pattern::ConP(_, _, ps) = p else {
        return order::unknown();
    };
    let ps: Vec<DeBruijnPattern> = ps.iter().map(|q| q.thing.thing.clone()).collect();
    let os: Vec<Order> = ps
        .iter()
        .map(|q| sub_term_at(m, cutoff, t, q, raise, depth + 1))
        .collect();
    let sup = order::supremum(cutoff, os.iter());
    order::set_usability(true, &order::decrease(1, &sup))
}

/// `isSubTerm t p = nonIncreasing $ subTerm t p`.
fn is_sub_term(
    m: &mut TerM<'_, '_>,
    cutoff: CutOff,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
) -> bool {
    order::non_increasing(&sub_term(m, cutoff, t, p, raise))
}

/// `subTerm`'s `equal`: is this term *syntactically* this pattern?
///
/// Upstream's comment: "Checking for identity here is very fragile.  However,
/// we cannot do much more, as we are not allowed to normalize t (it might
/// diverge, and we are just in the process of termination checking)."
///
/// Iterative, over pairs.  The `DotP` case is where this port's decision not
/// to raise patterns shows: upstream compares `t` against the *raised* `t'`,
/// which would mean allocating a raised term here.  Answering `false` sends
/// `sub_term` to `proper_sub_term`, which is `Unknown` for a `DotP` — below
/// the `Le` the raised comparison could have produced, so it can only reject.
fn equal_term_pattern(
    m: &mut TerM<'_, '_>,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
) -> bool {
    let mut stack: Vec<(TermId, DeBruijnPattern)> = vec![(t, p.clone())];
    while let Some((t, p)) = stack.pop() {
        // Eta-contract here too, not only at `compare_term_inner`'s entry:
        // this loop descends into a constructor's *arguments*, and
        // `test/Succeed/Issue2732-termination.agda`'s redex is exactly there —
        // `node (λ x → f x)` against `node f`.  Without it the identity test
        // fails on a term that is definitionally the pattern.
        let t = eta_contract_head(m.tc, t);
        let tier = Tier::of(t.raw());
        match (m.tc.st.terms.term(t), &p) {
            (Term::Con(c, _, es), Pattern::ConP(c2, _, ps)) => {
                if con_name(m.tc, c) != con_name(m.tc, *c2) {
                    return false;
                }
                let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
                let ts: Vec<TermId> = es_v.iter().filter_map(|e| e.is_apply()).collect();
                if ts.len() != ps.len() {
                    return false;
                }
                for (t2, q) in ts.into_iter().zip(ps.iter()) {
                    stack.push((t2, q.thing.thing.clone()));
                }
            }
            (Term::Var(i, es), Pattern::VarP(_, x)) => {
                // `equal (Var i []) (VarP _ x) = i == dbPatVarIndex x`.
                if es != Elims::EMPTY {
                    return false;
                }
                if i.checked_sub(raise) != Some(x.index) {
                    return false;
                }
            }
            (Term::Lit(l), Pattern::LitP(_, l2)) => {
                if l != *l2 {
                    return false;
                }
            }
            // `equal t (DotP _ t') = t == t'`; see the doc comment.
            (_, Pattern::DotP(_, t2)) => {
                if raise != 0 || t != *t2 {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests;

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
//! There is no depth budget on them: upstream has none, and a bound of this
//! port's that answered `Unknown` turned into `[TerminationIssue]` where agda
//! accepts.  Their recursion over user-sized terms and patterns grows the
//! stack on demand (`agda_utils::stack::ensure_sufficient_stack`).  Where a
//! bound of ours remains (the `tryReduceNonRecursiveClause` fuel) it records
//! [`Incompleteness::Budget`], which refuses a failure it may have caused.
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
//! `scripts/term-hole-oracle.sh`.  The *sort* case (`ExtractCalls Sort`'s
//! `MetaS` arm) is **not** an exception: [`extract_sort`] follows solved
//! links and still gives up on an open sort meta; the arm says why.
//!
//! The meta arm of [`compare_term`] is **not** covered by this exception and
//! still records: there, upstream manufactures evidence of descent out of a
//! meta (`Order.decr True`, issue #1281), and inventing evidence is the
//! unsound direction where declining to invent a call is not.  The arm does
//! compute upstream's optimistic order, but only so that the errors it leaves
//! are errors agda also reports; the record keeps a block that would
//! terminate *because of* that order at `CannotDecide`.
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
/// per call to print nothing.  The range is
/// kept, because that is what a golden's error position needs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CallInfoData {
    /// `callInfoTarget`.
    pub target: QNameId,
    /// The range of the call.
    pub range: RangeId,
    /// `callInfoCall`, when the call graph is extracted to print a
    /// `TerminationIssue`: 1 + its index in
    /// [`PrintSites::term_calls`](crate::monad::state::PrintSites::term_calls).
    /// 0 on every other run.
    pub call: u32,
}

/// `callInfoCall`'s closure, `buildClosure $ Def g (dropWhileEnd
/// ((Inserted ==) . getOrigin) es0)` (`TermCheck.hs:985`), as far as
/// printing it reads: recorded only while the call graph of a block that
/// failed is extracted again to print its `TerminationIssue`
/// (`rules::decl::check_termination`).
#[derive(Clone, Debug)]
pub struct TermCallRecord {
    /// The callee.
    pub target: QNameId,
    /// The call, promoted.
    pub term: TermId,
    /// The clause telescope the call's variables live in, its domains
    /// promoted (upstream's `addContext tel` in `termClause`).
    pub tel: Telescope,
    /// Binders gone under since (`terRaise`).
    pub raise: u32,
    /// Those binders, outermost first: the names `addContext x` adds
    /// (`ExtractCalls (Abs a)`), each with its domain (promoted) where
    /// upstream adds one (`Pi`, a telescope entry) and `None` where it adds
    /// a dummy (a lambda).  The call is printed under the clause telescope
    /// and these, when there are `raise` of them.
    pub binders: Vec<(agda_utils::Symbol, Option<crate::syntax_internal::DomId>)>,
    /// The clause's range: where the call was written.
    pub clause_range: agda_syntax::position::Range,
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
    /// One of this port's own bounds (a depth or fuel limit upstream does not
    /// have) was reached, or the reducer refused, and the conservative answer
    /// was given in its place: `Unknown`, a call left unreduced, a dot pattern
    /// kept, a pattern blanked.
    ///
    /// The odd one out: this does **not** mean calls are missing.  Each of
    /// those answers only *loses* descent, so a `Terminates` is still sound
    /// and stands.  What it cannot support is a failure: the counterexample
    /// may be the bound's, not upstream's, and reporting it would be
    /// `[TerminationIssue]` (exit 42) where agda may accept.  So
    /// [`term_mutual`] refuses when a block with one of these fails, and
    /// ignores it when the block terminates.
    Budget(&'static str),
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
    ///   `Rules/Builtin/Coinduction.hs`, which is **not ported** and is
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
            // coinduction checked at all"; a flag cannot re-enable a
            // subsystem the policy has off, so the two conjoin.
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
        let v = Vec::new();
        // `--without-K` is **not** here any more: `setResultMask` and
        // `argumentMasksForPath` are ported in [`masks`], and every shape that
        // module cannot work out masks rather than guesses.  See its header
        // for the direction argument, and [`TerminationPolicy::without_k`].
        // `--sized-types` is **not** here any more: `terSizeSuc`
        // (`sizeSucName`), `terSetSizeDepth`, `withUsableVars` and
        // `compareVarVar`'s `isBounded` are ported (`compare_var_var`,
        // `usable_size_vars`, `size_depth_of`).
        let _ = self.sized_types;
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
    // `Just Projection{ projProper = Just{}, projFromType = t } ->
    //    isInductiveRecord (unArg t); _ -> return False`
    // (`Termination/Monad.hs:441`): a projection-*like* function is never
    // treated as a projection here, whatever its principal argument's type.
    // (This arm used to answer `true` for one whose `projFromType` was not a
    // record -- unreachable while nothing was projection-like, and more
    // permissive than upstream, since `true` preserves guardedness through
    // the call.)
    if p.orig.is_none() {
        return false;
    }
    match record_data(tc, p.from_type) {
        Some(r) => r.induction != Some(Induction::CoInductive),
        None => false,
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
    match tc.st.terms.view(core.term) {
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

/// `isCoinductiveProjection True q` (`Termination/Monad.hs:459-499`): `♭`,
/// or a proper projection of a coinductive record whose type, past the
/// record parameters and the record argument, mentions a member of the
/// record's mutual block ("Check whether a projection belongs to a
/// coinductive record and is actually recursive": `Stream.head` is not).
fn is_recursive_coinductive_projection(tc: &mut Tc<'_>, q: QNameId) -> bool {
    let flat = crate::monad::builtin::get_builtin_name(tc, agda_syntax::builtin::BuiltinId::BuiltinFlat);
    if flat == Some(q) {
        return true;
    }
    let Some(p) = projection_of(tc, q) else {
        return false;
    };
    if p.orig.is_none() {
        return false;
    }
    let Some(r) = record_data(tc, p.from_type) else {
        return false;
    };
    if r.induction != Some(Induction::CoInductive) {
        return false;
    }
    // `notSafeRecRecursive = maybe True null . _recMutual`.
    let mutual: rec_check::MutualNames = match &r.mutual {
        Some(m) if !m.is_empty() => m.iter().copied().collect(),
        _ => return false,
    };
    let Some(ty) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get()) else {
        return false;
    };
    // `TelV tel core = telView' (defType pdef)`; `(pars, tel') = splitAt n`.
    let (tel, core) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    let n = (p.index as usize).min(tel.entries.len());
    let rest = Telescope { entries: tel.entries[n..].to_vec() };
    let a = rec_check::any_defs_tele(tc, &mutual, &rest);
    let b = rec_check::any_defs_type(tc, &mutual, core);
    let nonempty = |m: &rec_check::Mentions| match m {
        rec_check::Mentions::These(s) => !s.is_empty(),
        // "Could not see far enough".  Here a mention *licenses* guardedness,
        // so not knowing counts as no mention: the rejecting answer.
        rec_check::Mentions::Everything => false,
    };
    nonempty(&a) || nonempty(&b)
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
    //
    // Upstream writes nothing here: every member keeps the `funTerminates =
    // Nothing` / `recTerminates = Nothing` it was created with, so the reducer
    // treats it as unconfirmed rather than as terminating or not.  This port
    // writes nothing to those fields either; what it records is that the
    // exit was taken — [`mark_termination_cancelled`] on the functions and
    // `RecordData::termination_off` on the records, both serialised — so
    // that `agda-cli`'s audit can report the row as cancelled by the option
    // instead of either refusing the module or reading `None` as a pass.
    if !policy.enabled {
        let all_names: Vec<QNameId> = tc.st.mutual_block(block).iter().copied().collect();
        for q in all_names {
            mark_termination_cancelled(tc, q);
            if record_data(tc, q).is_some() {
                if let Some(did) = tc.st.def_id(q) {
                    tc.st.patch_defn(did, DefnPatch::RecTerminationOff(true));
                }
            }
        }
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
                mark_termination_cancelled(tc, q);
            }
            return BlockVerdict::NotChecked;
        }
        TerminationCheckMode::SkipAsNonTerminating => {
            // `forM_ allNames $ \q -> setTerminates q $ Just False`
            for &q in &all_names {
                set_terminates(tc, q, Some(false));
                mark_termination_cancelled(tc, q);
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
            // `sharp <- fmap nameOfSharp <$> coinductionKit` (`Termination/Monad.hs:246`).
            sharp: crate::monad::builtin::coinduction_kit(tc).map(|k| k.sharp),
            // `suc <- sizeSucName` (`Termination/Monad.hs:243`).
            size_suc: crate::sized_types::size_suc_name(tc),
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
        debug_calls(tc, &nodes, &calls);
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
                if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
                    let ns: Vec<String> =
                        scc.iter().map(|q| tc.st.terms.qname(*q).to_string()).collect();
                    let ps: Vec<String> =
                        path.iter().map(|c| tc.st.terms.qname(c.target).to_string()).collect();
                    eprintln!("TERMDEBUG fails: {ns:?} path {ps:?} gh {gh:?}");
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
    //
    // `Incompleteness::Budget` is the reverse: it loses descent, never calls,
    // so it outranks a *failure* and is ignored by a success.
    let budget = incomplete.iter().any(|i| matches!(i, Incompleteness::Budget(_)));
    let gaps = incomplete.iter().any(|i| !matches!(i, Incompleteness::Budget(_)));
    if budget && !errors.is_empty() {
        if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
            eprintln!("TERMDEBUG budget: {incomplete:?}");
        }
        return BlockVerdict::CannotDecide(Undecided::CallMatrixNotComputable, incomplete);
    }
    if gaps && errors.is_empty() {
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
        // Without the `Budget` entries, which do not bear on this refusal (and
        // would hide an `UnsolvedMeta`-only list from `check_termination_`).
        incomplete.retain(|i| !matches!(i, Incompleteness::Budget(_)));
        return BlockVerdict::CannotDecide(Undecided::CallMatrixNotComputable, incomplete);
    }

    if errors.is_empty() {
        BlockVerdict::Terminates
    } else {
        if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
            for e in &errors {
                let fs: Vec<String> = e
                    .functions
                    .iter()
                    .map(|q| format!("{}", tc.st.terms.qname(*q)))
                    .collect();
                let cs: Vec<String> = e
                    .calls
                    .iter()
                    .map(|c| format!("{}", tc.st.terms.qname(c.target)))
                    .collect();
                eprintln!("TERMDEBUG error: functions {fs:?} calls {cs:?}");
            }
        }
        BlockVerdict::TerminatesNot(errors)
    }
}

/// Stamp [`crate::monad::state::FunctionFlags::TERMINATION_CANCELLED`] on a
/// function whose block a pragma — or `--no-termination-check` — took off the
/// table.
///
/// Not an upstream operation (see the flag's doc): the two skip arms above are
/// upstream's, and this records *that they were taken*, because
/// `setTerminates` alone cannot — a real run writes `Just True`/`Just False`
/// too.  Only a `Defn::Function` is stamped: a record's `recTerminates` is
/// already `is_some` after either arm, which is all the audit reads of one, and
/// no other definition carries a termination obligation.
fn mark_termination_cancelled(tc: &mut Tc<'_>, q: QNameId) {
    let Some(did) = tc.st.def_id(q) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    if let Defn::Function(_) = def.the_def {
        tc.st.patch_defn(did, DefnPatch::FunTerminationCancelled(true));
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
/// `reportCalls`, roughly, under `RAGDA_TERM_DEBUG`: every extracted call
/// before completion, as `caller -> callee` and its call matrix (rows are
/// the callee's arguments, columns the caller's patterns, as upstream's
/// `-v term:20` "kept call" lines print them).
fn debug_calls(tc: &Tc<'_>, nodes: &NodeMap, calls: &Calls) {
    if std::env::var_os("RAGDA_TERM_DEBUG").is_none() {
        return;
    }
    let name = |n: Node| {
        nodes
            .name(n)
            .map_or_else(|| format!("#{n}"), |q| format!("{}", tc.st.terms.qname(q)))
    };
    for (s, t, cms) in calls.calls() {
        for cm in cms.as_slice() {
            eprintln!(
                "TERMDEBUG call {} -> {}\n{}",
                name(s),
                name(t),
                cm.aug_call_matrix.mat
            );
        }
    }
}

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
    // `inConcreteOrAbstractMode name`.
    match tc.st.def_id(name) {
        Some(did) => crate::opacity::in_concrete_or_abstract_mode(tc, did, |tc| {
            term_function_(tc, policy, nodes, scc, names_scc, name, incomplete, errors)
        }),
        None => term_function_(tc, policy, nodes, scc, names_scc, name, incomplete, errors),
    }
}

#[allow(clippy::too_many_arguments)]
fn term_function_(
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
        sharp: crate::monad::builtin::coinduction_kit(tc).map(|k| k.sharp),
        size_suc: crate::sized_types::size_suc_name(tc),
        ..TerEnv::new(name, policy.cut_off)
    };

    // The `trampolineM` over `(todo, done, calls)`.  Iterative, and bounded:
    // `done` only grows and `todo` is always a subset of `scc \ done`, so there
    // are at most `|scc|` rounds.  A `while` rather than recursion,
    // because an SCC is user-sized.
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
    debug_calls(tc, nodes, &calls);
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
/// `termDef name = terSetCurrent name $ inConcreteOrAbstractMode name \ def -> …`
/// (`Termination/TermCheck.hs:486`): the reductions call extraction does see
/// through exactly what `name`'s own body may.
fn term_def(m: &mut TerM<'_, '_>, nodes: &NodeMap, name: QNameId) -> Calls {
    let saved = m.tc.env.clone();
    if let Some(def) = m.tc.st.def_id(name).and_then(|i| m.tc.st.definition(i)) {
        crate::opacity::red_env_for_def(&m.tc.env, def).restore(&mut m.tc.env);
    }
    let r = term_def_(m, nodes, name);
    m.tc.env = saved;
    r
}

fn term_def_(m: &mut TerM<'_, '_>, nodes: &NodeMap, name: QNameId) -> Calls {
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
    // A record's stored telescope is full of `MetaS` links the solver has
    // already filled in; [`extract_sort`] follows them.
    // `addContext pars $ … terSetSizeDepth pars`.
    let pars = Telescope {
        entries: tel.entries[..n_pars].to_vec(),
    };
    let depth = size_depth_of(m.tc, &pars);
    let pars = Rc::new(pars);
    m.local(
        |e| {
            e.pattern_tel = pars;
            e.size_depth = depth;
        },
        |m| m.set_patterns(Rc::new(ps), |m| extract_tele(m, nodes, &fields)),
    )
}

/* -------------------------------------------------------------------------- */
/* termClause                                                                 */
/* -------------------------------------------------------------------------- */

/// `termClause clause`: extract the recursive calls of one clause.
///
/// # What is not done, and which direction each omission goes
///
/// * **`etaExpandClause`** (`TypeChecking/Functions.hs:40`) is ported:
///   [`eta_expand_clause`].  It used to be described here as inserting
///   copattern projections, and its absence as costing only guardedness.
///   It does something else: it extends a clause whose type is still a
///   function type with variable patterns for the remaining arguments and
///   applies the body to them, so `f = g 0` at `f : Nat → T` is checked as
///   `f x xs = g 0 x xs`.  Without it the call `g 0` had *no* column for
///   `x`, and a descent through `x` was invisible (`Succeed/Issue2376`).
/// * **`parseDotP`** (`termToPattern`, which reinterprets a dot pattern's term
///   as a pattern) is ported: [`parse_dot_p`].  It became necessary when the
///   unifier's `chooseFlex` started solving a constructor's *forced* variable
///   rather than the user's (upstream's order): the user's variable stays a
///   variable and the constructor's argument becomes a dot of it, so the
///   structural descent through that constructor is visible only once the dot
///   is parsed back (`Succeed/TerminationInductionInduction`).  Its #8699
///   guards — no descent under `DontCare`, an irrelevant argument, or a HIT
///   constructor — are ported with it; see [`term_to_pattern`].
/// * **`stripCoCon`** (blanking coinductive constructor patterns) *is*
///   ported, and must be: leaving a coinductive constructor in place would
///   find descent through it, which is the accepting direction.
/// * **`--without-K` argument masking** is applied here, from the masks
///   [`build_node_map`] precomputed per `(name, [projection])` pair; see
///   [`masks`] for what is and is not computed, and which direction each gap
///   errs in.
fn term_clause(m: &mut TerM<'_, '_>, nodes: &NodeMap, cl: &Clause) -> Calls {
    // `Clause{ clauseTel = tel, namedClausePats = ps, clauseBody = body }
    //    <- snd <$> etaExpandClause clause`.
    let expanded = eta_expand_clause(m.tc, cl);
    let cl: &Clause = &expanded;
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
            // `ps <- postTraversePatternM parseDotP ps` comes before
            // `stripCoCon`, as upstream orders them.
            let p = parse_dot_p(m, &cl.tel, &p.thing.thing);
            let p = strip_co_con(m, &p);
            // `mask p@ProjP{} _ = Masked False p`.
            let masked = if matches!(p, Pattern::ProjP(..)) {
                false
            } else {
                mask.at(i)
            };
            Masked::new(masked, p)
        })
        .collect();

    if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
        eprintln!(
            "TERMDEBUG clause of {}: {:?}",
            m.tc.st.terms.qname(m.env.current),
            pats
        );
    }
    // `addContext tel $ … terSetPatterns mdbpats $ terSetSizeDepth tel $
    // extract v` (`TermCheck.hs:750-761`).
    let depth = size_depth_of(m.tc, &cl.tel);
    let tel = Rc::new(cl.tel.clone());
    let clause_range = cl.full_range.clone();
    m.local(
        |e| {
            e.pattern_tel = tel;
            e.size_depth = depth;
            e.clause_range = clause_range;
        },
        |m| m.set_patterns(Rc::new(pats), |m| extract_term(m, nodes, body)),
    )
}

/// `terSetSizeDepth doms` (`Termination/Monad.hs:672`): the number of domains
/// whose type is a size type or an unsolved meta.  "TODO: more precise
/// analysis, constructing a tree of relations between size variables."
fn size_depth_of(tc: &mut Tc<'_>, tel: &Telescope) -> i32 {
    if !crate::sized_types::sized_types_option(tc) {
        // Off `--sized-types` this stays 0, as it always has here: upstream
        // would still count unsolved-meta domains, and a smaller depth only
        // shrinks the optimistic order of the `MetaV` arm (see there), which
        // can add an error agda does not report but never remove one.
        return 0;
    }
    let mut n = 0;
    for e in &tel.entries {
        let t = tc.st.terms.dom(e.dom).value;
        let Ok(r) = crate::reduce::reduce(tc, t) else { continue };
        if crate::sized_types::is_size_type_term(tc, r).is_some()
            || matches!(tc.st.terms.view(r), Term::MetaV(..))
        {
            n += 1;
        }
    }
    n
}

/// `etaExpandClause` (`TypeChecking/Functions.hs:40`): a clause whose
/// right-hand side still has function type gets one more variable pattern per
/// argument, and its body is applied to them.
///
/// ```haskell
/// TelV tel0 t' <- addContext ctel $ telView $ unArg t
/// let ctel' = telFromList $! telToList ctel ++! ltel
///     ps'   = raise n ps ++! teleNamedArgs tel
///     body' = raise n body `apply` teleArgs tel
/// ```
///
/// with `useNames (peekLambdas body)` ([`use_names`]): the new variables
/// take the names of the body's leading lambdas, and those not matched by
/// one are `Inserted`, which `callInfoCall`'s `dropWhileEnd` drops when the
/// call is printed (the verdict does not read either).  This is what makes
/// `f = g 0` at type `Nat → T` the clause `f x = g 0 x`, so that a call `g … x`
/// can be compared with `f`'s pattern `x` (`Succeed/Issue2376`).  A clause
/// with no body or no recorded type is unchanged, as upstream; so is any
/// clause whose expansion cannot be computed here (an error while reducing
/// its type), which keeps the unexpanded clause's fewer columns -- less
/// descent, the rejecting direction.
fn eta_expand_clause(tc: &mut Tc<'_>, cl: &Clause) -> Clause {
    let (Some(body), Some(t)) = (cl.body, cl.ty.as_ref()) else {
        return cl.clone();
    };
    let t = t.thing;
    let Ok((tel0, t2)) =
        tc.add_context_tele(&cl.tel, |tc| crate::telescope::tele_view_up_to_m(tc, usize::MAX, t))
    else {
        return cl.clone();
    };
    let n = tel0.len() as u32;
    if n == 0 {
        return cl.clone();
    }
    let tel0 = use_names(tc, body, tel0);
    let mut ps = Vec::with_capacity(cl.named_pats.len() + tel0.len());
    for p in cl.named_pats.iter() {
        let mut q = p.clone();
        match crate::rules::lhs::unify::raise_pattern(tc, n, q.thing.thing.clone()) {
            Ok(r) => q.thing.thing = r,
            Err(_) => return cl.clone(),
        }
        ps.push(q);
    }
    ps.extend(crate::rules::lhs::unify::tele_patterns(tc, &tel0));
    let body1 = crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, n, body);
    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel0);
    let body2 = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, body1, &args);
    let mut tel = cl.tel.clone();
    tel.entries.extend(tel0.entries.iter().copied());
    let mut out = cl.clone();
    out.tel = tel;
    out.named_pats = ps.into_boxed_slice();
    out.body = Some(body2);
    if let Some(ty) = out.ty.as_mut() {
        ty.thing = t2;
    }
    out
}

/// `etaExpandClause`'s `useNames xs $! telToList tel0` with `xs =
/// peekLambdas body` (`TypeChecking/Functions.hs:50, 72-91`):
///
/// ```haskell
/// peekLambdas v = case v of
///   Lam info b -> (Arg info (absName b) :) $! peekLambdas (unAbs b)
///   _ -> []
///
/// useNames []     tel       = map (setOrigin Inserted) tel
/// useNames (_:_)  []        = []
/// useNames (x:xs) (dom:tel)
///   | sameHiding x dom = fmap (first $ const $ unArg x) dom : useNames xs tel
///   | otherwise        = setOrigin Inserted dom : useNames (x:xs) tel
/// ```
fn use_names(tc: &mut Tc<'_>, body: TermId, tel0: Telescope) -> Telescope {
    use agda_syntax::common::same_hiding;
    let mut xs = Vec::new();
    let mut v = body;
    while let Term::Lam(info, b) = tc.st.terms.view(v) {
        xs.push((tc.st.terms.arg_info(info).clone(), b.name));
        v = b.body;
    }
    let mut out = Telescope::empty();
    let mut xs = xs.into_iter().peekable();
    for e in tel0.entries.iter() {
        let dom = tc.st.terms.dom(e.dom).clone();
        let info = tc.st.terms.arg_info(dom.info).clone();
        match xs.peek() {
            Some((xi, name)) if same_hiding(&xi.hiding, &info.hiding) => {
                out.entries.push(crate::syntax_internal::TeleEntry { name: *name, dom: e.dom });
                xs.next();
            }
            _ => {
                let mut info2 = info;
                info2.origin = agda_syntax::common::Origin::Inserted;
                let id = tc.st.terms.intern_arg_info(info2);
                let d = tc.st.terms.alloc_dom(Tier::Scratch, crate::syntax_internal::Dom { info: id, ..dom });
                out.entries.push(crate::syntax_internal::TeleEntry { name: e.name, dom: d });
            }
        }
    }
    out
}

/// `postTraversePatternM parseDotP`: every dot pattern in `p` read as a
/// pattern, as far as possible.
///
/// ```haskell
/// parseDotP = \case
///   DotP o t -> termToPattern t
///   p        -> return p
/// ```
///
/// Clause patterns nest as deep as the source writes them, so the recursion
/// grows its stack on demand.  An error raised while reducing a dot term
/// leaves the dot pattern a dot pattern — less descent, so the rejecting
/// direction — and upstream would have propagated it, so it is recorded as
/// [`Incompleteness::Budget`]: a failure it may have caused is refused.
fn parse_dot_p(m: &mut TerM<'_, '_>, tel: &Telescope, p: &DeBruijnPattern) -> DeBruijnPattern {
    agda_utils::stack::ensure_sufficient_stack(|| parse_dot_p_(m, tel, p))
}

fn parse_dot_p_(m: &mut TerM<'_, '_>, tel: &Telescope, p: &DeBruijnPattern) -> DeBruijnPattern {
    match p {
        Pattern::DotP(_, t) => match m.tc.add_context_tele(tel, |tc| term_to_pattern(tc, *t)) {
            Ok(q) => q,
            Err(_) => {
                m.give_up(Incompleteness::Budget("parseDotP: termToPattern failed"));
                p.clone()
            }
        },
        Pattern::ConP(c, ci, ps) => {
            let ps2: Vec<_> = ps
                .iter()
                .map(|q| {
                    let mut q = q.clone();
                    q.thing.thing = parse_dot_p(m, tel, &q.thing.thing);
                    q
                })
                .collect();
            Pattern::ConP(*c, ci.clone(), ps2.into_boxed_slice())
        }
        Pattern::DefP(i, d, ps) => {
            let ps2: Vec<_> = ps
                .iter()
                .map(|q| {
                    let mut q = q.clone();
                    q.thing.thing = parse_dot_p(m, tel, &q.thing.thing);
                    q
                })
                .collect();
            Pattern::DefP(*i, *d, ps2.into_boxed_slice())
        }
        _ => p.clone(),
    }
}

/// `instance TermToPattern Term DeBruijnPattern` (`Termination/TermCheck.hs:647-700`),
/// with `argToPattern` (`:704`):
///
/// ```haskell
/// termToPattern t = do
///   t <- constructorForm =<< reduce t
///   case t of
///     Con c _ args -> ifNotConsOfHIT c $
///       ConP c noConPatternInfo . map' (fmap unnamed) <$> mapM argToPattern (mustAllApplyElims args)
///     Def s [Apply arg] | Just s == suc -> …          -- sized types, out of scope
///     Var i es -> case mapM isProjElim es of
///       Just oxs -> all isProjectionButNotCoinductive … -> varP i ; _ -> fallback
///       _ -> fallback
///     Lit l      -> return $ litP l
///     DontCare{} -> fallback                          -- #8699
///     _          -> fallback
///   where fallback = dotP <$> reduceCon t
/// argToPattern arg
///   | isIrrelevant arg = return $ fmap dotP arg       -- #8699
///   | otherwise = traverse termToPattern arg
/// ```
///
/// `DontCare` is where upstream's elaborator puts an argument of `Prop` type;
/// this port's does not wrap, so such a constructor argument is recognised by
/// its domain ([`crate::rules::lhs::unify::con_args_not_dont_care`]) and
/// treated as the `DontCare` it would have been (`Fail/Issue8699Prop`).
///
/// The descent follows the dot term's constructor nesting, a normal form, so
/// it runs on an explicit stack.
fn term_to_pattern(tc: &mut Tc<'_>, t: TermId) -> crate::monad::base::TCM<DeBruijnPattern> {
    use agda_syntax::common::NamedArg;
    enum F {
        Eval(TermId),
        Done(DeBruijnPattern),
        Build {
            con: ConHeadId,
            infos: Vec<agda_syntax::common::ArgInfo>,
        },
    }
    let dot = |t: TermId| Pattern::DotP(crate::syntax_internal::PatternInfoId(0), t);
    let mut results: Vec<DeBruijnPattern> = Vec::new();
    let mut stack = vec![F::Eval(t)];
    while let Some(f) = stack.pop() {
        match f {
            F::Done(p) => results.push(p),
            F::Eval(t) => {
                let t = crate::reduce::reduce(tc, t)?;
                let t = crate::monad::builtin::constructor_form(tc, t);
                match tc.st.terms.view(t) {
                    Term::Con(c, _, _) => {
                        let name = tc.st.terms.con_head(c).name;
                        if crate::rules::data::cons_of_hit(tc, name) {
                            results.push(dot(t));
                            continue;
                        }
                        let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                        let Some(args) = crate::conversion::all_apply_elims(&es) else {
                            results.push(dot(t));
                            continue;
                        };
                        let Some(keep) = crate::rules::lhs::unify::con_args_not_dont_care(tc, name)? else {
                            results.push(dot(t));
                            continue;
                        };
                        let infos: Vec<agda_syntax::common::ArgInfo> = args
                            .iter()
                            .map(|(ai, _)| tc.st.terms.arg_info(*ai).clone())
                            .collect();
                        stack.push(F::Build { con: c, infos: infos.clone() });
                        for (k, (_, a)) in args.iter().enumerate().rev() {
                            if agda_syntax::common::is_irrelevant(&infos[k])
                                || !keep.get(k).copied().unwrap_or(false)
                            {
                                stack.push(F::Done(dot(*a)));
                            } else {
                                stack.push(F::Eval(*a));
                            }
                        }
                    }
                    Term::Var(i, _) => {
                        let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
                        let all_ok = es.iter().all(|e| match e {
                            Elim::Proj(_, d) => is_projection_but_not_coinductive(tc, *d),
                            _ => false,
                        });
                        if all_ok {
                            results.push(Pattern::VarP(
                                crate::syntax_internal::PatternInfoId(0),
                                DBPatVar {
                                    name: agda_utils::intern("_"),
                                    index: i,
                                },
                            ));
                        } else {
                            results.push(dot(t));
                        }
                    }
                    Term::Lit(l) => {
                        results.push(Pattern::LitP(crate::syntax_internal::PatternInfoId(0), l))
                    }
                    // `Def s [Apply arg] | Just s == suc -> ConP (ConHead s
                    // IsData Inductive []) noConPatternInfo [argToPattern arg]`
                    // (`TermCheck.hs:679-682`).
                    Term::Def(s, _)
                        if crate::sized_types::size_suc_name(tc) == Some(s)
                            && matches!(tc.st.terms.spine(t), [Elim::Apply(..)]) =>
                    {
                        let Elim::Apply(ai, a) = tc.st.terms.spine(t)[0] else {
                            results.push(dot(t));
                            continue;
                        };
                        let con = tc.st.terms.intern_con_head(crate::syntax_internal::ConHead {
                            name: s,
                            data_record: agda_syntax::common::DataOrRecord::IsData,
                            inductive: Induction::Inductive,
                            fields: Box::new([]),
                        });
                        let info = tc.st.terms.arg_info(ai).clone();
                        stack.push(F::Build { con, infos: vec![info] });
                        stack.push(F::Eval(a));
                    }
                    _ => results.push(dot(t)),
                }
            }
            F::Build { con, infos } => {
                let n = infos.len();
                let ps = results.split_off(results.len() - n);
                let args: Vec<NamedArg<DeBruijnPattern>> = ps
                    .into_iter()
                    .zip(infos)
                    .map(|(p, ai)| {
                        agda_syntax::common::Arg::new(ai, agda_syntax::common::unnamed(p))
                    })
                    .collect();
                results.push(Pattern::ConP(
                    con,
                    crate::rules::lhs::unify::con_pattern_info(false, None),
                    args.into_boxed_slice(),
                ));
            }
        }
    }
    match results.pop() {
        Some(p) => Ok(p),
        None => crate::monad::base::impossible(),
    }
}

/// `tryReduceNonRecursiveClause g es` (`Termination/TermCheck.hs:1109`):
/// "Try to get rid of a function call targeting the current SCC using a
/// non-recursive clause.  This can help copattern definitions of dependent
/// records."
///
/// ```haskell
/// ifM (notElem g <$> terGetMutual) fallback {-else-} $ do
/// def <- getConstInfo g
/// r <- liftTCM $
///   modifyAllowedReductions (SmallSet.delete UnconfirmedReductions) $
///   runReduceM $ appDefE_ g v0 (defClauses def) (defCompiled def) [] (map' notReduced es)
/// case r of
///   NoReduction{}    -> fallback
///   YesReduction _ v -> continue v
/// ```
///
/// The reduction is [`crate::reduce::try_reduce_non_recursive_clause`]: one
/// step of `g`'s **case tree**, stopped at its `Done` leaf, with
/// `Match.hs:83`'s guard (a leaf whose clause `couldBeRecursive`, of a
/// definition whose termination is unconfirmed, does not fire), and a data or
/// record type copied by a module application through its one-clause tree.
///
/// # Why the case tree and not first-match over `funClauses`
///
/// The first port of this function matched `defClauses` one at a time.  The
/// two differ wherever a later clause matches while the tree is stuck on a
/// split the earlier clauses force first — `h x false` against
/// `h false true; h x false; …` with `x` neutral — and there the clause list
/// reduces a call that `agda` keeps (`scripts/termination-gaps-oracle.sh`,
/// `RejReduceCaseTreeStuck`).  Reducing more than upstream is the accepting
/// direction, since a reduct may drop the arguments the call carried.
///
/// [`REDUCE_NON_RECURSIVE_FUEL`] is a refusal backstop on the total, after
/// which the call is recorded as it stands (upstream's `fallback`).  An error
/// from the reducer (a budget) is the fallback too: the call and its
/// arguments are then extracted, which is the graph without the reduction.
fn try_reduce_non_recursive_clause(m: &mut TerM<'_, '_>, g: QNameId, es: &[Elim]) -> Option<TermId> {
    if !m.env.mutual.contains(&g) {
        return None;
    }
    if !m.take_reduce_fuel() {
        m.give_up(Incompleteness::Budget("tryReduceNonRecursiveClause: REDUCE_NON_RECURSIVE_FUEL"));
        return None;
    }
    let r = match crate::reduce::try_reduce_non_recursive_clause(m.tc, g, es) {
        Ok(r) => r,
        // Upstream propagates the error; a budget of ours is not one it
        // raises.  The fallback (the call as it stands) only adds calls, so
        // it is recorded as a budget: a failure it may cause is refused.
        Err(_) => {
            m.give_up(Incompleteness::Budget("tryReduceNonRecursiveClause: reducer error"));
            None
        }
    };
    if r.is_some() && std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
        eprintln!("TERMDEBUG reduced away a call to {}", m.tc.st.terms.qname(g));
    }
    r
}

/// How many calls [`try_reduce_non_recursive_clause`] may reduce away in one
/// definition's extraction before it falls back to recording them.
pub(super) const REDUCE_NON_RECURSIVE_FUEL: u32 = 10_000;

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
/// Recursion over a user-sized pattern, so it grows its stack on demand.
fn strip_co_con(m: &mut TerM<'_, '_>, p: &DeBruijnPattern) -> DeBruijnPattern {
    strip_co_con_at(m, p)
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

/// `patternDepth` (Termination/Monad.hs:527): the length of the path to the
/// deepest atomic pattern, `foldrPattern` with `ConP` adding one and every
/// other pattern (including `DefP`, whose children are still visited)
/// adding nothing.  An explicit stack: a pattern's nesting is user-sized.
fn pattern_depth(p: &DeBruijnPattern) -> i32 {
    let mut best = 0i32;
    let mut stack: Vec<(&DeBruijnPattern, i32)> = vec![(p, 0)];
    while let Some((p, d)) = stack.pop() {
        match p {
            Pattern::ConP(_, _, ps) => {
                best = best.max(d + 1);
                stack.extend(ps.iter().map(|q| (&q.thing.thing, d + 1)));
            }
            Pattern::DefP(_, _, ps) => {
                stack.extend(ps.iter().map(|q| (&q.thing.thing, d)));
            }
            _ => {}
        }
    }
    best
}

fn strip_co_con_at(m: &mut TerM<'_, '_>, p: &DeBruijnPattern) -> DeBruijnPattern {
    agda_utils::stack::ensure_sufficient_stack(|| strip_co_con_at_(m, p))
}

fn strip_co_con_at_(m: &mut TerM<'_, '_>, p: &DeBruijnPattern) -> DeBruijnPattern {
    match p {
        Pattern::ConP(c, _, _) if m.tc.st.terms.con_head(*c).inductive == Induction::CoInductive => {
            unused_var()
        }
        Pattern::ConP(c, i, ps) => Pattern::ConP(
            *c,
            i.clone(),
            ps.iter()
                .map(|q| {
                    let mut q2 = q.clone();
                    q2.thing.thing = strip_co_con_at(m, &q.thing.thing);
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
                    q2.thing.thing = strip_co_con_at(m, &q.thing.thing);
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
/// development.  `positivity::analysis` does the
/// same with its `Ctx`.
#[derive(Clone)]
struct Item {
    what: What,
    /// `terGuarded`.
    guarded: Order,
    /// `terPatternsRaise`.
    raise: u32,
    /// The binders the `raise` counts, while the calls are recorded to be
    /// printed ([`TermCallRecord::binders`]); `None` on every other run.
    binders: Binders,
}

/// The binders [`Item::raise`] counts, innermost first: upstream's
/// `addContext x` around `terRaise` (`ExtractCalls (Abs a)`, the `Pi` case),
/// which a recorded call is printed under.
type Binders = Option<Rc<Binder>>;

struct Binder {
    name: agda_utils::Symbol,
    /// The `Pi`'s or telescope entry's domain; `None` for a lambda's
    /// (`addContext x`, a dummy domain).
    dom: Option<crate::syntax_internal::DomId>,
    outer: Binders,
}

/// `addContext x` on the binders, only while calls are recorded to be
/// printed.
fn under_binder(
    m: &TerM<'_, '_>,
    binders: &Binders,
    name: agda_utils::Symbol,
    dom: Option<crate::syntax_internal::DomId>,
) -> Binders {
    m.tc.st.printing.term_calls.as_ref()?;
    Some(Rc::new(Binder { name, dom, outer: binders.clone() }))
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
    let mut binders: Binders = None;
    for (k, e) in tel.entries.iter().enumerate() {
        stack.push(Item {
            what: What::Dom(e.dom),
            guarded: guarded.clone(),
            raise: base + k as u32,
            binders: binders.clone(),
        });
        binders = under_binder(m, &binders, e.name, Some(e.dom));
    }
    run(m, nodes, stack)
}

/// `extract` on a `Term`.
fn extract_term(m: &mut TerM<'_, '_>, nodes: &NodeMap, t: TermId) -> Calls {
    let stack = vec![Item {
        what: What::Term(t),
        guarded: m.guarded(),
        raise: m.env.patterns_raise,
        binders: None,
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
        let Item { what, guarded, raise, binders } = item;
        match what {
            What::Type(t) => {
                // `extract (El s t) = extract (s, t)`.
                stack.push(Item {
                    what: What::Sort(t.sort),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                });
                stack.push(Item {
                    what: What::Term(t.term),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                });
            }
            What::Dom(d) => {
                let dom: Dom = *m.tc.st.terms.dom(d);
                stack.push(Item {
                    what: What::Type(dom.as_type()),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                });
            }
            What::Elim(e) => match e {
                // `extract Proj{} = return empty`.
                Elim::Proj(..) => {}
                Elim::Apply(_, t) => stack.push(Item {
                    what: What::Term(t),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                }),
                // "TODO Andrea: conservative" — all three subterms.
                Elim::IApply(x, y, a) => {
                    for t in [x, y, a] {
                        stack.push(Item {
                            what: What::Term(t),
                            guarded: guarded.clone(),
                            raise,
                            binders: binders.clone(),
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
                        binders: binders.clone(),
                    });
                }
            }
            What::Sort(s) => extract_sort(m, s, &guarded, raise, &binders, &mut stack),
            What::Term(t) => {
                if !seen.insert((t.raw(), guarded.clone(), raise)) {
                    continue;
                }
                extract_one_term(m, nodes, t, &guarded, raise, &binders, &mut stack, &mut calls);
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
    binders: &Binders,
    stack: &mut Vec<Item>,
) {
    // "Instantiate top-level MetaVar", for sorts.
    //
    // Upstream's `ExtractCalls Term` opens with `instantiate t`; its
    // `ExtractCalls Sort` does not, and its `MetaS` arm is `return empty`
    // (`Termination/TermCheck.hs:834`).  Read alone that drops every sort
    // meta, solved or not — but upstream never sees most solved links,
    // because `checkFunDef` runs `instantiateFull` over the clauses before it
    // stores them (`Rules/Def.hs:355`).  To upstream a sort meta solved by
    // then is a concrete `Univ`, and `Univ _ t -> extract t` finds the calls
    // in its level.  This port's stored clauses keep the links, so it follows
    // them here, which is how it sees the same sorts.  Following can only
    // *add* calls, so it can over-reject but not accept wrongly.  The
    // must-fail is `RejSortLinkCall` (see the `MetaS` arm below).
    //
    // This used to be gated on a `TerM::follow_solved_sorts` flag that only
    // `term_rec_tel` set, because following globally once took `test/Fail`'s
    // exit-0 row from 1 to 3 (`Issue121`, `Issue4447False`).  Both were
    // positivity gaps that reached exit 0 only because call extraction
    // stopped refusing them; positivity now rejects both with
    // `[NotStrictlyPositive]` on its own (re-measured at b7fcaa9), so the
    // gate is gone.
    let s = match crate::reduce::instantiate_sort(m.tc, s) {
        Ok(s) => s,
        Err(_) => {
            m.give_up(Incompleteness::UnsolvedMeta(
                "ExtractCalls Sort: instantiate raised",
            ));
            return;
        }
    };
    let tier = Tier::of(s.raw());
    match m.tc.st.terms.view_sort(s) {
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
            binders: binders.clone(),
        }),
        // `PiSort a s1 s2 -> extract (a, s1, s2)`.  `s2` is an `Abs Sort`, so
        // it goes through `ExtractCalls (Abs a)` and raises; `a` and `s1` do
        // not.  Same trap as [`extract_tele`].
        Sort::PiSort(d, s1, s2) => {
            stack.push(Item {
                what: What::Dom(d),
                guarded: guarded.clone(),
                raise,
                binders: binders.clone(),
            });
            stack.push(Item {
                what: What::Sort(s1),
                guarded: guarded.clone(),
                raise,
                binders: binders.clone(),
            });
            stack.push(Item {
                what: What::Sort(s2.body),
                guarded: guarded.clone(),
                raise: raise + u32::from(!s2.is_no_abs()),
                binders: if s2.is_no_abs() { binders.clone() } else { under_binder(m, binders, s2.name, Some(d)) },
            });
        }
        Sort::FunSort(a, b) => {
            for x in [a, b] {
                stack.push(Item {
                    what: What::Sort(x),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                });
            }
        }
        Sort::UnivSort(a) => stack.push(Item {
            what: What::Sort(a),
            guarded: guarded.clone(),
            raise,
            binders: binders.clone(),
        }),
        // `MetaS x es -> return empty` and `DefS d es -> return empty`
        // (`Termination/TermCheck.hs:834-835`).
        //
        // A `DefS` is a *postulated* sort and has no clauses, so there is
        // nothing to miss.
        //
        // A `MetaS` here survived `instantiate_sort` above.  Open, it is
        // upstream's `return empty`.  Solved by something that is not
        // sort-shaped, it is a link this port could not follow, and a solved
        // link must not be dropped.
        Sort::MetaS(x, _) => {
            let _ = tier;
            if !m.tc.st.meta(x).instantiation.is_open() {
                m.give_up(Incompleteness::UnsolvedMeta(
                    "ExtractCalls Sort: solved MetaS with a non-sort solution",
                ));
            }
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
    binders: &Binders,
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
    match m.tc.st.terms.view(t) {
        Term::Con(c, _, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            constructor(m, c, &es_v, guarded, raise, binders, stack);
        }
        // `Def g es -> tryReduceNonRecursiveClause g es extract $ function g es`.
        //
        // `tryReduceNonRecursiveClause` is ported for *functions*
        // ([`try_reduce_non_recursive_clause`]); for a copy's `dataClause`
        // its gate refuses the `MaybeRecursive` stamp, so the gap below
        // remains for data/record copies only.
        //
        // # The sentence that used to stand here was false
        //
        // It said: "It exists to make a call *disappear* by reducing it away
        // with a non-recursive clause, so skipping it leaves the call in the
        // graph: strictly more edges, strictly more rejection."  That is not
        // what it does.  Upstream is
        //
        // ```haskell
        // tryReduceNonRecursiveClause g es continue fallback = do
        //   ifM (notElem g <$> terGetMutual) fallback {-else-} $ do
        //   def <- getConstInfo g
        //   r <- liftTCM $ modifyAllowedReductions (SmallSet.delete UnconfirmedReductions) $
        //        runReduceM $ appDefE_ g v0 (defClauses def) (defCompiled def) [] (map' notReduced es)
        //   case r of
        //     NoReduction{}    -> fallback
        //     YesReduction _ v -> continue v
        // ```
        //
        // The reduction is [`crate::reduce::try_reduce_non_recursive_clause`];
        // see there for what `appDefE_` does and how each part is carried.
        // `continue` is `extract` **on the reduct**, under the same
        // guardedness: the reduct is pushed back on the work stack.
        //
        // # Why the reduct, and not the call, is the right thing to extract
        //
        // For a *function* `g` the leaf that fires is one whose clause does
        // not mention the SCC (`clauseRecursive = NotRecursive`), so every
        // SCC call in the reduct sits inside one of the arguments `es`, at the
        // same term — and the fallback extracts those arguments too, with
        // guardedness `unknown`, plus the call to `g`.  The fallback's graph
        // is a superset; this one is upstream's (#906 and friends:
        // `Succeed/Issue906EtAl`, `Succeed/TerminationNonExactClause`).
        //
        // For a data or record type **copied by a module application**, the
        // reduct can mention names the call does not: `~/agda/test/Fail/
        // Issue7751`, measured against `agda` 2.9.0,
        //
        // ```agda
        // module M (X : Set) where
        //   data X' : Set where
        // Bad : Set
        // open M Bad
        // Bad = X'
        // ```
        //
        // reduces `Def X' []` through the copy's `dataClause` to
        // `Def M.X' [Apply Bad]`, and extracting *that* yields `Bad → Bad`.
        // Without the reduction those edges are lost; that is why
        // `monad::signature::copy_def_` stamps a copy that joined an open
        // mutual block `MaybeRecursive` and `audit::termination_ran` refuses
        // to answer `Ran` over it.  That ledger stays: it is what still
        // guards a copy this reduction declines (an inaccessible one, say).
        //
        // An error out of the reducer (a budget) takes the fallback: the call
        // and its arguments are extracted, which never drops a call.
        Term::Def(g, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            match try_reduce_non_recursive_clause(m, g, &es_v) {
                // `continue v`, i.e. `extract` on the reduct.
                Some(v) => stack.push(Item {
                    what: What::Term(v),
                    guarded: guarded.clone(),
                    raise,
                    binders: binders.clone(),
                }),
                None => function(m, nodes, g, &es_v, guarded, raise, binders, stack, calls),
            }
        }
        // "Abstraction. Preserves guardedness."
        Term::Lam(_, b) => stack.push(Item {
            what: What::Term(b.body),
            guarded: guarded.clone(),
            // `extract (Abs x a) = addContext x $ terRaise $ extract a`;
            // `NoAbs` binds nothing and does not raise.
            raise: raise + u32::from(!b.is_no_abs()),
            binders: if b.is_no_abs() { binders.clone() } else { under_binder(m, binders, b.name, None) },
        }),
        // "Neutral term. Destroys guardedness."
        Term::Var(_, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            for e in es_v {
                stack.push(Item {
                    what: What::Elim(e),
                    guarded: order::unknown(),
                    raise,
                    binders: binders.clone(),
                });
            }
        }
        Term::Pi(d, b) => {
            stack.push(Item {
                what: What::Dom(d),
                guarded: guarded.clone(),
                raise,
                binders: binders.clone(),
            });
            // `maskSizeLt` rewrites `Size< u` to `Size` before adding the
            // domain to the context; with sized types closed off at the policy
            // there is nothing for it to rewrite.
            // `addContext (x, a) $ terRaise $ extract b`.
            stack.push(Item {
                what: What::Type(b.body),
                guarded: guarded.clone(),
                raise: raise + u32::from(!b.is_no_abs()),
                binders: if b.is_no_abs() { binders.clone() } else { under_binder(m, binders, b.name, Some(d)) },
            });
        }
        Term::Lit(_) => {}
        Term::Sort(s) => stack.push(Item {
            what: What::Sort(s),
            guarded: guarded.clone(),
            raise,
            binders: binders.clone(),
        }),
        // "Unsolved metas are not considered termination problems, there will
        // be a warning for them anyway."  `MetaV x args -> return empty`
        // (`TermCheck.hs:1214`).  `instantiate` above has followed every solved
        // link, so this meta is unsolved.
        Term::MetaV(..) => {}
        Term::DontCare(v) => stack.push(Item {
            what: What::Term(v),
            guarded: guarded.clone(),
            raise,
            binders: binders.clone(),
        }),
        Term::Level(l) => stack.push(Item {
            what: What::Level(l),
            guarded: guarded.clone(),
            raise,
            binders: binders.clone(),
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
    binders: &Binders,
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
            binders: binders.clone(),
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
    binders: &Binders,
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
            binders: binders.clone(),
        });
    }

    // "call leads outside the mutual block and can be ignored"
    if !m.env.mutual.contains(&g) {
        return;
    }

    // `es <- forM es0 $ traverse reduceCon <=< instantiateFull`
    // (TermCheck.hs:925): every solved meta in the arguments, at any depth, is
    // replaced by its solution before the comparison.  A nested one matters:
    // a variable passed at a type that reduces to an implicit Pi is elaborated
    // to `λ {x} → p {_x}` with `_x := x`, which eta-contracts to `p` only once
    // `_x` is instantiated (Succeed/Issue1075).  An argument whose
    // instantiation fails is compared as it stands, where an unsolved meta
    // gives up and anything else compares no better than its solution.
    // `reduceCon` (canonical constructor names) is not ported; see
    // `compare_term`.
    let es_full: Vec<Elim> = es
        .iter()
        .map(|e| match *e {
            Elim::Apply(i, t) => match crate::meta_vars::instantiate_full::instantiate_full_eta(m.tc, t) {
                Ok(t2) => Elim::Apply(i, t2),
                Err(_) => *e,
            },
            Elim::IApply(x, y, r) => {
                let mut f = |t: TermId| {
                    crate::meta_vars::instantiate_full::instantiate_full_eta(m.tc, t).unwrap_or(t)
                };
                Elim::IApply(f(x), f(y), f(r))
            }
            Elim::Proj(..) => *e,
        })
        .collect();
    let es0 = es;
    let es = &es_full[..];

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

    // `doc <- buildClosure $ Def g $ List.dropWhileEnd ((Inserted ==) .
    // getOrigin) es0` (`TermCheck.hs:985`), kept only on the run that prints
    // a `TerminationIssue` (`TermCallRecord`).
    let call = if m.tc.st.printing.term_calls.is_some() {
        let mut keep = es0.len();
        while keep > 0 {
            match es0[keep - 1] {
                Elim::Apply(i, _)
                    if m.tc.st.terms.arg_info(i).origin == agda_syntax::common::Origin::Inserted =>
                {
                    keep -= 1
                }
                _ => break,
            }
        }
        let v = m.tc.st.terms.def(Tier::Scratch, g, &es0[..keep]);
        let term = m.tc.st.terms.promote(v).get();
        let mut tel = (*m.env.pattern_tel).clone();
        for e in tel.entries.iter_mut() {
            e.dom = m.tc.st.terms.promote_dom_pub(e.dom);
        }
        let mut bs = Vec::new();
        let mut b = binders.as_ref();
        while let Some(x) = b {
            bs.push((x.name, x.dom.map(|d| m.tc.st.terms.promote_dom_pub(d))));
            b = x.outer.as_ref();
        }
        bs.reverse();
        let rec = TermCallRecord {
            target: g,
            term,
            tel,
            raise,
            binders: bs,
            clause_range: m.env.clause_range.clone(),
        };
        let calls = m.tc.st.printing.term_calls.as_mut().expect("checked above");
        calls.push(rec);
        u32::try_from(calls.len()).unwrap_or(0)
    } else {
        0
    };
    let info: CallPath = vec![CallInfoData {
        target: g,
        range: m.tc.env.cold.range,
        call,
    }];
    // `RAGDA_TERM_CALLS`: every call extracted, with its matrix (rows are the
    // callee's arguments, columns the caller's patterns).  For finding the
    // edge that keeps a termination proof from closing.
    if std::env::var_os("RAGDA_TERM_CALLS").is_some() {
        let src_name = m.tc.st.terms.qname(m.env.current).to_string();
        let tgt_name = m.tc.st.terms.qname(g).to_string();
        eprintln!("TERMCALL {src_name} -> {tgt_name}: {:?}", cm);
    }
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

    if std::env::var_os("RAGDA_TERM_DEBUG").is_some() {
        let args: Vec<String> = es
            .iter()
            .map(|e| match e {
                Elim::Apply(_, t) => agda_syntax::common::pretty::render(&crate::pretty::raw_term(
                    &m.tc.st.terms,
                    *t,
                )),
                other => format!("{other:?}"),
            })
            .collect();
        eprintln!("TERMDEBUG call args (raise {raise}): {args:?}");
    }
    // `matrix <- withUsableVars pats $ forM es $ \ e -> forM pats $ \ p ->
    // compareElim e p` (`TermCheck.hs:1269`).
    let usable = Rc::new(usable_size_vars(m.tc, &pats));
    let mut matrix: Vec<Vec<Order>> = Vec::with_capacity(es.len());
    m.local(
        |e| e.usable_vars = usable,
        |m| {
            for e in es {
                let mut row = Vec::with_capacity(pats.len());
                for p in pats.iter() {
                    row.push(compare_elim(m, *e, p, raise));
                }
                matrix.push(row);
            }
        },
    );

    // "Count the number of coinductive projection(pattern)s in caller and
    // callee.  Only recursive coinductive projections are eligible (#1209)."
    //
    // `isCoinductiveProjection True`: the projection's type must mention the
    // record's mutual block.  Counting every coinductive projection here
    // (as this did before) accepted `head inh = cons inh` for
    // `record Stream A` with a non-recursive `head : A` (agda: TerminationIssue,
    // `Fail/Issue1209-1`).
    let caller_ps: Vec<QNameId> = pats.iter().filter_map(|p| p.thing.is_proj()).map(|(_, d)| d).collect();
    let callee_ps: Vec<QNameId> = es.iter().filter_map(|e| e.is_proj()).map(|(_, d)| d).collect();
    let mut projs_caller = 0usize;
    for d in caller_ps {
        if is_recursive_coinductive_projection(m.tc, d) {
            projs_caller += 1;
        }
    }
    let mut projs_callee = 0usize;
    for d in callee_ps {
        if is_recursive_coinductive_projection(m.tc, d) {
            projs_callee += 1;
        }
    }

    let guardedness = order::decr(
        cutoff,
        true,
        projs_caller as i32 - projs_callee as i32,
    );
    add_guardedness(guardedness, es.len(), pats.len(), matrix)
}

/// `isCoinductiveProjection False q` (`Termination/Monad.hs:459`): `♭`, or a
/// proper projection of a coinductive record, recursive or not.
fn is_coinductive_projection_any(tc: &Tc<'_>, q: QNameId) -> bool {
    let flat = crate::monad::builtin::get_builtin_name(tc, agda_syntax::builtin::BuiltinId::BuiltinFlat);
    if flat == Some(q) {
        return true;
    }
    let Some(p) = projection_of(tc, q) else {
        return false;
    };
    if p.orig.is_none() {
        return false;
    }
    match record_data(tc, p.from_type) {
        Some(r) => r.induction == Some(Induction::CoInductive),
        None => false,
    }
}

/// `usableSizeVars` on the masked patterns (`Termination/Monad.hs:543-585`):
/// the pattern variables that may witness a decrease via a `SIZELT` bound.
/// "These variables must be under an inductive constructor (with no record
/// constructor in the way), or after a coinductive projection (with no
/// inductive one in the way)."  `terUseSizeLt` starts `False`.
fn usable_size_vars(tc: &Tc<'_>, pats: &MaskedDeBruijnPatterns) -> BTreeSet<u32> {
    let mut out = BTreeSet::new();
    if !crate::sized_types::sized_types_option(tc) {
        // No variable has a `SIZELT` type, so none can be used.
        return out;
    }
    let mut use_lt = false;
    for mp in pats {
        if let Pattern::ProjP(_, q) = &mp.thing {
            // `projUseSizeLt q $ usableSizeVars ps`.
            use_lt = is_coinductive_projection_any(tc, *q);
            continue;
        }
        // `foldrPattern` over one pattern, with an explicit stack of
        // (pattern, terUseSizeLt).
        let mut stack: Vec<(&DeBruijnPattern, bool)> = vec![(&mp.thing, use_lt)];
        while let Some((p, u)) = stack.pop() {
            match p {
                Pattern::VarP(_, x) => {
                    if u {
                        out.insert(x.index);
                    }
                }
                Pattern::ConP(c, _, ps) => {
                    // `ConP c _ _ -> if m then none else conUseSizeLt $ conName c`.
                    if mp.mask {
                        continue;
                    }
                    let u2 = !is_eta_or_coinductive_record_constructor(tc, con_name(tc, *c));
                    for q in ps.iter() {
                        stack.push((&q.thing.thing, u2));
                    }
                }
                _ => {}
            }
        }
    }
    out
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
    compare_term_inner(m, t, p, raise)
}

fn compare_term_inner(
    m: &mut TerM<'_, '_>,
    v: TermId,
    mp: &Masked<DeBruijnPattern>,
    raise: u32,
) -> Order {
    agda_utils::stack::ensure_sufficient_stack(|| compare_term_inner_(m, v, mp, raise))
}

fn compare_term_inner_(
    m: &mut TerM<'_, '_>,
    v: TermId,
    mp: &Masked<DeBruijnPattern>,
    raise: u32,
) -> Order {
    let cutoff = m.cut_off();
    let masked = mp.mask;
    // `etaContract`: see the function's own docs for why this is here and not
    // in `function`, where upstream's comment says `instantiateFull` has
    // already done it.
    let v = eta_contract_head(m.tc, v);
    let tier = Tier::of(v.raw());
    let term = m.tc.st.terms.view(v);

    let fallback = |m: &mut TerM<'_, '_>| sub_term(m, cutoff, v, &mp.thing, raise);

    match term {
        // "we may drop all eliminations that are not coinductive projections"
        Term::Var(i, es) => {
            let es_v: Vec<Elim> = m.tc.st.terms.elims(tier, es).to_vec();
            let all_ok = es_v.iter().all(|e| elim_not_coinductive(m.tc, *e));
            if all_ok {
                compare_var(m, i, mp, raise)
            } else {
                fallback(m)
            }
        }
        Term::DontCare(t) => compare_term_inner(m, t, mp, raise),

        // Upstream is *optimistic* here: it assumes the meta will be
        // instantiated with the deepest variable in the pattern, which can
        // produce `Lt` — i.e. evidence of descent — out of thin air.
        //
        // This port computes the same order but also records the meta, so the
        // optimism is never what lets a block terminate (it may be what this
        // port under-solved).  See the open-meta case below for what the order
        // is still used for.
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
            // The recursion terminates because `w` is not a `MetaV`; no `TermId`
            // is compared for identity, because after `instantiate` that would be allocation
            // identity rather than structure.
            match crate::reduce::instantiate(m.tc, v) {
                Ok(w) if !matches!(m.tc.st.terms.view(w), Term::MetaV(..)) => {
                    compare_term_inner(m, w, mp, raise)
                }
                _ => {
                    // An open meta.  Upstream (TermCheck.hs:1444, #1281):
                    //
                    // (MetaV{}, p) -> Order.decr True .
                    //   max (if m then 0 else patternDepth p) . pred
                    //   <$> terAsks _terSizeDepth
                    //
                    // `_terSizeDepth` is never set in this port (it stays 0,
                    // so `pred` makes it -1 and `max` drops it).  Upstream's
                    // `terSetSizeDepth` also counts clause-telescope types that
                    // are unsolved metas; where it would, upstream's order is
                    // larger than this one, which can only add an error agda
                    // does not report (a wrong reject), never remove one.
                    let k = if masked { 0 } else { pattern_depth(&mp.thing) };
                    order::decr(cutoff, true, k.max(m.env.size_depth - 1))
                }
            }
        }

        // "Successor on both sides cancel each other.  We ignore the mask for
        // sizes."  `(Def s [Apply t], ConP s' _ [p]) | s == conName s' && Just
        // s == suc -> compareTerm' (unArg t) . notMasked =<< reduceConPattern
        // (namedArg p)`, and "Register also size increase": `(Def s [Apply
        // t], p) | Just s == suc -> increase 1 <$> compareTerm' (unArg t) mp`.
        Term::Def(s, es)
            if m.env.size_suc == Some(s)
                && m.tc.st.terms.elims(tier, es).len() == 1
                && matches!(m.tc.st.terms.elims(tier, es)[0], Elim::Apply(..)) =>
        {
            let Elim::Apply(_, t) = m.tc.st.terms.elims(tier, es)[0] else {
                return order::unknown();
            };
            match &mp.thing {
                Pattern::ConP(c, _, ps) if ps.len() == 1 && con_name(m.tc, *c) == s => {
                    let p = Masked::not_masked(ps[0].thing.thing.clone());
                    compare_term_inner(m, t, &p, raise)
                }
                _ => {
                    let o = compare_term_inner(m, t, mp, raise);
                    order::increase(1, &o)
                }
            }
        }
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
                if v2 == v || matches!(m.tc.st.terms.view(v2), Term::Lit(_)) {
                    order::unknown()
                } else {
                    compare_term_inner(m, v2, mp, raise)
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
                    compare_con_args(m, &ts, &ps, raise)
                }
                _ if ts.is_empty() => order::le(),
                // "new case for counting constructors / projections; register
                // also increase"
                _ => {
                    let off = offset_from_constructor(m.tc, cname);
                    let os: Vec<Order> = ts
                        .iter()
                        .map(|t| compare_term_inner(m, *t, mp, raise))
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
    while let Some(t2) = eta_contract_step(tc, t) {
        t = t2;
    }
    t
}

/// One rewrite of [`eta_contract_head`]; `None` if the term is not of the
/// shape.
fn eta_contract_step(tc: &mut Tc<'_>, t: TermId) -> Option<TermId> {
    let Term::Lam(_, b) = tc.st.terms.view(t) else {
        return None;
    };
    // A `NoAbs` binds nothing, so its body cannot mention `Var 0` and this is
    // not an eta redex in the first place.
    if b.is_no_abs() {
        return None;
    }
    let body = b.body;
    let btier = Tier::of(body.raw());
    let (head, es) = match tc.st.terms.view(body) {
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
    match tc.st.terms.view(arg) {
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
                let o = compare_term_inner(m, *t, &Masked::not_masked(p.clone()), raise);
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
) -> Order {
    agda_utils::stack::ensure_sufficient_stack(|| compare_var_(m, i, mp, raise))
}

fn compare_var_(
    m: &mut TerM<'_, '_>,
    i: u32,
    mp: &Masked<DeBruijnPattern>,
    raise: u32,
) -> Order {
    let cutoff = m.cut_off();
    let masked = mp.mask;
    match &mp.thing {
        Pattern::ProjP(..) | Pattern::LitP(..) | Pattern::DotP(..) => order::unknown(),
        Pattern::IApplyP(_, _, _, x) | Pattern::VarP(_, x) => {
            let x = Masked::new(masked, *x);
            compare_var_var(m, i, &x, raise)
        }
        // `ConP s _ [p] | Just (conName s) == suc -> setUsability True .
        // decrease 1 <$> compareVar i (notMasked $ namedArg p)`.
        Pattern::ConP(c, _, ps)
            if ps.len() == 1 && m.env.size_suc.is_some_and(|s| con_name(m.tc, *c) == s) =>
        {
            let p = Masked::not_masked(ps[0].thing.thing.clone());
            let o = compare_var(m, i, &p, raise);
            order::set_usability(true, &order::decrease(1, &o))
        }
        Pattern::ConP(c, _, ps) => {
            if masked {
                return order::unknown();
            }
            let cname = con_name(m.tc, *c);
            // ```haskell
            // ps <- ifM (optForcedArgumentRecursion <$> pragmaOptions)
            //   {- then -} (pure ps)
            //   {- else -} (mapForcedArguments (conName c) ps dropit)
            // ```
            //
            // `--forced-argument-recursion` is on by default, and the driver
            // refuses `--no-forced-argument-recursion` (it is a
            // default-`True` pragma pair, and only the default polarity is
            // excused in `agda-cli`'s `PRAGMA_DEFAULT_ON`), so every forced
            // argument is kept, as upstream keeps it.
            //
            // This used to drop the forced arguments, calling it the
            // conservative choice.  It was free while `ConstructorData::
            // forced` was uniformly `NotForced`; with the forcing analysis
            // ported (`crate::forcing`) it rejected programs `agda` accepts
            // by recursing on a forced argument (`Succeed/Issue1075`'s
            // `cut⁺`).
            let forced = forced_args(m.tc, cname);
            let forced_argument_recursion = true;
            let kept: Vec<DeBruijnPattern> = ps
                .iter()
                .enumerate()
                .filter(|(k, _)| {
                    forced_argument_recursion
                        || !matches!(forced.get(*k), Some(IsForced::Forced))
                })
                .map(|(_, q)| q.thing.thing.clone())
                .collect();
            let off = offset_from_constructor(m.tc, cname);
            let os: Vec<Order> = kept
                .iter()
                .map(|q| compare_var(m, i, &Masked::not_masked(q.clone()), raise))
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
                .map(|q| compare_var(m, i, &Masked::not_masked(q.clone()), raise))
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
fn compare_var_var(m: &mut TerM<'_, '_>, i: u32, x: &Masked<DBPatVar>, raise: u32) -> Order {
    // `raise n p` matches `Var i` exactly when `p` matches `Var (i - n)`.
    // A term variable bound *inside* the raised region (i < n) is not a
    // pattern variable at all, so it cannot match; and it is not bounded
    // either: upstream adds a lambda's variable with no type (`addContext x`)
    // and a `Pi`'s with its `Size<` masked to `Size` (`maskSizeLt`), so
    // `isBounded` answers `BoundedNo` for it.
    let Some(i) = i.checked_sub(raise) else {
        return order::unknown();
    };
    if i == x.thing.index {
        if !x.mask {
            return order::le();
        }
        // "If j is a size, we ignore the mask."
        return match pattern_var_type(m, i) {
            Some(t) => match crate::sized_types::is_size_type_reduced(m.tc, t) {
                Ok(Some(_)) => order::le(),
                _ => order::unknown(),
            },
            None => order::unknown(),
        };
    }
    // "record usability of variable" (#2331).
    if !m.env.usable_vars.contains(&i) {
        return order::unknown();
    }
    // `res <- isBounded i`; `BoundedLt v -> setUsability u . decrease 1 <$>
    // compareTerm' v (Masked m $ varP x)`.  `v` is in the patterns' own
    // context, so it is compared with no raise.
    let Some(t) = pattern_var_type(m, i) else {
        return order::unknown();
    };
    match crate::sized_types::is_bounded_size_type(m.tc, t) {
        Ok(crate::sized_types::BoundedSize::BoundedLt(v)) => {
            let p = Masked::new(
                x.mask,
                Pattern::VarP(crate::syntax_internal::PatternInfoId(0), x.thing),
            );
            let o = compare_term_inner(m, v, &p, 0);
            order::set_usability(true, &order::decrease(1, &o))
        }
        _ => order::unknown(),
    }
}

/// `typeOfBV k` for a variable of the patterns' telescope, in that
/// telescope's context.
fn pattern_var_type(m: &mut TerM<'_, '_>, k: u32) -> Option<Type> {
    let tel = Rc::clone(&m.env.pattern_tel);
    let n = tel.entries.len();
    let k_us = k as usize;
    if k_us >= n {
        return None;
    }
    let d = tel.entries[n - 1 - k_us].dom;
    let ty = m.tc.st.terms.dom(d).as_type();
    let rho = crate::substitute::raise_s(&mut m.tc.st.terms, k + 1);
    Some(crate::substitute::apply_subst_type(&mut m.tc.st.terms, Tier::Scratch, rho, ty))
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
    sub_term_at(m, cutoff, t, p, raise)
}

fn sub_term_at(
    m: &mut TerM<'_, '_>,
    cutoff: CutOff,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
) -> Order {
    agda_utils::stack::ensure_sufficient_stack(|| sub_term_at_(m, cutoff, t, p, raise))
}

fn sub_term_at_(
    m: &mut TerM<'_, '_>,
    cutoff: CutOff,
    t: TermId,
    p: &DeBruijnPattern,
    raise: u32,
) -> Order {
    if equal_term_pattern(m, t, p, raise) {
        return order::le();
    }
    // `properSubTerm t (ConP _ _ ps) = setUsability True $ decrease 1 $
    // supremum $ map (subTerm t) ps`; everything else is `unknown`.
    let Pattern::ConP(_, _, ps) = p else {
        return order::unknown();
    };
    // By reference: a clone of each subpattern here made `subTerm` on an
    // n-deep pattern allocate O(n²) nodes.
    let os: Vec<Order> = ps
        .iter()
        .map(|q| sub_term_at(m, cutoff, t, &q.thing.thing, raise))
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
    // Pairs of a term and a *borrowed* subpattern: cloning each pushed
    // subpattern made the test quadratic in the pattern's depth.
    let mut stack: Vec<(TermId, &DeBruijnPattern)> = vec![(t, p)];
    while let Some((t, p)) = stack.pop() {
        // Eta-contract here too, not only at `compare_term_inner`'s entry:
        // this loop descends into a constructor's *arguments*, and
        // `test/Succeed/Issue2732-termination.agda`'s redex is exactly there —
        // `node (λ x → f x)` against `node f`.  Without it the identity test
        // fails on a term that is definitionally the pattern.
        let t = eta_contract_head(m.tc, t);
        let tier = Tier::of(t.raw());
        match (m.tc.st.terms.view(t), p) {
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
                    stack.push((t2, &q.thing.thing));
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
            // `equal t (DotP _ t') = t == raise n t'`, with upstream's
            // syntactic `Eq Term` (`Substitute.hs:1628`: ignores sharing and
            // everything below a `DontCare`), which is `rules::with::
            // equal_sy` here.
            //
            // This compared `TermId`s, and refused under any `raise`.  Ids
            // are structural equality only in the hash-consed persistent
            // tier; a dot term built by the unifier or by `parse_dot_p` is
            // scratch, so a call argument syntactically equal to it read as
            // unequal and lost its `Le` (`Succeed/SubTermination`'s
            // `lookup (d₁ + d₂) …` against `.(suc d₁ + d₂)`).
            //
            // Both sides are `instantiateFull`ed first: upstream compares
            // clauses that `checkFunDef` already `instantiateFull`ed
            // (`Rules/Def.hs:355`), while this port's stored clauses keep
            // their solved metas, so an inserted implicit argument
            // (`hidden {d₁ + d₂} …`) is a `MetaV` link here and would never be
            // syntactically equal to anything.
            (_, Pattern::DotP(_, t2)) => {
                let t2r = if raise == 0 {
                    *t2
                } else {
                    crate::substitute::raise(&mut m.tc.st.terms, Tier::Scratch, raise, *t2)
                };
                let (Ok(a), Ok(b)) = (
                    crate::generalize::instantiate_full(m.tc, t),
                    crate::generalize::instantiate_full(m.tc, t2r),
                ) else {
                    return false;
                };
                m.tc.st.terms.force_deep(a);
                m.tc.st.terms.force_deep(b);
                if !crate::rules::with::equal_sy(&m.tc.st.terms, a, b) {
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

//! `TCState`, the undo journal, and the journaled accessors.
//!
//! Backtracking, the meta store, the constraint queue and wake-up index, and
//! `Signature`.
//!
//! # The load-bearing decision
//!
//! **The fields of [`TCState`] are private; the accessors are the API.**  The risk
//! is that the journal is bypassed:
//!
//! > One `pub` field or one `pub fn metas_mut(&mut self)` and speculative
//! > execution silently stops rolling back, producing solved metas that should
//! > not be solved.  The symptom is a wrong `_ != _` error weeks later.
//!
//! Every mutation of a backtrackable field goes through a method that pushes an
//! [`Undo`].  Journaling is skipped entirely when no mark is live
//! (`journal_depth == 0`), which is the common case at the top level, so the
//! cost is one predictable branch.
//!
//! # Why a journal and not a snapshot
//!
//! Upstream's `catchError`, `localTCState`, `speculateMetas` and
//! `tryConversion` all work by copying the whole `TCState` record and putting
//! it back.  That is affordable in Haskell — `TCState` is a record of
//! persistent maps, so it is two pointer copies — and **catastrophic** in Rust,
//! where the same fields are `Vec`s and `HashMap`s: it would clone a meta store
//! of 10^5 entries per `tryConversion`, and `tryConversion` is called from
//! `coerceSize` and `leqConj` in the inner loop of conversion checking.
//!
//! The justification:
//!
//! | | snapshot | persistent maps | **undo journal** |
//! |---|---|---|---|
//! | read | O(1) | O(log n) | **O(1), flat `Vec`** |
//! | write | O(1) | O(log n) + alloc | **O(1) + one push** |
//! | mark | O(state size) | O(1) | **O(1)** |
//! | rollback | O(state size) | O(1) | **O(changes since)** |
//! | memory | one copy per live mark | pointers everywhere | **one `Vec<Undo>`** |
//!
//! This is what SMT solvers, backtrackable union-find and Coq's trail all do.

use crate::monad::base::{
    Closure, Frozen, Judgement, MetaInstantiation, MetaVariable, ModuleId, RangeId, RedEnv, RedEnvId, ScopeId,
};
use crate::compiled_clause::CompiledClauses;
use crate::dialect::DialectPolicy;
use crate::monad::context::{Checkpoints, ContextTable};
use crate::monad::options::PragmaOptions;
use crate::positivity::occurrence::Occurrence;
use crate::syntax_internal::{
    Blocker, Clause, Persistent, QNameId, Telescope, TermId, Terms, Type, WakeUp,
};
use agda_syntax::abstract_syntax::name::ModuleName;
use agda_syntax::common::{Arg, Induction, MetaId, Modality, ProblemId};
use agda_syntax::position::Range;
use agda_syntax::top_level_module_name::ModuleNameHash;
use agda_utils::Symbol;
use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* Handles                                                                    */
/* -------------------------------------------------------------------------- */

macro_rules! dense_handle {
    ($(#[$m:meta])* $name:ident) => {
        $(#[$m])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
        pub struct $name(pub u32);
    };
}

dense_handle! {
    /// A constraint in the constraint arena.
    ConstraintId
}
dense_handle! {
    /// A definition slot in the signature.
    DefId
}
dense_handle! {
    /// A mutual block.
    MutualId
}
dense_handle! {
    /// A meta solution (upstream's `Instantiation`), in a side table.
    InstantiationId
}
dense_handle! {
    /// A postponed type-checking problem, in a side table.
    ProblemClosureId
}
dense_handle! {
    /// An interaction point.
    InteractionId
}

/* -------------------------------------------------------------------------- */
/* The undo journal                                                           */
/* -------------------------------------------------------------------------- */

/// A position in the undo journal.
///
/// Taking one is O(1).  The design called this a "`Checkpoint`"; it is renamed here
/// because Agda already has a completely unrelated `CheckpointId` (see
/// [`crate::monad::context`]) and conflating them is a live hazard.
/// Where long-lived state stood at a scratch-reclamation mark; see
/// [`TCState::promote_since`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ReclaimMark {
    pub scratch: crate::syntax_internal::ScratchMark,
    pub metas: u32,
    pub journal: u32,
    pub defs: u32,
    pub cc: u32,
    pub cells: u32,
    pub checkpoints: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UndoMark {
    journal: u32,
    /// Recorded for diagnostics and for [`TCState::reclaim_scratch`], **not**
    /// rolled back.  The arena must survive a rollback so that
    /// term ids inside an error stay readable.
    scratch: crate::syntax_internal::ScratchMark,
    metas: u32,
    constraints: u32,
    defs: u32,
    warnings: u32,
    /// The checkpoint tree's length, for [`TCState::redo_since`].
    checkpoints: u32,
}

/// A module of the cone, about to be checked: an [`UndoMark`] (so that the
/// whole module is journaled) plus copies of the tables the journal does not
/// cover, which only a module's top level writes.  Taken by
/// [`TCState::begin_module_checkpoint`]; either kept
/// ([`TCState::keep_module_checkpoint`]) or used to take the module back out
/// ([`TCState::restore_module_checkpoint`]) once its interface is written,
/// so that its importers see it as upstream's do: decoded from its image
/// (`createInterfaceIsolated`'s `freshTCM`, `Interaction/Imports.hs:1218`,
/// then `getInterface` + `mergeInterface` in the importer), not as the
/// state its own check left.
pub struct ModuleCheckpoint {
    mark: UndoMark,
    builtins: crate::monad::builtin::BuiltinThings,
    cubical: CubicalNames,
    rewrite_rules: FxHashMap<QNameId, Box<[RewriteRule]>>,
    rewrite_rule_log: usize,
    rewrite_rule_mark: usize,
    pragma_display: PragmaDisplayForms,
    display_origins: usize,
    display_origins_mark: usize,
    opaque_blocks: crate::opacity::OpaqueTables,
    partial_defs: FxHashMap<QNameId, bool>,
    covering: FxHashMap<QNameId, std::rc::Rc<[Clause]>>,
    ext_lam_free_vars: std::collections::HashMap<QNameId, u32>,
    reflected_data_sigs: std::collections::HashSet<QNameId>,
    prop_valued_defs: FxHashMap<QNameId, bool>,
    eta_from_pragma: FxHashSet<QNameId>,
    mutual_checks_pending: Vec<MutualId>,
    declaration_problems: FxHashSet<ProblemId>,
    remote_metas: FxHashMap<MetaId, RemoteMetaVariable>,
    gen_param_names: FxHashMap<QNameId, Vec<Option<agda_syntax::abstract_syntax::name::NameId>>>,
    audit_excused_metas: usize,
    exprs: (usize, usize, usize),
    meta_side: (usize, usize, usize),
    cc_len: u32,
    qnames: usize,
    /// The persistent tier, the context table and the display-form log at
    /// the checkpoint: what [`TCState::restore_module_checkpoint`] releases
    /// down to.
    persistent: crate::syntax_internal::PersistentMark,
    contexts: usize,
    pragma_log: usize,
}

impl UndoMark {
    /// The number of metas when the mark was taken.
    pub fn metas(&self) -> u32 {
        self.metas
    }
}

/// One `stPostDisambiguatedNames` entry: the kind and the resolved name.
pub type DisambiguatedEntry =
    (agda_syntax::common::aspect::NameKind, agda_syntax::abstract_syntax::name::QName);

/// One reversible mutation.
///
/// Exactly what must be journaled; this enum is that list.  Keep it
/// small: it is pushed on every backtrackable write.
#[derive(Clone, Debug)]
pub enum Undo {
    /// A meta was created: pop it.
    MetaCreated,
    /// Restore a meta's previous instantiation.  Also used for the path
    /// compression of instantiation chains, which is semantically neutral *except* under
    /// rollback — if the target's solution is undone, a compressed source
    /// would be wrongly solved.
    MetaInstantiation(MetaId, MetaInstantiation),
    MetaFrozen(MetaId, Frozen),
    /// `Occurs.metaCheck` promotes a meta's modality.
    MetaInfoModality(MetaId, agda_syntax::common::Modality),
    MetaTwin(MetaId, Option<MetaId>),
    MetaOpen(MetaId, bool),
    ConstraintAdded(ConstraintId),
    ConstraintBlocker(ConstraintId, Blocker),
    ConstraintMoved {
        c: ConstraintId,
        from: Queue,
        to: Queue,
    },
    /// A constraint was registered in the wake-up index under a meta.
    ConstraintIndexed(MetaId, ConstraintId),
    /// [`TCState::take_awake_constraint`] popped a constraint off the front of
    /// the awake queue; undoing puts it back at the front.
    ///
    /// # Why this record has to exist
    ///
    /// Taking a constraint off the queue is the one queue operation that used
    /// to be unjournaled, and it is the one that *loses* work rather than
    /// adding it.  A speculative branch that drains the awake queue and is
    /// then rolled back undoes every *effect* of solving those constraints —
    /// and, without this, leaves them off the queue as well.  The constraint
    /// is then neither awake nor sleeping, so
    /// [`TCState::constraint_is_live`] says `false` and `agda-cli`'s audit
    /// counts it as discharged: a constraint that was never solved,
    /// silently dropped.  That is a wrong accept, and
    /// `instance_arguments::filter_resetting_state` rolls back around a
    /// `solveAwakeConstraints'` on every candidate, so it is reachable.
    ///
    /// The journal is replayed in reverse, and the pop is from the front, so
    /// pushing to the front restores the original order exactly.
    ///
    /// The second field is the position it was taken from:
    /// `takeAwakeConstraint' p` (`Monad/Constraints.hs:133`) takes the first
    /// constraint satisfying `p`, which need not be the head.
    ConstraintTaken(ConstraintId, u32),
    /// `stealConstraints` retagged a constraint with an extra problem.
    ConstraintStolen(ConstraintId, ProblemId),
    /// [`TCState::retire_constraint`] removed a solved constraint from
    /// `by_problem[p]` at this position: put it back there.
    ConstraintRetired(ConstraintId, ProblemId, u32),
    /// [`Constraints::always_sleeping`] before a change.
    AlwaysSleeping(Vec<ConstraintId>),
    /// The awake queue before [`TCState::hold_constraints_where`] took the
    /// held constraints out of it, or before
    /// [`TCState::release_held_constraints`] put them back at its front.
    AwakeQueue(AwakeQueue),
    /// A constraint's bit in the sleeping set before a hold or a release
    /// changed it.
    SleepBit(ConstraintId, bool),
    /// `listenToMeta (EtaExpand m) x` added `m` to `x`'s listeners.
    EtaListenerAdded(MetaId, MetaId),
    /// `etaExpandListeners x` took (and cleared) `x`'s listeners.
    EtaListenersTaken(MetaId, Vec<MetaId>),
    /// `listenToMeta (CheckConstraint i c) x` registered `c` (pushed onto the
    /// arena by the [`Undo::ConstraintAdded`] before it) on `x`.
    CheckListenerAdded(MetaId, ConstraintId),
    /// `etaExpandListeners x` took (and cleared) `x`'s `CheckConstraint`
    /// listeners.
    CheckListenersTaken(MetaId, Vec<ConstraintId>),
    /// `wakeupListener (CheckConstraint _ c)` put `c` at the head of the
    /// awake queue.
    ListenerWoken(ConstraintId),
    /// A definition was appended to the signature.  The second field is the
    /// [`DefId`] `by_name` was pointing at *before*, which is `Some` exactly
    /// when the name is being re-registered — `checkDataDef` promoting a
    /// `DataOrRecSig` to a `Datatype`, say.  Rolling back by *removing* the
    /// `by_name` entry would delete the signature the earlier pass put there;
    /// the previous binding has to be restored instead.
    DefAdded(DefId, Option<DefId>),
    /// A later-filled `Defn` field.
    DefField(DefId, Box<DefnPatch>),
    /// A `disambiguated_names` entry was set: restore the previous one at
    /// that key (`None`: there was none).
    DisambiguatedName(u32, Option<Box<DisambiguatedEntry>>),
    InstanceAdded(QNameId, DefId),
    /// `deleteFromDT` of a re-added instance (`readdTypedInstance`): put it
    /// back under its class.
    InstanceRemoved(QNameId, DefId),
    /// `addUnknownInstance` / `clearUnknownInstance`: the instance's previous
    /// membership of [`TCState::pending_instances`].
    PendingInstance(QNameId, bool),
    InteractionPoint(InteractionId, Box<InteractionPointPatch>),
    /// `tryAddBoundary`'s `modifyInteractionPoints`: the face's previous
    /// entry in the point's `ipBoundary`.
    InteractionPointBoundary(InteractionId, Box<(Vec<(u32, bool)>, Option<TermId>)>),
    /// [`TCState::ip_boundary_unknown`]'s previous value.
    IpBoundaryUnknown(bool),
    Flag(StateFlag, bool),
    Fresh(Counter, u32),
    MutualBlockAdded(MutualId),
    /// `setMutualBlock`: a name joined a mutual block's name set.
    MutualBlockMember(MutualId, QNameId),
    CheckpointAdded,
    /// `addSection'` inserted into `sigSections`.  There is no "previous
    /// value" field because [`TCState::add_section`] refuses to overwrite one
    /// (upstream's `__IMPOSSIBLE__`) and is a no-op when the content is
    /// identical, so the entry this undoes is always the one that created it.
    SectionAdded(ModuleId),
    /// [`PrintSites::call_terms`] grew from this length.
    CallTermAdded(u32),
}

/// A forward record: a mutation [`TCState::redo_since`] captured, to be made
/// again by [`TCState::apply_redo`].
#[derive(Clone, Debug)]
pub enum Redo {
    /// A meta, as it is now, with its display site.
    MetaPush(Box<MetaVariable>, Option<Box<MetaSite>>),
    MetaInstantiation(MetaId, MetaInstantiation),
    MetaFrozen(MetaId, Frozen),
    MetaInfoModality(MetaId, agda_syntax::common::Modality),
    MetaTwin(MetaId, Option<MetaId>),
    Flag(StateFlag, bool),
    Fresh(Counter, u32),
    /// A checkpoint: its parent and relative substitution.
    Checkpoint(crate::monad::context::CheckpointId, crate::syntax_internal::SubstId),
    /// `listenToMeta (EtaExpand m) x`, re-registered.
    EtaListenerAdded(MetaId, MetaId),
    /// `etaExpandListeners x`'s take, re-taken.
    EtaListenersTaken(MetaId),
    /// A `disambiguated_names` entry.
    DisambiguatedName(u32, Box<DisambiguatedEntry>),
    /// [`Constraints::always_sleeping`] as the segment left it.
    AlwaysSleeping(Vec<ConstraintId>),
}

/// What [`TCState::hold_constraints_where`] took out of the queues: the awake
/// ones in queue order, the sleeping ones most recently parked first.
#[derive(Debug, Default)]
pub struct HeldConstraints {
    awake: Vec<ConstraintId>,
    asleep: Vec<ConstraintId>,
}

impl HeldConstraints {
    /// The held constraints, awake first (`takeConstraints`' result order).
    #[must_use]
    pub fn ids(&self) -> Vec<ConstraintId> {
        self.awake.iter().chain(self.asleep.iter()).copied().collect()
    }
}

/// Which queue a constraint is in.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Queue {
    Awake,
    Sleeping,
}

/// The backtrackable boolean flags of `TCState`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StateFlag {
    /// `stPostConsideringInstance`.
    ConsideringInstance,
    /// `stPostInstantiateBlocking`.
    InstantiateBlocking,
    /// `stPostAreWeCaching`.
    AreWeCaching,
    /// `stPostInstanceHack` (`Monad/Base.hs:412`): try every instance
    /// candidate even where the discrimination tree lookup is blocked
    /// (`shouldBlockOverlap`, `InstanceArguments.hs:206`).
    InstanceHack,
    /// `stPostPostponeInstanceSearch`: hold instance search until the
    /// enclosing application has finished elaborating
    /// (`postponeInstanceConstraints`, `InstanceArguments.hs:1052`, from
    /// `Rules/Application.hs:125`).
    ///
    /// `w = meth (cons true nil)` inserts `?A : Set` and the instance meta
    /// `?c : Cls ?A` *before* the visible argument is checked.  Checking
    /// `cons true nil` assigns a meta, `assign` calls `wakeupConstraints`, and
    /// the awake `FindInstance` on `?c` runs with `?A` still unsolved, when
    /// `Cls ?A` matches *every* instance of `Cls`.  While the flag is set
    /// `findInstance'` refuses to search, and the wrapper flushes every held
    /// instance constraint when the application is done.
    PostponeInstanceSearch,
}

/// The `stPostFresh*` counters, and this port's own [`Counter::DeclProblem`].
/// All but `Name` are journaled.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Counter {
    Meta,
    Problem,
    Checkpoint,
    Mutual,
    Interaction,
    Name,
    OpaqueBlock,
    /// The problems this port opens around each declaration
    /// (`rules::decl::in_declaration_`), which upstream does not have: a
    /// supply of their own, so that upstream's `ProblemId` supply
    /// ([`Counter::Problem`]) draws what `fresh` draws there and a problem
    /// prints with upstream's number ([`TCState::problem_number`]).  Their
    /// ids start at [`DECL_PROBLEM_BASE`].
    DeclProblem,
    /// `stPostFreshInt` (`fresh :: TCM Int`), which only
    /// `checkSharpApplication` draws from (`Rules/Application.hs:1664`): the
    /// `i` of the fresh `♯-i`.  Restarted with each module's check
    /// ([`TCState::enter_tc_name_space`]), as the post-scope state is.
    Int,
}

/// One entry of [`PrintSites::call_terms`].
#[derive(Clone, Debug)]
pub struct CallTerm {
    /// The head, a member of the mutual block being checked.
    pub target: QNameId,
    /// Where the head was written (`getRange x` of `inferHeadDef`).
    pub range: agda_syntax::position::Range,
    /// The application it elaborated to, promoted; its metas are those of
    /// the elaboration, instantiated where it is read.
    pub term: crate::syntax_internal::TermId,
    /// The length of the context it was elaborated in.
    pub context: u32,
    /// The clause it was elaborated in ([`PrintSites::current_clause`]).
    pub clause: Option<agda_syntax::position::Range>,
}

/// The first id of a [`Counter::DeclProblem`] problem: far above any
/// upstream `ProblemId` a module draws, and never printed.
pub const DECL_PROBLEM_BASE: u64 = 1 << 48;

/// A staged `Defn` field being filled in by a later pass.
///
/// `funCompiled`, `funMutual`, `funTerminates`, `dataMutual`,
/// `clauseUnreachable` are `Maybe`-as-"not yet computed".  That is *staged
/// filling-in*, not laziness, so they are `Option<T>` with the same semantics
/// and the write is journaled.
#[derive(Clone, Debug)]
pub enum DefnPatch {
    FunCompiled(Option<CCId>),
    FunTerminates(Option<bool>),
    FunMutual(Option<Box<[QNameId]>>),
    FunClauses(Box<[Clause]>),
    DataCons(Box<[QNameId]>),
    /// The path constructors of a higher inductive type (`dataHIT`, kept as
    /// the list `consOfHIT` is answered from).
    DataPathCons(Box<[QNameId]>),
    /// `dataTranspIx`: the generated `transpX-D` of an indexed family
    /// (`defineTranspIx`, `Rules/Data.hs:720`).
    DataTranspIx(Option<QNameId>),
    DataMutual(Option<Box<[QNameId]>>),
    /// `recMutual`.
    RecMutual(Option<Box<[QNameId]>>),
    /// `positivity_checked` on a `Datatype` or a `Record`: `true` only where
    /// `decide_positivity` returned `StrictlyPositive`, i.e. actually decided.
    PositivityChecked(bool),
    /// [`RecordData::termination_off`], written by `term_mutual`'s
    /// `--no-termination-check` exit.
    RecTerminationOff(bool),
    /// `funInline`, written by `checkPragma`'s `markInline` (`Rules/Decl.hs:845`).
    FunInline(bool),
    /// `funExtLam`, written by `rules::def::check_extended_lambda` once
    /// `checkFunDef'` has landed the clauses (upstream hands `Just
    /// (ExtLamInfo lamMod False empty)` to `checkFunDef'` instead).
    FunExtLam(Option<(u32, u32)>),
    /// `funInv`, reset to `NotInjective` by `updateDefsForRewrites`
    /// (`Monad/State.hs:296`) when a rewrite rule is added for the function.
    FunInv(crate::injectivity::FunctionInverse),
    /// [`FunctionFlags::TERMINATION_CANCELLED`], written by `termMutual`'s
    /// `TERMINATING` / `NON_TERMINATING` arms.
    FunTerminationCancelled(bool),
    /// `conInline`, written by `checkPragma`'s `InlinePragma` arm for a
    /// constructor of a record that allows copattern matching (`Rules/Decl.hs:846`).
    ConInline(bool),
    /// `axiomConstTransp`, written by `setConstTranspAxiom`
    /// (`Rules/Builtin.hs:871`) and read by `primTransHComp`
    /// (`Primitive/Cubical.hs:580`).
    AxiomConstTransp(bool),
    /// `recTerminates`, written by `setTerminates` for a `Record`.
    ///
    /// The `Defn::Function` half of `setTerminates` has had a variant here
    /// since this enum existed; this one was missing, so `RecordData::
    /// terminates` stayed `None` forever while `agda-cli`'s post-pass audit
    /// (`typecheck::audit`'s `termination_ran`, which reads
    /// `r.terminates != Some(true)`) refused every signature containing a
    /// record.  A reader with no writer.  The writer is
    /// `termination::term_check::set_terminates`, and it can only write
    /// `Some(true)` where `termFunction` concluded `Terminates` for that
    /// record — which before `term_function` existed it never did, because
    /// `termRecTel` never ran.
    RecTerminates(Option<bool>),
    /// `recEtaEquality'`.  `unguardedRecord` switches eta off once the
    /// positivity checker has found the record unguardedly recursive.
    RecEta(EtaEquality),
    RecComp(Option<QNameId>),
    /// `defCopatternLHS`, written by `Monad/Signature.hs`'s `addClauses`:
    ///
    /// ```haskell
    /// updateDefCopatternLHS (|| isCopatternLHS cls)
    /// isCopatternLHS = any (any (isJust . A.isProjP) . namedClausePats)
    /// ```
    ///
    /// This port has no `addClauses`: `Rules/Def.hs`'s `checkFunDefS` builds
    /// the whole clause list and hands it to `add_definition` in one go, so
    /// the flag is patched in immediately afterwards, from the same list.  It
    /// has two readers — `reduce::reduction_kind`, which classifies the
    /// definition as `COPATTERN` rather than `FUNCTION`, and
    /// `conversion::uses_copatterns`, which stops `is_neutral` from calling a
    /// copattern-defined `Def` neutral when it can still reduce under a
    /// projection.
    DefCopatternLHS(bool),
    /// `defInjective`, written by `checkPragma`'s `markInjective`
    /// (`Rules/Decl.hs:830`).  The pragma itself is still refused; the flag
    /// is set first so that the unifier's certificate
    /// (`rules::lhs::unify::incomplete_at`) sees the head as injective even
    /// if checking carries on past the refusal.
    DefInjective(bool),
    /// `defBlocked`, and the other `Definition`-level fields; one variant per
    /// field as they are needed.
    DefBlocked(Blocker),
    /// `defArgOccurrences`, written by `setArgOccurrences` at the end of
    /// `checkStrictlyPositive`.
    DefArgOccurrences(Vec<Occurrence>),
    /// `defMatchable`: the heads of rewrite rules whose patterns match on this
    /// definition (`setMatchableSymbols'`, `Monad/State.hs:323`).
    DefMatchable(FxHashSet<QNameId>),
    /// `defPolarity`, written by `setPolarity` in
    /// [`crate::polarity::compute_polarity`], which runs immediately after
    /// `checkStrictlyPositive` on the same mutual block.
    DefPolarity(Box<[Polarity]>),
    /// `updateTheDef (const d)`: replace the whole `theDef`, journaling the one
    /// it replaced.
    ///
    /// Every other variant names a *field*, deliberately: a pass that fills in
    /// `funCompiled` must not be able to change what kind of definition it is
    /// looking at.  This one replaces the lot, and exists for the upstream site
    /// that genuinely does that — `Rules/Builtin.hs`'s `BuiltinPrim` arm
    /// rewrites the `Axiom` a `primitive`-flavoured builtin was declared as
    /// into a `Primitive`, keeping its clauses and compiled tree
    /// (`addConstant qx $ info { theDef = Primitive{…} }`).
    TheDef(Box<Defn>),
    /// `defType`.
    ///
    /// **Added for `TypeChecking/Generalize.hs`.**  `createGenRecordType` puts
    /// the generalisation record, its constructor and its fields into the
    /// signature with `__DUMMY_TYPE__`s, because their real types cannot be
    /// written down until the telescope those very definitions are used to
    /// compute is known; `fillInGenRecordDetails` then does upstream's
    /// `modifyGlobalDefinition q $ \d -> d { defType = ty }`.  Journaled like
    /// every other field write, so a failed generalisation leaves no
    /// half-typed record behind.
    DefType(crate::syntax_internal::Persistent<Type>),
    /// `recTel`, for the same reason as [`DefnPatch::DefType`]:
    /// `createGenRecordType` writes a dummy telescope of the right length and
    /// `fillInGenRecordDetails` replaces it with parameters `abstract` fields.
    RecTel(Telescope),
    /// `defInstance`, written by `addTypedInstance'`
    /// (`InstanceArguments.hs:1137`: `modifyGlobalDefinition x $ \ d -> d {
    /// defInstance = Just (InstanceInfo n DefaultOverlap) }`).  Its readers
    /// are `copyDef` — the copy of an instance is an instance (issue #5583)
    /// — and the interface writer.
    DefInstance(Option<QNameId>),
    /// `defInstance`'s `instanceOverlap`, written by `checkPragma`'s
    /// `OverlapPragma` arm (`Rules/Decl.hs:864`).
    DefInstanceOverlap(agda_syntax::common::OverlapMode),
    /// [`Definition::instance_key`], written with `DefInstance`.
    DefInstanceKey(Option<Rc<[crate::discrim_tree::Key]>>),
    /// `defDisplay`, cleared by `makeProjection` (`ProjectionLike.hs:326`).
    DefDisplay(Box<[DisplayForm]>),
    /// [`FunctionFlags::NEVER_PROJECTION`], written by `checkPragma`'s
    /// `NotProjectionLikePragma` arm (`Rules/Decl.hs:836`).
    FunNeverProjection(bool),
    /// One [`FunctionFlags`] bit with no reader in the checker: `funStatic`
    /// (`markStatic`) or `funFirstOrder` (`markFirstOrder`), written by
    /// `checkPragma` (`Rules/Decl.hs:828`, `:834`).
    FunFlag(u16, bool),
}

#[derive(Clone, Debug)]
pub struct InteractionPointPatch {
    pub solution: Option<MetaId>,
}

/* -------------------------------------------------------------------------- */
/* The meta store                                                             */
/* -------------------------------------------------------------------------- */

/// A meta's solution.
///
/// # Deviation from the Haskell original
///
/// None in shape — but note what the shape *is*, because it is subtle and
/// must be ported exactly.  A solution is **not** a closed
/// lambda:
///
/// ```haskell
/// data Instantiation = Instantiation { instTel :: [Arg String], instBody :: Term }
/// ```
///
/// and `instantiate'` handles both under- and over-application against
/// `instTel`.  The specification comment upstream gives the equation it must
/// satisfy; [`MetaStore::instantiation_spec`] states it and a test checks it.
#[derive(Clone, PartialEq, Debug)]
pub struct Instantiation {
    /// `instTel`: the names and argument info of the parameters the body
    /// abstracts over.
    pub tel: Box<[Arg<Symbol>]>,
    /// `instBody`.
    pub body: Persistent<TermId>,
}

/// `stPostOpenMetaStore` + `stPostSolvedMetaStore` + `stPreImportedMetaStore`.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps two `Map MetaId MetaVariable` and *moves* a record between
/// them when its open/solved status changes.  Here the store is one dense
/// `Vec` and the partition is a bitset:
///
/// * O(1) instead of O(log n) lookup, no tree nodes, no hashing;
/// * rolling back "a meta was created" is `truncate`;
/// * `isOpenMeta` is a bit test and "iterate the unsolved metas" is a bitset
///   scan, which are the only two queries the partition ever served.
#[derive(Default)]
pub struct MetaStore {
    local: Vec<MetaVariable>,
    /// Membership of the open set.  Replaces upstream's two-map split.
    open: Vec<u64>,
    /// Solutions, in a side table so that [`MetaVariable`] stays small.
    instantiations: Vec<Instantiation>,
    /// Postponed type-checking problems, likewise.
    ///
    /// The second component is the **variable environment** the problem was
    /// postponed in, i.e. `Env::vars`.
    ///
    /// # Why the context id is not enough
    ///
    /// Upstream's `Closure` pins `envContext`, which is a list of
    /// `Dom (Name, Type)` — the abstract `Name`s are *in* it, so `enterClosure`
    /// restores name resolution for free.  This port splits the two: the
    /// interned [`ContextId`] carries only the printable [`agda_utils::Symbol`]
    /// and the `Dom`, and the `NameId -> de Bruijn slot` map that
    /// `rules::get_var_info` consults is `Env::vars`, a separate stack.  So a
    /// closure that restores only the context re-runs the elaborator with the
    /// right types and **no names**, and the first `A.Var` in the postponed
    /// expression is "variable x is not in scope" on a correct program.
    ///
    /// That is a hole a postponed *type-checking problem* falls into and a
    /// postponed *constraint* does not: a constraint's value is internal
    /// syntax, which has no names left in it.  So the environment is stored
    /// here, beside the problem, rather than on `Closure` where every
    /// constraint would pay for it.
    ///
    /// The `bool` is `envSolvingConstraints` of `clEnv`, which `enterClosure`
    /// restores too (see `rules::solve_postponed`).
    problems: Vec<(
        Closure<TypeCheckingProblem>,
        Option<std::rc::Rc<crate::rules::VarStack>>,
        bool,
    )>,
    /// `stPreImportedMetaStore`: metas read out of an interface.
    remote: FxHashMap<MetaId, RemoteMetaVariable>,
    /// The permutation and name suggestion that most metas do not have.
    aux: Vec<MetaAux>,
    /// `mvListeners`, the `EtaExpand` half: `x ↦ [m, …]` when `m`'s
    /// `etaExpandMetaSafe` was blocked on `x` (`listenToMeta (EtaExpand m) x`,
    /// `MetaVars.hs:683`).  Keyed on the *listened-to* meta, as upstream's
    /// field is, and kept out of [`MetaVariable`] because almost no meta has
    /// one.  The `CheckConstraint` half is [`Constraints::check_listeners`].
    eta_listeners: FxHashMap<MetaId, Vec<MetaId>>,
}

/// `RemoteMetaVariable`.
#[derive(Clone, PartialEq, Debug)]
pub struct RemoteMetaVariable {
    pub instantiation: Option<InstantiationId>,
    pub modality: agda_syntax::common::Modality,
    pub judgement: Judgement,
}

/// The rarely-present half of a meta.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct MetaAux {
    pub permutation: Option<Box<[u32]>>,
    pub name_suggestion: Option<Symbol>,
}

/// `TypeCheckingProblem`, **defunctionalised**.
///
/// # Deviation from the Haskell original
///
/// Upstream's constructors carry Haskell continuations:
///
/// ```haskell
/// | CheckArgs Comparison ExpandHidden A.Expr [NamedArg A.Expr] Type Type
///             (ArgsCheckState CheckedTarget -> TCM Term)
/// ```
///
/// A `Box<dyn FnOnce>` would work but is a retention hazard — the closure
/// captures whatever it captures, invisibly — and cannot be serialised.  So the
/// continuation is an explicit enum and the whole problem is plain data:
/// storable, `Debug`-printable, serialisable, pinning nothing.
///
/// # Where the design was wrong
///
/// The design predicted the continuation enum would be
/// `{ Return, CoerceTo(Type), ApplyTo(Term), ConstructorAt { con, data_ty } }`.
/// It is not.  The two call sites that actually build a `CheckArgs`
/// continuation — `Rules/Application.hs`'s `checkHeadApplication.defaultResult'`
/// (line 438) and `inferApplication` (line 275) — both capture the **head
/// function** `Elims -> Term` that `inferHead` returns.  That is a *function*,
/// not a term: a constructor head drops its parameters and a projection head
/// drops and re-orders them, so a `Persistent<TermId>` cannot express it.  The
/// head function therefore needs its own defunctionalisation, [`HeadApp`], and
/// once it has one the continuation collapses to two variants that differ only
/// in whether the result is coerced.  Its `CoerceTo` and `ConstructorAt` do
/// not occur at any call site.
///
/// The target type is not in the continuation either: it is already
/// `CheckArgs::ty1`, exactly as upstream's `checkArguments` passes `t` to both
/// `checkArgumentsE` and `k`.
#[derive(Clone, PartialEq, Debug)]
pub enum TypeCheckingProblem {
    /// `CheckExpr cmp e t`.
    CheckExpr {
        cmp: crate::monad::base::Comparison,
        expr: ExprRef,
        ty: Persistent<Type>,
    },
    /// `CheckArgs cmp eh hd args t0 t1 k`.
    CheckArgs {
        cmp: crate::monad::base::Comparison,
        /// `ExpandHidden`: insert trailing hidden arguments?
        expand_last: bool,
        /// The *partially applied* head, i.e. upstream's `acFun` — the head
        /// with the already-checked prefix applied to it, which is what
        /// `postponeArgs` passes on as its `fun`.
        head: ExprRef,
        /// The arguments still to check.
        args: ArgsRef,
        /// `acCheckedArgs`: the spine checked before the block, which the
        /// continuation's head must still be applied to.
        ///
        /// A `Box<[Elim]>` rather than an
        /// [`Elims`](crate::syntax_internal::Elims) handle, and for the same
        /// reason [`Constraint::ElimCmp`] is: an `Elims` is a `(start, len)`
        /// pair into one tier's slab and a postponed problem outlives the
        /// scratch tier.  The elements must be persistent.
        prefix: Box<[crate::syntax_internal::Elim]>,
        /// `t1`: the type of `head` after the checked prefix.
        ty0: Persistent<Type>,
        /// `t`: the expected type of the whole application.
        ty1: Persistent<Type>,
        k: ArgsContinuation,
    },
    /// `CheckProjAppToKnownPrincipalArg cmp e o ds hd args t k v0 pt patm`.
    ///
    /// `o` and `ds` are read back off `head` (the `A.Proj`), and `e` is not
    /// needed: resumption is
    /// [`crate::rules::proj_app::check_proj_app_to_known_principal_arg`].
    CheckProjAppToKnownPrincipalArg {
        cmp: crate::monad::base::Comparison,
        head: ExprRef,
        args: ArgsRef,
        /// `t`: the expected type (a fresh type meta in inference mode).
        ty: Persistent<Type>,
        /// `k`: the principal argument's position in `args`.
        k: u32,
        /// `v0`: the principal argument's value, already inferred.
        v0: Persistent<TermId>,
        /// `pt`: its inferred type.
        pt: Persistent<Type>,
        /// `PrincipalArgTypeMetas`: the metas for its leading hidden
        /// arguments (persistent elements; see `CheckArgs::prefix`), and the
        /// type after them.  Reused on resumption (issue #4924).
        vargs: Box<[crate::syntax_internal::Elim]>,
        ta: Persistent<Type>,
    },
    /// `CheckLambda cmp args body target`.
    ///
    /// Upstream's two `postpone` paths inside `checkLambda'` both *rebuild the
    /// lambda* and post a `CheckExpr`, so the only producer of this constructor
    /// is `splitImplicitBinderT`'s postponement, which is not ported.  The
    /// payload is therefore the reassembled `A.Lam`, which is what a resumption
    /// needs anyway.
    CheckLambda {
        cmp: crate::monad::base::Comparison,
        lam: ExprRef,
        target: Persistent<Type>,
    },
    /// `DoQuoteTerm cmp et t`, resumed by `rules::term::do_quote_term`.
    DoQuoteTerm {
        cmp: crate::monad::base::Comparison,
        term: Persistent<TermId>,
        ty: Persistent<Type>,
    },
    /// `DisambiguateConstructor bcd k`.
    ///
    /// Upstream's continuation is `ConHead -> TCM Term`, and both call sites
    /// instantiate it with `checkConstructorApplication cmp e t · hd args`.  So
    /// this continuation is not a separate enum at all: it *is* the application
    /// being checked, which is here as `cmp`/`head`/`args`/`ty`.  Nor is `bcd`:
    /// its candidate list is stage 1 of `disambiguateConstructor`, which is
    /// idempotent, so resumption
    /// ([`crate::rules::application::check_ambiguous_constructor_application`])
    /// recomputes it from `head`, the `A.Con` of the ambiguous name.
    DisambiguateConstructor {
        cmp: crate::monad::base::Comparison,
        head: ExprRef,
        args: ArgsRef,
        ty: Persistent<Type>,
    },
}

/// The head function `Elims -> Term` that `inferHead` returns, as data.
///
/// This is the piece the design missed; see [`TypeCheckingProblem`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HeadApp {
    /// `\es -> Def x es`.
    Def(QNameId),
    /// `\es -> Con c ConOCon (drop n es)`: a constructor drops its parameters.
    Con {
        con: crate::syntax_internal::ConHeadId,
        /// `conPars`.
        drop_pars: u32,
    },
    /// ``\es -> u `applyE` es``, for a head whose term is already built — a
    /// variable, a metavariable, or anything `inferExpr` handled.
    Term(Persistent<TermId>),
}

/// The continuation `CheckArgs` carries, as data.
///
/// Two variants, one per call site in `Rules/Application.hs`.  See
/// [`TypeCheckingProblem`] for why the four-variant guess does not match.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum ArgsContinuation {
    /// `checkHeadApplication.defaultResult'`: apply the head to the checked
    /// spine, then `coerce' cmp checkedTarget v t1 t`.
    CoerceHead(HeadApp),
    /// `inferApplication`: apply the head to the checked spine and stop —
    /// inference has no expected type to coerce to.
    ApplyHead(HeadApp),
}

impl ArgsContinuation {
    #[must_use]
    pub fn head(self) -> HeadApp {
        match self {
            ArgsContinuation::CoerceHead(h) | ArgsContinuation::ApplyHead(h) => h,
        }
    }
}

/// A handle into [`crate::rules::ExprArena`], so that a postponed problem holds
/// no owned expression tree and pins no heap.
///
/// # How this became real
///
/// The design left this as "an opaque index" with an *interface request* attached:
/// "`agda-syntax` does not currently expose such a handle; the abstract syntax
/// is an owned tree.  Ask for `ExprId` before Wave 4 starts."  The request was
/// not granted and, on inspection, should not be: making the whole abstract
/// syntax arena-allocated would mean rewriting `ConcreteToAbstract`, and the
/// type checker does not need it.  Instead the rules pass `&a::Expr` borrowed
/// from the declaration being checked — no handle at all on the hot path — and
/// intern into [`crate::rules::ExprArena`] only when a problem is actually
/// postponed, which is rare.  The arena is append-only and is deliberately
/// *not* journaled, so a handle stored in a meta can never dangle across a
/// rollback.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ExprRef(pub u32);

/// A handle to an argument list (`[NamedArg A.Expr]`), for the same reason.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ArgsRef(pub u32);


/* -------------------------------------------------------------------------- */
/* Constraints                                                                */
/* -------------------------------------------------------------------------- */

/// How a [`Constraint::ValueCmp`] compares its two sides: upstream's
/// `CompareAs`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `CompareAs` is `AsTermsOf Type | AsSizes | AsTypes`, i.e. the
/// type is *inside* the constructor.  Here the type stays in
/// [`Constraint::ValueCmp`]'s `ty` field and this is the three-way tag, so
/// that the common `AsTermsOf` case costs no extra word and `AsSizes`/`AsTypes`
/// (which upstream carries no type for) can leave `ty` holding a dummy the
/// solver never reads.  [`crate::conversion::CompareAs`] is the view that puts
/// the two back together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CompareAsKind {
    /// `AsTermsOf a`: the `ty` field is `a`.
    TermsOf,
    /// `AsSizes`: `ty` is meaningless.
    Sizes,
    /// `AsTypes`: `ty` is meaningless.
    Types,
}

/// A saved [`crate::rules::VarStack`], compared by *identity*.
///
/// [`Constraint`] derives `PartialEq`; two closures over the same stack are
/// the same environment, and two different stacks are treated as different
/// even if they happen to bind the same things.  Never "equal by accident".
#[derive(Clone, Debug, Default)]
pub struct SavedVars(pub Option<std::rc::Rc<crate::rules::VarStack>>);

impl PartialEq for SavedVars {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

/// A saved cold environment, compared by pointer like [`SavedVars`].
#[derive(Clone, Debug)]
pub struct SavedCold(pub std::rc::Rc<crate::monad::base::ColdEnv>);

impl PartialEq for SavedCold {
    fn eq(&self, other: &Self) -> bool {
        std::rc::Rc::ptr_eq(&self.0, &other.0)
    }
}

/// A saved [`TCState::scope_in_scope`] and [`TCState::scope_qualified`],
/// compared by identity like [`SavedVars`].
#[derive(Clone, Debug, Default)]
pub struct SavedScope(
    pub Option<agda_syntax::scope::base::LazyInScopeSet>,
    pub Option<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>>,
    /// [`TCState::scope_serial`].  Not compared: it names the same scope.
    pub u32,
);

impl PartialEq for SavedScope {
    fn eq(&self, other: &Self) -> bool {
        let in_scope = match (&self.0, &other.0) {
            (None, None) => true,
            (Some(a), Some(b)) => a.ptr_eq(b),
            _ => false,
        };
        let full = match (&self.1, &other.1) {
            (None, None) => true,
            (Some(a), Some(b)) => std::rc::Rc::ptr_eq(a, b),
            _ => false,
        };
        in_scope && full
    }
}

/// `Constraint`.  A starting subset; the constraint solver (Wave 3) adds the
/// rest.
#[derive(Clone, PartialEq, Debug)]
pub enum Constraint {
    /// `ValueCmp`.
    ValueCmp {
        cmp: crate::monad::base::Comparison,
        /// `CompareAs`: `as_kind` says whether `ty` is meaningful.
        as_kind: CompareAsKind,
        ty: Persistent<Type>,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
    },
    /// `ValueCmpOnFace`: compare under a cofibration.
    ValueCmpOnFace {
        cmp: crate::monad::base::Comparison,
        /// The face `phi : I`.
        phi: Persistent<TermId>,
        ty: Persistent<Type>,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
    },
    /// `ElimCmp`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// The spines are `Box<[Elim]>` rather than an
    /// [`Elims`](crate::syntax_internal::Elims) handle: an `Elims` is a
    /// `(start, len)` pair into *one* tier's slab, and a constraint outlives
    /// the scratch tier, so storing the handle would dangle the moment the two
    /// spines were built during reduction.  The elements are still arena ids
    /// and must be persistent.
    ElimCmp {
        pols: Box<[Polarity]>,
        fors: Box<[IsForced]>,
        ty: Persistent<Type>,
        head: Persistent<TermId>,
        es1: Box<[crate::syntax_internal::Elim]>,
        es2: Box<[crate::syntax_internal::Elim]>,
    },
    /// `SortCmp`.  The two sides are `Term::Sort` nodes: sorts and terms share
    /// one arena (see [`crate::syntax_internal::NodeTag`]), so a `SortId`
    /// wrapped in a `Sort` node is the cheapest way to get the
    /// [`Persistent`] marker on a sort without a second wrapper type.
    SortCmp {
        cmp: crate::monad::base::Comparison,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
    },
    /// `LevelCmp`.  The two sides are `Term::Level` nodes; see
    /// [`Constraint::SortCmp`].
    LevelCmp {
        cmp: crate::monad::base::Comparison,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
    },
    /// `UnBlock`: wake up when the meta is solved.
    UnBlock(MetaId),
    /// `FindInstance`.
    FindInstance {
        meta: MetaId,
        /// `Maybe [Candidate]`: `None` until a round of the search parks with
        /// a (reduced) list; see [`crate::instance_arguments::find_instance`].
        candidates: Option<crate::instance_arguments::StoredCandidates>,
        /// The name stack in force where the instance meta was created.
        ///
        /// # Deviation from the Haskell original
        ///
        /// Upstream's constraint closure holds the whole `TCEnv`, and with it
        /// `envLetBindings`, which `getContextCands` reads for `let instance`
        /// candidates.  This port's [`crate::monad::base::Closure`] is four
        /// `Copy` handles and does not carry the environment, so the one part
        /// of it instance search reads is carried here instead.  Without it a
        /// re-woken search sees the *waking* site's `let`s — which is both a
        /// missing candidate (an ambiguity resolved: a wrong accept) and a
        /// foreign one.
        vars: SavedVars,
        /// The closure's `clScope`, which `enterClosure` installs with
        /// `withScope_` around the search: the in-scope set where the instance
        /// meta was created (see [`TCState::scope_in_scope`]).
        scope: SavedScope,
    },
    /// `IsEmpty Range Type` (`Monad/Base.hs`): the range is the absurd
    /// pattern's or absurd lambda's (`ensureEmptyType r t`), which
    /// `getRange` of the constraint, the goal buffer's `[ at r ]` and
    /// `constraintsHighlighting` read.
    IsEmpty(RangeId, Persistent<Type>),
    /// `ResolveInstanceHead KwRange QName` (`Monad/Base.hs:1713`): an
    /// instance whose head type was not yet known when it was declared,
    /// re-added once the blocker lifts (`resolveInstanceHead`,
    /// `InstanceArguments.hs:1214`).  `range` stands in for the keyword's.
    ResolveInstanceHead {
        q: QNameId,
        range: crate::monad::base::RangeId,
    },
    /// `CheckFunDef i q cs`: a definition postponed because a pattern's type
    /// was blocked on a meta.  `def` indexes `TCState::exprs`' fun-def store.
    ///
    /// Upstream's closure carries the whole `TCEnv`; this port's carries four
    /// handles, so the parts re-checking a definition reads are kept here:
    /// the name stack, the in-scope set and the cold environment (current
    /// module, mutual block, abstract mode).
    CheckFunDef {
        name: QNameId,
        def: u32,
        vars: SavedVars,
        scope: SavedScope,
        cold: SavedCold,
    },
    /// `HasBiggerSort`.
    HasBiggerSort(Persistent<TermId>),
    /// `CheckDataSort QName Sort` (`Monad/Base.hs:1696`), filed by
    /// [`crate::rules::data::check_data_sort`]'s `postpone` and solved by
    /// re-running it (`Constraints.hs:338`).  The sort is wrapped in a
    /// `Term::Sort` node for the [`Persistent`] marker, as for
    /// [`Constraint::HasBiggerSort`].
    CheckDataSort {
        name: QNameId,
        sort: Persistent<TermId>,
    },
    /// `UsableAtModality WhyCheckModality (Maybe Sort) Modality Term`
    /// (`Monad/Base.hs:1722`), filed by
    /// [`crate::rules::data::usable_at_modality`]'s `catchConstraint` and
    /// solved by re-running it (`Constraints.hs:341`).  `what` is the
    /// constructor the `ConstructorType` check is about (the only
    /// `WhyCheckModality` this port files); the optional sort is wrapped in a
    /// `Term::Sort` node as for [`Constraint::HasBiggerSort`].
    UsableAtModality {
        what: QNameId,
        sort: Option<Persistent<TermId>>,
        modality: agda_syntax::common::Modality,
        term: Persistent<TermId>,
    },
    /// `HasPTSRule (Dom Type) (Abs Sort)` (`Monad/Base.hs:1695`), filed by
    /// `conversion::sorts::has_pts_rule`'s `postpone` and solved by re-running
    /// it.
    ///
    /// # Deviation from the Haskell original: the payload is one `Pi` term
    ///
    /// The pair is packed as `Pi a (Abs x (Sort s))` for the [`Persistent`]
    /// marker: the `Dom` (which carries its sort, upstream's `getSort a`)
    /// and the codomain abstraction, whose body is the sort as a term.
    /// `solve_constraint` destructures it back.  It used to be the stuck
    /// `PiSort` itself, which stopped being lossless when `pi_sort` became
    /// upstream's smart constructor (a non-dependent one is a `FunSort`
    /// and has no domain).
    HasPTSRule(Persistent<TermId>),
    /// `CheckMetaInst`.
    CheckMetaInst(MetaId),
    /// `CheckSizeLtSat Term` (`Monad/Base.hs:1708`), filed by
    /// [`crate::sized_types::check_size_lt_sat`]'s `postpone` and solved by
    /// re-running it (`Constraints.hs:298`).
    CheckSizeLtSat(Persistent<TermId>),
    /// `CheckLockedVars t ty lk lk_ty` (`Monad/Base.hs:1720`): `t : ty`,
    /// `lk : lk_ty` and `t lk` well typed.  `lk_ty` is not read by
    /// `checkLockedVars`, so it is not kept.  Filed by
    /// [`crate::lock::check_locked_vars`]'s `catchConstraint`.
    CheckLockedVars {
        t: Persistent<TermId>,
        ty: Persistent<Type>,
        lk: Persistent<TermId>,
    },
    /// `UnquoteTactic tac hole goal`: a tactic whose `TC` computation blocked
    /// on a meta (`Rules/Term.hs:1723`). As for [`Constraint::CheckFunDef`],
    /// the parts of the environment re-running it reads are kept here.
    UnquoteTactic {
        tac: Persistent<TermId>,
        hole: Persistent<TermId>,
        goal: Persistent<Type>,
        vars: SavedVars,
        scope: SavedScope,
        cold: SavedCold,
    },
}

/// `ProblemConstraint`.
#[derive(Clone, PartialEq, Debug)]
pub struct ProblemConstraint {
    /// `constraintProblems`.
    pub problems: SmallVec<[ProblemId; 2]>,
    /// `constraintUnblocker`.
    pub unblocker: Blocker,
    /// `theConstraint`, with the closure reduced to handles.
    pub constraint: Closure<Constraint>,
    /// The closure's variable names; see [`crate::rules::VarsSnapshot`].
    pub vars: crate::rules::VarsSnapshot,
    /// The closure's depth counters; see [`EnvDepths`].
    pub depths: EnvDepths,
}

/// The counters of `clEnv` that a constraint is solved under.
///
/// Upstream's `enterClosure` (`Monad/Closure.hs:14-20`) restores the whole
/// `TCEnv`.  A [`Closure`] here keeps the context, checkpoint and
/// reducibility; these three are the rest of what decides a verdict: the
/// sub-goals of an instance candidate are `FindInstance` constraints made at
/// `eInstanceDepth + 1` and solved later, from the solver's own (shallower)
/// environment, so without them `--instance-search-depth` never ran out.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct EnvDepths {
    /// `envInstanceDepth`.
    pub instance: u32,
    /// `envInjectivityDepth`.
    pub injectivity: u32,
    /// `envSyntacticEqualityFuel`, as units spent.
    pub syntactic_equality_spent: u32,
}

impl EnvDepths {
    /// The counters of an environment.
    #[must_use]
    pub fn of(cold: &crate::monad::base::ColdEnv) -> EnvDepths {
        EnvDepths {
            instance: cold.instance_depth,
            injectivity: cold.injectivity_depth,
            syntactic_equality_spent: cold.syntactic_equality_spent,
        }
    }
}

/// The constraint arena, queues, and wake-up index.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps `type Constraints = [ProblemConstraint]` and
/// `wakeConstraints` **scans the whole sleeping list**:
///
/// ```haskell
/// wakeConstraintsTCM wake = do
///   c <- useR stSleepingConstraints
///   let (wakeup, sleepin) = partitionEithers $ map checkWakeUp c    -- ALL of them
/// ```
///
/// and `assignTerm` calls it on **every meta assignment**.  That is
/// O(#sleeping constraints) per solved meta — quadratic in the number of metas
/// in a hard elaboration problem, and it shows up in profiles.
///
/// Here the sleeping set is indexed by blocker, so solving meta `x` visits only
/// `by_meta[x]`.  (The design also wanted this to subsume `mvListeners`; it does not:
/// see `MetaStore::eta_listeners` and [`Constraints::check_listeners`].)
/// The awake queue (`stAwakeConstraints`) with a membership count beside it,
/// so that [`TCState::constraint_is_live`] answers in constant time: a
/// linear `contains` on the queue made `getConstraintsForProblem` (called
/// from `check_solved` for every problem) quadratic when many constraints
/// were awake at once.  The order is the queue's alone.
#[derive(Default, Clone, Debug)]
pub struct AwakeQueue {
    q: std::collections::VecDeque<ConstraintId>,
    count: std::collections::HashMap<ConstraintId, u32>,
}

impl AwakeQueue {
    fn add(&mut self, c: ConstraintId) {
        *self.count.entry(c).or_insert(0) += 1;
    }
    fn sub(&mut self, c: ConstraintId) {
        if let std::collections::hash_map::Entry::Occupied(mut e) = self.count.entry(c) {
            *e.get_mut() -= 1;
            if *e.get() == 0 {
                e.remove();
            }
        }
    }
    pub fn iter(&self) -> std::collections::vec_deque::Iter<'_, ConstraintId> {
        self.q.iter()
    }
    #[must_use]
    pub fn len(&self) -> usize {
        self.q.len()
    }
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.q.is_empty()
    }
    #[must_use]
    pub fn contains(&self, c: &ConstraintId) -> bool {
        self.count.contains_key(c)
    }
    pub fn push_front(&mut self, c: ConstraintId) {
        self.add(c);
        self.q.push_front(c);
    }
    pub fn push_back(&mut self, c: ConstraintId) {
        self.add(c);
        self.q.push_back(c);
    }
    pub fn pop_front(&mut self) -> Option<ConstraintId> {
        let c = self.q.pop_front()?;
        self.sub(c);
        Some(c)
    }
    pub fn remove(&mut self, at: usize) -> Option<ConstraintId> {
        let c = self.q.remove(at)?;
        self.sub(c);
        Some(c)
    }
    pub fn insert(&mut self, at: usize, c: ConstraintId) {
        self.add(c);
        self.q.insert(at, c);
    }
    pub fn retain(&mut self, mut keep: impl FnMut(&ConstraintId) -> bool) {
        let mut dropped = Vec::new();
        self.q.retain(|c| {
            let k = keep(c);
            if !k {
                dropped.push(*c);
            }
            k
        });
        for c in dropped {
            self.sub(c);
        }
    }
}

#[derive(Default)]
pub struct Constraints {
    arena: Vec<ProblemConstraint>,
    awake: AwakeQueue,
    /// Membership of the sleeping set, for the predicate wake-ups' scans.
    sleeping: SleepSet,
    by_meta: Vec<SmallVec<[ConstraintId; 2]>>,
    by_problem: FxHashMap<ProblemId, SmallVec<[ConstraintId; 2]>>,
    by_def: FxHashMap<QNameId, SmallVec<[ConstraintId; 2]>>,
    /// When each constraint last went to sleep, as a position in upstream's
    /// `stSleepingConstraints` list: `addConstraintTo` conses onto it
    /// (`Monad/Constraints.hs:243`), so a larger number is nearer the front.
    /// `wakeConstraintsTCM` (`Constraints.hs:121-130`) keeps that list's
    /// order when it appends the woken ones to the awake queue, so the most
    /// recently parked constraint is retried first.  See
    /// [`TCState::order_woken`].
    ///
    /// Not journaled: it only orders, and a rollback that leaves a stale
    /// (larger) number can only reorder retries, never change what is
    /// retried.
    sleep_seq: Vec<u64>,
    next_seq: u64,
    /// Constraints parked asleep on `alwaysUnblock` by
    /// [`TCState::add_constraint`]: woken by the next wake-up of any
    /// kind, as upstream's `wakeIfBlockedOnMeta`/`wakeIfBlockedOnDef`/
    /// `wakeIfBlockedOnProblem` all answer `WakeUp` for `alwaysUnblock`.  A
    /// superset: an entry no longer asleep on `alwaysUnblock` is skipped
    /// when read.
    always_sleeping: Vec<ConstraintId>,
    /// `mvListeners`, the `CheckConstraint` half: `x ↦ [c, …]` for
    /// `listenToMeta (CheckConstraint i c) x` (`MetaVars.hs:600,659`), in
    /// registration order, which is the order of upstream's `Set` (`i` is
    /// `fresh`).  A listener is in the arena but on *neither* queue: nothing
    /// wakes it, nothing takes it and nothing counts it among the constraints
    /// left, until `etaExpandListeners x` puts it at the head of the awake
    /// queue ([`TCState::wake_listener`]).
    ///
    /// The design folded this into the wake-up index, as an ordinary
    /// constraint asleep on `x`.  That is not the same thing: a sleeping
    /// constraint is woken by every wake-up that does not look at blockers
    /// (`wakeupConstraints_`, a predicate wake), and the twin of a blocked
    /// term was then compared with — and solved to — the still-blocked meta.
    check_listeners: FxHashMap<MetaId, Vec<ConstraintId>>,
}

impl Constraints {
    /// `c`'s position in upstream's `stSleepingConstraints` (larger is
    /// nearer the front); see [`Constraints::sleep_seq`].
    pub fn sleep_seq_of(&self, c: ConstraintId) -> u64 {
        self.sleep_seq.get(c.0 as usize).copied().unwrap_or(0)
    }

    /// Record that `c` was just consed onto the sleeping list.
    fn stamp_sleep(&mut self, c: ConstraintId) {
        let i = c.0 as usize;
        if self.sleep_seq.len() <= i {
            self.sleep_seq.resize(i + 1, 0);
        }
        self.next_seq += 1;
        self.sleep_seq[i] = self.next_seq;
    }
}

/* -------------------------------------------------------------------------- */
/* Compiled clauses                                                           */
/* -------------------------------------------------------------------------- */

dense_handle! {
    /// A node in the compiled-clause arena.
    ///
    /// # Interface note
    ///
    /// The tree itself (`CompiledClauses`, `Branches`, `CCDone`) is
    /// being ported in the sibling `compiled_clause` module, so only the
    /// handle lives here: a `Defn` refers to its case tree by id, and nothing
    /// in the monad needs to look inside.  The arena the handle indexes is a
    /// field of [`Signature`], so that a definition's whole case
    /// tree is contiguous.
    CCId
}

/* -------------------------------------------------------------------------- */
/* The signature                                                              */
/* -------------------------------------------------------------------------- */

/// `Definition`.
///
/// # Deviation from the Haskell original
///
/// * All fields strict.  Upstream has 18 with 17 of them lazy; that is not
///   knot-tying, it is Haskell's default.
/// * Terms are `Persistent<_>`, so a scratch id here is a type error.
/// * The subsystem-specific fields are behind `cfg`, so that those
///   `Definition`/`Defn` fields can vanish.  With `rewriting` off,
///   `def_matchable` — a `Set QName` **per definition** — is not merely
///   unused, it is not there.
#[derive(Clone, Debug)]
pub struct Definition {
    pub name: QNameId,
    pub ty: Persistent<Type>,
    /// `defArgInfo`, modality component.
    ///
    /// # Why only the modality, and why it is here at all
    ///
    /// Upstream stores a whole `ArgInfo` on a `Definition`, but only two of
    /// its fields are ever *read back*: `getRelevance` and `getQuantity`, by
    /// `TypeChecking.Modalities`'s `checkRelevance'` / `checkQuantity'` on a
    /// **definition use**.  The hiding and the origin are set from the
    /// declaration and never consulted again — `inferDef` builds its spine
    /// from the *type*, not from `defArgInfo`.  So the field is the
    /// [`Modality`], which is what the guard needs and is `Clone`-cheap.
    ///
    /// This field is the blocker that made `inferDef` **unsound** until it
    /// landed: with nothing to test, `postulate .a : A` followed by `bad = a`
    /// was accepted, where `agda` 2.9.0 reports `[DefinitionIsIrrelevant]`.
    /// It is populated in
    /// [`crate::rules::decl::check_axiom`] — upstream's
    /// `checkAxiom`'s `let info = setModality mod info0` — and read in
    /// [`crate::rules::modality::check_definition_modality`].
    ///
    /// Not feature-gated: no `#[cfg]` may gate a struct
    /// field.  When
    /// [`DialectPolicy::modalities`](crate::dialect::DialectPolicy) is off the
    /// field stays at [`default_modality`]; it is never absent.
    ///
    /// [`default_modality`]: agda_syntax::common::default_modality
    pub modality: Modality,
    /// `defPolarity`.
    pub polarity: Box<[Polarity]>,
    /// `defArgOccurrences`.
    /// `defArgOccurrences`.  Populated by the positivity checker.
    ///
    /// A `Vec`, and `Occurrence` is `crate::positivity::occurrence::Occurrence`
    /// — the same type the termination checker uses.  Neither the type nor this
    /// field is dialect-gated: no `#[cfg]` may gate a struct field,
    /// and the gate for "is the positivity checker run" belongs on
    /// `Rules::Positivity` and on
    /// [`DialectPolicy::positivity`](crate::dialect::DialectPolicy).
    pub arg_occurrences: Vec<Occurrence>,
    /// `defGeneralizedParams`.
    pub generalized_params: Box<[Option<Symbol>]>,
    /// `defDisplay`.
    pub display: Box<[DisplayForm]>,
    pub mutual: MutualId,
    /// `defCompiledRep` is a backend concern.
    pub compiled_rep: Option<Box<CompiledRepresentation>>,
    /// `defInstance`'s `instanceClass`.
    pub instance: Option<QNameId>,
    /// `defInstance`'s `instanceOverlap`: `DefaultOverlap` until an
    /// `OVERLAPPABLE`/`OVERLAPPING`/`OVERLAPS`/`INCOHERENT` pragma sets it
    /// (`Rules/Decl.hs:852`).  Meaningful only when `instance` is `Some`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's `Maybe InstanceInfo` is two fields here, so that the many
    /// sites that only ask "is this an instance, and of what" stay as they
    /// were.
    pub instance_overlap: agda_syntax::common::OverlapMode,
    /// The instance's path in upstream's instance discrimination tree
    /// (`insertDT`, `InstanceArguments.hs:1180`): see
    /// [`crate::discrim_tree`].  `None` for a definition that is not an
    /// instance, or whose path was not computed where it was registered
    /// (then the lookup computes it from the type).
    pub instance_key: Option<Rc<[crate::discrim_tree::Key]>>,
    /// `defCopy`.
    pub copy: bool,
    /// `defMatchable`: the names whose rewrite rules match on this one.
    ///
    /// A `Set` per definition.  It is worth dropping when rewriting
    /// is off, and with the feature off this field does not exist.
    pub matchable: FxHashSet<QNameId>,
    /// `defNoCompilation`.
    pub no_compilation: bool,
    /// `defInjective`.
    pub injective: bool,
    /// `defCopatternLHS`.
    pub copattern_lhs: bool,
    /// `defBlocked`.
    pub blocked: Blocker,
    /// `defLanguage`: which language the definition was checked in.
    pub language: Language,
    /// `theDef`.
    pub the_def: Defn,
}

/// `Defn`.
///
/// # What is deferred
///
/// Upstream's `Defn` has nine constructors and `Function` alone has 15 fields.
/// The variants here are the ones Waves 1–3 dispatch on; the remaining fields
/// are added by the pass that fills them, each with a [`DefnPatch`] variant so
/// that the write is journaled.
#[derive(Clone, Debug)]
pub enum Defn {
    /// `AxiomDefn`.
    Axiom { constr_transp: bool },
    /// `DataOrRecSigDefn`: a signature without a definition yet.
    DataOrRecSig { n_pars: u32 },
    /// `GeneralizableVar NumGeneralizableArgs`.
    ///
    /// `n_gen` is upstream's `SomeGeneralizableArgs n`: how many of the
    /// variable's own leading binders are themselves generalised, so that
    /// `createGenValue` knows how many argument metas to make for it
    /// (`variable ℓ : Level; A : Set ℓ` gives `A` an `n_gen` of 1).
    /// `NoGeneralizableArgs` is `n_gen = 0`: both spellings reach
    /// `createGenValue` as the same `0`.
    GeneralizableVar { n_gen: u32 },
    /// `AbstractDefn`: the definition is hidden by `abstract`.
    AbstractDefn(Box<Defn>),
    /// `FunctionDefn`.
    Function(Box<FunctionData>),
    /// `DatatypeDefn`.
    Datatype(Box<DatatypeData>),
    /// `RecordDefn`.
    Record(Box<RecordData>),
    /// `ConstructorDefn`.
    Constructor(Box<ConstructorData>),
    /// `PrimitiveDefn` and `PrimitiveSortDefn`.
    Primitive(Box<PrimitiveData>),
}

/// The second component of [`FunctionData::ext_lam`] for a pattern-matching
/// lambda that is a cubical system, `ExtLamInfo _ False (Just sys)`
/// (`Monad/Base.hs:2732`); `0` and `1` are `extLamAbsurd` with no system.
pub const EXT_LAM_SYSTEM: u32 = 2;

#[derive(Clone, Debug)]
pub struct FunctionData {
    pub clauses: Box<[Clause]>,
    /// `funCompiled`: `None` until `CompiledClause/Compile.hs` has run.
    pub compiled: Option<CCId>,
    /// `funSplitTree`.
    pub split_tree: Option<CCId>,
    /// `funTreeless`.
    pub treeless: Option<CCId>,
    /// `funMutual`: `None` until the termination checker has run.
    pub mutual: Option<Box<[QNameId]>>,
    /// `funTerminates`: `None` until the termination checker has run.
    pub terminates: Option<bool>,
    pub abstr: IsAbstract,
    pub projection: Option<Box<Projection>>,
    pub flags: FunctionFlags,
    /// `funExtLam`, as `(size (lookupSection extLamModule), extLamAbsurd as
    /// u32)`: the section's size is all `Quote.hs` reads of the module, and
    /// it is the number of leading arguments that are lambda-lifted context.
    /// `extLamSys` (cubical) is not recorded, only that there is one: the
    /// second component is then [`EXT_LAM_SYSTEM`] (and the first is `|Γ|`,
    /// which nothing reads).
    pub ext_lam: Option<(u32, u32)>,
    /// `funWith`.
    pub with: Option<QNameId>,
    /// `funIsKanOp`.
    pub is_kan_op: Option<QNameId>,
    /// `funInv`: the constructor-headedness of the clauses, from
    /// [`crate::injectivity::check_injectivity`].  Serialised (FORMAT_VERSION
    /// 20): an imported definition read back `NotInjective` postponed
    /// comparisons a cold run inverted, so verdicts depended on interfaces.
    pub inv: crate::injectivity::FunctionInverse,
    /// `funOpaque`.
    pub opaque: IsOpaque,
}

#[derive(Clone, Debug)]
pub struct DatatypeData {
    pub n_pars: u32,
    pub n_ixs: u32,
    /// `dataClause`.
    pub clause: Option<Clause>,
    /// `dataCons`: filled in as constructors are checked, hence journaled.
    pub cons: Box<[QNameId]>,
    pub sort: Persistent<Type>,
    pub mutual: Option<Box<[QNameId]>>,
    pub abstr: IsAbstract,
    /// `dataPathCons`.
    pub path_cons: Box<[QNameId]>,
    /// Did `checkPositivity_` actually *decide* this type, or did a
    /// `{-# NO_POSITIVITY_CHECK #-}` pragma cancel it?
    ///
    /// # Why this cannot be read off `mutual`
    ///
    /// [`Self::mutual`] is the footprint the auditor used to read as "the
    /// positivity check ran": `checkPositivity_`'s `setMutual q (sccMap ! q)`.
    /// But upstream runs `setMutual` **whether or not** the check was
    /// cancelled — `check_positivity` calls it outside the
    /// `PositivityPolicy::check` gate, exactly as upstream does — so the
    /// footprint is present either way and cannot tell the two apart.
    ///
    /// Without this field, opening `certifiable_decl`'s gate for the pragma
    /// (the obvious way to collect the cases it blocks) would mint a
    /// certificate whose positivity row says `Ran` for a module whose
    /// positivity check was switched off. That is the
    /// `terminates: Some(true)`-as-a-literal shape, and the gate was the only
    /// thing preventing it.
    ///
    /// `false` therefore means exactly "the user asked us not to check this
    /// one", which `agda` accepts (exit 0) and `agda --safe` rejects
    /// (`SafeFlagNoPositivityCheck`, exit 42) — both measured 2026-09-26.
    pub positivity_checked: bool,
    pub transp: Option<QNameId>,
    /// `dataTranspIx`: `transpX-D`, generated for an indexed family under
    /// `--cubical-compatible` (`defineTranspIx`, `Rules/Data.hs:720`); see
    /// `rules::data_comp`.  Read by `primTransHComp`'s transport at the
    /// family.  The positivity checker does not read it: it rebuilds
    /// `transpX-D`'s occurrences on its own (`plan_transp_ix`).
    pub transp_ix: Option<QNameId>,
    /// Checked under `{-# NO_UNIVERSE_CHECK #-}`: `checkDataDef`'s `uc ==
    /// NoUniverseCheck`, so `fitsIn`'s `fitSort` and `checkIndexSorts` were
    /// skipped (`Rules/Data.hs:178`, `:1813`).  Upstream keeps no such field
    /// (`uc` is an argument, never stored); this is the audit's footprint —
    /// [`Self::positivity_checked`]'s construction for the universe row — and
    /// it is serialised so an importer's audit reports what the defining
    /// module's certificate said.
    pub universe_check_off: bool,
}

#[derive(Clone, Debug)]
pub struct RecordData {
    pub clause: Option<Clause>,
    pub con_head: crate::syntax_internal::ConHeadId,
    pub named_con: bool,
    /// `_recFields`.
    pub fields: Box<[Arg<QNameId>]>,
    /// `_recTel`.
    pub tel: Telescope,
    pub mutual: Option<Box<[QNameId]>>,
    pub eta_equality: EtaEquality,
    /// `_recPatternMatching`.
    pub pattern_matching: bool,
    pub induction: Option<Induction>,
    pub terminates: Option<bool>,
    pub abstr: IsAbstract,
    /// The `RecordData` half of [`DatatypeData::positivity_checked`]; see the
    /// note there.  `RecursiveRecordNeedsInductivity` is the failure a
    /// cancelled check does not look for.
    pub positivity_checked: bool,
    pub comp: Option<QNameId>,
    /// [`DatatypeData::universe_check_off`] for a record (`checkRecDef`'s
    /// `fitsIn IsRecord_ conName uc`, `Rules/Record.hs:290`).
    pub universe_check_off: bool,
    /// `termMutual` left this record's block through its
    /// `--no-termination-check` exit (`ifNotM (optTerminationCheck <$>
    /// pragmaOptions) (return mempty)`), so `recTerminates` stays `Nothing`
    /// as upstream's does.  The function half is
    /// [`FunctionFlags::TERMINATION_CANCELLED`].  Not upstream state: the
    /// audit's footprint, serialised so an importer's audit agrees with the
    /// defining module's certificate.
    pub termination_off: bool,
}

/// `CompKit` (`Monad/Base.hs`): the generated Kan operations of a
/// constructor (`conComp`), either of which may be absent.  Written by
/// `rules::data_comp` (`defineCompData`); read by `primTransHComp`'s
/// `compData`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompKit {
    /// `nameOfTransp`.
    pub transp: Option<QNameId>,
    /// `nameOfHComp`.
    pub hcomp: Option<QNameId>,
}

#[derive(Clone, Debug)]
pub struct ConstructorData {
    pub n_pars: u32,
    /// `conInline`: `{-# INLINE c #-}` on a record constructor. Read by
    /// [`crate::rules::def::record_rhs_to_copatterns`].
    pub inline: bool,
    pub arity: u32,
    pub src_con: crate::syntax_internal::ConHeadId,
    pub data_name: QNameId,
    pub abstr: IsAbstract,
    pub inductive: Induction,
    /// `conComp`.
    pub comp: Option<CompKit>,
    /// `conProj`.
    pub proj: Option<Box<[QNameId]>>,
    /// `conForced`.
    pub forced: Box<[IsForced]>,
    /// `conErased`.
    pub erased: Option<Box<[bool]>>,
    /// `conErasure`.
    pub erasure: bool,
}

#[derive(Clone, Debug)]
pub struct PrimitiveData {
    pub abstr: IsAbstract,
    pub name: Symbol,
    pub clauses: Box<[Clause]>,
    /// `primInv`: the defining function's `funInv`, kept by `BuiltinPrim`
    /// (`Rules/Builtin.hs:819-828`) and read by `functionInverse`.
    pub inv: crate::injectivity::FunctionInverse,
    pub compiled: Option<CCId>,
    pub opaque: IsOpaque,
    /// **Not upstream.**  Evidence that [`Self::clauses`] were coverage-checked.
    ///
    /// # The hole this closes
    ///
    /// `Rules/Builtin.hs`'s `BuiltinPrim` arm *reclassifies* an existing
    /// definition: `{-# BUILTIN NATPLUS _+_ #-}` turns the
    /// [`Defn::Function`] that `checkFunDef` built — clauses, case tree and
    /// all — into a [`Defn::Primitive`] carrying the same clauses and the same
    /// tree.  `crate::compiled_clause::compile_definition` had already run
    /// `crate::coverage` over those clauses and answered `Covered`; that is
    /// what `funCompiled` being `Some` *means* on a non-copy `Function`, and
    /// it is the evidence `agda-cli`'s post-pass audit reads.
    ///
    /// The reclassification threw that reading away, because
    /// `compile_definition` compiles a `Defn::Primitive`'s clauses with
    /// `mt = None` — `Primitive.hs`'s generated clauses are not a coverage
    /// question — so `primCompiled` being `Some` says nothing.  The audit
    /// could not tell the two apart and refused every signature containing
    /// `Agda.Builtin.Nat._+_`, which is every signature that transitively
    /// imports `Agda.Builtin.Nat`: **67 of 1994 `~/agda/test/Succeed` cases,
    /// measured 2026-09-16**, all of them for a check that had run and passed.
    ///
    /// # Why this is a fact and not an assertion
    ///
    /// `true` is written at exactly one place — `rules::builtin`'s
    /// `BuiltinDescriptor::Prim` arm — and only by copying the evidence the
    /// *source* definition already carried, in the same expression that copies
    /// the clauses it is about.  Nothing manufactures it: a `Defn::Primitive`
    /// built from an `Axiom`, from `Primitive.hs`'s table, or by
    /// `serialise`'s decoder for an older image gets `false`, and `false` is
    /// what every other constructor writes.  It travels with the clause list
    /// rather than beside it — a `Definition`-level flag would survive a
    /// `DefnPatch::TheDef` that *changed* the clauses, which is the shape of
    /// the `copy_def_`/`terminates: Some(true)` bug this project has already
    /// had once.
    pub covered: bool,
    /// **Not upstream.**  Evidence that [`Self::clauses`] were
    /// termination-checked, and that the check answered *yes*.
    ///
    /// # The hole this closes
    ///
    /// The same reclassification [`Self::covered`] describes erases the
    /// *termination* evidence too, and erases it in a way that is harder to
    /// see, because the missing evidence does not read as a refusal — it reads
    /// as silence.  `agda-cli`'s post-pass audit (`typecheck::audit`'s
    /// `termination_ran`) recognises a footprint on a [`Defn::Function`] (every
    /// clause carries a `ClauseRecursive` verdict that is not `MaybeRecursive`,
    /// written by `termination::rec_check`'s `mark_recursive` /
    /// `mark_non_recursive`) and on a [`Defn::Record`] (`recTerminates`).  A
    /// [`Defn::Primitive`] matched neither arm, so
    /// `{-# BUILTIN NATPLUS _+_ #-}` left the signature with **no** definition
    /// the route counted: `relevant` stayed 0, the route declined, and the
    /// audit fell back to proving the whole signature's call graph acyclic —
    /// which `_+_` is not.  `Agda/Builtin/Nat.agda` and everything importing it
    /// died on "the call graph has a cycle (`_+_` -> `_+_`)", for a
    /// size-change analysis that had run one microsecond earlier and answered
    /// `Terminates`.
    ///
    /// The *other* half is a wrong accept waiting to happen, and it was live:
    /// with the `Defn::Primitive` skipped entirely, a file that contained any
    /// ordinary non-recursive function beside the reclassified one answered
    /// `Ran` on the strength of that function alone, never having looked at the
    /// only interesting definition in the file.  Counting a `Defn::Primitive`
    /// with clauses as *relevant* is what closes that, and it is why this field
    /// must exist rather than the audit simply skipping the arm.
    ///
    /// # Why this is a fact and not an assertion
    ///
    /// `true` is written at exactly one place — `rules::builtin`'s
    /// `BuiltinDescriptor::Prim` arm — and only by copying the evidence the
    /// *source* definition already carried, in the same expression that copies
    /// the clauses it is about.  It travels with the clause list rather than
    /// beside it, for the reason given on [`Self::covered`].
    ///
    /// It is **not** `funTerminates`.  `rules::def` writes `Some(true)` into
    /// that unconditionally, from a theorem rather than an analysis, which is
    /// exactly the `copy_def_` bug this project has already had once: an
    /// obligation recorded without being discharged.  The evidence copied here
    /// is the `ClauseRecursive` stamp, which only `rec_check` writes and only
    /// after the size-change analysis ran; `funTerminates` is consulted solely
    /// to reject `Some(false)`, a recorded *failure*, precisely as
    /// `termination_ran`'s `Defn::Function` arm does.
    ///
    /// Everything else writes `false`: a `Defn::Primitive` built from an
    /// `Axiom`, from `TypeChecking/Primitive.hs`'s table, by
    /// `rules::decl`'s `checkPrimitive`, or by `serialise`'s decoder for an
    /// image that predates the field (which the shape hash refuses outright).
    pub terminates: bool,
}

/// `FunctionFlags`, upstream's `funStatic`/`funInline`/`funMacro`/… packed.
///
/// `FunStatic` belongs to the backends, so the bit is only defined with
/// the `backends` feature; the accessor vanishes with it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FunctionFlags(pub u16);

impl FunctionFlags {
    pub const ABSTRACT: u16 = 1;
    pub const INLINE: u16 = 2;
    pub const MACRO: u16 = 4;
    pub const FIRST_ORDER: u16 = 8;
    pub const ERASURE: u16 = 16;
    /// `funStatic`.
    pub const STATIC: u16 = 32;
    /// The termination check of this function's mutual block was **cancelled
    /// by a pragma** — `{-# TERMINATING #-}` or `{-# NON_TERMINATING #-}` —
    /// rather than run.  Not an upstream field: upstream has no auditor, and
    /// `termMutual`'s pragma arms (`TermCheck.hs:180-188`) leave nothing behind
    /// but `setTerminates`, which a real run writes too.  This bit is the
    /// per-definition footprint that lets `agda-cli`'s post-pass audit report
    /// such a module's termination row as `Cancelled`, instead of either
    /// refusing it or — worse — claiming a check that never happened; it is
    /// [`DatatypeData::positivity_checked`]'s construction for the other
    /// pragma.  Written only by `termination::term_check::term_mutual`'s two
    /// skip arms and its `--no-termination-check` exit (`ifNotM
    /// (optTerminationCheck <$> pragmaOptions)`, which cancels the check for
    /// the whole file), through [`DefnPatch::FunTerminationCancelled`].
    pub const TERMINATION_CANCELLED: u16 = 64;
    /// `funProjection = Left NeverProjection` (`Monad/Base.hs:2926`): the
    /// user asked, with `{-# NOT_PROJECTION_LIKE f #-}`, that `f` never be
    /// made projection-like.  Clear means `Left MaybeProjection` when
    /// [`FunctionData::projection`] is `None`.  Copies inherit it
    /// (`Monad/Signature.hs:735`).
    pub const NEVER_PROJECTION: u16 = 128;

    #[inline]
    pub const fn has(self, b: u16) -> bool {
        self.0 & b != 0
    }
    #[inline]
    pub fn set(&mut self, b: u16, v: bool) {
        if v {
            self.0 |= b;
        } else {
            self.0 &= !b;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum IsAbstract {
    #[default]
    ConcreteDef,
    AbstractDef,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum IsOpaque {
    #[default]
    TransparentDef,
    OpaqueDef(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IsForced {
    Forced,
    NotForced,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EtaEquality {
    Specified(bool),
    Inferred(bool),
}

#[derive(Clone, PartialEq, Debug)]
pub struct Projection {
    /// `projProper`-and-`projOrig` of a proper projection: `Some(projOrig)`
    /// iff `projProper = Just{}`.
    pub orig: Option<QNameId>,
    pub from_type: QNameId,
    pub index: u32,
    /// `projOrig` of a **projection-like** function (`orig == None`): the
    /// function itself for one `makeProjection` made, the original for a
    /// module copy of one (`Monad/Signature.hs:726` keeps `projOrig`).
    /// `projDropParsApply` eliminates with it.  `None` for a proper
    /// projection, whose `projOrig` is `orig`.
    pub like_orig: Option<QNameId>,
}

/// `Polarity`.
///
/// Inferred by `TypeChecking::Polarity`; the type and the
/// `Definition::polarity` field are present in every build, and
/// [`DialectPolicy::polarity_inference`](crate::dialect::DialectPolicy) is what
/// says whether the pass runs.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Polarity {
    Covariant,
    Contravariant,
    Invariant,
    Nonvariant,
}

/// `Language`: which language mode a definition was checked in.
///
/// See [`DialectPolicy::language_modes`](crate::dialect::DialectPolicy).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Language {
    WithoutK,
    WithK,
    Cubical(bool),
}

#[derive(Clone, PartialEq, Debug, Default)]
pub struct CompiledRepresentation {
    pub ghc: Option<Box<str>>,
    pub js: Option<Box<str>>,
}

/// `DisplayForm`.
#[derive(Clone, PartialEq, Debug)]
pub struct DisplayForm {
    pub free_vars: u32,
    pub pats: Box<[Persistent<TermId>]>,
    pub rhs: Persistent<TermId>,
}

/// `Signature`.
///
/// # Deviation from the Haskell original
///
/// Not a `HashMap<QName, Definition>` of owned records: a dense `Vec`
/// of slots, so that a definition read out of an interface image can stay
/// undecoded until something touches it.  A module that imports Cubical and
/// uses forty definitions from it should pay for forty definitions, not for
/// Cubical.
#[derive(Default)]
pub struct Signature {
    defs: Vec<DefSlot>,
    /// A superset of the slots of `defs` that hold a decoded `Defn::Record`,
    /// for [`TCState::record_definitions`].  Every write that can make a slot
    /// a decoded record (`add_definition`, `resolve_undecoded`, a
    /// `DefnPatch` forward or undone) inserts its index; readers re-check the
    /// slot, so an entry whose slot stopped being a record, or was rolled
    /// back, is harmless.
    record_slots: std::collections::BTreeSet<u32>,
    by_name: FxHashMap<QNameId, DefId>,
    /// `sigSections`, fused with `stModuleCheckpoints`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream keeps two tables: `sigSections :: Map ModuleName Section` in
    /// the `Signature`, and `stModuleCheckpoints :: Map ModuleName
    /// CheckpointId` in `TCState`.  They are written by the same two lines of
    /// `addSection'` and read by the same function (`moduleParamsToApply`
    /// needs both), and a rollback that discards one must discard the other,
    /// so they are one table here and one journal entry.
    sections: FxHashMap<ModuleId, Section>,
    /// `sigRewriteRules`.
    rewrite_rules: FxHashMap<QNameId, Box<[RewriteRule]>>,
    /// The rules a `REWRITE` pragma added, in order, for the interface
    /// writer: upstream serialises the module's own signature, whose
    /// `sigRewriteRules` holds exactly the rules that module added.  The cone
    /// is checked in one `TCState`, so the module's share is the suffix from
    /// `rewrite_rule_mark`.  Rules installed from an imported image are not
    /// logged.
    rewrite_rule_log: Vec<RewriteRule>,
    rewrite_rule_mark: usize,
    /// `sigInstances`.
    instances: FxHashMap<QNameId, SmallVec<[DefId; 2]>>,
    /// The compiled-clause arena, per signature so that a definition's whole
    /// case tree is contiguous.
    /// The compiled-clause arena, per signature so that a definition's whole
    /// case tree is contiguous.
    ///
    /// Typed as the `compiled_clause` module's tree once that lands; until
    /// then the slot count is tracked so [`CCId`]s can be handed out and the
    /// statistics counters are complete.
    cc_len: u32,
    /// **Added by the Wave-2 evaluator.**  The case trees themselves.
    ///
    /// Trees live in a per-signature arena addressed by
    /// `CCId(u32)`, so a definition's whole case tree is contiguous.  The
    /// `compiled_clause` module that actually landed makes
    /// [`CompiledClauses`] a *boxed recursive* tree rather than a node arena,
    /// so a `CCId` addresses one whole tree, not one node.  That is fine — a
    /// tree is still one contiguous allocation per definition in the sense
    /// that matters — but it means the entry is `Rc<_>` rather than a slice:
    /// the evaluator must hold a tree while it mutably borrows the arena to
    /// reduce the scrutinee, and an `Rc` clone is the only way to do that
    /// without `unsafe`.
    cc: Vec<Option<Rc<CompiledClauses>>>,
}

/// `Section`: one module's *cumulative* parameter telescope, plus the
/// checkpoint of the context it was recorded in.
///
/// "Cumulative" is upstream's word and it is load-bearing: `addSection m`
/// stores `getContextTelescope`, not the telescope the user wrote, so a module
/// nested inside a parameterised one records its parent's parameters as well
/// as its own.  That is what makes `getModuleFreeVars` a plain `size` of the
/// common parent's section rather than a walk up the module tree.
///
/// The telescope is [`Tier::Persistent`](crate::syntax_internal::Tier): a
/// section outlives the declaration that created it.
#[derive(Clone, PartialEq, Debug)]
pub struct Section {
    /// `secTelescope`.
    pub telescope: Telescope,
    /// The `stModuleCheckpoints` entry: `viewTC eCurrentCheckpoint` at the
    /// moment the section was added, i.e. a name for the context
    /// `telescope` lives in.  `moduleParamsToApply` needs the substitution
    /// from it to wherever the use site is.
    pub checkpoint: crate::monad::context::CheckpointId,
}

/// A signature slot.
///
/// Phase 1 may relocate a whole interface image on load — simple, correct,
/// still no per-object allocation and no GC.  Phase 2 is the per-definition
/// version.  The serialiser must not foreclose
/// it, which is why the undecoded case exists in the type from the start even
/// though nothing produces it yet.
pub enum DefSlot {
    Undecoded {
        module: ModuleId,
        range: NodeRange,
    },
    Decoded(Box<Definition>),
}

/// A contiguous range of arena nodes belonging to one definition in an
/// interface image.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NodeRange {
    pub start: u32,
    pub len: u32,
}

/// `DefSing` (`Syntax/Internal.hs:1392`): may a context become
/// definitionally singular?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum DefSing {
    /// `NeverSing`.
    Never,
    /// `MaybeSing`.
    Maybe,
    /// `AlwaysSing`.
    Always,
}

/// `Elim' NLPat` without `IApply` (`PElims`): an application to a pattern,
/// or a projection.  Generic in the pattern so that `crate::rewriting`'s
/// builder shares the shape.
#[derive(Clone, PartialEq, Debug)]
pub enum PElim<P> {
    /// `Apply (Arg ArgInfo p)`.
    Apply(crate::syntax_internal::ArgInfoId, P),
    /// `Proj o f`.
    Proj(agda_syntax::common::ProjOrigin, QNameId),
    /// `IApply x y r`: `patternFrom`'s `IApply (PTerm x) (PTerm y) p`
    /// (`NonLinPattern.hs:73`) and `toNLPat`'s `IApplyP`
    /// (`Rewriting/Clause.hs:97`).  The endpoints are never matched
    /// (`NonLinMatch.hs:176` matches the interval argument only).
    IApply(Box<P>, Box<P>, Box<P>),
}

impl<P> PElim<P> {
    /// The pattern of an `Apply`.
    pub fn pat(&self) -> Option<&P> {
        match self {
            PElim::Apply(_, p) => Some(p),
            PElim::Proj(..) | PElim::IApply(..) => None,
        }
    }

    /// Every pattern of the elimination: an `Apply`'s, or an `IApply`'s
    /// endpoints and interval argument.
    pub fn pats(&self) -> Vec<&P> {
        match self {
            PElim::Apply(_, p) => vec![p],
            PElim::Proj(..) => Vec::new(),
            PElim::IApply(x, y, r) => vec![&**x, &**y, &**r],
        }
    }
}

/// `NLPat`, restricted to the fragment `crate::rewriting` builds: no
/// pattern lambda at a path type and no interval eliminations.  A rule
/// whose left-hand side needs either is refused before it is built.
#[derive(Clone, PartialEq, Debug)]
pub enum NLPat {
    /// `PVar s i bvs`: pattern variable `i` (counted under the enclosing
    /// pattern lambdas) applied to distinct bound variables `bvs`.
    Var {
        sing: DefSing,
        i: u32,
        bvs: Box<[(crate::syntax_internal::ArgInfoId, u32)]>,
    },
    /// `PLam i (Abs x p)`: a pattern lambda at a function type.
    Lam {
        info: crate::syntax_internal::ArgInfoId,
        name: agda_utils::Symbol,
        body: Box<NLPat>,
    },
    /// `PBoundVar i es`: a variable bound by an enclosing `Lam`, applied.
    BoundVar { i: u32, args: Box<[PElim<NLPat>]> },
    /// `PDef f es`; `f` names a definition or a constructor.
    Def { f: QNameId, args: Box<[PElim<NLPat>]> },
    /// `PTerm u`: matched by conversion, after the substitution.
    Term(Persistent<TermId>),
    /// `PPi (Dom NLPType) (Abs NLPType)`: a pattern function type.  The
    /// domain's `ArgInfo` and the binder's name are kept for printing and
    /// `nlPatToTerm`; matching ignores them, as upstream's `Match (Dom a)
    /// (Dom b)` does.  The codomain is under one more bound variable.
    Pi {
        info: crate::syntax_internal::ArgInfoId,
        name: agda_utils::Symbol,
        dom: Box<NLPType<NLPat>>,
        cod: Box<NLPType<NLPat>>,
    },
    /// `PSort s`: a pattern sort used as a term.
    Sort(Box<NLPSort<NLPat>>),
}

/// `NLPType`: a pattern type, `NLPType { nlpTypeSort, nlpTypeUnEl }`.
/// Generic in the pattern so that `crate::rewriting`'s builder (whose
/// `PTerm`s are not yet promoted) shares the shape.
#[derive(Clone, PartialEq, Debug)]
pub struct NLPType<P> {
    pub sort: NLPSort<P>,
    pub el: P,
}

/// `NLPSort`.
#[derive(Clone, PartialEq, Debug)]
pub enum NLPSort<P> {
    /// `PUniv u l`: the level pattern `l` (a `PVar` or a `PTerm` in this
    /// port) at the builtin `Level` type.
    Univ(crate::syntax_internal::Univ, Box<P>),
    /// `PInf u n`.
    Inf(crate::syntax_internal::Univ, u32),
    SizeUniv,
    LockUniv,
    LevelUniv,
    IntervalUniv,
}

impl<P> NLPSort<P> {
    /// The level pattern, if any.
    pub fn level(&self) -> Option<&P> {
        match self {
            NLPSort::Univ(_, l) => Some(l),
            _ => None,
        }
    }
}

/// `GlobalRewriteRule` (`Monad/Base.hs`), as `crate::rewriting` builds it.
///
/// `ty` is the rule's own type.  Upstream's `grType` (`B = A[us/Δ]`) is read
/// only by the confluence checker, which is not ported; matching does not
/// read it (`Rewriting.hs:509`).
#[derive(Clone, PartialEq, Debug)]
pub struct RewriteRule {
    /// `grName`.
    pub name: QNameId,
    /// `grContext`: the pattern variables.
    pub tel: Telescope,
    /// `grHead`.
    pub head: QNameId,
    /// `grPats`.
    pub pats: Box<[PElim<NLPat>]>,
    /// `grRHS`, in `tel`.
    pub rhs: Persistent<TermId>,
    pub ty: Persistent<Type>,
    /// `grTopModule`: the module whose `REWRITE` pragma added the rule (its
    /// [`TCState::tc_name_space`] at the time).  A rule of a module that the
    /// module being checked does not (transitively) import is not used
    /// (#4343, `getFilteredGlobalRewriteRulesFor`, `Monad/Signature.hs:1126`).
    pub top: ModuleNameHash,
    /// `getRange grName`: the name as written in the `REWRITE` pragma
    /// (`checkRewriteRule q` keeps the scope checker's occurrence range).
    /// Read only for `getRange (CheckConfluence rule1 rule2)`.  An imported
    /// rule's is `noRange`: interfaces do not carry it.
    pub range: agda_syntax::position::Range,
}

/* -------------------------------------------------------------------------- */
/* TCState                                                                    */
/* -------------------------------------------------------------------------- */

/// A type-checker warning.
///
/// Monotone for the whole run, and rolled back with the state: `UndoMark`
/// records the warning count and [`TCState::rollback`] truncates to it, which
/// is what keeps a discarded computation from leaving a claim behind.
/// "Restored-then-reapplied" is the deliberate exception,
/// [`crate::monad::base::try_speculative_keeping_warnings`].
///
/// # A sentence that used to stand here and was false
///
/// "Monotone within a declaration, cleared between them."  Nothing cleared
/// them: `TCState::clear_per_declaration` existed, said it was a retention fix,
/// and had **no caller** — the `grep` is a one-liner.  Upstream does not clear
/// per declaration either; its sink is a module-wide `Set` that
/// `reportWarningsForModule` drains once.  The method is gone rather than
/// wired up, because calling it would now be a bug: `agda_cli`'s
/// `warnings::on_success` prints this module's whole warning list at the end
/// of the module, and a per-declaration clear would delete every warning but
/// the last declaration's.
///
/// # Why there is a `name`
///
/// Upstream's `TCWarning` wraps a `Warning`, and `warningName` maps that to
/// the `-W` spelling (`Agda.TypeChecking.Monad.Base:5456`).  The name is not
/// decoration: it is what `warning'_`
/// (`Agda/TypeChecking/Warnings.hs:112-118`) prints in the header, what
/// `errorWarnings` membership is decided on, and what `-WnoX` switches off.
/// A warning with only a range and a message cannot be printed at all — which
/// is exactly why this sink had no reader that reached stdout until the name
/// was added: `crates/agda-cli/src/warnings.rs` is keyed on the name
/// throughout, and there was nothing to key on.
///
/// It is a `&'static str` rather than a `WarningName` for the same reason
/// `ScopeWarning` carries one: `agda-tc` does not depend on
/// `agda_driver::interaction::options::warnings`, and the reporting boundary
/// resolves the spelling with `WarningName::from_str`.  A name that resolves
/// to nothing is reported by `crate::warnings::unclassified` rather than
/// silently dropped.
///
/// # What is *not* here, and must not be faked
///
/// Upstream's rendered warning is three documents: the header, `prettyWarning
/// w`, and `prettyTCM c` where `c` is `envCall` — the `when checking that the
/// clause … has type …` trailer.  This port has no `Pretty` for
/// [`crate::monad::base::Call`], so [`TCWarning::message`] is the middle
/// document only.  See `crate::warnings`' note in `agda-cli`: printing an
/// *outer* frame where the reader expects the inner one is how a user is sent
/// to debug the wrong line, so nothing is printed at all.
#[derive(Clone, Debug)]
pub struct TCWarning {
    /// `warningName`: upstream's `-W` spelling for this warning.
    pub name: &'static str,
    pub range: RangeId,
    /// `prettyWarning w`.  **Not** the call trailer; see the type's note.
    pub message: Box<str>,
    /// `prettyTCM c`, the call trailer, for the raise sites that know which
    /// `envCall` upstream has live there and can print it exactly — e.g.
    /// `UnreachableClauses`, raised under `checkFunDefS`'
    /// `traceCall (CheckFunDefCall …)` and printed `when checking the
    /// definition of f`.  `None` everywhere else, for the reason in the type's
    /// note: an unprintable or uncertain frame is left out, never guessed.
    pub context: Option<Box<str>>,
    /// Not rendered in full: the raise site could not print the body or the
    /// frame the way `agda` does (no scope that spells a name, a term the
    /// printer refuses; see `crate::warning_pretty`).  Such a warning counts
    /// as raised (its name decides `-Werror`); it is printed without its
    /// frame if it has a body, and not at all otherwise.
    pub deferred: bool,
    /// What of this rendering went through the term printer; see
    /// [`PrintedTerms`].
    pub terms: PrintedTerms,
}

/// The part of a rendered [`TCWarning`] that `reify` and `abstractToConcrete`
/// printed (a type, a clause, a term), under [`PrintSites::print_opts`].
///
/// Whether the printer honours the load's printing is known for sure only
/// when the load ends (a `DISPLAY` pragma whose display form was not
/// installed: `agda-cli`'s `print_options_of`).  The warning is rendered
/// where it is raised all the same, as upstream renders it, and the driver
/// takes that part back if the load turns out to be one the printer does not
/// honour: [`TCWarning::without_terms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrintedTerms {
    /// Names and fixed words only.
    No,
    /// The call frame ([`TCWarning::context`]).
    Frame,
    /// The body (and possibly the frame too).
    Body,
}

impl TCWarning {
    /// This warning as it stands when the term printer is not to be trusted
    /// for the load: without the part that printed terms, and so
    /// [`TCWarning::deferred`].
    #[must_use]
    pub fn without_terms(mut self) -> TCWarning {
        match self.terms {
            PrintedTerms::No => return self,
            PrintedTerms::Frame => {}
            PrintedTerms::Body => self.message = "".into(),
        }
        self.context = None;
        self.deferred = true;
        self.terms = PrintedTerms::No;
        self
    }
}

/// The `errorWarnings` members (`Interaction/Options/Warnings.hs:166`) that
/// this type checker raises as upstream does: `warning w`
/// (`TypeChecking/Warnings.hs:100-131`) records the warning in the state and
/// **checking goes on**; the module is rejected at its end
/// (`tcWarningsToError`), or the warning is printed before a later hard error
/// (`Main.hs:462`, `getAllWarningsOfTCErr`).
///
/// A raise site listed here calls [`TCState::warn`] and returns.  The driver
/// (`agda-cli`'s `typecheck::audit`) must then never certify a state holding
/// one, and names the rejection after the least of them in upstream's
/// `Ord TCWarning` (range, then text; `Monad/Base.hs:5583`).  Like upstream's
/// `stTCWarnings`, the sink is rolled back with the state, so a warning
/// recorded inside a `catchTC` whose computation then fails is gone.
///
/// Not every `errorWarnings` member is here, and must not be until its raise
/// site is converted: `rules::decl::check_solved` records
/// `UnsolvedMetaVariables` per block, and `--allow-unsolved-metas` runs end
/// in exit 0 with those in the sink.
pub const NON_FATAL_ERROR_WARNINGS: &[&str] = &[
    // `tcDeclarePostulate` under `--safe` (`Unquote.hs:1018`).
    "SafeFlagPostulate",
    // `fitSort` (`Rules/Data.hs:1823`).
    "ConstructorDoesNotFitInData",
    // `checkStrictlyPositive` (`Positivity.hs:187`).
    "NotStrictlyPositive",
    // `checkTermination_` (`Rules/Decl.hs:468`).
    "TerminationIssue",
    // `coverageCheck` (`Coverage.hs:212`).
    "CoverageIssue",
    // `primEraseEquality`'s `PrimImpl` under `--safe --without-K`
    // (`Primitive.hs`, `crate::primitive::erase::prim_erase_equality`).
    "SafeFlagWithoutKFlagPrimEraseEquality",
    // `inferLeveledSort` / `inferUnivOmega` (`Rules/Application.hs:1638`,
    // `:1649`), `rules::application::univ_sort`.
    "TooManyArgumentsToSort",
];

/// The cold side tables: ranges, module names, scopes.
///
/// # Deviation from the Haskell original
///
/// This is what keeps closures small.  A [`Closure`] upstream holds a whole
/// `Signature`, a whole `TCEnv`, a whole `ScopeInfo` and the module
/// checkpoints; here it holds four 4-byte handles into these append-only
/// tables and pins nothing.
#[derive(Debug, Default)]
pub struct SideTables {
    /// `ranges[0]` is `noRange`.
    ///
    /// Append-only and **not** deduplicated: `agda_syntax::position::Range`
    /// has a `PartialEq` but no `Eq`/`Hash`, so it cannot key a table.  Ranges
    /// are write-once and read only on the error-reporting path, so the
    /// duplication costs 32 bytes per interned site and nothing in the hot
    /// arena.
    ///
    /// # Interface request
    ///
    /// `Eq + Hash` on `agda_syntax::position::Range` would let this
    /// deduplicate.  Low priority; the counter in [`SideTables::range_count`]
    /// will say whether it matters.
    ranges: Vec<Range>,
    modules: Vec<ModuleName>,
    module_ids: FxHashMap<ModuleName, ModuleId>,
    /// Interned [`RedEnv`]s; `red_envs[0]` is the default.  Deduplicated:
    /// a module has a handful of distinct ones.
    red_envs: Vec<RedEnv>,
    red_env_ids: FxHashMap<RedEnv, RedEnvId>,
    /// The cons cells of interned `envAnonymousModules` lists
    /// ([`crate::monad::base::AnonModules`]): `(m, n, tail)`; cell 0 is the
    /// empty list and never read.
    anon_nodes: Vec<(crate::monad::base::ModuleId, usize, crate::monad::base::AnonModules)>,
    /// The abstract names of a data/record type's generalised parameters, as
    /// `generalizeTelescope` bound them (`genTelVars`), keyed by the type.
    /// Upstream keeps them in `defGeneralizedParams :: [Maybe Name]`; this
    /// port's `Definition::generalized_params` holds only the printed names,
    /// and `getGeneralizedParameters` needs the `Name` identity to intersect
    /// with the definition's `dataDefGeneralizedParams`.  Not serialised: the
    /// definition is always checked in the module that checked its signature.
    pub gen_param_names: FxHashMap<QNameId, Vec<Option<agda_syntax::abstract_syntax::name::NameId>>>,
}

impl SideTables {
    /// Bytes of the range and module tables' flat storage (a range's file
    /// handle and a module name's parts not followed), for the memory census.
    #[must_use]
    pub fn heap_bytes(&self) -> usize {
        self.ranges.capacity() * std::mem::size_of::<Range>()
            + self.modules.capacity() * std::mem::size_of::<ModuleName>()
            + self.module_ids.capacity() * (std::mem::size_of::<(ModuleName, ModuleId)>() + 1)
    }

    #[must_use]
    pub fn new() -> SideTables {
        let mut red_env_ids = FxHashMap::default();
        red_env_ids.insert(RedEnv::default(), RedEnvId(0));
        SideTables {
            ranges: vec![Range::default()],
            modules: Vec::new(),
            module_ids: FxHashMap::default(),
            red_envs: vec![RedEnv::default()],
            red_env_ids,
            anon_nodes: vec![Default::default()],
            gen_param_names: FxHashMap::default(),
        }
    }

    /// `(m, n) : ms` on an interned `envAnonymousModules` list.
    pub fn anon_cons(
        &mut self,
        tail: crate::monad::base::AnonModules,
        m: crate::monad::base::ModuleId,
        n: usize,
    ) -> crate::monad::base::AnonModules {
        let id = crate::monad::base::AnonModules(self.anon_nodes.len() as u32);
        self.anon_nodes.push((m, n, tail));
        id
    }

    /// The entries of an interned `envAnonymousModules` list, innermost first.
    pub fn anon_list(
        &self,
        mut l: crate::monad::base::AnonModules,
    ) -> Vec<(crate::monad::base::ModuleId, usize)> {
        let mut out = Vec::new();
        while l.0 != 0 {
            let (m, n, tail) = self.anon_nodes[l.0 as usize];
            out.push((m, n));
            l = tail;
        }
        out
    }

    /// Intern a [`RedEnv`].
    pub fn intern_red_env(&mut self, r: RedEnv) -> RedEnvId {
        if let Some(&id) = self.red_env_ids.get(&r) {
            return id;
        }
        let id = RedEnvId(self.red_envs.len() as u32);
        self.red_envs.push(r);
        self.red_env_ids.insert(r, id);
        id
    }

    #[inline]
    #[must_use]
    pub fn red_env(&self, id: RedEnvId) -> RedEnv {
        self.red_envs[id.0 as usize]
    }

    /// Record a range.  `noRange` is [`RangeId::NONE`] and costs nothing.
    pub fn intern_range(&mut self, r: Range) -> RangeId {
        if matches!(r, Range::None) {
            return RangeId::NONE;
        }
        let id = RangeId(self.ranges.len() as u32);
        self.ranges.push(r);
        id
    }

    /// [`Self::intern_range`], reusing the last entry when it is the same
    /// range: the metas and closures one call makes all share its range, and
    /// this keeps the table from growing by one entry for each.
    pub fn intern_range_cached(&mut self, r: Range) -> RangeId {
        if matches!(r, Range::None) {
            return RangeId::NONE;
        }
        if let Some(last) = self.ranges.last() {
            if *last == r {
                return RangeId((self.ranges.len() - 1) as u32);
            }
        }
        self.intern_range(r)
    }

    #[inline]
    #[must_use]
    pub fn range(&self, id: RangeId) -> &Range {
        static NO_RANGE: Range = Range::None;
        // `RangeId::UNKNOWN` reads as `noRange`; ordering code asks
        // `is_unknown` first.
        if id.is_unknown() {
            return &NO_RANGE;
        }
        &self.ranges[id.0 as usize]
    }

    /// A statistics counter.
    #[must_use]
    pub fn range_count(&self) -> usize {
        self.ranges.len()
    }

    pub fn intern_module(&mut self, m: ModuleName) -> ModuleId {
        if let Some(&id) = self.module_ids.get(&m) {
            return id;
        }
        let id = ModuleId(self.modules.len() as u32);
        self.module_ids.insert(m.clone(), id);
        self.modules.push(m);
        id
    }

    #[inline]
    #[must_use]
    pub fn module(&self, id: ModuleId) -> &ModuleName {
        &self.modules[id.0 as usize]
    }
}

/// The scope and the variable names in force where each metavariable was
/// made: upstream's `miClosRange`'s `clScope` and the `Name`s of its
/// `envContext`, which `withMetaInfo` re-enters to print a goal.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps a whole `Closure` per meta.  Here [`MetaInfo`] keeps four
/// handles and the closure's scope handle used to be a dead `ScopeId(0)`:
/// the type checker itself reads only the in-scope set
/// ([`TCState::scope_in_scope`]).  Printing needs the rest of the
/// `ScopeInfo` — the inverse name map that decides how `Agda.Builtin.Nat.Nat`
/// is spelled, the locals that decide whether `x` must become `x₁` — and the
/// *abstract* names of the context variables, which the interned context does
/// not carry (they live on the elaborator's
/// [`VarStack`](crate::rules::VarStack)).  So an interaction load turns this
/// table on ([`TCState::display`]), `setScope` interns the full scope into
/// it, and `newMeta` records the current scope handle in `MetaInfo::scope`
/// and the variable stack here.  A batch run leaves it off.
#[derive(Debug, Default)]
pub struct DisplaySites {
    /// `Some(hit)` while a term is normalised for display: `hit` is set when
    /// reduction fired a clause whose body is a record *expression* of a
    /// copattern-matching record that `recordExpressionsToCopatterns`
    /// (`TypeChecking/RecordPatterns.hs:321`) would have turned into
    /// copatterns, which do not reduce unless projected.  It is ported
    /// (`compiled_clause::record_expressions_to_copatterns`), so such a leaf
    /// survives only where upstream re-runs the translation and this port
    /// does not (`revisitRecordPatternTranslation`, a record whose eta was
    /// inferred later in the mutual block); the printed normal form would
    /// differ (`test/interaction/CopatternTranslation`: `dup` stays `dup`).
    pub copattern_watch: Option<bool>,
    /// The definitions checked by `checkAlias` (`Rules/Def.hs:160`), whose
    /// clause is compiled as is: exempt from [`DisplaySites::copattern_watch`].
    pub aliases: rustc_hash::FxHashSet<crate::syntax_internal::QNameId>,
    /// The definitions checked by `rules::def::check_fun_def_flattened`,
    /// whose clauses carry the ambient context's patterns: `Cmd_make_case`
    /// refuses in them.
    pub flattened_defs: rustc_hash::FxHashSet<crate::syntax_internal::QNameId>,
    /// Record scopes and meta sites?  Off while the import cone is checked
    /// (only the loaded module's metas are goals), on for the module itself.
    pub record_sites: bool,
    /// Leave a declaration's unsolved constraints in the store instead of
    /// raising `UnsolvedConstraints` at its end (`rules::decl::check_solved`).
    ///
    /// Upstream has no per-declaration check: a leftover constraint stays in
    /// `stSleepingConstraints` (where a later declaration may still solve
    /// it), and `getAllUnsolvedWarnings` reports what is left when the load
    /// ends, in the goal buffer's `———— Error ———` block.  On only for an
    /// interaction load the driver can render that block for; a batch run
    /// keeps the per-declaration rejection.
    pub defer_unsolved_constraints: bool,
    /// A batch run's table: kept so that the `NonFatalErrors` a batch run
    /// rejects with can print its unsolved constraints as an interaction
    /// load prints them (`raiseNonFatalErrors`, `Main.hs:349`), and for
    /// nothing else.  It records what [`DisplaySites::print_sites`] says and
    /// is read by that printer alone: the checks an interaction load alone
    /// makes are not made, ranges are kept as a batch run keeps them
    /// ([`DisplaySites::record_sites`] is off), and its scopes are the slim
    /// annotations, which no other printer is to read.
    pub batch: bool,
    /// Record the scopes `setScope` installs, and the sites of metas and
    /// constraints, for printing them?  [`DisplaySites::record_sites`] on an
    /// interaction load; for the loaded module's own declarations on a batch
    /// run too ([`DisplaySites::batch`]).
    pub print_sites: bool,
    /// Set when a declaration ended with constraints left under
    /// [`DisplaySites::defer_unsolved_constraints`].  The driver refuses any
    /// verdict of such a load other than "goals and unsolved constraints".
    pub deferred_constraints: bool,
    /// What `buildClosure` captured for each constraint
    /// (`ProblemConstraint`'s `Closure`): the scope handle and the naming
    /// site, as [`DisplaySites::meta_sites`] does for metas.  Recorded under
    /// [`DisplaySites::print_sites`] only.
    pub constraint_sites: FxHashMap<ConstraintId, (ScopeId, MetaSite)>,
    /// While a woken constraint is re-solved, its own closure's site: a
    /// constraint it re-parks is made in that closure (`withConstraint`'s
    /// `enterClosure`), not in whatever the current variable stack is.
    /// `Some(None)`: the woken constraint had no recorded site, and neither
    /// does what it re-parks.
    pub constraint_site_override: Option<Option<(ScopeId, MetaSite)>>,
    /// The number of metas in the store when the loaded module's own check
    /// began.  Upstream numbers a module's metas from 0 (`MetaId` is
    /// per-module); this port's store spans the cone, so printing subtracts
    /// this.
    pub meta_base: usize,
    /// `ScopeId(n)` is `scopes[n - 1]`; `ScopeId(0)` is "no scope recorded".
    pub scopes: Vec<Rc<agda_syntax::scope::base::ScopeInfo>>,
    /// The handle `setScope` installed last.
    pub current: ScopeId,
    /// What `buildClosure` would have captured at each meta's creation.
    pub meta_sites: FxHashMap<MetaId, MetaSite>,
    /// `ipClause`: the clause each interaction point was checked in
    /// (`connectInteractionPoint`'s `viewTC eClause`), which `Cmd_give`'s
    /// `redoChecks` re-checks the termination of and `Cmd_make_case` splits.
    pub ip_clause: FxHashMap<u32, Rc<IPClause>>,
    /// `withDisplayForm` of each with-function (by its name) an interaction
    /// load made, for `Cmd_make_case`'s `reifyDisplayFormP`.  A
    /// with-function missing here has no form this port can build.
    pub with_forms: FxHashMap<QNameId, Rc<crate::interaction::display_form::WithDisplay>>,
    /// The scope of the hole `Cmd_make_case` is splitting (`getScope` under
    /// `withInteractionId`), for `reifyDisplayFormP`'s `wellScoped`.
    pub lhs_scope: Option<Rc<agda_syntax::scope::base::ScopeInfo>>,
    /// The `generateAndPrintSyntaxInfo` events of an interaction load that
    /// asked for highlighting; `None` otherwise.  See
    /// [`crate::interaction::highlighting`].
    pub highlight: Option<Box<crate::interaction::highlighting::HighlightLog>>,
}

/// `defDisplay`, `stImportsDisplayForms` and `stImportedDisplayForms`
/// (`getDisplayForms`, `Monad/Signature.hs:859`) for the forms `DISPLAY`
/// pragmas (`checkDisplayPragma`) and module applications
/// (`addDisplayForms`) make, in one table, in every kind of run.
///
/// # Deviation from the Haskell original
///
/// Upstream keeps a form of a local name in its `Definition` and a form of an
/// imported name in `stImportsDisplayForms`, and writes the first with the
/// definition and the second as `iDisplayForms`.  Here a module's image has
/// one `DISPLAY_FORMS` section with every form it made that an importer can
/// open ([`TCState::module_display_forms`]), whatever module the head is
/// from, and an importer merges it in.  Each form remembers the module that
/// made it ([`StoredDisplayForm::origin`]) and when, which is what
/// `getDisplayForms`' order depends on (see
/// `crate::interaction::display_form::get_display_forms`).
#[derive(Debug, Default, Clone)]
pub struct PragmaDisplayForms {
    /// By head, in the order they were added (`getDisplayForms` orders them).
    pub forms: FxHashMap<QNameId, Vec<StoredDisplayForm>>,
    /// The forms this run made, in order; the module being checked made
    /// those from `mark` on.
    log: Vec<(QNameId, StoredDisplayForm)>,
    mark: usize,
    /// The next [`StoredDisplayForm::seq`].
    seq: u64,
    /// `DISPLAY` pragmas checked in this run that installed a form.
    pub installed: usize,
    /// The heads of `DISPLAY` pragmas that installed no form, where
    /// upstream may have: of this run and of every image loaded.  A printer
    /// asked to print one of these names refuses, since `agda` may print
    /// the term through the form.
    pub failed: FxHashSet<QNameId>,
    /// Those of this run, in order; the module being checked has those from
    /// `failed_mark` on.
    pub failed_log: Vec<QNameId>,
    failed_mark: usize,
}

/// One entry of [`PragmaDisplayForms::forms`].
#[derive(Debug, Clone)]
pub struct StoredDisplayForm {
    /// The top-level module whose check made the form (the `ModuleNameHash`
    /// of its names): `isLocal` / `defDisplay` / `stImportedDisplayForms`.
    pub origin: ModuleNameHash,
    /// Creation order: of two forms of one origin, the later one comes
    /// first (`defDisplay = d : defDisplay def`).
    pub seq: u64,
    /// Made by `addDisplayForms` for a module application (rather than by a
    /// `DISPLAY` pragma).
    pub app: bool,
    pub form: StoredForm,
}

/// A form as made (`Open`, in the context of the module being checked) or
/// as an importer sees it (closed: `tryGetOpen`'s `restrict`, then
/// `liftLocalDisplayForm` from checkpoint 0).
#[derive(Debug, Clone)]
pub enum StoredForm {
    Closed(LocalDisplayForm),
    Open(OpenDisplayForm),
}

impl StoredForm {
    /// The right-hand side, for `chaseDisplayForms`.
    #[must_use]
    pub fn rhs(&self) -> crate::syntax_internal::TermId {
        match self {
            StoredForm::Closed(df) => df.rhs,
            StoredForm::Open(df) => df.rhs,
        }
    }
}

/// `Open DisplayForm` (`LocalDisplayForm`, `Monad/Base.hs`) for the form of
/// a module application: `Display n ps (DTerm v)` in the context of
/// checkpoint `cp`.  `n` is `addDisplayForms`' `n - npars`, which is
/// negative for the copy of a constructor made under module parameters.
#[derive(Debug, Clone)]
pub struct OpenDisplayForm {
    pub cp: crate::monad::context::CheckpointId,
    pub n: i64,
    pub pats: Vec<crate::syntax_internal::TermId>,
    pub rhs: crate::syntax_internal::TermId,
}

/// `Display n ps (DTerm v)`: `q ps` with `n` pattern variables (the free
/// variables `0..n` of `pats`) displays as `rhs`.  Made in the top context,
/// so it needs no `Open`.
#[derive(Debug, Clone)]
pub struct LocalDisplayForm {
    pub n: u32,
    pub pats: Vec<crate::syntax_internal::TermId>,
    pub rhs: crate::syntax_internal::TermId,
}

/// `IPClause`: the clause an interaction point is in, as `checkClause`
/// recorded it in `envClause` (`Rules/Def.hs`).
#[derive(Debug)]
pub struct IPClause {
    /// `ipcQName`.
    pub f: QNameId,
    /// `ipcClauseNo`: the clause's position in the definition.
    pub clause_no: usize,
    /// `ipcType`: the type the clause was checked against, in
    /// [`IPClause::closure`]'s context.
    pub ty: crate::syntax_internal::Persistent<crate::syntax_internal::Type>,
    /// `ipcWithSub` is `Just`: the clause belongs to a with-function.
    pub with_function: bool,
    /// `ipcClause`.
    pub clause: agda_syntax::abstract_syntax::SpineClause,
    /// `ipcClosure`: the environment `checkClause` started in.
    pub closure: IPClosure,
}

/// The parts of `buildClosure ()` an [`IPClause`] re-enters.
#[derive(Debug, Clone)]
pub struct IPClosure {
    pub context: crate::monad::context::ContextId,
    pub checkpoint: crate::monad::context::CheckpointId,
    pub vars: Option<Rc<crate::rules::VarStack>>,
    pub cold: Rc<crate::monad::base::ColdEnv>,
}

/// Same clause: upstream's `Eq IPClause` compares the name and the number.
impl PartialEq for IPClause {
    fn eq(&self, other: &Self) -> bool {
        self.f == other.f && self.clause_no == other.clause_no
    }
}

impl TCState {
    /// May a non-interaction meta of the loaded module be printed by its
    /// number?  See [`PrintSites::meta_numbers_unsure`].
    pub fn meta_numbers_in_sync(&self) -> bool {
        self.printing.meta_numbers_base.is_some() && self.printing.meta_numbers_unsure.is_none()
    }

    /// From here on the loaded module's meta numbers are not known to be
    /// upstream's; the first reason is kept.
    pub fn meta_numbers_unsure(&mut self, why: &'static str) {
        if self.printing.meta_numbers_base.is_some() && self.printing.meta_numbers_unsure.is_none() {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("meta numbering: out of sync: {why}");
            }
            self.printing.meta_numbers_unsure = Some(why);
        }
    }

    /// The number `agda` prints for the problem `p` (`pretty (ProblemId
    /// n)`), when this port's numbering is known to be upstream's: a
    /// problem of the loaded module, the supply in sync
    /// ([`PrintSites::problem_numbers_unsure`]).
    pub fn problem_number(&self, p: agda_syntax::common::ProblemId) -> Option<u64> {
        let base = u64::from(self.printing.problem_numbers_base?);
        if self.printing.problem_numbers_unsure.is_some() || p.0 < base || p.0 >= DECL_PROBLEM_BASE {
            return None;
        }
        // Under `--cubical` this port's problem supply is known to drift from
        // upstream's (the real-use matrix: 20 problems fewer in a cubical
        // library module before the printed one), and where is not pinned
        // down: no problem number is printed there.
        if self.pragma_options().cubical.is_some() {
            return None;
        }
        Some(p.0 - base + 1)
    }

    /// From here on the loaded module's problem numbers are not known to be
    /// upstream's; the first reason is kept.
    pub fn problem_numbers_unsure(&mut self, why: &'static str) {
        if self.printing.problem_numbers_base.is_some() && self.printing.problem_numbers_unsure.is_none() {
            if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                eprintln!("problem numbering: out of sync: {why}");
            }
            self.printing.problem_numbers_unsure = Some(why);
        }
    }

    /// Start numbering the loaded module's problems from the supply's
    /// current value ([`PrintSites::problem_numbers_base`]).
    pub fn start_problem_numbers(&mut self) {
        self.printing.problem_numbers_base = Some(self.fresh[counter_index(Counter::Problem)]);
        self.printing.problem_numbers_unsure = None;
        if std::env::var_os("RAGDA_PROBLEM_DEBUG").is_some() {
            eprintln!("numbering problems from here");
        }
    }

    /// The problem supply's next value.
    pub fn problem_supply(&self) -> u32 {
        self.fresh[counter_index(Counter::Problem)]
    }

    /// A meta's name suggestion for printing (`miNameSuggestion`):
    /// `MetaAux`'s, else the printing-only one
    /// ([`PrintSites::meta_suggestions`]).
    pub fn meta_suggestion(&self, m: MetaId) -> Option<Symbol> {
        self.meta_aux(self.meta(m).aux)
            .and_then(|a| a.name_suggestion)
            .or_else(|| self.printing.meta_suggestions.get(&m).copied())
    }

    /// `setMetaNameSuggestion m s` for printing only, where this port keeps
    /// it out of `MetaAux` (see `rules::application::inserted_meta`), on a
    /// run that records them ([`PrintSites::record_meta_suggestions`]).
    /// `setMetaNameSuggestion` ignores "" and "_"; `keep`: an existing one
    /// wins.
    pub fn suggest_meta_name(&mut self, m: MetaId, s: Symbol, keep: bool) {
        if !self.printing.record_meta_suggestions || s.as_str().is_empty() || s.as_str() == "_" {
            return;
        }
        if keep {
            self.printing.meta_suggestions.entry(m).or_insert(s);
        } else {
            self.printing.meta_suggestions.insert(m, s);
        }
    }
}

/// One meta's entry in [`DisplaySites::meta_sites`].
#[derive(Debug, Clone)]
pub struct MetaSite {
    /// `envContext`'s abstract names (the elaborator's variable stack),
    /// innermost first.
    pub vars: Option<Rc<crate::rules::VarStack>>,
    /// `envCurrentModule`, which `getDefFreeVars` reads.
    pub module: Option<crate::monad::base::ModuleId>,
    /// The rest of the environment's cold half (abstract mode, opaque block,
    /// modality, …), which `withMetaInfo` restores for `Cmd_give`.  An `Rc`
    /// clone.
    pub cold: Rc<crate::monad::base::ColdEnv>,
}

/// What a warning is printed from where it is raised, as `warning'_`
/// (`TypeChecking/Warnings.hs:100`) prints it there: `prettyWarning w` and
/// `prettyTCM (envCall)`, in the scope and context of the raise site.
///
/// Kept by every run, batch included, and deliberately apart from
/// [`DisplaySites`]: that table is what an *interaction* load records, and
/// its presence changes what a few rules do.  Nothing here is read while
/// checking.  The scope itself is [`TCState::whole_scope`].
#[derive(Default)]
pub struct PrintSites {
    /// `miNameSuggestion`s this port does not keep in `MetaAux` (see
    /// `rules::application::inserted_meta` for why), for printing a meta
    /// as `_A_7`.  Recorded only while [`PrintSites::record_meta_suggestions`]
    /// (the loaded module's own declarations, batch and interaction alike);
    /// a slot's entry is dropped when the slot is made again
    /// ([`TCState::new_meta`]), so a rolled-back meta's name never passes to
    /// the meta that reuses its slot.
    pub meta_suggestions: FxHashMap<MetaId, Symbol>,
    pub record_meta_suggestions: bool,
    /// The slot of the loaded module's first meta, once its own
    /// declarations are being checked: upstream's `MetaId` counts per
    /// module from 0 (`setTopLevelModule`, `Monad/State.hs:463`), so a meta
    /// prints as `_N` with `N` its slot less this.  `None` before (a meta of
    /// the import cone is never printed by number).
    pub meta_numbers_base: Option<u64>,
    /// Why the loaded module's meta numbers may no longer be upstream's,
    /// once something happened that this port does not know to number its
    /// metas as `fresh` does (`newMetaTCM'`): a printed `_N` could then be
    /// wrong, and every printer that would print one refuses instead
    /// ([`TCState::meta_numbers_in_sync`]).  `None`: in sync.
    ///
    /// What clears it ([`TCState::meta_numbers_unsure`]): a replay of
    /// recorded mutations (`apply_redo`, the proof search's), and a
    /// declaration whose second check (the one an error body is rendered
    /// from) did not end with the meta count its first check ended with.
    ///
    /// What does not: the meta-creation paths this port has, which were
    /// measured to number as upstream does (2026-12, `agda` 2.9.0): every
    /// `test/Fail` body and goal list that prints a meta, both in batch and
    /// in an Emacs load, the cubical-categorical-logic error bodies, and
    /// probes past implicit insertion, instance search, generalisation,
    /// `let`, macros, tactics, `unquoteDecl`, `with`/`rewrite`, records,
    /// module applications, extended and pattern lambdas, levels, sized
    /// types, `--rewriting`, `--prop`, `--cubical` paths and `hcomp`.
    pub meta_numbers_unsure: Option<&'static str>,
    /// The [`Counter::Problem`] value when the loaded module's own
    /// declarations start being checked: upstream's `ProblemId` supply
    /// (`stFreshProblemId`, in the `PostScopeState`) starts at 1 for the
    /// module (`initPostScopeState`; an import checked from source runs
    /// under `freshTCM`, one loaded from an interface draws none), so a
    /// problem prints as its id less this, plus 1
    /// ([`TCState::problem_number`]).  `None` before.
    pub problem_numbers_base: Option<u32>,
    /// Why the loaded module's problem numbers may no longer be upstream's,
    /// as [`PrintSites::meta_numbers_unsure`] for metas: a printed
    /// `problem N` could then be wrong, and every printer that would print
    /// one refuses instead.  `None`: in sync.
    ///
    /// What sets it: a replay of recorded mutations that moves the supply
    /// (`apply_redo`), and a declaration whose second check (the one an
    /// error body is rendered from) did not end with the count its first
    /// check ended with.  What does not: the `newProblem` paths this port
    /// has, whose draws were compared with `agda` 2.9.0's (`-v
    /// tc.constr.solve:50`, "working on problem N") one for one
    /// (`RAGDA_PROBLEM_DEBUG` prints this port's).
    pub problem_numbers_unsure: Option<&'static str>,
    /// The data and record types defined under `{-# NO_POSITIVITY_CHECK #-}`
    /// (`dataPositivityCheck`/`recPositivityCheck`, issue #3355): the
    /// positivity check skips their strict-positivity test whatever the
    /// enclosing mutual block says, as `checkStrictlyPositive` reads the
    /// pragma from the definition as well as from the block
    /// (`Positivity.hs:180-183`).  Not a printing site; kept here because it
    /// is set as a definition is checked and read by its block's final
    /// checks, and needs no undo (names are not reused).
    pub no_positivity_check: rustc_hash::FxHashSet<crate::syntax_internal::QNameId>,
    /// The modules a parameterless module application copied from, over the
    /// whole cone: `applySection`'s `when (null ptel) $ addDisplayForms y`
    /// would have given every copy a display form back to these, and display
    /// forms are not ported, so a name from one of them cannot be printed
    /// the way `agda` prints it.
    pub display_origins: Vec<agda_syntax::abstract_syntax::name::ModuleName>,
    /// Where the module being checked starts in [`Self::display_origins`]
    /// (`TCState::begin_module_display_forms`).
    pub display_origins_mark: usize,
    /// The file's top-level module: terms are printed only in it
    /// (`crate::error_pretty::site_env`).
    pub top_module: Option<crate::monad::base::ModuleId>,
    /// The live `CheckClause` call (`crate::warning_pretty::enter_clause`),
    /// while [`PrintSites::print_opts`] is set.
    pub clause_call: Option<Rc<crate::warning_pretty::ClauseCall>>,
    /// The printing options warnings are rendered under, from the first of
    /// the checked module's own declarations on, when the printer honours
    /// them.  `None`: only the warnings that print names alone are rendered.
    pub print_opts: Option<crate::interaction::reify::PrintOptions>,
    /// The whole scope behind each scope annotation of the checked module,
    /// by `ScopeInfo::serial - 1`: asked for by the first warning that has to
    /// print in one, when the annotations are slim (a batch run), and
    /// answered by scope checking the module again
    /// (`ScopeM::collect_snapshots`).  `None`: nobody to ask (an interaction
    /// load, whose annotations are whole).  Set from the first of the
    /// module's own declarations on.
    pub whole_scopes: Option<WholeScopesFn>,
    /// Is the warning of this name switched on (`-W`)?  Nothing is printed
    /// for one that is not, so nothing is fetched to print it with.
    /// `None`: no driver said; every warning counts as on.
    pub enabled: Option<Rc<dyn Fn(&str) -> bool>>,
    /// [`PrintSites::whole_scopes`]' answer, once asked.
    pub collected: std::cell::OnceCell<Option<Vec<Rc<agda_syntax::scope::base::ScopeInfo>>>>,
    /// [`PrintSites::whole_scopes`] is an *imported* module's, set for the
    /// span of that module's declarations: there for a metaprogram that
    /// prints or parses in the scope (`formatErrorParts`,
    /// `checkFromStringTC`), which has to do in the import role what it does
    /// in the module named on the command line.  A warning of an imported
    /// module is never printed, so [`crate::warning_pretty::printing_scope`]
    /// does not ask it.
    pub whole_scopes_of_import: bool,
    /// Where each name was written as the head of an expression the checked
    /// module elaborated (`inferHeadDef`'s `x`, whose range upstream's
    /// internal `Def x` keeps): what a `TerminationIssue`'s `(at r)` prints
    /// (`getRange callInfoTarget`), which this port's interned names do not
    /// carry.  Kept while [`PrintSites::print_opts`] is set.
    pub def_occurrences:
        Option<rustc_hash::FxHashMap<crate::syntax_internal::QNameId, Vec<agda_syntax::position::Range>>>,
    /// The range of each data constructor's declaration (`getRange c` of
    /// `CheckConstructor`), kept beside [`Self::def_occurrences`]: the part
    /// of the source a `NotStrictlyPositive` occurrence `in the type of the
    /// constructor c` was written in.
    pub constructor_ranges:
        Option<rustc_hash::FxHashMap<crate::syntax_internal::QNameId, agda_syntax::position::Range>>,
    /// The range of the name a data or record type's *definition* was
    /// written with (`data D where`), which for a type declared apart is not
    /// the signature's that its interned name keeps: upstream's `getRange q`
    /// of the names `checkStrictlyPositive` checks.  Kept beside
    /// [`Self::def_occurrences`].
    pub def_name_ranges:
        Option<rustc_hash::FxHashMap<crate::syntax_internal::QNameId, agda_syntax::position::Range>>,
    /// The calls recorded while a block's call graph is extracted again to
    /// print its `TerminationIssue` (`rules::decl::check_termination`);
    /// `None` on every other run.
    pub term_calls: Option<Vec<crate::termination::term_check::TermCallRecord>>,
    /// The functions the type checker made whose name is never written:
    /// `checkSharpApplication`'s `♯-i` and the with-functions.  A call to
    /// one is at the range the name was made with (`setRange (getRange c)`
    /// for a `♯-i`, none for a with-function).  Kept beside
    /// [`Self::def_occurrences`].  A `♯-i`'s entry is the number of context
    /// variables it is lifted over: upstream defines it in a fresh module
    /// with those as parameters (`inFreshModuleIfFreeParams`), which a call
    /// printed in that module (`withCurrentModule (qnameModule g)`) drops.
    pub generated_defs: rustc_hash::FxHashMap<crate::syntax_internal::QNameId, Option<u32>>,
    /// The term each application of a member of the mutual block being
    /// checked elaborated to, with where its head was written: upstream's
    /// `Def f es` keeps `getRange f`, which tells apart the calls of a
    /// clause that writes the callee at several places
    /// (`loop (suc n) ⋆ loop n`), and this port's interned names do not.
    /// Read by `rules::decl::termination_issue_text`, dropped by the block's
    /// termination check; journaled ([`Undo::CallTermAdded`]), so a
    /// speculative elaboration's entries, whose metas a rollback reuses, go
    /// with it.  Kept beside [`Self::def_occurrences`].
    pub call_terms: Vec<CallTerm>,
    /// The range of the clause being checked (`checkClause`'s `getRange
    /// c`, the internal clause's `clauseFullRange`), for
    /// [`CallTerm::clause`]; `None` outside a clause.
    pub current_clause: Option<agda_syntax::position::Range>,
    /// Error rendering (`crate::error_pretty`): the call payloads, error
    /// sites and constraint calls recorded while a failed declaration is
    /// checked again to render its type error
    /// (`crate::error_pretty::render_in_place`).  `None` everywhere else,
    /// which is what keeps the hot paths free of it.
    pub errors: Option<Box<crate::error_pretty::ErrorRecords>>,
    /// The printing options a type error's body is rendered under, while the
    /// checked module's own declarations are checked, when the printer
    /// honours them.  `None`: no body is rendered, and no declaration is
    /// checked again.
    pub error_print_opts: Option<crate::interaction::reify::PrintOptions>,
    /// The last type error [`crate::error_pretty::render_in_place`] was
    /// asked to render, and its body if it could: the driver takes it for
    /// the error the module's check ended on.
    pub error_body: Option<crate::error_pretty::RenderedBody>,
}

/// [`PrintSites::whole_scopes`].
pub type WholeScopesFn = Rc<dyn Fn() -> Option<Vec<Rc<agda_syntax::scope::base::ScopeInfo>>>>;

impl std::fmt::Debug for PrintSites {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PrintSites")
            .field("top_module", &self.top_module)
            .field("print_opts", &self.print_opts)
            .field("whole_scopes", &self.whole_scopes.is_some())
            .finish_non_exhaustive()
    }
}

impl DisplaySites {
    /// The scope behind a handle, if one was recorded.
    pub fn scope(&self, id: ScopeId) -> Option<&Rc<agda_syntax::scope::base::ScopeInfo>> {
        (id.0 as usize).checked_sub(1).and_then(|i| self.scopes.get(i))
    }
}

/// The mutable half of `TCM`.
///
/// **All fields are private.**  See the module documentation: the accessors
/// are the API, and that is what stops the journal from being bypassed.
pub struct TCState {
    /* -- monotone: not journaled --------------------------------------- */
    /// The term arena.  Rolling back a mark leaves dead nodes behind; that is
    /// fine and is *required*, so that term ids inside an error stay
    /// readable after the rollback that discarded the computation.
    pub terms: Terms,
    /// The cold side tables a [`Closure`] refers to by handle: ranges, module
    /// names and scopes.
    ///
    /// Monotone and not journaled (the intern tables are monotone);
    /// a rolled-back branch leaves an unreferenced entry, which is the same
    /// trade the term arena makes.  The `QName` and `MetaId` tables live in
    /// [`Terms`], because the nodes refer to them.
    pub side: SideTables,
    /// Interned contexts, for [`Closure`]s.  Append-only.
    pub contexts: ContextTable,
    /// The context checkpoint tree.  Append-only; see
    /// [`crate::monad::context::Checkpoints`].
    pub checkpoints: Checkpoints,
    /// `stOpaqueBlocks` and `stOpaqueIds`, saturated; see
    /// [`crate::opacity::OpaqueTables`].  Filled once per module, before its
    /// declarations are checked, by [`crate::opacity::register_opaque_blocks`],
    /// and monotone: not journaled.
    pub opaque_blocks: crate::opacity::OpaqueTables,
    /// **Added by Wave 4.**  The abstract expressions a postponed
    /// [`TypeCheckingProblem`] refers to by [`ExprRef`]/[`ArgsRef`].
    ///
    /// Monotone and deliberately *not* journaled, like the intern tables above:
    /// a postponed problem lives inside a metavariable and must survive any
    /// rollback that does not also discard the metavariable, so the handles must
    /// never be invalidated.  See [`ExprRef`].
    pub exprs: crate::rules::ExprArena,
    /// `stPatternSyns` ∪ `stPatternSynImports`: every pattern synonym the
    /// module being checked can see, expanded, keyed by its abstract name.
    ///
    /// Filled once, before any declaration is checked, by the driver from the
    /// scope checker's [`agda_syntax::translation::concrete_to_abstract::TopLevelInfo`]
    /// (upstream's scope checker writes the same lens of the same `TCState`).
    /// Monotone and not journaled: upstream's is in `PreScopeState`, which no
    /// type-checking rollback touches.  Read by [`TCState::lookup_single_pattern_syn`].
    pub pattern_syns: agda_syntax::abstract_syntax::PatternSynDefns,
    /// `stPostDisambiguatedNames` (`Monad/Base.hs:341`): the name each
    /// overloaded constructor or projection occurrence was resolved to,
    /// keyed by the occurrence's starting offset
    /// (`crate::interaction::highlighting::store_disambiguated_name`).  Read
    /// by the highlighting (`generateConstructorInfo`) and by
    /// `warnUnusedImports`.  Journaled ([`Undo::DisambiguatedName`]): upstream's
    /// is part of the state `localTCState` and speculative checks restore, so
    /// a disambiguation inside a rolled-back attempt leaves no entry.  Written
    /// only through [`TCState::store_disambiguated_name`].
    pub disambiguated_names: std::collections::BTreeMap<u32, DisambiguatedEntry>,
    /// `funCovering`: the covering clauses `coverageCheck` produced for each
    /// function, under `--cubical` only (`Coverage.hs:165`), promoted to the
    /// persistent tier.  Read, and then dropped, by
    /// [`crate::iapply_confluence`], which upstream does too
    /// (`updateCovering (const [])` unless `--keep-covering-clauses`).
    ///
    /// Not journaled, deliberately and safely: it is *overwritten* every time
    /// a function's coverage is checked and *removed* whenever that check does
    /// not answer `Covered`, so an entry left by a rolled-back attempt can
    /// only be read for a function whose clauses were coverage-checked again
    /// since -- which replaced it.  Kept out of `FunctionData` so that the
    /// interface format does not change for a field upstream itself clears
    /// before serialising.
    pub covering: FxHashMap<QNameId, std::rc::Rc<[Clause]>>,
    /// `getPartialDefs` (`Monad/Base.hs:1073`): `stLocalPartialDefs`
    /// (`Coverage.hs:210`), the functions whose coverage
    /// check found a missing case and which are in the signature with a
    /// partial case tree all the same, together with
    /// `stImportedPartialDefs`, those of the imported modules.  An image
    /// carries its module's own (`iPartialDefs`, the `PARTIAL_DEFS` section)
    /// and [`TCState::import_partial_defs`] is `mergeInterface`'s union
    /// (`Interaction/Imports.hs:401`), so an importer has the same set
    /// whether it checked the import or loaded it.  Upstream's reader is the reducer
    /// (`Reduce/Fast.hs:1416`, `MissingClauses` rather than `__IMPOSSIBLE__`
    /// at a failed match), which this port does not need: a `Fail` leaf is
    /// stuck whatever the function.  The reader here is the driver's coverage
    /// row, which must not take such a function's `funCompiled` for a
    /// covering one.
    ///
    /// Not journaled, as [`TCState::covering`] is not and for the same
    /// reason: the entry is removed at the start of every coverage check of
    /// the function and written only on its `Incomplete` answer, so an entry
    /// left by a rolled-back attempt names either a function that is gone or
    /// one whose check has run again since.
    ///
    /// The value is whether `CoverageIssue` was raised for it: `false` under
    /// `{-# NON_COVERING #-}` (`eCoverageCheck`, `Coverage.hs:211`), where
    /// upstream lists the function and says nothing.  An imported entry is
    /// `false` too: a module whose `CoverageIssue` stood has no image.
    pub partial_defs: FxHashMap<QNameId, bool>,

    /// `checkFunDefS`' live `traceCall (CheckFunDefCall i f …)`
    /// (`Rules/Def.hs:256`): the function being defined and `getRange i`.
    /// Set and restored by `rules::def::check_fun_def_s`; read by the
    /// warnings raised under that call whose range and frame are the call's
    /// (`crate::warning_pretty`).  Plain state, not journaled: it is restored
    /// on every way out of the function it is set in.
    pub fun_def_call: Option<(QNameId, RangeId)>,
    /// The function whose coverage check (`coverageCheck`) is running: no
    /// call is traced between `checkFunDefS` and the splits it makes, so the
    /// frame of a warning raised there is [`TCState::fun_def_call`]'s.
    pub covering_fun: Option<QNameId>,
    /// A warning body under construction met a name it could not spell
    /// without a scope (`rewriting::in_scope_name`): the warning is raised
    /// deferred.  Taken by the raise site.
    pub warning_wants_scope: std::cell::Cell<bool>,

    /// How many [`crate::primitive::cubical::kan::kan_whnf`] calls are
    /// open: the fuse on reduction nested inside a Kan operation.  Not
    /// journaled -- it is balanced by its only writer on every path.
    pub kan_nesting: u32,

    /* -- backtrackable: journaled -------------------------------------- */
    metas: MetaStore,
    /// The first meta slot of the top-level module being checked: a cone is
    /// checked in one state, and a meta below this belongs to an earlier
    /// module (`currentTopLevelModule` in `Unquote.hs`'s `StaleMeta` check).
    pub top_level_meta_start: usize,
    /// The blocker of the last `reduceQuotedTerm` that met an unsolved meta
    /// (upstream's `BlockedOnMeta`), set by `reflection::unquote::reduce_quoted`
    /// alongside its refusal and taken by `reflection::eval::unquote_tactic`.
    /// A side channel rather than a `TCErr` variant, so that every handler
    /// keeps treating the error as the refusal it otherwise is.
    pub unquote_blocked: Option<crate::syntax_internal::Blocker>,
    /// An `UnquoteError` thrown with `throwError` in `UnquoteM`'s `ExceptT`
    /// (`reflection::unquote::throw`), on its way to the boundary of the
    /// unquote run, where it becomes `UnquoteFailed`.  A side channel for the
    /// same reason as [`TCState::unquote_blocked`], and so that `catchTC`,
    /// which upstream does not show these errors, cannot catch one.
    pub unquote_failed: Option<crate::monad::base::UnquoteError>,
    /// Meta slot ranges of imported modules that were checked under
    /// `--allow-unsolved-metas`.  Upstream runs `checkSolvedMetas` once per
    /// module under that module's options, so an importer is never charged
    /// with them; `agda-cli`'s audit reads this to do the same.  Not
    /// journaled: written once per cone, between modules.
    pub audit_excused_metas: Vec<std::ops::Range<usize>>,
    /// A declaration failed and a later one in the same list was never
    /// checked ([`crate::rules::decl::check_decls_indexed`]).  Upstream goes
    /// on past a declaration's leftover constraints, so whatever the skipped
    /// declarations would have left unsolved is in its end-of-module report
    /// and not in this state: `agda-cli` must not order the unsolved kinds
    /// against each other then.  Not journaled; conservative if stale.
    pub decls_skipped_after_error: bool,
    /// A batch run of the module being checked (not an import): a
    /// declaration's leftover constraints stay in the state and checking
    /// goes on, as upstream's `checkDecl` does, instead of failing the
    /// declaration with `UnsolvedConstraints` (`rules::decl::check_solved`).
    /// Set by the driver.
    pub defer_unsolved_batch: bool,
    /// [`Self::defer_unsolved_batch`] kept a declaration's constraints.
    pub batch_deferred_constraints: bool,
    /// One of the constraints [`Self::defer_unsolved_batch`] kept is not a
    /// hole's boundary face (`constraints::inert_boundary_constraint`), or
    /// the declaration also left a postponed problem: under
    /// `--allow-unsolved-metas` `agda-cli` then refuses the run.
    pub batch_deferred_not_inert: bool,
    /// `tryAddBoundary` may have recorded a face this port could not decide
    /// (an `isInteractionMetaB` through a blocked meta): every reader of an
    /// interaction point's `ipBoundary` refuses.
    pub ip_boundary_unknown: bool,
    /// An extended lambda's free parameters: how many variables of the
    /// context it was created in it is abstracted over.  Upstream makes a
    /// fresh section for them (`inFreshModuleIfFreeParams`), so
    /// `freeVarsToApply` of the lambda's name is that context.
    pub ext_lam_free_vars: std::collections::HashMap<QNameId, u32>,
    /// Data signatures made by the reflection `declareData`
    /// (`Unquote.hs:1023`).  Upstream accepts a module that leaves one
    /// without a definition (`runUnquoteM`'s `isDefined` passes a
    /// `DataOrRecSigDefn`, `Unquote.hs:127`; `test/Succeed/Issue7576b`),
    /// where a written `data D : Set` left undefined is the nicifier's
    /// `MissingDefinitions`.  Read by `agda-cli`'s audit only, for the module
    /// that made them; not journaled (a rolled-back entry names no
    /// definition).
    pub reflected_data_sigs: std::collections::HashSet<QNameId>,
    /// Memo of `isPropM (defType info)` for `unfoldDefinitionStep`'s
    /// `prp == Right True` (`Reduce.hs:729,741`); see
    /// `reduce::def_type_is_prop`.  Only unblocked answers are stored.  Not
    /// journaled: a definition's type does not change once added.
    pub prop_valued_defs: FxHashMap<QNameId, bool>,
    /// The definitions whose `prop_valued_defs` answer is being computed
    /// right now.  Reducing a type's sort can unfold the very definition
    /// being asked about (a level `G (suc n)` whose clause calls `c n (P n)`
    /// with `c : … → Set (G (suc n)) → Level`, term-hole-oracle
    /// RejSortLinkCall).  A re-entrant ask is answered as a blocked one (not
    /// `Prop`).
    ///
    /// Why upstream has no such set: not pinned down.  Making `prp` lazy as
    /// upstream's is (forced only by `dontUnfold`, `Reduce.hs:738`) does not
    /// avoid the cycle: `may_unfold` already decides the earlier disjuncts
    /// and the allowed-reductions gate before `prp` is asked, exactly where
    /// `reduceNormalE` forces it, and `c` reaches that point upstream too.
    /// The difference is elsewhere: agda 2.9.0 never re-reduces `c`'s sort
    /// into the level (plausibly its stored `defType` sort is already decided,
    /// e.g. by an older `piSortAbs` that settles weakly rigid occurrences;
    /// this port follows the newer source's `#8393` refusal).  Until that is
    /// ported, this set is what makes the eager evaluation terminate.
    pub prop_in_progress: Vec<QNameId>,
    /// The records whose eta-equality came from `{-# ETA_EQUALITY #-}`:
    /// upstream's `EtaEquality YesEta EtaFromPragma` (`Rules/Record.hs:204`),
    /// as opposed to [`EtaEquality::Specified`]'s `EtaFromDirective`.  The one
    /// reader is `rules::decl::unguarded_record`, whose `EtaFromPragma ->
    /// return ()` arm (`Records.hs:524`) is the pragma's effect there: it
    /// silences `UnguardedEtaRecord`.  Upstream carries the provenance inside
    /// `recEtaEquality'`; this port's [`EtaEquality`] has no third
    /// constructor, and widening it would change the serialised layout for a
    /// fact read only while the record's own mutual block is checked — in the
    /// module that declares it, never after an import.  Not journaled: an
    /// entry left by a rolled-back block names a record that, if declared
    /// again, is declared by the same source under the same pragma.
    pub eta_from_pragma: FxHashSet<QNameId>,
    constraints: Constraints,
    signature: Signature,
    mutual_blocks: Vec<FxHashSet<QNameId>>,
    /// The mutual blocks whose `mutualChecks` have not started yet: pushed by
    /// `rules::decl::check_mutual_block` when it opens a block, popped (on
    /// every exit path) just before that block's post-passes run.
    ///
    /// Read by `rules::def::check_fun_def_resumed`, which has to know whether
    /// a definition whose clauses arrive through a `CheckFunDef` constraint
    /// will still be seen by its block's ordinary post-passes (block on this
    /// stack: yes, so the late ones are skipped) or has missed them (block not
    /// on it: run them now).  A stack scoped to `check_mutual_block`'s frame,
    /// not a set, so that a `MutualId` reused after an undo can never meet a
    /// stale entry.
    pub mutual_checks_pending: Vec<MutualId>,
    /// How many `check_decl` frames are open; `0` outside any declaration.
    pub decl_depth: u32,
    interaction_points: Vec<InteractionPoint>,
    /// Metas the solver has ever touched: an assignment was attempted, or a
    /// constraint mentioned them, whatever became of it.  Not upstream state.
    /// The termination checker's `MetaV` arm reads it (see
    /// `termination::term_check`): a hole outside this set was never
    /// constrained, so agda's unifier cannot have solved it either.  It is
    /// deliberately not part of the undo log: a mark made inside a
    /// speculative attempt that is rolled back still counts.
    ever_constrained: FxHashSet<MetaId>,
    /// Set when a constraint's metas could not be gathered; every meta then
    /// counts as constrained.
    ever_constrained_poisoned: bool,
    /// `stPostPendingInstances`, the second half of `stInstanceDefs`: the
    /// instances whose head type is not yet known.
    ///
    /// Filled by `addTypedInstance'`'s `OutputTypeNameNotYetKnown` arm
    /// together with a [`Constraint::ResolveInstanceHead`], drained by that
    /// constraint (`resolveInstanceHead`), and read by `getInstanceDefs`,
    /// which postpones *every* instance search while it is non-empty — an
    /// instance not yet filed under its class could be the candidate that
    /// makes a goal ambiguous.  All three are ported
    /// (`crate::instance_arguments`); every change is journalled.
    pending_instances: FxHashSet<QNameId>,
    /// The problems `rules::decl`'s `in_declaration_` opened: one per
    /// declaration, to find what a declaration left behind.  Upstream has no
    /// such problem, so `Set.size eActiveProblems` readers leave them out
    /// ([`TCState::upstream_problem_count`]).
    declaration_problems: FxHashSet<ProblemId>,
    /// `stScope`'s `_scopeInScope`: the abstract names the current scope can
    /// spell, installed by `setScope` at every `A.ScopedDecl` and
    /// `A.ScopedExpr` the checker enters (`Rules/Decl.hs:173`,
    /// `Rules/Term.hs:1479`).  Its one reader is instance search's
    /// `candidate` filter (`isNameInScope`, `InstanceArguments.hs:310`).
    ///
    /// `None` means no scope has been installed — a declaration that did not
    /// come through a `ScopedDecl` — and instance search refuses rather than
    /// guess, because both guesses (every instance, no instance) can be a
    /// wrong accept.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Only the in-scope set, not the whole `ScopeInfo`: it is all the type
    /// checker reads, and an `im::OrdSet` clone is one reference-count bump.
    /// Like upstream's `setScope` it is plain state; `checkExpr'` puts it
    /// back with `localScope` (`crate::rules::term::local_scope`).  Unlike
    /// upstream it is not rolled back
    /// by `undo_mark`/`rollback`; instance search's candidate checks, the
    /// rollbacks that matter here, check no expressions.
    pub scope_in_scope: Option<agda_syntax::scope::base::LazyInScopeSet>,
    /// The whole `ScopeInfo` `setScope` installed, minus its fixities
    /// (`ScopeInfo::for_printing`).  Read by `candidate`'s `filterQualified`
    /// (`InstanceArguments.hs:365`) under `--no-qualified-instances`, which asks
    /// `inverseScopeLookupName'` whether an instance is in scope under an
    /// *unqualified* name, and by the reflection `formatErrorParts`, which
    /// prints names as `abstractToConcrete` does in the current scope.
    /// `None` before any `setScope` and for a slim snapshot (which only an
    /// `unquoteDecl`/`unquoteDef` expression, `--no-qualified-instances` and
    /// an interaction load avoid); both readers then refuse.
    /// Saved and restored with [`TCState::scope_in_scope`] (see
    /// [`SavedScope`]).
    pub scope_qualified: Option<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>>,
    /// The name supply of the scope checks the type checker itself runs
    /// (`checkFromStringTC`'s `concreteToAbstract_`, `Unquote.hs:813`): even
    /// counters in [`TCState::tc_name_space`], where the type checker's own
    /// names are the odd ones, so a name bound in such a string is no name
    /// of the module's scope check and none of the type checker's.  Renewed
    /// when the name space changes (a new module of the cone).
    pub string_scope_supply: Option<agda_syntax::abstract_syntax::name::NameIdSupply>,
    /// The names `extendContext` and `inContext` have bound around the
    /// running metaprogram (`extendCxt`'s `locallyScope scopeLocals`,
    /// `Unquote.hs:896`), outermost first: locals of the scope a string is
    /// checked in (`reflection::eval::scope_check_string`).
    pub macro_locals: Vec<(agda_syntax::concrete::name::Name, agda_syntax::scope::base::LocalVar)>,
    /// `ScopeInfo::serial` of the scope `setScope` installed last: which of
    /// the scope checker's annotations it is (0: none).  See
    /// [`TCState::whole_scope`].
    pub scope_serial: u32,
    /// What an *interaction* load needs to print a goal and nothing else
    /// does; `None` for a batch run, which then pays nothing for it.  See
    /// [`DisplaySites`].
    pub display: Option<Box<DisplaySites>>,
    /// What warnings are printed from; see [`PrintSites`].
    pub printing: PrintSites,
    /// The display forms of `DISPLAY` pragmas (`checkDisplayPragma`,
    /// `Rules/Display.hs:27`): see [`PragmaDisplayForms`].
    pub pragma_display: PragmaDisplayForms,
    flags: FxHashMap<StateFlagKey, bool>,
    fresh: [u32; 9],

    /* -- the journal --------------------------------------------------- */
    journal: Vec<Undo>,
    /// How many marks are live.  Journaling is skipped when this is zero,
    /// which is the common case at the top level.
    journal_depth: u32,
    /// How many times [`TCState::rollback`] has run.  Error rendering
    /// (`crate::error_pretty`) prints in the state the error was raised in, and
    /// refuses when a rollback since then may have changed it.
    rollbacks: u64,

    /* -- reporting ----------------------------------------------------- */
    warnings: Vec<TCWarning>,

    /// **Added by the Wave-2 evaluator.**  The `meta_generation`: bumped on
    /// every meta assignment and on every signature change, so that the
    /// reduction and conversion caches can treat a stale entry as a miss.
    ///
    /// Deliberately *not* journaled and deliberately monotone: rolling back a
    /// meta assignment must also invalidate, and a counter that only ever goes
    /// up gets that for free (the rollback bumps it again).
    reduce_generation: u64,
    /// **Added by the Wave-2 evaluator.**  The whnf memo table.  Derived
    /// data: never journaled, dropped wholesale when the generation moves.
    reduce_cache: crate::reduce::ReduceCache,
    /// Definitions patched since the last [`TCState::promote_since`]; see there.
    dirty_defs: Vec<DefId>,

    /* -- configuration: built once, then read only -------------------- */
    /// `stLocalBuiltins` + `stImportedBuiltins`: what the `{-# BUILTIN #-}`
    /// pragmas and `primitive` blocks of this module and its imports bound.
    ///
    /// It lives in this section, rather than being journaled, because a builtin
    /// is bound by a pragma at the top level of a module and never inside a
    /// speculative block; see [`crate::monad::builtin`]'s deviation note.
    /// [`crate::monad::builtin::refresh_derived_registries`] keeps
    /// [`TCState::cubical`] and the evaluator's nat constructors in step with
    /// it.
    builtins: crate::monad::builtin::BuiltinThings,

    /// The cubical interval names, registered rather than looked up; see
    /// [`TCState::set_cubical_names`].
    ///
    /// A *derived* cache of [`TCState::builtins`] rather than an independent
    /// registry: [`crate::monad::builtin::refresh_derived_registries`]
    /// recomputes it on every binding.  It is a cache because the conversion
    /// checker's inner loop should compare seven `QNameId`s rather than do
    /// seven hash lookups.
    cubical: CubicalNames,

    /// The subsystem switches, as named fields.
    ///
    /// A plain struct of named switches, built once and
    /// threaded through the type-checker state, greppable and testable.  This
    /// is that struct's home.  It is `Copy` and read-only after construction.
    policy: DialectPolicy,

    /// `stPragmaOptions`: the file's options, after `checkPragmaOptions`.
    ///
    /// Upstream this is a journaled `Lens' TCState PragmaOptions`, because
    /// `withPragmaOptions` and the `OPTIONS`-in-a-module machinery restore it.
    /// Here it lives with the configuration and is set once, by the driver,
    /// before any declaration is checked — the two things that would change it
    /// mid-run (`setPragmaOptions` from a nested module's `OPTIONS` pragma, and
    /// `Rules/Decl.hs`'s `{-# OPTIONS #-}` handling) are both unported, and
    /// `agda-cli` reads the pragmas off the *module header*, which upstream
    /// also does before checking starts.  When a mid-run setter lands it has to
    /// become journaled; [`TCState::set_pragma_options`] is the one writer, so
    /// that is a local change.
    ///
    /// Before this field existed, `conversion::opts` hard-coded `prop`,
    /// `type_in_type`, `omega_in_omega`, `cumulativity`, `level_universe`,
    /// `guarded`, `first_order` and `double_check` to `false`, and
    /// `TerminationPolicy` could read neither `--guardedness` nor
    /// `--termination-depth`.
    pragma_options: PragmaOptions,

    /// The [`ModuleNameHash`] half of every name the *type checker* mints
    /// ([`TCState::fresh_name_like`], `addRecordNameContext`), for the module
    /// being checked right now.
    ///
    /// Upstream a `NameId` is `(counter, moduleNameHash)` with the hash of the
    /// module being checked (`setTopLevelModule`, `Monad/State.hs:466`:
    /// ``stFreshNameId `setTCLens'` NameId 0 hash``), so the names one module
    /// invents can never collide with another's.  This port checks a whole cone in one
    /// `TCState` with one counter, which is enough while every module of the
    /// cone is elaborated in the same run.  It stops being enough the moment a
    /// module is *installed from its interface* (`mergeInterface`): its
    /// invented names carry the counter values of the run that wrote it, and a
    /// module elaborated in this run counts from zero again.  `QName` equality
    /// is `NameId` equality, so two different `.mkGeneralizeTel`s would intern
    /// to one `QNameId` and one definition would silently replace the other.
    ///
    /// So the driver sets this per module (see [`tc_name_space_for`]), and two
    /// modules' invented names are disjoint by construction whatever the
    /// counter says.  [`TC_NAME_SPACE`] is the default for a state nobody
    /// configured, which is every unit test.
    pub tc_name_space: ModuleNameHash,
    /// `stImportedModulesTransitive` for the module being checked, as far as
    /// rewriting needs it: the modules whose rules it may use besides its own
    /// ([`RewriteRule::top`]).  `None` is "every rule", right for the file's
    /// own module, whose cone is exactly its transitive imports.  The driver
    /// sets it per cone module, which share this one state.
    pub rewrite_visible: Option<std::rc::Rc<ModuleSet>>,
    /// Why `mergeInterface`'s confluence check of imported rules
    /// (`Interaction/Imports.hs:354-377`) could not be run over the cone, if
    /// it could not.  Set by the driver, read by its audit's confluence row.
    pub merge_confluence_gap: Option<&'static str>,
}

/// A set of modules, for [`TCState::rewrite_visible`].
pub type ModuleSet = rustc_hash::FxHashSet<ModuleNameHash>;

type StateFlagKey = u8;

/// The cubical interval names the conversion checker recognises.
///
/// # Deviation from the Haskell original
///
/// Upstream reaches these through `Monad/Builtin.hs`'s `getBuiltinName'` /
/// `getPrimitiveName'`, which is a `Map String Term` in `TCState` filled by
/// `{-# BUILTIN #-}` pragmas.  That module is unported, so — exactly as
/// `reduce.rs` does for `zero`/`suc` — the names a landed pass needs are
/// registered by hand.  `i0` and `i1` are *constructors*, so no amount of
/// looking at `Defn::Primitive`'s name would find them; the rest could be
/// recognised that way but are kept here so that one struct answers the whole
/// question.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct CubicalNames {
    /// `builtinIZero`, the constructor `i0`.
    pub izero: Option<QNameId>,
    /// `builtinIOne`, the constructor `i1`.
    pub ione: Option<QNameId>,
    /// `primIMin`.
    pub imin: Option<QNameId>,
    /// `primIMax`.
    pub imax: Option<QNameId>,
    /// `primINeg`.
    pub ineg: Option<QNameId>,
    /// `builtinInterval`, the type `I`.
    pub interval: Option<QNameId>,
    /// `builtinIsOne`.
    pub is_one: Option<QNameId>,
}

/// `InteractionPoint`.
#[derive(Clone, Debug)]
pub struct InteractionPoint {
    pub range: RangeId,
    pub scope: ScopeId,
    pub meta: Option<MetaId>,
    pub solved: bool,
    /// `ipBoundary`: `IPBoundary (Map (IntMap Bool) Term)`, the faces
    /// `tryAddBoundary` (`MetaVars.hs:1898`) recorded, each key a face (the
    /// meta's context variables, by de Bruijn index, set to `i0`/`i1`) and
    /// each value the term on it, abstracted over the meta's telescope.
    /// The `BTreeMap` of the ascending key lists orders as `Map (IntMap
    /// Bool)` does.
    pub boundary: std::collections::BTreeMap<Vec<(u32, bool)>, TermId>,
}

impl Default for TCState {
    fn default() -> Self {
        TCState::new()
    }
}

impl TCState {
    pub fn new() -> TCState {
        TCState {
            terms: Terms::new(),
            side: SideTables::new(),
            contexts: ContextTable::new(),
            checkpoints: Checkpoints::new(),
            opaque_blocks: crate::opacity::OpaqueTables::default(),
            exprs: crate::rules::ExprArena::new(),
            covering: FxHashMap::default(),
            partial_defs: FxHashMap::default(),
            fun_def_call: None,
            covering_fun: None,
            warning_wants_scope: std::cell::Cell::new(false),
            kan_nesting: 0,
            metas: MetaStore::default(),
            top_level_meta_start: 0,
            unquote_blocked: None,
            unquote_failed: None,
            audit_excused_metas: Vec::new(),
            decls_skipped_after_error: false,
            defer_unsolved_batch: false,
            batch_deferred_constraints: false,
            batch_deferred_not_inert: false,
            ip_boundary_unknown: false,
            ext_lam_free_vars: Default::default(),
            reflected_data_sigs: Default::default(),
            prop_valued_defs: Default::default(),
            prop_in_progress: Vec::new(),
            eta_from_pragma: Default::default(),
            constraints: Constraints::default(),
            signature: Signature::default(),
            mutual_blocks: Vec::new(),
            mutual_checks_pending: Vec::new(),
            decl_depth: 0,
            interaction_points: Vec::new(),
            ever_constrained: FxHashSet::default(),
            ever_constrained_poisoned: false,
            pending_instances: FxHashSet::default(),
            declaration_problems: FxHashSet::default(),
            scope_in_scope: None,
            scope_qualified: None,
            string_scope_supply: None,
            macro_locals: Vec::new(),
            scope_serial: 0,
            display: None,
            printing: PrintSites::default(),
            pragma_display: PragmaDisplayForms::default(),
            flags: FxHashMap::default(),
            fresh: [0; 9],
            journal: Vec::new(),
            journal_depth: 0,
            rollbacks: 0,
            warnings: Vec::new(),
            pattern_syns: Default::default(),
            disambiguated_names: Default::default(),
            reduce_generation: 0,
            reduce_cache: crate::reduce::ReduceCache::default(),
            dirty_defs: Vec::new(),
            builtins: crate::monad::builtin::BuiltinThings::new(),
            cubical: CubicalNames::default(),
            policy: DialectPolicy::agda(),
            pragma_options: PragmaOptions::default(),
            tc_name_space: TC_NAME_SPACE,
            rewrite_visible: None,
            merge_confluence_gap: None,
        }
    }

    /* -- the journal API ------------------------------------------------ */

    /// Take a mark.  O(1).
    pub fn undo_mark(&mut self) -> UndoMark {
        self.journal_depth += 1;
        UndoMark {
            journal: self.journal.len() as u32,
            scratch: self.terms.scratch_mark(),
            metas: self.metas.local.len() as u32,
            constraints: self.constraints.arena.len() as u32,
            defs: self.signature.defs.len() as u32,
            warnings: self.warnings.len() as u32,
            checkpoints: self.checkpoints.len() as u32,
        }
    }

    /// Has anything other than a fresh-name counter changed since `mark`?
    ///
    /// The question `pureConversion` (`Conversion/Pure.hs:21`) answers by
    /// construction: it runs under `ePureConversion`, where `assignV`,
    /// `newMeta'` and `addConstraint` are all `patternViolation`
    /// (`MetaVars.hs:74,77`, `Constraints.hs:50`), so a comparison that
    /// *succeeds* there succeeds without solving, creating or postponing
    /// anything.  This build has no `ePureConversion`; a caller that rolls
    /// back after the comparison asks this instead, and treats a `true` as
    /// "upstream would have blocked", never as "equal".
    ///
    /// Conservative on purpose: every journal record counts except
    /// [`Undo::Fresh`] (a name counter), [`Undo::CheckpointAdded`] (going
    /// under a binder) and [`Undo::Flag`] (the three `stPost*` booleans), none
    /// of which records a solution, a meta or a constraint.  The path
    /// compression that [`Undo::MetaInstantiation`] also records *does*
    /// count.  Over-counting can only turn an "equal" into a refusal.
    #[must_use]
    pub fn changed_since(&self, mark: &UndoMark) -> bool {
        self.metas.local.len() as u32 != mark.metas
            || self.constraints.arena.len() as u32 != mark.constraints
            || self.signature.defs.len() as u32 != mark.defs
            || self.journal[mark.journal as usize..]
                .iter()
                .any(|u| !matches!(u, Undo::Fresh(..) | Undo::CheckpointAdded | Undo::Flag(..) | Undo::CallTermAdded(..)))
    }

    /// How many marks are live.  With [`TCState::unwind_journal_depth`], for
    /// a caller that catches a panic raised under a mark of its own
    /// (`crate::error_pretty::render_in_place`): the marks taken inside the
    /// panicking computation were never committed or rolled back.
    pub fn journal_depth(&self) -> u32 {
        self.journal_depth
    }

    /// See [`TCState::journal_depth`].
    pub fn unwind_journal_depth(&mut self, depth: u32) {
        debug_assert!(depth <= self.journal_depth);
        self.journal_depth = depth;
    }

    /// Discard the undo records since `mark`, keeping the mutations.
    pub fn commit(&mut self, mark: UndoMark) {
        debug_assert!(self.journal_depth > 0);
        self.journal_depth -= 1;
        if self.journal_depth == 0 {
            self.journal.clear();
        } else {
            // Records below an outer live mark must survive.
            debug_assert!(mark.journal as usize <= self.journal.len());
        }
    }

    /// A one-line summary of the tables a module of the cone can leave
    /// behind (`RAGDA_STATE_DIGEST`), for `scripts/module-drop-oracle.sh`:
    /// after a module is checked, written and installed from its image, the
    /// state must summarise exactly as in a run that only installed it.
    ///
    /// Sizes only, nothing that depends on the session's interning order
    /// (handle values, sums of handles), so that the two runs are
    /// comparable.  Left out: the arenas that only ever grow and are read
    /// through handles (terms, names, ranges, contexts), what the module
    /// leaves in them being unreachable once its tables are gone; the
    /// warnings and the `DISPLAY` accounting, which are this run's output;
    /// and the name counter, reset as each module starts.
    #[must_use]
    pub fn module_digest(&self) -> String {
        let s = &self.signature;
        let c = &self.constraints;
        let mut fresh = self.fresh;
        fresh[counter_index(Counter::Name)] = 0;
        let cub = self.cubical;
        let cubical = [cub.izero, cub.ione, cub.imin, cub.imax, cub.ineg, cub.interval, cub.is_one]
            .iter()
            .filter(|x| x.is_some())
            .count();
        let mut out = String::new();
        use std::fmt::Write as _;
        let _ = write!(
            out,
            "defs={} by_name={} sections={} rew={}/{} inst={}/{} cc={} | metas={} open={} insts={} probs={} remote={} aux={} eta_l={} | cons={} awake={} sleeping={} by_meta={} by_problem={} by_def={} always={} check_l={} | builtins={:?} cubical={} disp={}/{} opaque={}/{}/{} | covering={} partial={} extlam={} refl={} prop={} eta={} mutual={}/{} ips={} ever={} pending={} declprob={} disamb={} flags={} fresh={:?} excused={} exprs={:?} origins={} gen={} ckpts={}",
            s.defs.len(),
            s.by_name.len(),
            s.sections.len(),
            s.rewrite_rules.len(),
            s.rewrite_rules.values().map(|r| r.len()).sum::<usize>(),
            s.instances.len(),
            s.instances.values().map(|v| v.len()).sum::<usize>(),
            s.cc.len(),
            self.metas.local.len(),
            self.open_metas().count(),
            self.metas.instantiations.len(),
            self.metas.problems.len(),
            self.metas.remote.len(),
            self.metas.aux.len(),
            self.metas.eta_listeners.len(),
            c.arena.len(),
            c.awake.len(),
            c.sleeping.ones,
            c.by_meta.len(),
            c.by_problem.len(),
            c.by_def.len(),
            c.always_sleeping.len(),
            c.check_listeners.len(),
            self.builtins.sizes(),
            cubical,
            self.pragma_display.forms.values().map(Vec::len).sum::<usize>(),
            self.pragma_display.failed.len(),
            self.opaque_blocks.unfolding.len(),
            self.opaque_blocks.index.len(),
            self.opaque_blocks.names.len(),
            self.covering.len(),
            self.partial_defs.len(),
            self.ext_lam_free_vars.len(),
            self.reflected_data_sigs.len(),
            self.prop_valued_defs.len(),
            self.eta_from_pragma.len(),
            self.mutual_blocks.len(),
            self.mutual_checks_pending.len(),
            self.interaction_points.len(),
            self.ever_constrained.len(),
            self.pending_instances.len(),
            self.declaration_problems.len(),
            self.disambiguated_names.len(),
            self.flags.values().filter(|v| **v).count(),
            fresh,
            self.audit_excused_metas.len(),
            self.exprs.lens(),
            self.printing.display_origins.len(),
            self.side.gen_param_names.len(),
            self.checkpoints.len(),
        );
        out
    }

    /// Where the state stood before a module of the cone was checked, so that
    /// once its interface is written the module can be taken out again and
    /// installed from that image (see [`ModuleCheckpoint`]).
    pub fn begin_module_checkpoint(&mut self) -> ModuleCheckpoint {
        ModuleCheckpoint {
            mark: self.undo_mark(),
            builtins: self.builtins.clone(),
            cubical: self.cubical,
            rewrite_rules: self.signature.rewrite_rules.clone(),
            rewrite_rule_log: self.signature.rewrite_rule_log.len(),
            rewrite_rule_mark: self.signature.rewrite_rule_mark,
            pragma_display: self.pragma_display.clone(),
            display_origins: self.printing.display_origins.len(),
            display_origins_mark: self.printing.display_origins_mark,
            opaque_blocks: self.opaque_blocks.clone(),
            partial_defs: self.partial_defs.clone(),
            covering: self.covering.clone(),
            ext_lam_free_vars: self.ext_lam_free_vars.clone(),
            reflected_data_sigs: self.reflected_data_sigs.clone(),
            prop_valued_defs: self.prop_valued_defs.clone(),
            eta_from_pragma: self.eta_from_pragma.clone(),
            mutual_checks_pending: self.mutual_checks_pending.clone(),
            declaration_problems: self.declaration_problems.clone(),
            remote_metas: self.metas.remote.clone(),
            gen_param_names: self.side.gen_param_names.clone(),
            audit_excused_metas: self.audit_excused_metas.len(),
            exprs: self.exprs.lens(),
            meta_side: (self.metas.instantiations.len(), self.metas.aux.len(), self.metas.problems.len()),
            cc_len: self.signature.cc_len,
            qnames: self.terms.qname_count(),
            persistent: self.terms.persistent_mark(),
            contexts: self.contexts.count(),
            pragma_log: self.pragma_display.log.len(),
        }
    }

    /// The module of `cp` is not taken out after all (no importable image):
    /// keep everything it did.
    pub fn keep_module_checkpoint(&mut self, cp: ModuleCheckpoint) {
        self.commit(cp.mark);
    }

    /// Take everything the module of `cp` added back out of the state: the
    /// journaled tables by [`TCState::rollback`], the rest from `cp`.  Its
    /// warnings stay: they are this run's output.  What is left is the state
    /// the module's importers would see in a run that installs it from its
    /// interface, less the image, which the caller installs next.
    pub fn restore_module_checkpoint(&mut self, cp: ModuleCheckpoint) {
        let ws = self.take_warnings_since(cp.mark.warnings);
        self.rollback(cp.mark);
        self.warnings.extend(ws);
        self.builtins = cp.builtins;
        self.cubical = cp.cubical;
        self.signature.rewrite_rules = cp.rewrite_rules;
        self.signature.rewrite_rule_log.truncate(cp.rewrite_rule_log);
        self.signature.rewrite_rule_mark = cp.rewrite_rule_mark;
        // The forms themselves come back from the image; the logs and the
        // count of pragmas that reached `checkDisplayPragma` are this run's
        // accounting of the pragmas its scope checker met (the printer
        // refuses when a pragma met was never accounted for), so they stay.
        let installed = self.pragma_display.installed;
        let log = std::mem::take(&mut self.pragma_display.log);
        let failed_log = std::mem::take(&mut self.pragma_display.failed_log);
        self.pragma_display = cp.pragma_display;
        self.pragma_display.installed = installed;
        self.pragma_display.log = log;
        self.pragma_display.failed_log = failed_log;
        self.printing.display_origins.truncate(cp.display_origins);
        self.printing.display_origins_mark = cp.display_origins_mark;
        self.opaque_blocks = cp.opaque_blocks;
        self.partial_defs = cp.partial_defs;
        self.covering = cp.covering;
        self.ext_lam_free_vars = cp.ext_lam_free_vars;
        self.reflected_data_sigs = cp.reflected_data_sigs;
        self.prop_valued_defs = cp.prop_valued_defs;
        self.eta_from_pragma = cp.eta_from_pragma;
        self.mutual_checks_pending = cp.mutual_checks_pending;
        self.declaration_problems = cp.declaration_problems;
        self.metas.remote = cp.remote_metas;
        self.side.gen_param_names = cp.gen_param_names;
        self.audit_excused_metas.truncate(cp.audit_excused_metas);
        self.exprs.truncate(cp.exprs);
        // The metas' side tables and the case-tree arena are append-only and
        // read only through handles that the module's (now truncated) metas
        // and (rolled back) definitions held: what the module appended is
        // unreachable, so it goes, as a fresh state would never have had it.
        self.metas.instantiations.truncate(cp.meta_side.0);
        self.metas.aux.truncate(cp.meta_side.1);
        self.metas.problems.truncate(cp.meta_side.2);
        self.signature.cc.truncate(cp.cc_len as usize);
        self.signature.cc_len = cp.cc_len;
        // The name table: its entries keep their handles, but what the
        // module's check told it (respellings, the record of a name it was
        // the first to intern) gives way to what the image says.
        self.terms.forget_module_qnames_since(cp.qnames);
        // The wake-up indexes are not cleaned by a rollback (a stale entry is
        // filtered when read); here the module's entries would only pile up,
        // and its ids are handed out again to the next module.
        let n = self.constraints.arena.len();
        self.constraints.by_meta.truncate(self.metas.local.len());
        for v in &mut self.constraints.by_meta {
            v.retain(|c| (c.0 as usize) < n);
        }
        self.constraints.by_problem.retain(|_, v| {
            v.retain(|c| (c.0 as usize) < n);
            !v.is_empty()
        });
        self.constraints.by_def.retain(|_, v| {
            v.retain(|c| (c.0 as usize) < n);
            !v.is_empty()
        });
        self.constraints.sleep_seq.truncate(n);
        self.reduce_generation += 1;
        // **What the check left in the persistent tier goes too**, as
        // upstream's `freshTCM` heap does.  Everything above `cp.persistent`
        // was allocated by this module's check, and no table left after the
        // restore above reaches it: the journaled tables are rolled back,
        // the others are the checkpoint's copies or truncated to it, the
        // warnings kept are rendered text (`TCWarning::message`), the reduce
        // cache is dropped by the generation bump, and the hash-consing
        // entries go with the release.  The module's display-form log
        // entries (its own forms, read only by its own interface writer,
        // which has run) and its contexts' hash-consing entries go first.
        // A handle that did survive panics on its next read
        // ([`crate::syntax_internal::Terms::release_persistent_since`]).
        // Only while scratch reclamation is on: the module's scratch, which
        // may point into the released range, is reclaimed by the caller.
        if crate::promote_state::reclaim_enabled() {
            self.pragma_display.log.truncate(cp.pragma_log);
            self.contexts.forget_since(cp.contexts);
            self.terms.release_persistent_since(cp.persistent);
        }
    }

    /// Undo every mutation since `mark`.  O(changes since the mark).
    ///
    /// Does **not** touch the term arena, so errors stay readable.
    pub fn rollback(&mut self, mark: UndoMark) {
        debug_assert!(self.journal_depth > 0);
        self.rollbacks += 1;
        while self.journal.len() > mark.journal as usize {
            let u = self.journal.pop().expect("journal underflow");
            self.undo_one(u);
        }
        // Creations are undone by truncation, which the records above have
        // already accounted for; these are the belt-and-braces equivalents.
        self.metas.local.truncate(mark.metas as usize);
        self.constraints.arena.truncate(mark.constraints as usize);
        self.constraints.sleeping.truncate(mark.constraints as usize);
        self.signature.defs.truncate(mark.defs as usize);
        drop(self.signature.record_slots.split_off(&mark.defs));
        self.warnings.truncate(mark.warnings as usize);
        self.journal_depth -= 1;
        // The whnf cache is keyed on persistent terms and invalidated by
        // generation, and every *forward* meta assignment or signature change
        // bumps the generation.  Undoing one is a change too.  Without this
        // bump an entry computed while a speculative solution was in place
        // outlived the rollback that removed it — and because the meta arena
        // is truncated above, the next fresh meta reuses the rolled-back id,
        // so the hash-consed `_k args` of a *different* meta hit the entry
        // and reduced through the dead meta's solution.
        self.reduce_generation += 1;
    }

    /// [`TCState::rollback`] for an error **on its way out**, keeping the
    /// [`NON_FATAL_ERROR_WARNINGS`] recorded since `mark`.
    ///
    /// Upstream has no rollback there: a `TCErr` carries the state at its
    /// raise point, and the driver prints that state's warnings before the
    /// error (`Main.hs:462`, `getAllWarningsOfTCErr`).  This port's
    /// per-declaration undo (`rules::decl::undo_on_error`) and a failed
    /// unquote run would otherwise drop an error warning recorded just before
    /// the failure, and a rejection would lose its name.  Only the listed
    /// names are kept; their ranges are side-table ids, which a rollback does
    /// not touch.
    ///
    /// Not for a rollback that *recovers* (`catchTC` running its handler,
    /// `runSpeculative`, a rejected instance candidate): upstream's state
    /// reset drops the warnings there, and so does [`TCState::rollback`].
    pub fn rollback_keeping_error_warnings(&mut self, mark: UndoMark) {
        let from = (mark.warnings as usize).min(self.warnings.len());
        let kept: Vec<TCWarning> = self
            .warnings
            .split_off(from)
            .into_iter()
            .filter(|w| NON_FATAL_ERROR_WARNINGS.contains(&w.name))
            .collect();
        self.rollback(mark);
        self.warnings.extend(kept);
    }

    fn undo_one(&mut self, u: Undo) {
        match u {
            Undo::MetaCreated => {
                self.metas.local.pop();
                // The meta is gone, and its id is the next one `new_meta`
                // hands out: a mark the dead meta earned must not make the
                // fresh one look constrained (a refine's retries reuse the
                // ids of the metas the failed attempts made).  A *surviving*
                // meta keeps its mark across a rollback; see
                // `ever_constrained`.
                let id = MetaId::new(
                    self.metas.local.len() as u64,
                    agda_syntax::top_level_module_name::ModuleNameHash::NONE,
                );
                self.ever_constrained.remove(&id);
            }
            Undo::MetaInstantiation(m, old) => {
                if let Some(mv) = self.metas.local.get_mut(meta_slot(m)) {
                    mv.instantiation = old;
                }
            }
            Undo::MetaFrozen(m, old) => {
                if let Some(mv) = self.metas.local.get_mut(meta_slot(m)) {
                    mv.frozen = old;
                }
            }
            Undo::MetaInfoModality(m, old) => {
                if let Some(mv) = self.metas.local.get_mut(meta_slot(m)) {
                    mv.info.modality = old;
                }
            }
            Undo::MetaTwin(m, old) => {
                if let Some(mv) = self.metas.local.get_mut(meta_slot(m)) {
                    mv.twin = old;
                }
            }
            Undo::DisambiguatedName(k, old) => match old {
                Some(e) => {
                    self.disambiguated_names.insert(k, *e);
                }
                None => {
                    self.disambiguated_names.remove(&k);
                }
            },
            Undo::MetaOpen(m, was_open) => {
                bitset_set(&mut self.metas.open, meta_slot(m), was_open);
            }
            Undo::ConstraintAdded(c) => {
                // A constraint is added either awake (its blocker was already
                // `alwaysUnblock`) or asleep.  Undoing must remove it from
                // whichever queue it went into and *only* that one: popping
                // the awake queue unconditionally would discard an unrelated
                // constraint that happened to be at the back.
                if self.constraints.sleeping.get(c.0 as usize) {
                    self.constraints.sleeping.set(c.0 as usize, false);
                } else if let Some(p) = self.constraints.awake.iter().rposition(|x| *x == c) {
                    self.constraints.awake.remove(p);
                }
                self.constraints.arena.pop();
            }
            Undo::ConstraintBlocker(c, old) => {
                if let Some(pc) = self.constraints.arena.get_mut(c.0 as usize) {
                    pc.unblocker = old;
                }
            }
            Undo::AwakeQueue(q) => self.constraints.awake = q,
            Undo::SleepBit(c, was) => {
                self.constraints.sleeping.set(c.0 as usize, was);
            }
            Undo::ConstraintMoved { c, from, to } => {
                self.constraints.move_queue_raw(c, to, from);
            }
            Undo::ConstraintTaken(c, at) => {
                // The guard is what makes this record compose with
                // `ConstraintMoved`.  A taken constraint that was then
                // *re-slept* has a `ConstraintMoved { from: Awake, to:
                // Sleeping }` record of its own, and the journal is replayed in
                // reverse, so that one has already put `c` back on the awake
                // queue by the time this record is reached.  Pushing again
                // would leave the same constraint on the queue twice.
                if !self.constraints.awake.contains(&c) {
                    let at = (at as usize).min(self.constraints.awake.len());
                    self.constraints.awake.insert(at, c);
                }
            }
            Undo::ConstraintIndexed(m, c) => {
                if let Some(v) = self.constraints.by_meta.get_mut(meta_slot(m)) {
                    if let Some(p) = v.iter().rposition(|x| *x == c) {
                        v.remove(p);
                    }
                }
            }
            Undo::EtaListenerAdded(x, m) => {
                if let Some(v) = self.metas.eta_listeners.get_mut(&x) {
                    if let Some(i) = v.iter().rposition(|y| *y == m) {
                        v.remove(i);
                    }
                    if v.is_empty() {
                        self.metas.eta_listeners.remove(&x);
                    }
                }
            }
            Undo::EtaListenersTaken(x, ls) => {
                self.metas.eta_listeners.insert(x, ls);
            }
            Undo::CheckListenerAdded(x, c) => {
                if let Some(v) = self.constraints.check_listeners.get_mut(&x) {
                    if let Some(i) = v.iter().rposition(|y| *y == c) {
                        v.remove(i);
                    }
                    if v.is_empty() {
                        self.constraints.check_listeners.remove(&x);
                    }
                }
            }
            Undo::CheckListenersTaken(x, ls) => {
                self.constraints.check_listeners.insert(x, ls);
            }
            Undo::ListenerWoken(c) => {
                // A woken listener that was then taken and re-slept has been
                // put back on the awake queue by its `ConstraintMoved` record
                // (replayed before this one); either way it leaves the queue.
                if let Some(p) = self.constraints.awake.iter().position(|x| *x == c) {
                    self.constraints.awake.remove(p);
                }
            }
            Undo::AlwaysSleeping(v) => {
                self.constraints.always_sleeping = v;
            }
            Undo::ConstraintRetired(c, p, i) => {
                let v = self.constraints.by_problem.entry(p).or_default();
                let i = (i as usize).min(v.len());
                v.insert(i, c);
            }
            Undo::ConstraintStolen(c, p) => {
                if let Some(pc) = self.constraints.arena.get_mut(c.0 as usize) {
                    if let Some(i) = pc.problems.iter().rposition(|x| *x == p) {
                        pc.problems.remove(i);
                    }
                }
                if let Some(v) = self.constraints.by_problem.get_mut(&p) {
                    if let Some(i) = v.iter().rposition(|x| *x == c) {
                        v.remove(i);
                    }
                }
            }
            Undo::DefAdded(_, previous) => {
                if let Some(DefSlot::Decoded(d)) = self.signature.defs.pop() {
                    match previous {
                        // The name was already bound before this `addConstant`
                        // — `checkDataDef` re-registering a `DataOrRecSig` as
                        // a `Datatype`.  Undoing that must give the signature
                        // back, not delete it.
                        Some(old) => {
                            self.signature.by_name.insert(d.name, old);
                        }
                        None => {
                            self.signature.by_name.remove(&d.name);
                        }
                    }
                }
            }
            Undo::DefField(d, patch) => {
                self.apply_defn_patch_raw(d, *patch);
            }
            Undo::InstanceAdded(q, d) => {
                if let Some(v) = self.signature.instances.get_mut(&q) {
                    if let Some(p) = v.iter().rposition(|x| *x == d) {
                        v.remove(p);
                    }
                }
            }
            Undo::InstanceRemoved(q, d) => {
                self.signature.instances.entry(q).or_default().push(d);
            }
            Undo::PendingInstance(q, was) => {
                if was {
                    self.pending_instances.insert(q);
                } else {
                    self.pending_instances.remove(&q);
                }
            }
            Undo::InteractionPoint(i, patch) => {
                if let Some(ip) = self.interaction_points.get_mut(i.0 as usize) {
                    ip.meta = patch.solution;
                }
            }
            Undo::InteractionPointBoundary(i, patch) => {
                if let Some(ip) = self.interaction_points.get_mut(i.0 as usize) {
                    let (k, old) = *patch;
                    match old {
                        Some(t) => {
                            ip.boundary.insert(k, t);
                        }
                        None => {
                            ip.boundary.remove(&k);
                        }
                    }
                }
            }
            Undo::IpBoundaryUnknown(old) => {
                self.ip_boundary_unknown = old;
            }
            Undo::Flag(f, old) => {
                self.flags.insert(flag_key(f), old);
            }
            Undo::Fresh(c, old) => {
                self.fresh[counter_index(c)] = old;
            }
            Undo::MutualBlockAdded(_) => {
                self.mutual_blocks.pop();
            }
            Undo::MutualBlockMember(m, q) => {
                if let Some(names) = self.mutual_blocks.get_mut(m.0 as usize) {
                    names.remove(&q);
                }
            }
            Undo::CheckpointAdded => {
                self.checkpoints.pop();
            }
            Undo::SectionAdded(m) => {
                self.signature.sections.remove(&m);
            }
            Undo::CallTermAdded(n) => {
                self.printing.call_terms.truncate(n as usize);
            }
        }
    }

    /* -- forward records (redo) ------------------------------------------- */

    /// The mutations made since `mark`, as records that [`TCState::apply_redo`]
    /// can make again after a rollback past `mark`.
    ///
    /// This is what lets a backtracking search (`Agda.Mimer`) keep many
    /// *sibling* states alive where upstream keeps many `TCState` values:
    /// a branch's state is its parent's plus the records captured here, and
    /// switching branch is a rollback to the common ancestor followed by
    /// [`TCState::apply_redo`] of the target's records.
    ///
    /// Each record carries the field's value *now*, so a field written twice
    /// since the mark is re-done to its final value both times.
    ///
    /// Only the mutations a proof search makes are supported; anything else
    /// (a definition, a section, an instance, an interaction point, a mutual
    /// block, a warning, or any change to a constraint that existed before
    /// `mark`) is an `Err`, and the caller must refuse.  A constraint *made*
    /// since `mark` is allowed only if it is no longer queued — solved, as
    /// `noConstraints` guarantees of everything it lets through — and then
    /// it is dropped: a dead constraint has no observable effect.
    pub fn redo_since(&self, mark: &UndoMark) -> Result<Vec<Redo>, &'static str> {
        if self.warnings.len() as u32 != mark.warnings {
            return Err("a warning raised during proof search");
        }
        if self.signature.defs.len() as u32 != mark.defs {
            return Err("a definition added during proof search");
        }
        let mut out = Vec::new();
        let mut metas = mark.metas as usize;
        let mut cps = mark.checkpoints;
        let old_constraint = |c: ConstraintId| c.0 < mark.constraints;
        let mut held_awake: Option<Vec<ConstraintId>> = None;
        let mut held_asleep: FxHashMap<ConstraintId, bool> = FxHashMap::default();
        for u in &self.journal[mark.journal as usize..] {
            match u {
                Undo::MetaCreated => {
                    let mv = self
                        .metas
                        .local
                        .get(metas)
                        .ok_or("a meta created and then removed during proof search")?;
                    let id = MetaId::new(metas as u64, ModuleNameHash::NONE);
                    let site = self.display.as_deref().and_then(|d| d.meta_sites.get(&id).cloned());
                    out.push(Redo::MetaPush(Box::new(mv.clone()), site.map(Box::new)));
                    metas += 1;
                }
                Undo::MetaInstantiation(m, _) => {
                    out.push(Redo::MetaInstantiation(*m, self.metas.local[meta_slot(*m)].instantiation.clone()));
                }
                // Restored by the `MetaInstantiation` record it accompanies.
                Undo::MetaOpen(..) => {}
                Undo::MetaFrozen(m, _) => out.push(Redo::MetaFrozen(*m, self.metas.local[meta_slot(*m)].frozen)),
                Undo::MetaInfoModality(m, _) => out.push(Redo::MetaInfoModality(
                    *m,
                    self.metas.local[meta_slot(*m)].info.modality.clone(),
                )),
                Undo::MetaTwin(m, _) => out.push(Redo::MetaTwin(*m, self.metas.local[meta_slot(*m)].twin)),
                Undo::DisambiguatedName(k, _) => {
                    if let Some(e) = self.disambiguated_names.get(k) {
                        out.push(Redo::DisambiguatedName(*k, Box::new(e.clone())));
                    }
                }
                Undo::Flag(f, _) => out.push(Redo::Flag(*f, self.flag(*f))),
                // A record for printing only: not re-done, so a re-done
                // elaboration's calls are printed by none (a refusal).
                Undo::CallTermAdded(_) => {}
                Undo::Fresh(c, _) => out.push(Redo::Fresh(*c, self.fresh[counter_index(*c)])),
                Undo::AlwaysSleeping(_) => {
                    out.push(Redo::AlwaysSleeping(self.constraints.always_sleeping.clone()));
                }
                // `holdConstraints` takes constraints out of the queues and
                // puts them back, so a finished hold changes no membership.
                // What is checked is the net effect on the constraints that
                // existed before the segment: none (below, after the loop).
                Undo::AwakeQueue(q) => {
                    if held_awake.is_none() {
                        held_awake = Some(q.iter().copied().filter(|c| old_constraint(*c)).collect());
                    }
                }
                Undo::SleepBit(c, was) => {
                    if old_constraint(*c) {
                        held_asleep.entry(*c).or_insert(*was);
                    } else if self.constraint_is_live(*c) {
                        return Err("proof search left a constraint unsolved");
                    }
                }
                Undo::CheckpointAdded => {
                    let (parent, delta) = self
                        .checkpoints
                        .entry(crate::monad::context::CheckpointId(cps))
                        .ok_or("a checkpoint created and then removed during proof search")?;
                    out.push(Redo::Checkpoint(parent, delta));
                    cps += 1;
                }
                Undo::ConstraintAdded(c)
                | Undo::ConstraintBlocker(c, _)
                | Undo::ConstraintMoved { c, .. }
                | Undo::ConstraintTaken(c, _)
                | Undo::ConstraintStolen(c, _)
                | Undo::ConstraintRetired(c, _, _)
                | Undo::ConstraintIndexed(_, c) => {
                    if old_constraint(*c) {
                        return Err("proof search touched a constraint that existed before it");
                    }
                    if self.constraint_is_live(*c) {
                        return Err("proof search left a constraint unsolved");
                    }
                }
                // Eta-expand listeners (`listenToMeta (EtaExpand m) x`,
                // `etaExpandListeners x`) are re-done as the *operations*
                // they were, in journal order, not as final values: a
                // segment is always re-done on exactly the state it was
                // captured from, so the same registrations and takes in the
                // same order rebuild the same lists.  They touch nothing the
                // value records above do.
                Undo::EtaListenerAdded(x, m) => out.push(Redo::EtaListenerAdded(*x, *m)),
                Undo::EtaListenersTaken(x, _) => out.push(Redo::EtaListenersTaken(*x)),
                // A `CheckConstraint` listener is a constraint, and a segment
                // is re-done without its constraints (they are all solved, or
                // the segment is refused above).  So one registered in the
                // segment must have been woken in it, and none from before
                // may have been.  The same segments were refused when the
                // listener was a sleeping constraint: it was then "left
                // unsolved".
                Undo::CheckListenerAdded(x, c) => {
                    if self.constraints.check_listeners.get(x).is_some_and(|v| v.contains(c)) {
                        return Err("proof search left a blocked term");
                    }
                }
                Undo::CheckListenersTaken(_, cs) => {
                    if cs.iter().any(|c| old_constraint(*c)) {
                        return Err("proof search touched a constraint that existed before it");
                    }
                }
                Undo::ListenerWoken(c) => {
                    if old_constraint(*c) {
                        return Err("proof search touched a constraint that existed before it");
                    }
                    if self.constraint_is_live(*c) {
                        return Err("proof search left a constraint unsolved");
                    }
                }
                Undo::DefAdded(..)
                | Undo::DefField(..)
                | Undo::InstanceAdded(..)
                | Undo::InstanceRemoved(..)
                | Undo::PendingInstance(..)
                | Undo::InteractionPoint(..)
                | Undo::InteractionPointBoundary(..)
                | Undo::IpBoundaryUnknown(..)
                | Undo::MutualBlockAdded(..)
                | Undo::MutualBlockMember(..)
                | Undo::SectionAdded(..) => {
                    return Err("proof search changed the signature or the interaction points");
                }
            }
        }
        if let Some(before) = held_awake {
            let now: Vec<ConstraintId> =
                self.constraints.awake.iter().copied().filter(|c| old_constraint(*c)).collect();
            if now != before {
                return Err("proof search touched a constraint that existed before it");
            }
        }
        for (c, was) in held_asleep {
            if self.constraints.sleeping.get(c.0 as usize) != was {
                return Err("proof search touched a constraint that existed before it");
            }
        }
        Ok(out)
    }

    /// Make the mutation a [`Redo`] record describes again, journaling it as
    /// the original was.
    pub fn apply_redo(&mut self, r: &Redo) {
        match r {
            Redo::MetaPush(mv, site) => {
                // Upstream runs the search again, minting what it mints;
                // a replay is not known to take the slots that would.
                self.meta_numbers_unsure("a replayed proof search made a meta");
                let m = self.new_meta(ModuleNameHash::NONE, (**mv).clone());
                // The rollback this replays dropped the meta's
                // `ever_constrained` mark with the meta; whether it had one is
                // not recorded, so count it constrained (the termination
                // checker's conservative side).
                self.mark_constrained(m);
                if let (Some(site), Some(d)) = (site, self.display.as_deref_mut()) {
                    d.meta_sites.insert(m, (**site).clone());
                }
            }
            Redo::MetaInstantiation(m, i) => self.set_instantiation(*m, i.clone()),
            Redo::MetaFrozen(m, f) => self.set_frozen(*m, *f),
            Redo::MetaInfoModality(m, md) => self.set_meta_modality(*m, md.clone()),
            Redo::MetaTwin(m, t) => self.set_meta_twin(*m, *t),
            Redo::DisambiguatedName(k, e) => self.store_disambiguated_name(*k, (**e).clone()),
            Redo::Flag(f, v) => self.set_flag(*f, *v),
            Redo::Fresh(c, v) => {
                let i = counter_index(*c);
                let old = self.fresh[i];
                if matches!(c, Counter::Problem) && old != *v {
                    // Upstream runs the search again, drawing what it draws.
                    self.problem_numbers_unsure("a replayed proof search drew a problem id");
                }
                self.push_undo(Undo::Fresh(*c, old));
                self.fresh[i] = *v;
            }
            Redo::Checkpoint(parent, delta) => {
                self.new_checkpoint(*parent, *delta);
            }
            Redo::EtaListenerAdded(x, m) => self.listen_eta_expand(*x, *m),
            Redo::EtaListenersTaken(x) => {
                let _ = self.take_eta_listeners(*x);
            }
            Redo::AlwaysSleeping(v) => {
                let old = std::mem::replace(&mut self.constraints.always_sleeping, v.clone());
                self.push_undo(Undo::AlwaysSleeping(old));
            }
        }
    }

    /// Record a [`PrintSites::call_terms`] entry, journaled.
    pub fn record_call_term(&mut self, c: CallTerm) {
        let n = self.printing.call_terms.len() as u32;
        self.printing.call_terms.push(c);
        self.push_undo(Undo::CallTermAdded(n));
    }

    #[inline]
    fn push_undo(&mut self, u: Undo) {
        if self.journal_depth > 0 {
            self.journal.push(u);
        }
    }

    /// `stPostDisambiguatedNames` `IntMap.insert`, journaled.
    pub fn store_disambiguated_name(&mut self, k: u32, e: DisambiguatedEntry) {
        let old = self.disambiguated_names.insert(k, e);
        if self.journal_depth > 0 {
            self.journal.push(Undo::DisambiguatedName(k, old.map(Box::new)));
        }
    }

    /// Journal that a context checkpoint was created.  Called by
    /// [`crate::monad::context`], which owns the tree.
    pub(crate) fn note_checkpoint_added(&mut self) {
        self.push_undo(Undo::CheckpointAdded);
    }

    /// The journal length, for [`crate::monad::base::Tc::assert_no_state_mutation`].
    pub fn journal_len(&self) -> usize {
        self.journal.len()
    }

    /// See [`TCState::rollbacks`].
    pub fn rollback_count(&self) -> u64 {
        self.rollbacks
    }

    /// Are we inside a speculative computation?
    pub fn speculating(&self) -> bool {
        self.journal_depth > 0
    }

    /// Reclaim the scratch tier back to a mark.
    ///
    /// Separate from [`TCState::rollback`] on purpose.  The scratch
    /// arena is reclaimed "by watermark", and a *rollback* must
    /// leave the arena alone so errors stay printable.  Those are two
    /// different operations and conflating them would either leak the scratch
    /// tier or corrupt error messages.  Call this at a problem boundary, not in
    /// an error handler.
    /// Where long-lived state stood, for [`TCState::promote_since`].
    #[must_use]
    pub fn reclaim_watermark(&self) -> ReclaimMark {
        ReclaimMark {
            scratch: self.terms.scratch_mark(),
            metas: self.metas.local.len() as u32,
            journal: self.journal.len() as u32,
            defs: self.signature.defs.len() as u32,
            cc: self.signature.cc.len() as u32,
            cells: self.contexts.count() as u32,
            checkpoints: self.checkpoints.len() as u32,
        }
    }

    /// A fingerprint of everything [`TCState::promote_since`] walks: the
    /// places long-lived state can pick up a *bare* scratch handle.  Two equal
    /// stamps mean none of them changed in between: lengths only grow except
    /// on a rollback, and a rollback bumps `rollbacks`; a meta assignment or
    /// signature change bumps `reduce_generation`.
    ///
    /// The reduction machine's collector (`reduce::gc`) reads it: scratch
    /// allocated before the stamp last changed may be held by long-lived
    /// state, so it is never moved.
    #[must_use]
    pub fn long_lived_stamp(&self) -> [u64; 9] {
        [
            self.metas.local.len() as u64,
            self.journal.len() as u64,
            self.signature.defs.len() as u64,
            self.signature.cc.len() as u64,
            self.contexts.count() as u64,
            self.checkpoints.len() as u64,
            self.dirty_defs.len() as u64,
            self.reduce_generation,
            self.rollbacks,
        ]
    }

    /// Promote every scratch handle long-lived state acquired since `m`, so
    /// that the scratch tier can be reclaimed back to the matching
    /// [`crate::syntax_internal::ScratchMark`].
    ///
    /// # What is walked, and why that is all of it
    ///
    /// Long-lived state stores most of its handles as `Persistent<_>` already
    /// (constraints, meta solutions, blocked terms, postponed problems, display
    /// forms, builtins, definition types).  The bare handles are:
    ///
    /// * a meta's type (`Judgement`'s `Teletype`), written once, at creation;
    /// * a definition's clauses, record telescope and inversion map — new
    ///   definitions, and old ones patched since ([`TCState::patch_defn`]
    ///   records them in `dirty_defs`);
    /// * compiled case trees;
    /// * the interned contexts closures point at (a `CxEntry`'s domain);
    /// * checkpoint substitutions;
    /// * sections, promoted where they are added ([`TCState::add_section`]).
    ///
    /// Anything this list misses is caught, not trusted: reclaimed scratch is
    /// a *hole* ([`crate::syntax_internal::Terms::reclaim_scratch`]), and the
    /// first read of a handle into it panics.
    pub fn promote_since(&mut self, m: &ReclaimMark) {
        use crate::monad::base::Judgement;
        use crate::promote_state as p;
        self.terms.set_floor(Some(m.scratch));
        let terms = &mut self.terms;
        for mv in self.metas.local.iter_mut().skip(m.metas as usize) {
            match &mut mv.judgement {
                Judgement::HasType { ty, .. } | Judgement::IsSort { ty } => {
                    if p::teletype_is_scratch(terms, ty) {
                        p::teletype(terms, ty);
                    }
                }
            }
        }
        let mut defs: Vec<DefId> = std::mem::take(&mut self.dirty_defs);
        defs.extend((m.defs..self.signature.defs.len() as u32).map(DefId));
        defs.sort_unstable();
        defs.dedup();
        for d in defs {
            if let Some(DefSlot::Decoded(def)) = self.signature.defs.get_mut(d.0 as usize) {
                p::defn(terms, &mut def.the_def);
            }
        }
        for slot in self.signature.cc.iter_mut().skip(m.cc as usize) {
            if let Some(rc) = slot {
                if p::compiled_is_scratch(terms, rc) {
                    p::compiled(terms, Rc::make_mut(rc));
                }
            }
        }
        // Inside a speculation the journal holds the *old* values of patched
        // definition fields, to restore on rollback; one written since the
        // mark may be scratch.
        for u in self.journal.iter_mut().skip(m.journal as usize) {
            if let Undo::DefField(_, p) = u {
                p::patch(terms, p);
            }
        }
        self.contexts.promote_since(terms, m.cells);
        self.checkpoints.promote_since(terms, m.checkpoints);
        self.terms.set_floor(None);
    }

    /// [`TCState::promote_since`] in the middle of a reduction, for the
    /// reduction machine's collector (`reduce::gc`, "Long-lived state"): `m`
    /// is where long-lived state stood when the machine started.  Afterwards
    /// no long-lived table names scratch at or above `m.scratch`, so the
    /// collector may move it.
    ///
    /// Unlike a reclamation point this is not the end of the scope `m`
    /// opened: an enclosing reclamation mark is older than `m`, and a
    /// definition patched before `m` may hold scratch between the two, which
    /// only that enclosing promotion reaches, through `dirty_defs`.  So the
    /// list is put back.
    pub fn promote_since_for_gc(&mut self, m: &ReclaimMark) {
        let dirty = self.dirty_defs.clone();
        self.promote_since(m);
        self.dirty_defs = dirty;
    }

    /// Where a *query* starts: the watermark and stamp
    /// [`TCState::truncate_query_scratch`] needs.
    #[must_use]
    pub fn query_mark(&self) -> (ReclaimMark, [u64; 9]) {
        (self.reclaim_watermark(), self.long_lived_stamp())
    }

    /// Truncate the scratch tier back to a [`TCState::query_mark`] after a
    /// computation whose *result* holds no scratch handle (a verdict, or a
    /// value already promoted).
    ///
    /// Such a computation is not thereby free of side effects on long-lived
    /// state: a weak-head reduction can reduce a sort under a binder
    /// (`reduce_sort` -> `add_context_tele`), which pushes a checkpoint whose
    /// substitution is scratch.  Truncating then left the checkpoint naming a
    /// slot the next allocation reused, and the next `promote_since` read it
    /// out of a reclaimed hole (`TypeTopology.SquashedCantor`, warm: a
    /// checkpoint pushed under `prune`'s `hasBadRigid`).  So when the stamp
    /// moved, what long-lived state acquired since the mark is promoted
    /// first, exactly as at a reclamation point; when it did not (the common
    /// case) this is the plain truncation it replaces.
    pub fn truncate_query_scratch(&mut self, m: &ReclaimMark, stamp: [u64; 9]) {
        if self.long_lived_stamp() != stamp {
            self.promote_since(m);
        }
        if crate::syntax_internal::arena::Paranoia::enabled() && self.terms.scratch_mark() != m.scratch {
            self.assert_nothing_young(m);
        }
        self.terms.truncate_scratch(m.scratch);
    }

    /// `arena-paranoia`: no long-lived table may name scratch at or above `m`
    /// when the tier is about to be truncated back to it.  The stamp above is
    /// a claim that nothing changed; this checks the claim where a reduction
    /// can falsify it -- **every** checkpoint and context cell, old ones
    /// included, and the metas and case trees made since the mark -- and
    /// panics at the truncation, naming the entry, instead of at whichever
    /// later read happens to land in a hole.
    fn assert_nothing_young(&mut self, m: &ReclaimMark) {
        use crate::monad::base::Judgement;
        use crate::promote_state as p;
        self.terms.set_floor(Some(m.scratch));
        let mut found: Option<String> = None;
        if let Some((i, d)) = self.checkpoints.first_young(&self.terms) {
            found = Some(format!("checkpoint {i} (substitution {:#x})", d.0));
        } else if let Some(i) = self.contexts.first_young(&self.terms) {
            found = Some(format!("context cell {i}"));
        } else if let Some(i) = self.metas.local.iter().enumerate().skip(m.metas as usize).find_map(|(i, mv)| {
            match &mv.judgement {
                Judgement::HasType { ty, .. } | Judgement::IsSort { ty } => {
                    p::teletype_is_scratch(&self.terms, ty).then_some(i)
                }
            }
        }) {
            found = Some(format!("the type of meta _{i}"));
        } else if let Some(i) = self.signature.cc.iter().enumerate().skip(m.cc as usize).find_map(|(i, slot)| {
            slot.as_ref().is_some_and(|rc| p::compiled_is_scratch(&self.terms, rc)).then_some(i)
        }) {
            found = Some(format!("case tree {i}"));
        }
        self.terms.set_floor(None);
        if let Some(what) = found {
            panic!(
                "arena-paranoia: {what} holds a scratch handle at or above a mark the scratch \
                 tier is being truncated to (a query extended long-lived state and \
                 TCState::long_lived_stamp did not see it, or nothing promoted it)"
            );
        }
    }

    pub fn reclaim_scratch(&mut self, mark: UndoMark) {
        self.terms.truncate_scratch(mark.scratch);
    }

    /// The subsystem policy.  Read a named switch off this.
    #[inline]
    #[must_use]
    pub fn policy(&self) -> DialectPolicy {
        self.policy
    }

    /// `pragmaOptions = useTC stPragmaOptions`
    /// (`TypeChecking/Monad/Options.hs`).
    ///
    /// Every option-dependent branch in this crate goes through here.  Read a
    /// *named* field or one of [`PragmaOptions`]' derived predicates
    /// (`type_in_type`, `prop_enabled`, …); do not re-derive one at the call
    /// site, for the same reason [`TCState::policy`] says not to.
    #[inline]
    #[must_use]
    pub fn pragma_options(&self) -> PragmaOptions {
        self.pragma_options
    }

    /// `setScope s`, as far as the type checker keeps it: the in-scope set,
    /// and the whole scope bar its fixities ([`TCState::scope_qualified`],
    /// `ScopeInfo::for_printing`), which `--no-qualified-instances` and the
    /// reflection `formatErrorParts` read.
    pub fn install_scope(&mut self, s: &agda_syntax::scope::base::ScopeInfo) {
        self.scope_in_scope = Some(s.in_scope.clone());
        // A slim snapshot (`ScopeM::snapshot`) keeps only the current module
        // and the in-scope set, so it has no maps to print with: `None`, and
        // both readers refuse.  A whole one has its current module.
        self.scope_qualified = s
            .modules
            .contains_key(&s.current)
            .then(|| std::rc::Rc::new(s.for_printing()));
        self.scope_serial = s.serial;
    }

    /// Forget the installed scope (both halves).
    pub fn clear_scope(&mut self) {
        self.scope_in_scope = None;
        self.scope_qualified = None;
        self.scope_serial = 0;
    }

    /// The installed scope, for a closure (`clScope`).
    #[must_use]
    pub fn saved_scope(&self) -> SavedScope {
        SavedScope(self.scope_in_scope.clone(), self.scope_qualified.clone(), self.scope_serial)
    }

    /// `withScope_`'s install half: put `s` in place and hand back what was
    /// there.
    pub fn swap_scope(&mut self, s: SavedScope) -> SavedScope {
        let old = self.saved_scope();
        self.scope_in_scope = s.0;
        self.scope_qualified = s.1;
        self.scope_serial = s.2;
        old
    }

    /// `getScope`, whole, for printing in it: the scope `setScope` installed
    /// last.  `None` before any, and for the slim annotation of an imported
    /// module.
    #[must_use]
    pub fn whole_scope(&self) -> Option<Rc<agda_syntax::scope::base::ScopeInfo>> {
        match &self.scope_qualified {
            Some(s) => Some(s.clone()),
            None => self.whole_scope_of(self.scope_serial, self.scope_in_scope.as_ref()?),
        }
    }

    /// The whole scope of the checked module's slim annotation numbered
    /// `serial` (`ScopeInfo::serial`), whose in-scope set is `in_scope`.
    ///
    /// Asked of [`PrintSites::whole_scopes`], which scope checks the module
    /// again, once.  The scope it answers is the annotation's only if that
    /// scope check took the same snapshots in the same order, which it does
    /// (`ScopeM::snapshot`); it is nevertheless compared with the one thing a
    /// slim annotation keeps of its scope, and refused if they differ.
    #[must_use]
    pub fn whole_scope_of(
        &self,
        serial: u32,
        in_scope: &agda_syntax::scope::base::LazyInScopeSet,
    ) -> Option<Rc<agda_syntax::scope::base::ScopeInfo>> {
        let ask = self.printing.whole_scopes.as_ref()?;
        let all = self.printing.collected.get_or_init(|| ask());
        let s = all.as_ref()?.get((serial as usize).checked_sub(1)?)?;
        (s.serial == serial && (s.in_scope.ptr_eq(in_scope) || s.in_scope.force() == in_scope.force()))
            .then(|| s.clone())
    }

    /// `setPragmaOptions`, restricted to the once-per-run use the driver makes
    /// of it.
    ///
    /// The **only** writer of [`TCState::pragma_options`]; see that field's
    /// note on why it is not journaled.  Call it before the first declaration
    /// is checked: nothing invalidates the reduce cache on an option change,
    /// because upstream has nothing to invalidate either (the options are
    /// fixed for the file by the time `checkDecls` runs).
    pub fn set_pragma_options(&mut self, opts: PragmaOptions) {
        self.pragma_options = opts;
    }

    /// The cache generation.  A cached reduction or conversion result is
    /// valid only for the generation it was computed in.
    pub fn reduce_generation(&self) -> u64 {
        self.reduce_generation
    }

    /// The whnf memo table.
    ///
    /// Handed out as `&mut` from a method rather than as a public field so
    /// that a caller cannot hold it across a mutation of [`TCState::terms`] —
    /// which is exactly what the evaluator must not do, since a cached
    /// `TermId` is only meaningful in the persistent tier.
    pub fn reduce_cache_mut(&mut self) -> &mut crate::reduce::ReduceCache {
        &mut self.reduce_cache
    }

    /// The statistics counters for the reduction cache.
    pub fn reduce_cache_stats(&self) -> crate::reduce::CacheStats {
        self.reduce_cache.stats()
    }

    /// `stBuiltinThings`: the builtin/primitive table.
    ///
    /// Read it through [`crate::monad::builtin::HasBuiltins`] rather than
    /// directly; this accessor exists so that the trait's impl has something to
    /// call.
    #[must_use]
    pub fn builtins(&self) -> &crate::monad::builtin::BuiltinThings {
        &self.builtins
    }

    /// The builtin table, for [`crate::monad::builtin`]'s binding functions.
    ///
    /// Handed out from a method rather than as a public field so that the
    /// derived registries cannot be left stale: every writer in that module
    /// calls [`crate::monad::builtin::refresh_derived_registries`] afterwards.
    pub fn builtins_mut(&mut self) -> &mut crate::monad::builtin::BuiltinThings {
        &mut self.builtins
    }

    /// The cubical interval names the conversion checker needs.
    #[must_use]
    pub fn cubical_names(&self) -> CubicalNames {
        self.cubical
    }

    /// Register the cubical interval names.
    ///
    /// Same shape and same reason as [`TCState::set_nat_constructors`]:
    /// `Monad/Builtin.hs` is unported, so the handful of builtin names that a
    /// *landed* pass genuinely needs are registered explicitly rather than
    /// looked up.  When the builtin table lands this becomes one of its
    /// clients and the setter goes away.
    pub fn set_cubical_names(&mut self, names: CubicalNames) {
        self.cubical = names;
    }

    /// Tell the evaluator which constructors are `zero` and `suc`, enabling
    /// the literal/constructor duality for naturals.  `Monad/Builtin.hs` is
    /// unported; this is the seam it will plug into.
    pub fn set_nat_constructors(&mut self, zero: QNameId, suc: QNameId) {
        self.reduce_cache.set_nat_constructors(zero, suc);
        self.reduce_generation += 1;
    }

    /// Invalidate every reduction and conversion cache entry.
    pub fn bump_reduce_generation(&mut self) {
        self.reduce_generation += 1;
    }

    /// `lookupSinglePatternSyn` (`TypeChecking/Monad/State.hs:587`).
    pub fn lookup_single_pattern_syn(
        &self,
        x: &agda_syntax::abstract_syntax::name::QName,
    ) -> Option<agda_syntax::abstract_syntax::PatternSynDefn> {
        self.pattern_syns.get(x).cloned()
    }

    /* -- warnings -------------------------------------------------------- */

    pub fn warning_count(&self) -> u32 {
        self.warnings.len() as u32
    }

    pub fn warn(&mut self, w: TCWarning) {
        self.warnings.push(w);
    }
    /// Detach the warnings issued since `n`, for the
    /// restore-then-reapply dance.
    pub fn take_warnings_since(&mut self, n: u32) -> Vec<TCWarning> {
        self.warnings.split_off(n as usize)
    }
    pub fn reapply_warnings(&mut self, ws: Vec<TCWarning>) {
        self.warnings.extend(ws);
    }
    pub fn warnings(&self) -> &[TCWarning] {
        &self.warnings
    }

    /* -- fresh names ----------------------------------------------------- */

    /// `nextFresh`, journaled.
    pub fn fresh(&mut self, c: Counter) -> u32 {
        let i = counter_index(c);
        let old = self.fresh[i];
        // `Counter::Name` is **not** journaled.  A minted name is interned
        // into tables that a rollback does not shrink — `QName` interning and
        // `con_head_intern`, which is keyed by the constructor's *name* — so
        // re-minting the same `NameId` after a rollback resolves to whatever
        // the rolled-back branch interned under it.  Measured: a refused
        // `pentagonIdentity` in an imported `Cubical.Foundations.GroupoidLaws`
        // left its generalisation record's `ConHead` (fields `x … w`) behind,
        // and the importer's next generalisation re-minted the same
        // `.mkGeneralizeTel` and read those fields back (a 42 on a program
        // agda accepts).  Upstream needs no such rule: it has no name-keyed
        // interner.  A name is only an identity, so never reusing one is safe.
        if !matches!(c, Counter::Name) {
            self.push_undo(Undo::Fresh(c, old));
        }
        self.fresh[i] = old + 1;
        old
    }

    /// `setTopLevelModule` (`Monad/State.hs:466`,
    /// ``stFreshNameId `setTCLens'` NameId 0 hash``): start checking the
    /// module whose type-checker name space is `space`, counting its names
    /// from zero.
    ///
    /// The names a module's check mints are then a function of the module,
    /// as upstream's are, and not of how many names the run minted for the
    /// modules it happened to check before it.  They go into the module's
    /// interface, whose identity (`serialise::image_id`) is a hash over it:
    /// with one counter for the whole run, every run that checked the module
    /// behind a different cone wrote a different image of it.
    ///
    /// Call it once per name space in a state; a second call would mint the
    /// same names again.
    pub fn enter_tc_name_space(&mut self, space: ModuleNameHash) {
        self.tc_name_space = space;
        self.terms.begin_module_qnames();
        self.fresh[counter_index(Counter::Name)] = 0;
        self.fresh[counter_index(Counter::Int)] = 0;
    }

    /// `freshName_`: a fresh [`Name`] spelled like `x`.
    ///
    /// `Monad/Signature.hs`'s `closeConstructors` invents a name for every
    /// constructor and record constructor a module application has to copy but
    /// that the scope checker did not put in the renaming — a generated record
    /// constructor is never *in scope*, so it is never in `renNames`.
    ///
    /// # Why the identifiers cannot collide with the scope checker's
    ///
    /// A [`Name`]'s `Eq` is [`NameId`] equality, and a [`NameId`] is a counter
    /// *paired with a `ModuleNameHash`*.  `ScopeM`'s supply mints
    /// `NameId(n, ModuleNameHash::NONE)`; this one mints
    /// `NameId(n, TC_NAME_SPACE)`, so the two ranges are disjoint by
    /// construction and no amount of interleaving can make a type-checker name
    /// compare equal to a scope-checker one.  Upstream has a single
    /// `stFreshNameId` shared by both phases and does not need the split; this
    /// port runs the scope checker with its own supply, so it does.
    ///
    /// The counter is [`Counter::Name`], which is deliberately *not* journaled
    /// (see [`TCState::fresh`]): a name minted in a rolled-back branch stays
    /// minted, so it is never handed out twice.
    pub fn fresh_name_like(&mut self, x: &agda_syntax::abstract_syntax::name::Name) -> agda_syntax::abstract_syntax::name::Name {
        let mut y = x.clone();
        y.id = self.fresh_name_id();
        y
    }

    /// `fresh :: TCM NameId` in the type-checking phase: `cachingStarts`
    /// (`Monad/Caching.hs:58`) sets `stFreshNameId` to `NameId 1 m` and
    /// `nextFresh' = succ . succ` (`Monad/Base.hs:1260`), so upstream's
    /// type-checker names have the **odd** counters 1, 3, 5, … and the scope
    /// checker's the even ones (`NameIdSupply::fresh`).  This port keeps the
    /// parity, which is what lets `primQNameToWord64s` tell the two apart: an
    /// even counter is the scope checker's and upstream's own number, an odd
    /// one is this port's allocation order (and its module half is
    /// [`TCState::tc_name_space`], not the module's hash), so it refuses.
    pub fn fresh_name_id(&mut self) -> agda_syntax::common::NameId {
        let n = self.fresh(Counter::Name);
        agda_syntax::common::NameId::new(2 * u64::from(n) + 1, self.tc_name_space)
    }

    /* -- flags ----------------------------------------------------------- */

    pub fn flag(&self, f: StateFlag) -> bool {
        self.flags.get(&flag_key(f)).copied().unwrap_or(false)
    }
    pub fn set_flag(&mut self, f: StateFlag, v: bool) {
        let old = self.flag(f);
        if old != v {
            self.push_undo(Undo::Flag(f, old));
            self.flags.insert(flag_key(f), v);
        }
    }

    /* -- metas ----------------------------------------------------------- */

    /// `newMeta`: allocate a metavariable in the module being checked.
    ///
    /// The id is the next dense slot, which is what makes the store a `Vec`;
    /// see [`meta_slot`].
    #[track_caller]
    pub fn new_meta(&mut self, module: ModuleNameHash, mv: MetaVariable) -> MetaId {
        crate::stats::bump(crate::stats::Counter::Metas);
        let open = mv.instantiation.is_open();
        let id = MetaId::new(self.metas.local.len() as u64, module);
        // A slot freed by a rollback is made again: what was recorded for
        // its old meta is not this one's.
        self.printing.meta_suggestions.remove(&id);
        if let Some(d) = self.display.as_deref_mut() {
            d.meta_sites.remove(&id);
        }
        self.push_undo(Undo::MetaCreated);
        // `newMetaTCM'`'s `reportSDoc "tc.meta.new" 50 ("new meta" ...)`,
        // numbered as `agda` prints it, next to the problem draws
        // ([`crate::constraints::fresh_problem`]): for comparing the two
        // supplies draw for draw.
        if let Some(base) = self.printing.meta_numbers_base {
            static DEBUG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
            if *DEBUG.get_or_init(|| std::env::var_os("RAGDA_PROBLEM_DEBUG").is_some()) {
                eprintln!("new meta _{} {}", id.id.saturating_sub(base), std::panic::Location::caller());
            }
        }
        self.metas.local.push(mv);
        bitset_set(&mut self.metas.open, meta_slot(id), open);
        id
    }

    pub fn meta(&self, m: MetaId) -> &MetaVariable {
        &self.metas.local[meta_slot(m)]
    }

    /// `isOpenMeta`: a bit test, where upstream does a map lookup in whichever
    /// of two maps the record currently lives in.
    pub fn is_open_meta(&self, m: MetaId) -> bool {
        bitset_get(&self.metas.open, meta_slot(m))
    }

    pub fn meta_count(&self) -> usize {
        self.metas.local.len()
    }

    /// The unsolved metas, ascending, for the "unsolved metavariables" report
    /// and `withFrozenMetas`.  A bitset scan, where upstream iterates a
    /// balanced map (`stOpenMetaStore`).  Word by word: one process checks a
    /// whole cone in one state, so the store holds every meta of the run
    /// (~950k on TypeTopology), nearly all solved, and a scan bit by bit made
    /// each `withFrozenMetas` linear in the size of the run.
    pub fn open_metas(&self) -> impl Iterator<Item = MetaId> + '_ {
        let n = self.metas.local.len();
        let words = &self.metas.open[..self.metas.open.len().min(n.div_ceil(64))];
        words.iter().enumerate().flat_map(move |(w, &bits)| {
            let mut bits = bits;
            std::iter::from_fn(move || {
                if bits == 0 {
                    return None;
                }
                let b = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                Some(w * 64 + b)
            })
            .filter(move |&i| i < n)
            .map(|i| MetaId::new(i as u64, ModuleNameHash::NONE))
        })
    }

    /// Store a solution and record the undo.
    pub fn set_instantiation(&mut self, m: MetaId, inst: MetaInstantiation) {
        let old = self.metas.local[meta_slot(m)].instantiation.clone();
        let was_open = self.is_open_meta(m);
        let now_open = inst.is_open();
        self.push_undo(Undo::MetaInstantiation(m, old));
        if was_open != now_open {
            self.push_undo(Undo::MetaOpen(m, was_open));
            bitset_set(&mut self.metas.open, meta_slot(m), now_open);
        }
        self.metas.local[meta_slot(m)].instantiation = inst;
        // Every reduction cached before this point may now be wrong.
        self.reduce_generation += 1;
    }

    pub fn set_frozen(&mut self, m: MetaId, f: Frozen) {
        let old = self.metas.local[meta_slot(m)].frozen;
        if old != f {
            self.push_undo(Undo::MetaFrozen(m, old));
            self.metas.local[meta_slot(m)].frozen = f;
        }
    }

    /// `Occurs.metaCheck` promotes a meta's modality; journaled, as every
    /// meta-store write is.
    pub fn set_meta_modality(&mut self, m: MetaId, md: agda_syntax::common::Modality) {
        let old = self.metas.local[meta_slot(m)].info.modality.clone();
        self.push_undo(Undo::MetaInfoModality(m, old));
        self.metas.local[meta_slot(m)].info.modality = md;
    }

    /// `listenToMeta (EtaExpand m) x`: `mvListeners` is a `Set`, so a second
    /// registration of the same pair is a no-op.  Journaled.
    pub fn listen_eta_expand(&mut self, x: MetaId, m: MetaId) {
        let v = self.metas.eta_listeners.entry(x).or_default();
        if v.contains(&m) {
            return;
        }
        v.push(m);
        self.push_undo(Undo::EtaListenerAdded(x, m));
    }

    /// `getMetaListeners x` followed by `clearMetaListeners x`, the
    /// `EtaExpand` half.  Journaled.
    pub fn take_eta_listeners(&mut self, x: MetaId) -> Vec<MetaId> {
        match self.metas.eta_listeners.remove(&x) {
            Some(ls) => {
                self.push_undo(Undo::EtaListenersTaken(x, ls.clone()));
                ls
            }
            None => Vec::new(),
        }
    }

    /// `listenToMeta (CheckConstraint i pc) x` (`Monad/MetaVars.hs:793`): `pc`
    /// goes into the arena, on neither queue and in no index, and is
    /// registered on `x`.  Journaled.  See [`Constraints::check_listeners`].
    pub fn listen_check_constraint(&mut self, x: MetaId, pc: ProblemConstraint) -> ConstraintId {
        let id = ConstraintId(self.constraints.arena.len() as u32);
        self.push_undo(Undo::ConstraintAdded(id));
        self.constraints.arena.push(pc);
        self.constraints.check_listeners.entry(x).or_default().push(id);
        self.push_undo(Undo::CheckListenerAdded(x, id));
        id
    }

    /// `getMetaListeners x` followed by `clearMetaListeners x`, the
    /// `CheckConstraint` half.  Journaled.
    pub fn take_check_listeners(&mut self, x: MetaId) -> Vec<ConstraintId> {
        match self.constraints.check_listeners.remove(&x) {
            Some(ls) => {
                self.push_undo(Undo::CheckListenersTaken(x, ls.clone()));
                ls
            }
            None => Vec::new(),
        }
    }

    /// `getMetaListeners x`, the `CheckConstraint` half, read only
    /// (`constraintMetas`' `UnBlock` arm, `Monad/MetaVars.hs:438`).
    #[must_use]
    pub fn check_listeners(&self, x: MetaId) -> &[ConstraintId] {
        self.constraints.check_listeners.get(&x).map_or(&[], |v| v.as_slice())
    }

    /// `wakeupListener (CheckConstraint _ c)`'s `modifyAwakeConstraints (c:)`
    /// (`Monad/MetaVars.hs:828`): the listener goes to the *head* of the
    /// awake queue.  Journaled.
    pub fn wake_listener(&mut self, c: ConstraintId) {
        self.push_undo(Undo::ListenerWoken(c));
        self.constraints.awake.push_front(c);
    }

    /// `updateMetaVar m (\mv -> mv { mvTwin = t })`, written by
    /// `blockTermOnProblem`; journaled like every other meta field.
    /// `miMetaOccursCheck`, written once right after the meta is created (so
    /// no undo mark can sit between creation and this write, and the
    /// creation's own undo covers it).
    pub fn set_meta_run_occurs_check(&mut self, m: MetaId, run: bool) {
        self.metas.local[meta_slot(m)].info.run_occurs_check = run;
    }

    pub fn set_meta_twin(&mut self, m: MetaId, t: Option<MetaId>) {
        let old = self.metas.local[meta_slot(m)].twin;
        self.push_undo(Undo::MetaTwin(m, old));
        self.metas.local[meta_slot(m)].twin = t;
    }

    /// `stPreImportedMetaStore`: a meta read out of an interface.
    ///
    /// These are in a map, not the dense `Vec`, because their ids are dense
    /// only within their own module; see [`meta_slot`].
    pub fn add_remote_meta(&mut self, m: MetaId, rv: RemoteMetaVariable) {
        self.metas.remote.insert(m, rv);
    }

    /// A meta from an imported module, if there is one.
    #[must_use]
    pub fn remote_meta(&self, m: MetaId) -> Option<&RemoteMetaVariable> {
        self.metas.remote.get(&m)
    }

    /// `mvPermutation` and the name suggestion, which most metas do not have.
    pub fn set_meta_aux(&mut self, m: MetaId, aux: MetaAux) -> crate::monad::base::MetaAuxId {
        self.metas.aux.push(aux);
        let id = crate::monad::base::MetaAuxId(self.metas.aux.len() as u32);
        self.metas.local[meta_slot(m)].aux = id;
        id
    }

    /// The side-table half of a meta, if it has one.
    #[must_use]
    pub fn meta_aux(&self, id: crate::monad::base::MetaAuxId) -> Option<&MetaAux> {
        if id == crate::monad::base::MetaAuxId::NONE {
            None
        } else {
            self.metas.aux.get(id.0 as usize - 1)
        }
    }

    pub fn push_instantiation(&mut self, i: Instantiation) -> InstantiationId {
        self.metas.instantiations.push(i);
        InstantiationId((self.metas.instantiations.len() - 1) as u32)
    }

    pub fn instantiation(&self, i: InstantiationId) -> &Instantiation {
        &self.metas.instantiations[i.0 as usize]
    }

    pub fn push_problem_closure(
        &mut self,
        c: Closure<TypeCheckingProblem>,
        vars: Option<std::rc::Rc<crate::rules::VarStack>>,
        solving_constraints: bool,
    ) -> ProblemClosureId {
        self.metas.problems.push((c, vars, solving_constraints));
        ProblemClosureId((self.metas.problems.len() - 1) as u32)
    }

    /// `envSolvingConstraints` of the problem's closure: whether it was
    /// postponed from inside the constraint solver.
    pub fn problem_solving_constraints(&self, p: ProblemClosureId) -> bool {
        self.metas.problems[p.0 as usize].2
    }

    pub fn problem_closure(&self, p: ProblemClosureId) -> &Closure<TypeCheckingProblem> {
        &self.metas.problems[p.0 as usize].0
    }

    /// The variable environment the problem was postponed in; see
    /// [`MetaStore::problems`].
    pub fn problem_vars(
        &self,
        p: ProblemClosureId,
    ) -> Option<std::rc::Rc<crate::rules::VarStack>> {
        self.metas.problems[p.0 as usize].1.clone()
    }

    /// The specification `instantiate'` must satisfy, stated so the Wave-3
    /// implementation can be tested against it.
    ///
    /// From upstream's `-- specification:` comment on `instantiate'`: for a
    /// solution `Instantiation tel body` applied to eliminations `es`,
    ///
    /// ```text
    ///   instantiate (MetaV m es) =
    ///     let (es1, es2) = splitAt |tel| es
    ///         vs1        = reverse (map unArg (allApplyElims es1))
    ///         rho        = vs1 ++# wkS |vs1| idS
    ///     in applySubst rho (foldr mkLam body (drop |es1| tel)) `applyE` es2
    /// ```
    ///
    /// i.e. it handles both **under**-application (the leftover `tel` entries
    /// become lambdas) and **over**-application (the leftover `es` are applied
    /// afterwards).  Getting only the exactly-applied case right passes most
    /// tests and then fails on eta-expanded record metas.
    pub const fn instantiation_spec() -> &'static str {
        "applySubst (reverse args ++# wkS n idS) (foldr mkLam body (drop |args| tel)) `applyE` rest"
    }

    /* -- constraints ----------------------------------------------------- */

    /// Record that the solver touched `m`; see `ever_constrained`.
    pub fn mark_constrained(&mut self, m: MetaId) {
        self.ever_constrained.insert(m);
    }

    /// Every meta counts as constrained from now on.
    pub fn poison_constrained(&mut self) {
        self.ever_constrained_poisoned = true;
    }

    /// Has the solver ever touched `m`?
    pub fn was_ever_constrained(&self, m: MetaId) -> bool {
        self.ever_constrained_poisoned || self.ever_constrained.contains(&m)
    }

    /// `addConstraint`: park a constraint on its blocker.
    ///
    /// Upstream's precondition — the blocker must have been `updateBlocker`ed
    /// first, and `addConstraintTCM` hits `__IMPOSSIBLE__` if any blocking meta
    /// is already instantiated — is preserved as a
    /// `debug_assert!`.
    ///
    /// `addConstraint'` (`Monad/Constraints.hs:232`): the constraint goes on
    /// the *sleeping* list even when its blocker is `alwaysUnblock`, to be
    /// woken by the next wake-up of any kind (see
    /// [`Constraints::always_sleeping`]); see `constraints::add_constraint`.
    pub fn add_constraint(&mut self, pc: ProblemConstraint) -> ConstraintId {
        self.add_constraint_to(pc, true)
    }

    /// `addAwakeConstraint'` (`Monad/Constraints.hs:235`): an `alwaysUnblock`
    /// constraint straight onto the awake queue.
    pub fn add_awake_constraint(&mut self, pc: ProblemConstraint) -> ConstraintId {
        self.add_constraint_to(pc, false)
    }

    /// The constraints asleep on `alwaysUnblock` (see
    /// [`Constraints::always_sleeping`]) not already in `woken`, which every
    /// blocker-driven wake-up wakes; the list is cut down to the ones still
    /// asleep, journaled.
    fn take_always_sleeping(&mut self, woken: &mut Vec<ConstraintId>) {
        if self.constraints.always_sleeping.is_empty() {
            return;
        }
        let old = std::mem::take(&mut self.constraints.always_sleeping);
        self.push_undo(Undo::AlwaysSleeping(old.clone()));
        for c in old {
            let asleep_on_always = (c.0 as usize) < self.constraints.arena.len()
                && self.constraints.sleeping.get(c.0 as usize)
                && self.constraints.arena[c.0 as usize].unblocker.is_always();
            if asleep_on_always && !woken.contains(&c) {
                woken.push(c);
            }
        }
    }

    fn add_constraint_to(&mut self, pc: ProblemConstraint, asleep: bool) -> ConstraintId {
        #[cfg(debug_assertions)]
        {
            let mut ms = Vec::new();
            pc.unblocker.blocking_metas(&mut ms);
            for m in ms {
                debug_assert!(
                    (meta_slot(m)) >= self.metas.local.len() || self.is_open_meta(m),
                    "addConstraint on a blocker mentioning the already-solved meta {m:?}; \
                     call update_blocker first"
                );
            }
        }
        let id = ConstraintId(self.constraints.arena.len() as u32);
        let blocker = pc.unblocker.clone();
        let problems = pc.problems.clone();
        self.push_undo(Undo::ConstraintAdded(id));
        self.constraints.arena.push(pc);
        // Index the constraint under the problems it *belongs to* as well as
        // (below) the problems its blocker mentions.  The two are different
        // relations — upstream's `constraintProblems` and `allBlockingProblems`
        // — but they share one index, because `wake_constraints_on_problem`
        // only ever acts when the *blocker* mentions the problem, so a
        // membership entry is inert there, and `constraints_for_problem` wants
        // exactly the membership relation.  Without this,
        // `getConstraintsForProblem` would have to scan every constraint, which
        // is the quadratic `is_problem_solved` the index exists to avoid.
        for p in problems {
            let v = self.constraints.by_problem.entry(p).or_default();
            if !v.contains(&id) {
                v.push(id);
                self.push_undo(Undo::ConstraintStolen(id, p));
            }
        }
        if blocker.is_always() && !asleep {
            self.constraints.awake.push_back(id);
        } else if blocker.is_always() {
            self.constraints.sleeping.set(id.0 as usize, true);
            self.constraints.stamp_sleep(id);
            let old = self.constraints.always_sleeping.clone();
            self.push_undo(Undo::AlwaysSleeping(old));
            self.constraints.always_sleeping.push(id);
        } else {
            self.constraints.sleeping.set(id.0 as usize, true);
            self.constraints.stamp_sleep(id);
            self.index_constraint(id, &blocker);
        }
        id
    }

    /// `wakeConstraintsTCM`'s order: the woken constraints, in the order they
    /// stood on upstream's sleeping list, i.e. most recently parked first
    /// (see `Constraints::sleep_seq`).  Upstream reports the error of the
    /// first constraint that fails, so this order decides *which* error
    /// (`Fail/Issue3027`: `f (?b 0) 1 = zero`, parked last, must be retried
    /// before `Nat =< F (?b 0)`).
    fn order_woken(&self, cs: &mut [ConstraintId]) {
        let seq = |c: &ConstraintId| self.constraints.sleep_seq.get(c.0 as usize).copied().unwrap_or(0);
        // Stable, and ties (never stamped) fall back to newest id first.
        cs.sort_by(|a, b| seq(b).cmp(&seq(a)).then(b.0.cmp(&a.0)));
    }

    fn index_constraint(&mut self, id: ConstraintId, b: &Blocker) {
        let mut ms = Vec::new();
        b.blocking_metas(&mut ms);
        for m in ms {
            let i = meta_slot(m);
            if self.constraints.by_meta.len() <= i {
                self.constraints.by_meta.resize(i + 1, SmallVec::new());
            }
            self.constraints.by_meta[i].push(id);
            self.push_undo(Undo::ConstraintIndexed(m, id));
        }
        let mut ps = Vec::new();
        b.blocking_problems(&mut ps);
        for p in ps {
            self.constraints.by_problem.entry(p).or_default().push(id);
        }
        let mut ds = Vec::new();
        b.blocking_defs(&mut ds);
        for d in ds {
            self.constraints.by_def.entry(d).or_default().push(id);
        }
    }

    /// `wakeupConstraints x`: everything blocked on meta `x` gets a chance.
    ///
    /// **This is the wake-up index win.**  Upstream scans every sleeping constraint on
    /// every meta assignment; this visits `by_meta[x]` only.  For each, the
    /// residual blocker is recomputed with `unblock_meta` (upstream's
    /// `unblockMeta`: substitute `alwaysUnblock` for `x`, then renormalise);
    /// if it collapses, the constraint moves to the awake queue, otherwise the
    /// *simplified* blocker is stored — which is what keeps `UnblockOnAll` sets
    /// shrinking, exactly as upstream's `DontWakeUp (Just u')` does.
    /// `wakeConstraints' $ wakeIfBlockedOnDef q . constraintUnblocker`
    /// (`addClauses`, `Monad/Signature.hs:248`): a definition got clauses,
    /// so whatever was blocked on it may proceed.  Scans the sleeping list —
    /// `UnblockOnDef` is rare (only `CheckFunDef`-postponed definitions are
    /// blocked) and has no index.
    pub fn wake_constraints_on_def(&mut self, q: QNameId) -> Vec<ConstraintId> {
        let cs: Vec<ConstraintId> = self.sleeping_constraints().collect();
        let mut woken = Vec::new();
        for c in cs {
            let old = self.constraints.arena[c.0 as usize].unblocker.clone();
            let new = old.unblock_def(q);
            if new == old {
                continue;
            }
            if new == crate::syntax_internal::Blocker::always() {
                self.push_undo(Undo::ConstraintMoved {
                    c,
                    from: Queue::Sleeping,
                    to: Queue::Awake,
                });
                self.constraints
                    .move_queue_raw(c, Queue::Sleeping, Queue::Awake);
                woken.push(c);
            } else {
                self.push_undo(Undo::ConstraintBlocker(c, old));
                self.constraints.arena[c.0 as usize].unblocker = new;
            }
        }
        let mut always = Vec::new();
        self.take_always_sleeping(&mut always);
        always.retain(|c| !woken.contains(c));
        self.move_woken(&mut always);
        woken.extend(always);
        woken
    }

    pub fn wake_constraints_on_meta(&mut self, x: MetaId) -> Vec<ConstraintId> {
        let i = meta_slot(x);
        let mut cs: Vec<ConstraintId> = match self.constraints.by_meta.get(i) {
            Some(v) => v.clone().into_vec(),
            None => Vec::new(),
        };
        // An index entry can repeat; each constraint is decided once.
        cs.sort_unstable_by_key(|c| c.0);
        cs.dedup();
        let mut woken = Vec::new();
        for c in cs {
            if !self.constraints.sleeping.get(c.0 as usize) {
                continue;
            }
            let old = self.constraints.arena[c.0 as usize].unblocker.clone();
            match crate::syntax_internal::wake_if_blocked_on_meta(x, &old) {
                WakeUp::WakeUp => {
                    woken.push(c);
                }
                WakeUp::DontWakeUp(Some(simplified)) => {
                    if simplified != old {
                        self.push_undo(Undo::ConstraintBlocker(c, old));
                        self.constraints.arena[c.0 as usize].unblocker = simplified;
                    }
                }
                WakeUp::DontWakeUp(None) => {}
            }
        }
        self.take_always_sleeping(&mut woken);
        self.move_woken(&mut woken);
        woken
    }

    /// Put the woken constraints on the awake queue in upstream's order
    /// ([`TCState::order_woken`]), journaled.
    fn move_woken(&mut self, woken: &mut [ConstraintId]) {
        self.order_woken(woken);
        for &c in woken.iter() {
            self.push_undo(Undo::ConstraintMoved {
                c,
                from: Queue::Sleeping,
                to: Queue::Awake,
            });
            self.constraints
                .move_queue_raw(c, Queue::Sleeping, Queue::Awake);
        }
    }

    /// `takeAwakeConstraint`.  Journaled — see [`Undo::ConstraintTaken`] for
    /// the wrong accept that not journaling it makes reachable.
    pub fn take_awake_constraint(&mut self) -> Option<ConstraintId> {
        let c = self.constraints.awake.pop_front()?;
        self.push_undo(Undo::ConstraintTaken(c, 0));
        Some(c)
    }

    /// `takeAwakeConstraint' p` (`Monad/Constraints.hs:130`): the first awake
    /// constraint satisfying `p`; the ones before it keep their places.
    pub fn take_awake_constraint_where(
        &mut self,
        p: impl Fn(&Constraint) -> bool,
    ) -> Option<ConstraintId> {
        let at = self
            .constraints
            .awake
            .iter()
            .position(|c| p(&self.constraints.arena[c.0 as usize].constraint.value))?;
        let c = self.constraints.awake.remove(at)?;
        self.push_undo(Undo::ConstraintTaken(c, at as u32));
        Some(c)
    }

    /// The first half of `holdConstraints p` (`Monad/Constraints.hs:117`):
    /// take every constraint satisfying `p` out of the awake and the sleeping
    /// queue.  A held constraint is in neither, so nothing takes it, nothing
    /// wakes it ("held sleeping constraints will not be woken up by events
    /// that would normally trigger a wakeup call") and nothing counts it
    /// among the constraints left, until
    /// [`TCState::release_held_constraints`].
    pub fn hold_constraints_where(&mut self, p: impl Fn(&Constraint) -> bool) -> HeldConstraints {
        let awake: Vec<ConstraintId> = self
            .constraints
            .awake
            .iter()
            .copied()
            .filter(|c| p(&self.constraints.arena[c.0 as usize].constraint.value))
            .collect();
        let mut asleep: Vec<ConstraintId> = self
            .constraints
            .sleeping
            .iter()
            .filter(|i| p(&self.constraints.arena[*i].constraint.value))
            .map(|i| ConstraintId(i as u32))
            .collect();
        // Upstream's list order: the most recently parked first.
        self.order_woken(&mut asleep);
        if !awake.is_empty() {
            self.push_undo(Undo::AwakeQueue(self.constraints.awake.clone()));
            self.constraints.awake.retain(|c| !awake.contains(c));
        }
        for c in &asleep {
            self.push_undo(Undo::SleepBit(*c, true));
            self.constraints.sleeping.set(c.0 as usize, false);
        }
        HeldConstraints { awake, asleep }
    }

    /// [`TCState::hold_constraints_where`] by constraint id, for a
    /// predicate that needs more than the constraint itself (the size
    /// constraint test of `takeSizeConstraints`, `SizedTypes.hs:443`, reads
    /// the builtins and forces the stored type).
    pub fn hold_constraint_ids(&mut self, ids: &FxHashSet<ConstraintId>) -> HeldConstraints {
        let awake: Vec<ConstraintId> = self
            .constraints
            .awake
            .iter()
            .copied()
            .filter(|c| ids.contains(c))
            .collect();
        let mut asleep: Vec<ConstraintId> = self
            .constraints
            .sleeping
            .iter()
            .map(|i| ConstraintId(i as u32))
            .filter(|c| ids.contains(c))
            .collect();
        self.order_woken(&mut asleep);
        if !awake.is_empty() {
            self.push_undo(Undo::AwakeQueue(self.constraints.awake.clone()));
            self.constraints.awake.retain(|c| !awake.contains(c));
        }
        for c in &asleep {
            self.push_undo(Undo::SleepBit(*c, true));
            self.constraints.sleeping.set(c.0 as usize, false);
        }
        HeldConstraints { awake, asleep }
    }

    /// `holdConstraints`' `restore`: the held constraints go back to the
    /// *front* of their queues, in the order they had
    /// (`over stAwakeConstraints (holdAwake ++!) . over stSleepingConstraints
    /// (holdAsleep ++!)`).
    pub fn release_held_constraints(&mut self, h: HeldConstraints) {
        if !h.awake.is_empty() {
            self.push_undo(Undo::AwakeQueue(self.constraints.awake.clone()));
            for c in h.awake.iter().rev() {
                self.constraints.awake.push_front(*c);
            }
        }
        // Stamped oldest first, so that the first of them is the newest.
        for c in h.asleep.iter().rev() {
            self.push_undo(Undo::SleepBit(*c, false));
            self.constraints.sleeping.set(c.0 as usize, true);
            self.constraints.stamp_sleep(*c);
            // `always_sleeping` is cut down, at each wake-up, to the
            // constraints asleep at that moment, which a held one was not.
            if self.constraints.arena[c.0 as usize].unblocker.is_always()
                && !self.constraints.always_sleeping.contains(c)
            {
                let old = self.constraints.always_sleeping.clone();
                self.push_undo(Undo::AlwaysSleeping(old));
                self.constraints.always_sleeping.push(*c);
            }
        }
    }

    /// `wakeConstraints (wakeUpWhen_ p)`: move every *sleeping* constraint
    /// satisfying `p` onto the awake queue, **whatever it is blocked on**.
    ///
    /// The "whatever it is blocked on" is the point, and it is why this cannot
    /// be expressed with [`TCState::wake_constraints_on_meta`]: upstream's
    /// `wakeupInstanceConstraints` wakes instance constraints that are parked
    /// on `neverUnblock`, which by construction no meta can ever unblock.
    /// Postponed instance search is exactly that — see
    /// [`StateFlag::PostponeInstanceSearch`] — so without a predicate wake there
    /// is no way to get a held instance goal running again.
    ///
    /// Journaled, so a speculative branch that flushes instance constraints
    /// and is then rolled back leaves the queues as it found them.
    pub fn wake_constraints_where(
        &mut self,
        p: impl Fn(&Constraint) -> bool,
    ) -> Vec<ConstraintId> {
        let mut woken = Vec::new();
        for i in self.constraints.sleeping.iter() {
            if !p(&self.constraints.arena[i].constraint.value) {
                continue;
            }
            woken.push(ConstraintId(i as u32));
        }
        self.move_woken(&mut woken);
        woken
    }

    /// `wakeupConstraints_`'s waking half (`Constraints.hs:255-261`):
    ///
    /// ```haskell
    /// wakeConstraints' (wakeup . constraintUnblocker)
    ///   where
    ///     wakeup u | Set.null $ allBlockingProblems u = WakeUp
    ///              | otherwise                        = DontWakeUp Nothing
    /// ```
    ///
    /// Every sleeping constraint whose blocker names no problem, *whatever*
    /// metas it still names.
    pub fn wake_constraints_not_blocked_on_problems(&mut self) -> Vec<ConstraintId> {
        let mut woken = Vec::new();
        let mut ps = Vec::new();
        for i in self.constraints.sleeping.iter() {
            ps.clear();
            self.constraints.arena[i].unblocker.blocking_problems(&mut ps);
            if ps.is_empty() {
                woken.push(ConstraintId(i as u32));
            }
        }
        self.move_woken(&mut woken);
        woken
    }

    pub fn constraint(&self, c: ConstraintId) -> &ProblemConstraint {
        &self.constraints.arena[c.0 as usize]
    }

    /// [`TCState::constraint`], or `None` for an id a rollback has since
    /// taken out of the arena (one an error carried out of the rolled-back
    /// state).
    pub fn try_constraint(&self, c: ConstraintId) -> Option<&ProblemConstraint> {
        self.constraints.arena.get(c.0 as usize)
    }

    /// How many constraints are on the **awake** queue, i.e. woken and not yet
    /// re-run.
    ///
    /// `sleeping_constraints` deliberately does not report these, and for most
    /// callers that is right: an awake constraint is about to be solved.  It is
    /// wrong for an *audit*, which runs after the last `solveAwakeConstraints`
    /// and for which a constraint still on the queue means a check that never
    /// happened.  That is not hypothetical for `FindInstance`:
    /// `newInstanceMetaCtx` files it with `alwaysUnblock`, so it starts awake,
    /// and `agda-cli`'s ledger uses this to refuse to certify a module whose
    /// instance search was never dispatched.
    #[must_use]
    pub fn awake_constraint_count(&self) -> usize {
        self.constraints.awake.len()
    }

    /// Every constraint still on a queue, awake or sleeping.
    ///
    /// **Added for `TypeChecking/Generalize.hs`**, whose `computeGeneralization`
    /// reads `stAwakeConstraints ++ stSleepingConstraints`.  `awake` is a
    /// `VecDeque` the solver pops from, so it has no iterator of its own;
    /// [`TCState::constraint_is_live`] already answers "on either queue", and
    /// this is that test over the union of the two queues, in ascending id
    /// order (it used to be a scan of the whole arena, which holds every
    /// constraint of the run; see [`SleepSet`]).
    pub fn live_constraints(&self) -> impl Iterator<Item = ConstraintId> + '_ {
        let n = self.constraints.arena.len();
        let mut ids: Vec<usize> = self
            .constraints
            .awake
            .iter()
            .map(|c| c.0 as usize)
            .chain(self.constraints.sleeping.iter())
            .filter(|&i| i < n)
            .collect();
        ids.sort_unstable();
        ids.dedup();
        ids.into_iter().map(|i| ConstraintId(i as u32))
    }

    pub fn sleeping_constraints(&self) -> impl Iterator<Item = ConstraintId> + '_ {
        self.constraints.sleeping.iter().map(|i| ConstraintId(i as u32))
    }

    /// How many constraints have ever been added (and not rolled back): the
    /// id the next [`TCState::add_constraint`] will hand out.  Ids below a
    /// value read earlier are exactly the constraints that existed then.
    #[must_use]
    pub fn constraint_watermark(&self) -> u32 {
        self.constraints.arena.len() as u32
    }

    /// Is constraint `c` still live — i.e. awake or sleeping rather than
    /// already taken off the queue and solved?
    ///
    /// A constraint is never removed from the arena (ids must stay stable for
    /// the wake-up index), so "solved" is "in neither queue".
    #[must_use]
    /// [`Constraints::sleep_seq_of`].
    pub fn constraint_sleep_seq(&self, c: ConstraintId) -> u64 {
        self.constraints.sleep_seq_of(c)
    }

    pub fn constraint_is_live(&self, c: ConstraintId) -> bool {
        // The bounds check matters: the wake-up index is not cleaned on
        // rollback (the arena is truncated instead), so a stale id can outlive
        // its constraint.
        (c.0 as usize) < self.constraints.arena.len()
            && (self.constraints.sleeping.get(c.0 as usize)
                || self.constraints.awake.contains(&c))
    }

    /// `getConstraintsForProblem`: the live constraints tagged with `pid`.
    ///
    /// Upstream filters the whole list; the `by_problem` index makes
    /// this proportional to the answer; see the body for why it is filtered.
    #[must_use]
    pub fn constraints_for_problem(&self, pid: ProblemId) -> Vec<ConstraintId> {
        match self.constraints.by_problem.get(&pid) {
            None => Vec::new(),
            // `by_problem[pid]` holds two different relations (see
            // `add_constraint` and `index_constraint`):
            //
            //   1. constraints that *belong to* `pid` (upstream's
            //      `constraintProblems`, i.e. created while `pid` was active);
            //   2. constraints *blocked on* `pid` (`UnblockOnProblem pid` in
            //      their blocker, upstream's `allBlockingProblems`).
            //
            // `getConstraintsForProblem` is relation 1 only, so relation 2 is
            // filtered out here by `problems.contains(&pid)`.  Without the
            // filter, the `UnBlock` constraint that `blockTermOnProblem`
            // parks on `pid` counted as one of `pid`'s own members: `pid` could
            // then never be solved, `wake_if_problem_solved` (constraints.rs,
            // upstream's `solvingProblem` tail) never fired, and the blocked
            // term was never instantiated -- reported as unsolved at the end.
            // `wake_constraints_on_problem` reads relation 2 from the same
            // vector and does not need the filter.
            Some(v) => v
                .iter()
                .copied()
                .filter(|c| {
                    self.constraint_is_live(*c)
                        && self.constraints.arena[c.0 as usize].problems.contains(&pid)
                })
                .collect(),
        }
    }

    /// Drop a constraint that has been solved from the `by_problem` index.
    ///
    /// Upstream's `getConstraintsForProblem` and `stealConstraints` filter
    /// the *live* constraint lists (`Monad/Constraints.hs:144`), so a solved
    /// constraint costs them nothing.  The index here only grows: a problem
    /// that stays active while tens of thousands of constraints are made and
    /// solved under it (TypeTopology's `Locales.InitialFrame`: 57k entries, at
    /// most 2 live) made every `isProblemSolved` after every solved
    /// constraint walk all of them, which is quadratic.  So once a
    /// constraint is solved for good (taken, attempted, not re-slept) it
    /// leaves the vectors of the problems it belongs to and is blocked on.
    /// Journaled through [`Undo::ConstraintRetired`]: a rollback revives the
    /// constraint and must revive its index entries at the same positions.
    pub fn retire_constraint(&mut self, c: ConstraintId) {
        if self.constraint_is_live(c) || (c.0 as usize) >= self.constraints.arena.len() {
            return;
        }
        let pc = &self.constraints.arena[c.0 as usize];
        let mut ps: Vec<ProblemId> = pc.problems.to_vec();
        pc.unblocker.blocking_problems(&mut ps);
        ps.sort_unstable();
        ps.dedup();
        for p in ps {
            let Some(v) = self.constraints.by_problem.get_mut(&p) else {
                continue;
            };
            let mut removed: SmallVec<[u32; 2]> = SmallVec::new();
            while let Some(i) = v.iter().rposition(|x| *x == c) {
                v.remove(i);
                removed.push(i as u32);
            }
            for i in removed {
                self.push_undo(Undo::ConstraintRetired(c, p, i));
            }
        }
    }

    /// `stealConstraints`: retag every constraint of `pid` with `into` as well.
    ///
    /// Journaled through [`Undo::ConstraintStolen`], because a speculative
    /// branch that steals and then fails must not leave the tag behind.
    pub fn steal_constraints(&mut self, pid: ProblemId, into: &[ProblemId]) {
        self.steal_constraints_where(pid, into, |_| true)
    }

    /// [`TCState::steal_constraints`] for the constraints of `pid` that
    /// satisfy `p` only: `tcSolveInstances`' `steal` (`Unquote.hs:1154`),
    /// which retags the `FindInstance` constraints of the unquote problem.
    pub fn steal_constraints_where(
        &mut self,
        pid: ProblemId,
        into: &[ProblemId],
        p: impl Fn(&Constraint) -> bool,
    ) {
        let cs = match self.constraints.by_problem.get(&pid) {
            None => return,
            Some(v) => v.clone(),
        };
        for c in cs {
            // `| Set.member pid pids` (`Constraints.hs:144`): only `pid`'s own
            // constraints, not the ones the index lists because their
            // *blocker* mentions `pid` — see [`TCState::constraints_for_problem`].
            if !self.constraint_is_live(c)
                || !self.constraints.arena[c.0 as usize].problems.contains(&pid)
                || !p(&self.constraints.arena[c.0 as usize].constraint.value)
            {
                continue;
            }
            for &p in into {
                if !self.constraints.arena[c.0 as usize].problems.contains(&p) {
                    self.push_undo(Undo::ConstraintStolen(c, p));
                    self.constraints.arena[c.0 as usize].problems.push(p);
                    self.constraints.by_problem.entry(p).or_default().push(c);
                }
            }
        }
    }

    /// Move a constraint back to sleep on a (necessarily non-`always`) blocker.
    ///
    /// Used by the solver when it takes an awake constraint off the queue and
    /// the attempt throws `PatternErr` again: upstream re-`addConstraint`s,
    /// which allocates a second `ProblemConstraint` for the same problem.  Here
    /// the arena entry is reused, so a constraint that is woken and re-slept a
    /// thousand times costs one slot, not a thousand.
    pub fn resleep_constraint(&mut self, c: ConstraintId, b: Blocker) {
        debug_assert!(!b.is_always(), "resleeping on alwaysUnblock would spin");
        let old = self.constraints.arena[c.0 as usize].unblocker.clone();
        if old != b {
            self.push_undo(Undo::ConstraintBlocker(c, old));
            self.constraints.arena[c.0 as usize].unblocker = b.clone();
        }
        if !self.constraints.sleeping.get(c.0 as usize) {
            self.push_undo(Undo::ConstraintMoved {
                c,
                from: Queue::Awake,
                to: Queue::Sleeping,
            });
            self.constraints
                .move_queue_raw(c, Queue::Awake, Queue::Sleeping);
        }
        // Upstream's re-`addConstraint` conses it onto the front again.
        self.constraints.stamp_sleep(c);
        self.index_constraint(c, &b);
    }

    /// Put `c` back to sleep on `alwaysUnblock`, as upstream's re-`addConstraint
    /// alwaysUnblock` does (`addConstraint'` adds to the *sleeping* list,
    /// `Monad/Constraints.hs:232`): it is woken by the next wake-up of any kind
    /// (see [`Constraints::always_sleeping`]), not retried on the spot.
    pub fn resleep_constraint_always(&mut self, c: ConstraintId) {
        let b = crate::syntax_internal::Blocker::always();
        let old = self.constraints.arena[c.0 as usize].unblocker.clone();
        if old != b {
            self.push_undo(Undo::ConstraintBlocker(c, old));
            self.constraints.arena[c.0 as usize].unblocker = b;
        }
        if !self.constraints.sleeping.get(c.0 as usize) {
            self.push_undo(Undo::ConstraintMoved {
                c,
                from: Queue::Awake,
                to: Queue::Sleeping,
            });
            self.constraints
                .move_queue_raw(c, Queue::Awake, Queue::Sleeping);
        }
        self.constraints.stamp_sleep(c);
        if !self.constraints.always_sleeping.contains(&c) {
            let old = self.constraints.always_sleeping.clone();
            self.push_undo(Undo::AlwaysSleeping(old));
            self.constraints.always_sleeping.push(c);
        }
    }

    /// Wake everything whose blocker mentions no *problem* any more.
    ///
    /// Upstream's `wakeupConstraints_`; used after a problem is discharged.
    pub fn wake_constraints_on_problem(&mut self, p: ProblemId) -> Vec<ConstraintId> {
        let mut cs: Vec<ConstraintId> = match self.constraints.by_problem.get(&p) {
            Some(v) => v.clone().into_vec(),
            None => Vec::new(),
        };
        cs.sort_unstable_by_key(|c| c.0);
        cs.dedup();
        let mut woken = Vec::new();
        for c in cs {
            if !self.constraints.sleeping.get(c.0 as usize) {
                continue;
            }
            let old = self.constraints.arena[c.0 as usize].unblocker.clone();
            let new = old.unblock_problem(p);
            if new.is_always() {
                woken.push(c);
            } else if new != old {
                self.push_undo(Undo::ConstraintBlocker(c, old));
                self.constraints.arena[c.0 as usize].unblocker = new;
            }
        }
        self.take_always_sleeping(&mut woken);
        self.move_woken(&mut woken);
        woken
    }

    /* -- the signature --------------------------------------------------- */

    /// `addConstant`.  Journaled: definitions are added while checking a
    /// mutual block and a failed block must not leave them behind.
    pub fn add_definition(&mut self, mut d: Definition) -> DefId {
        let id = DefId(self.signature.defs.len() as u32);
        let name = d.name;
        let mutual = d.mutual;
        let previous = self.signature.by_name.get(&name).copied();
        // `addConstant`'s `insertWith (+++)`, the `defInstance` field:
        // `defInstance = defInstance new `mplus` defInstance old`
        // (`Monad/Signature.hs:190`).  `checkFunDef` re-adds a function that
        // `checkAxiom` already registered as an instance, and without this
        // the re-added definition forgot it — so an `OVERLAP*`/`INCOHERENT`
        // pragma on an instance *function* found "not an instance", and a
        // module application's copy of one was not an instance either.  The
        // other merged fields are not touched here.
        if d.instance.is_none() {
            if let Some(DefSlot::Decoded(old)) =
                previous.map(|p| &self.signature.defs[p.0 as usize])
            {
                d.instance = old.instance;
                d.instance_overlap = old.instance_overlap;
                d.instance_key = old.instance_key.clone();
            }
        }
        self.push_undo(Undo::DefAdded(id, previous));
        self.signature.defs.push(DefSlot::Decoded(Box::new(d)));
        self.note_record_slot(id);
        self.signature.by_name.insert(name, id);
        // `addConstant`'s trailing `setMutualBlock i q` (`Monad/Mutual.hs`).
        // Without it a block's `mutualNames` is always empty and
        // `Rules/Decl.hs`'s `mutualChecks` has nothing to check.
        self.set_mutual_block(mutual, name);
        // A signature change invalidates the reduction caches too.
        self.reduce_generation += 1;
        id
    }

    pub fn def_id(&self, q: QNameId) -> Option<DefId> {
        self.signature.by_name.get(&q).copied()
    }

    /* -- sections -------------------------------------------------------- */

    /// `getSection`.
    ///
    /// Upstream's comment on why this is a `Maybe`: "we look up all prefixes
    /// of a module to compute number of parameters, and for hierarchical
    /// top-level modules, `A.B.C` say, `A` and `A.B` do not exist."  The
    /// difference between "no section" and "an empty section" is read by
    /// `moduleParamsToApply`, so the two must not be conflated.
    #[must_use]
    pub fn get_section(&self, m: ModuleId) -> Option<&Section> {
        self.signature.sections.get(&m)
    }

    /// `lookupSection`: the section telescope, empty if there is no section.
    #[must_use]
    pub fn lookup_section(&self, m: ModuleId) -> Telescope {
        self.signature
            .sections
            .get(&m)
            .map_or_else(Telescope::empty, |s| s.telescope.clone())
    }

    /// `sigSections`, whole: every module with a section, in no particular
    /// order.  What an interface writer collects a module's own sections from.
    pub fn sections(&self) -> impl Iterator<Item = (ModuleId, &Section)> {
        self.signature.sections.iter().map(|(m, s)| (*m, s))
    }

    /// Whether the signature has a section for `m` at all (`lookupSection`
    /// cannot tell an absent section from an empty one).
    #[must_use]
    pub fn has_section(&self, m: ModuleId) -> bool {
        self.signature.sections.contains_key(&m)
    }

    /// `size <$> lookupSection m`, without the clone.
    #[must_use]
    pub fn section_size(&self, m: ModuleId) -> usize {
        self.signature
            .sections
            .get(&m)
            .map_or(0, |s| s.telescope.len())
    }

    /// `addSection'`: record `tel` as `m`'s cumulative parameter telescope and
    /// `cp` as its checkpoint.
    ///
    /// ```haskell
    /// addSection' m tel = do
    ///   let sec = Section tel
    ///   whenJustM (getSection m) $ \ sec' ->
    ///     if sec == sec' then reportSDoc "…redundantly adding existing section"
    ///                    else __IMPOSSIBLE__
    ///   cp <- viewTC eCurrentCheckpoint
    ///   setModuleCheckpoint m cp
    ///   modifySignature $ over sigSections $ Map.insert m sec
    /// ```
    ///
    /// Returns `false` for the "redundantly adding existing section" case
    /// (`test/Succeed/Issue1701II.agda`) — the table is unchanged and nothing
    /// is journaled — and `None` is never returned for the `__IMPOSSIBLE__`
    /// case: the caller gets `Err(true)` and decides, because an internal
    /// error here is a *port* bug and should surface as one rather than as a
    /// panic.
    ///
    /// # Errors
    ///
    /// `Err(())` when `m` already has a section with *different* content.
    /// Upstream is `__IMPOSSIBLE__` there.
    pub fn add_section(
        &mut self,
        m: ModuleId,
        tel: Telescope,
        cp: crate::monad::context::CheckpointId,
    ) -> Result<bool, ()> {
        // Promoted on the way in: a section outlives every scratch mark, and
        // the redundancy test below compares telescopes by handle, which is
        // structural only between persistent (hash-consed) handles.
        let mut tel = tel;
        crate::promote_state::tele(&mut self.terms, &mut tel);
        let sec = Section {
            telescope: tel,
            checkpoint: cp,
        };
        if let Some(old) = self.signature.sections.get(&m) {
            // Only the *telescope* has to match: re-entering the same section
            // from a different context gives a different checkpoint and
            // upstream's `Section` has no checkpoint field to compare, so
            // comparing it would turn upstream's benign "redundant" case into
            // an internal error.
            //
            // Upstream's `sec == sec'` is `Eq Term`, which ignores the
            // spelling of a name's occurrence (`Eq QName` is on the
            // `NameId`).  Handles carry the spelling (t307), so the same
            // telescope written with a renamed name is two handles: compare
            // structurally (`EqualSy`, which agrees with `Eq` here) once the
            // handles differ.
            let same = old.telescope == sec.telescope
                || (old.telescope.entries.len() == sec.telescope.entries.len()
                    && old.telescope.entries.iter().zip(sec.telescope.entries.iter()).all(|(a, b)| {
                        crate::rules::with::equal_sy_dom(&self.terms, a.dom, b.dom)
                    }));
            return if same {
                Ok(false)
            } else {
                Err(())
            };
        }
        self.push_undo(Undo::SectionAdded(m));
        self.signature.sections.insert(m, sec);
        Ok(true)
    }

    /// How many sections the signature holds — a statistics counter, and what the
    /// unit tests assert against.
    #[must_use]
    pub fn section_count(&self) -> usize {
        self.signature.sections.len()
    }

    /// How many slots the signature has, decoded or not.
    ///
    /// # Why this exists
    ///
    /// `defs` is private and there was no iterator, so
    /// [`crate::serialise::encode_module`] had to be handed a `&[&Definition]`
    /// by its caller and no caller could build one.  Writing an interface
    /// means enumerating the signature, so enumerating the signature has to
    /// be possible.
    pub fn definition_count(&self) -> usize {
        self.signature.defs.len()
    }

    /// Bytes held by the state's flat tables, by table (vector capacities;
    /// hash tables at `capacity * (key + value + 1)`; a boxed definition at
    /// its own size, not what its clauses own), for `RAGDA_MEM_CENSUS`.
    pub fn mem_bytes(&self) -> Vec<(&'static str, usize)> {
        use std::mem::size_of;
        fn map<K, V, S>(m: &std::collections::HashMap<K, V, S>) -> usize {
            m.capacity() * (size_of::<K>() + size_of::<V>() + 1)
        }
        let decoded = self.signature.defs.iter().filter(|s| matches!(s, DefSlot::Decoded(_))).count();
        let mut v = self.terms.mem_bytes();
        v.extend([
            (
                "metas",
                self.metas.local.capacity() * size_of::<MetaVariable>()
                    + self.metas.open.capacity() * 8
                    + self.metas.instantiations.capacity() * size_of::<Instantiation>()
                    + self.metas.problems.capacity() * size_of::<(Closure<TypeCheckingProblem>, Option<Rc<crate::rules::VarStack>>, bool)>()
                    + self.metas.aux.capacity() * size_of::<MetaAux>()
                    + map(&self.metas.remote)
                    + map(&self.metas.eta_listeners),
            ),
            (
                "constraints",
                self.constraints.arena.capacity() * size_of::<ProblemConstraint>()
                    + self.constraints.by_meta.capacity() * size_of::<SmallVec<[ConstraintId; 2]>>()
                    + map(&self.constraints.by_problem)
                    + map(&self.constraints.by_def)
                    + self.constraints.sleep_seq.capacity() * 8,
            ),
            (
                "signature.defs(flat)",
                self.signature.defs.capacity() * size_of::<DefSlot>() + decoded * size_of::<Definition>() + map(&self.signature.by_name),
            ),
            ("signature.sections", map(&self.signature.sections)),
            ("signature.cc(flat)", self.signature.cc.capacity() * size_of::<Option<Rc<CompiledClauses>>>()),
            ("journal", self.journal.capacity() * size_of::<Undo>()),
            ("side(ranges,modules)", self.side.heap_bytes()),
            ("contexts", self.contexts.heap_bytes()),
            ("checkpoints", self.checkpoints.heap_bytes()),
        ]);
        v
    }

    /// Every *decoded* definition in the signature, in `DefId` order.
    ///
    /// Undecoded interface slots are skipped rather than forced: forcing one
    /// needs the image it came from, which is the phase-2 relocation
    /// [`TCState::install_undecoded`] stages.
    pub fn definitions(&self) -> impl Iterator<Item = &Definition> + '_ {
        self.signature.defs.iter().filter_map(|s| match s {
            DefSlot::Decoded(d) => Some(&**d),
            DefSlot::Undecoded { .. } => None,
        })
    }

    /// Install a slot that has *not* been relocated yet: lazy per-definition loading.
    ///
    /// # Why this exists
    ///
    /// [`DefSlot::Undecoded`] existed, and
    /// `crate::serialise::Decoded::undecoded_slots` produced values of it, but
    /// nothing could put one anywhere — so the lazy-loading half of the format
    /// could not be wired from outside this module however complete the
    /// serialiser was.  `by_name` is populated eagerly, because resolving a
    /// name must not force the definition; that is the whole point.
    ///
    /// Journaled like [`TCState::add_definition`], so a failed import does not
    /// leave a slot behind that nothing can decode.
    pub fn install_undecoded(
        &mut self,
        name: QNameId,
        module: crate::monad::base::ModuleId,
        range: NodeRange,
    ) -> DefId {
        let id = DefId(self.signature.defs.len() as u32);
        let previous = self.signature.by_name.get(&name).copied();
        self.push_undo(Undo::DefAdded(id, previous));
        self.signature
            .defs
            .push(DefSlot::Undecoded { module, range });
        self.signature.by_name.insert(name, id);
        self.reduce_generation += 1;
        id
    }

    /// Whether a slot is still undecoded, and where its image range is.
    pub fn undecoded_slot(&self, d: DefId) -> Option<(crate::monad::base::ModuleId, NodeRange)> {
        match self.signature.defs.get(d.0 as usize)? {
            DefSlot::Undecoded { module, range } => Some((*module, *range)),
            DefSlot::Decoded(_) => None,
        }
    }

    /// Replace an undecoded slot with the definition relocation produced.
    ///
    /// Refuses to overwrite a decoded slot: that would be a second relocation
    /// of the same definition, and the two copies could differ.
    pub fn resolve_undecoded(&mut self, d: DefId, def: Definition) -> bool {
        match self.signature.defs.get_mut(d.0 as usize) {
            Some(slot @ DefSlot::Undecoded { .. }) => {
                *slot = DefSlot::Decoded(Box::new(def));
                self.reduce_generation += 1;
                self.note_record_slot(d);
                true
            }
            _ => false,
        }
    }

    /// Is `q` in the saturated unfolding set of opaque block `oid`?
    #[must_use]
    pub fn opaque_unfolds(&self, oid: u32, q: QNameId) -> bool {
        self.opaque_blocks
            .unfolding
            .get(oid as usize)
            .is_some_and(|b| b.contains(&q))
    }

    /// `ignoreAbstractMode $ getConstInfo`, for an already-decoded slot.
    ///
    /// **This is the raw signature entry**: an `abstract` or `opaque`
    /// definition comes back with its clauses, constructors and record
    /// structure visible, whatever the current abstract mode.  A call site
    /// that upstream does *not* wrap in `ignoreAbstractMode` must go through
    /// [`crate::opacity::get_const_info`] instead; see that module's header
    /// for why reading through this one is a wrong accept.
    ///
    /// Returns `None` for an undecoded interface slot; the relocation pass
    /// is what will fill those in, and until it exists nothing
    /// produces them.
    pub fn definition(&self, d: DefId) -> Option<&Definition> {
        match &self.signature.defs[d.0 as usize] {
            DefSlot::Decoded(x) => Some(x),
            DefSlot::Undecoded { .. } => None,
        }
    }

    /// Fill in a staged `Defn` field, journaling the previous value.
    pub fn patch_defn(&mut self, d: DefId, patch: DefnPatch) {
        self.dirty_defs.push(d);
        let old = self.read_defn_field(d, &patch);
        self.push_undo(Undo::DefField(d, Box::new(old)));
        self.apply_defn_patch_raw(d, patch);
        // Filling in `funCompiled` or `funTerminates` changes what
        // reduces.
        self.reduce_generation += 1;
    }

    fn read_defn_field(&self, d: DefId, patch: &DefnPatch) -> DefnPatch {
        let def = self
            .definition(d)
            .expect("patch_defn on an undecoded definition");
        match (patch, &def.the_def) {
            (DefnPatch::FunCompiled(_), Defn::Function(f)) => DefnPatch::FunCompiled(f.compiled),
            (DefnPatch::FunTerminates(_), Defn::Function(f)) => {
                DefnPatch::FunTerminates(f.terminates)
            }
            (DefnPatch::FunMutual(_), Defn::Function(f)) => DefnPatch::FunMutual(f.mutual.clone()),
            (DefnPatch::FunClauses(_), Defn::Function(f)) => {
                DefnPatch::FunClauses(f.clauses.clone())
            }
            (DefnPatch::DataCons(_), Defn::Datatype(dt)) => DefnPatch::DataCons(dt.cons.clone()),
            (DefnPatch::DataPathCons(_), Defn::Datatype(dt)) => {
                DefnPatch::DataPathCons(dt.path_cons.clone())
            }
            (DefnPatch::DataTranspIx(_), Defn::Datatype(dt)) => DefnPatch::DataTranspIx(dt.transp_ix),
            (DefnPatch::DataMutual(_), Defn::Datatype(dt)) => {
                DefnPatch::DataMutual(dt.mutual.clone())
            }
            (DefnPatch::RecMutual(_), Defn::Record(r)) => DefnPatch::RecMutual(r.mutual.clone()),
            (DefnPatch::PositivityChecked(_), Defn::Datatype(dt)) => {
                DefnPatch::PositivityChecked(dt.positivity_checked)
            }
            (DefnPatch::PositivityChecked(_), Defn::Record(r)) => {
                DefnPatch::PositivityChecked(r.positivity_checked)
            }
            (DefnPatch::RecTerminationOff(_), Defn::Record(r)) => {
                DefnPatch::RecTerminationOff(r.termination_off)
            }
            (DefnPatch::FunInline(_), Defn::Function(f)) => {
                DefnPatch::FunInline(f.flags.has(FunctionFlags::INLINE))
            }
            (DefnPatch::FunInv(_), Defn::Function(f)) => DefnPatch::FunInv(f.inv.clone()),
            (DefnPatch::FunExtLam(_), Defn::Function(f)) => DefnPatch::FunExtLam(f.ext_lam),
            (DefnPatch::FunTerminationCancelled(_), Defn::Function(f)) => {
                DefnPatch::FunTerminationCancelled(
                    f.flags.has(FunctionFlags::TERMINATION_CANCELLED),
                )
            }
            (DefnPatch::ConInline(_), Defn::Constructor(c)) => DefnPatch::ConInline(c.inline),
            (DefnPatch::AxiomConstTransp(_), Defn::Axiom { constr_transp }) => {
                DefnPatch::AxiomConstTransp(*constr_transp)
            }
            (DefnPatch::RecTerminates(_), Defn::Record(r)) => {
                DefnPatch::RecTerminates(r.terminates)
            }
            (DefnPatch::RecEta(_), Defn::Record(r)) => DefnPatch::RecEta(r.eta_equality),
            (DefnPatch::RecComp(_), Defn::Record(r)) => DefnPatch::RecComp(r.comp),
            (DefnPatch::DefCopatternLHS(_), _) => DefnPatch::DefCopatternLHS(def.copattern_lhs),
            (DefnPatch::DefInjective(_), _) => DefnPatch::DefInjective(def.injective),
            (DefnPatch::DefBlocked(_), _) => DefnPatch::DefBlocked(def.blocked.clone()),
            (DefnPatch::DefArgOccurrences(_), _) => {
                DefnPatch::DefArgOccurrences(def.arg_occurrences.clone())
            }
            (DefnPatch::DefMatchable(_), _) => DefnPatch::DefMatchable(def.matchable.clone()),
            (DefnPatch::DefPolarity(_), _) => DefnPatch::DefPolarity(def.polarity.clone()),
            (DefnPatch::TheDef(_), _) => DefnPatch::TheDef(Box::new(def.the_def.clone())),
            (DefnPatch::DefType(_), _) => DefnPatch::DefType(def.ty),
            (DefnPatch::DefInstance(_), _) => DefnPatch::DefInstance(def.instance),
            (DefnPatch::DefInstanceOverlap(_), _) => {
                DefnPatch::DefInstanceOverlap(def.instance_overlap)
            }
            (DefnPatch::DefInstanceKey(_), _) => DefnPatch::DefInstanceKey(def.instance_key.clone()),
            (DefnPatch::DefDisplay(_), _) => DefnPatch::DefDisplay(def.display.clone()),
            (DefnPatch::FunFlag(b, _), Defn::Function(f)) => DefnPatch::FunFlag(*b, f.flags.has(*b)),
            (DefnPatch::FunNeverProjection(_), Defn::Function(f)) => {
                DefnPatch::FunNeverProjection(f.flags.has(FunctionFlags::NEVER_PROJECTION))
            }
            (DefnPatch::RecTel(_), Defn::Record(r)) => DefnPatch::RecTel(r.tel.clone()),
            _ => panic!("patch_defn: field/definition mismatch"),
        }
    }

    fn apply_defn_patch_raw(&mut self, d: DefId, patch: DefnPatch) {
        let slot = &mut self.signature.defs[d.0 as usize];
        let DefSlot::Decoded(def) = slot else {
            panic!("patch_defn on an undecoded definition")
        };
        match (patch, &mut def.the_def) {
            (DefnPatch::FunCompiled(v), Defn::Function(f)) => f.compiled = v,
            (DefnPatch::FunTerminates(v), Defn::Function(f)) => f.terminates = v,
            (DefnPatch::FunMutual(v), Defn::Function(f)) => f.mutual = v,
            (DefnPatch::FunClauses(v), Defn::Function(f)) => f.clauses = v,
            (DefnPatch::FunInv(v), Defn::Function(f)) => f.inv = v,
            (DefnPatch::FunExtLam(v), Defn::Function(f)) => f.ext_lam = v,
            (DefnPatch::DataCons(v), Defn::Datatype(dt)) => dt.cons = v,
            (DefnPatch::DataPathCons(v), Defn::Datatype(dt)) => dt.path_cons = v,
            (DefnPatch::DataTranspIx(v), Defn::Datatype(dt)) => dt.transp_ix = v,
            (DefnPatch::DataMutual(v), Defn::Datatype(dt)) => dt.mutual = v,
            (DefnPatch::RecMutual(v), Defn::Record(r)) => r.mutual = v,
            (DefnPatch::PositivityChecked(v), Defn::Datatype(dt)) => dt.positivity_checked = v,
            (DefnPatch::PositivityChecked(v), Defn::Record(r)) => r.positivity_checked = v,
            (DefnPatch::RecTerminationOff(v), Defn::Record(r)) => r.termination_off = v,
            (DefnPatch::FunInline(v), Defn::Function(f)) => {
                f.flags = if v {
                    FunctionFlags(f.flags.0 | FunctionFlags::INLINE)
                } else {
                    FunctionFlags(f.flags.0 & !FunctionFlags::INLINE)
                };
            }
            (DefnPatch::FunTerminationCancelled(v), Defn::Function(f)) => {
                f.flags.set(FunctionFlags::TERMINATION_CANCELLED, v);
            }
            (DefnPatch::ConInline(v), Defn::Constructor(c)) => c.inline = v,
            (DefnPatch::AxiomConstTransp(v), Defn::Axiom { constr_transp }) => *constr_transp = v,
            (DefnPatch::RecTerminates(v), Defn::Record(r)) => r.terminates = v,
            (DefnPatch::RecEta(v), Defn::Record(r)) => r.eta_equality = v,
            (DefnPatch::RecComp(v), Defn::Record(r)) => r.comp = v,
            (DefnPatch::DefCopatternLHS(v), _) => def.copattern_lhs = v,
            (DefnPatch::DefInjective(v), _) => def.injective = v,
            (DefnPatch::DefBlocked(v), _) => def.blocked = v,
            (DefnPatch::DefArgOccurrences(v), _) => def.arg_occurrences = v,
            (DefnPatch::DefMatchable(v), _) => def.matchable = v,
            (DefnPatch::DefPolarity(v), _) => def.polarity = v,
            (DefnPatch::TheDef(v), _) => def.the_def = *v,
            (DefnPatch::DefType(v), _) => def.ty = v,
            (DefnPatch::DefInstance(v), _) => def.instance = v,
            (DefnPatch::DefInstanceOverlap(v), _) => def.instance_overlap = v,
            (DefnPatch::DefInstanceKey(v), _) => def.instance_key = v,
            (DefnPatch::DefDisplay(v), _) => def.display = v,
            (DefnPatch::FunFlag(b, v), Defn::Function(f)) => f.flags.set(b, v),
            (DefnPatch::FunNeverProjection(v), Defn::Function(f)) => {
                f.flags.set(FunctionFlags::NEVER_PROJECTION, v);
            }
            (DefnPatch::RecTel(v), Defn::Record(r)) => r.tel = v,
            _ => panic!("patch_defn: field/definition mismatch"),
        }
        // A `TheDef` patch (or its undo) can make the slot a record.
        self.note_record_slot(d);
    }

    /// Keep [`Signature::record_slots`] a superset of the decoded records.
    fn note_record_slot(&mut self, d: DefId) {
        if let Some(DefSlot::Decoded(def)) = self.signature.defs.get(d.0 as usize) {
            if matches!(def.the_def, Defn::Record(_)) {
                self.signature.record_slots.insert(d.0);
            }
        }
    }

    /// The decoded `Defn::Record` definitions, in slot order: exactly
    /// `definitions().filter(|d| matches!(d.the_def, Defn::Record(_)))`,
    /// without visiting every definition of the run.
    pub fn record_definitions(&self) -> impl Iterator<Item = &Definition> + '_ {
        self.signature.record_slots.iter().filter_map(|&i| match self.signature.defs.get(i as usize) {
            Some(DefSlot::Decoded(d)) if matches!(d.the_def, Defn::Record(_)) => Some(&**d),
            _ => None,
        })
    }

    /// Reserve a slot in the compiled-clause arena.
    ///
    /// The tree is stored by the `compiled_clause` module; this hands out the
    /// id so that `Defn`'s staged `compiled` field can be filled in (and
    /// journaled) before that module lands.
    pub fn fresh_cc_id(&mut self) -> CCId {
        let id = CCId(self.signature.cc_len);
        self.signature.cc_len += 1;
        self.signature.cc.push(None);
        id
    }

    /// Store a compiled case tree and return its handle.
    ///
    /// Monotone and not journaled, for the same reason the term arena is not:
    /// a rolled-back branch leaves an unreferenced tree behind, and
    /// nothing can reach it because the `Defn` field that named it *is*
    /// journaled.
    pub fn add_cc(&mut self, cc: CompiledClauses) -> CCId {
        let id = self.fresh_cc_id();
        self.signature.cc[id.0 as usize] = Some(Rc::new(cc));
        self.bump_reduce_generation();
        id
    }

    /// The case tree behind a handle.
    ///
    /// Returns an `Rc` clone rather than a reference: the evaluator walks a
    /// tree while mutably borrowing [`TCState::terms`] to reduce the
    /// scrutinee, which a borrow of `self` would forbid.
    pub fn cc_tree(&self, id: CCId) -> Option<Rc<CompiledClauses>> {
        self.signature.cc.get(id.0 as usize)?.clone()
    }

    /// How many compiled-clause nodes exist.  A statistics counter.
    pub fn cc_count(&self) -> u32 {
        self.signature.cc_len
    }

    /// `addInstance`.
    pub fn add_instance(&mut self, class: QNameId, d: DefId) {
        self.push_undo(Undo::InstanceAdded(class, d));
        self.signature.instances.entry(class).or_default().push(d);
    }

    /// Every class the instance table files an instance under.
    pub fn instance_classes(&self) -> Vec<QNameId> {
        self.signature.instances.keys().copied().collect()
    }

    pub fn instances(&self, class: QNameId) -> &[DefId] {
        self.signature
            .instances
            .get(&class)
            .map_or(&[], |v| v.as_slice())
    }

    /// Record `pid` as a declaration's own problem; see
    /// [`TCState::upstream_problem_count`].
    pub fn note_declaration_problem(&mut self, pid: ProblemId) {
        self.declaration_problems.insert(pid);
    }

    /// `Set.size <$> viewTC eActiveProblems` (`Injectivity.hs:344`): the
    /// active problems upstream would have, i.e. without the per-declaration
    /// ones this port adds.
    #[must_use]
    pub fn upstream_problem_count(&self, active: &[ProblemId]) -> u32 {
        active.iter().filter(|p| !self.declaration_problems.contains(p)).count() as u32
    }

    /// [`TCState::remove_instance`] for every `DefId` in the table whose
    /// definition is named `q`: upstream's tree is keyed by `QName`, and one
    /// name can have had more than one `DefId` here.
    pub fn remove_instance_named(&mut self, q: QNameId) {
        let ds: Vec<DefId> = self
            .signature
            .instances
            .values()
            .flatten()
            .copied()
            .filter(|d| self.definition(*d).map(|def| def.name) == Some(q))
            .collect();
        for d in ds {
            self.remove_instance(d);
        }
    }

    /// `deleteFromDT (Set.singleton inst)`, for `readdTypedInstance`: take
    /// `d` out of every class it is filed under.
    pub fn remove_instance(&mut self, d: DefId) {
        let classes: Vec<QNameId> = self
            .signature
            .instances
            .iter()
            .filter(|(_, v)| v.contains(&d))
            .map(|(c, _)| *c)
            .collect();
        for c in classes {
            let mut removed = 0usize;
            if let Some(v) = self.signature.instances.get_mut(&c) {
                while let Some(p) = v.iter().rposition(|x| *x == d) {
                    v.remove(p);
                    removed += 1;
                }
            }
            for _ in 0..removed {
                self.push_undo(Undo::InstanceRemoved(c, d));
            }
        }
    }

    /// `addUnknownInstance` (`Monad/State.hs:625`): an instance whose head
    /// type is not yet known.
    pub fn add_pending_instance(&mut self, q: QNameId) {
        let was = !self.pending_instances.insert(q);
        self.push_undo(Undo::PendingInstance(q, was));
    }

    /// `clearUnknownInstance` (`Monad/State.hs:621`).
    pub fn clear_pending_instance(&mut self, q: QNameId) {
        let was = self.pending_instances.remove(&q);
        self.push_undo(Undo::PendingInstance(q, was));
    }

    #[must_use]
    pub fn pending_instances(&self) -> &FxHashSet<QNameId> {
        &self.pending_instances
    }

    /* -- stInteractionPoints ------------------------------------------- */

    /// `registerInteractionPoint`'s write half: record the point whose
    /// `InteractionId` is this vector's next index.
    ///
    /// The *allocation* of ids happens in the scope checker
    /// (`agda_syntax::scope::monad::ScopeM::register_interaction_point`),
    /// because that is where upstream calls `registerInteractionPoint` from
    /// and because a hole the elaborator never reaches must still be known;
    /// this is where the driver replays them, in id order, before the
    /// module's own declarations are checked.  See
    /// [`crate::meta_vars::register_interaction_points`], the only caller.
    ///
    /// Deliberately **not** journalled: registration happens once, outside
    /// every speculative bracket, and an `InteractionId` is an index into this
    /// vector — truncating it on a rollback would renumber the user's holes.
    pub fn push_interaction_point(&mut self, range: RangeId) -> InteractionId {
        let i = InteractionId(self.interaction_points.len() as u32);
        self.interaction_points.push(InteractionPoint {
            range,
            scope: ScopeId(0),
            meta: None,
            solved: false,
            boundary: std::collections::BTreeMap::new(),
        });
        i
    }

    /// `connectInteractionPoint ii mi`: hook a local metavariable up to an
    /// interaction point.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's `BiMap.insertLookupWithKey` arm for an *absent* `ii` is
    /// `__IMPOSSIBLE__`, because in `TCM` the scope checker and the elaborator
    /// share one `stInteractionPoints`.  Here they do not: the elaborator also
    /// runs over the abstract syntax of *imported* modules (`seed_decls` in
    /// `agda-cli`), which was scope-checked against a different `ScopeM` and
    /// whose ids mean nothing in this registry.  So an unknown `ii` is
    /// ignored rather than fatal — the safe direction, since the thing that
    /// refuses a module is a *registered* point with no solution, and an
    /// unregistered one was never a claim about this file.
    pub fn connect_interaction_point(&mut self, ii: InteractionId, m: MetaId) {
        let Some(ip) = self.interaction_points.get_mut(ii.0 as usize) else {
            return;
        };
        let old = ip.meta;
        ip.meta = Some(m);
        self.push_undo(Undo::InteractionPoint(
            ii,
            Box::new(InteractionPointPatch { solution: old }),
        ));
    }

    /// `getInteractionPoints`: the unsolved points, with their ids.
    pub fn interaction_points(&self) -> impl Iterator<Item = (InteractionId, &InteractionPoint)> {
        self.interaction_points
            .iter()
            .enumerate()
            .map(|(i, ip)| (InteractionId(i as u32), ip))
    }

    /// How many interaction points are registered, solved or not.
    #[must_use]
    pub fn interaction_point_count(&self) -> usize {
        self.interaction_points.len()
    }

    /// Forget the points registered after the first `n`: undoing a failed
    /// interaction command, whose new points `undo_mark`/`rollback` do not
    /// cover (registration is not journaled — a load never rolls one back).
    pub fn truncate_interaction_points(&mut self, n: usize) {
        self.interaction_points.truncate(n);
    }

    /// `setInteractionRange r ii` (`syncInteractionRange`): the editor's more
    /// recent view of where a hole is.
    pub fn set_interaction_point_range(&mut self, ii: InteractionId, r: RangeId) {
        if let Some(ip) = self.interaction_points.get_mut(ii.0 as usize) {
            ip.range = r;
        }
    }

    /// `tryAddBoundary`'s update of `ipBoundary` (`MetaVars.hs:1940`), the
    /// term already persistent.  Journaled.
    pub fn set_interaction_point_face(&mut self, ii: InteractionId, key: Vec<(u32, bool)>, t: TermId) {
        let Some(ip) = self.interaction_points.get_mut(ii.0 as usize) else {
            return;
        };
        let old = ip.boundary.insert(key.clone(), t);
        self.push_undo(Undo::InteractionPointBoundary(ii, Box::new((key, old))));
    }

    /// Some `ipBoundary` may miss a face upstream records (see
    /// [`Self::ip_boundary_unknown`]).  Journaled.
    pub fn mark_ip_boundary_unknown(&mut self) {
        if !self.ip_boundary_unknown {
            self.ip_boundary_unknown = true;
            self.push_undo(Undo::IpBoundaryUnknown(false));
        }
    }

    /// `removeInteractionPoint`: mark a point as solved.
    pub fn solve_interaction_point(&mut self, ii: InteractionId) {
        if let Some(ip) = self.interaction_points.get_mut(ii.0 as usize) {
            ip.solved = true;
        }
    }

    /// `sigRewriteRules`.
    ///
    /// The *table* exists in every build, because no field may be feature-gated,
    /// and with rewriting switched off nothing writes to it.  That is what
    /// [`DialectPolicy::rewriting`] says, and the `debug_assert!` is how
    /// "enforce always-default with a constructor, not with the type" (rule 1)
    /// is discharged here: the field stays empty because nothing may fill it,
    /// not because it is absent.
    pub fn add_rewrite_rules(&mut self, head: QNameId, rules: Box<[RewriteRule]>) {
        debug_assert!(
            self.policy.rewriting,
            "rewrite rules added with the rewriting policy off; \
             nothing may fill the table"
        );
        // `HMap.insertWith mappend f rews` (`Monad/State.hs:280`), and
        // `insertWith g k new` stores `g new old`: the **new** rules go in
        // front, so the most recently added rule is tried first
        // (`Fail/RewriteNondeterministic`: `f a` rewrites by the later
        // `f x ↦ c`, not the earlier `f a ↦ b`).  Every cached reduction is
        // invalidated, since terms headed by `head` may now reduce further.
        let entry = self.signature.rewrite_rules.entry(head).or_default();
        let mut v: Vec<RewriteRule> = rules.into_vec();
        v.extend(std::mem::take(entry).into_vec());
        *entry = v.into_boxed_slice();
        self.reduce_generation += 1;
    }

    /// `modifySignature $ over sigRewriteRules $ HMap.insert f rules`
    /// (`sortRulesOfSymbol`, `Confluence.hs:471`): replace `head`'s rules.
    pub fn set_rewrite_rules_for(&mut self, head: QNameId, rules: Box<[RewriteRule]>) {
        self.signature.rewrite_rules.insert(head, rules);
        self.reduce_generation += 1;
    }

    /// Record a rule a `REWRITE` pragma of the module being checked added.
    pub fn log_own_rewrite_rule(&mut self, r: RewriteRule) {
        self.signature.rewrite_rule_log.push(r);
    }

    /// The module being checked, as the origin of the forms it makes: the
    /// `ModuleNameHash` its names carry (the inverse of
    /// [`tc_name_space_for`], which is an involution).
    #[must_use]
    pub fn display_form_origin(&self) -> ModuleNameHash {
        tc_name_space_for(self.tc_name_space)
    }

    fn push_display_form(&mut self, x: QNameId, app: bool, form: StoredForm) {
        let origin = self.display_form_origin();
        let p = &mut self.pragma_display;
        let df = StoredDisplayForm { origin, seq: p.seq, app, form };
        p.seq += 1;
        p.forms.entry(x).or_default().push(df.clone());
        p.log.push((x, df));
    }

    /// `addDisplayForm x df` for a `DISPLAY` pragma.
    pub fn add_pragma_display_form(&mut self, x: QNameId, df: LocalDisplayForm) {
        self.push_display_form(x, false, StoredForm::Closed(df));
        self.pragma_display.installed += 1;
    }

    /// `addDisplayForm x df` for a form `addDisplayForms` made for a module
    /// application, `Open` at the checkpoint it was made in.
    pub fn add_app_display_form(&mut self, x: QNameId, df: OpenDisplayForm) {
        self.push_display_form(x, true, StoredForm::Open(df));
    }

    /// What an importer of the module that made `df` sees of it
    /// (`buildInterface`, then `tryGetOpen liftLocalDisplayForm` in the
    /// importer): `None` if it never opens there.
    ///
    /// * A form on a name of another module is written to the interface
    ///   only if it is closed (`eliminateDeadCode`'s `eliminateNonClosed`,
    ///   `isClosed = cp == 0`), and then as is.
    /// * A form on a name of the module itself goes with the definition
    ///   (`defDisplay`), `Open` at any checkpoint; the importer keeps only
    ///   its substitution from checkpoint 0 (`restrict`), and
    ///   `liftLocalDisplayForm` opens it only if that is a weakening,
    ///   turning the matches on the module parameters into pattern
    ///   variables.
    fn close_display_form(&self, x: QNameId, df: &StoredDisplayForm) -> Option<LocalDisplayForm> {
        let o = match &df.form {
            StoredForm::Closed(c) => return Some(c.clone()),
            StoredForm::Open(o) => o,
        };
        let home = self.terms.qname(x).name.id.1;
        let local = home == df.origin || home == tc_name_space_for(df.origin);
        let k = if o.cp == crate::monad::context::CheckpointId::ROOT {
            0
        } else if local {
            self.checkpoints.pure_extension(&self.terms, crate::monad::context::CheckpointId::ROOT, o.cp)?
        } else {
            return None;
        };
        let n = o.n + i64::from(k);
        // As `crate::interaction::display_form::open_display_form`: a
        // constructor's copy made under module parameters binds nothing.
        let n = if n < 0 {
            if !o.pats.is_empty() {
                return None;
            }
            0
        } else {
            u32::try_from(n).ok()?
        };
        Some(LocalDisplayForm { n, pats: o.pats.clone(), rhs: o.rhs })
    }

    /// A `DISPLAY` pragma on `x` installed no form.
    pub fn fail_pragma_display_form(&mut self, x: QNameId) {
        self.pragma_display.failed.insert(x);
        self.pragma_display.failed_log.push(x);
    }

    /// A new module of the cone starts: its own display forms are those
    /// made from here on.  The forms of the module checked before it (kept
    /// in this state rather than reinstalled from its image) become what an
    /// importer sees of them ([`Self::close_display_form`]).
    pub fn begin_module_display_forms(&mut self) {
        let start = self.pragma_display.mark.min(self.pragma_display.log.len());
        let mut seen: FxHashSet<QNameId> = FxHashSet::default();
        let heads: Vec<QNameId> = self.pragma_display.log[start..]
            .iter()
            .filter(|(_, df)| matches!(df.form, StoredForm::Open(_)))
            .map(|(x, _)| *x)
            .filter(|x| seen.insert(*x))
            .collect();
        for x in heads {
            let Some(v) = self.pragma_display.forms.get(&x).cloned() else { continue };
            let mut out = Vec::with_capacity(v.len());
            for mut df in v {
                if matches!(df.form, StoredForm::Open(_)) {
                    match self.close_display_form(x, &df) {
                        Some(c) => df.form = StoredForm::Closed(c),
                        None => continue,
                    }
                }
                out.push(df);
            }
            self.pragma_display.forms.insert(x, out);
        }
        self.pragma_display.mark = self.pragma_display.log.len();
        self.pragma_display.failed_mark = self.pragma_display.failed_log.len();
        self.printing.display_origins_mark = self.printing.display_origins.len();
    }

    /// The modules the parameterless module applications of the module being
    /// checked (or just checked) copied from without making display forms:
    /// its own part of [`PrintSites::display_origins`], which its interface
    /// carries.
    #[must_use]
    pub fn module_display_origins(&self) -> &[agda_syntax::abstract_syntax::name::ModuleName] {
        let p = &self.printing;
        &p.display_origins[p.display_origins_mark.min(p.display_origins.len())..]
    }

    /// `mergeInterface`: an imported module's [`Self::module_display_origins`].
    /// A cold run has them from checking the import; a run that loads the
    /// import's image gets them here, so that both refuse the same names.
    pub fn import_display_origins(&mut self, ms: Vec<agda_syntax::abstract_syntax::name::ModuleName>) {
        for m in ms {
            if !self.printing.display_origins.contains(&m) {
                self.printing.display_origins.push(m);
            }
        }
    }

    /// The display forms the module being checked (or just checked) made,
    /// as its importers see them ([`Self::close_display_form`]), in the order
    /// they were made, each with whether a module application made it; and
    /// the heads of its `DISPLAY` pragmas that made none.
    #[must_use]
    pub fn module_display_forms(&self) -> (Vec<(QNameId, bool, LocalDisplayForm)>, Vec<QNameId>) {
        let start = self.pragma_display.mark.min(self.pragma_display.log.len());
        let log: Vec<(QNameId, StoredDisplayForm)> = self.pragma_display.log[start..].to_vec();
        let mut out = Vec::with_capacity(log.len());
        for (x, df) in log {
            if let Some(c) = self.close_display_form(x, &df) {
                out.push((x, df.app, c));
            }
        }
        let p = &self.pragma_display;
        (out, p.failed_log[p.failed_mark.min(p.failed_log.len())..].to_vec())
    }

    /// `mergeInterface`: an imported module's display forms, made by
    /// `origin`, in the order it made them.
    pub fn import_display_forms(
        &mut self,
        origin: ModuleNameHash,
        forms: Vec<(QNameId, bool, LocalDisplayForm)>,
        failed: Vec<QNameId>,
    ) {
        let p = &mut self.pragma_display;
        for (x, app, df) in forms {
            p.forms.entry(x).or_default().push(StoredDisplayForm {
                origin,
                seq: p.seq,
                app,
                form: StoredForm::Closed(df),
            });
            p.seq += 1;
        }
        p.failed.extend(failed);
    }

    /// `mergeInterface`: `stImportedPartialDefs` gains an imported module's
    /// `iPartialDefs` (`Interaction/Imports.hs:345`, `:401`).  A function this
    /// run already lists (the module was checked from source earlier in the
    /// run) keeps its entry.
    pub fn import_partial_defs(&mut self, fs: Vec<QNameId>) {
        for f in fs {
            self.partial_defs.entry(f).or_insert(false);
        }
    }

    /// A new module of the cone starts: its own rules are those logged from
    /// here on.
    pub fn begin_module_rewrite_rules(&mut self) {
        self.signature.rewrite_rule_mark = self.signature.rewrite_rule_log.len();
    }

    /// The rules the module being checked (or just checked) added.
    #[must_use]
    pub fn module_rewrite_rules(&self) -> &[RewriteRule] {
        let s = &self.signature;
        &s.rewrite_rule_log[s.rewrite_rule_mark.min(s.rewrite_rule_log.len())..]
    }

    /// Is any rewrite rule in the signature?
    #[must_use]
    pub fn has_rewrite_rules(&self) -> bool {
        !self.signature.rewrite_rules.is_empty()
    }

    /// Is a rule of *another* module visible to the module being checked?
    /// Those are the rules `Interaction/Imports.hs:354` checks for
    /// confluence when they are imported under a confluence flag.
    #[must_use]
    pub fn has_foreign_visible_rewrite_rules(&self) -> bool {
        let own = self.tc_name_space;
        self.signature.rewrite_rules.values().flat_map(|v| v.iter()).any(|r| {
            r.top != own && self.rewrite_visible.as_ref().is_none_or(|s| s.contains(&r.top))
        })
    }

    /// `getGlobalRewriteRulesFor head` for the module being checked
    /// (`getFilteredGlobalRewriteRulesFor True`, `Monad/Signature.hs:1126`):
    /// its own rules (newest first), then those of the modules it imports
    /// transitively ([`TCState::rewrite_visible`]), in the order they were
    /// imported, each module's newest first (`mconcat [look stSignature,
    /// rewImported]`, with `importSignature`'s `unionWith mappend` appending
    /// a later import's rules).
    ///
    /// The table holds every module's rules newest first, so the cone's
    /// modules appear in reverse checking order; the groups are re-ordered
    /// here.
    #[must_use]
    pub fn visible_rewrite_rules(&self, head: QNameId) -> Vec<RewriteRule> {
        let all = self.rewrite_rules(head);
        let own = self.tc_name_space;
        let visible = |r: &RewriteRule| {
            r.top == own || self.rewrite_visible.as_ref().is_none_or(|s| s.contains(&r.top))
        };
        let mut out: Vec<RewriteRule> = all.iter().filter(|r| r.top == own).cloned().collect();
        // The other groups, contiguous in the table, oldest group first.
        let mut groups: Vec<&[RewriteRule]> = Vec::new();
        let mut i = 0;
        while i < all.len() {
            let mut j = i + 1;
            while j < all.len() && all[j].top == all[i].top {
                j += 1;
            }
            if all[i].top != own && visible(&all[i]) {
                groups.push(&all[i..j]);
            }
            i = j;
        }
        for g in groups.into_iter().rev() {
            out.extend(g.iter().cloned());
        }
        out
    }

    /// The rules the module `top` added, whatever their head: the
    /// `sigRewriteRules` of its interface's `iSignature`, which
    /// `mergeInterface` checks for confluence (`Interaction/Imports.hs:355`).
    /// Ordered by head, and within a head as the table holds them.
    #[must_use]
    pub fn rewrite_rules_of_module(&self, top: ModuleNameHash) -> Vec<RewriteRule> {
        let mut heads: Vec<QNameId> = self
            .signature
            .rewrite_rules
            .iter()
            .filter(|(_, rs)| rs.iter().any(|r| r.top == top))
            .map(|(h, _)| *h)
            .collect();
        heads.sort_unstable_by_key(|h| h.0);
        heads
            .into_iter()
            .flat_map(|h| self.rewrite_rules(h).iter().filter(|r| r.top == top).cloned())
            .collect()
    }

    #[must_use]
    pub fn rewrite_rules(&self, head: QNameId) -> &[RewriteRule] {
        self.signature
            .rewrite_rules
            .get(&head)
            .map_or(&[], |v| &v[..])
    }

    /// `addMutualBlock`.
    pub fn new_mutual_block(&mut self) -> MutualId {
        let id = MutualId(self.mutual_blocks.len() as u32);
        self.push_undo(Undo::MutualBlockAdded(id));
        self.mutual_blocks.push(FxHashSet::default());
        id
    }

    pub fn mutual_block(&self, m: MutualId) -> &FxHashSet<QNameId> {
        &self.mutual_blocks[m.0 as usize]
    }

    /// `setMutualBlock m x`, minus the `defMutual` write, which
    /// [`Self::add_definition`] does when it builds the [`Definition`].
    ///
    /// Tolerates an out-of-range [`MutualId`]: a hand-built `Definition` in a
    /// test may name a block that was never created, and a name missing from
    /// a block that does not exist is not worth a panic.
    pub fn set_mutual_block(&mut self, m: MutualId, q: QNameId) {
        let Some(names) = self.mutual_blocks.get_mut(m.0 as usize) else {
            return;
        };
        if names.insert(q) {
            self.push_undo(Undo::MutualBlockMember(m, q));
        }
    }
}

impl Constraints {
    /// Move a constraint between queues without journaling.  Used both by the
    /// forward operation (which journals separately) and by the undo.
    fn move_queue_raw(&mut self, c: ConstraintId, from: Queue, to: Queue) {
        match (from, to) {
            (Queue::Sleeping, Queue::Awake) => {
                self.sleeping.set(c.0 as usize, false);
                self.awake.push_back(c);
            }
            (Queue::Awake, Queue::Sleeping) => {
                if let Some(p) = self.awake.iter().position(|x| *x == c) {
                    self.awake.remove(p);
                }
                self.sleeping.set(c.0 as usize, true);
            }
            _ => {}
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

/// The dense slot a `MetaId` occupies in the store.
///
/// # Deviation from the Haskell original
///
/// The design wanted "a dense `Vec<MetaVariable>` indexed by `MetaId` within this
/// module", and that works because upstream allocates `MetaId`s from a
/// counter: `MetaId { id, module }` has a dense `id` for every meta of the
/// module being checked.  Metas from *other* modules go in
/// [`MetaStore::remote`], which is a map, because their ids are dense only
/// within their own module.
///
/// The deliberate consequence is that `MetaId` — not a locally interned
/// handle — stays the currency everywhere outside the arena, so `Ord` on metas
/// remains upstream's `(id, module)` order.  [`Blocker`]'s `BlockerSet` is a
/// *sorted* set whose normal form is load-bearing, and reordering it would
/// change which blocker two constraints are judged to share.
#[inline]
#[must_use]
fn meta_slot(m: MetaId) -> usize {
    m.id as usize
}

/// The sleeping set: a bitset over constraint ids that also knows how many
/// bits are set and a word below which none are.
///
/// The constraint arena is never compacted, and one process checks a whole
/// cone in one [`TCState`], so the arena ends up holding every constraint
/// of every module checked so far.  Upstream's `stSleepingConstraints` is a
/// list of the *live* sleeping constraints of the module being checked
/// (`Monad/Constraints.hs:243`), so its scans (`wakeConstraintsTCM`,
/// `holdConstraints`, `wakeupConstraints_`) cost what is asleep, not what
/// was ever filed.  The predicate wake-ups here used to scan
/// `0..arena.len()`, which made each one linear in the size of the whole
/// run: measured on TypeTopology (1005 modules), `wakeupInstanceConstraints`
/// and `wake_constraints_not_blocked_on_problems` grew to ~7% of late
/// modules' type checking.  [`SleepSet::iter`] instead starts at the lowest
/// word that can hold a sleeping constraint and stops once it has seen all
/// of them, in ascending id order as before.
#[derive(Default)]
struct SleepSet {
    words: Vec<u64>,
    /// How many bits are set.
    ones: usize,
    /// Every word below this one is zero.  Lowered by [`SleepSet::set`],
    /// raised lazily by [`SleepSet::iter`]; only ever a lower bound.
    low: std::cell::Cell<usize>,
}

impl SleepSet {
    #[inline]
    fn get(&self, i: usize) -> bool {
        bitset_get(&self.words, i)
    }

    #[inline]
    fn set(&mut self, i: usize, v: bool) {
        let was = self.get(i);
        if was == v {
            return;
        }
        bitset_set(&mut self.words, i, v);
        if v {
            self.ones += 1;
            if i / 64 < self.low.get() {
                self.low.set(i / 64);
            }
        } else {
            self.ones -= 1;
        }
    }

    /// Clear every bit at `len` or above, so that no id past a truncated
    /// arena is ever reported (the old scans stopped at `arena.len()`).
    fn truncate(&mut self, len: usize) {
        let w = len / 64;
        if w >= self.words.len() {
            return;
        }
        let keep = if len % 64 == 0 { 0 } else { (1u64 << (len % 64)) - 1 };
        let dropped = self.words[w] & !keep;
        self.ones -= dropped.count_ones() as usize;
        self.words[w] &= keep;
        for x in &self.words[w + 1..] {
            self.ones -= x.count_ones() as usize;
        }
        self.words.truncate(w + 1);
    }

    /// The set bits, ascending.
    fn iter(&self) -> SleepIter<'_> {
        let mut w = self.low.get();
        if self.ones == 0 {
            w = self.words.len();
        }
        while w < self.words.len() && self.words[w] == 0 {
            w += 1;
        }
        self.low.set(w);
        SleepIter {
            words: &self.words,
            word: w,
            bits: self.words.get(w).copied().unwrap_or(0),
            left: self.ones,
        }
    }
}

struct SleepIter<'a> {
    words: &'a [u64],
    word: usize,
    /// The not yet reported bits of `words[word]`.
    bits: u64,
    /// Set bits not yet reported.
    left: usize,
}

impl Iterator for SleepIter<'_> {
    type Item = usize;
    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.left == 0 {
            return None;
        }
        while self.bits == 0 {
            self.word += 1;
            self.bits = *self.words.get(self.word)?;
        }
        let b = self.bits.trailing_zeros() as usize;
        self.bits &= self.bits - 1;
        self.left -= 1;
        Some(self.word * 64 + b)
    }
}

#[inline]
fn bitset_get(b: &[u64], i: usize) -> bool {
    b.get(i / 64).is_some_and(|w| w & (1u64 << (i % 64)) != 0)
}

#[inline]
fn bitset_set(b: &mut Vec<u64>, i: usize, v: bool) {
    if b.len() <= i / 64 {
        b.resize(i / 64 + 1, 0);
    }
    if v {
        b[i / 64] |= 1u64 << (i % 64);
    } else {
        b[i / 64] &= !(1u64 << (i % 64));
    }
}

/// The [`ModuleNameHash`] every [`TCState::fresh_name_like`] name carries.
///
/// Any value the scope checker's supply does not use would do; `u64::MAX` is
/// picked because no real module hash can be it and because it reads as
/// "not a module" in a dump.
pub const TC_NAME_SPACE: ModuleNameHash = ModuleNameHash(u64::MAX);

/// The type checker's name space for the module whose scope checker mints
/// under `module`: see [`TCState::tc_name_space`].
///
/// A fixed bijection of the module's own hash, so it is a pure function of the
/// dotted module name (as `hashRawTopLevelModuleName` is) and the same in
/// every run; the constant makes it differ from `module` itself, which is the
/// scope checker's space for the same module.  Two modules' spaces collide
/// only if their name hashes do, which is upstream's 64-bit risk too.
#[must_use]
pub fn tc_name_space_for(module: ModuleNameHash) -> ModuleNameHash {
    ModuleNameHash(module.0 ^ 0x5443_4e41_4d45_5350)
}

const fn counter_index(c: Counter) -> usize {
    match c {
        Counter::Meta => 0,
        Counter::Problem => 1,
        Counter::Checkpoint => 2,
        Counter::Mutual => 3,
        Counter::Interaction => 4,
        Counter::Name => 5,
        Counter::OpaqueBlock => 6,
        Counter::DeclProblem => 7,
        Counter::Int => 8,
    }
}

const fn flag_key(f: StateFlag) -> StateFlagKey {
    match f {
        StateFlag::ConsideringInstance => 0,
        StateFlag::InstantiateBlocking => 1,
        StateFlag::AreWeCaching => 2,
        StateFlag::InstanceHack => 3,
        StateFlag::PostponeInstanceSearch => 4,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::monad::base::{Comparison, MetaAuxId, MetaInfo, MetaKind, Teletype};
    use crate::monad::context::ContextId;
    use crate::monad::context::CheckpointId;
    use crate::syntax_internal::{SortId, Tier};

    fn a_type(st: &mut TCState) -> Type {
        let l = st.terms.closed_level(Tier::Persistent, 0);
        let s = st
            .terms
            .univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
        let t = st.terms.sort_term(Tier::Persistent, s);
        Type { sort: s, term: t }
    }

    fn open_meta(st: &mut TCState) -> MetaId {
        let ty = a_type(st);
        st.new_meta(ModuleNameHash::NONE, MetaVariable {
            info: MetaInfo {
                context: ContextId::EMPTY,
                checkpoint: CheckpointId::ROOT,
                scope: ScopeId(0),
                range: RangeId::NONE,
                modality: agda_syntax::common::Modality::default(),
                env_modality: agda_syntax::common::Modality::default(),
                generalizable: false,
                run_occurs_check: true,
            },
            judgement: Judgement::HasType {
                cmp: Comparison::CmpEq,
                ty: Teletype::plain(ty),
            },
            instantiation: MetaInstantiation::OpenMeta(MetaKind::Normal),
            priority: 0,
            frozen: Frozen::Instantiable,
            kind: MetaKind::Normal,
            twin: None,
            aux: MetaAuxId::NONE,
        })
    }

    #[test]
    fn journaling_is_skipped_when_nothing_is_speculating() {
        let mut st = TCState::new();
        assert!(!st.speculating());
        let _ = open_meta(&mut st);
        assert_eq!(
            st.journal_len(),
            0,
            "no mark is live, so nothing should be journaled"
        );
    }

    /// A name minted in a rolled-back branch is never minted again: name-keyed
    /// interners (`con_head_intern`) survive the rollback, so a reused
    /// `NameId` would resolve to the rolled-back branch's entry.
    #[test]
    fn a_rolled_back_name_is_not_reminted() {
        let mut st = TCState::new();
        let mark = st.undo_mark();
        let a = st.fresh(Counter::Name);
        st.rollback(mark);
        let b = st.fresh(Counter::Name);
        assert_ne!(a, b, "a rolled-back name id was handed out again");
        // The other counters still roll back.
        let mark = st.undo_mark();
        let p = st.fresh(Counter::Problem);
        st.rollback(mark);
        assert_eq!(st.fresh(Counter::Problem), p);
    }

    #[test]
    fn meta_creation_rolls_back() {
        let mut st = TCState::new();
        let mark = st.undo_mark();
        let m = open_meta(&mut st);
        assert_eq!(st.meta_count(), 1);
        assert!(st.is_open_meta(m));
        st.rollback(mark);
        assert_eq!(st.meta_count(), 0, "the created meta must be gone");
    }

    #[test]
    fn meta_instantiation_rolls_back_and_restores_the_open_bit() {
        let mut st = TCState::new();
        let m = open_meta(&mut st);
        let body = st.terms.var(Tier::Persistent, 0, &[]);
        let body = st.terms.promote(body);
        let i = st.push_instantiation(Instantiation {
            tel: Box::new([]),
            body,
        });

        let mark = st.undo_mark();
        st.set_instantiation(m, MetaInstantiation::InstV(i));
        assert!(!st.is_open_meta(m), "a solved meta is not open");
        st.rollback(mark);
        assert!(st.is_open_meta(m), "rollback must restore the open bit");
        assert!(matches!(
            st.meta(m).instantiation,
            MetaInstantiation::OpenMeta(_)
        ));
    }

    #[test]
    fn commit_keeps_the_mutation() {
        let mut st = TCState::new();
        let m = open_meta(&mut st);
        let body = st.terms.var(Tier::Persistent, 0, &[]);
        let body = st.terms.promote(body);
        let i = st.push_instantiation(Instantiation {
            tel: Box::new([]),
            body,
        });
        let mark = st.undo_mark();
        st.set_instantiation(m, MetaInstantiation::InstV(i));
        st.commit(mark);
        assert!(!st.is_open_meta(m));
    }

    #[test]
    fn open_metas_is_a_bitset_scan() {
        let mut st = TCState::new();
        let m0 = open_meta(&mut st);
        let m1 = open_meta(&mut st);
        let m2 = open_meta(&mut st);
        let body = st.terms.var(Tier::Persistent, 0, &[]);
        let body = st.terms.promote(body);
        let i = st.push_instantiation(Instantiation {
            tel: Box::new([]),
            body,
        });
        st.set_instantiation(m1, MetaInstantiation::InstV(i));
        let open: Vec<_> = st.open_metas().collect();
        assert_eq!(open, vec![m0, m2]);
    }

    /// The wake-up index: solving a meta must only visit the constraints blocked
    /// on *that* meta.
    #[test]
    fn wake_up_index_is_keyed_by_meta() {
        let mut st = TCState::new();
        let x = open_meta(&mut st);
        let y = open_meta(&mut st);
        let ty = a_type(&mut st);
        let ty = st.terms.promote_ty(ty);
        let mk = |b: Blocker| ProblemConstraint {
            problems: SmallVec::new(),
            unblocker: b,
            constraint: Closure {
                context: ContextId::EMPTY,
                checkpoint: CheckpointId::ROOT,
                scope: ScopeId(0),
                range: RangeId::NONE,
                red: RedEnvId(0),
                allowed: crate::monad::base::AllowedReductions::ALL,
                value: Constraint::IsEmpty(RangeId::NONE, ty),
            },
            vars: Default::default(),
            depths: Default::default(),
        };
        let cx = st.add_constraint(mk(Blocker::UnblockOnMeta(x)));
        let cy = st.add_constraint(mk(Blocker::UnblockOnMeta(y)));
        let cboth = st.add_constraint(mk(Blocker::all([
            Blocker::UnblockOnMeta(x),
            Blocker::UnblockOnMeta(y),
        ])));

        let woken = st.wake_constraints_on_meta(x);
        assert_eq!(woken, vec![cx], "only the constraint blocked on x wakes");
        // `cboth` stays asleep but its blocker has *shrunk* to just y, which is
        // what keeps `UnblockOnAll` sets from growing without bound.
        assert_eq!(
            st.constraint(cboth).unblocker,
            Blocker::UnblockOnMeta(y),
            "the residual blocker must be simplified in place"
        );
        assert!(st.sleeping_constraints().any(|c| c == cy));

        let woken = st.wake_constraints_on_meta(y);
        assert!(woken.contains(&cy) && woken.contains(&cboth));
    }

    /// Undoing "a constraint was added" must remove it from the queue it
    /// actually went into, and leave its neighbours alone.
    #[test]
    fn constraint_addition_rolls_back_from_the_right_queue() {
        let mut st = TCState::new();
        let x = open_meta(&mut st);
        let ty = a_type(&mut st);
        let ty = st.terms.promote_ty(ty);
        let mk = |b: Blocker| ProblemConstraint {
            problems: SmallVec::new(),
            unblocker: b,
            constraint: Closure {
                context: ContextId::EMPTY,
                checkpoint: CheckpointId::ROOT,
                scope: ScopeId(0),
                range: RangeId::NONE,
                red: RedEnvId(0),
                allowed: crate::monad::base::AllowedReductions::ALL,
                value: Constraint::IsEmpty(RangeId::NONE, ty),
            },
            vars: Default::default(),
            depths: Default::default(),
        };
        // An already-unblocked constraint goes straight to the awake queue.
        let awake_before = st.add_awake_constraint(mk(Blocker::always()));
        let mark = st.undo_mark();
        // This one goes to sleep, so undoing it must not touch `awake_before`.
        let asleep = st.add_constraint(mk(Blocker::UnblockOnMeta(x)));
        assert!(st.sleeping_constraints().any(|c| c == asleep));
        st.rollback(mark);
        assert!(
            !st.sleeping_constraints().any(|c| c == asleep),
            "the rolled-back constraint must leave the sleeping set"
        );
        assert_eq!(
            st.take_awake_constraint(),
            Some(awake_before),
            "the pre-existing awake constraint must survive"
        );
    }

    #[test]
    fn constraint_wake_up_rolls_back() {
        let mut st = TCState::new();
        let x = open_meta(&mut st);
        let ty = a_type(&mut st);
        let ty = st.terms.promote_ty(ty);
        let c = st.add_constraint(ProblemConstraint {
            problems: SmallVec::new(),
            unblocker: Blocker::UnblockOnMeta(x),
            constraint: Closure {
                context: ContextId::EMPTY,
                checkpoint: CheckpointId::ROOT,
                scope: ScopeId(0),
                range: RangeId::NONE,
                red: RedEnvId(0),
                allowed: crate::monad::base::AllowedReductions::ALL,
                value: Constraint::IsEmpty(RangeId::NONE, ty),
            },
            vars: Default::default(),
            depths: Default::default(),
        });
        let mark = st.undo_mark();
        assert_eq!(st.wake_constraints_on_meta(x), vec![c]);
        assert!(st.take_awake_constraint().is_some());
        st.rollback(mark);
        assert!(
            st.sleeping_constraints().any(|k| k == c),
            "the constraint must be asleep again"
        );
    }

    #[test]
    fn fresh_counters_roll_back() {
        let mut st = TCState::new();
        assert_eq!(st.fresh(Counter::Meta), 0);
        let mark = st.undo_mark();
        assert_eq!(st.fresh(Counter::Meta), 1);
        assert_eq!(st.fresh(Counter::Meta), 2);
        st.rollback(mark);
        assert_eq!(
            st.fresh(Counter::Meta),
            1,
            "the counter must be back where the mark was taken"
        );
    }

    #[test]
    fn flags_roll_back() {
        let mut st = TCState::new();
        st.set_flag(StateFlag::ConsideringInstance, true);
        let mark = st.undo_mark();
        st.set_flag(StateFlag::ConsideringInstance, false);
        assert!(!st.flag(StateFlag::ConsideringInstance));
        st.rollback(mark);
        assert!(st.flag(StateFlag::ConsideringInstance));
    }

    /// A rollback must leave the arena alone, so that term ids inside an
    /// error stay readable after the rollback that discarded the computation.
    #[test]
    fn rollback_does_not_invalidate_terms_in_errors() {
        let mut st = TCState::new();
        let mark = st.undo_mark();
        let t = st.terms.var(Tier::Persistent, 3, &[]);
        st.rollback(mark);
        assert_eq!(
            st.terms.loose(t),
            4,
            "the node an error message refers to must still be there"
        );
    }

    #[test]
    fn nested_marks_are_independent() {
        let mut st = TCState::new();
        let outer = st.undo_mark();
        let m0 = open_meta(&mut st);
        let inner = st.undo_mark();
        let _m1 = open_meta(&mut st);
        st.rollback(inner);
        assert_eq!(st.meta_count(), 1, "only the inner meta is gone");
        assert!(st.is_open_meta(m0));
        st.rollback(outer);
        assert_eq!(st.meta_count(), 0);
    }

    #[test]
    fn staged_defn_fields_roll_back() {
        let mut st = TCState::new();
        let ty = a_type(&mut st);
        let ty = st.terms.promote_ty(ty);
        let q = QNameId(1);
        let d = st.add_definition(Definition {
            name: q,
            ty,
            modality: agda_syntax::common::default_modality(),
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: MutualId(0),
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: FxHashSet::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            blocked: Blocker::always(),
            language: Language::WithoutK,
            the_def: Defn::Function(Box::new(FunctionData {
                clauses: Box::new([]),
                compiled: None,
                split_tree: None,
                treeless: None,
                mutual: None,
                terminates: None,
                abstr: IsAbstract::ConcreteDef,
                projection: None,
                flags: FunctionFlags::default(),
                ext_lam: None,
                with: None,
                is_kan_op: None,
                inv: Default::default(),
                opaque: IsOpaque::TransparentDef,
            })),
        });
        let mark = st.undo_mark();
        st.patch_defn(d, DefnPatch::FunTerminates(Some(true)));
        let Defn::Function(f) = &st.definition(d).unwrap().the_def else {
            panic!()
        };
        assert_eq!(f.terminates, Some(true));
        st.rollback(mark);
        let Defn::Function(f) = &st.definition(d).unwrap().the_def else {
            panic!()
        };
        assert_eq!(f.terminates, None, "the staged field must be unset again");
    }

    #[test]
    fn definition_addition_rolls_back() {
        let mut st = TCState::new();
        let ty = a_type(&mut st);
        let ty = st.terms.promote_ty(ty);
        let q = QNameId(5);
        let mark = st.undo_mark();
        let _ = st.add_definition(Definition {
            name: q,
            ty,
            modality: agda_syntax::common::default_modality(),
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: MutualId(0),
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: FxHashSet::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            blocked: Blocker::always(),
            language: Language::WithoutK,
            the_def: Defn::Axiom {
                constr_transp: false,
            },
        });
        assert!(st.def_id(q).is_some());
        st.rollback(mark);
        assert!(
            st.def_id(q).is_none(),
            "a definition added inside a failed mutual block must not survive"
        );
    }

    fn note(m: &'static str) -> TCWarning {
        TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            name: "TestFixture",
            range: RangeId::NONE,
            message: m.into(),
            context: None,
        }
    }

    /// **A warning is a claim, so a discarded computation must not leave one.**
    ///
    /// This used to be asserted by a test that never rolled back — it took the
    /// warnings since a mark and put them straight back, which passes whatever
    /// [`TCState::rollback`] does.  The property that actually matters, now
    /// that `agda-cli`'s `crate::warnings::on_success` prints this sink, is
    /// the one below: a warning raised inside a branch that is rolled back is
    /// **gone**.  `instance_arguments::filter_resetting_state` rolls back
    /// around every candidate it rejects, so without this a rejected instance
    /// candidate would print a warning about work the accepted one never did.
    #[test]
    fn a_rolled_back_branch_leaves_no_warning() {
        let mut st = TCState::new();
        st.warn(note("before"));
        let mark = st.undo_mark();
        st.warn(note("inside the branch"));
        assert_eq!(st.warnings().len(), 2);
        st.rollback(mark);
        assert_eq!(
            st.warnings().len(),
            1,
            "a warning from a rolled-back branch is a claim about work that was undone"
        );
        assert_eq!(&*st.warnings()[0].message, "before");
    }

    /// `localTCStateSavingWarnings`: the *opt-in* opposite of the above.
    ///
    /// The two must not be the same function — see
    /// [`crate::monad::base::try_speculative_keeping_warnings`].  This pins the
    /// difference from the state side: the same rollback that drops the
    /// warning above keeps it when the caller detaches and reapplies.
    #[test]
    fn warnings_survive_a_rollback_when_asked_to() {
        let mut st = TCState::new();
        let mark = st.undo_mark();
        let before = st.warning_count();
        st.warn(note("noticed something"));
        let kept = st.take_warnings_since(before);
        assert_eq!(kept.len(), 1);
        st.rollback(mark);
        assert!(st.warnings().is_empty());
        st.reapply_warnings(kept);
        assert_eq!(st.warnings().len(), 1);
    }

    /// `addSection'`'s three cases: a fresh section is inserted, an identical
    /// one is the benign "redundantly adding existing section"
    /// (`test/Succeed/Issue1701II.agda`), and a *different* one is upstream's
    /// `__IMPOSSIBLE__`.
    #[test]
    fn a_section_is_added_once_and_never_overwritten() {
        let mut st = TCState::new();
        let m = st.side.intern_module(ModuleName::none());
        let tel = Telescope::empty();

        assert!(st.get_section(m).is_none(), "no section before it is added");
        assert_eq!(st.add_section(m, tel.clone(), CheckpointId::ROOT), Ok(true));
        assert_eq!(st.section_count(), 1);
        // Idempotent: same telescope, no second entry and nothing journaled.
        assert_eq!(st.add_section(m, tel, CheckpointId::ROOT), Ok(false));
        assert_eq!(st.section_count(), 1);

        // A different telescope is the `__IMPOSSIBLE__` case.
        let d = {
            let l = st.terms.closed_level(Tier::Persistent, 0);
            let s = st
                .terms
                .univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
            let value = st.terms.sort_term(Tier::Persistent, s);
            let info = st.terms.intern_arg_info(agda_syntax::common::default_arg_info());
            st.terms.alloc_dom(
                Tier::Persistent,
                crate::syntax_internal::Dom {
                    info,
                    name: crate::syntax_internal::NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(s),
                    value,
                },
            )
        };
        let mut other = Telescope::empty();
        other.extend(agda_utils::intern("A"), d);
        assert_eq!(st.add_section(m, other, CheckpointId::ROOT), Err(()));
    }

    /// The section table is journaled: a rolled-back speculative branch must
    /// not leave a section behind, or the *next* attempt at the same module
    /// hits the "overwriting existing section" error.
    #[test]
    fn a_section_added_in_a_rolled_back_branch_is_undone() {
        let mut st = TCState::new();
        let m = st.side.intern_module(ModuleName::none());
        let mark = st.undo_mark();
        assert_eq!(
            st.add_section(m, Telescope::empty(), CheckpointId::ROOT),
            Ok(true)
        );
        assert_eq!(st.section_count(), 1);
        st.rollback(mark);
        assert_eq!(st.section_count(), 0, "the section must not survive");
        assert!(st.get_section(m).is_none());
    }

    #[test]
    fn sort_ids_are_not_confused_with_term_ids() {
        // A regression guard: `Type` is a pair of two *different* handle types,
        // so a transposition is a compile error, not a wrong term.
        let mut st = TCState::new();
        let ty = a_type(&mut st);
        let _: SortId = ty.sort;
        let _: TermId = ty.term;
    }

    /// Mimer's branch switching: an eta-expand listener registered in one
    /// branch is gone after rolling back to the fork, absent while a sibling
    /// branch (which registers and then takes others) is active, and back,
    /// exactly, once the first branch's records are re-done.
    #[test]
    fn redo_restores_eta_listeners_across_branches() {
        let mut st = TCState::new();
        let m = |i: u64| MetaId::new(i, ModuleNameHash::NONE);
        let (x, y) = (m(0), m(1));
        let listeners =
            |st: &TCState, k: MetaId| st.metas.eta_listeners.get(&k).cloned().unwrap_or_default();
        let root = st.undo_mark();
        // A listener on `y` from before the fork.
        st.listen_eta_expand(y, m(9));

        // Branch A: two listeners on `x` (a set: the repeat is a no-op), and
        // `y`'s taken.
        let mark_a = st.undo_mark();
        st.listen_eta_expand(x, m(2));
        st.listen_eta_expand(x, m(3));
        st.listen_eta_expand(x, m(2));
        assert_eq!(st.take_eta_listeners(y), vec![m(9)]);
        let recs_a = st.redo_since(&mark_a).expect("listener records are re-doable");
        let a_x = listeners(&st, x);
        let a_y = listeners(&st, y);
        assert_eq!(a_x, vec![m(2), m(3)]);
        assert!(a_y.is_empty());
        st.rollback(mark_a);
        assert!(listeners(&st, x).is_empty());
        assert_eq!(listeners(&st, y), vec![m(9)]);

        // Branch B, a sibling: another listener on `x`, taken; one more on `y`.
        let mark_b = st.undo_mark();
        st.listen_eta_expand(x, m(4));
        assert_eq!(st.take_eta_listeners(x), vec![m(4)]);
        st.listen_eta_expand(y, m(5));
        assert_eq!(listeners(&st, y), vec![m(9), m(5)]);
        st.rollback(mark_b);

        // Back to A: re-done, the lists are exactly A's.
        let mark_a2 = st.undo_mark();
        for r in &recs_a {
            st.apply_redo(r);
        }
        assert_eq!(listeners(&st, x), a_x);
        assert_eq!(listeners(&st, y), a_y);
        // And the re-done segment rolls back like the original.
        st.rollback(mark_a2);
        assert!(listeners(&st, x).is_empty());
        assert_eq!(listeners(&st, y), vec![m(9)]);
        st.rollback(root);
    }
}

//! `TCState`, the undo journal, and the journaled accessors.
//!
//! `docs/TYPECHECKER-DESIGN.md` §2.3 (backtracking), §3.1 (the meta store),
//! §3.3 (the constraint queue and wake-up index), §1.10 (`Signature`).
//!
//! # The load-bearing decision
//!
//! **The fields of [`TCState`] are private; the accessors are the API.**  §8
//! ranks "the journal is bypassed" as risk 3:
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
//! §2.3's table, reproduced because it is the justification:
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
    Closure, Frozen, Judgement, MetaInstantiation, MetaVariable, ModuleId, RangeId, ScopeId,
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
/// Taking one is O(1).  §2.3 calls this a "`Checkpoint`"; it is renamed here
/// because Agda already has a completely unrelated `CheckpointId` (see
/// [`crate::monad::context`]) and conflating them is a live hazard.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct UndoMark {
    journal: u32,
    /// Recorded for diagnostics and for [`TCState::reclaim_scratch`], **not**
    /// rolled back.  §2.5 requires the arena to survive a rollback so that
    /// term ids inside an error stay readable.
    scratch: crate::syntax_internal::ScratchMark,
    metas: u32,
    constraints: u32,
    defs: u32,
    warnings: u32,
}

/// One reversible mutation.
///
/// §2.3 lists exactly what must be journaled; this enum is that list.  Keep it
/// small: it is pushed on every backtrackable write.
#[derive(Clone, Debug)]
pub enum Undo {
    /// A meta was created: pop it.
    MetaCreated,
    /// Restore a meta's previous instantiation.  Also used for the path
    /// compression of §3.2, which is semantically neutral *except* under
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
    ConstraintTaken(ConstraintId),
    /// `stealConstraints` retagged a constraint with an extra problem.
    ConstraintStolen(ConstraintId, ProblemId),
    /// A definition was appended to the signature.  The second field is the
    /// [`DefId`] `by_name` was pointing at *before*, which is `Some` exactly
    /// when the name is being re-registered — `checkDataDef` promoting a
    /// `DataOrRecSig` to a `Datatype`, say.  Rolling back by *removing* the
    /// `by_name` entry would delete the signature the earlier pass put there;
    /// the previous binding has to be restored instead.
    DefAdded(DefId, Option<DefId>),
    /// A later-filled `Defn` field.
    DefField(DefId, Box<DefnPatch>),
    InstanceAdded(QNameId, DefId),
    InteractionPoint(InteractionId, Box<InteractionPointPatch>),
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
}

/// The `stPostFresh*` counters.  All seven are journaled (§2.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Counter {
    Meta,
    Problem,
    Checkpoint,
    Mutual,
    Interaction,
    Name,
    OpaqueBlock,
}

/// A staged `Defn` field being filled in by a later pass.
///
/// §2.4 item 1: `funCompiled`, `funMutual`, `funTerminates`, `dataMutual`,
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
    DataMutual(Option<Box<[QNameId]>>),
    /// `recMutual`.
    RecMutual(Option<Box<[QNameId]>>),
    /// `positivity_checked` on a `Datatype` or a `Record`: `true` only where
    /// `decide_positivity` returned `StrictlyPositive`, i.e. actually decided.
    PositivityChecked(bool),
    /// `funInline`, written by `checkPragma`'s `markInline` (`Rules/Decl.hs:845`).
    FunInline(bool),
    /// `conInline`, written by `checkPragma`'s `InlinePragma` arm for a
    /// constructor of a record that allows copattern matching (`Rules/Decl.hs:846`).
    ConInline(bool),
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
    /// `defBlocked`, and the other `Definition`-level fields; one variant per
    /// field as they are needed.
    DefBlocked(Blocker),
    /// `defArgOccurrences`, written by `setArgOccurrences` at the end of
    /// `checkStrictlyPositive`.
    DefArgOccurrences(Vec<Occurrence>),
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
/// §3.2 asks for it to be ported exactly.  A solution is **not** a closed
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
    /// Postponed type-checking problems (§3.6), likewise.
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
    problems: Vec<(
        Closure<TypeCheckingProblem>,
        Option<std::rc::Rc<crate::rules::VarStack>>,
    )>,
    /// `stPreImportedMetaStore`: metas read out of an interface.
    remote: FxHashMap<MetaId, RemoteMetaVariable>,
    /// The permutation and name suggestion that most metas do not have.
    aux: Vec<MetaAux>,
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
/// §3.6 and §8 risk 6.  Upstream's constructors carry Haskell continuations:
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
/// # Where §3.6 was wrong
///
/// §3.6 predicted the continuation enum would be
/// `{ Return, CoerceTo(Type), ApplyTo(Term), ConstructorAt { con, data_ty } }`.
/// It is not.  The two call sites that actually build a `CheckArgs`
/// continuation — `Rules/Application.hs`'s `checkHeadApplication.defaultResult'`
/// (line 438) and `inferApplication` (line 275) — both capture the **head
/// function** `Elims -> Term` that `inferHead` returns.  That is a *function*,
/// not a term: a constructor head drops its parameters and a projection head
/// drops and re-orders them, so a `Persistent<TermId>` cannot express it.  The
/// head function therefore needs its own defunctionalisation, [`HeadApp`], and
/// once it has one the continuation collapses to two variants that differ only
/// in whether the result is coerced.  §3.6's `CoerceTo` and `ConstructorAt` do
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
    /// `CheckProjAppToKnownPrincipalArg`.  Not ported; see [`crate::rules`].
    CheckProjAppToKnownPrincipalArg {
        expr: ExprRef,
        ty: Persistent<Type>,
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
    /// `DoQuoteTerm cmp et t`.  Not ported; reflection is not in this wave.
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
    /// being checked, which is already here as `expr`/`args`/`ty`.  Not ported.
    DisambiguateConstructor {
        candidates: Box<[QNameId]>,
        expr: ExprRef,
        args: ArgsRef,
        ty: Persistent<Type>,
    },
}

/// The head function `Elims -> Term` that `inferHead` returns, as data.
///
/// This is the piece §3.6 missed; see [`TypeCheckingProblem`].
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
/// [`TypeCheckingProblem`] for why §3.6's four-variant guess does not match.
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
/// §3.6 left this as "an opaque index" with an *interface request* attached:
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
        candidates: Option<Box<[QNameId]>>,
    },
    /// `IsEmpty`.
    IsEmpty(Persistent<Type>),
    /// `CheckFunDef`.
    CheckFunDef(QNameId),
    /// `HasBiggerSort`.
    HasBiggerSort(Persistent<TermId>),
    /// `HasPTSRule (Dom Type) (Abs Sort)` (`Monad/Base.hs:1695`), filed by
    /// `conversion::sorts::has_pts_rule`'s `postpone` and solved by re-running
    /// it.
    ///
    /// # Deviation from the Haskell original: the payload is one `PiSort`
    ///
    /// Upstream's two fields are exactly the three components of a `PiSort`:
    /// `PiSort (Dom Term) Sort (Abs Sort)` holds the domain term, the domain
    /// *sort* — upstream's `getSort a`, the `El` annotation on `Dom Type` —
    /// and the codomain abstraction.  So a single stuck `PiSort`, wrapped in a
    /// `Term::Sort` node for the [`Persistent`] marker the way
    /// [`Constraint::HasBiggerSort`] is, is a lossless encoding of the pair,
    /// and it is the sort `has_pts_rule` built anyway.  `solve_constraint`
    /// destructures it back into the three arguments.
    HasPTSRule(Persistent<TermId>),
    /// `CheckMetaInst`.
    CheckMetaInst(MetaId),
    /// `UnquoteTactic`.
    UnquoteTactic(Persistent<TermId>),
}

/// `ProblemConstraint`.
#[derive(Clone, PartialEq, Debug)]
pub struct ProblemConstraint {
    /// `constraintProblems`.
    pub problems: SmallVec<[ProblemId; 2]>,
    /// `constraintUnblocker`.
    pub unblocker: Blocker,
    /// `theConstraint`, with the closure reduced to handles (§1.8 item 1).
    pub constraint: Closure<Constraint>,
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
/// `by_meta[x]`.  This also subsumes `mvListeners` entirely (§3.3): upstream's
/// `EtaExpand m` becomes an index entry and `CheckConstraint` becomes an
/// ordinary constraint blocked on the meta.
#[derive(Default)]
pub struct Constraints {
    arena: Vec<ProblemConstraint>,
    awake: std::collections::VecDeque<ConstraintId>,
    /// Membership of the sleeping set, for the rare full scan.
    sleeping: Vec<u64>,
    by_meta: Vec<SmallVec<[ConstraintId; 2]>>,
    by_problem: FxHashMap<ProblemId, SmallVec<[ConstraintId; 2]>>,
    by_def: FxHashMap<QNameId, SmallVec<[ConstraintId; 2]>>,
}

/* -------------------------------------------------------------------------- */
/* Compiled clauses                                                           */
/* -------------------------------------------------------------------------- */

dense_handle! {
    /// A node in the compiled-clause arena.
    ///
    /// # Interface note
    ///
    /// The tree itself (`CompiledClauses`, `Branches`, `CCDone` — §4.3) is
    /// being ported in the sibling `compiled_clause` module, so only the
    /// handle lives here: a `Defn` refers to its case tree by id, and nothing
    /// in the monad needs to look inside.  The arena the handle indexes is a
    /// field of [`Signature`], because §4.3 wants a definition's whole case
    /// tree contiguous.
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
///   knot-tying, it is Haskell's default (§2.4).
/// * Terms are `Persistent<_>`, so a scratch id here is a type error.
/// * The dialect-specific fields are behind `cfg`, per §7: "Design
///   `Definition`/`Defn` so those fields can vanish."  With `rewriting` off,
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
    /// Not dialect-gated: PORTING.md rule 1 forbids a `#[cfg]` on a struct
    /// field, and Mikan keeps the field at [`default_modality`] because
    /// [`DialectPolicy::modalities`](crate::dialect::DialectPolicy) is off, not
    /// because the field is absent.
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
    /// field is dialect-gated: PORTING.md forbids a `#[cfg]` on a struct field,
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
    /// `defInstance`.
    pub instance: Option<QNameId>,
    /// `defCopy`.
    pub copy: bool,
    /// `defMatchable`: the names whose rewrite rules match on this one.
    ///
    /// A `Set` per definition.  §7 says it "is worth dropping when rewriting
    /// is off", and with the feature off this field does not exist.
    pub matchable: FxHashSet<QNameId>,
    /// `defNoCompilation`.
    pub no_compilation: bool,
    /// `defInjective`.
    pub injective: bool,
    /// `defCopatternLHS`.
    pub copattern_lhs: bool,
    /// `defBlocked`.
    pub blocked: Blocker,
    /// `defLanguage`: which language the definition was checked in.  Removed in
    /// the Mikan dialect (§7).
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

#[derive(Clone, Debug)]
pub struct FunctionData {
    pub clauses: Box<[Clause]>,
    /// `funCompiled`: `None` until `CompiledClause/Compile.hs` has run.
    pub compiled: Option<CCId>,
    /// `funSplitTree`.
    pub split_tree: Option<CCId>,
    /// `funTreeless`: a Mikan removal (§7).
    pub treeless: Option<CCId>,
    /// `funMutual`: `None` until the termination checker has run.
    pub mutual: Option<Box<[QNameId]>>,
    /// `funTerminates`: `None` until the termination checker has run.
    pub terminates: Option<bool>,
    pub abstr: IsAbstract,
    pub projection: Option<Box<Projection>>,
    pub flags: FunctionFlags,
    /// `funExtLam`.
    pub ext_lam: Option<(u32, u32)>,
    /// `funWith`.
    pub with: Option<QNameId>,
    /// `funIsKanOp`.
    pub is_kan_op: Option<QNameId>,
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
    pub comp: Option<(QNameId, QNameId)>,
    /// `conProj`.
    pub proj: Option<Box<[QNameId]>>,
    /// `conForced`.
    pub forced: Box<[IsForced]>,
    /// `conErased`: removed in the Mikan dialect (§7).
    pub erased: Option<Box<[bool]>>,
    /// `conErasure`: removed in the Mikan dialect (§7).
    pub erasure: bool,
}

#[derive(Clone, Debug)]
pub struct PrimitiveData {
    pub abstr: IsAbstract,
    pub name: Symbol,
    pub clauses: Box<[Clause]>,
    pub inv: Option<CCId>,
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
/// `FunStatic` is a Mikan removal (§7), so the bit is only defined with the
/// `backends` feature; the accessor vanishes with it.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct FunctionFlags(pub u16);

impl FunctionFlags {
    pub const ABSTRACT: u16 = 1;
    pub const INLINE: u16 = 2;
    pub const MACRO: u16 = 4;
    pub const FIRST_ORDER: u16 = 8;
    pub const ERASURE: u16 = 16;
    /// `funStatic`: removed in the Mikan dialect.
    pub const STATIC: u16 = 32;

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
    pub orig: Option<QNameId>,
    pub from_type: QNameId,
    pub index: u32,
}

/// `Polarity`.
///
/// Inferred by `TypeChecking::Polarity`, which Mikan deletes; the type and the
/// `Definition::polarity` field are part of the union, and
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
/// Mikan has only `--cubical`, so the field always holds the same value there;
/// see [`DialectPolicy::language_modes`](crate::dialect::DialectPolicy).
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
/// §1.10.  Not a `HashMap<QName, Definition>` of owned records: a dense `Vec`
/// of slots, so that a definition read out of an interface image can stay
/// undecoded until something touches it.  A module that imports Cubical and
/// uses forty definitions from it should pay for forty definitions, not for
/// Cubical.
#[derive(Default)]
pub struct Signature {
    defs: Vec<DefSlot>,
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
    /// `sigInstances`.
    instances: FxHashMap<QNameId, SmallVec<[DefId; 2]>>,
    /// The compiled-clause arena, per signature so that a definition's whole
    /// case tree is contiguous (§4.3).
    /// The compiled-clause arena, per signature so that a definition's whole
    /// case tree is contiguous (§4.3).
    ///
    /// Typed as the `compiled_clause` module's tree once that lands; until
    /// then the slot count is tracked so [`CCId`]s can be handed out and the
    /// §6.2 counters are complete.
    cc_len: u32,
    /// **Added by the Wave-2 evaluator.**  The case trees themselves.
    ///
    /// §4.3 says "trees live in a per-signature arena addressed by
    /// `CCId(u32)`, so a definition's whole case tree is contiguous".  The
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
/// version.  §1.10: "do not design the serialiser in a way that forecloses
/// it", which is why the undecoded case exists in the type from the start even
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

#[derive(Clone, PartialEq, Debug)]
pub struct RewriteRule {
    pub name: QNameId,
    pub tel: Telescope,
    pub head: QNameId,
    pub rhs: Persistent<TermId>,
    pub ty: Persistent<Type>,
}

/* -------------------------------------------------------------------------- */
/* TCState                                                                    */
/* -------------------------------------------------------------------------- */

/// A type-checker warning.
///
/// Monotone for the whole run, and rolled back with the state: `UndoMark`
/// records the warning count and [`TCState::rollback`] truncates to it, which
/// is what keeps a discarded computation from leaving a claim behind.  §2.3's
/// "restored-then-reapplied" is the deliberate exception,
/// [`crate::monad::base::try_speculative_keeping_warnings`].
///
/// # A sentence that used to stand here and was false
///
/// "Monotone within a declaration, cleared between them."  Nothing cleared
/// them: `TCState::clear_per_declaration` existed, said it was §1.8 item 7,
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
}

/// The cold side tables: ranges, module names, scopes.
///
/// # Deviation from the Haskell original
///
/// This is what makes §1.8 item 1 work.  A [`Closure`] upstream holds a whole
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
}

impl SideTables {
    #[must_use]
    pub fn new() -> SideTables {
        SideTables {
            ranges: vec![Range::default()],
            modules: Vec::new(),
            module_ids: FxHashMap::default(),
        }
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

    #[inline]
    #[must_use]
    pub fn range(&self, id: RangeId) -> &Range {
        &self.ranges[id.0 as usize]
    }

    /// A §6.2 counter.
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

/// The mutable half of `TCM`.
///
/// **All fields are private.**  See the module documentation: the accessors
/// are the API, and that is what stops the journal from being bypassed.
pub struct TCState {
    /* -- monotone: not journaled (§2.3) -------------------------------- */
    /// The term arena.  Rolling back a mark leaves dead nodes behind; that is
    /// fine and is *required* by §2.5, so that term ids inside an error stay
    /// readable after the rollback that discarded the computation.
    pub terms: Terms,
    /// The cold side tables a [`Closure`] refers to by handle: ranges, module
    /// names and scopes.
    ///
    /// Monotone and not journaled (§2.3 lists the intern tables as monotone);
    /// a rolled-back branch leaves an unreferenced entry, which is the same
    /// trade the term arena makes.  The `QName` and `MetaId` tables live in
    /// [`Terms`], because the nodes refer to them.
    pub side: SideTables,
    /// Interned contexts, for [`Closure`]s.  Append-only.
    pub contexts: ContextTable,
    /// The context checkpoint tree.  Append-only; see
    /// [`crate::monad::context::Checkpoints`].
    pub checkpoints: Checkpoints,
    /// **Added by Wave 4.**  The abstract expressions a postponed
    /// [`TypeCheckingProblem`] refers to by [`ExprRef`]/[`ArgsRef`].
    ///
    /// Monotone and deliberately *not* journaled, like the intern tables above:
    /// a postponed problem lives inside a metavariable and must survive any
    /// rollback that does not also discard the metavariable, so the handles must
    /// never be invalidated.  See [`ExprRef`].
    pub exprs: crate::rules::ExprArena,

    /* -- backtrackable: journaled -------------------------------------- */
    metas: MetaStore,
    constraints: Constraints,
    signature: Signature,
    mutual_blocks: Vec<FxHashSet<QNameId>>,
    interaction_points: Vec<InteractionPoint>,
    /// `stPostPendingInstances`.  **Inert today: nothing calls
    /// [`TCState::add_pending_instance`] and nothing calls
    /// [`TCState::pending_instances`].**
    ///
    /// Upstream fills it from `addTypedInstance'` when the instance's head
    /// type is not yet known, and drains it in `resolveInstanceHead` /
    /// `ResolveInstanceHead`.  Neither half is ported;
    /// `instance_arguments::add_typed_instance` refuses
    /// `OutputTypeName::NotYetKnown` with `NotImplemented` instead, so an
    /// instance that would have landed here stops the run rather than being
    /// silently dropped.  That refusal is the only thing making an empty set
    /// safe.
    ///
    /// Wiring the writer without the drainer would turn that refusal into a
    /// *lost instance*, which is a wrong reject at best; wiring the drainer
    /// without `ResolveInstanceHead`'s constraint would search too early.
    /// Land both, and delete the refusal in the same commit.
    pending_instances: FxHashSet<QNameId>,
    flags: FxHashMap<StateFlagKey, bool>,
    fresh: [u32; 7],

    /* -- the journal --------------------------------------------------- */
    journal: Vec<Undo>,
    /// How many marks are live.  Journaling is skipped when this is zero,
    /// which is the common case at the top level (§2.3).
    journal_depth: u32,

    /* -- reporting ----------------------------------------------------- */
    warnings: Vec<TCWarning>,
    depth_limit: u32,

    /// **Added by the Wave-2 evaluator.**  §4.6's `meta_generation`: bumped on
    /// every meta assignment and on every signature change, so that the
    /// reduction and conversion caches can treat a stale entry as a miss.
    ///
    /// Deliberately *not* journaled and deliberately monotone: rolling back a
    /// meta assignment must also invalidate, and a counter that only ever goes
    /// up gets that for free (the rollback bumps it again).
    reduce_generation: u64,
    /// **Added by the Wave-2 evaluator.**  §4.6's whnf memo table.  Derived
    /// data: never journaled, dropped wholesale when the generation moves.
    reduce_cache: crate::reduce::ReduceCache,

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

    /// The Agda/Mikan semantic forks, as ~20 named switches.
    ///
    /// PORTING.md rule 2 for dialect support: "a plain struct of ~20 named
    /// behavioural switches, one per semantic fork, built once and threaded
    /// through the type-checker state.  Greppable and testable.  Explicitly
    /// *not* scattered `if dialect == Mikan` tests."  This is that struct's
    /// home.  It is `Copy` and read-only after construction.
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
    /// `defGeneralizedParams` as *abstract name ids*: for a `data`/`record`
    /// signature that generalised, the binder each leading parameter stands
    /// for (`None` for a generalised meta with no source name).  The
    /// `Definition`'s own field keeps only the printable names; the ids are
    /// what `bindGeneralizedParameters` needs to put the definition's
    /// parameters back in scope under the names the scope checker bound.  Only
    /// ever read between a signature and its definition in the same module, so
    /// it is not serialised.
    pub generalized_param_ids: FxHashMap<QNameId, Vec<Option<agda_syntax::abstract_syntax::name::NameId>>>,
}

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
            exprs: crate::rules::ExprArena::new(),
            metas: MetaStore::default(),
            constraints: Constraints::default(),
            signature: Signature::default(),
            mutual_blocks: Vec::new(),
            interaction_points: Vec::new(),
            pending_instances: FxHashSet::default(),
            flags: FxHashMap::default(),
            fresh: [0; 7],
            journal: Vec::new(),
            journal_depth: 0,
            warnings: Vec::new(),
            // Deep enough for any real development, shallow enough to be
            // nowhere near the 8 MB default thread stack.  §6.1 item 3.
            depth_limit: 4096,
            reduce_generation: 0,
            reduce_cache: crate::reduce::ReduceCache::default(),
            builtins: crate::monad::builtin::BuiltinThings::new(),
            cubical: CubicalNames::default(),
            policy: DialectPolicy::agda(),
            pragma_options: PragmaOptions::default(),
            generalized_param_ids: FxHashMap::default(),
        }
    }

    /* -- reclaiming the scratch tier ------------------------------------- */

    /// Reclaim the scratch tier back to `mark` at a declaration boundary, if
    /// that is safe; `meta_lo` is the meta count when `mark` was taken.
    ///
    /// This is the reset point [`Terms::scratch_mark`]'s documentation asks for
    /// ("after a clause is checked, after a top-level problem completes") and
    /// which nothing took: without it every intermediate term of a whole
    /// module stayed allocated, which put `Cubical.Foundations.Prelude` at
    /// 1.2 GB against `agda`'s 130 MB.
    ///
    /// It declines — returning `false` and leaving everything as it is —
    /// unless nothing allocated since `mark` can still be reached:
    ///
    /// * no undo mark is live (the journal records scratch marks, and they
    ///   are released in stack order);
    /// * no constraint is live (a postponed problem refers to its terms);
    /// * every meta created since `mark` is instantiated.  Its solution is
    ///   already [`Persistent`]; its *type* is promoted here, because a
    ///   `MetaV` in a persistent term can still have its type read.
    ///
    /// Everything else that outlives a declaration is [`Persistent`] by
    /// construction (§1.5), and every reduction and conversion cache is keyed
    /// by term ids that a truncation lets later allocations reuse, so the
    /// cache generation is bumped.  `--features arena-paranoia` checks the
    /// claim dynamically: a stale handle reads a dead slot and panics.
    pub fn reclaim_scratch_at_boundary(&mut self, mark: crate::syntax_internal::ScratchMark, meta_lo: usize) -> bool {
        if self.journal_depth != 0 {
            return false;
        }
        if self.live_constraints().next().is_some() {
            return false;
        }
        let hi = self.metas.local.len();
        for i in meta_lo..hi {
            if !matches!(self.metas.local[i].instantiation, MetaInstantiation::InstV(_)) {
                return false;
            }
        }
        for i in meta_lo..hi {
            let j = match &self.metas.local[i].judgement {
                Judgement::HasType { cmp, ty } => Judgement::HasType {
                    cmp: *cmp,
                    ty: self.terms.promote_teletype(ty),
                },
                Judgement::IsSort { ty } => Judgement::IsSort {
                    ty: self.terms.promote_teletype(ty),
                },
            };
            self.metas.local[i].judgement = j;
        }
        self.terms.truncate_scratch(mark);
        self.bump_reduce_generation();
        true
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
        }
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

    /// Undo every mutation since `mark`.  O(changes since the mark).
    ///
    /// Does **not** touch the term arena: §2.5.
    pub fn rollback(&mut self, mark: UndoMark) {
        debug_assert!(self.journal_depth > 0);
        while self.journal.len() > mark.journal as usize {
            let u = self.journal.pop().expect("journal underflow");
            self.undo_one(u);
        }
        // Creations are undone by truncation, which the records above have
        // already accounted for; these are the belt-and-braces equivalents.
        self.metas.local.truncate(mark.metas as usize);
        self.constraints.arena.truncate(mark.constraints as usize);
        self.signature.defs.truncate(mark.defs as usize);
        self.warnings.truncate(mark.warnings as usize);
        self.journal_depth -= 1;
    }

    fn undo_one(&mut self, u: Undo) {
        match u {
            Undo::MetaCreated => {
                self.metas.local.pop();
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
            Undo::MetaOpen(m, was_open) => {
                bitset_set(&mut self.metas.open, meta_slot(m), was_open);
            }
            Undo::ConstraintAdded(c) => {
                // A constraint is added either awake (its blocker was already
                // `alwaysUnblock`) or asleep.  Undoing must remove it from
                // whichever queue it went into and *only* that one: popping
                // the awake queue unconditionally would discard an unrelated
                // constraint that happened to be at the back.
                if bitset_get(&self.constraints.sleeping, c.0 as usize) {
                    bitset_set(&mut self.constraints.sleeping, c.0 as usize, false);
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
            Undo::ConstraintMoved { c, from, to } => {
                self.constraints.move_queue_raw(c, to, from);
            }
            Undo::ConstraintTaken(c) => {
                // The guard is what makes this record compose with
                // `ConstraintMoved`.  A taken constraint that was then
                // *re-slept* has a `ConstraintMoved { from: Awake, to:
                // Sleeping }` record of its own, and the journal is replayed in
                // reverse, so that one has already put `c` back on the awake
                // queue by the time this record is reached.  Pushing again
                // would leave the same constraint on the queue twice.
                if !self.constraints.awake.contains(&c) {
                    self.constraints.awake.push_front(c);
                }
            }
            Undo::ConstraintIndexed(m, c) => {
                if let Some(v) = self.constraints.by_meta.get_mut(meta_slot(m)) {
                    if let Some(p) = v.iter().rposition(|x| *x == c) {
                        v.remove(p);
                    }
                }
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
            Undo::InteractionPoint(i, patch) => {
                if let Some(ip) = self.interaction_points.get_mut(i.0 as usize) {
                    ip.meta = patch.solution;
                }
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
        }
    }

    #[inline]
    fn push_undo(&mut self, u: Undo) {
        if self.journal_depth > 0 {
            self.journal.push(u);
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

    /// Are we inside a speculative computation?
    pub fn speculating(&self) -> bool {
        self.journal_depth > 0
    }

    /// Reclaim the scratch tier back to a mark.
    ///
    /// Separate from [`TCState::rollback`] on purpose.  §2.3 lists the scratch
    /// arena as reclaimed "by watermark", and §2.5 requires that a *rollback*
    /// leave the arena alone so errors stay printable.  Those are two
    /// different operations and conflating them would either leak the scratch
    /// tier or corrupt error messages.  Call this at a problem boundary, not in
    /// an error handler.
    pub fn reclaim_scratch(&mut self, mark: UndoMark) {
        self.terms.truncate_scratch(mark.scratch);
    }

    /// The dialect policy.  Read a named switch off this; never write
    /// `if dialect == Mikan`.
    #[inline]
    #[must_use]
    pub fn policy(&self) -> DialectPolicy {
        self.policy
    }

    /// Build the state for a given dialect.  The policy is set once, here,
    /// and is read-only thereafter.
    #[must_use]
    pub fn with_policy(policy: DialectPolicy) -> TCState {
        TCState {
            policy,
            ..TCState::new()
        }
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

    /// §4.6's cache generation.  A cached reduction or conversion result is
    /// valid only for the generation it was computed in.
    pub fn reduce_generation(&self) -> u64 {
        self.reduce_generation
    }

    /// §4.6's whnf memo table.
    ///
    /// Handed out as `&mut` from a method rather than as a public field so
    /// that a caller cannot hold it across a mutation of [`TCState::terms`] —
    /// which is exactly what the evaluator must not do, since a cached
    /// `TermId` is only meaningful in the persistent tier.
    pub fn reduce_cache_mut(&mut self) -> &mut crate::reduce::ReduceCache {
        &mut self.reduce_cache
    }

    /// The §6.2 counters for the reduction cache.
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
    /// §4.2's literal/constructor duality for naturals.  `Monad/Builtin.hs` is
    /// unported; this is the seam it will plug into.
    pub fn set_nat_constructors(&mut self, zero: QNameId, suc: QNameId) {
        self.reduce_cache.set_nat_constructors(zero, suc);
        self.reduce_generation += 1;
    }

    /// Invalidate every reduction and conversion cache entry.
    pub fn bump_reduce_generation(&mut self) {
        self.reduce_generation += 1;
    }

    pub fn depth_limit(&self) -> u32 {
        self.depth_limit
    }
    pub fn set_depth_limit(&mut self, n: u32) {
        self.depth_limit = n;
    }

    /* -- warnings -------------------------------------------------------- */

    pub fn warning_count(&self) -> u32 {
        self.warnings.len() as u32
    }
    pub fn warn(&mut self, w: TCWarning) {
        self.warnings.push(w);
    }
    /// Detach the warnings issued since `n`, for the
    /// restore-then-reapply dance of §2.3.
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
        self.push_undo(Undo::Fresh(c, old));
        self.fresh[i] = old + 1;
        old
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
    /// The counter is [`Counter::Name`], hence journaled: a name minted inside
    /// a speculative branch is un-minted when the branch is rolled back.
    pub fn fresh_name_like(&mut self, x: &agda_syntax::abstract_syntax::name::Name) -> agda_syntax::abstract_syntax::name::Name {
        let n = self.fresh(Counter::Name);
        let mut y = x.clone();
        y.id = agda_syntax::common::NameId::new(u64::from(n), TC_NAME_SPACE);
        y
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
    pub fn new_meta(&mut self, module: ModuleNameHash, mv: MetaVariable) -> MetaId {
        let open = mv.instantiation.is_open();
        let id = MetaId::new(self.metas.local.len() as u64, module);
        self.push_undo(Undo::MetaCreated);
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

    /// The unsolved metas, for the "unsolved metavariables" report.  A bitset
    /// scan, where upstream iterates a balanced map.
    pub fn open_metas(&self) -> impl Iterator<Item = MetaId> + '_ {
        (0..self.metas.local.len()).filter_map(move |i| {
            if bitset_get(&self.metas.open, i) {
                Some(MetaId::new(i as u64, ModuleNameHash::NONE))
            } else {
                None
            }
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
        // §4.6: every reduction cached before this point may now be wrong.
        self.reduce_generation += 1;
    }

    pub fn set_frozen(&mut self, m: MetaId, f: Frozen) {
        let old = self.metas.local[meta_slot(m)].frozen;
        if old != f {
            self.push_undo(Undo::MetaFrozen(m, old));
            self.metas.local[meta_slot(m)].frozen = f;
        }
    }

    /// `Occurs.metaCheck` promotes a meta's modality; journaled, as §2.3
    /// requires.
    pub fn set_meta_modality(&mut self, m: MetaId, md: agda_syntax::common::Modality) {
        let old = self.metas.local[meta_slot(m)].info.modality.clone();
        self.push_undo(Undo::MetaInfoModality(m, old));
        self.metas.local[meta_slot(m)].info.modality = md;
    }

    /// `mvTwin`: set by `blockTermOnProblem`; journaled.
    pub fn set_meta_twin(&mut self, m: MetaId, twin: Option<MetaId>) {
        let old = self.metas.local[meta_slot(m)].twin;
        self.push_undo(Undo::MetaTwin(m, old));
        self.metas.local[meta_slot(m)].twin = twin;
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
    ) -> ProblemClosureId {
        self.metas.problems.push((c, vars));
        ProblemClosureId((self.metas.problems.len() - 1) as u32)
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

    /// `addConstraint`: park a constraint on its blocker.
    ///
    /// Upstream's precondition — the blocker must have been `updateBlocker`ed
    /// first, and `addConstraintTCM` hits `__IMPOSSIBLE__` if any blocking meta
    /// is already instantiated — is preserved as a `debug_assert!`, as §3.3
    /// asks.
    pub fn add_constraint(&mut self, pc: ProblemConstraint) -> ConstraintId {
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
        // is the quadratic `is_problem_solved` §3.3 is trying to avoid.
        for p in problems {
            let v = self.constraints.by_problem.entry(p).or_default();
            if !v.contains(&id) {
                v.push(id);
                self.push_undo(Undo::ConstraintStolen(id, p));
            }
        }
        if blocker.is_always() {
            self.constraints.awake.push_back(id);
        } else {
            bitset_set(&mut self.constraints.sleeping, id.0 as usize, true);
            self.index_constraint(id, &blocker);
        }
        id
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
    /// **This is the §3.3 win.**  Upstream scans every sleeping constraint on
    /// every meta assignment; this visits `by_meta[x]` only.  For each, the
    /// residual blocker is recomputed with `unblock_meta` (upstream's
    /// `unblockMeta`: substitute `alwaysUnblock` for `x`, then renormalise);
    /// if it collapses, the constraint moves to the awake queue, otherwise the
    /// *simplified* blocker is stored — which is what keeps `UnblockOnAll` sets
    /// shrinking, exactly as upstream's `DontWakeUp (Just u')` does.
    pub fn wake_constraints_on_meta(&mut self, x: MetaId) -> Vec<ConstraintId> {
        let i = meta_slot(x);
        let cs: Vec<ConstraintId> = match self.constraints.by_meta.get(i) {
            Some(v) => v.clone().into_vec(),
            None => return Vec::new(),
        };
        let mut woken = Vec::new();
        for c in cs {
            if !bitset_get(&self.constraints.sleeping, c.0 as usize) {
                continue;
            }
            let old = self.constraints.arena[c.0 as usize].unblocker.clone();
            match crate::syntax_internal::wake_if_blocked_on_meta(x, &old) {
                WakeUp::WakeUp => {
                    self.push_undo(Undo::ConstraintMoved {
                        c,
                        from: Queue::Sleeping,
                        to: Queue::Awake,
                    });
                    self.constraints
                        .move_queue_raw(c, Queue::Sleeping, Queue::Awake);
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
        woken
    }

    /// `takeAwakeConstraint`.  Journaled — see [`Undo::ConstraintTaken`] for
    /// the wrong accept that not journaling it makes reachable.
    pub fn take_awake_constraint(&mut self) -> Option<ConstraintId> {
        let c = self.constraints.awake.pop_front()?;
        self.push_undo(Undo::ConstraintTaken(c));
        Some(c)
    }

    /// `wakeConstraints (wakeUpWhen_ p)`: move every *sleeping* constraint
    /// satisfying `p` onto the awake queue, **whatever it is blocked on**.
    ///
    /// The "whatever it is blocked on" is the point, and it is why this cannot
    /// be expressed with [`TCState::wake_constraints_on_meta`]: upstream's
    /// `wakeupInstanceConstraints` wakes instance constraints that are parked
    /// on `neverUnblock`, which by construction no meta can ever unblock.
    /// Postponed instance search is exactly that — see
    /// `EnvFlags::postpone_instance_search` — so without a predicate wake there
    /// is no way to get a held instance goal running again.
    ///
    /// Journaled, so a speculative branch that flushes instance constraints
    /// and is then rolled back leaves the queues as it found them.
    pub fn wake_constraints_where(
        &mut self,
        p: impl Fn(&Constraint) -> bool,
    ) -> Vec<ConstraintId> {
        let mut woken = Vec::new();
        for i in 0..self.constraints.arena.len() {
            if !bitset_get(&self.constraints.sleeping, i) {
                continue;
            }
            if !p(&self.constraints.arena[i].constraint.value) {
                continue;
            }
            let c = ConstraintId(i as u32);
            self.push_undo(Undo::ConstraintMoved {
                c,
                from: Queue::Sleeping,
                to: Queue::Awake,
            });
            self.constraints
                .move_queue_raw(c, Queue::Sleeping, Queue::Awake);
            woken.push(c);
        }
        woken
    }

    pub fn constraint(&self, c: ConstraintId) -> &ProblemConstraint {
        &self.constraints.arena[c.0 as usize]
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
    /// this is that test over the whole arena.
    pub fn live_constraints(&self) -> impl Iterator<Item = ConstraintId> + '_ {
        (0..self.constraints.arena.len()).filter_map(move |i| {
            let c = ConstraintId(i as u32);
            self.constraint_is_live(c).then_some(c)
        })
    }

    pub fn sleeping_constraints(&self) -> impl Iterator<Item = ConstraintId> + '_ {
        (0..self.constraints.arena.len()).filter_map(move |i| {
            if bitset_get(&self.constraints.sleeping, i) {
                Some(ConstraintId(i as u32))
            } else {
                None
            }
        })
    }

    /// Is constraint `c` still live — i.e. awake or sleeping rather than
    /// already taken off the queue and solved?
    ///
    /// A constraint is never removed from the arena (ids must stay stable for
    /// the wake-up index), so "solved" is "in neither queue".
    #[must_use]
    pub fn constraint_is_live(&self, c: ConstraintId) -> bool {
        // The bounds check matters: the wake-up index is not cleaned on
        // rollback (the arena is truncated instead), so a stale id can outlive
        // its constraint.
        (c.0 as usize) < self.constraints.arena.len()
            && (bitset_get(&self.constraints.sleeping, c.0 as usize)
                || self.constraints.awake.contains(&c))
    }

    /// How many constraints have ever been added (live or not).  Diagnostic.
    #[must_use]
    pub fn constraint_arena_len(&self) -> usize {
        self.constraints.arena.len()
    }

    /// `getConstraintsForProblem`: the live constraints tagged with `pid`.
    ///
    /// Upstream filters the whole list; the `by_problem` index of §3.3 makes
    /// this proportional to the answer.
    #[must_use]
    ///
    /// **Membership only.**  `by_problem` also indexes constraints whose
    /// *blocker* mentions `pid` (see [`Self::add_constraint`]), and those do
    /// not belong to the problem: `blockTermOnProblem`'s `UnBlock x` waits on
    /// `pid`, and counting it as one of `pid`'s constraints made `pid`
    /// unsolvable for as long as the `UnBlock` waited -- a deadlock that left
    /// `f : A ≃ B → …; g f = comp f` unsolved whenever `_≃_` unfolds to a
    /// level-polymorphic type (`Cubical.Foundations.Equiv`'s `compEquiv-assoc`
    /// and every generalised signature like it).
    pub fn constraints_for_problem(&self, pid: ProblemId) -> Vec<ConstraintId> {
        match self.constraints.by_problem.get(&pid) {
            None => Vec::new(),
            Some(v) => v
                .iter()
                .copied()
                .filter(|c| {
                    self.constraint_is_live(*c) && self.constraint(*c).problems.contains(&pid)
                })
                .collect(),
        }
    }

    /// `stealConstraints`: retag every constraint of `pid` with `into` as well.
    ///
    /// Journaled through [`Undo::ConstraintStolen`], because a speculative
    /// branch that steals and then fails must not leave the tag behind.
    pub fn steal_constraints(&mut self, pid: ProblemId, into: &[ProblemId]) {
        let cs = match self.constraints.by_problem.get(&pid) {
            None => return,
            Some(v) => v.clone(),
        };
        for c in cs {
            // Membership only, as in `constraints_for_problem`: a constraint
            // merely *blocked on* `pid` is not one of its constraints.
            if !self.constraint_is_live(c) || !self.constraint(c).problems.contains(&pid) {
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
        if !bitset_get(&self.constraints.sleeping, c.0 as usize) {
            self.push_undo(Undo::ConstraintMoved {
                c,
                from: Queue::Awake,
                to: Queue::Sleeping,
            });
            self.constraints
                .move_queue_raw(c, Queue::Awake, Queue::Sleeping);
        }
        self.index_constraint(c, &b);
    }

    /// Wake everything whose blocker mentions no *problem* any more.
    ///
    /// Upstream's `wakeupConstraints_`; used after a problem is discharged.
    pub fn wake_constraints_on_problem(&mut self, p: ProblemId) -> Vec<ConstraintId> {
        let cs: Vec<ConstraintId> = match self.constraints.by_problem.get(&p) {
            Some(v) => v.clone().into_vec(),
            None => return Vec::new(),
        };
        let mut woken = Vec::new();
        for c in cs {
            if !bitset_get(&self.constraints.sleeping, c.0 as usize) {
                continue;
            }
            let old = self.constraints.arena[c.0 as usize].unblocker.clone();
            let new = old.unblock_problem(p);
            if new.is_always() {
                self.push_undo(Undo::ConstraintMoved {
                    c,
                    from: Queue::Sleeping,
                    to: Queue::Awake,
                });
                self.constraints
                    .move_queue_raw(c, Queue::Sleeping, Queue::Awake);
                woken.push(c);
            } else if new != old {
                self.push_undo(Undo::ConstraintBlocker(c, old));
                self.constraints.arena[c.0 as usize].unblocker = new;
            }
        }
        woken
    }

    /* -- the signature --------------------------------------------------- */

    /// `addConstant`.  Journaled: definitions are added while checking a
    /// mutual block and a failed block must not leave them behind.
    pub fn add_definition(&mut self, mut d: Definition) -> DefId {
        // A signature entry outlives its declaration: see
        // `reclaim_scratch_at_boundary`.
        d.the_def = self.promote_defn(d.the_def);
        let id = DefId(self.signature.defs.len() as u32);
        let name = d.name;
        let mutual = d.mutual;
        let previous = self.signature.by_name.get(&name).copied();
        self.push_undo(Undo::DefAdded(id, previous));
        self.signature.defs.push(DefSlot::Decoded(Box::new(d)));
        self.signature.by_name.insert(name, id);
        // `addConstant`'s trailing `setMutualBlock i q` (`Monad/Mutual.hs`).
        // Without it a block's `mutualNames` is always empty and
        // `Rules/Decl.hs`'s `mutualChecks` has nothing to check.
        self.set_mutual_block(mutual, name);
        // §4.6: a signature change invalidates the reduction caches too.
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
            return if old.telescope == sec.telescope {
                Ok(false)
            } else {
                Err(())
            };
        }
        self.push_undo(Undo::SectionAdded(m));
        self.signature.sections.insert(m, sec);
        Ok(true)
    }

    /// How many sections the signature holds — a §6.2 counter, and what the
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

    /// Install a slot that has *not* been relocated yet: §1.10's phase 2.
    ///
    /// # Why this exists
    ///
    /// [`DefSlot::Undecoded`] existed, and
    /// `crate::serialise::Decoded::undecoded_slots` produced values of it, but
    /// nothing could put one anywhere — so the lazy-loading half of §1.10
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
                true
            }
            _ => false,
        }
    }

    /// `getConstInfo`, for an already-decoded slot.
    ///
    /// Returns `None` for an undecoded interface slot; the relocation pass
    /// (§1.10 phase 2) is what will fill those in, and until it exists nothing
    /// produces them.
    pub fn definition(&self, d: DefId) -> Option<&Definition> {
        match &self.signature.defs[d.0 as usize] {
            DefSlot::Decoded(x) => Some(x),
            DefSlot::Undecoded { .. } => None,
        }
    }

    /// Fill in a staged `Defn` field, journaling the previous value.
    /// Promote the term-carrying payloads of a [`Defn`] (clauses, a record's
    /// telescope, a data type's or record's clause) to the persistent tier.
    /// Already-persistent handles are returned as they are, so this is cheap
    /// for the builders that promote themselves.
    fn promote_defn(&mut self, d: Defn) -> Defn {
        match d {
            Defn::AbstractDefn(inner) => Defn::AbstractDefn(Box::new(self.promote_defn(*inner))),
            Defn::Function(mut f) => {
                f.clauses = f.clauses.iter().map(|c| self.terms.promote_clause(c)).collect();
                Defn::Function(f)
            }
            Defn::Datatype(mut dd) => {
                dd.clause = dd.clause.as_ref().map(|c| self.terms.promote_clause(c));
                Defn::Datatype(dd)
            }
            Defn::Record(mut r) => {
                r.tel = self.terms.promote_tele(&r.tel);
                r.clause = r.clause.as_ref().map(|c| self.terms.promote_clause(c));
                Defn::Record(r)
            }
            other => other,
        }
    }

    pub fn patch_defn(&mut self, d: DefId, patch: DefnPatch) {
        // A signature entry outlives the declaration that writes it, so what
        // it holds must not point into the scratch tier (see
        // `reclaim_scratch_at_boundary`).
        let patch = match patch {
            DefnPatch::RecTel(tel) => DefnPatch::RecTel(self.terms.promote_tele(&tel)),
            DefnPatch::FunClauses(cs) => {
                DefnPatch::FunClauses(cs.iter().map(|c| self.terms.promote_clause(c)).collect())
            }
            p => p,
        };
        let old = self.read_defn_field(d, &patch);
        self.push_undo(Undo::DefField(d, Box::new(old)));
        self.apply_defn_patch_raw(d, patch);
        // §4.6: filling in `funCompiled` or `funTerminates` changes what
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
            (DefnPatch::FunInline(_), Defn::Function(f)) => {
                DefnPatch::FunInline(f.flags.has(FunctionFlags::INLINE))
            }
            (DefnPatch::ConInline(_), Defn::Constructor(c)) => DefnPatch::ConInline(c.inline),
            (DefnPatch::RecTerminates(_), Defn::Record(r)) => {
                DefnPatch::RecTerminates(r.terminates)
            }
            (DefnPatch::RecEta(_), Defn::Record(r)) => DefnPatch::RecEta(r.eta_equality),
            (DefnPatch::RecComp(_), Defn::Record(r)) => DefnPatch::RecComp(r.comp),
            (DefnPatch::DefCopatternLHS(_), _) => DefnPatch::DefCopatternLHS(def.copattern_lhs),
            (DefnPatch::DefBlocked(_), _) => DefnPatch::DefBlocked(def.blocked.clone()),
            (DefnPatch::DefArgOccurrences(_), _) => {
                DefnPatch::DefArgOccurrences(def.arg_occurrences.clone())
            }
            (DefnPatch::DefPolarity(_), _) => DefnPatch::DefPolarity(def.polarity.clone()),
            (DefnPatch::TheDef(_), _) => DefnPatch::TheDef(Box::new(def.the_def.clone())),
            (DefnPatch::DefType(_), _) => DefnPatch::DefType(def.ty),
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
            (DefnPatch::DataCons(v), Defn::Datatype(dt)) => dt.cons = v,
            (DefnPatch::DataMutual(v), Defn::Datatype(dt)) => dt.mutual = v,
            (DefnPatch::RecMutual(v), Defn::Record(r)) => r.mutual = v,
            (DefnPatch::PositivityChecked(v), Defn::Datatype(dt)) => dt.positivity_checked = v,
            (DefnPatch::PositivityChecked(v), Defn::Record(r)) => r.positivity_checked = v,
            (DefnPatch::FunInline(v), Defn::Function(f)) => {
                f.flags = if v {
                    FunctionFlags(f.flags.0 | FunctionFlags::INLINE)
                } else {
                    FunctionFlags(f.flags.0 & !FunctionFlags::INLINE)
                };
            }
            (DefnPatch::ConInline(v), Defn::Constructor(c)) => c.inline = v,
            (DefnPatch::RecTerminates(v), Defn::Record(r)) => r.terminates = v,
            (DefnPatch::RecEta(v), Defn::Record(r)) => r.eta_equality = v,
            (DefnPatch::RecComp(v), Defn::Record(r)) => r.comp = v,
            (DefnPatch::DefCopatternLHS(v), _) => def.copattern_lhs = v,
            (DefnPatch::DefBlocked(v), _) => def.blocked = v,
            (DefnPatch::DefArgOccurrences(v), _) => def.arg_occurrences = v,
            (DefnPatch::DefPolarity(v), _) => def.polarity = v,
            (DefnPatch::TheDef(v), _) => def.the_def = *v,
            (DefnPatch::DefType(v), _) => def.ty = v,
            (DefnPatch::RecTel(v), Defn::Record(r)) => r.tel = v,
            _ => panic!("patch_defn: field/definition mismatch"),
        }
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
    /// Monotone and not journaled, for the same reason the term arena is not
    /// (§2.3): a rolled-back branch leaves an unreferenced tree behind, and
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

    /// How many compiled-clause nodes exist.  A §6.2 counter.
    pub fn cc_count(&self) -> u32 {
        self.signature.cc_len
    }

    /// `addInstance`.
    pub fn add_instance(&mut self, class: QNameId, d: DefId) {
        self.push_undo(Undo::InstanceAdded(class, d));
        self.signature.instances.entry(class).or_default().push(d);
    }

    pub fn instances(&self, class: QNameId) -> &[DefId] {
        self.signature
            .instances
            .get(&class)
            .map_or(&[], |v| v.as_slice())
    }

    /// `stPostPendingInstances`.
    pub fn add_pending_instance(&mut self, q: QNameId) {
        self.pending_instances.insert(q);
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

    /// `removeInteractionPoint`: mark a point as solved.
    pub fn solve_interaction_point(&mut self, ii: InteractionId) {
        if let Some(ip) = self.interaction_points.get_mut(ii.0 as usize) {
            ip.solved = true;
        }
    }

    /// `sigRewriteRules`.
    ///
    /// The *table* exists in every build — PORTING.md forbids gating a field —
    /// and the dialect fork is that Mikan never writes to it.  That is what
    /// [`DialectPolicy::rewriting`] says, and the `debug_assert!` is how
    /// "enforce always-default with a constructor, not with the type" (rule 1)
    /// is discharged here: the field stays empty because nothing may fill it,
    /// not because it is absent.
    pub fn add_rewrite_rules(&mut self, head: QNameId, rules: Box<[RewriteRule]>) {
        debug_assert!(
            self.policy.rewriting,
            "rewrite rules added with the rewriting policy off; \
             the Mikan dialect has no rewriting (TYPECHECKER-DESIGN §7)"
        );
        self.signature.rewrite_rules.insert(head, rules);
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
                bitset_set(&mut self.sleeping, c.0 as usize, false);
                self.awake.push_back(c);
            }
            (Queue::Awake, Queue::Sleeping) => {
                if let Some(p) = self.awake.iter().position(|x| *x == c) {
                    self.awake.remove(p);
                }
                bitset_set(&mut self.sleeping, c.0 as usize, true);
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
/// §3.1 wants "a dense `Vec<MetaVariable>` indexed by `MetaId` within this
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

const fn counter_index(c: Counter) -> usize {
    match c {
        Counter::Meta => 0,
        Counter::Problem => 1,
        Counter::Checkpoint => 2,
        Counter::Mutual => 3,
        Counter::Interaction => 4,
        Counter::Name => 5,
        Counter::OpaqueBlock => 6,
    }
}

const fn flag_key(f: StateFlag) -> StateFlagKey {
    match f {
        StateFlag::ConsideringInstance => 0,
        StateFlag::InstantiateBlocking => 1,
        StateFlag::AreWeCaching => 2,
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
                generalizable: false,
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

    /// The §3.3 index: solving a meta must only visit the constraints blocked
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
                value: Constraint::IsEmpty(ty),
            },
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
                value: Constraint::IsEmpty(ty),
            },
        };
        // An already-unblocked constraint goes straight to the awake queue.
        let awake_before = st.add_constraint(mk(Blocker::always()));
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
                value: Constraint::IsEmpty(ty),
            },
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

    /// §2.5: a rollback must leave the arena alone, so that term ids inside an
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
            name: "TestFixture",
            range: RangeId::NONE,
            message: m.into(),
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
}

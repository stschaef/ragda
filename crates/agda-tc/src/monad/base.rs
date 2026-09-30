//! `Agda.TypeChecking.Monad.Base`: the environment, the error type, and the
//! `TCM` interface itself.
//!
//! `docs/TYPECHECKER-DESIGN.md` §2.  **Everything downstream is written against
//! this file**, so read §2 before changing anything in it.
//!
//! # What `TCM` is
//!
//! Despite the folklore, upstream's `TCM` is not a stack of monad
//! transformers.  It is
//!
//! ```haskell
//! newtype TCMT m a = TCM# { unTCM :: Strict.IORef TCState -> TCEnv -> m a }
//! type TCM = TCMT IO
//! ```
//!
//! — a reader over `(IORef TCState, TCEnv)` with errors as GHC exceptions.  So
//! the direct Rust translation is the obvious one, and it is the one we take:
//!
//! ```text
//! fn f(tc: &mut Tc<'_>, args...) -> TCM<T>
//! ```
//!
//! where [`Tc`] bundles `&mut TCState` with a by-value [`TCEnv`], and
//! [`TCM<T>`] is `Result<T, TCErr>`.
//!
//! * `getTC` / `putTC` / `useTC` / `modifyTC` become field access through the
//!   journaled accessors on `TCState` (see [`crate::monad::state`]).
//! * `viewTC` / `asksTC` become `tc.env.field`.
//! * `localTC f m` becomes [`Tc::scoped`].
//! * `throwError` becomes `return Err(..)`; `catchError` becomes `match`.
//! * The ~40 mtl-style classes (`MonadTCState`, `ReadTCState`, `MonadReduce`,
//!   `MonadConversion`, `MonadMetaSolver`, `MonadConstraint`, `PureTCM`,
//!   `HasConstInfo`, `MonadBlock`, …) exist to make one implementation usable
//!   at several monads.  **Here they are plain functions.  Do not port them as
//!   traits.**  Rust modules are mutually recursive within a crate, so
//!   upstream's `.hs-boot` files and class-based indirection between `Reduce`,
//!   `Conversion`, `MetaVars` and `Constraints` disappear.
//!
//! §2.1 keeps exactly two traits: the `Subst`-style generic traversal
//! ([`crate::substitute::Subst`]) and `Instantiate`/`Normalise`/
//! `InstantiateFull`, where upstream's `default ... = traverse` idiom is
//! genuinely load-bearing.
//!
//! # Design call: reduction takes `&mut`, not `&`
//!
//! §2.4 item 2 says "In Rust the type system says it: reduction takes
//! `&TCState`".  That cannot be literally true, because reduction *allocates*
//! — every whnf step builds nodes, and they go in the scratch tier of the
//! arena, which is a field of `TCState`.  Upstream's `ReduceM` gets away with
//! an immutable snapshot only because GHC's allocator is global.
//!
//! So reduction takes `&mut Tc` like everything else, and the property §2.4
//! wanted — "reduction may not mutate state" — is enforced differently: the
//! backtrackable fields of `TCState` are private and reachable only through
//! accessors that journal, and [`Tc::assert_no_state_mutation`] wraps a
//! reducer call in a debug check that the journal did not grow.  That is a
//! weaker guarantee than a borrow, and it is the honest one.
//!
//! # Design call: two things called "checkpoint"
//!
//! The design document uses the word for two unrelated objects, and conflating
//! them is a real hazard, so they are named apart here:
//!
//! * [`UndoMark`](crate::monad::state::UndoMark) — the §2.3 undo-journal
//!   token.  `O(1)` to take, `O(changes since)` to roll back.  This is the
//!   backtracking mechanism.
//! * [`CheckpointId`] — Agda's own `CheckpointId`, an identifier for a
//!   *context* together with the substitution that maps terms from it into the
//!   current context.  Nothing to do with backtracking.  §1.8 and §2.3 mention
//!   it only as "an opaque handle"; see [`crate::monad::context`] for what it
//!   actually costs upstream and what we do instead.

use crate::syntax_internal::{Blocker, Persistent, QNameId, TermId, Type};
use agda_syntax::common::{MetaId, Modality, ProblemId};
use agda_utils::Symbol;
use std::rc::Rc;

pub use crate::monad::context::{CheckpointId, Context, ContextId};
pub use crate::telescope::Teletype;

/* -------------------------------------------------------------------------- */
/* Handles for the cold side tables                                           */
/* -------------------------------------------------------------------------- */

macro_rules! side_handle {
    ($(#[$m:meta])* $name:ident) => {
        $(#[$m])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
        pub struct $name(pub u32);

        impl $name {
            #[inline]
            #[must_use]
            pub const fn index(self) -> u32 {
                self.0
            }
        }
    };
}

side_handle! {
    /// An interned `Range`.  [`RangeId::NONE`] is `noRange`.
    ///
    /// Upstream's `Range` is 32 bytes and is embedded in every `MetaInfo`,
    /// every `Closure` and every `Clause`.  §1.8 item 1 requires a closure to
    /// be four 4-byte handles, so ranges are interned too.
    RangeId
}
side_handle! {
    /// An interned `ModuleName`.
    ModuleId
}
side_handle! {
    /// An interned `ScopeInfo`.  The scope tables live in `agda-syntax`; this
    /// is the handle a closure stores instead of a whole `ScopeInfo`.
    ScopeId
}

impl RangeId {
    /// `noRange`.
    pub const NONE: RangeId = RangeId(0);

    #[inline]
    #[must_use]
    pub fn is_none(self) -> bool {
        self.0 == 0
    }
}

/// The result type of every type-checking function.
///
/// §2.5 requires `size_of::<TCErr>() == 32`, so this is 32 bytes for `T` up to
/// 24 bytes — in particular `Result<TermId, TCErr>` and `Result<(), TCErr>`
/// are 32 bytes and fit in two registers.
pub type TCM<T> = Result<T, TCErr>;

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// `TCErr`.
///
/// # Deviation from the Haskell original
///
/// Upstream's `TypeError` and `IOException` constructors each carry a whole
/// `TCState` (`tcErrState :: TCState`), so any caught-and-discarded error pins
/// a version of the entire state — item 5 on §1.8's retention list.  Errors
/// here carry ids only.  Two rules replace the snapshot:
///
/// * **The term arena is never rolled back.**  A rollback restores the meta
///   store and the signature but leaves arena nodes in place (they become
///   garbage, reclaimed at the next scratch reset or not at all in the
///   persistent tier), so term ids inside an error stay readable.
/// * **Fatal errors are formatted at the catch that will report them, before
///   the rollback.**  [`try_speculative`] never formats, because it discards;
///   the top-level declaration handler formats first, then rolls back.
///
/// `PatternErr` is thrown and caught in the innermost loop of conversion
/// checking, so it must not allocate: it holds its [`Blocker`] inline, and
/// `Blocker` is 24 bytes with the overwhelmingly common `UnblockOnMeta` using
/// eight of them.
#[derive(Clone, Debug)]
pub enum TCErr {
    /// An ordinary type error.  Boxed: upstream's `TypeError` has ~290
    /// constructors and some of them are large.
    TypeError(Box<TypeErrorData>),
    /// A parse error propagated out of `agda-syntax`.
    ParserError(Box<ParserErrorData>),
    /// `GenericException`.
    GenericException(Box<str>),
    /// `IOException`.
    IOException(Box<IoErrorData>),
    /// Not an error: "I need more information".  The blocker says what would
    /// unblock the computation.
    ///
    /// **This variant does not roll back state.**  See [`try_speculative`].
    PatternErr(Blocker),
    /// §6.1: arena or budget exhaustion, reported as an Agda error rather than
    /// being OOM-killed.
    OutOfMemory(Box<BudgetErrorData>),
    /// §6.1: a recursion depth limit was hit.  A stack overflow is a SIGSEGV,
    /// not an error message, so every deep recursion that is not already an
    /// explicit machine counts depth in [`TCEnv::call_depth`] and returns this.
    DepthExceeded(Box<DepthErrorData>),
    /// A construct the port does not handle yet.  §8 risk 7: land primitives
    /// incrementally behind a real error, never a panic.
    NotImplemented(&'static str),
}

/// §2.5 requires 32 bytes, so that `Result<TermId, TCErr>` and
/// `Result<(), TCErr>` fit in two registers.  **We come in at 24**: the
/// largest variant is `PatternErr(Blocker)` at 24 bytes, and `Blocker`'s own
/// discriminant has spare niches, so rustc packs `TCErr`'s tag into them for
/// free.
///
/// The bound is written as `<= 32` rather than `== 24` on purpose: 32 is the
/// budget the design document sets and the thing downstream code may rely on,
/// and pinning the incidental 24 would turn "somebody added an error variant"
/// into a spurious build failure.  If this fires, `Result<TermId, TCErr>` has
/// stopped fitting in two registers and every function in the crate got
/// slower.
const _: () = assert!(std::mem::size_of::<TCErr>() <= 32);

/// The payload of [`TCErr::TypeError`].
///
/// # What is deferred
///
/// Upstream's `TypeError` has ~290 constructors.  Porting them is Wave 4 work,
/// one group per `Rules/*.hs` file, and each is mechanical once the error
/// exists.  What is frozen here is the *envelope*: the call site, the range and
/// the closure handles, so that adding a constructor never widens [`TCErr`].
#[derive(Clone, Debug)]
pub struct TypeErrorData {
    /// Where we were: [`TCEnv::call`] flattened to ids.
    pub call: Option<Rc<CallNode>>,
    pub range: RangeId,
    /// The context the error was raised in, so the message can be printed
    /// against it without pinning a `TCState`.
    pub context: ContextId,
    pub checkpoint: CheckpointId,
    pub kind: TypeError,
}

/// `TypeError`.  A deliberately small starting set; see [`TypeErrorData`].
#[derive(Clone, Debug)]
pub enum TypeError {
    /// `UnequalTerms`, i.e. `ConversionError_` with `convErrTys =
    /// FailAsTermsOf{}` (`Errors/Names.hs:41`).
    ///
    /// `ty` is `None` for `CompareAs::AsSizes`, which upstream fills in with
    /// `sizeType`; `Monad/SizedTypes.hs` is not ported, so the type is simply
    /// absent.  It is **not** the type-comparison case — see
    /// [`TypeError::UnequalTypes`].
    UnequalTerms {
        cmp: Comparison,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
        ty: Option<Persistent<Type>>,
    },
    /// `UnequalTypes`, i.e. `ConversionError_` with `convErrTys =
    /// FailAsTypes` (`Errors/Names.hs:40`).
    ///
    /// Upstream has one `TypeError` constructor for both, `ConversionError_`,
    /// and `typeErrorName` splits it on the `FailedCompareAs`:
    ///
    /// ```haskell
    /// ConversionError_ ConversionError{convErrTys = cmp} -> case cmp of
    ///   FailAsTypes{}   -> UnequalTypes_
    ///   FailAsTermsOf{} -> UnequalTerms_
    /// ```
    ///
    /// and `failConversion` builds the `FailedCompareAs` from the `CompareAs`
    /// the comparison was running under — `AsTypes -> FailAsTypes`, both
    /// `AsTermsOf` and `AsSizes` to `FailAsTermsOf`
    /// (`Conversion/Errors.hs:259`).  Here the two names are two constructors,
    /// because the port renders from the constructor rather than from a
    /// `Pretty` instance.
    ///
    /// **The distinction is the checker's, not the renderer's**: `AsTypes` is
    /// set by `conversion::compare_type`/`leq_type` and by nothing else, which
    /// is exactly upstream's `compareType`/`leqType`.  There is no payload
    /// type because a type comparison has none — that is what makes it a type
    /// comparison.
    UnequalTypes {
        cmp: Comparison,
        lhs: Persistent<TermId>,
        rhs: Persistent<TermId>,
    },
    /// `UnequalSorts`.
    UnequalSorts(Persistent<TermId>, Persistent<TermId>),
    /// `NotLeqSort Sort Sort` (`Monad/Base.hs:5798`, `Errors/Names.hs:193`).
    ///
    /// The two payloads are `Term::Sort` nodes, as for
    /// [`TypeError::UnequalSorts`]; the port has no `Persistent<SortId>`.
    ///
    /// Raised at exactly upstream's two sites, both in `Conversion.hs`:
    /// `leqSort`'s `postponeIfBlocked` (`:1442`) and `leqLevel`'s `notok`
    /// (`:1556`, wrapped in `Type`).
    ///
    /// **Deliberately not in `agda-cli`'s vetted `NAMES` table.**  The reason
    /// given here until now was that "no `.err` in `test/Fail` carries
    /// `[NotLeqSort]` as its first tag", inferred from `Fail/NotLeqSort.err`
    /// alone — which names `[ConstructorDoesNotFitInData]` and only *mentions*
    /// the words.  **That claim is false.**  Applying `scripts/score.sh`'s own
    /// `golden_key` to all 1850 goldens finds **five** whose first
    /// `error: [...]` is `[NotLeqSort]`: `Cumulativity-bad-meta-solution`,
    /// `Cumulativity-bad-meta-solution2`, `Issue3420-Identity`, `Issue4926`
    /// and `Issue4926b`.
    ///
    /// The conclusion survives the correction, for two measured reasons.
    ///
    /// 1. **None of the five is reachable.** Four are `--cumulativity` and one
    ///    is `--cubical-compatible`; a first-blocker census stops all five at
    ///    the unimplemented *option*, long before any sort is compared.  So
    ///    vetting the name could not score them even if the comparison agreed.
    /// 2. **Where the site is reached, it is reached wrongly.** The same
    ///    census puts **13 `test/Fail` and 29 `test/Succeed` cases** on this
    ///    raise, and not one of the 13 goldens names `[NotLeqSort]` — they
    ///    name `[UnequalTerms]`, `[UnequalTypes]`, `[NotStrictlyPositive]`,
    ///    `[TerminationIssue]`, `[WithOnFreeVariable]` and six more, i.e.
    ///    `agda` got *past* the comparison this port failed; and the 29
    ///    `Succeed` cases are files `agda` accepts outright.  42 cases where
    ///    `blocker == neverUnblock` fired and upstream's `leqSort`/`leqLevel`
    ///    did not is a defect in this port's level comparison, not a verdict
    ///    about the program.
    ///
    /// Exit 86 is the honest answer there, and those 42 cases are the ranked
    /// evidence for fixing `conversion::levels` rather than for naming this.
    NotLeqSort(Persistent<TermId>, Persistent<TermId>),
    /// `InvalidTypeSort Sort` (`Errors/Names.hs`), raised only by
    /// `Sort.hs:141`'s `hasPTSRule` — `typeError $ InvalidTypeSort t`, where
    /// `t` is the stuck `FunSort`/`PiSort` the Pi type's sort reduced to.
    ///
    /// The payload is a `Term::Sort` node, as for [`TypeError::UnequalSorts`]
    /// and [`TypeError::NotLeqSort`]: the port has no `Persistent<SortId>`.
    ///
    /// `hasPTSRule` is a no-op unless `--level-universe`
    /// (`if not hasLevelUniv || alwaysValidCodomain … then yes`), so this is
    /// unreachable on a default run.  Ported at
    /// `conversion::sorts::has_pts_rule`.
    InvalidTypeSort(Persistent<TermId>),
    /// `ShouldBePi`.
    ShouldBePi(Persistent<Type>),
    /// `ShouldBeASort`.
    ShouldBeASort(Persistent<Type>),
    /// `ShouldBeRecordType`.
    ///
    /// Raised by [`crate::rules::record::check_record_expression`] when the
    /// type a `record { … }` is checked against is not a record type, and by
    /// `getRecordDef`'s failure arm.
    ///
    /// # Not yet in `agda-cli`'s `NAMES`
    ///
    /// `agda_cli::typecheck::NAMES` vets which constructors are printed with
    /// their upstream spelling; this one is not in it yet, so a rejection
    /// through it is exit 86 rather than exit 42 with the golden's tag.  That
    /// is the safe direction (it rejects either way) and the table is owned by
    /// another module; adding `"ShouldBeRecordType"` there is a one-line
    /// follow-up, not a change this constructor may make on its own.
    ShouldBeRecordType(Persistent<Type>),
    /// **Not an upstream constructor, and never to be vetted.**
    ///
    /// Raised by `rules::term::no_such_def` when the scope checker resolved a
    /// name but the signature has no `Definition` for it.  Upstream that is
    /// unreachable — `getConstInfo` on a scope-resolved `QName` always
    /// succeeds, because `Imports.getInterface` has type-checked the module
    /// the name came from and merged its signature.  Here it is reachable.
    ///
    /// It used to be reachable overwhelmingly for one reason:
    /// `agda-cli::imports` *scope*-checked an imported module and never
    /// type-checked it, so every name a file got from `open import
    /// Common.Level` (and friends) had a scope entry and no definition.  A
    /// census of `~/agda/test/Succeed` put **322 of 1994 files** on this one
    /// raise site, the single largest first blocker in the corpus.  That is
    /// fixed: `agda-cli::typecheck::check_cone` elaborates the import cone
    /// into the signature before checking the importing module.
    ///
    /// What reaches here now is a *genuinely* missing definition — a
    /// declaration of the importing file or of one of its imports that no
    /// ported rule defines, the commonest being the `{-# BUILTIN #-}`-bound
    /// names of `Agda.Primitive` (`Level`, `lzero`, `lsuc`, `_⊔_`), which need
    /// `Rules/Builtin.hs`.  `agda-cli` prints the name in its `unimplemented`
    /// line so a census can rank the missing rule rather than the symptom.
    ///
    /// The name is also wrong twice over: upstream's `NoSuchName` is a
    /// constructor of `Implicit.hs`'s `ImplicitArgumentInsertion` (an internal
    /// result type meaning "bad named argument", reported as
    /// [`TypeError::WrongHidingInLHS`]-ish `WrongHidingInLHS`), not a
    /// `TypeError` at all, and **no `.err` file in all 1850 `test/Fail` cases
    /// contains `[NoSuchName]`**.  So printing the tag is a guaranteed
    /// mismatch, exactly as it is for [`TypeError::GenericError`].
    ///
    /// It stays a `TypeError` rather than becoming a
    /// [`TCErr::NotImplemented`] only because four call sites
    /// (`constraints.rs`, `rules/lhs/unify.rs`, `rules/data.rs`,
    /// `rules/def.rs`) catch `TCErr::TypeError` specifically, so the change
    /// would alter which failures are recoverable — a soundness-relevant
    /// change that wants its own measurement.  `agda-cli` special-cases it in
    /// the exit-86 line instead, so a census names the real gap.
    NoSuchName(QNameId),
    /// **Not** `UnsolvedMetaVariables`, despite the name this variant used to
    /// carry in its doc comment.
    ///
    /// Neither `UnsolvedMetaVariables` nor `UnsolvedConstraints` is an
    /// upstream `TypeError` at all: both are `Warning`s
    /// (`Monad/Base.hs:5159`, `:5161`) assembled by
    /// `Pretty/Warning.hs:983 getAllUnsolvedWarnings` at the end of a
    /// **module**, then turned into `NonFatalErrors` because they are in
    /// `unsolvedWarnings`.  This constructor is raised somewhere else
    /// entirely: [`crate::rules::decl::check_solved`] raises it at the end of
    /// a **declaration**, for the metas that stand for a
    /// `PostponedTypeCheckingProblem` — an expression `check_expr` already
    /// returned `Ok` for and nothing ever elaborated.
    ///
    /// Upstream has no meta in that state at the end of a declaration; what it
    /// has is a live `UnBlock` constraint, which is reported at end of module
    /// as `[UnsolvedConstraints]`.  Measured, and unanimously: of the seven
    /// `test/Fail` cases a first-blocker census stops on this raise
    /// (`Issue4065`, `JasonReedPruning`, `MetaAppUnderLambda`, `NoPanic`,
    /// `NotStronglyRigidOccurrence`, `PruningNonMillerPatternFail`,
    /// `WrongNamedArgument2`), **all seven goldens name
    /// `[UnsolvedConstraints]`** and none names `[UnsolvedMetaVariables]`.
    ///
    /// So the constructor's spelling is not the tag, which is why
    /// `agda-cli`'s `NAMES` — a table keyed on the constructor head — cannot
    /// vet it, and why adding the string `"UnsolvedMetas"` there would print a
    /// tag no golden in the corpus contains.  It also still fires four times
    /// over `test/Succeed`, on files `agda` accepts, so the seven are not yet
    /// evidence that the *condition* is upstream's.
    UnsolvedMetas(Box<[MetaId]>),
    /// `UnsolvedConstraints`, raised per **declaration** where upstream
    /// reports per **module**.
    ///
    /// See [`TypeError::UnsolvedMetas`] for why the upstream name is a
    /// `Warning` and not a `TypeError`.  `agda-cli`'s `NAMES` table has always
    /// refused this one on the grounds that the port raises it strictly more
    /// often than `agda` reports it; a first-blocker census over both corpora
    /// says how much more often, and the answer is why it stays refused:
    ///
    /// * **51 `test/Fail` cases** stop here.  45 of them have a golden with a
    ///   name to compare, and **28 name `[UnsolvedConstraints]`** — so the tag
    ///   would be right 62% of the time and wrong for the other 17, which
    ///   name `[UnequalTerms]` (5), `[TerminationIssue]` (3),
    ///   `[MetaCannotDependOn]` (2), `[UnsolvedMetaVariables]` (2) and six
    ///   more.  In each of those 17 `agda` *decided* the comparison this port
    ///   parked.
    /// * **60 `test/Succeed` cases** stop here, on files `agda` accepts.
    ///
    /// A leftover constraint is a statement about how complete the solver is,
    /// and this solver's incompleteness is measurable at 60 files.  Naming it
    /// would buy 28 scored cases and pay for them with 77 confident wrong
    /// rejections, which is the trade `NAMES` exists to refuse.  The
    /// `unimplemented` line now carries each stuck constraint's `Constraint`
    /// constructor and `Blocker` (`agda_cli::typecheck::stuck_shapes`) so that
    /// the next look at this has a shape to discriminate on rather than a
    /// count.
    UnsolvedConstraints(Box<[crate::monad::state::ConstraintId]>),
    /// `CannotQuote` (`Rules/Term.hs:1531`, `TypeChecking/Quote.hs:32`): the
    /// argument of a term-level `quote` is not a single visible defined name.
    ///
    /// The reason enum is `agda_syntax`'s and is shared with
    /// [`agda_syntax::scope::monad::ScopeError::CannotQuote`], which is where
    /// the *pattern*-level `quote` raises the same five tags.  Upstream splits
    /// the raise site the same way and joins the two again in
    /// `errorNameString`, so a golden cannot tell which side produced it.
    ///
    /// `CannotQuoteTerm` — the `quoteTerm` counterpart — is deliberately
    /// absent: nothing raises it, because `quoteTerm` itself is still refused
    /// (`quotingKit` needs some forty `AGDABUILTIN` rows this build does not
    /// bind).  A variant with no raise site is exactly the "producer with no
    /// consumer" this codebase keeps finding.
    CannotQuote(agda_syntax::abstract_syntax::CannotQuote),
    /// `GenericError`.
    GenericError(Box<str>),
    /// `InstanceNoCandidate Type [(Term, TCErr)]`
    /// (`InstanceArguments.hs:571`): instance search finished and nothing
    /// applied.
    ///
    /// The payload is the goal type and the *global* candidates that were
    /// tried; upstream also carries each candidate's own error, which this
    /// port drops because the error's rendering needs a `Doc` pass that is not
    /// here.  What matters for the verdict is the constructor: `agda-cli`'s
    /// vetted `NAMES` table already listed `InstanceNoCandidate` before there
    /// was a raise site, and 15 `test/Fail` goldens carry the tag.
    InstanceNoCandidate(Persistent<Type>, Box<[QNameId]>),
    /// `InvalidInstanceHeadType Type WhyInvalidInstance`
    /// (`InstanceArguments.hs:80`, `:82`).
    ///
    /// Raised by `initialInstanceCandidates` for the two shapes that can never
    /// be an instance head: `ImproperInstHead` (the head is a sort) and
    /// `ImproperInstTele` (a visible argument is left).  This is what makes
    /// `test/Fail/Issue1003.agda` a rejection even though its instance
    /// argument *is* solvable by unification.
    ///
    /// Vetted in `agda-cli`'s `NAMES`: three `test/Fail` goldens name it, a
    /// census reaches two of them (`Issue1003`, `UnknownImplicitInstance`) and
    /// scores both, and no `test/Succeed` case reaches the raise site at all.
    ///
    /// # The `ImproperInstTele` arm is unreachable, and why
    ///
    /// The third golden, `Fail/Issue1322`, is the `OutputTypeVisiblePi` case —
    /// an instance goal of type `n == zero → ⊥` — and this port answers
    /// `[InstanceNoCandidate]` for it.  That is not a missing feature; it is a
    /// **transcription error in `instance_arguments::find_instance`**
    /// (`crates/agda-tc/src/instance_arguments.rs`, the `inside_pi(tc, t, …)`
    /// call).  Upstream has two different peels and this port uses one:
    ///
    /// ```haskell
    /// findInstance m Nothing = do                     -- InstanceArguments.hs:386
    ///   TelV tel t <- telViewUpTo' (-1) notVisible t   -- :402, NON-VISIBLE only
    ///   cands <- addContext tel $ initialInstanceCandidates True t
    /// findInstance' m cands  =                         -- :513
    ///   insidePi t $ \t -> … checkCandidates m t cands -- :546, EVERY Pi
    /// ```
    ///
    /// `insidePi` (`:607`) peels visible `Pi`s too, and it runs *after* the
    /// candidates are in hand.  The port calls `initial_instance_candidates`
    /// underneath `inside_pi`, so `get_output_type_name` never sees a visible
    /// `Pi` at the head and `OutputTypeName::VisiblePi` cannot be produced on
    /// this path.  The comment there — "`insidePi` peels *every* `Pi`, which
    /// subsumes the non-visible-only view" — is the mistake in one line:
    /// peeling **more** is not subsumption when the caller's verdict is a
    /// question about what is left at the head.
    ///
    /// Not fixed here, deliberately: splitting the peel changes which local
    /// candidates are in scope for *every* instance goal, so it moves the 15
    /// `[InstanceNoCandidate]` goldens and the `Succeed` instance cases with
    /// it.  That wants its own before/after, and the direction of the risk is
    /// a wrong *accept*.
    InvalidInstanceHeadType(Persistent<Type>),
    /// `InstanceSearchDepthExhausted Term Type Int`
    /// (`InstanceArguments.hs:920`).
    ///
    /// Upstream's `hardFailure`: the one candidate error that
    /// `filterResettingState` must *not* swallow, because swallowing it would
    /// turn a runaway search into "no candidate applied".
    InstanceSearchDepthExhausted,
    /// `UnusableAtModality`.
    ///
    /// `Irrelevance.hs`'s `usableMod` failing: the named thing's type mentions
    /// something not usable at the required modality.  A real `TypeError`
    /// upstream, and the tag `test/Fail/Issue5920a`/`b` and the rest of the
    /// modality goldens carry.  Was a [`TypeError::GenericError`], which
    /// `agda-cli` refuses to print a tag for, so the rejection was invisible
    /// as anything but "unsupported".
    UnusableAtModality(QNameId),
    /// `NotStrictlyPositive`.
    ///
    /// Upstream this is a `Warning`, but it is in `errorWarnings`, so
    /// `agda` exits 42 on it and the golden carries `error:
    /// [NotStrictlyPositive]`.  The port has no fatal-warning channel out of
    /// `agda-tc`, so it is raised as a `TypeError` — same verdict, same tag.
    NotStrictlyPositive(QNameId),
    /// `RecursiveRecordNeedsInductivity`.  Also an `errorWarnings` member.
    RecursiveRecordNeedsInductivity(QNameId),
    /// `UnguardedEtaRecord` (`Records.hs:520`, Agda 2.9.0 / PR #8533): a
    /// recursive record whose occurrence is unguarded, with eta at its
    /// default (`EtaFromOption`).  A hard `typeError` upstream, not a warning.
    UnguardedEtaRecord(QNameId),
    /// `CoverageIssue`.
    ///
    /// Raised by `CompiledClause/Compile.hs`'s `compileClauses` when
    /// `Coverage.hs`'s `coverageCheck` reports missing cases, i.e. the
    /// clauses leave some argument vector unmatched.
    ///
    /// Upstream this is a `Warning` too, but — exactly like
    /// [`TypeError::NotStrictlyPositive`] above — it is a member of
    /// `errorWarnings` (`Interaction/Options/Warnings.hs`), so `agda` exits
    /// 42 on it and the 14 `test/Fail` goldens that name it carry
    /// `error: [CoverageIssue]`.  The port has no fatal-warning channel out
    /// of `agda-tc`, so it is a `TypeError` here — same verdict, same tag.
    ///
    /// Raised for `coverage::Coverage::Incomplete` and for nothing else.  A
    /// `coverage::Coverage::CannotDecide` becomes [`TCErr::NotImplemented`]
    /// instead: "this port could not check it" is not "your program is
    /// wrong", and reporting the second for the first would be inventing a
    /// rejection.
    CoverageIssue(QNameId),

    /* ---------------------------------------------------------------- */
    /* Modality: Rules/Term.hs's usability guards                        */
    /* ---------------------------------------------------------------- */
    //
    // All eleven were [`TypeError::GenericError`]s carrying upstream's exact
    // message text.  That was measurably the wrong shape: `agda-cli` refuses
    // to print a tag for `GenericError` (no `.err` in `test/Fail` contains
    // `[GenericError]`, so printing it is a guaranteed mismatch), which made
    // a correct rejection indistinguishable from an unported construct.  The
    // *reason* each one is raised for is unchanged; only the envelope is.
    //
    // The payload is the identifier, interned, rather than upstream's whole
    // `Name`/`QName` plus `Cohesion`/`PolarityModality`: `agda-cli`'s
    // `type_error_message` renders an empty body for every constructor until
    // the `Pretty` instances land, so a heavier payload would be retained and
    // never read.  Widening it is a one-line change when the printers arrive.
    /// `VariableIsIrrelevant Name` (`Monad/Base.hs:5790`).
    VariableIsIrrelevant(Symbol),
    /// `VariableIsErased Name` (`Monad/Base.hs:5791`).
    VariableIsErased(Symbol),
    /// `VariableIsOfUnusableCohesion Name Cohesion` (`Monad/Base.hs:5792`).
    VariableIsOfUnusableCohesion(Symbol),
    /// `VariableIsOfUnusablePolarity Name PolarityModality`
    /// (`Monad/Base.hs:5796`).
    VariableIsOfUnusablePolarity(Symbol),
    /// `DefinitionIsIrrelevant QName` (`Monad/Base.hs:5787`).
    DefinitionIsIrrelevant(QNameId),
    /// `DefinitionIsErased QName` (`Monad/Base.hs:5788`).
    DefinitionIsErased(QNameId),
    /// `ProjectionIsIrrelevant QName` (`Monad/Base.hs:5789`).
    ProjectionIsIrrelevant(QNameId),
    /// `WrongIrrelevanceInLambda` (`Monad/Base.hs:5740`).
    WrongIrrelevanceInLambda,
    /// `WrongQuantityInLambda` (`Monad/Base.hs:5742`).
    WrongQuantityInLambda,
    /// `WrongCohesionInLambda` (`Monad/Base.hs:5744`).
    WrongCohesionInLambda,
    /// `WrongPolarityInLambda` (`Monad/Base.hs:5746`).
    WrongPolarityInLambda,

    /* ---------------------------------------------------------------- */
    /* Hiding: Rules/Term.hs and Rules/Application.hs                    */
    /* ---------------------------------------------------------------- */
    //
    // The same reasoning as the modality block above: all three were
    // [`TypeError::GenericError`]s, `agda-cli` refuses to tag a
    // `GenericError`, and each has goldens in `test/Fail` that name it.  The
    // payloads upstream carries (`Type`, and for `WrongNamedArgument` the
    // offending `NamedArg A.Expr` plus the names the function does accept)
    // exist only to be printed, and `agda-cli::typecheck::type_error_message`
    // renders an empty body for every constructor until the `Pretty`
    // instances land, so carrying them would retain abstract syntax that
    // nothing reads.
    /// `WrongHidingInLambda Type` (`Monad/Base.hs:5729`).
    ///
    /// `Rules/Term.hs:660` (`useTargetType`, the binder's hiding disagrees
    /// with the target's domain) and `Rules/Term.hs:857`/`881`
    /// (`insertHiddenLambdas`/`checkAbsurdLambda`, a hidden lambda against a
    /// visible domain).  Golden: `test/Fail/WrongHidingInLambda`.
    WrongHidingInLambda,
    /// `WrongHidingInApplication Type` (`Monad/Base.hs:5731`).
    ///
    /// `Rules/Application.hs:691`: `checkArgumentsE` has a function type left
    /// but of the wrong hiding, **and inserted no implicit arguments on the
    /// way there**.  If it did insert some, upstream reports
    /// [`TypeError::WrongNamedArgument`] instead — the split is on
    /// `List1.ifNull xs`, where `xs` is the names of the implicits
    /// `implicitCheckedArgs` inserted (`Implicit.hs:140` names every one of
    /// them, so "no names" means "no insertions").
    WrongHidingInApplication,
    /// `WrongNamedArgument (NamedArg A.Expr) (List1 NamedName)`
    /// (`Monad/Base.hs:5735`).
    ///
    /// `Rules/Application.hs:684`/`693`: implicits *were* inserted looking for
    /// the argument's name and the name was not among them.
    WrongNamedArgument,
    /// `CannotApply A.Expr Type` (`Monad/Base.hs:5771`).
    ///
    /// `Rules/Application.hs:678`/`681`, upstream's `shouldBePi`: the
    /// argument loop ran out of function types.  **This is not
    /// [`TypeError::ShouldBePi`]**, which is what the port used to raise here
    /// — `ShouldBePi` is `insertHiddenLambdas`' and `isType`'s error, and no
    /// `test/Fail` golden pairs it with a `checkArgumentsE` failure.  Measured
    /// on the corpus, the port printed `[ShouldBePi]` for four cases whose
    /// goldens say `[CannotApply]` (`Issue799`), `[WrongNamedArgument]`
    /// (`Issue949`), `[CannotApply]` again (`Issue1967`) and
    /// `[CannotEliminateWithPattern]` (`Issue8112a`).
    CannotApply,
    /// `WrongHidingInLHS` (`Monad/Base.hs:5726`).
    ///
    /// Upstream raises it from three places, and `rules::lhs` has one call
    /// site for each: `Rules/LHS/Implicit.hs:102` (`insertImplicitPatterns`
    /// gets `BadImplicits`), `Rules/LHS/ProblemRest.hs:126`
    /// (`unless (sameHiding p a)`), and `Rules/LHS.hs:244`
    /// (`updateProblemEqs`' constructor-argument hiding check).
    WrongHidingInLHS,

    /* ---------------------------------------------------------------- */
    /* Rules/LHS.hs                                                      */
    /* ---------------------------------------------------------------- */
    /// `WrongNumberOfConstructorArguments QName Nat Nat`
    /// (`Monad/Base.hs:5759`).
    ///
    /// `Rules/LHS.hs:245`/`247`, `updateProblemEqs`' `checkArgs`.  The two
    /// counts are dropped for the reason given above the hiding block: they
    /// are message material and the message is empty.
    WrongNumberOfConstructorArguments(QNameId),
    /// `ConstructorPatternInWrongDatatype QName QName`
    /// (`Monad/Base.hs:5716`).
    ///
    /// `Rules/LHS.hs:1968`'s `wrongDatatype`, reached from `tryCon` when the
    /// candidate constructor is not one of the eliminated datatype's.  **Only**
    /// that: `disambiguate_constructor` discards a candidate for three further
    /// reasons that are port gaps rather than user errors (no `Definition` in
    /// the signature, a `Defn` that is not a `Constructor`, a failing
    /// `piApply`), and reporting this constructor for one of those would be a
    /// confident wrong answer.  The raise site tracks which.
    ConstructorPatternInWrongDatatype(QNameId, QNameId),
    /// `SplitOnIrrelevant (Dom Type)` (`Monad/Base.hs:5777`).
    ///
    /// `Rules/LHS.hs:1310` (`splitLit`) and `:1363` (`splitCon`), both
    /// `unless (usableRelevance info) $ addContext delta1 $ softTypeError $
    /// SplitOnIrrelevant dom`, and `rules::lhs` has one call site for each.
    /// Ten `test/Fail` goldens name it; nine of them are behind the
    /// `--experimental-irrelevance` option gate, so only
    /// `IrrelevantRecordMatching` reaches the raise site today.
    SplitOnIrrelevant,
    /// `SplitError SplitError` (`Monad/Base.hs`), the constructors of the
    /// nested enum this port raises; see [`SplitError`].
    SplitError(SplitError),
    /// `TriedToCopyConstrainedPrim QName` (`Monad/Signature.hs:565`): a
    /// module application would copy one of `constrainedPrims`.
    TriedToCopyConstrainedPrim(QNameId),
    /// `PatternInPathLambda` (`Rules/Term.hs:470`): `λ (p) → e` against a
    /// path type.
    PatternInPathLambda,
    /// `CubicalPrimitiveNotFullyApplied QName` (`Rules/Application.hs`): a
    /// constrained cubical primitive applied to too few arguments for its
    /// side condition to be checked.
    CubicalPrimitiveNotFullyApplied(QNameId),
    /// `SplitOnPartial (Dom Type)` (`Rules/LHS.hs:1200`).
    ///
    /// `unless (domIsFinite dom) $ softTypeError $ SplitOnPartial dom`: a face
    /// constraint `(i = i0)` in an argument whose domain is not an `IsOne φ`
    /// proof.  `dIsFinite` is set by `pPi'` and by nothing else, so the guard
    /// is exactly "this is a `Partial`".  One `test/Fail` golden names it,
    /// `Issue4768`.
    SplitOnPartial,
    /// `FaceConstraintUnsatisfiable` (`Rules/LHS.hs:1256`).
    ///
    /// `forallFaceMaps φ` produced *no* face map: the constraints in one
    /// clause contradict each other, as in `g i (i = i0) (i = i1)`.  One
    /// `test/Fail` golden names it, of the same name.
    FaceConstraintUnsatisfiable,
    /// `FaceConstraintDisjunction` (`Rules/LHS.hs:1257`).
    ///
    /// `forallFaceMaps φ` produced *more than one*: `g i j (i ∨ j = i1)`
    /// corresponds to two substitutions, `[1/i]` and `[1/j]`, and there is no
    /// single refinement to make.  One `test/Fail` golden names it, of the
    /// same name.
    FaceConstraintDisjunction,
    /// `ExpectedIntervalLiteral Expr` (`Rules/LHS.hs:1245`).
    ///
    /// The right-hand side of a face constraint must reduce to `i0` or `i1`;
    /// `(i = j)` does not.  One `test/Fail` golden names it, of the same name
    /// — which used to be unreachable because it stopped earlier on a
    /// path-typed target; `rules::lhs::update_problem_rest` now peels paths
    /// with `telViewUpToPathBoundary'`, as upstream does.  The
    /// constructor is here because the raise site is, and because reporting
    /// this rejection as `GenericError` was the thing that kept `Issue4768`
    /// and `FaceConstraintUnsatisfiable` off the board.
    ExpectedIntervalLiteral,
    /// `PatternInSystem` (`Rules/Def.hs:310`).
    ///
    /// "If there is a partial match ('system'), no proper (co)pattern matching
    /// is allowed."  One `test/Fail` golden names it, of the same name — and
    /// that case is not reachable today either: it stops on `NotInScope` for a
    /// higher-inductive constructor first.
    PatternInSystem,
    /// `NeedOptionIrrelevance` (`Errors/Names.hs`, the `NeedOption*` family).
    ///
    /// `Irrelevance.hs:95`'s `checkIrrelevanceAllowed`:
    /// `unlessM isIrrelevanceEnabled $ when (isIrrelevant x) $ typeError
    /// NeedOptionIrrelevance`.  It fires only under `--no-irrelevance`, so it
    /// is unreachable on a default run — the option is the whole of its
    /// guard, which is what makes obeying `--no-irrelevance` a *strictly
    /// rejecting* change.  Ported at
    /// `rules::modality::check_irrelevance_allowed`.
    ///
    /// No payload: upstream's constructor has none either, and the message is
    /// the fixed sentence `~/agda/test/Fail/NoIrrelevance1.err` records.
    NeedOptionIrrelevance,
    /// `NeedOptionUniversePolymorphism` (`Monad/Base.hs:6060`,
    /// `Errors/Names.hs:180`), the same `NeedOption*` family.
    ///
    /// Two raise sites upstream, both `unlessM hasUniversePolymorphism $
    /// typeError NeedOptionUniversePolymorphism` and both guarding the same
    /// construct — a *small* universe name applied to one visible level
    /// argument:
    ///
    /// * `Rules/Term.hs:161`, `isType_`'s `A.App` arm, in type position;
    /// * `Rules/Application.hs:1637`, `inferLeveledSort`'s `arg : args`
    ///   branch, in term position.
    ///
    /// Ported at `rules::term::is_type` and `rules::application::univ_sort`
    /// respectively. Like [`TypeError::NeedOptionIrrelevance`] the guard is
    /// the whole of the condition, so the error is unreachable on a default
    /// run and honouring `--no-universe-polymorphism` is a *strictly
    /// rejecting* change.
    ///
    /// No payload: upstream's constructor has none, and the message is the
    /// fixed sentence `~/agda/test/Fail/NeedOptionUniversePolymorphism.err`
    /// records.
    NeedOptionUniversePolymorphism,
    /// `NeedOptionProp` (`Monad/Base.hs:6055`, `Errors/Names.hs:176`), the
    /// same `NeedOption*` family.
    ///
    /// `univChecks` (`Rules/Application.hs:1616`):
    ///
    /// ```haskell
    /// univChecks = \case
    ///   UProp -> unlessM isPropEnabled $ typeError NeedOptionProp
    ///   UType -> pure ()
    ///   USSet -> unlessM isTwoLevelEnabled $ typeError NeedOptionTwoLevel
    /// ```
    ///
    /// One function, three call sites, all of them the *first* thing done
    /// with a universe name once it has been recognised as one:
    /// `isType_`'s `A.Def'` arm (`Rules/Term.hs:150`), `isType_`'s `A.App`
    /// arm (`Rules/Term.hs:161`, ahead of the
    /// [`TypeError::NeedOptionUniversePolymorphism`] guard that already
    /// lives there) and `inferUniv` (`Rules/Application.hs:1608`).  Ported at
    /// `rules::term::univ_checks`, called from all three.
    ///
    /// # Why this is not unreachable the way its two siblings are
    ///
    /// [`TypeError::NeedOptionIrrelevance`] and
    /// [`TypeError::NeedOptionUniversePolymorphism`] guard options that are
    /// *on* by default, so they can only fire when a file opts out.  `--prop`
    /// is **off** by default, and the guard is still not reachable on an
    /// ordinary file — for a reason that lives in the scope checker rather
    /// than here.  `importPrimitives` (`ConcreteToAbstract.hs:1594`) builds
    /// the implicit `open import Agda.Primitive using (…)` with `Prop` in the
    /// using-list **only when `isPropEnabled`**, so without `--prop` the name
    /// `Prop` is not in scope at all and a use of it is `NotInScope`.
    ///
    /// The gap the two of them close together is the file that writes
    /// `open import Agda.Primitive` itself: that brings `Prop` into scope
    /// whatever the options say, and then the *use* of it is what has to be
    /// refused.  `~/agda/test/Fail/NeedOptionProp` is exactly those four
    /// lines.  So this constructor is the price of admission for accepting an
    /// explicit `Agda.Primitive` import at all — see the `D::Import` arm of
    /// `agda_cli::pipeline`'s `certifiable_decl`, which refused every such
    /// import until this existed.
    ///
    /// No payload: upstream's constructor has none, and the message is the
    /// fixed sentence `~/agda/test/Fail/NeedOptionProp.err` records.
    NeedOptionProp,
    /// `NeedOptionTwoLevel` (`Monad/Base.hs:6059`, `Errors/Names.hs:179`),
    /// `univChecks`' `USSet` arm.  See [`TypeError::NeedOptionProp`] for the
    /// transcription and for why both are reachable only through an explicit
    /// `Agda.Primitive` import; `~/agda/test/Fail/NeedOptionTwoLevel` is this
    /// one's golden and is the same four lines with `SSet` for `Prop`.
    ///
    /// The guard is `isTwoLevelEnabled`, not `optTwoLevel`:
    /// `--cubical` implies it (`Monad/Options.hs`, ported at
    /// [`crate::monad::options::PragmaOptions::two_level_enabled`]), which is
    /// why a cubical file may write `SSet` without passing `--two-level`.
    ///
    /// No payload, for the same reason.
    NeedOptionTwoLevel,
    /// `SortOfSplitVarError` (`Errors/Names.hs`), raised by
    /// `checkSortOfSplitVar` (`Rules/LHS.hs:2085`).
    ///
    /// Upstream's constructor is `SortOfSplitVarError (Maybe Blocker) Doc` —
    /// a blocker and a rendered sentence.  Neither is carried here:
    ///
    /// * The `Blocker` exists because upstream raises this through
    ///   `softTypeError`, which can *postpone* the clause when the sort is
    ///   blocked on a meta.  `rules::lhs` has no postponement channel, and the
    ///   port refuses a sort it cannot classify with `NotImplemented` instead
    ///   (see `rules::lhs::check_fibrant_split`), so the blocked case never
    ///   reaches this constructor.
    /// * The `Doc` is the prose, and this port's error renderer prints the
    ///   tag, not upstream's sentence; the goldens `score.sh` compares are
    ///   matched on `error: [SortOfSplitVarError]`.
    ///
    /// Only the **fibrant** half of `checkSortOfSplitVar` raises it here.  The
    /// `Prop` half (`checkPropSplit`, whose error is `SplitInProp`) is still a
    /// blanket `NotImplemented` refusal in both `rules::lhs::split_con` and
    /// `coverage::split`; see the comments there for why widening it is the
    /// one direction those files do not take on a guess.
    SortOfSplitVarError,

    /* ---------------------------------------------------------------- */
    /* Rules/LHS.hs: projection (copattern) patterns                     */
    /* ---------------------------------------------------------------- */
    //
    // The five below replace `GenericError`s that `rules::lhs` was already
    // raising with upstream's own message text.  Each upstream constructor
    // has **exactly one** raise site in `src/full/Agda/`, all of them in
    // `Rules/LHS.hs`, so the correspondence is one-to-one rather than a
    // judgement call:
    //
    //   IllformedProjectionPatternAbstract  Rules/LHS.hs:206  (updateProblemEqs)
    //   CannotEliminateWithPattern          Rules/LHS.hs:1104 (splitRest)
    //   ComatchingDisabledForRecord         Rules/LHS.hs:1113 (splitRest)
    //   WrongHidingInProjection             Rules/LHS.hs:1866 (tryProj)
    //   CannotEliminateWithProjection       Rules/LHS.hs:1816 (wrongProj)
    //
    // `AmbiguousProjection` (`Rules/LHS.hs:1793`) is deliberately **not**
    // here; see [`crate::rules::lhs::disambiguate_projection`] for why its
    // raise site is not upstream's.
    /// `CannotEliminateWithProjection (Maybe Blocker) (Arg Type) Bool QName`
    /// (`Monad/Base.hs:5758`).
    ///
    /// `Rules/LHS.hs:1816`'s `wrongProj`, which `disambiguateProjection`
    /// reaches two ways: the target is not a record type at all (`notRecord`),
    /// or a candidate `d0` is not a projection of *this* record (`tryProj`).
    /// The `QName` kept is upstream's fourth field: the candidate, or — for
    /// `notRecord` — `List1.head ds`.
    ///
    /// The blocker, the type and the `isAmbiguous` flag are dropped for the
    /// reason [`TypeError::ModuleArityMismatch`] gives: they are message
    /// material and `agda-cli::typecheck::type_error_message` renders an empty
    /// body.
    ///
    /// **Not every rejected candidate is this error.**  `try_proj` discards a
    /// candidate for three further reasons that are port gaps rather than
    /// user errors — no `Definition` in the signature, an empty `projLams`
    /// telescope, and a `piApplyM` that does not apply — and those raise
    /// [`TCErr::NotImplemented`] instead.  Same split, for the same reason, as
    /// [`TypeError::ConstructorPatternInWrongDatatype`] above.
    ///
    /// `notRecord` is likewise narrower than "the head is not a `Def`": it is
    /// named on a sort or a **visibly**-domained function type only.  A hidden
    /// or instance domain is an implicit-argument insertion this port does not
    /// do before splitting on a projection, and naming it rejected
    /// `test/Succeed/Issue2288b`, which `agda` accepts.  See
    /// [`crate::rules::lhs::disambiguate_projection`].
    CannotEliminateWithProjection(QNameId),
    /// `CannotEliminateWithPattern (Maybe Blocker) (NamedArg A.Pattern) Type`
    /// (`Monad/Base.hs:5757`).
    ///
    /// `Rules/LHS.hs:1104`, `splitRest`'s `ifJust (A.isProjP p)`: the clause
    /// has patterns left over after the telescope is exhausted, and the next
    /// one is not a projection, so there is nothing left to eliminate with it.
    /// Both the pattern and the target are dropped (message material only).
    ///
    /// The name was in `agda-cli`'s `NAMES` table with nothing in `TypeError`
    /// spelled that way, so it vetted a constructor that could not be raised;
    /// this variant is the missing half.  The spelling is upstream's
    /// (`Errors/Names.hs:77`) and ten `test/Fail` goldens carry it, so the
    /// entry was correct — only the producer was missing.
    ///
    /// Raised only when the clause has taken **no projection yet**: after a
    /// projection the target is computed from
    /// the signature's `Projection`, which `monad::signature::copy_def` builds
    /// wrongly, and naming it rejected `test/Succeed/Issue2296b`, which `agda`
    /// accepts.  See [`crate::rules::lhs::split_rest`].
    CannotEliminateWithPattern,
    /// `ComatchingDisabledForRecord QName` (`Monad/Base.hs:5867`).
    ///
    /// `Rules/LHS.hs:1113`: the target is a record type, the projection
    /// resolved, but the record is inductive with `no-eta-equality` and no
    /// `pattern` directive, so copattern matching on it is not allowed.
    /// The `QName` is upstream's own field, the record's name.
    ///
    /// **Unreached, measured.**  A census over both corpora on this tip prints
    /// this name zero times: its three goldens are blocked earlier
    /// (`Issue1015a` and `Issue1015OnlyRecord` by `--sized-types`,
    /// `Issue4560NoCopatternMatchingWithoutEta` by record patterns).  The
    /// raise site is upstream's and the name is in `Errors/Names.hs`, but
    /// nothing exercises it end to end yet.
    ComatchingDisabledForRecord(QNameId),
    /// `WrongHidingInProjection QName` (`Monad/Base.hs:5733`).
    ///
    /// `Rules/LHS.hs:1866`, `tryProj`'s `unless (caseMaybe h True $ sameHiding
    /// $ projArgInfo proj)`: issue #2374, a *prefix* projection pattern can be
    /// disambiguated by the hiding of its principal argument, and this one's
    /// disagrees.  Postfix projections carry no hiding (issue #3289) and so
    /// never reach it.
    WrongHidingInProjection(QNameId),
    /// `IllformedProjectionPatternAbstract A.Pattern` (`Monad/Base.hs:5755`).
    ///
    /// `Rules/LHS.hs:206`, `updateProblemEqs`' `update` on an `A.ProjP`: a
    /// projection pattern in an *argument* position.  `update_problem_rest`
    /// only ever moves non-projection patterns into the equations, so the one
    /// way here is a projection nested inside a constructor pattern.  The
    /// pattern is dropped; it is message material.
    ///
    /// **Unreached, measured**, for the same reason as
    /// [`TypeError::ComatchingDisabledForRecord`]: its one golden,
    /// `test/Fail/Issue3491`, is blocked earlier by record patterns.
    IllformedProjectionPatternAbstract,

    /* ---------------------------------------------------------------- */
    /* Rules/Term.hs                                                     */
    /* ---------------------------------------------------------------- */
    /// `InvalidDottedExpression` (`Monad/Base.hs:5720`).
    ///
    /// `Rules/Term.hs:1596`, `checkExpr'`'s `A.Dot{}` arm.  The scope
    /// checker's two sites (`ConcreteToAbstract.hs:753`/`1046`) already reach
    /// `agda-cli` through `ScopeError` and are correctly tagged; this is the
    /// type-checker's.  `test/Fail/Issue8119` is the golden it unblocks.
    InvalidDottedExpression,

    /* ---------------------------------------------------------------- */
    /* Rules/Record.hs                                                   */
    /* ---------------------------------------------------------------- */
    /// `EtaPragmaVsNoEtaEquality` (`Monad/Base.hs:5769`).
    ///
    /// `Rules/Record.hs:203`: an `ETA_EQUALITY` pragma on a record that also
    /// carries a `no-eta-equality` directive.  Golden:
    /// `test/Fail/EtaPragmaVsNoEtaEquality`.
    EtaPragmaVsNoEtaEquality,

    /* ---------------------------------------------------------------- */
    /* Rules/Data.hs                                                     */
    /* ---------------------------------------------------------------- */
    /// `UnexpectedParameter A.LamBinding` (`Monad/Base.hs:5897`).
    UnexpectedParameter,
    /// `NoParameterOfName ArgName` (`Monad/Base.hs:5898`).
    NoParameterOfName(Symbol),
    /// `UnexpectedModalityAnnotationInParameter A.LamBinding`
    /// (`Monad/Base.hs:5899`).
    UnexpectedModalityAnnotationInParameter,
    /// `ExpectedBindingForParameter (Dom Type) (Abs Type)`
    /// (`Monad/Base.hs:5900`).
    ExpectedBindingForParameter,
    /// `UnexpectedTypeSignatureForParameter (List1 (NamedArg A.Binder))`
    /// (`Monad/Base.hs:5901`).
    UnexpectedTypeSignatureForParameter,
    /// `SortDoesNotAdmitDataDefinitions QName Sort` (`Monad/Base.hs:5902`).
    SortDoesNotAdmitDataDefinitions(QNameId),
    /// `SortCannotDependOnItsIndex QName Type` (`Monad/Base.hs:5903`).
    SortCannotDependOnItsIndex(QNameId),
    /// `ConstructorDoesNotFitInData DataOrRecord_ QName Sort Sort TCErr`
    /// (`Monad/Base.hs:5150`).
    ///
    /// A `Warning` upstream, raised by `Rules/Data.hs`'s `fitSort` from a
    /// caught sort-comparison failure — but a member of `errorWarnings`
    /// (`Interaction/Options/Warnings.hs:174`), so `agda` exits 42 on it and
    /// the goldens carry `error: [ConstructorDoesNotFitInData]`.  Same
    /// reasoning as [`TypeError::NotStrictlyPositive`] above: the port has no
    /// fatal-warning channel out of `agda-tc`, so it is an error here.
    ConstructorDoesNotFitInData(QNameId),

    /* ---------------------------------------------------------------- */
    /* Rules/Decl.hs                                                     */
    /* ---------------------------------------------------------------- */
    /// `FieldOutsideRecord` (`Monad/Base.hs:5845`).
    FieldOutsideRecord,
    /// `ModuleArityMismatch ModuleName Telescope (Either (List1 (NamedArg
    /// A.Expr)) Args)`: `module M' = M args` where `args` does not fit `M`'s
    /// parameter telescope.
    ///
    /// Raised by `Rules/Decl.hs`'s `checkModuleArity` — a visible argument
    /// where the telescope has none left, or a hidden/instance argument where
    /// the telescope wants a visible one — and by the `RecordModuleInstance`
    /// arm when the record has no parameters at all.
    ///
    /// Only the module is kept.  The telescope and the offending arguments
    /// exist upstream to be printed, and
    /// `agda-cli::typecheck::type_error_message` renders an empty body for
    /// every constructor until the `Pretty` instances land; retaining a whole
    /// `Telescope` per error to print nothing is exactly the retention §1.8
    /// warns about.  Goldens: `ModuleArityMismatch`,
    /// `ModuleArityMismatchEmptyTel`, `InstanceArgumentsModNotParameterised`.
    ModuleArityMismatch(crate::monad::base::ModuleId),

    /* ---------------------------------------------------------------- */
    /* Rules/Def.hs                                                      */
    /* ---------------------------------------------------------------- */
    //
    // `rules/def.rs`'s module documentation asks for these two by name: both
    // are real `TypeError`s upstream with goldens that name them, both were
    // going out as `GenericError`, and `agda-cli` will not tag a
    // `GenericError`, so both landed on exit 86 instead of exit 42.  The
    // verdict was already the right one; only the name was missing.
    /// `AbsentRHSRequiresAbsurdPattern` (`Monad/Base.hs:5832`).
    AbsentRHSRequiresAbsurdPattern,
    /// `UnexpectedWithPatterns (List1 A.Pattern)` (`Monad/Base.hs:5839`).
    ///
    /// The patterns are dropped: they exist upstream only to be printed, and
    /// `agda-cli` renders an empty body for every constructor here.  Carrying
    /// them would mean `agda-tc`'s error type depending on abstract syntax it
    /// otherwise does not need.
    UnexpectedWithPatterns,

    /* ---------------------------------------------------------------- */
    /* TypeChecking/With.hs                                              */
    /* ---------------------------------------------------------------- */
    //
    // The three rejections `stripWithClausePatterns` can reach, plus the one
    // `inferExprForWith` can.  All four have `test/Fail` goldens that name
    // them (5, 3, 1 and 5 respectively), and all four are structural — the
    // payloads upstream carries exist only to be printed, and `agda-cli`
    // renders an empty body for every constructor in its table.
    /// `WithClausePatternMismatch A.Pattern DeBruijnPattern`
    /// (`TypeChecking/With.hs:602`): the with-clause's left-hand side is not
    /// an instance of the parent's.
    WithClausePatternMismatch,
    /// `TooFewPatternsInWithClause` (`TypeChecking/With.hs:435`).
    TooFewPatternsInWithClause,
    /// `TooManyPatternsInWithClause` (`TypeChecking/With.hs:445`).
    TooManyPatternsInWithClause,
    /// `WithOnFreeVariable A.Expr Term` (`Rules/Term.hs:1964`): `with` on a
    /// module parameter (Agda issue #1342).
    WithOnFreeVariable,
    /// `CannotRewriteByNonEquation Type` (`Rules/Def.hs:1021`): the expression
    /// after `rewrite` does not have an equality type.
    ///
    /// The type is dropped, as for the four constructors above: it exists
    /// upstream only to be printed, and `agda-cli` renders an empty body for
    /// every constructor in its table.
    CannotRewriteByNonEquation,
    /// `IllTypedPatternAfterWithAbstraction A.Pattern`
    /// (`Rules/LHS.hs:601`): a pattern the with-clause inherited from its
    /// parent no longer typechecks in the with-clause's context, because
    /// with-abstraction changed the type of a variable in it.  Agda issue
    /// #2998.
    ///
    /// The pattern is dropped, as for the four constructors above: it exists
    /// upstream only to be printed, and `agda-cli` renders an empty body for
    /// every constructor in its table.
    IllTypedPatternAfterWithAbstraction,

    /// `TerminationIssue`.
    ///
    /// Upstream this is a `Warning` like `NotStrictlyPositive`, and like it,
    /// it is in `errorWarnings`: `agda` exits 42 on it and 104 of the
    /// `test/Fail` goldens carry `error: [TerminationIssue]` as their first
    /// tag.  `agda-tc` has no fatal-warning channel, so — exactly as
    /// `NotStrictlyPositive` did — it is raised as a `TypeError`: same
    /// verdict, same tag.
    ///
    /// The payload is the offending function names, upstream's
    /// `termErrFunctions`.  The *calls* are not carried: printing them needs
    /// a term printer that `agda-cli` does not have (its `type_error_message`
    /// is deliberately empty), and carrying a closure per call to print
    /// nothing is §1.8's retention list item 5.
    TerminationIssue(Box<[QNameId]>),
    /// A scope error, raised by the front end.
    ///
    /// `Agda.Syntax.Scope.Monad` and `Agda.Syntax.Translation.ConcreteToAbstract`
    /// run in `TCM` upstream and raise `TypeError`s from it (`NotInScope`,
    /// `AmbiguousName`, `NoSuchModule`, `ClashingDefinition`, … — roughly
    /// thirty constructors).  They cannot use [`TypeError::NoSuchName`],
    /// because at scope-check time there is no [`QNameId`] yet: the name being
    /// complained about is *concrete*.
    ///
    /// The payload is boxed and opaque here so that the front end can carry
    /// whatever it needs without widening [`TCErr`] and without `agda-tc`
    /// depending on the concrete syntax.  See the scope-checking note on
    /// [`Tc`].
    ScopeError(Box<ScopeErrorData>),
    /// `__IMPOSSIBLE__` reached.  Carries the source location, which
    /// `#[track_caller]` supplies.
    Impossible(&'static std::panic::Location<'static>),
}

/// The payload of [`TypeError::ScopeError`].
///
/// Deliberately stringly-typed at this boundary: the structured version lives
/// in the front end, which owns the concrete syntax, and is rendered there.
/// `agda-tc` only has to be able to *carry* and *report* the error.
#[derive(Clone, Debug)]
pub struct ScopeErrorData {
    /// The upstream `TypeError` constructor name, for the
    /// `(ErrorName, Dialect)` message catalogue PORTING.md rule 5 asks for.
    pub name: &'static str,
    pub range: RangeId,
    pub message: Box<str>,
}

/// `ParseError`, as it crosses the crate boundary.
#[derive(Clone, Debug)]
pub struct ParserErrorData {
    pub range: RangeId,
    pub message: Box<str>,
}

#[derive(Clone, Debug)]
pub struct IoErrorData {
    pub path: Box<str>,
    pub message: Box<str>,
}

/// §6.1: which arena ran out, and what the budget was.
#[derive(Clone, Debug)]
pub struct BudgetErrorData {
    pub what: &'static str,
    pub budget: u64,
    /// The goal we were checking, so the message can say
    /// "out of memory while checking `<goal>`".
    pub call: Option<Rc<CallNode>>,
}

#[derive(Clone, Debug)]
pub struct DepthErrorData {
    pub what: &'static str,
    pub limit: u32,
    pub call: Option<Rc<CallNode>>,
}

/// `Comparison`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Comparison {
    CmpEq,
    CmpLeq,
}

/* -------------------------------------------------------------------------- */
/* Closures                                                                   */
/* -------------------------------------------------------------------------- */

/// `Closure a`: a value together with the environment it makes sense in.
///
/// # Deviation from the Haskell original
///
/// This is item 1 on §1.8's retention list, and "the single most important
/// item".  Upstream:
///
/// ```haskell
/// data Closure a = Closure { clSignature :: Signature, clEnv :: TCEnv
///                          , clScope :: ScopeInfo, clModuleCheckpoints :: ModuleCheckpoints
///                          , clValue :: a }
/// ```
///
/// Every `MetaVariable` holds one and every `ProblemConstraint` holds one.
/// With 10^5 live metas that is 10^5 pinned *versions* of the signature:
/// structurally shared, but every superseded delta retained and
/// unreclaimable.
///
/// Here a closure is four 4-byte handles into shared, append-only tables plus
/// the value.  **It pins nothing.**
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Closure<A> {
    pub context: ContextId,
    pub checkpoint: CheckpointId,
    pub scope: ScopeId,
    pub range: RangeId,
    pub value: A,
}

/* -------------------------------------------------------------------------- */
/* The call stack                                                             */
/* -------------------------------------------------------------------------- */

/// `envCall`, as an `Rc`-linked list of ids.
///
/// §6.1 item 4: a live call stack is what lets an out-of-memory or
/// depth-exceeded error *name the goal*.  Keeping it as ids means it costs a
/// refcount bump per entry and pins nothing.
#[derive(Clone, Debug)]
pub struct CallNode {
    pub call: Call,
    pub range: RangeId,
    pub parent: Option<Rc<CallNode>>,
}

/// `Call`: what the checker is doing.  A starting subset of upstream's ~25
/// constructors; it grows with the Wave 4 rules.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Call {
    CheckClause(QNameId, u32),
    CheckRHS,
    CheckExpr,
    CheckDataDef(QNameId),
    CheckRecDef(QNameId),
    CheckConstructor(QNameId),
    CheckFunDefCall(QNameId),
    CheckTargetType,
    IsTypeCall,
    InferVar,
    InferDef(QNameId),
    CheckArguments,
    ScopeCheckDeclaration,
    ModuleContents,
    SetRange,
}

/* -------------------------------------------------------------------------- */
/* Reduction permissions                                                      */
/* -------------------------------------------------------------------------- */

/// `AllowedReductions`.  §4.4.
///
/// Hand-rolled rather than using the `bitflags` crate: `agda-tc` has no such
/// dependency and this is twenty lines.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AllowedReductions(pub u16);

impl AllowedReductions {
    pub const PROJECTION: AllowedReductions = AllowedReductions(1);
    pub const INLINE: AllowedReductions = AllowedReductions(2);
    pub const COPATTERN: AllowedReductions = AllowedReductions(4);
    pub const FUNCTION: AllowedReductions = AllowedReductions(8);
    pub const RECURSIVE: AllowedReductions = AllowedReductions(16);
    pub const LEVEL: AllowedReductions = AllowedReductions(32);
    pub const TYPE_LEVEL: AllowedReductions = AllowedReductions(64);
    pub const UNCONFIRMED: AllowedReductions = AllowedReductions(128);
    pub const NON_TERMINATING: AllowedReductions = AllowedReductions(256);

    /// `allReductions`: everything except `NonTerminatingReductions`.
    ///
    /// ```haskell
    /// allReductions       = SmallSet.delete NonTerminatingReductions reallyAllReductions
    /// reallyAllReductions = SmallSet.total
    /// ```
    ///
    /// It deletes **one** flag, not two.  This constant used to omit
    /// [`Self::UNCONFIRMED`] (bit 128) as well, which is a different set:
    /// `UnconfirmedReductions` is what permits unfolding a function whose
    /// termination has not *yet* been decided, and upstream's default allows
    /// it precisely because `funTerminates` is `Nothing` for every function
    /// between the point `Rules/Def.hs` adds it and the point `mutualChecks`
    /// runs `checkTermination_` at the end of its block.  Without the bit,
    /// such a function is inert for the rest of its own block and
    /// `Set' = Set; record T : Set'` fails with `UnequalTerms`.
    ///
    /// Omitting it is also *not* the conservative direction, which is why it
    /// is a fix rather than a deliberate restriction: it does not stop an
    /// unchecked function from being accepted, only from being *used*.  The
    /// guard against accepting one is `rules::decl::check_termination`.
    pub const ALL: AllowedReductions = AllowedReductions(1 + 2 + 4 + 8 + 16 + 32 + 64 + 128);
    pub const NONE: AllowedReductions = AllowedReductions(0);

    #[inline]
    pub const fn contains(self, f: AllowedReductions) -> bool {
        self.0 & f.0 == f.0
    }
    #[inline]
    pub const fn union(self, f: AllowedReductions) -> AllowedReductions {
        AllowedReductions(self.0 | f.0)
    }
    #[inline]
    pub const fn without(self, f: AllowedReductions) -> AllowedReductions {
        AllowedReductions(self.0 & !f.0)
    }
}

/// `ReduceDefs`.  §4.4.  `Arc` rather than `Rc` only because the same set is
/// shared by every clone of the environment; it is never sent across threads.
#[derive(Clone, Debug, Default)]
pub enum ReduceDefs {
    #[default]
    Everything,
    OnlyReduceDefs(Rc<rustc_hash::FxHashSet<QNameId>>),
    DontReduceDefs(Rc<rustc_hash::FxHashSet<QNameId>>),
}

/* -------------------------------------------------------------------------- */
/* The environment                                                            */
/* -------------------------------------------------------------------------- */

/// `TCEnv`'s boolean fields, packed.
///
/// §2.2: upstream's `TCEnv` has 53 fields, roughly 20 of them `Bool`, and both
/// upstream (#8473) and Mikan pack them into a `Flags64`.  We do the same, so
/// that `TCEnv` stays memcpy-cloneable.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct EnvFlags(pub u64);

macro_rules! env_flags {
    ($($(#[$m:meta])* $get:ident / $set:ident = $bit:expr;)*) => {
        impl EnvFlags {
            $(
                $(#[$m])*
                #[inline]
                pub const fn $get(self) -> bool {
                    self.0 & (1u64 << $bit) != 0
                }
                $(#[$m])*
                #[inline]
                pub fn $set(&mut self, b: bool) {
                    if b {
                        self.0 |= 1u64 << $bit;
                    } else {
                        self.0 &= !(1u64 << $bit);
                    }
                }
            )*
        }
    };
}

env_flags! {
    /// `envAbstractMode` is not a bool; this is `envMakeCase`.
    make_case / set_make_case = 0;
    /// `envSolvingConstraints`: are we currently in the constraint solver?
    solving_constraints / set_solving_constraints = 1;
    /// `envCheckingWhere`.
    checking_where / set_checking_where = 2;
    /// `envAssignMetas`: may `assign` solve metas, or must it postpone?
    assign_metas / set_assign_metas = 3;
    /// `envSimplification`.
    simplification / set_simplification = 4;
    /// `envAllowDestructiveUpdate`.
    allow_destructive_update / set_allow_destructive_update = 5;
    /// `envExpandLast`: expand trailing implicit arguments?
    expand_last / set_expand_last = 6;
    /// `envInsideDotPattern`.
    inside_dot_pattern / set_inside_dot_pattern = 7;
    /// `envCompareBlocked`.
    compare_blocked / set_compare_blocked = 8;
    /// `envPrintDomainFreePi`.
    print_domain_free_pi / set_print_domain_free_pi = 9;
    /// `envPrintMetasBare`.
    print_metas_bare / set_print_metas_bare = 10;
    /// `envInsideCase`.
    inside_case / set_inside_case = 11;
    /// `envIsDebugPrinting`: guards the debug machinery against recursion.
    is_debug_printing / set_is_debug_printing = 12;
    /// `envSyntacticEqualityFuel` is exhausted.
    no_syntactic_equality / set_no_syntactic_equality = 13;
    /// `envActiveBackendName` is set (the name itself is cold).
    has_active_backend / set_has_active_backend = 14;
    /// `envCurrentlyElaborating`.
    currently_elaborating / set_currently_elaborating = 15;
    /// `envFoldLetBindings`.
    fold_let_bindings / set_fold_let_bindings = 16;
    /// `envInjectivityDepth` has been exhausted.
    no_injectivity / set_no_injectivity = 17;
    /// `stPostponeInstanceSearch`: hold instance search until the enclosing
    /// application has finished elaborating.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream keeps this in the *state* and scopes it with
    /// `locallyTCState`; here it is an environment flag, which is the same
    /// scoping with the restore done by the borrow checker instead of by a
    /// combinator.  Nothing reads it across a `localTC` boundary that upstream
    /// would not also have restored.
    ///
    /// # Why it exists, in one example
    ///
    /// `w = meth (cons true nil)` inserts `?A : Set` and the instance meta
    /// `?c : Cls ?A` *before* the visible argument is checked.  Checking
    /// `cons true nil` assigns a meta, `assign` calls `wakeupConstraints`, and
    /// the awake `FindInstance` on `?c` runs — with `?A` still unsolved.  At
    /// that moment `Cls ?A` matches *every* instance of `Cls`, so the search
    /// sees an ambiguity that does not exist and parks forever.  Upstream's
    /// `postponeInstanceConstraints` (`Rules/Application.hs:125`) is what stops
    /// that: while the flag is set `findInstance'` refuses to search, and the
    /// wrapper flushes every held instance constraint when the application is
    /// done and `?A` is `List Bool`.
    postpone_instance_search / set_postpone_instance_search = 18;
}

/// The cold half of `TCEnv`.
///
/// §2.2, following Mikan's hot/cold split: everything read once per
/// declaration rather than once per reduction step lives behind one `Rc`, so
/// that cloning the environment is a memcpy plus one refcount bump.
///
/// # What is deferred
///
/// Upstream has 53 `TCEnv` fields.  The ones here are the ones something in
/// Waves 1–3 reads.  Options (`envPragmaOptions` etc.), highlighting, the
/// backend name and the interactive-mode fields are Wave 4 additions and go
/// here, not in the hot struct.
#[derive(Clone, Debug, Default)]
pub struct ColdEnv {
    /// `envModuleNestingLevel`.
    pub module_nesting_level: u32,
    /// `envCurrentModule`.
    pub current_module: Option<ModuleId>,
    /// `envMutualBlock`.
    pub mutual_block: Option<crate::monad::state::MutualId>,
    /// `envRange` and `envHighlightingRange`.
    pub range: RangeId,
    pub highlighting_range: RangeId,
    /// `envModality`.
    pub modality: Modality,
    /// `envAbstractMode`.
    pub abstract_mode: AbstractMode,
    /// `envReduceDefs`.
    pub reduce_defs: ReduceDefs,
    /// `envWorkingOnTypes`: set by [`crate::rules::modality::work_on_types`].
    ///
    /// Read by [`crate::rules::term::unfold_inlined`], which, like upstream,
    /// does not inline in types "to avoid unfolding of goals".
    pub working_on_types: bool,
    /// `envInjectivityDepth`.
    pub injectivity_depth: u32,
    /// `envInstanceDepth`: how many nested instance searches deep we are.
    ///
    /// Here rather than in [`TCEnv`] itself because `TCEnv` is cloned on every
    /// `localTC` and §2.2 budgets it at 96 bytes, which the assertion below
    /// `TCEnv` pins; `ColdEnv` is behind an `Rc` and is the same place
    /// `injectivity_depth` — the other recursion fuse of exactly this shape —
    /// already lives.  Read and bumped by
    /// [`crate::instance_arguments`]'s `check_depth`, which is upstream's
    /// `locallyTC eInstanceDepth succ`.
    pub instance_depth: u32,
    /// The scratch watermark the *outermost* instance search took, or `None`
    /// outside one.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream has no such field: `checkDepth` bounds the search's depth and
    /// nothing bounds its memory, because GHC's heap is one heap and Agda's
    /// answer to running out of it is the RTS's.  This port allocates instance
    /// search's intermediate terms into the scratch tier, which is reclaimed
    /// only when the enclosing problem ends, so `maxInstanceSearchDepth` ×
    /// (bytes per level) is a memory ceiling nobody chose — 300 MiB on
    /// `test/Succeed/ImproveInertRHS.agda`, measured.  Carrying the outermost
    /// mark down the nesting is what lets
    /// [`crate::instance_arguments`]'s `check_depth` bound the *search*'s
    /// allocation rather than one level's.  Here rather than in [`TCEnv`] for
    /// the same reason `instance_depth` is: `TCEnv` is cloned on every
    /// `localTC` and §2.2 budgets it at 96 bytes.
    pub instance_scratch_start: Option<crate::syntax_internal::ScratchMark>,
    /// `envSyntacticEqualityFuel`: `None` means unlimited.
    pub syntactic_equality_fuel: Option<u32>,
    /// `envCheckingWhere`'s associated name, if any.
    pub anonymous_module: Option<ModuleId>,
    /// `eGeneralizeMetas`: whether a meta created here is a candidate for
    /// generalisation, and if so which kind.  See
    /// [`crate::generalize`].
    pub generalize_metas: crate::generalize::DoGeneralize,
    /// `eGeneralizedVars`: the metavariable standing for each generalisable
    /// `variable` mentioned by the thing being checked.
    ///
    /// `None` outside a [`crate::generalize::generalize_type`] bracket, which
    /// is what makes a `variable` used where nothing can generalise it a
    /// refusal rather than a silent accept.
    pub generalized_vars: Option<std::rc::Rc<crate::generalize::GeneralizedVars>>,
}

/// `AbstractMode`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum AbstractMode {
    /// Abstract definitions cannot be reduced.
    #[default]
    AbstractMode,
    /// Abstract definitions can be reduced.
    ConcreteMode,
    /// Abstract definitions are treated as their own type.
    IgnoreAbstractMode,
}

/// `TCEnv`: the reader half of `TCM`.
///
/// Cloned on every `localTC`, so it must stay small and memcpy-cheap.  §2.2
/// budgets ~96 bytes; the assertion below pins it.
#[derive(Clone, Debug)]
pub struct TCEnv {
    /// `envContext`.  The one field that must not be a plain memcpy of a
    /// vector: it grows under every binder.  See [`Context`] — an `Rc`-linked
    /// persistent stack, so `add_context` is O(1) and `clone` is a refcount
    /// bump.
    pub context: Context,
    /// `envCurrentCheckpoint`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream also carries `envCheckpoints :: Map CheckpointId Substitution`
    /// *in the environment*, and re-substitutes all of it on every new
    /// checkpoint.  Here the checkpoint tree lives in `TCState` (it is
    /// monotone) and stores each substitution relative to its parent, so the
    /// environment needs only the current id.  See
    /// [`crate::monad::context::Checkpoints`] for why.
    pub current_checkpoint: CheckpointId,
    /// Set while the clauses of a **flattened** pattern-matching-lambda system
    /// are checked (see `rules::def`'s `flatten_gamma`): the checkpoint the
    /// lambda was checked at, and `|Γ|`, the number of leading clause patterns
    /// that stand for that context.  `check_clause` reads it to reproduce
    /// upstream's `updateContext paramSub`, and clears it for everything
    /// nested inside the clause.
    pub flattened_gamma: Option<(CheckpointId, usize)>,
    /// `envAllowedReductions`.
    pub allowed_reductions: AllowedReductions,
    /// §6.1 item 3: the depth counter that turns an unbounded recursion into
    /// [`TCErr::DepthExceeded`] rather than a SIGSEGV.
    pub call_depth: u16,
    pub flags: EnvFlags,
    /// `envActiveProblems`.
    pub active_problems: Option<Rc<Box<[ProblemId]>>>,
    /// `envLetBindings`.
    pub let_bindings: Option<Rc<LetBindings>>,
    /// **Added by Wave 4.**  Which abstract [`NameId`] each context slot and
    /// each `let` binding belongs to.
    ///
    /// # Why this is not in [`Context`]
    ///
    /// Upstream's `envContext` is `[Dom (Name, Type)]` and `getVarInfo` looks a
    /// variable up by its `NameId`.  A [`CxEntry`] here carries only a
    /// `Symbol`, because that is all the *reducer* and the *printer* need, and
    /// widening it to 12 bytes would cost every context operation in the crate.
    /// So the name↔slot correspondence lives beside the context, in the same
    /// `Rc`-linked shape, and only the elaborator pays for it.
    ///
    /// It also carries `let`-bound names, which occupy no context slot at all
    /// (upstream keeps them in `envLetBindings` and resolves them to their
    /// *value*, not to a variable).  One stack serves both because a lookup has
    /// to walk them interleaved to get shadowing right.
    pub vars: Option<Rc<crate::rules::VarStack>>,
    /// `envCall`: what we are doing, for error messages.
    pub call: Option<Rc<CallNode>>,
    pub cold: Rc<ColdEnv>,
}

/// `envLetBindings`.
#[derive(Clone, Debug, Default)]
pub struct LetBindings {
    pub bindings: Vec<(QNameId, Persistent<TermId>, Persistent<Type>)>,
}

impl Default for TCEnv {
    fn default() -> Self {
        TCEnv {
            context: Context::empty(),
            current_checkpoint: CheckpointId::ROOT,
            flattened_gamma: None,
            allowed_reductions: AllowedReductions::ALL,
            call_depth: 0,
            flags: {
                let mut f = EnvFlags::default();
                // Upstream's defaults: `envAssignMetas = True`,
                // `envExpandLast = ExpandLast`, `envFoldLetBindings = True`.
                f.set_assign_metas(true);
                f.set_expand_last(true);
                f.set_fold_let_bindings(true);
                f
            },
            active_problems: None,
            let_bindings: None,
            vars: None,
            call: None,
            cold: Rc::new(ColdEnv::default()),
        }
    }
}

/// §2.2 budgets ~96 bytes for the environment.  If this fires, something was
/// added to the hot struct that belongs in [`ColdEnv`].
const _: () = assert!(std::mem::size_of::<TCEnv>() <= 96);

/* -------------------------------------------------------------------------- */
/* The monad carrier                                                          */
/* -------------------------------------------------------------------------- */

/// The `TCM` carrier: mutable state plus a by-value environment.
///
/// §2.2.  The convention every function in the crate follows is
///
/// ```text
/// pub fn check_expr(tc: &mut Tc<'_>, e: ExprId, t: Type) -> TCM<TermId>
/// ```
///
/// `tc` first, then arguments, `TCM<_>` out.  No traits, no generics over the
/// monad, no `impl MonadTCM`.
///
/// # `TCM` is the front end's monad too
///
/// `Agda.Syntax.Scope.Monad` (1168 lines) and
/// `Agda.Syntax.Translation.ConcreteToAbstract` (4219 lines) both run in `TCM`
/// upstream, and both are unported.  `ConcreteToAbstract` is **absent from
/// TYPECHECKER-DESIGN §5's wave plan entirely**, so nothing in that document
/// constrains this, and it is 5387 lines that will be written against this
/// type.  The intended entry point is
///
/// ```text
/// pub fn scope_check_module(
///     tc: &mut Tc<'_>,
///     m: &agda_syntax::concrete::Module,
/// ) -> TCM<agda_syntax::abstract_syntax::Module>
/// ```
///
/// Three properties make that work, and they are deliberate rather than
/// accidental — do not break them:
///
/// 1. **A `Tc` is usable with an empty state.**  `TCState::new()` has no
///    signature entries, no metas, no constraints and no checkpoints beyond the
///    root, and nothing in `Tc`'s construction or in [`Tc::scoped`],
///    [`Tc::trace_call`] or the speculation combinators touches any of them.  A
///    scope checker never has to fabricate a `Definition` to get started.
/// 2. **Errors do not require the type checker.**  [`TypeError::ScopeError`]
///    carries a concrete-syntax complaint with no [`QNameId`] and no term, so
///    the front end can fail before anything is interned.
/// 3. **The journal works without metas.**  [`try_speculative`] is useful to a
///    scope checker (trying an interpretation of an operator application and
///    backing out) and its rollback does not assume a meta store.
///
/// The test `a_scope_checker_can_use_the_monad` pins all three.
pub struct Tc<'a> {
    pub st: &'a mut crate::monad::state::TCState,
    /// By value: `Clone` is a ~88-byte memcpy plus a few refcount bumps.
    pub env: TCEnv,
}

impl<'a> Tc<'a> {
    pub fn new(st: &'a mut crate::monad::state::TCState) -> Tc<'a> {
        Tc {
            st,
            env: TCEnv::default(),
        }
    }

    /// `localTC f m`: run `k` with a modified environment.
    ///
    /// The environment is restored on both `Ok` and `Err`.  It is *not*
    /// restored on an unwind, which is fine and deliberate: the release
    /// profile is `panic = "abort"` (see the workspace `Cargo.toml`), so a
    /// panic never resumes.
    pub fn scoped<R>(&mut self, f: impl FnOnce(&mut TCEnv), k: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.env.clone();
        f(&mut self.env);
        let r = k(self);
        self.env = saved;
        r
    }

    /// `localTC` for a single flag.
    pub fn with_flag<R>(
        &mut self,
        set: impl FnOnce(&mut EnvFlags, bool),
        b: bool,
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.scoped(|e| set(&mut e.flags, b), k)
    }

    /// `traceCall`: push a call frame, for error messages and the §6.1 goal
    /// naming, and check the depth limit while we are here.
    pub fn trace_call<R>(&mut self, call: Call, k: impl FnOnce(&mut Self) -> TCM<R>) -> TCM<R> {
        if self.env.call_depth as u32 >= self.st.depth_limit() {
            return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
                what: "type-checker call stack",
                limit: self.st.depth_limit(),
                call: self.env.call.clone(),
            })));
        }
        let range = self.env.cold.range;
        self.scoped(
            |e| {
                e.call = Some(Rc::new(CallNode {
                    call,
                    range,
                    parent: e.call.take(),
                }));
                e.call_depth += 1;
            },
            k,
        )
    }

    /// Run `k` and assert in debug builds that it did not mutate any
    /// backtrackable state.
    ///
    /// This is the replacement for upstream's `ReduceM` being a pure reader
    /// over an immutable snapshot; see the module-level design call.  Wrap
    /// reducer entry points in it.
    pub fn assert_no_state_mutation<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        let before = self.st.journal_len();
        let r = k(self);
        debug_assert_eq!(
            before,
            self.st.journal_len(),
            "a function declared free of state mutation journaled an undo record"
        );
        r
    }
}

/* -------------------------------------------------------------------------- */
/* Speculation                                                                */
/* -------------------------------------------------------------------------- */

/// `tryConversion` / `speculateMetas`: run `f`, and undo its state changes if
/// it fails.
///
/// # The `PatternErr` asymmetry is deliberate.  Do not "fix" it.
///
/// Upstream's `catchError` explicitly does **not** roll back on `PatternErr`:
///
/// ```haskell
/// catchError m h = TCM $ \ r e -> do
///     oldState <- liftIO $ Strict.readIORef r
///     unTCM m r e `catchIO` \err -> do
///       case err of
///         PatternErr{} -> return ()          -- NOTE: no rollback for PatternErr
///         _            -> ...restore...
/// ```
///
/// This is load-bearing in two places:
///
/// * `attemptPruning` commits its pruning side effects and *then* throws
///   `PatternErr`.  Rolling back would throw the pruning away.
/// * `compareMetas` relies on the first assignment attempt's pruning surviving
///   into the second, which is why it re-checks `isInstantiatedMeta`
///   (Agda issue **#2978**).
///
/// There is a comment in upstream's `Base.hs` recording that restoring state on
/// pattern violations cost **+20% on the standard library**.  §8 ranks
/// "the `PatternErr`-does-not-roll-back asymmetry gets cleaned up" as risk 4.
///
/// So: `Err(PatternErr)` keeps the state and returns `None`; any other error
/// rolls back and returns `None`; success commits.
pub fn try_speculative<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> Option<T> {
    let mark = tc.st.undo_mark();
    match f(tc) {
        Ok(v) => {
            tc.st.commit(mark);
            Some(v)
        }
        Err(TCErr::PatternErr(_)) => {
            // Deliberately no rollback.  See the doc comment: issue #2978 and
            // the +20% measurement.
            tc.st.commit(mark);
            None
        }
        Err(_) => {
            tc.st.rollback(mark);
            None
        }
    }
}

/// `catchPatternErr`: handle a blocked computation.
///
/// Upstream uses `catchError_`, which **never rolls back at all**.  There is
/// therefore no mark taken here, and that is the whole point of having this as
/// a separate combinator from [`try_speculative`]: the two are not
/// interchangeable.
pub fn catch_pattern_err<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
    h: impl FnOnce(&mut Tc<'_>, Blocker) -> TCM<T>,
) -> TCM<T> {
    match f(tc) {
        Err(TCErr::PatternErr(b)) => h(tc, b),
        other => other,
    }
}

/// `localTCStateSavingWarnings`: roll back, but keep the warnings the
/// discarded computation produced.
///
/// §2.3 lists `stPostTCWarnings` as "restored-then-reapplied" — upstream has an
/// explicit combinator for it, because a speculative branch that fails still
/// wants to report what it noticed.
pub fn try_speculative_keeping_warnings<T>(
    tc: &mut Tc<'_>,
    f: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> Option<T> {
    let mark = tc.st.undo_mark();
    let warnings_before = tc.st.warning_count();
    match f(tc) {
        Ok(v) => {
            tc.st.commit(mark);
            Some(v)
        }
        Err(TCErr::PatternErr(_)) => {
            tc.st.commit(mark);
            None
        }
        Err(_) => {
            let kept = tc.st.take_warnings_since(warnings_before);
            tc.st.rollback(mark);
            tc.st.reapply_warnings(kept);
            None
        }
    }
}

/// `__IMPOSSIBLE__`.
#[track_caller]
pub fn impossible<T>() -> TCM<T> {
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: None,
        range: RangeId::NONE,
        context: ContextId::EMPTY,
        checkpoint: CheckpointId::ROOT,
        kind: TypeError::Impossible(std::panic::Location::caller()),
    })))
}

/// `patternViolation`: "I need more information", the reducer's and the
/// unifier's only channel for blocking.
pub fn pattern_violation<T>(b: Blocker) -> TCM<T> {
    Err(TCErr::PatternErr(b))
}

/* -------------------------------------------------------------------------- */
/* Metavariables                                                              */
/* -------------------------------------------------------------------------- */

/// `Judgement`: what a metavariable is.
#[derive(Clone, PartialEq, Debug)]
pub enum Judgement {
    /// `HasType`: `?x : A`.
    HasType {
        cmp: Comparison,
        /// `jMetaType`.  A [`Teletype`], not a `Type` — see there.
        ty: Teletype,
    },
    /// `IsSort`: `?x` is a sort, with `jMetaType` its type.
    IsSort { ty: Teletype },
}

/// `Frozen`: may this meta still be solved?
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Frozen {
    #[default]
    Instantiable,
    Frozen,
}

/// `MetaKind`, upstream's `MetaInstantiation`-carried classification.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MetaKind {
    Normal,
    /// An instance argument still looking for a candidate.
    Instance,
    /// A meta standing for a sort.
    Sort,
}

/// `MetaInstantiation`.
#[derive(Clone, PartialEq, Debug)]
pub enum MetaInstantiation {
    /// `OpenMeta`.
    OpenMeta(MetaKind),
    /// `InstV`: solved.  The payload is the (telescope, body) pair upstream
    /// calls `Instantiation`; see [`crate::monad::state::MetaStore::instantiate`]
    /// for why it is not a closed lambda.
    InstV(crate::monad::state::InstantiationId),
    /// `BlockedConst`.
    BlockedConst(Persistent<TermId>),
    /// `PostponedTypeCheckingProblem`.
    PostponedTypeCheckingProblem(crate::monad::state::ProblemClosureId),
}

impl MetaInstantiation {
    /// `isOpenMeta` (`TypeChecking/Monad/MetaVars.hs:785`).
    ///
    /// **Only `InstV` is closed.**  A `PostponedTypeCheckingProblem` meta is
    /// *open*: it has no solution yet, `instantiate` cannot unfold it, and
    /// something still has to run its problem before it gets one.  Upstream
    /// spells that out with its own line
    /// (`isOpenMeta PostponedTypeCheckingProblem{} = True`), and the omission
    /// here was a non-termination, not a cosmetic divergence:
    ///
    /// `occurs::meta_check`'s "cannot promote this meta's modality" arm throws
    /// `patternViolation (unblockOnMeta m)`.  With `Postponed` counted as
    /// closed, [`crate::constraints::update_blocker`] rewrote that blocker to
    /// `alwaysUnblock`, `add_constraint` filed the `ValueCmp` on the *awake*
    /// queue, and `solve_awake_constraints` drained it straight back into the
    /// same violation — with no state change, forever.  Measured on
    /// `~/agda/test/Succeed/SameMeta.agda`: ~6 000 `ValueCmp`s filed per
    /// second, every one of them on `alwaysUnblock`, each one re-running
    /// `assign` on the identical pair and failing on the identical
    /// `UnblockOnMeta ?28` where `?28` was `PostponedTypeCheckingProblem`.
    pub fn is_open(&self) -> bool {
        !matches!(self, MetaInstantiation::InstV(_))
    }
}

/// `MetaVariable`.  §3.1 targets 48 bytes or less.
///
/// # Deviation from the Haskell original
///
/// * `mvInfo.miClosRange` is the [`Closure`] disaster of §1.8; here `info` is
///   four handles.
/// * `mvListeners` is gone entirely.  Upstream's `Listener` is
///   `EtaExpand MetaId | CheckConstraint Nat ProblemConstraint`, and both are
///   expressible as entries in the constraint wake-up index (§3.3) — where
///   they also stop accumulating silent duplicates, which they do upstream
///   because `Eq`/`Ord` on `Listener` ignore the embedded constraint.
/// * `mvPermutation` and the name suggestion are absent on the overwhelming
///   majority of metas, so they live in a side table behind `aux`.
#[derive(Clone, PartialEq, Debug)]
pub struct MetaVariable {
    pub info: MetaInfo,
    pub judgement: Judgement,
    pub instantiation: MetaInstantiation,
    pub priority: i16,
    pub frozen: Frozen,
    pub kind: MetaKind,
    pub twin: Option<MetaId>,
    /// `0` = none: the permutation and the name suggestion, in a side table.
    pub aux: MetaAuxId,
}

/// `MetaInfo`, with the closure replaced by handles.
// Not `Copy`: `agda_syntax::common::Modality` is a four-field record with no
// `Copy` impl.  A `MetaInfo` is written once at meta creation and read on the
// error path, so cloning it is not on any hot path.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct MetaInfo {
    pub context: ContextId,
    pub checkpoint: CheckpointId,
    pub scope: ScopeId,
    pub range: RangeId,
    pub modality: Modality,
    /// `miGeneralizable`.
    pub generalizable: bool,
}

/// Handle into the meta side table.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct MetaAuxId(pub u32);

impl MetaAuxId {
    pub const NONE: MetaAuxId = MetaAuxId(0);
}

/// `RAGDA_DEBUG_CONSTRAINTS`: trace meta assignments, constraint solving and
/// problem wake-ups to stderr.  A developer diagnostic with no upstream
/// counterpart (upstream has `-v tc.constr:…`); read once and cached, because
/// it is consulted on hot paths.
#[must_use]
pub fn debug_constraints_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RAGDA_DEBUG_CONSTRAINTS").is_some())
}

/// `SplitError` (`TypeChecking/Monad/Base.hs`), the reasons a split in a
/// left-hand side or in coverage checking can fail.
///
/// Only the constructors with a raise site are here.  Upstream's
/// `errorNameString` joins the outer and inner constructor with a dot, so the
/// tag a golden records is [`SplitError::error_name`], never the bare
/// `SplitError`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitError {
    /// `NotADatatype (Closure Type)`: the type being split on is not a data
    /// or record type (`Rules/LHS.hs` `isDataOrRecordType`'s `notData`).
    NotADatatype,
}

impl SplitError {
    /// `errorNameString` for `SplitError e`.
    pub fn error_name(self) -> &'static str {
        match self {
            SplitError::NotADatatype => "SplitError.NotADatatype",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// §2.5's budget is 32 bytes so that `Result<_, TCErr>` fits in two
    /// registers; `PatternErr` is thrown and caught in the innermost loop of
    /// conversion checking and must not allocate.
    #[test]
    fn tc_err_is_two_registers() {
        assert!(
            std::mem::size_of::<TCErr>() <= 32,
            "TCErr is {} bytes; box a payload",
            std::mem::size_of::<TCErr>()
        );
        assert!(std::mem::size_of::<TCM<()>>() <= 32);
        assert!(std::mem::size_of::<TCM<TermId>>() <= 32);
        // `PatternErr` holds its blocker inline, so throwing one is free.
        assert!(std::mem::size_of::<Blocker>() <= 24);
    }

    #[test]
    fn env_is_memcpy_cheap() {
        assert!(
            std::mem::size_of::<TCEnv>() <= 96,
            "TCEnv is {} bytes; move something into ColdEnv",
            std::mem::size_of::<TCEnv>()
        );
    }

    #[test]
    fn env_flags_are_independent() {
        let mut f = EnvFlags::default();
        assert!(!f.solving_constraints());
        f.set_solving_constraints(true);
        f.set_inside_case(true);
        assert!(f.solving_constraints() && f.inside_case());
        f.set_solving_constraints(false);
        assert!(!f.solving_constraints() && f.inside_case());
    }

    #[test]
    fn allowed_reductions_is_a_lattice() {
        let a = AllowedReductions::FUNCTION.union(AllowedReductions::PROJECTION);
        assert!(a.contains(AllowedReductions::FUNCTION));
        assert!(!a.contains(AllowedReductions::LEVEL));
        assert!(!a
            .without(AllowedReductions::FUNCTION)
            .contains(AllowedReductions::FUNCTION));
        assert!(AllowedReductions::ALL.contains(AllowedReductions::RECURSIVE));
        // `allReductions = SmallSet.delete NonTerminatingReductions
        //                    reallyAllReductions` — **one** deletion.
        //
        // This assertion used to read "excludes the unsafe ones", plural, and
        // `ALL` omitted `UNCONFIRMED` as well.  That is a different set:
        // `UnconfirmedReductions` permits unfolding a function whose
        // termination has not *yet* been decided, which is the state every
        // function is in between `Rules/Def.hs` adding it and
        // `rules::decl::check_termination` deciding its block.
        assert!(
            !AllowedReductions::ALL.contains(AllowedReductions::NON_TERMINATING),
            "allReductions deletes NonTerminatingReductions"
        );
        assert!(
            AllowedReductions::ALL.contains(AllowedReductions::UNCONFIRMED),
            "allReductions deletes *only* NonTerminatingReductions"
        );
    }

    #[test]
    fn teletype_is_unpacked_by_construction() {
        use crate::syntax_internal::{Terms, Tier, Univ};
        let mut terms = Terms::new();
        let l = terms.closed_level(Tier::Persistent, 0);
        let sort = terms.univ_sort(Tier::Persistent, Univ::UType, l);
        let term = terms.sort_term(Tier::Persistent, sort);
        let ty = Type { sort, term };
        let t = Teletype::plain(ty);
        assert!(t.is_plain());
        assert_eq!(t.ty, ty);
        assert_eq!(t.arity(), 0);
    }

    /// `Closure` must be four handles plus the value — §1.8 item 1, "the
    /// single most important item" on the retention list.  Upstream's carries
    /// a whole `Signature`, `TCEnv` and `ScopeInfo`.
    #[test]
    fn a_closure_is_four_handles() {
        assert_eq!(
            std::mem::size_of::<Closure<()>>(),
            16,
            "a Closure must pin nothing but four 4-byte ids"
        );
    }

    /// The front end (`Scope.Monad`, `ConcreteToAbstract` — 5387 unported
    /// lines, and `ConcreteToAbstract` is not in §5's wave plan at all) runs in
    /// `TCM` with no signature and no metas.  This pins the three properties
    /// that make that possible; see the note on [`Tc`].
    #[test]
    fn a_scope_checker_can_use_the_monad() {
        use crate::monad::state::TCState;

        // A stand-in for `scope_check_module`, with the shape the front end
        // will actually have.
        fn scope_check(tc: &mut Tc<'_>, in_scope: bool) -> TCM<u32> {
            tc.trace_call(Call::ScopeCheckDeclaration, |tc| {
                // Property 3: speculation is available and does not assume a
                // meta store.
                let tried = try_speculative(tc, |tc| {
                    tc.st.warn(crate::monad::state::TCWarning {
                        name: "TestFixture",
                        range: RangeId::NONE,
                        message: "considered an interpretation".into(),
                    });
                    if in_scope {
                        Ok(7u32)
                    } else {
                        // Property 2: a scope error needs no QNameId, no term
                        // and no signature.
                        Err(TCErr::TypeError(Box::new(TypeErrorData {
                            call: tc.env.call.clone(),
                            range: RangeId::NONE,
                            context: ContextId::EMPTY,
                            checkpoint: CheckpointId::ROOT,
                            kind: TypeError::ScopeError(Box::new(ScopeErrorData {
                                name: "NotInScope",
                                range: RangeId::NONE,
                                message: "nope".into(),
                            })),
                        })))
                    }
                });
                tried.ok_or_else(|| {
                    TCErr::TypeError(Box::new(TypeErrorData {
                        call: None,
                        range: RangeId::NONE,
                        context: ContextId::EMPTY,
                        checkpoint: CheckpointId::ROOT,
                        kind: TypeError::ScopeError(Box::new(ScopeErrorData {
                            name: "NotInScope",
                            range: RangeId::NONE,
                            message: "nope".into(),
                        })),
                    }))
                })
            })
        }

        // Property 1: an empty state is enough.
        let mut st = TCState::new();
        assert_eq!(st.meta_count(), 0);
        let mut tc = Tc::new(&mut st);
        assert_eq!(scope_check(&mut tc, true).unwrap(), 7);
        assert!(matches!(
            scope_check(&mut tc, false),
            Err(TCErr::TypeError(d)) if matches!(d.kind, TypeError::ScopeError(_))
        ));
        // Still no metas, no definitions: the front end did not have to
        // fabricate any type-checker state to run.
        assert_eq!(st.meta_count(), 0);
        assert!(st.def_id(QNameId(0)).is_none());
    }

    /// The dialect is a runtime policy on the state, not a compile-time
    /// feature — PORTING.md forbids `#[cfg]` on a field, so both dialects must
    /// be reachable from one binary.
    #[test]
    fn both_dialects_are_reachable_from_one_binary() {
        use crate::dialect::DialectPolicy;
        use crate::monad::state::TCState;
        let agda = TCState::with_policy(DialectPolicy::agda());
        let mikan = TCState::with_policy(DialectPolicy::mikan());
        assert!(!agda.policy().is_mikan());
        assert!(mikan.policy().is_mikan());
        assert!(agda.policy().rewriting && !mikan.policy().rewriting);
    }
}


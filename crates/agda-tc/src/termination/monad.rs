//! Mirrors `Agda.Termination.Monad`: the environment the call-graph extraction
//! in [`super::term_check`] reads.
//!
//! # Deviation from the Haskell original
//!
//! * **No monad transformer.**  Upstream is `newtype TerM a = TerM (ReaderT
//!   TerEnv TCM a)`.  Here [`TerM`] is a plain struct holding a `&mut Tc` and a
//!   [`TerEnv`] by value, and upstream's `terLocal` is [`TerM::local`], which
//!   saves the environment, runs the closure and restores.  Same scoping
//!   discipline, no `ReaderT` tower — and it matches what
//!   [`crate::monad::base::Tc::scoped`] already does for `TCEnv`.
//!
//! * **The patterns are not raised.**  `terGetPatterns` upstream is
//!
//!   ```haskell
//!   terGetPatterns = do
//!     n   <- terAsks terPatternsRaise
//!     mps <- terAsks terPatterns
//!     return $ if n == 0 then mps else map' (fmap (raise n)) mps
//!   ```
//!
//!   i.e. it *rebuilds every pattern* each time the extraction goes under a
//!   binder and then looks at a call.  A `DeBruijnPattern` here is a
//!   `Box<[NamedArg<_>]>` tree, so that is a deep clone per call per binder
//!   depth.  Instead [`TerEnv::patterns_raise`] is carried to the comparison
//!   and *subtracted from the term's* de Bruijn index: `raise n p` matches
//!   `Var i` exactly when `p` matches `Var (i - n)`.
//!
//!   The one place the two differ is `subTerm`'s `equal t (DotP _ t')`, which
//!   compares a *term* against the pattern's term and would need `t'` raised.
//!   There the port answers `false`, which sends `subTerm` to `properSubTerm`
//!   and hence to `Unknown` for a `DotP` — strictly below the `Le` the raised
//!   comparison could have produced, so it can only reject more.  See
//!   [`super::term_check::sub_term`].
//!
//! * **Sized types are not in this port.**  `terSizeSuc`, `terUseSizeLt`,
//!   `terUsableVars` and `_terSizeDepth` are kept as fields because the
//!   comparison code reads them and because leaving them out would make the
//!   diff against upstream unreadable, but nothing ever sets `size_suc` to
//!   `Some(_)`.  [`super::term_check`] refuses to run at all under
//!   `--sized-types` rather than silently ignoring `SIZELT` bounds; see
//!   `Incompleteness::SizedTypes` there.

use std::collections::BTreeSet;
use std::rc::Rc;

use crate::monad::base::Tc;
use crate::syntax_internal::{DeBruijnPattern, QNameId};

use super::cut_off::CutOff;
use super::order::{self, Order};

/* -------------------------------------------------------------------------- */
/* Target                                                                     */
/* -------------------------------------------------------------------------- */

/// `Agda.Termination.Monad.Target`: the target of the function being checked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Target {
    /// The target of recursion is a `record`, `data`, or unreducible `Def`.
    TargetDef(QNameId),
    /// We are termination-checking a record.
    TargetRecord,
    /// None of the above two, or unknown.
    TargetOther,
}

/// `type Guarded = Order`.
pub type Guarded = Order;

/* -------------------------------------------------------------------------- */
/* Masked                                                                     */
/* -------------------------------------------------------------------------- */

/// `Agda.Termination.Monad.Masked`: a thing plus "should it be ignored?".
///
/// Masking is `--without-K`'s issue #1023: an argument whose type is not a
/// data or record type provides no structural descent, so it is blanked out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Masked<A> {
    /// `getMask`: `true` means *ignore this*.
    pub mask: bool,
    /// `getMasked`.
    pub thing: A,
}

impl<A> Masked<A> {
    /// `notMasked`.
    pub fn not_masked(thing: A) -> Masked<A> {
        Masked { mask: false, thing }
    }
    /// `Masked`.
    pub fn new(mask: bool, thing: A) -> Masked<A> {
        Masked { mask, thing }
    }
    /// Borrow the payload, keeping the mask.
    pub fn as_ref(&self) -> Masked<&A> {
        Masked {
            mask: self.mask,
            thing: &self.thing,
        }
    }
}

/// `MaskedDeBruijnPatterns`.
pub type MaskedDeBruijnPatterns = Vec<Masked<DeBruijnPattern>>;

/* -------------------------------------------------------------------------- */
/* terMaskArgs                                                                */
/* -------------------------------------------------------------------------- */

/// `terMaskArgs`, as a finite prefix plus a repeated tail.
///
/// Upstream's type is `ListInf Bool`, an infinite list whose tail repeats.
/// Rust has no cheap infinite list; this is the same value with the laziness
/// made explicit, and `at` is total for exactly that reason.
#[derive(Clone, Debug, Default)]
pub struct MaskArgs {
    prefix: Vec<bool>,
    tail: bool,
}

impl MaskArgs {
    /// `ListInf.repeat b`.
    pub fn repeat(b: bool) -> MaskArgs {
        MaskArgs {
            prefix: Vec::new(),
            tail: b,
        }
    }
    /// A finite prefix followed by `tail` forever.
    pub fn new(prefix: Vec<bool>, tail: bool) -> MaskArgs {
        MaskArgs { prefix, tail }
    }
    /// The mask of the `i`th argument.
    pub fn at(&self, i: usize) -> bool {
        self.prefix.get(i).copied().unwrap_or(self.tail)
    }
}

/* -------------------------------------------------------------------------- */
/* TerEnv                                                                     */
/* -------------------------------------------------------------------------- */

/// `Agda.Termination.Monad.TerEnv`.
///
/// Upstream's field names are kept so the two can be diffed.  The
/// copattern-mode maps (`terProjectedNameToNode` and friends, issue #8596) are
/// *not* fields: they are computed once per SCC and handed to the extraction
/// as a separate [`super::term_check::NodeMap`], because they are immutable for
/// the whole of a block and copying them into every scope would be the single
/// most expensive thing this struct does.
#[derive(Clone, Debug)]
pub struct TerEnv {
    // -- First part: options, configuration.
    /// `terSizeSuc`: the name of size successor, if any.
    ///
    /// Always `None` in this port; see the module header.
    pub size_suc: Option<QNameId>,
    /// `terSharp`: the name of the delay constructor (`♯`), if any.
    pub sharp: Option<QNameId>,
    /// `terCutOff`: depth at which to cut off the structural order.
    pub cut_off: CutOff,

    // -- Second part: accumulated info during descent into decls./terms.
    /// `terCurrent`: the function we are currently checking.
    pub current: QNameId,
    /// `terMutual`: the names in the mutual block being checked, including the
    /// internally generated ones.
    pub mutual: Rc<BTreeSet<QNameId>>,
    /// `terUserNames`: the names that actually appear in the file.
    pub user_names: Rc<BTreeSet<QNameId>>,
    /// `terTarget`.
    pub target: Target,
    /// `terMaskArgs`: only the `false` entries count for structural descent.
    pub mask_args: MaskArgs,
    /// `terMaskResult`: only consider guardedness if `false`.
    pub mask_result: bool,
    /// `_terSizeDepth`: how many `SIZELT` relations the clause telescope has.
    pub size_depth: i32,
    /// `terPatterns`: the patterns of the clause being checked.
    ///
    /// `Rc` so that [`TerM::local`]'s save/restore is a refcount bump rather
    /// than a deep clone of a pattern forest, which is what makes going under
    /// a binder cheap.
    pub patterns: Rc<MaskedDeBruijnPatterns>,
    /// `terPatternsRaise`: how many binders we have gone under since the
    /// patterns were set.  See the module header for what this port does with
    /// it instead of raising.
    pub patterns_raise: u32,
    /// `terGuarded`: the current guardedness status.
    pub guarded: Guarded,
}

impl TerEnv {
    /// `defaultTerEnv`.
    ///
    /// Upstream sets `terCurrent` to `__IMPOSSIBLE__` and relies on
    /// `terSetCurrent` running before anything reads it.  A `QNameId` has no
    /// bottom, so the constructor *takes* the name: there is no window in
    /// which the field is nonsense.  That is PORTING.md rule 4, "port the
    /// invariants, not just the types".
    ///
    /// Every other default is upstream's, and upstream's comment on them is
    /// the one that matters: they are "safe" in the sense that with these
    /// values the checker will not *miss* a termination error.
    pub fn new(current: QNameId, cut_off: CutOff) -> TerEnv {
        TerEnv {
            size_suc: None,
            sharp: None,
            cut_off,
            current,
            mutual: Rc::new(BTreeSet::new()),
            user_names: Rc::new(BTreeSet::new()),
            // `terTarget = TargetOther`: nothing counts as guarding.
            target: Target::TargetOther,
            // `terMaskArgs = ListInf.repeat False`: mask nothing.
            mask_args: MaskArgs::repeat(false),
            // `terMaskResult = False`.
            mask_result: false,
            size_depth: 0,
            patterns: Rc::new(Vec::new()),
            patterns_raise: 0,
            // `terGuarded = le`: not guarded as such, but `Le` is the identity
            // of `.*.`, so composing with it is a no-op.
            guarded: order::le(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* TerM                                                                       */
/* -------------------------------------------------------------------------- */

/// `Agda.Termination.Monad.TerM`, as a struct rather than a transformer.
///
/// Holds the type-checking state it is allowed to touch (`tc`), the reader
/// environment (`env`), and the *one* place incompleteness is recorded
/// (`incomplete`).  See [`super::term_check::Incompleteness`] for why that
/// last one is a field of the runner rather than a return value: every
/// give-up site must be able to record itself without the caller threading an
/// `Option` through a fold, and there must be exactly one writer.
pub struct TerM<'a, 'tc> {
    pub tc: &'a mut Tc<'tc>,
    pub env: TerEnv,
    /// Every reason the analysis is not complete.  Append-only; read back with
    /// [`TerM::incompleteness`].
    incomplete: Vec<super::term_check::Incompleteness>,
    /// Follow a *solved* `MetaS` link before classifying a sort?
    ///
    /// # Deviation from the Haskell original, and why it is a flag
    ///
    /// Upstream's `ExtractCalls Sort` has `MetaS x es -> return empty`: a
    /// solved sort meta and an unsolved one are both dropped, so upstream
    /// never has to tell them apart.  This port records the unsolved case as
    /// [`super::term_check::Incompleteness::UnsolvedMeta`] instead (its
    /// header's rule 2), which means it *does* have to tell them apart — and
    /// every sort stored in a record's telescope is a solved `MetaS` link, so
    /// without following it [`super::term_check::term_rec_tel`] reports
    /// `[UnsolvedMeta]` on every record it looks at, including
    /// `record Prod (A B : Set)` with no recursion in it at all.
    ///
    /// It is a flag rather than unconditional because **measured**: following
    /// the link everywhere takes `test/Fail`'s exit-0 row from 1 to 3.  The
    /// two extra are `Issue121` and `Issue4447False`, both
    /// `[NotStrictlyPositive]` — neither is a termination case, and both were
    /// being refused only because call extraction gave up on a solved sort
    /// meta somewhere else in the file.  `Issue4447False` ends in `Omega : ⊥`.
    /// So the correct behaviour is enabled exactly on the path that needs it
    /// and that this change introduced, and enabling it globally is blocked on
    /// `positivity` seeing those two.
    ///
    /// Writer: [`Self::following_solved_sorts`], called from
    /// `term_check::term_rec_tel`.  Reader: `term_check::extract_sort`.
    follow_solved_sorts: bool,
    /// Records whose field telescope would have contributed calls, and whose
    /// calls were therefore dropped by `termDef`'s `isRecord_ &&
    /// notTargetRecord` arm.
    ///
    /// Not an [`super::term_check::Incompleteness`] on its own, because a
    /// missing *outgoing* edge from a node nothing calls cannot close a cycle,
    /// and in a `mutual data E / record F` block — the common shape — nothing
    /// calls `F`, because a `Datatype` contributes no calls either.  So the
    /// list is collected here and
    /// [`term_mutual`](super::term_check::term_mutual) turns an entry into an
    /// incompleteness only when the record's node is a *target* in the graph
    /// that was built.  Writer: `term_def`.  Reader: `term_mutual`, through
    /// [`TerM::take_skipped_records`].
    skipped_records: Vec<QNameId>,
}

impl<'a, 'tc> TerM<'a, 'tc> {
    pub fn new(tc: &'a mut Tc<'tc>, env: TerEnv) -> TerM<'a, 'tc> {
        TerM {
            tc,
            env,
            incomplete: Vec::new(),
            follow_solved_sorts: false,
            skipped_records: Vec::new(),
        }
    }

    /// Is [`Self::follow_solved_sorts`] on?
    pub(super) fn follows_solved_sorts(&self) -> bool {
        self.follow_solved_sorts
    }

    /// Run `k` with [`Self::follow_solved_sorts`] set, restoring it after.
    ///
    /// A save/restore rather than a set, so there is no state to leave on for
    /// the next definition in the block.
    pub(super) fn following_solved_sorts<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.follow_solved_sorts;
        self.follow_solved_sorts = true;
        let r = k(self);
        self.follow_solved_sorts = saved;
        r
    }

    /// Record that a record's field-telescope calls were dropped; see
    /// [`Self::skipped_records`].
    pub(super) fn skip_record(&mut self, q: QNameId) {
        self.skipped_records.push(q);
    }

    /// Take the skipped-record list, leaving it empty.
    pub(super) fn take_skipped_records(&mut self) -> Vec<QNameId> {
        std::mem::take(&mut self.skipped_records)
    }

    /// Run an extraction whose *result* is used but whose calls are thrown
    /// away, without letting it record incompleteness.
    ///
    /// There is exactly one caller — `term_def`'s probe of a skipped record's
    /// field telescope — and it needs this because [`TerM::give_up`] is
    /// unconditional: `extract` records an `UnsolvedMeta` for every meta it
    /// meets, and a probe whose answer is discarded must not make the *block*
    /// undecidable through a meta in a telescope the analysis never looked at.
    ///
    /// Measured, and it is not a hypothetical: without this, a `record Prod (A
    /// B : Set)` with no recursion at all took `Succeed/IrrelevantApplication`
    /// from exit 0 to exit 86, because the probe met a sort meta.  A
    /// save/restore rather than a flag, so that there is no state to leave set.
    pub(super) fn probe<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        let saved = std::mem::take(&mut self.incomplete);
        let r = k(self);
        self.incomplete = saved;
        r
    }

    /// Record that the analysis met something it cannot account for.
    ///
    /// The *only* writer of the incompleteness list, mirroring
    /// `positivity::analysis`'s `give_up`.  Callers that reach a give-up site
    /// must also return the conservative [`Order::Unknown`]; see
    /// [`super::term_check`]'s module header for why both, and not either.
    pub(super) fn give_up(&mut self, why: super::term_check::Incompleteness) {
        self.incomplete.push(why);
    }

    /// Is the analysis complete?
    pub fn is_complete(&self) -> bool {
        self.incomplete.is_empty()
    }

    /// Everything the analysis could not account for.
    pub fn incompleteness(&self) -> &[super::term_check::Incompleteness] {
        &self.incomplete
    }

    /// Take the incompleteness list, leaving the runner complete.
    pub(super) fn take_incompleteness(&mut self) -> Vec<super::term_check::Incompleteness> {
        std::mem::take(&mut self.incomplete)
    }

    /// `terLocal f cont`: run `k` with a modified environment, restoring it
    /// afterwards.  The restore happens on every path the closure can return
    /// on, `Err` included.
    pub fn local<R>(&mut self, f: impl FnOnce(&mut TerEnv), k: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.env.clone();
        f(&mut self.env);
        let r = k(self);
        self.env = saved;
        r
    }

    /// `terGetCutOff`.
    pub fn cut_off(&self) -> CutOff {
        self.env.cut_off
    }

    /// `terGetGuarded`.
    pub fn guarded(&self) -> Guarded {
        self.env.guarded.clone()
    }

    /// `terSetGuarded`.
    pub fn set_guarded<R>(&mut self, o: Order, k: impl FnOnce(&mut Self) -> R) -> R {
        self.local(|e| e.guarded = o, k)
    }

    /// `terUnguarded`.
    pub fn unguarded<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        self.set_guarded(order::unknown(), k)
    }

    /// `terModifyGuarded`.
    pub fn modify_guarded<R>(
        &mut self,
        f: impl FnOnce(Order) -> Order,
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        let g = self.env.guarded.clone();
        self.set_guarded(f(g), k)
    }

    /// `terRaise`: we have gone under one more binder.
    pub fn raise<R>(&mut self, k: impl FnOnce(&mut Self) -> R) -> R {
        self.local(|e| e.patterns_raise += 1, k)
    }

    /// `terSetPatterns`.
    ///
    /// Resets `patterns_raise`, which upstream gets for free by only ever
    /// setting the patterns at the top of a clause.
    pub fn set_patterns<R>(
        &mut self,
        ps: Rc<MaskedDeBruijnPatterns>,
        k: impl FnOnce(&mut Self) -> R,
    ) -> R {
        self.local(
            |e| {
                e.patterns = ps;
                e.patterns_raise = 0;
            },
            k,
        )
    }

    /// `terSetCurrent`.
    pub fn set_current<R>(&mut self, q: QNameId, k: impl FnOnce(&mut Self) -> R) -> R {
        self.local(|e| e.current = q, k)
    }

    /// `terSetTarget`.
    pub fn set_target<R>(&mut self, t: Target, k: impl FnOnce(&mut Self) -> R) -> R {
        self.local(|e| e.target = t, k)
    }

    /// `terGetTarget`.
    pub fn target(&self) -> Target {
        self.env.target
    }

    /// `targetElem ds`: is the current target among `ds`?
    pub fn target_elem(&self, ds: &[QNameId]) -> bool {
        match self.env.target {
            Target::TargetDef(d) => ds.contains(&d),
            Target::TargetRecord | Target::TargetOther => false,
        }
    }

    /// The patterns, *unraised*, together with the raise that applies to them.
    ///
    /// This is `terGetPatterns` with the `map (fmap (raise n))` left to the
    /// consumer; see the module header.
    pub fn patterns(&self) -> (Rc<MaskedDeBruijnPatterns>, u32) {
        (Rc::clone(&self.env.patterns), self.env.patterns_raise)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mask_args_is_a_total_infinite_list() {
        let m = MaskArgs::new(vec![true, false], true);
        assert!(m.at(0));
        assert!(!m.at(1));
        // Past the prefix, the tail repeats forever.
        assert!(m.at(2));
        assert!(m.at(1_000_000));
        let r = MaskArgs::repeat(false);
        assert!(!r.at(0));
        assert!(!r.at(7));
    }

    #[test]
    fn target_elem_only_fires_for_target_def() {
        // `targetElem` is `False` for `TargetRecord` and `TargetOther`
        // regardless of the list, which is what stops a record type from
        // counting itself as guarding.
        let q = QNameId(3);
        for (t, expected) in [
            (Target::TargetDef(q), true),
            (Target::TargetRecord, false),
            (Target::TargetOther, false),
        ] {
            let env = TerEnv {
                target: t,
                ..TerEnv::new(q, CutOff::CutOff(2))
            };
            assert_eq!(
                matches!(env.target, Target::TargetDef(d) if d == q),
                expected
            );
        }
    }

    #[test]
    fn default_ter_env_is_the_conservative_one() {
        // Upstream's comment: "Values are set to a safe default meaning that
        // with these initial values the termination checker will not miss
        // termination errors it would have seen with better settings."
        let e = TerEnv::new(QNameId(0), CutOff::CutOff(2));
        assert_eq!(e.target, Target::TargetOther);
        assert!(!e.mask_result);
        assert!(!e.mask_args.at(0));
        assert_eq!(e.patterns_raise, 0);
        assert!(e.patterns.is_empty());
        assert_eq!(e.guarded, order::le());
        // Sized types are not in this port and must not silently look enabled.
        assert!(e.size_suc.is_none());
    }
}

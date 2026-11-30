//! Mirrors `Agda.TypeChecking.Free` (together with `Agda.TypeChecking.Free.Base`
//! and `.Free.Generic`, which upstream re-exports from it).
//!
//! # Where `VarSet` is, and what its crossover costs
//!
//! The original plan scheduled `Utils/VarSet.hs` as part of this module, but
//! by the time this was written `Agda.Utils.VarSet` had already been ported,
//! at the path the naming convention dictates: [`agda_utils::VarSet`].  So it
//! is used, not reimplemented: "do not invent a local duplicate" beats the
//! schedule.
//!
//! It has upstream's representation: a bitmask of `u64` words, with the
//! single-word case stored inline in a `SmallVec<[u64; 1]>` and therefore
//! allocation-free.
//!
//! **The crossover point is element 64.** A set is one word exactly when every
//! element is `< 64`, which upstream's own instrumentation puts at more than
//! 99.9999% of all sets allocated (0 of 200 million across 1lab and cubical;
//! 2,178 of 39 million in agda-stdlib). That is the number the whole design
//! rests on, and it is why `free_var_set` starting from
//! `agda_utils::VarSet::new()` and inserting small indices never touches the
//! allocator — asserted by
//! `free_variable_sets_of_shallow_terms_do_not_allocate` below.
//!
//! Measured cost of each path (`var_set_paths_microbenchmark`, `--release`, 2M
//! iterations; "big" is the same small set plus a single element 200, so this
//! is the cost of *crossing* the threshold, not of a genuinely large set):
//!
//! | operation | one word | two+ words |
//! |---|---|---|
//! | build 3-4 elements, then `len` + `member` | 8.0 ns | 23.4 ns |
//! | `union` | 16.7 ns | 28.0 ns |
//! | `difference` | 15.8 ns | 26.9 ns |
//! | `member` | 0.4 ns | 0.7 ns |
//! | `iter().sum()` | 2.2 ns | 4.2 ns |
//! | `strengthen 1` | 12.2 ns | 37.3 ns |
//! | `weaken 1` | 31.8 ns | 39.5 ns |
//! | `clone` | 10.3 ns | 20.8 ns |
//!
//! Two things in that table are worth the next reader's attention, and both
//! are in `agda_utils`, not here:
//!
//! * `weaken 1` on a one-word set costs almost as much as on a two-word one,
//!   because `agda_utils::VarSet::weaken` sizes its result at
//!   `len + word_shift + 1` words unconditionally — so weakening a one-word
//!   set spills past the inline capacity and *allocates*, and canonicalising
//!   back down to one word does not un-spill it. `raise` calls this on every
//!   substitution. Reproduced by the `#[ignore]`d
//!   `single_word_set_algebra_stays_inline` test below; reported to that
//!   file's owner.
//! * `union`/`difference`/`clone` on one word are 10-17 ns, where a
//!   `u64`-plus-overflow enum measures 2.9/3.0/0.0 ns for the same inputs —
//!   `SmallVec`'s clone has to branch on spilled-vs-inline, which defeats the
//!   elision. Also reported; it is a representation question for that file,
//!   not something to fix by forking the type here.
//!
//! This computes the free variables of a term, and — for the occurs check and
//! the unifier — *how* each one occurs: rigidly, flexibly (under a meta),
//! relevantly, and so on.  The rigid/strongly-rigid distinction is Jason Reed's
//! (PhD thesis 2009, p. 96): `x = t(x)` is unsolvable if `x` occurs *strongly
//! rigidly* in `t`, but may have a solution otherwise, e.g.
//!
//! ```text
//! x = \f -> suc (f (x (\ y -> k)))   has   x = \f -> suc (f (suc k))
//! ```
//!
//! Under coinductive constructors occurrences are never strongly rigid; neither
//! function types nor lambdas establish strong rigidity.  Only inductive
//! constructors do (issue #1271).
//!
//! # Deviation from the Haskell original
//!
//! Upstream's generic traversal ([`ComputeFree`] + `Free`) is a
//! `Reader r (Collect r)` where `Collect r` is a *lazy* monoid — `Any`, `All`,
//! or an `Endo` over a set/map.  Laziness is load-bearing there, in two ways:
//!
//! 1. **Short-circuiting.** `anyFreeVar` stops at the first hit only because
//!    `Any`'s `<>` is lazy in its second argument.  An eager `combine(a, b)` in
//!    Rust would traverse the whole term.  So the accumulator is not a monoid
//!    here: a query is a `&mut` state and [`ComputeFree::variable`] returns
//!    [`Flow`], an explicit stop signal.  Every upstream short-circuit is
//!    reproduced by a `Flow::Stop`, including the subtle one in
//!    `CollectSFII`'s `<>` (stop once the candidate set is empty), which
//!    [`set_rel_in_ignoring`] makes explicit.
//! 2. **Avoiding the accumulator entirely.** `Endo`, `oneShot` and
//!    `ExpandCase` exist upstream to keep GHC from building a closure chain
//!    per visited node.  Mutating a `&mut Q` needs none of that machinery, so
//!    `ExpandCase`, `StrictEndo`, `StrictFlipEndo` and `StrictReader` have no
//!    counterpart here.
//!
//! Rust's monomorphisation subsumes the `{-# SPECIALIZE #-}` pragmas: one
//! `FreeWalk<Q>` is generated per query, exactly as GHC's specialiser produces
//! one traversal per `ComputeFree` instance.
//!
//! `unSpine` is *emulated* rather than called; see [`FreeWalk::term`].
//!
//! # What is not here
//!
//! * `inRewVars`, `theRewVars`, `allRewVars` need `rewDom`/`RewDomRew` on
//!   `Dom`, and [`Dom`](crate::syntax_internal::Dom) has no rewrite field yet.
//! * `Free` instances for `NLPat`, `NLPType`, `NLPSort`, `RewriteHead`,
//!   `RewriteRule`, `LocalEquation` and `EqualityView`: none of those types
//!   exist yet (`Syntax.Internal` does not declare them and the rewriting
//!   subsystem is a later wave).  Adding them is a pure extension — one
//!   [`Free`] impl each, no change to anything here.

use crate::syntax_internal::{
    Abs, Blocker, Clause, ConHead, Dom, DomId, Elim, Level, LevelId, Sort, SortId, Subst,
    SubstId, Tele, Term, TermId, Terms, Tier, Type,
};
use agda_syntax::common::{
    add_modality, compose_modality, compose_relevance, irrelevant, is_irrelevant, same_modality,
    shape_irrelevant, top_modality, unit_cohesion, unit_modality, unit_polarity, unit_quantity,
    unit_relevance, zero_modality, Induction, MetaId, Modality, Relevance,
};
pub use agda_utils::VarSet;

/// `Agda.TypeChecking.Free.Reduce`.
pub mod reduce;

/* -------------------------------------------------------------------------- */
/* MetaSet                                                                    */
/* -------------------------------------------------------------------------- */

/// `MetaSet`: the metas that taint a flexible occurrence.
///
/// The semantics, from upstream: the status of a variable occurrence may change
/// if one of these metas gets solved, so the occurrence is "tainted" by them.
/// `Agda.TypeChecking.Rewriting.NonLinMatch` turns the set into blocking
/// information; see [`MetaSet::to_blocker`].
///
/// # Deviation from the Haskell original
///
/// Upstream is `HashSet MetaId`. These sets are almost always empty
/// (`zeroFlexRig = Flexible mempty`) or a singleton (one `MetaV` head), and one
/// lives inside every [`FlexRig::Flexible`], hence inside every [`VarOcc`],
/// hence inside every [`VarMap`] entry. A `HashSet` is 48 bytes plus a heap
/// table for that; a sorted, deduplicated `Box<[MetaId]>` is 16 bytes and
/// allocates nothing when empty.
///
/// What is lost: upstream's `<>` shares structure between the two operands
/// (persistent hash set), whereas [`MetaSet::union`] copies. For a set of 0 or
/// 1 elements that is a memcpy of at most one `MetaId`.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct MetaSet(Box<[MetaId]>);

impl MetaSet {
    /// `mempty`.
    pub fn empty() -> MetaSet {
        MetaSet(Box::new([]))
    }

    /// `singleton`.
    pub fn singleton(m: MetaId) -> MetaSet {
        MetaSet(Box::new([m]))
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    /// The elements, in ascending [`MetaId`] order.
    pub fn iter(&self) -> std::slice::Iter<'_, MetaId> {
        self.0.iter()
    }

    /// `insertMetaSet`.
    pub fn insert(&mut self, m: MetaId) {
        if let Err(at) = self.0.binary_search(&m) {
            let mut v = self.0.to_vec();
            v.insert(at, m);
            self.0 = v.into_boxed_slice();
        }
    }

    /// `<>`: set union.
    pub fn union(&self, other: &MetaSet) -> MetaSet {
        if other.is_empty() {
            return self.clone();
        }
        if self.is_empty() {
            return other.clone();
        }
        let mut v: Vec<MetaId> = Vec::with_capacity(self.len() + other.len());
        v.extend_from_slice(&self.0);
        v.extend_from_slice(&other.0);
        v.sort_unstable();
        v.dedup();
        MetaSet(v.into_boxed_slice())
    }

    /// `foldrMetaSet`, as an iterator fold.
    pub fn foldr<A>(&self, init: A, mut f: impl FnMut(MetaId, A) -> A) -> A {
        self.0.iter().rev().fold(init, |a, m| f(*m, a))
    }

    /// `metaSetToBlocker = unblockOnAny . map unblockOnMeta`.
    pub fn to_blocker(&self) -> Blocker {
        Blocker::any(self.0.iter().map(|m| Blocker::UnblockOnMeta(*m)))
    }
}

impl FromIterator<MetaId> for MetaSet {
    /// `MetaSet . HashSet.fromList`.
    fn from_iter<T: IntoIterator<Item = MetaId>>(iter: T) -> MetaSet {
        let mut v: Vec<MetaId> = iter.into_iter().collect();
        v.sort_unstable();
        v.dedup();
        MetaSet(v.into_boxed_slice())
    }
}

/// The `Semigroup a`/`Monoid a` constraint that `FlexRig' a` and `VarOcc' a`
/// carry upstream, as a trait.
///
/// Upstream instantiates the parameter at `MetaSet` and at `()` (the latter for
/// the `FlexRig' ()` specialisations of `addFlexRig`/`composeFlexRig`, where the
/// taint set is not wanted). Both are provided.
pub trait MetaSetLike: Clone + Default {
    /// `mempty`.
    fn empty() -> Self {
        Self::default()
    }
    /// `<>`.
    fn union(&self, other: &Self) -> Self;
}

impl MetaSetLike for MetaSet {
    fn union(&self, other: &MetaSet) -> MetaSet {
        MetaSet::union(self, other)
    }
}

impl MetaSetLike for () {
    fn union(&self, _: &()) {}
}

/* -------------------------------------------------------------------------- */
/* FlexRig                                                                    */
/* -------------------------------------------------------------------------- */

/// `FlexRig' a`: how a variable occurs, relative to metas and constructors.
///
/// The constructors are listed in increasing information content, as upstream.
/// There is deliberately no `Ord`: upstream has none either, because
/// [`FlexRig::Flexible`]'s payload would break the lattice.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum FlexRig<A = MetaSet> {
    /// In arguments of metas; tainted by the metas in the set.
    Flexible(A),
    /// In arguments to variables and definitions.
    WeaklyRigid,
    /// In top position, or only under inductive record constructors (unit).
    Unguarded,
    /// Under at least one, and only, inductive constructors.
    StronglyRigid,
}

impl<A: MetaSetLike> FlexRig<A> {
    /// `zeroFlexRig`: the unit of [`FlexRig::add_flex_rig`].
    pub fn zero() -> FlexRig<A> {
        FlexRig::Flexible(A::empty())
    }

    /// `oneFlexRig`: the unit of [`FlexRig::compose_flex_rig`], the top
    /// (identity) context.
    pub fn one() -> FlexRig<A> {
        FlexRig::Unguarded
    }

    /// `omegaFlexRig`: absorptive for [`FlexRig::add_flex_rig`].
    pub fn omega() -> FlexRig<A> {
        FlexRig::StronglyRigid
    }

    /// `addFlexRig`: the additive operation of the semiring, for combining
    /// occurrences of the *same* variable in different subterms.
    ///
    /// A refinement of `max`: to aggregate two `Flexible` occurrences the meta
    /// sets are unioned, since the variable is tainted by all of them.
    pub fn add_flex_rig(&self, other: &FlexRig<A>) -> FlexRig<A> {
        use FlexRig::*;
        match (self, other) {
            // StronglyRigid is dominant.
            (StronglyRigid, _) | (_, StronglyRigid) => StronglyRigid,
            // Then Unguarded.
            (Unguarded, _) | (_, Unguarded) => Unguarded,
            // Then WeaklyRigid.
            (WeaklyRigid, _) | (_, WeaklyRigid) => WeaklyRigid,
            // Least is Flexible.
            (Flexible(a), Flexible(b)) => Flexible(a.union(b)),
        }
    }

    /// `composeFlexRig`: the multiplicative operation of the semiring, for
    /// accumulating the *context* of a variable.
    ///
    /// `Flexible` is dominant — once under a meta we are flexible whatever else
    /// comes, and all occurrences under it are tainted by that meta.
    /// `WeaklyRigid` is next, and destroys strong rigidity. `StronglyRigid`
    /// still dominates `Unguarded`, which is the unit.
    pub fn compose_flex_rig(&self, other: &FlexRig<A>) -> FlexRig<A> {
        use FlexRig::*;
        match (self, other) {
            (Flexible(a), Flexible(b)) => Flexible(a.union(b)),
            (Flexible(a), _) => Flexible(a.clone()),
            (_, Flexible(b)) => Flexible(b.clone()),
            (WeaklyRigid, _) | (_, WeaklyRigid) => WeaklyRigid,
            (StronglyRigid, _) | (_, StronglyRigid) => StronglyRigid,
            (Unguarded, Unguarded) => Unguarded,
        }
    }
}

impl<A> FlexRig<A> {
    /// `isFlexible`.
    pub fn is_flexible(&self) -> bool {
        matches!(self, FlexRig::Flexible(_))
    }
    /// `isUnguarded`.
    pub fn is_unguarded(&self) -> bool {
        matches!(self, FlexRig::Unguarded)
    }
    /// `isWeaklyRigid`.
    pub fn is_weakly_rigid(&self) -> bool {
        matches!(self, FlexRig::WeaklyRigid)
    }
    /// `isStronglyRigid`.
    pub fn is_strongly_rigid(&self) -> bool {
        matches!(self, FlexRig::StronglyRigid)
    }
}

impl FlexRig<MetaSet> {
    /// `flexRigToBlocker`.
    pub fn to_blocker(&self) -> Blocker {
        match self {
            FlexRig::Flexible(ms) => ms.to_blocker(),
            _ => Blocker::never(),
        }
    }
}

/// `constructorFlexRig`: the rigidity a constructor establishes.
///
/// Coinductive (record) constructors admit infinite cycles, so they are only
/// weakly rigid. Inductive ones do not — but only when fully applied
/// (issue #4995: occurrences in partially applied constructors are weakly
/// rigid).
pub fn constructor_flex_rig<A: MetaSetLike>(c: &ConHead, n_elims: usize) -> FlexRig<A> {
    match c.inductive {
        Induction::CoInductive => FlexRig::WeaklyRigid,
        Induction::Inductive => {
            if n_elims == c.fields.len() {
                FlexRig::StronglyRigid
            } else {
                FlexRig::WeaklyRigid
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* VarOcc                                                                     */
/* -------------------------------------------------------------------------- */

/// `VarOcc' a`: the multi-dimensional classification of one variable
/// occurrence — a [`FlexRig`] and a `Modality`.
///
/// `VarOcc` forms a semiring: [`VarOcc::add`] aggregates occurrences from
/// sibling subterms, [`VarOcc::compose`] puts an occurrence under a context.
/// The reasoning, from upstream: we care most about `StronglyRigid`, `Relevant`
/// occurrences, so if `t1` has a strongly rigid occurrence of `x` and `t2` a
/// flexible one, then `(t1, t2)` still has a strongly rigid occurrence.
#[derive(Clone, Debug)]
pub struct VarOcc<A = MetaSet> {
    /// `varFlexRig`.
    pub flex_rig: FlexRig<A>,
    /// `varModality`.
    pub modality: Modality,
}

/// Equality up to `Origin`, as upstream (`sameModality`, not `==`).
impl<A: PartialEq> PartialEq for VarOcc<A> {
    fn eq(&self, other: &Self) -> bool {
        self.flex_rig == other.flex_rig && same_modality(&self.modality, &other.modality)
    }
}

impl<A: Eq> Eq for VarOcc<A> {}

impl<A: MetaSetLike> Default for VarOcc<A> {
    /// `mempty`: the least serious occurrence — flexible and irrelevant. Also
    /// the absorptive element for [`VarOcc::compose`], up to the meta set.
    fn default() -> VarOcc<A> {
        VarOcc {
            flex_rig: FlexRig::Flexible(A::empty()),
            modality: zero_modality(),
        }
    }
}

impl<A: MetaSetLike> VarOcc<A> {
    /// `oneVarOcc`: the unit of [`VarOcc::compose`] — the occurrence a variable
    /// has in itself.
    pub fn one() -> VarOcc<A> {
        VarOcc {
            flex_rig: FlexRig::Unguarded,
            modality: unit_modality(),
        }
    }

    /// `topVarOcc`: absorptive under aggregation — strongly rigid and relevant.
    pub fn top() -> VarOcc<A> {
        VarOcc {
            flex_rig: FlexRig::StronglyRigid,
            modality: top_modality(),
        }
    }

    /// The `Semigroup` instance: aggregation of two occurrences of the same
    /// variable.
    pub fn add(&self, other: &VarOcc<A>) -> VarOcc<A> {
        VarOcc {
            flex_rig: self.flex_rig.add_flex_rig(&other.flex_rig),
            modality: add_modality(&self.modality, &other.modality),
        }
    }

    /// `composeVarOcc outer inner`: modify an occurrence under a context.
    pub fn compose(&self, inner: &VarOcc<A>) -> VarOcc<A> {
        VarOcc {
            flex_rig: self.flex_rig.compose_flex_rig(&inner.flex_rig),
            modality: compose_modality(&self.modality, &inner.modality),
        }
    }

    /// `getRelevance`.
    pub fn relevance(&self) -> Relevance {
        self.modality.relevance.clone()
    }
}

/* -------------------------------------------------------------------------- */
/* VarMap and VarCounts                                                       */
/* -------------------------------------------------------------------------- */

/// `VarMap' a`: every free variable, with how it occurs.
///
/// # Deviation from the Haskell original
///
/// Upstream is `IntMap (VarOcc' a)`, whose `Monoid` instance it has to override
/// (issue #3052: the inherited one drops information instead of combining it).
/// Here it is a `Vec` sorted by index: a term has a handful of free variables,
/// the map is built once and consumed immediately, and a sorted vector is one
/// allocation with `IntMap`'s ascending iteration order and none of its
/// per-entry nodes. `insert_with` is O(n) rather than O(log n) on an `n` that
/// is single-digit in practice.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct VarMap<A = MetaSet> {
    /// Sorted by index, no duplicates.
    entries: Vec<(u32, VarOcc<A>)>,
}

impl<A: MetaSetLike> VarMap<A> {
    pub fn new() -> VarMap<A> {
        VarMap {
            entries: Vec::new(),
        }
    }

    /// `singleton`: the "set"-style instance, with `oneVarOcc`.
    pub fn singleton(i: u32) -> VarMap<A> {
        VarMap {
            entries: vec![(i, VarOcc::one())],
        }
    }

    /// `IntMap.insertWith (<>)`: aggregate with any occurrence already
    /// recorded for `i`.
    pub fn insert_with_add(&mut self, i: u32, occ: VarOcc<A>) {
        match self.entries.binary_search_by_key(&i, |(k, _)| *k) {
            Ok(at) => self.entries[at].1 = occ.add(&self.entries[at].1),
            Err(at) => self.entries.insert(at, (i, occ)),
        }
    }

    /// `<>`: the corrected `Monoid` instance, combining with `addVarOcc`.
    pub fn union(&self, other: &VarMap<A>) -> VarMap<A> {
        let mut out = self.clone();
        for (i, occ) in &other.entries {
            out.insert_with_add(*i, occ.clone());
        }
        out
    }
}

impl<A> VarMap<A> {
    /// `lookupVarMap`.
    pub fn lookup(&self, i: u32) -> Option<&VarOcc<A>> {
        self.entries
            .binary_search_by_key(&i, |(k, _)| *k)
            .ok()
            .map(|at| &self.entries[at].1)
    }

    /// Ascending iteration, as `IntMap.toList`.
    pub fn iter(&self) -> std::slice::Iter<'_, (u32, VarOcc<A>)> {
        self.entries.iter()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// `mapVarMap`, restricted to maps that keep the key set: the general
    /// version upstream can change the payload type, which here is a
    /// `collect` at the call site.
    pub fn map_occ<B>(self, mut f: impl FnMut(VarOcc<A>) -> VarOcc<B>) -> VarMap<B> {
        VarMap {
            entries: self.entries.into_iter().map(|(i, o)| (i, f(o))).collect(),
        }
    }
}

/// `VarCounts`: how many times each free variable occurs.
///
/// Sorted by index, for the reasons given on [`VarMap`].
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct VarCounts {
    entries: Vec<(u32, u32)>,
}

impl VarCounts {
    pub fn new() -> VarCounts {
        VarCounts {
            entries: Vec::new(),
        }
    }

    /// `IntMap.insertWith (+) i 1`.
    pub fn bump(&mut self, i: u32) {
        match self.entries.binary_search_by_key(&i, |(k, _)| *k) {
            Ok(at) => self.entries[at].1 += 1,
            Err(at) => self.entries.insert(at, (i, 1)),
        }
    }

    pub fn lookup(&self, i: u32) -> u32 {
        self.entries
            .binary_search_by_key(&i, |(k, _)| *k)
            .map(|at| self.entries[at].1)
            .unwrap_or(0)
    }

    /// Ascending iteration.
    pub fn iter(&self) -> std::slice::Iter<'_, (u32, u32)> {
        self.entries.iter()
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* The generic traversal                                                      */
/* -------------------------------------------------------------------------- */

/// `IgnoreSorts`: where to skip sorts in free-variable analysis.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IgnoreSorts {
    /// Do not skip.
    IgnoreNot,
    /// Skip when the sort is the annotation on a [`Type`].
    IgnoreInAnnotations,
    /// Skip unconditionally.
    IgnoreAll,
}

/// Whether the traversal should keep going.
///
/// # Deviation from the Haskell original
///
/// This is what replaces the laziness of `Collect r`. Upstream's `Any`, `All`
/// and `CollectSFII` monoids short-circuit because `<>` does not force its
/// second argument; nothing in Rust gives that for free, so a query says so.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub enum Flow {
    Continue,
    /// The answer is already determined; do not visit anything else.
    Stop,
}

/// Return early from the enclosing traversal step if a subtraversal stopped.
macro_rules! stop_if {
    ($e:expr) => {
        if matches!($e, Flow::Stop) {
            return Flow::Stop;
        }
    };
}

/// The reader environment of the traversal: upstream's `r` in
/// `Reader r (Collect r)`, and the `underX'` methods of `ComputeFree` that
/// update it.
///
/// Splitting the environment out of [`ComputeFree`] is what lets a cheap query
/// carry only a binder depth while an expensive one carries a `Modality` and a
/// [`MetaSet`] — the point of upstream's per-query `ComputeFree` instance.
pub trait FreeEnv: Clone {
    /// `underBinders' n`: we have gone under `n` binders.
    fn under_binders(&self, n: u32) -> Self;

    /// `underFlexRig' rho`. Default: `Nothing`, i.e. the identity.
    fn under_flex_rig(&self, _fr: &FlexRig) -> Self {
        self.clone()
    }

    /// `underModality' m`. Default: `Nothing`.
    ///
    /// Note, as upstream: `Modality` contains `FlexRig`-relevant information,
    /// so a query with a non-trivial `under_flex_rig` must also give a
    /// non-trivial `under_modality`, and vice versa for `under_relevance`.
    fn under_modality(&self, _m: &Modality) -> Self {
        self.clone()
    }

    /// `underRelevance' rel`. Default: `Nothing`.
    fn under_relevance(&self, _r: &Relevance) -> Self {
        self.clone()
    }

    /// `underConstructor' c es`. Default: the identity.
    fn under_constructor(&self, _c: &ConHead, _n_elims: usize) -> Self {
        self.clone()
    }

    /// Upstream's `case (underModality' @r, underFlexRig' @r) of (Nothing,
    /// Nothing) -> t; _ -> unSpine t` in the `Free Term` instance: does this
    /// environment distinguish contexts finely enough that projections in a
    /// spine matter?
    ///
    /// Set it to `true` exactly when [`FreeEnv::under_flex_rig`] or
    /// [`FreeEnv::under_modality`] is non-trivial.
    const UN_SPINE: bool = false;
}

/// A free-variable query: upstream's `ComputeFree r`.
///
/// To add a query, implement this and call one of the entry points
/// ([`free_vars`] and friends). Rust monomorphises one traversal per
/// implementation, which is what upstream's `{-# SPECIALIZE #-}` pragmas buy by
/// hand.
///
/// # Deviation from the Haskell original
///
/// `type Collect r` is gone. Upstream returns a lazy monoid; here the query
/// *is* the accumulator (`&mut self`) and returns a [`Flow`]. See the module
/// header.
pub trait ComputeFree {
    /// The reader environment.
    type Env: FreeEnv;

    /// `ignoreSorts'`.
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreNot;

    /// `variable'`: a de Bruijn index `x` has been reached.
    ///
    /// **Bound and free variables are not distinguished for you**, exactly as
    /// upstream warns: `x` is an index in the *local* scope of the traversal,
    /// so a query that wants free variables must compare it against the binder
    /// depth it keeps in [`ComputeFree::Env`].
    fn variable(&mut self, env: &Self::Env, x: u32) -> Flow;

    /// A subterm whose cached loose-variable bound ([`Terms::loose`]) is at
    /// most this cannot contain anything the query is looking for, so the
    /// walk may skip it.  `None` (the default) never skips.
    ///
    /// Only a query whose answer depends on nothing but *which free indices
    /// occur* may return `Some`: the bound says nothing about metas, sorts
    /// or bound variables.  It is an implementation detail with no upstream
    /// counterpart, and it never changes an answer — the bound is an
    /// over-approximation and `LOOSE_UNKNOWN` (`u32::MAX`) never satisfies
    /// `<=` a finite cut-off.  It exists because the arena *shares*
    /// subterms: a tree walk of a heavily shared normal form is exponential
    /// in its depth (`Succeed/Issue854`'s `testSA = refl`, where
    /// `compareElims`' `freeInIgnoringSorts 0 codom` walked one per argument).
    fn prune_at_or_below(&self, _env: &Self::Env) -> Option<u32> {
        None
    }

    /// A variable `x` heading a non-empty spine `es` (in `tier`) is about to
    /// be visited (before [`ComputeFree::variable`] and before its spine).
    /// The default does nothing; [`free_in_ignoring_sorts_ty`]'s
    /// read-through uses it.
    fn applied_var(&mut self, _terms: &mut Terms, _env: &Self::Env, _x: u32, _tier: Tier, _es: crate::syntax_internal::Elims) -> Flow {
        Flow::Continue
    }

    /// Does [`ComputeFree::projection_redex`] want calling?  Off by default,
    /// so other queries pay nothing for the field-name lookup.
    const WATCH_PROJECTION_REDEX: bool = false;

    /// A `Def f (Apply a : es)` with `f` a record field is about to be
    /// visited: substitution reduces it when `a` becomes a constructor
    /// (`defApp`/`canProject`, `TypeChecking/Substitute.hs`), dropping the
    /// other fields.  Called before its spine, only when
    /// [`ComputeFree::WATCH_PROJECTION_REDEX`] is set, with `a`.
    fn projection_redex(&mut self, _terms: &mut Terms, _env: &Self::Env, _a: TermId) -> Flow {
        Flow::Continue
    }
}

/// The traversal state: the arena to read nodes from, plus the query.
///
/// The arena is `&mut` because the walk forces a deferred node when it
/// reaches it, and only then.  Forcing
/// everything reachable up front instead made a query pay for subterms it
/// prunes by their free-variable bound or never reaches after its answer:
/// `compareElims`' `freeInIgnoringSorts 0 codom` materialised each
/// codomain in full (agda-categories `Categories.Functor.Monoidal.Properties`,
/// 1.3 GB eager against 4.3 GB lazy).
pub struct FreeWalk<'a, Q: ComputeFree> {
    terms: &'a mut Terms,
    /// The query. Public so that an entry point can take the answer back out.
    pub query: Q,
}

/// The tier a handle lives in, needed to resolve its side slabs.
#[inline]
fn tier_of(scratch: bool) -> Tier {
    if scratch {
        Tier::Scratch
    } else {
        Tier::Persistent
    }
}

impl<'a, Q: ComputeFree> FreeWalk<'a, Q> {
    pub fn new(terms: &'a mut Terms, query: Q) -> Self {
        FreeWalk { terms, query }
    }

    /// `elims` over `es[from..to]`, one spine entry read at a time: the
    /// slab cannot stay borrowed across a visit, which may force.
    fn spine(&mut self, env: &Q::Env, tier: Tier, es: crate::syntax_internal::Elims, from: usize, to: usize) -> Flow {
        for i in from..to {
            let e = self.terms.elims(tier, es)[i];
            stop_if!(self.elim(env, e));
        }
        Flow::Continue
    }

    /// `instance Free Term`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream calls `unSpine t` before matching, whenever the query tracks
    /// modality or flex-rig ([`FreeEnv::UN_SPINE`]). `unSpine` rewrites
    /// `Var x [Apply a, Proj f, Apply b]` into
    /// `Def f [Apply (Var x [Apply a]), Apply b]`, which *builds new terms* —
    /// here that would mean `&mut Terms` and arena allocation inside what is
    /// supposed to be a read-only analysis, for a term thrown away
    /// immediately.
    ///
    /// So the effect is reproduced instead of the rewrite. Working out what
    /// `unSpine` does to the free-variable computation, for a spine whose
    /// first projection is at index `k`:
    ///
    /// * the head becomes an argument of a `Def`, so its occurrence is
    ///   composed with `WeaklyRigid` rather than left `Unguarded`;
    /// * the eliminations *before* `k` stay in the head's own context
    ///   (`Flexible {m}` for a `MetaV`, `WeaklyRigid` for a `Var`);
    /// * the eliminations *after* `k` become arguments of the projection's
    ///   `Def`, so they are `WeaklyRigid`;
    /// * modalities are unaffected — the wrapper `Apply` that `unSpine`
    ///   introduces carries `defaultArgInfo`, whose modality is the unit.
    ///
    /// Since `WeaklyRigid` is idempotent under composition and absorbs
    /// `Unguarded`/`StronglyRigid`, splitting at the *first* projection is
    /// enough however many there are. `Def` heads need no split (everything is
    /// already `WeaklyRigid`) and `Con` spines contain no projections by the
    /// invariant in `syntax_internal`.
    pub fn term(&mut self, env: &Q::Env, t: TermId) -> Flow {
        if let Some(k) = self.query.prune_at_or_below(env) {
            if self.terms.loose(t) <= k {
                return Flow::Continue;
            }
        }
        // Forced here and not before: a pruned subterm stays deferred.
        let t = self.terms.force(t);
        let tier = tier_of(t.is_scratch());
        match self.terms.term(t) {
            Term::Var(n, es) => {
                let len = es.len();
                let split = if Q::Env::UN_SPINE {
                    first_proj(self.terms.elims(tier, es))
                } else {
                    None
                };
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                if len > 0 {
                    stop_if!(self.query.applied_var(self.terms, env, n, tier, es));
                }
                // The head: `WeaklyRigid` once un-spined, else the ambient
                // context (upstream's bare `variable n`).
                stop_if!(self
                    .query
                    .variable(if split.is_some() { &wr } else { env }, n));
                self.spine(&wr, tier, es, 0, len)
            }
            Term::Def(f, es) => {
                if Q::WATCH_PROJECTION_REDEX {
                    if let Some(&Elim::Apply(_, a)) = self.terms.elims(tier, es).first() {
                        if self.terms.is_field_name(f) {
                            stop_if!(self.query.projection_redex(self.terms, env, a));
                        }
                    }
                }
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                self.spine(&wr, tier, es, 0, es.len())
            }
            Term::MetaV(m, es) => {
                let len = es.len();
                let flex = env.under_flex_rig(&FlexRig::Flexible(MetaSet::singleton(m)));
                match if Q::Env::UN_SPINE {
                    first_proj(self.terms.elims(tier, es))
                } else {
                    None
                } {
                    None => self.spine(&flex, tier, es, 0, len),
                    Some(k) => {
                        stop_if!(self.spine(&flex, tier, es, 0, k));
                        let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                        self.spine(&wr, tier, es, k, len)
                    }
                }
            }
            // A lambda is not guarding: we cannot prove that `x = \y. x` is
            // impossible.  The `ArgInfo` is ignored, as upstream.
            Term::Lam(_, b) => {
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                self.abs(&wr, b, |w, e, t| w.term(e, t))
            }
            Term::Lit(_) => Flow::Continue,
            // Outside the type-checking monad we cannot tell a data/record
            // constructor (strongly rigid) from a definition by pattern
            // matching (weakly rigid), so this approximates, losing that
            // `x = List x` is unsolvable.
            Term::Con(c, _, es) => {
                let head = self.terms.con_head(c);
                let env = env.under_constructor(head, es.len());
                self.spine(&env, tier, es, 0, es.len())
            }
            // `Pi` is not guarding either: we cannot prove `A = B -> A`
            // impossible, and it would be incompatible with univalence.
            Term::Pi(d, b) => {
                stop_if!(self.dom(env, d));
                self.abs(env, b, |w, e, ty| w.ty(e, ty))
            }
            Term::Sort(s) => {
                let env = env.under_relevance(&shape_irrelevant());
                self.sort(&env, s)
            }
            Term::Level(l) => self.level(env, l),
            Term::DontCare(t) => {
                let m = Modality {
                    relevance: irrelevant(),
                    quantity: unit_quantity(),
                    cohesion: unit_cohesion(),
                    polarity: unit_polarity(),
                };
                let env = env.under_modality(&m);
                self.term(&env, t)
            }
            Term::Dummy(..) => Flow::Continue,
        }
    }

    /// `instance Free t => Free (Elim' t)`, and the `Arg` instance it goes
    /// through for `Apply`.
    pub fn elim(&mut self, env: &Q::Env, e: Elim) -> Flow {
        match e {
            Elim::Apply(info, t) => {
                let m = self.terms.arg_info(info).modality.clone();
                let env = env.under_modality(&m);
                self.term(&env, t)
            }
            Elim::Proj(..) => Flow::Continue,
            Elim::IApply(x, y, r) => {
                stop_if!(self.term(env, x));
                stop_if!(self.term(env, y));
                self.term(env, r)
            }
        }
    }

    /// `instance Free t => Free [t]`, at `Elim`.
    pub fn elims(&mut self, env: &Q::Env, es: &[Elim]) -> Flow {
        for e in es {
            stop_if!(self.elim(env, *e));
        }
        Flow::Continue
    }

    /// `instance Free t => Free (Type' t)`.
    pub fn ty(&mut self, env: &Q::Env, ty: Type) -> Flow {
        if matches!(Q::IGNORE_SORTS, IgnoreSorts::IgnoreNot) {
            stop_if!(self.sort(env, ty.sort));
        }
        self.term(env, ty.term)
    }

    /// `instance Free Sort`.
    pub fn sort(&mut self, env: &Q::Env, s: SortId) -> Flow {
        if matches!(Q::IGNORE_SORTS, IgnoreSorts::IgnoreAll) {
            return Flow::Continue;
        }
        // As [`FreeWalk::term`]: a pruned sort stays deferred, the rest is
        // forced here.
        if let Some(k) = self.query.prune_at_or_below(env) {
            if self.terms.loose_sort(s) <= k {
                return Flow::Continue;
            }
        }
        let s = self.terms.force_sort(s);
        let tier = tier_of(s.is_scratch());
        match self.terms.sort(s) {
            Sort::Univ(_, l) => self.level(env, l),
            Sort::Inf(..)
            | Sort::SizeUniv
            | Sort::LockUniv
            | Sort::LevelUniv
            | Sort::IntervalUniv
            | Sort::DummyS(_) => Flow::Continue,
            Sort::PiSort(d, s1, s2) => {
                // Upstream takes `unDom a` only, and its `PiSort` domain is a
                // `Dom Term`: there is no sort annotation *to* visit, and the
                // tactic is not a term position.
                //
                // # Deviation, and why it is a soundness requirement
                //
                // This arena's [`Dom`] carries an `Option<SortId>` whatever it
                // is a domain *of*, and callers do hand `pi_sort` a `Dom` that
                // still has the annotation the `Pi` it came from had.
                // [`crate::substitute::apply_subst_dom`] rewrites that field,
                // and [`crate::syntax_internal::Terms::loose_dom`] counts it.
                // A free-variable query that does **not** see it is therefore
                // an *under*-approximation of what substitution touches, and
                // every decision taken on the strength of it is unsound.
                //
                // The concrete failure was a `SIGABRT`:
                // `conversion::sorts::pi_sort_of` asks `var_occurrence_in` for
                // index 0, gets `None` because the only occurrence is inside a
                // nested domain's sort annotation, strengthens on the strength
                // of that, and `lookupS` panics with "strengthening applied to
                // a term with free variables".  Reached from
                // `check_internal`'s `should_be_pi` on
                // `test/Succeed/{EqTest,Issue2341}.agda`.
                //
                // Visiting it is the conservative direction: the query now
                // reports *more* free variables, never fewer.
                let dom = *self.terms.dom(d);
                let flex = env.under_flex_rig(&FlexRig::Flexible(MetaSet::empty()));
                stop_if!(self.term(&flex, dom.value));
                if let Some(s) = dom.sort {
                    stop_if!(self.sort(&flex, s));
                }
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                stop_if!(self.sort(&wr, s1));
                self.abs(&wr, s2, |w, e, s| w.sort(e, s))
            }
            Sort::FunSort(s1, s2) => {
                stop_if!(self.sort(env, s1));
                self.sort(env, s2)
            }
            Sort::UnivSort(s) => {
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                self.sort(&wr, s)
            }
            Sort::MetaS(x, es) => {
                let flex = env.under_flex_rig(&FlexRig::Flexible(MetaSet::singleton(x)));
                self.spine(&flex, tier, es, 0, es.len())
            }
            Sort::DefS(_, es) => {
                let wr = env.under_flex_rig(&FlexRig::WeaklyRigid);
                self.spine(&wr, tier, es, 0, es.len())
            }
        }
    }

    /// `instance Free Level` and `instance Free (PlusLevel' t)`.
    pub fn level(&mut self, env: &Q::Env, l: LevelId) -> Flow {
        let tier = tier_of(l.is_scratch());
        let Level { plus, .. } = self.terms.level(l);
        let n = self.terms.plus(tier, plus).len();
        for i in 0..n {
            let atom = self.terms.plus(tier, plus)[i].atom;
            stop_if!(self.term(env, atom));
        }
        Flow::Continue
    }

    /// `instance Free t => Free (Dom t)`: `freeVars (domTactic d, unDom d)`.
    ///
    /// Note what is *not* here: the domain's own modality. Only `Arg` goes
    /// under a modality; a `Dom`'s annotation describes the function type, not
    /// an argument.
    pub fn dom(&mut self, env: &Q::Env, d: DomId) -> Flow {
        let Dom {
            tactic,
            sort,
            value,
            ..
        } = *self.terms.dom(d);
        if let Some(t) = tactic {
            stop_if!(self.term(env, t));
        }
        match sort {
            // A `Dom Type`: go through the `Type' t` instance, which is where
            // `IgnoreInAnnotations` takes effect.
            Some(sort) => self.ty(env, Type { sort, term: value }),
            // A `Dom' Term Term`, as in `PiSort`.
            None => self.term(env, value),
        }
    }

    /// `instance Free t => Free (Abs t)`.
    pub fn abs<A: Copy>(
        &mut self,
        env: &Q::Env,
        b: Abs<A>,
        f: impl FnOnce(&mut Self, &Q::Env, A) -> Flow,
    ) -> Flow {
        if b.is_no_abs() {
            f(self, env, b.body)
        } else {
            f(self, &env.under_binders(1), b.body)
        }
    }

    /// `instance Free t => Free (Tele t)`.
    ///
    /// `ExtendTel t (Abs _ tel)` puts entry `i` under `i` binders, which the
    /// flattened [`Tele`] makes an index rather than a recursion.
    pub fn tele(&mut self, env: &Q::Env, tel: &Tele) -> Flow {
        for (i, entry) in tel.entries.iter().enumerate() {
            let env = env.under_binders(i as u32);
            stop_if!(self.dom(&env, entry.dom));
        }
        Flow::Continue
    }

    /// `instance Free Clause`: the *body* under the clause telescope's binders.
    /// Neither the telescope nor the patterns are visited, as upstream.
    pub fn clause(&mut self, env: &Q::Env, cl: &Clause) -> Flow {
        match cl.body {
            None => Flow::Continue,
            Some(b) => {
                let env = env.under_binders(cl.tel.len() as u32);
                self.term(&env, b)
            }
        }
    }
}

/// The index of the first `Proj` in a spine, if any; see [`FreeWalk::term`].
#[inline]
fn first_proj(es: &[Elim]) -> Option<usize> {
    es.iter().position(|e| matches!(e, Elim::Proj(..)))
}

/* -------------------------------------------------------------------------- */
/* Free: what can be traversed                                                */
/* -------------------------------------------------------------------------- */

/// `class Free t`: the things a free-variable query can be run on.
///
/// The method is generic in the query rather than the class being generic in
/// the collector, which is the same arrangement as upstream
/// (`freeVars :: ComputeFree r => t -> Reader r (Collect r)`).
pub trait Free {
    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow;
    /// Force every deferred node the walk could reach, so that it can run
    /// over `&Terms`.  Levels are strict
    /// and have nothing to force; a domain's value and sort, and a type's
    /// sort, are lazy, and a forced sort reaches nothing deferred.
    fn force_deep(&self, terms: &mut Terms);
}

impl<T: Free + ?Sized> Free for &T {
    fn force_deep(&self, terms: &mut Terms) {
        (**self).force_deep(terms)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        (**self).free_vars(w, env)
    }
}

impl Free for TermId {
    fn force_deep(&self, terms: &mut Terms) {
        terms.force_deep(*self)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.term(env, *self)
    }
}

impl Free for Type {
    fn force_deep(&self, terms: &mut Terms) {
        terms.force_deep_ty(*self)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.ty(env, *self)
    }
}

impl Free for SortId {
    fn force_deep(&self, terms: &mut Terms) {
        terms.force_sort(*self);
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.sort(env, *self)
    }
}

impl Free for LevelId {
    fn force_deep(&self, _terms: &mut Terms) {
        
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.level(env, *self)
    }
}

impl Free for Elim {
    fn force_deep(&self, terms: &mut Terms) {
        for t in crate::substitute::lazy::elim_terms(*self) { terms.force_deep(t) }
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.elim(env, *self)
    }
}

impl Free for DomId {
    fn force_deep(&self, terms: &mut Terms) {
        let d = *terms.dom(*self);
        if let Some(s) = d.sort {
            terms.force_sort(s);
        }
        terms.force_deep(d.value)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.dom(env, *self)
    }
}

impl Free for Tele {
    fn force_deep(&self, terms: &mut Terms) {
        for e in &self.entries {
            e.dom.force_deep(terms)
        }
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.tele(env, self)
    }
}

impl Free for Clause {
    fn force_deep(&self, terms: &mut Terms) {
        if let Some(b) = self.body { terms.force_deep(b) }
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.clause(env, self)
    }
}

impl Free for Abs<TermId> {
    fn force_deep(&self, terms: &mut Terms) {
        terms.force_deep(self.body)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.abs(env, *self, |w, e, t| w.term(e, t))
    }
}

impl Free for Abs<Type> {
    fn force_deep(&self, terms: &mut Terms) {
        terms.force_deep_ty(self.body)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        w.abs(env, *self, |w, e, t| w.ty(e, t))
    }
}

impl<T: Free> Free for Option<T> {
    fn force_deep(&self, terms: &mut Terms) {
        if let Some(t) = self { t.force_deep(terms) }
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        match self {
            None => Flow::Continue,
            Some(t) => t.free_vars(w, env),
        }
    }
}

impl<T: Free> Free for [T] {
    fn force_deep(&self, terms: &mut Terms) {
        for t in self { t.force_deep(terms) }
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        for t in self {
            stop_if!(t.free_vars(w, env));
        }
        Flow::Continue
    }
}

impl<T: Free> Free for Vec<T> {
    fn force_deep(&self, terms: &mut Terms) {
        self.as_slice().force_deep(terms)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        self.as_slice().free_vars(w, env)
    }
}

impl<A: Free, B: Free> Free for (A, B) {
    fn force_deep(&self, terms: &mut Terms) {
        self.0.force_deep(terms); self.1.force_deep(terms)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        stop_if!(self.0.free_vars(w, env));
        self.1.free_vars(w, env)
    }
}

impl<A: Free, B: Free, C: Free> Free for (A, B, C) {
    fn force_deep(&self, terms: &mut Terms) {
        self.0.force_deep(terms); self.1.force_deep(terms); self.2.force_deep(terms)
    }

    fn free_vars<Q: ComputeFree>(&self, w: &mut FreeWalk<'_, Q>, env: &Q::Env) -> Flow {
        stop_if!(self.0.free_vars(w, env));
        stop_if!(self.1.free_vars(w, env));
        self.2.free_vars(w, env)
    }
}

/// Run a query. The generic entry point behind every function below.
pub fn free_vars<Q: ComputeFree, T: Free>(terms: &mut Terms, query: Q, env: Q::Env, t: &T) -> Q {
    let mut w = FreeWalk::new(terms, query);
    let _ = t.free_vars(&mut w, &env);
    w.query
}

/* -------------------------------------------------------------------------- */
/* The environments                                                           */
/* -------------------------------------------------------------------------- */

/// A binder depth and nothing else: the environment of every query that only
/// needs to tell bound variables from free ones.
///
/// Upstream spells this as the `Int` field of `FreeVarSet`, `FreeVarList`,
/// `FreeVarCounts`, `FreeIn`, `Closed` and `AnyFreeVar`. Since it is `Copy` and
/// 4 bytes, `under_binders` is an add and the whole environment lives in a
/// register.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Depth(pub u32);

impl FreeEnv for Depth {
    fn under_binders(&self, n: u32) -> Depth {
        Depth(self.0 + n)
    }
}

/// Every context update on [`Depth`] is the identity, so upstream's `unSpine`
/// does not apply. The three assertions below pin each environment's
/// [`FreeEnv::UN_SPINE`] at compile time: they must agree with whether
/// `under_flex_rig`/`under_modality` are non-trivial, and getting that wrong
/// would silently change the rigidity a query reports for a projected head.
const _: () = assert!(!Depth::UN_SPINE);
const _: () = assert!(OccEnv::UN_SPINE);
const _: () = assert!(RelEnv::UN_SPINE);

/// A binder depth plus the [`VarOcc`] of the current context: the environment
/// of `FreeVarMap` and `SingleVarOcc`.
#[derive(Clone, Debug)]
pub struct OccEnv {
    pub depth: u32,
    pub occ: VarOcc,
}

impl Default for OccEnv {
    /// `FreeVarMap 0 oneVarOcc`.
    fn default() -> OccEnv {
        OccEnv {
            depth: 0,
            occ: VarOcc::one(),
        }
    }
}

impl FreeEnv for OccEnv {
    const UN_SPINE: bool = true;

    fn under_binders(&self, n: u32) -> OccEnv {
        OccEnv {
            depth: self.depth + n,
            occ: self.occ.clone(),
        }
    }

    /// `defaultUnderFlexRig = over lensFlexRig . composeFlexRig`.
    fn under_flex_rig(&self, fr: &FlexRig) -> OccEnv {
        OccEnv {
            depth: self.depth,
            occ: VarOcc {
                flex_rig: fr.compose_flex_rig(&self.occ.flex_rig),
                modality: self.occ.modality.clone(),
            },
        }
    }

    /// `defaultUnderModality = mapModality . composeModality`.
    fn under_modality(&self, m: &Modality) -> OccEnv {
        OccEnv {
            depth: self.depth,
            occ: VarOcc {
                flex_rig: self.occ.flex_rig.clone(),
                modality: compose_modality(m, &self.occ.modality),
            },
        }
    }

    /// `defaultUnderRelevance = mapRelevance . composeRelevance`.
    fn under_relevance(&self, r: &Relevance) -> OccEnv {
        let mut modality = self.occ.modality.clone();
        modality.relevance = compose_relevance(r, &modality.relevance);
        OccEnv {
            depth: self.depth,
            occ: VarOcc {
                flex_rig: self.occ.flex_rig.clone(),
                modality,
            },
        }
    }

    /// `defaultUnderConstructor = over lensFlexRig . composeFlexRig
    /// . constructorFlexRig`.
    fn under_constructor(&self, c: &ConHead, n_elims: usize) -> OccEnv {
        let fr: FlexRig = constructor_flex_rig(c, n_elims);
        self.under_flex_rig(&fr)
    }
}

/// A binder depth plus an accumulated `Relevance`: the environment of
/// `RelevantInIgnoringSortAnn` and `SetRelInIgnoring`.
///
/// Upstream gives these two `underModality'` and `underRelevance'` but leaves
/// `underFlexRig'` at `Nothing`, which still trips the `unSpine` test in the
/// `Free Term` instance. [`FreeEnv::UN_SPINE`] is therefore `true` here, even
/// though `under_flex_rig` is the identity — the two agree, because
/// `unSpine` cannot change a modality (the `Apply` it introduces carries
/// `defaultArgInfo`).
#[derive(Clone, Debug)]
pub struct RelEnv {
    pub depth: u32,
    pub relevance: Relevance,
}

impl Default for RelEnv {
    fn default() -> RelEnv {
        RelEnv {
            depth: 0,
            relevance: unit_relevance(),
        }
    }
}

impl FreeEnv for RelEnv {
    const UN_SPINE: bool = true;

    fn under_binders(&self, n: u32) -> RelEnv {
        RelEnv {
            depth: self.depth + n,
            relevance: self.relevance.clone(),
        }
    }

    /// `underModality' = Just \m -> mapRelevance (composeRelevance
    /// (getRelevance m))`.
    fn under_modality(&self, m: &Modality) -> RelEnv {
        RelEnv {
            depth: self.depth,
            relevance: compose_relevance(&m.relevance, &self.relevance),
        }
    }

    fn under_relevance(&self, r: &Relevance) -> RelEnv {
        RelEnv {
            depth: self.depth,
            relevance: compose_relevance(r, &self.relevance),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* All free variables, with occurrence information                            */
/* -------------------------------------------------------------------------- */

/// `freeVarMap`: information about every free variable.
pub fn free_var_map<T: Free>(terms: &mut Terms, t: &T) -> VarMap {
    free_vars(
        terms,
        FreeVarMapNot { out: VarMap::new() },
        OccEnv::default(),
        t,
    )
    .out
}

/// `freeVarMapIgnoreAnn`: as [`free_var_map`], but ignoring occurrences in the
/// sort annotations of types.
pub fn free_var_map_ignore_ann<T: Free>(terms: &mut Terms, t: &T) -> VarMap {
    free_vars(
        terms,
        FreeVarMapAnn { out: VarMap::new() },
        OccEnv::default(),
        t,
    )
    .out
}

struct FreeVarMapNot {
    out: VarMap,
}

impl ComputeFree for FreeVarMapNot {
    type Env = OccEnv;
    fn variable(&mut self, env: &OccEnv, x: u32) -> Flow {
        if x >= env.depth {
            self.out.insert_with_add(x - env.depth, env.occ.clone());
        }
        Flow::Continue
    }
}

struct FreeVarMapAnn {
    out: VarMap,
}

impl ComputeFree for FreeVarMapAnn {
    type Env = OccEnv;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreInAnnotations;
    fn variable(&mut self, env: &OccEnv, x: u32) -> Flow {
        if x >= env.depth {
            self.out.insert_with_add(x - env.depth, env.occ.clone());
        }
        Flow::Continue
    }
}

/* -------------------------------------------------------------------------- */
/* Occurrence counts                                                          */
/* -------------------------------------------------------------------------- */

struct FreeVarCountsQ {
    out: VarCounts,
}

impl ComputeFree for FreeVarCountsQ {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 {
            self.out.bump(x - env.0);
        }
        Flow::Continue
    }
}

/// `freeVarCounts`: how many times each free variable occurs.
pub fn free_var_counts<T: Free>(terms: &mut Terms, t: &T) -> VarCounts {
    free_vars(
        terms,
        FreeVarCountsQ {
            out: VarCounts::new(),
        },
        Depth(0),
        t,
    )
    .out
}

/* -------------------------------------------------------------------------- */
/* Predicates over free variables                                             */
/* -------------------------------------------------------------------------- */

struct AnyFreeVarQ<F> {
    f: F,
    found: bool,
}

impl<F: FnMut(u32) -> bool> ComputeFree for AnyFreeVarQ<F> {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 && (self.f)(x - env.0) {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
}

struct AnyFreeVarIgnoreAllQ<F> {
    f: F,
    found: bool,
}

impl<F: FnMut(u32) -> bool> ComputeFree for AnyFreeVarIgnoreAllQ<F> {
    type Env = Depth;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreAll;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 && (self.f)(x - env.0) {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
}

/// `anyFreeVar`: does some free variable satisfy `f`?
///
/// Stops at the first hit, as upstream's `Any` monoid does by being lazy.
pub fn any_free_var<T: Free>(terms: &mut Terms, f: impl FnMut(u32) -> bool, t: &T) -> bool {
    free_vars(terms, AnyFreeVarQ { f, found: false }, Depth(0), t).found
}

/// `allFreeVar`: do all free variables satisfy `f`?
pub fn all_free_var<T: Free>(terms: &mut Terms, mut f: impl FnMut(u32) -> bool, t: &T) -> bool {
    !any_free_var(terms, move |x| !f(x), t)
}

/// `anyFreeVarIgnoreAll`: [`any_free_var`], ignoring sorts entirely.
pub fn any_free_var_ignore_all<T: Free>(terms: &mut Terms, f: impl FnMut(u32) -> bool, t: &T) -> bool {
    free_vars(terms, AnyFreeVarIgnoreAllQ { f, found: false }, Depth(0), t).found
}

/// `allFreeVarIgnoreAll`: [`all_free_var`], ignoring sorts entirely.
pub fn all_free_var_ignore_all<T: Free>(
    terms: &mut Terms,
    mut f: impl FnMut(u32) -> bool,
    t: &T,
) -> bool {
    !any_free_var_ignore_all(terms, move |x| !f(x), t)
}

/* -------------------------------------------------------------------------- */
/* One variable                                                               */
/* -------------------------------------------------------------------------- */

struct SingleVarOccQ {
    target: u32,
    out: Option<VarOcc>,
}

impl ComputeFree for SingleVarOccQ {
    type Env = OccEnv;
    fn variable(&mut self, env: &OccEnv, x: u32) -> Flow {
        if x >= env.depth && x - env.depth == self.target {
            self.out = Some(match self.out.take() {
                None => env.occ.clone(),
                // Upstream: `acc <> CSVarOccJust occ`, i.e. accumulated first.
                Some(acc) => acc.add(&env.occ),
            });
        }
        Flow::Continue
    }
}

/// `varOccurrenceIn`: the [`VarOcc`] of a single variable, or `None` if it does
/// not occur.
pub fn var_occurrence_in<T: Free>(terms: &mut Terms, x: u32, t: &T) -> Option<VarOcc> {
    free_vars(
        terms,
        SingleVarOccQ {
            target: x,
            out: None,
        },
        OccEnv::default(),
        t,
    )
    .out
}

struct FreeInQ {
    target: u32,
    found: bool,
}

impl ComputeFree for FreeInQ {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 && x - env.0 == self.target {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
    /// The index sought is `env.0 + target`; a term whose every free index
    /// is below it (`loose <= env.0 + target`) cannot contain it.
    fn prune_at_or_below(&self, env: &Depth) -> Option<u32> {
        env.0.checked_add(self.target)
    }
}

struct FreeInIgnoringSortsQ {
    target: u32,
    found: bool,
}

impl ComputeFree for FreeInIgnoringSortsQ {
    type Env = Depth;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreAll;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 && x - env.0 == self.target {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
    /// As [`FreeInQ`]'s.
    fn prune_at_or_below(&self, env: &Depth) -> Option<u32> {
        env.0.checked_add(self.target)
    }
}

/// `lookupS σ k`, raised by the shift the lookup reports, without
/// substituting: `Ok(None)` for a variable, `Ok(Some((u, shift)))` for a
/// term, `Err(())` where only substituting would tell (a pending
/// composition, a strengthening).
fn image_of(terms: &Terms, sigma: SubstId, k: u32) -> Result<Option<(TermId, u32)>, ()> {
    use crate::syntax_internal::SubstLookup;
    match terms.try_lookup_subst(sigma, k) {
        Some(SubstLookup::Var(_)) => Ok(None),
        Some(SubstLookup::Term { term, shift }) => Ok(Some((term, shift))),
        _ => Err(()),
    }
}

/// Is a raised image `u` (shift `shift`) a record field application whose
/// raising could contract it?  `raise` substitutes, and `defApp` contracts
/// `f (c ..)` (Substitute.hs `applySubstTerm`'s `Def` case); unraised it is
/// left alone.
fn raise_may_contract(terms: &Terms, f: crate::syntax_internal::QNameId, shift: u32) -> bool {
    shift != 0 && terms.is_field_name(f)
}

/// Does `applyE (raise shift (lookupS σ k)) es` only extend a spine?  It
/// does for a variable, a meta, a constructor applied to no projection,
/// and a name application that is no projection redex (`applyE`,
/// `TypeChecking/Substitute.hs`: `Var`, `MetaV`, `Def` append; `defApp` and
/// `conApp` contract a projection redex; a `Lam` beta-reduces).  Anything
/// else, or an image that cannot be looked up without substituting,
/// answers no.
fn applying_cannot_reduce(terms: &mut Terms, sigma: SubstId, k: u32, tier: Tier, es: crate::syntax_internal::Elims) -> bool {
    let (u, shift) = match image_of(terms, sigma, k) {
        Ok(None) => return true,
        Ok(Some(i)) => i,
        Err(()) => return false,
    };
    match terms.view(u) {
        Term::Var(..) | Term::MetaV(..) => true,
        Term::Def(f, fes) => !raise_may_contract(terms, f, shift) && !(fes.len() == 0 && terms.is_field_name(f)),
        Term::Con(..) => !terms.elims(tier, es).iter().any(|e| matches!(e, Elim::Proj(..))),
        _ => false,
    }
}

/// Is `applyE (raise shift (lookupS σ k)) es` sure to be a variable, a
/// meta or a name application that is no redex, so never a constructor?
/// `bare`: `es` is empty.
fn image_stays_neutral(terms: &mut Terms, sigma: SubstId, k: u32, bare: bool) -> bool {
    let (u, shift) = match image_of(terms, sigma, k) {
        Ok(None) => return true,
        Ok(Some(i)) => i,
        Err(()) => return false,
    };
    match terms.view(u) {
        Term::Var(..) | Term::MetaV(..) => true,
        // `applyE` appends to a non-empty spine; only a bare field applied
        // to something is a fresh projection redex.
        Term::Def(f, fes) => !raise_may_contract(terms, f, shift) && (!terms.is_field_name(f) || fes.len() != 0 || bare),
        _ => false,
    }
}

/// [`FreeInIgnoringSortsQ`] asked of `body` on behalf of
/// `body[liftS lift σ]`, with `target < lift`: see
/// [`free_in_ignoring_sorts_ty`].  `risky` records that the walk met a
/// place where the substitution may reduce and drop arguments (an applied
/// variable at or above `lift` whose image `applyE` contracts, or a
/// projection whose argument may become a constructor), so the answer
/// about `body` need not be the answer about `body[σ]`.
struct FreeInLiftedQ {
    target: u32,
    lift: u32,
    /// `σ`.
    tail: SubstId,
    found: bool,
    risky: bool,
}

impl ComputeFree for FreeInLiftedQ {
    type Env = Depth;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreAll;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 && x - env.0 == self.target {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
    fn prune_at_or_below(&self, env: &Depth) -> Option<u32> {
        env.0.checked_add(self.target)
    }
    /// Risky only if `applyE` of the variable's image can reduce: the
    /// image is looked up (`σ` at `x - depth - lift`) and its head read.
    fn applied_var(&mut self, terms: &mut Terms, env: &Depth, x: u32, tier: Tier, es: crate::syntax_internal::Elims) -> Flow {
        if x < env.0 || x - env.0 < self.lift {
            return Flow::Continue;
        }
        if applying_cannot_reduce(terms, self.tail, x - env.0 - self.lift, tier, es) {
            Flow::Continue
        } else {
            self.risky = true;
            Flow::Stop
        }
    }
    const WATCH_PROJECTION_REDEX: bool = true;
    /// Risky unless the argument is sure not to be a constructor once
    /// substituted (a persistent body is not reduced, and eager
    /// substitution contracts `f (c ..)` whatever the substitution): a meta
    /// or a name that is not a record field keeps its head, and so does a
    /// variable below the lift; a variable at or above it is as good as
    /// its image applied to its spine (`image_stays_neutral`).
    fn projection_redex(&mut self, terms: &mut Terms, env: &Depth, a: TermId) -> Flow {
        let a = terms.force(a);
        let safe = match terms.term(a) {
            Term::MetaV(..) => true,
            Term::Def(g, _) => !terms.is_field_name(g),
            Term::Var(x, es) => {
                if x < env.0 || x - env.0 < self.lift {
                    true
                } else {
                    image_stays_neutral(terms, self.tail, x - env.0 - self.lift, es.len() == 0)
                }
            }
            _ => false,
        };
        if safe {
            Flow::Continue
        } else {
            self.risky = true;
            Flow::Stop
        }
    }
}

/// `freeInIgnoringSorts x ty`, the same answer as [`free_in_ignoring_sorts`],
/// without forcing `ty` when it is an unforced `Deferred (body, liftS m σ)`
/// with `x < m`.  That is how a codomain reaches `compareElims` after
/// `piApply`.
///
/// `liftS m σ` sends each index below `m` to itself and every other index
/// to a term raised by `m`, which mentions no index below `m`.  So the
/// occurrences of `x` in `body[σ]` outside the arguments of a substituted
/// applied variable are exactly those in `body`, at the same positions.
/// Only an applied variable at or above `m` can lose arguments (its image
/// may be a lambda or a constructor, and `applyE` reduces), or a record
/// field applied to an argument (`defApp` projects out of a constructor,
/// `Substitute.hs` `applySubstTerm`'s `Def` case), and the walk visits a
/// head before its spine.  So: an occurrence found before any such head is
/// one in `body[σ]`; a walk that meets none answers for `body[σ]`; a walk
/// that meets one gives up, and the ordinary walk forces and decides.
/// Sorts are ignored, so their substitution is irrelevant; level
/// normalisation cannot drop a summand that mentions `x`, since no
/// substituted term does.
pub fn free_in_ignoring_sorts_ty(terms: &mut Terms, x: u32, ty: &Type) -> bool {
    match free_in_lifted_read_through(terms, x, ty.term) {
        Some(b) => b,
        None => free_in_ignoring_sorts(terms, x, ty),
    }
}

/// The read-through half of [`free_in_ignoring_sorts_ty`]: `Some` answer
/// when `t` is an unforced `Deferred (body, liftS m σ)` with `x < m` and the
/// walk of `body` decides, `None` when the caller must force and walk.
pub(crate) fn free_in_lifted_read_through(terms: &mut Terms, x: u32, t: TermId) -> Option<bool> {
    if !terms.is_deferred(t) {
        return None;
    }
    let n = terms.raw_node(t.raw());
    if n.c != 0 {
        return None;
    }
    let Subst::Lift { n: m, tail } = terms.subst(SubstId(n.b)) else {
        return None;
    };
    if x >= m {
        return None;
    }
    let q = free_vars(
        terms,
        FreeInLiftedQ { target: x, lift: m, tail, found: false, risky: false },
        Depth(0),
        &TermId::from_raw(n.a),
    );
    (q.found || !q.risky).then_some(q.found)
}

/// `freeIn`: does the variable occur freely?
pub fn free_in<T: Free>(terms: &mut Terms, x: u32, t: &T) -> bool {
    free_vars(
        terms,
        FreeInQ {
            target: x,
            found: false,
        },
        Depth(0),
        t,
    )
    .found
}

/// `freeInIgnoringSorts`.
pub fn free_in_ignoring_sorts<T: Free>(terms: &mut Terms, x: u32, t: &T) -> bool {
    free_vars(
        terms,
        FreeInIgnoringSortsQ {
            target: x,
            found: false,
        },
        Depth(0),
        t,
    )
    .found
}

/// `isBinderUsed`: is the variable bound by this abstraction actually used?
pub fn is_binder_used<A: Copy + Free>(terms: &mut Terms, b: &Abs<A>) -> bool {
    if b.is_no_abs() {
        false
    } else {
        free_in(terms, 0, &b.body)
    }
}

/* -------------------------------------------------------------------------- */
/* Relevant occurrences                                                       */
/* -------------------------------------------------------------------------- */

struct RelevantInIgnoringSortAnnQ {
    target: u32,
    found: bool,
}

impl ComputeFree for RelevantInIgnoringSortAnnQ {
    type Env = RelEnv;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreInAnnotations;
    fn variable(&mut self, env: &RelEnv, x: u32) -> Flow {
        if x >= env.depth && x - env.depth == self.target && !is_irrelevant(&env.relevance) {
            self.found = true;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
}

/// `relevantInIgnoringSortAnn`: does the variable occur relevantly, and outside
/// the sort annotations of types?
pub fn relevant_in_ignoring_sort_ann<T: Free>(terms: &mut Terms, x: u32, t: &T) -> bool {
    free_vars(
        terms,
        RelevantInIgnoringSortAnnQ {
            target: x,
            found: false,
        },
        RelEnv::default(),
        t,
    )
    .found
}

struct SetRelInIgnoringQ {
    /// The candidates that have not been ruled out yet.
    remaining: VarSet,
}

impl ComputeFree for SetRelInIgnoringQ {
    type Env = RelEnv;
    const IGNORE_SORTS: IgnoreSorts = IgnoreSorts::IgnoreInAnnotations;
    fn variable(&mut self, env: &RelEnv, x: u32) -> Flow {
        if x >= env.depth && !is_irrelevant(&env.relevance) {
            self.remaining.delete((x - env.depth) as usize);
            // Upstream's `CollectSFII`'s `<>` checks `VarSet.null` between
            // the two halves and skips the second; the same short-circuit,
            // said out loud.
            if self.remaining.is_empty() {
                return Flow::Stop;
            }
        }
        Flow::Continue
    }
}

/// `setRelInIgnoring`: of the given variables, which ones do **not** occur
/// relevantly outside sort annotations?
pub fn set_rel_in_ignoring<T: Free>(terms: &mut Terms, xs: VarSet, t: &T) -> VarSet {
    if xs.is_empty() {
        return xs;
    }
    free_vars(
        terms,
        SetRelInIgnoringQ { remaining: xs },
        RelEnv::default(),
        t,
    )
    .remaining
}

/* -------------------------------------------------------------------------- */
/* Closedness                                                                 */
/* -------------------------------------------------------------------------- */

struct ClosedQ {
    closed: bool,
}

impl ComputeFree for ClosedQ {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 {
            self.closed = false;
            Flow::Stop
        } else {
            Flow::Continue
        }
    }
}

/// `closed`: is this closed?
///
/// Note for callers: when the thing is a [`TermId`], prefer
/// `Terms::is_closed`, which reads the arena's cached free-variable bound in
/// O(1) instead of walking the term. This function exists for the cases the
/// cache does not cover (telescopes, clauses, tuples) and for parity with
/// upstream.
pub fn closed<T: Free>(terms: &mut Terms, t: &T) -> bool {
    free_vars(terms, ClosedQ { closed: true }, Depth(0), t).closed
}

/* -------------------------------------------------------------------------- */
/* Collecting free variables                                                  */
/* -------------------------------------------------------------------------- */

struct FreeVarSetQ {
    out: VarSet,
}

impl ComputeFree for FreeVarSetQ {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 {
            self.out.insert((x - env.0) as usize);
        }
        Flow::Continue
    }
}

/// `freeVarSet`: the set of free variables.
pub fn free_var_set<T: Free>(terms: &mut Terms, t: &T) -> VarSet {
    free_vars(terms, FreeVarSetQ { out: VarSet::new() }, Depth(0), t).out
}

struct FreeVarListQ {
    out: Vec<u32>,
}

impl ComputeFree for FreeVarListQ {
    type Env = Depth;
    fn variable(&mut self, env: &Depth, x: u32) -> Flow {
        if x >= env.0 {
            self.out.push(x - env.0);
        }
        Flow::Continue
    }
}

/// `freeVarList`: a possibly non-unique list of free variables, in
/// preorder-traversal order.
///
/// Upstream needs a non-flipped `Endo` to recover left-to-right order from a
/// right fold; the traversal here is a left-to-right walk, so pushing gives
/// that order directly.
pub fn free_var_list<T: Free>(terms: &mut Terms, t: &T) -> Vec<u32> {
    free_vars(terms, FreeVarListQ { out: Vec::new() }, Depth(0), t).out
}

/* -------------------------------------------------------------------------- */
/* Legacy API: views of a VarMap                                              */
/* -------------------------------------------------------------------------- */

/// `filterVarMap`.
pub fn filter_var_map(f: impl FnMut(&VarOcc) -> bool, m: &VarMap) -> VarSet {
    let mut f = f;
    let mut out = VarSet::new();
    for (i, occ) in m.iter() {
        if f(occ) {
            out.insert(*i as usize);
        }
    }
    out
}

/// `filterVarMapToList`.
pub fn filter_var_map_to_list(mut f: impl FnMut(&VarOcc) -> bool, m: &VarMap) -> Vec<u32> {
    m.iter()
        .filter(|(_, occ)| f(occ))
        .map(|(i, _)| *i)
        .collect()
}

/// `stronglyRigidVars`: variables under only, and at least one, inductive
/// constructors.
pub fn strongly_rigid_vars(m: &VarMap) -> VarSet {
    filter_var_map(|o| o.flex_rig.is_strongly_rigid(), m)
}

/// `unguardedVars`: variables at top, or only under inductive record
/// constructors, lambdas and Pis.
///
/// Recorded separately from the strongly rigid ones because an unguarded
/// occurrence can still *become* strongly rigid when put under a constructor,
/// whereas a weakly rigid one stays weakly rigid.
pub fn unguarded_vars(m: &VarMap) -> VarSet {
    filter_var_map(|o| o.flex_rig.is_unguarded(), m)
}

/// `rigidVars`: strongly rigid, unguarded or weakly rigid.
pub fn rigid_vars(m: &VarMap) -> VarSet {
    filter_var_map(
        |o| {
            matches!(
                o.flex_rig,
                FlexRig::WeaklyRigid | FlexRig::Unguarded | FlexRig::StronglyRigid
            )
        },
        m,
    )
}

/// `flexibleVars`: variables occurring in arguments of metas, with the metas
/// they are tainted by.
///
/// These are only *potentially* free, depending on how the metas get
/// instantiated.
pub fn flexible_vars(m: &VarMap) -> Vec<(u32, MetaSet)> {
    m.iter()
        .filter_map(|(i, occ)| match &occ.flex_rig {
            FlexRig::Flexible(ms) => Some((*i, ms.clone())),
            _ => None,
        })
        .collect()
}

/// `allVars`.
pub fn all_vars(m: &VarMap) -> VarSet {
    filter_var_map(|_| true, m)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::size_of;

    /* -- MetaSet and FlexRig -------------------------------------------- */

    fn meta(n: u64) -> MetaId {
        MetaId::new(n, Default::default())
    }

    #[test]
    fn meta_set_is_a_sorted_deduplicated_set() {
        let mut ms = MetaSet::empty();
        assert!(ms.is_empty());
        ms.insert(meta(3));
        ms.insert(meta(1));
        ms.insert(meta(3));
        assert_eq!(ms.len(), 2);
        assert_eq!(
            ms.iter().copied().collect::<Vec<_>>(),
            vec![meta(1), meta(3)]
        );
        let other = MetaSet::singleton(meta(2));
        assert_eq!(ms.union(&other).len(), 3);
        assert_eq!(ms.union(&MetaSet::empty()), ms);
        assert_eq!(MetaSet::empty().union(&ms), ms);
        // `mempty` allocates nothing.
        assert_eq!(MetaSet::empty().len(), 0);
    }

    #[test]
    fn meta_set_to_blocker_is_unblock_on_any() {
        use Blocker;
        assert!(MetaSet::empty().to_blocker().is_never());
        assert_eq!(
            MetaSet::singleton(meta(1)).to_blocker(),
            Blocker::UnblockOnMeta(meta(1))
        );
        let ms = MetaSet::from_iter([meta(1), meta(2)]);
        assert_eq!(
            ms.to_blocker(),
            Blocker::any([
                Blocker::UnblockOnMeta(meta(1)),
                Blocker::UnblockOnMeta(meta(2))
            ])
        );
        assert!(FlexRig::<MetaSet>::WeaklyRigid.to_blocker().is_never());
        assert_eq!(
            FlexRig::Flexible(MetaSet::singleton(meta(4))).to_blocker(),
            Blocker::UnblockOnMeta(meta(4))
        );
    }

    /// `addFlexRig` is the meet of the information lattice, with meta sets
    /// unioned; `composeFlexRig` is context accumulation, where `Flexible`
    /// dominates and `Unguarded` is the unit.  Both are idempotent and
    /// commutative on the non-`Flexible` part.
    #[test]
    fn flex_rig_semiring() {
        let f = |ns: &[u64]| -> FlexRig<MetaSet> {
            FlexRig::Flexible(ns.iter().copied().map(meta).collect())
        };
        let sr: FlexRig<MetaSet> = FlexRig::StronglyRigid;
        let ug: FlexRig<MetaSet> = FlexRig::Unguarded;
        let wr: FlexRig<MetaSet> = FlexRig::WeaklyRigid;

        // add: StronglyRigid > Unguarded > WeaklyRigid > Flexible.
        assert_eq!(sr.add_flex_rig(&f(&[1])), sr);
        assert_eq!(f(&[1]).add_flex_rig(&sr), sr);
        assert_eq!(ug.add_flex_rig(&wr), ug);
        assert_eq!(wr.add_flex_rig(&ug), ug);
        assert_eq!(wr.add_flex_rig(&f(&[1])), wr);
        assert_eq!(f(&[1]).add_flex_rig(&f(&[2])), f(&[1, 2]));
        // `zero` is the unit of add, `omega` is absorptive.
        let zero = FlexRig::<MetaSet>::zero();
        assert_eq!(zero.add_flex_rig(&wr), wr);
        assert_eq!(wr.add_flex_rig(&zero), wr);
        assert_eq!(FlexRig::<MetaSet>::omega(), sr);

        // compose: Flexible dominates, WeaklyRigid destroys strong rigidity,
        // Unguarded is the unit.
        assert_eq!(f(&[1]).compose_flex_rig(&sr), f(&[1]));
        assert_eq!(sr.compose_flex_rig(&f(&[1])), f(&[1]));
        assert_eq!(f(&[1]).compose_flex_rig(&f(&[2])), f(&[1, 2]));
        assert_eq!(wr.compose_flex_rig(&sr), wr);
        assert_eq!(sr.compose_flex_rig(&wr), wr);
        let one = FlexRig::<MetaSet>::one();
        assert_eq!(one.compose_flex_rig(&sr), sr);
        assert_eq!(sr.compose_flex_rig(&one), sr);
        assert_eq!(one.compose_flex_rig(&one), ug);
        // Idempotence.
        for r in [sr.clone(), ug.clone(), wr.clone(), f(&[1])] {
            assert_eq!(r.add_flex_rig(&r), r);
            assert_eq!(r.compose_flex_rig(&r), r);
        }

        // The `()` instantiation, which upstream also specialises for.
        let u: FlexRig<()> = FlexRig::Flexible(());
        assert_eq!(u.compose_flex_rig(&FlexRig::StronglyRigid), u);
    }

    #[test]
    fn flex_rig_predicates() {
        assert!(FlexRig::Flexible(MetaSet::empty()).is_flexible());
        assert!(FlexRig::<MetaSet>::Unguarded.is_unguarded());
        assert!(FlexRig::<MetaSet>::WeaklyRigid.is_weakly_rigid());
        assert!(FlexRig::<MetaSet>::StronglyRigid.is_strongly_rigid());
        assert!(!FlexRig::<MetaSet>::StronglyRigid.is_flexible());
    }

    #[test]
    fn var_occ_semiring_units() {
        let one = VarOcc::<MetaSet>::one();
        let top = VarOcc::<MetaSet>::top();
        let zero = VarOcc::<MetaSet>::default();
        // `one` is the unit of composition ...
        assert_eq!(one.compose(&top), top);
        assert_eq!(top.compose(&one), top);
        // ... `top` is absorptive under aggregation ...
        assert_eq!(top.add(&zero), top);
        assert_eq!(zero.add(&top), top);
        // ... and `zero` is its unit.
        assert_eq!(zero.add(&one), one);
        assert!(zero.flex_rig.is_flexible());
        assert!(one.flex_rig.is_unguarded());
        assert!(top.flex_rig.is_strongly_rigid());
    }

    #[test]
    fn var_map_combines_rather_than_overwrites() {
        // Issue #3052: the inherited `IntMap` monoid drops information.
        let mut m = VarMap::<MetaSet>::new();
        m.insert_with_add(0, VarOcc::default());
        m.insert_with_add(0, VarOcc::top());
        assert_eq!(m.len(), 1);
        assert!(m.lookup(0).unwrap().flex_rig.is_strongly_rigid());
        m.insert_with_add(2, VarOcc::one());
        // Ascending key order, as `IntMap.toList`.
        assert_eq!(m.iter().map(|(i, _)| *i).collect::<Vec<_>>(), vec![0, 2]);
        assert!(m.lookup(1).is_none());
        assert_eq!(VarMap::<MetaSet>::singleton(4).len(), 1);
    }

    #[test]
    fn var_counts_counts() {
        let mut c = VarCounts::new();
        c.bump(3);
        c.bump(1);
        c.bump(3);
        assert_eq!(c.lookup(3), 2);
        assert_eq!(c.lookup(1), 1);
        assert_eq!(c.lookup(2), 0);
        assert_eq!(c.iter().map(|(i, _)| *i).collect::<Vec<_>>(), vec![1, 3]);
    }

    #[test]
    fn legacy_var_map_views() {
        let mut m = VarMap::<MetaSet>::new();
        m.insert_with_add(0, VarOcc::top()); // StronglyRigid
        m.insert_with_add(
            1,
            VarOcc {
                flex_rig: FlexRig::Unguarded,
                modality: unit_modality(),
            },
        );
        m.insert_with_add(
            2,
            VarOcc {
                flex_rig: FlexRig::WeaklyRigid,
                modality: unit_modality(),
            },
        );
        m.insert_with_add(
            3,
            VarOcc {
                flex_rig: FlexRig::Flexible(MetaSet::singleton(meta(9))),
                modality: unit_modality(),
            },
        );
        assert_eq!(strongly_rigid_vars(&m), VarSet::singleton(0));
        assert_eq!(unguarded_vars(&m), VarSet::singleton(1));
        assert_eq!(rigid_vars(&m), VarSet::from_list([0, 1, 2]));
        assert_eq!(all_vars(&m), VarSet::from_list([0, 1, 2, 3]));
        assert_eq!(flexible_vars(&m).len(), 1);
        assert_eq!(flexible_vars(&m)[0].0, 3);
        assert_eq!(
            filter_var_map_to_list(|o| o.flex_rig.is_weakly_rigid(), &m),
            vec![2]
        );
    }

    /* -- The environments ------------------------------------------------ */
    //
    // The environment update rules are where the traversal's real content
    // lives (`defaultUnderFlexRig` and friends), and they are testable
    // without building a single term.

    #[test]
    fn depth_env_is_just_an_offset() {
        let e = Depth(0);
        assert_eq!(e.under_binders(1).0, 1);
        assert_eq!(e.under_binders(1).under_binders(4).0, 5);
        // No context tracking, so upstream does not `unSpine` for these
        // (asserted at compile time next to the impl) ...
        // ... and every context update is the identity.
        assert_eq!(e.under_flex_rig(&FlexRig::WeaklyRigid), e);
        assert_eq!(e.under_modality(&top_modality()), e);
        assert_eq!(e.under_relevance(&irrelevant()), e);
        assert_eq!(size_of::<Depth>(), 4, "must stay register-sized");
    }

    /// The loose-bound pruning in [`FreeWalk::term`] at its exact boundary:
    /// the sought index is `depth + target`, and a subterm is skipped only
    /// when `loose <= depth + target`.  An off-by-one there answers "not
    /// free" for a variable that is.
    #[test]
    fn loose_pruning_keeps_the_boundary_variable() {
        use crate::syntax_internal::{Abs, Terms};
        use agda_syntax::common::default_arg_info;
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let x = agda_utils::Symbol::from_index(0);
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let v1 = a.var(Tier::Persistent, 1, &[]);
        let v2 = a.var(Tier::Persistent, 2, &[]);
        // At depth 0.
        assert!(free_in(&mut a, 0, &v0));
        assert!(!free_in(&mut a, 1, &v0));
        assert!(free_in(&mut a, 1, &v1));
        assert!(free_in_ignoring_sorts(&mut a, 2, &v2));
        assert!(!free_in_ignoring_sorts(&mut a, 3, &v2));
        // Under a binder: `\y -> 1` mentions outer variable 0 (loose 1), and
        // `\y -> 0` is closed.
        let l1 = a.lam(Tier::Persistent, i, Abs::abs(x, v1));
        let l0 = a.lam(Tier::Persistent, i, Abs::abs(x, v0));
        assert!(free_in(&mut a, 0, &l1));
        assert!(free_in_ignoring_sorts(&mut a, 0, &l1));
        assert!(!free_in(&mut a, 0, &l0));
        assert!(!free_in_ignoring_sorts(&mut a, 0, &l0));
        // A spine with a closed and an open argument: the open one is found.
        let f = a.lam(Tier::Persistent, i, Abs::abs(x, v2));
        let app = a.var(Tier::Persistent, 5, &[Elim::Apply(i, l0), Elim::Apply(i, f)]);
        assert!(free_in(&mut a, 1, &app));
        assert!(free_in(&mut a, 5, &app));
        assert!(!free_in(&mut a, 0, &app));
    }

    #[test]
    fn occ_env_composes_contexts() {
        let e = OccEnv::default();
        // `oneVarOcc`: unguarded, unit modality.
        assert!(e.occ.flex_rig.is_unguarded());
        assert_eq!(e.depth, 0);

        // `defaultUnderFlexRig` composes the new context on the outside.
        let wr = e.under_flex_rig(&FlexRig::WeaklyRigid);
        assert!(wr.occ.flex_rig.is_weakly_rigid());
        // WeaklyRigid then StronglyRigid stays weakly rigid: a constructor
        // under a lambda does not restore strong rigidity.
        let sr = wr.under_flex_rig(&FlexRig::StronglyRigid);
        assert!(sr.occ.flex_rig.is_weakly_rigid());
        // A meta taints everything below it.
        let fl = wr.under_flex_rig(&FlexRig::Flexible(MetaSet::singleton(meta(1))));
        assert!(fl.occ.flex_rig.is_flexible());

        // Binder depth survives a context change, and vice versa.
        assert_eq!(wr.under_binders(2).depth, 2);
        assert!(e.under_binders(2).occ.flex_rig.is_unguarded());

        // `defaultUnderRelevance` composes into the modality's relevance ...
        let irr = e.under_relevance(&irrelevant());
        assert!(is_irrelevant(&irr.occ.modality.relevance));
        // ... and `defaultUnderModality` likewise.
        let mut m = unit_modality();
        m.relevance = irrelevant();
        assert!(is_irrelevant(&e.under_modality(&m).occ.modality.relevance));
    }

    #[test]
    fn rel_env_accumulates_relevance_only() {
        let e = RelEnv::default();
        assert!(!is_irrelevant(&e.relevance));

        let mut m = unit_modality();
        m.relevance = irrelevant();
        assert!(is_irrelevant(&e.under_modality(&m).relevance));
        assert!(is_irrelevant(&e.under_relevance(&irrelevant()).relevance));
        // Irrelevance is absorptive under composition: once irrelevant,
        // always irrelevant.
        let irr = e.under_relevance(&irrelevant());
        assert!(is_irrelevant(
            &irr.under_relevance(&unit_relevance()).relevance
        ));
        assert_eq!(irr.under_binders(3).depth, 3);
    }

    /* -- The traversal --------------------------------------------------- */
    //
    // `Terms` exposes three term constructors so far (`var`, `def`, `lam`);
    // the arena builder that will add `con`/`pi`/`sort`/`level` and a way to
    // push an elimination spine is the other Wave 0 file.  So the arena tests
    // below cover variables, definitions and binders, and the elimination
    // cases are driven through `impl Free for [Elim]`, which needs no slab.

    use crate::syntax_internal::{ArgInfoId, ClauseRecursive, QNameId};
    use agda_syntax::common::{default_arg_info, ProjOrigin};
    use agda_syntax::position::Range;

    /// A binder name. Free-variable analysis never reads it, but interning
    /// properly keeps the value usable by anything that does.
    fn sym(n: u32) -> agda_utils::Symbol {
        agda_utils::intern(&format!("x{n}"))
    }

    #[test]
    fn free_variables_of_a_variable() {
        let mut a = Terms::new();
        let t = a.var(Tier::Persistent, 3, &[]);
        assert_eq!(free_var_set(&mut a, &t), VarSet::singleton(3));
        assert_eq!(free_var_list(&mut a, &t), vec![3]);
        assert!(free_in(&mut a, 3, &t));
        assert!(!free_in(&mut a, 2, &t));
        assert!(free_in_ignoring_sorts(&mut a, 3, &t));
        assert!(!closed(&mut a, &t));
        assert_eq!(free_var_counts(&mut a, &t).lookup(3), 1);
        assert_eq!(free_var_counts(&mut a, &t).lookup(2), 0);
        // At top position the occurrence is unguarded (`oneVarOcc`).
        let m = free_var_map(&mut a, &t);
        assert_eq!(m.len(), 1);
        assert!(m.lookup(3).unwrap().flex_rig.is_unguarded());
        assert_eq!(free_var_map_ignore_ann(&mut a, &t).len(), 1);
        assert!(var_occurrence_in(&mut a, 3, &t).is_some());
        assert!(var_occurrence_in(&mut a, 4, &t).is_none());
        assert!(relevant_in_ignoring_sort_ann(&mut a, 3, &t));
        assert!(!relevant_in_ignoring_sort_ann(&mut a, 4, &t));
        // A `Def` with an empty spine is closed.
        let d = a.def(Tier::Persistent, QNameId(0), &[]);
        assert!(closed(&mut a, &d));
        assert_eq!(free_var_set(&mut a, &d), VarSet::new());
    }

    #[test]
    fn a_binder_shifts_the_depth() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());

        // \x. x  is closed.
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let id = a.lam(Tier::Persistent, ai, Abs::abs(sym(0), v0));
        assert_eq!(free_var_set(&mut a, &id), VarSet::new());
        assert!(closed(&mut a, &id));
        assert!(is_binder_used(&mut a, &Abs::abs(sym(0), v0)));

        // \x. y  with `y` the outer variable 0.
        let v1 = a.var(Tier::Persistent, 1, &[]);
        let k = a.lam(Tier::Persistent, ai, Abs::abs(sym(0), v1));
        assert_eq!(free_var_set(&mut a, &k), VarSet::singleton(0));
        assert!(!closed(&mut a, &k));
        assert!(!is_binder_used(&mut a, &Abs::abs(sym(0), v1)));
        // A lambda is not guarding: the occurrence becomes weakly rigid.
        let m = free_var_map(&mut a, &k);
        assert!(m.lookup(0).unwrap().flex_rig.is_weakly_rigid());
        // Two binders shift by two.
        let kk = a.lam(Tier::Persistent, ai, Abs::abs(sym(0), k));
        assert!(closed(&mut a, &kk));

        // `NoAbs` introduces no variable, so it does not shift.
        let no = Abs::no_abs(sym(0), v1);
        assert_eq!(free_var_set(&mut a, &no), VarSet::singleton(1));
        assert!(!is_binder_used(&mut a, &no), "a NoAbs binder is never used");
        assert_eq!(
            free_var_set(&mut a, &Abs::abs(sym(0), v1)),
            VarSet::singleton(0)
        );
    }

    #[test]
    fn eliminations_compose_modality_and_visit_endpoints() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let mut irr_info = default_arg_info();
        irr_info.modality.relevance = irrelevant();
        let irr = a.intern_arg_info(irr_info);

        let x = a.var(Tier::Persistent, 0, &[]);
        let y = a.var(Tier::Persistent, 1, &[]);

        // `Apply` visits the argument; `Proj` visits nothing.
        let spine = [
            Elim::Apply(ai, x),
            Elim::Proj(ProjOrigin::ProjPrefix, QNameId(0)),
            Elim::Apply(ai, y),
        ];
        assert_eq!(free_var_set(&mut a, &&spine[..]), VarSet::from_list([0, 1]));
        assert_eq!(free_var_list(&mut a, &&spine[..]), vec![0, 1]);
        assert_eq!(
            free_var_set(&mut a, &&spine[1..2]),
            VarSet::new(),
            "a projection has no free variables"
        );

        // An irrelevant argument position makes the occurrence irrelevant,
        // which is exactly what `relevantInIgnoringSortAnn` tests for.
        let irr_spine = [Elim::Apply(irr, x)];
        assert_eq!(free_var_set(&mut a, &&irr_spine[..]), VarSet::singleton(0));
        assert!(!relevant_in_ignoring_sort_ann(&mut a, 0, &&irr_spine[..]));
        assert!(relevant_in_ignoring_sort_ann(
            &mut a,
            0,
            &&[Elim::Apply(ai, x)][..]
        ));
        // `setRelInIgnoring` returns the variables that do *not* occur
        // relevantly, so an irrelevant occurrence leaves 0 in the set.
        assert_eq!(
            set_rel_in_ignoring(&mut a, VarSet::singleton(0), &&irr_spine[..]),
            VarSet::singleton(0)
        );
        assert!(
            set_rel_in_ignoring(&mut a, VarSet::singleton(0), &&[Elim::Apply(ai, x)][..]).is_empty()
        );

        // `IApply x y r` visits all three components.
        let ia = [Elim::IApply(x, y, x)];
        assert_eq!(free_var_set(&mut a, &&ia[..]), VarSet::from_list([0, 1]));
        assert_eq!(free_var_list(&mut a, &&ia[..]), vec![0, 1, 0]);
    }

    /// The `unSpine` emulation keys off the first projection in the spine; see
    /// [`FreeWalk::term`].
    #[test]
    fn first_proj_finds_the_split_point() {
        let mut a = Terms::new();
        let t = a.var(Tier::Persistent, 0, &[]);
        let p = Elim::Proj(ProjOrigin::ProjPrefix, QNameId(0));
        let ap = Elim::Apply(ArgInfoId(0), t);
        assert_eq!(first_proj(&[]), None);
        assert_eq!(first_proj(&[ap, ap]), None);
        assert_eq!(first_proj(&[p]), Some(0));
        assert_eq!(first_proj(&[ap, p, ap]), Some(1));
        assert_eq!(
            first_proj(&[ap, p, ap, p]),
            Some(1),
            "the *first* projection is the split point: WeaklyRigid is \
             idempotent under composition, so later ones add nothing"
        );
        assert_eq!(first_proj(&[Elim::IApply(t, t, t), p]), Some(1));
    }

    #[test]
    fn any_free_var_short_circuits() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let x = a.var(Tier::Persistent, 0, &[]);
        let y = a.var(Tier::Persistent, 1, &[]);
        let z = a.var(Tier::Persistent, 2, &[]);
        let spine = [Elim::Apply(ai, x), Elim::Apply(ai, y), Elim::Apply(ai, z)];

        // The predicate must not be called again once the answer is known.
        // This is the property upstream gets from `Any`'s laziness, and it is
        // what `Flow::Stop` exists to reproduce.
        let mut seen = Vec::new();
        let found = any_free_var(
            &mut a,
            |v| {
                seen.push(v);
                v == 0
            },
            &&spine[..],
        );
        assert!(found);
        assert_eq!(seen, vec![0], "stopped at the first hit");

        let mut seen = Vec::new();
        assert!(!any_free_var(
            &mut a,
            |v| {
                seen.push(v);
                v == 99
            },
            &&spine[..]
        ));
        assert_eq!(seen, vec![0, 1, 2], "left to right, nothing missed");

        assert!(all_free_var(&mut a, |v| v < 3, &&spine[..]));
        assert!(!all_free_var(&mut a, |v| v < 2, &&spine[..]));
        assert!(any_free_var_ignore_all(&mut a, |v| v == 2, &&spine[..]));
        assert!(all_free_var_ignore_all(&mut a, |v| v < 3, &&spine[..]));
        assert!(!all_free_var_ignore_all(&mut a, |v| v < 1, &&spine[..]));
    }

    #[test]
    fn set_rel_in_ignoring_empties_and_stops() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let x = a.var(Tier::Persistent, 1, &[]);
        let spine = [Elim::Apply(ai, x)];

        // Candidates {0,1,2}: only 1 occurs, so {0,2} come back.
        assert_eq!(
            set_rel_in_ignoring(&mut a, VarSet::from_list([0, 1, 2]), &&spine[..]),
            VarSet::from_list([0, 2])
        );
        // An empty candidate set short-circuits before the walk starts.
        assert!(set_rel_in_ignoring(&mut a, VarSet::new(), &&spine[..]).is_empty());
        // A single candidate that occurs empties the set, stopping the walk.
        assert!(set_rel_in_ignoring(&mut a, VarSet::singleton(1), &&spine[..]).is_empty());
    }

    #[test]
    fn tuples_options_and_slices_are_traversable() {
        let mut a = Terms::new();
        let x = a.var(Tier::Persistent, 0, &[]);
        let y = a.var(Tier::Persistent, 4, &[]);
        assert_eq!(free_var_set(&mut a, &(x, y)), VarSet::from_list([0, 4]));
        assert_eq!(free_var_set(&mut a, &Some(y)), VarSet::singleton(4));
        assert_eq!(free_var_set(&mut a, &None::<TermId>), VarSet::new());
        assert!(closed(&mut a, &None::<TermId>));
        assert_eq!(free_var_set(&mut a, &vec![x, y]), VarSet::from_list([0, 4]));
        assert_eq!(free_var_set(&mut a, &(x, y, x)), VarSet::from_list([0, 4]));
        assert_eq!(free_var_list(&mut a, &(x, y, x)), vec![0, 4, 0]);
        // Duplicate occurrences are counted, not deduplicated ...
        assert_eq!(free_var_counts(&mut a, &(x, y, x)).lookup(0), 2);
        // ... and aggregated in the `VarMap`.
        assert_eq!(free_var_map(&mut a, &(x, y, x)).len(), 2);
    }

    #[test]
    fn a_clause_visits_only_its_body() {
        let mut a = Terms::new();
        let x = a.var(Tier::Persistent, 0, &[]);
        let tel = Tele::empty();
        assert!(closed(&mut a, &tel));
        assert_eq!(free_var_set(&mut a, &tel), VarSet::new());

        let cl = Clause {
            lhs_range: Range::default(),
            full_range: Range::default(),
            tel: Tele::empty(),
            named_pats: Box::new([]),
            body: Some(x),
            ty: None,
            catchall: Default::default(),
            recursive: ClauseRecursive::MaybeRecursive,
            unreachable: None,
            ellipsis: Default::default(),
            where_module: None,
        };
        assert_eq!(free_var_set(&mut a, &cl), VarSet::singleton(0));
        let absurd = Clause {
            body: None,
            ..cl.clone()
        };
        assert_eq!(free_var_set(&mut a, &absurd), VarSet::new());
        assert!(closed(&mut a, &absurd));
    }

    /// The result of a free-variable computation must be allocation-free
    /// whenever every index is `< 64`, which upstream's own instrumentation
    /// says is more than 99.9999% of the time. `is_inline` is exactly
    /// that predicate: an inline [`VarSet`] holds no pointer.
    ///
    /// This guards the property *this* module depends on, and the one
    /// `substitute` will depend on next: `raise`/`applySubst` weaken and
    /// strengthen these sets on every traversal, so an allocation here is an
    /// allocation per substitution.
    #[test]
    fn free_variable_sets_of_shallow_terms_do_not_allocate() {
        let mut a = Terms::new();
        let ai = a.intern_arg_info(default_arg_info());
        let x = a.var(Tier::Persistent, 0, &[]);
        let y = a.var(Tier::Persistent, 63, &[]);
        let spine = [Elim::Apply(ai, x), Elim::Apply(ai, y)];

        assert!(free_var_set(&mut a, &x).is_inline());
        assert!(free_var_set(&mut a, &y).is_inline(), "index 63 is the last one");
        assert!(free_var_set(&mut a, &&spine[..]).is_inline());
        assert!(free_var_set(&mut a, &None::<TermId>).is_inline());
        // Index 64 is the crossover: from here on an allocation is expected.
        let z = a.var(Tier::Persistent, 64, &[]);
        assert!(!free_var_set(&mut a, &z).is_inline());
    }

    /// Set algebra on single-word sets must stay inline too.
    ///
    /// **Known failure of `agda_utils::VarSet::weaken`**, kept here as the
    /// reproduction rather than silently worked around: `weaken` allocates
    /// `len + word_shift + 1` words unconditionally, so weakening a one-word
    /// set by 1 spills past `SmallVec<[u64; 1]>`'s inline capacity and heap
    /// allocates, and `canonicalize` shrinking it back to one word does not
    /// un-spill it. `raise` is on the hot path of every substitution, so this
    /// is one allocation per `raise`. Reported to the owner of
    /// `crates/agda-utils/src/var_set.rs`; the fix is a `len + word_shift +
    /// (bit_shift != 0 && top word would overflow)` length, or a
    /// single-word fast path as upstream's `weaken` has
    /// (`clz# w >= n` keeps it a `VS#`).
    #[test]
    #[ignore = "reproduces a known agda_utils::VarSet::weaken regression"]
    fn single_word_set_algebra_stays_inline() {
        let a = VarSet::from_list([0, 3, 17]);
        let b = VarSet::from_list([3, 62]);
        assert!(a.is_inline() && b.is_inline());
        assert!(a.union(&b).is_inline());
        assert!(a.intersection(&b).is_inline());
        assert!(a.difference(&b).is_inline());
        assert!(a.strengthen(1).is_inline());
        assert!(a.clone().is_inline());
        assert!(
            a.weaken(1).is_inline(),
            "weakening a one-word set by one bit must not allocate"
        );
    }

    /* -- Microbenchmark -------------------------------------------------- */

    /// The cost of the two [`VarSet`] paths, side by side.
    ///
    /// Ignored by default: it is a timing measurement, not an assertion, and
    /// at `opt-level = 0` it measures nothing useful. Run it with
    ///
    /// ```text
    /// cargo test -p agda-tc --release -- --ignored --nocapture var_set_paths
    /// ```
    ///
    /// It is deliberately a unit benchmark and not a library-wide one: a
    /// whole-library run needs tens of gigabytes and this machine has 32.
    #[test]
    #[ignore = "timing measurement; run explicitly with --release --ignored"]
    fn var_set_paths_microbenchmark() {
        use std::time::Instant;

        const N: usize = 2_000_000;

        fn bench(name: &str, mut f: impl FnMut(usize) -> usize) {
            // Warm up, then measure.
            let mut acc = 0usize;
            for i in 0..10_000 {
                acc = acc.wrapping_add(f(i));
            }
            let t0 = Instant::now();
            for i in 0..N {
                acc = acc.wrapping_add(f(i));
            }
            let d = t0.elapsed();
            println!(
                "{name:38} {:7.2} ns/op   (checksum {acc})",
                d.as_nanos() as f64 / N as f64
            );
        }

        // The shape a free-variable computation actually has: start empty,
        // insert a handful of indices, then query.
        bench("small: build {0,1,3} + query", |i| {
            let mut s = VarSet::new();
            s.insert(i % 4);
            s.insert(1);
            s.insert(3);
            s.len() + s.member(1) as usize
        });
        bench("big:   build {0,1,3,200} + query", |i| {
            let mut s = VarSet::new();
            s.insert(i % 4);
            s.insert(1);
            s.insert(200);
            s.len() + s.member(1) as usize
        });

        let small_a = VarSet::from_list([0, 1, 3, 17]);
        let small_b = VarSet::from_list([1, 4, 62]);
        let big_a = VarSet::from_list([0, 1, 3, 17, 200]);
        let big_b = VarSet::from_list([1, 4, 62, 201]);

        bench("small: union", |_| small_a.union(&small_b).len());
        bench("big:   union", |_| big_a.union(&big_b).len());
        bench("small: difference", |_| small_a.difference(&small_b).len());
        bench("big:   difference", |_| big_a.difference(&big_b).len());
        bench("small: member", |i| small_a.member(i % 64) as usize);
        bench("big:   member", |i| big_a.member(i % 256) as usize);
        bench("small: iterate", |_| small_a.iter().sum());
        bench("big:   iterate", |_| big_a.iter().sum());
        bench("small: strengthen 1", |_| small_a.strengthen(1).len());
        bench("big:   strengthen 1", |_| big_a.strengthen(1).len());
        bench("small: weaken 1", |_| small_a.weaken(1).len());
        bench("big:   weaken 1", |_| big_a.weaken(1).len());
        bench("small: clone", |_| small_a.clone().len());
        bench("big:   clone", |_| big_a.clone().len());
    }

    /// A deep de Bruijn index is the only thing that forces the overflow
    /// representation, which is why it is a rounding error in practice.
    #[test]
    fn a_deep_index_forces_the_overflow_path() {
        let mut a = Terms::new();
        let t = a.var(Tier::Persistent, 200, &[]);
        let s = free_var_set(&mut a, &t);
        assert!(!s.is_inline());
        assert_eq!(s, VarSet::singleton(200));
        assert_eq!(s.len(), 1);
        // A context of 64 variables still fits one word.
        let t = a.var(Tier::Persistent, 63, &[]);
        assert!(free_var_set(&mut a, &t).is_inline());
    }
}

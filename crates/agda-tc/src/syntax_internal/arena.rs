//! Arena construction, promotion, and the `arena-paranoia` validation mode.
//!
//! Two tiers, one allocation point, and the risk that the arena discipline
//! leaks.
//!
//! # Why the validation mode exists, and why it is first
//!
//! "The arena discipline leaks" was ranked first among all the risks in the
//! design, for this reason:
//!
//! > A scratch id stored into `TCState`, or an arena truncated while an id is
//! > still live, gives a *wrong term* rather than a crash — the worst failure
//! > mode there is. [...] Build the paranoia mode in Wave 0, not later.
//!
//! Three mechanisms answer that, in increasing cost:
//!
//! 1. **[`Persistent<T>`](super::Persistent), always on.**  Every `TCState`
//!    field that stores a term stores a `Persistent<TermId>`, constructible
//!    only by [`Terms::promote`] or [`Terms::persist`].  A scratch id in
//!    long-lived state is a *type* error.
//! 2. **The persistent-child invariant, always on.**  A node in the persistent
//!    tier may not reference a scratch child.  Checked at the single
//!    allocation point ([`Terms::alloc`]), so a violation is caught where it is
//!    *created*, naming the culprit, rather than at some later innocent read.
//! 3. **Liveness stamps, `--features arena-paranoia` only.**  See
//!    [`Paranoia`].
//!
//! Mechanism 3 is the one that catches the failure the design document is
//! frightened of, and it is worth being precise about why the obvious cheaper
//! version does not work. The design suggested "a generation counter on the scratch
//! arena"; a bare generation counter cannot catch this. After
//! `truncate_scratch(mark)`, a stale handle *below* the new high-water mark
//! aliases a live node of the right shape, and every read of it succeeds with
//! a wrong answer. Only refusing to reuse the index space makes the aliasing
//! observable, so under the feature `truncate_scratch` does not truncate: it
//! marks the reclaimed range dead and lets the arena grow.
//!
//! Consequences, which are deliberate: a paranoia build leaks the scratch tier
//! monotonically and is slow. **Never take a peak-RSS measurement from one.**

use super::{
    abs_flag, con_flag, Abs, AbsKind, ArgInfoId, ConHeadId, ConInfo, Dom,
    DomId, DomKey, DummyKind, Elim, Elims, Level, LevelId, LitId, MetaIdx, Node, NodeTag, Persistent,
    PlusLevel, PlusSlice, QNameId, ScratchMark, Sort, SortId, Term, TermId, TermSlice, Terms, Tier,
    Type, Univ, FLAG_BRAVE, SCRATCH_BIT,
};
use agda_syntax::common::MetaId;
use agda_utils::Symbol;
use rustc_hash::FxHashMap;
use smallvec::SmallVec;

/* -------------------------------------------------------------------------- */
/* Free-variable bounds                                                      */
/* -------------------------------------------------------------------------- */

/// "Not computed, or too large to represent."
///
/// Never *wrong*, only imprecise: every operation that consults a bound must
/// still be correct when it reads this.
pub const LOOSE_UNKNOWN: u32 = u32::MAX;

/// The bound of a term that mentions no free variable at all.
pub const LOOSE_CLOSED: u32 = 0;

/// Join two free-variable bounds: the larger, with [`LOOSE_UNKNOWN`]
/// absorptive.
#[inline]
#[must_use]
pub fn loose_join(a: u32, b: u32) -> u32 {
    if a == LOOSE_UNKNOWN || b == LOOSE_UNKNOWN {
        LOOSE_UNKNOWN
    } else {
        a.max(b)
    }
}

/// Push a bound under one binder: variable 0 of the body is bound here.
#[inline]
#[must_use]
pub fn loose_under_binder(a: u32) -> u32 {
    if a == LOOSE_UNKNOWN {
        LOOSE_UNKNOWN
    } else {
        a.saturating_sub(1)
    }
}

/* -------------------------------------------------------------------------- */
/* Children, for the persistent-child invariant                              */
/* -------------------------------------------------------------------------- */

/// Every node handle the given node references directly.
///
/// `Var`/`Def`/`Con`/`MetaV`/`Dummy` reference their children only through the
/// spine, which [`Terms::alloc_elims`] has already checked, and `Dummy`'s brave
/// payload, which [`Terms::dummy_brave`] checks.
pub(crate) fn node_children(n: &Node) -> [Option<u32>; 3] {
    match n.tag {
        NodeTag::Lam => [Some(n.c), None, None],
        NodeTag::Pi => [Some(n.c), Some(n.d), None],
        NodeTag::Sort | NodeTag::Level | NodeTag::DontCare | NodeTag::Univ => {
            [Some(n.a), None, None]
        }
        NodeTag::PiSort => [Some(n.b), Some(n.d), None],
        NodeTag::FunSort => [Some(n.a), Some(n.b), None],
        NodeTag::UnivSort => [Some(n.a), None, None],
        _ => [None, None, None],
    }
}

/// The handles an [`Elim`] holds.
#[inline]
fn elim_children(e: Elim) -> smallvec::SmallVec<[u32; 3]> {
    match e {
        Elim::Apply(_, t) => smallvec::smallvec![t.raw()],
        Elim::Proj(..) => smallvec::SmallVec::new(),
        Elim::IApply(x, y, r) => smallvec::smallvec![x.raw(), y.raw(), r.raw()],
    }
}

/* -------------------------------------------------------------------------- */
/* Level canonicalisation                                                     */
/* -------------------------------------------------------------------------- */

/// Steps 2 and 3 of upstream's `levelMax`: one entry per atom keeping the
/// largest offset, ordered by atom, and the closed part dropped when some
/// summand already reaches it.
///
/// # Why this is at the allocation point and not only in the smart constructor
///
/// `conversion::levels::level_max_view` already does this, and it is what
/// makes `LevelId` equality a sound and *complete* test for level equality on
/// the hash-consed persistent tier.  The trouble is that
/// [`Terms::max_level`] has callers that never went through it —
/// [`Terms::promote_level`] is the important one.  Promotion rewrites every
/// atom from a scratch handle to its interned counterpart, and *that rewrite
/// changes which atoms are equal and how they order*: on the scratch tier two
/// structurally identical atoms are two different ids (the tier is
/// deliberately not interned), so the summand list that was canonical with
/// respect to scratch ids is, once promoted, neither deduplicated nor sorted
/// with respect to persistent ones.
///
/// The observable consequence, which `conversion::tests` pins down: `a ⊔ b`
/// and `b ⊔ a` promoted to the interned tier came out as two different
/// `LevelId`s, and so `Set (a ⊔ b)` as two different `SortId`s — for one and
/// the same sort.  That is the same defect as the one
/// `conversion::levels::normalise_level` fixes, one layer further down, and it
/// is silent in exactly the same way: ids differ, so every id-equality test
/// downstream answers "not equal", which is always an over-rejection.
///
/// Canonicalising here fixes every path into the level arena at once, in the
/// spirit of this module's other invariant (`Terms::alloc` checks the
/// persistent-child rule at the single allocation point rather than at each
/// call site).  It is sound on the scratch tier too: merging two summands
/// whose atoms are equal under `Eq Term` is merging two occurrences of one
/// term (up to what `Eq Term` ignores: upstream's `levelMax` merges exactly
/// these) whichever tier they are in, and the ordering is a total order.  It is
/// additionally **complete** on the persistent tier, because
/// [`Terms::alloc_plus`] already refuses a persistent level with a scratch
/// atom, so there equal atoms always have equal ids.
///
/// Idempotent, so the smart constructor's own call is unaffected, and it takes
/// no allocation and no sort in the two cases that dominate — no summands at
/// all (every closed level) and exactly one (every `Set a`).
///
/// # The order is upstream's `Ord Term`, not `TermId` order
///
/// Summands are sorted and merged by [`super::ord::compare_term`], the port
/// of `Ord Term` (`TypeChecking/Substitute.hs:1652`), which is what
/// `levelMax`'s `MapS.fromListWith max` keys by.  It ignores what upstream's
/// `Eq Term` ignores (a constructor's `ConInfo`, a projection's origin, ...),
/// so `ℓ i1` written by the user and `ℓ i1` produced by reducing `ℓ (φ ∨ i1)`
/// are one summand, and a level's summands come out in the same order
/// whichever order their atoms were allocated (or re-interned from an
/// interface image) in.  By `TermId` they were two summands ordered by
/// allocation, and `equalLevel`'s positional pairing then depended on that
/// order: a warm run (imports loaded from images) rejected what a cold run
/// accepted.  See `ord.rs`.
fn canonical_summands(
    terms: &Terms,
    constant: u32,
    ps: &[PlusLevel],
) -> (u32, SmallVec<[PlusLevel; 4]>) {
    // Step 3 alone for the two shapes that cannot need step 2.
    let drop_constant = |n: u32, out: &SmallVec<[PlusLevel; 4]>| {
        let greatest = out.iter().map(|p| p.n).fold(0u32, std::cmp::max);
        if n <= greatest {
            0
        } else {
            n
        }
    };
    let mut out: SmallVec<[PlusLevel; 4]> = SmallVec::from_slice(ps);
    super::ord::sort_merge_summands(terms, &mut out);
    (drop_constant(constant, &out), out)
}

/* -------------------------------------------------------------------------- */
/* The paranoia mode                                                          */
/* -------------------------------------------------------------------------- */

/// Per-slot liveness stamps for the scratch tier.  `--features arena-paranoia`.
///
/// `live[i] == 0` means slot `i` has never been reclaimed.  A non-zero entry is
/// the *epoch* at which [`Terms::truncate_scratch`] killed it, so the panic
/// message names the reset point that invalidated the handle rather than just
/// saying "bad index".
#[cfg(feature = "arena-paranoia")]
#[derive(Default)]
pub struct Paranoia {
    nodes: Vec<u32>,
    elims: Vec<u32>,
    plus: Vec<u32>,
    doms: Vec<u32>,
    /// Scratch substitution nodes and `Cons` runs.  Added after a checkpoint
    /// kept a scratch `SubstId` across a truncation (see
    /// `TCState::truncate_query_scratch`): without these a stale substitution
    /// read back whatever was allocated at its index next.
    substs: Vec<u32>,
    subst_terms: Vec<u32>,
    /// `[lo, hi)`: slots of `substs` / `subst_terms` the last [`Paranoia::kill`]
    /// left wholly dead, which the next one need not rescan.  A birth inside
    /// the range cuts it back.
    substs_dead: (usize, usize),
    subst_terms_dead: (usize, usize),
    epoch: u32,
}

/// Without the feature this is a zero-sized type and every method below
/// compiles to nothing.
#[cfg(not(feature = "arena-paranoia"))]
#[derive(Default)]
pub struct Paranoia;

#[cfg(not(feature = "arena-paranoia"))]
impl Paranoia {
    #[inline(always)]
    pub(crate) fn born_node(&mut self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn born_elims(&mut self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn born_plus(&mut self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn born_dom(&mut self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn check_node(&self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn check_elims(&self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn check_plus(&self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn check_dom(&self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn born_subst(&mut self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn born_subst_terms(&mut self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn check_subst(&self, _i: usize) {}
    #[inline(always)]
    pub(crate) fn check_subst_terms(&self, _start: usize, _len: usize) {}
    #[inline(always)]
    pub(crate) fn kill(&mut self, _m: &ScratchMark) {}
    #[inline(always)]
    pub(crate) fn node_dead(&self, _i: usize) -> bool {
        false
    }
    /// Is the validation mode compiled in?
    #[inline(always)]
    pub fn enabled() -> bool {
        false
    }
    /// How many reads have been validated; always `0` without the feature.
    pub fn reads_checked() -> u64 {
        0
    }
}

#[cfg(feature = "arena-paranoia")]
impl Paranoia {
    pub(crate) fn born_node(&mut self, i: usize) {
        if self.nodes.len() <= i {
            self.nodes.resize(i + 1, 0);
        }
        self.nodes[i] = 0;
    }
    pub(crate) fn born_elims(&mut self, start: usize, len: usize) {
        if self.elims.len() < start + len {
            self.elims.resize(start + len, 0);
        }
        self.elims[start..start + len].fill(0);
    }
    pub(crate) fn born_plus(&mut self, start: usize, len: usize) {
        if self.plus.len() < start + len {
            self.plus.resize(start + len, 0);
        }
        self.plus[start..start + len].fill(0);
    }
    pub(crate) fn born_dom(&mut self, i: usize) {
        if self.doms.len() <= i {
            self.doms.resize(i + 1, 0);
        }
        self.doms[i] = 0;
    }

    #[track_caller]
    pub(crate) fn check_node(&self, i: usize) {
        match self.nodes.get(i) {
            Some(0) => {}
            Some(&e) => panic!(
                "arena-paranoia: read of scratch node {i}, reclaimed at scratch epoch {e} \
                 (a TermId outlived its problem's reset point)"
            ),
            None => panic!("arena-paranoia: read of never-allocated scratch node {i}"),
        }
        tally();
    }
    #[track_caller]
    pub(crate) fn check_elims(&self, start: usize, len: usize) {
        for (k, e) in self.elims[start..start + len].iter().enumerate() {
            assert_eq!(
                *e,
                0,
                "arena-paranoia: read of scratch elim {} (spine {start}..{}), \
                 reclaimed at scratch epoch {e}",
                start + k,
                start + len
            );
        }
        tally();
    }
    #[track_caller]
    pub(crate) fn check_plus(&self, start: usize, len: usize) {
        for e in &self.plus[start..start + len] {
            assert_eq!(
                *e, 0,
                "arena-paranoia: read of a scratch level summand reclaimed at epoch {e}"
            );
        }
        tally();
    }
    #[track_caller]
    pub(crate) fn check_dom(&self, i: usize) {
        match self.doms.get(i) {
            Some(0) => {}
            Some(&e) => panic!("arena-paranoia: read of scratch Dom {i}, reclaimed at epoch {e}"),
            None => panic!("arena-paranoia: read of never-allocated scratch Dom {i}"),
        }
        tally();
    }

    pub(crate) fn born_subst(&mut self, i: usize) {
        if self.substs.len() <= i {
            self.substs.resize(i + 1, 0);
        }
        self.substs[i] = 0;
        if i < self.substs_dead.1 {
            self.substs_dead.1 = i.max(self.substs_dead.0);
        }
    }
    pub(crate) fn born_subst_terms(&mut self, start: usize, len: usize) {
        if self.subst_terms.len() < start + len {
            self.subst_terms.resize(start + len, 0);
        }
        self.subst_terms[start..start + len].fill(0);
        if len != 0 && start < self.subst_terms_dead.1 {
            self.subst_terms_dead.1 = start.max(self.subst_terms_dead.0);
        }
    }
    #[track_caller]
    pub(crate) fn check_subst(&self, i: usize) {
        match self.substs.get(i) {
            Some(0) => {}
            Some(&e) => panic!(
                "arena-paranoia: read of scratch substitution {i}, reclaimed at scratch epoch {e} \
                 (a SubstId outlived its problem's reset point)"
            ),
            None => panic!("arena-paranoia: read of never-allocated scratch substitution {i}"),
        }
        tally();
    }
    #[track_caller]
    pub(crate) fn check_subst_terms(&self, start: usize, len: usize) {
        for e in &self.subst_terms[start..start + len] {
            assert_eq!(
                *e, 0,
                "arena-paranoia: read of a scratch substitution run reclaimed at epoch {e}"
            );
        }
        tally();
    }

    /// Has node `i` been killed (and so kept only for the panic)?
    pub(crate) fn node_dead(&self, i: usize) -> bool {
        self.nodes.get(i).map_or(true, |&e| e != 0)
    }

    /// Mark everything above `m` dead, without giving the index space back.
    pub(crate) fn kill(&mut self, m: &ScratchMark) {
        self.epoch += 1;
        let e = self.epoch;
        let mark_from = |v: &mut Vec<u32>, from: usize| {
            for slot in v.iter_mut().skip(from) {
                if *slot == 0 {
                    *slot = e;
                }
            }
        };
        mark_from(&mut self.nodes, m.nodes as usize);
        mark_from(&mut self.elims, m.elims as usize);
        mark_from(&mut self.plus, m.plus as usize);
        mark_from(&mut self.doms, m.doms as usize);
        // The two substitution slabs skip the range the last kill left
        // wholly dead.  A collection every few steps (`reduce::gc`) kills
        // from the same mark each time while the slab only grows, and
        // rescanning it from the mark made that quadratic: the `gc_stress`
        // tests went from 7 minutes for all nine to over 10 for the first.
        let mark_from_known = |v: &mut Vec<u32>, known: &mut (usize, usize), from: usize| {
            let (lo, hi) = *known;
            let len = v.len();
            let mut scan = |a: usize, b: usize| {
                for slot in v.iter_mut().take(b).skip(a) {
                    if *slot == 0 {
                        *slot = e;
                    }
                }
            };
            if from <= lo {
                scan(from, lo.min(len));
                scan(hi.max(from), len);
                *known = (from.min(len), len);
            } else if from <= hi {
                scan(hi, len);
                *known = (lo, len);
            } else {
                scan(from, len);
                *known = (from.min(len), len);
            }
        };
        mark_from_known(&mut self.substs, &mut self.substs_dead, m.substs as usize);
        mark_from_known(&mut self.subst_terms, &mut self.subst_terms_dead, m.subst_terms as usize);
    }

    /// Is the validation mode compiled in?
    #[inline(always)]
    pub fn enabled() -> bool {
        true
    }

    /// How many reads have been validated.  A test can assert this is non-zero
    /// to prove the mode is actually engaged.
    pub fn reads_checked() -> u64 {
        READS.with(std::cell::Cell::get)
    }
}

/// Counting reads needs no `&mut`, and a `Cell` in `Terms` would make the
/// arena non-`Sync`, so the counter is thread-local and approximate.  It is a
/// diagnostic, not a semantic.
#[cfg(feature = "arena-paranoia")]
#[inline]
fn tally() {
    READS.with(|r| r.set(r.get() + 1));
}

#[cfg(feature = "arena-paranoia")]
thread_local! {
    static READS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/* -------------------------------------------------------------------------- */
/* Slab allocation                                                            */
/* -------------------------------------------------------------------------- */

impl Terms {
    /// Is this build validating every arena read?  See [`Paranoia`].
    #[must_use]
    pub fn paranoid() -> bool {
        Paranoia::enabled()
    }

    /// How many reads the paranoia mode has validated; `0` without it.
    #[must_use]
    pub fn reads_checked() -> u64 {
        Paranoia::reads_checked()
    }

    /// Copy a spine into a tier's slab, returning its handle and the
    /// free-variable bound of its contents.
    ///
    /// Interned in the persistent tier — see the `elim_intern` field: node
    /// hash-consing is *conditional* on spines being canonical, because a node
    /// stores its spine as `(start, len)`.
    #[track_caller]
    pub fn alloc_elims(&mut self, tier: Tier, es: &[Elim]) -> (Elims, u32) {
        if es.is_empty() {
            return (Elims::EMPTY, LOOSE_CLOSED);
        }
        assert!(es.len() <= u16::MAX as usize, "spine longer than 65535");
        let mut loose = LOOSE_CLOSED;
        for e in es {
            if tier == Tier::Persistent {
                for c in elim_children(*e) {
                    assert!(
                        c & SCRATCH_BIT == 0,
                        "a persistent spine was built over a scratch child; promote it first"
                    );
                }
            }
            loose = loose_join(loose, self.loose_elim(*e));
        }
        // A spelled projection name: see `spelled_elim_intern`.
        let spelled = es
            .iter()
            .any(|e| matches!(e, Elim::Proj(_, q) if q.spelling() != 0));
        let raw_key = |es: &[Elim]| -> Box<[(u8, u32, u32, u32)]> {
            es.iter()
                .map(|e| match *e {
                    Elim::Apply(i, t) => (0, i.0, t.raw(), 0),
                    Elim::Proj(o, q) => (1, o as u32, q.0, 0),
                    Elim::IApply(x, y, r) => (2, x.raw(), y.raw(), r.raw()),
                })
                .collect()
        };
        if tier == Tier::Persistent {
            let hit = if spelled {
                self.spelled_elim_intern.get(&raw_key(es)).copied()
            } else {
                self.elim_intern.get(es).copied()
            };
            if let Some(h) = hit {
                return (h, loose);
            }
        }
        let t = self.tier_mut(tier);
        let start = t.elims.len() as u32;
        t.elims.extend_from_slice(es);
        let h = Elims {
            start,
            len: es.len() as u16,
        };
        if tier == Tier::Scratch {
            self.paranoia.born_elims(start as usize, es.len());
        } else if spelled {
            self.spelled_elim_intern.insert(raw_key(es), h);
            self.elim_log.push(start);
        } else {
            self.elim_intern.insert(es.into(), h);
            self.elim_log.push(start);
        }
        (h, loose)
    }

    /// The free-variable bound of one elimination.
    #[inline]
    #[must_use]
    pub fn loose_elim(&self, e: Elim) -> u32 {
        match e {
            Elim::Apply(_, t) => self.loose(t),
            Elim::Proj(..) => LOOSE_CLOSED,
            Elim::IApply(x, y, r) => {
                loose_join(loose_join(self.loose(x), self.loose(y)), self.loose(r))
            }
        }
    }

    /// Copy level summands into a tier's slab.
    #[track_caller]
    pub fn alloc_plus(&mut self, tier: Tier, ps: &[PlusLevel]) -> (PlusSlice, u32) {
        if ps.is_empty() {
            return (PlusSlice::EMPTY, LOOSE_CLOSED);
        }
        assert!(ps.len() <= u16::MAX as usize, "level with >65535 summands");
        let mut loose = LOOSE_CLOSED;
        for p in ps {
            if tier == Tier::Persistent {
                assert!(
                    p.atom.raw() & SCRATCH_BIT == 0,
                    "a persistent level was built over a scratch atom; promote it first"
                );
            }
            loose = loose_join(loose, self.loose(p.atom));
        }
        if tier == Tier::Persistent {
            if let Some(&h) = self.plus_intern.get(ps) {
                return (h, loose);
            }
        }
        let t = self.tier_mut(tier);
        let start = t.plus.len() as u32;
        t.plus.extend_from_slice(ps);
        let h = PlusSlice {
            start,
            len: ps.len() as u16,
        };
        if tier == Tier::Scratch {
            self.paranoia.born_plus(start as usize, ps.len());
        } else {
            self.plus_intern.insert(ps.into(), h);
            self.plus_log.push(start);
        }
        (h, loose)
    }

    /// Allocate — or, in the persistent tier, intern — a domain record.
    #[track_caller]
    pub fn alloc_dom(&mut self, tier: Tier, d: Dom) -> DomId {
        // A domain's value is a lazy position, its tactic is strict.
        let d = if self.subst_mode.is_lazy() && d.tactic.is_some() {
            crate::substitute::lazy::materialise_dom(self, d)
        } else {
            d
        };
        if tier == Tier::Persistent {
            assert!(
                d.value.raw() & SCRATCH_BIT == 0
                    && d.sort.is_none_or(|s| s.raw() & SCRATCH_BIT == 0)
                    && d.tactic.is_none_or(|t| t.raw() & SCRATCH_BIT == 0),
                "a persistent Dom was built over a scratch child; promote it first"
            );
            let k = DomKey::of(&d);
            if let Some(&id) = self.dom_intern.get(&k) {
                return id;
            }
            let idx = self.persistent.doms.len() as u32;
            assert!(idx < SCRATCH_BIT, "persistent dom arena exhausted");
            self.persistent.doms.push(d);
            self.dom_intern.insert(k, DomId(idx));
            DomId(idx)
        } else {
            let idx = self.scratch.doms.len() as u32;
            assert!(idx < SCRATCH_BIT, "scratch dom arena exhausted");
            self.scratch.doms.push(d);
            self.paranoia.born_dom(idx as usize);
            DomId(idx | SCRATCH_BIT)
        }
    }

    /// The free-variable bound of a domain.
    #[must_use]
    pub fn loose_dom(&self, d: DomId) -> u32 {
        let dom = *self.dom(d);
        let mut l = self.loose(dom.value);
        if let Some(s) = dom.sort {
            l = loose_join(l, self.loose_sort(s));
        }
        if let Some(t) = dom.tactic {
            l = loose_join(l, self.loose(t));
        }
        l
    }
}

/* -------------------------------------------------------------------------- */
/* Term constructors                                                          */
/* -------------------------------------------------------------------------- */

impl Terms {
    /// `Var i es`.
    ///
    /// `Var i []` interns, so the commonest term in the system is one hash
    /// lookup and no allocation.  Upstream gets the same effect by hand, with
    /// a 128-entry `varTable` in a GHC compact region aliased behind a
    /// bidirectional pattern synonym; here it falls out of hash-consing rather than
    /// being special-cased for one constructor.
    pub fn var(&mut self, tier: Tier, i: u32, es: &[Elim]) -> TermId {
        let (spine, spine_loose) = self.alloc_elims(tier, es);
        let loose = loose_join(i.saturating_add(1), spine_loose);
        let n = Node {
            tag: NodeTag::Var,
            flags: 0,
            len: spine.len,
            a: i,
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Def f es`.
    pub fn def(&mut self, tier: Tier, f: QNameId, es: &[Elim]) -> TermId {
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::Def,
            flags: 0,
            len: spine.len,
            a: f.0,
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Con c ci es`.
    pub fn con(&mut self, tier: Tier, c: ConHeadId, ci: ConInfo, es: &[Elim]) -> TermId {
        debug_assert!(
            es.iter().all(|e| !matches!(e, Elim::Proj(..))),
            "a Con spine holds only Apply and IApply eliminations"
        );
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::Con,
            flags: con_flag(ci),
            len: spine.len,
            a: c.0,
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `MetaV m es`.  Takes the global `MetaId` and interns it, as the node
    /// stores the four-byte handle.
    pub fn meta_v(&mut self, tier: Tier, m: MetaId, es: &[Elim]) -> TermId {
        let idx = self.intern_meta_id(m);
        self.meta_v_at(tier, idx, es)
    }

    /// [`Terms::meta_v`] for an already-interned meta handle (the interface
    /// reader's, [`Terms::intern_image_meta_id`]).
    pub fn meta_v_at(&mut self, tier: Tier, idx: MetaIdx, es: &[Elim]) -> TermId {
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::MetaV,
            flags: 0,
            len: spine.len,
            a: idx.0,
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Lam info (Abs x b)`.
    ///
    /// The [`AbsKind`] can be chosen in O(1) from [`Terms::loose`]: a body that
    /// does not mention variable 0 can be stored as `NoAbs` after
    /// strengthening.  This constructor takes the kind the caller decided on.
    pub fn lam(&mut self, tier: Tier, info: ArgInfoId, b: Abs<TermId>) -> TermId {
        let body_loose = self.loose(b.body);
        let loose = match b.kind {
            AbsKind::Abs => loose_under_binder(body_loose),
            AbsKind::NoAbs => body_loose,
        };
        let n = Node {
            tag: NodeTag::Lam,
            flags: abs_flag(b.kind),
            len: 0,
            a: info.0,
            b: b.name.index(),
            c: b.body.raw(),
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Lit l`.
    pub fn lit(&mut self, tier: Tier, l: LitId) -> TermId {
        let n = Node {
            tag: NodeTag::Lit,
            flags: 0,
            len: 0,
            a: l.0,
            b: 0,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, LOOSE_CLOSED))
    }

    /// `Pi dom (Abs x cod)`.
    pub fn pi(&mut self, tier: Tier, dom: DomId, cod: Abs<Type>) -> TermId {
        let dl = self.loose_dom(dom);
        let cl = self.loose_ty(cod.body);
        let loose = loose_join(
            dl,
            match cod.kind {
                AbsKind::Abs => loose_under_binder(cl),
                AbsKind::NoAbs => cl,
            },
        );
        let n = Node {
            tag: NodeTag::Pi,
            flags: abs_flag(cod.kind),
            len: 0,
            a: dom.0,
            b: cod.name.index(),
            c: cod.body.sort.raw(),
            d: cod.body.term.raw(),
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Sort s` as a term.
    pub fn sort_term(&mut self, tier: Tier, s: SortId) -> TermId {
        // A `Sort` term's sort is a strict position.
        let s = self.force_sort(s);
        let loose = self.loose_sort(s);
        let n = Node {
            tag: NodeTag::Sort,
            flags: 0,
            len: 0,
            a: s.raw(),
            b: 0,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Level l` as a term.
    pub fn level_term(&mut self, tier: Tier, l: LevelId) -> TermId {
        let loose = self.loose_level(l);
        let n = Node {
            tag: NodeTag::Level,
            flags: 0,
            len: 0,
            a: l.raw(),
            b: 0,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `DontCare t`.
    pub fn dont_care(&mut self, tier: Tier, t: TermId) -> TermId {
        let loose = self.loose(t);
        let n = Node {
            tag: NodeTag::DontCare,
            flags: 0,
            len: 0,
            a: t.raw(),
            b: 0,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Dummy (DummyNamed s) es`.
    pub fn dummy(&mut self, tier: Tier, s: Symbol, es: &[Elim]) -> TermId {
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::Dummy,
            flags: 0,
            len: spine.len,
            a: s.index(),
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Dummy (DummyBrave t) es`.
    pub fn dummy_brave(&mut self, tier: Tier, t: TermId, es: &[Elim]) -> TermId {
        if tier == Tier::Persistent {
            assert!(
                t.raw() & SCRATCH_BIT == 0,
                "a persistent DummyBrave was built over a scratch child; promote it first"
            );
        }
        let (spine, sl) = self.alloc_elims(tier, es);
        let loose = loose_join(self.loose(t), sl);
        let n = Node {
            tag: NodeTag::Dummy,
            flags: FLAG_BRAVE,
            len: spine.len,
            a: t.raw(),
            b: spine.start,
            c: 0,
            d: 0,
        };
        TermId::from_raw(self.alloc(tier, n, loose))
    }
}

/* -------------------------------------------------------------------------- */
/* Sort and level constructors                                                */
/* -------------------------------------------------------------------------- */

impl Terms {
    /// `Univ u l`, i.e. `Prop l` / `Set l` / `SSet l`.
    pub fn univ_sort(&mut self, tier: Tier, u: Univ, l: LevelId) -> SortId {
        let loose = self.loose_level(l);
        let n = Node {
            tag: NodeTag::Univ,
            flags: univ_flag(u),
            len: 0,
            a: l.raw(),
            b: 0,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `Inf u k`: `Setomega_k` and friends.
    pub fn inf_sort(&mut self, tier: Tier, u: Univ, k: u32) -> SortId {
        let n = Node {
            tag: NodeTag::Inf,
            flags: univ_flag(u),
            len: 0,
            a: k,
            b: 0,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, LOOSE_CLOSED))
    }

    /// One of the nullary sorts: `SizeUniv`, `LockUniv`, `LevelUniv`,
    /// `IntervalUniv`.
    pub fn nullary_sort(&mut self, tier: Tier, tag: NodeTag) -> SortId {
        assert!(
            matches!(
                tag,
                NodeTag::SizeUniv | NodeTag::LockUniv | NodeTag::LevelUniv | NodeTag::IntervalUniv
            ),
            "not a nullary sort tag: {tag:?}"
        );
        let n = Node {
            tag,
            flags: 0,
            len: 0,
            a: 0,
            b: 0,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, LOOSE_CLOSED))
    }

    /// `FunSort a b`.
    pub fn fun_sort(&mut self, tier: Tier, a: SortId, b: SortId) -> SortId {
        // Sort nodes hold forced sorts only.
        let a = self.force_sort(a);
        let b = self.force_sort(b);
        let loose = loose_join(self.loose_sort(a), self.loose_sort(b));
        let n = Node {
            tag: NodeTag::FunSort,
            flags: 0,
            len: 0,
            a: a.raw(),
            b: b.raw(),
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `UnivSort s`.
    pub fn univ_sort_of(&mut self, tier: Tier, s: SortId) -> SortId {
        let s = self.force_sort(s);
        let loose = self.loose_sort(s);
        let n = Node {
            tag: NodeTag::UnivSort,
            flags: 0,
            len: 0,
            a: s.raw(),
            b: 0,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `PiSort dom s (Abs x s')`.
    ///
    /// # Deviation: the domain's tactic is dropped
    ///
    /// Upstream keeps the whole `Dom` (tactic included) but never looks at the
    /// tactic of a `PiSort`'s domain: `freeVars` takes `unDom a` only
    /// (`Free/Generic.hs:214`), and a substitution into it is lazy and never
    /// forced.  This arena substitutes eagerly, so a `strengthenS` justified
    /// by that free-variable query was *applied* to a tactic that mentions the
    /// variable, and `lookupS` panicked (1lab `1Lab.Reflection.Copattern`,
    /// `{@(tactic (type-for … nm)) A : Type ℓ}`).  Since nothing reads a
    /// `PiSort` domain's tactic, it is not stored.
    ///
    /// # This is upstream's smart constructor `piSort`, its two cheap equations
    ///
    /// ```haskell
    /// piSort' a s1       (NoAbs _ s2) = Right $! FunSort s1 s2
    /// piSort' a s1 s2Abs@(Abs   _ s2) = case flexRigOccurrenceIn 0 s2 of
    ///   Nothing -> Right $! funSort s1 $ noabsApp __IMPOSSIBLE__ s2Abs
    ///   Just o  -> piSortAbs a s1 s2Abs o CodomainNotNormalised
    /// ```
    ///
    /// (`Substitute.hs:1895`.)  Upstream builds every `PiSort` through
    /// `piSort` (`mkPiSort`, `applySubst`), so it never holds one whose
    /// codomain sort does not mention the binder: that is `funSort s1 s2`,
    /// and the domain is gone.  Keeping the bare node made two sorts
    /// upstream holds as one `FunSort` differ in their domains, which
    /// `checkSyntacticEquality` then could not see through
    /// (`Succeed/Issue4570`).  The rest of `piSort'` (`piSortAbs`,
    /// `funSort'`'s computation) stays with reduction
    /// (`conversion::sorts`), which needs the options.
    pub fn pi_sort(&mut self, tier: Tier, dom: DomId, s: SortId, cod: Abs<SortId>) -> SortId {
        // Sort nodes hold forced sorts only; the
        // `NoAbs` test below decides on the exact bound, which a deferred
        // sort's over-approximation is not.
        let s = self.force_sort(s);
        let cod = Abs { body: self.force_sort(cod.body), ..cod };
        match cod.kind {
            AbsKind::NoAbs => return self.fun_sort(tier, s, cod.body),
            AbsKind::Abs => {
                if self.loose_sort(cod.body) == 0 {
                    return self.fun_sort(tier, s, cod.body);
                }
                if !crate::free::free_in(self, 0, &cod.body) {
                    let rho = crate::substitute::strengthen_s(self, 1, super::SubstId::ID);
                    let b = crate::substitute::apply_subst_sort(self, tier, rho, cod.body);
                    return self.fun_sort(tier, s, b);
                }
            }
        }
        // Sorts are strict, so a `PiSort`'s
        // domain is too, although a `Pi`'s domain value is a lazy position.
        let value = self.dom(dom).value;
        let dsort = self.dom(dom).sort;
        let dom = if self.dom(dom).tactic.is_some()
            || self.is_lazy_raw(value.raw())
            || dsort.is_some_and(|s| self.is_lazy_raw(s.raw()))
        {
            let value = self.materialise(value);
            let sort = dsort.map(|s| self.force_sort(s));
            let d = Dom { tactic: None, value, sort, ..*self.dom(dom) };
            self.alloc_dom(tier, d)
        } else {
            dom
        };
        let cl = self.loose_sort(cod.body);
        let loose = loose_join(
            loose_join(self.loose_dom(dom), self.loose_sort(s)),
            match cod.kind {
                AbsKind::Abs => loose_under_binder(cl),
                AbsKind::NoAbs => cl,
            },
        );
        let n = Node {
            tag: NodeTag::PiSort,
            flags: abs_flag(cod.kind),
            len: 0,
            a: dom.0,
            b: s.raw(),
            c: cod.name.index(),
            d: cod.body.raw(),
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `MetaS m es`.
    /// Lazy mode: `es` with every term materialised, when some term needs
    /// it.  Sort spines are strict.
    fn strict_elims(&mut self, es: &[Elim]) -> Option<Vec<Elim>> {
        if !self.subst_mode.is_lazy() {
            return None;
        }
        let lazy = |t: &Terms, e: &Elim| elim_children(*e).iter().any(|&c| t.is_lazy_raw(c));
        if !es.iter().any(|e| lazy(self, e)) {
            return None;
        }
        Some(
            es.iter()
                .map(|e| match *e {
                    Elim::Apply(i, t) => Elim::Apply(i, self.materialise(t)),
                    Elim::Proj(o, f) => Elim::Proj(o, f),
                    Elim::IApply(x, y, r) => {
                        Elim::IApply(self.materialise(x), self.materialise(y), self.materialise(r))
                    }
                })
                .collect(),
        )
    }

    pub fn meta_s(&mut self, tier: Tier, m: MetaId, es: &[Elim]) -> SortId {
        let idx = self.intern_meta_id(m);
        self.meta_s_at(tier, idx, es)
    }

    /// [`Terms::meta_s`] for an already-interned meta handle.
    pub fn meta_s_at(&mut self, tier: Tier, idx: MetaIdx, es: &[Elim]) -> SortId {
        let strict = self.strict_elims(es);
        let es = strict.as_deref().unwrap_or(es);
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::MetaS,
            flags: 0,
            len: spine.len,
            a: idx.0,
            b: spine.start,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `DefS f es`: a postulated sort.
    pub fn def_s(&mut self, tier: Tier, f: QNameId, es: &[Elim]) -> SortId {
        let strict = self.strict_elims(es);
        let es = strict.as_deref().unwrap_or(es);
        let (spine, loose) = self.alloc_elims(tier, es);
        let n = Node {
            tag: NodeTag::DefS,
            flags: 0,
            len: spine.len,
            a: f.0,
            b: spine.start,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, loose))
    }

    /// `DummyS s`.
    pub fn dummy_s(&mut self, tier: Tier, s: Symbol) -> SortId {
        let n = Node {
            tag: NodeTag::DummyS,
            flags: 0,
            len: 0,
            a: s.index(),
            b: 0,
            c: 0,
            d: 0,
        };
        SortId::from_raw(self.alloc(tier, n, LOOSE_CLOSED))
    }

    /// `Max n ps`.
    ///
    /// The summand list is put in canonical form first — one entry per atom,
    /// largest offset kept, ordered by atom, and the closed part dropped when
    /// a summand already reaches it.  See [`canonical_summands`] for why that
    /// belongs here rather than only in the smart constructor.
    pub fn max_level(&mut self, tier: Tier, constant: u32, ps: &[PlusLevel]) -> LevelId {
        // Levels are strict: their atoms are
        // ordered by `ord::compare_term`, an `&self` reader.
        let strict: Vec<PlusLevel>;
        let ps = if self.subst_mode.is_lazy() && ps.iter().any(|p| self.is_lazy_raw(p.atom.raw())) {
            strict = ps.iter().map(|p| PlusLevel { n: p.n, atom: self.materialise(p.atom) }).collect();
            &strict[..]
        } else {
            ps
        };
        let (constant, ps) = canonical_summands(self, constant, ps);
        let (plus, loose) = self.alloc_plus(tier, &ps);
        let n = Node {
            tag: NodeTag::Max,
            flags: 0,
            len: plus.len,
            a: constant,
            b: plus.start,
            c: 0,
            d: 0,
        };
        LevelId::from_raw(self.alloc(tier, n, loose))
    }

    /// The closed level `n`.
    pub fn closed_level(&mut self, tier: Tier, n: u32) -> LevelId {
        self.max_level(tier, n, &[])
    }

    /// Copy a run of terms into the substitution slab.
    ///
    /// # Deviation from the Haskell original
    ///
    /// This is what makes [`Subst::Cons`](super::Subst::Cons) carry a *run*:
    /// `parallelS [t1..tn]` for a 40-argument telescope becomes one node plus
    /// `4n` contiguous bytes rather than `n` cons cells, and `lookupS` inside
    /// the run is index arithmetic.
    ///
    /// The slab is never truncated, because substitutions are cheap, small and
    /// shared, and a `SubstId` in a `Closure` must stay readable.
    pub fn push_subst_run(&mut self, ts: &[TermId]) -> TermSlice {
        let start = self.subst_terms_s.len() as u32;
        assert!(start < SCRATCH_BIT, "scratch substitution-run arena exhausted");
        self.subst_terms_s.extend_from_slice(ts);
        self.paranoia.born_subst_terms(start as usize, ts.len());
        TermSlice {
            start: start | SCRATCH_BIT,
            len: ts.len() as u32,
        }
    }

    /// [`Terms::push_subst_run`] in the persistent tier; the terms must be
    /// persistent.
    pub fn push_subst_run_persistent(&mut self, ts: &[TermId]) -> TermSlice {
        debug_assert!(ts.iter().all(|t| !t.is_scratch()));
        let start = self.subst_terms.len() as u32;
        self.subst_terms.extend_from_slice(ts);
        TermSlice {
            start,
            len: ts.len() as u32,
        }
    }

    /// How many substitution nodes have been allocated.
    ///
    /// A statistics counter, and the thing `telescope`'s tests assert on to pin the
    /// commitment that eliminating an `n`-entry telescope builds **one**
    /// parallel substitution rather than `n` of them.
    #[must_use]
    pub fn subst_count(&self) -> usize {
        self.substs.len() + self.substs_s.len() - 1
    }
}

#[inline]
fn univ_flag(u: Univ) -> u8 {
    (u as u8) << 4
}

/* -------------------------------------------------------------------------- */
/* Promotion                                                                  */
/* -------------------------------------------------------------------------- */

impl Terms {
    /// Confirm that an id is already persistent.
    ///
    /// The cheap half of [`Terms::promote`]: no copy, just the check that lets
    /// the id cross into long-lived state.
    #[must_use]
    pub fn persist(&self, t: TermId) -> Option<Persistent<TermId>> {
        if t.is_scratch() {
            None
        } else {
            Some(Persistent::assume(t))
        }
    }

    /// Deep-copy a term into the persistent tier, interning as it goes.
    ///
    /// **The only way to get a persistent id from a scratch one**, and
    /// therefore the one place the cost of retention is charged.  This is the
    /// concrete answer to "do not retain what you can recompute".
    ///
    /// Memoised on the scratch id, so a term whose subterms are shared is
    /// copied once per distinct *node* rather than once per *path*.  That
    /// memoisation is not an optimisation: reduction routinely produces dags
    /// with exponentially many paths (`f t t` nested `n` deep has `2^n`), and
    /// without it promotion does not terminate in practice.  The persistent
    /// tier's intern table would collapse the duplicates afterwards, but only
    /// after having built every one of them.
    ///
    /// This is the "design for sharing now" the laziness warning asks for: the
    /// pretty-printer port was 16 seconds and OOM-killed until sharing was
    /// restored, and the same hazard lives here.
    /// Run a promotion with the arena-wide memo (see [`Terms::promo`]).
    fn with_promo_memo<R>(&mut self, f: impl FnOnce(&mut Self, &mut FxHashMap<u32, u32>) -> R) -> R {
        // Inside a promotion pass (`set_floor(Some(..))`) one memo serves
        // every promotion of the pass: the metas created in one region
        // share their context, and promoting it per meta was quadratic.
        if let Some(mut memo) = self.pass_memo.take() {
            let r = f(self, &mut memo);
            self.pass_memo = Some(memo);
            return r;
        }
        let mut memo = FxHashMap::default();
        f(self, &mut memo)
    }

    /// Promote a domain record, through the arena-wide memo.
    pub fn promote_dom_pub(&mut self, d: DomId) -> DomId {
        self.with_promo_memo(|s, memo| s.promote_dom(d, memo))
    }

    pub fn promote(&mut self, t: TermId) -> Persistent<TermId> {
        if !t.is_scratch() {
            return Persistent::assume(t);
        }
        Persistent::assume(self.with_promo_memo(|s, memo| s.promote_term(t, memo)))
    }

    /// Promote a [`Type`], sharing the memo across its two components.
    pub fn promote_ty(&mut self, t: Type) -> Persistent<Type> {
        let (sort, term) = self.with_promo_memo(|s, memo| {
            (s.promote_sort_in(t.sort, memo), s.promote_term(t.term, memo))
        });
        Persistent::assume_ty(Type { sort, term })
    }

    fn promote_term(&mut self, t: TermId, memo: &mut FxHashMap<u32, u32>) -> TermId {
        if !t.is_scratch() {
            return t;
        }
        if let Some(&d) = memo.get(&t.raw()) {
            return TermId::from_raw(d);
        }
        // The persistent tier never holds a deferred node: promote what it
        // stands for.
        // A deferred node is forced in place (one layer) and promoted
        // as the node it now is; its deferred children are forced as the
        // walk reaches them.  Materialising first built every node twice in
        // scratch (the substitution, then the rebuilt ancestors) before
        // copying it once more here.
        if self.is_deferred(t) {
            let f = self.force(t);
            let r = self.promote_term(f, memo);
            memo.insert(t.raw(), r.raw());
            return r;
        }
        let tier = Tier::of(t.raw());
        let n = self.node(t);
        let old_spine = Elims {
            start: super::tag_start(n.b, n.len, t.raw()),
            len: n.len,
        };
        let out = match self.term(t) {
            Term::Var(i, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.var(Tier::Persistent, i, &es)
            }
            Term::Lam(info, b) => {
                let body = self.promote_term(b.body, memo);
                self.lam(
                    Tier::Persistent,
                    info,
                    Abs {
                        name: b.name,
                        kind: b.kind,
                        body,
                    },
                )
            }
            Term::Lit(l) => self.lit(Tier::Persistent, l),
            Term::Def(f, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.def(Tier::Persistent, f, &es)
            }
            Term::Con(c, ci, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.con(Tier::Persistent, c, ci, &es)
            }
            Term::Pi(d, cod) => {
                let d = self.promote_dom(d, memo);
                let sort = self.promote_sort_in(cod.body.sort, memo);
                let term = self.promote_term(cod.body.term, memo);
                self.pi(
                    Tier::Persistent,
                    d,
                    Abs {
                        name: cod.name,
                        kind: cod.kind,
                        body: Type { sort, term },
                    },
                )
            }
            Term::Sort(s) => {
                let s = self.promote_sort_in(s, memo);
                self.sort_term(Tier::Persistent, s)
            }
            Term::Level(l) => {
                let l = self.promote_level_in(l, memo);
                self.level_term(Tier::Persistent, l)
            }
            Term::MetaV(m, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.meta_v(Tier::Persistent, m, &es)
            }
            Term::DontCare(u) => {
                let u = self.promote_term(u, memo);
                self.dont_care(Tier::Persistent, u)
            }
            Term::Dummy(k, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                match k {
                    DummyKind::DummyNamed(s) => self.dummy(Tier::Persistent, s, &es),
                    DummyKind::DummyBrave(u) => {
                        let u = self.promote_term(u, memo);
                        self.dummy_brave(Tier::Persistent, u, &es)
                    }
                }
            }
        };
        memo.insert(t.raw(), out.raw());
        out
    }

    /// Promote a sort.
    pub fn promote_sort(&mut self, s: SortId) -> SortId {
        self.with_promo_memo(|this, memo| this.promote_sort_in(s, memo))
    }

    fn promote_sort_in(&mut self, s: SortId, memo: &mut FxHashMap<u32, u32>) -> SortId {
        if s.raw() & SCRATCH_BIT == 0 {
            return s;
        }
        if let Some(&d) = memo.get(&s.raw()) {
            return SortId::from_raw(d);
        }
        // The persistent tier holds no deferred sort : promote what it stands for.
        if self.is_deferred(TermId::from_raw(s.raw())) {
            let f = self.force_sort(s);
            let r = self.promote_sort_in(f, memo);
            memo.insert(s.raw(), r.raw());
            return r;
        }
        let tier = Tier::of(s.raw());
        let old_spine = {
            self.check_live(s.raw());
            let n = self.sort_node(s);
            Elims {
                start: super::tag_start(n.b, n.len, s.raw()),
                len: n.len,
            }
        };
        let out = match self.sort(s) {
            Sort::Univ(u, l) => {
                let l = self.promote_level_in(l, memo);
                self.univ_sort(Tier::Persistent, u, l)
            }
            Sort::Inf(u, k) => self.inf_sort(Tier::Persistent, u, k),
            Sort::SizeUniv => self.nullary_sort(Tier::Persistent, NodeTag::SizeUniv),
            Sort::LockUniv => self.nullary_sort(Tier::Persistent, NodeTag::LockUniv),
            Sort::LevelUniv => self.nullary_sort(Tier::Persistent, NodeTag::LevelUniv),
            Sort::IntervalUniv => self.nullary_sort(Tier::Persistent, NodeTag::IntervalUniv),
            Sort::PiSort(d, s1, cod) => {
                let d = self.promote_dom(d, memo);
                let s1 = self.promote_sort_in(s1, memo);
                let body = self.promote_sort_in(cod.body, memo);
                self.pi_sort(
                    Tier::Persistent,
                    d,
                    s1,
                    Abs {
                        name: cod.name,
                        kind: cod.kind,
                        body,
                    },
                )
            }
            Sort::FunSort(a, b) => {
                let a = self.promote_sort_in(a, memo);
                let b = self.promote_sort_in(b, memo);
                self.fun_sort(Tier::Persistent, a, b)
            }
            Sort::UnivSort(a) => {
                let a = self.promote_sort_in(a, memo);
                self.univ_sort_of(Tier::Persistent, a)
            }
            Sort::MetaS(m, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.meta_s(Tier::Persistent, m, &es)
            }
            Sort::DefS(f, _) => {
                let es = self.promote_elims(tier, old_spine, memo);
                self.def_s(Tier::Persistent, f, &es)
            }
            Sort::DummyS(sym) => self.dummy_s(Tier::Persistent, sym),
        };
        memo.insert(s.raw(), out.raw());
        out
    }

    /// Promote a level.
    pub fn promote_level(&mut self, l: LevelId) -> LevelId {
        self.with_promo_memo(|this, memo| this.promote_level_in(l, memo))
    }

    fn promote_level_in(&mut self, l: LevelId, memo: &mut FxHashMap<u32, u32>) -> LevelId {
        if l.raw() & SCRATCH_BIT == 0 {
            return l;
        }
        if let Some(&d) = memo.get(&l.raw()) {
            return LevelId::from_raw(d);
        }
        let lv: Level = self.level(l);
        let ps: Vec<PlusLevel> = self.plus(Tier::of(l.raw()), lv.plus).to_vec();
        let ps: Vec<PlusLevel> = ps
            .into_iter()
            .map(|p| PlusLevel {
                n: p.n,
                atom: self.promote_term(p.atom, memo),
            })
            .collect();
        let out = self.max_level(Tier::Persistent, lv.constant, &ps);
        memo.insert(l.raw(), out.raw());
        out
    }

    fn promote_dom(&mut self, d: DomId, memo: &mut FxHashMap<u32, u32>) -> DomId {
        if d.0 & SCRATCH_BIT == 0 {
            return d;
        }
        if let Some(&p) = self.pass_dom_memo.as_ref().and_then(|m| m.get(&d.0)) {
            return DomId(p);
        }
        let dom = *self.dom(d);
        let value = self.promote_term(dom.value, memo);
        let sort = dom.sort.map(|s| self.promote_sort_in(s, memo));
        let tactic = dom.tactic.map(|t| self.promote_term(t, memo));
        let out = self.alloc_dom(
            Tier::Persistent,
            Dom {
                info: dom.info,
                name: dom.name,
                is_finite: dom.is_finite,
                tactic,
                sort,
                value,
            },
        );
        if let Some(m) = self.pass_dom_memo.as_mut() {
            m.insert(d.0, out.0);
        }
        out
    }

    fn promote_elims(
        &mut self,
        tier: Tier,
        es: Elims,
        memo: &mut FxHashMap<u32, u32>,
    ) -> Vec<Elim> {
        let src: Vec<Elim> = self.elims(tier, es).to_vec();
        src.into_iter()
            .map(|e| match e {
                Elim::Apply(i, t) => Elim::Apply(i, self.promote_term(t, memo)),
                Elim::Proj(o, f) => Elim::Proj(o, f),
                Elim::IApply(x, y, r) => Elim::IApply(
                    self.promote_term(x, memo),
                    self.promote_term(y, memo),
                    self.promote_term(r, memo),
                ),
            })
            .collect()
    }

    /// Walk the whole persistent tier and assert that no persistent node,
    /// spine, level or domain references a scratch one.
    ///
    /// The check in [`Terms::alloc`] makes this redundant, so it is a
    /// belt-and-braces audit for tests and for paranoia runs: if it ever
    /// fires, some path is building `Node`s without going through `alloc`.
    #[track_caller]
    pub fn audit_persistent_tier(&self) {
        for (i, n) in self.persistent.nodes.iter().enumerate().skip(1) {
            assert!(
                n.tag != NodeTag::Deferred && n.flags & super::FLAG_LAZY == 0,
                "persistent node {i} is (or reaches) a deferred node"
            );
            for c in node_children(n).into_iter().flatten() {
                assert!(
                    c & SCRATCH_BIT == 0,
                    "persistent node {i} ({:?}) references scratch node {}",
                    n.tag,
                    c & !SCRATCH_BIT
                );
            }
        }
        for e in self.persistent.elims.iter() {
            for c in elim_children(*e) {
                assert!(
                    c & SCRATCH_BIT == 0,
                    "a persistent spine references a scratch term"
                );
            }
        }
        for p in self.persistent.plus.iter() {
            assert!(
                p.atom.raw() & SCRATCH_BIT == 0,
                "a persistent level references a scratch atom"
            );
        }
        for d in self.persistent.doms.iter() {
            assert!(
                d.value.raw() & SCRATCH_BIT == 0,
                "a persistent Dom references a scratch term"
            );
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax_internal::univ;
    use agda_syntax::common::default_arg_info;

    fn sym(i: u32) -> Symbol {
        Symbol::from_index(i)
    }

    fn q(i: u32) -> QNameId {
        QNameId(i)
    }

    /// `Ord Term` (`ord::compare_term`) is structural: a level, a sort and a
    /// `Pi` domain built twice, once in each tier, are two handles of one
    /// term and compare `Equal`, as upstream's derived `Ord` does.  A handle
    /// tiebreak (an allocation order) would answer `Less` or `Greater`, and
    /// `levelMax` / `equalLevel` would sort and pair summands by it.
    #[test]
    fn ord_term_ignores_handles_of_levels_sorts_and_domains() {
        use crate::syntax_internal::ord::compare_term;
        use std::cmp::Ordering;
        let mut a = Terms::new();
        let info = a.intern_arg_info(default_arg_info());
        let build = |a: &mut Terms, tier: Tier, k: u32| {
            let v0 = a.var(tier, 0, &[]);
            let v1 = a.var(tier, 1, &[]);
            let l = a.max_level(tier, 0, &[PlusLevel { n: k, atom: v0 }, PlusLevel { n: 0, atom: v1 }]);
            let lt = a.level_term(tier, l);
            let s = a.univ_sort(tier, Univ::UType, l);
            let st = a.sort_term(tier, s);
            let d = a.alloc_dom(
                tier,
                Dom { info, name: crate::syntax_internal::NamedNameId::NONE, is_finite: false, sort: None, tactic: None, value: st },
            );
            let body = a.var(tier, 0, &[]);
            let pi = a.pi(tier, d, Abs { kind: AbsKind::NoAbs, name: sym(1), body: Type { sort: s, term: body } });
            (lt, st, pi)
        };
        let p = build(&mut a, Tier::Persistent, 1);
        let s = build(&mut a, Tier::Scratch, 1);
        let other = build(&mut a, Tier::Scratch, 2);
        for (what, x, y, z) in [("level", p.0, s.0, other.0), ("sort", p.1, s.1, other.1), ("pi", p.2, s.2, other.2)] {
            assert_ne!(x, y, "{what}: two handles");
            assert_eq!(compare_term(&a, x, y), Ordering::Equal, "{what}: one term");
            assert_eq!(compare_term(&a, y, x), Ordering::Equal, "{what}: one term");
            assert_ne!(compare_term(&a, x, z), Ordering::Equal, "{what}: another offset is another term");
        }
    }

    #[test]
    fn univ_flag_round_trips() {
        for u in [Univ::UProp, Univ::UType, Univ::USSet] {
            assert_eq!(univ(univ_flag(u)), u);
        }
    }

    /// Structurally equal persistent terms *are* one node, so `==` on handles
    /// is complete in that tier.  The conversion checker's syntactic fast path
    /// and both reduction caches rest on this.
    #[test]
    fn persistent_tier_is_hash_consed() {
        let mut a = Terms::new();
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let v0b = a.var(Tier::Persistent, 0, &[]);
        assert_eq!(v0, v0b, "Var 0 [] must be one node");
        let i = a.intern_arg_info(default_arg_info());
        let t1 = a.def(Tier::Persistent, q(3), &[Elim::Apply(i, v0)]);
        let t2 = a.def(Tier::Persistent, q(3), &[Elim::Apply(i, v0)]);
        assert_eq!(
            t1, t2,
            "an applied Def must intern too, which needs the spine slab to be canonical"
        );
        let (p, s) = a.node_counts();
        assert_eq!(p, 3, "sentinel, Var 0 [], and one Def");
        assert_eq!(s, 1, "the scratch tier is untouched");
    }

    /// `release_persistent_since` gives back what was built since the mark
    /// with its hash-consing entries, and keeps everything older: building
    /// the same terms again makes new nodes (not hits on released ones),
    /// and an older term still interns onto itself.
    #[test]
    fn releasing_the_persistent_tier_forgets_its_hash_consing() {
        let mut a = Terms::new();
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let i = a.intern_arg_info(default_arg_info());
        let mark = a.persistent_mark();
        let t1 = a.def(Tier::Persistent, q(3), &[Elim::Apply(i, v0)]);
        let v1 = a.var(Tier::Persistent, 1, &[Elim::Apply(i, v0)]);
        assert_eq!(a.node_counts().0, 4);
        a.release_persistent_since(mark);
        assert_eq!(a.var(Tier::Persistent, 0, &[]), v0, "an older node stays interned");
        let t2 = a.def(Tier::Persistent, q(3), &[Elim::Apply(i, v0)]);
        let v2 = a.var(Tier::Persistent, 1, &[Elim::Apply(i, v0)]);
        if cfg!(feature = "persistent-poison") {
            // The released indices are a hole: never handed out again.
            assert!(t2.raw() > v1.raw() && v2.raw() > t2.raw());
        } else {
            assert_eq!((t2, v2), (t1, v1), "the released indices are re-used, in order");
            assert_eq!(a.node_counts().0, 4);
        }
        assert_eq!(a.spine(t2), a.spine(v2), "the spine was re-interned once");
        assert_eq!(a.def(Tier::Persistent, q(3), &[Elim::Apply(i, v0)]), t2);
    }

    /// Under `persistent-poison` a handle that outlived the release panics.
    #[cfg(feature = "persistent-poison")]
    #[test]
    #[should_panic(expected = "read of reclaimed")]
    fn a_released_persistent_handle_panics_under_poison() {
        let mut a = Terms::new();
        let mark = a.persistent_mark();
        let v0 = a.var(Tier::Persistent, 0, &[]);
        a.release_persistent_since(mark);
        let _ = a.var(Tier::Persistent, 1, &[]);
        let _ = a.node(v0);
    }

    /// The scratch tier deliberately does *not* intern: reduction garbage must
    /// never enter the intern table, because a global intern table is a
    /// permanent leak.
    #[test]
    fn scratch_tier_does_not_intern() {
        let mut a = Terms::new();
        let x = a.var(Tier::Scratch, 0, &[]);
        let y = a.var(Tier::Scratch, 0, &[]);
        assert_ne!(x, y);
        assert!(x.is_scratch() && y.is_scratch());
        assert_eq!(a.intern_size(), 0);
    }

    #[test]
    fn loose_bounds_are_computed() {
        let mut a = Terms::new();
        let v0 = a.var(Tier::Persistent, 0, &[]);
        let v3 = a.var(Tier::Persistent, 3, &[]);
        assert_eq!(a.loose(v0), 1);
        assert_eq!(a.loose(v3), 4);
        let i = a.intern_arg_info(default_arg_info());
        // \x -> x  is closed.
        let id = a.lam(Tier::Persistent, i, Abs::abs(sym(0), v0));
        assert_eq!(a.loose(id), LOOSE_CLOSED);
        assert!(a.is_closed(id));
        // \x -> 3  still mentions variable 2 of the outer context.
        let k = a.lam(Tier::Persistent, i, Abs::abs(sym(0), v3));
        assert_eq!(a.loose(k), 3);
        // A spine contributes its arguments' bounds, rather than giving up and
        // saying LOOSE_UNKNOWN.
        let app = a.def(Tier::Persistent, q(0), &[Elim::Apply(i, v3)]);
        assert_eq!(a.loose(app), 4);
        // NoAbs does not bind, so it does not decrement.
        let n = a.lam(Tier::Persistent, i, Abs::no_abs(sym(0), v3));
        assert_eq!(a.loose(n), 4);
    }

    #[test]
    fn loose_unknown_is_absorptive_and_never_wrong() {
        assert_eq!(loose_join(LOOSE_UNKNOWN, 3), LOOSE_UNKNOWN);
        assert_eq!(loose_join(3, LOOSE_UNKNOWN), LOOSE_UNKNOWN);
        assert_eq!(loose_under_binder(LOOSE_UNKNOWN), LOOSE_UNKNOWN);
        assert_eq!(loose_under_binder(0), 0, "closed stays closed");
        assert_eq!(loose_under_binder(1), 0);
    }

    #[test]
    fn scratch_is_reclaimed_by_the_mark() {
        let mut a = Terms::new();
        let mark = a.scratch_mark();
        let i = a.intern_arg_info(default_arg_info());
        for k in 0..100 {
            let v = a.var(Tier::Scratch, k, &[]);
            let _ = a.def(Tier::Scratch, q(0), &[Elim::Apply(i, v)]);
        }
        assert!(a.node_counts().1 > 100);
        a.truncate_scratch(mark);
        if !Terms::paranoid() {
            assert_eq!(a.node_counts().1, 1, "only the sentinel survives");
        }
    }

    /// `promote` is the only way across, it is a deep copy, and it interns.
    #[test]
    fn promotion_copies_and_interns() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let v = a.var(Tier::Scratch, 0, &[]);
        let t = a.def(Tier::Scratch, q(7), &[Elim::Apply(i, v)]);
        assert!(t.is_scratch());
        assert!(a.persist(t).is_none(), "a scratch id must not be persisted");
        let p = a.promote(t);
        assert!(!p.get().is_scratch());
        // Promoting an equal term again gives the *same* node.
        let v2 = a.var(Tier::Scratch, 0, &[]);
        let t2 = a.def(Tier::Scratch, q(7), &[Elim::Apply(i, v2)]);
        assert_ne!(t, t2, "distinct scratch nodes");
        assert_eq!(a.promote(t2).get(), p.get(), "one persistent node");
        a.audit_persistent_tier();
    }

    /// Promotion is memoised on the scratch id, so a dag is copied once per
    /// node.  Without the memo this is exponential in the depth of the
    /// sharing, which is the laziness hazard the brief warns about.
    #[test]
    fn promotion_is_memoised_over_sharing() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let mut t = a.var(Tier::Scratch, 0, &[]);
        // 20 levels of `f t t`: 2^20 paths, 21 distinct nodes.
        for _ in 0..20 {
            t = a.def(
                Tier::Scratch,
                q(1),
                &[Elim::Apply(i, t), Elim::Apply(i, t)],
            );
        }
        let before = a.node_counts().0;
        let _ = a.promote(t);
        let after = a.node_counts().0;
        assert!(
            after - before <= 25,
            "promotion allocated {} nodes for a 21-node dag",
            after - before
        );
    }

    /// The invariant that makes a scratch-id leak unreachable, checked at the single
    /// allocation point.
    #[test]
    #[should_panic(expected = "scratch child")]
    fn persistent_node_over_scratch_child_panics() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let scratch = a.var(Tier::Scratch, 0, &[]);
        // A persistent Lam over a scratch body is the bug that produces a
        // silently wrong term once the scratch tier is reset.
        let _ = a.lam(Tier::Persistent, i, Abs::abs(sym(0), scratch));
    }

    #[test]
    #[should_panic(expected = "scratch child")]
    fn persistent_spine_over_scratch_child_panics() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let scratch = a.var(Tier::Scratch, 0, &[]);
        let _ = a.def(Tier::Persistent, q(0), &[Elim::Apply(i, scratch)]);
    }

    #[test]
    fn budget_exhaustion_is_reported_not_ignored() {
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut b = Terms::new();
            b.set_node_budget(2);
            let _ = b.var(Tier::Persistent, 0, &[]);
            let _ = b.var(Tier::Persistent, 1, &[]);
            let _ = b.var(Tier::Persistent, 2, &[]);
        }));
        assert!(r.is_err(), "the budget must stop allocation");
    }

    /// A `Dom` is tiered, so the domains a reduction creates are reclaimed
    /// with it, and persistent ones intern so that `Pi` shares.
    #[test]
    fn doms_are_tiered_and_interned() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let l = a.closed_level(Tier::Persistent, 0);
        let s = a.univ_sort(Tier::Persistent, Univ::UType, l);
        let ty = a.sort_term(Tier::Persistent, s);
        let d = Dom {
            info: i,
            name: super::super::NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(s),
            value: ty,
        };
        let d1 = a.alloc_dom(Tier::Persistent, d);
        let d2 = a.alloc_dom(Tier::Persistent, d);
        assert_eq!(d1, d2, "persistent doms intern");
        let ds = a.alloc_dom(Tier::Scratch, d);
        assert_ne!(d1, ds);
        assert_ne!(ds.0 & SCRATCH_BIT, 0, "scratch doms carry the tier bit");
        // and a Pi over the same domain and codomain is one node.
        let cod = Type { sort: s, term: ty };
        let p1 = a.pi(Tier::Persistent, d1, Abs::abs(sym(0), cod));
        let p2 = a.pi(Tier::Persistent, d2, Abs::abs(sym(0), cod));
        assert_eq!(p1, p2);
    }

    /// `Terms::spine` derives the tier from the node, so it cannot be handed
    /// the wrong one — which reading the other slab would do silently.
    #[test]
    fn spine_reads_the_owning_tier() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let pv = a.var(Tier::Persistent, 5, &[]);
        let sv = a.var(Tier::Scratch, 9, &[]);
        let pt = a.def(Tier::Persistent, q(1), &[Elim::Apply(i, pv)]);
        let st = a.def(Tier::Scratch, q(1), &[Elim::Apply(i, sv)]);
        assert_eq!(a.spine(pt), &[Elim::Apply(i, pv)]);
        assert_eq!(a.spine(st), &[Elim::Apply(i, sv)]);
    }

    /// Under `--features arena-paranoia`, a handle that outlives its reset
    /// point panics on the next read instead of silently aliasing a later
    /// allocation.  Without the feature the same program reads an unrelated
    /// node — which is exactly the failure mode the feature exists to expose,
    /// so this test only exists in the paranoid build.
    #[cfg(feature = "arena-paranoia")]
    #[test]
    #[should_panic(expected = "arena-paranoia")]
    fn use_after_truncate_is_caught() {
        let mut a = Terms::new();
        let mark = a.scratch_mark();
        let stale = a.var(Tier::Scratch, 41, &[]);
        a.truncate_scratch(mark);
        // Allocate something else, which in a non-paranoid build would take
        // `stale`'s index and answer the read with a wrong term.
        let _fresh = a.var(Tier::Scratch, 7, &[]);
        let _ = a.term(stale);
    }

    #[cfg(feature = "arena-paranoia")]
    #[test]
    fn paranoia_is_engaged() {
        let mut a = Terms::new();
        assert!(Terms::paranoid());
        let v = a.var(Tier::Scratch, 0, &[]);
        let _ = a.term(v);
        assert!(Terms::reads_checked() > 0, "reads were not validated");
    }

    #[cfg(feature = "arena-paranoia")]
    #[test]
    #[should_panic(expected = "arena-paranoia")]
    fn stale_spine_read_is_caught() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let mark = a.scratch_mark();
        let v = a.var(Tier::Scratch, 0, &[]);
        let t = a.def(Tier::Scratch, q(0), &[Elim::Apply(i, v)]);
        a.truncate_scratch(mark);
        let _ = a.spine(t);
    }

    #[cfg(feature = "arena-paranoia")]
    #[test]
    #[should_panic(expected = "arena-paranoia")]
    fn stale_dom_read_is_caught() {
        let mut a = Terms::new();
        let i = a.intern_arg_info(default_arg_info());
        let l = a.closed_level(Tier::Persistent, 0);
        let s = a.univ_sort(Tier::Persistent, Univ::UType, l);
        let ty = a.sort_term(Tier::Persistent, s);
        let mark = a.scratch_mark();
        let d = a.alloc_dom(
            Tier::Scratch,
            Dom {
                info: i,
                name: super::super::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value: ty,
            },
        );
        a.truncate_scratch(mark);
        let _ = a.dom(d);
    }
}

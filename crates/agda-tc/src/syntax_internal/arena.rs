//! Arena construction, promotion, and the `arena-paranoia` validation mode.
//!
//! `docs/TYPECHECKER-DESIGN.md` §1.5 (two tiers), §6.1 (one allocation point),
//! §8 risk 1 (the arena discipline leaks).
//!
//! # Why the validation mode exists, and why it is first
//!
//! §8 ranks "the arena discipline leaks" first among all the risks in the
//! design, and says why:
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
//! version does not work. §1.5 suggests "a generation counter on the scratch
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
    DomId, DomKey, DummyKind, Elim, Elims, Level, LevelId, LitId, Node, NodeTag, Persistent,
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
/// with the *same* id is merging two occurrences of one term whichever tier
/// they are in, and the ordering only has to be *some* total order.  It is
/// additionally **complete** on the persistent tier, because
/// [`Terms::alloc_plus`] already refuses a persistent level with a scratch
/// atom, so there equal atoms always have equal ids.
///
/// Idempotent, so the smart constructor's own call is unaffected, and it takes
/// no allocation and no sort in the two cases that dominate — no summands at
/// all (every closed level) and exactly one (every `Set a`).
fn canonical_summands(constant: u32, ps: &[PlusLevel]) -> (u32, SmallVec<[PlusLevel; 4]>) {
    // Step 3 alone for the two shapes that cannot need step 2.
    let drop_constant = |n: u32, out: &SmallVec<[PlusLevel; 4]>| {
        let greatest = out.iter().map(|p| p.n).fold(0u32, std::cmp::max);
        if n <= greatest {
            0
        } else {
            n
        }
    };
    if ps.len() <= 1 {
        let out: SmallVec<[PlusLevel; 4]> = SmallVec::from_slice(ps);
        return (drop_constant(constant, &out), out);
    }
    let mut flat: SmallVec<[PlusLevel; 4]> = SmallVec::from_slice(ps);
    flat.sort_by_key(|p| p.atom);
    let mut out: SmallVec<[PlusLevel; 4]> = SmallVec::new();
    for p in flat {
        match out.last_mut() {
            Some(q) if q.atom == p.atom => q.n = std::cmp::max(q.n, p.n),
            _ => out.push(p),
        }
    }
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
    pub(crate) fn kill(&mut self, _m: &ScratchMark) {}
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
        if tier == Tier::Persistent {
            if let Some(&h) = self.elim_intern.get(es) {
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
        } else {
            self.elim_intern.insert(es.into(), h);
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
        }
        (h, loose)
    }

    /// Allocate — or, in the persistent tier, intern — a domain record.
    #[track_caller]
    pub fn alloc_dom(&mut self, tier: Tier, d: Dom) -> DomId {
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
    /// bidirectional pattern synonym; here it falls out of §1.4 rather than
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
    pub fn pi_sort(&mut self, tier: Tier, dom: DomId, s: SortId, cod: Abs<SortId>) -> SortId {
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
    pub fn meta_s(&mut self, tier: Tier, m: MetaId, es: &[Elim]) -> SortId {
        let idx = self.intern_meta_id(m);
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
        let (constant, ps) = canonical_summands(constant, ps);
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
    /// the run is index arithmetic (§1.7).
    ///
    /// The slab is never truncated, because substitutions are cheap, small and
    /// shared, and a `SubstId` in a `Closure` must stay readable.
    pub fn push_subst_run(&mut self, ts: &[TermId]) -> TermSlice {
        let start = self.subst_terms.len() as u32;
        self.subst_terms.extend_from_slice(ts);
        TermSlice {
            start,
            len: ts.len() as u32,
        }
    }

    /// How many substitution nodes have been allocated.
    ///
    /// A §6.2 counter, and the thing `telescope`'s tests assert on to pin the
    /// commitment that eliminating an `n`-entry telescope builds **one**
    /// parallel substitution rather than `n` of them.
    #[must_use]
    pub fn subst_count(&self) -> usize {
        self.substs.len()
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
    /// §1.5: **the only way to get a persistent id from a scratch one**, and
    /// therefore the one place the cost of retention is charged — which is the
    /// concrete answer to PORTING.md rule 3, "do not retain what you can
    /// recompute".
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
    pub fn promote(&mut self, t: TermId) -> Persistent<TermId> {
        if !t.is_scratch() {
            return Persistent::assume(t);
        }
        let mut memo = FxHashMap::default();
        Persistent::assume(self.promote_term(t, &mut memo))
    }

    /// Promote the terms inside a pattern list (`DotP`, `IApplyP`'s
    /// endpoints); iterative, see `rules::def`'s caller for why.
    pub fn promote_patterns(
        &mut self,
        ps: &[crate::syntax_internal::NamedArg<crate::syntax_internal::DeBruijnPattern>],
    ) -> Vec<crate::syntax_internal::NamedArg<crate::syntax_internal::DeBruijnPattern>> {
        use crate::syntax_internal::{DeBruijnPattern, NamedArg, Pattern};
        enum Step {
            /// Visit this node: promote it, or push its children.
            Down(NamedArg<DeBruijnPattern>),
            /// This node's `usize` children are on `done`, innermost last.
            Up(NamedArg<DeBruijnPattern>, usize),
        }

        // Reversed, so that popping visits the arguments left to right and `done`
        // comes back out in source order.
        let mut work: Vec<Step> = ps.iter().rev().cloned().map(Step::Down).collect();
        let mut done: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(ps.len());

        while let Some(step) = work.pop() {
            match step {
                Step::Down(mut p) => match &mut p.thing.thing {
                    Pattern::DotP(_, u) => {
                        *u = self.promote(*u).get();
                        done.push(p);
                    }
                    Pattern::IApplyP(_, x, y, _) => {
                        *x = self.promote(*x).get();
                        *y = self.promote(*y).get();
                        done.push(p);
                    }
                    Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                        // Take the children out so the `Up` frame carries only the
                        // shell; nothing is cloned twice.
                        let qs = std::mem::replace(qs, Box::new([]));
                        let n = qs.len();
                        work.push(Step::Up(p, n));
                        work.extend(qs.into_vec().into_iter().rev().map(Step::Down));
                    }
                    Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => done.push(p),
                },
                Step::Up(mut p, n) => {
                    let kids: Vec<NamedArg<DeBruijnPattern>> = done.split_off(done.len() - n);
                    match &mut p.thing.thing {
                        Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                            *qs = kids.into_boxed_slice();
                        }
                        // `Up` is only ever pushed for those two.
                        _ => unreachable!(),
                    }
                    done.push(p);
                }
            }
        }
        done
    }

    /// Promote everything a [`crate::syntax_internal::Clause`] points at.
    pub fn promote_clause(&mut self, c: &crate::syntax_internal::Clause) -> crate::syntax_internal::Clause {
        let mut c = c.clone();
        c.tel = self.promote_tele(&c.tel);
        c.named_pats = self.promote_patterns(&c.named_pats).into_boxed_slice();
        c.body = c.body.map(|b| self.promote(b).get());
        c.ty = c.ty.map(|a| a.map(|t| self.promote_ty(t).get()));
        c
    }

    /// Promote a [`crate::syntax_internal::Telescope`]'s domains.
    pub fn promote_tele(&mut self, tel: &crate::syntax_internal::Telescope) -> crate::syntax_internal::Telescope {
        let mut memo = FxHashMap::default();
        crate::syntax_internal::Tele {
            entries: tel
                .entries
                .iter()
                .map(|e| crate::syntax_internal::TeleEntry {
                    name: e.name,
                    dom: self.promote_dom(e.dom, &mut memo),
                })
                .collect(),
        }
    }

    /// Promote a meta's [`crate::telescope::Teletype`] (every domain and the
    /// body), sharing one memo.  Used when the scratch tier is reclaimed at a
    /// declaration boundary: a *solved* meta's type is otherwise the one piece
    /// of long-lived state that still points into scratch.
    pub fn promote_teletype(&mut self, tt: &crate::telescope::Teletype) -> crate::telescope::Teletype {
        let mut memo = FxHashMap::default();
        let entries = tt
            .tel
            .entries
            .iter()
            .map(|e| crate::syntax_internal::TeleEntry {
                name: e.name,
                dom: self.promote_dom(e.dom, &mut memo),
            })
            .collect();
        let sort = self.promote_sort_in(tt.ty.sort, &mut memo);
        let term = self.promote_term(tt.ty.term, &mut memo);
        crate::telescope::Teletype {
            tel: crate::syntax_internal::Tele { entries },
            ty: Type { sort, term },
        }
    }

    /// Promote a [`Type`], sharing the memo across its two components.
    pub fn promote_ty(&mut self, t: Type) -> Persistent<Type> {
        let mut memo = FxHashMap::default();
        let sort = self.promote_sort_in(t.sort, &mut memo);
        let term = self.promote_term(t.term, &mut memo);
        Persistent::assume_ty(Type { sort, term })
    }

    fn promote_term(&mut self, t: TermId, memo: &mut FxHashMap<u32, u32>) -> TermId {
        if !t.is_scratch() {
            return t;
        }
        if let Some(&d) = memo.get(&t.raw()) {
            return TermId::from_raw(d);
        }
        let tier = Tier::of(t.raw());
        let n = self.node(t);
        let old_spine = Elims {
            start: n.b,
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
        let mut memo = FxHashMap::default();
        self.promote_sort_in(s, &mut memo)
    }

    fn promote_sort_in(&mut self, s: SortId, memo: &mut FxHashMap<u32, u32>) -> SortId {
        if s.raw() & SCRATCH_BIT == 0 {
            return s;
        }
        if let Some(&d) = memo.get(&s.raw()) {
            return SortId::from_raw(d);
        }
        let tier = Tier::of(s.raw());
        let old_spine = {
            self.check_live(s.raw());
            let n = self.sort_node(s);
            Elims {
                start: n.b,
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
        let mut memo = FxHashMap::default();
        self.promote_level_in(l, &mut memo)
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
        let dom = *self.dom(d);
        let value = self.promote_term(dom.value, memo);
        let sort = dom.sort.map(|s| self.promote_sort_in(s, memo));
        let tactic = dom.tactic.map(|t| self.promote_term(t, memo));
        self.alloc_dom(
            Tier::Persistent,
            Dom {
                info: dom.info,
                name: dom.name,
                is_finite: dom.is_finite,
                tactic,
                sort,
                value,
            },
        )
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
            for c in node_children(n).into_iter().flatten() {
                assert!(
                    c & SCRATCH_BIT == 0,
                    "persistent node {i} ({:?}) references scratch node {}",
                    n.tag,
                    c & !SCRATCH_BIT
                );
            }
        }
        for e in &self.persistent.elims {
            for c in elim_children(*e) {
                assert!(
                    c & SCRATCH_BIT == 0,
                    "a persistent spine references a scratch term"
                );
            }
        }
        for p in &self.persistent.plus {
            assert!(
                p.atom.raw() & SCRATCH_BIT == 0,
                "a persistent level references a scratch atom"
            );
        }
        for d in &self.persistent.doms {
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

    #[test]
    fn univ_flag_round_trips() {
        for u in [Univ::UProp, Univ::UType, Univ::USSet] {
            assert_eq!(univ(univ_flag(u)), u);
        }
    }

    /// Structurally equal persistent terms *are* one node, so `==` on handles
    /// is complete in that tier.  The conversion checker's syntactic fast path
    /// and both caches of §4.6 rest on this.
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

    /// The scratch tier deliberately does *not* intern: reduction garbage must
    /// never enter the intern table, because a global intern table is a
    /// permanent leak (§1.4).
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

    /// The invariant that makes §8 risk 1 unreachable, checked at the single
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

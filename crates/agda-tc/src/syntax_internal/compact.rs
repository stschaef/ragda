//! Collection of the scratch tier above a mark: the arena half of the
//! reduction machine's garbage collector (`reduce::gc`).
//!
//! # What it does
//!
//! Given a [`ScratchMark`] `M` and a set of root handles, it keeps every
//! scratch node, spine slot, level summand, domain, substitution and
//! substitution-run slot at or above `M` that the roots reach, frees the
//! rest, and hands back a forwarding map for the roots.  Everything below `M`
//! is left exactly where it is.
//!
//! # Why the result of a reduction cannot change
//!
//! * **The copy is a graph isomorphism.**  Every reached slot is copied once,
//!   with each of its handles rewritten through the same forwarding map, so
//!   two handles that were equal stay equal and two that were different stay
//!   different: sharing is preserved exactly, not just structure.
//! * **Forwarding is monotone.**  Survivors are copied in increasing old
//!   index order to `hw, hw + 1, ...` (`hw` the high-water mark at the
//!   collection), and everything below `M` stays below `M <= hw`.  Every
//!   comparison between two handles therefore comes out as it did before --
//!   which matters, because `canonical_summands` sorts level atoms by raw
//!   handle, and because "a node never points at a younger one" is relied
//!   on by promotion's floor.
//! * **The old range becomes a hole, never re-used storage**
//!   ([`super::slab::Slab::reclaim_local`]).  A handle that the root set
//!   missed therefore panics on its first read (exit 134, a refusal) instead
//!   of naming some unrelated later node.  The indices are re-used only after
//!   a [`Terms::truncate_scratch`] below the hole, whose caller already
//!   promises that nothing above its mark is live.  The exception is a
//!   *sliding* collection, near the end of the index space ([`SLIDE_AT`]):
//!   survivors go to `M, M + 1, ...` (still in order, still above everything
//!   below `M`) and the collected range is truncated, not holed.
//! * **Anything unexpected aborts the collection before it changes
//!   anything.**  [`ScratchGc::trace`] only reads; a reached handle that is
//!   already in a hole, a range straddling the mark, a scratch `@rewrite`
//!   domain, an active substitution memo or promotion pass: each makes
//!   `trace` answer `false` and the caller carries on as if no collection
//!   had been attempted.

use super::slab::Slab;
use super::{Elim, NodeTag, ScratchMark, Subst, SubstId, TermId, Terms, FLAG_BRAVE, SCRATCH_BIT};

/// Not reached.
const UNMARKED: u32 = u32::MAX;
/// Reached, new index not yet assigned.
const MARKED: u32 = u32::MAX - 1;
/// A collection whose index space would pass this is not attempted: the
/// indices of a hole are never handed out again, so each collection spends
/// as many indices as it keeps alive.
const INDEX_LIMIT: usize = 1 << 30;

/// One slab's share of a collection: the logical range `[lo, hw)` that is
/// being collected, and per slot either [`UNMARKED`], [`MARKED`] or the new
/// logical index.
struct Space {
    /// The caller's mark: below it, nothing moves.
    mark: usize,
    /// The first index at or above `mark` that is not already in a hole.
    lo: usize,
    /// The high-water mark when the collection began.
    hw: usize,
    /// Where the survivors go: `hw`, or `mark` for a sliding collection
    /// (see [`ScratchGc::slide`]).
    base: usize,
    fwd: Vec<u32>,
    live: usize,
}

impl Space {
    fn new<T>(slab: &Slab<T>, mark: u32) -> Space {
        let mark = mark as usize;
        let hw = slab.len();
        let lo = slab.live_floor(mark).min(hw).max(mark);
        Space {
            mark,
            lo,
            hw,
            base: hw,
            fwd: vec![UNMARKED; hw - lo],
            live: 0,
        }
    }

    /// Reach slot `i`.  `Ok(true)` if it is newly reached and must be traced,
    /// `Ok(false)` if it is below the mark or already reached, `Err` if it
    /// cannot be live (in a hole, or beyond the high-water mark).
    fn reach<T>(&mut self, slab: &Slab<T>, i: usize) -> Result<bool, ()> {
        if i < self.mark {
            return Ok(false);
        }
        if i < self.lo || i >= self.hw || slab.in_hole(i) {
            return Err(());
        }
        let f = &mut self.fwd[i - self.lo];
        if *f == UNMARKED {
            *f = MARKED;
            self.live += 1;
            Ok(true)
        } else {
            Ok(false)
        }
    }

    /// Reach the range `[start, start + len)`, which must lie wholly below
    /// the mark or wholly above it.  Returns whether it is above.
    fn reach_range<T>(&mut self, slab: &Slab<T>, start: usize, len: usize) -> Result<bool, ()> {
        if len == 0 {
            return Ok(false);
        }
        if start + len <= self.mark {
            return Ok(false);
        }
        if start < self.mark {
            return Err(());
        }
        for i in start..start + len {
            self.reach(slab, i)?;
        }
        Ok(true)
    }

    /// Assign new indices, in old index order.
    fn assign(&mut self) {
        let mut next = self.base as u32;
        for f in self.fwd.iter_mut() {
            if *f == MARKED {
                *f = next;
                next += 1;
            }
        }
    }

    /// The new index of `i`.  Below the mark, `i` itself.
    #[inline]
    fn get(&self, i: u32) -> u32 {
        let iu = i as usize;
        if iu < self.mark {
            return i;
        }
        let f = self.fwd[iu - self.lo];
        assert!(
            f < MARKED,
            "scratch collection: slot {i} was used but not traced"
        );
        f
    }

    /// The old indices of the survivors, in order.
    fn survivors(&self) -> impl Iterator<Item = usize> + '_ {
        let lo = self.lo;
        self.fwd
            .iter()
            .enumerate()
            .filter(|(_, f)| **f < MARKED)
            .map(move |(k, _)| lo + k)
    }
}

#[derive(Clone, Copy)]
enum Work {
    Node(u32),
    Dom(u32),
    Subst(u32),
}

/// A collection in progress; see the module documentation.
pub(crate) struct ScratchGc {
    mark: ScratchMark,
    nodes: Space,
    elims: Space,
    plus: Space,
    doms: Space,
    substs: Space,
    sterms: Space,
    work: Vec<Work>,
    traced: bool,
    /// The smallest force-log key [`Terms::gc_unforce`] restored, or
    /// `u32::MAX`: `FLAG_LAZY` is recomputed at or above it.
    restored: u32,
    /// `(node, body, rho)` of the [`Terms::defer_memo`] entries whose node is
    /// in the collected range, in log order.  `defer` hash-conses a deferred
    /// substitution on `(body, rho)`, and the reduction machine's sharing
    /// through decoded values (`unquote`) is keyed on the node that gives:
    /// forgetting them at a collection made the next quote of the same
    /// closure a fresh node, which `unquote` does not know, so the closure
    /// was evaluated again.  Grammars' `Automaton.ScratchPerf` at a quarter
    /// size took 35M machine steps with collections and 2.6M without.  An
    /// entry is put back, moved, when its node, body and substitution all
    /// survived.
    defers: Vec<(u32, u32, u32)>,
    /// A sliding collection: the survivors go back to the mark, and the
    /// collected range's indices are handed out again, as after
    /// [`Terms::truncate_scratch`].  See [`SLIDE_AT`].
    slide: bool,
}

/// From this high-water mark on, a collection slides instead of moving
/// the survivors above it.
///
/// A moving collection spends as many indices as it keeps alive and never
/// gets them back, so the index space bounded the total a reduction could
/// ever allocate: about 1G nodes, a work cap in all but name.  Grammars'
/// `Automaton.ScratchPerf` reached it after 1.26G machine steps, its
/// collections were refused from then on, and the live heap passed its
/// budget.  `agda` has no such bound.
///
/// Sliding re-uses the indices of the collected range, so a handle the
/// root walk missed would name a later node instead of a hole (a crash,
/// a refusal).  The obligation is [`Terms::truncate_scratch`]'s, with the
/// roots excepted: nothing above the mark is held except through the roots.
/// It is the one the collector already relies on for its results (every
/// survivor is reached), and its long-lived half is discharged in the same
/// way (promotion, or a raised floor); the identity-keyed memos are cut as
/// a truncation cuts them.  Moving collections keep the hole check for
/// every run that never comes near the limit, which is all but a handful.
/// `RAGDA_REDUCE_GC_SLIDE=1` slides always (for testing the root walk under
/// re-use, as `RAGDA_REDUCE_GC_STRESS` tests it under moving).
const SLIDE_AT: usize = INDEX_LIMIT / 2;

pub(crate) fn slide_always() -> bool {
    static S: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *S.get_or_init(|| std::env::var_os("RAGDA_REDUCE_GC_SLIDE").is_some_and(|v| v == "1"))
}

impl Terms {
    /// No substitution and no promotion pass is in progress: the state in
    /// which a collection, or the promotion that precedes one
    /// (`TCState::promote_since_for_gc`), may start.
    pub(crate) fn gc_idle(&self) -> bool {
        // A substitution in progress holds handles on the Rust stack, and
        // its memo is keyed on raw handles.
        // A promotion pass: its memos are keyed on raw scratch handles.
        self.subst_memo.is_idle()
            && self.pass_memo.is_none()
            && self.pass_dom_memo.is_none()
            && self.floor.nodes == 0
    }

    /// Begin a collection of the scratch tier above `mark`, or `None` if
    /// this is not a state in which one can be done without changing a
    /// result.
    pub(crate) fn gc_begin(&self, mark: ScratchMark) -> Option<ScratchGc> {
        if !self.gc_idle() {
            return None;
        }
        // `@rewrite` annotations are keyed on the domain handle.
        if self
            .rew_doms
            .keys()
            .any(|d| d.is_scratch() && (d.0 & !SCRATCH_BIT) >= mark.doms)
        {
            return None;
        }
        let s = &self.scratch;
        let mut gc = ScratchGc {
            mark,
            nodes: Space::new(&s.nodes, mark.nodes),
            elims: Space::new(&s.elims, mark.elims),
            plus: Space::new(&s.plus, mark.plus),
            doms: Space::new(&s.doms, mark.doms),
            substs: Space::new(&self.substs_s, mark.substs),
            sterms: Space::new(&self.subst_terms_s, mark.subst_terms),
            work: Vec::new(),
            traced: false,
            restored: u32::MAX,
            defers: Vec::new(),
            slide: false,
        };
        let spaces = [
            &gc.nodes, &gc.elims, &gc.plus, &gc.doms, &gc.substs, &gc.sterms,
        ];
        let high = spaces.iter().any(|sp| sp.hw >= SLIDE_AT);
        // A truncation to the mark must be possible: no hole a declaration
        // boundary made (`Slab::reclaim`) above it.  `arena-paranoia` keeps
        // the index space whatever happens, so it never slides.
        let truncatable = s.nodes.protected() <= gc.nodes.mark
            && s.loose.protected() <= gc.nodes.mark
            && s.elims.protected() <= gc.elims.mark
            && s.plus.protected() <= gc.plus.mark
            && s.doms.protected() <= gc.doms.mark
            && self.substs_s.protected() <= gc.substs.mark
            && self.subst_info_s.protected() <= gc.substs.mark
            && self.subst_terms_s.protected() <= gc.sterms.mark;
        if (high || slide_always()) && truncatable && !super::arena::Paranoia::enabled() {
            gc.slide = true;
            for sp in [
                &mut gc.nodes, &mut gc.elims, &mut gc.plus, &mut gc.doms, &mut gc.substs,
                &mut gc.sterms,
            ] {
                sp.base = sp.mark;
            }
        } else if spaces.iter().any(|sp| sp.hw >= INDEX_LIMIT) {
            return None;
        }
        Some(gc)
    }

    /// Right before [`ScratchGc::trace`]: restore every slot forced in place
    /// whose contents reach the collected range.
    /// A slot at or above the mark would otherwise be moved with
    /// its in-place contents and lose its force-log entry, and one below it
    /// is not traced, so its contents would be freed under it.  After this,
    /// tracing and the monotone forwarding see only nodes that point at
    /// older ones, as before forcing in place existed.
    ///
    /// `arena-paranoia` then checks the cut as the other two do
    /// ([`Terms::assert_no_young_child_below`]): the collector is the third
    /// place scratch is freed.
    pub(crate) fn gc_unforce(&mut self, gc: &mut ScratchGc) {
        // The deferral memo's entries for collected nodes, set aside to be
        // carried across (see `ScratchGc::defers`) rather than forgotten.
        gc.defers = self.take_defer_entries_from(gc.mark.nodes);
        gc.restored = gc.restored.min(self.unforce_from(gc.mark.nodes));
        self.assert_no_young_child_below(&gc.mark);
    }

    /// A collection that [`Terms::gc_unforce`] prepared and that was then
    /// abandoned: a node at or above a restored key may have been built over
    /// a slot's in-place contents and still say it reaches no deferred node.
    pub(crate) fn gc_abandoned(&mut self, gc: &ScratchGc) {
        if gc.restored != u32::MAX {
            self.recompute_lazy_flags(gc.restored);
        }
    }

    /// Scratch bytes the reduction collector has copied, ever; see
    /// `gc_copied_bytes`.
    pub fn gc_copied_bytes(&self) -> u64 {
        self.gc_copied_bytes
    }

    /// Scratch bytes held in storage since `mark`: [`Terms::scratch_bytes_since`]
    /// minus the holes.  What the reduction machine's heap budget charges,
    /// so that what a collection frees stops counting against it.
    pub fn scratch_live_bytes_since(&self, mark: ScratchMark) -> u64 {
        fn grew<T>(v: &Slab<T>, then: u32) -> u64 {
            v.live_since(then as usize) as u64 * std::mem::size_of::<T>() as u64
        }
        grew(&self.scratch.nodes, mark.nodes)
            + grew(&self.scratch.loose, mark.nodes)
            + grew(&self.scratch.elims, mark.elims)
            + grew(&self.scratch.plus, mark.plus)
            + grew(&self.scratch.doms, mark.doms)
    }
}

impl ScratchGc {
    /// A root term, sort or level handle (they share the node slab).
    #[inline]
    pub(crate) fn root_term(&mut self, t: TermId) {
        self.root_node_raw(t.raw());
    }

    #[inline]
    fn root_node_raw(&mut self, raw: u32) {
        if raw & SCRATCH_BIT != 0 && ((raw & !SCRATCH_BIT) as usize) >= self.nodes.mark {
            self.work.push(Work::Node(raw & !SCRATCH_BIT));
        }
    }

    #[inline]
    fn root_dom_raw(&mut self, raw: u32) {
        if raw & SCRATCH_BIT != 0 && ((raw & !SCRATCH_BIT) as usize) >= self.doms.mark {
            self.work.push(Work::Dom(raw & !SCRATCH_BIT));
        }
    }

    /// A root substitution.
    #[inline]
    pub(crate) fn root_subst(&mut self, s: SubstId) {
        if s.0 & SCRATCH_BIT != 0 && ((s.0 & !SCRATCH_BIT) as usize) >= self.substs.mark {
            self.work.push(Work::Subst(s.0 & !SCRATCH_BIT));
        }
    }

    fn root_elim(&mut self, e: Elim) {
        match e {
            Elim::Apply(_, t) => self.root_term(t),
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => {
                self.root_term(x);
                self.root_term(y);
                self.root_term(r);
            }
        }
    }

    /// A handle held by a slot *below* the mark, which does not move and so
    /// cannot be rewritten: it must not point above the mark.  It never does
    /// (a slot is immutable and older than everything it points at), and if
    /// it ever did the collection is abandoned rather than leave it dangling.
    fn old_node(&self, raw: u32) -> Result<(), ()> {
        if raw & SCRATCH_BIT != 0 && ((raw & !SCRATCH_BIT) as usize) >= self.nodes.mark {
            Err(())
        } else {
            Ok(())
        }
    }

    fn old_elim(&self, e: Elim) -> Result<(), ()> {
        match e {
            Elim::Apply(_, t) => self.old_node(t.raw()),
            Elim::Proj(..) => Ok(()),
            Elim::IApply(x, y, r) => {
                self.old_node(x.raw())?;
                self.old_node(y.raw())?;
                self.old_node(r.raw())
            }
        }
    }

    /// Everything the roots reach.  Reads only; `false` means the collection
    /// must not go ahead (see the module documentation), and nothing has
    /// changed.
    pub(crate) fn trace(&mut self, terms: &Terms) -> bool {
        let ok = self.trace_go(terms).is_ok()
            && [
                &self.nodes,
                &self.elims,
                &self.plus,
                &self.doms,
                &self.substs,
                &self.sterms,
            ]
            .iter()
            .all(|sp| sp.base + sp.live < INDEX_LIMIT);
        self.traced = ok;
        ok
    }

    fn trace_go(&mut self, terms: &Terms) -> Result<(), ()> {
        let s = &terms.scratch;
        while let Some(w) = self.work.pop() {
            match w {
                Work::Node(i) => {
                    if !self.nodes.reach(&s.nodes, i as usize)? {
                        continue;
                    }
                    let n = s.nodes[i as usize];
                    match n.tag {
                        NodeTag::Var
                        | NodeTag::Def
                        | NodeTag::Con
                        | NodeTag::MetaV
                        | NodeTag::DefS
                        | NodeTag::MetaS
                        | NodeTag::Dummy => {
                            if n.tag == NodeTag::Dummy && n.flags & FLAG_BRAVE != 0 {
                                self.root_node_raw(n.a);
                            }
                            let (start, len) = (n.b as usize, n.len as usize);
                            let above = self.elims.reach_range(&s.elims, start, len)?;
                            for k in start..start + len {
                                let e = s.elims[k];
                                if above {
                                    self.root_elim(e);
                                } else {
                                    self.old_elim(e)?;
                                }
                            }
                        }
                        NodeTag::Lam => self.root_node_raw(n.c),
                        NodeTag::Pi => {
                            self.root_dom_raw(n.a);
                            self.root_node_raw(n.c);
                            self.root_node_raw(n.d);
                        }
                        NodeTag::Sort
                        | NodeTag::Level
                        | NodeTag::DontCare
                        | NodeTag::Univ
                        | NodeTag::UnivSort => self.root_node_raw(n.a),
                        NodeTag::PiSort => {
                            self.root_dom_raw(n.a);
                            self.root_node_raw(n.b);
                            self.root_node_raw(n.d);
                        }
                        NodeTag::FunSort => {
                            self.root_node_raw(n.a);
                            self.root_node_raw(n.b);
                        }
                        NodeTag::Max => {
                            let (start, len) = (n.b as usize, n.len as usize);
                            let above = self.plus.reach_range(&s.plus, start, len)?;
                            for k in start..start + len {
                                let p = s.plus[k];
                                if above {
                                    self.root_term(p.atom);
                                } else {
                                    self.old_node(p.atom.raw())?;
                                }
                            }
                        }
                        NodeTag::Lit
                        | NodeTag::Inf
                        | NodeTag::SizeUniv
                        | NodeTag::LockUniv
                        | NodeTag::LevelUniv
                        | NodeTag::IntervalUniv
                        | NodeTag::DummyS => {}
                        // The body and the
                        // substitution are children.  The memo is not: the
                        // copy drops it (forcing again is pure), so a moved
                        // deferred node never points at a younger one and the
                        // force log need not follow it.
                        NodeTag::Deferred => {
                            self.root_node_raw(n.a);
                            self.root_subst(SubstId(n.b));
                        }
                    }
                }
                Work::Dom(i) => {
                    if !self.doms.reach(&s.doms, i as usize)? {
                        continue;
                    }
                    let d = s.doms[i as usize];
                    self.root_term(d.value);
                    if let Some(so) = d.sort {
                        self.root_node_raw(so.raw());
                    }
                    if let Some(t) = d.tactic {
                        self.root_term(t);
                    }
                }
                Work::Subst(i) => {
                    if !self.substs.reach(&terms.substs_s, i as usize)? {
                        continue;
                    }
                    match terms.substs_s[i as usize] {
                        Subst::IdS | Subst::EmptyS => {}
                        Subst::Cons { terms: run, tail } => {
                            if run.start & SCRATCH_BIT != 0 {
                                let start = (run.start & !SCRATCH_BIT) as usize;
                                let len = run.len as usize;
                                let above =
                                    self.sterms.reach_range(&terms.subst_terms_s, start, len)?;
                                for k in start..start + len {
                                    let t = terms.subst_terms_s[k];
                                    if above {
                                        self.root_term(t);
                                    } else {
                                        self.old_node(t.raw())?;
                                    }
                                }
                            }
                            self.root_subst(tail);
                        }
                        Subst::Strengthen { tail, .. }
                        | Subst::Wk { tail, .. }
                        | Subst::Lift { tail, .. } => self.root_subst(tail),
                        Subst::Compose { outer, inner } => {
                            self.root_subst(outer);
                            self.root_subst(inner);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Move the survivors and free the rest.  Only after a [`ScratchGc::trace`]
    /// that answered `true`, and with nothing allocated in between.
    pub(crate) fn commit(&mut self, terms: &mut Terms) {
        assert!(self.traced, "ScratchGc::commit without a successful trace");
        for sp in [
            &mut self.nodes,
            &mut self.elims,
            &mut self.plus,
            &mut self.doms,
            &mut self.substs,
            &mut self.sterms,
        ] {
            sp.assign();
        }
        // Build the relocated copies first, reading the old slots.
        let s = &terms.scratch;
        let mut nodes = Vec::with_capacity(self.nodes.live);
        let mut loose = Vec::with_capacity(self.nodes.live);
        for i in self.nodes.survivors() {
            let mut n = s.nodes[i];
            let fnode = |raw: u32| self.node_raw(raw);
            match n.tag {
                NodeTag::Var
                | NodeTag::Def
                | NodeTag::Con
                | NodeTag::MetaV
                | NodeTag::DefS
                | NodeTag::MetaS
                | NodeTag::Dummy => {
                    if n.tag == NodeTag::Dummy && n.flags & FLAG_BRAVE != 0 {
                        n.a = fnode(n.a);
                    }
                    if n.len != 0 {
                        n.b = self.elims.get(n.b);
                    }
                }
                NodeTag::Lam => n.c = fnode(n.c),
                NodeTag::Pi => {
                    n.a = self.dom_raw(n.a);
                    n.c = fnode(n.c);
                    n.d = fnode(n.d);
                }
                NodeTag::Sort
                | NodeTag::Level
                | NodeTag::DontCare
                | NodeTag::Univ
                | NodeTag::UnivSort => n.a = fnode(n.a),
                NodeTag::PiSort => {
                    n.a = self.dom_raw(n.a);
                    n.b = fnode(n.b);
                    n.d = fnode(n.d);
                }
                NodeTag::FunSort => {
                    n.a = fnode(n.a);
                    n.b = fnode(n.b);
                }
                NodeTag::Max => {
                    if n.len != 0 {
                        n.b = self.plus.get(n.b);
                    }
                }
                NodeTag::Lit
                | NodeTag::Inf
                | NodeTag::SizeUniv
                | NodeTag::LockUniv
                | NodeTag::LevelUniv
                | NodeTag::IntervalUniv
                | NodeTag::DummyS => {}
                NodeTag::Deferred => {
                    n.a = fnode(n.a);
                    n.b = self.subst(SubstId(n.b)).0;
                    n.c = 0;
                }
            }
            nodes.push(n);
            loose.push(s.loose[i]);
        }
        let elims: Vec<Elim> = self
            .elims
            .survivors()
            .map(|i| self.elim(s.elims[i]))
            .collect();
        let plus: Vec<_> = self
            .plus
            .survivors()
            .map(|i| {
                let mut p = s.plus[i];
                p.atom = self.term(p.atom);
                p
            })
            .collect();
        let doms: Vec<_> = self
            .doms
            .survivors()
            .map(|i| {
                let mut d = s.doms[i];
                d.value = self.term(d.value);
                d.sort = d
                    .sort
                    .map(|so| super::SortId::from_raw(self.node_raw(so.raw())));
                d.tactic = d.tactic.map(|t| self.term(t));
                d
            })
            .collect();
        let substs: Vec<Subst> = self
            .substs
            .survivors()
            .map(|i| match terms.substs_s[i] {
                Subst::IdS => Subst::IdS,
                Subst::EmptyS => Subst::EmptyS,
                Subst::Cons { mut terms, tail } => {
                    if terms.start & SCRATCH_BIT != 0 {
                        terms.start = SCRATCH_BIT | self.sterms.get(terms.start & !SCRATCH_BIT);
                    }
                    Subst::Cons {
                        terms,
                        tail: self.subst(tail),
                    }
                }
                Subst::Strengthen { n, tail } => Subst::Strengthen {
                    n,
                    tail: self.subst(tail),
                },
                Subst::Wk { n, tail } => Subst::Wk {
                    n,
                    tail: self.subst(tail),
                },
                Subst::Lift { n, tail } => Subst::Lift {
                    n,
                    tail: self.subst(tail),
                },
                Subst::Compose { outer, inner } => Subst::Compose {
                    outer: self.subst(outer),
                    inner: self.subst(inner),
                },
            })
            .collect();
        let sterms: Vec<TermId> = self
            .sterms
            .survivors()
            .map(|i| self.term(terms.subst_terms_s[i]))
            .collect();

        // The promotion memo is keyed on raw scratch handles, some of which
        // are about to name a hole and, after a truncation below it, a later
        // node.  `Terms::truncate_scratch` drops it for the same reason.
        if terms.promo_hi as usize > self.mark.nodes as usize {
            terms.promo.clear();
            terms.promo_hi = 0;
        }
        // What the survivors cost to copy, in the units of
        // `Terms::scratch_bytes_since` (nodes with their `loose`, spine
        // slots, summands, domains).
        {
            use std::mem::size_of;
            terms.gc_copied_bytes += (self.nodes.live * (size_of::<super::Node>() + size_of::<u32>())
                + self.elims.live * size_of::<Elim>()
                + self.plus.live * size_of::<super::PlusLevel>()
                + self.doms.live * size_of::<super::Dom>()) as u64;
        }
        terms.unforce_from(self.mark.nodes);
        terms.subst_stats.cut(self.mark.nodes, true);
        terms.paranoia.kill(&self.mark);
        let m = self.mark;
        if self.slide {
            // `Terms::truncate_scratch`, less what `unforce_from` and
            // `subst_stats.cut` above already did, and less its
            // `cut_lazy_floor`: the survivors may be deferred nodes, and they
            // land at the mark, so the lowest index a deferred node may have
            // comes down to it instead.
            if terms.lazy_floor != u32::MAX {
                terms.lazy_floor = terms.lazy_floor.min(m.nodes);
            }
            let sc = &mut terms.scratch;
            sc.nodes.truncate(m.nodes as usize);
            sc.loose.truncate(m.nodes as usize);
            sc.elims.truncate(m.elims as usize);
            sc.plus.truncate(m.plus as usize);
            sc.doms.truncate(m.doms as usize);
            terms.substs_s.truncate(m.substs as usize);
            terms.subst_info_s.truncate(m.substs as usize);
            terms.subst_terms_s.truncate(m.subst_terms as usize);
        } else {
            let sc = &mut terms.scratch;
            sc.nodes.reclaim_local(m.nodes as usize);
            sc.loose.reclaim_local(m.nodes as usize);
            sc.elims.reclaim_local(m.elims as usize);
            sc.plus.reclaim_local(m.plus as usize);
            sc.doms.reclaim_local(m.doms as usize);
            terms.substs_s.reclaim_local(m.substs as usize);
            terms.subst_info_s.reclaim_local(m.substs as usize);
            terms.subst_terms_s.reclaim_local(m.subst_terms as usize);
        }

        // The survivors land exactly where the forwarding map said: the
        // next push after a reclamation gets the old high-water index.
        let sc = &mut terms.scratch;
        assert_eq!(
            sc.nodes.len(),
            self.nodes.base,
            "scratch collection: node index space moved"
        );
        assert_eq!(
            sc.loose.len(),
            self.nodes.base,
            "scratch collection: loose index space moved"
        );
        assert_eq!(
            sc.elims.len(),
            self.elims.base,
            "scratch collection: spine index space moved"
        );
        assert_eq!(
            sc.plus.len(),
            self.plus.base,
            "scratch collection: level index space moved"
        );
        assert_eq!(
            sc.doms.len(),
            self.doms.base,
            "scratch collection: domain index space moved"
        );
        assert_eq!(
            terms.substs_s.len(),
            self.substs.base,
            "scratch collection: subst index space moved"
        );
        assert_eq!(
            terms.subst_terms_s.len(),
            self.sterms.base,
            "scratch collection: subst-run index space moved"
        );
        let sc = &mut terms.scratch;
        for (n, l) in nodes.into_iter().zip(loose) {
            sc.nodes.push(n);
            sc.loose.push(l);
        }
        sc.elims.extend_from_slice(&elims);
        sc.plus.extend_from_slice(&plus);
        for d in doms {
            sc.doms.push(d);
        }
        terms.subst_terms_s.extend_from_slice(&sterms);
        // A survivor's loose-bound summary is recomputed on first use.
        for sb in substs {
            terms.substs_s.push(sb);
            terms.subst_info_s.push(super::SUBST_INFO_UNSET);
        }
        for k in 0..self.nodes.live {
            terms.paranoia.born_node(self.nodes.base + k);
        }
        if self.elims.live != 0 {
            terms.paranoia.born_elims(self.elims.base, self.elims.live);
        }
        if self.plus.live != 0 {
            terms.paranoia.born_plus(self.plus.base, self.plus.live);
        }
        for k in 0..self.doms.live {
            terms.paranoia.born_dom(self.doms.base + k);
        }
        for k in 0..self.substs.live {
            terms.paranoia.born_subst(self.substs.base + k);
        }
        if self.sterms.live != 0 {
            terms.paranoia.born_subst_terms(self.sterms.base, self.sterms.live);
        }
        // `Terms::gc_unforce` restored slots: a survivor built over one's
        // in-place contents (only survivors can be, as every such node is
        // above a restored key, so above the mark) gets its `FLAG_LAZY`
        // back.  The survivors keep their order, so children come first.
        if self.restored != u32::MAX {
            terms.recompute_lazy_flags(self.nodes.base as u32);
        }
        // The deferral memo, carried across (see `defers`).  Survivors keep
        // their order, so the log stays sorted by node.
        for (node, body, rho) in std::mem::take(&mut self.defers) {
            let moved = (
                Self::try_raw(&self.nodes, node | SCRATCH_BIT),
                Self::try_raw(&self.nodes, body),
                Self::try_raw(&self.substs, rho),
            );
            if let (Some(n), Some(b), Some(r)) = moved {
                terms.defer_memo.insert((b, r), n);
                terms.defer_log.push((n & !SCRATCH_BIT, b, r));
            }
        }
    }

    #[inline]
    fn node_raw(&self, raw: u32) -> u32 {
        if raw & SCRATCH_BIT == 0 {
            return raw;
        }
        SCRATCH_BIT | self.nodes.get(raw & !SCRATCH_BIT)
    }

    #[inline]
    fn dom_raw(&self, raw: u32) -> u32 {
        if raw & SCRATCH_BIT == 0 {
            return raw;
        }
        SCRATCH_BIT | self.doms.get(raw & !SCRATCH_BIT)
    }

    /// Where a root term (or sort, or level) handle went.
    #[inline]
    pub(crate) fn term(&self, t: TermId) -> TermId {
        TermId::from_raw(self.node_raw(t.raw()))
    }


    fn try_raw(sp: &Space, raw: u32) -> Option<u32> {
        if raw & SCRATCH_BIT == 0 {
            return Some(raw);
        }
        let i = (raw & !SCRATCH_BIT) as usize;
        if i < sp.mark {
            return Some(raw);
        }
        if i < sp.lo || i >= sp.hw {
            return None;
        }
        let f = sp.fwd[i - sp.lo];
        (f < MARKED).then_some(SCRATCH_BIT | f)
    }

    /// Where a root substitution went.
    #[inline]
    pub(crate) fn subst(&self, s: SubstId) -> SubstId {
        if s.0 & SCRATCH_BIT == 0 {
            return s;
        }
        SubstId(SCRATCH_BIT | self.substs.get(s.0 & !SCRATCH_BIT))
    }

    /// Where a root elimination's handles went.
    #[inline]
    pub(crate) fn elim(&self, e: Elim) -> Elim {
        match e {
            Elim::Apply(i, t) => Elim::Apply(i, self.term(t)),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(self.term(x), self.term(y), self.term(r)),
        }
    }

    /// Survivors per slab (nodes, spine slots, summands, domains,
    /// substitutions, run slots), for the collection log.
    pub(crate) fn live_counts(&self) -> [usize; 6] {
        [
            self.nodes.live,
            self.elims.live,
            self.plus.live,
            self.doms.live,
            self.substs.live,
            self.sterms.live,
        ]
    }
}

//! A bump-allocated slab whose tail can be reclaimed **without reusing the
//! indices it handed out**.
//!
//! # Why indices are never reused by [`Slab::reclaim`]
//!
//! The scratch tier is addressed by bare `u32` handles that any Rust local, any
//! cache and any piece of long-lived state may hold.  Reclaiming memory by
//! truncating and *re-using* the index space (what [`Slab::truncate`] does,
//! and what the narrow, provably-local callers of
//! `Terms::truncate_scratch` rely on) turns a handle that outlived its
//! reclamation into a handle to some *unrelated* later node: a silent wrong
//! answer.  `reclaim` instead turns the logical range `[mark, len)` into a
//! **hole**: the storage is freed, the next allocation continues at the old
//! high-water index, and reading any index inside a hole panics.  A missed
//! promotion is therefore a crash (exit 134, a refusal), never an aliasing.
//!
//! # Cost
//!
//! A read maps a logical index to a storage position.  Anything allocated
//! since the last reclamation (above the last hole) is one compare and one
//! subtraction.  Older indices go through a page table: every page of
//! [`PAGE`] indices that lies wholly inside one live segment stores that
//! segment's offset, so only pages straddling a hole boundary (and reads of
//! holes themselves) fall back to a binary search of the hole list.

use std::ops::{Index, Range};

const PAGE_BITS: u32 = 10;
/// Indices per page-table entry.
pub(crate) const PAGE: usize = 1 << PAGE_BITS;
/// A page that straddles a hole boundary, or lies in a hole.
const MIXED: u32 = u32::MAX;

#[derive(Debug, Clone)]
pub(crate) struct Slab<T> {
    data: Vec<T>,
    /// Holes in the logical index space: sorted, disjoint, non-adjacent,
    /// `(start, end)` half-open.
    holes: Vec<(u32, u32)>,
    /// `dead[k]` = total size of `holes[0..=k]`.
    dead: Vec<u32>,
    /// For every page below the last hole's end: the offset to subtract, or
    /// [`MIXED`].
    pages: Vec<u32>,
    /// The highest end of a hole made by [`Slab::reclaim`] (a *protected*
    /// hole): [`Slab::truncate`] never goes below it.  A hole made by
    /// [`Slab::reclaim_local`] does not raise it, so a truncation below a
    /// local hole drops the hole with everything else above the mark.
    protected: u32,
}

impl<T> Default for Slab<T> {
    fn default() -> Self {
        Slab::from_vec(Vec::new())
    }
}

impl<T> Slab<T> {
    pub(crate) fn from_vec(data: Vec<T>) -> Slab<T> {
        Slab {
            data,
            holes: Vec::new(),
            dead: Vec::new(),
            pages: Vec::new(),
            protected: 0,
        }
    }

    #[inline]
    fn total_dead(&self) -> usize {
        self.dead.last().copied().unwrap_or(0) as usize
    }

    /// The logical high-water mark: the index the next push receives.
    #[inline]
    pub(crate) fn len(&self) -> usize {
        self.data.len() + self.total_dead()
    }

    #[inline]
    #[track_caller]
    fn phys(&self, i: usize) -> usize {
        match self.holes.last() {
            None => i,
            Some(&(_, e)) if i >= e as usize => i - self.total_dead(),
            _ => match self.pages.get(i >> PAGE_BITS) {
                Some(&off) if off != MIXED => i - off as usize,
                _ => self.phys_slow(i),
            },
        }
    }

    #[cold]
    #[track_caller]
    fn phys_slow(&self, i: usize) -> usize {
        // The last hole whose start is <= i.
        let k = self.holes.partition_point(|&(s, _)| s as usize <= i);
        if k == 0 {
            return i;
        }
        let (s, e) = self.holes[k - 1];
        assert!(
            !(s as usize <= i && i < e as usize),
            "read of reclaimed scratch slot {i} (hole {s}..{e}): a handle outlived \
             Terms::reclaim_scratch without being promoted"
        );
        i - self.dead[k - 1] as usize
    }

    #[inline]
    pub(crate) fn push(&mut self, x: T) {
        self.data.push(x);
    }

    #[inline]
    pub(crate) fn iter(&self) -> std::slice::Iter<'_, T> {
        self.data.iter()
    }

    /// Truncate back to the logical index `m`, **re-using** the indices above
    /// it.  Only for marks above every *protected* hole (one
    /// [`Slab::reclaim`] made); see the module documentation for why that is
    /// only sound for provably-local scratch.
    ///
    /// Local holes ([`Slab::reclaim_local`]) at or above `m` are dropped,
    /// and one that `m` falls inside is cut back to end at `m`: the caller's
    /// obligation (nothing live above `m`) covers the hole's indices exactly
    /// as it covers the rest, so re-using them is no less sound than
    /// re-using any other index above the mark.
    #[track_caller]
    pub(crate) fn truncate(&mut self, m: usize) {
        assert!(
            m >= self.protected as usize,
            "Slab::truncate below a reclaimed hole ({m} < {})",
            self.protected
        );
        let mut changed = false;
        while let Some(&(s, _)) = self.holes.last() {
            if s as usize >= m {
                self.holes.pop();
                self.dead.pop();
                changed = true;
            } else {
                break;
            }
        }
        if let Some(&(s, e)) = self.holes.last() {
            if (s as usize) < m && m < e as usize {
                // `m` inside the last hole: nothing between `m` and `e` has
                // storage, so the data ends where the hole does.
                let k = self.holes.len() - 1;
                let p = e as usize - self.dead[k] as usize;
                self.data.truncate(p);
                self.dead[k] -= (e as usize - m) as u32;
                self.holes[k].1 = m as u32;
                self.repage();
                return;
            }
        }
        let p = self.phys(m);
        self.data.truncate(p);
        if changed {
            self.repage();
        }
    }

    /// Free the storage of `[m, len)` and turn that range into a hole.  The
    /// indices are never handed out again.
    #[track_caller]
    pub(crate) fn reclaim(&mut self, m: usize) {
        let hw = self.len();
        self.reclaim_inner(m);
        if m < hw {
            self.protected = self.protected.max(hw as u32);
        }
    }

    /// [`Slab::reclaim`] for a hole whose owner guarantees it is never
    /// truncated *into* while the owner runs: the reduction machine's
    /// collection (`reduce::gc`).  Reading the hole panics exactly as reading
    /// a protected one does; the only difference is that a later
    /// [`Slab::truncate`] below it is allowed, and re-uses its indices.
    #[track_caller]
    pub(crate) fn reclaim_local(&mut self, m: usize) {
        self.reclaim_inner(m);
    }

    /// The floor below which [`Slab::truncate`] may not go.
    pub(crate) fn protected(&self) -> usize {
        self.protected as usize
    }

    /// Is the logical index `i` inside a hole?  Never panics.
    pub(crate) fn in_hole(&self, i: usize) -> bool {
        let k = self.holes.partition_point(|&(s, _)| s as usize <= i);
        k > 0 && i < self.holes[k - 1].1 as usize
    }

    /// The first logical index at or above `m` that is not inside a hole.
    pub(crate) fn live_floor(&self, m: usize) -> usize {
        let k = self.holes.partition_point(|&(s, _)| s as usize <= m);
        if k > 0 && m < self.holes[k - 1].1 as usize {
            self.holes[k - 1].1 as usize
        } else {
            m
        }
    }

    /// The start of the first hole that begins after `i`, or the high-water
    /// mark: `[i, next_hole_start(i))` is live when `i` is.
    pub(crate) fn next_hole_start(&self, i: usize) -> usize {
        let k = self.holes.partition_point(|&(s, _)| s as usize <= i);
        self.holes.get(k).map_or(self.len(), |&(s, _)| s as usize)
    }

    /// Slots held in storage at logical indices at or above `m`.
    pub(crate) fn live_since(&self, m: usize) -> usize {
        // The storage position of the first live index at or above `m`.
        let f = self.live_floor(m);
        let k = self.holes.partition_point(|&(s, _)| (s as usize) < f);
        let dead_below = if k == 0 { 0 } else { self.dead[k - 1] as usize };
        self.data.len().saturating_sub(f - dead_below)
    }

    #[track_caller]
    fn reclaim_inner(&mut self, m: usize) {
        let hw = self.len();
        if m >= hw {
            return;
        }
        // Holes starting at or above `m` are swallowed by the new one; `m`
        // itself is a high-water mark taken earlier, so it never falls
        // strictly inside a hole.
        while let Some(&(s, _)) = self.holes.last() {
            if s as usize >= m {
                self.holes.pop();
                self.dead.pop();
            } else {
                break;
            }
        }
        // `m` may lie inside (or at the end of) the last hole: an inner
        // reclamation at the same mark merged into a hole that started
        // lower.  Everything from that hole's start is dead already, so the
        // hole is simply extended.
        if let Some(&(s, e)) = self.holes.last() {
            if (s as usize) < m && m <= e as usize {
                let k = self.holes.len() - 1;
                // The storage position of logical `e`, the first index after
                // the hole.  (Not `data.len() - (hw - e)`: holes popped above
                // have no storage.)
                let p = e as usize - self.dead[k] as usize;
                self.data.truncate(p);
                self.holes[k].1 = hw as u32;
                self.dead[k] += (hw - e as usize) as u32;
                self.repage();
                return;
            }
        }
        let p = self.phys(m);
        self.data.truncate(p);
        let below = self.total_dead();
        match self.holes.last_mut() {
            Some(last) if last.1 as usize == m => {
                last.1 = hw as u32;
                let d = self.dead.last_mut().expect("dead parallels holes");
                *d = (below + (hw - m)) as u32;
            }
            _ => {
                self.holes.push((m as u32, hw as u32));
                self.dead.push((below + (hw - m)) as u32);
            }
        }
        self.repage();
    }

    /// Re-derive the page table over the region the last reclamation can
    /// have changed: from the end of the hole before the last one (the start
    /// of the live segment just below it) to the last hole's end.
    fn repage(&mut self) {
        let n = self.holes.len();
        let Some(&(s, e)) = self.holes.last() else {
            self.pages.clear();
            return;
        };
        let (seg_start, off) = if n >= 2 {
            (self.holes[n - 2].1 as usize, self.dead[n - 2])
        } else {
            (0, 0)
        };
        let last_page = (e as usize - 1) >> PAGE_BITS;
        if self.pages.len() <= last_page {
            self.pages.resize(last_page + 1, MIXED);
        }
        let first_page = seg_start >> PAGE_BITS;
        for p in first_page..=last_page {
            let lo = p << PAGE_BITS;
            let hi = lo + PAGE;
            self.pages[p] = if lo >= seg_start && hi <= s as usize { off } else { MIXED };
        }
    }

    /// Give back the storage capacity beyond `live().max(keep)` slots.  Only
    /// capacity: no slot, index or hole changes.
    pub(crate) fn shrink_capacity(&mut self, keep: usize) {
        self.data.shrink_to(self.data.len().max(keep));
    }

    /// Slots currently held in storage.
    pub(crate) fn live(&self) -> usize {
        self.data.len()
    }

    /// Bytes this slab's own vectors hold (capacity, not length), for the
    /// memory census.
    pub(crate) fn heap_bytes(&self) -> usize {
        self.data.capacity() * std::mem::size_of::<T>()
            + self.holes.capacity() * 8
            + (self.dead.capacity() + self.pages.capacity()) * 4
    }
}

impl<T: Clone> Slab<T> {
    #[inline]
    pub(crate) fn extend_from_slice(&mut self, xs: &[T]) {
        self.data.extend_from_slice(xs);
    }
}

impl<T> std::ops::IndexMut<usize> for Slab<T> {
    /// In-place update of a live slot.  The arena writes one field this way:
    /// a `Deferred` node's memo.
    #[inline]
    #[track_caller]
    fn index_mut(&mut self, i: usize) -> &mut T {
        let p = self.phys(i);
        &mut self.data[p]
    }
}

impl<T> Index<usize> for Slab<T> {
    type Output = T;
    #[inline]
    #[track_caller]
    fn index(&self, i: usize) -> &T {
        &self.data[self.phys(i)]
    }
}

impl<T> Index<Range<usize>> for Slab<T> {
    type Output = [T];
    #[inline]
    #[track_caller]
    fn index(&self, r: Range<usize>) -> &[T] {
        if r.start == r.end {
            return &[];
        }
        let p = self.phys(r.start);
        &self.data[p..p + (r.end - r.start)]
    }
}

#[cfg(test)]
mod tests {
    use super::Slab;

    #[test]
    fn reclaim_keeps_indices_and_frees_storage() {
        let mut s: Slab<u32> = Slab::default();
        for i in 0..10 {
            s.push(i);
        }
        s.reclaim(4);
        assert_eq!(s.len(), 10);
        assert_eq!(s.live(), 4);
        s.push(100);
        assert_eq!(s[10], 100);
        assert_eq!(s[3], 3);
        s.push(101);
        s.reclaim(10);
        s.push(7);
        assert_eq!(s[12], 7);
        assert_eq!(s[2], 2);
        assert_eq!(s.live(), 5);
        assert_eq!(&s[1..3], &[1, 2]);
    }

    #[test]
    fn nested_holes() {
        let mut s: Slab<u32> = Slab::default();
        for i in 0..5 {
            s.push(i);
        }
        // a live node at 5, then a hole 6..8, a live node at 8, hole 9..10
        s.push(5);
        s.push(6);
        s.push(7);
        s.reclaim(6);
        s.push(8);
        s.push(9);
        s.reclaim(9);
        assert_eq!(s[5], 5);
        assert_eq!(s[8], 8);
        s.push(10);
        assert_eq!(s[10], 10);
        s.truncate(11);
        assert_eq!(s.len(), 11);
        // an outer reclaim swallows both holes
        s.reclaim(5);
        assert_eq!(s[4], 4);
        s.push(42);
        assert_eq!(s[11], 42);
        assert_eq!(s.live(), 6);
    }

    /// An outer reclamation at a mark that an inner one already merged into
    /// a lower hole, after a further inner hole: the shape that once
    /// truncated live storage below the hole.
    #[test]
    fn outer_mark_at_merged_hole_end() {
        let mut s: Slab<u32> = Slab::default();
        for i in 0..173 {
            s.push(i);
        }
        s.reclaim(140); // hole 140..173
        for i in 173..191 {
            s.push(i);
        }
        s.reclaim(183); // hole 183..191
        s.reclaim(173); // merges into 140..191
        assert_eq!(s.len(), 191);
        assert_eq!(s.live(), 140);
        assert_eq!(s[139], 139);
        s.push(7);
        assert_eq!(s[191], 7);
        assert_eq!(s.len(), 192);
    }

    /// Many holes across many pages: every live index reads back its own
    /// value through the page table, and every dead one panics.
    #[test]
    fn page_table_agrees_with_the_hole_list() {
        let mut s: Slab<u32> = Slab::default();
        let mut live: Vec<bool> = Vec::new();
        let mut x: u32 = 12345;
        for round in 0..200 {
            let keep = (x % 3000) as usize + 1;
            for _ in 0..keep {
                let i = s.len();
                s.push(i as u32);
                live.push(true);
            }
            let m = s.len();
            x = x.wrapping_mul(1103515245).wrapping_add(12345);
            let junk = (x % 5000) as usize + 1;
            for _ in 0..junk {
                let i = s.len();
                s.push(i as u32);
                live.push(true);
            }
            s.reclaim(m);
            for l in live.iter_mut().skip(m) {
                *l = false;
            }
            if round % 50 == 49 {
                // an outer reclamation swallowing several inner ones
                let m2 = m.saturating_sub(4000);
                s.reclaim(m2);
                for l in live.iter_mut().skip(m2) {
                    *l = false;
                }
            }
        }
        for (i, l) in live.iter().enumerate() {
            if *l {
                assert_eq!(s[i], i as u32);
            } else {
                assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| s[i])).is_err());
            }
        }
    }

    /// A local hole (the reduction collector's) does not stop a truncation
    /// below it, and the truncation re-uses its indices; a protected one does.
    #[test]
    fn truncate_goes_through_local_holes_only() {
        let mut s: Slab<u32> = Slab::default();
        for i in 0..10 {
            s.push(i);
        }
        s.reclaim_local(4); // hole 4..10
        s.push(10);
        s.push(11);
        assert_eq!(s.live_since(0), 6);
        assert_eq!(s.live_since(4), 2);
        assert_eq!(s.live_since(10), 2);
        assert_eq!(s.live_floor(4), 10);
        assert!(s.in_hole(7) && !s.in_hole(10) && !s.in_hole(3));
        // Into the hole: it is cut back, the survivors above go.
        s.truncate(6);
        assert_eq!(s.len(), 6);
        assert_eq!(s.live(), 4);
        s.push(60);
        assert_eq!(s[6], 60);
        assert_eq!(s[3], 3);
        // Below it: gone entirely, indices re-used.
        s.truncate(2);
        assert_eq!(s.len(), 2);
        s.push(20);
        assert_eq!(s[2], 20);
        assert!(!s.in_hole(4));

        let mut p: Slab<u32> = Slab::default();
        for i in 0..10 {
            p.push(i);
        }
        p.reclaim(4);
        p.push(10);
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut q = p.clone();
            q.truncate(2)
        }))
        .is_err());
        p.truncate(10);
        assert_eq!(p.len(), 10);
        assert_eq!(p[3], 3);
    }

    /// Local holes and protected holes interleaved, truncated back step by
    /// step: every live index reads its own value throughout.
    #[test]
    fn truncating_through_many_local_holes_keeps_the_page_table_right() {
        let mut s: Slab<u32> = Slab::default();
        let mut marks = Vec::new();
        for round in 0..300u32 {
            marks.push(s.len());
            for _ in 0..(round * 37 % 2500 + 1) {
                let i = s.len() as u32;
                s.push(i);
            }
            if round % 3 == 0 {
                let m = marks[marks.len() - 1];
                s.reclaim_local(m + (s.len() - m) / 2);
            }
        }
        while let Some(m) = marks.pop() {
            s.truncate(m);
            assert_eq!(s.len(), m);
            for i in (0..m).step_by(97) {
                if !s.in_hole(i) {
                    assert_eq!(s[i], i as u32);
                }
            }
        }
    }

    #[test]
    #[should_panic(expected = "read of reclaimed scratch slot")]
    fn reading_a_hole_panics() {
        let mut s: Slab<u32> = Slab::default();
        for i in 0..5 {
            s.push(i);
        }
        s.reclaim(2);
        s.push(9);
        let _ = s[3];
    }
}

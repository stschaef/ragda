//! Half-open integer ranges, and sorted, non-overlapping sequences of them.
//!
//! Mirrors `Agda.Utils.Range`. **Not** the same type as
//! `agda_syntax::position::Range` (a richer, source-position-tracking type
//! in a different crate) — this is the plain `{from, to} :: Int` interval
//! type the Haskell module of the same (unqualified) name defines, used for
//! tracking contiguous integer position ranges (e.g. for syntax
//! highlighting spans).
//!
//! # Deviation from the Haskell original
//!
//! - Haskell's `Int` becomes `i64` here (matching the choice made in
//!   `int_set.rs` for the same reason: generous headroom, no consumer needs
//!   more).
//! - Haskell's `newtype Ranges = Ranges [Range]` performs **no** validation
//!   at construction — `rangesInvariant` is a separate predicate a caller
//!   may or may not remember to check. We instead make the non-overlapping,
//!   non-touching, sorted invariant structural: [`Ranges::from_vec`] is the
//!   only public constructor and returns `None` on a malformed input,
//!   following this crate's [`crate::list1::List1`]/[`crate::set1::Set1`]
//!   pattern. [`Ranges::invariant`] is kept too (as a `pub fn`, usable from
//!   tests or by anything reconstructing a `Ranges` from parts) so the
//!   predicate itself is still directly testable, per `PORTING.md`'s "port
//!   the invariants, not just the types" rule. As a modest strengthening
//!   over the Haskell source (which only checks *consecutive pairs* via
//!   `rangesInvariant`), our `invariant`/`from_vec` also reject a `Ranges`
//!   containing an individually malformed `Range` (`from > to`) — Haskell
//!   never checks this here, but nothing should ever want a `Ranges` holding
//!   a self-contradictory element, and checking it costs nothing extra
//!   while we are already walking the list.
//! - `Agda.Utils.List.mergeStrictlyOrderedBy`, the helper `overlappings`
//!   relies on, is not ported as a shared utility (per the task brief: it's
//!   mostly subsumed by `Iterator`/slice methods elsewhere in this port).
//!   Its merge logic is inlined directly into [`Ranges::overlappings`]
//!   instead, as a two-pointer walk.
//! - `rangeToPositions`/`rangesToPositions` return `impl Iterator<Item =
//!   i64>` rather than a materialised `Vec`: a range can cover an
//!   arbitrarily large span, and Rust's `Range<i64>` is already a lazy
//!   iterator, so building a `Vec` up front would be pure waste for any
//!   caller that only wants to scan the positions once.
//! - The `NFData` instance is not ported: nothing in this port needs a
//!   `deepseq`-style forced-evaluation hook (see `PORTING.md` and the
//!   `null.rs` deviation note for the broader reasoning against
//!   laziness-driven modules).

use crate::null::Null;

/// A half-open integer interval `[from, to)`. Invariant: `from <= to`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Range {
    pub from: i64,
    pub to: i64,
}

impl Range {
    pub fn new(from: i64, to: i64) -> Self {
        Range { from, to }
    }

    /// The `Range` invariant: `from <= to`.
    pub fn invariant(&self) -> bool {
        self.from <= self.to
    }

    /// `True` iff the two ranges overlap. Assumes both are well-formed.
    pub fn overlapping(&self, other: &Range) -> bool {
        !self.is_left_of(other) && !other.is_left_of(self)
    }

    fn is_left_of(&self, other: &Range) -> bool {
        self.to <= other.from
    }

    /// The positions covered by this range: `from, from+1, ..., to-1`.
    pub fn to_positions(&self) -> impl Iterator<Item = i64> {
        self.from..self.to
    }
}

impl Null for Range {
    fn is_null(&self) -> bool {
        self.to <= self.from
    }
}

/// Zero or more consecutive, separated (non-touching), sorted [`Range`]s.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Ranges {
    inner: Vec<Range>,
}

impl Ranges {
    /// Promote a `Vec<Range>`, failing if it violates [`Ranges::invariant`]
    /// (not sorted, overlapping/touching neighbours, or an individually
    /// malformed `Range` — see the module deviation note).
    pub fn from_vec(inner: Vec<Range>) -> Option<Self> {
        let r = Ranges { inner };
        if r.invariant() {
            Some(r)
        } else {
            None
        }
    }

    /// Build without checking the invariant. Only used internally, by
    /// algorithms below whose output is exercised by the invariant-checking
    /// tests at the bottom of this file.
    fn from_vec_unchecked(inner: Vec<Range>) -> Self {
        Ranges { inner }
    }

    /// The `Ranges` invariant: every element individually satisfies
    /// [`Range::invariant`], and consecutive ranges neither overlap nor
    /// touch (`to` of one is strictly less than `from` of the next).
    pub fn invariant(&self) -> bool {
        self.inner.iter().all(Range::invariant)
            && self.inner.windows(2).all(|w| w[0].to < w[1].from)
    }

    pub fn as_slice(&self) -> &[Range] {
        &self.inner
    }

    pub fn into_vec(self) -> Vec<Range> {
        self.inner
    }

    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// The positions covered by any of these ranges, in order.
    pub fn to_positions(&self) -> impl Iterator<Item = i64> + '_ {
        self.inner.iter().flat_map(Range::to_positions)
    }

    /// `True` iff any range in `self` overlaps any range in `other`.
    /// Equivalent to (but linear-time rather than quadratic, since both
    /// sides are assumed sorted and non-overlapping internally):
    /// `self.as_slice().iter().any(|r| other.as_slice().iter().any(|s| r.overlapping(s)))`.
    pub fn overlappings(&self, other: &Ranges) -> bool {
        let (mut xs, mut ys) = (self.inner.iter(), other.inner.iter());
        let mut x = xs.next();
        let mut y = ys.next();
        loop {
            match (x, y) {
                (Some(rx), Some(ry)) => {
                    if rx.is_left_of(ry) {
                        x = xs.next();
                    } else if ry.is_left_of(rx) {
                        y = ys.next();
                    } else {
                        return true;
                    }
                }
                _ => return false,
            }
        }
    }

    /// `xs.minus(ys)` computes the difference between `xs` and `ys`: the
    /// result contains those positions present in `xs` but not in `ys`.
    /// Linear in the lengths of the input ranges.
    pub fn minus(&self, other: &Ranges) -> Ranges {
        let xs = &self.inner;
        let ys = &other.inner;
        let mut result = Vec::new();
        let mut i = 0;
        let mut j = 0;
        let mut cur = xs.first().copied();
        if cur.is_some() {
            i = 1;
        }
        while let Some(x) = cur {
            if j >= ys.len() {
                // m xs [] = xs
                result.push(x);
                result.extend_from_slice(&xs[i..]);
                break;
            }
            let y = ys[j];
            if y.is_null() {
                j += 1;
                continue;
            }
            if x.to < y.from {
                result.push(x);
                cur = xs.get(i).copied();
                if cur.is_some() {
                    i += 1;
                }
            } else if y.to < x.from {
                j += 1;
            } else if x.from < y.from {
                result.push(Range::new(x.from, y.from));
                cur = Some(Range::new(y.from, x.to));
            } else if y.to < x.to {
                cur = Some(Range::new(y.to, x.to));
                j += 1;
            } else {
                // y covers x entirely: drop x, keep y.
                cur = xs.get(i).copied();
                if cur.is_some() {
                    i += 1;
                }
            }
        }
        Ranges::from_vec_unchecked(result)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rs(pairs: &[(i64, i64)]) -> Ranges {
        Ranges::from_vec(pairs.iter().map(|&(f, t)| Range::new(f, t)).collect())
            .expect("test fixture must satisfy the Ranges invariant")
    }

    #[test]
    fn range_invariant() {
        assert!(Range::new(1, 5).invariant());
        assert!(Range::new(3, 3).invariant()); // empty range, still valid
        assert!(!Range::new(5, 1).invariant());
    }

    #[test]
    fn range_is_null_iff_empty() {
        assert!(Range::new(3, 3).is_null());
        assert!(!Range::new(1, 5).is_null());
        assert!(Range::default().is_null());
    }

    #[test]
    fn ranges_from_vec_rejects_overlap_touch_and_disorder() {
        assert!(Ranges::from_vec(vec![Range::new(1, 5), Range::new(4, 8)]).is_none()); // overlap
        assert!(Ranges::from_vec(vec![Range::new(1, 5), Range::new(5, 8)]).is_none()); // touching
        assert!(Ranges::from_vec(vec![Range::new(5, 8), Range::new(1, 3)]).is_none()); // disorder
        assert!(Ranges::from_vec(vec![Range::new(5, 1)]).is_none()); // malformed element
        assert!(Ranges::from_vec(vec![Range::new(1, 3), Range::new(5, 8)]).is_some());
        assert!(Ranges::from_vec(vec![]).is_some());
    }

    #[test]
    fn range_overlapping() {
        assert!(Range::new(1, 5).overlapping(&Range::new(3, 8)));
        assert!(!Range::new(1, 5).overlapping(&Range::new(5, 8))); // touching, not overlapping
        assert!(!Range::new(1, 5).overlapping(&Range::new(8, 10)));
        assert!(Range::new(1, 10).overlapping(&Range::new(3, 5))); // fully inside
    }

    #[test]
    fn to_positions_expands_the_covered_integers() {
        assert_eq!(Range::new(3, 6).to_positions().collect::<Vec<_>>(), vec![3, 4, 5]);
        assert_eq!(Range::new(3, 3).to_positions().collect::<Vec<_>>(), Vec::<i64>::new());

        let r = rs(&[(1, 3), (5, 7)]);
        assert_eq!(r.to_positions().collect::<Vec<_>>(), vec![1, 2, 5, 6]);
    }

    #[test]
    fn overlappings_true_when_any_pair_overlaps() {
        assert!(rs(&[(1, 5)]).overlappings(&rs(&[(3, 8)])));
        assert!(!rs(&[(1, 5)]).overlappings(&rs(&[(5, 8)]))); // touching only
        assert!(!rs(&[(1, 5)]).overlappings(&rs(&[(8, 10)])));
        assert!(rs(&[(1, 3), (10, 20)]).overlappings(&rs(&[(15, 18)])));
        assert!(!rs(&[]).overlappings(&rs(&[(1, 5)])));
    }

    #[test]
    fn minus_fully_disjoint_ranges_is_unchanged() {
        let xs = rs(&[(1, 5), (10, 15)]);
        let ys = rs(&[(20, 25)]);
        assert_eq!(xs.minus(&ys), xs);
    }

    #[test]
    fn minus_one_range_fully_inside_another() {
        // [1, 10) minus [3, 6) = [1,3) u [6,10)
        let xs = rs(&[(1, 10)]);
        let ys = rs(&[(3, 6)]);
        let d = xs.minus(&ys);
        assert!(d.invariant());
        assert_eq!(d.as_slice(), &[Range::new(1, 3), Range::new(6, 10)]);
    }

    #[test]
    fn minus_partial_overlap_on_each_side() {
        // overlap on the left: [1, 5) minus [3, 8) = [1, 3)
        let d1 = rs(&[(1, 5)]).minus(&rs(&[(3, 8)]));
        assert!(d1.invariant());
        assert_eq!(d1.as_slice(), &[Range::new(1, 3)]);

        // overlap on the right: [3, 8) minus [1, 5) = [5, 8)
        let d2 = rs(&[(3, 8)]).minus(&rs(&[(1, 5)]));
        assert!(d2.invariant());
        assert_eq!(d2.as_slice(), &[Range::new(5, 8)]);
    }

    #[test]
    fn minus_y_fully_covers_x() {
        let d = rs(&[(3, 5)]).minus(&rs(&[(1, 10)]));
        assert!(d.invariant());
        assert!(d.as_slice().is_empty());
    }

    #[test]
    fn minus_empty_ranges_on_either_side() {
        let xs = rs(&[(1, 5)]);
        let empty = rs(&[]);
        assert_eq!(xs.minus(&empty), xs);
        assert_eq!(empty.minus(&xs), empty);
        assert_eq!(empty.minus(&empty), empty);
    }

    #[test]
    fn minus_multiple_ranges_on_both_sides() {
        // [0,10) u [20,30)  minus  [2,4) u [22,26)
        let xs = rs(&[(0, 10), (20, 30)]);
        let ys = rs(&[(2, 4), (22, 26)]);
        let d = xs.minus(&ys);
        assert!(d.invariant());
        assert_eq!(
            d.as_slice(),
            &[
                Range::new(0, 2),
                Range::new(4, 10),
                Range::new(20, 22),
                Range::new(26, 30),
            ]
        );
    }
}

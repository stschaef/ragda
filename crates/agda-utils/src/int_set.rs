//! Possibly-infinite sets of integers, with finitely many consecutive
//! segments. Used for checking guard coverage of integer/nat pattern
//! matches in the treeless compiler.
//!
//! Mirrors `Agda.Utils.IntSet.Infinite`. Import as `int_set::IntSet` (not
//! re-exported bare from `agda_utils`, since the name would collide).
//!
//! The representation is a recursive enum, matching the Haskell exactly:
//!
//! ```text
//! IntSet = All | Some (Set Integer) | Below Integer IntSet | Above Integer IntSet
//! ```
//!
//! `Below lo r` means "everything `< lo`, plus whatever `r` says about
//! `>= lo`"; `Above hi r` means "everything `>= hi`, plus whatever `r` says
//! about `< hi`". The Haskell-documented invariants (checked by
//! [`IntSet::invariant`]) are:
//!   - `All` is never the argument to `Below`/`Above`.
//!   - At most one `Below` and at most one `Above` occur (nesting depth is
//!     bounded).
//!   - Nested `Below lo (Below lo' ...)` cannot occur (same for `Above`).
//!   - If `Below lo` wraps `Above hi`, then `lo < hi`.
//!   - The finite part (`Some xs`) reachable under a `Below lo` holds only
//!     elements `> lo`; under an `Above hi`, only elements `< hi - 1`.
//!
//! # Deviation from the Haskell original
//!
//! - Haskell's `Integer` is arbitrary precision; we use `i64`. Nothing in
//!   Agda's actual integer/nat literals needs more range than that in
//!   practice, and every element here ultimately comes from a source-level
//!   literal pattern.
//! - `Below`/`Above` box their recursive `IntSet` payload (`Box<IntSet>`),
//!   since Rust enums must be finite-sized; this changes nothing
//!   observable, it just puts the recursive case behind a pointer the way
//!   GHC already does implicitly (every Haskell constructor field is a
//!   pointer to a possibly-thunked value).
//! - `Eq` is ported as a free-standing method (`IntSet::norm`-based,
//!   matching the Haskell `instance Eq IntSet` exactly) since a "canonical
//!   form" comparison, not structural equality, is what the invariant
//!   promises; `#[derive(PartialEq)]` would be wrong here (e.g. `Below 5
//!   (Some {})` and a hypothetical non-canonical
//!   `Below 5 (Below 5 (Some {}))` should compare equal, and do not have
//!   equal derived structure). We implement `PartialEq`/`Eq` by hand instead
//!   of deriving them.
//! - The `Semigroup`/`Monoid` instance (`<>`/`mempty`) is ported as
//!   [`IntSet::union`]/[`IntSet::empty`] rather than operator overloads,
//!   since it is needed internally by [`IntSet::difference`] (the `All`
//!   case of `subtractSome` unions three pieces together) even though the
//!   task's public surface only asks for `difference`; it is a genuine,
//!   useful set operation in its own right so it stays `pub`.
//! - Functions are written to consume their `IntSet` arguments by value
//!   (`self`/`other: IntSet`, not `&IntSet`) rather than borrow, since
//!   Haskell's persistent, structure-sharing values have no direct
//!   equivalent without `Rc`; callers that need to keep a copy should
//!   `.clone()` first (`IntSet` derives `Clone`).

use std::collections::BTreeSet;

/// A possibly-infinite set of `i64`s with finitely many consecutive
/// segments. See the module documentation for the representation invariant.
#[derive(Clone, Debug)]
pub enum IntSet {
    All,
    Some(BTreeSet<i64>),
    /// exclusive: "everything below `lo`, plus..."
    Below(i64, Box<IntSet>),
    /// inclusive: "everything at or above `hi`, plus..."
    Above(i64, Box<IntSet>),
}

impl IntSet {
    /// No integers.
    pub fn empty() -> IntSet {
        IntSet::Some(BTreeSet::new())
    }

    /// All integers.
    pub fn full() -> IntSet {
        IntSet::All
    }

    /// All integers `< lo`.
    pub fn below(lo: i64) -> IntSet {
        IntSet::Below(lo, Box::new(IntSet::empty()))
    }

    /// All integers `>= hi`.
    pub fn above(hi: i64) -> IntSet {
        IntSet::Above(hi, Box::new(IntSet::empty()))
    }

    /// A single integer.
    pub fn singleton(x: i64) -> IntSet {
        IntSet::from_list([x])
    }

    /// From a finite collection of integers.
    pub fn from_list(xs: impl IntoIterator<Item = i64>) -> IntSet {
        IntSet::Some(xs.into_iter().collect())
    }

    /// Membership.
    pub fn member(&self, x: i64) -> bool {
        match self {
            IntSet::All => true,
            IntSet::Some(xs) => xs.contains(&x),
            IntSet::Below(lo, r) => x < *lo || r.member(x),
            IntSet::Above(hi, r) => x >= *hi || r.member(x),
        }
    }

    /// If finite, the list of elements.
    pub fn to_finite_list(&self) -> Option<Vec<i64>> {
        match self {
            IntSet::Some(xs) => Some(xs.iter().copied().collect()),
            IntSet::All | IntSet::Above(..) | IntSet::Below(..) => None,
        }
    }

    /// `<>`: union.
    pub fn union(self, other: IntSet) -> IntSet {
        match self {
            IntSet::Below(lo, r) => below_prime(lo, r.union(other)),
            IntSet::Above(hi, r) => above_prime(hi, r.union(other)),
            IntSet::Some(xs) => some_prime(xs, other),
            IntSet::All => IntSet::All,
        }
    }

    /// Set difference.
    pub fn difference(self, other: IntSet) -> IntSet {
        match other {
            IntSet::All => IntSet::empty(),
            IntSet::Some(xs) => subtract_some(self, xs),
            IntSet::Below(lo, r) => subtract_below(self, lo).difference(*r),
            IntSet::Above(hi, r) => subtract_above(self, hi).difference(*r),
        }
    }

    /// The representation invariant documented on the module. Exposed for
    /// tests (and for anything that builds an `IntSet` by hand instead of
    /// through the smart constructors above).
    pub fn invariant(&self) -> bool {
        match self {
            IntSet::All | IntSet::Some(_) => true,
            IntSet::Below(lo, ys) => ys.invariant() && inv_below(*lo, ys),
            IntSet::Above(hi, ys) => ys.invariant() && inv_above(*hi, ys),
        }
    }

    /// Haskell's `norm`: a canonical-ish form used only for equality.
    fn norm(&self) -> Option<(Option<i64>, Option<i64>, BTreeSet<i64>)> {
        match self {
            IntSet::All => None,
            IntSet::Some(xs) => Some((None, None, xs.clone())),
            IntSet::Below(lo, r) => {
                let (_, hi, xs) = r.norm()?;
                Some((Some(*lo), hi, xs))
            }
            IntSet::Above(hi, r) => {
                let (lo, _, xs) = r.norm()?;
                Some((lo, Some(*hi), xs))
            }
        }
    }
}

impl PartialEq for IntSet {
    fn eq(&self, other: &Self) -> bool {
        self.norm() == other.norm()
    }
}

impl Eq for IntSet {}

fn inv_below(lo: i64, r: &IntSet) -> bool {
    match r {
        IntSet::All => false,
        IntSet::Some(xs) => xs.iter().all(|&x| x > lo),
        IntSet::Below(..) => false,
        IntSet::Above(hi, r) => lo < *hi && inv_below(lo, r),
    }
}

fn inv_above(hi: i64, r: &IntSet) -> bool {
    match r {
        IntSet::All => false,
        IntSet::Some(xs) => xs.iter().all(|&x| x < hi - 1),
        IntSet::Above(..) => false,
        IntSet::Below(lo, r) => *lo < hi && inv_above(hi, r),
    }
}

fn below_prime(mut lo: i64, r: IntSet) -> IntSet {
    match r {
        IntSet::All => IntSet::All,
        IntSet::Some(mut xs) => {
            while xs.contains(&lo) {
                lo += 1;
            }
            let below_part = xs.split_off(&lo); // xs is now `< lo`, discarded
            IntSet::Below(lo, Box::new(IntSet::Some(below_part)))
        }
        IntSet::Below(lo2, r2) => {
            if lo2 >= lo {
                IntSet::Below(lo2, r2)
            } else {
                below_prime(lo, *r2)
            }
        }
        IntSet::Above(hi, r2) => {
            if hi <= lo {
                IntSet::All
            } else {
                IntSet::Above(hi, Box::new(below_prime(lo, *r2)))
            }
        }
    }
}

fn above_prime(mut hi: i64, r: IntSet) -> IntSet {
    match r {
        IntSet::All => IntSet::All,
        IntSet::Some(mut xs) => {
            while xs.contains(&(hi - 1)) {
                hi -= 1;
            }
            xs.split_off(&hi); // discard `>= hi`, xs is now `< hi`
            IntSet::Above(hi, Box::new(IntSet::Some(xs)))
        }
        IntSet::Above(hi2, r2) => {
            if hi2 <= hi {
                IntSet::Above(hi2, r2)
            } else {
                above_prime(hi, *r2)
            }
        }
        IntSet::Below(lo, r2) => {
            if hi <= lo {
                IntSet::All
            } else {
                IntSet::Below(lo, Box::new(above_prime(hi, *r2)))
            }
        }
    }
}

fn some_prime(xs: BTreeSet<i64>, r: IntSet) -> IntSet {
    if xs.is_empty() {
        return r;
    }
    match r {
        IntSet::Some(ys) => IntSet::Some(xs.union(&ys).copied().collect()),
        IntSet::All => IntSet::All,
        IntSet::Below(lo, r2) => {
            if xs.contains(&lo) {
                some_prime(xs, IntSet::Below(lo + 1, r2))
            } else {
                let filtered: BTreeSet<i64> = xs.into_iter().filter(|&x| x >= lo).collect();
                below_prime(lo, some_prime(filtered, *r2))
            }
        }
        IntSet::Above(hi, r2) => {
            if xs.contains(&(hi - 1)) {
                some_prime(xs, IntSet::Above(hi - 1, r2))
            } else {
                let filtered: BTreeSet<i64> = xs.into_iter().filter(|&x| x < hi).collect();
                above_prime(hi, some_prime(filtered, *r2))
            }
        }
    }
}

/// `{lo, lo+1, ..., hi_incl}`, or empty if `lo > hi_incl`.
fn range_set(lo: i64, hi_incl: i64) -> BTreeSet<i64> {
    if lo > hi_incl {
        BTreeSet::new()
    } else {
        (lo..=hi_incl).collect()
    }
}

fn subtract_some(r: IntSet, xs: BTreeSet<i64>) -> IntSet {
    if xs.is_empty() {
        return r;
    }
    match r {
        IntSet::All => {
            let lo = *xs.iter().next().expect("xs is non-empty");
            let hi = *xs.iter().next_back().expect("xs is non-empty") + 1;
            let remaining: BTreeSet<i64> = range_set(lo, hi - 1).difference(&xs).copied().collect();
            IntSet::below(lo).union(IntSet::above(hi)).union(IntSet::Some(remaining))
        }
        IntSet::Some(ys) => IntSet::Some(ys.difference(&xs).copied().collect()),
        IntSet::Below(lo, r2) => {
            let lo_prime = *xs.iter().next().expect("xs is non-empty");
            let seg = range_set(lo_prime, lo - 1);
            let inner = some_prime(seg, *r2);
            IntSet::Below(lo.min(lo_prime), Box::new(subtract_some(inner, xs)))
        }
        IntSet::Above(hi, r2) => {
            let hi_prime = *xs.iter().next_back().expect("xs is non-empty") + 1;
            let seg = range_set(hi, hi_prime - 1);
            let inner = some_prime(seg, *r2);
            IntSet::Above(hi.max(hi_prime), Box::new(subtract_some(inner, xs)))
        }
    }
}

fn subtract_below(r: IntSet, lo: i64) -> IntSet {
    match r {
        IntSet::All => IntSet::above(lo),
        IntSet::Below(lo2, r2) => {
            let seg = range_set(lo, lo2 - 1);
            some_prime(seg, subtract_below(*r2, lo))
        }
        IntSet::Above(hi, r2) => IntSet::Above(hi.max(lo), Box::new(subtract_below(*r2, lo))),
        IntSet::Some(xs) => IntSet::Some(xs.into_iter().filter(|&x| x >= lo).collect()),
    }
}

fn subtract_above(r: IntSet, hi: i64) -> IntSet {
    match r {
        IntSet::All => IntSet::below(hi),
        IntSet::Above(hi2, r2) => {
            let seg = range_set(hi2, hi - 1);
            some_prime(seg, subtract_above(*r2, hi))
        }
        IntSet::Below(lo, r2) => IntSet::Below(lo.min(hi), Box::new(subtract_above(*r2, hi))),
        IntSet::Some(xs) => IntSet::Some(xs.into_iter().filter(|&x| x < hi).collect()),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn s(xs: impl IntoIterator<Item = i64>) -> IntSet {
        IntSet::from_list(xs)
    }

    #[test]
    fn constructors_satisfy_the_invariant() {
        assert!(IntSet::empty().invariant());
        assert!(IntSet::full().invariant());
        assert!(IntSet::below(3).invariant());
        assert!(IntSet::above(3).invariant());
        assert!(IntSet::singleton(5).invariant());
        assert!(s([1, 2, 3]).invariant());
    }

    #[test]
    fn member_basic() {
        assert!(IntSet::full().member(0));
        assert!(IntSet::full().member(-1000));
        assert!(!IntSet::empty().member(0));
        assert!(IntSet::below(5).member(4));
        assert!(!IntSet::below(5).member(5));
        assert!(IntSet::above(5).member(5));
        assert!(!IntSet::above(5).member(4));
        assert!(s([1, 2, 3]).member(2));
        assert!(!s([1, 2, 3]).member(4));
    }

    #[test]
    fn to_finite_list_only_for_some() {
        assert_eq!(s([3, 1, 2]).to_finite_list(), Some(vec![1, 2, 3]));
        assert_eq!(IntSet::full().to_finite_list(), None);
        assert_eq!(IntSet::below(0).to_finite_list(), None);
        assert_eq!(IntSet::above(0).to_finite_list(), None);
    }

    #[test]
    fn eq_is_by_norm_not_structure() {
        // Below 0 wrapping an empty Some should equal a manually-nested,
        // non-canonical variant with the same meaning.
        let a = IntSet::below(0);
        let b = IntSet::Below(0, Box::new(IntSet::Below(10, Box::new(IntSet::empty()))));
        assert_eq!(a, b);
    }

    #[test]
    fn union_of_disjoint_finite_sets() {
        let u = s([1, 2]).union(s([3, 4]));
        assert!(u.invariant());
        assert_eq!(u.to_finite_list(), Some(vec![1, 2, 3, 4]));
    }

    #[test]
    fn union_with_full_is_full() {
        let u = IntSet::full().union(s([1, 2]));
        assert_eq!(u, IntSet::full());
    }

    #[test]
    fn union_below_and_above_can_become_full() {
        // everything < 5, unioned with everything >= 5, is everything.
        let u = IntSet::below(5).union(IntSet::above(5));
        assert!(u.invariant());
        assert_eq!(u, IntSet::full());
        for x in [-100, 0, 4, 5, 6, 1000] {
            assert!(u.member(x));
        }
    }

    #[test]
    fn difference_full_minus_full_is_empty() {
        let d = IntSet::full().difference(IntSet::full());
        assert!(d.invariant());
        assert_eq!(d, IntSet::empty());
    }

    #[test]
    fn difference_full_minus_finite() {
        // Z \ {0, 1, 2} still contains everything else.
        let d = IntSet::full().difference(s([0, 1, 2]));
        assert!(d.invariant());
        assert!(!d.member(0));
        assert!(!d.member(1));
        assert!(!d.member(2));
        assert!(d.member(-1));
        assert!(d.member(3));
        assert!(d.member(1_000_000));
    }

    #[test]
    fn difference_below_minus_finite() {
        // {x | x < 10} \ {5} still excludes 5 but keeps the rest.
        let d = IntSet::below(10).difference(s([5]));
        assert!(d.invariant());
        assert!(!d.member(5));
        assert!(d.member(4));
        assert!(d.member(6)); // 6 < 10 and 6 != 5, so still a member
        assert!(!d.member(10)); // out of range entirely
    }

    #[test]
    fn difference_above_minus_finite() {
        // {x | x >= 0} \ {0, 1} excludes 0 and 1 but keeps the rest.
        let d = IntSet::above(0).difference(s([0, 1]));
        assert!(d.invariant());
        assert!(!d.member(0));
        assert!(!d.member(1));
        assert!(d.member(2));
        assert!(!d.member(-1));
    }

    #[test]
    fn difference_finite_minus_finite() {
        let d = s([1, 2, 3, 4]).difference(s([2, 4]));
        assert!(d.invariant());
        assert_eq!(d.to_finite_list(), Some(vec![1, 3]));
    }

    #[test]
    fn difference_below_minus_below() {
        // {x | x < 10} \ {x | x < 5} == {5, 6, 7, 8, 9}
        let d = IntSet::below(10).difference(IntSet::below(5));
        assert!(d.invariant());
        assert_eq!(d.to_finite_list(), Some(vec![5, 6, 7, 8, 9]));
    }

    #[test]
    fn difference_above_minus_above() {
        // {x | x >= 0} \ {x | x >= 5} == {0, 1, 2, 3, 4}
        let d = IntSet::above(0).difference(IntSet::above(5));
        assert!(d.invariant());
        assert_eq!(d.to_finite_list(), Some(vec![0, 1, 2, 3, 4]));
    }
}

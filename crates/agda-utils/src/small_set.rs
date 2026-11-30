//! Small sets over a bounded element type, represented as a bitmask.
//!
//! Mirrors `Agda.Utils.SmallSet`. With the exception of `elems`/`to_list`
//! (which are `O(cardinality)`), every operation is `O(1)`.
//!
//! # Deviation from the Haskell original
//!
//! Haskell's `SmallSetElement` class is `(Bounded a, Ix a)`, and derives an
//! element's bit position from `Data.Ix.index (minBound, maxBound) a`. Rust
//! has neither `Bounded` nor `Ix`, so [`SmallSetElement`] instead asks
//! directly for what those two together provide here: a dense,
//! zero-based `to_index`/`from_index` pair and the element count
//! (`CARDINALITY`). Implementing it for a fieldless enum is typically one
//! line each way (`self as u32`, and a `match`).
//!
//! `total`/`complement` set/flip all 64 bits of the backing word, not just
//! the `CARDINALITY` bits a valid element can index into — this matches the
//! Haskell source exactly (`Bits.complement 0` there is also a full 64-bit
//! flip), and is harmless: every public operation only ever reads bits at
//! indices `< CARDINALITY`, so the unused high bits are simply along for
//! the ride, and `PartialEq`/`Eq` (derived from the raw word, like the
//! Haskell `deriving (Eq, ...)` on `theSmallSet`) stays consistent because
//! every operation treats the full word uniformly.
//!
//! `SmallSetElement` requires `CARDINALITY <= 64`; there is no `const`
//! mechanism in stable Rust to enforce this at the trait level for a
//! generic `SmallSet<T>`, so it is documented instead. Violating it does not
//! corrupt memory (this crate forbids `unsafe`): shifting `1u64` by an index
//! `>= 64` panics in debug builds ("attempt to shift left with overflow")
//! and is well-defined (if useless) in release builds.

use std::marker::PhantomData;

use crate::null::Null;

/// An element in a [`SmallSet`]. Must have at most 64 distinct values,
/// densely indexed `0..CARDINALITY`.
pub trait SmallSetElement: Copy {
    /// The number of distinct values. Must be `<= 64`.
    const CARDINALITY: u32;

    /// A dense, zero-based index for this value.
    fn to_index(self) -> u32;

    /// The inverse of [`SmallSetElement::to_index`].
    fn from_index(i: u32) -> Self;
}

/// A set of `T`s represented as a 64-bit mask. Mimics the interface of
/// `Data.Set`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct SmallSet<T> {
    bits: u64,
    _marker: PhantomData<fn() -> T>,
}

impl<T> SmallSet<T> {
    fn from_bits(bits: u64) -> Self {
        SmallSet {
            bits,
            _marker: PhantomData,
        }
    }

    /// Time O(1).
    pub fn is_empty(&self) -> bool {
        self.bits == 0
    }

    /// The empty set. Time O(1).
    pub fn empty() -> Self {
        Self::from_bits(0)
    }

    /// The full 64-bit mask (see the module deviation note: this sets every
    /// bit, not just the `CARDINALITY` valid ones — which is exactly what
    /// the Haskell source does too). Time O(1).
    pub fn total() -> Self {
        Self::from_bits(!0u64)
    }

    /// Time O(n).
    pub fn complement(&self) -> Self {
        Self::from_bits(!self.bits)
    }

    /// `(\\)`. Time O(1).
    pub fn difference(&self, other: &Self) -> Self {
        Self::from_bits(self.bits & !other.bits)
    }

    /// Time O(1).
    pub fn intersection(&self, other: &Self) -> Self {
        Self::from_bits(self.bits & other.bits)
    }

    /// Time O(n) (bit count, not element count -- O(1) on any real CPU).
    pub fn union(&self, other: &Self) -> Self {
        Self::from_bits(self.bits | other.bits)
    }
}

impl<T: SmallSetElement> SmallSet<T> {
    /// A singleton set. Time O(1).
    pub fn singleton(a: T) -> Self {
        Self::from_bits(1u64 << a.to_index())
    }

    /// Time O(1).
    pub fn member(&self, a: T) -> bool {
        (self.bits >> a.to_index()) & 1 != 0
    }

    /// `not . member`. Time O(1).
    pub fn not_member(&self, a: T) -> bool {
        !self.member(a)
    }

    /// Time O(1).
    pub fn insert(&self, a: T) -> Self {
        Self::from_bits(self.bits | (1u64 << a.to_index()))
    }

    /// Time O(1).
    pub fn delete(&self, a: T) -> Self {
        Self::from_bits(self.bits & !(1u64 << a.to_index()))
    }

    /// Time O(cardinality).
    pub fn elems(&self) -> Vec<T> {
        (0..T::CARDINALITY)
            .filter(|i| (self.bits >> i) & 1 != 0)
            .map(T::from_index)
            .collect()
    }

    /// Alias of [`SmallSet::elems`].
    pub fn to_list(&self) -> Vec<T> {
        self.elems()
    }

    /// Alias of [`SmallSet::elems`] (the index order is already ascending).
    pub fn to_asc_list(&self) -> Vec<T> {
        self.elems()
    }

    /// Time O(n).
    pub fn from_list(xs: impl IntoIterator<Item = T>) -> Self {
        xs.into_iter().fold(Self::empty(), |s, x| s.insert(x))
    }

    /// Alias of [`SmallSet::from_list`] (no ordering is assumed or exploited).
    pub fn from_asc_list(xs: impl IntoIterator<Item = T>) -> Self {
        Self::from_list(xs)
    }

    /// Alias of [`SmallSet::from_list`] (no ordering/distinctness is assumed
    /// or exploited).
    pub fn from_distinct_asc_list(xs: impl IntoIterator<Item = T>) -> Self {
        Self::from_list(xs)
    }
}

impl<T> Default for SmallSet<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> Null for SmallSet<T> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T> std::ops::Sub for SmallSet<T> {
    type Output = Self;
    /// `(\\)`.
    fn sub(self, rhs: Self) -> Self {
        self.difference(&rhs)
    }
}

impl<T> std::ops::BitOr for SmallSet<T> {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        self.union(&rhs)
    }
}

impl<T> std::ops::BitAnd for SmallSet<T> {
    type Output = Self;
    fn bitand(self, rhs: Self) -> Self {
        self.intersection(&rhs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    enum Fruit {
        Apple,
        Banana,
        Cherry,
        Date,
    }

    impl SmallSetElement for Fruit {
        const CARDINALITY: u32 = 4;

        fn to_index(self) -> u32 {
            self as u32
        }

        fn from_index(i: u32) -> Self {
            match i {
                0 => Fruit::Apple,
                1 => Fruit::Banana,
                2 => Fruit::Cherry,
                3 => Fruit::Date,
                _ => panic!("out of range"),
            }
        }
    }

    #[test]
    fn empty_and_total() {
        assert!(SmallSet::<Fruit>::empty().is_empty());
        assert!(!SmallSet::<Fruit>::total().is_empty());
        assert!(SmallSet::<Fruit>::total().member(Fruit::Apple));
        assert!(SmallSet::<Fruit>::total().member(Fruit::Date));
    }

    #[test]
    fn singleton_insert_delete_member() {
        let s = SmallSet::singleton(Fruit::Banana);
        assert!(s.member(Fruit::Banana));
        assert!(s.not_member(Fruit::Apple));

        let s2 = s.insert(Fruit::Apple);
        assert!(s2.member(Fruit::Apple));
        assert!(s2.member(Fruit::Banana));

        let s3 = s2.delete(Fruit::Banana);
        assert!(!s3.member(Fruit::Banana));
        assert!(s3.member(Fruit::Apple));
    }

    #[test]
    fn union_intersection_difference() {
        let a = SmallSet::from_list([Fruit::Apple, Fruit::Banana]);
        let b = SmallSet::from_list([Fruit::Banana, Fruit::Cherry]);

        assert_eq!(
            a.union(&b).elems(),
            vec![Fruit::Apple, Fruit::Banana, Fruit::Cherry]
        );
        assert_eq!(a.intersection(&b).elems(), vec![Fruit::Banana]);
        assert_eq!(a.difference(&b).elems(), vec![Fruit::Apple]);
        assert_eq!(a - b, SmallSet::from_list([Fruit::Apple]));
    }

    #[test]
    fn complement_flips_membership_within_cardinality() {
        let a = SmallSet::from_list([Fruit::Apple]);
        let c = a.complement();
        assert!(!c.member(Fruit::Apple));
        assert!(c.member(Fruit::Banana));
        assert!(c.member(Fruit::Cherry));
        assert!(c.member(Fruit::Date));
    }

    #[test]
    fn from_list_to_list_round_trip() {
        let xs = [Fruit::Date, Fruit::Apple, Fruit::Cherry];
        let s = SmallSet::from_list(xs);
        assert_eq!(s.to_list(), vec![Fruit::Apple, Fruit::Cherry, Fruit::Date]);
    }

    #[test]
    fn is_null_matches_is_empty() {
        assert!(SmallSet::<Fruit>::empty().is_null());
        assert!(!SmallSet::from_list([Fruit::Apple]).is_null());
    }

    #[test]
    fn operators_match_named_methods() {
        let a = SmallSet::from_list([Fruit::Apple, Fruit::Banana]);
        let b = SmallSet::from_list([Fruit::Banana]);
        assert_eq!(a | b, a.union(&b));
        assert_eq!(a & b, a.intersection(&b));
    }
}

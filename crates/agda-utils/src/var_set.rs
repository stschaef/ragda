//! Mirrors `Agda.Utils.VarSet`.
//!
//! A set of de Bruijn indices (or levels), used throughout the free-variable
//! analysis in the type checker. This is one of the hottest data structures
//! in the whole codebase: every term traversal that computes free variables
//! builds and combines these sets, and a typical set is tiny (upstream's own
//! measurements, reproduced in its module haddock, found that essentially
//! every `VarSet` observed across three large developments — 1lab, cubical,
//! agda-stdlib — fit in a single machine word; agda-stdlib was the only one
//! with any that didn't, at a rate of about 1 in 18,000).
//!
//! # Deviation from the Haskell original
//!
//! Upstream's `VarSet` is a two-constructor GHC-primop type: `VS# Word#` for
//! sets whose max element is `< 64` (the overwhelmingly common case, stored
//! unboxed inline behind a tagged pointer) and `VB# ByteArray#` for the rare
//! larger ones (an arbitrary-precision bignum used as a growable bit vector).
//! Its whole design is built around avoiding `Data.IntSet` — a balanced tree
//! of `Word`s designed for values spread across the full `Int` range — when
//! the values in play are small, dense, and usually fewer than 64.
//!
//! We have no GHC primops (and no `unsafe`, which this crate forbids: see
//! `PORTING.md`), so we port the *design*, not the mechanism, using safe
//! Rust's closest equivalent:
//!
//! * a set is stored as a little-endian sequence of `u64` words (word `i`
//!   holds bits `[64*i, 64*i+64)`), canonicalised so the highest word (if
//!   there is more than one) is always non-zero — this is exactly upstream's
//!   `VB#` invariant, restated for a `Vec` of words instead of a `BigNat`;
//! * the words live in a [`SmallVec<[u64; 1]>`](smallvec::SmallVec) rather
//!   than a plain `Vec<u64>`. `SmallVec` with inline capacity 1 stores a
//!   single word directly, with no heap allocation, and only spills to the
//!   heap once a second word is needed — this is upstream's `VS#`/`VB#` split
//!   made structural rather than a hand-rolled tagged union: the "small" case
//!   is `size_of::<VarSet>()` (three words: length, capacity-or-inline-flag,
//!   and the one inline `u64`) with zero allocations, and the "big" case pays
//!   one allocation exactly where upstream's `ByteArray#` would.
//!
//! What is *not* preserved: upstream hand-tunes constructor order and marks
//! several functions `NOINLINE` to keep the single-word fast path branch-free
//! and free of allocation even in the cold-path code; we rely on the
//! optimiser and on `SmallVec`'s own fast path instead of doing that by hand,
//! since we have no primops to tune in the first place. The *asymptotic*
//! behaviour (O(1) small-set ops, one allocation on overflow, no allocation
//! for the union/intersection/etc. of two small sets) is the same.
//!
//! Upstream indices are `Int` (so, in principle, could be negative — never
//! used that way here); we use `usize`, since a de Bruijn index or level is
//! never negative and `usize` is what indexes a `Vec` elsewhere in this
//! crate.

use smallvec::{smallvec, SmallVec};
use std::cmp::Ordering as CmpOrdering;
use std::fmt;
use std::ops::{BitAnd, BitOr, Sub};

/// A set of de Bruijn indices/levels, represented as a bitset.
///
/// # Invariant
/// `words` is never empty, and if `words.len() > 1` its last element is
/// non-zero (no trailing all-zero high words). Every constructor and mutator
/// in this module maintains this; see the private `canonicalize` helper
/// below.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct VarSet {
    words: SmallVec<[u64; 1]>,
}

const BITS: usize = u64::BITS as usize;

impl VarSet {
    /// The empty variable set. No allocation.
    #[inline]
    pub fn new() -> Self {
        VarSet {
            words: smallvec![0],
        }
    }

    /// A variable set containing only `i`. No allocation if `i < 64`.
    pub fn singleton(i: usize) -> Self {
        let mut s = Self::new();
        s.insert(i);
        s
    }

    /// Build a variable set from an iterator of indices, in any order.
    pub fn from_list(is: impl IntoIterator<Item = usize>) -> Self {
        let mut s = Self::new();
        for i in is {
            s.insert(i);
        }
        s
    }

    /// Build a variable set from indices known to be sorted in descending
    /// order.
    ///
    /// Upstream exploits the descending order for a faster single-word fast
    /// path; our `insert` is already O(1) regardless of order (there is no
    /// per-call bounds re-check to amortise the way upstream's unboxed
    /// primop version does), so this is exactly [`VarSet::from_list`] under
    /// the hood. The precondition is accepted, for API parity, but unchecked
    /// and unused.
    pub fn from_desc_list(is: impl IntoIterator<Item = usize>) -> Self {
        Self::from_list(is)
    }

    /// The variable set `{0, 1, ..., n-1}`.
    pub fn full(n: usize) -> Self {
        if n == 0 {
            return Self::new();
        }
        let word_count = n.div_ceil(BITS);
        let mut words: SmallVec<[u64; 1]> = smallvec![0; word_count];
        for w in words.iter_mut().take(word_count - 1) {
            *w = u64::MAX;
        }
        let rem = n - (word_count - 1) * BITS;
        words[word_count - 1] = if rem == BITS {
            u64::MAX
        } else {
            (1u64 << rem) - 1
        };
        VarSet { words }
    }

    /// The variable set `{lo+1, ..., hi-1}`.
    pub fn range(lo: usize, hi: usize) -> Self {
        Self::full(hi).difference(&Self::full(lo + 1))
    }

    /// Insert `i`. Allocates only the first time an index `>= 64` is
    /// inserted.
    pub fn insert(&mut self, i: usize) {
        let word = i / BITS;
        let bit = i % BITS;
        if word >= self.words.len() {
            self.words.resize(word + 1, 0);
        }
        self.words[word] |= 1u64 << bit;
    }

    /// Insert every index in `is`.
    pub fn inserts(&mut self, is: impl IntoIterator<Item = usize>) {
        for i in is {
            self.insert(i);
        }
    }

    /// Remove `i`, if present.
    pub fn delete(&mut self, i: usize) {
        let word = i / BITS;
        let bit = i % BITS;
        if word < self.words.len() {
            self.words[word] &= !(1u64 << bit);
            if word == self.words.len() - 1 {
                self.canonicalize();
            }
        }
    }

    /// Drop trailing all-zero high words, restoring the invariant after an
    /// operation (`delete`, `intersection`, `difference`, `strengthen`) that
    /// might have zeroed out the top word(s).
    fn canonicalize(&mut self) {
        while self.words.len() > 1 && *self.words.last().unwrap() == 0 {
            self.words.pop();
        }
    }

    /// Is this the empty set?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.words.iter().all(|&w| w == 0)
    }

    /// Is `i` a member of this set?
    #[inline]
    pub fn member(&self, i: usize) -> bool {
        let word = i / BITS;
        let bit = i % BITS;
        word < self.words.len() && (self.words[word] >> bit) & 1 != 0
    }

    /// The smallest member, if any.
    pub fn lookup_min(&self) -> Option<usize> {
        self.words
            .iter()
            .enumerate()
            .find(|(_, &w)| w != 0)
            .map(|(idx, &w)| idx * BITS + w.trailing_zeros() as usize)
    }

    /// The largest member, if any.
    pub fn lookup_max(&self) -> Option<usize> {
        let idx = self.words.len() - 1;
        let w = self.words[idx];
        if w == 0 {
            None
        } else {
            Some(idx * BITS + (BITS - 1 - w.leading_zeros() as usize))
        }
    }

    /// The number of members.
    pub fn len(&self) -> usize {
        self.words.iter().map(|w| w.count_ones() as usize).sum()
    }

    /// Are `self` and `other` disjoint?
    pub fn disjoint(&self, other: &VarSet) -> bool {
        self.words
            .iter()
            .zip(other.words.iter())
            .all(|(a, b)| a & b == 0)
    }

    /// Is `self` a subset of `other`?
    pub fn is_subset_of(&self, other: &VarSet) -> bool {
        self.words.iter().enumerate().all(|(i, &w)| {
            let ow = other.words.get(i).copied().unwrap_or(0);
            w & ow == w
        })
    }

    /// Do all members of `self` fall in the range `(lo, hi)` (i.e. `lo <
    /// x < hi`)?
    pub fn in_range(&self, lo: usize, hi: usize) -> bool {
        self.is_subset_of(&Self::range(lo, hi))
    }

    /// The union of `self` and `other`.
    pub fn union(&self, other: &VarSet) -> VarSet {
        let (longer, shorter) = if self.words.len() >= other.words.len() {
            (self, other)
        } else {
            (other, self)
        };
        let mut words = longer.words.clone();
        for (i, &w) in shorter.words.iter().enumerate() {
            words[i] |= w;
        }
        // No trim needed: `longer`'s top word was already non-zero, and
        // OR-ing in extra bits cannot zero it out.
        VarSet { words }
    }

    /// The union of a collection of variable sets.
    pub fn unions<'a>(sets: impl IntoIterator<Item = &'a VarSet>) -> VarSet {
        sets.into_iter().fold(VarSet::new(), |acc, s| acc.union(s))
    }

    /// The intersection of `self` and `other`.
    pub fn intersection(&self, other: &VarSet) -> VarSet {
        let n = self.words.len().min(other.words.len());
        let words: SmallVec<[u64; 1]> = (0..n).map(|i| self.words[i] & other.words[i]).collect();
        let mut result = VarSet { words };
        result.canonicalize();
        result
    }

    /// The set difference `self \ other`.
    pub fn difference(&self, other: &VarSet) -> VarSet {
        let mut words = self.words.clone();
        for (i, w) in words.iter_mut().enumerate() {
            let ow = other.words.get(i).copied().unwrap_or(0);
            *w &= !ow;
        }
        let mut result = VarSet { words };
        result.canonicalize();
        result
    }

    /// The complement of `self` relative to `{0, ..., n-1}`.
    pub fn complement(&self, n: usize) -> VarSet {
        Self::full(n).difference(self)
    }

    /// Split into the members `< n` and the members `> n`, discarding `n`
    /// itself (matching upstream: this is *not* a partition of `self`).
    pub fn split(&self, n: usize) -> (VarSet, VarSet) {
        let lo = self.intersection(&Self::full(n));
        let hi = self.difference(&Self::full(n + 1));
        (lo, hi)
    }

    /// The members strictly less than `n`.
    pub fn filter_lt(&self, n: usize) -> VarSet {
        self.intersection(&Self::full(n))
    }

    /// The members less than or equal to `n`.
    pub fn filter_le(&self, n: usize) -> VarSet {
        self.intersection(&Self::full(n + 1))
    }

    /// The members strictly greater than `n`.
    pub fn filter_gt(&self, n: usize) -> VarSet {
        self.difference(&Self::full(n + 1))
    }

    /// The members greater than or equal to `n`.
    pub fn filter_ge(&self, n: usize) -> VarSet {
        self.difference(&Self::full(n))
    }

    /// Iterate the members in increasing order. `O(1)` to create, no
    /// allocation.
    pub fn iter(&self) -> Iter<'_> {
        Iter {
            words: self.words.as_slice(),
            idx: 0,
            cur: self.words[0],
        }
    }

    /// The members, in descending order.
    pub fn to_desc_list(&self) -> Vec<usize> {
        let mut v: Vec<usize> = self.iter().collect();
        v.reverse();
        v
    }

    /// The members, in ascending order.
    pub fn to_asc_list(&self) -> Vec<usize> {
        self.iter().collect()
    }

    /// Remove the first `n` indices and shift every remaining index down by
    /// `n`. The de Bruijn "drop `n` binders" operation.
    pub fn strengthen(&self, n: usize) -> VarSet {
        let word_shift = n / BITS;
        let bit_shift = (n % BITS) as u32;
        if word_shift >= self.words.len() {
            return Self::new();
        }
        let src = &self.words[word_shift..];
        let mut words: SmallVec<[u64; 1]> = SmallVec::with_capacity(src.len());
        for i in 0..src.len() {
            let lo = src[i] >> bit_shift;
            let hi = if bit_shift == 0 {
                0
            } else {
                src.get(i + 1).copied().unwrap_or(0) << (BITS as u32 - bit_shift)
            };
            words.push(lo | hi);
        }
        let mut result = VarSet { words };
        result.canonicalize();
        result
    }

    /// Shift every index up by `n`. The de Bruijn "add `n` binders"
    /// operation.
    ///
    /// # Why the single-word fast path
    ///
    /// `raise` calls this on every substitution, so it is one of the hottest
    /// paths in the type checker, and the overwhelmingly common input is a
    /// single-word set (see the module docs). Sizing the result buffer at
    /// `len + word_shift + 1` unconditionally — as this used to — spills a
    /// one-word set past `SmallVec`'s inline capacity of 1 on *every* call,
    /// and `canonicalize` shrinking the length back down does not un-spill
    /// the (already heap-allocated) buffer. Upstream avoids this with the
    /// primop test `clz# w >= n`: if the word's high `n` bits are clear, the
    /// shift stays inside one word. That test is reproduced here as
    /// `w.leading_zeros() >= n`.
    pub fn weaken(&self, n: usize) -> VarSet {
        if n == 0 {
            return self.clone();
        }
        // One word in, one word out.
        if let [w] = self.words[..] {
            if w == 0 {
                // Weakening the empty set is the empty set, at any `n`.
                return Self::new();
            }
            if n < BITS && (w.leading_zeros() as usize) >= n {
                return VarSet {
                    words: smallvec![w << n],
                };
            }
        }
        let word_shift = n / BITS;
        let bit_shift = (n % BITS) as u32;
        // Only the *top* word's shifted-out high bits can need a word beyond
        // `len + word_shift`: for any lower word `i`, slot `i + word_shift +
        // 1` is already covered by word `i + 1`. So allocate the extra word
        // only when the top word really overflows into it — otherwise a
        // multi-word set would also over-allocate (and `canonicalize` would
        // again shrink the length without shrinking the buffer).
        let top_word = self.words[self.words.len() - 1];
        let top_overflows = bit_shift != 0 && top_word.leading_zeros() < bit_shift;
        let len = self.words.len() + word_shift + usize::from(top_overflows);
        let mut words: SmallVec<[u64; 1]> = smallvec![0; len];
        for (i, &w) in self.words.iter().enumerate() {
            if bit_shift == 0 {
                words[i + word_shift] |= w;
            } else {
                words[i + word_shift] |= w << bit_shift;
                if let Some(hi) = words.get_mut(i + word_shift + 1) {
                    *hi |= w >> (BITS as u32 - bit_shift);
                }
            }
        }
        let mut result = VarSet { words };
        result.canonicalize();
        result
    }

    /// Is this set stored entirely inline, with no heap allocation?
    ///
    /// Exposed for benchmarking/testing the design goal described in the
    /// module docs — not part of upstream's API (upstream's `VS#`/`VB#`
    /// split is observable only via `Show`/internals, never a public
    /// predicate).
    pub fn is_inline(&self) -> bool {
        !self.words.spilled()
    }
}

impl Default for VarSet {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for VarSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Matches upstream's `Show` instance: `fromList [...]`, ascending.
        write!(f, "fromList ")?;
        f.debug_list().entries(self.iter()).finish()
    }
}

impl FromIterator<usize> for VarSet {
    fn from_iter<I: IntoIterator<Item = usize>>(iter: I) -> Self {
        Self::from_list(iter)
    }
}

impl<'a> IntoIterator for &'a VarSet {
    type Item = usize;
    type IntoIter = Iter<'a>;
    fn into_iter(self) -> Iter<'a> {
        self.iter()
    }
}

/// An ascending iterator over the members of a [`VarSet`]. See
/// [`VarSet::iter`].
pub struct Iter<'a> {
    words: &'a [u64],
    idx: usize,
    cur: u64,
}

impl Iterator for Iter<'_> {
    type Item = usize;
    fn next(&mut self) -> Option<usize> {
        while self.cur == 0 {
            self.idx += 1;
            if self.idx >= self.words.len() {
                return None;
            }
            self.cur = self.words[self.idx];
        }
        let bit = self.cur.trailing_zeros() as usize;
        self.cur &= self.cur - 1; // clear the lowest set bit
        Some(self.idx * BITS + bit)
    }
}

impl BitOr for &VarSet {
    type Output = VarSet;
    fn bitor(self, rhs: &VarSet) -> VarSet {
        self.union(rhs)
    }
}

impl BitAnd for &VarSet {
    type Output = VarSet;
    fn bitand(self, rhs: &VarSet) -> VarSet {
        self.intersection(rhs)
    }
}

/// `self \ rhs`, matching upstream's `(\\)` operator.
impl Sub for &VarSet {
    type Output = VarSet;
    fn sub(self, rhs: &VarSet) -> VarSet {
        self.difference(rhs)
    }
}

/// Lexicographic order on the ascending-index representation; agrees with
/// `Ord IntSet` and is used for canonical ordering of variable sets in
/// collections (e.g. `BTreeMap<VarSet, _>`), not because upstream defines one
/// we must match bit-for-bit (upstream's `Ord VarSet` compares the two
/// possible representations tag-first, an implementation artefact of the
/// unboxed encoding that we have no reason to reproduce).
impl PartialOrd for VarSet {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}

impl Ord for VarSet {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        self.iter().cmp(other.iter())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_set_has_no_members() {
        let s = VarSet::new();
        assert!(s.is_empty());
        assert_eq!(s.len(), 0);
        assert_eq!(s.lookup_min(), None);
        assert_eq!(s.lookup_max(), None);
        assert!(s.is_inline());
    }

    #[test]
    fn singleton_and_member() {
        let s = VarSet::singleton(5);
        assert!(s.member(5));
        assert!(!s.member(4));
        assert!(!s.member(6));
        assert_eq!(s.len(), 1);
        assert!(s.is_inline());
    }

    #[test]
    fn insert_delete_round_trip() {
        let mut s = VarSet::new();
        for i in [0, 3, 63, 64, 128, 1000] {
            s.insert(i);
        }
        for i in [0, 3, 63, 64, 128, 1000] {
            assert!(s.member(i), "expected {i} to be a member");
        }
        assert_eq!(s.len(), 6);

        s.delete(1000);
        assert!(!s.member(1000));
        assert_eq!(s.len(), 5);
        // Deleting the last member of the top word should shrink storage
        // back down (canonicalisation), which we can observe via equality
        // with a set built without ever touching index 1000.
        let expected = VarSet::from_list([0, 3, 63, 64, 128]);
        assert_eq!(s, expected);
    }

    #[test]
    fn canonicalisation_makes_equal_sets_compare_equal() {
        let mut a = VarSet::new();
        a.insert(200);
        a.delete(200);
        assert_eq!(a, VarSet::new());
        assert_eq!(a.words.len(), 1);
    }

    #[test]
    fn full_contains_exactly_its_range() {
        for n in [0, 1, 63, 64, 65, 127, 128, 200] {
            let s = VarSet::full(n);
            assert_eq!(s.len(), n);
            for i in 0..n {
                assert!(s.member(i), "full({n}) should contain {i}");
            }
            assert!(!s.member(n), "full({n}) should not contain {n}");
        }
    }

    #[test]
    fn range_is_the_open_interval() {
        let s = VarSet::range(2, 6);
        assert_eq!(s.to_asc_list(), vec![3, 4, 5]);
    }

    #[test]
    fn union_intersection_difference() {
        let a = VarSet::from_list([1, 2, 3, 100]);
        let b = VarSet::from_list([2, 3, 4, 200]);

        assert_eq!(a.union(&b).to_asc_list(), vec![1, 2, 3, 4, 100, 200]);
        assert_eq!(a.intersection(&b).to_asc_list(), vec![2, 3]);
        assert_eq!(a.difference(&b).to_asc_list(), vec![1, 100]);
        assert_eq!((&a | &b).to_asc_list(), a.union(&b).to_asc_list());
        assert_eq!((&a & &b).to_asc_list(), a.intersection(&b).to_asc_list());
        assert_eq!((&a - &b).to_asc_list(), a.difference(&b).to_asc_list());
    }

    #[test]
    fn intersection_and_difference_canonicalise() {
        // `a`'s top word (containing 100) should be dropped once intersected
        // with something that shares nothing there.
        let a = VarSet::from_list([1, 100]);
        let b = VarSet::singleton(1);
        let i = a.intersection(&b);
        assert_eq!(i, VarSet::singleton(1));
        assert_eq!(i.words.len(), 1);

        let d = a.difference(&VarSet::singleton(100));
        assert_eq!(d, VarSet::singleton(1));
        assert_eq!(d.words.len(), 1);
    }

    #[test]
    fn disjoint_and_subset() {
        let a = VarSet::from_list([1, 2]);
        let b = VarSet::from_list([3, 4]);
        let c = VarSet::from_list([1, 2, 3]);
        assert!(a.disjoint(&b));
        assert!(!a.disjoint(&c));
        assert!(a.is_subset_of(&c));
        assert!(!c.is_subset_of(&a));
        assert!(VarSet::new().is_subset_of(&a)); // empty set is a subset of anything
    }

    #[test]
    fn unions_folds_a_collection() {
        let sets = [
            VarSet::singleton(1),
            VarSet::singleton(2),
            VarSet::singleton(200),
        ];
        let u = VarSet::unions(sets.iter());
        assert_eq!(u.to_asc_list(), vec![1, 2, 200]);
    }

    #[test]
    fn complement_and_in_range() {
        let a = VarSet::from_list([0, 2, 4]);
        let c = a.complement(5);
        assert_eq!(c.to_asc_list(), vec![1, 3]);
        assert!(VarSet::from_list([1, 2, 3]).in_range(0, 5));
        assert!(!VarSet::from_list([0, 1, 2]).in_range(0, 5));
    }

    #[test]
    fn split_and_filters() {
        let s = VarSet::from_list([1, 3, 5, 7]);
        let (lo, hi) = s.split(5);
        assert_eq!(lo.to_asc_list(), vec![1, 3]);
        assert_eq!(hi.to_asc_list(), vec![7]);

        assert_eq!(s.filter_lt(5).to_asc_list(), vec![1, 3]);
        assert_eq!(s.filter_le(5).to_asc_list(), vec![1, 3, 5]);
        assert_eq!(s.filter_gt(5).to_asc_list(), vec![7]);
        assert_eq!(s.filter_ge(5).to_asc_list(), vec![5, 7]);
    }

    #[test]
    fn min_and_max_across_a_word_boundary() {
        let s = VarSet::from_list([5, 63, 64, 65, 500]);
        assert_eq!(s.lookup_min(), Some(5));
        assert_eq!(s.lookup_max(), Some(500));
    }

    #[test]
    fn to_asc_and_desc_lists_agree() {
        let s = VarSet::from_list([9, 1, 70, 3, 0]);
        let asc = s.to_asc_list();
        let mut desc = s.to_desc_list();
        desc.reverse();
        assert_eq!(asc, desc);
        assert_eq!(asc, vec![0, 1, 3, 9, 70]);
    }

    /// Strengthening by `n` should agree, element-wise, with subtracting `n`
    /// from every member `>= n` and dropping the rest — checked against a
    /// direct (non-bitset) reference implementation.
    #[test]
    fn strengthen_matches_reference_shift() {
        let members = [0usize, 1, 5, 63, 64, 65, 127, 128, 200];
        for n in [0usize, 1, 5, 63, 64, 65, 100, 200, 300] {
            let s = VarSet::from_list(members);
            let expected: Vec<usize> = members
                .iter()
                .copied()
                .filter(|&i| i >= n)
                .map(|i| i - n)
                .collect();
            assert_eq!(s.strengthen(n).to_asc_list(), expected, "n = {n}");
        }
    }

    #[test]
    fn weaken_matches_reference_shift() {
        let members = [0usize, 1, 5, 63, 64, 200];
        for n in [0usize, 1, 63, 64, 65, 200] {
            let s = VarSet::from_list(members);
            let expected: Vec<usize> = members.iter().map(|i| i + n).collect();
            assert_eq!(s.weaken(n).to_asc_list(), expected, "n = {n}");
        }
    }

    #[test]
    fn weaken_then_strengthen_is_identity() {
        let s = VarSet::from_list([0, 1, 5, 100]);
        for n in [0usize, 1, 5, 64, 100] {
            assert_eq!(s.weaken(n).strengthen(n), s, "n = {n}");
        }
    }

    #[test]
    fn debug_output_matches_upstream_show_shape() {
        let s = VarSet::from_list([2, 0, 1]);
        assert_eq!(format!("{s:?}"), "fromList [0, 1, 2]");
    }

    #[test]
    fn ord_is_lexicographic_on_ascending_members() {
        assert!(VarSet::from_list([1]) < VarSet::from_list([2]));
        assert!(VarSet::from_list([1, 2]) < VarSet::from_list([1, 3]));
        assert!(VarSet::from_list([1]) < VarSet::from_list([1, 2]));
        assert_eq!(VarSet::from_list([1, 2]), VarSet::from_list([2, 1]));
    }

    // --- Benchmark-oriented tests -------------------------------------
    //
    // These don't measure wall-clock time (that belongs in a `criterion`
    // bench, not `cargo test`), but they pin down the *design* claim this
    // module exists for: that a `VarSet` whose members are all < 64 (the
    // overwhelming common case per the module docs) never touches the heap,
    // and that its footprint is small enough to pass around by value.

    #[test]
    fn small_sets_never_spill_to_the_heap() {
        let empty = VarSet::new();
        assert!(empty.is_inline());

        let mut s = VarSet::new();
        for i in 0..64 {
            s.insert(i);
            assert!(s.is_inline(), "inserting {i} spilled to the heap");
        }

        // Every set-combinator applied to two inline sets should itself stay
        // inline.
        let a = VarSet::from_list([1, 2, 3]);
        let b = VarSet::from_list([3, 4, 5]);
        assert!(a.is_inline() && b.is_inline());
        assert!(a.union(&b).is_inline());
        assert!(a.intersection(&b).is_inline());
        assert!(a.difference(&b).is_inline());
    }

    #[test]
    fn crossing_the_64_bit_boundary_spills_exactly_once() {
        let mut s = VarSet::new();
        assert!(s.is_inline());
        s.insert(63);
        assert!(s.is_inline(), "index 63 is still in the first word");
        s.insert(64);
        assert!(!s.is_inline(), "index 64 requires a second word");
    }

    /// Regression test for the hottest allocation in the type checker.
    ///
    /// `weaken` used to size its result at `len + word_shift + 1` words
    /// unconditionally, so *every* `raise` on a one-word set — which is
    /// essentially every `raise` — spilled past `SmallVec`'s inline capacity
    /// of 1 and heap-allocated. `canonicalize` popping the empty high word
    /// afterwards restores `len`, but not inline storage.
    #[test]
    fn weakening_a_single_word_set_stays_inline() {
        for n in 0..BITS {
            let s = VarSet::from_list([0, 3, 17]);
            let w = s.weaken(n);
            assert_eq!(w.to_asc_list(), vec![n, n + 3, n + 17], "weaken({n})");
            assert_eq!(
                w.is_inline(),
                n + 17 < BITS,
                "weaken({n}) should{} be inline",
                if n + 17 < BITS { "" } else { " not" }
            );
        }
        // The empty set is one (zero) word, so it never needs to grow.
        for n in [0usize, 1, 63, 64, 1000] {
            assert!(VarSet::new().weaken(n).is_inline(), "empty.weaken({n})");
        }
        // The boundary: bit 63 has room for a shift of 0 and no more.
        assert!(VarSet::singleton(63).weaken(0).is_inline());
        assert!(!VarSet::singleton(63).weaken(1).is_inline());
    }

    /// The same over-allocation was also paid by multi-word sets: the extra
    /// high word is needed only when the *top* word's bits actually shift
    /// out of it.
    #[test]
    fn weaken_grows_by_a_word_only_when_the_top_word_overflows() {
        // Top word is `1 << 0`; shifting by 1 keeps it in two words.
        let w = VarSet::from_list([0, 64]).weaken(1);
        assert_eq!(w.to_asc_list(), vec![1, 65]);
        assert_eq!(w.words.len(), 2);
        assert_eq!(w.words.capacity(), 2, "over-allocated");

        // Top word is `1 << 63`; shifting by 1 carries into a third word.
        let w = VarSet::from_list([0, 127]).weaken(1);
        assert_eq!(w.to_asc_list(), vec![1, 128]);
        assert_eq!(w.words.len(), 3);
        assert_eq!(w.words.capacity(), 3, "over-allocated");

        // A whole-word shift never needs an extra word at all.
        let w = VarSet::from_list([0, 127]).weaken(BITS);
        assert_eq!(w.to_asc_list(), vec![64, 191]);
        assert_eq!(w.words.len(), 3);
        assert_eq!(w.words.capacity(), 3, "over-allocated");
    }

    #[test]
    fn varset_is_small_and_stack_allocated() {
        // Three words: SmallVec's length, its inline-or-heap payload, and
        // (for the inline case) the one `u64`. Any change here that grows
        // this is a regression against the module's whole reason to exist.
        assert!(std::mem::size_of::<VarSet>() <= 3 * std::mem::size_of::<usize>());
    }
}

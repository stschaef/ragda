//! Mirrors `Agda.Utils.Bag`.
//!
//! A multiset ("a set with duplicates") layered over a `BTreeMap`,
//! faithfully storing every occurrence of an element -- not just a count --
//! matching upstream's own invariant comment: elements that compare equal
//! under `Ord` need not be identical in whatever data they carry outside the
//! ordering, so the actual elements are kept, not just a repeated key. Each
//! present map entry keeps a [`crate::list1::List1`] of its occurrences,
//! making "never empty for a present key" a structural invariant rather
//! than a comment.
//!
//! # Deviation from the Haskell original
//! - Backed by `BTreeMap<A, List1<A>>` rather than `Data.Map`; `A: Ord` is
//!   required the same way upstream requires it for every operation beyond
//!   building the empty bag.
//! - `traverse'` (`Applicative`-generic traversal) is not ported: Rust has
//!   no generic `Applicative`/`Traversable` to mirror it with. A caller can
//!   `to_list`, map/traverse the resulting `Vec`, and rebuild with
//!   [`Bag::from_iter`] instead.
//! - The `Show`/`Foldable`/`Semigroup`/`Monoid` instances are not ported as
//!   trait impls: `Debug` is derived directly, [`Bag::union`]/[`Bag::unions`]
//!   give the semigroup/monoid behaviour as plain methods, and
//!   [`Bag::to_list`] gives the `Foldable` behaviour without a trait.

use crate::list1::List1;
use crate::null::Null;
use std::collections::BTreeMap;

/// `Agda.Utils.Bag.Bag`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Bag<A> {
    map: BTreeMap<A, List1<A>>,
}

impl<A> Default for Bag<A> {
    fn default() -> Self {
        Bag { map: BTreeMap::new() }
    }
}

impl<A> Null for Bag<A> {
    fn is_null(&self) -> bool {
        self.map.is_empty()
    }
}

impl<A> Bag<A> {
    /// O(1).
    pub fn empty() -> Self {
        Self::default()
    }

    /// O(1).
    pub fn singleton(a: A) -> Self
    where
        A: Ord + Clone,
    {
        let mut map = BTreeMap::new();
        map.insert(a.clone(), List1::singleton(a));
        Bag { map }
    }

    /// `insert a b = union b (singleton a)`, done directly. O(log n).
    pub fn insert(&mut self, a: A)
    where
        A: Ord + Clone,
    {
        match self.map.get_mut(&a) {
            Some(xs) => xs.push(a),
            None => {
                self.map.insert(a.clone(), List1::singleton(a));
            }
        }
    }

    /// `(!)`: all elements equal to `a`. O(log n).
    pub fn get(&self, a: &A) -> &[A]
    where
        A: Ord,
    {
        self.map.get(a).map(List1::as_slice).unwrap_or(&[])
    }

    /// O(log n).
    pub fn member(&self, a: &A) -> bool
    where
        A: Ord,
    {
        self.map.contains_key(a)
    }

    /// O(log n).
    pub fn not_member(&self, a: &A) -> bool
    where
        A: Ord,
    {
        !self.member(a)
    }

    /// The multiplicity of `a`. O(log n).
    pub fn count(&self, a: &A) -> usize
    where
        A: Ord,
    {
        self.map.get(a).map(List1::len).unwrap_or(0)
    }

    /// Number of elements in the bag, duplicates counted. O(n).
    pub fn size(&self) -> usize {
        self.map.values().map(List1::len).sum()
    }

    /// `groups`: the elements of the bag grouped by equality, one non-empty
    /// group per distinct key, in ascending key order.
    pub fn groups(&self) -> impl Iterator<Item = &List1<A>> {
        self.map.values()
    }

    /// `toList`/`elems`/`toAscList`: every element, duplicates included, in
    /// ascending key order.
    pub fn to_list(&self) -> Vec<A>
    where
        A: Clone,
    {
        self.map.values().flat_map(|xs| xs.iter().cloned()).collect()
    }

    /// `keys`: the distinct elements, without duplicates.
    pub fn keys(&self) -> impl Iterator<Item = &A> {
        self.map.keys()
    }

    /// `union`.
    pub fn union(mut self, other: Bag<A>) -> Bag<A>
    where
        A: Ord,
    {
        for (k, xs) in other.map {
            match self.map.get_mut(&k) {
                Some(existing) => {
                    for x in xs {
                        existing.push(x);
                    }
                }
                None => {
                    self.map.insert(k, xs);
                }
            }
        }
        self
    }

    /// `unions`.
    pub fn unions(bags: impl IntoIterator<Item = Bag<A>>) -> Bag<A>
    where
        A: Ord,
    {
        bags.into_iter().fold(Bag::empty(), Bag::union)
    }

    /// `map`: named `map_bag` would collide with nothing here, but Rust's
    /// `Iterator::map` convention makes the plain name `map` read naturally
    /// as an inherent method.
    pub fn map<B, F>(self, mut f: F) -> Bag<B>
    where
        B: Ord + Clone,
        F: FnMut(A) -> B,
    {
        let mut out = Bag::empty();
        for xs in self.map.into_values() {
            for a in xs {
                out.insert(f(a));
            }
        }
        out
    }
}

impl<A: Ord + Clone> FromIterator<A> for Bag<A> {
    /// `fromList`.
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self {
        let mut bag = Bag::empty();
        for a in iter {
            bag.insert(a);
        }
        bag
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_bag_is_null_and_sized_zero() {
        let b: Bag<i32> = Bag::empty();
        assert!(b.is_null());
        assert_eq!(b.size(), 0);
    }

    #[test]
    fn insert_and_count_track_multiplicity_not_just_presence() {
        let mut b = Bag::empty();
        b.insert(1);
        b.insert(1);
        b.insert(2);
        assert_eq!(b.count(&1), 2);
        assert_eq!(b.count(&2), 1);
        assert_eq!(b.count(&3), 0);
        assert_eq!(b.size(), 3);
        assert!(b.member(&1));
        assert!(b.not_member(&3));
    }

    #[test]
    fn stores_every_occurrence_not_just_a_count() {
        // Every insertion is retained as its own element in the group, not
        // collapsed into a repeated key -- this is the whole point of the
        // `List1` per key rather than a bare count.
        let mut b = Bag::empty();
        b.insert(1);
        b.insert(1);
        b.insert(1);
        assert_eq!(b.get(&1), &[1, 1, 1]);
        assert_eq!(b.to_list(), vec![1, 1, 1]);
    }

    #[test]
    fn from_iter_matches_repeated_insert() {
        let b: Bag<i32> = [3, 1, 1, 2, 3, 3].into_iter().collect();
        assert_eq!(b.count(&3), 3);
        assert_eq!(b.count(&1), 2);
        assert_eq!(b.count(&2), 1);
        assert_eq!(b.size(), 6);
        assert_eq!(b.to_list(), vec![1, 1, 2, 3, 3, 3]); // ascending key order
    }

    #[test]
    fn union_adds_multiplicities() {
        let b1: Bag<i32> = [1, 1, 2].into_iter().collect();
        let b2: Bag<i32> = [2, 3].into_iter().collect();
        let u = b1.union(b2);
        assert_eq!(u.count(&1), 2);
        assert_eq!(u.count(&2), 2);
        assert_eq!(u.count(&3), 1);
        assert_eq!(u.size(), 5);
    }

    #[test]
    fn unions_folds_a_collection_of_bags() {
        let bags: Vec<Bag<i32>> = vec![
            [1].into_iter().collect(),
            [1, 2].into_iter().collect(),
            [2, 2].into_iter().collect(),
        ];
        let u = Bag::unions(bags);
        assert_eq!(u.count(&1), 2);
        assert_eq!(u.count(&2), 3);
        assert_eq!(u.size(), 5);
    }

    #[test]
    fn map_regroups_by_the_image() {
        let b: Bag<i32> = [1, 2, 3, 4].into_iter().collect();
        let evens_odds = b.map(|x| x % 2 == 0);
        assert_eq!(evens_odds.count(&true), 2);
        assert_eq!(evens_odds.count(&false), 2);
    }

    #[test]
    fn keys_has_no_duplicates() {
        let b: Bag<i32> = [1, 1, 2, 2, 2, 3].into_iter().collect();
        assert_eq!(b.keys().collect::<Vec<_>>(), vec![&1, &2, &3]);
    }
}

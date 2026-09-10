//! Mirrors `Agda.Utils.Size`.
//!
//! An overloaded `size` for collections, plus [`SizedThing`], a wrapper that
//! caches a value's size alongside it so repeated queries don't repeat an
//! O(n) walk.
//!
//! # Deviation from the Haskell original
//!
//! The class is named [`HasSize`], not `Sized`: `Sized` is a load-bearing
//! lang item in Rust (`core::marker::Sized`, implicit on almost every type
//! parameter), and reusing the name for an unrelated trait would make every
//! doc comment and bound in this file ambiguous to a reader even though the
//! compiler can tell the two apart by scope.
//!
//! `natSize` (a size computed lazily into `Data.Peano`, so that comparing
//! against a fixed bound like `natSize xs >= 3` need not force the whole,
//! possibly infinite, list) is not ported. Its entire reason to exist is
//! Haskell's lazy, possibly-infinite lists; this crate does not port
//! `Agda.Utils.ListInf` (see the `lib.rs` "subsumed" list) and every
//! collection [`HasSize`] is implemented for here is already finite and
//! O(1)-or-cheap to measure with plain `.len()`. Where a caller truly wants
//! to avoid a large `size()` call, compare with `Iterator::take(n).count()`
//! directly rather than reaching for a bespoke lazy-size type.
//!
//! The Haskell class has a default implementation of `size` via `Foldable`;
//! Rust has no default method that can dispatch on "this type is iterable",
//! so every instance below gives `size` directly (almost always `.len()`).

use crate::list1::List1;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// The size of a collection: `Agda.Utils.Size.HasSize`.
pub trait HasSize {
    /// `size`.
    fn size(&self) -> usize;
}

impl<T> HasSize for [T] {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<T> HasSize for Vec<T> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<T> HasSize for VecDeque<T> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<T> HasSize for List1<T> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<T: Ord> HasSize for BTreeSet<T> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<K: Ord, V> HasSize for BTreeMap<K, V> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<T: Eq + Hash> HasSize for HashSet<T> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl<K: Eq + Hash, V> HasSize for HashMap<K, V> {
    fn size(&self) -> usize {
        self.len()
    }
}

impl HasSize for crate::var_set::VarSet {
    fn size(&self) -> usize {
        self.len()
    }
}

/// A thing decorated with its own (cached) size: `Agda.Utils.Size.SizedThing`.
///
/// The thing is assumed to fit in main memory, so the cached size is a
/// `usize`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SizedThing<A> {
    the_size: usize,
    thing: A,
}

impl<A> SizedThing<A> {
    /// `sizeThing`: cache the size of an object.
    pub fn new(a: A) -> Self
    where
        A: HasSize,
    {
        SizedThing { the_size: a.size(), thing: a }
    }

    pub fn get(&self) -> &A {
        &self.thing
    }

    pub fn into_inner(self) -> A {
        self.thing
    }
}

impl<A> HasSize for SizedThing<A> {
    /// Returns the cached size, without touching `thing`.
    fn size(&self) -> usize {
        self.the_size
    }
}

impl<A: crate::null::Null + HasSize> crate::null::Null for SizedThing<A> {
    fn is_null(&self) -> bool {
        self.thing.is_null()
    }
}

impl<A: Default + HasSize> Default for SizedThing<A> {
    fn default() -> Self {
        SizedThing::new(A::default())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn size_matches_len_for_a_vec() {
        let v = vec![1, 2, 3];
        assert_eq!(v.size(), 3);
    }

    #[test]
    fn sized_thing_caches_the_size() {
        let st = SizedThing::new(vec![1, 2, 3, 4]);
        assert_eq!(st.size(), 4);
        assert_eq!(st.get(), &vec![1, 2, 3, 4]);
    }

    #[test]
    fn sized_thing_of_empty_is_null() {
        use crate::null::Null;
        let st: SizedThing<Vec<i32>> = SizedThing::new(vec![]);
        assert!(st.is_null());
        let st2 = SizedThing::new(vec![1]);
        assert!(!st2.is_null());
    }
}

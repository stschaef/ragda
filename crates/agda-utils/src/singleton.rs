//! Mirrors `Agda.Utils.Singleton`.
//!
//! An overloaded `singleton` constructor: build a one-element collection
//! without naming the collection's constructor at the call site, so generic
//! code can build "just this one thing" for whichever collection type it was
//! instantiated at.
//!
//! # Deviation from the Haskell original
//!
//! Haskell's `Singleton` is a multi-parameter type class with a functional
//! dependency, `class Singleton el coll | coll -> el`. Rust expresses the
//! same "the element type is determined by the collection type" relationship
//! more directly with an associated type: `Singleton::Elem`.
//!
//! `Agda.Utils.Singleton.Collection` (an overloaded `fromList`) and `CMaybe`
//! (an overloaded "at most one element") are not ported: `fromList` is
//! exactly `std::iter::FromIterator::collect`, which every collection below
//! already gets from the standard library, and `CMaybe` is a rarely-used
//! generalisation over `Maybe`/`[]` with no counterpart call site to port
//! alongside.
//!
//! The `DList`/`Endo [a]`/function-typed instances are not ported: they
//! exist in Haskell to make `singleton` usable as a difference list for O(1)
//! appends, which in Rust is just `Vec::push`; nothing here needs a
//! difference-list representation. `EnumMap`/`EnumSet` are not given separate
//! instances because they are represented as plain `HashMap`/`HashSet` in
//! this port (no bespoke enum-keyed map type exists here, and `HashMap`'s
//! `u32`/`usize` keys already cover the "small dense key" case those types
//! targeted in Haskell).

use crate::list1::List1;
use crate::var_set::VarSet;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// Overloaded singleton-collection constructor: `Agda.Utils.Singleton.Singleton`.
pub trait Singleton {
    /// The element type, playing the role of Haskell's `coll -> el`
    /// functional dependency.
    type Elem;

    /// `singleton`.
    fn singleton(el: Self::Elem) -> Self;
}

impl<T> Singleton for Option<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        Some(el)
    }
}

impl<T> Singleton for Vec<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        vec![el]
    }
}

impl<T> Singleton for VecDeque<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        let mut d = VecDeque::with_capacity(1);
        d.push_back(el);
        d
    }
}

impl<T> Singleton for List1<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        List1::singleton(el)
    }
}

impl<T: Eq + Hash> Singleton for HashSet<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        let mut s = HashSet::with_capacity(1);
        s.insert(el);
        s
    }
}

impl<K: Eq + Hash, V> Singleton for HashMap<K, V> {
    type Elem = (K, V);
    fn singleton((k, v): (K, V)) -> Self {
        let mut m = HashMap::with_capacity(1);
        m.insert(k, v);
        m
    }
}

impl<T: Ord> Singleton for BTreeSet<T> {
    type Elem = T;
    fn singleton(el: T) -> Self {
        let mut s = BTreeSet::new();
        s.insert(el);
        s
    }
}

impl<K: Ord, V> Singleton for BTreeMap<K, V> {
    type Elem = (K, V);
    fn singleton((k, v): (K, V)) -> Self {
        let mut m = BTreeMap::new();
        m.insert(k, v);
        m
    }
}

impl Singleton for VarSet {
    type Elem = usize;
    fn singleton(el: usize) -> Self {
        VarSet::singleton(el)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn singleton_builds_a_one_element_collection() {
        assert_eq!(Vec::<i32>::singleton(1), vec![1]);
        assert_eq!(Option::<i32>::singleton(1), Some(1));
        assert_eq!(HashSet::<i32>::singleton(1).len(), 1);
        assert_eq!(BTreeMap::<i32, &str>::singleton((1, "a")).get(&1), Some(&"a"));
    }

    #[test]
    fn singleton_var_set_has_one_member() {
        let s = VarSet::singleton(3);
        assert!(s.member(3));
        assert_eq!(s.len(), 1);
    }
}

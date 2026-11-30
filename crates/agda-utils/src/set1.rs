//! Non-empty sets.
//!
//! Mirrors `Agda.Utils.Set1`, which just re-exports `Data.Set.NonEmpty`
//! (`NESet`) under the name `Set1` and adds a couple of helpers.
//!
//! # Deviation from the Haskell original
//!
//! `Data.Set.NonEmpty` is a bespoke non-empty-set representation (a
//! distinguished minimum element plus a `Set` of the rest). We instead wrap
//! a plain `BTreeSet<A>` behind a private field and enforce non-emptiness
//! only through the constructors, exactly like [`crate::List1`] wraps `Vec`
//! — see that module's doc comment for the pattern this imitates. This
//! costs nothing: every operation Haskell's `NESet` offers here is already
//! O(log n) on `BTreeSet`, and we get `Ord`/`Hash`/`Debug` for free from the
//! derives on the wrapped collection.
//!
//! `unlessNull`/`unlessNullM` are not ported: both thread an arbitrary
//! Haskell `Monad`/`Applicative` `m`, which has no generic counterpart in
//! Rust. A caller should instead obtain the `BTreeSet` first and branch
//! directly: `if let Some(s1) = Set1::from_set(s) { ... }`.

use std::collections::BTreeSet;

/// A `BTreeSet` guaranteed to hold at least one element.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Set1<A> {
    // Invariant: never empty. Enforced by every constructor below; the
    // field is private so no other code can violate it.
    inner: BTreeSet<A>,
}

impl<A: Ord> Set1<A> {
    /// A one-element set.
    pub fn singleton(x: A) -> Self {
        let mut inner = BTreeSet::new();
        inner.insert(x);
        Set1 { inner }
    }

    /// Promote a `BTreeSet`, failing on the empty one. Opposite of
    /// [`Set1::into_set`].
    pub fn from_set(inner: BTreeSet<A>) -> Option<Self> {
        if inner.is_empty() {
            None
        } else {
            Some(Set1 { inner })
        }
    }

    /// Insert an element. Always succeeds (a non-empty set can only grow),
    /// unlike `BTreeSet::insert` on an arbitrary set this can never make the
    /// result empty.
    pub fn insert(&mut self, x: A) -> bool {
        self.inner.insert(x)
    }

    pub fn contains(&self, x: &A) -> bool {
        self.inner.contains(x)
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Always `false`; present so generic code reads uniformly.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn iter(&self) -> std::collections::btree_set::Iter<'_, A> {
        self.inner.iter()
    }

    /// Drop back to a plain `BTreeSet`, cloning.
    pub fn to_set(&self) -> BTreeSet<A>
    where
        A: Clone,
    {
        self.inner.clone()
    }

    /// Drop back to a plain `BTreeSet`, consuming `self`.
    pub fn into_set(self) -> BTreeSet<A> {
        self.inner
    }
}

impl<A: std::fmt::Debug> std::fmt::Debug for Set1<A> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

impl<'a, A> IntoIterator for &'a Set1<A> {
    type Item = &'a A;
    type IntoIter = std::collections::btree_set::Iter<'a, A>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.iter()
    }
}

impl<A> IntoIterator for Set1<A> {
    type Item = A;
    type IntoIter = std::collections::btree_set::IntoIter<A>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.into_iter()
    }
}

/// `ifNull`: branch on whether a `BTreeSet` is empty, handing the non-empty
/// branch a [`Set1`].
pub fn if_null<A: Ord, B>(
    s: BTreeSet<A>,
    on_null: impl FnOnce() -> B,
    on_some: impl FnOnce(Set1<A>) -> B,
) -> B {
    match Set1::from_set(s) {
        None => on_null(),
        Some(s1) => on_some(s1),
    }
}

/// `toSet'`: the lossless inverse of [`Set1::from_set`] wrapped in `Option`.
pub fn to_set_or_empty<A: Ord>(s: Option<Set1<A>>) -> BTreeSet<A> {
    s.map(Set1::into_set).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_set_rejects_empty() {
        assert!(Set1::<i32>::from_set(BTreeSet::new()).is_none());
        let mut s = BTreeSet::new();
        s.insert(1);
        assert!(Set1::from_set(s).is_some());
    }

    #[test]
    fn insert_always_succeeds_and_grows() {
        let mut s1 = Set1::singleton(1);
        assert_eq!(s1.len(), 1);
        assert!(s1.insert(2));
        assert_eq!(s1.len(), 2);
        assert!(!s1.insert(2)); // already present
        assert!(s1.contains(&1));
        assert!(s1.contains(&2));
    }

    #[test]
    fn to_set_and_into_set_round_trip() {
        let mut src = BTreeSet::new();
        src.insert(3);
        src.insert(1);
        src.insert(2);
        let s1 = Set1::from_set(src.clone()).unwrap();
        assert_eq!(s1.to_set(), src);
        assert_eq!(s1.into_set(), src);
    }

    #[test]
    fn if_null_dispatches_on_emptiness() {
        assert_eq!(
            if_null(BTreeSet::<i32>::new(), || "empty", |_| "full"),
            "empty"
        );
        let mut s = BTreeSet::new();
        s.insert(1);
        assert_eq!(if_null(s, || "empty", |_| "full"), "full");
    }

    #[test]
    fn to_set_or_empty_round_trips_through_option() {
        assert_eq!(to_set_or_empty::<i32>(None), BTreeSet::new());
        let s1 = Set1::singleton(5);
        let mut expected = BTreeSet::new();
        expected.insert(5);
        assert_eq!(to_set_or_empty(Some(s1)), expected);
    }
}

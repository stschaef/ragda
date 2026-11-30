//! Non-empty maps.
//!
//! Mirrors `Agda.Utils.Map1`, which just re-exports `Data.Map.NonEmpty`
//! (`NEMap`) under the name `Map1` and adds a couple of helpers.
//!
//! # Deviation from the Haskell original
//!
//! Same shape as [`crate::set1::Set1`] (see that module's doc comment for
//! why): we wrap a plain `BTreeMap<K, V>` behind a private field instead of
//! reimplementing `Data.Map.NonEmpty`'s bespoke representation, and enforce
//! non-emptiness only through the constructors.
//!
//! `unlessNull`/`unlessNullM` are not ported for the same reason as in
//! `set1.rs`: they thread an arbitrary Haskell `Monad`/`Applicative`, which
//! has no generic Rust counterpart. Use `if let Some(m1) =
//! Map1::from_map(m) { ... }` instead.
//!
//! `mapKeysAndValuesMonotonic` assumes the key-mapping function is
//! monotonic (order-preserving) so that Haskell's `NEMap.mapKeysMonotonic`
//! can rebuild the map in one linear pass without re-sorting. `BTreeMap` has
//! no equivalent "trust me, this preserves order" bulk operation, and
//! exploiting monotonicity by hand (walking both maps in lockstep and
//! inserting via a cursor) would add real complexity for a function with no
//! current call site in this port. We take the simple, always-correct route
//! instead: map every `(k, v)` pair and rebuild via `collect()`, which
//! re-sorts in O(n log n) regardless of whether the caller's key function
//! happened to be monotonic. If this ever shows up in a profile, revisit
//! with a monotonic fast path.

use std::collections::BTreeMap;

/// A `BTreeMap` guaranteed to hold at least one entry.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Map1<K, V> {
    // Invariant: never empty. Enforced by every constructor below; the
    // field is private so no other code can violate it.
    inner: BTreeMap<K, V>,
}

impl<K: Ord, V> Map1<K, V> {
    /// A one-entry map.
    pub fn singleton(k: K, v: V) -> Self {
        let mut inner = BTreeMap::new();
        inner.insert(k, v);
        Map1 { inner }
    }

    /// Promote a `BTreeMap`, failing on the empty one.
    pub fn from_map(inner: BTreeMap<K, V>) -> Option<Self> {
        if inner.is_empty() {
            None
        } else {
            Some(Map1 { inner })
        }
    }

    /// Insert an entry. Always succeeds (a non-empty map can only grow or
    /// have an entry replaced); returns the previous value at `k`, if any.
    pub fn insert(&mut self, k: K, v: V) -> Option<V> {
        self.inner.insert(k, v)
    }

    pub fn get(&self, k: &K) -> Option<&V> {
        self.inner.get(k)
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Always `false`; present so generic code reads uniformly.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn iter(&self) -> std::collections::btree_map::Iter<'_, K, V> {
        self.inner.iter()
    }

    /// Drop back to a plain `BTreeMap`, cloning.
    pub fn to_map(&self) -> BTreeMap<K, V>
    where
        K: Clone,
        V: Clone,
    {
        self.inner.clone()
    }

    /// Drop back to a plain `BTreeMap`, consuming `self`.
    pub fn into_map(self) -> BTreeMap<K, V> {
        self.inner
    }

    /// `mapKeysAndValuesMonotonic`: map both keys and values. See the module
    /// deviation note for why this rebuilds and re-sorts rather than
    /// exploiting the caller's claimed monotonicity of `f`.
    pub fn map_keys_and_values_monotonic<K2: Ord, V2>(
        self,
        mut f: impl FnMut(K) -> K2,
        mut g: impl FnMut(V) -> V2,
    ) -> Map1<K2, V2> {
        Map1 {
            inner: self.inner.into_iter().map(|(k, v)| (f(k), g(v))).collect(),
        }
    }
}

impl<K: std::fmt::Debug, V: std::fmt::Debug> std::fmt::Debug for Map1<K, V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

impl<'a, K, V> IntoIterator for &'a Map1<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::collections::btree_map::Iter<'a, K, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.iter()
    }
}

impl<K, V> IntoIterator for Map1<K, V> {
    type Item = (K, V);
    type IntoIter = std::collections::btree_map::IntoIter<K, V>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.into_iter()
    }
}

/// `ifNull`: branch on whether a `BTreeMap` is empty, handing the non-empty
/// branch a [`Map1`].
pub fn if_null<K: Ord, V, B>(
    m: BTreeMap<K, V>,
    on_null: impl FnOnce() -> B,
    on_some: impl FnOnce(Map1<K, V>) -> B,
) -> B {
    match Map1::from_map(m) {
        None => on_null(),
        Some(m1) => on_some(m1),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_map_rejects_empty() {
        assert!(Map1::<i32, i32>::from_map(BTreeMap::new()).is_none());
        let mut m = BTreeMap::new();
        m.insert(1, "a");
        assert!(Map1::from_map(m).is_some());
    }

    #[test]
    fn insert_always_succeeds_and_replaces() {
        let mut m1 = Map1::singleton(1, "a");
        assert_eq!(m1.len(), 1);
        assert_eq!(m1.insert(2, "b"), None);
        assert_eq!(m1.len(), 2);
        assert_eq!(m1.insert(2, "c"), Some("b"));
        assert_eq!(m1.get(&2), Some(&"c"));
    }

    #[test]
    fn to_map_and_into_map_round_trip() {
        let mut src = BTreeMap::new();
        src.insert(1, "a");
        src.insert(2, "b");
        let m1 = Map1::from_map(src.clone()).unwrap();
        assert_eq!(m1.to_map(), src);
        assert_eq!(m1.into_map(), src);
    }

    #[test]
    fn map_keys_and_values_monotonic_transforms_both() {
        let mut src = BTreeMap::new();
        src.insert(1, 10);
        src.insert(2, 20);
        let m1 = Map1::from_map(src).unwrap();
        let m2 = m1.map_keys_and_values_monotonic(|k| k * 10, |v| v + 1);
        let mut expected = BTreeMap::new();
        expected.insert(10, 11);
        expected.insert(20, 21);
        assert_eq!(m2.into_map(), expected);
    }

    #[test]
    fn if_null_dispatches_on_emptiness() {
        assert_eq!(
            if_null(BTreeMap::<i32, i32>::new(), || "empty", |_| "full"),
            "empty"
        );
        let mut m = BTreeMap::new();
        m.insert(1, 2);
        assert_eq!(if_null(m, || "empty", |_| "full"), "full");
    }
}

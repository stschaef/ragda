//! Mirrors `Agda.Utils.Memo`.
//!
//! Simple, non-reentrant memoisation of a computation keyed by an arbitrary
//! hashable key.
//!
//! # Deviation from the Haskell original
//! Upstream's `memo` threads a `Lens' s (Maybe a)` through an arbitrary
//! `MonadState s m`, so a single cache cell can live anywhere inside a
//! larger state record and be reached with a lens. Rust has no generic
//! `MonadState`/lens abstraction to mirror that with, so this is reshaped
//! into a concrete, owned cache: a `HashMap<K, V>` a caller keeps around (as
//! a field of their own state, or a local variable) and consults directly
//! via [`Memo::get_or_insert_with`]. Every call site of the Haskell `memo`
//! would, once desugared, reduce to exactly this: look the key up, and on a
//! miss compute and insert.
//!
//! - `memoRec` (recursive/self-referential memoisation, "tie-the-knot"
//!   style: seed the cache with a placeholder result before recursing, so
//!   that a recursive call sees it) is not ported. Rust's ownership model
//!   has no equivalent of writing an as-yet-unevaluated thunk into the cache
//!   and letting laziness resolve it later. A caller wanting memoised
//!   recursion should structure the recursion explicitly (an explicit
//!   worklist/stack, or recursing before inserting into a [`Memo`]) rather
//!   than relying on this module for it.
//! - `memoUnsafe`/`memoUnsafeH`/`memoUnsafeInt` (global, `unsafePerformIO`
//!   memoisation of a pure function behind a shared, lazily-initialised
//!   `IORef`) are not ported: they rely on `unsafePerformIO`, and this crate
//!   is `#![forbid(unsafe_code)]`. [`Memo`] is the explicit-state
//!   alternative: own a cache and pass it in, rather than hiding one behind
//!   a top-level binding.

use std::collections::HashMap;
use std::hash::Hash;

/// An explicit memoisation cache from `K` to `V`.
#[derive(Debug, Clone)]
pub struct Memo<K, V> {
    cache: HashMap<K, V>,
}

impl<K, V> Default for Memo<K, V> {
    fn default() -> Self {
        Memo { cache: HashMap::new() }
    }
}

impl<K: Eq + Hash, V> Memo<K, V> {
    pub fn new() -> Self {
        Self::default()
    }

    /// `memo`: return the cached value for `k`, computing and caching it on
    /// a miss.
    pub fn get_or_insert_with(&mut self, k: K, compute: impl FnOnce() -> V) -> V
    where
        K: Clone,
        V: Clone,
    {
        if let Some(v) = self.cache.get(&k) {
            return v.clone();
        }
        let v = compute();
        self.cache.insert(k, v.clone());
        v
    }

    /// The cached value for `k`, if any, without computing it.
    pub fn get(&self, k: &K) -> Option<&V> {
        self.cache.get(k)
    }

    pub fn len(&self) -> usize {
        self.cache.len()
    }

    pub fn is_empty(&self) -> bool {
        self.cache.is_empty()
    }

    pub fn clear(&mut self) {
        self.cache.clear();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn computes_once_and_reuses_the_cached_result() {
        let calls = Cell::new(0);
        let mut memo: Memo<u32, u32> = Memo::new();

        let a = memo.get_or_insert_with(1, || {
            calls.set(calls.get() + 1);
            10
        });
        let b = memo.get_or_insert_with(1, || {
            calls.set(calls.get() + 1);
            999 // should never run
        });

        assert_eq!(a, 10);
        assert_eq!(b, 10);
        assert_eq!(calls.get(), 1);
    }

    #[test]
    fn different_keys_are_memoised_independently() {
        let mut memo: Memo<u32, u32> = Memo::new();
        assert_eq!(memo.get_or_insert_with(1, || 10), 10);
        assert_eq!(memo.get_or_insert_with(2, || 20), 20);
        assert_eq!(memo.len(), 2);
    }

    #[test]
    fn get_does_not_populate_the_cache() {
        let memo: Memo<u32, u32> = Memo::new();
        assert_eq!(memo.get(&1), None);
        assert!(memo.is_empty());
    }

    #[test]
    fn clear_empties_the_cache() {
        let mut memo: Memo<u32, u32> = Memo::new();
        memo.get_or_insert_with(1, || 10);
        assert!(!memo.is_empty());
        memo.clear();
        assert!(memo.is_empty());
    }
}

//! Mirrors `Agda.Utils.Null`.
//!
//! Overloaded `null`/`empty` for collections, so generic code (telescopes,
//! substitutions, context stacks) can ask "is this the trivial value?"
//! without knowing which concrete collection it holds.
//!
//! # Deviation from the Haskell original
//!
//! `empty` is expressed as [`Default`] rather than a bespoke method: every
//! Haskell instance below sets `empty` to what `Default::default()` already
//! produces for the corresponding Rust type, so introducing a second name for
//! the same value would only cost readers a lookup. Only [`Null::null`] is a
//! new method.
//!
//! The Haskell default implementation of `null` first tries pointer equality
//! (`unsafeComparePointers a empty`) before falling back to `Eq`, since
//! `empty` is often a thunk shared by every call site. Rust's `Default::default()`
//! allocates a fresh value per call and this crate forbids `unsafe`, so we drop
//! the pointer-equality fast path; the `Eq`-based fallback is what upstream
//! falls back to anyway, and every instance below overrides `null` with a
//! direct O(1) or O(log n) collection check rather than relying on the
//! default at all.
//!
//! Monad-transformer instances (`Null` for `ExceptT`, `MaybeT`, `ReaderT`,
//! `StateT`, `WriterT`, `IO`) and the `Doc`/`ByteString`/`Text` instances are
//! not ported: Rust has no monad-transformer stack to mirror, and the
//! `Doc`/`ByteString`/`Text` types they target do not exist in this crate.
//! `EnumMap`/`EnumSet` are represented as plain `HashMap`/`HashSet` here (see
//! `Agda.Utils.Singleton` deviation note for the same call), so they share
//! the `HashMap`/`HashSet` instances instead of getting their own.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet, VecDeque};
use std::hash::Hash;

/// Types with a distinguished empty value: `Agda.Utils.Null.Null`.
///
/// `null` should hold iff `self == &Self::empty()`, i.e. `null(empty()) ==
/// True`, though instances below use a cheaper direct test where one exists.
pub trait Null: Default {
    /// `Agda.Utils.Null.empty`.
    fn empty() -> Self
    where
        Self: Sized,
    {
        Self::default()
    }

    /// `Agda.Utils.Null.null`.
    fn is_null(&self) -> bool;
}

impl Null for () {
    fn is_null(&self) -> bool {
        true
    }
}

impl Null for bool {
    // "Viewing Bool as Maybe (), a boolean is null when it is false."
    fn is_null(&self) -> bool {
        !*self
    }
}

impl<A: Null, B: Null> Null for (A, B) {
    fn is_null(&self) -> bool {
        self.0.is_null() && self.1.is_null()
    }
}

impl<A: Null, B: Null, C: Null> Null for (A, B, C) {
    fn is_null(&self) -> bool {
        self.0.is_null() && self.1.is_null() && self.2.is_null()
    }
}

impl<A: Null, B: Null, C: Null, D: Null> Null for (A, B, C, D) {
    fn is_null(&self) -> bool {
        self.0.is_null() && self.1.is_null() && self.2.is_null() && self.3.is_null()
    }
}

impl Null for String {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T> Null for Vec<T> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T> Null for VecDeque<T> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T> Null for Option<T> {
    fn is_null(&self) -> bool {
        self.is_none()
    }
}

impl<K: Eq + Hash, V> Null for HashMap<K, V> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T: Eq + Hash> Null for HashSet<T> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<K: Ord, V> Null for BTreeMap<K, V> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl<T: Ord> Null for BTreeSet<T> {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

impl Null for crate::var_set::VarSet {
    fn is_null(&self) -> bool {
        self.is_empty()
    }
}

// * Testing for null, without the monadic (`*M`) variants: those thread an
//   arbitrary Haskell `Monad m`, which in Rust is just "call `.is_null()` on
//   whatever you already have in hand" -- there is no generic monadic bind to
//   overload, so `ifNullM`, `whenNullM`, etc. are not ported. Use `if a.is_null()
//   { .. }` after obtaining `a`.

/// `ifNull`: branch on nullity.
pub fn if_null<A: Null, B>(a: A, on_null: impl FnOnce() -> B, on_some: impl FnOnce(A) -> B) -> B {
    if a.is_null() {
        on_null()
    } else {
        on_some(a)
    }
}

/// `ifNotNull`: `if_null` with the branches swapped.
pub fn if_not_null<A: Null, B>(
    a: A,
    on_some: impl FnOnce(A) -> B,
    on_null: impl FnOnce() -> B,
) -> B {
    if_null(a, on_null, on_some)
}

/// `whenNull`: run `k` iff `a` is null.
pub fn when_null<A: Null>(a: &A, k: impl FnOnce()) {
    if a.is_null() {
        k();
    }
}

/// `unlessNull`: run `k` on `a` iff `a` is not null.
pub fn unless_null<A: Null>(a: A, k: impl FnOnce(A)) {
    if !a.is_null() {
        k(a);
    }
}

/// `applyUnlessNull`: `f a` unless `a` is null, else the identity.
pub fn apply_unless_null<A: Null, B>(a: A, f: impl FnOnce(A, B) -> B) -> impl FnOnce(B) -> B {
    move |b| if a.is_null() { b } else { f(a, b) }
}

/// `catchNull`: `a`, or `b` if `a` is null (nullity as failure).
pub fn catch_null<A: Null>(a: A, b: A) -> A {
    if a.is_null() { b } else { a }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_agrees_with_default() {
        assert!(Vec::<i32>::empty().is_null());
        assert!(String::empty().is_null());
        assert!(Option::<i32>::empty().is_null());
        assert!(HashMap::<u32, u32>::empty().is_null());
    }

    #[test]
    fn bool_is_null_iff_false() {
        assert!(false.is_null());
        assert!(!true.is_null());
    }

    #[test]
    fn tuple_is_null_iff_pointwise_null() {
        assert!(<((), Vec<i32>)>::default().is_null());
        assert!(!(Vec::<i32>::new(), vec![1]).is_null());
    }

    #[test]
    fn if_null_picks_the_matching_branch() {
        assert_eq!(if_null(Vec::<i32>::new(), || "empty", |_| "full"), "empty");
        assert_eq!(if_null(vec![1], || "empty", |_| "full"), "full");
    }

    #[test]
    fn catch_null_falls_back_on_null() {
        assert_eq!(catch_null(Vec::<i32>::new(), vec![1]), vec![1]);
        assert_eq!(catch_null(vec![2], vec![1]), vec![2]);
    }
}

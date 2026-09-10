//! Lists of length at least 2.
//!
//! Mirrors `Agda.Utils.List2`.
//!
//! # Deviation from the Haskell original
//!
//! The Haskell type is `data List2 a = List2 a a [a]` (a raw triple of
//! "first", "second", "rest"). We instead store `(first, rest: List1<T>)`,
//! folding "second" and "rest" into the existing [`crate::List1`]. This
//! keeps `tail` — which the Haskell source calls out as "Safe. O(1)" — a
//! genuine O(1) borrow (`&self.rest`) instead of an allocation, since
//! `List1` already holds "second element plus following elements"
//! contiguously; every other operation has the same asymptotic cost as the
//! Haskell original.
//!
//! Not ported:
//! - The `IsList` instance and its underlying `fromList`/`fromList1`: both
//!   are `__IMPOSSIBLE__`-on-too-short-input unsafe constructors that exist
//!   to satisfy GHC's `OverloadedLists` extension. The safe,
//!   `Option`-returning [`List2::from_vec`]/[`List2::from_list1`] below
//!   supersede them; a caller who has already proven a `Vec`/`List1` is
//!   long enough can use `.expect(...)` on those.
//! - `fromList1Either`/`toList1Either`: Haskell's `Either a (List2 a)`
//!   classifies a `List1` as either a singleton or a genuine `List2`. Rust
//!   has no standard `Either`, and introducing a bespoke two-case enum for
//!   this alone is not worth it for the one call site upstream
//!   (`Agda.Interaction.Library`, not yet ported): a caller can instead
//!   match on `list1.len()` or on `List2::from_list1(list1)` directly.
//! - The hand-written `NFData`/`Show`/`Eq`/`Ord` instances: `#[derive(...)]`
//!   below covers the same ground as GHC's `deriving`.

use crate::list1::List1;

/// A list guaranteed to hold at least two elements.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct List2<T> {
    first: T,
    // The second element and everything after it.
    rest: List1<T>,
}

impl<T> List2<T> {
    /// The raw `List2 a a [a]` constructor.
    pub fn new(first: T, second: T, tail: Vec<T>) -> Self {
        List2 {
            first,
            rest: List1::cons(second, tail),
        }
    }

    /// Safe. O(1). Fails if `v` has fewer than 2 elements.
    pub fn from_vec(v: Vec<T>) -> Option<Self> {
        List1::from_vec(v).and_then(Self::from_list1)
    }

    /// Safe. O(1). Fails if `l` has fewer than 2 elements.
    pub fn from_list1(l: List1<T>) -> Option<Self> {
        let (first, tail) = l.into_head_tail();
        List1::from_vec(tail).map(|rest| List2 { first, rest })
    }

    /// Safe. O(1).
    pub fn head(&self) -> &T {
        &self.first
    }

    /// Safe. O(1).
    pub fn tail(&self) -> &List1<T> {
        &self.rest
    }

    /// The second element. Not present in the Haskell source under this
    /// name (there it is just the pattern-bound `b` in `List2 a b cs`), but
    /// cheap and useful enough to expose directly rather than making every
    /// caller go through `tail().head()`.
    pub fn second(&self) -> &T {
        self.rest.head()
    }

    /// Safe. O(n).
    pub fn init(&self) -> List1<T>
    where
        T: Clone,
    {
        let mut v = Vec::with_capacity(self.rest.len());
        v.push(self.first.clone());
        v.extend(self.rest.init().iter().cloned());
        List1::from_vec(v).expect("List2::init always has at least `first`")
    }

    pub fn len(&self) -> usize {
        1 + self.rest.len()
    }

    /// Always `false`; present so generic code reads uniformly.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn iter(&self) -> impl Iterator<Item = &T> {
        std::iter::once(&self.first).chain(self.rest.iter())
    }

    /// Safe, O(1). The inverse of [`List2::from_list1`].
    pub fn into_list1(self) -> List1<T> {
        List1::cons(self.first, self.rest.into_vec())
    }

    pub fn into_vec(self) -> Vec<T> {
        self.into_list1().into_vec()
    }

    /// O(1). Prepend an element to a [`List1`].
    pub fn cons(x: T, l: List1<T>) -> Self {
        List2 { first: x, rest: l }
    }

    /// O(n). Append an element to a [`List1`].
    pub fn snoc(l: List1<T>, z: T) -> Self {
        let (first, mut tail) = l.into_head_tail();
        tail.push(z);
        List2 {
            first,
            rest: List1::from_vec(tail).expect("List2::snoc always has at least `z`"),
        }
    }

    /// O(length of `xs`). Concatenate two non-empty lists into a `List2`
    /// (the result always has at least 2 elements: one from each side).
    pub fn append(xs: List1<T>, ys: List1<T>) -> Self {
        let (first, tail) = xs.into_head_tail();
        let mut v = tail;
        v.extend(ys.into_vec());
        List2::cons(
            first,
            List1::from_vec(v).expect("List2::append always has at least `ys`"),
        )
    }

    /// Append a plain `Vec` to the end.
    pub fn append_list(self, zs: Vec<T>) -> Self {
        let mut v = self.rest.into_vec();
        v.extend(zs);
        List2 {
            first: self.first,
            rest: List1::from_vec(v).expect("List2::append_list: rest was already non-empty"),
        }
    }

    /// Split at the first element satisfying `p`, consuming `self`.
    pub fn break_at(self, mut p: impl FnMut(&T) -> bool) -> (Vec<T>, Vec<T>) {
        let mut v = self.into_vec();
        let idx = v.iter().position(|x| p(x)).unwrap_or(v.len());
        let tail = v.split_off(idx);
        (v, tail)
    }

    pub fn zip_with<U, V>(self, other: List2<U>, mut f: impl FnMut(T, U) -> V) -> List2<V> {
        let a = f(self.first, other.first);
        let (b1, rest1) = self.rest.into_head_tail();
        let (b2, rest2) = other.rest.into_head_tail();
        let b = f(b1, b2);
        let rest: Vec<V> = rest1.into_iter().zip(rest2).map(|(x, y)| f(x, y)).collect();
        List2::new(a, b, rest)
    }

    pub fn zip<U>(self, other: List2<U>) -> List2<(T, U)> {
        self.zip_with(other, |a, b| (a, b))
    }

    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> List2<U> {
        List2 {
            first: f(self.first),
            rest: self.rest.map(f),
        }
    }
}

impl<T> List2<List1<T>> {
    /// `concat21`: concatenate at least 2 lists of length at least 1.
    pub fn concat21(self) -> List2<T> {
        let xs = self.first;
        let flattened: Vec<T> = self
            .rest
            .into_vec()
            .into_iter()
            .flat_map(List1::into_vec)
            .collect();
        List2::append(
            xs,
            List1::from_vec(flattened)
                .expect("List2::concat21: concatenation of non-empty lists is non-empty"),
        )
    }
}

impl<T> IntoIterator for List2<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.into_vec().into_iter()
    }
}

impl<'a, T> IntoIterator for &'a List2<T> {
    type Item = &'a T;
    type IntoIter = std::iter::Chain<std::iter::Once<&'a T>, std::slice::Iter<'a, T>>;
    fn into_iter(self) -> Self::IntoIter {
        std::iter::once(&self.first).chain(self.rest.iter())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_vec_enforces_minimum_length() {
        assert!(List2::<i32>::from_vec(vec![]).is_none());
        assert!(List2::from_vec(vec![1]).is_none());
        assert!(List2::from_vec(vec![1, 2]).is_some());
        assert!(List2::from_vec(vec![1, 2, 3]).is_some());
    }

    #[test]
    fn head_tail_second_and_len() {
        let l = List2::new(1, 2, vec![3, 4]);
        assert_eq!(*l.head(), 1);
        assert_eq!(*l.second(), 2);
        assert_eq!(l.tail().as_slice(), &[2, 3, 4]);
        assert_eq!(l.len(), 4);
    }

    #[test]
    fn init_drops_the_last_element() {
        let l = List2::new(1, 2, vec![3, 4]);
        assert_eq!(l.init().as_slice(), &[1, 2, 3]);
        let l2 = List2::new(1, 2, vec![]);
        assert_eq!(l2.init().as_slice(), &[1]);
    }

    #[test]
    fn cons_snoc_append() {
        let l1 = crate::list1! {1, 2, 3};
        let l = List2::cons(0, l1.clone());
        assert_eq!(l.into_vec(), vec![0, 1, 2, 3]);

        let l = List2::snoc(l1.clone(), 4);
        assert_eq!(l.into_vec(), vec![1, 2, 3, 4]);

        let a = crate::list1! {1, 2};
        let b = crate::list1! {3, 4, 5};
        let l = List2::append(a, b);
        assert_eq!(l.into_vec(), vec![1, 2, 3, 4, 5]);
    }

    #[test]
    fn append_list_extends_the_tail() {
        let l = List2::new(1, 2, vec![3]).append_list(vec![4, 5]);
        assert_eq!(l.into_vec(), vec![1, 2, 3, 4, 5]);
    }

    #[test]
    fn concat21_flattens() {
        let inner = List2::new(
            crate::list1! {1, 2},
            crate::list1! {3},
            vec![crate::list1! {4, 5}],
        );
        assert_eq!(inner.concat21().into_vec(), vec![1, 2, 3, 4, 5]);
    }

    #[test]
    fn break_at_splits_on_predicate() {
        let l = List2::new(1, 2, vec![3, 4]);
        let (before, after) = l.break_at(|&x| x == 3);
        assert_eq!(before, vec![1, 2]);
        assert_eq!(after, vec![3, 4]);

        let l = List2::new(1, 2, vec![3]);
        let (before, after) = l.break_at(|&x| x == 100);
        assert_eq!(before, vec![1, 2, 3]);
        assert!(after.is_empty());
    }

    #[test]
    fn zip_with_truncates_to_shorter() {
        let a = List2::new(1, 2, vec![3, 4]);
        let b = List2::new("a", "b", vec!["c"]);
        let z = a.zip_with(b, |x, y| format!("{x}{y}"));
        assert_eq!(z.into_vec(), vec!["1a".to_string(), "2b".to_string(), "3c".to_string()]);
    }

    #[test]
    fn from_list1_roundtrips_with_into_list1() {
        let l1 = crate::list1! {1, 2, 3};
        let l2 = List2::from_list1(l1.clone()).unwrap();
        assert_eq!(l2.into_list1(), l1);
    }
}

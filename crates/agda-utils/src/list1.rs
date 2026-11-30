//! Non-empty lists.
//!
//! Mirrors `Agda.Utils.List1`, which re-exports `Data.List.NonEmpty`.  Agda
//! uses this type pervasively to make "at least one" invariants structural
//! (qualified names, telescope bindings, clause groups), and keeping it here
//! preserves those invariants in the port.
//!
//! Unlike the Haskell cons-list, this is backed by a `Vec`, so indexing and
//! `len` are O(1) and the elements are contiguous.

use std::ops::{Deref, Index};

/// A vector guaranteed to hold at least one element.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct List1<T> {
    // Invariant: never empty.  Enforced by every constructor below; the field
    // is private so no other code can violate it.
    inner: Vec<T>,
}

impl<T> List1<T> {
    /// A one-element list.
    pub fn singleton(x: T) -> Self {
        List1 { inner: vec![x] }
    }

    /// `x :| xs`.
    pub fn cons(head: T, tail: Vec<T>) -> Self {
        let mut inner = Vec::with_capacity(tail.len() + 1);
        inner.push(head);
        inner.extend(tail);
        List1 { inner }
    }

    /// Promote a `Vec`, failing on the empty one.
    pub fn from_vec(inner: Vec<T>) -> Option<Self> {
        if inner.is_empty() {
            None
        } else {
            Some(List1 { inner })
        }
    }

    /// Collect an iterator, failing if it yields nothing.
    pub fn from_iter_checked(it: impl IntoIterator<Item = T>) -> Option<Self> {
        Self::from_vec(it.into_iter().collect())
    }

    pub fn head(&self) -> &T {
        &self.inner[0]
    }

    pub fn head_mut(&mut self) -> &mut T {
        &mut self.inner[0]
    }

    pub fn last(&self) -> &T {
        self.inner.last().expect("List1 is non-empty")
    }

    pub fn tail(&self) -> &[T] {
        &self.inner[1..]
    }

    /// The `init` of a non-empty list: everything but the last element.
    pub fn init(&self) -> &[T] {
        &self.inner[..self.inner.len() - 1]
    }

    pub fn len(&self) -> usize {
        self.inner.len()
    }

    /// Always `false`; present so that clippy does not ask for it and so that
    /// generic code reads uniformly.
    pub fn is_empty(&self) -> bool {
        false
    }

    pub fn push(&mut self, x: T) {
        self.inner.push(x);
    }

    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.inner.iter()
    }

    pub fn iter_mut(&mut self) -> std::slice::IterMut<'_, T> {
        self.inner.iter_mut()
    }

    pub fn as_slice(&self) -> &[T] {
        &self.inner
    }

    pub fn into_vec(self) -> Vec<T> {
        self.inner
    }

    pub fn map<U>(self, f: impl FnMut(T) -> U) -> List1<U> {
        List1 {
            inner: self.inner.into_iter().map(f).collect(),
        }
    }

    /// Split into head and tail, consuming the list.
    pub fn into_head_tail(self) -> (T, Vec<T>) {
        let mut it = self.inner.into_iter();
        let head = it.next().expect("List1 is non-empty");
        (head, it.collect())
    }
}

impl<T> Deref for List1<T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        &self.inner
    }
}

impl<T> Index<usize> for List1<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        &self.inner[i]
    }
}

impl<T> IntoIterator for List1<T> {
    type Item = T;
    type IntoIter = std::vec::IntoIter<T>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.into_iter()
    }
}

impl<'a, T> IntoIterator for &'a List1<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.inner.iter()
    }
}

impl<T> From<List1<T>> for Vec<T> {
    fn from(l: List1<T>) -> Vec<T> {
        l.inner
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for List1<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.inner.fmt(f)
    }
}

/// `list1![a, b, c]`, analogous to `vec!`.
#[macro_export]
macro_rules! list1 {
    ($x:expr $(, $rest:expr)* $(,)?) => {
        $crate::List1::from_vec(vec![$x $(, $rest)*]).expect("non-empty")
    };
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_vec_is_rejected() {
        assert!(List1::<u8>::from_vec(vec![]).is_none());
        assert!(List1::from_vec(vec![1]).is_some());
    }

    #[test]
    fn head_tail_init_last() {
        let l = List1::cons(1, vec![2, 3]);
        assert_eq!(*l.head(), 1);
        assert_eq!(l.tail(), &[2, 3]);
        assert_eq!(l.init(), &[1, 2]);
        assert_eq!(*l.last(), 3);
        assert_eq!(l.len(), 3);
    }
}

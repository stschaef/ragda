//! Mirrors `Agda.Utils.Favorites`.
//!
//! Maintains a list of "favorites" under a partial order: inserting a new
//! candidate discards it if an existing favorite already dominates it
//! (`related`), and otherwise keeps it while evicting everything it
//! dominates. Used where several partially-ordered facts are collected and
//! only the maximal (or minimal, depending on the order) ones matter — e.g.
//! collecting a set of incomparable size constraints.
//!
//! # Deviation from the Haskell original
//!
//! `Favorites`' `deriving (Foldable, Null, Singleton a, Functor)` becomes a
//! handful of inherent methods and [`crate::null::Null`]/[`crate::singleton::Singleton`]
//! impls rather than derived instances, since Rust has no derive for
//! "delegate to the wrapped `Vec`". `Favorites` is `PartialEq`/`Eq` by
//! sorting into a `BTreeSet` first (matching upstream's comment about the
//! cost of that check), so [`Favorites::eq`] requires `Ord`, not just the
//! [`Comparable`] partial order used for insertion.

use crate::null::Null;
use crate::partial_ord::{Comparable, POAny, POEQ, POGE, POGT, POLE, POLT};
use crate::singleton::Singleton;
use std::collections::BTreeSet;

/// A list of pairwise-incomparable favorites: `Agda.Utils.Favorites.Favorites`.
#[derive(Clone, Debug)]
pub struct Favorites<A> {
    list: Vec<A>,
}

// Written by hand rather than `#[derive(Default)]`: the derive macro adds an
// `A: Default` bound even though `Vec<A>` needs none, which would needlessly
// stop `Favorites<A>` from being `Null` for a payload with no `Default`.
impl<A> Default for Favorites<A> {
    fn default() -> Self {
        Favorites { list: Vec::new() }
    }
}

/// Result of comparing a candidate with the current favorites:
/// `Agda.Utils.Favorites.CompareResult`.
pub enum CompareResult<A> {
    /// The candidate dominates `dominated` and is incomparable with (or, in
    /// the empty case, is simply added alongside) `not_dominated`.
    Dominates {
        dominated: Vec<A>,
        not_dominated: Vec<A>,
    },
    /// The candidate is dominated by an existing favorite.
    IsDominated { dominator: A },
}

impl<A> Favorites<A> {
    pub fn new() -> Self {
        Favorites { list: Vec::new() }
    }

    pub fn to_vec(self) -> Vec<A> {
        self.list
    }

    pub fn as_slice(&self) -> &[A] {
        &self.list
    }

    pub fn iter(&self) -> std::slice::Iter<'_, A> {
        self.list.iter()
    }

    pub fn len(&self) -> usize {
        self.list.len()
    }

    pub fn is_empty(&self) -> bool {
        self.list.is_empty()
    }
}

impl<A> IntoIterator for Favorites<A> {
    type Item = A;
    type IntoIter = std::vec::IntoIter<A>;
    fn into_iter(self) -> Self::IntoIter {
        self.list.into_iter()
    }
}

impl<A> Null for Favorites<A> {
    fn is_null(&self) -> bool {
        self.list.is_empty()
    }
}

impl<A> Singleton for Favorites<A> {
    type Elem = A;
    fn singleton(el: A) -> Self {
        Favorites { list: vec![el] }
    }
}

impl<A: Ord + Clone> PartialEq for Favorites<A> {
    fn eq(&self, other: &Self) -> bool {
        // Equality checking is expensive on purpose: we sort first, since
        // `Favorites` does not maintain any particular order.
        let a: BTreeSet<A> = self.list.iter().cloned().collect();
        let b: BTreeSet<A> = other.list.iter().cloned().collect();
        a == b
    }
}
impl<A: Ord + Clone> Eq for Favorites<A> {}

/// `compareWithFavorites`: compare a candidate with the current favorites.
/// Less is better (more dominant), matching the [`Comparable`] convention
/// used for [`POLT`]/[`POLE`].
pub fn compare_with_favorites<A: Comparable + Clone>(a: &A, favs: &Favorites<A>) -> CompareResult<A> {
    fn loop_<A: Comparable + Clone>(a: &A, rest: &[A]) -> CompareResult<A> {
        match rest.split_first() {
            None => CompareResult::Dominates { dominated: vec![], not_dominated: vec![] },
            Some((b, bs)) => match a.comparable(b) {
                // `a` is a new favorite; `b` is outperformed.
                POLT | POLE => match loop_(a, bs) {
                    CompareResult::Dominates { mut dominated, not_dominated } => {
                        dominated.insert(0, b.clone());
                        CompareResult::Dominates { dominated, not_dominated }
                    }
                    r @ CompareResult::IsDominated { .. } => r,
                },
                // `b` is at least as good as `a`; `a` is dominated.
                POEQ | POGE | POGT => CompareResult::IsDominated { dominator: b.clone() },
                // Unrelated: keep looking.
                POAny => match loop_(a, bs) {
                    CompareResult::Dominates { dominated, mut not_dominated } => {
                        not_dominated.insert(0, b.clone());
                        CompareResult::Dominates { dominated, not_dominated }
                    }
                    r @ CompareResult::IsDominated { .. } => r,
                },
            },
        }
    }
    loop_(a, &favs.list)
}

/// `insertCompared`: given the result of [`compare_with_favorites`], perform
/// the insertion.
pub fn insert_compared<A>(a: A, current: Favorites<A>, result: CompareResult<A>) -> Favorites<A> {
    match result {
        CompareResult::Dominates { not_dominated, .. } => {
            let mut list = Vec::with_capacity(not_dominated.len() + 1);
            list.push(a);
            list.extend(not_dominated);
            Favorites { list }
        }
        CompareResult::IsDominated { .. } => current,
    }
}

/// `insert`: compare, then insert accordingly.
pub fn insert<A: Comparable + Clone>(a: A, favs: Favorites<A>) -> Favorites<A> {
    let result = compare_with_favorites(&a, &favs);
    insert_compared(a, favs, result)
}

/// `union`: insert all favorites of the first list into the second.
pub fn union<A: Comparable + Clone>(new: Favorites<A>, mut old: Favorites<A>) -> Favorites<A> {
    // `List.foldr insert bs as`: fold from the right so earlier elements of
    // `new` end up favored the same way upstream's `foldr` does.
    for a in new.list.into_iter().rev() {
        old = insert(a, old);
    }
    old
}

/// `fromList`: construct favorites from a partial order, left to right. The
/// result depends on order for equal elements: earlier elements are favored.
pub fn from_list<A: Comparable + Clone>(xs: impl IntoIterator<Item = A>) -> Favorites<A> {
    let mut favs = Favorites::new();
    for a in xs {
        favs = insert(a, favs);
    }
    favs
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::partial_ord::comparable_ord;

    #[derive(Clone, Copy, PartialEq, Eq, Ord, PartialOrd, Debug)]
    struct Nat(i64);

    impl Comparable for Nat {
        fn comparable(&self, other: &Self) -> crate::partial_ord::PartialOrdering {
            comparable_ord(&self.0, &other.0)
        }
    }

    #[test]
    fn smaller_element_evicts_larger_favorites() {
        // Under this order, smaller is "more dominant" (POLT beats).
        let favs = from_list([Nat(5), Nat(3), Nat(7)]);
        // 3 dominates 5 and 7 (both greater), so only 3 should survive.
        assert_eq!(favs.as_slice(), &[Nat(3)]);
    }

    #[test]
    fn a_larger_candidate_is_rejected() {
        let favs = from_list([Nat(3)]);
        let favs = insert(Nat(5), favs);
        assert_eq!(favs.as_slice(), &[Nat(3)]);
    }

    #[test]
    fn empty_favorites_is_null() {
        assert!(Favorites::<Nat>::new().is_null());
        assert!(!from_list([Nat(1)]).is_null());
    }

    #[test]
    fn singleton_builds_one_favorite() {
        let favs = Favorites::singleton(Nat(9));
        assert_eq!(favs.as_slice(), &[Nat(9)]);
    }

    #[test]
    fn equality_ignores_order() {
        // `Favorites` equality sorts before comparing (see the module
        // deviation note), so two differently-ordered lists of the same
        // elements are equal even though `Favorites` never sorts on insert.
        let a = Favorites { list: vec![Nat(1), Nat(2), Nat(3)] };
        let b = Favorites { list: vec![Nat(3), Nat(1), Nat(2)] };
        assert_eq!(a, b);
        let c = Favorites { list: vec![Nat(1), Nat(2)] };
        assert_ne!(a, c);
    }
}

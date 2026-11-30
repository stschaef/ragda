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
//!
//! Upstream's `Favorites` constructor is exported, so any caller can build one
//! from a list that is not an antichain and silently break every later
//! comparison. Here the field is private and the one way to build a
//! `Favorites` from a list that has *already* been established to be an
//! antichain is [`Favorites::from_antichain`], which re-checks the property
//! with a [`debug_assert!`]. See that function's documentation for why the
//! check is debug-only.
//!
//! [`compare_with_favorites`] is a loop rather than upstream's recursion over
//! the list: the recursion depth would be the number of favorites, which for
//! the termination checker's call-matrix sets is user-controlled.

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

impl<A: Comparable> Favorites<A> {
    /// Build a `Favorites` from a list that is **already** pairwise
    /// incomparable, without re-running the `O(n²)` comparison that
    /// [`from_list`] would.
    ///
    /// This is a *trusted* entry point: nothing in the type stops a caller
    /// from passing a list with a dominated element in it, and the result
    /// would then violate the antichain invariant silently — every subsequent
    /// [`insert`] would compare against a favorite that should not have been
    /// there. Two things guard it:
    ///
    /// * a [`debug_assert!`] of [`is_antichain`], so a wrong caller fails
    ///   loudly in every test run and debug build; and
    /// * the fact that the only place in the tree that legitimately has such a
    ///   list — the pair returned by [`compare_favorites`] — does not need
    ///   this function at all, because [`compare_favorites`] and
    ///   [`union_compared`] already return `Favorites`. That is the "make the
    ///   contract impossible to get wrong" half: the trusted list never
    ///   escapes this module on the path that matters.
    ///
    /// The check is not made unconditional because it is quadratic, and this
    /// function exists precisely to avoid a quadratic pass; a release-mode
    /// check would make it pointless. A caller who wants the check in release
    /// can call [`is_antichain`] itself, or use [`from_list`], which is
    /// correct for *any* input.
    ///
    /// # Panics
    ///
    /// In debug builds, if `list` is not pairwise incomparable.
    #[must_use]
    pub fn from_antichain(list: Vec<A>) -> Favorites<A> {
        debug_assert!(
            is_antichain(&list),
            "Favorites::from_antichain called with a list that is not an antichain"
        );
        Favorites { list }
    }
}

/// Are these elements pairwise incomparable, i.e. is this a valid
/// [`Favorites`] list?
///
/// The invariant that [`insert`] maintains: no favorite is related to another
/// in any way, not even by [`POEQ`] (an equal element would have been dropped
/// on insertion). `O(n²)`.
pub fn is_antichain<A: Comparable>(list: &[A]) -> bool {
    list.iter().enumerate().all(|(i, a)| {
        list[i + 1..].iter().all(|b| a.comparable(b) == POAny && b.comparable(a) == POAny)
    })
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
///
/// Upstream's `loop` recurses down the list and assembles the two output lists
/// on the way back up; this loop walks it once and appends, which gives the
/// same two lists in the same order — upstream conses the head onto the result
/// of the tail, so both lists are in the order of `favs` either way — while
/// keeping the stack depth constant. Note that `IsDominated` still wins
/// immediately and throws away whatever was accumulated, exactly as upstream's
/// `dominates`/`doesnotd` do when they meet an `IsDominated` from the tail.
pub fn compare_with_favorites<A: Comparable + Clone>(a: &A, favs: &Favorites<A>) -> CompareResult<A> {
    let mut dominated: Vec<A> = Vec::new();
    let mut not_dominated: Vec<A> = Vec::new();
    for b in &favs.list {
        match a.comparable(b) {
            // `a` is a new favorite; `b` is outperformed.
            POLT | POLE => dominated.push(b.clone()),
            // `b` is at least as good as `a`; `a` is dominated.
            POEQ | POGE | POGT => return CompareResult::IsDominated { dominator: b.clone() },
            // Unrelated: keep looking.
            POAny => not_dominated.push(b.clone()),
        }
    }
    CompareResult::Dominates { dominated, not_dominated }
}

/// `compareFavorites new old`: discard the new favorites that are dominated by
/// the old ones, and vice versa. Skewed conservatively — faithful to the old
/// favorites.
///
/// Returns `(new', old')`: the genuinely new favorites, in the order of `new`,
/// and the surviving old ones, in the order of `old`. Neither half alone is
/// the updated set; [`union_compared`] puts them back together.
///
/// `Agda.Termination.CallGraph`'s `combineNewOld` is the caller: `new'` is
/// what the completion step actually learned, and its emptiness is the
/// fixed-point test.
pub fn compare_favorites<A: Comparable + Clone>(
    new: &Favorites<A>,
    old: &Favorites<A>,
) -> (Favorites<A>, Favorites<A>) {
    let mut kept: Vec<A> = Vec::new();
    let mut current: Favorites<A> = old.clone();
    for a in &new.list {
        match compare_with_favorites(a, &current) {
            // Better: keep `a`, and drop the old ones it dominates.
            CompareResult::Dominates { not_dominated, .. } => {
                kept.push(a.clone());
                // A subset of an antichain is an antichain, so this needs no
                // check (and `from_antichain`'s debug check would make the
                // whole function cubic).
                current = Favorites { list: not_dominated };
            }
            // Not better: drop `a`.
            CompareResult::IsDominated { .. } => {}
        }
    }
    // Likewise: `kept` is a sublist of `new`, which is an antichain.
    (Favorites { list: kept }, current)
}

/// `unionCompared`: reassemble the pair produced by [`compare_favorites`].
///
/// This is a plain concatenation and *not* a [`union`]: the two halves have
/// already been compared against each other, so no further comparison is
/// needed — nor would one be correct, since `union` favours its second
/// argument on ties.
#[must_use]
pub fn union_compared<A>(compared: (Favorites<A>, Favorites<A>)) -> Favorites<A> {
    let (new, old) = compared;
    let mut list = new.list;
    list.extend(old.list);
    Favorites { list }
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

    /// Incomparable under the order below: neither divides the other.
    #[derive(Clone, Copy, PartialEq, Eq, Ord, PartialOrd, Debug)]
    struct Div(i64);

    impl Comparable for Div {
        fn comparable(&self, other: &Self) -> crate::partial_ord::PartialOrdering {
            match (self.0 % other.0 == 0, other.0 % self.0 == 0) {
                (true, true) => POEQ,
                // Being a multiple is "worse": less is better.
                (true, false) => POGT,
                (false, true) => POLT,
                (false, false) => POAny,
            }
        }
    }

    #[test]
    fn compare_favorites_drops_the_dominated_on_both_sides() {
        // 2 dominates 4 (2 divides 4), 3 is incomparable with both.
        let new = Favorites { list: vec![Div(2)] };
        let old = Favorites { list: vec![Div(4), Div(3)] };
        let (new_, old_) = compare_favorites(&new, &old);
        assert_eq!(new_.as_slice(), &[Div(2)]);
        assert_eq!(old_.as_slice(), &[Div(3)]);

        // The other way round: 4 is dominated by 2, so nothing is new.
        let (new_, old_) = compare_favorites(&old, &new);
        assert_eq!(new_.as_slice(), &[Div(3)]);
        assert_eq!(old_.as_slice(), &[Div(2)]);
    }

    #[test]
    fn compare_favorites_is_faithful_to_the_old_favorites() {
        // Equal elements: the old one wins, because `POEQ` is `IsDominated`.
        let new = Favorites { list: vec![Div(6)] };
        let old = Favorites { list: vec![Div(6)] };
        let (new_, old_) = compare_favorites(&new, &old);
        assert!(new_.is_empty());
        assert_eq!(old_.len(), 1);
    }

    #[test]
    fn compare_favorites_preserves_the_input_order() {
        let new = Favorites { list: vec![Div(5), Div(7), Div(11)] };
        let old = Favorites { list: vec![Div(13), Div(17)] };
        let (new_, old_) = compare_favorites(&new, &old);
        assert_eq!(new_.as_slice(), &[Div(5), Div(7), Div(11)]);
        assert_eq!(old_.as_slice(), &[Div(13), Div(17)]);
    }

    #[test]
    fn union_compared_concatenates_new_then_old() {
        let compared = compare_favorites(
            &Favorites { list: vec![Div(2)] },
            &Favorites { list: vec![Div(4), Div(3)] },
        );
        let all = union_compared(compared);
        assert_eq!(all.as_slice(), &[Div(2), Div(3)]);
        assert!(is_antichain(all.as_slice()));
    }

    #[test]
    fn compare_then_union_is_an_antichain_and_agrees_with_union_as_a_set() {
        let new = Favorites { list: vec![Div(2), Div(9)] };
        let old = Favorites { list: vec![Div(4), Div(3), Div(5)] };
        let all = union_compared(compare_favorites(&new, &old));
        assert!(is_antichain(all.as_slice()));
        // 2 evicts 4; 3 dominates 9; 5 survives.
        assert_eq!(union(new, old), all);
    }

    #[test]
    fn from_antichain_keeps_the_list_as_given() {
        let favs = Favorites::from_antichain(vec![Div(3), Div(5)]);
        assert_eq!(favs.as_slice(), &[Div(3), Div(5)]);
        // `from_list` builds the same *set* but reverses, since `insert`
        // prepends — as it does upstream.
        assert_eq!(from_list([Div(3), Div(5)]).as_slice(), &[Div(5), Div(3)]);
    }

    #[test]
    fn is_antichain_rejects_a_dominated_element() {
        assert!(is_antichain::<Div>(&[]));
        assert!(is_antichain(&[Div(7)]));
        assert!(is_antichain(&[Div(3), Div(5)]));
        assert!(!is_antichain(&[Div(2), Div(4)]));
        assert!(!is_antichain(&[Div(4), Div(2)]));
        assert!(!is_antichain(&[Div(6), Div(6)]));
    }

    #[test]
    #[should_panic(expected = "not an antichain")]
    #[cfg(debug_assertions)]
    fn from_antichain_rejects_a_non_antichain_in_debug_builds() {
        let _ = Favorites::from_antichain(vec![Div(2), Div(4)]);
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

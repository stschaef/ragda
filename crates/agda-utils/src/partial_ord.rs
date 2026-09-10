//! Mirrors `Agda.Utils.PartialOrd`.
//!
//! Decidable partial orders with a *result* richer than a three-way
//! `Ordering`: two values can be related in several ways at once (`<=`
//! subsumes both `<` and `=`), or not comparable at all. This underlies the
//! modality/relevance lattices and the termination-checker's call matrices,
//! both of which need "definitely decreasing", "definitely not increasing",
//! and "no information" to be distinguishable outcomes of a single
//! comparison.
//!
//! # Deviation from the Haskell original
//!
//! The type class is named [`Comparable`], not `PartialOrd`: that name is
//! taken by `std::cmp::PartialOrd`, whose `<=` already means something
//! different (a `bool`, not a [`PartialOrdering`]) and which many of the
//! types below (starting with [`PartialOrdering`] itself) also derive. The
//! method keeps its Haskell name, `comparable`. This mirrors the same
//! renaming already made ahead of this module landing, in
//! `agda_syntax::common::support` (see that module's deviation note); once
//! that crate switches to importing from here the two names line up exactly.
//! Per the usual convention, the constructors of [`PartialOrdering`] keep
//! their Haskell spelling (`POLT`, not `Lt`).
//!
//! `type Comparable a = a -> a -> PartialOrdering` (the Haskell type synonym
//! for the comparison function itself) has no Rust counterpart worth naming
//! separately from the trait method's signature.

use std::cmp::Ordering;
use std::collections::BTreeSet;

/// The result of comparing two things of the same type: `Agda.Utils.PartialOrd.PartialOrdering`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PartialOrdering {
    /// Less than.
    POLT,
    /// Less or equal than.
    POLE,
    /// Equal.
    POEQ,
    /// Greater or equal.
    POGE,
    /// Greater than.
    POGT,
    /// No information (incomparable).
    POAny,
}

pub use PartialOrdering::{POAny, POEQ, POGE, POGT, POLE, POLT};

/// Every [`PartialOrdering`], in declaration order.
pub const ALL: [PartialOrdering; 6] = [POLT, POLE, POEQ, POGE, POGT, POAny];

/// `leqPO`: comparing the *information content* of two [`PartialOrdering`]s.
/// More precise information is smaller. Reflexive.
pub fn leq_po(a: PartialOrdering, b: PartialOrdering) -> bool {
    match (a, b) {
        (_, POAny) => true,
        (POLT, POLT | POLE) => true,
        (POLE, POLE) => true,
        (POEQ, POLE | POEQ | POGE) => true,
        (POGE, POGE) => true,
        (POGT, POGT | POGE) => true,
        _ => false,
    }
}

/// `oppPO`: `related a o b` iff `related b (oppPO o) a`.
pub fn opp_po(a: PartialOrdering) -> PartialOrdering {
    match a {
        POLT => POGT,
        POLE => POGE,
        POEQ => POEQ,
        POGE => POLE,
        POGT => POLT,
        POAny => POAny,
    }
}

/// `orPO`: pick the least information of the two. Used for the dominance
/// ordering on tuples. Associative, commutative, idempotent, dominant
/// element `POAny`, no unit.
pub fn or_po(a: PartialOrdering, b: PartialOrdering) -> PartialOrdering {
    match (a, b) {
        (POAny, _) => POAny,
        (POLT, POLT) => POLT,
        (POLT, POLE | POEQ) => POLE,
        (POLE, POLT | POLE | POEQ) => POLE,
        (POEQ, POLT | POLE) => POLE,
        (POEQ, POEQ) => POEQ,
        (POEQ, POGE | POGT) => POGE,
        (POGE, POEQ | POGE | POGT) => POGE,
        (POGT, POEQ | POGE) => POGE,
        (POGT, POGT) => POGT,
        _ => POAny,
    }
}

/// `seqPO`: chains (transitivity), `x R y S z`. Associative, commutative,
/// idempotent, dominant element `POAny`, unit `POEQ`.
pub fn seq_po(a: PartialOrdering, b: PartialOrdering) -> PartialOrdering {
    match (a, b) {
        (POAny, _) => POAny,
        (POEQ, p) => p,
        (POLT, POLT | POLE | POEQ) => POLT,
        (POLE, POLT) => POLT,
        (POLE, POLE | POEQ) => POLE,
        (POGE, POEQ | POGE) => POGE,
        (POGE, POGT) => POGT,
        (POGT, POEQ | POGE | POGT) => POGT,
        _ => POAny,
    }
}

/// `fromOrdering`.
pub fn from_ordering(o: Ordering) -> PartialOrdering {
    match o {
        Ordering::Less => POLT,
        Ordering::Equal => POEQ,
        Ordering::Greater => POGT,
    }
}

/// `fromOrderings`: a non-empty disjunction of `Ordering`s.
///
/// # Panics
/// If the iterator is empty, matching the partial `foldr1` upstream.
pub fn from_orderings(os: impl IntoIterator<Item = Ordering>) -> PartialOrdering {
    os.into_iter()
        .map(from_ordering)
        .reduce(or_po)
        .expect("fromOrderings: empty list")
}

/// `toOrderings`: a [`PartialOrdering`] is a disjunction of `Ordering`s.
pub fn to_orderings(p: PartialOrdering) -> Vec<Ordering> {
    match p {
        POLT => vec![Ordering::Less],
        POLE => vec![Ordering::Less, Ordering::Equal],
        POEQ => vec![Ordering::Equal],
        POGE => vec![Ordering::Equal, Ordering::Greater],
        POGT => vec![Ordering::Greater],
        POAny => vec![Ordering::Less, Ordering::Equal, Ordering::Greater],
    }
}

/// Decidable partial orderings: `Agda.Utils.PartialOrd.PartialOrd`. Renamed
/// to `Comparable`; see the module deviation note.
pub trait Comparable {
    /// `comparable`.
    fn comparable(&self, other: &Self) -> PartialOrdering;
}

/// `comparableOrd`: any total order is a partial order.
pub fn comparable_ord<A: Ord>(x: &A, y: &A) -> PartialOrdering {
    from_ordering(x.cmp(y))
}

/// `related a o b`: is `comparable a b` contained in `o`?
pub fn related<A: Comparable>(a: &A, o: PartialOrdering, b: &A) -> bool {
    leq_po(a.comparable(b), o)
}

impl Comparable for i64 {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        comparable_ord(self, other)
    }
}

impl Comparable for usize {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        comparable_ord(self, other)
    }
}

impl Comparable for () {
    fn comparable(&self, _other: &Self) -> PartialOrdering {
        POEQ
    }
}

/// `Nothing`/`Just _` are unrelated; same shape as `Either () a`.
impl<A: Comparable> Comparable for Option<A> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        match (self, other) {
            (None, None) => POEQ,
            (None, Some(_)) | (Some(_), None) => POAny,
            (Some(x), Some(y)) => x.comparable(y),
        }
    }
}

/// Disjoint sums: `Ok _`/`Err _` are unrelated.
impl<A: Comparable, E: Comparable> Comparable for Result<A, E> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        match (self, other) {
            (Err(x), Err(y)) => x.comparable(y),
            (Err(_), Ok(_)) | (Ok(_), Err(_)) => POAny,
            (Ok(x), Ok(y)) => x.comparable(y),
        }
    }
}

/// Pointwise partial ordering for pairs: `related (x1,x2) o (y1,y2)` iff
/// `related x1 o x2` and `related y1 o y2`.
impl<A: Comparable, B: Comparable> Comparable for (A, B) {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        or_po(self.0.comparable(&other.0), self.1.comparable(&other.1))
    }
}

/// Pointwise comparison of same-length slices.
///
/// `Agda.Utils.PartialOrd.Pointwise`. There are other partial orderings for
/// lists (prefix, sublist, subset, lexicographic, simultaneous order); this
/// is specifically the pointwise one, hence the wrapper rather than a direct
/// `impl<A> Comparable for [A]`.
pub struct Pointwise<'a, A>(pub &'a [A]);

impl<A: Comparable> Comparable for Pointwise<'_, A> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        // We need an accumulator since `or_po` has no neutral element.
        let mut acc: Option<PartialOrdering> = None;
        let mut xs = self.0.iter();
        let mut ys = other.0.iter();
        loop {
            match (xs.next(), ys.next()) {
                (None, None) => return acc.unwrap_or(POEQ),
                (None, Some(_)) | (Some(_), None) => return POAny,
                (Some(x), Some(y)) => {
                    let o = x.comparable(y);
                    let combined = match acc {
                        None => o,
                        Some(prev) => or_po(o, prev),
                    };
                    if combined == POAny {
                        return POAny;
                    }
                    acc = Some(combined);
                }
            }
        }
    }
}

/// Sublist ordering for ordered slices (must already be sorted ascending).
///
/// `Agda.Utils.PartialOrd.Inclusion`.
pub struct Inclusion<'a, A>(pub &'a [A]);

impl<A: Ord> Comparable for Inclusion<'_, A> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        // Merge-like walk with an accumulator so we can short-cut once
        // incomparable.
        fn merge<A: Ord>(mut o: PartialOrdering, xs: &[A], ys: &[A]) -> PartialOrdering {
            let (mut xs, mut ys) = (xs, ys);
            loop {
                if o == POAny {
                    return POAny;
                }
                match (xs.split_first(), ys.split_first()) {
                    (None, None) => return o,
                    (None, Some(_)) => return seq_po(o, POLT),
                    (Some(_), None) => return seq_po(o, POGT),
                    (Some((x, xs2)), Some((y, ys2))) => match x.cmp(y) {
                        // xs has an element ys does not have => POGT.
                        Ordering::Less => {
                            o = seq_po(o, POGT);
                            xs = xs2;
                        }
                        // equal elements cancel.
                        Ordering::Equal => {
                            xs = xs2;
                            ys = ys2;
                        }
                        // ys has an element xs does not have => POLT.
                        Ordering::Greater => {
                            o = seq_po(o, POLT);
                            ys = ys2;
                        }
                    },
                }
            }
        }
        merge(POEQ, self.0, other.0)
    }
}

/// Sets are partially ordered by inclusion.
pub fn comparable_set_inclusion<A: Ord + Clone>(s: &BTreeSet<A>, t: &BTreeSet<A>) -> PartialOrdering {
    let xs: Vec<A> = s.iter().cloned().collect();
    let ys: Vec<A> = t.iter().cloned().collect();
    Inclusion(&xs).comparable(&Inclusion(&ys))
}

/// `PartialOrdering` is itself partially ordered: less is "less general"
/// (more precise), with `POAny` on top.
impl Comparable for PartialOrdering {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        match (*self, *other) {
            (POAny, POAny) => POEQ,
            (POAny, _) => POGT,
            (_, POAny) => POLT,
            (POLE, POLE) => POEQ,
            (POLE, POLT) => POGT,
            (POLE, POEQ) => POGT,
            (POGE, POGE) => POEQ,
            (POGE, POGT) => POGT,
            (POGE, POEQ) => POGT,
            (POLT, POLT) => POEQ,
            (POLT, POLE) => POLT,
            (POEQ, POEQ) => POEQ,
            (POEQ, POLE) => POLT,
            (POEQ, POGE) => POLT,
            (POGT, POGT) => POEQ,
            (POGT, POGE) => POLT,
            _ => POAny,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leq_po_is_reflexive() {
        for p in ALL {
            assert!(leq_po(p, p), "{p:?}");
        }
    }

    #[test]
    fn opp_po_is_an_involution() {
        for p in ALL {
            assert_eq!(opp_po(opp_po(p)), p);
        }
    }

    #[test]
    fn or_po_is_commutative_idempotent_with_dominant_any() {
        for a in ALL {
            assert_eq!(or_po(a, a), a);
            assert_eq!(or_po(a, POAny), POAny);
            for b in ALL {
                assert_eq!(or_po(a, b), or_po(b, a));
            }
        }
    }

    #[test]
    fn seq_po_is_a_monoid_with_unit_eq() {
        for a in ALL {
            assert_eq!(seq_po(a, POEQ), a);
            assert_eq!(seq_po(POEQ, a), a);
            for b in ALL {
                for c in ALL {
                    assert_eq!(seq_po(seq_po(a, b), c), seq_po(a, seq_po(b, c)));
                }
            }
        }
    }

    #[test]
    fn to_orderings_agrees_with_leq_po() {
        for p in ALL {
            for q in ALL {
                let contained = to_orderings(p).iter().all(|o| to_orderings(q).contains(o));
                assert_eq!(leq_po(p, q), contained, "{p:?} {q:?}");
            }
        }
    }

    #[test]
    fn option_none_and_some_are_incomparable() {
        assert_eq!(None::<i64>.comparable(&Some(1)), POAny);
        assert_eq!(Some(1i64).comparable(&Some(1)), POEQ);
        assert_eq!(Some(1i64).comparable(&Some(2)), POLT);
    }

    #[test]
    fn tuple_comparable_is_pointwise_or() {
        let a = (1i64, 5i64);
        let b = (2i64, 5i64);
        // first component POLT, second POEQ => POLE (or_po POLT POEQ = POLE).
        assert_eq!(a.comparable(&b), POLE);
    }

    #[test]
    fn pointwise_requires_equal_length() {
        let xs = [1i64, 2, 3];
        let ys = [1i64, 2];
        assert_eq!(Pointwise(&xs).comparable(&Pointwise(&ys)), POAny);
        assert_eq!(Pointwise(&xs).comparable(&Pointwise(&xs)), POEQ);
    }

    #[test]
    fn inclusion_orders_sorted_slices_by_subset() {
        let xs = [1i64, 2, 3];
        let ys = [1i64, 3];
        // ys is a subset of xs: xs has more elements => POGT (ys < xs).
        assert_eq!(Inclusion(&xs).comparable(&Inclusion(&ys)), POGT);
        assert_eq!(Inclusion(&ys).comparable(&Inclusion(&xs)), POLT);
        assert_eq!(Inclusion(&xs).comparable(&Inclusion(&xs)), POEQ);
    }

    #[test]
    fn inclusion_disjoint_is_incomparable() {
        let xs = [1i64, 2];
        let ys = [3i64, 4];
        assert_eq!(Inclusion(&xs).comparable(&Inclusion(&ys)), POAny);
    }

    #[test]
    fn partial_ordering_itself_has_any_on_top() {
        for p in ALL {
            assert_eq!(p.comparable(&POAny), if p == POAny { POEQ } else { POLT });
        }
    }
}

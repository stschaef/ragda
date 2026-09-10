//! Small utility classes that `Agda.Syntax.Common` builds on.
//!
//! These correspond to `Agda.Utils.Null`, `Agda.Utils.Boolean`,
//! `Agda.Utils.PartialOrd`, `Agda.Utils.POMonoid` and the `Decoration` class
//! of `Agda.Utils.Functor`.
//!
//! # Deviation from the Haskell original
//!
//! Upstream these live in `Agda.Utils.*`, i.e. in the `agda_utils` crate.  They
//! are defined here, and re-exported from [`crate::common`], because
//! `Agda.Syntax.Common` cannot be stated without them and the `agda_utils`
//! port does not carry them yet.  When `agda_utils::null` and friends land,
//! these definitions move there unchanged and `common` re-exports them from
//! their new home; nothing in the public surface of `common` changes.
//!
//! Two renamings:
//!
//! * `Agda.Utils.PartialOrd.PartialOrd` becomes [`Comparable`].  The Haskell
//!   name would collide with `std::cmp::PartialOrd` in the flat re-export that
//!   `common` presents, and a glob-importing module could then no longer name
//!   the standard trait.  The method keeps its name, `comparable`.
//! * `Semigroup`/`Monoid` on `UnderComposition`/`UnderAddition` become the
//!   inherent operations of [`POSemigroup`]/[`POMonoid`] (`compose`/`unit`),
//!   since Rust has no `Semigroup` in the prelude to hang them off.

/* -------------------------------------------------------------------------- */
/* Null                                                                       */
/* -------------------------------------------------------------------------- */

/// Types with a distinguished empty value, `Agda.Utils.Null.Null`.
///
/// `empty` is Rust's [`Default`]; only `null` has to be given.  Note that
/// `null` is *not* always `self == Self::empty()`: several types here (for
/// instance `Quantity`) consider a value null only when it carries no
/// information at all, not even a range.
pub trait Null: Default {
    /// `empty`.
    fn empty() -> Self {
        Self::default()
    }

    /// `null`.
    fn null(&self) -> bool;
}

impl<T> Null for Option<T> {
    fn null(&self) -> bool {
        self.is_none()
    }
}

impl<T> Null for Vec<T> {
    fn null(&self) -> bool {
        self.is_empty()
    }
}

impl Null for String {
    fn null(&self) -> bool {
        self.is_empty()
    }
}

impl Null for crate::position::Range {
    fn null(&self) -> bool {
        self.is_none()
    }
}

impl<T: Ord> Null for std::collections::BTreeSet<T> {
    fn null(&self) -> bool {
        self.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* Boolean                                                                    */
/* -------------------------------------------------------------------------- */

/// `Agda.Utils.Boolean.Boolean`: two-element types built from a `bool`.
pub trait Boolean {
    fn from_bool(b: bool) -> Self;
}

/// `Agda.Utils.Boolean.IsBool`: two-element types projected onto a `bool`.
pub trait IsBool {
    fn to_bool(&self) -> bool;
}

/* -------------------------------------------------------------------------- */
/* Decoration                                                                 */
/* -------------------------------------------------------------------------- */

/// A one-hole wrapper around a payload: `Agda.Utils.Functor.Decoration`.
///
/// # Deviation from the Haskell original
///
/// `traverseF` needs the wrapper as a higher-kinded variable.  Rust expresses
/// the same thing with a generic associated type: [`Decoration::Mapped`] is the
/// wrapper re-applied to a new payload, so `dmap` is `fmap` for the decoration
/// and `dget` is the projection.  The applicative `traverseF` is recovered by
/// `dmap`ping into whichever effect the caller wants.
pub trait Decoration {
    /// The decorated thing.
    type Inner;
    /// This decoration applied to another payload type.
    type Mapped<B>;

    /// `dget`.
    fn dget(&self) -> &Self::Inner;

    /// `dmap` / `fmap`.
    fn dmap<B>(self, f: impl FnOnce(Self::Inner) -> B) -> Self::Mapped<B>;
}

/* -------------------------------------------------------------------------- */
/* Partial orders                                                             */
/* -------------------------------------------------------------------------- */

/// The result of comparing two things of the same type.
///
/// `Agda.Utils.PartialOrd.PartialOrdering`.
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

/// Every `PartialOrdering`, in declaration order.
pub const ALL_PARTIAL_ORDERINGS: [PartialOrdering; 6] = [POLT, POLE, POEQ, POGE, POGT, POAny];

/// Comparing the information content: more precise information is smaller.
///
/// `leqPO`.  Reflexive.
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

/// `orPO`: pick the least information of the two.
///
/// Associative, commutative and idempotent, with dominant element `POAny` and
/// no unit.  This is what gives the dominance ordering on tuples.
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

/// `seqPO`: chain `x R y S z` (transitivity).
///
/// Associative, commutative and idempotent, with dominant element `POAny` and
/// unit `POEQ`.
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
pub fn from_ordering(o: std::cmp::Ordering) -> PartialOrdering {
    match o {
        std::cmp::Ordering::Less => POLT,
        std::cmp::Ordering::Equal => POEQ,
        std::cmp::Ordering::Greater => POGT,
    }
}

/// `fromOrderings`: a non-empty disjunction of `Ordering`s.
///
/// # Panics
/// If the iterator is empty, matching the partial `foldr1` upstream.
pub fn from_orderings(os: impl IntoIterator<Item = std::cmp::Ordering>) -> PartialOrdering {
    os.into_iter()
        .map(from_ordering)
        .reduce(or_po)
        .expect("fromOrderings: empty list")
}

/// `toOrderings`: a `PartialOrdering` is a disjunction of `Ordering`s.
pub fn to_orderings(p: PartialOrdering) -> Vec<std::cmp::Ordering> {
    use std::cmp::Ordering::{Equal, Greater, Less};
    match p {
        POLT => vec![Less],
        POLE => vec![Less, Equal],
        POEQ => vec![Equal],
        POGE => vec![Equal, Greater],
        POGT => vec![Greater],
        POAny => vec![Less, Equal, Greater],
    }
}

/// Decidable partial orderings: `Agda.Utils.PartialOrd.PartialOrd`.
///
/// Renamed to avoid a clash with `std::cmp::PartialOrd`; see the module
/// documentation.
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

/* -------------------------------------------------------------------------- */
/* Partially ordered monoids                                                  */
/* -------------------------------------------------------------------------- */

/// Partially ordered semigroup.
///
/// Law: composition is monotone,
/// `related x POLE x' && related y POLE y' ==> related (x <> y) POLE (x' <> y')`.
pub trait POSemigroup: Comparable + Sized {
    /// The semigroup operation, `<>`.
    fn compose(&self, other: &Self) -> Self;
}

/// Partially ordered monoid.
pub trait POMonoid: POSemigroup {
    /// `mempty`.
    fn unit() -> Self;
}

/// Completing a [`POMonoid`] with inverses to form a Galois connection.
///
/// Law: `related (inverseCompose p x) POLE y <==> related x POLE (p <> y)`.
pub trait LeftClosedPOMonoid: POMonoid {
    /// `inverseCompose`.
    fn inverse_compose(&self, other: &Self) -> Self;

    /// `hasLeftAdjoint x`: is `x^-1 := x \ mempty` such that
    /// `x \ y == x^-1 <> y` for every `y`?
    fn has_left_adjoint(&self) -> bool {
        related(&self.inverse_compose(&Self::unit()).compose(self), POLE, &Self::unit())
    }
}

/* -------------------------------------------------------------------------- */
/* Pretty-printing helpers                                                    */
/* -------------------------------------------------------------------------- */

/// `Agda.Syntax.Common.Pretty.<+>` at the string level: join with a space,
/// but drop the space (and the join) when either side is empty.
///
/// `Pretty` itself is not ported yet; the `Pretty` instances of this module
/// are given as [`std::fmt::Display`] instances, and the `pretty*` combinators
/// that take a `Doc` take and return a `String`.
pub(crate) fn hsep2(a: &str, b: &str) -> String {
    if a.is_empty() {
        b.to_string()
    } else if b.is_empty() {
        a.to_string()
    } else {
        format!("{a} {b}")
    }
}

/// Report a violated precondition, mirroring Agda's `__IMPOSSIBLE__`.
#[cold]
#[inline(never)]
pub(crate) fn impossible(what: &str) -> ! {
    panic!("IMPOSSIBLE: {what}")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn leq_po_is_reflexive() {
        for p in ALL_PARTIAL_ORDERINGS {
            assert!(leq_po(p, p), "{p:?}");
        }
    }

    #[test]
    fn opp_po_is_an_involution() {
        for p in ALL_PARTIAL_ORDERINGS {
            assert_eq!(opp_po(opp_po(p)), p);
        }
    }

    #[test]
    fn or_po_is_a_commutative_idempotent_semigroup_with_zero() {
        for a in ALL_PARTIAL_ORDERINGS {
            assert_eq!(or_po(a, a), a, "idempotent at {a:?}");
            assert_eq!(or_po(a, POAny), POAny);
            assert_eq!(or_po(POAny, a), POAny);
            for b in ALL_PARTIAL_ORDERINGS {
                assert_eq!(or_po(a, b), or_po(b, a), "commutative at {a:?} {b:?}");
                for c in ALL_PARTIAL_ORDERINGS {
                    assert_eq!(
                        or_po(or_po(a, b), c),
                        or_po(a, or_po(b, c)),
                        "associative at {a:?} {b:?} {c:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn seq_po_is_a_monoid_with_unit_poeq() {
        for a in ALL_PARTIAL_ORDERINGS {
            assert_eq!(seq_po(a, POEQ), a);
            assert_eq!(seq_po(POEQ, a), a);
            assert_eq!(seq_po(a, POAny), POAny);
            for b in ALL_PARTIAL_ORDERINGS {
                for c in ALL_PARTIAL_ORDERINGS {
                    assert_eq!(
                        seq_po(seq_po(a, b), c),
                        seq_po(a, seq_po(b, c)),
                        "associative at {a:?} {b:?} {c:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn to_orderings_agrees_with_leq_po() {
        // `p` is at least as precise as `q` exactly when its disjunction of
        // orderings is contained in `q`'s.
        for p in ALL_PARTIAL_ORDERINGS {
            for q in ALL_PARTIAL_ORDERINGS {
                let contained = to_orderings(p).iter().all(|o| to_orderings(q).contains(o));
                assert_eq!(leq_po(p, q), contained, "{p:?} {q:?}");
            }
        }
    }

    #[test]
    fn hsep2_drops_empty_sides() {
        assert_eq!(hsep2("", "x"), "x");
        assert_eq!(hsep2("x", ""), "x");
        assert_eq!(hsep2("x", "y"), "x y");
        assert_eq!(hsep2("", ""), "");
    }
}

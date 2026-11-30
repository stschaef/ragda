//! Cohesion: the topological component of a [`Modality`](super::Modality).
//!
//! See "Brouwer's fixed-point theorem in real-cohesive homotopy type theory"
//! (arXiv:1509.07584).  Types are given an additional topological layer which
//! the modalities interact with.  Only the comonad is implemented.

use super::support::{
    comparable_ord, Comparable, LeftClosedPOMonoid, Null, POMonoid, POSemigroup, PartialOrdering,
};
use super::pretty::{text_non_empty, Doc, Pretty};
use super::{UnderAddition, UnderComposition};
use crate::position::{HasRange, KillRange, Range, SetRange};
use std::cmp::Ordering;

/// Cohesion modalities.
///
/// The declaration order is the information order: flatter is smaller.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Cohesion {
    /// Same points, discrete topology, idempotent comonad, box-like.
    Flat,
    /// Identity modality.
    #[default]
    Continuous,
    /// Same points, codiscrete topology, idempotent monad, diamond-like.
    Sharp,
    /// Single point space, artificially added for `Flat` left-composition.
    Squash,
}

/// `allCohesions`.
pub const ALL_COHESIONS: [Cohesion; 4] = [
    Cohesion::Flat,
    Cohesion::Continuous,
    Cohesion::Sharp,
    Cohesion::Squash,
];

/// `allCohesions` as a function, for symmetry with the Haskell name.
pub fn all_cohesions() -> Vec<Cohesion> {
    ALL_COHESIONS.to_vec()
}

impl HasRange for Cohesion {
    fn range(&self) -> Range {
        Range::None
    }
}

impl SetRange for Cohesion {
    fn set_range(self, _r: Range) -> Self {
        self
    }
}

impl KillRange for Cohesion {
    fn kill_range(self) -> Self {
        self
    }
}

impl Pretty for Cohesion {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for Cohesion {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Cohesion::Flat => "@♭",
            Cohesion::Continuous => "",
            Cohesion::Sharp => "@♯",
            Cohesion::Squash => "@⊤",
        })
    }
}

/// Order given by implication: flatter is smaller.
///
/// Written out rather than derived, to keep the case analysis diffable against
/// the Haskell; a test checks that it agrees with the declaration order.
impl Ord for Cohesion {
    fn cmp(&self, other: &Self) -> Ordering {
        use Cohesion::*;
        match (self, other) {
            (a, b) if a == b => Ordering::Equal,
            // Top.
            (_, Squash) => Ordering::Less,
            (Squash, _) => Ordering::Greater,
            // id < ♯
            (Sharp, Continuous) => Ordering::Greater,
            (Continuous, Sharp) => Ordering::Less,
            // Bottom.
            (Flat, _) => Ordering::Less,
            (_, Flat) => Ordering::Greater,
            // Redundant cases.
            (Continuous, Continuous) => Ordering::Equal,
            (Sharp, Sharp) => Ordering::Equal,
        }
    }
}

impl PartialOrd for Cohesion {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Flatter is smaller.
impl Comparable for Cohesion {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        comparable_ord(self, other)
    }
}

/// `null` shall mean no information, not even origin or range.
impl Null for Cohesion {
    fn null(&self) -> bool {
        matches!(self, Cohesion::Continuous)
    }
}

/// A lens to access the `Cohesion` attribute in data structures.
pub trait LensCohesion {
    fn get_cohesion(&self) -> Cohesion;

    fn map_cohesion(&mut self, f: impl FnOnce(Cohesion) -> Cohesion);

    fn set_cohesion(&mut self, c: Cohesion) {
        self.map_cohesion(|_| c);
    }
}

impl LensCohesion for Cohesion {
    fn get_cohesion(&self) -> Cohesion {
        *self
    }
    fn map_cohesion(&mut self, f: impl FnOnce(Cohesion) -> Cohesion) {
        *self = f(*self);
    }
}

/// `isContinuous`.
pub fn is_continuous<A: LensCohesion>(a: &A) -> bool {
    a.get_cohesion() == Cohesion::Continuous
}

/// Information ordering:
/// `Flat <= Continuous <= Sharp <= Squash`.
pub fn more_cohesion(a: Cohesion, b: Cohesion) -> bool {
    a <= b
}

/// Equality ignoring origin.  (`Cohesion` has no origin yet.)
pub fn same_cohesion(a: Cohesion, b: Cohesion) -> bool {
    a == b
}

/// `usableCohesion rel == False` iff we cannot use a variable of `rel`.
pub fn usable_cohesion<A: LensCohesion>(a: &A) -> bool {
    more_cohesion(a.get_cohesion(), Cohesion::Continuous)
}

/// `Cohesion` composition.  `Squash` is dominant, `Continuous` is neutral.
pub fn compose_cohesion(r: Cohesion, r2: Cohesion) -> Cohesion {
    use Cohesion::*;
    match (r, r2) {
        (Squash, _) => Squash,
        (_, Squash) => Squash,
        (Sharp, _) => Sharp,
        (Flat, _) => Flat,
        (_, Flat) => Flat,
        (_, Sharp) => Sharp,
        (Continuous, Continuous) => Continuous,
    }
}

/// Compose with a cohesion flag from the left, e.g. to update the cohesion of a
/// pattern variable after a match.
pub fn apply_cohesion<A: LensCohesion>(rel: Cohesion, a: &mut A) {
    a.map_cohesion(|x| compose_cohesion(rel, x));
}

/// `inverseComposeCohesion r x` returns the least `y` such that
/// `x `moreCohesion` (r `composeCohesion` y)` iff
/// `(r `inverseComposeCohesion` x) `moreCohesion` y` (Galois connection).
///
/// The law fails for `r = Squash`, as upstream notes.
pub fn inverse_compose_cohesion(r: Cohesion, x: Cohesion) -> Cohesion {
    use Cohesion::*;
    match (r, x) {
        // Going to a continuous argument: nothing changes, because
        // `Continuous` is composition-neutral.
        (Continuous, x) => x,
        // In squash position everything is usable.
        (Squash, _) => Flat,
        // Otherwise flat things remain flat ...
        (Flat, Flat) => Flat,
        // ... but everything else becomes unusable.
        (Flat, _) => Squash,
        // In sharp everything is usable apart from squash.
        (Sharp, Squash) => Squash,
        (Sharp, _) => Flat,
    }
}

/// Left division by a `Cohesion`, e.g. to modify the context when going into a
/// `rel` argument.
pub fn inverse_apply_cohesion<A: LensCohesion>(rel: Cohesion, a: &mut A) {
    a.map_cohesion(|x| inverse_compose_cohesion(rel, x));
}

/// Combine inferred `Cohesion`; the unit is `Squash`.
pub fn add_cohesion(a: Cohesion, b: Cohesion) -> Cohesion {
    std::cmp::min(a, b)
}

/// `Cohesion` forms a monoid under addition, and even a semiring.
pub fn zero_cohesion() -> Cohesion {
    Cohesion::Squash
}

/// Identity under composition.
pub fn unit_cohesion() -> Cohesion {
    Cohesion::Continuous
}

/// Absorptive element under addition.
pub fn top_cohesion() -> Cohesion {
    Cohesion::Flat
}

/// The default `Cohesion` is the identity element under composition.
pub fn default_cohesion() -> Cohesion {
    unit_cohesion()
}

/// `prettyCohesion`.
pub fn pretty_cohesion<A: LensCohesion>(a: &A, doc: Doc) -> Doc {
    a.get_cohesion().pretty().beside_sp(doc)
}

/* --- Cohesion as a partially ordered monoid ------------------------------- */

impl Comparable for UnderComposition<Cohesion> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderComposition<Cohesion> {
    fn compose(&self, other: &Self) -> Self {
        UnderComposition(compose_cohesion(self.0, other.0))
    }
}

/// `Continuous` is the multiplicative unit.
impl POMonoid for UnderComposition<Cohesion> {
    fn unit() -> Self {
        UnderComposition(unit_cohesion())
    }
}

impl LeftClosedPOMonoid for UnderComposition<Cohesion> {
    fn inverse_compose(&self, other: &Self) -> Self {
        UnderComposition(inverse_compose_cohesion(self.0, other.0))
    }
}

impl Comparable for UnderAddition<Cohesion> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderAddition<Cohesion> {
    fn compose(&self, other: &Self) -> Self {
        UnderAddition(add_cohesion(self.0, other.0))
    }
}

/// `Squash` is the additive unit.
impl POMonoid for UnderAddition<Cohesion> {
    fn unit() -> Self {
        UnderAddition(zero_cohesion())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use Cohesion::*;

    #[test]
    fn the_written_out_order_agrees_with_the_declaration_order() {
        let expected = [Flat, Continuous, Sharp, Squash];
        for (i, a) in expected.iter().enumerate() {
            for (j, b) in expected.iter().enumerate() {
                assert_eq!(a.cmp(b), i.cmp(&j), "{a:?} {b:?}");
            }
        }
    }

    #[test]
    fn composition_is_a_monoid_with_unit_continuous() {
        for a in ALL_COHESIONS {
            assert_eq!(compose_cohesion(unit_cohesion(), a), a);
            assert_eq!(compose_cohesion(a, unit_cohesion()), a);
            assert_eq!(compose_cohesion(zero_cohesion(), a), Squash);
            assert_eq!(compose_cohesion(a, zero_cohesion()), Squash);
            for b in ALL_COHESIONS {
                for c in ALL_COHESIONS {
                    assert_eq!(
                        compose_cohesion(compose_cohesion(a, b), c),
                        compose_cohesion(a, compose_cohesion(b, c)),
                        "{a:?} {b:?} {c:?}"
                    );
                }
            }
        }
    }

    #[test]
    fn addition_is_min_with_unit_squash() {
        for a in ALL_COHESIONS {
            assert_eq!(add_cohesion(zero_cohesion(), a), a);
            assert_eq!(add_cohesion(a, zero_cohesion()), a);
            assert_eq!(add_cohesion(top_cohesion(), a), Flat);
        }
    }

    #[test]
    fn inverse_compose_is_a_galois_connection_except_for_squash() {
        for r in ALL_COHESIONS {
            for x in ALL_COHESIONS {
                for y in ALL_COHESIONS {
                    let lhs = more_cohesion(inverse_compose_cohesion(r, x), y);
                    let rhs = more_cohesion(x, compose_cohesion(r, y));
                    if r == Squash {
                        // Documented failure upstream: dividing by Squash makes
                        // everything Flat, which is stronger than the adjoint.
                        continue;
                    }
                    assert_eq!(lhs, rhs, "r={r:?} x={x:?} y={y:?}");
                }
            }
        }
    }

    #[test]
    fn only_flat_and_continuous_are_usable() {
        assert!(usable_cohesion(&Flat));
        assert!(usable_cohesion(&Continuous));
        assert!(!usable_cohesion(&Sharp));
        assert!(!usable_cohesion(&Squash));
        assert!(is_continuous(&Continuous));
        assert!(Continuous.null());
        assert!(!Flat.null());
    }

    #[test]
    fn display_matches_the_haskell_pretty_printer() {
        assert_eq!(Flat.to_string(), "@♭");
        assert_eq!(Continuous.to_string(), "");
        assert_eq!(Sharp.to_string(), "@♯");
        assert_eq!(Squash.to_string(), "@⊤");
        use crate::common::pretty::{render, text};
        let p = |c: &Cohesion| render(&pretty_cohesion(c, text("x")));
        assert_eq!(p(&Flat), "@♭ x");
        assert_eq!(p(&Continuous), "x");
    }
}

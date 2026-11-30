//! Mirrors `Agda.Utils.POMonoid`.
//!
//! Partially ordered monoids: a monoid whose operation is monotone with
//! respect to a [`Comparable`] partial order. The modality lattice
//! (relevance/quantity/cohesion) is built on this, composing along function
//! application while staying monotone in both arguments.
//!
//! # Deviation from the Haskell original
//!
//! `POSemigroup`/`POMonoid` are empty classes in Haskell — they add no new
//! methods, only the superclass constraints `(PartialOrd a, Semigroup a)`
//! and `(..., Monoid a)`, stated as laws in a comment. Rust has no
//! `Semigroup`/`Monoid` in the prelude to hang those constraints off, so
//! [`POSemigroup`] and [`POMonoid`] carry the composition themselves as
//! `compose`/`unit` (matching the precedent already set in
//! `agda_syntax::common::support`, which defines the same shape ahead of
//! this module landing — see that module's note).

use crate::partial_ord::{related, Comparable, POLE};

/// Partially ordered semigroup: `Agda.Utils.POMonoid.POSemigroup`.
///
/// Law: composition is monotone —
/// `related x POLE x' && related y POLE y' ==> related (x <> y) POLE (x' <> y')`.
pub trait POSemigroup: Comparable + Sized {
    /// `(<>)`.
    fn compose(&self, other: &Self) -> Self;
}

/// Partially ordered monoid: `Agda.Utils.POMonoid.POMonoid`.
pub trait POMonoid: POSemigroup {
    /// `mempty`.
    fn unit() -> Self;
}

/// Completing a [`POMonoid`] with inverses to form a Galois connection:
/// `Agda.Utils.POMonoid.LeftClosedPOMonoid`.
///
/// Law: `related (inverseCompose p x) POLE y <==> related x POLE (p <> y)`.
pub trait LeftClosedPOMonoid: POMonoid {
    /// `inverseCompose`.
    fn inverse_compose(&self, other: &Self) -> Self;

    /// `hasLeftAdjoint x`: is `x^-1 := x \ mempty` such that
    /// `x \ y == x^-1 <> y` for every `y`?
    ///
    /// It is enough to check `related (x^-1 <> x) POLE mempty`; see the
    /// Haskell source for the accompanying Galois-connection proof.
    fn has_left_adjoint(&self) -> bool {
        let x_inv = self.inverse_compose(&Self::unit());
        related(&x_inv.compose(self), POLE, &Self::unit())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::partial_ord::{comparable_ord, PartialOrdering};

    /// The additive monoid of non-negative integers under `min`-ordering,
    /// used to exercise the laws above with a concrete instance.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Nat(u32);

    impl Comparable for Nat {
        fn comparable(&self, other: &Self) -> PartialOrdering {
            comparable_ord(&self.0, &other.0)
        }
    }

    impl POSemigroup for Nat {
        fn compose(&self, other: &Self) -> Self {
            Nat(self.0 + other.0)
        }
    }

    impl POMonoid for Nat {
        fn unit() -> Self {
            Nat(0)
        }
    }

    impl LeftClosedPOMonoid for Nat {
        fn inverse_compose(&self, other: &Self) -> Self {
            Nat(other.0.saturating_sub(self.0))
        }
    }

    #[test]
    fn composition_is_monotone() {
        let (x, xp) = (Nat(1), Nat(2));
        let (y, yp) = (Nat(3), Nat(5));
        assert!(related(&x, POLE, &xp));
        assert!(related(&y, POLE, &yp));
        assert!(related(&x.compose(&y), POLE, &xp.compose(&yp)));
    }

    #[test]
    fn unit_is_neutral() {
        let x = Nat(7);
        assert_eq!(x.compose(&Nat::unit()), x);
    }

    #[test]
    fn has_left_adjoint_holds_only_at_the_unit() {
        // `has_left_adjoint x` checks something narrower than "x has some
        // residual": it asks whether `x \ y` collapses to composing with the
        // fixed value `x \ mempty` for every `y`. For saturating
        // subtraction, `x \ 0` is always `0`, so this only coincides with
        // the true residual `x \ y = max(0, y - x)` when `x` is itself the
        // unit.
        assert!(Nat(0).has_left_adjoint());
        assert!(!Nat(3).has_left_adjoint());
    }
}

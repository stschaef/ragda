//! Mirrors `Agda.Termination.Semiring`.
//!
//! A semiring *value* (a record of operations), not a type class, and a
//! separate `HasZero` class for the one operation sparse matrices need in
//! order to know which element may be left out of the association list.
//!
//! # Deviation from the Haskell original
//!
//! This is deliberately **not** [`agda_utils::SemiRing`], and it is not a
//! trait.  Upstream states the reason at the definition of `orderSemiring`:
//!
//! > We use a record for semiring instead of a type class since implicit
//! > arguments cannot occur in instance constraints, like
//! > `instance (?cutoff :: Int) => SemiRing Order`.
//!
//! The same obstruction exists in Rust for the same reason, only stronger:
//! multiplication of [`super::order::Order`] depends on a *runtime*
//! [`super::cut_off::CutOff`], so `Order` cannot implement a trait whose
//! `otimes` takes only `&self` and `&other` — there is nowhere to put the
//! cut-off.  Threading it through a thread-local or a global would be exactly
//! the kind of hidden dialect/config state `PORTING.md` rules out.  So the
//! semiring stays a value, built by [`super::order::order_semiring`] from a
//! cut-off, and [`super::sparse_matrix::mul`] takes it as an argument, as
//! upstream's `mul` does.
//!
//! The operations are `Box<dyn Fn>` rather than `fn` pointers precisely so
//! that `order_semiring` can *capture* the cut-off.
//!
//! `HasZero` additionally requires `Clone`, which Haskell gets for free.

/// `Agda.Termination.Semiring.HasZero`.
///
/// "The element that does not have to be stored" in a sparse matrix.  A
/// cut-down `SemiRing` that is definable without the implicit `?cutoff`.
pub trait HasZero: PartialEq + Clone {
    /// `zeroElement`.
    fn zero_element() -> Self;

    /// Convenience: is this the zero element?  Upstream spells this
    /// `(== zeroElement)` at every use site.
    fn is_zero(&self) -> bool {
        *self == Self::zero_element()
    }
}

/// `Agda.Termination.Semiring.Semiring`: addition, multiplication, zero.
///
/// Upstream's `one` is commented out — it is never used in matrix
/// multiplication — and is omitted here for the same reason.
#[allow(clippy::type_complexity)] // `Box<dyn Fn>` *is* the point; see above.
pub struct Semiring<'a, A> {
    /// `add`.
    pub add: Box<dyn Fn(&A, &A) -> A + 'a>,
    /// `mul`.
    pub mul: Box<dyn Fn(&A, &A) -> A + 'a>,
    /// `zero`.
    pub zero: A,
}

impl<'a, A> Semiring<'a, A> {
    pub fn new(
        add: impl Fn(&A, &A) -> A + 'a,
        mul: impl Fn(&A, &A) -> A + 'a,
        zero: A,
    ) -> Semiring<'a, A> {
        Semiring { add: Box::new(add), mul: Box::new(mul), zero }
    }
}

impl HasZero for i64 {
    fn zero_element() -> Self {
        0
    }
}

impl HasZero for i32 {
    fn zero_element() -> Self {
        0
    }
}

/// `integerSemiring`.  (Upstream's `Integer` is arbitrary precision; `i64` is
/// the closest thing this port uses for matrix entries in tests, and the
/// termination checker itself never instantiates the semiring at an integer
/// type — only at `Order`.)
pub fn integer_semiring() -> Semiring<'static, i64> {
    Semiring::new(|x, y| x + y, |x, y| x * y, 0)
}

/// `intSemiring`.
pub fn int_semiring() -> Semiring<'static, i32> {
    Semiring::new(|x, y| x + y, |x, y| x * y, 0)
}

/// `boolSemiring`.
pub fn bool_semiring() -> Semiring<'static, bool> {
    Semiring::new(|x, y| *x || *y, |x, y| *x && *y, false)
}

/// `Internal.Termination.Semiring.semiringInvariant`: the semiring laws that
/// the upstream QuickCheck suite checks (`prop_integerSemiring`,
/// `prop_intSemiring`, `prop_boolSemiring`, and — via `Order` —
/// `prop_orderSemiring`).
///
/// Associativity and commutativity of `+`, `zero` a two-sided identity for
/// `+`, associativity of `*`, both distributive laws, and `zero` annihilating
/// for `*`.  (`one` is not checked, because the record has no `one`.)
#[cfg(test)]
pub(crate) fn semiring_invariant<A: PartialEq + Clone>(
    s: &Semiring<'_, A>,
    x: &A,
    y: &A,
    z: &A,
) -> bool {
    let add = |a: &A, b: &A| (s.add)(a, b);
    let mul = |a: &A, b: &A| (s.mul)(a, b);
    // isAssociative (+)
    add(&add(x, y), z) == add(x, &add(y, z))
        // isIdentity zero (+)
        && add(&s.zero, x) == *x
        && add(x, &s.zero) == *x
        // isCommutative (+)
        && add(x, y) == add(y, x)
        // isAssociative (*)
        && mul(&mul(x, y), z) == mul(x, &mul(y, z))
        // isLeftDistributive (*) (+)
        && mul(x, &add(y, z)) == add(&mul(x, y), &mul(x, z))
        // isRightDistributive (*) (+)
        && mul(&add(y, z), x) == add(&mul(y, x), &mul(z, x))
        // isZero zero (*)
        && mul(&s.zero, x) == s.zero
        && mul(x, &s.zero) == s.zero
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::termination::tests_support::Rng;

    /// `prop_integerSemiring`.
    #[test]
    fn integer_semiring_satisfies_the_semiring_laws() {
        let s = integer_semiring();
        let mut rng = Rng::new(0xC0FFEE);
        for _ in 0..2000 {
            let (x, y, z) = (rng.i64_in(-50, 50), rng.i64_in(-50, 50), rng.i64_in(-50, 50));
            assert!(semiring_invariant(&s, &x, &y, &z), "failed at {x} {y} {z}");
        }
    }

    /// `prop_intSemiring`.
    #[test]
    fn int_semiring_satisfies_the_semiring_laws() {
        let s = int_semiring();
        let mut rng = Rng::new(7);
        for _ in 0..2000 {
            let (x, y, z) = (
                rng.i64_in(-50, 50) as i32,
                rng.i64_in(-50, 50) as i32,
                rng.i64_in(-50, 50) as i32,
            );
            assert!(semiring_invariant(&s, &x, &y, &z), "failed at {x} {y} {z}");
        }
    }

    /// `prop_boolSemiring`: exhaustive, since there are only eight cases.
    #[test]
    fn bool_semiring_satisfies_the_semiring_laws() {
        let s = bool_semiring();
        for x in [false, true] {
            for y in [false, true] {
                for z in [false, true] {
                    assert!(semiring_invariant(&s, &x, &y, &z), "failed at {x} {y} {z}");
                }
            }
        }
    }

    #[test]
    fn has_zero_agrees_with_the_semirings_zero() {
        assert_eq!(<i64 as HasZero>::zero_element(), integer_semiring().zero);
        assert_eq!(<i32 as HasZero>::zero_element(), int_semiring().zero);
        assert!(0i64.is_zero());
        assert!(!1i64.is_zero());
    }
}

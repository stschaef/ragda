//! Quantities: the linearity/erasure component of a [`Modality`](super::Modality).
//!
//! A quantity is a set of natural numbers indicating the possible semantic uses
//! of a variable: `{0}` (erased), `{1}` (linear) or all of `ℕ` (unrestricted).
//!
//! # Deviation from the Haskell original
//!
//! * Type and constructor names keep their Greek letter (`Quantityω`,
//!   `QωOrigin`), as the porting rules ask for verbatim constructor spelling.
//!   Function names transliterate it, so `hasQuantityω` is
//!   [`has_quantity_omega`]: `has_quantityω` is legal Rust but reads badly at
//!   call sites.
//! * The `Semigroup`/`Monoid` instances on `UnderComposition`/`UnderAddition`
//!   become [`POSemigroup`]/[`POMonoid`] impls on the same wrappers.

use super::support::{
    Comparable, LeftClosedPOMonoid, Null, POAny, POEQ, POGT, POLT, POMonoid, POSemigroup,
    PartialOrdering,
};
use super::pretty::{text_non_empty, Doc, Pretty};
use super::{UnderAddition, UnderComposition};
use crate::position::{HasRange, KillRange, Range, SetRange};

/* -------------------------------------------------------------------------- */
/* Quantity origin                                                            */
/* -------------------------------------------------------------------------- */

/// Origin of `Quantity0`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Q0Origin {
    /// User wrote nothing.
    #[default]
    Q0Inferred,
    /// User wrote `@0`.
    Q0(Range),
    /// User wrote `@erased`.
    Q0Erased(Range),
}

/// Origin of `Quantity1`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum Q1Origin {
    /// User wrote nothing.
    #[default]
    Q1Inferred,
    /// User wrote `@1`.
    Q1(Range),
    /// User wrote `@linear`.
    Q1Linear(Range),
}

/// Origin of `Quantityω`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub enum QωOrigin {
    /// User wrote nothing.
    #[default]
    QωInferred,
    /// User wrote `@ω`.
    Qω(Range),
    /// User wrote `@plenty`.
    QωPlenty(Range),
}

macro_rules! quantity_origin_instances {
    ($t:ident, $inferred:ident, $canonical:ident, $alias:ident, $canon_str:literal, $alias_str:literal) => {
        impl $t {
            /// Right-biased composition, because the left quantity acts as
            /// context and the right one as occurrence.
            pub fn append(self, other: $t) -> $t {
                match (self, other) {
                    ($t::$inferred, o) => o,
                    (o, $t::$inferred) => o,
                    (o, $t::$canonical(r)) => $t::$canonical(o.range().fuse(&r)),
                    (o, $t::$alias(r)) => $t::$canonical(o.range().fuse(&r)),
                }
            }
        }

        impl Null for $t {
            fn null(&self) -> bool {
                matches!(self, $t::$inferred)
            }
        }

        impl HasRange for $t {
            fn range(&self) -> Range {
                match self {
                    $t::$inferred => Range::None,
                    $t::$canonical(r) | $t::$alias(r) => r.clone(),
                }
            }
        }

        impl SetRange for $t {
            fn set_range(self, r: Range) -> Self {
                match self {
                    $t::$inferred => $t::$inferred,
                    $t::$canonical(_) => $t::$canonical(r),
                    $t::$alias(_) => $t::$alias(r),
                }
            }
        }

        impl KillRange for $t {
            fn kill_range(self) -> Self {
                self.set_range(Range::None)
            }
        }

        impl std::fmt::Display for $t {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(match self {
                    $t::$inferred => "",
                    $t::$canonical(_) => $canon_str,
                    $t::$alias(_) => $alias_str,
                })
            }
        }

        impl Pretty for $t {
            fn pretty(&self) -> Doc {
                text_non_empty(&self.to_string())
            }
        }
    };
}

quantity_origin_instances!(Q0Origin, Q0Inferred, Q0, Q0Erased, "@0", "@erased");
quantity_origin_instances!(Q1Origin, Q1Inferred, Q1, Q1Linear, "@1", "@linear");
quantity_origin_instances!(QωOrigin, QωInferred, Qω, QωPlenty, "@ω", "@plenty");

/* -------------------------------------------------------------------------- */
/* Quantity                                                                   */
/* -------------------------------------------------------------------------- */

/// Quantity for linearity.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Quantity {
    /// Zero uses `{0}`, erased at runtime.
    Quantity0(Q0Origin),
    /// Linear use `{1}` (could be updated destructively).
    Quantity1(Q1Origin),
    /// Unrestricted use `ℕ`.
    Quantityω(QωOrigin),
}

/// `defaultQuantity`, which is `topQuantity` — note that this is the absorptive
/// element of addition, not a unit.
impl Default for Quantity {
    fn default() -> Self {
        Quantity::Quantityω(QωOrigin::QωInferred)
    }
}

/// Equality ignoring origin.  `sameQuantity`.
pub fn same_quantity(a: &Quantity, b: &Quantity) -> bool {
    matches!(
        (a, b),
        (Quantity::Quantity0(_), Quantity::Quantity0(_))
            | (Quantity::Quantity1(_), Quantity::Quantity1(_))
            | (Quantity::Quantityω(_), Quantity::Quantityω(_))
    )
}

/// Note that the order is `ω ≤ 0,1`: more options is smaller.
impl Comparable for Quantity {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        if same_quantity(self, other) {
            POEQ
        } else {
            match (self, other) {
                // ω is least.
                (Quantity::Quantityω(_), _) => POLT,
                (_, Quantity::Quantityω(_)) => POGT,
                // 0 and 1 are incomparable.
                _ => POAny,
            }
        }
    }
}

impl Pretty for Quantity {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for Quantity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Quantity::Quantity0(o) if o.null() => f.write_str("@0"),
            Quantity::Quantity1(o) if o.null() => f.write_str("@1"),
            Quantity::Quantity0(o) => write!(f, "{o}"),
            Quantity::Quantity1(o) => write!(f, "{o}"),
            Quantity::Quantityω(o) => write!(f, "{o}"),
        }
    }
}

/// `'Quantity'` forms an additive monoid with zero `Quantity0`.
pub fn add_quantity(a: Quantity, b: Quantity) -> Quantity {
    match (a, b) {
        // ω is absorptive.
        (q @ Quantity::Quantityω(_), _) => q,
        (_, q @ Quantity::Quantityω(_)) => q,
        // 0 is neutral.
        (Quantity::Quantity0(_), q) => q,
        (q, Quantity::Quantity0(_)) => q,
        // 1 + 1 = ω.
        (Quantity::Quantity1(_), Quantity::Quantity1(_)) => top_quantity(),
    }
}

/// Identity element under addition.
pub fn zero_quantity() -> Quantity {
    Quantity::Quantity0(Q0Origin::Q0Inferred)
}

/// The default quantity, which is the *absorptive* element `ω`.  This differs
/// from `Relevance` and `Cohesion`, whose default is the multiplicative unit.
pub fn default_quantity() -> Quantity {
    top_quantity()
}

/// Identity element under composition.
pub fn unit_quantity() -> Quantity {
    Quantity::Quantityω(QωOrigin::QωInferred)
}

/// Absorptive element under addition.
pub fn top_quantity() -> Quantity {
    Quantity::Quantityω(QωOrigin::QωInferred)
}

/// `null` means no information, not even origin or range.
impl Null for Quantity {
    fn null(&self) -> bool {
        match self {
            Quantity::Quantityω(o) => o.null(),
            _ => false,
        }
    }
}

/// `m` can be used wherever an `m'` is required.
pub fn more_quantity(m: &Quantity, m2: &Quantity) -> bool {
    super::support::related(m, super::support::POLE, m2)
}

/// Composition of quantities (multiplication).
///
/// `Quantity0` is dominant, `Quantity1` is neutral.  Right-biased for origin.
pub fn compose_quantity(a: &Quantity, b: &Quantity) -> Quantity {
    use Quantity::*;
    match (a, b) {
        (Quantity1(o), Quantity1(o2)) => Quantity1(o.clone().append(o2.clone())),
        (Quantity1(_), q) => q.clone(),
        (q, Quantity1(_)) => q.clone(),
        (Quantity0(o), Quantity0(o2)) => Quantity0(o.clone().append(o2.clone())),
        (_, Quantity0(o)) => Quantity0(o.clone()),
        (Quantity0(o), _) => Quantity0(o.clone()),
        (Quantityω(o), Quantityω(o2)) => Quantityω(o.clone().append(o2.clone())),
    }
}

/// Compose with a quantity flag from the left, e.g. to update the quantity of a
/// pattern variable after a match against something of quantity `q`.
pub fn apply_quantity<A: LensQuantity>(q: &Quantity, a: &mut A) {
    a.map_quantity(|x| compose_quantity(q, &x));
}

/// `inverseComposeQuantity r x` returns the least quantity `y` such that
/// `x `moreQuantity` (r `composeQuantity` y)` iff
/// `(r `inverseComposeQuantity` x) `moreQuantity` y` (Galois connection).
pub fn inverse_compose_quantity(r: &Quantity, x: &Quantity) -> Quantity {
    use Quantity::*;
    match (r, x) {
        // Going to a linear argument: nothing changes.
        (Quantity1(_), x) => x.clone(),
        // Going to an erased argument: everything is usable.
        (Quantity0(_), _) => top_quantity(),
        (Quantityω(_), x @ Quantityω(_)) => x.clone(),
        // Linear resources are unusable as arguments to unrestricted functions.
        (Quantityω(_), _) => zero_quantity(),
    }
}

/// Left division by a `Quantity`, e.g. to modify the context when going into a
/// `q` argument.
pub fn inverse_apply_quantity<A: LensQuantity>(q: &Quantity, a: &mut A) {
    a.map_quantity(|x| inverse_compose_quantity(q, &x));
}

/// Check for `Quantity0`.
pub fn has_quantity0<A: LensQuantity>(a: &A) -> bool {
    matches!(a.get_quantity(), Quantity::Quantity0(_))
}

/// Check for `Quantity1`.
pub fn has_quantity1<A: LensQuantity>(a: &A) -> bool {
    matches!(a.get_quantity(), Quantity::Quantity1(_))
}

/// Check for `Quantityω`.  (`hasQuantityω` upstream.)
pub fn has_quantity_omega<A: LensQuantity>(a: &A) -> bool {
    matches!(a.get_quantity(), Quantity::Quantityω(_))
}

/// Did the user supply a quantity annotation?
pub fn no_user_quantity<A: LensQuantity>(a: &A) -> bool {
    match a.get_quantity() {
        Quantity::Quantity0(o) => o.null(),
        Quantity::Quantity1(o) => o.null(),
        Quantity::Quantityω(o) => o.null(),
    }
}

/// A thing of quantity 0 is unusable, all others are usable.
pub fn usable_quantity<A: LensQuantity>(a: &A) -> bool {
    !has_quantity0(a)
}

/// `isQuantity0`.
pub fn is_quantity0<A: LensQuantity>(a: &A) -> bool {
    has_quantity0(a)
}

/// `isQuantityω`.
pub fn is_quantity_omega<A: LensQuantity>(a: &A) -> bool {
    has_quantity_omega(a)
}

/// `prettyQuantity`: prefix `doc` with the quantity annotation.
pub fn pretty_quantity<A: LensQuantity>(a: &A, doc: Doc) -> Doc {
    a.get_quantity().pretty().beside_sp(doc)
}

/// A lens to access the `Quantity` attribute in data structures.
pub trait LensQuantity {
    fn get_quantity(&self) -> Quantity;

    fn map_quantity(&mut self, f: impl FnOnce(Quantity) -> Quantity);

    fn set_quantity(&mut self, q: Quantity) {
        self.map_quantity(|_| q);
    }
}

impl LensQuantity for Quantity {
    fn get_quantity(&self) -> Quantity {
        self.clone()
    }
    fn map_quantity(&mut self, f: impl FnOnce(Quantity) -> Quantity) {
        *self = f(self.clone());
    }
}

impl HasRange for Quantity {
    fn range(&self) -> Range {
        match self {
            Quantity::Quantity0(o) => o.range(),
            Quantity::Quantity1(o) => o.range(),
            Quantity::Quantityω(o) => o.range(),
        }
    }
}

impl SetRange for Quantity {
    fn set_range(self, r: Range) -> Self {
        match self {
            Quantity::Quantity0(o) => Quantity::Quantity0(o.set_range(r)),
            Quantity::Quantity1(o) => Quantity::Quantity1(o.set_range(r)),
            Quantity::Quantityω(o) => Quantity::Quantityω(o.set_range(r)),
        }
    }
}

impl KillRange for Quantity {
    fn kill_range(self) -> Self {
        match self {
            Quantity::Quantity0(o) => Quantity::Quantity0(o.kill_range()),
            Quantity::Quantity1(o) => Quantity::Quantity1(o.kill_range()),
            Quantity::Quantityω(o) => Quantity::Quantityω(o.kill_range()),
        }
    }
}

/* --- Quantity as a partially ordered monoid ------------------------------- */

impl Comparable for UnderComposition<Quantity> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderComposition<Quantity> {
    fn compose(&self, other: &Self) -> Self {
        UnderComposition(compose_quantity(&self.0, &other.0))
    }
}

/// In the absence of finite quantities besides 0, ω is the unit.
impl POMonoid for UnderComposition<Quantity> {
    fn unit() -> Self {
        UnderComposition(unit_quantity())
    }
}

impl LeftClosedPOMonoid for UnderComposition<Quantity> {
    fn inverse_compose(&self, other: &Self) -> Self {
        UnderComposition(inverse_compose_quantity(&self.0, &other.0))
    }
}

impl Comparable for UnderAddition<Quantity> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderAddition<Quantity> {
    fn compose(&self, other: &Self) -> Self {
        UnderAddition(add_quantity(self.0.clone(), other.0.clone()))
    }
}

impl POMonoid for UnderAddition<Quantity> {
    fn unit() -> Self {
        UnderAddition(zero_quantity())
    }
}

/* -------------------------------------------------------------------------- */
/* Erased                                                                     */
/* -------------------------------------------------------------------------- */

/// A special case of [`Quantity`]: erased or not.
///
/// Note that the ordering does *not* ignore the origin arguments.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Erased {
    Erased(Q0Origin),
    NotErased(QωOrigin),
}

/// The default value: not erased.
impl Default for Erased {
    fn default() -> Self {
        Erased::NotErased(QωOrigin::QωInferred)
    }
}

/// `defaultErased`.
pub fn default_erased() -> Erased {
    Erased::default()
}

impl Erased {
    /// `Erased` can be embedded into `Quantity`.
    pub fn as_quantity(&self) -> Quantity {
        match self {
            Erased::Erased(o) => Quantity::Quantity0(o.clone()),
            Erased::NotErased(o) => Quantity::Quantityω(o.clone()),
        }
    }

    /// Is the value "erased"?
    pub fn is_erased(&self) -> bool {
        has_quantity0(&self.as_quantity())
    }
}

/// `Quantity` can be projected onto `Erased`.
pub fn erased_from_quantity(q: &Quantity) -> Option<Erased> {
    match q {
        Quantity::Quantity1(_) => None,
        Quantity::Quantity0(o) => Some(Erased::Erased(o.clone())),
        Quantity::Quantityω(o) => Some(Erased::NotErased(o.clone())),
    }
}

/// Equality ignoring origin.
pub fn same_erased(a: &Erased, b: &Erased) -> bool {
    same_quantity(&a.as_quantity(), &b.as_quantity())
}

/// `isErased`.
pub fn is_erased(e: &Erased) -> bool {
    e.is_erased()
}

/// Composition of values of type `Erased`.
///
/// `Erased` is dominant, `NotErased` is neutral; right-biased for the origin.
pub fn compose_erased(a: &Erased, b: &Erased) -> Erased {
    match (a, b) {
        (Erased::Erased(o), Erased::Erased(o2)) => Erased::Erased(o.clone().append(o2.clone())),
        (Erased::NotErased(_), Erased::Erased(o)) => Erased::Erased(o.clone()),
        (Erased::Erased(o), Erased::NotErased(_)) => Erased::Erased(o.clone()),
        (Erased::NotErased(o), Erased::NotErased(o2)) => {
            Erased::NotErased(o.clone().append(o2.clone()))
        }
    }
}

impl HasRange for Erased {
    fn range(&self) -> Range {
        self.as_quantity().range()
    }
}

impl KillRange for Erased {
    fn kill_range(self) -> Self {
        match self {
            Erased::Erased(o) => Erased::Erased(o.kill_range()),
            Erased::NotErased(o) => Erased::NotErased(o.kill_range()),
        }
    }
}

impl Pretty for Erased {
    fn pretty(&self) -> Doc {
        self.as_quantity().pretty()
    }
}

impl std::fmt::Display for Erased {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.as_quantity())
    }
}

/// `prettyErased`.
pub fn pretty_erased(e: &Erased, doc: Doc) -> Doc {
    pretty_quantity(&e.as_quantity(), doc)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{Interval, Position, SrcFile};

    fn range(a: u32, b: u32) -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    fn all() -> Vec<Quantity> {
        vec![
            zero_quantity(),
            Quantity::Quantity1(Q1Origin::Q1Inferred),
            top_quantity(),
        ]
    }

    #[test]
    fn one_is_the_true_unit_of_composition_and_omega_is_one_on_the_erasure_fragment() {
        // `unitQuantity` is ω, which upstream documents as the unit only "in
        // the absence of finite quantities besides 0"; the genuine two-sided
        // unit of `composeQuantity` is 1.
        let one = Quantity::Quantity1(Q1Origin::Q1Inferred);
        for q in all() {
            assert!(same_quantity(&compose_quantity(&one, &q), &q), "{q:?}");
            assert!(same_quantity(&compose_quantity(&q, &one), &q), "{q:?}");
        }
        for q in [zero_quantity(), top_quantity()] {
            assert!(same_quantity(&compose_quantity(&unit_quantity(), &q), &q));
            assert!(same_quantity(&compose_quantity(&q, &unit_quantity()), &q));
        }
        // ... and ω absorbs 1 rather than acting as a unit on it.
        assert!(same_quantity(
            &compose_quantity(&unit_quantity(), &one),
            &top_quantity()
        ));
        for a in all() {
            for b in all() {
                for c in all() {
                    assert!(same_quantity(
                        &compose_quantity(&compose_quantity(&a, &b), &c),
                        &compose_quantity(&a, &compose_quantity(&b, &c))
                    ));
                }
            }
        }
    }

    #[test]
    fn zero_is_dominant_under_composition_and_neutral_under_addition() {
        for q in all() {
            assert!(has_quantity0(&compose_quantity(&zero_quantity(), &q)));
            assert!(has_quantity0(&compose_quantity(&q, &zero_quantity())));
            assert!(same_quantity(
                &add_quantity(zero_quantity(), q.clone()),
                &q
            ));
        }
        // 1 + 1 = ω
        let one = Quantity::Quantity1(Q1Origin::Q1Inferred);
        assert!(same_quantity(
            &add_quantity(one.clone(), one),
            &top_quantity()
        ));
    }

    #[test]
    fn omega_is_the_least_quantity_and_zero_and_one_are_incomparable() {
        let zero = zero_quantity();
        let one = Quantity::Quantity1(Q1Origin::Q1Inferred);
        assert_eq!(top_quantity().comparable(&zero), POLT);
        assert_eq!(zero.comparable(&top_quantity()), POGT);
        assert_eq!(zero.comparable(&one), POAny);
        assert!(more_quantity(&top_quantity(), &zero));
        assert!(!more_quantity(&zero, &one));
    }

    #[test]
    fn inverse_compose_is_a_galois_connection_on_the_erasure_fragment() {
        // related (inverseCompose p x) POLE y  <==>  related x POLE (p <> y).
        //
        // The law holds on {0, ω}, which is the fragment Agda actually uses.
        // It fails once the linear quantity is involved -- e.g. p = 0, x = 1,
        // y = 0 -- because `composeQuantity` is not the multiplication of a
        // quantity semiring that has 1 in it; upstream marks the linear
        // quantity as "mostly TODO".
        for p in [zero_quantity(), top_quantity()] {
            for x in [zero_quantity(), top_quantity()] {
                for y in [zero_quantity(), top_quantity()] {
                    let lhs = more_quantity(&inverse_compose_quantity(&p, &x), &y);
                    let rhs = more_quantity(&x, &compose_quantity(&p, &y));
                    assert_eq!(lhs, rhs, "p={p:?} x={x:?} y={y:?}");
                }
            }
        }
    }

    #[test]
    fn origins_fuse_right_biased() {
        let o = Q0Origin::Q0(range(1, 3)).append(Q0Origin::Q0Erased(range(5, 7)));
        // The right origin wins but keeps the fused range, and `@erased`
        // collapses to the canonical `@0` constructor.
        assert!(matches!(o, Q0Origin::Q0(_)));
        assert_eq!(o.range().intervals().len(), 2);
        // The inferred origin is a unit.
        assert_eq!(
            Q0Origin::Q0Inferred.append(Q0Origin::Q0(range(1, 3))),
            Q0Origin::Q0(range(1, 3))
        );
        assert_eq!(
            Q0Origin::Q0(range(1, 3)).append(Q0Origin::Q0Inferred),
            Q0Origin::Q0(range(1, 3))
        );
    }

    #[test]
    fn null_ignores_nothing_but_the_inferred_omega() {
        assert!(top_quantity().null());
        assert!(!zero_quantity().null());
        assert!(!Quantity::Quantityω(QωOrigin::Qω(range(1, 2))).null());
        assert!(no_user_quantity(&zero_quantity()));
        assert!(!no_user_quantity(&Quantity::Quantity0(Q0Origin::Q0(range(1, 2)))));
    }

    #[test]
    fn display_matches_the_haskell_pretty_printer() {
        assert_eq!(zero_quantity().to_string(), "@0");
        assert_eq!(
            Quantity::Quantity0(Q0Origin::Q0Erased(range(1, 2))).to_string(),
            "@erased"
        );
        assert_eq!(
            Quantity::Quantity1(Q1Origin::Q1Inferred).to_string(),
            "@1"
        );
        assert_eq!(top_quantity().to_string(), "");
        use crate::common::pretty::{render, text};
        let render_q = |q: &Quantity| render(&pretty_quantity(q, text("x")));
        assert_eq!(render_q(&zero_quantity()), "@0 x");
        assert_eq!(render_q(&top_quantity()), "x");
    }

    #[test]
    fn erased_embeds_into_quantity() {
        assert!(!default_erased().is_erased());
        assert!(Erased::Erased(Q0Origin::Q0Inferred).is_erased());
        assert_eq!(erased_from_quantity(&zero_quantity()), Some(Erased::Erased(Q0Origin::Q0Inferred)));
        assert_eq!(
            erased_from_quantity(&Quantity::Quantity1(Q1Origin::Q1Inferred)),
            None
        );
        // Composition mirrors quantity composition on the 0/ω fragment.
        let e = compose_erased(&default_erased(), &Erased::Erased(Q0Origin::Q0Inferred));
        assert!(e.is_erased());
        assert!(same_erased(&e, &Erased::Erased(Q0Origin::Q0Inferred)));
    }

    #[test]
    fn only_the_erasing_quantity_lacks_a_left_adjoint() {
        // `hasLeftAdjoint x` asks whether `x \ y == (x \ 1) <> y` for all `y`.
        assert!(UnderComposition(top_quantity()).has_left_adjoint());
        assert!(UnderComposition(Quantity::Quantity1(Q1Origin::Q1Inferred)).has_left_adjoint());
        // Dividing by 0 makes everything usable, which no left multiplication
        // can reproduce.
        assert!(!UnderComposition(zero_quantity()).has_left_adjoint());
    }
}

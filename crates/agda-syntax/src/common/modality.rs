//! The tuple of modalities carried by every function argument and binder.
//!
//! A [`Modality`] bundles [`Relevance`], [`Quantity`], [`Cohesion`] and
//! [`PolarityModality`].  The components are not fully orthogonal — irrelevant
//! things are also run-time irrelevant — but each is a partially ordered monoid
//! in its own right, and the modality is their pointwise product.

use super::cohesion::*;
use super::polarity::*;
use super::quantity::*;
use super::relevance::*;
use super::support::{
    or_po, Comparable, LeftClosedPOMonoid, Null, POMonoid, POSemigroup, PartialOrdering, POLE,
};
use super::pretty::{hsep, Doc, Pretty};
use crate::position::{fuse_ranges, HasRange, KillRange, Range};

/* -------------------------------------------------------------------------- */
/* Additive and multiplicative wrappers                                       */
/* -------------------------------------------------------------------------- */

/// Type wrapper to indicate an additive monoid/semigroup context.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct UnderAddition<T>(pub T);

/// Type wrapper to indicate a composition (multiplicative) monoid/semigroup
/// context.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct UnderComposition<T>(pub T);

impl<T> UnderAddition<T> {
    /// `pure`.
    pub fn pure(t: T) -> Self {
        UnderAddition(t)
    }
    /// The wrapped value.
    pub fn into_inner(self) -> T {
        self.0
    }
    /// `fmap`.
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> UnderAddition<U> {
        UnderAddition(f(self.0))
    }
}

impl<T> UnderComposition<T> {
    /// `pure`.
    pub fn pure(t: T) -> Self {
        UnderComposition(t)
    }
    /// The wrapped value.
    pub fn into_inner(self) -> T {
        self.0
    }
    /// `fmap`.
    pub fn map<U>(self, f: impl FnOnce(T) -> U) -> UnderComposition<U> {
        UnderComposition(f(self.0))
    }
}

/* -------------------------------------------------------------------------- */
/* Modality                                                                   */
/* -------------------------------------------------------------------------- */

/// A tuple of modalities, which might not be fully orthogonal.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Modality {
    /// Legacy irrelevance.  See Pfenning, LiCS 2001; Abel, Vezzosi and
    /// Winterhalter, ICFP 2017.
    pub relevance: Relevance,
    /// Cardinality / run-time erasure.  See Conor McBride, "I got plenty o'
    /// nutting", Wadlerfest 2016; Bob Atkey, "Syntax and Semantics of
    /// Quantitative Type Theory", LiCS 2018.
    pub quantity: Quantity,
    /// Cohesion, what used to be Agda-flat.  See arXiv:1509.07584.
    pub cohesion: Cohesion,
    /// Polarity annotations (strictly positive, ...).
    pub polarity: PolarityModality,
}

/// Dominance ordering: the pointwise `orPO` of the four components.
impl Comparable for Modality {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        or_po(
            self.relevance.comparable(&other.relevance),
            or_po(
                self.quantity.comparable(&other.quantity),
                or_po(
                    self.cohesion.comparable(&other.cohesion),
                    self.polarity.comparable(&other.polarity),
                ),
            ),
        )
    }
}

/// `hsep [pretty r, pretty q, pretty c, pretty p]`: the components that print
/// as nothing simply disappear.
impl Pretty for Modality {
    fn pretty(&self) -> Doc {
        hsep([
            self.relevance.pretty(),
            self.quantity.pretty(),
            self.cohesion.pretty(),
            self.polarity.pretty(),
        ])
    }
}

/// Non-inlined equality.
///
/// # Deviation from the Haskell original
///
/// Upstream this exists (with a `NOINLINE` pragma) to stop GHC from ballooning
/// code size by inlining the four component comparisons at every use site.  The
/// Rust equivalent is `#[inline(never)]`; the function is otherwise just `==`.
#[inline(never)]
pub fn noinline_eq_modality(a: &Modality, b: &Modality) -> bool {
    a.relevance == b.relevance
        && a.quantity == b.quantity
        && a.cohesion == b.cohesion
        && a.polarity == b.polarity
}

/// `m` can be used wherever an `m'` is required.
pub fn more_usable_modality(m: &Modality, m2: &Modality) -> bool {
    super::support::related(m, POLE, m2)
}

/// `usableModality`.
pub fn usable_modality<A: LensModality>(a: &A) -> bool {
    let m = a.get_modality();
    usable_relevance(&m.relevance)
        && usable_quantity(&m.quantity)
        && usable_cohesion(&m.cohesion)
        && usable_polarity(&m.polarity)
}

/// Multiplicative monoid (the standard monoid), pointwise.
pub fn compose_modality(a: &Modality, b: &Modality) -> Modality {
    Modality {
        relevance: compose_relevance(&a.relevance, &b.relevance),
        quantity: compose_quantity(&a.quantity, &b.quantity),
        cohesion: compose_cohesion(a.cohesion, b.cohesion),
        polarity: compose_polarity(a.polarity, b.polarity),
    }
}

/// Compose with a modality flag from the left, e.g. to update the modality of a
/// pattern variable `a` after a match against something of modality `m`.
pub fn apply_modality<A: LensModality>(m: &Modality, a: &mut A) {
    a.map_modality(|x| compose_modality(m, &x));
}

/// `inverseComposeModality r x` returns the least modality `y` such that
/// `x `moreUsableModality` (r `composeModality` y)` iff
/// `(r `inverseComposeModality` x) `moreUsableModality` y` (Galois connection).
pub fn inverse_compose_modality(a: &Modality, b: &Modality) -> Modality {
    Modality {
        relevance: inverse_compose_relevance(&a.relevance, &b.relevance),
        quantity: inverse_compose_quantity(&a.quantity, &b.quantity),
        cohesion: inverse_compose_cohesion(a.cohesion, b.cohesion),
        polarity: inverse_compose_polarity(a.polarity, b.polarity),
    }
}

/// Left division by a `Modality`, e.g. to modify the context when going into an
/// `m` argument.
///
/// Note that this function does not change quantities.
pub fn inverse_apply_modality_but_not_quantity<A: LensModality>(m: &Modality, a: &mut A) {
    let mut m2 = m.clone();
    m2.quantity = Quantity::Quantity1(Q1Origin::Q1Inferred);
    a.map_modality(|x| inverse_compose_modality(&m2, &x));
}

/// `Modality` forms a pointwise additive monoid.
pub fn add_modality(a: &Modality, b: &Modality) -> Modality {
    Modality {
        relevance: add_relevance(a.relevance.clone(), b.relevance.clone()),
        quantity: add_quantity(a.quantity.clone(), b.quantity.clone()),
        cohesion: add_cohesion(a.cohesion, b.cohesion),
        polarity: add_polarity(a.polarity, b.polarity),
    }
}

/// Identity under addition.
pub fn zero_modality() -> Modality {
    Modality {
        relevance: zero_relevance(),
        quantity: zero_quantity(),
        cohesion: zero_cohesion(),
        polarity: zero_polarity(),
    }
}

/// Identity under composition.
pub fn unit_modality() -> Modality {
    Modality {
        relevance: unit_relevance(),
        quantity: unit_quantity(),
        cohesion: unit_cohesion(),
        polarity: unit_polarity(),
    }
}

/// Absorptive element under addition.
pub fn top_modality() -> Modality {
    Modality {
        relevance: top_relevance(),
        quantity: top_quantity(),
        cohesion: top_cohesion(),
        polarity: top_polarity(),
    }
}

/// The default `Modality`.
///
/// Beware that this is neither the additive unit nor the unit under
/// composition, because the default quantity is ω.
pub fn default_modality() -> Modality {
    Modality {
        relevance: default_relevance(),
        quantity: default_quantity(),
        cohesion: default_cohesion(),
        polarity: default_polarity(),
    }
}

impl Default for Modality {
    fn default() -> Self {
        default_modality()
    }
}

/// The default `Modality` terms are checked against.
pub fn default_check_modality() -> Modality {
    Modality {
        polarity: with_standard_lock(ModalPolarity::StrictlyPositive),
        ..default_modality()
    }
}

/// Extract the positional modality component, for checks regarding only them.
pub fn positional_modality_component(m: &Modality) -> Modality {
    Modality {
        cohesion: m.cohesion,
        ..default_modality()
    }
}

/// Equality ignoring origin.
pub fn same_modality<A: LensModality, B: LensModality>(x: &A, y: &B) -> bool {
    let (m, m2) = (x.get_modality(), y.get_modality());
    same_relevance(&m.relevance, &m2.relevance)
        && same_quantity(&m.quantity, &m2.quantity)
        && same_cohesion(m.cohesion, m2.cohesion)
        && same_polarity(m.polarity, m2.polarity)
}

impl Null for Modality {
    fn null(&self) -> bool {
        self.relevance.null() && self.quantity.null() && self.cohesion.null() && self.polarity.null()
    }
}

impl HasRange for Modality {
    fn range(&self) -> Range {
        fuse_ranges([
            self.relevance.range(),
            self.quantity.range(),
            self.cohesion.range(),
            self.polarity.range(),
        ])
    }
}

impl KillRange for Modality {
    fn kill_range(self) -> Self {
        Modality {
            relevance: self.relevance.kill_range(),
            quantity: self.quantity.kill_range(),
            cohesion: self.cohesion.kill_range(),
            polarity: self.polarity.kill_range(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The Modality lens                                                          */
/* -------------------------------------------------------------------------- */

/// A lens to access the `Modality` attribute in data structures.
///
/// # Deviation from the Haskell original
///
/// The van Laarhoven lenses `lModRelevance`, `lModQuantity`, `lModCohesion`
/// and `lModPolarity` are subsumed by the [`LensRelevance`], [`LensQuantity`],
/// [`LensCohesion`] and [`LensModalPolarity`] instances for `Modality` below:
/// `over lModRelevance f m` is `m.map_relevance(f)`.
pub trait LensModality {
    fn get_modality(&self) -> Modality;

    fn map_modality(&mut self, f: impl FnOnce(Modality) -> Modality);

    fn set_modality(&mut self, m: Modality) {
        self.map_modality(|_| m);
    }
}

impl LensModality for Modality {
    fn get_modality(&self) -> Modality {
        self.clone()
    }
    fn map_modality(&mut self, f: impl FnOnce(Modality) -> Modality) {
        *self = f(self.clone());
    }
}

impl LensRelevance for Modality {
    fn get_relevance(&self) -> Relevance {
        self.relevance.clone()
    }
    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance) {
        self.relevance = f(self.relevance.clone());
    }
}

impl LensQuantity for Modality {
    fn get_quantity(&self) -> Quantity {
        self.quantity.clone()
    }
    fn map_quantity(&mut self, f: impl FnOnce(Quantity) -> Quantity) {
        self.quantity = f(self.quantity.clone());
    }
}

impl LensCohesion for Modality {
    fn get_cohesion(&self) -> Cohesion {
        self.cohesion
    }
    fn map_cohesion(&mut self, f: impl FnOnce(Cohesion) -> Cohesion) {
        self.cohesion = f(self.cohesion);
    }
}

impl LensModalPolarity for Modality {
    fn get_modal_polarity(&self) -> PolarityModality {
        self.polarity
    }
    fn map_modal_polarity(&mut self, f: impl FnOnce(PolarityModality) -> PolarityModality) {
        self.polarity = f(self.polarity);
    }
}

/* --- Default accessors, for types that reach their components through a
       Modality.  The Haskell instances are written in terms of these too. --- */

/// `getRelevanceMod`.
pub fn get_relevance_mod<A: LensModality>(a: &A) -> Relevance {
    a.get_modality().relevance
}

/// `setRelevanceMod`.
pub fn set_relevance_mod<A: LensModality>(r: Relevance, a: &mut A) {
    a.map_modality(|mut m| {
        m.relevance = r;
        m
    });
}

/// `mapRelevanceMod`.
pub fn map_relevance_mod<A: LensModality>(f: impl FnOnce(Relevance) -> Relevance, a: &mut A) {
    a.map_modality(|mut m| {
        m.relevance = f(m.relevance);
        m
    });
}

/// `getQuantityMod`.
pub fn get_quantity_mod<A: LensModality>(a: &A) -> Quantity {
    a.get_modality().quantity
}

/// `setQuantityMod`.
pub fn set_quantity_mod<A: LensModality>(q: Quantity, a: &mut A) {
    a.map_modality(|mut m| {
        m.quantity = q;
        m
    });
}

/// `mapQuantityMod`.
pub fn map_quantity_mod<A: LensModality>(f: impl FnOnce(Quantity) -> Quantity, a: &mut A) {
    a.map_modality(|mut m| {
        m.quantity = f(m.quantity);
        m
    });
}

/// `getCohesionMod`.
pub fn get_cohesion_mod<A: LensModality>(a: &A) -> Cohesion {
    a.get_modality().cohesion
}

/// `setCohesionMod`.
pub fn set_cohesion_mod<A: LensModality>(c: Cohesion, a: &mut A) {
    a.map_modality(|mut m| {
        m.cohesion = c;
        m
    });
}

/// `mapCohesionMod`.
pub fn map_cohesion_mod<A: LensModality>(f: impl FnOnce(Cohesion) -> Cohesion, a: &mut A) {
    a.map_modality(|mut m| {
        m.cohesion = f(m.cohesion);
        m
    });
}

/// `getPolarityMod`.
pub fn get_polarity_mod<A: LensModality>(a: &A) -> PolarityModality {
    a.get_modality().polarity
}

/// `setPolarityMod`.
pub fn set_polarity_mod<A: LensModality>(p: PolarityModality, a: &mut A) {
    a.map_modality(|mut m| {
        m.polarity = p;
        m
    });
}

/// `mapPolarityMod`.
pub fn map_polarity_mod<A: LensModality>(
    f: impl FnOnce(PolarityModality) -> PolarityModality,
    a: &mut A,
) {
    a.map_modality(|mut m| {
        m.polarity = f(m.polarity);
        m
    });
}

/* --- Modality as a partially ordered monoid ------------------------------- */

impl Comparable for UnderComposition<Modality> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderComposition<Modality> {
    fn compose(&self, other: &Self) -> Self {
        UnderComposition(compose_modality(&self.0, &other.0))
    }
}

impl POMonoid for UnderComposition<Modality> {
    fn unit() -> Self {
        UnderComposition(unit_modality())
    }
}

impl LeftClosedPOMonoid for UnderComposition<Modality> {
    fn inverse_compose(&self, other: &Self) -> Self {
        UnderComposition(inverse_compose_modality(&self.0, &other.0))
    }
}

impl Comparable for UnderAddition<Modality> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderAddition<Modality> {
    fn compose(&self, other: &Self) -> Self {
        UnderAddition(add_modality(&self.0, &other.0))
    }
}

impl POMonoid for UnderAddition<Modality> {
    fn unit() -> Self {
        UnderAddition(zero_modality())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample() -> Vec<Modality> {
        let mut out = Vec::new();
        for r in [relevant(), shape_irrelevant(), irrelevant()] {
            for q in [zero_quantity(), unit_quantity()] {
                for c in [Cohesion::Flat, Cohesion::Continuous] {
                    out.push(Modality {
                        relevance: r.clone(),
                        quantity: q.clone(),
                        cohesion: c,
                        polarity: unit_polarity(),
                    });
                }
            }
        }
        out
    }

    #[test]
    fn composition_is_pointwise_and_unital() {
        for m in sample() {
            assert_eq!(compose_modality(&unit_modality(), &m), m, "{m:?}");
            assert_eq!(compose_modality(&m, &unit_modality()), m, "{m:?}");
        }
    }

    #[test]
    fn addition_is_pointwise_and_unital() {
        for m in sample() {
            assert_eq!(add_modality(&zero_modality(), &m), m, "{m:?}");
            assert_eq!(add_modality(&m, &zero_modality()), m, "{m:?}");
        }
    }

    #[test]
    fn the_dominance_order_is_the_conjunction_of_the_components() {
        for a in sample() {
            for b in sample() {
                let componentwise = more_relevant(&a.relevance, &b.relevance)
                    && more_quantity(&a.quantity, &b.quantity)
                    && more_cohesion(a.cohesion, b.cohesion)
                    && more_polarity(a.polarity, b.polarity);
                assert_eq!(
                    more_usable_modality(&a, &b),
                    componentwise,
                    "{a:?} <= {b:?}"
                );
            }
        }
    }

    #[test]
    fn inverse_compose_is_a_galois_connection() {
        for p in sample() {
            for x in sample() {
                for y in sample() {
                    let lhs = more_usable_modality(&inverse_compose_modality(&p, &x), &y);
                    let rhs = more_usable_modality(&x, &compose_modality(&p, &y));
                    assert_eq!(lhs, rhs, "p={p:?} x={x:?} y={y:?}");
                }
            }
        }
    }

    #[test]
    fn the_default_modality_is_neither_unit() {
        let d = default_modality();
        assert_ne!(d, zero_modality());
        assert_ne!(d, unit_modality());
        // ... because the default quantity is the absorptive ω, which happens
        // to coincide with the compositional unit but not the additive one.
        assert!(same_quantity(&d.quantity, &top_quantity()));
        assert!(d.null());
    }

    #[test]
    fn usability_needs_every_component_to_be_usable() {
        let mut m = default_modality();
        assert!(usable_modality(&m));
        m.set_relevance(irrelevant());
        assert!(!usable_modality(&m));
        let mut m = default_modality();
        m.set_quantity(zero_quantity());
        assert!(!usable_modality(&m));
        let mut m = default_modality();
        m.set_cohesion(Cohesion::Sharp);
        assert!(!usable_modality(&m));
    }

    #[test]
    fn inverse_apply_but_not_quantity_leaves_the_quantity_alone() {
        let mut m = Modality {
            quantity: zero_quantity(),
            ..default_modality()
        };
        let divisor = Modality {
            relevance: irrelevant(),
            quantity: zero_quantity(),
            ..default_modality()
        };
        inverse_apply_modality_but_not_quantity(&divisor, &mut m);
        // Dividing by an irrelevant modality makes everything relevant ...
        assert!(is_relevant(&m.relevance));
        // ... while the quantity is untouched, because the divisor's quantity
        // was replaced by the linear one.
        assert!(has_quantity0(&m.quantity));
    }

    #[test]
    fn printing_a_modality_drops_its_silent_components() {
        use super::super::pretty::pretty_show;
        // The default modality is entirely silent.
        assert_eq!(pretty_show(&default_modality()), "");
        let m = Modality {
            relevance: irrelevant(),
            quantity: zero_quantity(),
            cohesion: Cohesion::Flat,
            polarity: negative_polarity(),
        };
        assert_eq!(pretty_show(&m), ". @0 @♭ @-");
    }

    #[test]
    fn positional_component_keeps_only_cohesion() {
        let m = Modality {
            relevance: irrelevant(),
            quantity: zero_quantity(),
            cohesion: Cohesion::Sharp,
            polarity: negative_polarity(),
        };
        let p = positional_modality_component(&m);
        assert_eq!(p.cohesion, Cohesion::Sharp);
        assert_eq!(p.relevance, default_relevance());
        assert!(same_quantity(&p.quantity, &default_quantity()));
    }
}

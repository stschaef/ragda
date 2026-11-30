//! Relevance: the irrelevance component of a [`Modality`](super::Modality).
//!
//! See `Agda.TypeChecking.Irrelevance`.  The information ordering is
//! `Relevant <= ShapeIrrelevant <= Irrelevant`, i.e. more relevant is smaller.

use super::support::{
    comparable_ord, Comparable, LeftClosedPOMonoid, Null, POMonoid, POSemigroup, PartialOrdering,
};
use super::pretty::{render, text_non_empty, Doc, Pretty};
use super::{UnderAddition, UnderComposition};
use crate::position::{HasRange, KillRange, Range, SetRange};
use std::cmp::Ordering;

/* -------------------------------------------------------------------------- */
/* Relevance origin                                                           */
/* -------------------------------------------------------------------------- */

/// Origin of `Relevant`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum OriginRelevant {
    /// User wrote nothing.
    #[default]
    ORelInferred,
    /// User wrote `@relevant`.
    ORelRelevant(Range),
}

/// Origin of `Irrelevant`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum OriginIrrelevant {
    /// User wrote nothing.
    #[default]
    OIrrInferred,
    /// User wrote `.`.
    OIrrDot(Range),
    /// User wrote `@irr`.
    OIrrIrr(Range),
    /// User wrote `@irrelevant`.
    OIrrIrrelevant(Range),
}

/// Origin of `ShapeIrrelevant`.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub enum OriginShapeIrrelevant {
    /// User wrote nothing.
    #[default]
    OShIrrInferred,
    /// User wrote `..`.
    OShIrrDotDot(Range),
    /// User wrote `@shirr`.
    OShIrrShIrr(Range),
    /// User wrote `@shape-irrelevant`.
    OShIrrShapeIrrelevant(Range),
}

impl OriginRelevant {
    /// Right-biased composition: the left relevance acts as context, the right
    /// one as occurrence.
    pub fn append(self, other: OriginRelevant) -> OriginRelevant {
        match (self, other) {
            (OriginRelevant::ORelInferred, o) => o,
            (o, OriginRelevant::ORelInferred) => o,
            (o, OriginRelevant::ORelRelevant(r)) => {
                OriginRelevant::ORelRelevant(o.range().fuse(&r))
            }
        }
    }
}

impl OriginIrrelevant {
    /// Right-biased composition: the left relevance acts as context, the right
    /// one as occurrence.
    pub fn append(self, other: OriginIrrelevant) -> OriginIrrelevant {
        use OriginIrrelevant::*;
        match (self, other) {
            (OIrrInferred, o) => o,
            (o, OIrrInferred) => o,
            (o, OIrrDot(r)) => OIrrDot(o.range().fuse(&r)),
            (o, OIrrIrr(r)) => OIrrIrr(o.range().fuse(&r)),
            (o, OIrrIrrelevant(r)) => OIrrIrrelevant(o.range().fuse(&r)),
        }
    }
}

impl OriginShapeIrrelevant {
    /// Right-biased composition: the left relevance acts as context, the right
    /// one as occurrence.
    pub fn append(self, other: OriginShapeIrrelevant) -> OriginShapeIrrelevant {
        use OriginShapeIrrelevant::*;
        match (self, other) {
            (OShIrrInferred, o) => o,
            (o, OShIrrInferred) => o,
            (o, OShIrrDotDot(r)) => OShIrrDotDot(o.range().fuse(&r)),
            (o, OShIrrShIrr(r)) => OShIrrShIrr(o.range().fuse(&r)),
            (o, OShIrrShapeIrrelevant(r)) => OShIrrShapeIrrelevant(o.range().fuse(&r)),
        }
    }
}

macro_rules! origin_range_instances {
    ($t:ident, $inferred:ident, $($v:ident),+ $(,)?) => {
        impl Null for $t {
            fn null(&self) -> bool {
                matches!(self, $t::$inferred)
            }
        }

        impl HasRange for $t {
            fn range(&self) -> Range {
                match self {
                    $t::$inferred => Range::None,
                    $($t::$v(r))|+ => r.clone(),
                }
            }
        }

        impl SetRange for $t {
            fn set_range(self, r: Range) -> Self {
                match self {
                    $t::$inferred => $t::$inferred,
                    $($t::$v(_) => $t::$v(r.clone()),)+
                }
            }
        }

        impl KillRange for $t {
            fn kill_range(self) -> Self {
                self.set_range(Range::None)
            }
        }
    };
}

origin_range_instances!(OriginRelevant, ORelInferred, ORelRelevant);
origin_range_instances!(
    OriginIrrelevant,
    OIrrInferred,
    OIrrDot,
    OIrrIrr,
    OIrrIrrelevant
);
origin_range_instances!(
    OriginShapeIrrelevant,
    OShIrrInferred,
    OShIrrDotDot,
    OShIrrShIrr,
    OShIrrShapeIrrelevant
);

macro_rules! pretty_via_display {
    ($($t:ty),* $(,)?) => {$(
        impl Pretty for $t {
            fn pretty(&self) -> Doc {
                text_non_empty(&self.to_string())
            }
        }
    )*};
}

pretty_via_display!(OriginRelevant, OriginIrrelevant, OriginShapeIrrelevant, Relevance);

impl std::fmt::Display for OriginRelevant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            OriginRelevant::ORelInferred => "",
            OriginRelevant::ORelRelevant(_) => "@relevant",
        })
    }
}

impl std::fmt::Display for OriginIrrelevant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            OriginIrrelevant::OIrrInferred => "",
            OriginIrrelevant::OIrrDot(_) => ".",
            OriginIrrelevant::OIrrIrr(_) => "@irr",
            OriginIrrelevant::OIrrIrrelevant(_) => "@irrelevant",
        })
    }
}

impl std::fmt::Display for OriginShapeIrrelevant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            OriginShapeIrrelevant::OShIrrInferred => "",
            OriginShapeIrrelevant::OShIrrDotDot(_) => "..",
            OriginShapeIrrelevant::OShIrrShIrr(_) => "@shirr",
            OriginShapeIrrelevant::OShIrrShapeIrrelevant(_) => "@shape-irrelevant",
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Relevance levels                                                           */
/* -------------------------------------------------------------------------- */

/// A function argument can be relevant or irrelevant.
#[derive(Clone, Debug)]
pub enum Relevance {
    /// The argument is (possibly) relevant at compile-time.
    Relevant(OriginRelevant),
    /// Like `Quantity0`, the argument may never flow into evaluation position,
    /// so it is irrelevant at run-time, yet treated relevantly during equality
    /// checking.
    ///
    /// Unlike `Quantity0`, it is used to type `Irrelevant` arguments in
    /// functions: with `--experimental-irrelevance` the type of an irrelevant
    /// function is forced to be shape-irrelevant.  Not enforcing
    /// shape-irrelevant codomains can break subject reduction; see
    /// <https://doi.org/10.2168/LMCS-8(1:29)2012> example 2.8.
    ShapeIrrelevant(OriginShapeIrrelevant),
    /// The argument is irrelevant at compile- and run-time.
    Irrelevant(OriginIrrelevant),
}

/// `relevant`.
pub fn relevant() -> Relevance {
    Relevance::Relevant(OriginRelevant::ORelInferred)
}

/// `irrelevant`.
pub fn irrelevant() -> Relevance {
    Relevance::Irrelevant(OriginIrrelevant::OIrrInferred)
}

/// `shapeIrrelevant`.
pub fn shape_irrelevant() -> Relevance {
    Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrInferred)
}

/// Equality ignoring origin.  This *is* the `Eq` instance, as upstream.
pub fn same_relevance(a: &Relevance, b: &Relevance) -> bool {
    matches!(
        (a, b),
        (Relevance::Relevant(_), Relevance::Relevant(_))
            | (Relevance::Irrelevant(_), Relevance::Irrelevant(_))
            | (Relevance::ShapeIrrelevant(_), Relevance::ShapeIrrelevant(_))
    )
}

impl PartialEq for Relevance {
    fn eq(&self, other: &Self) -> bool {
        same_relevance(self, other)
    }
}
impl Eq for Relevance {}

impl std::hash::Hash for Relevance {
    /// Consistent with `Eq`: the origin is not hashed, because it is not
    /// compared.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&std::mem::discriminant(self), state);
    }
}

/// More relevant is smaller.
impl Ord for Relevance {
    fn cmp(&self, other: &Self) -> Ordering {
        use Relevance::*;
        match (self, other) {
            (a, b) if same_relevance(a, b) => Ordering::Equal,
            // Top.
            (_, Irrelevant(_)) => Ordering::Less,
            (Irrelevant(_), _) => Ordering::Greater,
            // Bottom.
            (Relevant(_), _) => Ordering::Less,
            (_, Relevant(_)) => Ordering::Greater,
            // Redundant case.
            (ShapeIrrelevant(_), ShapeIrrelevant(_)) => Ordering::Equal,
        }
    }
}

impl PartialOrd for Relevance {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// More relevant is smaller.
impl Comparable for Relevance {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        comparable_ord(self, other)
    }
}

/// The default relevance is the identity element under composition.
impl Default for Relevance {
    fn default() -> Self {
        relevant()
    }
}

/// `null` means no information, not even origin or range.
impl Null for Relevance {
    fn null(&self) -> bool {
        match self {
            Relevance::Relevant(o) => o.null(),
            _ => false,
        }
    }
}

impl HasRange for Relevance {
    fn range(&self) -> Range {
        match self {
            Relevance::Relevant(o) => o.range(),
            Relevance::ShapeIrrelevant(o) => o.range(),
            Relevance::Irrelevant(o) => o.range(),
        }
    }
}

impl SetRange for Relevance {
    fn set_range(self, r: Range) -> Self {
        match self {
            Relevance::Relevant(o) => Relevance::Relevant(o.set_range(r)),
            Relevance::ShapeIrrelevant(o) => Relevance::ShapeIrrelevant(o.set_range(r)),
            Relevance::Irrelevant(o) => Relevance::Irrelevant(o.set_range(r)),
        }
    }
}

impl KillRange for Relevance {
    fn kill_range(self) -> Self {
        self.set_range(Range::None)
    }
}

impl std::fmt::Display for Relevance {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Relevance::Relevant(o) => write!(f, "{o}"),
            Relevance::Irrelevant(o) if o.null() => f.write_str("."),
            Relevance::Irrelevant(o) => write!(f, "{o}"),
            Relevance::ShapeIrrelevant(o) if o.null() => f.write_str(".."),
            Relevance::ShapeIrrelevant(o) => write!(f, "{o}"),
        }
    }
}

/// A lens to access the `Relevance` attribute in data structures.
pub trait LensRelevance {
    fn get_relevance(&self) -> Relevance;

    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance);

    fn set_relevance(&mut self, r: Relevance) {
        self.map_relevance(|_| r);
    }
}

impl LensRelevance for Relevance {
    fn get_relevance(&self) -> Relevance {
        self.clone()
    }
    fn map_relevance(&mut self, f: impl FnOnce(Relevance) -> Relevance) {
        *self = f(self.clone());
    }
}

/// `isRelevant`.
pub fn is_relevant<A: LensRelevance>(a: &A) -> bool {
    matches!(a.get_relevance(), Relevance::Relevant(_))
}

/// `isIrrelevant`.
pub fn is_irrelevant<A: LensRelevance>(a: &A) -> bool {
    matches!(a.get_relevance(), Relevance::Irrelevant(_))
}

/// `isShapeIrrelevant`.
pub fn is_shape_irrelevant<A: LensRelevance>(a: &A) -> bool {
    matches!(a.get_relevance(), Relevance::ShapeIrrelevant(_))
}

/// Information ordering:
/// `Relevant <= ShapeIrrelevant <= Irrelevant`.
pub fn more_relevant(a: &Relevance, b: &Relevance) -> bool {
    a <= b
}

/// `usableRelevance rel == False` iff we cannot use a variable of `rel`.
pub fn usable_relevance<A: LensRelevance>(a: &A) -> bool {
    is_relevant(a)
}

/// `Relevance` composition.
///
/// `Irrelevant` is dominant, `Relevant` is neutral; composition coincides with
/// `max`.
pub fn compose_relevance(a: &Relevance, b: &Relevance) -> Relevance {
    use Relevance::*;
    match (a, b) {
        (Relevant(o), Relevant(o2)) => Relevant(o.clone().append(o2.clone())),
        (Relevant(_), r) => r.clone(),
        (r, Relevant(_)) => r.clone(),
        (Irrelevant(o), Irrelevant(o2)) => Irrelevant(o.clone().append(o2.clone())),
        (_, Irrelevant(o)) => Irrelevant(o.clone()),
        (Irrelevant(o), _) => Irrelevant(o.clone()),
        (ShapeIrrelevant(o), ShapeIrrelevant(o2)) => ShapeIrrelevant(o.clone().append(o2.clone())),
    }
}

/// Compose with a relevance flag from the left, e.g. to update the relevance of
/// a pattern variable after a match against something of relevance `rel`.
pub fn apply_relevance<A: LensRelevance>(rel: &Relevance, a: &mut A) {
    a.map_relevance(|x| compose_relevance(rel, &x));
}

/// `inverseComposeRelevance r x` returns the most irrelevant `y` such that
/// `x `moreRelevant` (r `composeRelevance` y)` iff
/// `(r `inverseComposeRelevance` x) `moreRelevant` y` (Galois connection).
pub fn inverse_compose_relevance(r: &Relevance, x: &Relevance) -> Relevance {
    use Relevance::*;
    match (r, x) {
        // Can't get more relevant.
        (_, Relevant(o)) => Relevant(o.clone()),
        // Going to a relevant argument: nothing changes, because `Relevant` is
        // composition-neutral.
        (Relevant(_), x) => x.clone(),
        // Going irrelevant: everything is usable.
        (Irrelevant(_), _) => relevant(),
        // Otherwise irrelevant things remain unusable ...
        (ShapeIrrelevant(_), Irrelevant(o)) => Irrelevant(o.clone()),
        // ... but shape-irrelevant ones become usable.
        (ShapeIrrelevant(_), ShapeIrrelevant(_)) => relevant(),
    }
}

/// Left division by a `Relevance`, e.g. to modify the context when going into a
/// `rel` argument.
pub fn inverse_apply_relevance<A: LensRelevance>(rel: &Relevance, a: &mut A) {
    a.map_relevance(|x| inverse_compose_relevance(rel, &x));
}

/// Combine inferred `Relevance`; the unit is `Irrelevant`.
pub fn add_relevance(a: Relevance, b: Relevance) -> Relevance {
    std::cmp::min(a, b)
}

/// `Relevance` forms a monoid under addition, and even a semiring.
pub fn zero_relevance() -> Relevance {
    irrelevant()
}

/// Identity element under composition.
pub fn unit_relevance() -> Relevance {
    relevant()
}

/// Absorptive element under addition.
pub fn top_relevance() -> Relevance {
    relevant()
}

/// The default `Relevance` is the identity element under composition.
pub fn default_relevance() -> Relevance {
    unit_relevance()
}

/// Irrelevant function arguments may appear non-strictly in the codomain type.
pub fn irrelevant_to_shape_irrelevant(rel: Relevance) -> Relevance {
    match rel {
        Relevance::Irrelevant(_) => shape_irrelevant(),
        rel => rel,
    }
}

/// Applied when working on types (unless `--experimental-irrelevance`).
pub fn shape_irrelevant_to_relevant(rel: Relevance) -> Relevance {
    match rel {
        Relevance::ShapeIrrelevant(_) => relevant(),
        rel => rel,
    }
}

/// `shapeIrrelevantToIrrelevant`.
pub fn shape_irrelevant_to_irrelevant(rel: Relevance) -> Relevance {
    match rel {
        Relevance::ShapeIrrelevant(_) => irrelevant(),
        rel => rel,
    }
}

/// `prettyRelevance`: prefix `doc` with the relevance annotation, without a
/// separating space when the annotation ends in a dot.
pub fn pretty_relevance<A: LensRelevance>(a: &A, doc: Doc) -> Doc {
    let d = a.get_relevance().pretty();
    if render(&d).ends_with('.') {
        d.beside(doc)
    } else {
        d.beside_sp(doc)
    }
}

/* --- Relevance as a partially ordered monoid ------------------------------ */

impl Comparable for UnderComposition<Relevance> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderComposition<Relevance> {
    fn compose(&self, other: &Self) -> Self {
        UnderComposition(compose_relevance(&self.0, &other.0))
    }
}

/// `Relevant` is the unit under composition.
impl POMonoid for UnderComposition<Relevance> {
    fn unit() -> Self {
        UnderComposition(unit_relevance())
    }
}

impl LeftClosedPOMonoid for UnderComposition<Relevance> {
    fn inverse_compose(&self, other: &Self) -> Self {
        UnderComposition(inverse_compose_relevance(&self.0, &other.0))
    }
}

impl Comparable for UnderAddition<Relevance> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderAddition<Relevance> {
    fn compose(&self, other: &Self) -> Self {
        UnderAddition(add_relevance(self.0.clone(), other.0.clone()))
    }
}

/// `Irrelevant` is the unit under addition.
impl POMonoid for UnderAddition<Relevance> {
    fn unit() -> Self {
        UnderAddition(zero_relevance())
    }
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

    fn all() -> Vec<Relevance> {
        vec![relevant(), shape_irrelevant(), irrelevant()]
    }

    #[test]
    fn the_order_is_relevant_below_shape_irrelevant_below_irrelevant() {
        assert!(relevant() < shape_irrelevant());
        assert!(shape_irrelevant() < irrelevant());
        assert!(more_relevant(&relevant(), &irrelevant()));
        assert!(!more_relevant(&irrelevant(), &relevant()));
        // Equality (and hence the order) ignores the origin.
        assert_eq!(
            Relevance::Irrelevant(OriginIrrelevant::OIrrDot(range(1, 2))),
            irrelevant()
        );
    }

    #[test]
    fn composition_is_max_with_unit_relevant() {
        for a in all() {
            assert_eq!(compose_relevance(&unit_relevance(), &a), a);
            assert_eq!(compose_relevance(&a, &unit_relevance()), a);
            for b in all() {
                assert_eq!(
                    compose_relevance(&a, &b),
                    std::cmp::max(a.clone(), b.clone()),
                    "{a:?} {b:?}"
                );
            }
        }
    }

    #[test]
    fn addition_is_min_with_unit_irrelevant() {
        for a in all() {
            assert_eq!(add_relevance(zero_relevance(), a.clone()), a);
            assert_eq!(add_relevance(a.clone(), zero_relevance()), a);
        }
        assert_eq!(add_relevance(relevant(), irrelevant()), relevant());
    }

    #[test]
    fn inverse_compose_is_a_galois_connection() {
        // related (r \ x) POLE y  <==>  related x POLE (r <> y)
        for r in all() {
            for x in all() {
                for y in all() {
                    let lhs = more_relevant(&inverse_compose_relevance(&r, &x), &y);
                    let rhs = more_relevant(&x, &compose_relevance(&r, &y));
                    assert_eq!(lhs, rhs, "r={r:?} x={x:?} y={y:?}");
                }
            }
        }
    }

    #[test]
    fn usability_tracks_relevance() {
        assert!(usable_relevance(&relevant()));
        assert!(!usable_relevance(&shape_irrelevant()));
        assert!(!usable_relevance(&irrelevant()));
    }

    #[test]
    fn conversions_between_the_irrelevances() {
        assert_eq!(irrelevant_to_shape_irrelevant(irrelevant()), shape_irrelevant());
        assert_eq!(irrelevant_to_shape_irrelevant(relevant()), relevant());
        assert_eq!(shape_irrelevant_to_relevant(shape_irrelevant()), relevant());
        assert_eq!(shape_irrelevant_to_irrelevant(shape_irrelevant()), irrelevant());
        assert_eq!(shape_irrelevant_to_irrelevant(relevant()), relevant());
    }

    #[test]
    fn display_and_pretty_relevance() {
        assert_eq!(relevant().to_string(), "");
        assert_eq!(irrelevant().to_string(), ".");
        assert_eq!(shape_irrelevant().to_string(), "..");
        assert_eq!(
            Relevance::Relevant(OriginRelevant::ORelRelevant(range(1, 2))).to_string(),
            "@relevant"
        );
        // No space after a trailing dot.
        use crate::common::pretty::text;
        let p = |r: &Relevance| render(&pretty_relevance(r, text("x")));
        assert_eq!(p(&irrelevant()), ".x");
        assert_eq!(p(&shape_irrelevant()), "..x");
        assert_eq!(p(&relevant()), "x");
        assert_eq!(
            p(&Relevance::Irrelevant(OriginIrrelevant::OIrrIrr(range(1, 2)))),
            "@irr x"
        );
    }

    #[test]
    fn null_only_for_the_inferred_relevant() {
        assert!(relevant().null());
        assert!(!irrelevant().null());
        assert!(!Relevance::Relevant(OriginRelevant::ORelRelevant(range(1, 2))).null());
    }

    #[test]
    fn origins_fuse_keeping_the_right_constructor() {
        let o = OriginIrrelevant::OIrrDot(range(1, 2)).append(OriginIrrelevant::OIrrIrr(range(6, 7)));
        assert!(matches!(o, OriginIrrelevant::OIrrIrr(_)));
        assert_eq!(o.range().intervals().len(), 2);
    }
}

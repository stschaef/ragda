//! Polarity: the strict-positivity component of a
//! [`Modality`](super::Modality).

use super::support::{
    impossible, Comparable, LeftClosedPOMonoid, Null, POAny, POEQ, POGT, POLE, POLT, POMonoid,
    POSemigroup, PartialOrdering,
};
use super::pretty::{text_non_empty, Doc, Pretty};
use super::{UnderAddition, UnderComposition};
use crate::position::{HasRange, KillRange, Range, SetRange};

/// The different polarity options.
///
/// The derived ordering is just used for serialisation and has no particular
/// meaning; the actual order on polarities is the partial order given by
/// [`Comparable`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum ModalPolarity {
    /// The argument will not be used.
    UnusedPolarity,
    /// The argument will only be used in strictly positive position.
    StrictlyPositive,
    /// The argument will only be used in positive position.
    Positive,
    /// The argument will only be used in negative position.
    Negative,
    /// We don't know anything: the argument can be used anywhere.
    #[default]
    MixedPolarity,
}

/// `allModalPolarities`.
pub const ALL_MODAL_POLARITIES: [ModalPolarity; 5] = [
    ModalPolarity::UnusedPolarity,
    ModalPolarity::StrictlyPositive,
    ModalPolarity::Positive,
    ModalPolarity::Negative,
    ModalPolarity::MixedPolarity,
];

/// `allModalPolarities` as a function, for symmetry with the Haskell name.
pub fn all_modal_polarities() -> Vec<ModalPolarity> {
    ALL_MODAL_POLARITIES.to_vec()
}

impl Comparable for ModalPolarity {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        use ModalPolarity::*;
        match (self, other) {
            (x, y) if x == y => POEQ,
            (_, UnusedPolarity) => POLT,
            (UnusedPolarity, _) => POGT,
            (_, MixedPolarity) => POGT,
            (MixedPolarity, _) => POLT,
            (_, Negative) => POAny,
            (Negative, _) => POAny,
            (Positive, StrictlyPositive) => POLT,
            (StrictlyPositive, Positive) => POGT,
            _ => impossible("comparable: ModalPolarity"),
        }
    }
}

impl Pretty for ModalPolarity {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for ModalPolarity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            ModalPolarity::UnusedPolarity => "@unused",
            ModalPolarity::StrictlyPositive => "@++",
            ModalPolarity::Positive => "@+",
            ModalPolarity::Negative => "@-",
            ModalPolarity::MixedPolarity => "",
        })
    }
}

/// `morePolarity' x y` holds when a variable of polarity `x` can be used
/// wherever a variable of polarity `y` is expected.  Note that it means
/// `x <= y`.
pub fn more_polarity_(x: ModalPolarity, y: ModalPolarity) -> bool {
    matches!(x.comparable(&y), POLT | POLE | POEQ)
}

/// `splittablePolarity pol == False` iff we cannot split on a variable of
/// `pol`.
pub fn splittable_polarity<A: LensModalPolarity>(a: &A) -> bool {
    more_polarity_(a.get_modal_polarity().ann, ModalPolarity::MixedPolarity)
}

/// `ModalPolarity` composition.
///
/// `UnusedPolarity` is dominant, `StrictlyPositive` is neutral.
pub fn compose_polarity_(p: ModalPolarity, p2: ModalPolarity) -> ModalPolarity {
    use ModalPolarity::*;
    match (p, p2) {
        (UnusedPolarity, _) => UnusedPolarity,
        (_, UnusedPolarity) => UnusedPolarity,
        (MixedPolarity, _) => MixedPolarity,
        (_, MixedPolarity) => MixedPolarity,
        (Negative, Negative) => Positive,
        (Negative, _) => Negative,
        (_, Negative) => Negative,
        (StrictlyPositive, StrictlyPositive) => StrictlyPositive,
        (_, _) => Positive,
    }
}

/// `inverseComposePolarity' r x` returns the least `y` such that
/// `x `morePolarity'` (r `composePolarity'` y)` iff
/// `(r `inverseComposePolarity'` x) `morePolarity'` y` (Galois connection).
pub fn inverse_compose_polarity_(p: ModalPolarity, x: ModalPolarity) -> ModalPolarity {
    use ModalPolarity::*;
    match (p, x) {
        (MixedPolarity, MixedPolarity) => MixedPolarity,
        (MixedPolarity, _) => UnusedPolarity,
        (StrictlyPositive, x) => x,
        (UnusedPolarity, _) => MixedPolarity,
        (Positive, StrictlyPositive) => UnusedPolarity,
        (Positive, x) => x,
        (Negative, Positive) => Negative,
        (Negative, Negative) => Positive,
        (Negative, MixedPolarity) => MixedPolarity,
        (Negative, _) => UnusedPolarity,
    }
}

/// Combine inferred `ModalPolarity`; the unit is `UnusedPolarity`.
pub fn add_polarity_(p: ModalPolarity, p2: ModalPolarity) -> ModalPolarity {
    use ModalPolarity::*;
    match (p, p2) {
        (MixedPolarity, _) => MixedPolarity,
        (_, MixedPolarity) => MixedPolarity,
        (UnusedPolarity, x) => x,
        (x, UnusedPolarity) => x,
        (Negative, Negative) => Negative,
        (Negative, _) => MixedPolarity,
        (_, Negative) => MixedPolarity,
        (Positive, _) => Positive,
        (_, Positive) => Positive,
        (StrictlyPositive, StrictlyPositive) => StrictlyPositive,
    }
}

/* -------------------------------------------------------------------------- */
/* PolarityModality                                                           */
/* -------------------------------------------------------------------------- */

/// A polarity together with what the user wrote and what it has been divided
/// by.
///
/// # Deviation from the Haskell original
///
/// Upstream, `Eq` compares only [`PolarityModality::ann`] while the derived
/// `Ord` compares all three fields, so `compare x y == EQ` is strictly stronger
/// than `x == y`.  That mismatch is preserved here so that containers keyed on
/// a `Modality` behave as they do upstream; do not assume `Ord` refines `Eq`
/// for this type.
#[derive(Clone, Copy, PartialOrd, Ord, Debug)]
pub struct PolarityModality {
    /// The actual polarity of the variable.
    pub ann: ModalPolarity,
    /// The original polarity annotation written by the user.
    pub origin: ModalPolarity,
    /// The locks of the variable: the composition of all the denominators the
    /// variable has been left-divided by.
    pub lock: ModalPolarity,
}

impl PartialEq for PolarityModality {
    fn eq(&self, other: &Self) -> bool {
        self.ann == other.ann
    }
}
impl Eq for PolarityModality {}

impl std::hash::Hash for PolarityModality {
    /// Consistent with `Eq`: only the annotation is hashed.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::hash::Hash::hash(&self.ann, state);
    }
}

/// `withStandardLock`.
pub fn with_standard_lock(p: ModalPolarity) -> PolarityModality {
    PolarityModality {
        ann: p,
        origin: p,
        lock: ModalPolarity::StrictlyPositive,
    }
}

impl Default for PolarityModality {
    fn default() -> Self {
        default_polarity()
    }
}

impl Null for PolarityModality {
    /// Upstream gives only `empty`, so `null` falls back to "is the default".
    fn null(&self) -> bool {
        *self == default_polarity()
    }
}

impl HasRange for PolarityModality {
    fn range(&self) -> Range {
        Range::None
    }
}

impl SetRange for PolarityModality {
    fn set_range(self, _r: Range) -> Self {
        self
    }
}

impl KillRange for PolarityModality {
    fn kill_range(self) -> Self {
        self
    }
}

impl Pretty for PolarityModality {
    fn pretty(&self) -> Doc {
        self.ann.pretty()
    }
}

impl std::fmt::Display for PolarityModality {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.ann)
    }
}

impl Comparable for PolarityModality {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.ann.comparable(&other.ann)
    }
}

/// A lens to access the `PolarityModality` attribute in data structures.
pub trait LensModalPolarity {
    fn get_modal_polarity(&self) -> PolarityModality;

    fn map_modal_polarity(&mut self, f: impl FnOnce(PolarityModality) -> PolarityModality);

    fn set_modal_polarity(&mut self, p: PolarityModality) {
        self.map_modal_polarity(|_| p);
    }
}

impl LensModalPolarity for PolarityModality {
    fn get_modal_polarity(&self) -> PolarityModality {
        *self
    }
    fn map_modal_polarity(&mut self, f: impl FnOnce(PolarityModality) -> PolarityModality) {
        *self = f(*self);
    }
}

/// Equality for polarities.
pub fn same_polarity(a: PolarityModality, b: PolarityModality) -> bool {
    a.ann == b.ann
}

/// `morePolarity`.
pub fn more_polarity(a: PolarityModality, b: PolarityModality) -> bool {
    more_polarity_(a.ann, b.ann)
}

/// `usablePolarity pol == False` iff we cannot use a variable of `pol`.
pub fn usable_polarity<A: LensModalPolarity>(a: &A) -> bool {
    more_polarity_(
        a.get_modal_polarity().ann,
        ModalPolarity::StrictlyPositive,
    )
}

/// `PolarityModality` composition.
pub fn compose_polarity(a: PolarityModality, b: PolarityModality) -> PolarityModality {
    PolarityModality {
        ann: compose_polarity_(a.ann, b.ann),
        origin: b.origin,
        lock: b.lock,
    }
}

/// Compose with a polarity flag from the left, e.g. to update the polarity of a
/// pattern variable after a match.
pub fn apply_polarity<A: LensModalPolarity>(pol: PolarityModality, a: &mut A) {
    a.map_modal_polarity(|x| compose_polarity(pol, x));
}

/// `inverseComposePolarity`: the Galois adjoint of [`compose_polarity`].
///
/// Note that this also composes the lock of the right argument with the
/// annotation of the left one.
pub fn inverse_compose_polarity(a: PolarityModality, b: PolarityModality) -> PolarityModality {
    PolarityModality {
        ann: inverse_compose_polarity_(a.ann, b.ann),
        origin: b.origin,
        lock: compose_polarity_(b.lock, a.ann),
    }
}

/// Left division by a `PolarityModality`, e.g. to modify the context when
/// going into a `pol` argument.
pub fn inverse_apply_polarity<A: LensModalPolarity>(pol: PolarityModality, a: &mut A) {
    a.map_modal_polarity(|x| inverse_compose_polarity(pol, x));
}

/// Combine inferred `PolarityModality`.
pub fn add_polarity(a: PolarityModality, b: PolarityModality) -> PolarityModality {
    PolarityModality {
        ann: add_polarity_(a.ann, b.ann),
        origin: b.origin,
        lock: b.lock,
    }
}

/// `ModalPolarity` forms a monoid under addition, and even a semiring.
pub fn zero_polarity() -> PolarityModality {
    with_standard_lock(ModalPolarity::UnusedPolarity)
}

/// Identity under composition.
pub fn unit_polarity() -> PolarityModality {
    with_standard_lock(ModalPolarity::StrictlyPositive)
}

/// Alias for `Negative` polarity.
pub fn negative_polarity() -> PolarityModality {
    with_standard_lock(ModalPolarity::Negative)
}

/// Alias for `Mixed` polarity.
pub fn mixed_polarity() -> PolarityModality {
    with_standard_lock(ModalPolarity::MixedPolarity)
}

/// Absorptive element under addition.
pub fn top_polarity() -> PolarityModality {
    mixed_polarity()
}

/// The default, used when not caring about polarity.
pub fn default_polarity() -> PolarityModality {
    mixed_polarity()
}

/// `prettyPolarity`.
pub fn pretty_polarity<A: LensModalPolarity>(a: &A, doc: Doc) -> Doc {
    a.get_modal_polarity().pretty().beside_sp(doc)
}

/* --- Polarity as a partially ordered monoid ------------------------------- */

impl Comparable for UnderComposition<PolarityModality> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderComposition<PolarityModality> {
    fn compose(&self, other: &Self) -> Self {
        UnderComposition(compose_polarity(self.0, other.0))
    }
}

impl POMonoid for UnderComposition<PolarityModality> {
    fn unit() -> Self {
        UnderComposition(unit_polarity())
    }
}

impl LeftClosedPOMonoid for UnderComposition<PolarityModality> {
    fn inverse_compose(&self, other: &Self) -> Self {
        UnderComposition(inverse_compose_polarity(self.0, other.0))
    }
}

impl Comparable for UnderAddition<PolarityModality> {
    fn comparable(&self, other: &Self) -> PartialOrdering {
        self.0.comparable(&other.0)
    }
}

impl POSemigroup for UnderAddition<PolarityModality> {
    fn compose(&self, other: &Self) -> Self {
        UnderAddition(add_polarity(self.0, other.0))
    }
}

impl POMonoid for UnderAddition<PolarityModality> {
    fn unit() -> Self {
        UnderAddition(zero_polarity())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ModalPolarity::*;

    #[test]
    fn comparable_is_total_on_the_declared_cases() {
        // Every pair must be handled: the fallback is __IMPOSSIBLE__.
        for a in ALL_MODAL_POLARITIES {
            for b in ALL_MODAL_POLARITIES {
                let _ = a.comparable(&b);
            }
        }
    }

    #[test]
    fn unused_is_the_top_and_mixed_the_bottom() {
        for p in ALL_MODAL_POLARITIES {
            assert!(more_polarity_(MixedPolarity, p), "mixed <= {p:?}");
            assert!(more_polarity_(p, UnusedPolarity), "{p:?} <= unused");
        }
        assert!(more_polarity_(Positive, StrictlyPositive));
        assert!(!more_polarity_(StrictlyPositive, Positive));
    }

    #[test]
    fn composition_is_a_monoid_with_unit_strictly_positive() {
        for a in ALL_MODAL_POLARITIES {
            assert_eq!(compose_polarity_(StrictlyPositive, a), a);
            assert_eq!(compose_polarity_(a, StrictlyPositive), a);
            assert_eq!(compose_polarity_(UnusedPolarity, a), UnusedPolarity);
            for b in ALL_MODAL_POLARITIES {
                for c in ALL_MODAL_POLARITIES {
                    assert_eq!(
                        compose_polarity_(compose_polarity_(a, b), c),
                        compose_polarity_(a, compose_polarity_(b, c)),
                        "{a:?} {b:?} {c:?}"
                    );
                }
            }
        }
        // Two negations make a positive.
        assert_eq!(compose_polarity_(Negative, Negative), Positive);
    }

    #[test]
    fn addition_is_commutative_with_unit_unused() {
        for a in ALL_MODAL_POLARITIES {
            assert_eq!(add_polarity_(UnusedPolarity, a), a);
            assert_eq!(add_polarity_(a, UnusedPolarity), a);
            for b in ALL_MODAL_POLARITIES {
                assert_eq!(add_polarity_(a, b), add_polarity_(b, a), "{a:?} {b:?}");
            }
        }
        assert_eq!(add_polarity_(Positive, Negative), MixedPolarity);
    }

    #[test]
    fn usable_means_at_most_strictly_positive() {
        // `usablePolarity` is `ann <= StrictlyPositive`, and Mixed is the
        // bottom of the order while Unused is the top.
        assert!(usable_polarity(&with_standard_lock(StrictlyPositive)));
        assert!(usable_polarity(&with_standard_lock(Positive)));
        assert!(usable_polarity(&with_standard_lock(MixedPolarity)));
        assert!(!usable_polarity(&with_standard_lock(UnusedPolarity)));
        assert!(!usable_polarity(&with_standard_lock(Negative)));
        // Splitting needs `ann <= MixedPolarity`, i.e. no information at all.
        assert!(splittable_polarity(&with_standard_lock(MixedPolarity)));
        for p in [UnusedPolarity, StrictlyPositive, Positive, Negative] {
            assert!(!splittable_polarity(&with_standard_lock(p)), "{p:?}");
        }
    }

    #[test]
    fn equality_ignores_origin_and_lock() {
        let a = PolarityModality {
            ann: Positive,
            origin: Negative,
            lock: MixedPolarity,
        };
        let b = with_standard_lock(Positive);
        assert_eq!(a, b);
        assert!(same_polarity(a, b));
        // ... but the ordering does not, as upstream.
        assert_ne!(a.cmp(&b), std::cmp::Ordering::Equal);
    }

    #[test]
    fn inverse_compose_keeps_the_right_origin_and_locks_with_the_left_ann() {
        let p = with_standard_lock(Negative);
        let x = with_standard_lock(Positive);
        let y = inverse_compose_polarity(p, x);
        assert_eq!(y.ann, Negative);
        assert_eq!(y.origin, Positive);
        assert_eq!(y.lock, compose_polarity_(StrictlyPositive, Negative));
    }

    #[test]
    fn display_matches_the_haskell_pretty_printer() {
        assert_eq!(UnusedPolarity.to_string(), "@unused");
        assert_eq!(StrictlyPositive.to_string(), "@++");
        assert_eq!(Positive.to_string(), "@+");
        assert_eq!(Negative.to_string(), "@-");
        assert_eq!(MixedPolarity.to_string(), "");
        use crate::common::pretty::{render, text};
        let p = |m: &PolarityModality| render(&pretty_polarity(m, text("x")));
        assert_eq!(p(&mixed_polarity()), "x");
        assert_eq!(p(&negative_polarity()), "@- x");
    }
}

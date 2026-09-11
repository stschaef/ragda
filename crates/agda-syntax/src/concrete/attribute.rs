//! Mirrors `Agda.Syntax.Concrete.Attribute`: concrete syntax for
//! [`ArgInfo`](crate::common::ArgInfo), and especially for modalities.
//!
//! An attribute is what the user writes after an `@` in a binder or an
//! argument: `@0`, `@erased`, `@irrelevant`, `@tick`, `@(tactic t)` and so on.
//! The parser turns each one into an [`Attr`]; the scope checker later
//! complains about any whose language extension is not enabled.
//!
//! # Deviation from the Haskell original
//!
//! * `attributesMap :: Map String Attribute` becomes the function
//!   [`string_to_attribute`], a `match` on the string.  It needs no global,
//!   no allocation and no lazy initialisation, and the compiler turns it into
//!   a length-and-prefix switch.  The individual tables
//!   ([`relevance_attribute_table`] and friends) are kept as separate look-up
//!   tables, because they are also useful on their own, e.g. for a
//!   "did you mean ...?" message.
//! * `exprToAttribute` calls `prettyShow` on the expression.  Its only caller
//!   needs that same string anyway, so [`expr_to_attribute`] borrows the
//!   expression and takes the rendering as a `&str`; see its documentation.
//! * The `LensAttribute` constraint synonym becomes a blanket-implemented
//!   marker trait of the same name.

use super::Expr;
use crate::common::{
    default_lock, default_polarity, default_rewrite, no_user_quantity, with_standard_lock,
    Cohesion, LensCohesion, LensLock, LensModalPolarity, LensQuantity, LensRelevance,
    LensRewriteAnn, Lock, LockOrigin, ModalPolarity, OriginIrrelevant, OriginRelevant,
    OriginShapeIrrelevant, PolarityModality, Q0Origin, Quantity, Ranged, Relevance, RewriteAnn,
    QωOrigin,
};
use crate::position::{HasRange, KillRange, Range, SetRange};

/// An attribute is a modifier for [`ArgInfo`](crate::common::ArgInfo).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Attribute {
    RelevanceAttribute(Relevance),
    QuantityAttribute(Quantity),
    /// `@(tactic e)`
    TacticAttribute(Box<Ranged<Expr>>),
    CohesionAttribute(Cohesion),
    PolarityAttribute(PolarityModality),
    LockAttribute(Lock),
    /// `@rewrite`, marking a local rewrite-rule argument.
    RewriteAttribute(RewriteAnn),
}

impl HasRange for Attribute {
    fn range(&self) -> Range {
        match self {
            Attribute::RelevanceAttribute(r) => r.range(),
            Attribute::QuantityAttribute(q) => q.range(),
            Attribute::CohesionAttribute(c) => c.range(),
            Attribute::PolarityAttribute(p) => p.range(),
            Attribute::TacticAttribute(e) => e.range(),
            Attribute::LockAttribute(_) => Range::None,
            // Upstream `Concrete/Attribute.hs:55`: `RewriteAttribute _r -> NoRange`.
            Attribute::RewriteAttribute(_) => Range::None,
        }
    }
}

impl SetRange for Attribute {
    fn set_range(self, r: Range) -> Self {
        match self {
            Attribute::RelevanceAttribute(a) => Attribute::RelevanceAttribute(a.set_range(r)),
            Attribute::QuantityAttribute(q) => Attribute::QuantityAttribute(q.set_range(r)),
            Attribute::CohesionAttribute(c) => Attribute::CohesionAttribute(c.set_range(r)),
            Attribute::PolarityAttribute(p) => Attribute::PolarityAttribute(p.set_range(r)),
            // As upstream: `SetRange Expr` is not implemented, so the tactic is
            // left alone.
            Attribute::TacticAttribute(e) => Attribute::TacticAttribute(e),
            Attribute::LockAttribute(l) => Attribute::LockAttribute(l),
            // Upstream `Concrete/Attribute.hs:65`: the range is *not* set.
            Attribute::RewriteAttribute(r) => Attribute::RewriteAttribute(r),
        }
    }
}

impl KillRange for Attribute {
    fn kill_range(self) -> Self {
        match self {
            Attribute::RelevanceAttribute(a) => Attribute::RelevanceAttribute(a.kill_range()),
            Attribute::QuantityAttribute(q) => Attribute::QuantityAttribute(q.kill_range()),
            Attribute::CohesionAttribute(c) => Attribute::CohesionAttribute(c.kill_range()),
            Attribute::PolarityAttribute(p) => Attribute::PolarityAttribute(p.kill_range()),
            Attribute::TacticAttribute(e) => Attribute::TacticAttribute(e.kill_range()),
            Attribute::LockAttribute(l) => Attribute::LockAttribute(l),
            // Upstream `Concrete/Attribute.hs:75`: the range is *not* killed.
            Attribute::RewriteAttribute(r) => Attribute::RewriteAttribute(r),
        }
    }
}

/// A parsed attribute, as the parser hands it on.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Attr {
    /// Range including the `@`.
    pub range: Range,
    /// The concrete, user-written attribute, for error reporting; the `@` is
    /// not included.
    pub name: Box<str>,
    /// The parsed attribute.  Upstream field `theAttr`.
    pub attr: Attribute,
}

/// Information about attributes returned by the parser.
///
/// Code that calls the parser should, if appropriate, complain if support for
/// the given attributes has not been enabled.  Upstream that is
/// `Agda.Syntax.Translation.ConcreteToAbstract.checkAttributes`, which must not
/// run until after pragma options have been set.
pub type Attributes = Vec<Attr>;

impl HasRange for Attr {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl SetRange for Attr {
    fn set_range(self, r: Range) -> Self {
        Attr { range: r, ..self }
    }
}

impl KillRange for Attr {
    fn kill_range(self) -> Self {
        Attr {
            range: Range::None,
            name: self.name,
            attr: self.attr.kill_range(),
        }
    }
}

/// The conjunctive constraint upstream spells
/// `type LensAttribute a = (LensRelevance a, LensQuantity a, ...)`.
pub trait LensAttribute:
    LensRelevance + LensQuantity + LensCohesion + LensModalPolarity + LensLock + LensRewriteAnn
{
}

impl<A> LensAttribute for A where
    A: LensRelevance + LensQuantity + LensCohesion + LensModalPolarity + LensLock + LensRewriteAnn
{
}

/* -------------------------------------------------------------------------- */
/* The attribute tables                                                       */
/* -------------------------------------------------------------------------- */

/// `relevanceAttributeTable`: the modifiers for [`Relevance`].
///
/// The ranges are `noRange` here; [`expr_to_attribute`] sets the real one.
pub fn relevance_attribute_table() -> [(&'static str, Relevance); 5] {
    [
        (
            "irr",
            Relevance::Irrelevant(OriginIrrelevant::OIrrIrr(Range::None)),
        ),
        (
            "irrelevant",
            Relevance::Irrelevant(OriginIrrelevant::OIrrIrrelevant(Range::None)),
        ),
        (
            "shirr",
            Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrShIrr(Range::None)),
        ),
        (
            "shape-irrelevant",
            Relevance::ShapeIrrelevant(OriginShapeIrrelevant::OShIrrShapeIrrelevant(Range::None)),
        ),
        (
            "relevant",
            Relevance::Relevant(OriginRelevant::ORelRelevant(Range::None)),
        ),
    ]
}

/// `quantityAttributeTable`: the modifiers for [`Quantity`].
///
/// Linearity (`@1`, `@linear`) is commented out upstream and stays out here.
pub fn quantity_attribute_table() -> [(&'static str, Quantity); 4] {
    [
        ("0", Quantity::Quantity0(Q0Origin::Q0(Range::None))),
        (
            "erased",
            Quantity::Quantity0(Q0Origin::Q0Erased(Range::None)),
        ),
        ("ω", Quantity::Quantityω(QωOrigin::Qω(Range::None))),
        (
            "plenty",
            Quantity::Quantityω(QωOrigin::QωPlenty(Range::None)),
        ),
    ]
}

/// `cohesionAttributeTable`: the modifiers for [`Cohesion`].
pub const COHESION_ATTRIBUTE_TABLE: [(&str, Cohesion); 4] = [
    ("♭", Cohesion::Flat),
    ("flat", Cohesion::Flat),
    ("♯", Cohesion::Sharp),
    ("sharp", Cohesion::Sharp),
];

/// `polarityAttributeTable`: the modifiers for polarity.
pub fn polarity_attribute_table() -> [(&'static str, PolarityModality); 5] {
    [
        ("unused", with_standard_lock(ModalPolarity::UnusedPolarity)),
        ("++", with_standard_lock(ModalPolarity::StrictlyPositive)),
        ("+", with_standard_lock(ModalPolarity::Positive)),
        ("-", with_standard_lock(ModalPolarity::Negative)),
        ("mixed", with_standard_lock(ModalPolarity::MixedPolarity)),
    ]
}

/// `lockAttributeTable`: the modifiers for [`Lock`].
pub const LOCK_ATTRIBUTE_TABLE: [(&str, Lock); 3] = [
    // The default; should not be used much.
    ("notlock", Lock::IsNotLock),
    ("tick", Lock::IsLock(LockOrigin::LockOTick)),
    ("lock", Lock::IsLock(LockOrigin::LockOLock)),
];

/// `rewriteAttributeTable`: the modifiers for [`RewriteAnn`].
///
/// Upstream notes that this is never actually hit, because `rewrite` is a
/// keyword and so never reaches [`string_to_attribute`]; `@rewrite` is built
/// by the dedicated `'@' 'rewrite'` production instead.  The table is kept
/// because upstream keeps it, and because aliases may be added later.
pub fn rewrite_attribute_table() -> [(&'static str, RewriteAnn); 1] {
    [("rewrite", RewriteAnn::IsRewrite(Range::None))]
}

/// `stringToAttribute`: parse a string into an attribute.
///
/// This is `attributesMap` as a function; see the module deviation note.
pub fn string_to_attribute(s: &str) -> Option<Attribute> {
    if let Some((_, r)) = relevance_attribute_table().into_iter().find(|(k, _)| *k == s) {
        return Some(Attribute::RelevanceAttribute(r));
    }
    if let Some((_, q)) = quantity_attribute_table().into_iter().find(|(k, _)| *k == s) {
        return Some(Attribute::QuantityAttribute(q));
    }
    if let Some((_, c)) = COHESION_ATTRIBUTE_TABLE.iter().find(|(k, _)| *k == s) {
        return Some(Attribute::CohesionAttribute(*c));
    }
    if let Some((_, p)) = polarity_attribute_table().into_iter().find(|(k, _)| *k == s) {
        return Some(Attribute::PolarityAttribute(p));
    }
    if let Some((_, l)) = LOCK_ATTRIBUTE_TABLE.iter().find(|(k, _)| *k == s) {
        return Some(Attribute::LockAttribute(*l));
    }
    if let Some((_, r)) = rewrite_attribute_table().into_iter().find(|(k, _)| *k == s) {
        return Some(Attribute::RewriteAttribute(r));
    }
    None
}

/// `exprToAttribute`: parse an expression into an attribute.
///
/// # Deviation from the Haskell original
///
/// * The expression is borrowed.  Upstream takes it by value only because
///   Haskell has nothing else to take it as; the only thing this function
///   keeps is the `@(tactic e)` payload, which it has to clone in either
///   case.
/// * `rendered` is `prettyShow e`, passed in rather than computed.  Upstream's
///   sole caller, `toAttribute`, has already computed the very same string —
///   it needs it for the `UnknownAttribute` warning and for `attrName` — and
///   recomputing it here would pretty-print the expression twice per
///   `@attribute`.
pub fn expr_to_attribute(r: Range, e: &Expr, rendered: &str) -> Option<Attribute> {
    if let Expr::Paren(_, inner) = e {
        if let Expr::Tactic(_, t) = &**inner {
            return Some(Attribute::TacticAttribute(Box::new(Ranged::new(
                r,
                (**t).clone(),
            ))));
        }
    }
    string_to_attribute(rendered).map(|a| a.set_range(r))
}

/* -------------------------------------------------------------------------- */
/* Applying attributes                                                        */
/* -------------------------------------------------------------------------- */

/// `setAttribute`: set an attribute (of e.g. an [`crate::common::Arg`]),
/// overwriting any previous value.
pub fn set_attribute<A: LensAttribute>(attr: &Attribute, mut a: A) -> A {
    match attr {
        Attribute::RelevanceAttribute(r) => a.set_relevance(r.clone()),
        Attribute::QuantityAttribute(q) => a.set_quantity(q.clone()),
        Attribute::CohesionAttribute(c) => a.set_cohesion(*c),
        Attribute::PolarityAttribute(p) => a.set_modal_polarity(*p),
        Attribute::LockAttribute(l) => a.set_lock(*l),
        Attribute::RewriteAttribute(r) => a.set_rewrite_ann(r.clone()),
        Attribute::TacticAttribute(_) => {}
    }
    a
}

/// `setAttributes`: set attributes left to right, blindly overwriting previous
/// settings.
pub fn set_attributes<A: LensAttribute>(attrs: &[Attribute], mut a: A) -> A {
    for attr in attrs {
        a = set_attribute(attr, a);
    }
    a
}

/// `null (getRelevance a)`: no relevance was written by the user.
fn relevance_is_pristine<A: LensRelevance>(a: &A) -> bool {
    matches!(
        a.get_relevance(),
        Relevance::Relevant(OriginRelevant::ORelInferred)
    )
}

/// `null (getCohesion a)`.
fn cohesion_is_pristine<A: LensCohesion>(a: &A) -> bool {
    matches!(a.get_cohesion(), Cohesion::Continuous)
}

/// `setPristineRelevance`: set the relevance if it is unset.
pub fn set_pristine_relevance<A: LensRelevance>(r: Relevance, mut a: A) -> Option<A> {
    if !relevance_is_pristine(&a) {
        return None;
    }
    a.set_relevance(r);
    Some(a)
}

/// `setPristineQuantity`.
pub fn set_pristine_quantity<A: LensQuantity>(q: Quantity, mut a: A) -> Option<A> {
    if !no_user_quantity(&a) {
        return None;
    }
    a.set_quantity(q);
    Some(a)
}

/// `setPristineCohesion`.
pub fn set_pristine_cohesion<A: LensCohesion>(c: Cohesion, mut a: A) -> Option<A> {
    if !cohesion_is_pristine(&a) {
        return None;
    }
    a.set_cohesion(c);
    Some(a)
}

/// `setPristinePolarity`.
pub fn set_pristine_polarity<A: LensModalPolarity>(p: PolarityModality, mut a: A) -> Option<A> {
    if a.get_modal_polarity() != default_polarity() {
        return None;
    }
    a.set_modal_polarity(p);
    Some(a)
}

/// `setPristineLock`.
pub fn set_pristine_lock<A: LensLock>(l: Lock, mut a: A) -> Option<A> {
    if a.get_lock() != default_lock() {
        return None;
    }
    a.set_lock(l);
    Some(a)
}

/// `setPristineRewriteAnn`: set the `@rewrite` annotation if it is unset.
pub fn set_pristine_rewrite_ann<A: LensRewriteAnn>(r: RewriteAnn, mut a: A) -> Option<A> {
    if a.get_rewrite_ann() != default_rewrite() {
        return None;
    }
    a.set_rewrite_ann(r);
    Some(a)
}

/// `setPristineAttribute`: set an attribute only if it has not been set.
pub fn set_pristine_attribute<A: LensAttribute>(attr: &Attribute, a: A) -> Option<A> {
    match attr {
        Attribute::RelevanceAttribute(r) => set_pristine_relevance(r.clone(), a),
        Attribute::QuantityAttribute(q) => set_pristine_quantity(q.clone(), a),
        Attribute::CohesionAttribute(c) => set_pristine_cohesion(*c, a),
        Attribute::PolarityAttribute(p) => set_pristine_polarity(*p, a),
        Attribute::LockAttribute(l) => set_pristine_lock(*l, a),
        Attribute::RewriteAttribute(r) => set_pristine_rewrite_ann(r.clone(), a),
        Attribute::TacticAttribute(_) => Some(a),
    }
}

/// `setPristineAttributes`: set a list of unset attributes, failing on the
/// first one that is already set.
pub fn set_pristine_attributes<A: LensAttribute>(attrs: &[Attribute], mut a: A) -> Option<A> {
    for attr in attrs {
        a = set_pristine_attribute(attr, a)?;
    }
    Some(a)
}

/* -------------------------------------------------------------------------- */
/* Filtering attributes                                                       */
/* -------------------------------------------------------------------------- */

/// `isRelevanceAttribute`.
pub fn is_relevance_attribute(a: &Attribute) -> Option<&Relevance> {
    match a {
        Attribute::RelevanceAttribute(r) => Some(r),
        _ => None,
    }
}

/// `isQuantityAttribute`.
pub fn is_quantity_attribute(a: &Attribute) -> Option<&Quantity> {
    match a {
        Attribute::QuantityAttribute(q) => Some(q),
        _ => None,
    }
}

/// `isTacticAttribute`.
pub fn is_tactic_attribute(a: &Attribute) -> super::TacticAttribute {
    super::TacticAttribute(match a {
        Attribute::TacticAttribute(t) => Some(t.clone()),
        _ => None,
    })
}

/// `relevanceAttributes`.
pub fn relevance_attributes(attrs: Vec<Attribute>) -> Vec<Attribute> {
    attrs
        .into_iter()
        .filter(|a| is_relevance_attribute(a).is_some())
        .collect()
}

/// `quantityAttributes`.
pub fn quantity_attributes(attrs: Vec<Attribute>) -> Vec<Attribute> {
    attrs
        .into_iter()
        .filter(|a| is_quantity_attribute(a).is_some())
        .collect()
}

/// `tacticAttributes`.
pub fn tactic_attributes(attrs: Vec<Attribute>) -> Vec<Attribute> {
    attrs
        .into_iter()
        .filter(|a| matches!(a, Attribute::TacticAttribute(_)))
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_tables_are_disjoint() {
        // `attributesMap` upstream is built with `fromListWith __IMPOSSIBLE__`,
        // i.e. it asserts that no key occurs twice.
        let mut keys: Vec<&str> = Vec::new();
        keys.extend(relevance_attribute_table().iter().map(|(k, _)| *k));
        keys.extend(quantity_attribute_table().iter().map(|(k, _)| *k));
        keys.extend(COHESION_ATTRIBUTE_TABLE.iter().map(|(k, _)| *k));
        keys.extend(polarity_attribute_table().iter().map(|(k, _)| *k));
        keys.extend(LOCK_ATTRIBUTE_TABLE.iter().map(|(k, _)| *k));
        let n = keys.len();
        keys.sort_unstable();
        keys.dedup();
        assert_eq!(keys.len(), n, "duplicate attribute name");
    }

    #[test]
    fn known_attributes_parse() {
        assert!(matches!(
            string_to_attribute("erased"),
            Some(Attribute::QuantityAttribute(_))
        ));
        assert!(matches!(
            string_to_attribute("irrelevant"),
            Some(Attribute::RelevanceAttribute(_))
        ));
        assert!(matches!(
            string_to_attribute("tick"),
            Some(Attribute::LockAttribute(Lock::IsLock(LockOrigin::LockOTick)))
        ));
        assert!(matches!(
            string_to_attribute("++"),
            Some(Attribute::PolarityAttribute(_))
        ));
        assert!(string_to_attribute("not-an-attribute").is_none());
    }

    #[test]
    fn attribute_ranges_round_trip() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(5, 1, 5)),
        );
        let a = string_to_attribute("irr").expect("known").set_range(r.clone());
        assert_eq!(a.range(), r);
        assert!(a.kill_range().range().is_none());
    }
}

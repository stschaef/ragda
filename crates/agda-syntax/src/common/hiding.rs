//! Hiding: whether an argument is visible, implicit or an instance argument,
//! plus the overlap modes of instances.

use super::pretty::{text, text_non_empty, Doc, Pretty};
use super::support::{impossible, Null};
use crate::position::{HasRange, KillRange, Range, SetRange};

/* -------------------------------------------------------------------------- */
/* Overlapping instances                                                      */
/* -------------------------------------------------------------------------- */

/// Whether an instance argument may be overlapped.
///
/// This exists just for the [`Hiding`] instance and should never combine two
/// different overlapping flags.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Overlappable {
    YesOverlap,
    #[default]
    NoOverlap,
}

impl Overlappable {
    /// # Panics
    /// On `YesOverlap <> NoOverlap` and its mirror image, which upstream marks
    /// `__IMPOSSIBLE__`.
    pub fn append(self, other: Overlappable) -> Overlappable {
        match (self, other) {
            (Overlappable::NoOverlap, Overlappable::NoOverlap) => Overlappable::NoOverlap,
            (Overlappable::YesOverlap, Overlappable::YesOverlap) => Overlappable::YesOverlap,
            _ => impossible("Overlappable: combining different overlapping"),
        }
    }
}

/// The possible overlap modes for an instance, also used for instance
/// candidates.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum OverlapMode {
    /// User-written `OVERLAPPABLE` pragma: this candidate can *be removed* by a
    /// more specific candidate.
    Overlappable,
    /// User-written `OVERLAPPING` pragma: this candidate can *remove* a less
    /// specific candidate.
    Overlapping,
    /// User-written `OVERLAPS` pragma: both overlappable and overlapping.
    Overlaps,
    /// No user-written overlap pragma.  This instance can be overlapped by an
    /// `OVERLAPPING` instance, and it can overlap `OVERLAPPABLE` instances.
    #[default]
    DefaultOverlap,
    /// User-written `INCOHERENT` pragma: both overlappable and overlapping;
    /// and, if there are multiple candidates after all overlap has been
    /// handled, make an arbitrary choice.
    Incoherent,
    /// Overlapping instances in record fields.
    FieldOverlap,
}

impl OverlapMode {
    /// `[minBound..maxBound]`.
    pub const ALL: [OverlapMode; 6] = [
        OverlapMode::Overlappable,
        OverlapMode::Overlapping,
        OverlapMode::Overlaps,
        OverlapMode::DefaultOverlap,
        OverlapMode::Incoherent,
        OverlapMode::FieldOverlap,
    ];
}

impl Pretty for OverlapMode {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for OverlapMode {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            OverlapMode::Overlappable => "OVERLAPPABLE",
            OverlapMode::Overlapping => "OVERLAPPING",
            OverlapMode::Incoherent => "INCOHERENT",
            OverlapMode::Overlaps => "OVERLAPS",
            OverlapMode::FieldOverlap => "overlap",
            OverlapMode::DefaultOverlap => "",
        })
    }
}

impl KillRange for OverlapMode {
    fn kill_range(self) -> Self {
        self
    }
}

/// A lens onto the overlap mode of an instance or candidate.
pub trait HasOverlapMode {
    fn get_overlap_mode(&self) -> OverlapMode;
    fn set_overlap_mode(&mut self, m: OverlapMode);
}

impl HasOverlapMode for OverlapMode {
    fn get_overlap_mode(&self) -> OverlapMode {
        *self
    }
    fn set_overlap_mode(&mut self, m: OverlapMode) {
        *self = m;
    }
}

/// `isIncoherent`.
pub fn is_incoherent<A: HasOverlapMode>(x: &A) -> bool {
    matches!(x.get_overlap_mode(), OverlapMode::Incoherent)
}

/// `isOverlappable`.
pub fn is_overlappable<A: HasOverlapMode>(x: &A) -> bool {
    matches!(
        x.get_overlap_mode(),
        OverlapMode::Overlappable | OverlapMode::Incoherent | OverlapMode::Overlaps
    )
}

/// `isOverlapping`.
pub fn is_overlapping<A: HasOverlapMode>(x: &A) -> bool {
    matches!(
        x.get_overlap_mode(),
        OverlapMode::Overlapping | OverlapMode::Incoherent | OverlapMode::Overlaps
    )
}

/* -------------------------------------------------------------------------- */
/* Hiding                                                                     */
/* -------------------------------------------------------------------------- */

/// Is an argument visible, implicit, or found by instance search?
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Hiding {
    Hidden,
    Instance(Overlappable),
    #[default]
    NotHidden,
}

/// `hidingToString`.
pub fn hiding_to_string(h: Hiding) -> &'static str {
    match h {
        Hiding::Hidden => "hidden",
        Hiding::NotHidden => "visible",
        Hiding::Instance(_) => "instance",
    }
}

impl Pretty for Hiding {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

impl std::fmt::Display for Hiding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(hiding_to_string(*self))
    }
}

impl Null for Hiding {
    /// `empty = NotHidden`.  Upstream gives no `null`, so it falls back to
    /// "is the unit".
    fn null(&self) -> bool {
        matches!(self, Hiding::NotHidden)
    }
}

impl Hiding {
    /// `Hiding` is an idempotent partial monoid with unit `NotHidden`.
    ///
    /// # Panics
    /// `Instance` and `NotHidden` are compatible (`NotHidden` is the unit), but
    /// `Hidden` and `Instance` are not: combining them is `__IMPOSSIBLE__`
    /// upstream and panics here.
    pub fn append(self, other: Hiding) -> Hiding {
        match (self, other) {
            (Hiding::NotHidden, h) => h,
            (h, Hiding::NotHidden) => h,
            (Hiding::Hidden, Hiding::Hidden) => Hiding::Hidden,
            (Hiding::Instance(o), Hiding::Instance(o2)) => Hiding::Instance(o.append(o2)),
            _ => impossible("Hiding: combining Hidden with Instance"),
        }
    }
}

impl HasRange for Hiding {
    fn range(&self) -> Range {
        Range::None
    }
}

impl KillRange for Hiding {
    fn kill_range(self) -> Self {
        self
    }
}

/* -------------------------------------------------------------------------- */
/* WithHiding                                                                 */
/* -------------------------------------------------------------------------- */

/// Decorating something with [`Hiding`] information.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct WithHiding<A> {
    pub hiding: Hiding,
    pub thing: A,
}

impl<A> WithHiding<A> {
    pub fn new(hiding: Hiding, thing: A) -> Self {
        WithHiding { hiding, thing }
    }

    /// `pure`: decorate with the unit, `NotHidden`.
    pub fn pure(thing: A) -> Self {
        WithHiding {
            hiding: Hiding::NotHidden,
            thing,
        }
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> WithHiding<B> {
        WithHiding {
            hiding: self.hiding,
            thing: f(self.thing),
        }
    }

    /// `<*>`, specialised to applying a decorated function: the two hidings are
    /// combined with [`Hiding::append`].
    pub fn ap<B>(self, other: WithHiding<B>) -> WithHiding<(A, B)> {
        WithHiding {
            hiding: self.hiding.append(other.hiding),
            thing: (self.thing, other.thing),
        }
    }
}

impl<A> super::support::Decoration for WithHiding<A> {
    type Inner = A;
    type Mapped<B> = WithHiding<B>;

    fn dget(&self) -> &A {
        &self.thing
    }

    fn dmap<B>(self, f: impl FnOnce(A) -> B) -> WithHiding<B> {
        self.map(f)
    }
}

impl<A: HasRange> HasRange for WithHiding<A> {
    fn range(&self) -> Range {
        self.thing.range()
    }
}

impl<A: SetRange> SetRange for WithHiding<A> {
    fn set_range(self, r: Range) -> Self {
        self.map(|a| a.set_range(r))
    }
}

impl<A: KillRange> KillRange for WithHiding<A> {
    fn kill_range(self) -> Self {
        self.map(KillRange::kill_range)
    }
}

impl<A: Pretty> Pretty for WithHiding<A> {
    fn pretty(&self) -> Doc {
        pretty_hiding(self, |d| d, self.thing.pretty())
    }
}

/* -------------------------------------------------------------------------- */
/* The Hiding lens                                                            */
/* -------------------------------------------------------------------------- */

/// A lens to access the `Hiding` attribute in data structures.
pub trait LensHiding {
    fn get_hiding(&self) -> Hiding;

    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding);

    fn set_hiding(&mut self, h: Hiding) {
        self.map_hiding(|_| h);
    }
}

impl LensHiding for Hiding {
    fn get_hiding(&self) -> Hiding {
        *self
    }
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        *self = f(*self);
    }
}

impl<A> LensHiding for WithHiding<A> {
    fn get_hiding(&self) -> Hiding {
        self.hiding
    }
    fn map_hiding(&mut self, f: impl FnOnce(Hiding) -> Hiding) {
        self.hiding = f(self.hiding);
    }
}

/// Monoidal composition of the `Hiding` information in some data.
pub fn merge_hiding<A: LensHiding>(w: WithHiding<A>) -> A {
    let h = w.hiding;
    let mut a = w.thing;
    a.map_hiding(|h2| h.append(h2));
    a
}

/// `NotHidden` arguments are visible.
pub fn visible<A: LensHiding>(a: &A) -> bool {
    a.get_hiding() == Hiding::NotHidden
}

/// `Instance` and `Hidden` arguments are not visible.
pub fn not_visible<A: LensHiding>(a: &A) -> bool {
    a.get_hiding() != Hiding::NotHidden
}

/// `Hidden` arguments are hidden.
pub fn hidden<A: LensHiding>(a: &A) -> bool {
    a.get_hiding() == Hiding::Hidden
}

/// `hide`.
pub fn hide<A: LensHiding>(a: &mut A) {
    a.set_hiding(Hiding::Hidden);
}

/// `hideOrKeepInstance`.
pub fn hide_or_keep_instance<A: LensHiding>(a: &mut A) {
    match a.get_hiding() {
        Hiding::Hidden | Hiding::Instance(_) => {}
        Hiding::NotHidden => a.set_hiding(Hiding::Hidden),
    }
}

/// `makeInstance`.
pub fn make_instance<A: LensHiding>(a: &mut A) {
    make_instance_(Overlappable::NoOverlap, a);
}

/// `hide`, in value-returning form.
///
/// The `&mut` setters above are the primitive, but a parser transcribed from
/// `Parser.y` mostly wants to *produce* a hidden binder inside an iterator
/// chain or a `match` arm.  Spelling that as `let mut x = ..; hide(&mut x); x`
/// at every site reads as transliterated Haskell; these two collapse it.
#[inline]
#[must_use]
pub fn with_hidden<A: LensHiding>(mut a: A) -> A {
    hide(&mut a);
    a
}

/// `makeInstance`, in value-returning form.  See [`with_hidden`].
#[inline]
#[must_use]
pub fn with_instance<A: LensHiding>(mut a: A) -> A {
    make_instance(&mut a);
    a
}

/// `makeInstance'`, in value-returning form.  See [`with_hidden`].
#[inline]
#[must_use]
pub fn with_instance_<A: LensHiding>(o: Overlappable, mut a: A) -> A {
    make_instance_(o, &mut a);
    a
}

/// `makeInstance'`.
pub fn make_instance_<A: LensHiding>(o: Overlappable, a: &mut A) {
    a.set_hiding(Hiding::Instance(o));
}

/// `isYesOverlap`.
pub fn is_yes_overlap<A: LensHiding>(a: &A) -> bool {
    matches!(a.get_hiding(), Hiding::Instance(Overlappable::YesOverlap))
}

/// `isInstance`.
pub fn is_instance<A: LensHiding>(a: &A) -> bool {
    matches!(a.get_hiding(), Hiding::Instance(_))
}

/// Do two things have the same hiding?  Ignores [`Overlappable`].
pub fn same_hiding<A: LensHiding, B: LensHiding>(x: &A, y: &B) -> bool {
    match (x.get_hiding(), y.get_hiding()) {
        (Hiding::Instance(_), Hiding::Instance(_)) => true,
        (hx, hy) => hx == hy,
    }
}

/// `prettyHiding info parens doc` puts the correct braces around `doc`
/// according to `info`, and returns `parens doc` for a visible thing.
///
/// # Deviation from the Haskell original
///
/// Upstream uses `braces'` and `dbraces` from `Agda.Syntax.Concrete.Glyph`,
/// which is not ported yet: `braces'` inserts a space when the document starts
/// or ends with a character that would form a comment token together with the
/// brace, and `dbraces` renders as `⦃ ⦄` or `{{ }}` depending on
/// `--no-unicode`.  Until that module lands this uses plain braces and the
/// Unicode double braces.
pub fn pretty_hiding<A: LensHiding>(a: &A, parens: impl FnOnce(Doc) -> Doc, doc: Doc) -> Doc {
    match a.get_hiding() {
        Hiding::Hidden => super::pretty::braces(doc),
        Hiding::Instance(_) => text("\u{2983}").beside_sp(doc).beside_sp(text("\u{2984}")),
        Hiding::NotHidden => parens(doc),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hiding_is_an_idempotent_monoid_with_unit_not_hidden() {
        let hs = [
            Hiding::NotHidden,
            Hiding::Hidden,
            Hiding::Instance(Overlappable::NoOverlap),
        ];
        for h in hs {
            assert_eq!(Hiding::NotHidden.append(h), h);
            assert_eq!(h.append(Hiding::NotHidden), h);
            assert_eq!(h.append(h), h, "idempotent at {h:?}");
        }
    }

    #[test]
    #[should_panic(expected = "IMPOSSIBLE")]
    fn combining_hidden_with_instance_is_impossible() {
        let _ = Hiding::Hidden.append(Hiding::Instance(Overlappable::NoOverlap));
    }

    #[test]
    fn same_hiding_ignores_overlappable() {
        let a = Hiding::Instance(Overlappable::YesOverlap);
        let b = Hiding::Instance(Overlappable::NoOverlap);
        assert!(same_hiding(&a, &b));
        assert_ne!(a, b);
        assert!(!same_hiding(&a, &Hiding::Hidden));
        assert!(is_yes_overlap(&a));
        assert!(!is_yes_overlap(&b));
        assert!(is_instance(&a) && is_instance(&b));
    }

    #[test]
    fn visibility_predicates() {
        assert!(visible(&Hiding::NotHidden));
        assert!(!visible(&Hiding::Hidden));
        assert!(not_visible(&Hiding::Instance(Overlappable::NoOverlap)));
        assert!(hidden(&Hiding::Hidden));

        let mut h = Hiding::NotHidden;
        hide(&mut h);
        assert_eq!(h, Hiding::Hidden);

        let mut h = Hiding::Instance(Overlappable::YesOverlap);
        hide_or_keep_instance(&mut h);
        assert_eq!(h, Hiding::Instance(Overlappable::YesOverlap));
        let mut h = Hiding::NotHidden;
        hide_or_keep_instance(&mut h);
        assert_eq!(h, Hiding::Hidden);
    }

    #[test]
    fn merge_hiding_composes_the_decoration_into_the_payload() {
        let w = WithHiding::new(Hiding::Hidden, Hiding::NotHidden);
        assert_eq!(merge_hiding(w), Hiding::Hidden);
        let w = WithHiding::new(Hiding::NotHidden, Hiding::Hidden);
        assert_eq!(merge_hiding(w), Hiding::Hidden);
    }

    #[test]
    fn with_hiding_forwards_ranges_to_the_payload() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(3, 1, 3)),
        );
        let w = WithHiding::new(Hiding::Hidden, r.clone());
        assert_eq!(w.range(), r);
        assert!(w.kill_range().thing.is_none());
    }

    #[test]
    fn overlap_mode_predicates() {
        assert!(is_incoherent(&OverlapMode::Incoherent));
        assert!(is_overlappable(&OverlapMode::Incoherent));
        assert!(is_overlapping(&OverlapMode::Incoherent));
        assert!(is_overlappable(&OverlapMode::Overlappable));
        assert!(!is_overlapping(&OverlapMode::Overlappable));
        assert!(is_overlapping(&OverlapMode::Overlapping));
        assert!(!is_overlappable(&OverlapMode::Overlapping));
        assert!(is_overlappable(&OverlapMode::Overlaps) && is_overlapping(&OverlapMode::Overlaps));
        assert!(!is_incoherent(&OverlapMode::DefaultOverlap));
        assert_eq!(OverlapMode::DefaultOverlap.to_string(), "");
    }

    #[test]
    fn pretty_hiding_picks_the_brackets() {
        use super::super::pretty::{parens as doc_parens, pretty_show, render, text};
        let doc = |h: Hiding| render(&pretty_hiding(&h, |d| d, text("x")));
        assert_eq!(doc(Hiding::Hidden), "{x}");
        assert_eq!(
            doc(Hiding::Instance(Overlappable::NoOverlap)),
            "\u{2983} x \u{2984}"
        );
        assert_eq!(doc(Hiding::NotHidden), "x");
        assert_eq!(
            render(&pretty_hiding(&Hiding::NotHidden, doc_parens, text("x"))),
            "(x)"
        );
        // The `Pretty` instance of `WithHiding` is `prettyHiding` at identity.
        assert_eq!(pretty_show(&WithHiding::new(Hiding::Hidden, "x")), "{x}");
    }
}

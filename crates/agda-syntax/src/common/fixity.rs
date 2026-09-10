//! Fixity and precedence of operators.
//!
//! Note that `Agda.Syntax.Fixity` is a *different* module (ported as
//! [`crate::fixity`]); the types below live in `Agda.Syntax.Common` upstream,
//! and so they live here.  `crate::fixity` re-exports them, so that a module
//! that reads as though it imported `Agda.Syntax.Fixity` still finds them.

use super::pretty::{
    hcat, hl_keyword, text, text_non_empty, to_string_without_dot_zero, Doc, Pretty,
};
use super::support::Null;
use crate::position::{HasRange, KillRange, Range};
use std::cmp::Ordering;

/// Precedence level of an operator, e.g. the `20` in `infixl 20 _+_`.
///
/// # Deviation from the Haskell original
///
/// `type PrecedenceLevel = Double`.  Agda really does accept fractional levels
/// (`infix 0.5 _;_`), so the payload stays a `f64`, but it is wrapped in a
/// newtype in order to carry a total [`Ord`], which `f64` lacks — the operator
/// parser keys a `BTreeMap` on it.  The order is [`f64::total_cmp`] on a value
/// normalised so that `-0.0` and `0.0` compare and hash alike, which agrees
/// with Haskell's `Ord Double` on every value the lexer can produce (a finite
/// decimal literal).  `NaN` cannot arise from a fixity declaration; if one were
/// constructed by hand it would compare below everything else rather than being
/// incomparable, which is the one point where this differs from the Haskell.
#[derive(Clone, Copy, Debug, Default)]
pub struct PrecedenceLevel(pub f64);

impl PrecedenceLevel {
    pub const fn new(level: f64) -> PrecedenceLevel {
        PrecedenceLevel(level)
    }

    /// The stored level with `-0.0` normalised to `0.0`, so that `Eq`, `Ord`
    /// and `Hash` agree.
    fn key(self) -> f64 {
        if self.0 == 0.0 {
            0.0
        } else {
            self.0
        }
    }
}

impl PartialEq for PrecedenceLevel {
    fn eq(&self, other: &Self) -> bool {
        self.key().to_bits() == other.key().to_bits()
    }
}
impl Eq for PrecedenceLevel {}
impl PartialOrd for PrecedenceLevel {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PrecedenceLevel {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().total_cmp(&other.key())
    }
}
impl std::hash::Hash for PrecedenceLevel {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().to_bits().hash(state);
    }
}

/// `toStringWithoutDotZero`: `20`, not `20.0`.
impl std::fmt::Display for PrecedenceLevel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&to_string_without_dot_zero(self.0))
    }
}

impl Pretty for PrecedenceLevel {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

/// The declared fixity level of an operator, if any.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum FixityLevel {
    /// No fixity declared.
    #[default]
    Unrelated,
    /// Fixity level declared as the number.
    Related(PrecedenceLevel),
}

impl FixityLevel {
    /// `Related` from a raw level.
    pub const fn related(level: f64) -> FixityLevel {
        FixityLevel::Related(PrecedenceLevel::new(level))
    }

    /// The `Null` instance: `Unrelated` is the empty level.
    pub fn is_null(self) -> bool {
        matches!(self, FixityLevel::Unrelated)
    }

    /// The level, if related.
    pub fn level(self) -> Option<PrecedenceLevel> {
        match self {
            FixityLevel::Unrelated => None,
            FixityLevel::Related(l) => Some(l),
        }
    }
}

impl Null for FixityLevel {
    fn null(&self) -> bool {
        matches!(self, FixityLevel::Unrelated)
    }
}

impl std::fmt::Display for FixityLevel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            FixityLevel::Unrelated => Ok(()),
            FixityLevel::Related(d) => write!(f, "{d}"),
        }
    }
}

impl Pretty for FixityLevel {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

/// Associativity.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Associativity {
    #[default]
    NonAssoc,
    LeftAssoc,
    RightAssoc,
}

impl std::fmt::Display for Associativity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Associativity::LeftAssoc => "infixl",
            Associativity::RightAssoc => "infixr",
            Associativity::NonAssoc => "infix",
        })
    }
}

impl Pretty for Associativity {
    fn pretty(&self) -> Doc {
        text_non_empty(&self.to_string())
    }
}

/// Fixity of operators.
///
/// Equality and ordering compare the level and the associativity only; the
/// range is ignored.
#[derive(Clone, Debug)]
pub struct Fixity {
    /// Range of the whole fixity declaration.
    pub range: Range,
    pub level: FixityLevel,
    pub assoc: Associativity,
}

impl Fixity {
    /// `noFixity`: what a name that has no fixity declaration gets.
    pub const NONE: Fixity = Fixity {
        range: Range::None,
        level: FixityLevel::Unrelated,
        assoc: Associativity::NonAssoc,
    };

    /// `defaultFixity`: `infix 20`, the fixity `Unrelated` names are treated as
    /// having once parsing actually has to happen.
    pub const DEFAULT: Fixity = Fixity {
        range: Range::None,
        level: FixityLevel::related(20.0),
        assoc: Associativity::NonAssoc,
    };

    pub fn new(range: Range, level: FixityLevel, assoc: Associativity) -> Fixity {
        Fixity {
            range,
            level,
            assoc,
        }
    }

    /// The `Null` instance: a fixity is empty when its level is `Unrelated`.
    pub fn is_null(&self) -> bool {
        self.level.is_null()
    }

    /// The key `Eq` and `Ord` compare on.  See the [`PartialEq`] impl.
    fn key(&self) -> (FixityLevel, Associativity) {
        (self.level, self.assoc)
    }
}

/// `noFixity`.
pub fn no_fixity() -> Fixity {
    Fixity::NONE
}

/// `defaultFixity`.
pub fn default_fixity() -> Fixity {
    Fixity::DEFAULT
}

impl Default for Fixity {
    fn default() -> Self {
        no_fixity()
    }
}

/// Two fixities are equal when their level and associativity agree.
///
/// The range is deliberately *not* compared: upstream defines
/// ``compare = compare `on` (fixityLevel &&& fixityAssoc)`` and `(==)` in terms
/// of `compare`, because fixities are compared to decide bracketing and to
/// merge notations, where the position of the declaration is irrelevant — two
/// `infixl 20` declarations in different files must count as the same fixity.
impl PartialEq for Fixity {
    fn eq(&self, other: &Self) -> bool {
        self.key() == other.key()
    }
}
impl Eq for Fixity {}

/// Ordered by level, then associativity; the range is ignored, as for [`Eq`].
impl Ord for Fixity {
    fn cmp(&self, other: &Self) -> Ordering {
        self.key().cmp(&other.key())
    }
}

impl PartialOrd for Fixity {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl std::hash::Hash for Fixity {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.key().hash(state);
    }
}

impl Null for Fixity {
    fn null(&self) -> bool {
        self.level.null()
    }
}

impl HasRange for Fixity {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl KillRange for Fixity {
    fn kill_range(self) -> Self {
        Fixity {
            range: Range::None,
            ..self
        }
    }
}

impl Pretty for Fixity {
    fn pretty(&self) -> Doc {
        match self.level {
            FixityLevel::Unrelated => super::pretty::empty(),
            FixityLevel::Related(_) => self.assoc.pretty().beside_sp(self.level.pretty()),
        }
    }
}

/// `infixl 20`, or nothing at all for an unrelated fixity.
impl std::fmt::Display for Fixity {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.level {
            FixityLevel::Unrelated => Ok(()),
            FixityLevel::Related(_) => write!(f, "{} {}", self.assoc, self.level),
        }
    }
}

/// Notation coupled with `Fixity`.
///
/// The notation is handled as the fixity in the renamer, hence they are grouped
/// together in this type.
///
/// # Deviation from the Haskell original
///
/// Upstream this is `Fixity'`; a trailing underscore stands for the prime,
/// since Rust has no primed identifiers.
#[derive(Clone, Debug, Default)]
pub struct Fixity_ {
    pub fixity: Fixity,
    pub notation: super::notation::Notation,
    /// Range of the name in the fixity declaration, used for correct
    /// highlighting (issue #2140).
    pub name_range: Range,
}

impl Fixity_ {
    /// `noFixity'`.
    pub const NONE: Fixity_ = Fixity_ {
        fixity: Fixity::NONE,
        notation: Vec::new(),
        name_range: Range::None,
    };

    pub fn new(
        fixity: Fixity,
        notation: super::notation::Notation,
        name_range: Range,
    ) -> Fixity_ {
        Fixity_ {
            fixity,
            notation,
            name_range,
        }
    }

    /// The `Null` instance: no fixity *and* no notation.
    pub fn is_null(&self) -> bool {
        self.fixity.is_null() && self.notation.is_empty()
    }
}

/// `noFixity'`.
pub fn no_fixity_() -> Fixity_ {
    Fixity_::NONE
}

/// The name range is ignored.
impl PartialEq for Fixity_ {
    fn eq(&self, other: &Self) -> bool {
        self.fixity == other.fixity && self.notation == other.notation
    }
}
impl Eq for Fixity_ {}

impl Null for Fixity_ {
    fn null(&self) -> bool {
        self.fixity.null() && self.notation.is_empty()
    }
}

/// Note that there are ranges also in `Fixity` and `Notation`, but we are
/// biased here on the range used for error reporting.
impl HasRange for Fixity_ {
    fn range(&self) -> Range {
        self.name_range.clone()
    }
}

/// Kills all ranges, not just the name range.
impl KillRange for Fixity_ {
    fn kill_range(self) -> Self {
        Fixity_ {
            fixity: self.fixity.kill_range(),
            notation: self.notation.kill_range(),
            name_range: Range::None,
        }
    }
}

impl Pretty for Fixity_ {
    fn pretty(&self) -> Doc {
        if self.notation.is_empty() {
            self.fixity.pretty()
        } else {
            // `prettyList` for a notation is `hcat . map pretty`.
            hl_keyword(text("syntax"))
                .beside_sp(hcat(self.notation.iter().map(Pretty::pretty)))
        }
    }
}

impl std::fmt::Display for Fixity_ {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.notation.is_empty() {
            write!(f, "{}", self.fixity)
        } else {
            write!(f, "syntax ")?;
            for part in &self.notation {
                write!(f, "{part}")?;
            }
            Ok(())
        }
    }
}

/// `class LensFixity`: things that contain a [`Fixity`].
pub trait LensFixity {
    fn fixity(&self) -> &Fixity;
    fn fixity_mut(&mut self) -> &mut Fixity;

    /// `set lensFixity`.
    fn set_fixity(&mut self, f: Fixity) {
        *self.fixity_mut() = f;
    }
}

/// `class LensFixity'`: things that contain a [`Fixity_`].
pub trait LensFixity_ {
    fn fixity_with_notation(&self) -> &Fixity_;
    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_;
}

impl LensFixity for Fixity {
    fn fixity(&self) -> &Fixity {
        self
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        self
    }
}

impl LensFixity for Fixity_ {
    fn fixity(&self) -> &Fixity {
        &self.fixity
    }
    fn fixity_mut(&mut self) -> &mut Fixity {
        &mut self.fixity
    }
}

impl LensFixity_ for Fixity_ {
    fn fixity_with_notation(&self) -> &Fixity_ {
        self
    }
    fn fixity_with_notation_mut(&mut self) -> &mut Fixity_ {
        self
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

    #[test]
    fn fixities_compare_by_level_then_associativity_ignoring_the_range() {
        let a = Fixity {
            range: range(1, 2),
            ..default_fixity()
        };
        let b = default_fixity();
        assert_eq!(a, b);
        let c = Fixity {
            level: FixityLevel::related(30.0),
            ..default_fixity()
        };
        assert!(b < c);
        let d = Fixity {
            assoc: Associativity::LeftAssoc,
            ..default_fixity()
        };
        assert!(b < d);
        // No declared level sorts below any declared one.
        assert!(no_fixity() < b);
    }

    #[test]
    fn no_fixity_is_null_and_the_default_is_not() {
        assert!(no_fixity().null());
        assert!(!default_fixity().null());
        assert!(no_fixity_().null());
    }

    #[test]
    fn display_drops_the_trailing_dot_zero() {
        assert_eq!(FixityLevel::related(20.0).to_string(), "20");
        assert_eq!(FixityLevel::related(20.5).to_string(), "20.5");
        assert_eq!(FixityLevel::Unrelated.to_string(), "");
        assert_eq!(default_fixity().to_string(), "infix 20");
        assert_eq!(no_fixity().to_string(), "");
        assert_eq!(super::super::pretty::pretty_show(&default_fixity()), "infix 20");
        assert_eq!(super::super::pretty::pretty_show(&no_fixity_()), "");
    }

    #[test]
    fn killing_a_fixity_range_keeps_level_and_associativity() {
        let f = Fixity {
            range: range(1, 5),
            level: FixityLevel::related(7.0),
            assoc: Associativity::RightAssoc,
        };
        let g = f.clone().kill_range();
        assert!(g.range.is_none());
        assert_eq!(f, g);
    }
}

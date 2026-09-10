//! Fixity and precedence of operators.
//!
//! Note that `Agda.Syntax.Fixity` is a *different* module (ported as
//! [`crate::fixity`]); the types below live in `Agda.Syntax.Common` upstream.

use super::pretty::{hcat, hl_keyword, text, text_non_empty, Doc, Pretty};
use super::support::Null;
use crate::position::{HasRange, KillRange, Range};

/// Precedence levels for operators.
pub type PrecedenceLevel = f64;

/// The declared fixity level of an operator, if any.
#[derive(Clone, Copy, PartialEq, Debug, Default)]
pub enum FixityLevel {
    /// No fixity declared.
    #[default]
    Unrelated,
    /// Fixity level declared as the number.
    Related(PrecedenceLevel),
}

/// # Deviation from the Haskell original
///
/// `PrecedenceLevel` is a `Double`, which Rust does not consider totally
/// ordered.  Levels come from decimal literals in `infix` declarations and are
/// never NaN, so `Eq` and `Ord` are given by hand on top of
/// [`f64::total_cmp`]; the resulting order is the one the derived Haskell
/// instances compute for non-NaN doubles.
impl Eq for FixityLevel {}

impl Ord for FixityLevel {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (FixityLevel::Unrelated, FixityLevel::Unrelated) => std::cmp::Ordering::Equal,
            (FixityLevel::Unrelated, FixityLevel::Related(_)) => std::cmp::Ordering::Less,
            (FixityLevel::Related(_), FixityLevel::Unrelated) => std::cmp::Ordering::Greater,
            (FixityLevel::Related(a), FixityLevel::Related(b)) => a.total_cmp(b),
        }
    }
}

impl PartialOrd for FixityLevel {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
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
            FixityLevel::Related(d) => {
                f.write_str(&super::pretty::to_string_without_dot_zero(*d))
            }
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

/// `noFixity`.
pub fn no_fixity() -> Fixity {
    Fixity {
        range: Range::None,
        level: FixityLevel::Unrelated,
        assoc: Associativity::NonAssoc,
    }
}

/// `defaultFixity`.
pub fn default_fixity() -> Fixity {
    Fixity {
        range: Range::None,
        level: FixityLevel::Related(20.0),
        assoc: Associativity::NonAssoc,
    }
}

impl Default for Fixity {
    fn default() -> Self {
        no_fixity()
    }
}

impl PartialEq for Fixity {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other) == std::cmp::Ordering::Equal
    }
}
impl Eq for Fixity {}

impl Ord for Fixity {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.level
            .cmp(&other.level)
            .then_with(|| self.assoc.cmp(&other.assoc))
    }
}

impl PartialOrd for Fixity {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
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

/// `noFixity'`.
pub fn no_fixity_() -> Fixity_ {
    Fixity_ {
        fixity: no_fixity(),
        notation: super::notation::no_notation(),
        name_range: Range::None,
    }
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

/// A lens focusing on `Fixity`.
pub trait LensFixity {
    fn get_fixity(&self) -> Fixity;
    fn set_fixity(&mut self, f: Fixity);
}

impl LensFixity for Fixity {
    fn get_fixity(&self) -> Fixity {
        self.clone()
    }
    fn set_fixity(&mut self, f: Fixity) {
        *self = f;
    }
}

impl LensFixity for Fixity_ {
    fn get_fixity(&self) -> Fixity {
        self.fixity.clone()
    }
    fn set_fixity(&mut self, f: Fixity) {
        self.fixity = f;
    }
}

/// A lens focusing on `Fixity'`.
pub trait LensFixity_ {
    fn get_fixity_(&self) -> Fixity_;
    fn set_fixity_(&mut self, f: Fixity_);
}

impl LensFixity_ for Fixity_ {
    fn get_fixity_(&self) -> Fixity_ {
        self.clone()
    }
    fn set_fixity_(&mut self, f: Fixity_) {
        *self = f;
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
            level: FixityLevel::Related(30.0),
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
        assert_eq!(FixityLevel::Related(20.0).to_string(), "20");
        assert_eq!(FixityLevel::Related(20.5).to_string(), "20.5");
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
            level: FixityLevel::Related(7.0),
            assoc: Associativity::RightAssoc,
        };
        let g = f.clone().kill_range();
        assert!(g.range.is_none());
        assert_eq!(f, g);
    }
}

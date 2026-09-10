//! Mirrors `Agda.Syntax.Common.KeywordRange`.
//!
//! A `Range` dedicated to a keyword or fixed token sequence.  The point of the
//! type is what it *cannot* do: it has no [`SetRange`](crate::position::SetRange)
//! instance, so the range of a keyword can never be silently moved onto some
//! other piece of syntax.

use super::support::Null;
use crate::position::{HasRange, KillRange, Range};

/// Range dedicated to a keyword or fixed token sequence.
///
/// The field is private, exactly as the Haskell module hides the constructor:
/// build one with [`kw_range`].
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct KwRange(Range);

/// `kwRange`: the keyword range of anything that has a range.
pub fn kw_range<A: HasRange + ?Sized>(a: &A) -> KwRange {
    KwRange(a.range())
}

impl KwRange {
    /// `theKwRange`.
    pub fn the_kw_range(&self) -> &Range {
        &self.0
    }
}

impl Null for KwRange {
    fn null(&self) -> bool {
        self.0.is_none()
    }
}

impl HasRange for KwRange {
    fn range(&self) -> Range {
        self.0.clone()
    }
}

/// Note that this yields `empty`, not a `KwRange` wrapping `noRange` built by
/// some other route: they are the same value.
impl KillRange for KwRange {
    fn kill_range(self) -> Self {
        KwRange::empty()
    }
}

// Deliberately no `SetRange` instance; see the module documentation.

impl std::fmt::Display for KwRange {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::{Interval, Position, SrcFile};

    #[test]
    fn kw_range_carries_the_range_it_was_built_from() {
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(8, 1, 8)),
        );
        let kw = kw_range(&r);
        assert_eq!(kw.range(), r);
        assert!(!kw.null());
    }

    #[test]
    fn killing_a_keyword_range_yields_the_empty_one() {
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(8, 1, 8)),
        );
        assert_eq!(kw_range(&r).kill_range(), KwRange::empty());
        assert!(KwRange::empty().null());
    }
}

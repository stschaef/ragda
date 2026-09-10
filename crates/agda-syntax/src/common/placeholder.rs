//! Placeholders, used to parse sections.

use crate::position::{HasRange, KillRange, Range};

/// The position of a name part or underscore in a name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum PositionInName {
    /// The following underscore is at the beginning of the name: `_foo`.
    Beginning,
    /// The following underscore is in the middle of the name: `foo_bar`.
    Middle,
    /// The following underscore is at the end of the name: `foo_`.
    End,
}

/// Placeholders represent the underscores in a section.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MaybePlaceholder<E> {
    Placeholder(PositionInName),
    /// The `PositionInName` is used only (but not always) for name parts other
    /// than underscores.
    NoPlaceholder(Option<PositionInName>, E),
}

/// `noPlaceholder = NoPlaceholder Strict.Nothing`.
pub fn no_placeholder<E>(e: E) -> MaybePlaceholder<E> {
    MaybePlaceholder::NoPlaceholder(None, e)
}

impl<E> MaybePlaceholder<E> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(E) -> B) -> MaybePlaceholder<B> {
        match self {
            MaybePlaceholder::Placeholder(p) => MaybePlaceholder::Placeholder(p),
            MaybePlaceholder::NoPlaceholder(p, e) => MaybePlaceholder::NoPlaceholder(p, f(e)),
        }
    }

    /// The payload, if this is not a placeholder.
    pub fn thing(&self) -> Option<&E> {
        match self {
            MaybePlaceholder::Placeholder(_) => None,
            MaybePlaceholder::NoPlaceholder(_, e) => Some(e),
        }
    }
}

impl<A: HasRange> HasRange for MaybePlaceholder<A> {
    fn range(&self) -> Range {
        match self {
            MaybePlaceholder::Placeholder(_) => Range::None,
            MaybePlaceholder::NoPlaceholder(_, e) => e.range(),
        }
    }
}

impl<A: KillRange> KillRange for MaybePlaceholder<A> {
    fn kill_range(self) -> Self {
        match self {
            p @ MaybePlaceholder::Placeholder(_) => p,
            MaybePlaceholder::NoPlaceholder(p, e) => {
                MaybePlaceholder::NoPlaceholder(p, e.kill_range())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_placeholder_has_no_range_of_its_own() {
        use crate::position::{Interval, Position, SrcFile};
        let r = Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(1, 1, 1), Position::new(2, 1, 2)),
        );
        assert!(MaybePlaceholder::<Range>::Placeholder(PositionInName::Middle)
            .range()
            .is_none());
        assert_eq!(no_placeholder(r.clone()).range(), r);
        assert!(no_placeholder(r).kill_range().range().is_none());
    }

    #[test]
    fn mapping_preserves_the_position() {
        let p = MaybePlaceholder::NoPlaceholder(Some(PositionInName::End), 1u8);
        assert_eq!(
            p.map(|x| x + 1),
            MaybePlaceholder::NoPlaceholder(Some(PositionInName::End), 2u8)
        );
        let q: MaybePlaceholder<u8> = MaybePlaceholder::Placeholder(PositionInName::Beginning);
        assert_eq!(q.thing(), None);
    }
}

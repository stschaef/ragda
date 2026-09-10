//! Range decoration and raw names.

use super::support::Decoration;
use crate::position::{HasRange, KillRange, Range};
use agda_utils::Symbol;

/// A thing with range info.
///
/// Equality and ordering ignore the range, exactly as upstream.
#[derive(Clone, Debug)]
pub struct Ranged<A> {
    pub range: Range,
    pub thing: A,
}

impl<A> Ranged<A> {
    pub fn new(range: Range, thing: A) -> Self {
        Ranged { range, thing }
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Ranged<B> {
        Ranged {
            range: self.range,
            thing: f(self.thing),
        }
    }
}

/// A thing with no range info.
pub fn unranged<A>(thing: A) -> Ranged<A> {
    Ranged {
        range: Range::None,
        thing,
    }
}

impl<A: PartialEq> PartialEq for Ranged<A> {
    fn eq(&self, other: &Self) -> bool {
        self.thing == other.thing
    }
}
impl<A: Eq> Eq for Ranged<A> {}

impl<A: PartialOrd> PartialOrd for Ranged<A> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        self.thing.partial_cmp(&other.thing)
    }
}
impl<A: Ord> Ord for Ranged<A> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.thing.cmp(&other.thing)
    }
}

impl<A: std::hash::Hash> std::hash::Hash for Ranged<A> {
    /// Consistent with `Eq`: the range is not hashed, because it is not
    /// compared.
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.thing.hash(state);
    }
}

impl<A> HasRange for Ranged<A> {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl<A> KillRange for Ranged<A> {
    /// Only the decoration is killed; the payload is left alone, as upstream.
    fn kill_range(self) -> Self {
        Ranged {
            range: Range::None,
            thing: self.thing,
        }
    }
}

impl<A> Decoration for Ranged<A> {
    type Inner = A;
    type Mapped<B> = Ranged<B>;

    fn dget(&self) -> &A {
        &self.thing
    }

    fn dmap<B>(self, f: impl FnOnce(A) -> B) -> Ranged<B> {
        self.map(f)
    }
}

/// Ignores the range.
impl<A: std::fmt::Display> std::fmt::Display for Ranged<A> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.thing)
    }
}

/* -------------------------------------------------------------------------- */
/* Raw names                                                                  */
/* -------------------------------------------------------------------------- */

/// A name as it came out of the lexer, before parsing into name parts.
///
/// # Deviation from the Haskell original
///
/// Upstream `RawName` is `String`.  Identifiers are interned [`Symbol`]s here,
/// as the porting rules prescribe, so comparing and hashing raw names is an
/// integer operation.  Note that this makes the derived `Ord` on `RawName` the
/// *interning* order rather than the lexicographic one; sort with
/// [`Symbol::as_str`] where the order is user-visible.
pub type RawName = Symbol;

/// `rawNameToString`.
pub fn raw_name_to_string(x: RawName) -> &'static str {
    x.as_str()
}

/// `stringToRawName`.
pub fn string_to_raw_name(s: &str) -> RawName {
    agda_utils::intern(s)
}

/// A raw name with range info.
pub type RString = Ranged<RawName>;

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
    fn equality_and_ordering_ignore_the_range() {
        let a = Ranged::new(range(1, 2), 5u8);
        let b = Ranged::new(range(7, 9), 5u8);
        assert_eq!(a, b);
        assert_eq!(a.cmp(&b), std::cmp::Ordering::Equal);
        assert_ne!(a.range(), b.range());
    }

    #[test]
    fn kill_range_drops_only_the_decoration() {
        let a = Ranged::new(range(1, 2), 5u8).kill_range();
        assert!(a.range.is_none());
        assert_eq!(a.thing, 5);
        assert!(unranged(5u8).range.is_none());
    }

    #[test]
    fn raw_names_round_trip_through_strings() {
        let n = string_to_raw_name("suc");
        assert_eq!(raw_name_to_string(n), "suc");
        assert_eq!(n, string_to_raw_name("suc"));
    }
}

//! Notation as provided by the `syntax` declaration.
//!
//! `Agda.Syntax.Notation` (ported as [`crate::notation`]) is a different
//! module; only the parts declared in `Agda.Syntax.Common` live here.  The
//! operations on them — `stringParts`, `holeTarget`, `mkNotation` and the rest
//! — stay in [`crate::notation`], which also re-exports these types.

use super::basics::Underscore;
use super::named::NamedArg;
use super::pretty::{hcat, text, Doc, Pretty};
use super::ranged::{RString, Ranged};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::Symbol;

/// Notation as provided by the `syntax` declaration.
pub type Notation = Vec<NotationPart>;

/// `noNotation`.
pub const fn no_notation() -> Notation {
    Vec::new()
}

/// Positions of variables in syntax declarations.
///
/// # Deviation from the Haskell original
///
/// `Int` hole and variable positions become `usize`: they are positions in a
/// list, counting from zero, and are used to index one.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BoundVariablePosition {
    /// The position (in the left-hand side of the syntax declaration) of the
    /// hole in which the variable is bound, counting from zero and excluding
    /// parts that are not holes.
    ///
    /// For instance, for `syntax Σ A (λ x → B) = B , A , x` the number for `x`
    /// is `1`, corresponding to `B` (`0` would correspond to `A`).
    pub hole_number: usize,
    /// The position in the list of variables for this particular variable,
    /// counting from zero and including wildcards.
    ///
    /// For instance, for `syntax F (λ x _ y → A) = y ! A ! x` the number for
    /// `x` is `0`, the number for `_` is `1`, and the number for `y` is `2`.
    pub var_number: usize,
}

impl BoundVariablePosition {
    pub const fn new(hole_number: usize, var_number: usize) -> BoundVariablePosition {
        BoundVariablePosition {
            hole_number,
            var_number,
        }
    }
}

/// Notation parts.
#[derive(Clone, Debug)]
pub enum NotationPart {
    /// An identifier part.  For instance, for `_+_` the only identifier part is
    /// `+`.
    IdPart(RString),
    /// A hole: a place where argument expressions can be written.
    ///
    /// For instance, for `_+_` the two underscores are holes, and for
    /// `syntax Σ A (λ x → B) = B , A , x` the variables `A` and `B` are holes.
    /// The number is the position of the hole, counting from zero: the number
    /// for `A` is `0`, and the number for `B` is `1`.
    HolePart {
        range: Range,
        hole: NamedArg<Ranged<usize>>,
    },
    /// A bound variable.
    VarPart {
        /// The range of the variable in the right-hand side of the syntax
        /// declaration.  (The range in the left-hand side is the one inside
        /// `position`.)
        range: Range,
        position: Ranged<BoundVariablePosition>,
    },
    /// A wildcard (an underscore in binding position).
    WildPart(Ranged<BoundVariablePosition>),
}

impl NotationPart {
    /// The tag `Ord` sorts on.
    ///
    /// The Haskell `Ord` instance is written out by hand in the order
    /// `VarPart < HolePart < WildPart < IdPart`, which is *not* the order the
    /// constructors are declared in; the declaration order is kept above so
    /// that the two trees can be diffed, and the sort order is reproduced here.
    fn ord_tag(&self) -> u8 {
        match self {
            NotationPart::VarPart { .. } => 0,
            NotationPart::HolePart { .. } => 1,
            NotationPart::WildPart(_) => 2,
            NotationPart::IdPart(_) => 3,
        }
    }
}

/// Ranges are ignored, as upstream: two notations declared in different places
/// are the same notation.  (`Ranged`'s own equality ignores its range too, so
/// the positions inside `VarPart`/`WildPart` compare by number alone.)
impl PartialEq for NotationPart {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (NotationPart::IdPart(x), NotationPart::IdPart(y)) => x == y,
            (NotationPart::HolePart { hole: x, .. }, NotationPart::HolePart { hole: y, .. }) => {
                x == y
            }
            (
                NotationPart::VarPart { position: x, .. },
                NotationPart::VarPart { position: y, .. },
            ) => x == y,
            (NotationPart::WildPart(x), NotationPart::WildPart(y)) => x == y,
            _ => false,
        }
    }
}
impl Eq for NotationPart {}

impl PartialOrd for NotationPart {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for NotationPart {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match (self, other) {
            (NotationPart::IdPart(x), NotationPart::IdPart(y)) => x.cmp(y),
            (NotationPart::HolePart { hole: x, .. }, NotationPart::HolePart { hole: y, .. }) => {
                x.cmp(y)
            }
            (
                NotationPart::VarPart { position: x, .. },
                NotationPart::VarPart { position: y, .. },
            ) => x.cmp(y),
            (NotationPart::WildPart(x), NotationPart::WildPart(y)) => x.cmp(y),
            _ => self.ord_tag().cmp(&other.ord_tag()),
        }
    }
}

impl HasRange for NotationPart {
    fn range(&self) -> Range {
        match self {
            NotationPart::IdPart(x) => x.range.clone(),
            NotationPart::VarPart { range, .. } => range.clone(),
            NotationPart::WildPart(position) => position.range.clone(),
            NotationPart::HolePart { range, .. } => range.clone(),
        }
    }
}

/// Note that this is a *partial* setter, exactly as upstream: an `IdPart` keeps
/// the range of its identifier and a `WildPart` the range of its position,
/// because neither has a range of its own to set.
impl SetRange for NotationPart {
    fn set_range(self, r: Range) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x),
            NotationPart::VarPart { position, .. } => NotationPart::VarPart { range: r, position },
            NotationPart::WildPart(position) => NotationPart::WildPart(position),
            NotationPart::HolePart { hole, .. } => NotationPart::HolePart { range: r, hole },
        }
    }
}

impl KillRange for NotationPart {
    fn kill_range(self) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x.kill_range()),
            NotationPart::VarPart { position, .. } => NotationPart::VarPart {
                range: Range::None,
                position: position.kill_range(),
            },
            NotationPart::WildPart(position) => NotationPart::WildPart(position.kill_range()),
            NotationPart::HolePart { hole, .. } => NotationPart::HolePart {
                range: Range::None,
                hole: hole.kill_range(),
            },
        }
    }
}

/// Every part but an identifier prints as an underscore; `prettyList` for parts
/// is `hcat`, i.e. the parts of a notation are printed run together.
impl std::fmt::Display for NotationPart {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            NotationPart::IdPart(x) => f.write_str(x.thing.as_str()),
            _ => f.write_str("_"),
        }
    }
}

/// Everything but an identifier part prints as an underscore.
impl Pretty for NotationPart {
    fn pretty(&self) -> Doc {
        match self {
            NotationPart::IdPart(x) => text(x.thing.as_str()),
            _ => text(Symbol::underscore().as_str()),
        }
    }

    /// `prettyList = hcat . map pretty`: a notation prints as one word.
    fn pretty_list(xs: &[Self]) -> Doc {
        hcat(xs.iter().map(Pretty::pretty))
    }
}

#[cfg(test)]
mod tests {
    use super::super::named::default_named_arg;
    use super::super::ranged::{string_to_raw_name, unranged};
    use super::*;
    use crate::position::{Interval, Position, SrcFile};

    fn range(a: u32, b: u32) -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    fn bvp(h: usize, v: usize) -> BoundVariablePosition {
        BoundVariablePosition::new(h, v)
    }

    fn hole(n: usize) -> NotationPart {
        NotationPart::HolePart {
            range: Range::None,
            hole: default_named_arg(unranged(n)),
        }
    }

    #[test]
    fn equality_ignores_the_attached_ranges() {
        let a = NotationPart::VarPart {
            range: range(1, 2),
            position: unranged(bvp(0, 0)),
        };
        let b = NotationPart::VarPart {
            range: range(5, 6),
            position: unranged(bvp(0, 0)),
        };
        assert_eq!(a, b);
        let c = NotationPart::VarPart {
            range: range(1, 2),
            position: unranged(bvp(1, 0)),
        };
        assert_ne!(a, c);
        assert!(a < c);
    }

    #[test]
    fn constructors_are_ordered_var_hole_wild_id() {
        let var = NotationPart::VarPart {
            range: Range::None,
            position: unranged(bvp(0, 0)),
        };
        let wild = NotationPart::WildPart(unranged(bvp(0, 0)));
        let id = NotationPart::IdPart(unranged(string_to_raw_name("+")));
        assert!(var < hole(0));
        assert!(hole(0) < wild);
        assert!(wild < id);
    }

    #[test]
    fn set_range_only_moves_var_and_hole_parts() {
        let r = range(3, 4);
        let id = NotationPart::IdPart(unranged(string_to_raw_name("+")));
        assert!(id.clone().set_range(r.clone()).range().is_none());
        let var = NotationPart::VarPart {
            range: Range::None,
            position: unranged(bvp(0, 0)),
        };
        assert_eq!(var.set_range(r.clone()).range(), r);
    }

    #[test]
    fn holes_and_variables_print_as_underscores() {
        use super::super::pretty::{pretty_show, render};
        let id = NotationPart::IdPart(unranged(string_to_raw_name("+")));
        assert_eq!(pretty_show(&id), "+");
        assert_eq!(
            pretty_show(&NotationPart::WildPart(unranged(bvp(0, 0)))),
            "_"
        );
        // A whole notation is printed with no spaces between the parts.
        let n: Notation = vec![hole(0), id, hole(1)];
        assert_eq!(render(&NotationPart::pretty_list(&n)), "_+_");
        assert!(no_notation().is_empty());
    }
}

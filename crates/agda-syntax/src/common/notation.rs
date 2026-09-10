//! Notation as provided by the `syntax` declaration.
//!
//! `Agda.Syntax.Notation` (ported as [`crate::notation`]) is a different
//! module; only the parts declared in `Agda.Syntax.Common` live here.

use super::basics::Underscore;
use super::named::NamedArg;
use super::pretty::{hcat, text, Doc, Pretty};
use super::ranged::{RString, Ranged};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::Symbol;

/// Notation as provided by the `syntax` declaration.
pub type Notation = Vec<NotationPart>;

/// `noNotation`.
pub fn no_notation() -> Notation {
    Vec::new()
}

/// Positions of variables in syntax declarations.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct BoundVariablePosition {
    /// The position (in the left-hand side of the syntax declaration) of the
    /// hole in which the variable is bound, counting from zero and excluding
    /// parts that are not holes.
    ///
    /// For instance, for `syntax Σ A (λ x → B) = B , A , x` the number for `x`
    /// is `1`, corresponding to `B` (`0` would correspond to `A`).
    pub hole_number: i32,
    /// The position in the list of variables for this particular variable,
    /// counting from zero and including wildcards.
    ///
    /// For instance, for `syntax F (λ x _ y → A) = y ! A ! x` the number for
    /// `x` is `0`, the number for `_` is `1`, and the number for `y` is `2`.
    pub var_number: i32,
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
    /// The number is the position of the hole, counting from zero.
    HolePart(Range, NamedArg<Ranged<i32>>),
    /// A bound variable.
    ///
    /// The first range is the range of the variable in the right-hand side of
    /// the syntax declaration; the range inside the `Ranged` is the range of
    /// the variable in the left-hand side.
    VarPart(Range, Ranged<BoundVariablePosition>),
    /// A wildcard (an underscore in binding position).
    WildPart(Ranged<BoundVariablePosition>),
}

impl NotationPart {
    /// The ordering upstream declares between the constructors:
    /// `VarPart < HolePart < WildPart < IdPart`.
    fn rank(&self) -> u8 {
        match self {
            NotationPart::VarPart(_, _) => 0,
            NotationPart::HolePart(_, _) => 1,
            NotationPart::WildPart(_) => 2,
            NotationPart::IdPart(_) => 3,
        }
    }
}

/// The ranges attached to `VarPart` and `HolePart` are ignored.
impl PartialEq for NotationPart {
    fn eq(&self, other: &Self) -> bool {
        use NotationPart::*;
        match (self, other) {
            (VarPart(_, i), VarPart(_, j)) => i == j,
            (HolePart(_, x), HolePart(_, y)) => x == y,
            (WildPart(i), WildPart(j)) => i == j,
            (IdPart(x), IdPart(y)) => x == y,
            _ => false,
        }
    }
}
impl Eq for NotationPart {}

impl Ord for NotationPart {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use NotationPart::*;
        match (self, other) {
            (VarPart(_, i), VarPart(_, j)) => i.cmp(j),
            (HolePart(_, x), HolePart(_, y)) => x.cmp(y),
            (WildPart(i), WildPart(j)) => i.cmp(j),
            (IdPart(x), IdPart(y)) => x.cmp(y),
            _ => self.rank().cmp(&other.rank()),
        }
    }
}

impl PartialOrd for NotationPart {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl HasRange for NotationPart {
    fn range(&self) -> Range {
        match self {
            NotationPart::IdPart(x) => x.range(),
            NotationPart::VarPart(r, _) => r.clone(),
            NotationPart::WildPart(i) => i.range(),
            NotationPart::HolePart(r, _) => r.clone(),
        }
    }
}

/// Setting the range of an `IdPart` or a `WildPart` is a no-op, as upstream.
impl SetRange for NotationPart {
    fn set_range(self, r: Range) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x),
            NotationPart::VarPart(_, i) => NotationPart::VarPart(r, i),
            NotationPart::WildPart(i) => NotationPart::WildPart(i),
            NotationPart::HolePart(_, i) => NotationPart::HolePart(r, i),
        }
    }
}

impl KillRange for NotationPart {
    fn kill_range(self) -> Self {
        match self {
            NotationPart::IdPart(x) => NotationPart::IdPart(x.kill_range()),
            NotationPart::VarPart(_, i) => NotationPart::VarPart(Range::None, i.kill_range()),
            NotationPart::WildPart(i) => NotationPart::WildPart(i.kill_range()),
            NotationPart::HolePart(_, x) => NotationPart::HolePart(Range::None, x.kill_range()),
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
    use super::*;
    use super::super::named::default_named_arg;
    use super::super::ranged::{string_to_raw_name, unranged};
    use crate::position::{Interval, Position, SrcFile};

    fn range(a: u32, b: u32) -> Range {
        Range::interval(
            SrcFile::NONE,
            Interval::new(Position::new(a, 1, a), Position::new(b, 1, b)),
        )
    }

    fn bvp(h: i32, v: i32) -> BoundVariablePosition {
        BoundVariablePosition {
            hole_number: h,
            var_number: v,
        }
    }

    #[test]
    fn equality_ignores_the_attached_ranges() {
        let a = NotationPart::VarPart(range(1, 2), unranged(bvp(0, 0)));
        let b = NotationPart::VarPart(range(5, 6), unranged(bvp(0, 0)));
        assert_eq!(a, b);
        let c = NotationPart::VarPart(range(1, 2), unranged(bvp(1, 0)));
        assert_ne!(a, c);
        assert!(a < c);
    }

    #[test]
    fn constructors_are_ordered_var_hole_wild_id() {
        let var = NotationPart::VarPart(Range::None, unranged(bvp(0, 0)));
        let hole = NotationPart::HolePart(Range::None, default_named_arg(unranged(0)));
        let wild = NotationPart::WildPart(unranged(bvp(0, 0)));
        let id = NotationPart::IdPart(unranged(string_to_raw_name("+")));
        assert!(var < hole);
        assert!(hole < wild);
        assert!(wild < id);
    }

    #[test]
    fn set_range_only_moves_var_and_hole_parts() {
        let r = range(3, 4);
        let id = NotationPart::IdPart(unranged(string_to_raw_name("+")));
        assert!(id.clone().set_range(r.clone()).range().is_none());
        let var = NotationPart::VarPart(Range::None, unranged(bvp(0, 0)));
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
        let n: Notation = vec![
            NotationPart::HolePart(Range::None, default_named_arg(unranged(0))),
            id,
            NotationPart::HolePart(Range::None, default_named_arg(unranged(1))),
        ];
        assert_eq!(render(&NotationPart::pretty_list(&n)), "_+_");
        assert!(no_notation().is_empty());
    }
}

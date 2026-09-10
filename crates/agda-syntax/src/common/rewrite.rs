//! `rewrite` and irrefutable `with` clauses on the left-hand side.

use super::named::Named;
use crate::position::{fuse_ranges, HasRange, KillRange, Range};
use agda_utils::List1;

/// The `rewrite` and irrefutable `with` clauses of a left-hand side.
///
/// * `QN` stands for the qualified name of the auxiliary function generated to
///   implement the feature,
/// * `NM` is the type of names for pattern variables,
/// * `P` is the type of patterns,
/// * `E` is the type of expressions.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RewriteEqn<QN, NM, P, E> {
    /// `rewrite e`.
    Rewrite(List1<(QN, E)>),
    /// `with p <- e in eq`.
    Invert(QN, List1<Named<NM, (P, E)>>),
    /// `using p <- e`.
    LeftLet(List1<(P, E)>),
}

impl<QN: HasRange, NM, P: HasRange, E: HasRange> HasRange for RewriteEqn<QN, NM, P, E> {
    fn range(&self) -> Range {
        match self {
            RewriteEqn::Rewrite(es) => fuse_ranges(es.iter().map(HasRange::range)),
            RewriteEqn::Invert(qn, pes) => {
                fuse_ranges(std::iter::once(qn.range()).chain(pes.iter().map(HasRange::range)))
            }
            RewriteEqn::LeftLet(pes) => fuse_ranges(pes.iter().map(HasRange::range)),
        }
    }
}

impl<QN: KillRange, NM: KillRange, P: KillRange, E: KillRange> KillRange
    for RewriteEqn<QN, NM, P, E>
{
    fn kill_range(self) -> Self {
        match self {
            RewriteEqn::Rewrite(es) => RewriteEqn::Rewrite(
                es.map(|(qn, e)| (qn.kill_range(), e.kill_range())),
            ),
            RewriteEqn::Invert(qn, pes) => RewriteEqn::Invert(
                qn.kill_range(),
                pes.map(|n| Named {
                    name: n.name.kill_range(),
                    thing: (n.thing.0.kill_range(), n.thing.1.kill_range()),
                }),
            ),
            RewriteEqn::LeftLet(pes) => {
                RewriteEqn::LeftLet(pes.map(|(p, e)| (p.kill_range(), e.kill_range())))
            }
        }
    }
}

impl<QN, NM: std::fmt::Display, P: std::fmt::Display, E: std::fmt::Display> std::fmt::Display
    for RewriteEqn<QN, NM, P, E>
{
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let (keyword, things): (&str, Vec<String>) = match self {
            RewriteEqn::Rewrite(es) => (
                "rewrite",
                es.iter().map(|(_, e)| e.to_string()).collect(),
            ),
            RewriteEqn::LeftLet(pes) => (
                "using",
                pes.iter().map(|(p, e)| format!("{p} <- {e}")).collect(),
            ),
            RewriteEqn::Invert(_, pes) => (
                "invert",
                pes.iter()
                    .map(|n| {
                        let pat_exp = format!("{} <- {}", n.thing.0, n.thing.1);
                        match &n.name {
                            None => pat_exp,
                            Some(nm) => format!("{nm} : {pat_exp}"),
                        }
                    })
                    .collect(),
            ),
        };
        // `prefixedThings`: the keyword, then the items separated by `|`.
        write!(f, "{keyword} {}", things.join(" | "))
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

    type Eqn = RewriteEqn<Range, Range, Range, Range>;

    #[test]
    fn the_range_covers_every_component() {
        let e: Eqn = RewriteEqn::Rewrite(List1::cons(
            (range(1, 2), range(3, 4)),
            vec![(range(9, 10), range(11, 12))],
        ));
        let r = e.range();
        assert_eq!(r.start().unwrap().pos, 1);
        assert_eq!(r.end().unwrap().pos, 12);
    }

    #[test]
    fn invert_includes_the_auxiliary_name() {
        let e: Eqn = RewriteEqn::Invert(
            range(1, 2),
            List1::singleton(Named::new(None, (range(5, 6), range(7, 8)))),
        );
        assert_eq!(e.range().start().unwrap().pos, 1);
        assert!(e.kill_range().range().is_none());
    }

    #[test]
    fn display_prefixes_the_keyword() {
        let e: Eqn = RewriteEqn::LeftLet(List1::singleton((Range::None, Range::None)));
        assert!(e.to_string().starts_with("using "));
    }
}

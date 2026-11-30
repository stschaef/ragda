//! `rewrite` and irrefutable `with` clauses on the left-hand side.

use super::named::Named;
use super::pretty::{prefixed_things, text, Doc, Pretty};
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

impl<QN, NM: Pretty, P: Pretty, E: Pretty> Pretty for RewriteEqn<QN, NM, P, E> {
    fn pretty(&self) -> Doc {
        let (keyword, things): (&str, Vec<Doc>) = match self {
            RewriteEqn::Rewrite(es) => ("rewrite", es.iter().map(|(_, e)| e.pretty()).collect()),
            RewriteEqn::LeftLet(pes) => (
                "using",
                pes.iter()
                    .map(|(p, e)| p.pretty().beside_sp(text("<-")).beside_sp(e.pretty()))
                    .collect(),
            ),
            RewriteEqn::Invert(_, pes) => (
                "invert",
                pes.iter()
                    .map(|n| {
                        let pat_exp = n
                            .thing
                            .0
                            .pretty()
                            .beside_sp(text("<-"))
                            .beside_sp(n.thing.1.pretty());
                        match &n.name {
                            None => pat_exp,
                            Some(nm) => nm.pretty().beside_sp(text(":")).beside_sp(pat_exp),
                        }
                    })
                    .collect(),
            ),
        };
        prefixed_things(text(keyword), things)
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
    fn printing_prefixes_the_keyword() {
        let e: Eqn = RewriteEqn::LeftLet(List1::singleton((Range::None, Range::None)));
        assert!(super::super::pretty::pretty_show(&e).starts_with("using "));
    }
}

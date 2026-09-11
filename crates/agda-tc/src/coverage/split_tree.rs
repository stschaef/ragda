//! `Agda.TypeChecking.Coverage.SplitTree`: the abstract case-tree shape the
//! coverage checker produces and the clause compiler consumes.
//!
//! # Deviation from the Haskell original
//!
//! Three, all of them about *recursion depth*.
//!
//! A `SplitTree` is user-sized: its depth is the number of nested case splits
//! a definition performs, and `docs/TYPECHECKER-DESIGN.md` §6.1 forbids
//! anything with that shape from using the Rust stack.  Haskell gets the
//! traversals for free from `deriving`; here a *derived* `Drop`, `Clone` or
//! `PartialEq` would recurse once per level and blow the stack on a deep tree
//! — and a derived `Drop` is the sneakiest of the three, because it fires on
//! the error path where the stack is already deep.  So all three are written
//! by hand with an explicit worklist:
//!
//! * [`Drop`] flattens the children into a `Vec` and drops them one at a time,
//!   each with an already-empty child list, so the implicit recursion is one
//!   level deep no matter how tall the tree is.
//! * [`Clone`] and [`PartialEq`] use a task stack plus an output stack.
//!
//! `SplitTrees' a` is `Vec<(SplitTag, SplitTree)>` rather than a separate
//! type alias over a list: upstream's comment already says a list is right
//! because there are few constructors per datatype and no random access is
//! needed, and a `Vec` is that with one allocation instead of *n*.
//!
//! The `a` parameter of `SplitTree' a` is dropped.  Upstream instantiates it
//! at exactly one type ([`SplitTag`]) outside the printer, and the printer's
//! other instantiation is a display type this port does not have.

use crate::syntax_internal::{ArgInfoId, LitId, QNameId, Terms};

/// `Arg Int`: the argument position to split at, with the `ArgInfo` of the
/// telescope entry it came from.
///
/// # Deviation from the Haskell original
///
/// Upstream this is `Arg Int`.  Here the argument info is an interned
/// [`ArgInfoId`] rather than an inline `ArgInfo`, because `ArgInfo` is **184
/// bytes** in this port (five fields, one of them a `PolarityModality`) and
/// inlining it makes a `SplitTree` node 224 bytes against an 8-byte leaf — 28x,
/// where PORTING.md sets the boxing threshold at 3x.  Interning takes it to 40.
/// `Dom::info` already stores arg info this way and for the same reason.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SplitArg {
    /// `argInfo`.
    pub info: ArgInfoId,
    /// `unArg`: the de Bruijn level.  See
    /// `coverage/tests.rs`'s `the_split_argument_counts_pattern_variables_not_arguments`
    /// for what it counts, which is not what its name suggests.
    pub arg: u32,
}

/// `SplitTag`: what a branch of the split tree is keyed by.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum SplitTag {
    SplitCon(QNameId),
    SplitLit(LitId),
    /// Currently only used when splitting on a literal type.
    SplitCatchall,
}

/// `LazySplit`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LazySplit {
    LazySplit,
    StrictSplit,
}

/// `SplitTree' SplitTag`.
///
/// Neither `Clone`, `Drop` nor `PartialEq` is derived; see the module
/// documentation.
#[derive(Debug)]
pub enum SplitTree {
    /// `SplittingDone`: no more splits, a single all-variable clause.
    SplittingDone {
        /// `splitBindings`: the number of variables bound in the clause.
        bindings: u32,
    },
    /// `SplitAt`.
    SplitAt {
        /// `splitArg`.
        arg: SplitArg,
        /// `splitLazy`.
        lazy: LazySplit,
        /// `splitTrees`.
        trees: Vec<(SplitTag, SplitTree)>,
    },
}

impl SplitTree {
    /// The children of a node, or an empty slice at a leaf.
    #[must_use]
    pub fn children(&self) -> &[(SplitTag, SplitTree)] {
        match self {
            SplitTree::SplittingDone { .. } => &[],
            SplitTree::SplitAt { trees, .. } => trees,
        }
    }

    /// Take the children out, leaving the node childless.  The primitive the
    /// hand-written traversals below are built on.
    fn take_children(&mut self) -> Vec<(SplitTag, SplitTree)> {
        match self {
            SplitTree::SplittingDone { .. } => Vec::new(),
            SplitTree::SplitAt { trees, .. } => std::mem::take(trees),
        }
    }

    /// The number of nodes.  Iterative, like everything else here.
    #[must_use]
    pub fn size(&self) -> usize {
        let mut n = 0usize;
        let mut work: Vec<&SplitTree> = vec![self];
        while let Some(t) = work.pop() {
            n += 1;
            work.extend(t.children().iter().map(|(_, c)| c));
        }
        n
    }

    /// The depth, in nodes.  The quantity the stack-safety of everything here
    /// is about, so it is worth being able to measure.
    #[must_use]
    pub fn depth(&self) -> usize {
        let mut d = 0usize;
        let mut work: Vec<(&SplitTree, usize)> = vec![(self, 1)];
        while let Some((t, k)) = work.pop() {
            d = d.max(k);
            work.extend(t.children().iter().map(|(_, c)| (c, k + 1)));
        }
        d
    }

    /// A rendering close enough to upstream's `drawTree` to be diffed by eye.
    /// Iterative.
    #[must_use]
    pub fn pretty(&self, terms: &Terms) -> String {
        let mut out = String::new();
        // (node, label for the edge that reached it, indentation)
        let mut work: Vec<(&SplitTree, Option<&SplitTag>, usize)> = vec![(self, None, 0)];
        while let Some((t, tag, ind)) = work.pop() {
            for _ in 0..ind {
                out.push(' ');
            }
            if let Some(tag) = tag {
                out.push_str(&pretty_tag(terms, tag));
                out.push_str(" -> ");
            }
            match t {
                SplitTree::SplittingDone { bindings } => {
                    out.push_str(&format!("done, {bindings} bindings\n"));
                }
                SplitTree::SplitAt { arg, lazy, trees } => {
                    if *lazy == LazySplit::LazySplit {
                        out.push_str("lazy ");
                    }
                    out.push_str(&format!("split at {}\n", arg.arg));
                    for (tag, c) in trees.iter().rev() {
                        work.push((c, Some(tag), ind + 2));
                    }
                }
            }
        }
        out
    }
}

/// `pretty` for a [`SplitTag`], which needs the name table.
#[must_use]
pub fn pretty_tag(terms: &Terms, t: &SplitTag) -> String {
    match t {
        SplitTag::SplitCon(q) => terms.qname(*q).to_string(),
        SplitTag::SplitLit(l) => format!("{:?}", terms.literal(*l)),
        SplitTag::SplitCatchall => "_".to_string(),
    }
}

/* -------------------------------------------------------------------------- */
/* The hand-written traversals                                                */
/* -------------------------------------------------------------------------- */

impl Drop for SplitTree {
    fn drop(&mut self) {
        let mut work = self.take_children();
        while let Some((_, mut t)) = work.pop() {
            work.extend(t.take_children());
            // `t` is dropped here with no children left, so this `Drop` runs
            // again but its `take_children` yields nothing.  Depth 1.
        }
    }
}

impl Clone for SplitTree {
    fn clone(&self) -> SplitTree {
        enum Task<'a> {
            Visit(&'a SplitTree),
            /// Pop `tags.len()` finished subtrees and build a node from them.
            Assemble {
                arg: SplitArg,
                lazy: LazySplit,
                tags: Vec<SplitTag>,
            },
        }
        let mut tasks: Vec<Task<'_>> = vec![Task::Visit(self)];
        let mut out: Vec<SplitTree> = Vec::new();
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(SplitTree::SplittingDone { bindings }) => {
                    out.push(SplitTree::SplittingDone {
                        bindings: *bindings,
                    });
                }
                Task::Visit(SplitTree::SplitAt { arg, lazy, trees }) => {
                    tasks.push(Task::Assemble {
                        arg: *arg,
                        lazy: *lazy,
                        tags: trees.iter().map(|(t, _)| t.clone()).collect(),
                    });
                    // Pushed in reverse so that they pop — and so land on
                    // `out` — in source order.
                    for (_, c) in trees.iter().rev() {
                        tasks.push(Task::Visit(c));
                    }
                }
                Task::Assemble { arg, lazy, tags } => {
                    let kids = out.split_off(out.len() - tags.len());
                    out.push(SplitTree::SplitAt {
                        arg,
                        lazy,
                        trees: tags.into_iter().zip(kids).collect(),
                    });
                }
            }
        }
        out.pop().expect("one root")
    }
}

impl PartialEq for SplitTree {
    fn eq(&self, other: &SplitTree) -> bool {
        let mut work: Vec<(&SplitTree, &SplitTree)> = vec![(self, other)];
        while let Some((a, b)) = work.pop() {
            match (a, b) {
                (
                    SplitTree::SplittingDone { bindings: m },
                    SplitTree::SplittingDone { bindings: n },
                ) => {
                    if m != n {
                        return false;
                    }
                }
                (
                    SplitTree::SplitAt {
                        arg: a1,
                        lazy: l1,
                        trees: t1,
                    },
                    SplitTree::SplitAt {
                        arg: a2,
                        lazy: l2,
                        trees: t2,
                    },
                ) => {
                    if a1.arg != a2.arg || l1 != l2 || t1.len() != t2.len() {
                        return false;
                    }
                    for ((k1, c1), (k2, c2)) in t1.iter().zip(t2.iter()) {
                        if k1 != k2 {
                            return false;
                        }
                        work.push((c1, c2));
                    }
                }
                _ => return false,
            }
        }
        true
    }
}

impl Eq for SplitTree {}

/// The node size the interning in [`SplitArg`] is for.
///
/// A split tree has one node per case split in the whole program, so the
/// constant matters.  With an inline `ArgInfo` (184 bytes here) a node is 224
/// bytes against an 8-byte leaf; with the interned id it is 40.  The bound is
/// written as an inequality because 40 is incidental — what must not happen is
/// somebody putting an `ArgInfo`, a `Type` or a `Telescope` back in.
const _: () = assert!(std::mem::size_of::<SplitTree>() <= 48);

#[cfg(test)]
mod tests {
    use super::*;


    /// A left spine `n` deep: `SplitAt 0 [(tag, SplitAt 0 [(tag, ...)])]`.
    fn spine(n: usize) -> SplitTree {
        let mut t = SplitTree::SplittingDone { bindings: 0 };
        for i in 0..n {
            t = SplitTree::SplitAt {
                arg: SplitArg { info: ArgInfoId(0), arg: i as u32 },
                lazy: LazySplit::StrictSplit,
                trees: vec![(SplitTag::SplitCatchall, t)],
            };
        }
        t
    }

    #[test]
    fn size_and_depth_agree_on_a_spine() {
        let t = spine(10);
        assert_eq!(t.size(), 11);
        assert_eq!(t.depth(), 11);
    }

    /// The regression the module documentation is about.  A derived `Drop`,
    /// `Clone` or `PartialEq` overflows here; the hand-written ones do not.
    /// 200_000 is the depth the brief names.
    #[test]
    fn a_very_deep_tree_survives_drop_clone_and_eq() {
        let t = spine(200_000);
        let u = t.clone();
        assert!(t == u);
        assert_eq!(t.depth(), 200_001);
        drop(u);
        drop(t);
    }

    #[test]
    fn clone_preserves_branching_order() {
        let t = SplitTree::SplitAt {
            arg: SplitArg { info: ArgInfoId(0), arg: 3 },
            lazy: LazySplit::LazySplit,
            trees: vec![
                (SplitTag::SplitCatchall, SplitTree::SplittingDone { bindings: 1 }),
                (SplitTag::SplitCatchall, spine(3)),
                (SplitTag::SplitCatchall, SplitTree::SplittingDone { bindings: 2 }),
            ],
        };
        let u = t.clone();
        assert!(t == u);
        // And a change anywhere is observed.
        let v = SplitTree::SplitAt {
            arg: SplitArg { info: ArgInfoId(0), arg: 3 },
            lazy: LazySplit::LazySplit,
            trees: vec![
                (SplitTag::SplitCatchall, SplitTree::SplittingDone { bindings: 1 }),
                (SplitTag::SplitCatchall, spine(2)),
                (SplitTag::SplitCatchall, SplitTree::SplittingDone { bindings: 2 }),
            ],
        };
        assert!(t != v);
    }
}


//! Mirrors `Agda.TypeChecking.Positivity.Occurrence`: subterm occurrences for
//! positivity checking.
//!
//! Three things live here: the [`Occurrence`] lattice, the [`OccursPath`] that
//! records *where* an occurrence was found (for the error message), and the
//! [`Node`]/[`Edge`] types of the occurrence graph whose transitive closure the
//! positivity checker computes.
//!
//! Self-contained: nothing here refers to any other `agda_tc` module. That is
//! deliberate — see the dialect note on [the parent module](super).
//!
//! # Deviation from the Haskell original
//!
//! * `QName` is [`QNameId`], the arena's four-byte interned handle, rather
//!   than the 320-byte record. The occurrence graph is keyed by names and is
//!   built once per mutual block; a four-byte `Copy` `Hash + Ord` key makes
//!   its nodes 12 bytes and its hashing two words. Anything user-visible
//!   resolves through `Terms::qname` — which is why [`Node`] and
//!   [`OccursPath`] have no `Pretty` impl and are rendered by
//!   `pretty::PrettyTCM` instead, where the arena is in scope.
//! * `OccursPath` is a linked list of `Box`es, as upstream is a linked chain of
//!   thunks. See [`OccursPath`] for what that costs and why it is still the
//!   right shape.
//! * The `SemiRing`/`StarSemiRing` instances are
//!   [`agda_utils::SemiRing`]/[`agda_utils::StarSemiRing`] impls, and `Null` is
//!   [`Occurrence::is_empty`].

use agda_syntax::common::pretty::{text, Doc, Pretty};
use agda_syntax::common::{ModalPolarity, Ranged};
use agda_syntax::position::Range;
use agda_utils::{List1, SemiRing, StarSemiRing};

use crate::syntax_internal::QNameId;

/* -------------------------------------------------------------------------- */
/* Occurrence                                                                 */
/* -------------------------------------------------------------------------- */

/// `PragmaPolarities`: the polarities from a `POLARITY` pragma.
pub type PragmaPolarities = List1<Ranged<Occurrence>>;

/// `Occurrence`: how a subterm occurs, for positivity checking.
///
/// The constructors are listed in order of increasing information, as upstream:
///
/// ```text
/// Mixed <= JustPos <= StrictPos <= GuardPos <= Unused
/// Mixed <= JustNeg <= Unused
/// ```
///
/// It is a complete lattice with least element [`Occurrence::Mixed`] and
/// greatest element [`Occurrence::Unused`], and a commutative semiring in which
/// `oplus` is meet (greatest lower bound) and `otimes` is composition. Both
/// operations are idempotent — *except* that `otimes` is not idempotent at
/// [`Occurrence::JustNeg`], where `JustNeg otimes JustNeg = JustPos`: two sign
/// flips make a positive. Upstream's haddock says "Both operations are
/// idempotent"; its code does the above, and the code is right.
///
/// For `oplus`, `Unused` is the zero and `Mixed` is dominant; for `otimes`,
/// `StrictPos` is the one and `Unused` is dominant.
///
/// The `#[repr(u8)]` and the variant order are load-bearing: upstream derives
/// `Enum`, `Bounded` and `Ord`, and the derived `Ord` is used to compare
/// occurrences. [`Occurrence::ALL`] is `[minBound .. maxBound]`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Occurrence {
    /// Arbitrary occurrence: both positive and negative.
    Mixed = 0,
    /// Negative occurrence.
    JustNeg = 1,
    /// Positive occurrence, but not strictly positive.
    JustPos = 2,
    /// Strictly positive occurrence.
    StrictPos = 3,
    /// Guarded strictly positive occurrence, i.e. under `∞`. Used when
    /// checking recursive records.
    GuardPos = 4,
    /// No occurrence.
    Unused = 5,
}

impl Occurrence {
    /// `[minBound .. maxBound]` of the derived `Bounded`/`Enum`.
    pub const ALL: [Occurrence; 6] = [
        Occurrence::Mixed,
        Occurrence::JustNeg,
        Occurrence::JustPos,
        Occurrence::StrictPos,
        Occurrence::GuardPos,
        Occurrence::Unused,
    ];

    /// `empty` of the `Null` instance.
    pub fn empty() -> Occurrence {
        Occurrence::Unused
    }

    /// `null`.
    pub fn is_empty(self) -> bool {
        self == Occurrence::Unused
    }
}

impl Default for Occurrence {
    /// `empty = Unused`, matching the `Null` instance.
    fn default() -> Occurrence {
        Occurrence::Unused
    }
}

impl SemiRing for Occurrence {
    /// `ozero = Unused`.
    fn ozero() -> Occurrence {
        Occurrence::Unused
    }

    /// `oone = StrictPos`.
    fn oone() -> Occurrence {
        Occurrence::StrictPos
    }

    /// `oplus`: meet. Combines two occurrences of the same thing in different
    /// places.
    fn oplus(&self, other: &Occurrence) -> Occurrence {
        use Occurrence::*;
        match (*self, *other) {
            // Mixed is dominant.
            (Mixed, _) | (_, Mixed) => Mixed,
            // Unused is neutral.
            (Unused, o) | (o, Unused) => o,
            (JustNeg, JustNeg) => JustNeg,
            // Negative and any form of positive is mixed.
            (JustNeg, _) | (_, JustNeg) => Mixed,
            // GuardPos is second-rank neutral.
            (GuardPos, o) | (o, GuardPos) => o,
            // StrictPos is third-rank neutral.
            (StrictPos, o) | (o, StrictPos) => o,
            (JustPos, JustPos) => JustPos,
        }
    }

    /// `otimes`: composition. Puts an occurrence inside a context that itself
    /// occurs in some way.
    fn otimes(&self, other: &Occurrence) -> Occurrence {
        use Occurrence::*;
        match (*self, *other) {
            // Unused is dominant.
            (Unused, _) | (_, Unused) => Unused,
            // Mixed has second-rank dominance.
            (Mixed, _) | (_, Mixed) => Mixed,
            (JustNeg, JustNeg) => JustPos,
            // JustNeg has third-rank dominance.
            (JustNeg, _) | (_, JustNeg) => JustNeg,
            // JustPos has fourth-rank dominance.
            (JustPos, _) | (_, JustPos) => JustPos,
            // The remaining operand is StrictPos or GuardPos.
            (GuardPos, _) | (_, GuardPos) => GuardPos,
            (StrictPos, StrictPos) => StrictPos,
        }
    }
}

impl StarSemiRing for Occurrence {
    /// `ostar`: the occurrence of a variable in the transitive closure of a
    /// context — i.e. after going round a cycle any number of times.
    ///
    /// Note that `ostar Unused = StrictPos`, not `Unused`: zero trips round
    /// the loop is the identity context.
    fn ostar(&self) -> Occurrence {
        use Occurrence::*;
        match *self {
            Mixed => Mixed,
            JustNeg => Mixed,
            JustPos => JustPos,
            StrictPos => StrictPos,
            GuardPos => StrictPos,
            Unused => StrictPos,
        }
    }
}

impl Pretty for Occurrence {
    fn pretty(&self) -> Doc {
        text(match self {
            Occurrence::Unused => "_",
            Occurrence::Mixed => "*",
            Occurrence::JustNeg => "-",
            Occurrence::JustPos => "+",
            Occurrence::StrictPos => "++",
            Occurrence::GuardPos => "g+",
        })
    }
}

/// `modalPolarityToOccurrence`.
///
/// `ModalPolarity` is the user-written `@++`/`@+`/`@-`/`@mixed`/`@unused`
/// annotation.
pub fn modal_polarity_to_occurrence(p: ModalPolarity) -> Occurrence {
    match p {
        ModalPolarity::UnusedPolarity => Occurrence::Unused,
        ModalPolarity::StrictlyPositive => Occurrence::StrictPos,
        ModalPolarity::Positive => Occurrence::JustPos,
        ModalPolarity::Negative => Occurrence::JustNeg,
        ModalPolarity::MixedPolarity => Occurrence::Mixed,
    }
}

/* -------------------------------------------------------------------------- */
/* Paths to occurrences                                                       */
/* -------------------------------------------------------------------------- */

/// `OccursPath`: the route by which the positivity checker reached an
/// occurrence, innermost constructor outermost.
///
/// The path is built up as the checker descends, so the *outermost*
/// constructor is the *last* step taken, and rendering walks it backwards to
/// [`OccursPath::Root`] — see [`OccursPath::steps`].
///
/// # Deviation from the Haskell original
///
/// A chain of `Box`es, one heap object per step, which is what upstream's
/// chain of constructors is too. Flattening it into a `Vec<Step>` was
/// considered and rejected: paths are *shared* upstream (every occurrence
/// found below a given point extends the same prefix, and Haskell's laziness
/// makes that sharing free), so a `Vec` would copy the whole prefix at each
/// step and turn a linear walk into a quadratic one. `Box` keeps the sharing
/// structure; what is lost relative to Haskell is that a `Box` prefix cannot
/// be shared between two *sibling* paths without an `Rc`. Positivity errors
/// are rare and each one keeps exactly one path, so that is not worth an
/// atomic refcount.
///
/// # Amendment, Wave 4: the sharing argument no longer holds, and the derived
/// traversals were unsound at depth
///
/// The paragraph above is right that a `Vec<Step>` would be quadratic *if* the
/// path were extended one step at a time as the checker descends.  It is not,
/// any more: `positivity::analysis::PathArena` does the sharing, storing
/// `(parent, step)` pairs and handing the traversal a four-byte handle, and an
/// `OccursPath` is materialised exactly once — complete — at the moment an edge
/// is recorded.  So the `Box` chain buys nothing it is still paying for, and a
/// `Vec<Step>` would now be strictly better.  It is left alone because it is
/// the shape upstream has and because `pretty.rs` renders it; see the port
/// notes.
///
/// What *was* a defect, and is fixed below: [`OccursPath::steps`] and
/// [`OccursPath::depth`] were written iteratively, but `Clone`, `PartialEq` and
/// — worst — `Drop` were derived, and derived glue on a `Box` chain recurses.
/// A path 200 000 steps deep overflowed the stack when it went out of scope.
/// Path depth follows the nesting depth of a *normalised* type, so it is
/// user-controlled; all three are now explicit loops.
#[derive(Eq, Debug)]
pub enum OccursPath {
    Root,
    /// To the left of an arrow.
    LeftOfArrow(Box<OccursPath>),
    /// In the `n`-th argument of a defined constant.
    DefArg(Box<OccursPath>, QNameId, u32),
    /// In the `n`-th argument of a definition in the *current* mutual block.
    MutDefArg(Box<OccursPath>, QNameId, u32),
    /// In the principal argument of the built-in `∞`.
    UnderInf(Box<OccursPath>),
    /// As an argument to a bound variable of the given polarity. The
    /// occurrence is only used when printing the warning.
    VarArg(Box<OccursPath>, u32, Occurrence),
    /// As an argument of a metavariable.
    MetaArg(Box<OccursPath>),
    /// In the type of a constructor.
    ConArgType(Box<OccursPath>, QNameId),
    /// In a datatype index of a constructor.
    IndArgType(Box<OccursPath>, QNameId),
    /// In an endpoint of a higher constructor.
    ConEndpoint(Box<OccursPath>, QNameId),
    /// In the `n`-th clause of a defined function.
    InClause(Box<OccursPath>, u32),
    /// Matched against in a clause of a defined function.
    Matched(Box<OccursPath>),
    /// Is an index of an inductive family.
    InIndex(Box<OccursPath>),
    /// In a sort, e.g. in the level of a universe.
    InSort(Box<OccursPath>),
    /// In the definition of a constant.
    InDefOf(Box<OccursPath>, QNameId),
}

/// One step of an [`OccursPath`], with the recursive tail removed.
///
/// Upstream's `Show OccursPath` walks the chain with an accumulator to print
/// the steps in root-first order. Rendering here needs the arena to turn a
/// [`QNameId`] into text, so the walk is separated from the rendering:
/// [`OccursPath::steps`] produces the steps root-first and
/// `pretty::PrettyTCM` renders them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    /// `" InLeftOfArrow"`.
    LeftOfArrow,
    /// `" InDefArg <q> <i>"`.
    DefArg(QNameId, u32),
    /// `" InMutDefArg <q> <i>"`.
    MutDefArg(QNameId, u32),
    /// `" InUnderInf"`.
    UnderInf,
    /// `" InVarArg <i> <o>"`.
    VarArg(u32, Occurrence),
    /// `" InMetaArg"`.
    MetaArg,
    /// `" InConArgType <q>"`.
    ConArgType(QNameId),
    /// `" InIndArgType <q>"`.
    IndArgType(QNameId),
    /// `" InConEndpoint <q>"`.
    ConEndpoint(QNameId),
    /// `" InClause <i>"`.
    InClause(u32),
    /// `" Matched"`.
    Matched,
    /// `" InIndex"`.
    InIndex,
    /// `" InSort"`.
    InSort,
    /// `" InDefOf <q>"`.
    InDefOf(QNameId),
}

impl OccursPath {
    /// Rebuild a path from its [`OccursPath::steps`], root first.
    ///
    /// The inverse of [`OccursPath::steps`], and the only constructor anything
    /// outside this module should need.
    #[must_use]
    pub fn from_steps(steps: &[Step]) -> OccursPath {
        let mut path = OccursPath::Root;
        for &s in steps {
            let b = Box::new(path);
            path = match s {
                Step::LeftOfArrow => OccursPath::LeftOfArrow(b),
                Step::DefArg(q, i) => OccursPath::DefArg(b, q, i),
                Step::MutDefArg(q, i) => OccursPath::MutDefArg(b, q, i),
                Step::UnderInf => OccursPath::UnderInf(b),
                Step::VarArg(i, o) => OccursPath::VarArg(b, i, o),
                Step::MetaArg => OccursPath::MetaArg(b),
                Step::ConArgType(q) => OccursPath::ConArgType(b, q),
                Step::IndArgType(q) => OccursPath::IndArgType(b, q),
                Step::ConEndpoint(q) => OccursPath::ConEndpoint(b, q),
                Step::InClause(i) => OccursPath::InClause(b, i),
                Step::Matched => OccursPath::Matched(b),
                Step::InIndex => OccursPath::InIndex(b),
                Step::InSort => OccursPath::InSort(b),
                Step::InDefOf(q) => OccursPath::InDefOf(b, q),
            };
        }
        path
    }

    /// The tail of this path, or `None` at [`OccursPath::Root`].
    ///
    /// `&mut` because the only callers are [`Drop`] and the iterative
    /// traversals, which need to move values out of the chain.
    fn tail_mut(&mut self) -> Option<&mut OccursPath> {
        match self {
            OccursPath::Root => None,
            OccursPath::LeftOfArrow(t)
            | OccursPath::DefArg(t, _, _)
            | OccursPath::MutDefArg(t, _, _)
            | OccursPath::UnderInf(t)
            | OccursPath::VarArg(t, _, _)
            | OccursPath::MetaArg(t)
            | OccursPath::ConArgType(t, _)
            | OccursPath::IndArgType(t, _)
            | OccursPath::ConEndpoint(t, _)
            | OccursPath::InClause(t, _)
            | OccursPath::Matched(t)
            | OccursPath::InIndex(t)
            | OccursPath::InSort(t)
            | OccursPath::InDefOf(t, _) => Some(t),
        }
    }

    /// The steps of the path, **root first** — the order upstream's `Show`
    /// prints them in.
    pub fn steps(&self) -> Vec<Step> {
        let mut out = Vec::new();
        let mut p = self;
        loop {
            let (step, next) = match p {
                OccursPath::Root => break,
                OccursPath::LeftOfArrow(t) => (Step::LeftOfArrow, t),
                OccursPath::DefArg(t, q, i) => (Step::DefArg(*q, *i), t),
                OccursPath::MutDefArg(t, q, i) => (Step::MutDefArg(*q, *i), t),
                OccursPath::UnderInf(t) => (Step::UnderInf, t),
                OccursPath::VarArg(t, i, o) => (Step::VarArg(*i, *o), t),
                OccursPath::MetaArg(t) => (Step::MetaArg, t),
                OccursPath::ConArgType(t, q) => (Step::ConArgType(*q), t),
                OccursPath::IndArgType(t, q) => (Step::IndArgType(*q), t),
                OccursPath::ConEndpoint(t, q) => (Step::ConEndpoint(*q), t),
                OccursPath::InClause(t, i) => (Step::InClause(*i), t),
                OccursPath::Matched(t) => (Step::Matched, t),
                OccursPath::InIndex(t) => (Step::InIndex, t),
                OccursPath::InSort(t) => (Step::InSort, t),
                OccursPath::InDefOf(t, q) => (Step::InDefOf(*q), t),
            };
            out.push(step);
            p = next;
        }
        out.reverse();
        out
    }

    /// The number of steps from here to the root.
    pub fn depth(&self) -> usize {
        let mut n = 0;
        let mut p = self;
        loop {
            p = match p {
                OccursPath::Root => return n,
                OccursPath::LeftOfArrow(t)
                | OccursPath::DefArg(t, _, _)
                | OccursPath::MutDefArg(t, _, _)
                | OccursPath::UnderInf(t)
                | OccursPath::VarArg(t, _, _)
                | OccursPath::MetaArg(t)
                | OccursPath::ConArgType(t, _)
                | OccursPath::IndArgType(t, _)
                | OccursPath::ConEndpoint(t, _)
                | OccursPath::InClause(t, _)
                | OccursPath::Matched(t)
                | OccursPath::InIndex(t)
                | OccursPath::InSort(t)
                | OccursPath::InDefOf(t, _) => t,
            };
            n += 1;
        }
    }
}

/// An iterative `Drop`, because the derived one recurses down the `Box` chain
/// and a deep path is a stack overflow.
///
/// The loop repeatedly pulls the *grandchild* up into `self`'s own tail slot,
/// shortening the chain by one and leaving behind a one-cell shell whose tail
/// is [`OccursPath::Root`].  Dropping such a shell re-enters this function, but
/// it takes the `Root` early return immediately, so the recursion depth is a
/// constant rather than the length of the chain.
///
/// `#![forbid(unsafe_code)]` rules out the usual "move the `Box` out" idiom, so
/// this is the shape that works without a placeholder allocation per step.
impl Drop for OccursPath {
    fn drop(&mut self) {
        loop {
            let Some(tail) = self.tail_mut() else { return };
            // A tail that is already `Root` means the remaining glue is O(1).
            let Some(grandchild_slot) = tail.tail_mut() else {
                return;
            };
            let grandchild = std::mem::replace(grandchild_slot, OccursPath::Root);
            // `*tail` is now a shell with a `Root` tail; replacing it drops it
            // through the early return above.
            let _ = std::mem::replace(tail, grandchild);
        }
    }
}

/// An iterative `Clone`, for the same reason.
///
/// Goes through [`OccursPath::steps`], which allocates one `Vec` — cheaper
/// than the chain of `Box`es it is about to build anyway.
impl Clone for OccursPath {
    fn clone(&self) -> OccursPath {
        OccursPath::from_steps(&self.steps())
    }
}

/// An iterative `PartialEq`, for the same reason.
///
/// Walks both chains in lockstep and stops at the first difference, so it does
/// not allocate and does not run the whole length when the paths differ early.
impl PartialEq for OccursPath {
    fn eq(&self, other: &OccursPath) -> bool {
        let (mut a, mut b) = (self, other);
        loop {
            match (step_and_tail(a), step_and_tail(b)) {
                (None, None) => return true,
                (Some((sa, ta)), Some((sb, tb))) if sa == sb => {
                    a = ta;
                    b = tb;
                }
                _ => return false,
            }
        }
    }
}

/// The outermost [`Step`] and the rest, or `None` at [`OccursPath::Root`].
fn step_and_tail(p: &OccursPath) -> Option<(Step, &OccursPath)> {
    Some(match p {
        OccursPath::Root => return None,
        OccursPath::LeftOfArrow(t) => (Step::LeftOfArrow, t),
        OccursPath::DefArg(t, q, i) => (Step::DefArg(*q, *i), t),
        OccursPath::MutDefArg(t, q, i) => (Step::MutDefArg(*q, *i), t),
        OccursPath::UnderInf(t) => (Step::UnderInf, t),
        OccursPath::VarArg(t, i, o) => (Step::VarArg(*i, *o), t),
        OccursPath::MetaArg(t) => (Step::MetaArg, t),
        OccursPath::ConArgType(t, q) => (Step::ConArgType(*q), t),
        OccursPath::IndArgType(t, q) => (Step::IndArgType(*q), t),
        OccursPath::ConEndpoint(t, q) => (Step::ConEndpoint(*q), t),
        OccursPath::InClause(t, i) => (Step::InClause(*i), t),
        OccursPath::Matched(t) => (Step::Matched, t),
        OccursPath::InIndex(t) => (Step::InIndex, t),
        OccursPath::InSort(t) => (Step::InSort, t),
        OccursPath::InDefOf(t, q) => (Step::InDefOf(*q), t),
    })
}

/// `OccursWhere`: a range and the path that reached it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OccursWhere {
    pub range: Range,
    pub path: OccursPath,
    /// Not upstream's: this port's names do not carry the range they were
    /// written at, so an occurrence of a mutual definition `d` records which
    /// one it is instead, counting from 1 in the traversal order of the part
    /// of the source its path starts in (`OccGraph::count_occurrence`).  `0`
    /// for every other edge.  Read only to recover upstream's `range` for the
    /// highlighting of `NotStrictlyPositive`.
    pub ordinal: u32,
}

impl OccursWhere {
    pub fn new(range: Range, path: OccursPath) -> OccursWhere {
        OccursWhere { range, path, ordinal: 0 }
    }
}

/* -------------------------------------------------------------------------- */
/* Occurrence graph                                                           */
/* -------------------------------------------------------------------------- */

/// A node of the occurrence graph.
///
/// 12 bytes and `Copy` — a 4-byte name, a 4-byte argument index and a
/// discriminant — so a graph over it needs no indirection at all. Upstream's
/// hand-written `Hashable` instance exists to get a cheap hash out of a boxed
/// `QName`; the derived one is fine here.
///
/// It could be 8 by using `u32::MAX` as a "this is a `DefNode`" sentinel in the
/// index field. Not done: it would trade a readable two-constructor enum for
/// four bytes on a graph that is per-mutual-block and transient, which is the
/// wrong side of that bargain.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Node {
    /// The definition site of a mutual definition.
    DefNode(QNameId),
    /// The occurrence of the `n`-th definition argument inside the definition.
    ArgNode(QNameId, u32),
}

impl Node {
    /// The name this node is about, whichever kind it is.
    pub fn qname(self) -> QNameId {
        match self {
            Node::DefNode(q) | Node::ArgNode(q, _) => q,
        }
    }
}

/// An edge of the occurrence graph: an [`Occurrence`] and a witness.
///
/// The witness is instantiated at `OccursWhere` by the positivity checker and
/// at `()` when only the occurrence matters.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Edge<A> {
    pub occurrence: Occurrence,
    pub witness: A,
}

impl<A> Edge<A> {
    pub fn new(occurrence: Occurrence, witness: A) -> Edge<A> {
        Edge {
            occurrence,
            witness,
        }
    }

    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Edge<B> {
        Edge {
            occurrence: self.occurrence,
            witness: f(self.witness),
        }
    }
}

impl<A: Clone> Edge<A> {
    /// `mergeEdges`: `oplus` on the occurrence, keeping *one* of the two
    /// witnesses.
    ///
    /// Which one is not arbitrary, and is not the same as
    /// `Edge (oplus o1 o2) (w1 <> w2)`: the point is to report the witness of
    /// the *worse* occurrence, so upstream's clause order is the specification
    /// and is transcribed verbatim below.
    ///
    /// The one case worth spelling out is `JustNeg` against a positive, where
    /// the result is `Mixed` and the witness kept is the **negative** side's,
    /// whichever side that is: `merge (JustNeg, a) (JustPos, b) == (Mixed, a)`
    /// but `merge (JustPos, a) (JustNeg, b) == (Mixed, b)`. That is the right
    /// choice — the negative occurrence is the reason the result is `Mixed`,
    /// so it is the one the error message should point at — but it does mean
    /// `merge` is not symmetric in its witness and the clause order cannot be
    /// rearranged.
    pub fn merge(&self, other: &Edge<A>) -> Edge<A> {
        use Occurrence::*;
        match (self.occurrence, other.occurrence) {
            // Mixed is dominant; the right-hand side is tested first, so a
            // `Mixed` on the right wins.
            (_, Mixed) => other.clone(),
            (Mixed, _) => self.clone(),
            // Unused is neutral.
            (Unused, _) => other.clone(),
            (_, Unused) => self.clone(),
            (JustNeg, JustNeg) => other.clone(),
            (_, JustNeg) => Edge::new(Mixed, other.witness.clone()),
            (JustNeg, _) => Edge::new(Mixed, self.witness.clone()),
            // JustPos dominates StrictPos.
            (_, JustPos) => other.clone(),
            (JustPos, _) => self.clone(),
            // StrictPos dominates GuardPos.
            (_, StrictPos) => other.clone(),
            (StrictPos, _) => self.clone(),
            (GuardPos, GuardPos) => other.clone(),
        }
    }
}

impl<A: Clone + Default> SemiRing for Edge<A> {
    /// `ozero = Edge ozero mempty`.
    fn ozero() -> Edge<A> {
        Edge::new(Occurrence::ozero(), A::default())
    }

    /// `oone = Edge oone mempty`.
    fn oone() -> Edge<A> {
        Edge::new(Occurrence::oone(), A::default())
    }

    /// `oplus = mergeEdges`.
    fn oplus(&self, other: &Edge<A>) -> Edge<A> {
        self.merge(other)
    }

    /// `otimes (Edge o1 w1) (Edge o2 w2) = Edge (otimes o1 o2) (w1 <> w2)`.
    ///
    /// Upstream's witness is combined with `<>`, which needs `Monoid a`. The
    /// only instantiation that matters is `A = OccursWhere`, whose upstream
    /// `Monoid` does not exist — the positivity checker uses
    /// `Edge Occurrence OccursWhere` with `otimes` via a `Monoid` wrapper. Here
    /// the left (outer) witness is kept, which is what the checker wants:
    /// the *outermost* context is the one worth reporting.
    fn otimes(&self, other: &Edge<A>) -> Edge<A> {
        Edge::new(
            self.occurrence.otimes(&other.occurrence),
            self.witness.clone(),
        )
    }
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    fn q(n: u32) -> QNameId {
        QNameId(n)
    }

    /// The variant order is the derived `Ord`, and upstream relies on it.
    #[test]
    fn ordering_is_by_information_content() {
        use Occurrence::*;
        assert!(Mixed < JustNeg);
        assert!(JustNeg < JustPos);
        assert!(JustPos < StrictPos);
        assert!(StrictPos < GuardPos);
        assert!(GuardPos < Unused);
        assert_eq!(Occurrence::ALL.len(), 6);
        assert_eq!(Occurrence::ALL[0], Mixed, "minBound");
        assert_eq!(Occurrence::ALL[5], Unused, "maxBound");
        let mut sorted = Occurrence::ALL;
        sorted.sort();
        assert_eq!(sorted, Occurrence::ALL, "ALL is already in Ord order");
    }

    #[test]
    fn null_is_unused() {
        assert!(Occurrence::Unused.is_empty());
        assert!(!Occurrence::StrictPos.is_empty());
        assert_eq!(Occurrence::empty(), Occurrence::Unused);
        assert_eq!(Occurrence::default(), Occurrence::Unused);
    }

    /// `oplus` is a commutative, idempotent monoid with `Unused` as unit and
    /// `Mixed` as zero; `otimes` is a commutative, idempotent monoid with
    /// `StrictPos` as unit and `Unused` as zero; and `otimes` distributes over
    /// `oplus`. Checked exhaustively over all 6 (and 216) cases.
    #[test]
    fn occurrence_is_a_commutative_semiring() {
        for a in Occurrence::ALL {
            assert_eq!(a.oplus(&a), a, "oplus idempotent at {a:?}");
            // `otimes` is idempotent *except* at `JustNeg`, where
            // `JustNeg otimes JustNeg = JustPos` — two sign flips make a
            // positive. Upstream's haddock says "Both operations are
            // idempotent", which is inaccurate; the code is right and the
            // comment is not.
            if a != Occurrence::JustNeg {
                assert_eq!(a.otimes(&a), a, "otimes idempotent at {a:?}");
            } else {
                assert_eq!(a.otimes(&a), Occurrence::JustPos);
            }
            // Units and zeros.
            assert_eq!(a.oplus(&Occurrence::ozero()), a, "oplus unit at {a:?}");
            assert_eq!(a.otimes(&Occurrence::oone()), a, "otimes unit at {a:?}");
            assert_eq!(
                a.oplus(&Occurrence::Mixed),
                Occurrence::Mixed,
                "Mixed absorbs oplus at {a:?}"
            );
            assert_eq!(
                a.otimes(&Occurrence::Unused),
                Occurrence::Unused,
                "Unused absorbs otimes at {a:?}"
            );
            for b in Occurrence::ALL {
                // Commutativity.
                assert_eq!(a.oplus(&b), b.oplus(&a), "oplus commutes at {a:?} {b:?}");
                assert_eq!(a.otimes(&b), b.otimes(&a), "otimes commutes at {a:?} {b:?}");
                for c in Occurrence::ALL {
                    // Associativity.
                    assert_eq!(
                        a.oplus(&b).oplus(&c),
                        a.oplus(&b.oplus(&c)),
                        "oplus associates at {a:?} {b:?} {c:?}"
                    );
                    assert_eq!(
                        a.otimes(&b).otimes(&c),
                        a.otimes(&b.otimes(&c)),
                        "otimes associates at {a:?} {b:?} {c:?}"
                    );
                    // Distributivity.
                    assert_eq!(
                        a.otimes(&b.oplus(&c)),
                        a.otimes(&b).oplus(&a.otimes(&c)),
                        "otimes distributes at {a:?} {b:?} {c:?}"
                    );
                }
            }
        }
    }

    /// `oplus` is the *meet* of the lattice: `a oplus b <= a` and `<= b`.
    #[test]
    fn oplus_is_the_meet() {
        for a in Occurrence::ALL {
            for b in Occurrence::ALL {
                let m = a.oplus(&b);
                assert!(m <= a && m <= b, "{m:?} is not below {a:?} and {b:?}");
            }
        }
    }

    #[test]
    fn oplus_specific_cases() {
        use Occurrence::*;
        // Negative plus any form of positive is mixed.
        assert_eq!(JustNeg.oplus(&JustPos), Mixed);
        assert_eq!(JustNeg.oplus(&StrictPos), Mixed);
        assert_eq!(JustNeg.oplus(&GuardPos), Mixed);
        assert_eq!(JustNeg.oplus(&JustNeg), JustNeg);
        // GuardPos is second-rank neutral, StrictPos third-rank.
        assert_eq!(GuardPos.oplus(&StrictPos), StrictPos);
        assert_eq!(GuardPos.oplus(&JustPos), JustPos);
        assert_eq!(StrictPos.oplus(&JustPos), JustPos);
    }

    #[test]
    fn otimes_specific_cases() {
        use Occurrence::*;
        // Two negatives make a positive — but only `JustPos`, not strict.
        assert_eq!(JustNeg.otimes(&JustNeg), JustPos);
        assert_eq!(JustNeg.otimes(&StrictPos), JustNeg);
        assert_eq!(JustPos.otimes(&StrictPos), JustPos);
        assert_eq!(GuardPos.otimes(&StrictPos), GuardPos);
        assert_eq!(GuardPos.otimes(&GuardPos), GuardPos);
        assert_eq!(Mixed.otimes(&StrictPos), Mixed);
    }

    /// `ostar` is the transitive closure: idempotent, and a fixed point of
    /// `\o -> oone oplus (o otimes ostar o)`.
    #[test]
    fn ostar_is_a_closure() {
        use Occurrence::*;
        assert_eq!(Mixed.ostar(), Mixed);
        assert_eq!(JustNeg.ostar(), Mixed, "going round a negative loop twice");
        assert_eq!(JustPos.ostar(), JustPos);
        assert_eq!(StrictPos.ostar(), StrictPos);
        assert_eq!(GuardPos.ostar(), StrictPos);
        assert_eq!(
            Unused.ostar(),
            StrictPos,
            "zero trips round the loop is the identity context"
        );
        for a in Occurrence::ALL {
            assert_eq!(a.ostar().ostar(), a.ostar(), "ostar idempotent at {a:?}");
            // The star equation: ostar a == oone oplus (a otimes ostar a).
            assert_eq!(
                a.ostar(),
                Occurrence::oone().oplus(&a.otimes(&a.ostar())),
                "star equation at {a:?}"
            );
        }
    }

    #[test]
    fn pretty_matches_upstream_symbols() {
        use agda_syntax::common::pretty::render;
        let s = |o: Occurrence| render(&o.pretty());
        assert_eq!(s(Occurrence::Unused), "_");
        assert_eq!(s(Occurrence::Mixed), "*");
        assert_eq!(s(Occurrence::JustNeg), "-");
        assert_eq!(s(Occurrence::JustPos), "+");
        assert_eq!(s(Occurrence::StrictPos), "++");
        assert_eq!(s(Occurrence::GuardPos), "g+");
    }

    #[test]
    fn modal_polarity_maps_onto_occurrences() {
        use ModalPolarity::*;
        assert_eq!(
            modal_polarity_to_occurrence(UnusedPolarity),
            Occurrence::Unused
        );
        assert_eq!(
            modal_polarity_to_occurrence(StrictlyPositive),
            Occurrence::StrictPos
        );
        assert_eq!(modal_polarity_to_occurrence(Positive), Occurrence::JustPos);
        assert_eq!(modal_polarity_to_occurrence(Negative), Occurrence::JustNeg);
        assert_eq!(
            modal_polarity_to_occurrence(MixedPolarity),
            Occurrence::Mixed
        );
        // Total and injective, so no polarity is silently conflated.
        let mut os: Vec<Occurrence> = agda_syntax::common::ALL_MODAL_POLARITIES
            .into_iter()
            .map(modal_polarity_to_occurrence)
            .collect();
        os.sort();
        os.dedup();
        assert_eq!(os.len(), 5, "no two polarities collapse");
    }

    /* -- Paths ----------------------------------------------------------- */

    /// A 200 000-step path must be constructible, comparable, clonable and —
    /// the one that actually broke — **droppable** without the Rust stack.
    ///
    /// The derived `Drop`, `Clone` and `PartialEq` on a `Box` chain all recurse
    /// once per link.  `steps`/`depth` were written as loops from the start,
    /// which is presumably why this went unnoticed: the three that recursed are
    /// the three nobody writes by hand.  Path depth follows the nesting depth
    /// of a normalised type, so it is user-controlled and this was reachable.
    #[test]
    fn a_deep_path_is_iterative_in_every_traversal() {
        let deep = || OccursPath::from_steps(&vec![Step::LeftOfArrow; 200_000]);

        let p = deep();
        assert_eq!(p.depth(), 200_000);
        assert_eq!(p.steps().len(), 200_000);

        // Clone.
        let cloned = p.clone();
        assert_eq!(cloned.depth(), 200_000);

        // PartialEq, on two paths that are equal all the way down.
        assert!(p == cloned);

        // And inequality, which must not walk further than the difference.
        let mut other = vec![Step::LeftOfArrow; 200_000];
        other[0] = Step::InIndex;
        assert!(p != OccursPath::from_steps(&other));

        // Drop: all of these go out of scope here, which is what overflowed.
        drop(p);
        drop(cloned);
        drop(deep());
    }

    /// `from_steps` is the inverse of `steps`.
    #[test]
    fn from_steps_inverts_steps() {
        let all = [
            Step::LeftOfArrow,
            Step::DefArg(q(1), 0),
            Step::MutDefArg(q(2), 1),
            Step::UnderInf,
            Step::VarArg(2, Occurrence::JustNeg),
            Step::MetaArg,
            Step::ConArgType(q(3)),
            Step::IndArgType(q(4)),
            Step::ConEndpoint(q(5)),
            Step::InClause(3),
            Step::Matched,
            Step::InIndex,
            Step::InSort,
            Step::InDefOf(q(6)),
        ];
        let p = OccursPath::from_steps(&all);
        assert_eq!(p.steps(), all.to_vec());
        assert_eq!(p.depth(), all.len());
        assert_eq!(OccursPath::from_steps(&[]), OccursPath::Root);
    }

    #[test]
    fn steps_come_out_root_first() {
        // The checker descends: root, then into the definition of `f`, then
        // into its 2nd argument, then to the left of an arrow.
        let p = OccursPath::LeftOfArrow(Box::new(OccursPath::DefArg(
            Box::new(OccursPath::InDefOf(Box::new(OccursPath::Root), q(1))),
            q(2),
            2,
        )));
        assert_eq!(
            p.steps(),
            vec![
                Step::InDefOf(q(1)),
                Step::DefArg(q(2), 2),
                Step::LeftOfArrow
            ],
            "outermost constructor is the last step taken, so it prints last"
        );
        assert_eq!(p.depth(), 3);
        assert_eq!(OccursPath::Root.steps(), vec![]);
        assert_eq!(OccursPath::Root.depth(), 0);
    }

    #[test]
    fn every_path_constructor_has_a_step() {
        let r = || Box::new(OccursPath::Root);
        let all = [
            OccursPath::LeftOfArrow(r()),
            OccursPath::DefArg(r(), q(0), 1),
            OccursPath::MutDefArg(r(), q(0), 1),
            OccursPath::UnderInf(r()),
            OccursPath::VarArg(r(), 1, Occurrence::JustPos),
            OccursPath::MetaArg(r()),
            OccursPath::ConArgType(r(), q(0)),
            OccursPath::IndArgType(r(), q(0)),
            OccursPath::ConEndpoint(r(), q(0)),
            OccursPath::InClause(r(), 3),
            OccursPath::Matched(r()),
            OccursPath::InIndex(r()),
            OccursPath::InSort(r()),
            OccursPath::InDefOf(r(), q(0)),
        ];
        assert_eq!(all.len(), 14, "one per OccursPath constructor but Root");
        let mut steps = Vec::new();
        for p in &all {
            assert_eq!(p.depth(), 1);
            let s = p.steps();
            assert_eq!(s.len(), 1);
            steps.push(s[0]);
        }
        // All distinct: no two constructors render the same.
        let mut d = steps.clone();
        d.sort_by_key(|s| format!("{s:?}"));
        d.dedup_by_key(|s| format!("{s:?}"));
        assert_eq!(d.len(), 14);
    }

    #[test]
    fn occurs_where_pairs_a_range_with_a_path() {
        let w = OccursWhere::new(
            Range::default(),
            OccursPath::Matched(Box::new(OccursPath::Root)),
        );
        assert_eq!(w.path.steps(), vec![Step::Matched]);
        assert_eq!(w, w.clone());
    }

    /* -- Graph ----------------------------------------------------------- */

    #[test]
    fn nodes_are_small_and_hashable() {
        use std::collections::HashSet;
        assert_eq!(
            std::mem::size_of::<Node>(),
            12,
            "a 4-byte name, a 4-byte argument index and a discriminant"
        );
        let mut s = HashSet::new();
        assert!(s.insert(Node::DefNode(q(1))));
        assert!(!s.insert(Node::DefNode(q(1))));
        assert!(s.insert(Node::ArgNode(q(1), 0)));
        assert!(s.insert(Node::ArgNode(q(1), 1)));
        assert_eq!(s.len(), 3);
        assert_eq!(Node::DefNode(q(1)).qname(), q(1));
        assert_eq!(Node::ArgNode(q(2), 5).qname(), q(2));
        // `DefNode q` and `ArgNode q i` must never collide.
        assert_ne!(Node::DefNode(q(0)), Node::ArgNode(q(0), 0));
    }

    /// `mergeEdges` takes `oplus` on the occurrence, but *which* witness it
    /// keeps is specified by the clause order and is asymmetric.
    #[test]
    fn merge_edges_agrees_with_oplus_and_keeps_the_right_witness() {
        use Occurrence::*;
        let e = |o: Occurrence, w: u32| Edge::new(o, w);

        // The occurrence always agrees with `oplus`.
        for a in Occurrence::ALL {
            for b in Occurrence::ALL {
                assert_eq!(
                    e(a, 1).merge(&e(b, 2)).occurrence,
                    a.oplus(&b),
                    "at {a:?} {b:?}"
                );
            }
        }

        // Mixed on the right wins the witness; Mixed on the left only wins
        // if the right is not also Mixed.
        assert_eq!(e(JustPos, 1).merge(&e(Mixed, 2)).witness, 2);
        assert_eq!(e(Mixed, 1).merge(&e(JustPos, 2)).witness, 1);
        assert_eq!(e(Mixed, 1).merge(&e(Mixed, 2)).witness, 2);
        // Unused is neutral, so the other side's witness survives.
        assert_eq!(e(Unused, 1).merge(&e(JustPos, 2)).witness, 2);
        assert_eq!(e(JustPos, 1).merge(&e(Unused, 2)).witness, 1);
        // Around JustNeg it is the *negative* side's witness that survives,
        // whichever side that is — because that occurrence is the reason the
        // result is `Mixed`.
        assert_eq!(e(JustNeg, 1).merge(&e(JustPos, 2)), e(Mixed, 1));
        assert_eq!(e(JustPos, 1).merge(&e(JustNeg, 2)), e(Mixed, 2));
        assert_eq!(e(JustNeg, 1).merge(&e(StrictPos, 2)), e(Mixed, 1));
        assert_eq!(e(GuardPos, 1).merge(&e(JustNeg, 2)), e(Mixed, 2));
        assert_eq!(e(JustNeg, 1).merge(&e(JustNeg, 2)).witness, 2);
        // JustPos dominates StrictPos, StrictPos dominates GuardPos.
        assert_eq!(e(StrictPos, 1).merge(&e(JustPos, 2)), e(JustPos, 2));
        assert_eq!(e(JustPos, 1).merge(&e(StrictPos, 2)), e(JustPos, 1));
        assert_eq!(e(GuardPos, 1).merge(&e(StrictPos, 2)), e(StrictPos, 2));
        assert_eq!(e(StrictPos, 1).merge(&e(GuardPos, 2)), e(StrictPos, 1));
        assert_eq!(e(GuardPos, 1).merge(&e(GuardPos, 2)).witness, 2);
    }

    #[test]
    fn edge_semiring_units() {
        let z = Edge::<u32>::ozero();
        let o = Edge::<u32>::oone();
        assert_eq!(z.occurrence, Occurrence::Unused);
        assert_eq!(o.occurrence, Occurrence::StrictPos);
        let e = Edge::new(Occurrence::JustPos, 7u32);
        assert_eq!(e.oplus(&z).occurrence, Occurrence::JustPos);
        assert_eq!(e.otimes(&o).occurrence, Occurrence::JustPos);
        assert_eq!(
            e.otimes(&o).witness,
            7,
            "otimes keeps the outer (left) witness"
        );
        assert_eq!(e.clone().map(|w| w + 1).witness, 8);
    }
}

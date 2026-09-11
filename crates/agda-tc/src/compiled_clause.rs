//! Mirrors `Agda.TypeChecking.CompiledClause`: case trees.
//!
//! After coverage checking, pattern matching is translated to a case tree — a
//! tree of successive case splits on one variable at a time. This is what
//! `reduce` actually walks; the clause list is kept only for printing,
//! termination checking and re-compilation.
//!
//! **Types only.** The compiler (`compileClauses`, `compileWithSplitTree`,
//! `Agda.TypeChecking.CompiledClause.Compile`) is Wave 2 and needs
//! `patterns::match` and `coverage::split_tree`; see
//! `docs/TYPECHECKER-DESIGN.md` §5. What is here is the data, its invariants,
//! its `Semigroup`/`Monoid`/`Null` algebra (which the compiler builds trees
//! *with*, by unioning single-branch trees) and the two queries `reduce` and
//! the projection-likeness analysis need.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream's `Case c` holds two `Data.Map`s. A case tree is stored in the
//!   signature for the entire lifetime of a module, and a `Data.Map` node is
//!   ~5 words per entry; a tree of a few hundred nodes each carrying a
//!   one-or-two-entry map pays for that layout many times over. Here both maps
//!   are `Box<[_]>` **sorted by key**, which supports everything upstream does
//!   with them (`lookup` by binary search, `size`, `null`, `toList` in key
//!   order, `unionWith`) in one allocation of exactly `n` entries. See
//!   [`Case::con_branches`].
//! * `Term` is [`TermId`], `QName` is [`QNameId`], `ConHead` is
//!   [`ConHeadId`] and `Literal` is [`LitId`] — the arena handles. Interning
//!   is canonical, so `LitId` equality *is* `Literal` equality and the sorted
//!   branch table behaves exactly as upstream's `Map Literal c`.
//! * `ArgName = String` is [`Symbol`].
//! * `Functor`/`Foldable`/`Traversable`/`TermLike`/`KillRange`/`NFData`
//!   instances are not mechanically reproduced. What upstream actually uses
//!   them for is (a) mapping over the bodies, which is [`MapDone::map_done`]
//!   and [`CompiledClauses::map_body`], and (b) folding over the bodies,
//!   which is [`CompiledClauses::for_each_done`]. Those three are here; a
//!   blanket `Traversable` would be machinery for nothing.
//!
//! # Not here, deliberately
//!
//! Mikan adds a `MaskP` pattern to `Pattern'`. It is not represented in this
//! module and must not be: it is `__IMPOSSIBLE__` outside the termination
//! checker, so it belongs in a termination-checker-local pattern type or a
//! side table, not in the shared enum (`docs/TYPECHECKER-DESIGN.md` §7). Case
//! trees never see one — by the time clauses are compiled, masked patterns
//! have already been erased.

use crate::syntax_internal::{ClauseRecursive, ConHeadId, LitId, QNameId, TermId};
use agda_syntax::common::Arg;
use agda_utils::Symbol;

/// `ClauseNumber`: the index of a `Clause` (from 0) in a `FunctionData`'s
/// clause list.
pub type ClauseNumber = u32;

/* -------------------------------------------------------------------------- */
/* Branches                                                                   */
/* -------------------------------------------------------------------------- */

/// `WithArity c`: a case subtree together with the arity of the constructor
/// that leads to it. Projections have arity 0.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WithArity<C> {
    pub arity: u32,
    pub content: C,
}

impl<C> WithArity<C> {
    pub fn new(arity: u32, content: C) -> Self {
        WithArity { arity, content }
    }

    /// `fmap`.
    pub fn map<D>(self, f: impl FnOnce(C) -> D) -> WithArity<D> {
        WithArity {
            arity: self.arity,
            content: f(self.content),
        }
    }
}

impl<C> WithArity<C> {
    /// The `Semigroup` instance. Upstream is `__IMPOSSIBLE__` when the arities
    /// disagree, which is a genuine invariant of the clause compiler: two
    /// branches being merged came from the same constructor.
    #[track_caller]
    pub fn merge(self, other: WithArity<C>, f: impl FnOnce(C, C) -> C) -> WithArity<C> {
        assert_eq!(
            self.arity, other.arity,
            "merging case branches for the same constructor with different arities"
        );
        WithArity {
            arity: self.arity,
            content: f(self.content, other.content),
        }
    }
}

/// `Case c`: the branches of one case split.
///
/// # Invariants (upstream's, stated in comments there)
///
/// * [`Case::eta_branch`] is `Some` only when there are no [`Case::con_branches`]
///   and no [`Case::lit_branches`].
/// * [`Case::lazy_match`] requires a single non-copattern branch with no
///   literal branches and no catch-all. [`Case::check_lazy_match`] enforces it
///   by clearing the flag, and [`Case::union`] applies it after every merge —
///   which is where upstream enforces it too.
/// * [`Case::proj_patterns`] means we are constructing a record by copatterns,
///   and then `con_branches` lists *projections*, all of arity 0.
/// * `con_branches` and `lit_branches` are sorted by key and duplicate-free.
///   Only [`Case::from_con_branches`]/[`Case::from_lit_branches`] and
///   [`Case::union`] construct them, and all three maintain it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case<C> {
    /// `projPatterns`: we are constructing a record here (copatterns), so
    /// `con_branches` lists projections.
    pub proj_patterns: bool,
    /// `conBranches`: constructor (or projection) name to its arity and case
    /// subtree.
    ///
    /// # Deviation from the Haskell original
    ///
    /// `Map QName (WithArity c)` upstream. A sorted `Box<[_]>` here: a data
    /// type has a handful of constructors, the key is four bytes, and this
    /// table is resident in the signature for the life of the module.
    /// `lookup` is a binary search over a contiguous slice — faster than a
    /// B-tree for these sizes and a fifth of the memory.
    ///
    /// Iteration order is by [`QNameId`], i.e. by *interning* order rather
    /// than by upstream's `Ord QName`. That only affects the order branches
    /// are printed and merged in, never which branch is selected; anything
    /// user-visible must resolve through `Terms::qname` (see [`QNameId`]'s
    /// own note).
    pub con_branches: Box<[(QNameId, WithArity<C>)]>,
    /// `etaBranch`: eta-expand with this (eta record) constructor.
    pub eta_branch: Option<Box<(ConHeadId, WithArity<C>)>>,
    /// `litBranches`: literal to case subtree. Sorted by [`LitId`].
    pub lit_branches: Box<[(LitId, C)]>,
    /// `catchallBranch`: a (possibly additional) catch-all clause.
    pub catchall_branch: Option<Box<C>>,
    /// `fallThrough`: if `Some(true)`, use the catch-all branch when the
    /// argument is non-canonical.
    pub fall_through: Option<bool>,
    /// `lazyMatch`.
    pub lazy_match: bool,
}

impl<C> Case<C> {
    /// `empty` of the `Null` instance: no branches, and `lazyMatch` set (the
    /// unit of the `&&` that [`Case::union`] folds it with).
    pub fn empty() -> Case<C> {
        Case {
            proj_patterns: false,
            con_branches: Box::new([]),
            eta_branch: None,
            lit_branches: Box::new([]),
            catchall_branch: None,
            fall_through: None,
            lazy_match: true,
        }
    }

    /// `null`: no branches of any kind. Note that `projPatterns`,
    /// `fallThrough` and `lazyMatch` are not consulted, as upstream.
    pub fn is_null(&self) -> bool {
        self.con_branches.is_empty()
            && self.eta_branch.is_none()
            && self.lit_branches.is_empty()
            && self.catchall_branch.is_none()
    }

    /// `litCase l x`: a single literal branch.
    pub fn lit_case(l: LitId, x: C) -> Case<C> {
        Case {
            lit_branches: Box::new([(l, x)]),
            fall_through: Some(false),
            ..Case::empty_not_lazy()
        }
    }

    /// `conCase c b x`: a single constructor branch, `b` being `fallThrough`.
    pub fn con_case(c: QNameId, b: bool, x: WithArity<C>) -> Case<C> {
        Case {
            con_branches: Box::new([(c, x)]),
            fall_through: Some(b),
            ..Case::empty_not_lazy()
        }
    }

    /// `etaCase c x`: eta-expansion by a record constructor. The only
    /// constructor that starts out `lazyMatch`.
    pub fn eta_case(c: ConHeadId, x: WithArity<C>) -> Case<C> {
        Case {
            eta_branch: Some(Box::new((c, x))),
            fall_through: Some(false),
            lazy_match: true,
            ..Case::empty_not_lazy()
        }
    }

    /// `projCase c x`: a single projection branch (arity 0), in copattern
    /// position.
    pub fn proj_case(c: QNameId, x: C) -> Case<C> {
        Case {
            proj_patterns: true,
            con_branches: Box::new([(c, WithArity::new(0, x))]),
            fall_through: Some(false),
            ..Case::empty_not_lazy()
        }
    }

    /// `catchall x`.
    pub fn catchall(x: C) -> Case<C> {
        Case {
            catchall_branch: Some(Box::new(x)),
            fall_through: Some(true),
            ..Case::empty_not_lazy()
        }
    }

    /// [`Case::empty`] with `lazy_match` cleared: the base the four smart
    /// constructors above start from, since upstream spells `False` for
    /// `lazyMatch` in all of them but `etaCase`.
    fn empty_not_lazy() -> Case<C> {
        Case {
            lazy_match: false,
            ..Case::empty()
        }
    }

    /// `lookup` in `conBranches`.
    pub fn con_branch(&self, c: QNameId) -> Option<&WithArity<C>> {
        self.con_branches
            .binary_search_by_key(&c, |(k, _)| *k)
            .ok()
            .map(|at| &self.con_branches[at].1)
    }

    /// `lookup` in `litBranches`.
    pub fn lit_branch(&self, l: LitId) -> Option<&C> {
        self.lit_branches
            .binary_search_by_key(&l, |(k, _)| *k)
            .ok()
            .map(|at| &self.lit_branches[at].1)
    }

    /// `checkLazyMatch`: clear `lazyMatch` unless the requirements hold —
    /// a single inductive case, no literal branches, no catch-all, no
    /// copatterns.
    pub fn check_lazy_match(mut self) -> Case<C> {
        self.lazy_match = self.lazy_match
            && self.catchall_branch.is_none()
            && self.con_branches.len() <= 1
            && self.lit_branches.is_empty()
            && !self.proj_patterns;
        self
    }

    /// Build from an unsorted list of constructor branches, establishing the
    /// sorted invariant. Duplicate keys are merged with `f`.
    pub fn from_con_branches(
        mut bs: Vec<(QNameId, WithArity<C>)>,
        mut f: impl FnMut(C, C) -> C,
    ) -> Box<[(QNameId, WithArity<C>)]> {
        bs.sort_by_key(|(k, _)| *k);
        let mut out: Vec<(QNameId, WithArity<C>)> = Vec::with_capacity(bs.len());
        for (k, v) in bs {
            match out.pop() {
                Some((k0, v0)) if k0 == k => out.push((k, v0.merge(v, &mut f))),
                Some(prev) => {
                    out.push(prev);
                    out.push((k, v));
                }
                None => out.push((k, v)),
            }
        }
        out.into_boxed_slice()
    }

    /// Build from an unsorted list of literal branches.
    pub fn from_lit_branches(
        mut bs: Vec<(LitId, C)>,
        mut f: impl FnMut(C, C) -> C,
    ) -> Box<[(LitId, C)]> {
        bs.sort_by_key(|(k, _)| *k);
        let mut out: Vec<(LitId, C)> = Vec::with_capacity(bs.len());
        for (k, v) in bs {
            match out.pop() {
                Some((k0, v0)) if k0 == k => out.push((k, f(v0, v))),
                Some(prev) => {
                    out.push(prev);
                    out.push((k, v));
                }
                None => out.push((k, v)),
            }
        }
        out.into_boxed_slice()
    }

    /// The `Semigroup` instance: merge two case trees.
    ///
    /// This is how the clause compiler builds a tree — it unions the
    /// single-branch trees produced by [`Case::con_case`] and friends. The
    /// three asymmetries are upstream's:
    ///
    /// * `projPatterns` is `||`, so that `projCase c x <> mempty` keeps it;
    /// * `fallThrough` is `&&` where both are present, `Nothing` elsewhere
    ///   losing to the other side;
    /// * two `etaBranch`es cannot be merged and are `__IMPOSSIBLE__`.
    #[track_caller]
    pub fn union(self, other: Case<C>, f: &mut impl FnMut(C, C) -> C) -> Case<C> {
        let mut cons: Vec<(QNameId, WithArity<C>)> = Vec::new();
        cons.extend(self.con_branches);
        cons.extend(other.con_branches);
        let mut lits: Vec<(LitId, C)> = Vec::new();
        lits.extend(self.lit_branches);
        lits.extend(other.lit_branches);

        let eta = match (self.eta_branch, other.eta_branch) {
            (None, b) | (b, None) => b,
            (Some(_), Some(_)) => {
                panic!("two eta branches in one case tree: __IMPOSSIBLE__")
            }
        };
        let catchall = match (self.catchall_branch, other.catchall_branch) {
            (None, b) | (b, None) => b,
            (Some(a), Some(b)) => Some(Box::new(f(*a, *b))),
        };
        let fall_through = match (self.fall_through, other.fall_through) {
            // Upstream: `combine Nothing b' = b; combine b Nothing = b`.
            // Both of those return the *left* argument, so a `Nothing` on
            // either side yields the left one.  With `Nothing` on the left
            // that is `Nothing`; with `Nothing` on the right it is the left
            // `Just`.
            (a, None) => a,
            (None, _) => None,
            (Some(a), Some(b)) => Some(a && b),
        };

        Case {
            proj_patterns: self.proj_patterns || other.proj_patterns,
            con_branches: Case::from_con_branches(cons, &mut *f),
            eta_branch: eta,
            lit_branches: Case::from_lit_branches(lits, &mut *f),
            catchall_branch: catchall,
            fall_through,
            lazy_match: self.lazy_match && other.lazy_match,
        }
        .check_lazy_match()
    }

    /// `fmap`.
    pub fn map<D>(self, f: &mut impl FnMut(C) -> D) -> Case<D> {
        Case {
            proj_patterns: self.proj_patterns,
            con_branches: self
                .con_branches
                .into_vec()
                .into_iter()
                .map(|(k, v)| (k, v.map(&mut *f)))
                .collect(),
            eta_branch: self.eta_branch.map(|b| Box::new((b.0, b.1.map(&mut *f)))),
            lit_branches: self
                .lit_branches
                .into_vec()
                .into_iter()
                .map(|(k, v)| (k, f(v)))
                .collect(),
            catchall_branch: self.catchall_branch.map(|c| Box::new(f(*c))),
            fall_through: self.fall_through,
            lazy_match: self.lazy_match,
        }
    }

    /// `foldMap`: every subtree, in the order `Foldable` visits them
    /// upstream (constructor branches, eta, literals, catch-all).
    pub fn for_each(&self, f: &mut impl FnMut(&C)) {
        for (_, v) in self.con_branches.iter() {
            f(&v.content);
        }
        if let Some(b) = &self.eta_branch {
            f(&b.1.content);
        }
        for (_, v) in self.lit_branches.iter() {
            f(v);
        }
        if let Some(c) = &self.catchall_branch {
            f(c);
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The tree                                                                   */
/* -------------------------------------------------------------------------- */

/// `CompiledClauses' a`: a case tree with bodies.
///
/// `CompiledClauses` (no parameter) is the instantiation at [`TermId`] that
/// upstream spells `CompiledClauses' Term`; the default type parameter gives
/// both names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompiledClauses<A = TermId> {
    /// `Case n bs`: match on the `n`-th argument, counting from zero, with
    /// `bs` as the branches. When that argument is a projection there are only
    /// `con_branches`, all of arity 0.
    Case(Arg<u32>, Box<Case<CompiledClauses<A>>>),
    /// `Done_`; see [`CCDone`]. Upstream exposes a `Done` pattern synonym
    /// that flattens the record, which Rust does not need.
    Done(CCDone<A>),
    /// An absurd case. The free variables are recorded so that strict
    /// backends can still build the right number of lambdas (issue #4280).
    Fail(Box<[Arg<Symbol>]>),
}

/// `CCDone no mr xs b`: the data in a `Done` leaf.
///
/// The body `b` is valid in a context of the `xs`, which carry hiding and name
/// suggestions for the free variables. They are needed to build lambdas on the
/// right-hand side for partial applications that can still reduce. `no` is the
/// number of the original `Clause` this leaf came from, and `mr` says whether
/// the body calls any of the mutually recursive functions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CCDone<A = TermId> {
    /// `ccClauseNumber`.
    pub clause_number: ClauseNumber,
    /// `ccClauseRecursive`.
    pub clause_recursive: ClauseRecursive,
    /// `ccBoundVars`.
    pub bound_vars: Box<[Arg<Symbol>]>,
    /// `ccBody`.
    pub body: A,
}

impl<A> CCDone<A> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> CCDone<B> {
        CCDone {
            clause_number: self.clause_number,
            clause_recursive: self.clause_recursive,
            bound_vars: self.bound_vars,
            body: f(self.body),
        }
    }
}

impl<A> CompiledClauses<A> {
    /// `Done no mr xs b`: upstream's pattern synonym, as a constructor.
    pub fn done(
        clause_number: ClauseNumber,
        clause_recursive: ClauseRecursive,
        bound_vars: Box<[Arg<Symbol>]>,
        body: A,
    ) -> CompiledClauses<A> {
        CompiledClauses::Done(CCDone {
            clause_number,
            clause_recursive,
            bound_vars,
            body,
        })
    }

    /// `hasCatchall`: does the tree have a catch-all branch anywhere?
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream is `getAny . loop` and stops early because `Any`'s `<>` is
    /// lazy. The early exit is explicit here.
    pub fn has_catchall(&self) -> bool {
        match self {
            CompiledClauses::Fail(_) | CompiledClauses::Done(_) => false,
            CompiledClauses::Case(_, br) => {
                if br.catchall_branch.is_some() {
                    return true;
                }
                let mut found = false;
                br.for_each(&mut |c| found = found || c.has_catchall());
                found
            }
        }
    }

    /// `hasProjectionPatterns`: does the tree split on a projection anywhere?
    pub fn has_projection_patterns(&self) -> bool {
        match self {
            CompiledClauses::Fail(_) | CompiledClauses::Done(_) => false,
            CompiledClauses::Case(_, br) => {
                if br.proj_patterns {
                    return true;
                }
                let mut found = false;
                br.for_each(&mut |c| found = found || c.has_projection_patterns());
                found
            }
        }
    }

    /// `fmap`: map over the bodies.
    pub fn map_body<B>(self, f: &mut impl FnMut(A) -> B) -> CompiledClauses<B> {
        match self {
            CompiledClauses::Case(n, bs) => {
                CompiledClauses::Case(n, Box::new(bs.map(&mut |c| c.map_body(&mut *f))))
            }
            CompiledClauses::Done(d) => CompiledClauses::Done(d.map(&mut *f)),
            CompiledClauses::Fail(xs) => CompiledClauses::Fail(xs),
        }
    }

    /// `foldMap` over the `Done` leaves.
    pub fn for_each_done(&self, f: &mut impl FnMut(&CCDone<A>)) {
        match self {
            CompiledClauses::Fail(_) => {}
            CompiledClauses::Done(d) => f(d),
            CompiledClauses::Case(_, bs) => bs.for_each(&mut |c| c.for_each_done(&mut *f)),
        }
    }
}

/// `class MapDone f`: rewrite every `Done` leaf, keeping the tree shape.
///
/// The clause compiler and the projection-likeness analysis use this to
/// renumber clauses and to adjust bound-variable lists without rebuilding the
/// tree.
pub trait MapDone<A, B> {
    type Output;
    fn map_done(self, f: &mut impl FnMut(CCDone<A>) -> CCDone<B>) -> Self::Output;
}

impl<A, B> MapDone<A, B> for CompiledClauses<A> {
    type Output = CompiledClauses<B>;

    fn map_done(self, f: &mut impl FnMut(CCDone<A>) -> CCDone<B>) -> CompiledClauses<B> {
        match self {
            CompiledClauses::Case(n, bs) => {
                CompiledClauses::Case(n, Box::new(bs.map(&mut |c| c.map_done(&mut *f))))
            }
            CompiledClauses::Done(d) => CompiledClauses::Done(f(d)),
            CompiledClauses::Fail(xs) => CompiledClauses::Fail(xs),
        }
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

    fn lit(n: u32) -> LitId {
        LitId(n)
    }

    /// A leaf carrying a `u32` body, so that the tree algebra can be tested
    /// without an arena.
    fn leaf(n: u32) -> CompiledClauses<u32> {
        CompiledClauses::done(n, ClauseRecursive::MaybeRecursive, Box::new([]), n)
    }

    #[test]
    fn empty_is_null_and_lazy() {
        let c: Case<u32> = Case::empty();
        assert!(c.is_null());
        assert!(c.lazy_match, "the unit of the `&&` that union folds");
        assert_eq!(c.fall_through, None);
        assert!(!c.proj_patterns);
    }

    #[test]
    fn smart_constructors_match_upstream() {
        let c = Case::lit_case(lit(1), 7u32);
        assert!(!c.is_null());
        assert_eq!(c.fall_through, Some(false));
        assert!(!c.lazy_match);
        assert_eq!(c.lit_branch(lit(1)), Some(&7));
        assert_eq!(c.lit_branch(lit(2)), None);

        let c = Case::con_case(q(3), true, WithArity::new(2, 7u32));
        assert_eq!(c.fall_through, Some(true));
        assert_eq!(c.con_branch(q(3)).map(|w| w.arity), Some(2));
        assert!(!c.proj_patterns);

        let c = Case::proj_case(q(3), 7u32);
        assert!(c.proj_patterns, "copattern position");
        assert_eq!(
            c.con_branch(q(3)).map(|w| w.arity),
            Some(0),
            "projections have arity 0"
        );

        let c = Case::catchall(7u32);
        assert_eq!(c.fall_through, Some(true));
        assert!(c.catchall_branch.is_some());
        assert!(!c.is_null());

        let c = Case::eta_case(ConHeadId(0), WithArity::new(1, 7u32));
        assert!(c.eta_branch.is_some());
        assert_eq!(c.fall_through, Some(false));
        assert!(
            c.lazy_match,
            "etaCase is the one constructor that starts out lazy"
        );
    }

    /// The `lazyMatch` invariant: a single inductive case, no literal
    /// branches, no catch-all, no copatterns.
    #[test]
    fn check_lazy_match_enforces_its_requirements() {
        let lazy = |c: Case<u32>| c.check_lazy_match().lazy_match;

        // Eta alone: fine.
        assert!(lazy(Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32))));
        // A catch-all kills it.
        let mut c = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        c.catchall_branch = Some(Box::new(2));
        assert!(!lazy(c));
        // So does a literal branch.
        let mut c = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        c.lit_branches = Box::new([(lit(0), 2)]);
        assert!(!lazy(c));
        // So do copatterns.
        let mut c = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        c.proj_patterns = true;
        assert!(!lazy(c));
        // Two constructor branches: not a single case.
        let mut c = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        c.con_branches = Box::new([(q(0), WithArity::new(0, 2)), (q(1), WithArity::new(0, 3))]);
        assert!(!lazy(c));
        // One constructor branch: still fine.
        let mut c = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        c.con_branches = Box::new([(q(0), WithArity::new(0, 2))]);
        assert!(lazy(c));
        // `check_lazy_match` never *sets* the flag.
        assert!(!lazy(Case::lit_case(lit(0), 1u32)));
    }

    #[test]
    fn union_is_a_monoid_with_empty() {
        let mut add = |a: u32, b: u32| a + b;
        let c = Case::con_case(q(1), true, WithArity::new(2, 10u32));

        // `mempty` is a two-sided unit for the branch tables.
        let l = Case::empty().union(c.clone(), &mut add);
        let r = c.clone().union(Case::empty(), &mut add);
        assert_eq!(l.con_branch(q(1)).map(|w| w.content), Some(10));
        assert_eq!(r.con_branch(q(1)).map(|w| w.content), Some(10));

        // Distinct keys accumulate, and stay sorted.
        let d = Case::con_case(q(0), true, WithArity::new(1, 20u32));
        let u = c.clone().union(d, &mut add);
        assert_eq!(
            u.con_branches.iter().map(|(k, _)| k.0).collect::<Vec<_>>(),
            vec![0, 1],
            "sorted by key, whatever order they were merged in"
        );
        // Two branches, so no longer a lazy match.
        assert!(!u.lazy_match);

        // The same key merges the subtrees.
        let c2 = Case::con_case(q(1), true, WithArity::new(2, 5u32));
        let u = c.clone().union(c2, &mut add);
        assert_eq!(u.con_branches.len(), 1);
        assert_eq!(u.con_branch(q(1)).map(|w| w.content), Some(15));

        // Literal branches likewise.
        let a = Case::lit_case(lit(1), 1u32);
        let b = Case::lit_case(lit(1), 2u32);
        let u = a.union(b, &mut add);
        assert_eq!(u.lit_branches.len(), 1);
        assert_eq!(u.lit_branch(lit(1)), Some(&3));

        // Catch-alls merge.
        let u = Case::catchall(1u32).union(Case::catchall(2u32), &mut add);
        assert_eq!(u.catchall_branch.as_deref(), Some(&3));
    }

    /// `projCase c x <> mempty` must keep `projPatterns` — that is the whole
    /// reason upstream uses `||` and not the left operand.
    #[test]
    fn union_preserves_proj_patterns_in_both_directions() {
        let mut add = |a: u32, b: u32| a + b;
        let p = Case::proj_case(q(1), 1u32);
        assert!(p.clone().union(Case::empty(), &mut add).proj_patterns);
        assert!(Case::empty().union(p, &mut add).proj_patterns);
    }

    /// `fallThrough` combination is `&&` where both sides have one, and
    /// otherwise returns the *left* operand — so a `None` on the left wins
    /// and a `None` on the right loses.
    #[test]
    fn union_fall_through_is_upstreams_asymmetric_combine() {
        let mut add = |a: u32, b: u32| a + b;
        let with = |ft: Option<bool>| {
            let mut c: Case<u32> = Case::empty();
            c.fall_through = ft;
            c
        };
        let mut ft =
            |a: Option<bool>, b: Option<bool>| with(a).union(with(b), &mut add).fall_through;
        assert_eq!(ft(Some(true), Some(true)), Some(true));
        assert_eq!(ft(Some(true), Some(false)), Some(false));
        assert_eq!(ft(Some(false), Some(true)), Some(false));
        assert_eq!(ft(Some(true), None), Some(true));
        assert_eq!(ft(None, Some(true)), None);
        assert_eq!(ft(None, None), None);
    }

    #[test]
    #[should_panic(expected = "two eta branches")]
    fn two_eta_branches_are_impossible() {
        let mut add = |a: u32, b: u32| a + b;
        let a = Case::eta_case(ConHeadId(0), WithArity::new(1, 1u32));
        let b = Case::eta_case(ConHeadId(1), WithArity::new(1, 2u32));
        let _ = a.union(b, &mut add);
    }

    #[test]
    #[should_panic(expected = "different arities")]
    fn mismatched_arities_are_impossible() {
        let a = WithArity::new(1, 1u32);
        let b = WithArity::new(2, 2u32);
        let _ = a.merge(b, |x, y| x + y);
    }

    /* -- The tree -------------------------------------------------------- */

    fn tree() -> CompiledClauses<u32> {
        // case 0 of { c0 -> case 1 of { c0 -> done 1 ; _ -> done 2 }
        //           ; c1 -> done 3 }
        let inner = Case::con_case(q(0), true, WithArity::new(0, leaf(1)))
            .union(Case::catchall(leaf(2)), &mut |a, _| a);
        let inner = CompiledClauses::Case(Arg::new(Default::default(), 1), Box::new(inner));
        let outer = Case::con_case(q(0), true, WithArity::new(0, inner)).union(
            Case::con_case(q(1), true, WithArity::new(0, leaf(3))),
            &mut |a, _| a,
        );
        CompiledClauses::Case(Arg::new(Default::default(), 0), Box::new(outer))
    }

    #[test]
    fn has_catchall_looks_through_the_whole_tree() {
        assert!(tree().has_catchall());
        assert!(!leaf(0).has_catchall());
        assert!(!CompiledClauses::<u32>::Fail(Box::new([])).has_catchall());
        // A tree with no catch-all anywhere.
        let t = CompiledClauses::Case(
            Arg::new(Default::default(), 0),
            Box::new(Case::con_case(q(0), true, WithArity::new(0, leaf(1)))),
        );
        assert!(!t.has_catchall());
    }

    #[test]
    fn has_projection_patterns_looks_through_the_whole_tree() {
        assert!(!tree().has_projection_patterns());
        let t = CompiledClauses::Case(
            Arg::new(Default::default(), 0),
            Box::new(Case::proj_case(q(0), leaf(1))),
        );
        assert!(t.has_projection_patterns());
        // Nested, so the recursion has to find it.
        let t = CompiledClauses::Case(
            Arg::new(Default::default(), 0),
            Box::new(Case::con_case(q(0), true, WithArity::new(0, t))),
        );
        assert!(t.has_projection_patterns());
        assert!(!leaf(0).has_projection_patterns());
    }

    #[test]
    fn for_each_done_visits_every_leaf() {
        let mut ns = Vec::new();
        tree().for_each_done(&mut |d| ns.push(d.clause_number));
        ns.sort();
        assert_eq!(ns, vec![1, 2, 3]);
    }

    #[test]
    fn map_body_and_map_done_keep_the_shape() {
        let t = tree().map_body(&mut |a| a * 10);
        let mut bodies = Vec::new();
        t.for_each_done(&mut |d| bodies.push(d.body));
        bodies.sort();
        assert_eq!(bodies, vec![10, 20, 30]);
        // The tree shape and the branch keys survive.
        assert!(t.has_catchall());

        let t = tree().map_done(&mut |d| CCDone {
            clause_number: d.clause_number + 100,
            ..d
        });
        let mut ns = Vec::new();
        t.for_each_done(&mut |d| ns.push(d.clause_number));
        ns.sort();
        assert_eq!(ns, vec![101, 102, 103]);
    }

    #[test]
    fn branch_tables_stay_sorted_when_built_out_of_order() {
        let bs: Box<[(QNameId, WithArity<u32>)]> = Case::from_con_branches(
            vec![
                (q(5), WithArity::new(0, 1u32)),
                (q(1), WithArity::new(0, 2)),
                (q(5), WithArity::new(0, 3)),
                (q(3), WithArity::new(0, 4)),
            ],
            |a, b| a + b,
        );
        assert_eq!(
            bs.iter().map(|(k, v)| (k.0, v.content)).collect::<Vec<_>>(),
            vec![(1, 2), (3, 4), (5, 4)],
            "sorted, with the duplicate key merged"
        );

        let ls: Box<[(LitId, u32)]> =
            Case::from_lit_branches(vec![(lit(2), 1u32), (lit(0), 2), (lit(2), 3)], |a, b| a + b);
        assert_eq!(
            ls.iter().map(|(k, v)| (k.0, *v)).collect::<Vec<_>>(),
            vec![(0, 2), (2, 4)]
        );
    }
}

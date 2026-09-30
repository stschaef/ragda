//! Mirrors `Agda.TypeChecking.CompiledClause`: case trees.
//!
//! After coverage checking, pattern matching is translated to a case tree — a
//! tree of successive case splits on one variable at a time. This is what
//! `reduce` actually walks; the clause list is kept only for printing,
//! termination checking and re-compilation.
//!
//! This header used to say "**types only**", with the compiler deferred to a
//! later wave. It is no longer true and has not been for a while: the data,
//! its invariants and its `Semigroup`/`Monoid`/`Null` algebra are here, and so
//! are `Agda.TypeChecking.CompiledClause.Compile`'s `compileClauses` /
//! `compile` / `splitOn` / `expandCatchAlls` and the half of
//! `Agda.TypeChecking.RecordPatterns`' `translateCompiledClauses` that turns a
//! single-constructor split at an eta record into a
//! [`Case::eta_branch`] — see `translate_compiled_clauses` for what of that
//! module is *not* here. `compileWithSplitTree` is still not (see
//! [`compile_clauses`]).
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

use crate::monad::base::{DepthErrorData, TCErr, TCM};
use crate::monad::state::{CCId, DefId, Defn, DefnPatch};
use crate::monad::Tc;
use crate::substitute::{apply_subst_term, cons_s, lift_s, raise_s};
use crate::syntax_internal::{
    Clause, ClauseRecursive, ConHeadId, DeBruijnPattern, Elim, LitId, Pattern, QNameId, TermId,
    Tier, Type,
};
use agda_syntax::common::{Arg, ConOrigin, NamedArg};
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
/* The compiler: Agda.TypeChecking.CompiledClauses.Compile                    */
/* -------------------------------------------------------------------------- */

/// `Cl`: a clause reduced to what the case-tree compiler needs.
///
/// Upstream's `Cl` holds `[Arg Pattern]` — that is, patterns whose variables
/// have been *unnumbered* (`unnumberPatVars`), because the compiler relies on
/// the canonical correspondence between pattern-variable position and de
/// Bruijn index rather than on the stored indices:
///
/// > pattern variables, read left to right, are de Bruijn `n-1` down to `0`
///
/// which is also the convention [`crate::reduce`]'s `Done` case assumes when
/// it builds `parallelS (reverse args)`.  The two must agree and this is the
/// only place either is written down.
#[derive(Clone, Debug)]
pub struct Cl {
    pub pats: Vec<Arg<Pattern<Symbol>>>,
    /// `Nothing` for an absurd clause.
    pub body: Option<TermId>,
}

/// `compileClauses mt cs`.
///
/// `mt` is upstream's `Maybe (QName, Type)`: `Some` for a real function
/// definition, whose clauses have to be **coverage-checked** before they are
/// compiled, and `None` for the callers that only want a case tree out of a
/// clause list (`reduce`'s tests, `monad::builtin`'s).  Upstream's
/// `compileClauses` makes exactly the same distinction and for the same
/// reason.
///
/// # The coverage verdict
///
/// [`crate::coverage::coverage_check`] returns a three-way
/// [`Coverage`](crate::coverage::Coverage), and only one of the three
/// licenses acceptance.  The ladder here is the one
/// [`rules::decl::check_positivity`](crate::rules::decl) uses for positivity,
/// constructor for constructor:
///
/// * [`Coverage::Covered`](crate::coverage::Coverage::Covered) — proceed.
/// * [`Coverage::Incomplete`](crate::coverage::Coverage::Incomplete) — the
///   clauses genuinely leave a case out.  Upstream's `CoverageIssue` is a
///   `Warning`, but it is in `errorWarnings`, so `agda` exits 42 and the
///   golden carries `error: [CoverageIssue]`; `agda-tc` has no fatal-warning
///   channel, so it is raised as [`TypeError::CoverageIssue`] — same verdict,
///   same tag.
/// * [`Coverage::CannotDecide`](crate::coverage::Coverage::CannotDecide) —
///   the analysis did not finish.  [`TCErr::NotImplemented`], exit 86.
///   **Never** a pass: "we could not check it" is not "it is fine".
///
/// The verdict is read through
/// [`CoverResult::verdict`](crate::coverage::CoverResult::verdict) — which is
/// what `coverage_check` returns — and never by inspecting `missing()`
/// directly.  `CoverResult::give_up` deliberately writes to *both* private
/// lists so that even a caller who did inspect `missing()` would be told "not
/// complete"; this one does not have to rely on that.
///
/// # Deviation from the Haskell original: no `compileWithSplitTree`
///
/// Upstream drives the compilation from the coverage checker's `SplitTree`
/// when it has one and falls back to left-to-right `nextSplit` when it does
/// not.  The split tree is *not* threaded through here: it is an ordering
/// hint, the fallback `nextSplit` path is upstream's own code for the
/// `Nothing` case, and building a tree-driven compiler wrong would
/// *miscompile* (a wrong case tree is a wrong reduction) rather than
/// misreport.  The coverage verdict — which is the soundness-relevant half —
/// is consumed; the tree is dropped with the [`CoverResult`] and
/// `funSplitTree` stays `None`, as it already did.
///
/// [`CoverResult`]: crate::coverage::CoverResult
/// [`TypeError::CoverageIssue`]: crate::monad::base::TypeError::CoverageIssue
///
/// The result is *not* stored; see [`compile_definition`].
pub fn compile_clauses(
    tc: &mut Tc<'_>,
    mt: Option<(QNameId, Type)>,
    clauses: &[Clause],
) -> TCM<CompiledClauses> {
    let user_defined = mt.is_some();
    if let Some((f, t)) = mt {
        coverage_verdict(tc, f, t, clauses)?;
    }
    let mut cls = Vec::with_capacity(clauses.len());
    for c in clauses {
        // `unBruijn`: `applySubst (renamingR (clausePerm c)) (clauseBody c)`.
        // The body is scoped over the clause telescope, but a `Done` leaf binds
        // one value per pattern *slot*, dot patterns included and in pattern
        // order.  Without the renaming, a dot pattern in front of a variable
        // shifts every index after it: `f x (c {.n} m) = x` read the forced
        // `n` as `x`, and `f zero (c zero) ≡ 2` was accepted.
        let body = match c.body {
            None => None,
            Some(b) => {
                let Some(perm) = crate::coverage::split::db_pat_perm(&c.named_pats) else {
                    return Err(TCErr::NotImplemented(
                        "a clause whose pattern variables do not form a permutation \
                         (CompiledClause/Compile.hs unBruijn's clausePerm)",
                    ));
                };
                // In the body's own tier: a persistent body stays persistent (the
                // catch-all expansion below builds persistent terms over it).
                let tier = Tier::of(b.raw());
                let rho = crate::telescope::renaming_r(&mut tc.st.terms, tier, &perm);
                Some(apply_subst_term(&mut tc.st.terms, tier, rho, b))
            }
        };
        cls.push(Cl {
            pats: c
                .named_pats
                .iter()
                .map(|p| Arg::new(p.info.clone(), unnumber(&p.thing.thing)))
                .collect(),
            body,
        });
    }
    let mut cc = compile(tc, &cls, 0)?;
    // `translate <- ...`: upstream runs the record-pattern translation in the
    // `Just (q, t)` arm of `compileClauses` only.  The `Nothing` arm is
    // `Primitive.hs`'s generated clauses and the reducer's hand-built
    // fixtures, whose "record" types are dummies with no `Defn` behind them.
    if user_defined {
        translate_compiled_clauses(tc, &mut cc, 0)?;
    }
    Ok(cc)
}

/* -------------------------------------------------------------------------- */
/* Agda.TypeChecking.RecordPatterns: translateCompiledClauses                 */
/* -------------------------------------------------------------------------- */

/// `translateCompiledClauses`' `loop`/`loops`: replace a single-constructor
/// split **at an eta record** by an [`Case::eta_branch`].
///
/// Upstream, in `RecordPatterns.hs`:
///
/// ```haskell
/// (conMap, eta) <- do
///   let noEtaCase = (, Nothing) <$> (traverse . traverse) loop conMap
///       yesEtaCase b ch = (Map.empty,) . Just . (ch,) <$> traverse loop b
///   case Map.toList conMap of
///     _ | Just (ch, b) <- eta -> yesEtaCase b ch
///     [(c, b)] | not comatch ->
///       getConstructorInfo' c >>= \case
///         Just (RecordCon pm YesEta _ar fs) -> yesEtaCase b $
///           ConHead c (IsRecord pm) Inductive (map argFromDom fs)
///         _ -> noEtaCase
///     _ -> noEtaCase
/// ```
///
/// # Why this exists at all
///
/// A case tree that splits on a record constructor can only fire when the
/// scrutinee is literally a `Con` application.  A *neutral* scrutinee — a
/// variable of the record type — never becomes one, so `f p` is stuck and
/// `f p ≡ one p` is refused where `agda` accepts it.  At a record with
/// eta-equality every value **is** a constructor application definitionally,
/// so the branch may be taken unconditionally and the fields read off with
/// the projections; that is what [`Case::eta_branch`] means and what
/// [`crate::reduce`]'s `split_value` already does with one.  Before this
/// translation ran, nothing in the port ever built one.
///
/// # The soundness direction, and the three guards
///
/// Taking this branch turns a *stuck* reduction into a successful one, so it
/// turns rejections into acceptances — the dangerous direction.  It is sound
/// exactly when the record really has eta, and the guards are:
///
/// * `eta_equality` must be `Specified(true)` or `Inferred(true)`.  A
///   `no-eta-equality` record is `Specified(false)`, a coinductive one is
///   `Inferred(false)` (`rules::record::record_eta`), and an unguarded
///   recursive one has been patched to `Inferred(false)` by
///   `rules::decl`'s `unguarded_record`.  None of the three eta-expands.
/// * the split must not be on copatterns (`proj_patterns`), where
///   `con_branches` holds *projections* and a `QNameId` there is not a
///   constructor at all.
/// * the branch arity must equal the record's field count, because
///   [`crate::reduce`]'s `eta_expand` produces one argument per field and
///   `splice` would otherwise take the wrong suffix.  Upstream has no such
///   test — its `ConP` arity is the field count by construction — so this is
///   a refusal where upstream cannot be wrong, and refusing only leaves the
///   tree stuck, which is what it was before.
///
/// `lit_branches` non-empty is refused for the same "cannot happen, and if it
/// did the [`Case::eta_branch`] invariant would be broken" reason.
///
/// # Deviation from the Haskell original
///
/// * **In place.** Upstream rebuilds the tree through `traverse`; this walks
///   it with `&mut`, which is the same bottom-up order with no reallocation
///   of the branch tables that do not change.
/// * **`recordExpressionsToCopatterns` is not ported.** That is the second
///   half of `translateCompiledClauses`: a `Done` leaf whose body is a record
///   *expression* `Con c ConORec es` becomes a copattern `Case`.  It is a
///   normal-form-size optimisation (`-- This prevents terms from blowing up
///   when reduced`) plus a termination-checker convenience, it only fires for
///   `CopatternMatching` eta records, and it changes no verdict.  Not doing
///   it costs reduction size, never acceptance.  The `Bool` upstream returns
///   alongside (`becameCopatternLHS`, which feeds `defCopatternLHS`) is
///   therefore always `False` here, which is what it already was.
/// * **`revisitRecordPatternTranslation` is not ported.**  `Rules/Decl.hs`
///   re-runs this translation over a whole mutual block when some record in
///   it turned out to have *inferred* eta after the functions were already
///   compiled (Agda #2308, #2197).  Not re-running leaves those functions
///   with a constructor branch where upstream has an eta branch — stuck
///   reduction, i.e. an over-rejection, the safe direction.
/// * **`isInlineFun`** gates only `recordExpressionsToCopatterns` upstream,
///   not this half, so it has nothing to gate here.
fn translate_compiled_clauses(
    tc: &mut Tc<'_>,
    cc: &mut CompiledClauses,
    depth: u32,
) -> TCM<()> {
    if depth > COMPILE_DEPTH_LIMIT {
        return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
            what: "record-pattern translation of a case tree",
            limit: COMPILE_DEPTH_LIMIT,
            call: tc.env.call.clone(),
        })));
    }
    let CompiledClauses::Case(_, bs) = cc else {
        return Ok(());
    };

    // `catchall <- traverse loop catchall; litMap <- traverse loop litMap`
    // and the `traverse loop` inside both `noEtaCase` and `yesEtaCase`:
    // every subtree is translated, whichever arm is taken.
    for (_, wa) in bs.con_branches.iter_mut() {
        translate_compiled_clauses(tc, &mut wa.content, depth + 1)?;
    }
    if let Some(e) = bs.eta_branch.as_mut() {
        translate_compiled_clauses(tc, &mut e.1.content, depth + 1)?;
    }
    for (_, c) in bs.lit_branches.iter_mut() {
        translate_compiled_clauses(tc, c, depth + 1)?;
    }
    if let Some(c) = bs.catchall_branch.as_mut() {
        translate_compiled_clauses(tc, c, depth + 1)?;
    }

    // `_ | Just (ch, b) <- eta -> yesEtaCase b ch`: already an eta match.
    if bs.eta_branch.is_some() {
        return Ok(());
    }
    // `[(c, b)] | not comatch` — and the two extra refusals documented above.
    if bs.proj_patterns || bs.con_branches.len() != 1 || !bs.lit_branches.is_empty() {
        return Ok(());
    }
    let c = bs.con_branches[0].0;
    let Some((ch, n_fields)) = eta_record_con_head(tc, c) else {
        return Ok(());
    };
    if bs.con_branches[0].1.arity as usize != n_fields {
        return Ok(());
    }

    // `(Map.empty, Just (ch, b))`.  `fallThrough`, `lazyMatch` and
    // `projPatterns` are carried over untouched, as upstream's `cs{..}`
    // record update does.
    let branches = std::mem::replace(&mut bs.con_branches, Box::new([]));
    let wa = branches.into_vec().pop().expect("checked len == 1").1;
    bs.eta_branch = Some(Box::new((ch, wa)));
    Ok(())
}

/// `getConstructorInfo' c` restricted to its `RecordCon _ YesEta _ fs` arm:
/// the record constructor's [`ConHeadId`] and its number of fields, or `None`
/// if `c` is not the constructor of a record that has eta-equality.
///
/// Upstream *builds* a fresh `ConHead c (IsRecord pm) Inductive fs`; here the
/// record's own `con_head` is returned instead, which is the same constructor
/// with the same field list (`rules::record` interns it from `field_names`)
/// and is already in the arena.  `Induction` is not forced to `Inductive`
/// because it cannot differ: a coinductive record never reaches `YesEta`.
fn eta_record_con_head(tc: &Tc<'_>, c: QNameId) -> Option<(ConHeadId, usize)> {
    use crate::monad::state::EtaEquality;
    let def = tc.st.def_id(c).and_then(|i| tc.st.definition(i))?;
    let Defn::Constructor(cd) = &def.the_def else {
        return None;
    };
    let data = cd.data_name;
    let rdef = tc.st.def_id(data).and_then(|i| tc.st.definition(i))?;
    let Defn::Record(rd) = &rdef.the_def else {
        return None;
    };
    if !matches!(
        rd.eta_equality,
        EtaEquality::Specified(true) | EtaEquality::Inferred(true)
    ) {
        return None;
    }
    // The field list the reducer will actually eta-expand with is the
    // `ConHead`'s, so its length — not `rd.fields`' — is what the arity has
    // to agree with.
    let n = tc.st.terms.con_head(rd.con_head).fields.len();
    Some((rd.con_head, n))
}

/// Run the coverage check and turn its verdict into a `TCM<()>`.
///
/// Split out of [`compile_clauses`] so that the three-armed ladder is one
/// readable block and so that the `Ok(())` arm is reachable from exactly one
/// `match` arm.
fn coverage_verdict(tc: &mut Tc<'_>, f: QNameId, t: Type, clauses: &[Clause]) -> TCM<()> {
    match crate::coverage::coverage_check(tc, f, t, clauses)? {
        crate::coverage::Coverage::Covered(_) => Ok(()),
        crate::coverage::Coverage::Incomplete(_) => crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::CoverageIssue(f),
        ),
        crate::coverage::Coverage::CannotDecide(_) => Err(TCErr::NotImplemented(
            "the coverage checker met a definition it cannot analyse \
             (TypeChecking/Coverage.hs); see the Incompleteness list",
        )),
    }
}

/// Report `CoverageIssue` if — and only if — the clauses are *known* to leave
/// a case out. Any other answer, including an error, is `Ok(())`.
///
/// # Currently unreachable, and deliberately kept
///
/// Its one caller was `rules/def.rs`'s termination guard, on the path where
/// the guard had decided to refuse.  `Agda.Termination.TermCheck` has since
/// been ported and the guard is gone: termination now runs from `mutualChecks`
/// *after* the block is in the signature, which is upstream's own order, so the
/// inversion described below cannot arise from that path any more.
///
/// This is left in place rather than deleted because the property it
/// establishes is not specific to the termination guard — **any** future check
/// that refuses a definition before `compile_definition` runs would re-create
/// the same inversion, and this is the tested answer to it.  Whoever adds one
/// should call this; whoever decides nobody will should delete it.  It is
/// `pub(crate)` and unused, so the compiler will keep asking.
///
/// # The inversion it answers: upstream reports coverage before termination
///
/// Upstream's order is per-definition coverage (`checkFunDef'` →
/// `compileClauses` → `coverageCheck`) and *then*, once the whole mutual
/// block is done, `mutualChecks` → `checkTermination_`.  So for a recursive
/// function that is also non-covering, `agda` reports `[CoverageIssue]`.
///
/// This port used to have no `Termination/TermCheck.hs`; `rules/def.rs` stood in for
/// it with `calls_an_incomplete_function`, which had to run *before* the
/// definition reached the signature and therefore before
/// [`compile_definition`].  Left alone, that inverts upstream's order and a
/// recursive non-covering definition is refused with exit 86 for the check
/// that did not run instead of exit 42 for the one that did.
///
/// So `rules/def.rs` called this on the path where it had already decided to
/// refuse, to give the check that *did* run the first word.  Three properties
/// make it safe:
///
/// * it is only reachable when the caller is about to return an error anyway,
///   so it can only change *which* rejection is reported, never whether there
///   is one;
/// * [`crate::coverage::coverage_check`] does not touch the signature and
///   does not use `f` — it is a function of the type and the clauses — so
///   running it on a definition that is not in the signature is exactly as
///   meaningful as running it on one that is;
/// * every answer other than `Incomplete` — `Covered`, `CannotDecide`, or a
///   `TCErr` raised inside the checker — falls through to the caller's own
///   refusal.  A checker that could not finish never gets to name the
///   verdict.
#[allow(dead_code)]
pub(crate) fn report_incomplete_coverage(
    tc: &mut Tc<'_>,
    f: QNameId,
    t: Type,
    clauses: &[Clause],
) -> TCM<()> {
    match crate::coverage::coverage_check(tc, f, t, clauses) {
        Ok(crate::coverage::Coverage::Incomplete(_)) => {
            crate::rules::type_error(tc, crate::monad::base::TypeError::CoverageIssue(f))
        }
        _ => Ok(()),
    }
}

/// Which of upstream's two `compileClauses` call shapes this is.
///
/// The distinction is upstream's `Maybe (QName, Type)`, hoisted to a name
/// because a bare `bool` at the call site says nothing and a caller that gets
/// it wrong skips a soundness check.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CoverageCheck {
    /// `compileClauses (Just (name, t)) cs` — `Rules/Def.hs`'s
    /// `checkFunDef'`, i.e. a function the *user* defined by clauses.  Its
    /// exhaustiveness is a real question, so [`crate::coverage`] answers it.
    Run,
    /// `compileClauses Nothing cs` — a clause list that was not written by a
    /// user and whose covering-ness is therefore not this pass's business:
    /// `Primitive.hs`'s built-in clauses, and the hand-built fixtures in
    /// `reduce`'s and `monad::builtin`'s tests, which exercise the *reducer*
    /// over signatures with dummy types that no coverage checker could read.
    ///
    /// Never reachable from source: [`crate::rules::def`] passes
    /// [`CoverageCheck::Run`].
    Skip,
}

/// Compile a function's clauses and install the tree in the signature.
///
/// Journals the `funCompiled` write through
/// [`TCState::patch_defn`](crate::monad::state::TCState::patch_defn), so a
/// rolled-back mutual block does not leave a definition pointing at a tree
/// compiled from clauses that no longer exist.
///
/// `cov` says whether the coverage check runs; see [`CoverageCheck`].  A
/// `Defn::Primitive` never coverage-checks whatever `cov` says, because
/// upstream does not route `Primitive.hs`'s generated clauses through
/// `compileClauses`' coverage half either.
pub fn compile_definition(
    tc: &mut Tc<'_>,
    d: DefId,
    cov: CoverageCheck,
) -> TCM<Option<CCId>> {
    let (clauses, mt): (Vec<Clause>, Option<(QNameId, Type)>) = match tc.st.definition(d) {
        Some(def) => match &def.the_def {
            Defn::Function(fd) => (
                fd.clauses.to_vec(),
                match cov {
                    CoverageCheck::Run => Some((def.name, def.ty.get())),
                    CoverageCheck::Skip => None,
                },
            ),
            Defn::Primitive(pd) => (pd.clauses.to_vec(), None),
            _ => return Ok(None),
        },
        None => return Ok(None),
    };
    if clauses.is_empty() {
        return Ok(None);
    }
    let cc = compile_clauses(tc, mt, &clauses)?;
    let id = tc.st.add_cc(cc);
    tc.st.patch_defn(d, DefnPatch::FunCompiled(Some(id)));
    Ok(Some(id))
}

/// How deep the compiler may recurse.  The recursion is on the *pattern*
/// structure of the clauses, which is bounded by the source text, but §6.1
/// item 3 wants an error rather than a SIGSEGV for every recursion whose depth
/// a user can choose.
const COMPILE_DEPTH_LIMIT: u32 = 1000;

/// `compile`.
fn compile(tc: &mut Tc<'_>, cs: &[Cl], depth: u32) -> TCM<CompiledClauses> {
    if depth > COMPILE_DEPTH_LIMIT {
        return Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
            what: "clause compilation",
            limit: COMPILE_DEPTH_LIMIT,
            call: tc.env.call.clone(),
        })));
    }
    match next_split(cs) {
        Some((is_rec, n)) => {
            let branches = split_on(tc, is_rec, n.thing as usize, cs)?;
            let mut err = None;
            let compiled = branches.map(&mut |group: Vec<Cl>| match compile(tc, &group, depth + 1) {
                Ok(t) => t,
                Err(e) => {
                    err = Some(e);
                    CompiledClauses::Fail(Box::new([]))
                }
            });
            match err {
                Some(e) => Err(e),
                None => Ok(CompiledClauses::Case(n, Box::new(compiled))),
            }
        }
        None => {
            // It is possible to get more than one clause here, because
            // `expand_catchalls` duplicates them.
            let Some(first) = cs.first() else {
                return Ok(CompiledClauses::Fail(Box::new([])));
            };
            let bound: Box<[Arg<Symbol>]> = first
                .pats
                .iter()
                .map(|p| Arg::new(p.info.clone(), pattern_name(&p.thing)))
                .collect();
            Ok(match cs.iter().find_map(|c| c.body) {
                Some(t) => CompiledClauses::done(0, ClauseRecursive::MaybeRecursive, bound, t),
                None => CompiledClauses::Fail(bound),
            })
        }
    }
}

/// `nextSplit`: which argument to split on next.
///
/// Upstream's rule, in two passes:
///
/// 1. the first position of the *first* clause that does a non-lazy match;
/// 2. failing that, the first position that is a lazy (record) match on which
///    *all* clauses agree — the `single`/`isRecP` case, which needs no
///    catch-all expansion because there is only one constructor.
///
/// Returning `None` means every remaining pattern is a variable, so the
/// clauses are done.
fn next_split(cs: &[Cl]) -> Option<(bool, Arg<u32>)> {
    let first = cs.first()?;
    // Pass 1: a proper, non-lazy match.
    for (i, p) in first.pats.iter().enumerate() {
        if is_proper_match(&p.thing) && !is_lazy_con(&p.thing) {
            return Some((false, Arg::new(p.info.clone(), i as u32)));
        }
    }
    // Pass 2: a lazy match all clauses agree on.
    for (i, p) in first.pats.iter().enumerate() {
        let Pattern::ConP(c, _, _) = &p.thing else {
            continue;
        };
        let agree = cs.iter().all(|cl| match cl.pats.get(i).map(|q| &q.thing) {
            Some(Pattern::ConP(c2, _, _)) => c2 == c,
            _ => false,
        });
        if agree {
            return Some((true, Arg::new(p.info.clone(), i as u32)));
        }
    }
    None
}

fn is_proper_match(p: &Pattern<Symbol>) -> bool {
    matches!(
        p,
        Pattern::ConP(..) | Pattern::LitP(..) | Pattern::ProjP(..) | Pattern::DefP(..)
    )
}

fn is_lazy_con(p: &Pattern<Symbol>) -> bool {
    matches!(p, Pattern::ConP(_, ci, _) if ci.lazy)
}

/// `splitOn`.
fn split_on(tc: &mut Tc<'_>, single: bool, n: usize, cs: &[Cl]) -> TCM<Case<Vec<Cl>>> {
    let expanded = expand_catchalls(tc, single, n, cs)?;
    // `mconcat` is `foldr (<>) mempty`: `c1 <> (c2 <> (… <> mempty))`.
    //
    // **The fold direction is observable**, because `<>` on `fallThrough` is
    // left-biased (`combine Nothing b' = b` returns the *left* `Nothing`).  A
    // left fold from `mempty` put `mempty`'s `Nothing` on the left of every
    // merge and so erased every `fallThrough = Just True` a face pattern
    // contributed: a system such as
    //
    //     f φ i a (φ = i1) = a ; f φ i a (i = i0) = a
    //
    // was stuck on a neutral `φ` instead of falling through to its `(i = i0)`
    // clause, and `hfill` in `Cubical.Core.Primitives` failed its `hcomp`
    // side condition.  Folding from the right keeps `mempty` on the right,
    // where it is the identity, and keeps the clauses in order in every
    // merged branch.
    let mut acc: Case<Vec<Cl>> = Case::empty();
    for cl in expanded.into_iter().rev() {
        let one = split_c(&tc.st.terms, n, cl).map(&mut |c: Cl| vec![c]);
        acc = one.union(acc, &mut |mut a: Vec<Cl>, b: Vec<Cl>| {
            a.extend(b);
            a
        });
    }
    Ok(acc)
}

/// `splitC`: the single-clause case tree for a split at position `n`.
fn split_c(terms: &crate::syntax_internal::Terms, n: usize, cl: Cl) -> Case<Cl> {
    let Some(p) = cl.pats.get(n).cloned() else {
        return Case::catchall(cl);
    };
    let ps0: Vec<Arg<Pattern<Symbol>>> = cl.pats[..n].to_vec();
    let ps1: Vec<Arg<Pattern<Symbol>>> = cl.pats[n + 1..].to_vec();
    let without = || {
        let mut v = ps0.clone();
        v.extend(ps1.clone());
        v
    };
    match p.thing {
        Pattern::ProjP(_, d) => Case::proj_case(
            d,
            Cl {
                pats: without(),
                body: cl.body,
            },
        ),
        Pattern::ConP(c, ci, qs) => {
            let arity = qs.len() as u32;
            let mut pats = ps0.clone();
            pats.extend(
                qs.iter()
                    .map(|q| Arg::new(q.info.clone(), q.thing.thing.clone())),
            );
            pats.extend(ps1.clone());
            Case::con_case(
                terms.con_head(c).name,
                ci.fall_through,
                WithArity::new(
                    arity,
                    Cl {
                        pats,
                        body: cl.body,
                    },
                ),
            )
        }
        Pattern::DefP(_, q, qs) => {
            let arity = qs.len() as u32;
            let mut pats = ps0.clone();
            pats.extend(
                qs.iter()
                    .map(|r| Arg::new(r.info.clone(), r.thing.thing.clone())),
            );
            pats.extend(ps1.clone());
            Case::con_case(
                q,
                false,
                WithArity::new(
                    arity,
                    Cl {
                        pats,
                        body: cl.body,
                    },
                ),
            )
        }
        Pattern::LitP(_, l) => Case::lit_case(
            l,
            Cl {
                pats: without(),
                body: cl.body,
            },
        ),
        Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..) => Case::catchall(cl),
    }
}

/// `expandCatchAlls`: duplicate catch-all clauses into each concrete branch.
///
/// Upstream's worked example, which is also the first test:
///
/// ```text
///    true  y            true  y
///    x     false   ==>  true  false
///    false y            false false
///                       false y
/// ```
///
/// The subtle part is not the pattern rewriting, it is the *body*: the
/// catch-all's variable at position `n` becomes `c x1 .. xm`, so the body has
/// to be substituted under the `n'` pattern variables that are bound to its
/// right.  That is upstream's
///
/// ```haskell
/// substBody n' m v b = applySubst (liftS n' (v :# raiseS m)) b
/// ```
///
/// and getting `n'` wrong is invisible until a clause has both a catch-all and
/// a later argument that matches (#1650, #2168, #3628).
fn expand_catchalls(tc: &mut Tc<'_>, single: bool, n: usize, cs: &[Cl]) -> TCM<Vec<Cl>> {
    // Splitting on a single record constructor needs no catch-alls: there is
    // no other branch for them to be expanded into.
    if single || cs.iter().all(|c| is_catchall_nth(c, n)) {
        return Ok(cs.to_vec());
    }
    let mut out: Vec<Cl> = Vec::with_capacity(cs.len());
    for (i, c) in cs.iter().enumerate() {
        if is_catchall_nth(c, n) {
            // Expand into every distinct concrete pattern that appears at
            // position `n` in a *later* clause.
            let mut seen: Vec<PatKey> = Vec::new();
            for later in &cs[i + 1..] {
                let Some(q) = later.pats.get(n) else { continue };
                let Some(key) = pat_key(&q.thing) else {
                    continue;
                };
                if seen.contains(&key) {
                    continue;
                }
                seen.push(key);
                if let Some(e) = expand_one(tc, n, c, q)? {
                    out.push(e);
                }
            }
        }
        out.push(c.clone());
    }
    Ok(out)
}

/// The identity a catch-all expansion is deduplicated by.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum PatKey {
    Con(ConHeadId),
    Def(QNameId),
    Lit(LitId),
}

fn pat_key(p: &Pattern<Symbol>) -> Option<PatKey> {
    match p {
        Pattern::ConP(c, _, _) => Some(PatKey::Con(*c)),
        Pattern::DefP(_, q, _) => Some(PatKey::Def(*q)),
        Pattern::LitP(_, l) => Some(PatKey::Lit(*l)),
        _ => None,
    }
}

fn is_catchall_nth(c: &Cl, n: usize) -> bool {
    match c.pats.get(n).map(|p| &p.thing) {
        None => true,
        Some(Pattern::VarP(..)) | Some(Pattern::DotP(..)) | Some(Pattern::IApplyP(..)) => true,
        Some(_) => false,
    }
}

/// One catch-all expanded against one concrete pattern.
fn expand_one(
    tc: &mut Tc<'_>,
    n: usize,
    cl: &Cl,
    q: &Arg<Pattern<Symbol>>,
) -> TCM<Option<Cl>> {
    let ps0 = &cl.pats[..n];
    let ps1 = if n + 1 <= cl.pats.len() {
        &cl.pats[n + 1..]
    } else {
        &[][..]
    };
    // `n'` is the number of pattern variables bound to the *right* of the
    // position being expanded — those are de Bruijn 0 .. n'-1 and must be kept.
    let n_right: u32 = ps1.iter().map(|p| count_pattern_vars(&p.thing)).sum();
    let wild = agda_utils::intern("y");

    let (new_pat, replacement, m) = match &q.thing {
        Pattern::ConP(c, ci, qs) => {
            let m = qs.len() as u32;
            // The subpatterns become fresh variables ...
            let sub: Box<[NamedArg<Pattern<Symbol>>]> = qs
                .iter()
                .map(|r| {
                    Arg::new(
                        r.info.clone(),
                        agda_syntax::common::unnamed(Pattern::VarP(
                            crate::syntax_internal::PatternInfoId(0),
                            wild,
                        )),
                    )
                })
                .collect();
            // ... and the term that replaces the old variable is
            // `c (var (m-1)) .. (var 0)`.
            let mut args: Vec<Elim> = Vec::with_capacity(qs.len());
            for (k, r) in qs.iter().enumerate() {
                let info = tc.st.terms.intern_arg_info(r.info.clone());
                let v = tc
                    .st
                    .terms
                    .var(Tier::Persistent, m - 1 - k as u32, &[]);
                args.push(Elim::Apply(info, v));
            }
            let v = tc
                .st
                .terms
                .con(Tier::Persistent, *c, ConOrigin::ConOSystem, &args);
            (
                Pattern::ConP(*c, ci.clone(), sub),
                v,
                m,
            )
        }
        Pattern::LitP(i, l) => {
            let v = tc.st.terms.lit(Tier::Persistent, *l);
            (Pattern::LitP(*i, *l), v, 0)
        }
        Pattern::DefP(i, f, qs) => {
            let m = qs.len() as u32;
            let sub: Box<[NamedArg<Pattern<Symbol>>]> = qs
                .iter()
                .map(|r| {
                    Arg::new(
                        r.info.clone(),
                        agda_syntax::common::unnamed(Pattern::VarP(
                            crate::syntax_internal::PatternInfoId(0),
                            wild,
                        )),
                    )
                })
                .collect();
            let mut args: Vec<Elim> = Vec::with_capacity(qs.len());
            for (k, r) in qs.iter().enumerate() {
                let info = tc.st.terms.intern_arg_info(r.info.clone());
                let v = tc
                    .st
                    .terms
                    .var(Tier::Persistent, m - 1 - k as u32, &[]);
                args.push(Elim::Apply(info, v));
            }
            let v = tc.st.terms.def(Tier::Persistent, *f, &args);
            (Pattern::DefP(*i, *f, sub), v, m)
        }
        // A projection copattern binds nothing, so there is nothing to expand
        // a variable into.
        Pattern::ProjP(..) => return Ok(None),
        Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..) => return Ok(None),
    };

    let body = match cl.body {
        None => None,
        Some(b) => {
            // `applySubst (liftS n' (v :# raiseS m)) b`
            let tail = raise_s(&mut tc.st.terms, m);
            let rho = cons_s(&mut tc.st.terms, replacement, tail);
            let rho = lift_s(&mut tc.st.terms, n_right, rho);
            Some(apply_subst_term(
                &mut tc.st.terms,
                Tier::Persistent,
                rho,
                b,
            ))
        }
    };

    let mut pats: Vec<Arg<Pattern<Symbol>>> = ps0.to_vec();
    pats.push(Arg::new(q.info.clone(), new_pat));
    pats.extend(ps1.iter().cloned());
    Ok(Some(Cl { pats, body }))
}

/// How many de Bruijn variables a pattern binds.
fn count_pattern_vars(p: &Pattern<Symbol>) -> u32 {
    match p {
        Pattern::VarP(..) | Pattern::DotP(..) | Pattern::IApplyP(..) => 1,
        Pattern::LitP(..) | Pattern::ProjP(..) => 0,
        Pattern::ConP(_, _, qs) => qs.iter().map(|q| count_pattern_vars(&q.thing.thing)).sum(),
        Pattern::DefP(_, _, qs) => qs.iter().map(|q| count_pattern_vars(&q.thing.thing)).sum(),
    }
}

/// `unnumberPatVars`: drop the stored de Bruijn indices, keeping the names.
///
/// The compiler relies on the canonical left-to-right order instead; see
/// [`Cl`].
fn unnumber(p: &DeBruijnPattern) -> Pattern<Symbol> {
    match p {
        Pattern::VarP(i, x) => Pattern::VarP(*i, x.name),
        Pattern::DotP(i, t) => Pattern::DotP(*i, *t),
        Pattern::LitP(i, l) => Pattern::LitP(*i, *l),
        Pattern::ProjP(o, f) => Pattern::ProjP(*o, *f),
        Pattern::IApplyP(i, x, y, v) => Pattern::IApplyP(*i, *x, *y, v.name),
        Pattern::ConP(c, ci, qs) => Pattern::ConP(
            *c,
            ci.clone(),
            qs.iter()
                .map(|q| Arg::new(q.info.clone(), q.thing.clone().map(|p| unnumber(&p))))
                .collect(),
        ),
        Pattern::DefP(i, f, qs) => Pattern::DefP(
            *i,
            *f,
            qs.iter()
                .map(|q| Arg::new(q.info.clone(), q.thing.clone().map(|p| unnumber(&p))))
                .collect(),
        ),
    }
}

/// The name a `Done` leaf records for a pattern variable.
fn pattern_name(p: &Pattern<Symbol>) -> Symbol {
    match p {
        Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => *x,
        _ => agda_utils::intern("_"),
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

    /* ---- the compiler ------------------------------------------------ */

    mod compiler {
        use super::super::*;
        use crate::monad::state::TCState;
        use crate::syntax_internal::{
            ConHead, ConHeadId, ConPatternInfo, DBPatVar, DeBruijnPattern, PatternInfoId,
            Telescope,
        };
        use agda_syntax::common::{
            default_arg_info, unnamed, Catchall, DataOrRecord, ExpandedEllipsis, Induction,
        };
        use agda_syntax::position::Range;
        use agda_utils::intern;

        fn con_head(st: &mut TCState, name: u32) -> ConHeadId {
            st.terms.intern_con_head(ConHead {
                name: QNameId(name),
                data_record: DataOrRecord::IsData,
                inductive: Induction::Inductive,
                fields: Box::new([]),
            })
        }

        fn pv(name: &str) -> NamedArg<DeBruijnPattern> {
            pvi(name, 0)
        }

        /// A pattern variable with an explicit de Bruijn index: a clause's
        /// variables must form a permutation (`clausePerm`).
        fn pvi(name: &str, index: u32) -> NamedArg<DeBruijnPattern> {
            Arg::new(
                default_arg_info(),
                unnamed(Pattern::VarP(
                    PatternInfoId(0),
                    DBPatVar {
                        name: intern(name),
                        index,
                    },
                )),
            )
        }

        fn pc(c: ConHeadId) -> NamedArg<DeBruijnPattern> {
            Arg::new(
                default_arg_info(),
                unnamed(Pattern::ConP(
                    c,
                    Box::new(ConPatternInfo {
                        info: PatternInfoId(0),
                        record: false,
                        fall_through: false,
                        ty: None,
                        lazy: false,
                    }),
                    Box::new([]),
                )),
            )
        }

        fn clause(pats: Vec<NamedArg<DeBruijnPattern>>, body: Option<TermId>) -> Clause {
            Clause {
                lhs_range: Range::NONE,
                full_range: Range::NONE,
                tel: Telescope::empty(),
                named_pats: pats.into_boxed_slice(),
                body,
                ty: None,
                catchall: Catchall::NoCatchall,
                recursive: crate::syntax_internal::ClauseRecursive::NotRecursive,
                unreachable: Some(false),
                ellipsis: ExpandedEllipsis::NoEllipsis,
                where_module: None,
            }
        }

        /// `nextSplit` picks the first proper match in the *first* clause,
        /// which is what makes clause order observable in the tree.
        #[test]
        fn next_split_takes_the_first_proper_match_of_the_first_clause() {
            let mut st = TCState::new();
            let t = con_head(&mut st, 10);
            let body = st.terms.var(Tier::Persistent, 0, &[]);
            // `f x true = b`: argument 0 is a variable, so the split is at 1.
            let cs = vec![clause(vec![pv("x"), pc(t)], Some(body))];
            let mut tc = Tc::new(&mut st);
            let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
            match tree {
                CompiledClauses::Case(arg, _) => assert_eq!(arg.thing, 1),
                other => panic!("expected a Case at argument 1, got {other:?}"),
            }
        }

        /// All-variable patterns need no split at all.
        #[test]
        fn a_clause_with_only_variables_compiles_to_done() {
            let mut st = TCState::new();
            let body = st.terms.var(Tier::Persistent, 0, &[]);
            let cs = vec![clause(vec![pvi("x", 1), pvi("y", 0)], Some(body))];
            let mut tc = Tc::new(&mut st);
            let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
            match tree {
                CompiledClauses::Done(d) => {
                    assert_eq!(d.bound_vars.len(), 2);
                    assert_eq!(d.bound_vars[0].thing, intern("x"));
                    assert_eq!(d.bound_vars[1].thing, intern("y"));
                }
                other => panic!("expected Done, got {other:?}"),
            }
        }

        /// A leading all-variable clause catches everything, so there is
        /// nothing to split on — exactly as upstream, whose `nextSplit` also
        /// looks only at the *first* clause.  Later clauses are unreachable
        /// and the coverage checker is what complains about them.
        #[test]
        fn a_leading_catch_all_clause_swallows_the_rest() {
            let mut st = TCState::new();
            let t = con_head(&mut st, 10);
            let body = st.terms.var(Tier::Persistent, 0, &[]);
            let cs = vec![clause(vec![pv("x")], Some(body)), clause(vec![pc(t)], Some(body))];
            let mut tc = Tc::new(&mut st);
            let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
            assert!(matches!(tree, CompiledClauses::Done(_)));
        }

        /// The catch-all is expanded into every *later* concrete pattern, and
        /// kept as the catch-all branch as well.
        #[test]
        fn expand_catchalls_duplicates_into_each_constructor() {
            let mut st = TCState::new();
            let t = con_head(&mut st, 10);
            let fl = con_head(&mut st, 11);
            let body = st.terms.var(Tier::Persistent, 0, &[]);
            //   f true  = b
            //   f x     = b     -- the catch-all
            //   f false = b
            //
            // The split is at argument 0 because the first clause matches
            // there; the catch-all must be copied into the `false` branch, or
            // `f false` would answer the third clause instead of the second.
            let cs = vec![
                clause(vec![pc(t)], Some(body)),
                clause(vec![pv("x")], Some(body)),
                clause(vec![pc(fl)], Some(body)),
            ];
            let mut tc = Tc::new(&mut st);
            let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
            match tree {
                CompiledClauses::Case(_, bs) => {
                    assert_eq!(bs.con_branches.len(), 2, "one branch per constructor");
                    assert!(
                        bs.catchall_branch.is_some(),
                        "the original catch-all is kept too"
                    );
                }
                other => panic!("expected a Case, got {other:?}"),
            }
        }

        /// Empty input is `Fail`, not a panic: upstream reaches
        /// `__IMPOSSIBLE__` here and §8 risk 7 says report instead.
        #[test]
        fn no_clauses_compiles_to_fail() {
            let mut st = TCState::new();
            let mut tc = Tc::new(&mut st);
            let tree = compile_clauses(&mut tc, None, &[]).expect("compile");
            assert!(matches!(tree, CompiledClauses::Fail(_)));
        }

        /// Counting pattern variables is what `expandCatchAlls`'s body
        /// substitution is indexed by; a nested constructor pattern contributes
        /// its leaves, not one.
        #[test]
        fn pattern_variables_are_counted_through_constructors() {
            let mut st = TCState::new();
            let c = con_head(&mut st, 10);
            let nested: Pattern<Symbol> = Pattern::ConP(
                c,
                Box::new(ConPatternInfo {
                    info: PatternInfoId(0),
                    record: false,
                    fall_through: false,
                    ty: None,
                    lazy: false,
                }),
                Box::new([
                    Arg::new(
                        default_arg_info(),
                        unnamed(Pattern::VarP(PatternInfoId(0), intern("a"))),
                    ),
                    Arg::new(
                        default_arg_info(),
                        unnamed(Pattern::VarP(PatternInfoId(0), intern("b"))),
                    ),
                ]),
            );
            assert_eq!(count_pattern_vars(&nested), 2);
            assert_eq!(
                count_pattern_vars(&Pattern::<Symbol>::LitP(PatternInfoId(0), LitId(0))),
                0
            );
        }
    }

    /* ---- translateCompiledClauses ------------------------------------ */

    /// `RecordPatterns.hs`'s `loops`: a single-constructor split at a record
    /// **with eta** becomes an `etaBranch`, and nothing else does.
    ///
    /// The soundness direction is what these pin.  Taking the eta branch makes
    /// reduction succeed where it used to get stuck, so it turns rejections
    /// into acceptances; every test here that asserts the branch was *not*
    /// built is a wrong-accept guard.
    mod translate {
        use super::super::*;
        use crate::monad::state::{
            ConstructorData, Definition, EtaEquality, FunctionData, FunctionFlags, IsAbstract,
            IsOpaque, Language, RecordData, TCState,
        };
        use crate::syntax_internal::{Blocker, ConHead, Tele, Univ};
        use agda_syntax::common::{default_arg_info, DataOrRecord, Induction, PatternOrCopattern};

        const REC: u32 = 10;
        const CON: u32 = 11;
        const F1: u32 = 12;
        const F2: u32 = 13;
        const DATA: u32 = 20;
        const DCON: u32 = 21;

        fn add_def(st: &mut TCState, name: QNameId, ty: Type, the_def: Defn) {
            let ty = st.terms.promote_ty(ty);
            st.add_definition(Definition {
                name,
                ty,
                modality: agda_syntax::common::default_modality(),
                polarity: Box::new([]),
                arg_occurrences: Vec::new(),
                generalized_params: Box::new([]),
                display: Box::new([]),
                mutual: crate::monad::state::MutualId(0),
                compiled_rep: None,
                instance: None,
                copy: false,
                matchable: Default::default(),
                no_compilation: false,
                injective: false,
                copattern_lhs: false,
                blocked: Blocker::always(),
                language: Language::WithoutK,
                the_def,
            });
        }

        /// A signature holding one two-field record (eta or not) and one
        /// two-constructor-free `data` type, plus their constructors.
        fn sig(eta: bool) -> TCState {
            let mut st = TCState::new();
            let l0 = st.terms.closed_level(Tier::Persistent, 0);
            let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
            let dummy = st.terms.dummy(Tier::Persistent, agda_utils::intern("ty"), &[]);
            let ty = Type {
                sort: set0,
                term: dummy,
            };
            let ch = st.terms.intern_con_head(ConHead {
                name: QNameId(CON),
                data_record: DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching),
                inductive: Induction::Inductive,
                fields: Box::new([
                    Arg::new(default_arg_info(), QNameId(F1)),
                    Arg::new(default_arg_info(), QNameId(F2)),
                ]),
            });
            add_def(
                &mut st,
                QNameId(REC),
                ty,
                Defn::Record(Box::new(RecordData {
positivity_checked: true,
                    clause: None,
                    con_head: ch,
                    named_con: true,
                    fields: Box::new([
                        Arg::new(default_arg_info(), QNameId(F1)),
                        Arg::new(default_arg_info(), QNameId(F2)),
                    ]),
                    tel: Tele { entries: vec![] },
                    mutual: None,
                    eta_equality: if eta {
                        EtaEquality::Specified(true)
                    } else {
                        EtaEquality::Specified(false)
                    },
                    pattern_matching: !eta,
                    induction: Some(Induction::Inductive),
                    terminates: Some(true),
                    abstr: IsAbstract::ConcreteDef,
                    comp: None,
                })),
            );
            add_def(&mut st, QNameId(CON), ty, con_defn(REC, ch));
            // A `data` type whose constructor must never be eta-cased, however
            // few branches the split has.
            let dch = st.terms.intern_con_head(ConHead {
                name: QNameId(DCON),
                data_record: DataOrRecord::IsData,
                inductive: Induction::Inductive,
                fields: Box::new([]),
            });
            let psort = st.terms.promote_ty(ty);
            add_def(
                &mut st,
                QNameId(DATA),
                ty,
                Defn::Datatype(Box::new(crate::monad::state::DatatypeData {
positivity_checked: true,
                    n_pars: 0,
                    n_ixs: 0,
                    clause: None,
                    cons: Box::new([QNameId(DCON)]),
                    sort: psort,
                    mutual: None,
                    abstr: IsAbstract::ConcreteDef,
                    path_cons: Box::new([]),
                    transp: None,
                })),
            );
            add_def(&mut st, QNameId(DCON), ty, con_defn(DATA, dch));
            st
        }

        fn con_defn(data: u32, ch: crate::syntax_internal::ConHeadId) -> Defn {
            Defn::Constructor(Box::new(ConstructorData {
inline: false,
                n_pars: 0,
                arity: 2,
                src_con: ch,
                data_name: QNameId(data),
                abstr: IsAbstract::ConcreteDef,
                inductive: Induction::Inductive,
                comp: None,
                proj: None,
                forced: Box::new([]),
                erased: None,
                erasure: false,
            }))
        }

        /// A projection-shaped `Function`, so that a copattern split's branch
        /// key resolves to something that is *not* a constructor.
        fn add_projection(st: &mut TCState) {
            let l0 = st.terms.closed_level(Tier::Persistent, 0);
            let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
            let dummy = st.terms.dummy(Tier::Persistent, agda_utils::intern("ty"), &[]);
            let ty = Type {
                sort: set0,
                term: dummy,
            };
            for f in [F1, F2] {
                add_def(
                    st,
                    QNameId(f),
                    ty,
                    Defn::Function(Box::new(FunctionData {
                        clauses: Box::new([]),
                        compiled: None,
                        split_tree: None,
                        treeless: None,
                        mutual: None,
                        terminates: Some(true),
                        abstr: IsAbstract::ConcreteDef,
                        projection: Some(Box::new(crate::monad::state::Projection {
                            orig: Some(QNameId(f)),
                            from_type: QNameId(REC),
                            index: 1,
                        })),
                        flags: FunctionFlags(0),
                        ext_lam: None,
                        with: None,
                        is_kan_op: None,
                        opaque: IsOpaque::TransparentDef,
                    })),
                );
            }
        }

        fn leaf(st: &mut TCState) -> CompiledClauses {
            let b = st.terms.var(Tier::Persistent, 0, &[]);
            CompiledClauses::done(0, ClauseRecursive::NotRecursive, Box::new([]), b)
        }

        fn one_con_case(st: &mut TCState, con: u32, arity: u32) -> CompiledClauses {
            let body = leaf(st);
            CompiledClauses::Case(
                Arg::new(default_arg_info(), 0),
                Box::new(Case::con_case(
                    QNameId(con),
                    false,
                    WithArity::new(arity, body),
                )),
            )
        }

        fn run(st: &mut TCState, cc: &mut CompiledClauses) {
            let mut tc = Tc::new(st);
            translate_compiled_clauses(&mut tc, cc, 0).expect("translate");
        }

        #[test]
        fn a_single_split_at_an_eta_record_becomes_an_eta_branch() {
            let mut st = sig(true);
            let mut cc = one_con_case(&mut st, CON, 2);
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            let eta = bs.eta_branch.as_ref().expect("an eta branch");
            assert_eq!(st.terms.con_head(eta.0).name, QNameId(CON));
            assert_eq!(eta.1.arity, 2);
            assert!(
                bs.con_branches.is_empty(),
                "upstream sets conBranches to Map.empty in the yesEtaCase arm, \
                 and `Case::eta_branch`'s invariant requires it"
            );
        }

        /// **The wrong-accept guard.**  `no-eta-equality` is exactly the
        /// declaration that says a neutral value of this type may *not* be
        /// treated as a constructor application, so the branch must stay a
        /// constructor branch and reduction must stay stuck.
        #[test]
        fn a_no_eta_record_keeps_its_constructor_branch() {
            let mut st = sig(false);
            let mut cc = one_con_case(&mut st, CON, 2);
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_none(), "no eta, no eta branch");
            assert_eq!(bs.con_branches.len(), 1);
        }

        /// A `data` constructor is not a record constructor however few
        /// branches the split has; `getConstructorInfo'` answers `DataCon`.
        #[test]
        fn a_single_split_at_a_data_constructor_is_left_alone() {
            let mut st = sig(true);
            let mut cc = one_con_case(&mut st, DCON, 2);
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_none());
            assert_eq!(bs.con_branches.len(), 1);
        }

        /// `[(c, b)] | not comatch`: in copattern position `con_branches` holds
        /// *projections*, and a projection's `QNameId` must not be looked up as
        /// a constructor.
        #[test]
        fn a_copattern_split_is_left_alone() {
            let mut st = sig(true);
            add_projection(&mut st);
            let body = leaf(&mut st);
            let mut cc = CompiledClauses::Case(
                Arg::new(default_arg_info(), 0),
                Box::new(Case::proj_case(QNameId(F1), body)),
            );
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_none());
            assert!(bs.proj_patterns);
            assert_eq!(bs.con_branches.len(), 1);
        }

        /// The arity guard: this port refuses rather than splicing the wrong
        /// number of projections into the spine.  Upstream has no such test
        /// because its `ConP` arity is the field count by construction; the
        /// refusal leaves the tree exactly as stuck as it was.
        #[test]
        fn an_arity_that_disagrees_with_the_field_count_is_refused() {
            let mut st = sig(true);
            let mut cc = one_con_case(&mut st, CON, 1);
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_none());
        }

        /// `traverse loop` runs on every subtree *before* the arm is chosen, so
        /// a record split nested under another split is translated too.
        #[test]
        fn nested_splits_are_translated_bottom_up() {
            let mut st = sig(true);
            let inner = one_con_case(&mut st, CON, 2);
            let mut cc = CompiledClauses::Case(
                Arg::new(default_arg_info(), 1),
                Box::new(Case::con_case(
                    QNameId(DCON),
                    false,
                    WithArity::new(2, inner),
                )),
            );
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_none(), "the outer split is on a data type");
            let inner = &bs.con_branches[0].1.content;
            let CompiledClauses::Case(_, ibs) = inner else {
                panic!("expected an inner Case")
            };
            assert!(ibs.eta_branch.is_some(), "the inner record split");
            assert!(ibs.con_branches.is_empty());
        }

        /// The catch-all survives the move, which is what upstream's
        /// `cs{ conBranches = .., etaBranch = .. }` record update does — it
        /// names neither `catchallBranch` nor `fallThrough` nor `lazyMatch`.
        #[test]
        fn the_catchall_and_the_flags_are_carried_over() {
            let mut st = sig(true);
            let body = leaf(&mut st);
            let wild = leaf(&mut st);
            let one = Case::con_case(QNameId(CON), false, WithArity::new(2, body));
            let bs = one.union(Case::catchall(wild), &mut |a, _| a);
            let (lazy, fall_through) = (bs.lazy_match, bs.fall_through);
            let mut cc = CompiledClauses::Case(Arg::new(default_arg_info(), 0), Box::new(bs));
            run(&mut st, &mut cc);
            let CompiledClauses::Case(_, bs) = &cc else {
                panic!("expected a Case")
            };
            assert!(bs.eta_branch.is_some());
            assert!(bs.catchall_branch.is_some(), "the catch-all is kept");
            assert_eq!(bs.lazy_match, lazy, "lazyMatch is not touched");
            assert_eq!(bs.fall_through, fall_through, "fallThrough is not touched");
        }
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

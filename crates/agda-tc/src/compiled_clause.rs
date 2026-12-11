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
use crate::monad::base::{TCErr, TCM};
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
    /// `clNumber`: which original [`Clause`] this one came from, i.e. its
    /// index in the list [`compile_clauses`] was given.  Carried into the
    /// `Done` leaf as `ccClauseNumber`, which is what lets the termination
    /// checker's `tryReduceNonRecursiveClause` read the leaf's
    /// `clauseRecursive` off the clause it came from.
    pub number: ClauseNumber,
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
///   golden carries `error: [CoverageIssue]`.  Recorded here as the same
///   warning (`monad::state::NON_FATAL_ERROR_WARNINGS`), and the partial
///   case tree is compiled and kept; see [`coverage_verdict`].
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
/// # `compileWithSplitTree`
///
/// The coverage checker's split tree drives the compilation, and the
/// left-to-right `nextSplit` takes over below its leaves, as upstream; see
/// [`compile`].  The tree is not stored: `funSplitTree` stays `None`.
///
/// Not ported: upstream recompiles from `defClauses` after the coverage
/// check, dropping clauses marked unreachable (#2723) and including any the
/// checker added (#2288); this compiles the clauses it was given.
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
    Ok(compile_clauses_generating(tc, mt, clauses)?.0)
}

/// [`compile_clauses`], also returning the clauses the coverage checker
/// wrote itself (the `hcomp` branches' clauses, `addClauses f [cl]`), which
/// the case tree is compiled with, after the given ones.
pub fn compile_clauses_generating(
    tc: &mut Tc<'_>,
    mt: Option<(QNameId, Type)>,
    clauses: &[Clause],
) -> TCM<(CompiledClauses, Vec<Clause>)> {
    compile_clauses_generating_(tc, mt, clauses, true)
}

/// [`compile_clauses_generating`]; `record_exprs: false` skips
/// `recordExpressionsToCopatterns` (an alias, see [`compile_definition_`]).
fn compile_clauses_generating_(
    tc: &mut Tc<'_>,
    mt: Option<(QNameId, Type)>,
    clauses: &[Clause],
    record_exprs: bool,
) -> TCM<(CompiledClauses, Vec<Clause>)> {
    let user_defined = mt.is_some();
    let fname = mt.as_ref().map(|(f, _)| *f);
    let (split_tree, generated) = match mt {
        Some((f, t)) => {
            let (tree, gen) = coverage_verdict(tc, f, t, clauses)?;
            (Some(tree), gen)
        }
        None => (None, Vec::new()),
    };
    let all: Vec<Clause> = clauses.iter().cloned().chain(generated.iter().cloned()).collect();
    let clauses = &all[..];
    let mut cls = Vec::with_capacity(clauses.len());
    for (number, c) in clauses.iter().enumerate() {
        let number = number as ClauseNumber;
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
                // `renamingR` of the identity permutation is the identity
                // substitution (`[var (n-1-i) | i <- reverse [0..n-1]] ++#
                // raiseS n` maps every index to itself), so its application
                // is skipped rather than walking the whole body.
                let picks = perm.picks();
                if picks.len() == perm.range() && picks.iter().enumerate().all(|(i, &p)| i == p) {
                    Some(b)
                } else {
                    // In the body's own tier: a persistent body stays persistent (the
                    // catch-all expansion below builds persistent terms over it).
                    let tier = Tier::of(b.raw());
                    let rho = crate::telescope::renaming_r(&mut tc.st.terms, tier, &perm);
                    Some(apply_subst_term(&mut tc.st.terms, tier, rho, b))
                }
            }
        };
        // `normaliseProjP` (`CompiledClause/Compile.hs:45,69`): a copattern
        // records the name the user *wrote* (`tryProj` returns `d0`), which
        // for a projection copied by a module application is the copy; the
        // case tree is keyed by `projOrig`, which is what every `Proj`
        // elimination carries.  Copatterns are top-level only, so the
        // top-level patterns are all that need looking at.
        let pats = c
            .named_pats
            .iter()
            .map(|p| {
                let q = match &p.thing.thing {
                    Pattern::ProjP(o, f) => Pattern::ProjP(
                        *o,
                        crate::monad::signature::get_original_projection(tc, *f),
                    ),
                    other => unnumber(other),
                };
                Arg::new(p.info.clone(), q)
            })
            .collect();
        cls.push(Cl { number, pats, body });
    }
    let mut cc = compile(tc, &cls, split_tree.as_ref(), 0)?;
    // `translate <- ...`: upstream runs the record-pattern translation in the
    // `Just (q, t)` arm of `compileClauses` only.  The `Nothing` arm is
    // `Primitive.hs`'s generated clauses and the reducer's hand-built
    // fixtures, whose "record" types are dummies with no `Defn` behind them.
    if let (true, Some(f)) = (user_defined, fname) {
        translate_compiled_clauses(tc, &mut cc, 0)?;
        // `isinl <- isInlineFun . theDef <$> getConstInfo defn; if isinl then
        // cc else recordExpressionsToCopatterns cc` (`RecordPatterns.hs:167`).
        let inline = tc
            .st
            .def_id(f)
            .and_then(|i| tc.st.definition(i))
            .is_some_and(|d| match &d.the_def {
                Defn::Function(fd) => fd.flags.has(crate::monad::state::FunctionFlags::INLINE),
                _ => false,
            });
        if record_exprs && !inline {
            record_expressions_to_copatterns(tc, &mut cc, 0)?;
        }
    }
    Ok((cc, generated))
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
    // Recursive on the tree's depth, which follows the patterns' (user-sized):
    // the stack grows on demand (`agda_utils::stack`).
    agda_utils::stack::ensure_sufficient_stack(|| translate_compiled_clauses_go(tc, cc, depth))
}

fn translate_compiled_clauses_go(
    tc: &mut Tc<'_>,
    cc: &mut CompiledClauses,
    depth: u32,
) -> TCM<()> {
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

/// `recordExpressionsToCopatterns` (`RecordPatterns.hs:321`): a `Done`
/// leaf whose body is a record *expression* becomes a copattern split.
///
/// ```haskell
/// cc@(Done no clrec xs (Con c co es)) | co `elem` [ConORec, ConORecWhere] -> do
///   let vs = map unArg $ fromMaybe __IMPOSSIBLE__ $ allApplyElims es
///   irrProj <- optIrrelevantProjections <$> pragmaOptions
///   getConstructorInfo (conName c) >>= \ case
///     RecordCon CopatternMatching YesEta ar fs
///       | ar > 0, length vs == ar, irrProj || not (any isIrrelevant fs) -> do
///           tellDirty
///           Case (defaultArg $ length xs) <$> do
///             traverse recordExpressionsToCopatterns $ Branches
///               { projPatterns = True
///               , conBranches  = Map.fromListWith __IMPOSSIBLE__ $
///                   zipWith (\ f v -> (unDom f, WithArity 0 $ Done no clrec xs v)) fs vs
///               , … }
///     _ -> return cc
/// ```
///
/// So `dup x = record { fst = x ; snd = x }` is `dup x .fst = x; dup x .snd
/// = x`: `dup x` is stuck until projected (eta still equates it with
/// `x , x`), and `Cmd_compute_toplevel` prints `dup`
/// (`test/interaction/CopatternTranslation`).  The record constructor
/// written as a function (`x , x`, `ConOCon`) is left alone.
///
/// `--irrelevant-projections` is out of scope for this port, so `irrProj` is
/// `False`.  The caller skips an `INLINE` function, as
/// `translateCompiledClauses` does.  Recursive on the tree depth, with the
/// stack grown on demand like [`translate_compiled_clauses`].
fn record_expressions_to_copatterns(
    tc: &mut Tc<'_>,
    cc: &mut CompiledClauses,
    depth: u32,
) -> TCM<()> {
    agda_utils::stack::ensure_sufficient_stack(|| record_expressions_to_copatterns_go(tc, cc, depth))
}

fn record_expressions_to_copatterns_go(
    tc: &mut Tc<'_>,
    cc: &mut CompiledClauses,
    depth: u32,
) -> TCM<()> {
    match cc {
        CompiledClauses::Fail(_) => Ok(()),
        CompiledClauses::Case(_, bs) => {
            for (_, wa) in bs.con_branches.iter_mut() {
                record_expressions_to_copatterns(tc, &mut wa.content, depth + 1)?;
            }
            if let Some(e) = bs.eta_branch.as_mut() {
                record_expressions_to_copatterns(tc, &mut e.1.content, depth + 1)?;
            }
            for (_, c) in bs.lit_branches.iter_mut() {
                record_expressions_to_copatterns(tc, c, depth + 1)?;
            }
            if let Some(c) = bs.catchall_branch.as_mut() {
                record_expressions_to_copatterns(tc, c, depth + 1)?;
            }
            Ok(())
        }
        CompiledClauses::Done(d) => {
            let Some(fs) = record_expression_fields(tc, d.body) else {
                return Ok(());
            };
            let vs: Vec<TermId> = tc
                .st
                .terms
                .spine(d.body)
                .iter()
                .filter_map(|e| match e {
                    Elim::Apply(_, v) => Some(*v),
                    _ => None,
                })
                .collect();
            let mut branches: Vec<(QNameId, WithArity<CompiledClauses>)> = fs
                .iter()
                .zip(vs)
                .map(|(f, v)| {
                    (
                        *f,
                        WithArity::new(
                            0,
                            CompiledClauses::done(
                                d.clause_number,
                                d.clause_recursive,
                                d.bound_vars.clone(),
                                v,
                            ),
                        ),
                    )
                })
                .collect();
            // `Map.fromListWith __IMPOSSIBLE__`: the field names are distinct.
            branches.sort_by_key(|(f, _)| *f);
            if branches.windows(2).any(|w| w[0].0 == w[1].0) {
                return crate::monad::base::impossible();
            }
            let mut case: Case<CompiledClauses> = Case::empty();
            case.proj_patterns = true;
            case.con_branches = branches.into_boxed_slice();
            case.lazy_match = false;
            let n = d.bound_vars.len() as u32;
            *cc = CompiledClauses::Case(
                Arg::new(agda_syntax::common::default_arg_info(), n),
                Box::new(case),
            );
            // `traverse recordExpressionsToCopatterns`: nested record
            // expressions are translated too.
            record_expressions_to_copatterns(tc, cc, depth + 1)
        }
    }
}

/// The guard of [`record_expressions_to_copatterns`]: if `v` is a saturated
/// record expression (`Con c ConORec/ConORecWhere es`, all `Apply`) of a
/// `CopatternMatching` record with eta and at least one field, none of them
/// irrelevant, its field names (`conFields`), in order.
pub(crate) fn record_expression_fields(tc: &mut Tc<'_>, v: TermId) -> Option<Vec<QNameId>> {
    use crate::monad::state::EtaEquality;
    use crate::syntax_internal::Term;
    let Term::Con(ch, ci, _) = tc.st.terms.view(v) else {
        return None;
    };
    if !matches!(ci, ConOrigin::ConORec | ConOrigin::ConORecWhere) {
        return None;
    }
    let es = tc.st.terms.spine(v);
    // `fromMaybe __IMPOSSIBLE__ $ allApplyElims es`: a constructor is never
    // projected; anything else is left untranslated.
    if !es.iter().all(|e| matches!(e, Elim::Apply(..))) {
        return None;
    }
    let n_args = es.len();
    let c = tc.st.terms.con_head(ch).name;
    let def = tc.st.def_id(c).and_then(|i| tc.st.definition(i))?;
    let Defn::Constructor(cd) = &def.the_def else {
        return None;
    };
    let rdef = tc.st.def_id(cd.data_name).and_then(|i| tc.st.definition(i))?;
    let Defn::Record(rd) = &rdef.the_def else {
        return None;
    };
    // `RecordCon CopatternMatching YesEta ar fs`.
    if rd.pattern_matching
        || !matches!(rd.eta_equality, EtaEquality::Specified(true) | EtaEquality::Inferred(true))
    {
        return None;
    }
    let fs = &rd.fields;
    // `ar > 0`, `length vs == ar` (`ar` is `conArity`, the field count),
    // `irrProj || not (any isIrrelevant fs)` (`RecordPatterns.hs:330-336`).
    let irr_proj = tc.st.pragma_options().irrelevant_projections;
    if fs.is_empty()
        || n_args != fs.len()
        || (!irr_proj && fs.iter().any(|f| agda_syntax::common::is_irrelevant(&f.info)))
    {
        return None;
    }
    Some(fs.iter().map(|f| f.thing).collect())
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
fn coverage_verdict(
    tc: &mut Tc<'_>,
    f: QNameId,
    t: Type,
    clauses: &[Clause],
) -> TCM<(crate::coverage::split_tree::SplitTree, Vec<Clause>)> {
    // Whatever the verdict, an older entry is stale; see
    // `TCState::covering` for why that is enough without journaling.
    tc.st.covering.remove(&f);
    tc.st.partial_defs.remove(&f);
    // No call is traced between here and the splits
    // (`TCState::covering_fun`).
    let saved = tc.st.covering_fun.replace(f);
    let checked = crate::coverage::coverage_check(tc, f, t, clauses);
    tc.st.covering_fun = saved;
    let mut r = match checked? {
        crate::coverage::Coverage::Covered(r) => r,
        // "report a warning if there are uncovered cases" (`Coverage.hs:
        // 207-212`):
        //
        // ```haskell
        // List1.unlessNull pss \ pss -> do
        //   stLocalPartialDefs `modifyTCLens` Set.insert f
        //   whenM ((YesCoverageCheck ==) <$> viewTC eCoverageCheck) $
        //     setCurrentRange cs $ warning $ CoverageIssue f pss
        // ```
        //
        // The warning is recorded (`monad::state::NON_FATAL_ERROR_WARNINGS`)
        // and `coverageCheck` goes on exactly as for a covering definition:
        // the function lands with its partial case tree, whose missing cases
        // are `Fail` leaves, stuck when a match reaches them.  The range is
        // the clauses' (`HasRange Clause` is `clauseLHSRange`).
        //
        // Under `{-# NON_COVERING #-}` (`eCoverageCheck`,
        // `ColdEnv::no_coverage_check`) the function is listed and no
        // warning is raised: the pragma is the user's licence, and the
        // driver's coverage row reports it cancelled.
        //
        // Under `--allow-incomplete-matches` the warning is raised into a
        // warning mode that does not hold it (`conformWarningsToOption
        // incompleteMatchWarnings (not . optAllowIncompleteMatch)`,
        // `Options/Base.hs:819`; `incompleteMatchWarnings = [CoverageIssue_]`):
        // nothing is recorded and nothing is printed, and the function is
        // listed all the same.
        crate::coverage::Coverage::Incomplete(r) => {
            let warned = !tc.env.cold.no_coverage_check
                && !tc.st.pragma_options().allow_incomplete_matches;
            tc.st.partial_defs.insert(f, warned);
            if warned {
                let src_range = agda_syntax::position::fuse_ranges(
                    clauses.iter().map(|c| c.lhs_range.clone()),
                );
                let range = tc.st.side.intern_range(src_range.clone());
                let w = match coverage_issue_text(tc, f, &r) {
                    Some((message, context)) => crate::monad::state::TCWarning {
                        deferred: false,
                        terms: crate::monad::state::PrintedTerms::Body,
                        context: Some(context.into()),
                        name: "CoverageIssue",
                        range,
                        message: message.into(),
                    },
                    // An empty body: the driver refuses to list it.
                    None => crate::monad::state::TCWarning {
                        deferred: false,
                        terms: crate::monad::state::PrintedTerms::No,
                        context: None,
                        name: "CoverageIssue",
                        range,
                        message: "".into(),
                    },
                };
                tc.st.warn(w);
                // `CoverageIssue{} -> coverageErrorHighlighting $ getRange w`:
                // `continuousPerLine` of `setCurrentRange cs`
                // (`Generate.hs:677`, `Coverage.hs:212`).
                crate::interaction::highlighting::log_warning(
                    tc,
                    "CoverageIssue",
                    crate::interaction::highlighting::other_aspect(
                        src_range.continuous_per_line(),
                        agda_syntax::common::aspect::OtherAspect::CoverageProblem,
                    ),
                );
            }
            r
        }
        crate::coverage::Coverage::CannotDecide(_) => {
            return Err(TCErr::NotImplemented(
                "the coverage checker met a definition it cannot analyse \
                 (TypeChecking/Coverage.hs); see the Incompleteness list",
            ))
        }
    };
    {
        {
            warn_unreachable_clauses(tc, f, clauses, &r);
            warn_exact_split(tc, f, clauses, &r);
            // "Storing the covering clauses so that checkIApplyConfluence_ can
            //  find them later" (`Coverage.hs:161`), `when (isJust (optCubical
            //  opts) || …)`.  `apply_cl` builds them only under `--cubical`.
            if tc.st.pragma_options().cubical.is_some() {
                let mut qss = Vec::with_capacity(r.covering.len());
                for cl in &r.covering {
                    qss.push(crate::iapply_confluence::promote_clause(tc, cl)?);
                }
                tc.st.covering.insert(f, qss.into());
            }
            // `splitTree <- coverageCheck q t cs`: handed on to [`compile`],
            // which follows it (`compileWithSplitTree`).
            // Persistent before they are compiled: the case tree's leaves
            // keep their bodies.
            let mut generated = Vec::with_capacity(r.generated.len());
            for cl in std::mem::take(&mut r.generated) {
                generated.push(crate::iapply_confluence::promote_clause(tc, &cl)?);
            }
            Ok((
                std::mem::replace(
                    &mut r.split_tree,
                    crate::coverage::split_tree::SplitTree::SplittingDone { bindings: 0 },
                ),
                generated,
            ))
        }
    }
}

/// `Coverage.hs:221-228`:
///
/// ```haskell
/// let cs1 = zip [0..] cs <&> \ (i, cl) -> cl
///            { clauseUnreachable = Just $ i `IntSet.notMember` used }
/// ...
/// List1.unlessNull (filter ((Just True ==) . clauseUnreachable) cs1) \ unreached -> do
///   let ranges = fmap clauseFullRange unreached
///   setCurrentRange ranges $ warning $ UnreachableClauses f ranges
/// ```
///
/// rendered by `Pretty/Warning.hs:157` as `"Unreachable" <+> pluralS pss
/// "clause"`.  The live `envCall` is `checkFunDefS`' `traceCall
/// (CheckFunDefCall _ f _ _)` — coverage runs inside it and outside every
/// `CheckClause` — which `Pretty/Call.hs` prints `when checking the
/// definition of` <+> `prettyTCM f`.  `prettyTCM` on a name being defined in
/// the current module is its bare concrete name, which is what is printed.
///
/// On [`Coverage::Covered`](crate::coverage::Coverage::Covered) and, as
/// upstream, on an incomplete match (whose `CoverageIssue` is recorded just
/// before); never on an unfinished analysis
/// ([`CoverResult::unreachable_clauses`]'s note), which would call reachable
/// clauses unreachable.  A warning never changes the verdict either way.
///
/// [`CoverResult::unreachable_clauses`]: crate::coverage::CoverResult::unreachable_clauses
fn warn_unreachable_clauses(
    tc: &mut Tc<'_>,
    f: QNameId,
    clauses: &[Clause],
    r: &crate::coverage::CoverResult,
) {
    let unreached = r.unreachable_clauses(clauses.len());
    if unreached.is_empty() {
        return;
    }
    let range = agda_syntax::position::fuse_ranges(
        unreached.iter().map(|&i| clauses[i].full_range.clone()),
    );
    let range = tc.st.side.intern_range(range);
    let message = if unreached.len() == 1 {
        "Unreachable clause"
    } else {
        "Unreachable clauses"
    };
    let context = crate::warning_pretty::definition_context(tc.st, f, &tc.st.terms.qname(f).name.to_string());
    tc.st.warn(crate::monad::state::TCWarning {
        deferred: false,
        terms: crate::monad::state::PrintedTerms::No,
        name: "UnreachableClauses",
        range,
        message: message.into(),
        context: Some(context.into()),
    });
    // `UnreachableClauses _ rs -> foldMap deadcodeHighlighting rs`, each
    // clause's `clauseFullRange` made `continuous` (`Generate.hs:422, 680`).
    let mut items = Vec::with_capacity(unreached.len());
    for &i in &unreached {
        items.extend(crate::interaction::highlighting::other_aspect(
            clauses[i].full_range.continuous(),
            agda_syntax::common::aspect::OtherAspect::Deadcode,
        ));
    }
    crate::interaction::highlighting::log_warning(tc, "UnreachableClauses", items);
}

/// The body and frame of `CoverageIssue f pss` (`Pretty/Warning.hs:159`):
///
/// ```haskell
/// CoverageIssue f pss -> vcat
///     [ fsep $ concat
///       [ pwords "Incomplete pattern matching for"
///       , [ prettyTCM f <> "." ]
///       , pwords "Missing cases:"
///       ]
///     , nest 2 $ vcat $ fmap display pss
///     ]
///   where
///     display (tel, ps) = prettyTCM $ NamedClause f True $
///       empty { clauseTel = tel, namedClausePats = ps }
/// ```
///
/// with `checkFunDefS`' frame `when checking the definition of f`
/// (`Pretty/Call.hs`, `CheckFunDefCall`).  `None` (the body is left
/// unrendered, and the driver refuses to list it) where no scope spells `f`,
/// under printing options or `--cubical` the printers are not checked
/// against, or where a clause does not print.
fn coverage_issue_text(
    tc: &mut Tc<'_>,
    f: QNameId,
    r: &crate::coverage::CoverResult,
) -> Option<(String, String)> {
    use agda_syntax::common::pretty::{fsep, nest, pwords, text, vcat};
    let debug = |why: &str| {
        if std::env::var_os("RAGDA_WARNING_DEBUG").is_some() {
            eprintln!("coverage_issue_text: not rendered: {why}");
        }
    };
    let Some(opts) = tc.st.printing.print_opts else {
        debug("no printing options");
        return None;
    };
    if crate::error_pretty::printing_as_checked(tc.st, opts).is_err() {
        debug("printing options");
        return None;
    }
    let Some(scope) = crate::warning_pretty::printing_scope(tc, "CoverageIssue") else {
        debug("no printing scope");
        return None;
    };
    let Some(fname) = crate::warning_pretty::qname_in_scope(tc, &scope, f) else {
        debug("the function's name not in scope");
        return None;
    };
    // `nfv = size <$> lookupSection m` for `f`'s module: Γ's entries, which
    // lead the patterns of a definition checked flattened (the coverage
    // checker runs only in the empty context, `coverage::coverage_check`).
    let module = tc.st.side.intern_module(tc.st.terms.qname(f).module_name.clone());
    let nfv = tc.st.section_size(module);
    let flat = tc.env.cold.flattened_names.as_ref().map_or(0, |ns| ns.len());
    if nfv != flat {
        debug(&format!("the module's {nfv} parameters are not the {flat} the clauses were checked under"));
        return None;
    }
    let mut ps = crate::interaction::goals::PrintState::default();
    // The cases' names carry `nameAspects`' regions, as upstream's info
    // buffer shows them ([`crate::interaction::abs_to_con::message_def_site_files`]).
    ps.def_site_files = crate::interaction::abs_to_con::message_def_site_files();
    let mut cases = Vec::with_capacity(r.missing().len());
    for m in r.missing() {
        if m.unanalysed {
            debug("an unanalysed missing case");
            return None;
        }
        let Some(pats) = split_origins(tc, m.pats.clone(), opts.postfix_projections) else {
            debug("a dot pattern under a constructor");
            return None;
        };
        let d = match crate::interaction::make_case::pretty_missing_clause(
            tc, f, &scope, opts, &mut ps, nfv, &m.tel, &pats,
        ) {
            Ok(d) => d,
            Err(e) => {
                debug(&format!("a missing case does not print: {e:?}"));
                return None;
            }
        };
        cases.push(d);
    }
    if cases.is_empty() {
        debug("no missing case");
        return None;
    }
    let mut ws = pwords("Incomplete pattern matching for");
    // `prettyTCM f <> "."`.
    ws.push(crate::interaction::abs_to_con::pretty_tcm_qname(tc, f, text(fname.clone())).beside(text(".")));
    ws.extend(pwords("Missing cases:"));
    let body = vcat([fsep(ws), nest(2, vcat(cases))]);
    Some((
        agda_syntax::common::pretty::render_noted(&body),
        crate::warning_pretty::definition_context(tc.st, f, &fname),
    ))
}

/// The origins `computeNeighbourhood` gives the patterns a split makes
/// (`Coverage.hs:1096-1100`), which this port's coverage checker records only
/// for `Cmd_make_case`: every constructor pattern of a missing case was made
/// by a split, so it is `PatOSplit`, its arguments `hiddenInserted` and its
/// variables `PatOSplitArg`.  Only the printers read them (`reifyConP`'s
/// `ConOSplit`, `AbstractToConcrete`'s binding passes), so they are put back
/// here, on a copy that is printed and dropped.
///
/// `None` for a dot pattern under a constructor: there upstream's is a split
/// variable the unifier instantiated, still `PatOSplitArg x`, and printed as
/// the variable `x` (`reifyDotP` under `--keep-pattern-variables`;
/// `test/Fail/Issue1384`'s `c`), whose name this port did not keep.
///
/// Likewise the origin of a copattern split's projection: `splitResultRecord`
/// reads it "from the user's lips" (`Coverage.hs:1543`, `projOrigin <- ifM
/// (optPostfixProjections <$> pragmaOptions) (return ProjPostfix) (return
/// ProjPrefix)`), where this port's splitter fixes `ProjPostfix`
/// (`coverage::split`).  The coverage checker runs under the module's own
/// options, which are the ones printed under (`postfix`).
fn split_origins(
    tc: &mut Tc<'_>,
    mut pats: Vec<agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>>,
    postfix: bool,
) -> Option<Vec<agda_syntax::common::NamedArg<crate::syntax_internal::DeBruijnPattern>>> {
    use crate::syntax_internal::{PatOrigin, Pattern, PatternInfo};
    use agda_syntax::common::ProjOrigin;
    let split = tc.st.terms.intern_pattern_info(PatternInfo { origin: PatOrigin::PatOSplit, as_names: Vec::new() });
    let mut work: Vec<&mut crate::syntax_internal::DeBruijnPattern> =
        pats.iter_mut().map(|p| &mut p.thing.thing).collect();
    while let Some(p) = work.pop() {
        if let Pattern::ProjP(o, _) = p {
            *o = if postfix { ProjOrigin::ProjPostfix } else { ProjOrigin::ProjPrefix };
        }
        if let Pattern::ConP(_, cpi, args) = p {
            cpi.info = split;
            for a in args.iter_mut() {
                a.info.origin = if agda_syntax::common::visible(&a.info.hiding) {
                    agda_syntax::common::Origin::UserWritten
                } else {
                    agda_syntax::common::Origin::Inserted
                };
                if let Pattern::VarP(i, x) | Pattern::IApplyP(i, _, _, x) = &mut a.thing.thing {
                    *i = tc.st.terms.intern_pattern_info(PatternInfo {
                        origin: PatOrigin::PatOSplitArg(x.name),
                        as_names: Vec::new(),
                    });
                }
                if matches!(a.thing.thing, Pattern::DotP(..)) {
                    return None;
                }
                work.push(&mut a.thing.thing);
            }
        }
    }
    Some(pats)
}

/// `Coverage.hs:229-245`:
///
/// ```haskell
/// let (noexclauses, exclauses) = partitionEithers $
///       zipWith (\ i c -> if i `IntSet.member` noex then Left c else Right c) [0..] cs1
/// List1.unlessNull (filter (null . clauseCatchall) noexclauses) \ noexclauses -> do
///     setCurrentRange (fmap clauseLHSRange noexclauses) $
///       warning $ CoverageNoExactSplit f noexclauses
/// forM_ exclauses \ c -> case clauseCatchall c of
///     YesCatchall r | not (null r)
///       -> setCurrentRange r $ warning $ UselessPragma r $ "Superfluous CATCHALL pragma"
///     _ -> pure ()
/// ```
///
/// `CoverageNoExactSplit` is raised whatever the options; it is printed (or,
/// under `-Werror`, fatal) only when `--exact-split` has put it in the
/// warning set, which is the reporting boundary's business.  Its body lists
/// each clause as `prettyTCM (NamedClause f True c)`, which needs the
/// internal-to-concrete printer this port does not have: only the sentence
/// above the list is printed.  Both carry `checkFunDefS`' frame, as
/// [`warn_unreachable_clauses`] does.
fn warn_exact_split(
    tc: &mut Tc<'_>,
    f: QNameId,
    clauses: &[Clause],
    r: &crate::coverage::CoverResult,
) {
    use agda_syntax::common::Catchall;
    let context = || -> Box<str> {
        crate::warning_pretty::definition_context(tc.st, f, &tc.st.terms.qname(f).name.to_string()).into()
    };
    let context = context();
    let noex: Vec<&Clause> = clauses
        .iter()
        .enumerate()
        .filter(|(i, c)| {
            r.no_exact_clauses.contains(i) && matches!(c.catchall, Catchall::NoCatchall)
        })
        .map(|(_, c)| c)
        .collect();
    if !noex.is_empty() {
        let src_range = agda_syntax::position::fuse_ranges(noex.iter().map(|c| c.lhs_range.clone()));
        let range = tc.st.side.intern_range(src_range.clone());
        let clause = if noex.len() == 1 { "clause" } else { "clauses" };
        tc.st.warn(crate::monad::state::TCWarning {
            deferred: false,
            terms: crate::monad::state::PrintedTerms::No,
            name: "CoverageNoExactSplit",
            range,
            message: format!(
                "Exact splitting is enabled, but the following {clause} could not be \
                 preserved as definitional equalities in the translation to a case tree:"
            )
            .into(),
            context: Some(context.clone()),
        });
        // `CoverageNoExactSplit{} -> catchallHighlighting $ getRange w`:
        // `continuousPerLine` of `setCurrentRange (fmap clauseLHSRange
        // noexclauses)` (`Generate.hs:681, 697`, `Coverage.hs:238`).
        crate::interaction::highlighting::log_warning(
            tc,
            "CoverageNoExactSplit",
            crate::interaction::highlighting::other_aspect(
                src_range.continuous_per_line(),
                agda_syntax::common::aspect::OtherAspect::CatchallClause,
            ),
        );
    }
    for (i, c) in clauses.iter().enumerate() {
        if r.no_exact_clauses.contains(&i) {
            continue;
        }
        if let Catchall::YesCatchall(cr) = &c.catchall {
            if !cr.is_none() {
                let range = tc.st.side.intern_range(cr.clone());
                tc.st.warn(crate::monad::state::TCWarning {
                    deferred: false,
                    terms: crate::monad::state::PrintedTerms::No,
                    name: "UselessPragma",
                    range,
                    message: "Superfluous CATCHALL pragma".into(),
                    context: Some(context.clone()),
                });
                // `UselessPragma r _ -> deadcodeHighlighting r`.
                crate::interaction::highlighting::log_warning(
                    tc,
                    "UselessPragma",
                    crate::interaction::highlighting::other_aspect(
                        cr.continuous(),
                        agda_syntax::common::aspect::OtherAspect::Deadcode,
                    ),
                );
            }
        }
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
            // Unused (see above); the live site records the warning instead.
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
    compile_definition_(tc, d, cov, true)
}

/// [`compile_definition`]; `record_exprs: false` for an alias `f = e`,
/// whose case tree upstream's `checkAlias` sets to `Done [] v` directly
/// (`Rules/Def.hs:211`), never through `translateCompiledClauses`, so a
/// record-expression body is not turned into copatterns.
pub fn compile_definition_(
    tc: &mut Tc<'_>,
    d: DefId,
    cov: CoverageCheck,
    record_exprs: bool,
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
    let (cc, generated) = compile_clauses_generating_(tc, mt, &clauses, record_exprs)?;
    if std::env::var_os("RAGDA_CC_DEBUG").is_some() {
        eprintln!("compiled clauses: {cc:?}");
    }
    // `addClauses f [cl]` (`createMissingHCompClause`): the generated clauses
    // join the definition's own, after them.
    if !generated.is_empty() {
        let mut all = clauses.clone();
        all.extend(generated);
        tc.st
            .patch_defn(d, DefnPatch::FunClauses(all.into_boxed_slice()));
    }
    // `updateDefCopatternLHS (const $ hasProjectionPatterns cc)`
    // (`Rules/Def.hs:463`): a record expression translated to copatterns
    // makes the definition a copattern definition (its reductions are
    // `CopatternReductions`, and conversion and the unifier treat a stuck
    // application of it as one a projection may unblock).  The clause scan
    // in `rules::def` already set the flag for written copatterns; only the
    // translation can add to it here.
    if cc.has_projection_patterns()
        && tc.st.definition(d).is_some_and(|def| !def.copattern_lhs)
    {
        tc.st.patch_defn(d, DefnPatch::DefCopatternLHS(true));
    }
    let id = tc.st.add_cc(cc);
    tc.st.patch_defn(d, DefnPatch::FunCompiled(Some(id)));
    Ok(Some(id))
}

/// `compileWithSplitTree` and `compile` (`CompiledClause/Compile.hs:103-160`),
/// as one iterative walk.
///
/// ```haskell
/// compileWithSplitTree t cs = case t of
///   SplitAt i lz ts -> Case i $ compiles lz ts $ splitOn (natSize ts == 1) (unArg i) cs
///         -- if there is just one case, we force expansion of catch-alls
///         -- this is needed to generate a sound tree on which we can
///         -- collapse record pattern splits
///   SplittingDone n -> compile cs
///     -- after end of split tree, continue with left-to-right strategy
///   where
///     compiles lz ts br = br{ conBranches = updCons cons, …
///                           , lazyMatch = lazy || lz == LazySplit }
///       updCons = Map.mapWithKey $ \ c cl ->
///         caseMaybe (lookup (SplitCon c) ts) compile compileWithSplitTree <$> cl
///       updLits = … (lookup (SplitLit l) ts) …
///       updCatchall = fmap $ caseMaybe (lookup SplitCatchall ts) compile compileWithSplitTree
///
/// compile (c:cs) = case nextSplit c cs of
///   Just (isRecP, n) -> Case n $ compile <$> splitOn isRecP (unArg n) (c:cs)
///   Nothing -> case body of Just t -> Done no mr xs t; Nothing -> Fail xs
/// ```
///
/// `tree` is the coverage checker's split tree for a user definition
/// (`compileClauses`' `Just (q, t)` arm) and `None` otherwise.  Following it
/// is not an optimisation: the split order decides which equations hold
/// definitionally.  `test/Fail/Issue2964` is the witness — its first clause
/// matches `true` at a type that is only `Bool` once `refl` is matched, so the
/// tree splits on `x` before `refl`, `test .fun Bool false x refl` is stuck,
/// and the `refl` proof of it is rejected.  Left-to-right `nextSplit` splits on
/// the `true` first and accepted it.
///
/// # Deviations
///
/// * Iterative, with an explicit stack: the depth follows the nesting of the
///   patterns, which is user-sized, so it is bounded by memory as upstream's
///   is, not by a depth limit.
/// * `etaBranch` under a tree node is upstream's `__IMPOSSIBLE__` ("we haven't
///   inserted eta matches yet"); `split_on` does not make one either.  Should
///   it, its subtree is compiled left to right.
fn compile(
    tc: &mut Tc<'_>,
    cs: &[Cl],
    tree: Option<&crate::coverage::split_tree::SplitTree>,
    depth: u32,
) -> TCM<CompiledClauses> {
    use crate::coverage::split_tree::{LazySplit, SplitTag, SplitTree};

    enum Work<'t> {
        Visit(Vec<Cl>, Option<&'t SplitTree>, u32),
        /// Rebuild a `Case` whose branch contents are the next results.
        Assemble(Arg<u32>, Box<Case<()>>, usize),
    }

    let mut stack: Vec<Work<'_>> = vec![Work::Visit(cs.to_vec(), tree, depth)];
    let mut out: Vec<CompiledClauses> = Vec::new();
    while let Some(w) = stack.pop() {
        match w {
            Work::Visit(cls, tree, depth) => {
                // `SplitAt i lz ts` follows the tree; `SplittingDone` and no
                // tree at all fall back to `nextSplit`.
                let (n, branches, subtrees, lazy_split) = match tree {
                    Some(SplitTree::SplitAt { arg, lazy, trees }) => {
                        // A clause too short to have position `i` (a
                        // copattern clause next to one that stops early,
                        // `test/Succeed/Issue2833`) becomes a catch-all in
                        // `split_c`, as upstream's `splitC` does.
                        let i = arg.arg as usize;
                        let info = tc.st.terms.arg_info(arg.info).clone();
                        let single = trees.len() == 1;
                        let b = split_on(tc, single, i, &cls)?;
                        (
                            Arg::new(info, arg.arg),
                            b,
                            Some(trees.as_slice()),
                            *lazy == LazySplit::LazySplit,
                        )
                    }
                    _ => match next_split(&tc.st.terms, &cls) {
                        Some((is_rec, n)) => {
                            let b = split_on(tc, is_rec, n.thing as usize, &cls)?;
                            (n, b, None, false)
                        }
                        None => {
                            out.push(compile_leaf(&cls));
                            continue;
                        }
                    },
                };
                let sub = |tag: SplitTag| -> Option<&SplitTree> {
                    subtrees.and_then(|ts| ts.iter().find(|(t, _)| *t == tag).map(|(_, s)| s))
                };
                // The branch groups in `Case::map`'s order: constructors, eta,
                // literals, catch-all; each with the subtree its tag selects.
                let mut tags: Vec<Option<SplitTag>> = Vec::new();
                tags.extend(branches.con_branches.iter().map(|(k, _)| Some(SplitTag::SplitCon(*k))));
                if branches.eta_branch.is_some() {
                    tags.push(None);
                }
                tags.extend(branches.lit_branches.iter().map(|(l, _)| Some(SplitTag::SplitLit(*l))));
                if branches.catchall_branch.is_some() {
                    tags.push(Some(SplitTag::SplitCatchall));
                }
                let mut groups: Vec<Vec<Cl>> = Vec::with_capacity(tags.len());
                let mut shell = branches.map(&mut |g: Vec<Cl>| groups.push(g));
                shell.lazy_match = shell.lazy_match || lazy_split;
                let k = groups.len();
                stack.push(Work::Assemble(n, Box::new(shell), k));
                for (g, tag) in groups.into_iter().zip(tags).rev() {
                    let t = tag.and_then(&sub);
                    stack.push(Work::Visit(g, t, depth + 1));
                }
            }
            Work::Assemble(n, shell, k) => {
                let Some(start) = out.len().checked_sub(k) else {
                    return crate::monad::base::impossible();
                };
                let mut kids = out.split_off(start).into_iter();
                let compiled = shell.map(&mut |()| {
                    kids.next().unwrap_or_else(|| CompiledClauses::Fail(Box::new([])))
                });
                out.push(CompiledClauses::Case(n, Box::new(compiled)));
            }
        }
    }
    match out.pop() {
        Some(cc) if out.is_empty() => Ok(cc),
        _ => crate::monad::base::impossible(),
    }
}

/// `compile`'s `Nothing` arm: every remaining pattern is a variable.
fn compile_leaf(cs: &[Cl]) -> CompiledClauses {
    // It is possible to get more than one clause here, because
    // `expand_catchalls` duplicates them.
    let Some(first) = cs.first() else {
        return CompiledClauses::Fail(Box::new([]));
    };
    let bound: Box<[Arg<Symbol>]> = first
        .pats
        .iter()
        .map(|p| Arg::new(p.info.clone(), pattern_name(&p.thing)))
        .collect();
    // `Done (clNumber c) (clRecursive c) …`: the leaf records which clause its
    // body came from.  `clRecursive` is not known yet (the recursion check
    // runs after compilation, and upstream's `markRecursive` rewrites the
    // leaves with `mapDone`); readers go through the number instead — see
    // `reduce::try_reduce_non_recursive_clause`.
    //
    // ```haskell
    // Nothing -> case clBody c of
    //   Just t  -> Done (clNumber c) (clRecursive c) (map (fmap name) $ clPats c) t
    //   Nothing -> Fail (map (fmap name) $ clPats c)
    //   where
    //     -- If there are more than one clauses, take the first one.
    //     c = headWithDefault __IMPOSSIBLE__ cs
    // ```
    //
    // The *first* clause, body or not.  This used to take the first clause
    // *with* a body, which let a later clause fire where an absurd one comes
    // first: `g false (); g false y = 0` made `g false t` reduce to `0`, and
    // `refl : g false t ≡ 0` was accepted where `agda` is stuck
    // (`scripts/termination-gaps-oracle.sh`, `RejAbsurdLeafFirst`).  Upstream
    // also drops the unreachable `g false y` before compiling (#2723), which
    // this port does not; with the first clause taken, an unreachable clause
    // never wins a leaf, since one that is unreachable comes after a clause
    // reaching the same leaf.
    match first.body {
        Some(t) => CompiledClauses::done(first.number, ClauseRecursive::MaybeRecursive, bound, t),
        None => CompiledClauses::Fail(bound),
    }
}

/// `nextSplit`: which argument to split on next.
///
/// Upstream's rule, in two passes:
///
/// 1. the first position of the *first* clause that does a non-lazy match;
/// 2. failing that, the first position that is a lazy (record) match on which
///    *all* clauses agree (no clause has a catch-all there, so nothing is
///    expanded whatever the flag).
///
/// Returning `None` means every remaining pattern is a variable, so the
/// clauses are done.
///
/// The flag is upstream's `isRecP`, i.e. `properSplit p`:
///
/// ```haskell
/// properSplit (ConP _ cpi _) =
///   Just ((conPRecord cpi && patOrigin (conPInfo cpi) == PatORec) || conPFallThrough cpi)
/// properSplit DefP{} = Just False; LitP{} = Just False; ProjP{} = Just False
/// ```
///
/// It is what `splitOn` receives as `single`, and `single` *forces* catch-all
/// expansion (see [`expand_catchalls`]).  This used to return `false` from the
/// first pass unconditionally, so a fall-through split of a cubical system
/// (`Succeed/Issue3628`) did not expand the later clauses' catch-alls into
/// its branch.
fn next_split(terms: &crate::syntax_internal::Terms, cs: &[Cl]) -> Option<(bool, Arg<u32>)> {
    let first = cs.first()?;
    let proper_split_rec = |p: &Pattern<Symbol>| -> bool {
        match p {
            Pattern::ConP(_, ci, _) => {
                (ci.record
                    && terms.pattern_info(ci.info).origin
                        == crate::syntax_internal::PatOrigin::PatORec)
                    || ci.fall_through
            }
            _ => false,
        }
    };
    // Pass 1: a proper, non-lazy match.
    for (i, p) in first.pats.iter().enumerate() {
        if is_proper_match(&p.thing) && !is_lazy_con(&p.thing) {
            return Some((proper_split_rec(&p.thing), Arg::new(p.info.clone(), i as u32)));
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
            return Some((proper_split_rec(&p.thing), Arg::new(p.info.clone(), i as u32)));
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
    // `mconcat`, i.e. `foldr (<>) mempty`: a **right** fold.  It matters,
    // because `Case`'s `<>` is not symmetric in `fallThrough` -- `combine
    // Nothing _ = Nothing` (the left side's own `Nothing`) but `combine b
    // Nothing = b` -- and `mempty` has `fallThrough = Nothing`.  Folding from
    // the left starts with `mempty <> c1`, which is `Nothing` and stays
    // `Nothing` for good, so no case tree ever fell through: a system's
    // `(k = i1) → …; (i = i0) → …` was stuck on a neutral `k` at `i = i0`
    // instead of taking its second clause (`conPFallThrough`,
    // `Rules/LHS.hs:1270`).
    let expanded = expand_catchalls(tc, single, n, cs)?;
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
                number: cl.number,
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
                        number: cl.number,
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
                        number: cl.number,
                        pats,
                        body: cl.body,
                    },
                ),
            )
        }
        Pattern::LitP(_, l) => Case::lit_case(
            l,
            Cl {
                number: cl.number,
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
    // "Andreas, 2013-03-22: if there is a single case (such as for record
    // splits) we force expansion": `single -> doExpand =<< cs`, where
    //
    // ```haskell
    // doExpand c@(Cl _ _ ps _)
    //   | exCatchallNth ps = map (expand c) expansions ++ [c]
    //   | otherwise = [c]
    // ```
    //
    // and `expansions` are collected from *all* of `cs`, earlier clauses
    // included.  This used to return `cs` unexpanded instead, which is not
    // merely a missed optimisation: a catch-all clause then sat only in the
    // catch-all branch, *behind* every constructor clause, so a later
    // overlapping constructor clause won over an earlier catch-all
    // (`f (mk true) true` took `f (mk _) _` over `f d true`: a wrong
    // accept), and a fall-through system split (`Succeed/Issue3628`) got
    // stuck on the constructor branch with the catch-all unreachable.
    if single {
        let mut expansions: Vec<(Vec<agda_syntax::common::ArgInfo>, Arg<Pattern<Symbol>>)> =
            Vec::new();
        let mut seen: Vec<PatKey> = Vec::new();
        for cl in cs {
            // `notVarNth`: the first `n` patterns and a non-variable `n`th.
            let Some(q) = cl.pats.get(n) else { continue };
            if is_catchall_nth(cl, n) {
                continue;
            }
            let Some(key) = pat_key(&q.thing) else { continue };
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            let ais = cl.pats[..=n].iter().map(|p| p.info.clone()).collect();
            expansions.push((ais, q.clone()));
        }
        let mut out: Vec<Cl> = Vec::with_capacity(cs.len());
        for c in cs {
            // `exCatchallNth`: the `n`th pattern exists and is a variable.
            if c.pats.get(n).is_some() && is_catchall_nth(c, n) {
                for (ais, q) in &expansions {
                    let c_n = ensure_n_patterns(tc, n + 1, ais, c);
                    if let Some(e) = expand_one(tc, n, &c_n, q)? {
                        out.push(e);
                    }
                }
            }
            out.push(c.clone());
        }
        return Ok(out);
    }
    if cs.iter().all(|c| is_catchall_nth(c, n)) {
        return Ok(cs.to_vec());
    }
    // Upstream's recursion, as a loop over the remaining clauses `rest`:
    //
    // ```haskell
    // | all (isCatchallNth . clPats) cs -> cs
    // c : cs | not (isCatchallNth ps) -> c : expandCatchalls False n cs
    //        -- "If there's a DefP clause for this argument later on, then it
    //        -- should take priority over catch-all clauses, so we rotate them
    //        -- out of the way.  DefP clauses are always inserted by the
    //        -- system and should "defeat" user-written inexact patterns."
    //        | (defps@(_:_), rest) <- partition isDefPNth (c:cs)
    //        -> defps ++ expandCatchalls False n rest
    //        | otherwise -> map (expand c) expansions ++ c : expandCatchalls False n cs
    // ```
    let mut out: Vec<Cl> = Vec::with_capacity(cs.len());
    let mut rest: Vec<Cl> = cs.to_vec();
    let mut start = 0usize;
    while start < rest.len() {
        if rest[start..].iter().all(|c| is_catchall_nth(c, n)) {
            out.extend(rest.drain(start..));
            break;
        }
        let c = rest[start].clone();
        if !is_catchall_nth(&c, n) {
            out.push(c);
            start += 1;
            continue;
        }
        let is_defp_nth =
            |cl: &Cl| matches!(cl.pats.get(n).map(|p| &p.thing), Some(Pattern::DefP(..)));
        if rest[start..].iter().any(is_defp_nth) {
            let tail: Vec<Cl> = rest.drain(start..).collect();
            let (defps, others): (Vec<Cl>, Vec<Cl>) = tail.into_iter().partition(is_defp_nth);
            out.extend(defps);
            rest.extend(others);
            continue;
        }
        // Expand into every distinct concrete pattern that appears at
        // position `n` in a *later* clause.
        let mut seen: Vec<PatKey> = Vec::new();
        for later in &rest[start + 1..] {
            let Some(q) = later.pats.get(n) else { continue };
            let Some(key) = pat_key(&q.thing) else {
                continue;
            };
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            // `ensureNPatterns (n + 1) (map getArgInfo $ qs ++ [q]) cl`, with
            // `qs` the later clause's first `n` patterns.
            let ais: Vec<agda_syntax::common::ArgInfo> =
                later.pats[..=n].iter().map(|p| p.info.clone()).collect();
            let c_n = ensure_n_patterns(tc, n + 1, &ais, &c);
            if let Some(e) = expand_one(tc, n, &c_n, q)? {
                out.push(e);
            }
        }
        out.push(c);
        start += 1;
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

/// `ensureNPatterns n ais cl` (`CompiledClause/Compile.hs:440-450`): "Make
/// sure (by eta-expansion) that clause has arity at least @n@".
///
/// ```haskell
/// ensureNPatterns n ais0 cl@(Cl no mr ps b)
///   | m <= 0    = cl
///   | otherwise = Cl no mr (ps ++ ps') (raise m b `apply` args)
///   where k = length ps; ais = drop k ais0; m = n - k
///         ps' = for ais $ \ ai -> Arg ai $ varP "_"
///         args = zipWith (\ i ai -> Arg ai $ var i) (downFrom m) ais
/// ```
///
/// "Andreas, 2016-09-19 issue #2168: Due to varying function arity, some
/// clauses might be eta-contracted.  Thus, we eta-expand them."  Without it a
/// catch-all with fewer patterns than the split position (`P false = λ _ →
/// two`, `Succeed/Issue2168b`) was expanded with no binder for the new
/// position: the leaf returned the unapplied lambda, and the expansion's
/// `v :# raiseS m` landed on the clause's last *existing* variable instead.
fn ensure_n_patterns(
    tc: &mut Tc<'_>,
    n: usize,
    ais0: &[agda_syntax::common::ArgInfo],
    cl: &Cl,
) -> Cl {
    let k = cl.pats.len();
    if n <= k {
        return cl.clone();
    }
    let m = (n - k) as u32;
    let ais = &ais0[k.min(ais0.len())..];
    debug_assert_eq!(ais.len() as u32, m);
    let mut pats = cl.pats.clone();
    for ai in ais {
        pats.push(Arg::new(
            ai.clone(),
            Pattern::VarP(crate::syntax_internal::PatternInfoId(0), agda_utils::intern("_")),
        ));
    }
    let body = cl.body.map(|b| {
        let b = crate::substitute::raise(&mut tc.st.terms, Tier::Persistent, m, b);
        let mut args: Vec<Elim> = Vec::with_capacity(ais.len());
        for (j, ai) in ais.iter().enumerate() {
            let info = tc.st.terms.intern_arg_info(ai.clone());
            let v = tc.st.terms.var(Tier::Persistent, m - 1 - j as u32, &[]);
            args.push(Elim::Apply(info, v));
        }
        crate::substitute::apply_elims(&mut tc.st.terms, Tier::Persistent, b, &args)
    });
    Cl { number: cl.number, pats, body }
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
    Ok(Some(Cl { number: cl.number, pats, body }))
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
                        prio: 0,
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
        /// `__IMPOSSIBLE__` here; we report instead.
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
                    prio: 0,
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
                instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
                instance_key: None,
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
                    universe_check_off: false,
                    termination_off: false,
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
                    universe_check_off: false,
                    n_pars: 0,
                    n_ixs: 0,
                    clause: None,
                    cons: Box::new([QNameId(DCON)]),
                    sort: psort,
                    mutual: None,
                    abstr: IsAbstract::ConcreteDef,
                    path_cons: Box::new([]),
                    transp: None,
                    transp_ix: None,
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
                            like_orig: None,
                        })),
                        flags: FunctionFlags(0),
                        ext_lam: None,
                        with: None,
                        is_kan_op: None,
                        inv: Default::default(),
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

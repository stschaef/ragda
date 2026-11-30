//! `Agda.TypeChecking.Coverage.Match`: does a clause cover a split clause, and
//! if not, which variable must be split next?
//!
//! # What each answer licenses
//!
//! [`Match::Yes`] is the only answer that lets the caller stop: it says the
//! split clause *is* an instance of the given function clause, so every value
//! reaching this branch is handled.  [`Match::No`] says the clause is disjoint
//! from the branch, and [`Match::Block`] says the branch is still too general
//! and names the variables (or the missing projection) that would have to be
//! refined first.
//!
//! Of the three, only `Yes` can cause a wrong accept, so everything that could
//! not be decided is turned into an error rather than into `Yes`.  Concretely,
//! where upstream writes `__IMPOSSIBLE__` because a well-typed pattern cannot
//! have a given shape, and where a decision would need a builtin that has not
//! been bound, this port returns [`TCErr::NotImplemented`] and
//! [`super::cover`] converts that into
//! [`Coverage::CannotDecide`](super::Coverage::CannotDecide).  `No` and
//! `Block` are both safe to be wrong about in the over-rejecting direction:
//! `No` becomes a reported missing case and `Block` becomes another split.
//!
//! # Deviation from the Haskell original
//!
//! * `matchPats` is a fold over an explicit worklist rather than the mutual
//!   recursion `matchPats`/`matchPat`.  Upstream's recursion is as deep as the
//!   patterns are nested, and a split clause's patterns grow one level per
//!   split.  The worklist is a stack whose pop order reproduces upstream's
//!   left-to-right `combine`, so the accumulated [`BlockingVars`] come out in
//!   the same order — which matters, because [`super::split::split_strategy`]
//!   reads that order.
//! * `match` folds `choice` from the right, as upstream does, but only after
//!   scanning left to right for the first unconditional `Yes`; `choice` is
//!   left-dominant and the scan is what reproduces its short-circuit.
//! * `DList` is a `Vec`: the instantiation list is short (one entry per
//!   pattern variable of the clause) and is built once.

use agda_syntax::common::NamedArg;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::syntax_internal::{
    Clause, ConHeadId, ConPatternInfo, LitId, Pattern, PatternInfoId, QNameId, Term,
    Tier,
};

use super::split_pattern::{SplitPatVar, SplitPattern};

/* -------------------------------------------------------------------------- */
/* The answer                                                                 */
/* -------------------------------------------------------------------------- */

/// `BlockedOnResult`: an elimination the split clause is missing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BlockedOnResult {
    /// `BlockedOnProj`: blocked on an unsplit projection.  The flag is
    /// `blockedOnResultOverlap`: there are also matching clauses without an
    /// unsplit copattern.
    BlockedOnProj(bool),
    /// `BlockedOnApply`: blocked on an argument that has not been introduced.
    BlockedOnApply(ApplyOrIApply),
    /// `NotBlockedOnResult`.
    NotBlockedOnResult,
}

/// `ApplyOrIApply`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ApplyOrIApply {
    IsApply,
    IsIApply,
}

/// `BlockingVar`: a variable of the split clause that must be refined.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct BlockingVar {
    /// `blockingVarNo`: the de Bruijn index in the split clause telescope.
    pub var: u32,
    /// `blockingVarCons`: constructors appearing in this position.
    pub cons: Vec<ConHeadId>,
    /// `blockingVarLits`: literals appearing in this position.
    pub lits: Vec<LitId>,
    /// `blockingVarOverlap`: at least one clause has a variable pattern here.
    pub overlap: bool,
    /// `blockingVarLazy`: at least one clause has a lazy pattern here.
    pub lazy: bool,
}

/// `BlockingVars`.
pub type BlockingVars = Vec<BlockingVar>;

/// `setBlockingVarOverlap`.
#[must_use]
pub fn set_blocking_var_overlap(mut x: BlockingVar) -> BlockingVar {
    x.overlap = true;
    x
}

/// `SplitInstantiation`: `(de Bruijn index in the clause, the pattern that
/// position takes in the split clause)`.
pub type SplitInstantiation = Vec<(u32, SplitPattern)>;

/// `Match a`.
#[derive(Clone, Debug)]
pub enum Match<A> {
    /// Matches unconditionally.
    Yes(A),
    /// Definitely does not match.
    No,
    /// Inconclusive.
    Block {
        on_result: BlockedOnResult,
        on_vars: BlockingVars,
    },
}

impl<A> Match<A> {
    /// `fmap`.
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Match<B> {
        match self {
            Match::Yes(a) => Match::Yes(f(a)),
            Match::No => Match::No,
            Match::Block {
                on_result,
                on_vars,
            } => Match::Block {
                on_result,
                on_vars,
            },
        }
    }
    /// True for exactly the variant that licenses "this branch is covered".
    #[must_use]
    pub fn is_yes(&self) -> bool {
        matches!(self, Match::Yes(_))
    }
}

/// The result of matching one clause: the instantiation that turns the
/// clause's patterns into the split clause's.
pub type MatchResult = Match<SplitInstantiation>;

fn blocked_on_constructor(i: u32, c: ConHeadId, ci: &ConPatternInfo) -> MatchResult {
    Match::Block {
        on_result: BlockedOnResult::NotBlockedOnResult,
        on_vars: vec![BlockingVar {
            var: i,
            cons: vec![c],
            lits: Vec::new(),
            overlap: false,
            lazy: ci.lazy,
        }],
    }
}

fn blocked_on_literal(i: u32, l: LitId) -> MatchResult {
    Match::Block {
        on_result: BlockedOnResult::NotBlockedOnResult,
        on_vars: vec![BlockingVar {
            var: i,
            cons: Vec::new(),
            lits: vec![l],
            overlap: false,
            lazy: false,
        }],
    }
}

/* -------------------------------------------------------------------------- */
/* Combining                                                                  */
/* -------------------------------------------------------------------------- */

/// `overlapping`.
fn overlapping(xs: BlockingVars) -> BlockingVars {
    xs.into_iter().map(set_blocking_var_overlap).collect()
}

/// `zipBlockingVars`: left-dominant merge.
fn zip_blocking_vars(xs: BlockingVars, ys: &BlockingVars) -> BlockingVars {
    xs.into_iter()
        .map(|mut x| match ys.iter().find(|y| y.var == x.var) {
            Some(y) => {
                x.cons.extend(y.cons.iter().copied());
                x.lits.extend(y.lits.iter().copied());
                x.overlap = x.overlap || y.overlap;
                x.lazy = x.lazy || y.lazy;
                x
            }
            None => {
                x.overlap = true;
                x
            }
        })
        .collect()
}

/// `setBlockedOnResultOverlap`.
fn set_blocked_on_result_overlap(b: BlockedOnResult) -> BlockedOnResult {
    match b {
        BlockedOnResult::BlockedOnProj(_) => BlockedOnResult::BlockedOnProj(true),
        b => b,
    }
}

/// `anyBlockedOnResult`.
///
/// Upstream `__IMPOSSIBLE__`s when both sides are blocked on the result.  Here
/// that is a `NotImplemented`, because an `__IMPOSSIBLE__` in this port is a
/// panic and the situation is reachable from a copattern clause, which
/// `Rules/LHS` cannot produce but a deserialised interface could.
fn any_blocked_on_result(a: BlockedOnResult, b: BlockedOnResult) -> TCM<BlockedOnResult> {
    use BlockedOnResult::NotBlockedOnResult as N;
    match (a, b) {
        (N, b) => Ok(b),
        (a, N) => Ok(a),
        _ => Err(TCErr::NotImplemented(
            "two result-blocked sub-matches in one pattern vector",
        )),
    }
}

/// `choiceBlockedOnResult`: left-dominant merge.
fn choice_blocked_on_result(a: BlockedOnResult, b: BlockedOnResult) -> BlockedOnResult {
    use BlockedOnResult::*;
    match (a, b) {
        (NotBlockedOnResult, _) => NotBlockedOnResult,
        (BlockedOnProj(o1), BlockedOnProj(o2)) => BlockedOnProj(o1 || o2),
        (BlockedOnProj(_), _) => BlockedOnProj(true),
        (BlockedOnApply(b), _) => BlockedOnApply(b),
    }
}

/// `combine`, as a left fold step.
///
/// `No` is absorbing, `Yes` neutral, `Block` accumulating.  `combine` is
/// associative on all three of those, so folding left reproduces upstream's
/// right-nested `combine` chain — including the order of the accumulated
/// blocking variables, since `xs ++ ys` is appended either way.
fn combine(a: MatchResult, b: MatchResult) -> TCM<MatchResult> {
    Ok(match (a, b) {
        (Match::No, _) | (_, Match::No) => Match::No,
        (Match::Yes(mut xs), Match::Yes(ys)) => {
            xs.extend(ys);
            Match::Yes(xs)
        }
        (Match::Yes(_), b @ Match::Block { .. }) => b,
        (a @ Match::Block { .. }, Match::Yes(_)) => a,
        (
            Match::Block {
                on_result: r,
                on_vars: mut xs,
            },
            Match::Block {
                on_result: s,
                on_vars: ys,
            },
        ) => {
            let on_result = any_blocked_on_result(r, s)?;
            xs.extend(ys);
            Match::Block {
                on_result,
                on_vars: xs,
            }
        }
    })
}

/// `choice m m'`: `m` is one clause's result, `m'` the combined result of the
/// later clauses.  Left-dominant.
fn choice(a: MatchResult, b: MatchResult) -> MatchResult {
    match a {
        Match::Yes(x) => Match::Yes(x),
        Match::No => b,
        Match::Block {
            on_result: r,
            on_vars: xs,
        } => match b {
            Match::Block {
                on_result: s,
                on_vars: ys,
            } => Match::Block {
                on_result: choice_blocked_on_result(r, s),
                on_vars: zip_blocking_vars(xs, &ys),
            },
            Match::Yes(_) => Match::Block {
                on_result: set_blocked_on_result_overlap(r),
                on_vars: overlapping(xs),
            },
            Match::No => Match::Block {
                on_result: r,
                on_vars: xs,
            },
        },
    }
}

/* -------------------------------------------------------------------------- */
/* The matcher                                                                */
/* -------------------------------------------------------------------------- */

/// `match cs ps`: find a clause covering the split clause's patterns.
///
/// On `Yes` the payload is `(clause index, instantiation)`.
pub fn match_clauses(
    tc: &mut Tc<'_>,
    cs: &[Clause],
    ps: &[NamedArg<SplitPattern>],
) -> TCM<Match<(usize, SplitInstantiation)>> {
    // `foldr choice (return No) $ zipWith matchIt [0..] cs`, with upstream's
    // short circuit: `choice (Yes a) _ = Yes a`, so the fold never looks past
    // the first clause that matches unconditionally.  Scan forward for it,
    // remembering the `Block`s, then fold those back from the right.
    let mut blocks: Vec<Match<(usize, SplitInstantiation)>> = Vec::new();
    let mut tail: Match<(usize, SplitInstantiation)> = Match::No;
    for (i, c) in cs.iter().enumerate() {
        match match_clause(tc, ps, c)? {
            Match::Yes(s) => {
                tail = Match::Yes((i, s));
                break;
            }
            Match::No => {}
            Match::Block {
                on_result,
                on_vars,
            } => blocks.push(Match::Block {
                on_result,
                on_vars,
            }),
        }
    }
    let mut acc = tail;
    for b in blocks.into_iter().rev() {
        acc = choice_indexed(b, acc);
    }
    Ok(acc)
}

/// `choice` at the payload `match` uses.  The payload is never inspected by
/// `choice`, so this is [`choice`] with the type changed.
fn choice_indexed(
    a: Match<(usize, SplitInstantiation)>,
    b: Match<(usize, SplitInstantiation)>,
) -> Match<(usize, SplitInstantiation)> {
    // Re-use `choice` by moving the payload out and back.
    match (a, b) {
        (Match::Yes(x), _) => Match::Yes(x),
        (Match::No, b) => b,
        (
            Match::Block {
                on_result,
                on_vars,
            },
            b,
        ) => {
            let a: MatchResult = Match::Block {
                on_result,
                on_vars,
            };
            let payload = match &b {
                Match::Yes(x) => Some(x.clone()),
                _ => None,
            };
            let b2: MatchResult = match b {
                Match::Yes(_) => Match::Yes(Vec::new()),
                Match::No => Match::No,
                Match::Block {
                    on_result,
                    on_vars,
                } => Match::Block {
                    on_result,
                    on_vars,
                },
            };
            match choice(a, b2) {
                Match::Yes(_) => Match::Yes(payload.expect("Yes came from b")),
                Match::No => Match::No,
                Match::Block {
                    on_result,
                    on_vars,
                } => Match::Block {
                    on_result,
                    on_vars,
                },
            }
        }
    }
}

/// `matchClause`.
pub fn match_clause(
    tc: &mut Tc<'_>,
    qs: &[NamedArg<SplitPattern>],
    c: &Clause,
) -> TCM<MatchResult> {
    match_pats(tc, &c.named_pats, qs)
}

/// One job on the worklist: either a pattern pair to decide, or the
/// "leftover" verdict for a pattern vector whose two sides had different
/// lengths.
enum Job {
    Pair(Pattern<u32>, SplitPattern),
    Leftover(MatchResult),
}

/// `matchPats ps qs`: does a function clause with patterns `ps` cover a split
/// clause with patterns `qs`?
pub fn match_pats<X: DeBruijnView + Clone>(
    tc: &mut Tc<'_>,
    ps: &[NamedArg<Pattern<X>>],
    qs: &[NamedArg<SplitPattern>],
) -> TCM<MatchResult> {
    let mut work: Vec<Job> = Vec::new();
    push_frame_generic(&mut work, ps, qs)?;
    run(tc, work)
}

/// What `matchPat` needs of a clause pattern's variable payload: its de Bruijn
/// index.  Upstream this is the `DeBruijn a` constraint and
/// `fromMaybe __IMPOSSIBLE__ (deBruijnView x)`.
pub trait DeBruijnView {
    fn de_bruijn_view(&self) -> Option<u32>;
}

impl DeBruijnView for crate::syntax_internal::DBPatVar {
    fn de_bruijn_view(&self) -> Option<u32> {
        Some(self.index)
    }
}

impl DeBruijnView for SplitPatVar {
    fn de_bruijn_view(&self) -> Option<u32> {
        Some(self.index)
    }
}

impl DeBruijnView for u32 {
    fn de_bruijn_view(&self) -> Option<u32> {
        Some(*self)
    }
}

/// Erase the clause pattern's variable payload down to its de Bruijn index, so
/// that the worklist has one element type.
fn erase<X: DeBruijnView + Clone>(p: &Pattern<X>) -> TCM<Pattern<u32>> {
    // Iterative, for the same reason everything else here is.
    enum Task<'a, X> {
        Visit(&'a Pattern<X>),
        Assemble(Shell, usize),
    }
    enum Shell {
        Con(
            ConHeadId,
            Box<ConPatternInfo>,
            Vec<agda_syntax::common::Arg<Option<agda_syntax::common::NamedName>>>,
        ),
        Def(
            PatternInfoId,
            QNameId,
            Vec<agda_syntax::common::Arg<Option<agda_syntax::common::NamedName>>>,
        ),
    }
    fn shells<X>(
        ps: &[NamedArg<Pattern<X>>],
    ) -> Vec<agda_syntax::common::Arg<Option<agda_syntax::common::NamedName>>> {
        ps.iter()
            .map(|q| agda_syntax::common::Arg::new(q.info.clone(), q.thing.name.clone()))
            .collect()
    }
    fn rewrap(
        ws: Vec<agda_syntax::common::Arg<Option<agda_syntax::common::NamedName>>>,
        kids: Vec<Pattern<u32>>,
    ) -> Box<[NamedArg<Pattern<u32>>]> {
        ws.into_iter()
            .zip(kids)
            .map(|(w, k)| {
                agda_syntax::common::Arg::new(
                    w.info,
                    agda_syntax::common::Named {
                        name: w.thing,
                        thing: k,
                    },
                )
            })
            .collect()
    }

    let mut tasks: Vec<Task<'_, X>> = vec![Task::Visit(p)];
    let mut out: Vec<Pattern<u32>> = Vec::new();
    while let Some(t) = tasks.pop() {
        match t {
            Task::Visit(Pattern::VarP(i, x)) => {
                let Some(k) = x.de_bruijn_view() else {
                    return Err(TCErr::NotImplemented(
                        "a clause pattern variable with no de Bruijn index",
                    ));
                };
                out.push(Pattern::VarP(*i, k));
            }
            Task::Visit(Pattern::IApplyP(i, u, v, x)) => {
                let Some(k) = x.de_bruijn_view() else {
                    return Err(TCErr::NotImplemented(
                        "a clause path pattern variable with no de Bruijn index",
                    ));
                };
                out.push(Pattern::IApplyP(*i, *u, *v, k));
            }
            Task::Visit(Pattern::DotP(i, u)) => out.push(Pattern::DotP(*i, *u)),
            Task::Visit(Pattern::LitP(i, l)) => out.push(Pattern::LitP(*i, *l)),
            Task::Visit(Pattern::ProjP(o, d)) => out.push(Pattern::ProjP(*o, *d)),
            Task::Visit(Pattern::ConP(c, ci, ps)) => {
                tasks.push(Task::Assemble(
                    Shell::Con(*c, ci.clone(), shells(ps)),
                    ps.len(),
                ));
                for q in ps.iter().rev() {
                    tasks.push(Task::Visit(&q.thing.thing));
                }
            }
            Task::Visit(Pattern::DefP(i, d, ps)) => {
                tasks.push(Task::Assemble(Shell::Def(*i, *d, shells(ps)), ps.len()));
                for q in ps.iter().rev() {
                    tasks.push(Task::Visit(&q.thing.thing));
                }
            }
            Task::Assemble(shell, n) => {
                let kids = out.split_off(out.len() - n);
                out.push(match shell {
                    Shell::Con(c, ci, ws) => Pattern::ConP(c, ci, rewrap(ws, kids)),
                    Shell::Def(i, d, ws) => Pattern::DefP(i, d, rewrap(ws, kids)),
                });
            }
        }
    }
    Ok(out.pop().expect("one root"))
}

/// Push one pattern-vector comparison onto the worklist.
///
/// The leftover job is pushed *first* so that it pops *last*, which is where
/// upstream's right-nested `combine` puts it.
fn push_frame_generic<X: DeBruijnView + Clone>(
    work: &mut Vec<Job>,
    ps: &[NamedArg<Pattern<X>>],
    qs: &[NamedArg<SplitPattern>],
) -> TCM<()> {
    let n = ps.len().min(qs.len());
    if ps.len() > qs.len() {
        // `matchPats (p:ps) []`: the clause has more (co)patterns than the
        // split clause, so we have to introduce or split on them.
        let p = &ps[n];
        let job = match p.thing.thing.is_proj() {
            // `blockedOnProjection`.
            Some(_) => Match::Block {
                on_result: BlockedOnResult::BlockedOnProj(false),
                on_vars: Vec::new(),
            },
            // `blockedOnApplication`.
            None => Match::Block {
                on_result: BlockedOnResult::BlockedOnApply(
                    if matches!(p.thing.thing, Pattern::IApplyP(..)) {
                        ApplyOrIApply::IsIApply
                    } else {
                        ApplyOrIApply::IsApply
                    },
                ),
                on_vars: Vec::new(),
            },
        };
        work.push(Job::Leftover(job));
    } else if qs.len() > ps.len() {
        // `matchPats [] qs`: Agda issues #842 / #1986.  Extra *argument*
        // patterns in the split clause are simply dropped (the clause is
        // eta-expanded); extra *projection* patterns are not, because a
        // catchall for copatterns is inconsistent.
        let has_proj = qs[n..].iter().any(|q| q.thing.thing.is_proj().is_some());
        work.push(Job::Leftover(if has_proj {
            Match::No
        } else {
            Match::Yes(Vec::new())
        }));
    }
    // Pushed in reverse so that they pop in source order.
    for (p, q) in ps[..n].iter().zip(qs[..n].iter()).rev() {
        work.push(Job::Pair(
            erase(&p.thing.thing)?,
            q.thing.thing.clone(),
        ));
    }
    Ok(())
}

/// Push a comparison of already-erased sub-patterns.
///
/// Takes the sub-patterns by value and *moves* them into the jobs.  Cloning
/// them (as this once did) copied every sub-pattern's whole subtree at every
/// level, so matching a constructor pattern of depth `d` cost `O(d²)`
/// allocations instead of `O(d)`; with `d` matches per split tree that was
/// cubic, and `Fail/TerminationFailureSlowerWithHigherCutoff` (a 150-deep
/// `s s s …` pattern) spent ~70% of its time in `malloc`/`free` here.
/// Upstream's Haskell shares the sub-patterns, so this is its cost.
fn push_frame(
    work: &mut Vec<Job>,
    ps: Box<[NamedArg<Pattern<u32>>]>,
    qs: Box<[NamedArg<SplitPattern>]>,
) {
    let n = ps.len().min(qs.len());
    if ps.len() > qs.len() {
        let p = &ps[n];
        let job = match p.thing.thing.is_proj() {
            Some(_) => Match::Block {
                on_result: BlockedOnResult::BlockedOnProj(false),
                on_vars: Vec::new(),
            },
            None => Match::Block {
                on_result: BlockedOnResult::BlockedOnApply(
                    if matches!(p.thing.thing, Pattern::IApplyP(..)) {
                        ApplyOrIApply::IsIApply
                    } else {
                        ApplyOrIApply::IsApply
                    },
                ),
                on_vars: Vec::new(),
            },
        };
        work.push(Job::Leftover(job));
    } else if qs.len() > ps.len() {
        let has_proj = qs[n..].iter().any(|q| q.thing.thing.is_proj().is_some());
        work.push(Job::Leftover(if has_proj {
            Match::No
        } else {
            Match::Yes(Vec::new())
        }));
    }
    let mut ps = ps.into_vec();
    let mut qs = qs.into_vec();
    ps.truncate(n);
    qs.truncate(n);
    // Pushed in reverse so that they pop in source order.
    for (p, q) in ps.into_iter().zip(qs).rev() {
        work.push(Job::Pair(p.thing.thing, q.thing.thing));
    }
}

/// Drain the worklist, folding the results with [`combine`].
fn run(tc: &mut Tc<'_>, mut work: Vec<Job>) -> TCM<MatchResult> {
    let mut acc: MatchResult = Match::Yes(Vec::new());
    while let Some(job) = work.pop() {
        let r = match job {
            Job::Leftover(r) => r,
            Job::Pair(p, q) => match_pat(tc, &mut work, p, q)?,
        };
        if matches!(r, Match::No) {
            // `No` is absorbing, and upstream's `combine` never evaluates the
            // rest of the chain once it sees one.
            return Ok(Match::No);
        }
        acc = combine(acc, r)?;
        if matches!(acc, Match::No) {
            return Ok(Match::No);
        }
    }
    Ok(acc)
}

/// `matchPat p q`: does the clause pattern `p` cover the split pattern `q`?
///
/// Sub-comparisons are pushed onto `work` rather than recursed into; they pop
/// before the rest of the enclosing vector, which is where upstream's
/// `matchPats ps qs `combine` matchPats ps' qs'` puts them.
fn match_pat(
    tc: &mut Tc<'_>,
    work: &mut Vec<Job>,
    p: Pattern<u32>,
    q: SplitPattern,
) -> TCM<MatchResult> {
    match p {
        // A variable pattern covers anything, and records what it was
        // instantiated to.
        Pattern::VarP(_, x) | Pattern::IApplyP(_, _, _, x) => Ok(Match::Yes(vec![(x, q)])),

        // Agda issue #1333: a dot pattern in the *clause* is determined by the
        // rest of the match, so it always covers.  Putting `Yes [q]` here
        // instead would be wrong.
        Pattern::DotP(..) => Ok(Match::Yes(Vec::new())),

        Pattern::LitP(_, l) => match q {
            Pattern::VarP(_, x) => {
                if x.excluded_lits.contains(&l) {
                    // The split has already ruled this literal out here.
                    Ok(Match::No)
                } else {
                    Ok(blocked_on_literal(x.index, l))
                }
            }
            q => match is_lit_p(tc, &q)? {
                Some(l2) if l2 == l => Ok(Match::Yes(Vec::new())),
                _ => Ok(Match::No),
            },
        },

        Pattern::ProjP(_, d) => match q {
            Pattern::ProjP(_, d2) => {
                // ```haskell
                // ProjP _ d -> case q of
                //   ProjP _ d' -> do
                //     d <- getOriginalProjection d
                //     if d == d' then ... else No
                // ```
                //
                // The two sides come from different places and need not spell
                // the projection the same way: the *clause* pattern carries
                // the name the user wrote (`rules::lhs`'s
                // `disambiguate_projection` returns the candidate `d0`,
                // exactly as upstream does), while the *split* pattern carries
                // the field name out of `_recFields`.  `open R` and a module
                // application both make those differ.  Resolving through
                // `projOrig` is what makes them meet.
                if original_projection(tc, d) == original_projection(tc, d2) {
                    Ok(Match::Yes(Vec::new()))
                } else {
                    Ok(Match::No)
                }
            }
            // Agda issue #7753: not impossible.
            Pattern::VarP(..) => Ok(Match::No),
            _ => Err(TCErr::NotImplemented(
                "a projection pattern against a non-projection split pattern",
            )),
        },

        Pattern::ConP(c, ci, ps) => {
            // Agda issue #4179: an inferred literal in this position has to be
            // turned into a constructor pattern first.
            let q = un_dot_p(tc, q)?;
            let q = un_lit_p(tc, q)?;
            match q {
                Pattern::VarP(_, x) => Ok(blocked_on_constructor(x.index, c, &ci)),
                Pattern::IApplyP(_, _, _, x) => Ok(blocked_on_constructor(x.index, c, &ci)),
                Pattern::ConP(c2, _, qs) => {
                    if c == c2 {
                        push_frame(work, ps, qs);
                        // The sub-results are folded in by `run`; this pattern
                        // itself contributes nothing.
                        Ok(Match::Yes(Vec::new()))
                    } else {
                        Ok(Match::No)
                    }
                }
                Pattern::DotP(..) | Pattern::DefP(..) => Ok(Match::No),
                // Excluded by typing and by `un_lit_p`.
                Pattern::LitP(..) | Pattern::ProjP(..) => Err(TCErr::NotImplemented(
                    "a constructor pattern against a literal or projection split pattern",
                )),
            }
        }

        Pattern::DefP(_, d, ps) => {
            let q = un_dot_p(tc, q)?;
            match q {
                Pattern::DefP(_, d2, qs) => {
                    if d == d2 {
                        push_frame(work, ps, qs);
                        Ok(Match::Yes(Vec::new()))
                    } else {
                        Ok(Match::No)
                    }
                }
                Pattern::VarP(..)
                | Pattern::ConP(..)
                | Pattern::DotP(..)
                | Pattern::LitP(..) => Ok(Match::No),
                Pattern::ProjP(..) | Pattern::IApplyP(..) => Err(TCErr::NotImplemented(
                    "a defined pattern against a projection or path split pattern",
                )),
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Unfolding dot patterns and literals                                        */
/* -------------------------------------------------------------------------- */

/// `getOriginalProjection q`.
///
/// Upstream is `projOrig . fromMaybe __IMPOSSIBLE__ <$> isProjection q`, which
/// insists the name *is* a projection.  Here a non-projection is its own
/// original: the identity on every input upstream would accept, and total on
/// the rest.  (`termination::term_check` has the same helper, privately; it is
/// four lines and neither module owns the other.)
fn original_projection(tc: &Tc<'_>, q: crate::syntax_internal::QNameId) -> crate::syntax_internal::QNameId {
    let Some(def) = tc.st.def_id(q).and_then(|i| tc.st.definition(i)) else {
        return q;
    };
    match &def.the_def {
        crate::monad::state::Defn::Function(f) => {
            f.projection.as_ref().and_then(|p| p.orig).unwrap_or(q)
        }
        _ => q,
    }
}

/// `unDotP`: unfold one level of a dot pattern into a proper pattern.
pub fn un_dot_p(tc: &mut Tc<'_>, p: SplitPattern) -> TCM<SplitPattern> {
    let Pattern::DotP(i, v) = p else {
        return Ok(p);
    };
    let v = crate::reduce::reduce(tc, v)?;
    Ok(match tc.st.terms.view(v) {
        Term::Var(k, es) if tc.st.terms.elims(Tier::of(v.raw()), es).is_empty() => {
            super::split_pattern::var_pat(k)
        }
        Term::Con(c, _, es) => {
            let es: Vec<crate::syntax_internal::Elim> =
                tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
            let Some(args) = crate::conversion::all_apply_elims(&es) else {
                // `mustAllApplyElims` is `__IMPOSSIBLE__` upstream.
                return Err(TCErr::NotImplemented(
                    "a dotted constructor applied to a projection",
                ));
            };
            let ps: Box<[NamedArg<SplitPattern>]> = args
                .iter()
                .map(|(vi, u)| {
                    let info = tc.st.terms.arg_info(*vi).clone();
                    agda_syntax::common::Arg::new(
                        info,
                        agda_syntax::common::unnamed(Pattern::DotP(i, *u)),
                    )
                })
                .collect();
            Pattern::ConP(
                c,
                crate::rules::lhs::unify::con_pattern_info(false, None),
                ps,
            )
        }
        Term::Lit(l) => Pattern::LitP(PatternInfoId(0), l),
        _ => Pattern::DotP(i, v),
    })
}

/// `isLitP`.
pub fn is_lit_p(tc: &mut Tc<'_>, p: &SplitPattern) -> TCM<Option<LitId>> {
    // The `suc` chain is walked iteratively: it is as long as the literal is
    // big, which is user-controlled.
    let mut depth: u64 = 0;
    let mut cur = p.clone();
    loop {
        match cur {
            Pattern::LitP(_, l) => return Ok(add_nat(tc, l, depth)),
            Pattern::DotP(_, u) => {
                let u = crate::reduce::reduce(tc, u)?;
                return Ok(match tc.st.terms.view(u) {
                    Term::Lit(l) => add_nat(tc, l, depth),
                    _ => None,
                });
            }
            Pattern::ConP(c, _, ref args) => {
                let name = tc.st.terms.con_head(c).name;
                let zero = crate::monad::builtin::get_builtin_name(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinZero,
                );
                let suc = crate::monad::builtin::get_builtin_name(
                    tc.st,
                    agda_syntax::builtin::BuiltinId::BuiltinSuc,
                );
                if args.is_empty() {
                    if Some(name) == zero {
                        let l = tc
                            .st
                            .terms
                            .intern_literal(agda_syntax::literal::Literal::LitNat(
                                depth.into(),
                            ));
                        return Ok(Some(l));
                    }
                    return Ok(None);
                }
                if args.len() == 1
                    && agda_syntax::common::visible(&args[0].info)
                    && agda_syntax::common::is_relevant(&args[0].info)
                    && Some(name) == suc
                {
                    depth += 1;
                    let next = args[0].thing.thing.clone();
                    cur = next;
                    continue;
                }
                return Ok(None);
            }
            _ => return Ok(None),
        }
    }
}

/// `inc` applied `n` times, refusing anything that is not a natural.
fn add_nat(tc: &mut Tc<'_>, l: LitId, n: u64) -> Option<LitId> {
    if n == 0 {
        return Some(l);
    }
    let agda_syntax::literal::Literal::LitNat(k) = tc.st.terms.literal(l).into_owned() else {
        // Upstream's `inc` is `__IMPOSSIBLE__` on a non-natural.  Answering
        // `None` here only makes `matchPat` answer `No`, which is the
        // over-rejecting direction.
        return None;
    };
    let sum = k + num_bigint::BigInt::from(n);
    Some(
        tc.st
            .terms
            .intern_literal(agda_syntax::literal::Literal::LitNat(sum)),
    )
}

/// `unLitP`: turn a non-negative natural literal pattern into `suc (... zero)`
/// so that it can be compared with a constructor pattern.
///
/// Only one level, exactly as upstream: `constructorForm (Lit n)` gives
/// `suc (Lit (n-1))`, so this does not build an `n`-deep pattern.
pub fn un_lit_p(tc: &mut Tc<'_>, p: SplitPattern) -> TCM<SplitPattern> {
    let Pattern::LitP(i, l) = p else {
        return Ok(p);
    };
    let is_nonneg_nat = matches!(
        &*tc.st.terms.literal(l),
        agda_syntax::literal::Literal::LitNat(n) if *n >= num_bigint::BigInt::from(0)
    );
    if !is_nonneg_nat {
        return Ok(Pattern::LitP(i, l));
    }
    let v = tc.st.terms.lit(Tier::Scratch, l);
    let cf = crate::monad::builtin::constructor_form(tc, v);
    let Term::Con(c, _, es) = tc.st.terms.view(cf) else {
        // `constructorForm` leaves the literal alone when `ZERO`/`SUC` are not
        // bound.  Upstream `__IMPOSSIBLE__`s because it has already checked;
        // here, leaving the literal pattern alone makes `matchPat` answer
        // `No`, which is the over-rejecting direction.
        return Ok(Pattern::LitP(i, l));
    };
    let es: Vec<crate::syntax_internal::Elim> = tc.st.terms.elims(Tier::of(cf.raw()), es).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(Pattern::LitP(i, l));
    };
    let mut ps: Vec<NamedArg<SplitPattern>> = Vec::with_capacity(args.len());
    for (vi, u) in &args {
        let Term::Lit(l2) = tc.st.terms.view(*u) else {
            // `toP` is `__IMPOSSIBLE__` on anything but a literal.
            return Ok(Pattern::LitP(i, l));
        };
        let info = tc.st.terms.arg_info(*vi).clone();
        ps.push(agda_syntax::common::Arg::new(
            info,
            agda_syntax::common::unnamed(Pattern::LitP(i, l2)),
        ));
    }
    Ok(Pattern::ConP(
        c,
        crate::rules::lhs::unify::con_pattern_info(false, None),
        ps.into_boxed_slice(),
    ))
}


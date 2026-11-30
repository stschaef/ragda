//! `Agda.Mimer`: the proof search behind `Cmd_autoOne` and `Cmd_autoAll`.
//!
//! Ported from `Mimer/Mimer.hs`, `Mimer/Monad.hs`, `Mimer/Types.hs` and
//! `Mimer/Options.hs`, function by function; each item cites its original.
//!
//! # What the answer is, and why a wrong search cannot be a wrong accept
//!
//! Mimer answers a *string*.  The interaction driver parses it at the hole,
//! scope-checks it, and installs it through the ordinary give path
//! (`B.give`, i.e. `giveExpr`), which type-checks it against the hole.  So a
//! search that went wrong here can only print a different (or no) solution;
//! it can never make the type checker believe something it did not check.
//! The search itself runs under `localTCState` (`Mimer.hs:110`): every
//! mutation it makes is rolled back before [`mimer`] returns.
//!
//! # State
//!
//! Upstream's `SearchBranch` carries a whole `TCState` and switches between
//! them with `putTC`.  This port has one mutable state and an undo journal,
//! so a branch's state is a chain of segments of
//! [`crate::monad::state::Redo`] records ([`Snap`]), and switching branch is a
//! rollback to the common ancestor followed by re-doing the target's
//! segments ([`StateMgr::restore`]).  A segment that the journal cannot
//! describe (a new definition, a touched pre-existing constraint, …) is a
//! refusal.
//!
//! # Where this port refuses
//!
//! * The search order depends on the CPU-time limit (`-t`, default 1000 ms):
//!   a search that runs out of time is answered by whatever it had found
//!   upstream, which depends on the speed of the machine.  Here running out
//!   of time is a refusal.  A search that exhausts its queue, or finds the
//!   solutions it was asked for, has an answer that does not depend on time.
//! * Absurd lambdas (`makeAbsurdLambda`) are not ported.
//! * A solution that still contains a meta, a `DontKnow` from the emptiness
//!   check, a meta with a permutation, `--double-check`, and every
//!   `NotImplemented` the type checker raises.

pub mod queue;

use std::collections::BTreeMap;
use std::rc::Rc;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{Hiding, MetaId, NameId, Origin};
use agda_syntax::concrete::name::LensInScope;

use super::goals::{self, MetaEnv, PrintState, Rewrite};
use super::reify::PrintOptions;
use crate::conversion::{CompareAs, CompareDirection};
use crate::monad::base::{MetaInstantiation, TCEnv, TCErr, Tc, TCM};
use crate::monad::context::{CheckpointId, Context};
use crate::monad::state::{Defn, Redo, TCState, UndoMark};
use crate::syntax_internal::{Abs, AbsKind, ArgInfoId, Elim, PlusLevel, QNameId, Sort, Term, TermId, Tier, Type, Univ};

fn ni<T>(why: &'static str) -> TCM<T> {
    Err(TCErr::NotImplemented(why))
}

/* -------------------------------------------------------------------------- */
/* Results (Types.hs)                                                         */
/* -------------------------------------------------------------------------- */

/// `MimerResult`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MimerResult {
    /// `MimerExpr`: the printed solution.
    Expr(String),
    /// `MimerList`: numbered solutions (`-l`).
    List(Vec<(i64, String)>),
    /// `MimerNoResult`.
    NoResult,
}

/* -------------------------------------------------------------------------- */
/* Options (Options.hs)                                                       */
/* -------------------------------------------------------------------------- */

/// `HintMode`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum HintMode {
    Unqualified,
    AllModules,
    Module,
    NoHints,
}

/// `data Token = T String | M | U | C | L | S String | H String`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Token {
    T(String),
    M,
    U,
    C,
    L,
    S(String),
    H(String),
}

/// `readTokens $ words argStr`.
pub fn read_tokens(arg: &str) -> Vec<Token> {
    let ws: Vec<&str> = arg.split_whitespace().collect();
    let mut out = Vec::new();
    let mut i = 0;
    while i < ws.len() {
        let w = ws[i];
        let next = ws.get(i + 1).copied();
        match (w, next) {
            ("-t", Some(t)) => {
                out.push(Token::T(t.to_owned()));
                i += 2;
            }
            ("-s", Some(n)) => {
                out.push(Token::S(n.to_owned()));
                i += 2;
            }
            ("-l", _) => {
                out.push(Token::L);
                i += 1;
            }
            ("-m", _) => {
                out.push(Token::M);
                i += 1;
            }
            ("-c", _) => {
                out.push(Token::C);
                i += 1;
            }
            ("-u", _) => {
                out.push(Token::U);
                i += 1;
            }
            (h, _) => {
                out.push(Token::H(h.to_owned()));
                i += 1;
            }
        }
    }
    out
}

/// `parseTime`: digits, then a unit (`ms`, `cs`, `ds`, `s`, anything else
/// meaning seconds), repeated.  `None` where upstream's `read` would throw (no
/// digits) or the number does not fit.
pub fn parse_time(s: &str) -> Option<i64> {
    let cs: Vec<char> = s.chars().collect();
    let mut i = 0;
    let mut total: i64 = 0;
    while i < cs.len() {
        let start = i;
        while i < cs.len() && cs[i].is_ascii_digit() {
            i += 1;
        }
        let ds: String = cs[start..i].iter().collect();
        let n: i64 = ds.parse().ok()?;
        let ms = i;
        while i < cs.len() && !cs[i].is_ascii_digit() {
            i += 1;
        }
        let unit: String = cs[ms..i].iter().collect();
        let modifier = match unit.as_str() {
            "ms" => 1,
            "cs" => 10,
            "ds" => 100,
            _ => 1000,
        };
        total = total.checked_add(n.checked_mul(modifier)?)?;
    }
    Some(total)
}

/// `Options`.
#[derive(Clone, Debug)]
pub struct Options {
    pub timeout_ms: i64,
    pub hint_mode: HintMode,
    /// `optSkip`.
    pub skip: i64,
    /// `optList`.
    pub list: bool,
    pub explicit_hints: Vec<QNameId>,
}

/// `parseOptions`, given the hints already resolved (`hintExprToQName` of
/// `parseExprIn` of every `H` token, in order).
pub fn options(tokens: &[Token], hints: Vec<QNameId>) -> Result<Options, &'static str> {
    let mut timeout = 1000;
    if let Some(t) = tokens.iter().find_map(|t| match t {
        Token::T(t) => Some(t),
        _ => None,
    }) {
        timeout = parse_time(t).ok_or("a Mimer time limit that does not parse")?;
    }
    let hint_mode = if tokens.contains(&Token::M) {
        HintMode::Module
    } else if tokens.contains(&Token::U) {
        HintMode::Unqualified
    } else {
        HintMode::NoHints
    };
    // `firstOr 0 [ n | S s <- tokens, n <- maybeToList $ readMaybe s ]`.
    let mut skip = 0;
    for t in tokens {
        if let Token::S(s) = t {
            if s.contains('(') || s.contains('+') {
                return Err("a Mimer -s argument that readMaybe might read");
            }
            if let Ok(n) = s.parse::<i64>() {
                skip = n;
                break;
            }
        }
    }
    Ok(Options {
        timeout_ms: timeout,
        hint_mode,
        skip,
        list: tokens.contains(&Token::L),
        explicit_hints: hints,
    })
}

/// `hintExprToQName`.
pub fn hint_expr_to_qname(e: &a::Expr) -> Option<a::name::QName> {
    let mut e = e;
    loop {
        match e {
            a::Expr::ScopedExpr(s) => e = &s.expr,
            a::Expr::Def_(d) if d.suffix == a::name::Suffix::NoSuffix => return Some(d.name.clone()),
            a::Expr::Proj(p) => return Some(p.name.head_amb_q().clone()),
            a::Expr::Con(c) => return Some(c.head_amb_q().clone()),
            _ => return None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Costs (Types.hs)                                                           */
/* -------------------------------------------------------------------------- */

/// `defaultCosts`.
mod cost {
    pub const LOCAL: i64 = 3;
    pub const FN: i64 = 10;
    pub const DATA_CON: i64 = 3;
    pub const RECORD_CON: i64 = 3;
    pub const SPECULATE_PROJ: i64 = 20;
    pub const PROJ: i64 = 3;
    pub const AXIOM: i64 = 10;
    pub const LET: i64 = 5;
    pub const LEVEL: i64 = 3;
    pub const SET: i64 = 10;
    pub const REC_CALL: i64 = 8;
    pub const NEW_META: i64 = 10;
    pub const NEW_HIDDEN_META: i64 = 1;
    /// `costCompReuse = \uses -> 10 * (uses - 1) ^ 2`.
    pub fn comp_reuse(uses: i64) -> i64 {
        10 * (uses - 1) * (uses - 1)
    }
}

/* -------------------------------------------------------------------------- */
/* Components (Types.hs)                                                      */
/* -------------------------------------------------------------------------- */

/// `Component`.
#[derive(Clone, Debug)]
struct Comp {
    id: u32,
    /// `compName`: the name whose reuse is counted.
    name: Option<NameId>,
    pars: i64,
    term: TermId,
    ty: Type,
    rec: bool,
    metas: Vec<MetaId>,
    cost: i64,
}

/// `ComponentCache`: source component (ordered by id) to what it generated,
/// `None` once one of them has been used.
type CompCache = BTreeMap<u32, (Comp, Option<Rc<Vec<Comp>>>)>;

/// `BaseComponents`.  The let-bound and recursion candidates are `Open` at
/// the top checkpoint.
#[derive(Default)]
struct Base {
    fns: Vec<Comp>,
    data_types: Vec<Comp>,
    record_types: Vec<Comp>,
    axioms: Vec<Comp>,
    level: Vec<Comp>,
    #[allow(dead_code)]
    projections: Vec<Comp>,
    this_fn: Option<Comp>,
    let_vars: Vec<Comp>,
    rec_vars: Vec<(TermId, i64)>,
}

/* -------------------------------------------------------------------------- */
/* Branch states                                                              */
/* -------------------------------------------------------------------------- */

/// One segment of a branch's state: what it changed relative to its parent.
struct Seg {
    parent: Option<Rc<Seg>>,
    recs: Vec<Redo>,
}

/// A `TCState` as a `SearchBranch` holds it: the segment chain, and the
/// `fresh` counter for component ids (which upstream keeps in the
/// `TCState`, so it is restored with it — `Mimer.hs:204`).
#[derive(Clone)]
struct Snap {
    seg: Option<Rc<Seg>>,
    comp_fresh: u32,
}

/// The segments currently applied, each with the mark taken before it, and
/// the mark the not-yet-captured changes started at.
struct StateMgr {
    applied: Vec<(Rc<Seg>, UndoMark)>,
    loose: Option<UndoMark>,
    /// Records re-done so far, as a bound on the work branch switching does.
    redone: usize,
}

const MAX_REDONE: usize = 50_000_000;

impl StateMgr {
    fn chain(s: &Option<Rc<Seg>>) -> Vec<Rc<Seg>> {
        let mut v = Vec::new();
        let mut cur = s.clone();
        while let Some(x) = cur {
            cur = x.parent.clone();
            v.push(x);
        }
        v.reverse();
        v
    }

    /// `putTC (sbTCState br)`.
    fn restore(&mut self, st: &mut TCState, target: &Option<Rc<Seg>>) -> TCM<()> {
        if let Some(m) = self.loose.take() {
            st.rollback(m);
        }
        let chain = Self::chain(target);
        let mut p = 0;
        while p < chain.len() && p < self.applied.len() && Rc::ptr_eq(&chain[p], &self.applied[p].0) {
            p += 1;
        }
        while self.applied.len() > p {
            if let Some((_, m)) = self.applied.pop() {
                st.rollback(m);
            }
        }
        for seg in &chain[p..] {
            let m = st.undo_mark();
            for r in &seg.recs {
                st.apply_redo(r);
            }
            self.redone += seg.recs.len();
            self.applied.push((seg.clone(), m));
        }
        self.loose = Some(st.undo_mark());
        if self.redone > MAX_REDONE {
            return ni("Mimer's search re-did more state than this port allows");
        }
        Ok(())
    }

    /// `getTC`.
    fn capture(&mut self, st: &mut TCState) -> TCM<Option<Rc<Seg>>> {
        let top = self.applied.last().map(|x| x.0.clone());
        let Some(loose) = self.loose else { return Ok(top) };
        let recs = match st.redo_since(&loose) {
            Ok(r) => r,
            Err(why) => return ni(why),
        };
        if recs.is_empty() {
            return Ok(top);
        }
        let seg = Rc::new(Seg { parent: top, recs });
        self.applied.push((seg.clone(), loose));
        self.loose = Some(st.undo_mark());
        Ok(Some(seg))
    }

    /// Undo everything, innermost first.
    fn finish(&mut self, st: &mut TCState) {
        if let Some(m) = self.loose.take() {
            st.rollback(m);
        }
        while let Some((_, m)) = self.applied.pop() {
            st.rollback(m);
        }
    }
}

/// `SearchBranch`.
#[derive(Clone)]
struct Branch {
    state: Snap,
    goals: Vec<MetaId>,
    cost: i64,
    cache: Rc<BTreeMap<CheckpointId, Rc<CompCache>>>,
    used: Rc<BTreeMap<NameId, i64>>,
}

/// `SearchStepResult`, rendered (`partitionStepResult` prints a
/// `ResultExpr` as soon as it sees it).
enum Step {
    Result(String),
    Open(Branch),
}

/* -------------------------------------------------------------------------- */
/* The search                                                                 */
/* -------------------------------------------------------------------------- */

/// How long the search may run, in this process's CPU time, the way
/// `getCPUTime` measures it.
struct Clock {
    start: u128,
}

impl Clock {
    /// Nanoseconds of CPU time this thread has used, from
    /// `/proc/thread-self/schedstat`; wall-clock time where that is not
    /// available (an over-estimate of CPU time, so it can only refuse more).
    fn now() -> u128 {
        if let Ok(s) = std::fs::read_to_string("/proc/thread-self/schedstat") {
            if let Some(n) = s.split_whitespace().next().and_then(|x| x.parse::<u128>().ok()) {
                return n;
            }
        }
        thread_local! {
            static T0: std::time::Instant = std::time::Instant::now();
        }
        T0.with(|t0| t0.elapsed().as_nanos())
    }

    fn elapsed_ms(&self) -> u128 {
        Self::now().saturating_sub(self.start) / 1_000_000
    }
}

/// Caps on the search's size, beyond Mimer's own time limit: hitting one is a
/// refusal, never an answer.
const MAX_QUEUE: usize = 200_000;
const MAX_METAS: usize = 2_000_000;

struct Search<'e> {
    env: &'e MetaEnv,
    popts: PrintOptions,
    ps: &'e mut PrintState,
    norm: Rewrite,
    top_meta: MetaId,
    top_env: TCEnv,
    top_ctx_len: u32,
    top_cp: CheckpointId,
    base: Base,
    flat: Option<QNameId>,
    mgr: StateMgr,
    comp_fresh: u32,
}

/// `mimer norm ii rng argStr`, with the options already parsed: the search
/// for interaction point `ii` (whose meta is `m`), under `localTCState`.
pub fn mimer(
    st: &mut TCState,
    ii: u32,
    m: MetaId,
    norm: Rewrite,
    opts: &Options,
    popts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<MimerResult> {
    if st.pragma_options().double_check {
        return ni("Mimer under --double-check (checkInternalComponent)");
    }
    let iis = goals::interaction_metas(st);
    let env = goals::meta_env(st, m, ps, &iis)?;
    if !env.aligned {
        return ni("Mimer in a hole whose context names are not the elaborator's");
    }
    let names_before = ps.concrete_names.clone();
    let root = st.undo_mark();
    let r = {
        let mut tc = Tc::new(st);
        goals::with_meta_info(&mut tc, &env, |tc| {
            tc.scoped(
                |e| {
                    // `setMetaOccursCheck metaId DontRunMetaOccursCheck`, and
                    // every meta Mimer makes is `DontRunMetaOccursCheck`: the
                    // occurs check looks into no definition (as `give` runs).
                    let c = Rc::make_mut(&mut e.cold);
                    c.dont_check_def_occurrences = true;
                },
                |tc| run_search(tc, ii, m, norm, opts, &env, popts, ps),
            )
        })
    };
    st.rollback(root);
    ps.concrete_names = names_before;
    let sols = r?;
    // `drop (optSkip opts) $ zip [0..] sols`.
    let skip = usize::try_from(opts.skip.max(0)).unwrap_or(usize::MAX);
    let numbered: Vec<(i64, String)> = sols
        .into_iter()
        .enumerate()
        .skip(skip)
        .map(|(i, s)| (i as i64, s))
        .collect();
    Ok(match numbered.first() {
        None => MimerResult::NoResult,
        Some(_) if opts.list => MimerResult::List(numbered),
        Some((_, s)) => MimerResult::Expr(s.clone()),
    })
}

/// `runSearch` (`Mimer.hs:144`): the solutions, printed, in the order found.
#[allow(clippy::too_many_arguments)]
fn run_search(
    tc: &mut Tc<'_>,
    ii: u32,
    meta: MetaId,
    norm: Rewrite,
    opts: &Options,
    env: &MetaEnv,
    popts: PrintOptions,
    ps: &mut PrintState,
) -> TCM<Vec<String>> {
    if tc.st.meta_aux(tc.st.meta(meta).aux).is_some_and(|a| a.permutation.is_some()) {
        return ni("Mimer on a meta with a permutation");
    }
    match tc.st.meta(meta).instantiation.clone() {
        MetaInstantiation::InstV(_) => {
            // `allOpenMetas (instBody inst)`; with none, the instantiation is
            // the answer (`Mimer.hs:191`).
            let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &env.teletype.tel);
            let v = tc.st.terms.meta_v(Tier::Scratch, meta, &args);
            let v = goals::normal_form_solution(tc, norm, v)?;
            if has_meta(tc, v)? {
                return ni("Mimer on a hole already instantiated with a term containing metas (#7402)");
            }
            let e = goals::reify_term_in_meta_with(tc, env, popts, ps, v, false)?;
            let ce = goals::a2c_in_meta_scope_prec(tc.st, env, popts, ps, &e)?;
            let s = agda_syntax::common::pretty::render(&agda_syntax::common::pretty::Pretty::pretty(&ce));
            return Ok(vec![s]);
        }
        MetaInstantiation::OpenMeta(_) => {}
        _ => return ni("Mimer on a blocked or postponed meta"),
    }
    // `makeSearchOptions` (`Monad.hs:608`).
    let top_env = tc.env.clone();
    let top_ctx_len = tc.env.context.len();
    let top_cp = tc.env.current_checkpoint;
    let flat = crate::monad::builtin::get_builtin_name(&*tc.st, agda_syntax::builtin::BuiltinId::BuiltinFlat);
    let mut s = Search {
        env,
        popts,
        ps,
        norm,
        top_meta: meta,
        top_env,
        top_ctx_len,
        top_cp,
        base: Base::default(),
        flat,
        mgr: StateMgr { applied: Vec::new(), loose: None, redone: 0 },
        comp_fresh: 0,
    };
    let r = (|| {
        s.mgr.loose = Some(tc.st.undo_mark());
        s.collect_components(tc, ii, opts)?;
        // `startSearchBranch` — after the components, whose ids bumped the
        // counter (`Mimer.hs:204`).
        let state = s.capture(tc)?;
        let start = Branch {
            state,
            goals: vec![meta],
            cost: 0,
            cache: Rc::new(BTreeMap::new()),
            used: Rc::new(BTreeMap::new()),
        };
        s.search_loop(tc, opts, start)
    })();
    s.mgr.finish(tc.st);
    r
}

/// Does `v` mention a meta?  Explicit worklist over the term.
fn has_meta(tc: &mut Tc<'_>, v: TermId) -> TCM<bool> {
    let mut ms = Vec::new();
    crate::meta_vars::all_metas_in(tc, v, &mut ms);
    Ok(!ms.is_empty())
}

impl Search<'_> {
    /* -- state ------------------------------------------------------------ */

    fn capture(&mut self, tc: &mut Tc<'_>) -> TCM<Snap> {
        if tc.st.meta_count() > MAX_METAS {
            return ni("Mimer made more metas than this port allows");
        }
        let seg = self.mgr.capture(tc.st)?;
        Ok(Snap { seg, comp_fresh: self.comp_fresh })
    }

    fn restore(&mut self, tc: &mut Tc<'_>, s: &Snap) -> TCM<()> {
        self.mgr.restore(tc.st, &s.seg)?;
        self.comp_fresh = s.comp_fresh;
        Ok(())
    }

    /// `fresh :: CompId`.
    fn fresh(&mut self) -> u32 {
        let i = self.comp_fresh;
        self.comp_fresh += 1;
        i
    }

    /// The environment of goal `m`: `withMetaId` (`inGoalEnv`).
    fn goal_env(&self, tc: &Tc<'_>, m: MetaId) -> TCEnv {
        let mv = tc.st.meta(m);
        let entries = tc.st.contexts.entries(mv.info.context);
        let mut cx = Context::empty();
        for en in entries.into_iter().rev() {
            cx.push(en);
        }
        let mut env = self.top_env.clone();
        env.context = cx;
        env.current_checkpoint = mv.info.checkpoint;
        env
    }

    /// `withBranchAndGoal br goal`: the branch's state, the goal's context.
    fn with_branch_and_goal<R>(
        &mut self,
        tc: &mut Tc<'_>,
        br: &Snap,
        goal: MetaId,
        k: impl FnOnce(&mut Self, &mut Tc<'_>) -> TCM<R>,
    ) -> TCM<R> {
        self.restore(tc, br)?;
        let env = self.goal_env(tc, goal);
        let saved = std::mem::replace(&mut tc.env, env);
        let r = k(self, tc);
        tc.env = saved;
        r
    }

    /// `updateBranch' mComp newMetaIds branch` (`Monad.hs:538`).
    fn update_branch(&mut self, tc: &mut Tc<'_>, comp: Option<&Comp>, new_metas: &[MetaId], br: &Branch) -> TCM<Branch> {
        let state = self.capture(tc)?;
        let mut used = br.used.clone();
        let delta = match comp {
            None => 0,
            Some(c) => match c.name {
                None => c.cost,
                Some(n) => match br.used.get(&n).copied() {
                    None => {
                        Rc::make_mut(&mut used).insert(n, 1);
                        c.cost
                    }
                    Some(uses) => {
                        Rc::make_mut(&mut used).insert(n, uses + 1);
                        c.cost + cost::comp_reuse(uses)
                    }
                },
            },
        };
        let mut goals = new_metas.to_vec();
        goals.extend(br.goals.iter().copied());
        Ok(Branch { state, goals, cost: br.cost + delta, cache: br.cache.clone(), used })
    }

    /* -- the loop (Mimer.hs:213) -------------------------------------------- */

    fn search_loop(&mut self, tc: &mut Tc<'_>, opts: &Options, start: Branch) -> TCM<Vec<String>> {
        let clock = Clock { start: Clock::now() };
        let timeout = u128::try_from(opts.timeout_ms.max(0)).unwrap_or(0);
        // `numSolutions`.
        let mut need: i64 = if opts.list { 10 + opts.skip } else { 1 + opts.skip };
        let mut queue = queue::MinQueue::singleton(start.cost, start);
        let mut out: Vec<String> = Vec::new();
        loop {
            if need <= 0 {
                return Ok(out);
            }
            let Some((_, branch)) = queue.min_view() else {
                // "No remaining search branches."
                return Ok(out);
            };
            if clock.elapsed_ms() >= timeout {
                // Upstream answers with what it found so far, which depends
                // on how fast the machine is.
                return ni("Mimer's search reached its time limit (the answer would depend on the machine's speed)");
            }
            if debug() {
                eprintln!("MIMER branch cost {} goals {:?}", branch.cost, branch.goals);
            }
            let steps = self.refine(tc, branch)?;
            // `partitionStepResult`, then `foldr Q.insert branchQueue'
            // newBranches`: the last branch is inserted first.
            let mut new_branches = Vec::new();
            let mut sols = Vec::new();
            for s in steps {
                match s {
                    Step::Open(b) => new_branches.push(b),
                    Step::Result(e) => sols.push(e),
                }
            }
            for b in new_branches.into_iter().rev() {
                queue.insert(b.cost, b);
            }
            if queue.len() > MAX_QUEUE {
                return ni("Mimer's search queue grew beyond what this port allows");
            }
            let take = usize::try_from(need).unwrap_or(0).min(sols.len());
            need -= take as i64;
            out.extend(sols.into_iter().take(take));
        }
    }

    /* -- refine (Mimer.hs:429) ---------------------------------------------- */

    fn refine(&mut self, tc: &mut Tc<'_>, branch: Branch) -> TCM<Vec<Step>> {
        // `nextGoal`.
        let Some((&goal1, rest)) = branch.goals.split_first() else {
            return ni("Mimer refined a branch with no goals (__IMPOSSIBLE__)");
        };
        let branch1 = Branch { goals: rest.to_vec(), ..branch.clone() };
        let st1 = branch1.state.clone();
        self.with_branch_and_goal(tc, &st1, goal1, |s, tc| {
            let ty1 = s.meta_type_in_context(tc, goal1)?;
            let ty1 = reduce_type(tc, ty1)?;
            if debug() {
                eprintln!("MIMER refine {:?} : {} (ctx {})", goal1, raw(tc, ty1.term), tc.env.context.len());
            }
            let Some((goal2, ty2, branch2)) = s.try_lam_abs(tc, goal1, ty1, &branch1)? else {
                // `Left`: `blankNotInScope =<< reify (MetaV (goalMeta goal1)
                // args)`, a result whatever other goals are open.  Printed
                // here only for the hole's own meta, whose context is the one
                // the printer knows the names of.
                if goal1 != s.top_meta {
                    return ni("Mimer's absurd lambda in a subgoal (printed in a context of Mimer's own)");
                }
                let saved = std::mem::replace(&mut tc.env, s.top_env.clone());
                let r = (|| {
                    let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &s.env.teletype.tel);
                    let v = tc.st.terms.meta_v(Tier::Scratch, s.top_meta, &args);
                    s.render_top(tc, v)
                })();
                tc.env = saved;
                return Ok(vec![Step::Result(r?)]);
            };
            let st2 = branch2.state.clone();
            s.with_branch_and_goal(tc, &st2, goal2, |s, tc| {
                let (branch3, comps) = s.prepare_components(tc, goal2, &branch2)?;
                let st3 = branch3.state.clone();
                s.with_branch_and_goal(tc, &st3, goal2, |s, tc| {
                    let mut r1 = s.try_components(tc, goal2, ty2, &branch3, &comps)?;
                    let r2 = s.try_data_record(tc, goal2, ty2, &branch3)?;
                    r1.extend(r2);
                    Ok(r1)
                })
            })
        })
    }

    /// `getMetaTypeInContext m`, in `m`'s own context.
    fn meta_type_in_context(&mut self, tc: &mut Tc<'_>, m: MetaId) -> TCM<Type> {
        let mv = tc.st.meta(m);
        let crate::monad::base::Judgement::HasType { ty, .. } = &mv.judgement else {
            return ni("Mimer on a sort meta");
        };
        let ty = ty.clone();
        if ty.tel.len() as u32 != tc.env.context.len() {
            // `getMetaTypeInContext` in a context that extends the meta's.
            return ni("Mimer asked for a meta's type outside its own context");
        }
        Ok(ty.ty)
    }

    /// `tryLamAbs` (`Mimer.hs:490`), as a loop.  `None` is `Left`: the goal
    /// was an absurd lambda, now assigned.
    fn try_lam_abs(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, branch: &Branch) -> TCM<Option<(MetaId, Type, Branch)>> {
        let saved = tc.env.clone();
        let r = (|| {
            let mut goal = goal;
            let mut goal_ty = goal_ty;
            loop {
                let Term::Pi(dom, abs) = tc.st.terms.view(goal_ty.term) else { break };
                let dom_ty = crate::rules::term::dom_type(tc, dom);
                // `isEmptyType (unDom dom)`: `DontKnow` is `False`, as
                // upstream; a split this port cannot make refuses.
                match crate::empty::check_empty_type(tc, dom_ty)? {
                    Ok(()) => {
                        // `f <- makeAbsurdLambda noRange dom abs; assignMeta
                        // (goalMeta goal) (Def f args) goalType`, and `Left`.
                        let f = crate::rules::term::make_absurd_lambda(tc, dom, abs.name, goal_ty)?;
                        let tel = tc.context_telescope();
                        let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
                        let v = tc.st.terms.def(Tier::Scratch, f, &args);
                        assign_meta(tc, goal, v, goal_ty)?;
                        return Ok(None);
                    }
                    Err(crate::empty::NonEmpty::Refuse(why)) => return Err(TCErr::NotImplemented(why)),
                    Err(crate::empty::NonEmpty::DontKnow(_) | crate::empty::NonEmpty::Fail) => {}
                }
                // `abs' | isNoName (absName abs) = abs { absName = "z" }`.
                let name = if agda_utils::resolve(abs.name) == "_" { agda_utils::intern("z") } else { abs.name };
                let entry = crate::monad::context::CxEntry { name, dom };
                // `absBody`: a `NoAbs` body is stated outside the binder.
                let body = match abs.kind {
                    AbsKind::Abs => abs.body,
                    AbsKind::NoAbs => {
                        let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
                        crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, abs.body)
                    }
                };
                let (m2, body_ty, mterm, env2) = tc.add_context(entry, |tc| -> TCM<_> {
                    let body_ty = reduce_type(tc, body)?;
                    let (m2, mterm) = new_value_meta(tc, body_ty)?;
                    Ok((m2, body_ty, mterm, tc.env.clone()))
                })?;
                let info = tc.st.terms.dom(dom).info;
                let term = tc.st.terms.lam(Tier::Scratch, info, Abs { name, kind: AbsKind::Abs, body: mterm });
                assign_meta(tc, goal, term, goal_ty)?;
                tc.env = env2;
                goal = m2;
                goal_ty = body_ty;
            }
            Ok(Some((goal, goal_ty)))
        })();
        tc.env = saved;
        let Some((goal, goal_ty)) = r? else { return Ok(None) };
        // `done`: `updateBranch [] branch`.
        let br = self.update_branch(tc, None, &[], branch)?;
        Ok(Some((goal, goal_ty, br)))
    }

    /* -- components (Mimer.hs:275) -------------------------------------------- */

    /// `prepareComponents`.
    fn prepare_components(&mut self, tc: &mut Tc<'_>, goal: MetaId, branch: &Branch) -> TCM<(Branch, Vec<(Comp, Rc<Vec<Comp>>)>)> {
        let st = branch.state.clone();
        self.with_branch_and_goal(tc, &st, goal, |s, tc| {
            let cp = tc.env.current_checkpoint;
            let comps: Vec<(Comp, Rc<Vec<Comp>>)> = match branch.cache.get(&cp) {
                None => s.gen_components(tc)?,
                Some(cache) => {
                    let mut out = Vec::new();
                    for (src, gen) in cache.values() {
                        match gen {
                            Some(g) => out.push((src.clone(), g.clone())),
                            None => {
                                let g = s.gen_components_from(tc, true, src)?;
                                out.push((src.clone(), Rc::new(g)));
                            }
                        }
                    }
                    out
                }
            };
            let new_cache: CompCache = comps.iter().map(|(c, g)| (c.id, (c.clone(), Some(g.clone())))).collect();
            let mut cache = branch.cache.clone();
            Rc::make_mut(&mut cache).insert(cp, Rc::new(new_cache));
            let br = Branch { cache, ..branch.clone() };
            let br = s.update_branch(tc, None, &[], &br)?;
            Ok((br, comps))
        })
    }

    /// `localVarCount`.
    fn local_var_count(&self, tc: &Tc<'_>) -> u32 {
        tc.env.context.len().saturating_sub(self.top_ctx_len)
    }

    /// `genComponents` (`Mimer.hs:312`).
    fn gen_components(&mut self, tc: &mut Tc<'_>) -> TCM<Vec<(Comp, Rc<Vec<Comp>>)>> {
        let n = self.local_var_count(tc);
        let locals = self.get_local_vars(tc, n, cost::LOCAL)?;
        let local_vars = self.gen_add_source(tc, true, locals)?;
        let this_fn: Vec<Comp> = self.base.this_fn.clone().into_iter().collect();
        let rec_calls = self.gen_add_source(tc, true, this_fn)?;
        let lets: Vec<Comp> = {
            let ls = self.base.let_vars.clone();
            let mut v = Vec::with_capacity(ls.len());
            for c in ls {
                v.push(self.get_open_component(tc, &c)?);
            }
            v
        };
        let let_vars = self.gen_add_source(tc, true, lets)?;
        let fns = self.gen_add_source(tc, false, self.base.fns.clone())?;
        let axioms = self.gen_add_source(tc, false, self.base.axioms.clone())?;
        let mut out = local_vars;
        out.extend(let_vars);
        out.extend(rec_calls);
        out.extend(fns);
        out.extend(axioms);
        Ok(out)
    }

    fn gen_add_source(&mut self, tc: &mut Tc<'_>, gen_proj: bool, comps: Vec<Comp>) -> TCM<Vec<(Comp, Rc<Vec<Comp>>)>> {
        let mut out = Vec::with_capacity(comps.len());
        for c in comps {
            let g = self.gen_components_from(tc, gen_proj, &c)?;
            out.push((c, Rc::new(g)));
        }
        Ok(out)
    }

    /// `getOpenComponent`: the term and type moved from the top checkpoint
    /// to here.
    fn get_open_component(&mut self, tc: &mut Tc<'_>, c: &Comp) -> TCM<Comp> {
        let sub = tc.checkpoint_substitution(self.top_cp)?;
        let term = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, c.term);
        let ty = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, sub, c.ty);
        Ok(Comp { term, ty, ..c.clone() })
    }

    /// `getLocalVars localCxt cost` (`Monad.hs:230`).
    fn get_local_vars(&mut self, tc: &mut Tc<'_>, local_cxt: u32, cost: i64) -> TCM<Vec<Comp>> {
        let tel = tc.context_telescope();
        let n = tel.len() as u32;
        let doms = crate::telescope::flatten_tel(&mut tc.st.terms, Tier::Scratch, &tel);
        let mut out = Vec::new();
        for (p, d) in doms.into_iter().enumerate() {
            let i = n - 1 - p as u32;
            // `inScope`: a variable we inserted ourselves always is; one of
            // the hole's own is when its name is.
            let in_scope = i < local_cxt || {
                match self.env.ctx.get(p) {
                    Some(x) => {
                        x.concrete.is_in_scope() == agda_syntax::concrete::name::NameInScope::InScope
                    }
                    None => return ni("Mimer: a context variable outside the hole's context"),
                }
            };
            if !in_scope {
                continue;
            }
            let term = tc.st.terms.var(Tier::Scratch, i, &[]);
            let ty = crate::rules::term::dom_type(tc, d);
            // `varZeroDiscount`.
            let c = if i == 0 { cost - 1 } else { cost };
            let id = self.fresh();
            out.push(Comp { id, name: None, pars: 0, term, ty, rec: false, metas: Vec::new(), cost: c });
        }
        Ok(out)
    }

    /// `genComponentsFrom appRecElims origComp` (`Mimer.hs:336`).
    fn gen_components_from(&mut self, tc: &mut Tc<'_>, app_rec_elims: bool, orig: &Comp) -> TCM<Vec<Comp>> {
        let comps = if orig.rec {
            let calls = self.gen_rec_calls(tc, orig)?;
            let mut v = Vec::with_capacity(calls.len());
            for c in calls {
                v.push(self.apply_to_metas_g(tc, c)?);
            }
            v
        } else {
            vec![self.apply_to_metas_g(tc, orig.clone())?]
        };
        if !app_rec_elims {
            return Ok(comps);
        }
        let mut out = Vec::new();
        for c in comps {
            self.apply_projections(tc, c, &mut out)?;
        }
        Ok(out)
    }

    /// `applyProjections Set.empty comp`, as a worklist: the component, then
    /// (all its fields generated first, as `mapM` does) each field's own
    /// projections, depth first.
    fn apply_projections(&mut self, tc: &mut Tc<'_>, comp: Comp, out: &mut Vec<Comp>) -> TCM<()> {
        let mut work: Vec<(Comp, Rc<Vec<QNameId>>)> = vec![(comp, Rc::new(Vec::new()))];
        while let Some((c, seen)) = work.pop() {
            let info = self.get_record_info(tc, c.ty)?;
            let comp_ty = c.ty;
            out.push(c.clone());
            let Some((rname, args, fields, is_rec)) = info else { continue };
            let _ = comp_ty;
            if seen.contains(&rname) {
                continue;
            }
            let seen2 = if is_rec {
                let mut v = (*seen).clone();
                v.push(rname);
                Rc::new(v)
            } else {
                seen
            };
            let mut kids = Vec::with_capacity(fields.len());
            for f in fields {
                let p = self.apply_proj(tc, &args, &c, f)?;
                kids.push(self.apply_to_metas_g(tc, p)?);
            }
            for k in kids.into_iter().rev() {
                work.push((k, seen2.clone()));
            }
        }
        Ok(())
    }

    /// `getRecordInfo` (`Monad.hs:63`): no reduction.
    #[allow(clippy::type_complexity)]
    fn get_record_info(&mut self, tc: &mut Tc<'_>, t: Type) -> TCM<Option<(QNameId, Vec<TermId>, Vec<QNameId>, bool)>> {
        let Term::Def(q, _) = tc.st.terms.view(t.term) else { return Ok(None) };
        let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else { return Ok(None) };
        let Defn::Record(rd) = &def.the_def else { return Ok(None) };
        let fields: Vec<QNameId> = rd.fields.iter().map(|f| f.thing).collect();
        let Some(mutual) = &rd.mutual else {
            return ni("Mimer: a record whose recursiveness was not computed (recRecursive_)");
        };
        let is_rec = !mutual.is_empty();
        // `argsFromElims`.
        let args: Vec<TermId> = tc.st.terms.spine(t.term).iter().filter_map(|e| e.is_apply()).collect();
        Ok(Some((q, args, fields, is_rec)))
    }

    /// `applyProj recordArgs comp qname` (`Monad.hs:454`).
    fn apply_proj(&mut self, tc: &mut Tc<'_>, rargs: &[TermId], comp: &Comp, q: QNameId) -> TCM<Comp> {
        // `#7662`: `♭` prints prefix.
        let o = if Some(q) == self.flat {
            agda_syntax::common::ProjOrigin::ProjPrefix
        } else {
            agda_syntax::common::ProjOrigin::ProjSystem
        };
        let term = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, comp.term, &[Elim::Proj(o, q)]);
        let Some(pty) = def_type(tc, q) else { return ni("Mimer: a projection with no definition") };
        let Some(t1) = crate::telescope::pi_apply_m(tc, pty, rargs)? else {
            return ni("Mimer: a projection type that does not take the record's parameters");
        };
        let Some(t2) = crate::telescope::pi_apply_m(tc, t1, &[comp.term])? else {
            return ni("Mimer: a projection type that does not take the record");
        };
        let id = self.fresh();
        Ok(Comp {
            id,
            name: Some(qname_name(tc, q)),
            pars: 0,
            term,
            ty: t2,
            rec: false,
            metas: comp.metas.clone(),
            cost: comp.cost + cost::PROJ,
        })
    }

    /// `applyToMetasG Nothing comp` (`Monad.hs:468`).
    fn apply_to_metas_g(&mut self, tc: &mut Tc<'_>, mut comp: Comp) -> TCM<Comp> {
        loop {
            let ty = reduce_type(tc, comp.ty)?;
            let Term::Pi(dom, _) = tc.st.terms.view(ty.term) else {
                comp.ty = ty;
                return Ok(comp);
            };
            let dom_ty = crate::rules::term::dom_type(tc, dom);
            let (m, mterm) = new_value_meta(tc, dom_ty)?;
            let info = inserted(tc, tc.st.terms.dom(dom).info);
            let Some(new_ty) = crate::telescope::pi_apply_m(tc, comp.ty, &[mterm])? else {
                return ni("Mimer: a Pi type that does not take its argument");
            };
            let new_ty = reduce_type(tc, new_ty)?;
            let skip = comp.pars;
            let new_term = if skip > 0 {
                comp.term
            } else {
                crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, comp.term, &[Elim::Apply(info, mterm)])
            };
            let hidden = tc.st.terms.arg_info(info).hiding == Hiding::Hidden;
            let c = if hidden { cost::NEW_HIDDEN_META } else { cost::NEW_META };
            if skip < 0 {
                return ni("Mimer: a component with a negative parameter count (__IMPOSSIBLE__)");
            }
            comp.term = new_term;
            comp.ty = new_ty;
            comp.pars = (skip - 1).max(0);
            comp.metas.insert(0, m);
            comp.cost += c;
        }
    }

    /// `genRecCalls thisFn` (`Mimer.hs:362`).
    fn gen_rec_calls(&mut self, tc: &mut Tc<'_>, this_fn: &Comp) -> TCM<Vec<Comp>> {
        if self.base.rec_vars.is_empty() {
            return Ok(Vec::new());
        }
        // `getOpen rv`.
        let sub = tc.checkpoint_substitution(self.top_cp)?;
        let rec_cand_terms: Vec<(TermId, i64)> = self
            .base
            .rec_vars
            .clone()
            .into_iter()
            .map(|(t, i)| (crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sub, t), i))
            .collect();
        let n = self.local_var_count(tc);
        let locals = self.get_local_vars(tc, n, cost::LOCAL)?;
        // `[ (t, i) | t@(compTerm -> v@Var{}) <- localVars, NoSubst i <-
        // maybeToList $ lookup v recCandTerms ]`.
        let mut rec_cands: Vec<(Comp, i64)> = Vec::new();
        for t in locals {
            if !matches!(tc.st.terms.view(t.term), Term::Var(..)) {
                continue;
            }
            if let Some((_, i)) = rec_cand_terms.iter().find(|(v, _)| *v == t.term || term_eq(tc, *v, t.term)) {
                rec_cands.push((t, *i));
            }
        }
        let (mut this_fn2, mut goals) = self.new_rec_call(tc, this_fn)?;
        let mut out = Vec::new();
        let mut gpos = 0usize;
        let mut apos = 0usize;
        loop {
            if gpos >= goals.len() {
                break;
            }
            if apos >= rec_cands.len() {
                // `go thisFn (_ : goals) [] = go thisFn goals recCands`.
                gpos += 1;
                apos = 0;
                continue;
            }
            let (goal, i) = goals[gpos];
            let (arg, j) = rec_cands[apos].clone();
            if i as i64 != j {
                apos += 1;
                continue;
            }
            let goal_ty = self.meta_type_in_context(tc, goal)?;
            let state = self.capture(tc)?;
            if self.try_refine_with_(tc, goal, goal_ty, &arg)? {
                let mut new_comp = this_fn2.clone();
                if let Some(p) = new_comp.metas.iter().position(|m| *m == goal) {
                    new_comp.metas.remove(p);
                }
                out.push(new_comp);
                let tail = goals.len() - gpos - 1;
                let (f3, goals3) = self.new_rec_call(tc, this_fn)?;
                let drop = goals3.len().saturating_sub(tail + 1);
                this_fn2 = f3;
                goals = goals3[drop..].to_vec();
                gpos = 0;
                apos += 1;
            } else {
                self.restore(tc, &state)?;
                apos += 1;
            }
        }
        let _ = &mut this_fn2;
        // `callCost`.
        let mut priced = Vec::with_capacity(out.len());
        for c in out {
            let Term::Def(_, _) = tc.st.terms.view(c.term) else {
                return ni("Mimer: a recursive call that is not a definition (__IMPOSSIBLE__)");
            };
            let es: Vec<Elim> = tc.st.terms.spine(c.term).to_vec();
            let mut total = cost::LOCAL;
            for e in es {
                if let Elim::Apply(info, v) = e {
                    let v = crate::reduce::instantiate(tc, v)?;
                    if matches!(tc.st.terms.view(v), Term::MetaV(..)) {
                        total += if tc.st.terms.arg_info(info).hiding == Hiding::NotHidden {
                            cost::NEW_META
                        } else {
                            cost::NEW_HIDDEN_META
                        };
                    }
                }
            }
            priced.push(Comp { cost: c.cost + total, ..c });
        }
        Ok(priced)
    }

    /// `newRecCall`: the function applied to fresh metas, and those metas
    /// numbered by position.
    fn new_rec_call(&mut self, tc: &mut Tc<'_>, this_fn: &Comp) -> TCM<(Comp, Vec<(MetaId, usize)>)> {
        let (term, ty, metas) = apply_to_metas(tc, this_fn.term, this_fn.ty)?;
        let id = self.fresh();
        let comp = Comp {
            id,
            name: this_fn.name,
            pars: 0,
            term,
            ty,
            rec: false,
            metas: metas.clone(),
            cost: this_fn.cost,
        };
        Ok((comp, metas.into_iter().enumerate().map(|(i, m)| (m, i)).collect()))
    }

    /* -- trying components (Mimer.hs:477) ------------------------------------- */

    /// `tryComponents`.
    fn try_components(
        &mut self,
        tc: &mut Tc<'_>,
        goal: MetaId,
        goal_ty: Type,
        branch: &Branch,
        comps: &[(Comp, Rc<Vec<Comp>>)],
    ) -> TCM<Vec<Step>> {
        let st = branch.state.clone();
        self.with_branch_and_goal(tc, &st, goal, |s, tc| {
            let cp = tc.env.current_checkpoint;
            let Some(here) = branch.cache.get(&cp).cloned() else {
                return ni("Mimer: no component cache at the goal's checkpoint (Map.! fails)");
            };
            let mut new_branches = Vec::new();
            for (src, gen) in comps {
                let mut new_cache = (*here).clone();
                new_cache.insert(src.id, (src.clone(), None));
                let new_cache = Rc::new(new_cache);
                for c in gen.iter() {
                    if let Some(mut b) = s.try_refine_with(tc, goal, goal_ty, branch, c)? {
                        let mut cache = branch.cache.clone();
                        Rc::make_mut(&mut cache).insert(cp, new_cache.clone());
                        b.cache = cache;
                        new_branches.push(b);
                    }
                }
            }
            let mut out = Vec::with_capacity(new_branches.len());
            for b in new_branches {
                out.push(s.check_solved(tc, b)?);
            }
            Ok(out)
        })
    }

    /// `tryRefineWith` (`Mimer.hs:623`).
    fn try_refine_with(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, branch: &Branch, comp: &Comp) -> TCM<Option<Branch>> {
        let st = branch.state.clone();
        self.with_branch_and_goal(tc, &st, goal, |s, tc| {
            if s.try_refine_with_(tc, goal, goal_ty, comp)? {
                let metas = comp.metas.clone();
                Ok(Some(s.update_branch(tc, Some(comp), &metas, branch)?))
            } else {
                Ok(None)
            }
        })
    }

    /// `tryRefineWith'`: unify the types, then assign.  A type error or a
    /// pattern violation is a failed refinement (`catchError`); a refusal is
    /// a refusal.
    fn try_refine_with_(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, comp: &Comp) -> TCM<bool> {
        let r = (|| -> TCM<()> {
            // `dumbUnifier (compType comp) goalType = noConstraints (equalType
            // goalType (compType comp))`.
            crate::constraints::no_constraints(tc, |tc| crate::conversion::equal_type(tc, goal_ty, comp.ty))?;
            assign_meta(tc, goal, comp.term, goal_ty)
        })();
        if debug() {
            eprintln!(
                "MIMER   try {} : {} => {}",
                raw(tc, comp.term),
                raw(tc, comp.ty.term),
                match &r {
                    Ok(()) => "ok".to_owned(),
                    Err(e) => format!("{e:?}").chars().take(300).collect(),
                }
            );
        }
        match r {
            Ok(()) => Ok(true),
            Err(TCErr::TypeError(_) | TCErr::PatternErr(_) | TCErr::GenericException(_)) => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// `tryRefineAddMetas` (`Mimer.hs:662`).
    fn try_refine_add_metas(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, branch: &Branch, comp: &Comp) -> TCM<Option<Branch>> {
        let st = branch.state.clone();
        let (br2, comp2) = self.with_branch_and_goal(tc, &st, goal, |s, tc| {
            let comp2 = s.apply_to_metas_g(tc, comp.clone())?;
            let br2 = s.update_branch(tc, None, &[], branch)?;
            Ok((br2, comp2))
        })?;
        self.try_refine_with(tc, goal, goal_ty, &br2, &comp2)
    }

    /// `tryDataRecord` (`Mimer.hs:529`).
    fn try_data_record(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, branch: &Branch) -> TCM<Vec<Step>> {
        let st = branch.state.clone();
        self.with_branch_and_goal(tc, &st, goal, |s, tc| {
            let new_branches: Vec<Branch> = match tc.st.terms.view(goal_ty.term) {
                Term::Def(q, _) => {
                    let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)) else {
                        return ni("Mimer: a goal type whose head has no definition");
                    };
                    match def.the_def.clone() {
                        Defn::Record(rd) => {
                            // `tryRecord`.
                            let con = tc.st.terms.con_head(rd.con_head).name;
                            let comp = s.qname_to_component(tc, cost::RECORD_CON, con)?;
                            s.try_refine_add_metas(tc, goal, goal_ty, branch, &comp)?.into_iter().collect()
                        }
                        Defn::Datatype(dd) => {
                            // `tryData`: all the components first, then the
                            // refinements.
                            let mut comps = Vec::with_capacity(dd.cons.len());
                            for c in dd.cons.iter() {
                                comps.push(s.qname_to_component(tc, cost::DATA_CON, *c)?);
                            }
                            let mut v = Vec::new();
                            for c in &comps {
                                if let Some(b) = s.try_refine_add_metas(tc, goal, goal_ty, branch, c)? {
                                    v.push(b);
                                }
                            }
                            v
                        }
                        Defn::Axiom { .. } if is_agda_primitive_level(tc, q) => {
                            // `tryLevel`.
                            let hints = s.base.level.clone();
                            let mut v = Vec::new();
                            for c in &hints {
                                if let Some(b) = s.try_refine_add_metas(tc, goal, goal_ty, branch, c)? {
                                    v.push(b);
                                }
                            }
                            v
                        }
                        Defn::AbstractDefn(_) => {
                            return ni("Mimer: a goal whose type is abstract");
                        }
                        _ => Vec::new(),
                    }
                }
                Term::Sort(srt) => match tc.st.terms.view_sort(srt) {
                    Sort::Univ(Univ::UType, l) => s.try_set(tc, goal, goal_ty, branch, l)?,
                    _ => Vec::new(),
                },
                _ => Vec::new(),
            };
            let mut out = Vec::with_capacity(new_branches.len());
            for b in new_branches {
                out.push(s.check_solved(tc, b)?);
            }
            Ok(out)
        })
    }

    /// `trySet level`.
    fn try_set(&mut self, tc: &mut Tc<'_>, goal: MetaId, goal_ty: Type, branch: &Branch, level: crate::syntax_internal::LevelId) -> TCM<Vec<Branch>> {
        let l = crate::conversion::sorts::reduce_level_pub(tc, level)?;
        let lv = tc.st.terms.level(l);
        let plus: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
        let i = lv.constant;
        let mut cands: Vec<(Branch, Comp)> = Vec::new();
        if plus.is_empty() {
            if i > 0 {
                let lvl = tc.st.terms.closed_level(Tier::Scratch, i - 1);
                let srt = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, lvl);
                let term = tc.st.terms.sort_term(Tier::Scratch, srt);
                let id = s_fresh(self);
                cands.push((branch.clone(), Comp { id, name: None, pars: 0, term, ty: goal_ty, rec: false, metas: Vec::new(), cost: cost::SET }));
            }
        } else {
            let lt = crate::monad::builtin::level_type(tc)?;
            let (m, mterm) = new_value_meta(tc, lt)?;
            let lvl = tc.st.terms.max_level(Tier::Scratch, i.saturating_sub(1), &[PlusLevel { n: 0, atom: mterm }]);
            let srt = tc.st.terms.univ_sort(Tier::Scratch, Univ::UType, lvl);
            let term = tc.st.terms.sort_term(Tier::Scratch, srt);
            let id = s_fresh(self);
            let comp = Comp { id, name: None, pars: 0, term, ty: goal_ty, rec: false, metas: vec![m], cost: cost::SET };
            let br = self.update_branch(tc, None, &[m], branch)?;
            cands.push((br, comp));
        }
        let mut out = Vec::new();
        for (br, c) in &cands {
            if let Some(b) = self.try_refine_with(tc, goal, goal_ty, br, c)? {
                out.push(b);
            }
        }
        let mut more: Vec<Comp> = self.base.data_types.clone();
        more.extend(self.base.record_types.iter().cloned());
        more.extend(self.base.axioms.iter().cloned());
        for c in &more {
            if let Some(b) = self.try_refine_add_metas(tc, goal, goal_ty, branch, c)? {
                out.push(b);
            }
        }
        Ok(out)
    }

    /* -- checkSolved (Monad.hs:564) --------------------------------------------- */

    fn check_solved(&mut self, tc: &mut Tc<'_>, branch: Branch) -> TCM<Step> {
        self.restore(tc, &branch.state)?;
        let saved = std::mem::replace(&mut tc.env, self.top_env.clone());
        let r = (|| {
            let goals: Vec<MetaId> = branch
                .goals
                .iter()
                .copied()
                .filter(|m| !matches!(tc.st.meta(*m).instantiation, MetaInstantiation::InstV(_)))
                .collect();
            if !goals.is_empty() {
                return Ok(Step::Open(Branch { goals, ..branch.clone() }));
            }
            // `normaliseSolution $ apply (MetaV topMetaId []) metaArgs`.
            let args = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &self.env.teletype.tel);
            let v = tc.st.terms.meta_v(Tier::Scratch, self.top_meta, &args);
            let v = goals::normal_form_solution(tc, self.norm, v)?;
            Ok(Step::Result(self.render_top(tc, v)?))
        })();
        tc.env = saved;
        r
    }

    /// `blankNotInScope =<< reify v`, printed (`partitionStepResult`), for
    /// `v` in the hole's own context.
    fn render_top(&mut self, tc: &mut Tc<'_>, v: TermId) -> TCM<String> {
        {
            let full = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
            if has_meta(tc, full)? {
                return ni("a Mimer solution that still contains a meta");
            }
        }
        {
            let e = goals::reify_term_in_meta_with(tc, self.env, self.popts, self.ps, v, false)?;
            let bound: rustc_hash::FxHashSet<NameId> = self
                .env
                .ctx
                .iter()
                .chain(self.env.lets.iter().map(|l| &l.name))
                .filter(|x| x.concrete.is_in_scope() == agda_syntax::concrete::name::NameInScope::InScope)
                .map(|x| x.id)
                .collect();
            let e = super::make_case::blank_expr(&bound, e)?;
            let ce = goals::a2c_in_meta_scope_prec(tc.st, self.env, self.popts, self.ps, &e)?;
            Ok(agda_syntax::common::pretty::render(&agda_syntax::common::pretty::Pretty::pretty(&ce)))
        }
    }

    /* -- collectComponents (Monad.hs:239) ---------------------------------------- */

    fn collect_components(&mut self, tc: &mut Tc<'_>, ii: u32, opts: &Options) -> TCM<()> {
        // `ipClause`: the function and the names its `where` declares.
        let ipc = tc.st.display.as_deref().and_then(|d| d.ip_clause.get(&ii).cloned());
        let (fn_name, where_names): (Option<QNameId>, Vec<QNameId>) = match &ipc {
            Some(c) => {
                let mut ws = Vec::new();
                if let Some(d) = &c.clause.where_decls.decls {
                    for k in a::views::declared_names_vec(&**d) {
                        ws.push(tc.st.terms.intern_qname(k.thing));
                    }
                }
                (Some(c.f), ws)
            }
            None => (None, Vec::new()),
        };
        // `collectLHSVars ii`.
        self.base.rec_vars = self.collect_lhs_vars(tc, ipc.as_deref())?;
        // `getLetVars (costLet costs)`.
        let lets = self.env.lets.clone();
        for l in lets {
            let id = self.fresh();
            let ty = Type { sort: l.ty_sort, term: l.ty };
            self.base.let_vars.push(Comp {
                id,
                name: Some(l.name.id),
                pars: 0,
                term: l.value,
                ty,
                rec: false,
                metas: Vec::new(),
                cost: cost::LET,
            });
        }
        // `getEverythingInScope <$> lookupLocalMeta metaId`.
        let hint_names = everything_in_scope(tc, &self.env.scope);
        let level = crate::monad::builtin::get_builtin_name(&*tc.st, agda_syntax::builtin::BuiltinId::BuiltinLevel);
        // `explicitHints ++ (hintNames List.\\ explicitHints)`.
        let mut rest = hint_names;
        for h in &opts.explicit_hints {
            if let Some(p) = rest.iter().position(|x| x == h) {
                rest.remove(p);
            }
        }
        let mut names = opts.explicit_hints.clone();
        names.extend(rest);
        let this_module = fn_name.map(|f| tc.st.terms.qname(f).module_name.clone());
        let mut b = Base::default();
        for q in names {
            let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)).cloned() else {
                return ni("Mimer: a name in scope with no definition");
            };
            let ty = def.ty.get();
            let to_level = ends_in_level(tc, ty, level);
            let should_keep = opts.explicit_hints.contains(&q)
                || where_names.contains(&q)
                || match opts.hint_mode {
                    HintMode::Unqualified => {
                        let aq = tc.st.terms.qname(q).clone();
                        self.env.scope.is_name_in_scope_unqualified(&aq)
                    }
                    HintMode::AllModules => true,
                    HintMode::Module => Some(&tc.st.terms.qname(q).module_name) == this_module.as_ref(),
                    HintMode::NoHints => false,
                };
            match &def.the_def {
                Defn::Axiom { .. } => {
                    if to_level {
                        let c = self.qname_to_component(tc, cost::LEVEL, q)?;
                        b.level.insert(0, c);
                    } else if should_keep {
                        let c = self.qname_to_component(tc, cost::AXIOM, q)?;
                        b.axioms.insert(0, c);
                    }
                }
                Defn::Function(f) if f.with.is_none() && f.ext_lam.is_none() => {
                    let not_mutual = match fn_name {
                        None => true,
                        Some(d) => d != q && !f.mutual.as_ref().is_some_and(|ms| ms.contains(&d)),
                    };
                    if Some(q) == fn_name {
                        let mut c = self.qname_to_component(tc, cost::REC_CALL, q)?;
                        c.rec = true;
                        b.this_fn = Some(c);
                    } else if not_mutual && to_level {
                        let c = self.qname_to_component(tc, cost::LEVEL, q)?;
                        b.level.insert(0, c);
                    } else if not_mutual && should_keep {
                        let c = self.qname_to_component(tc, cost::FN, q)?;
                        b.fns.insert(0, c);
                    }
                }
                Defn::Function(_) => {}
                Defn::Datatype(_) => {
                    let c = self.qname_to_component(tc, cost::SET, q)?;
                    b.data_types.insert(0, c);
                }
                Defn::Record(rd) => {
                    let fields: Vec<QNameId> = rd.fields.iter().map(|f| f.thing).collect();
                    let mut projs = Vec::with_capacity(fields.len());
                    for f in fields {
                        projs.push(self.qname_to_component(tc, cost::SPECULATE_PROJ, f)?);
                    }
                    let c = self.qname_to_component(tc, cost::SET, q)?;
                    b.record_types.insert(0, c);
                    projs.extend(b.projections.drain(..));
                    b.projections = projs;
                }
                Defn::Constructor(_) => {}
                Defn::Primitive(p) => {
                    if is_primitive_sort(tc, &def, p) {
                        // `PrimitiveSort{} -> done`.
                    } else if to_level {
                        let c = self.qname_to_component(tc, cost::LEVEL, q)?;
                        b.level.insert(0, c);
                    } else if should_keep {
                        let c = self.qname_to_component(tc, cost::FN, q)?;
                        b.fns.insert(0, c);
                    }
                }
                Defn::DataOrRecSig { .. } | Defn::GeneralizableVar { .. } | Defn::AbstractDefn(_) => {}
            }
        }
        // `doSort = List.sortOn (arity . compType)`: stable.
        for v in [&mut b.fns, &mut b.data_types, &mut b.record_types, &mut b.projections, &mut b.axioms, &mut b.level] {
            let mut keyed: Vec<(usize, Comp)> = v.drain(..).map(|c| (arity(tc, c.ty), c)).collect();
            keyed.sort_by_key(|(k, _)| *k);
            *v = keyed.into_iter().map(|(_, c)| c).collect();
        }
        b.let_vars = std::mem::take(&mut self.base.let_vars);
        b.rec_vars = std::mem::take(&mut self.base.rec_vars);
        self.base = b;
        Ok(())
    }

    /// `qnameToComponent cost qname` (`Monad.hs:358`).
    fn qname_to_component(&mut self, tc: &mut Tc<'_>, c: i64, q: QNameId) -> TCM<Comp> {
        let Some(def) = tc.st.def_id(q).and_then(|d| tc.st.definition(d)).cloned() else {
            return ni("Mimer: a component with no definition");
        };
        let aq = tc.st.terms.qname(q).clone();
        let mparams = crate::rules::decl::free_vars_to_apply(tc, &aq)?;
        let margs: Vec<TermId> = mparams.iter().filter_map(|e| e.is_apply()).collect();
        if margs.len() != mparams.len() {
            return ni("Mimer: module parameters that are not applications");
        }
        let plain = |tc: &mut Tc<'_>| tc.st.terms.def(Tier::Scratch, q, &mparams);
        let (term, pars) = match &def.the_def {
            Defn::Constructor(cd) => {
                let t = tc.st.terms.con(Tier::Scratch, cd.src_con, agda_syntax::common::ConOrigin::ConOCon, &[]);
                (t, i64::from(cd.n_pars) - mparams.len() as i64)
            }
            Defn::Function(f) if f.projection.as_ref().is_some_and(|p| p.index > 0) => {
                let idx = i64::from(f.projection.as_ref().map_or(0, |p| p.index));
                let total = idx - 1;
                let kept: Vec<Elim> = mparams.iter().copied().skip(usize::try_from(total).unwrap_or(0)).collect();
                let t = tc.st.terms.def(Tier::Scratch, q, &kept);
                (t, (total - mparams.len() as i64).max(0))
            }
            Defn::DataOrRecSig { .. } | Defn::AbstractDefn(_) => {
                return ni("Mimer: a component that is a signature or abstract (__IMPOSSIBLE__)");
            }
            _ => (plain(tc), 0),
        };
        let Some(ty) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, def.ty.get(), &margs) else {
            return ni("Mimer: a definition's type that does not take its module parameters");
        };
        let id = self.fresh();
        Ok(Comp { id, name: Some(qname_name(tc, q)), pars, term, ty, rec: false, metas: Vec::new(), cost: c })
    }

    /// `collectLHSVars ii` (`Monad.hs:401`): every pattern variable of the
    /// clause, with the argument it sits under if it is under a constructor.
    fn collect_lhs_vars(&mut self, tc: &mut Tc<'_>, ipc: Option<&crate::monad::state::IPClause>) -> TCM<Vec<(TermId, i64)>> {
        let Some(ipc) = ipc else { return Ok(Vec::new()) };
        let Some(def) = tc.st.def_id(ipc.f).and_then(|d| tc.st.definition(d)).cloned() else {
            return Ok(Vec::new());
        };
        let Defn::Function(fd) = &def.the_def else { return Ok(Vec::new()) };
        let Some(clause) = fd.clauses.get(ipc.clause_no).cloned() else {
            return ni("Mimer: the hole's clause is not among the function's (!! fails)");
        };
        let par_count = match tc.env.cold.current_module {
            Some(m) => crate::rules::decl::get_module_free_vars(tc, m) as i64,
            None => 0,
        };
        let i_tel = tc.context_telescope().len() as i64;
        let c_tel = clause.tel.len() as i64;
        let shift = i_tel - c_tel;
        let mut out = Vec::new();
        for (i, nap) in clause.named_pats.iter().enumerate() {
            // `go False`, depth first, left to right.
            let mut work: Vec<(&crate::syntax_internal::DeBruijnPattern, bool)> = vec![(&nap.thing.thing, false)];
            while let Some((p, under)) = work.pop() {
                use crate::syntax_internal::Pattern as P;
                match p {
                    P::VarP(_, x) => {
                        if under {
                            let n = i64::from(x.index) + shift;
                            let Ok(n) = u32::try_from(n) else {
                                return ni("Mimer: a pattern variable outside the hole's context");
                            };
                            let v = tc.st.terms.var(Tier::Scratch, n, &[]);
                            out.push((v, i as i64 - par_count));
                        }
                    }
                    P::ConP(_, _, args) => {
                        for a in args.iter().rev() {
                            work.push((&a.thing.thing, true));
                        }
                    }
                    P::DotP(..) | P::LitP(..) | P::ProjP(..) | P::IApplyP(..) | P::DefP(..) => {}
                }
            }
        }
        Ok(out)
    }
}

/// `RAGDA_MIMER_DEBUG`: trace the search on stderr.
fn debug() -> bool {
    std::env::var_os("RAGDA_MIMER_DEBUG").is_some()
}

fn raw(tc: &Tc<'_>, t: TermId) -> String {
    agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, t))
}

/// Bump the component counter (a free function so it can be called while
/// `self` is otherwise borrowed).
fn s_fresh(s: &mut Search<'_>) -> u32 {
    s.fresh()
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

/// `reduce` on a type's term.
fn reduce_type(tc: &mut Tc<'_>, t: Type) -> TCM<Type> {
    let term = crate::reduce::reduce(tc, t.term)?;
    Ok(Type { sort: t.sort, term })
}

/// `newValueMeta DontRunMetaOccursCheck CmpLeq t`: `newValueMetaCtx`, which
/// eta-expands (`etaExpandMetaSafe`) and `instantiateFull`s the term.
fn new_value_meta(tc: &mut Tc<'_>, t: Type) -> TCM<(MetaId, TermId)> {
    let (m, v) = crate::meta_vars::new_value_meta_eta(tc, t)?;
    let v = crate::meta_vars::instantiate_full::instantiate_full(tc, v)?;
    Ok((m, v))
}

/// `assignMeta metaId term metaType` (`Monad.hs:82`): `assignV DirLeq` with
/// the meta's context arguments, in the meta's context.
fn assign_meta(tc: &mut Tc<'_>, m: MetaId, v: TermId, t: Type) -> TCM<()> {
    let tel = tc.context_telescope();
    let es = crate::telescope::tele_args(&mut tc.st.terms, Tier::Scratch, &tel);
    let args: Vec<(ArgInfoId, TermId)> = es
        .into_iter()
        .filter_map(|e| match e {
            Elim::Apply(i, v) => Some((i, v)),
            _ => None,
        })
        .collect();
    crate::meta_vars::assign(tc, CompareDirection::DirLeq, m, &args, v, CompareAs::AsTermsOf(t))
}

/// `applyToMetas 0 term typ` (`Monad.hs:173`): the metas in left-to-right
/// order.
fn apply_to_metas(tc: &mut Tc<'_>, term: TermId, ty: Type) -> TCM<(TermId, Type, Vec<MetaId>)> {
    let mut term = term;
    let mut ty = ty;
    let mut metas = Vec::new();
    loop {
        let Term::Pi(dom, _) = tc.st.terms.view(ty.term) else { break };
        let dom_ty = crate::rules::term::dom_type(tc, dom);
        let (m, mterm) = new_value_meta(tc, dom_ty)?;
        let info = inserted(tc, tc.st.terms.dom(dom).info);
        let Some(nt) = crate::telescope::pi_apply_m(tc, ty, &[mterm])? else {
            return ni("Mimer: a Pi type that does not take its argument");
        };
        ty = reduce_type(tc, nt)?;
        term = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, term, &[Elim::Apply(info, mterm)]);
        metas.push(m);
    }
    Ok((term, ty, metas))
}

/// `setOrigin Inserted`.
fn inserted(tc: &mut Tc<'_>, info: ArgInfoId) -> ArgInfoId {
    let mut ai = tc.st.terms.arg_info(info).clone();
    ai.origin = Origin::Inserted;
    tc.st.terms.intern_arg_info(ai)
}

fn def_type(tc: &Tc<'_>, q: QNameId) -> Option<Type> {
    tc.st.def_id(q).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
}

/// `qnameName`: the name whose reuse `sbComponentsUsed` counts.
fn qname_name(tc: &Tc<'_>, q: QNameId) -> NameId {
    tc.st.terms.qname(q).name.id
}

/// Structural equality of two terms (`Eq Term`), for the `lookup v
/// recCandTerms` of de Bruijn variables.
fn term_eq(tc: &mut Tc<'_>, a: TermId, b: TermId) -> bool {
    match (tc.st.terms.view(a), tc.st.terms.view(b)) {
        (Term::Var(i, es1), Term::Var(j, es2)) => {
            i == j && es1.is_empty() && es2.is_empty()
        }
        _ => false,
    }
}

/// `arity`: the Pis of a type, without reduction.
fn arity(tc: &mut Tc<'_>, t: Type) -> usize {
    let mut n = 0;
    let mut cur = t.term;
    // `view`, not `term`: a component's type may be a deferred substitution,
    // and `term` panics on an unforced one.
    while let Term::Pi(_, abs) = tc.st.terms.view(cur) {
        n += 1;
        cur = abs.body.term;
    }
    n
}

/// `endsInLevelTester`: does the type, without reduction, end in `Level`?
fn ends_in_level(tc: &mut Tc<'_>, t: Type, level: Option<QNameId>) -> bool {
    let Some(level) = level else { return false };
    let mut cur = t.term;
    loop {
        match tc.st.terms.view(cur) {
            Term::Pi(_, abs) => cur = abs.body.term,
            Term::Def(x, _) => return x == level,
            _ => return false,
        }
    }
}

/// `P.prettyShow qname == "Agda.Primitive.Level"`.
fn is_agda_primitive_level(tc: &Tc<'_>, q: QNameId) -> bool {
    tc.st.terms.qname(q).to_string() == "Agda.Primitive.Level"
}

/// Upstream's `PrimitiveSort`, which this port folds into `Primitive`: the
/// builtin sorts, whose type is itself a sort and whose body is one.
fn is_primitive_sort(tc: &Tc<'_>, def: &crate::monad::state::Definition, p: &crate::monad::state::PrimitiveData) -> bool {
    p.clauses.is_empty() && p.compiled.is_some() && matches!(tc.st.terms.term(def.ty.get().term), Term::Sort(_))
}

/// `getEverythingInScope` (`Monad.hs:143`): the first abstract name of
/// every concrete name in scope, in concrete-name order, of the kinds Mimer
/// can use.
fn everything_in_scope(tc: &mut Tc<'_>, scope: &agda_syntax::scope::base::ScopeInfo) -> Vec<QNameId> {
    use agda_syntax::abstract_syntax::name::KindOfName as K;
    let ns = scope.everything_in_scope();
    let mut out = Vec::new();
    for (_, xs) in ns.names.iter() {
        let x = xs.head();
        let ok = match x.kind {
            K::PatternSynName | K::GeneralizeName | K::DisallowedGeneralizeName | K::MacroName | K::QuotableName => false,
            K::ConName
            | K::CoConName
            | K::FldName
            | K::DataName
            | K::RecName
            | K::FunName
            | K::AxiomName
            | K::PrimName
            | K::OtherDefName => true,
        };
        if ok {
            out.push(tc.st.terms.intern_qname(x.name.clone()));
        }
    }
    out
}

//! Reclamation inside one long reduction: a mark-compact collection of the
//! machine's own heaps and of the scratch terms it allocated, at a safe point
//! between two steps.
//!
//! # Why
//!
//! A [`Machine`] allocates thunks, environment cells and scratch nodes as it
//! goes and, before this, freed none of them until its `run` returned.  A
//! constant-space loop such as `foo (suc n) t = foo n A` (`Succeed/Issue2159`)
//! therefore held about 250 bytes per step: at a million steps that is past
//! the live-heap budget (then 256 MiB) and the run refused (exit 86), where `agda`'s GHC
//! collector runs it in constant space.
//!
//! # What is live
//!
//! The roots are exactly the machine's state between two steps: the focus,
//! the control stack and the top gate.  [`walk_focus`], [`walk_frame`] and
//! [`walk_top`] visit every [`ThunkId`], [`EnvId`] and [`TermId`] in them,
//! with exhaustive matches, so a new frame or focus variant does not compile
//! until it says what it holds.  From there liveness follows the heaps: a
//! thunk keeps its environment, its term, its value and its quoted form; an
//! environment cell keeps its head thunk, its tail and its memoised
//! substitution.  The scratch side is [`ScratchGc`].
//!
//! # Long-lived state
//!
//! A step may extend long-lived state with *bare* scratch handles: a cubical
//! primitive that goes under a binder interns a context cell and a checkpoint
//! whose substitution is scratch, and [`TCState::promote_since`] promotes it
//! at the next declaration boundary.  Those handles are not the machine's to
//! move.  (Found the hard way: `Succeed/Issue3577` under
//! `RAGDA_REDUCE_GC_STRESS=1` read a checkpoint substitution out of a
//! collected range -- a panic, as designed, not a wrong answer.)
//!
//! So when [`TCState::long_lived_stamp`] has changed since the last look, a
//! collection first promotes what long-lived state acquired since the machine
//! started ([`TCState::promote_since_for_gc`], the promotion a declaration
//! boundary would do later anyway, and what `truncate_query_scratch` does
//! before it truncates).  After that no long-lived table names scratch of
//! this run, and everything above the machine's own mark
//! ([`Machine::gc_floor`]) is collectable.
//!
//! The rule this replaces pinned instead: the floor was raised to the
//! current high-water mark at every change of the stamp.  A cubical
//! evaluation changes it at almost every Kan step, so nearly nothing was
//! ever collected: the grammars library's
//! `Theory.Instances.Bags.Quicksort.Tests` held 2.4 GiB of scratch below the
//! floor after 1.7 million steps, with 96 kB live above it, and refused at
//! the heap budget.  The floor is still raised where the promotion cannot
//! run (a substitution or a promotion pass in progress).
//!
//! [`TCState::promote_since_for_gc`]: crate::monad::state::TCState::promote_since_for_gc
//! [`TCState::promote_since`]: crate::monad::state::TCState::promote_since
//! [`TCState::long_lived_stamp`]: crate::monad::state::TCState::long_lived_stamp
//!
//! Locals of a step are not roots because there are none at a safe point:
//! the collection runs at the top of [`Machine::run_focus`]'s loop, outside
//! every step, and the machines a step starts (a nested `whnf`) have
//! returned.  Everything a nested machine allocated is above this machine's
//! mark only if this machine still holds it, and then it is reached.
//!
//! # Why no result can change
//!
//! See [`crate::syntax_internal::compact`]: survivors move in order to fresh
//! indices, sharing is preserved exactly, and the vacated range becomes a hole
//! that panics when read.  Thunk and environment ids get the same treatment:
//! the survivors move above every id handed out so far ([`Machine::thunk_base`]),
//! so a missed root is a panic and never a different thunk.  A collection
//! that meets anything unexpected is abandoned before it changes anything,
//! and the machine carries on uncollected, exactly as before this existed.

use super::*;
use crate::syntax_internal::compact::ScratchGc;

/// Never collect a heap smaller than this; after a collection, wait until
/// the live heap has doubled.  32 MiB is twice what the largest single
/// reduction in either corpus was measured to need (see
/// the live-heap budget (then 256 MiB)), so ordinary runs never collect at all.
pub(super) const GC_MIN_BYTES: u64 = 32 << 20;

#[cfg(test)]
thread_local! {
    /// Tests: force [`stress`] on this thread, whatever the environment says.
    pub(super) static TEST_STRESS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Tests: collections completed on this thread.
    pub(super) static TEST_RUNS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    /// Tests: the most thunks plus environment cells any one collection on
    /// this thread kept.
    pub(super) static TEST_KEPT_MAX: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// `RAGDA_REDUCE_GC_STRESS=n`: collect every `n` steps.
pub(super) fn stress() -> u64 {
    #[cfg(test)]
    {
        let t = TEST_STRESS.with(|c| c.get());
        if t != 0 {
            return t;
        }
    }
    static S: std::sync::OnceLock<u64> = std::sync::OnceLock::new();
    *S.get_or_init(|| {
        std::env::var("RAGDA_REDUCE_GC_STRESS")
            .ok()
            .and_then(|s| s.parse().ok())
            .unwrap_or(0)
    })
}

/// `RAGDA_REDUCE_GC_LOG`: say why a collection was abandoned.
pub(super) fn log_refusal(steps: u64, why: &str) {
    if log_enabled() {
        eprintln!("[reduce-gc] step={steps} refused: {why}");
    }
}

/// `RAGDA_REDUCE_GC_LOG`: 0 off, 1 `count` (a running total at every power
/// of two), 2 anything else (one line per collection).
fn log_level() -> u8 {
    static S: std::sync::OnceLock<u8> = std::sync::OnceLock::new();
    *S.get_or_init(|| match std::env::var("RAGDA_REDUCE_GC_LOG") {
        Err(_) => 0,
        Ok(s) if s == "count" => 1,
        Ok(_) => 2,
    })
}

pub(super) fn log_enabled() -> bool {
    log_level() != 0
}

/// Collections, and scratch nodes and thunks they kept, in this process.
static TOTALS: [std::sync::atomic::AtomicU64; 3] = [
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
    std::sync::atomic::AtomicU64::new(0),
];

/// What a root walk does at each handle.
pub(super) trait Roots {
    fn thunk(&mut self, p: &mut ThunkId);
    fn env(&mut self, e: &mut EnvId);
    fn term(&mut self, t: &mut TermId);
    fn val(&mut self, n: &mut ValId);
    /// A slot's tag handle ([`Red`]); the terms of the tag it names are
    /// reached through the table, not here.
    fn red(&mut self, r: &mut Red);
}

fn walk_val(x: &mut Val, v: &mut impl Roots) {
    match x {
        Val::Term(t) => v.term(t),
        Val::Node(n) => v.val(n),
    }
}

fn walk_elim(e: &mut Elim, v: &mut impl Roots) {
    match e {
        Elim::Apply(_, t) => v.term(t),
        Elim::Proj(..) => {}
        Elim::IApply(x, y, r) => {
            v.term(x);
            v.term(y);
            v.term(r);
        }
    }
}

fn walk_not_blocked(nb: &mut NotBlocked, v: &mut impl Roots) {
    match nb {
        NotBlocked::StuckOn(e) => walk_elim(e, v),
        NotBlocked::Underapplied
        | NotBlocked::AbsurdMatch
        | NotBlocked::MissingClauses(_)
        | NotBlocked::ReallyNotBlocked => {}
    }
}

fn walk_spine(sp: &mut [Slot], v: &mut impl Roots) {
    for s in sp.iter_mut() {
        match &mut s.elim {
            SElim::Apply(_, p) => v.thunk(p),
            SElim::Proj(..) => {}
            SElim::IApply(x, y, r) => {
                v.thunk(x);
                v.thunk(y);
                v.thunk(r);
            }
        }
        v.red(&mut s.reduced);
    }
}

fn walk_match(m: &mut MatchState, v: &mut impl Roots) {
    let MatchState {
        f: _,
        root: _,
        path: _,
        // Its spine is on `Machine::args`, walked with the stack.
        base: _,
        orig,
        catchalls,
        why,
        blocker: _,
        simpl: _,
    } = m;
    if let Some(orig) = orig {
        walk_spine(&mut orig.0, v);
    }
    for c in catchalls.iter_mut() {
        walk_spine(&mut c.spine.0, v);
    }
    walk_not_blocked(why, v);
}

pub(super) fn walk_focus(f: &mut Focus, v: &mut impl Roots) {
    match f {
        // Its spine is on `Machine::args`, walked with the stack.
        Focus::Eval { term, env, base: _ } => {
            v.term(term);
            v.env(env);
        }
        Focus::Value {
            val,
            why,
            blocker: _,
        } => {
            walk_val(val, v);
            walk_not_blocked(why, v);
        }
        Focus::Match(m) => walk_match(m, v),
    }
}

pub(super) fn walk_frame(fr: &mut Frame, v: &mut impl Roots) {
    match fr {
        // Its slots are on `Machine::args`, walked with the stack.
        Frame::Apply { .. } => {}
        Frame::UpdateThunk(ps) => {
            for p in ps.iter_mut() {
                v.thunk(p);
            }
        }
        Frame::CaseArg(b) => {
            let CaseArgFrame { st, idx: _, thunk, end: _ } = b;
            walk_match(st, v);
            v.thunk(thunk);
        }
        Frame::PrimArg(b) => {
            let PrimArgFrame {
                p: _,
                f: _,
                arity: _,
                spine,
                idx: _,
                thunk,
            } = &mut **b;
            walk_spine(spine, v);
            v.thunk(thunk);
        }
        Frame::ListWalk(b) => {
            let ListWalkFrame {
                f: _,
                arity: _,
                spine,
                acc: _,
                pending_tail,
            } = &mut **b;
            walk_spine(spine, v);
            if let Some(t) = pending_tail {
                v.term(t);
            }
        }
        Frame::SucInc(_, _, _) => {}
        Frame::IntSub(b) => {
            let IntSubFrame {
                f: _,
                arity: _,
                spine,
                negative: _,
            } = &mut **b;
            walk_spine(spine, v);
        }
        Frame::IntArg(b) => {
            let IntArgFrame {
                p: _,
                f: _,
                arity: _,
                spine,
                idx: _,
                con: _,
                con_info: _,
                arg_info: _,
            } = &mut **b;
            walk_spine(spine, v);
        }
        Frame::IApplyArg(b) => {
            let IApplyArgFrame {
                head,
                spine,
                idx: _,
                thunk,
                blocker: _,
            } = &mut **b;
            match head {
                IApplyHead::Var(_)
                | IApplyHead::Def(_)
                | IApplyHead::Con(..)
                | IApplyHead::Meta(_) => {}
            }
            walk_spine(spine, v);
            v.thunk(thunk);
        }
        Frame::AddBlocker(_) => {}
    }
}

pub(super) fn walk_top(top: &mut Option<TopGate>, v: &mut impl Roots) {
    if let Some(TopGate {
        f: _,
        mode: _,
        reduct,
        simpl: _,
    }) = top
    {
        if let Some(t) = reduct {
            v.term(t);
        }
    }
}

/// The marking walk: collects the thunks and environments the roots name,
/// and hands their terms to the scratch collector.
struct Marker<'a> {
    gc: &'a mut ScratchGc,
    thunks: Vec<ThunkId>,
    envs: Vec<EnvId>,
    vals: Vec<ValId>,
    reds: Vec<Red>,
}

impl Roots for Marker<'_> {
    fn red(&mut self, r: &mut Red) {
        if r.index().is_some() {
            self.reds.push(*r);
        }
    }
    fn val(&mut self, n: &mut ValId) {
        self.vals.push(*n);
    }
    fn thunk(&mut self, p: &mut ThunkId) {
        self.thunks.push(*p);
    }
    fn env(&mut self, e: &mut EnvId) {
        if *e != NIL_ENV {
            self.envs.push(*e);
        }
    }
    fn term(&mut self, t: &mut TermId) {
        self.gc.root_term(*t);
    }
}

/// Roots the terms of a [`NotBlocked`] (which holds no machine handle).
struct RootTerms<'a>(&'a mut ScratchGc);

impl Roots for RootTerms<'_> {
    fn red(&mut self, _: &mut Red) {}
    fn thunk(&mut self, _: &mut ThunkId) {}
    fn env(&mut self, _: &mut EnvId) {}
    fn val(&mut self, _: &mut ValId) {}
    fn term(&mut self, t: &mut TermId) {
        self.0.root_term(*t);
    }
}

/// The rewriting walk: every handle to where it moved.
struct Mover<'a> {
    gc: &'a ScratchGc,
    old_thunk_base: u32,
    old_env_base: EnvId,
    old_val_base: u32,
    thunk_fwd: &'a [u32],
    env_fwd: &'a [u32],
    val_fwd: &'a [u32],
    red_fwd: &'a [u32],
}

const DEAD: u32 = u32::MAX;

impl Mover<'_> {
    fn thunk_id(&self, p: ThunkId) -> ThunkId {
        let n = self.thunk_fwd[ti(self.old_thunk_base, p)];
        assert!(
            n != DEAD,
            "reduction collector: thunk {} used but not marked",
            p.0
        );
        ThunkId(n)
    }
    fn env_id(&self, e: EnvId) -> EnvId {
        if e == NIL_ENV {
            return e;
        }
        let n = self.env_fwd[ei(self.old_env_base, e)];
        assert!(
            n != DEAD,
            "reduction collector: environment {e} used but not marked"
        );
        n
    }
    fn val_id(&self, v: ValId) -> ValId {
        let n = self.val_fwd[v.0.wrapping_sub(self.old_val_base) as usize];
        assert!(n != DEAD, "reduction collector: value {} used but not marked", v.0);
        ValId(n)
    }
    fn val_of(&self, v: Val) -> Val {
        match v {
            Val::Term(t) => Val::Term(self.gc.term(t)),
            Val::Node(n) => Val::Node(self.val_id(n)),
        }
    }
    fn selim(&self, e: SElim) -> SElim {
        match e {
            SElim::Apply(i, p) => SElim::Apply(i, self.thunk_id(p)),
            SElim::Proj(o, f) => SElim::Proj(o, f),
            SElim::IApply(x, y, r) => {
                SElim::IApply(self.thunk_id(x), self.thunk_id(y), self.thunk_id(r))
            }
        }
    }
}

impl Roots for Mover<'_> {
    fn red(&mut self, r: &mut Red) {
        if let Some(i) = r.index() {
            let n = self.red_fwd[i];
            assert!(n != DEAD, "reduction collector: slot tag {i} used but not marked");
            *r = Red::of_index(n as usize);
        }
    }
    fn val(&mut self, n: &mut ValId) {
        *n = self.val_id(*n);
    }
    fn thunk(&mut self, p: &mut ThunkId) {
        *p = self.thunk_id(*p);
    }
    fn env(&mut self, e: &mut EnvId) {
        *e = self.env_id(*e);
    }
    fn term(&mut self, t: &mut TermId) {
        *t = self.gc.term(*t);
    }
}

/// Give live entries of `live` consecutive new ids from `base`, the dead
/// ones [`DEAD`].
fn forward(live: &[bool], base: u32) -> Vec<u32> {
    let mut next = base;
    live.iter()
        .map(|&l| {
            if l {
                next += 1;
                next - 1
            } else {
                DEAD
            }
        })
        .collect()
}

/// Ids are not re-used while they last, so a collection spends as many as it
/// keeps; past half the space the survivors are renumbered from zero
/// instead (as a sliding scratch collection re-uses its indices,
/// `syntax_internal::compact::SLIDE_AT`), so that the id space does not
/// bound the work of a reduction.  Thunk and environment ids live only in
/// the machine's own state, all of which the root walk rewrites.
const ID_LIMIT: u64 = 1 << 31;

impl Machine {
    /// Collect at a safe point.  `Err(why)`: the collection was abandoned
    /// before it changed anything (see the module documentation).
    pub(super) fn collect(
        &mut self,
        tc: &mut Tc<'_>,
        focus: &mut Focus,
    ) -> Result<(), &'static str> {
        let Some(mark) = self.gc_floor else {
            return Err("no mark");
        };
        let Some(mut gc) = tc.st.terms.gc_begin(mark) else {
            return Err("the arena is mid-substitution or mid-promotion, or holds a scratch @rewrite domain");
        };
        let nt = self.thunks.len();
        let ne = self.envs.len();
        let nv = self.vals.len();
        let t_hw = self.thunk_base as u64 + nt as u64;
        let e_hw = self.env_base as u64 + ne as u64;
        let v_hw = self.val_base as u64 + nv as u64;
        let (t_hw, e_hw, v_hw) = if t_hw + nt as u64 >= ID_LIMIT / 2
            || e_hw + ne as u64 >= ID_LIMIT / 2
            || v_hw + nv as u64 >= ID_LIMIT / 2
        {
            (0, 0, 0)
        } else {
            (t_hw, e_hw, v_hw)
        };

        // 1. Mark: the roots, then the heaps they reach.
        //
        let mut thunk_live = vec![false; nt];
        let mut env_live = vec![false; ne];
        let mut val_live = vec![false; nv];
        let (mut tstack, mut estack, mut vstack, red_roots) = {
            let mut mk = Marker {
                gc: &mut gc,
                thunks: Vec::new(),
                envs: Vec::new(),
                vals: Vec::new(),
                reds: Vec::new(),
            };
            walk_focus(focus, &mut mk);
            for fr in self.ctrl.iter_mut() {
                walk_frame(fr, &mut mk);
            }
            walk_spine(&mut self.args, &mut mk);
            walk_top(&mut self.top, &mut mk);
            (mk.thunks, mk.envs, mk.vals, mk.reds)
        };
        // Slot tags are named only from the roots (no heap entry holds a
        // slot), so they are all marked by now; their terms are roots.
        let mut red_live = vec![false; self.reds.len()];
        for r in &red_roots {
            let Some(i) = r.index().filter(|&i| i < self.reds.len()) else {
                return Err("a stale slot tag");
            };
            if !red_live[i] {
                red_live[i] = true;
                if let Blocked::NotBlocked(nb, ()) = &self.reds[i] {
                    let mut nb = *nb;
                    walk_not_blocked(&mut nb, &mut RootTerms(&mut gc));
                }
            }
        }
        {
            loop {
                if let Some(p) = tstack.pop() {
                    // A thunk id the heap never handed out: abandon.
                    let Some(i) = p.0.checked_sub(self.thunk_base).map(|i| i as usize) else {
                        return Err("a stale thunk id");
                    };
                    let Some(slot) = self.thunks.get(i) else {
                        return Err("a stale thunk id");
                    };
                    if thunk_live[i] {
                        continue;
                    }
                    thunk_live[i] = true;
                    gc.root_term(slot.term);
                    match slot.state {
                        ThunkState::Whnf(Val::Term(v)) => gc.root_term(v),
                        ThunkState::Whnf(Val::Node(n)) => vstack.push(n),
                        ThunkState::Unevaled | ThunkState::BlackHole => {}
                    }
                    if let Some(q) = slot.quoted {
                        gc.root_term(q);
                    }
                    if slot.env != NIL_ENV {
                        estack.push(slot.env);
                    }
                } else if let Some(e) = estack.pop() {
                    let Some(i) = e.checked_sub(self.env_base).map(|i| i as usize) else {
                        return Err("a stale environment id");
                    };
                    let Some(node) = self.envs.get(i) else {
                        return Err("a stale environment id");
                    };
                    if env_live[i] {
                        continue;
                    }
                    env_live[i] = true;
                    tstack.push(node.head);
                    if node.tail != NIL_ENV {
                        estack.push(node.tail);
                    }
                    if let Some(s) = node.subst() {
                        gc.root_subst(s);
                    }
                } else if let Some(n) = vstack.pop() {
                    let Some(i) = n.0.checked_sub(self.val_base).map(|i| i as usize) else {
                        return Err("a stale value id");
                    };
                    let Some(node) = self.vals.get(i) else {
                        return Err("a stale value id");
                    };
                    if val_live[i] {
                        continue;
                    }
                    val_live[i] = true;
                    for e in node.spine.iter() {
                        match *e {
                            SElim::Apply(_, p) => tstack.push(p),
                            SElim::Proj(..) => {}
                            SElim::IApply(x, y, r) => {
                                tstack.push(x);
                                tstack.push(y);
                                tstack.push(r);
                            }
                        }
                    }
                    if node.env != NIL_ENV {
                        estack.push(node.env);
                    }
                    if let VHead::Lam(t) = node.head {
                        gc.root_term(t);
                    }
                    if let Some(t) = node.memo {
                        gc.root_term(t);
                    }
                    let mut why = node.why;
                    let mut rt = RootTerms(&mut gc);
                    walk_not_blocked(&mut why, &mut rt);
                } else {
                    break;
                }
            }
            tc.st.terms.gc_unforce(&mut gc);
            // Terms name no machine handle, so one trace after the heaps
            // reaches everything.
            if !gc.trace(&tc.st.terms) {
                tc.st.terms.gc_abandoned(&gc);
                return Err("the scratch graph is not as expected (a hole, a straddling range, or the index space)");
            }
        }

        // 2. Move the scratch terms.  From here on nothing is abandoned.
        let before = if log_enabled() {
            Some((
                self.heap_bytes() + tc.st.terms.scratch_live_bytes_since(mark),
                nt,
                ne,
            ))
        } else {
            None
        };
        gc.commit(&mut tc.st.terms);

        // 3. Move the thunks and environments, above every id handed out.
        let thunk_fwd = forward(&thunk_live, t_hw as u32);
        let env_fwd = forward(&env_live, e_hw as u32);
        let val_fwd = forward(&val_live, v_hw as u32);
        let red_fwd = forward(&red_live, 0);
        let mv = Mover {
            gc: &gc,
            old_thunk_base: self.thunk_base,
            old_env_base: self.env_base,
            old_val_base: self.val_base,
            thunk_fwd: &thunk_fwd,
            env_fwd: &env_fwd,
            val_fwd: &val_fwd,
            red_fwd: &red_fwd,
        };
        let mut thunks: Heap<ThunkSlot> = Heap::new();
        for (s, _) in self.thunks.iter().zip(&thunk_live).filter(|(_, &l)| l) {
            thunks.push(ThunkSlot {
                term: gc.term(s.term),
                env: mv.env_id(s.env),
                state: match s.state {
                    ThunkState::Whnf(v) => ThunkState::Whnf(mv.val_of(v)),
                    st @ (ThunkState::Unevaled | ThunkState::BlackHole) => st,
                },
                quoted: s.quoted.map(|q| gc.term(q)),
                quoted_at: s.quoted_at,
            });
        }
        let mut vals: Heap<ValNode> = Heap::with_capacity(val_live.iter().filter(|l| **l).count());
        let old_vals = std::mem::replace(&mut self.vals, Heap::new());
        for (i, n) in old_vals.into_iter_all().enumerate() {
            if val_live[i] {
                let mut why = n.why;
                let mut mvw = Mover { ..mv };
                walk_not_blocked(&mut why, &mut mvw);
                vals.push(ValNode {
                    head: match n.head {
                        VHead::Lam(t) => VHead::Lam(gc.term(t)),
                        h => h,
                    },
                    env: mv.env_id(n.env),
                    spine: n.spine.iter().map(|e| mv.selim(*e)).collect(),
                    why,
                    blocker: n.blocker,
                    memo: n.memo.map(|t| gc.term(t)),
                    memo_at: n.memo_at,
                });
            }
        }
        let mut envs: Heap<EnvNode> = Heap::with_capacity(env_live.iter().filter(|l| **l).count());
        for (i, n) in self.envs.iter().enumerate() {
            if env_live[i] {
                envs.push(EnvNode {
                    head: mv.thunk_id(n.head),
                    tail: mv.env_id(n.tail),
                    len: n.len,
                    subst: n.subst().map_or(NO_SUBST, |s| gc.subst(s).0),
                    subst_at: n.subst_at,
                    // The cells of a run are its tail chain, all live, and
                    // keep their order: still the cells right below.
                    run: n.run,
                });
            }
        }
        let mut reds: Vec<Blocked<()>> = Vec::with_capacity(red_live.iter().filter(|l| **l).count());
        for (b, _) in self.reds.drain(..).zip(&red_live).filter(|(_, &l)| l) {
            reds.push(match b {
                Blocked::NotBlocked(mut nb, ()) => {
                    let mut mvw = Mover { ..mv };
                    walk_not_blocked(&mut nb, &mut mvw);
                    Blocked::NotBlocked(nb, ())
                }
                b => b,
            });
        }
        self.reds = reds;
        let mut mv = mv;
        walk_focus(focus, &mut mv);
        for fr in self.ctrl.iter_mut() {
            walk_frame(fr, &mut mv);
        }
        walk_spine(&mut self.args, &mut mv);
        walk_top(&mut self.top, &mut mv);
        self.thunks = thunks;
        self.envs = envs;
        self.vals = vals;
        self.thunk_base = t_hw as u32;
        self.env_base = e_hw as u32;
        self.val_base = v_hw as u32;
        #[cfg(test)]
        {
            TEST_RUNS.with(|c| c.set(c.get() + 1));
            let kept = self.thunks.len() + self.envs.len();
            TEST_KEPT_MAX.with(|c| c.set(c.get().max(kept)));
        }
        if let Some((b, nt0, ne0)) = before {
            use std::sync::atomic::Ordering::Relaxed;
            let c = gc.live_counts();
            let n = TOTALS[0].fetch_add(1, Relaxed) + 1;
            let kept = TOTALS[1].fetch_add(c[0] as u64, Relaxed) + c[0] as u64;
            let kt =
                TOTALS[2].fetch_add(self.thunks.len() as u64, Relaxed) + self.thunks.len() as u64;
            if log_level() == 1 {
                if n.is_power_of_two() {
                    eprintln!(
                        "[reduce-gc] collections={n} scratch-nodes-kept={kept} thunks-kept={kt}"
                    );
                }
            } else {
                eprintln!(
                "[reduce-gc] step={} bytes {} -> {} thunks {} -> {} envs {} -> {} scratch live {:?}",
                self.steps,
                b,
                self.heap_bytes() + tc.st.terms.scratch_live_bytes_since(mark),
                nt0,
                self.thunks.len(),
                ne0,
                self.envs.len(),
                c
            );
            }
        }
        Ok(())
    }
}

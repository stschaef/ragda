//! `Agda.TypeChecking.Constraints`: the *solving* half of the constraint
//! machinery.
//!
//! The data half — the arena, the two queues, the `by_meta`/`by_problem`/
//! `by_def` wake-up index and the undo records — is
//! [`crate::monad::state::Constraints`], and landed in Wave 1.  This module is
//! everything that *runs*: adding and postponing constraints, problems,
//! waking, and the dispatcher that re-runs a woken constraint.
//!
//! # Deviation from the Haskell original
//!
//! * **A re-postponed constraint reuses its arena slot.**  Upstream's
//!   `takeAwakeConstraint` removes a constraint from the list and
//!   `addConstraint` conses a fresh `ProblemConstraint` on, so a constraint
//!   that is woken and re-slept a thousand times allocates a thousand records.
//!   [`crate::monad::state::TCState::resleep_constraint`] rewrites the
//!   blocker of the existing slot instead, which also keeps the wake-up index
//!   entries valid.
//! * **`Blocker::never` is absorbing for `both` and neutral for `either`.**
//!   Its unit is `Blocker::always`.  Every combination below is written
//!   against that and not against the intuition that "no blocker" means "no
//!   constraint": `unblockOnAll {}` is `alwaysUnblock`, `unblockOnAny {}` is
//!   `neverUnblock`.
//!
//! # The sharing hazard
//!
//! Adding a constraint is the one place in the solver where a term *crosses
//! into long-lived state*, and therefore the one place that must
//! [`crate::syntax_internal::Terms::promote`].  Promotion is memoised on the
//! scratch id, so a term whose subterms are shared is copied once per node
//! rather than once per path — without that, a conversion problem over a dag
//! with exponentially many paths does not terminate.  Everything else in this
//! module stays in the scratch tier.
//!
//! # What is deferred
//!
//! `UnquoteTactic`, `CheckFunDef` and `IsEmpty` need passes that are not in
//! this wave.  All three re-park on `neverUnblock`, which
//! `decl::check_solved` reports as `UnsolvedConstraints`: upstream parks them
//! the same way, and a constraint that can never be woken is a rejection
//! rather than a pretence.
//!
//! `FindInstance` is no longer among them — it dispatches to
//! [`crate::instance_arguments::find_instance`].  What it used to do is worth
//! keeping in view, because it is the shape of mistake this arm invites:
//! re-parking on `UnblockOnMeta(m)` meant "wait until somebody solves this
//! meta", and `m` is the very meta instance search exists to solve, so the
//! constraint slept forever, the meta stayed open, and `check_solved`
//! downgraded *that* to a warning.  Fifteen `~/agda/test/Fail` cases checked
//! clean.

use crate::conversion::{unpromote_as, CompareAs};
use crate::monad::base::{
    catch_pattern_err, pattern_violation, Closure, Comparison, TCErr, Tc, TCM,
};
use crate::monad::state::{Constraint, ConstraintId, IsForced, Polarity, ProblemConstraint};
use crate::syntax_internal::{Blocker, Elim, SortId, Term, TermId, Tier, Type};
use agda_syntax::common::{MetaId, ProblemId};
use smallvec::SmallVec;

/* -------------------------------------------------------------------------- */
/* Blockers                                                                   */
/* -------------------------------------------------------------------------- */

/// `updateBlocker`: drop metas that have been solved since the blocker was
/// built.
///
/// Upstream *is* `instantiate` on the `Blocker` functor.  Here the blocker is
/// plain data, so this walks it and substitutes `alwaysUnblock` for every
/// solved meta, which is exactly `unblockMeta` iterated.
pub fn update_blocker(tc: &mut Tc<'_>, b: Blocker) -> TCM<Blocker> {
    let mut ms = Vec::new();
    b.blocking_metas(&mut ms);
    let mut out = b;
    for m in ms {
        if !tc.st.is_open_meta(m) {
            out = out.unblock_meta(m);
        }
    }
    Ok(out)
}

/// `blockOnError`: turn *any* error into a blocked computation.
///
/// Note the guard: with `neverUnblock` the combinator is the identity, because
/// `unblockOnEither never b == b` and swallowing a type error into a blocker
/// that can never fire would lose the error.
pub fn block_on_error<R>(
    tc: &mut Tc<'_>,
    blocker: Blocker,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if blocker.is_never() {
        return k(tc);
    }
    match k(tc) {
        Err(TCErr::TypeError(_)) => Err(TCErr::PatternErr(blocker)),
        Err(TCErr::PatternErr(b2)) => Err(TCErr::PatternErr(blocker.either(b2))),
        other => other,
    }
}

/// `addOrUnblocker u m`: if `m` blocks, also accept `u` unblocking it.
///
/// The identity when `u` is `neverUnblock`, which is `either`'s unit.
pub fn add_or_unblocker<R>(
    tc: &mut Tc<'_>,
    u: Blocker,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if u.is_never() {
        return k(tc);
    }
    catch_pattern_err(tc, k, move |tc, u2| {
        let u = update_blocker(tc, u)?;
        pattern_violation(u.either(u2))
    })
}

/// `addAndUnblocker u m`: if `m` blocks, require `u` *as well*.
///
/// The identity when `u` is `alwaysUnblock`, which is `both`'s unit.
/// **`Blocker::never` is absorbing here**: `unblockOnAll` does not absorb it
/// (that asymmetry is upstream's and is load-bearing), so `both never b` is a
/// conjunction that can never be satisfied, which is the correct reading.
pub fn add_and_unblocker<R>(
    tc: &mut Tc<'_>,
    u: Blocker,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    if u.is_always() {
        return k(tc);
    }
    catch_pattern_err(tc, k, move |tc, u2| {
        let u = update_blocker(tc, u)?;
        pattern_violation(u.both(u2))
    })
}

/* -------------------------------------------------------------------------- */
/* Adding constraints                                                         */
/* -------------------------------------------------------------------------- */

/// `buildClosure`: four handles and the value.  Pins nothing (§1.8 item 1).
fn closure<A>(tc: &mut Tc<'_>, value: A) -> Closure<A> {
    let context = tc.intern_context();
    Closure {
        context,
        checkpoint: tc.env.current_checkpoint,
        scope: crate::monad::base::ScopeId(0),
        range: tc.env.cold.range,
        value,
    }
}

/// `addConstraint`: park `c` until `blocker` fires.
pub fn add_constraint(tc: &mut Tc<'_>, blocker: Blocker, c: Constraint) -> TCM<()> {
    // Upstream's precondition, which `TCState::add_constraint` asserts: the
    // blocker must not mention an already-solved meta.
    let blocker = update_blocker(tc, blocker)?;
    let problems: SmallVec<[ProblemId; 2]> = match &tc.env.active_problems {
        Some(ps) => ps.iter().copied().collect(),
        None => SmallVec::new(),
    };
    let cl = closure(tc, c);
    tc.st.add_constraint(ProblemConstraint {
        problems,
        unblocker: blocker,
        constraint: cl,
    });
    Ok(())
}

/// `catchConstraint (ValueCmp cmp a m n)`.
pub fn catch_value_constraint(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: CompareAs,
    m: TermId,
    n: TermId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    catch_pattern_err(tc, k, move |tc, b| {
        let (as_kind, ty) = crate::conversion::promote_as(tc, a);
        let lhs = tc.st.terms.promote(m);
        let rhs = tc.st.terms.promote(n);
        add_constraint(
            tc,
            b,
            Constraint::ValueCmp {
                cmp,
                as_kind,
                ty,
                lhs,
                rhs,
            },
        )
    })
}

/// `catchConstraint (ElimCmp …)`.
#[allow(clippy::too_many_arguments)]
pub fn catch_elim_constraint(
    tc: &mut Tc<'_>,
    pols: &[Polarity],
    fors: &[IsForced],
    a: Type,
    v: TermId,
    es1: &[Elim],
    es2: &[Elim],
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    let (pols, fors) = (pols.to_vec(), fors.to_vec());
    let (es1, es2) = (es1.to_vec(), es2.to_vec());
    catch_pattern_err(tc, k, move |tc, b| {
        let ty = tc.st.terms.promote_ty(a);
        let head = tc.st.terms.promote(v);
        let p1 = promote_elims(tc, &es1);
        let p2 = promote_elims(tc, &es2);
        add_constraint(
            tc,
            b,
            Constraint::ElimCmp {
                pols: pols.into_boxed_slice(),
                fors: fors.into_boxed_slice(),
                ty,
                head,
                es1: p1,
                es2: p2,
            },
        )
    })
}

fn promote_elims(tc: &mut Tc<'_>, es: &[Elim]) -> Box<[Elim]> {
    es.iter()
        .map(|e| match *e {
            Elim::Apply(i, t) => Elim::Apply(i, tc.st.terms.promote(t).get()),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(
                tc.st.terms.promote(x).get(),
                tc.st.terms.promote(y).get(),
                tc.st.terms.promote(r).get(),
            ),
        })
        .collect()
}

/// `catchConstraint (LevelCmp …)`.
pub fn catch_level_constraint(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: &crate::conversion::levels::LevelView,
    b: &crate::conversion::levels::LevelView,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    let (a, b) = (a.clone(), b.clone());
    catch_pattern_err(tc, k, move |tc, blocker| {
        let la = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, &a);
        let lb = crate::conversion::levels::alloc(&mut tc.st.terms, Tier::Scratch, &b);
        let ta = tc.st.terms.level_term(Tier::Scratch, la);
        let tb = tc.st.terms.level_term(Tier::Scratch, lb);
        let lhs = tc.st.terms.promote(ta);
        let rhs = tc.st.terms.promote(tb);
        add_constraint(tc, blocker, Constraint::LevelCmp { cmp, lhs, rhs })
    })
}

/// `addConstraint blocker (SortCmp cmp s1 s2)`.
pub fn add_sort_constraint(
    tc: &mut Tc<'_>,
    blocker: Blocker,
    cmp: Comparison,
    s1: SortId,
    s2: SortId,
) -> TCM<()> {
    let t1 = tc.st.terms.sort_term(Tier::Scratch, s1);
    let t2 = tc.st.terms.sort_term(Tier::Scratch, s2);
    let lhs = tc.st.terms.promote(t1);
    let rhs = tc.st.terms.promote(t2);
    add_constraint(tc, blocker, Constraint::SortCmp { cmp, lhs, rhs })
}

/// `addConstraint blocker (HasBiggerSort s)`.
pub fn add_has_bigger_sort(tc: &mut Tc<'_>, blocker: Blocker, s: SortId) -> TCM<()> {
    let t = tc.st.terms.sort_term(Tier::Scratch, s);
    let p = tc.st.terms.promote(t);
    add_constraint(tc, blocker, Constraint::HasBiggerSort(p))
}

/// `addConstraint blocker (HasPTSRule a s)`, with the pair packed into the
/// stuck `PiSort` it came from — see [`Constraint::HasPTSRule`].
pub fn add_has_pts_rule(tc: &mut Tc<'_>, blocker: Blocker, pi_sort: SortId) -> TCM<()> {
    let t = tc.st.terms.sort_term(Tier::Scratch, pi_sort);
    let p = tc.st.terms.promote(t);
    add_constraint(tc, blocker, Constraint::HasPTSRule(p))
}

/// `addConstraint blocker (ValueCmpOnFace …)`.
#[allow(clippy::too_many_arguments)]
pub fn add_value_cmp_on_face(
    tc: &mut Tc<'_>,
    blocker: Blocker,
    cmp: Comparison,
    phi: TermId,
    ty: Type,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    let phi = tc.st.terms.promote(phi);
    let ty = tc.st.terms.promote_ty(ty);
    let lhs = tc.st.terms.promote(u);
    let rhs = tc.st.terms.promote(v);
    add_constraint(
        tc,
        blocker,
        Constraint::ValueCmpOnFace {
            cmp,
            phi,
            ty,
            lhs,
            rhs,
        },
    )
}

/// `addConstraint (unblockOnMeta m) (UnBlock m)`.
pub fn add_unblock(tc: &mut Tc<'_>, m: MetaId) -> TCM<()> {
    add_constraint(tc, Blocker::UnblockOnMeta(m), Constraint::UnBlock(m))
}

/* -------------------------------------------------------------------------- */
/* Problems                                                                   */
/* -------------------------------------------------------------------------- */

/// `fresh :: ProblemId`.
pub fn fresh_problem(tc: &mut Tc<'_>) -> ProblemId {
    ProblemId(tc.st.fresh(crate::monad::state::Counter::Problem) as u64)
}

/// `newProblem_`: run `k` with a fresh problem id active, then solve the awake
/// queue.
pub fn new_problem(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<ProblemId> {
    let pid = new_problem_dont_wake(tc, k)?;
    solve_awake_constraints(tc, false)?;
    Ok(pid)
}

/// `newProblemDontWake_`.
pub fn new_problem_dont_wake(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<ProblemId> {
    let pid = fresh_problem(tc);
    let mut ps: Vec<ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    ps.push(pid);
    let ps: std::rc::Rc<Box<[ProblemId]>> = std::rc::Rc::new(ps.into_boxed_slice());
    tc.scoped(
        |e| {
            e.active_problems = Some(ps);
            e.flags.set_solving_constraints(true);
        },
        k,
    )?;
    wake_if_problem_solved(tc, pid);
    Ok(pid)
}

/// `solvingProblem`'s epilogue:
///
/// ```haskell
/// ifNotM (isProblemSolved pid) (return ()) $
///   wakeConstraints (wakeIfBlockedOnProblem pid . constraintUnblocker)
/// ```
///
/// Everything blocked on a problem that has just been discharged is moved to
/// the awake queue.  `isProblemSolved` also requires the problem not to be
/// active, which it cannot be here: every caller has left its scope.
fn wake_if_problem_solved(tc: &mut Tc<'_>, pid: ProblemId) {
    if tc
        .env
        .active_problems
        .as_ref()
        .is_some_and(|ps| ps.contains(&pid))
    {
        return;
    }
    if is_problem_solved(tc, pid) {
        let w = tc.st.wake_constraints_on_problem(pid);
        if crate::monad::base::debug_constraints_enabled() && !w.is_empty() {
            eprintln!("[wake] problem {pid:?} solved: woke {w:?}");
            let mut i = 0u32;
            while (i as usize) < tc.st.constraint_arena_len() {
                let c = crate::monad::state::ConstraintId(i);
                let pc = tc.st.constraint(c);
                eprintln!(
                    "   c{i} live={} problems={:?} blocker={:?} {:?}",
                    tc.st.constraint_is_live(c),
                    pc.problems,
                    pc.unblocker,
                    format!("{:?}", pc.constraint.value).chars().take(60).collect::<String>()
                );
                i += 1;
            }
        }
    }
}

/// `isProblemSolved`: does the problem have any live constraint left?
#[must_use]
pub fn is_problem_solved(tc: &Tc<'_>, pid: ProblemId) -> bool {
    tc.st.constraints_for_problem(pid).is_empty()
}

/// `stealConstraints pid`: hand `pid`'s remaining constraints to the enclosing
/// problems.
pub fn steal_constraints(tc: &mut Tc<'_>, pid: ProblemId) {
    let into: Vec<ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    if into.is_empty() {
        return;
    }
    tc.st.steal_constraints(pid, &into);
}

/// `noConstraints`: run `k` and fail if it leaves constraints behind.
pub fn no_constraints<T>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    let pid = fresh_problem(tc);
    let mut ps: Vec<ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    ps.push(pid);
    let ps: std::rc::Rc<Box<[ProblemId]>> = std::rc::Rc::new(ps.into_boxed_slice());
    let r = tc.scoped(
        |e| {
            e.active_problems = Some(ps);
            e.flags.set_solving_constraints(true);
        },
        k,
    )?;
    solve_awake_constraints(tc, false)?;
    let left = tc.st.constraints_for_problem(pid);
    if left.is_empty() {
        Ok(r)
    } else {
        Err(TCErr::TypeError(Box::new(
            crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range: tc.env.cold.range,
                context: crate::monad::context::ContextId::EMPTY,
                checkpoint: tc.env.current_checkpoint,
                kind: crate::monad::base::TypeError::UnsolvedConstraints(
                    left.into_boxed_slice(),
                ),
            },
        )))
    }
}

/// `guardConstraint c blocker`: run `blocker`; solve `c` if it left nothing
/// behind, otherwise park `c` on the problem.
pub fn guard_constraint(
    tc: &mut Tc<'_>,
    c: Constraint,
    blocker: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    let pid = new_problem(tc, blocker)?;
    if is_problem_solved(tc, pid) {
        solve_constraint(tc, c)
    } else {
        add_constraint(tc, Blocker::UnblockOnProblem(pid), c)
    }
}

/* -------------------------------------------------------------------------- */
/* Waking and solving                                                         */
/* -------------------------------------------------------------------------- */

/// `wakeupConstraints x`: everything blocked on `x` gets a chance, then the
/// awake queue is drained.
pub fn wakeup_constraints(tc: &mut Tc<'_>, x: MetaId) -> TCM<()> {
    tc.st.wake_constraints_on_meta(x);
    solve_awake_constraints(tc, false)
}

/// `solveAwakeConstraints`.
///
/// `force` corresponds to upstream's `solveSomeAwakeConstraints _ True`: solve
/// even when already inside the solver.  Without it, re-entrancy is refused,
/// which is what stops `assign` → `wakeupConstraints` → `compareTerm` →
/// `assign` from looping.
pub fn solve_awake_constraints(tc: &mut Tc<'_>, force: bool) -> TCM<()> {
    if !force && tc.env.flags.solving_constraints() {
        return Ok(());
    }
    let saved = tc.env.active_problems.take();
    let r = tc.scoped(
        |e| {
            e.flags.set_solving_constraints(true);
            e.active_problems = None;
        },
        |tc| {
            while let Some(c) = tc.st.take_awake_constraint() {
                with_constraint(tc, c)?;
            }
            Ok(())
        },
    );
    tc.env.active_problems = saved;
    r
}

/// How many times a woken constraint may ask to be retried immediately before
/// it is put back to sleep.
///
/// Upstream re-`addConstraint`s on `alwaysUnblock`, which lands the constraint
/// back in the awake queue; the loop terminates only because something changed.
/// A bound is cheaper than trusting that, and hitting it leaves the constraint
/// asleep on `neverUnblock`, i.e. reported as unsolved rather than spun on.
const MAX_IMMEDIATE_RETRIES: u32 = 8;

/// `withConstraint solveConstraint c`: restore the constraint's context, then
/// re-run it.
fn with_constraint(tc: &mut Tc<'_>, c: ConstraintId) -> TCM<()> {
    for _ in 0..MAX_IMMEDIATE_RETRIES {
        match with_constraint_once(tc, c)? {
            Retry::Done => return Ok(()),
            Retry::Again => {}
        }
    }
    tc.st.resleep_constraint(c, Blocker::never());
    Ok(())
}

enum Retry {
    Done,
    Again,
}

fn with_constraint_once(tc: &mut Tc<'_>, c: ConstraintId) -> TCM<Retry> {
    let pc = tc.st.constraint(c).clone();
    let entries = tc.st.contexts.entries(pc.constraint.context);
    let mut cx = crate::monad::context::Context::empty();
    for e in entries.into_iter().rev() {
        cx.push(e);
    }
    let problems: std::rc::Rc<Box<[ProblemId]>> =
        std::rc::Rc::new(pc.problems.to_vec().into_boxed_slice());
    let value = pc.constraint.value.clone();
    let cp = pc.constraint.checkpoint;
    let range = pc.constraint.range;
    let r = tc.scoped(
        |e| {
            e.context = cx;
            e.current_checkpoint = cp;
            e.active_problems = Some(problems);
            std::rc::Rc::make_mut(&mut e.cold).range = range;
        },
        |tc| solve_constraint(tc, value),
    );
    if crate::monad::base::debug_constraints_enabled() {
        eprintln!(
            "[solve] c{} -> {}; live constraints now {}",
            c.0,
            match &r {
                Ok(()) => "Ok".to_string(),
                Err(TCErr::PatternErr(b)) => format!("PatternErr({b:?})"),
                Err(e) => format!("Err({})", format!("{e:?}").chars().take(60).collect::<String>()),
            },
            tc.st.live_constraints().count()
        );
    }
    match r {
        // A constraint that blocks again goes back to sleep in the *same*
        // arena slot; see the module header.
        Err(TCErr::PatternErr(b)) => {
            let b = update_blocker(tc, b)?;
            if b.is_always() {
                // "Retry right away": something changed during the attempt
                // (typically `attemptPruning` committed a prune and then threw).
                Ok(Retry::Again)
            } else {
                tc.st.resleep_constraint(c, b);
                Ok(Retry::Done)
            }
        }
        Err(e) => Err(e),
        // `withConstraint` runs the constraint under `solvingProblems pids`,
        // whose epilogue wakes whatever was blocked on each problem the
        // constraint belonged to, if solving it discharged that problem.
        Ok(()) => {
            for p in pc.problems.iter() {
                wake_if_problem_solved(tc, *p);
            }
            Ok(Retry::Done)
        }
    }
}

/// `solveConstraint_`: the dispatcher.
pub fn solve_constraint(tc: &mut Tc<'_>, c: Constraint) -> TCM<()> {
    match c {
        Constraint::ValueCmp {
            cmp,
            as_kind,
            ty,
            lhs,
            rhs,
        } => {
            let a = unpromote_as(as_kind, ty);
            crate::conversion::compare_as(tc, cmp, a, lhs.get(), rhs.get())
        }
        Constraint::ValueCmpOnFace {
            cmp,
            phi,
            ty,
            lhs,
            rhs,
        } => crate::conversion::compare_term_on_face(
            tc,
            cmp,
            phi.get(),
            ty.get(),
            lhs.get(),
            rhs.get(),
        ),
        Constraint::ElimCmp {
            pols,
            fors,
            ty,
            head,
            es1,
            es2,
        } => crate::conversion::compare_elims(
            tc,
            &pols,
            &fors,
            ty.get(),
            head.get(),
            &es1,
            &es2,
        ),
        Constraint::SortCmp { cmp, lhs, rhs } => {
            crate::conversion::sorts::compare_sort_terms(tc, cmp, lhs.get(), rhs.get())
        }
        Constraint::LevelCmp { cmp, lhs, rhs } => {
            crate::conversion::levels::compare_level_terms(tc, cmp, lhs.get(), rhs.get())
        }
        Constraint::HasBiggerSort(s) => {
            let Term::Sort(s) = tc.st.terms.term(s.get()) else {
                return crate::monad::base::impossible();
            };
            crate::conversion::sorts::has_bigger_sort(tc, s)
        }
        // `solveConstraint_ (HasPTSRule a s) = hasPTSRule a s`
        // (`Conversion.hs`'s `solveConstraint_`).  The payload is the stuck
        // `PiSort` the check built; unpack it into upstream's `(a, s)` plus
        // the domain sort and re-run.
        Constraint::HasPTSRule(p) => {
            let Term::Sort(s) = tc.st.terms.term(p.get()) else {
                return crate::monad::base::impossible();
            };
            let crate::syntax_internal::Sort::PiSort(d, s1, cod) = tc.st.terms.sort(s) else {
                return crate::monad::base::impossible();
            };
            crate::conversion::sorts::has_pts_rule(tc, d, s1, cod)
        }
        Constraint::CheckMetaInst(m) => crate::meta_vars::check_meta_inst(tc, m),
        Constraint::UnBlock(m) => solve_unblock(tc, m),
        // `solveConstraint_ (FindInstance m cands)`.
        //
        // The candidate list on the constraint is always `None` here; see
        // `instance_arguments`' note on why the refined list is recomputed
        // rather than carried.  Note also what *not* to do in this arm: it
        // used to answer `patternViolation (UnblockOnMeta m)`, which says
        // "retry when `m` is solved" — but `m` is the very meta instance
        // search was supposed to solve, so the constraint slept forever and
        // the argument was never resolved.
        Constraint::FindInstance { meta, .. } => {
            crate::instance_arguments::find_instance(tc, meta)
        }
        Constraint::IsEmpty(_) | Constraint::CheckFunDef(_) | Constraint::UnquoteTactic(_) => {
            pattern_violation(Blocker::never())
        }
    }
}

/// `solveConstraint_ (UnBlock m)`.
fn solve_unblock(tc: &mut Tc<'_>, m: MetaId) -> TCM<()> {
    use crate::monad::base::{Frozen, MetaInstantiation};
    if tc.st.meta(m).frozen == Frozen::Frozen || !tc.env.flags.assign_metas() {
        return add_constraint(tc, Blocker::always(), Constraint::UnBlock(m));
    }
    match tc.st.meta(m).instantiation.clone() {
        MetaInstantiation::BlockedConst(t) => crate::meta_vars::assign_term(tc, m, &[], t.get()),
        // Wave 4: `Rules/*.hs` is here now, so the problem can actually be run.
        // This is the only line of `constraints.rs` the elaborator touches; the
        // dispatcher itself lives in `rules::check_type_checking_problem`,
        // because the problem is plain data (`TypeCheckingProblem`'s
        // defunctionalisation note).
        MetaInstantiation::PostponedTypeCheckingProblem(p) => {
            crate::rules::solve_postponed(tc, m, p)
        }
        MetaInstantiation::InstV(_) | MetaInstantiation::OpenMeta(_) => {
            crate::monad::base::impossible()
        }
    }
}

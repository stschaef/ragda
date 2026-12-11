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
    // ```haskell
    // blockOnError blocker f
    //   | otherwise = f `catchError` blockOnError' blocker      -- Reduce.hs:162
    // ```
    //
    // `catchError`, not `catchError_`: on a `TypeError` the TCM state is
    // rewound to what it was before `f` ran (`Monad/Base.hs:6973`), so an
    // assignment made on the way to the error does not survive into the
    // postponed constraint.  Without the rewind, `Fail/Issue878`'s
    // `_r.P := args.P a` (made while comparing `ext (record {..}) tt` with
    // `ext a tt tt` at the blocked type `_28`) stayed committed after that
    // comparison was postponed, and then woke `_r.P tt = ⊤` into an eager
    // `UnequalTerms`.  A `PatternErr` keeps its state, as upstream's does
    // (see [`crate::monad::base::try_speculative`]).
    let mark = tc.st.undo_mark();
    match k(tc) {
        Err(TCErr::TypeError(_)) => {
            tc.st.rollback(mark);
            Err(TCErr::PatternErr(blocker))
        }
        Err(TCErr::PatternErr(b2)) => {
            tc.st.commit(mark);
            Err(TCErr::PatternErr(blocker.either(b2)))
        }
        other => {
            match &other {
                // Any other error propagates, and upstream rewinds for it
                // too before rethrowing (`err -> throwError err` runs after
                // the state reset).
                Err(_) => tc.st.rollback(mark),
                Ok(_) => tc.st.commit(mark),
            }
            other
        }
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

/// `buildClosure`: four handles and the value.  Pins nothing.
fn closure<A>(tc: &mut Tc<'_>, value: A) -> Closure<A> {
    let context = tc.intern_context();
    let red = tc
        .st
        .side
        .intern_red_env(crate::monad::base::RedEnv::of(&tc.env));
    Closure {
        red,
        context,
        allowed: tc.env.allowed_reductions,
        checkpoint: tc.env.current_checkpoint,
        scope: crate::monad::base::ScopeId(0),
        range: tc.closure_range(),
        value,
    }
}

/// Not upstream: record every meta that `c` or `blocker` mentions as
/// constrained (`TCState::mark_constrained`), for the termination checker's
/// `MetaV` arm.  Runs on every constraint offered, whether it is parked,
/// simplified away or refused under pure conversion.
fn mark_constraint_metas(tc: &mut Tc<'_>, blocker: &Blocker, c: &Constraint) {
    let mut ms: Vec<MetaId> = Vec::new();
    blocker.blocking_metas(&mut ms);
    match c {
        Constraint::IsEmpty(_, ty) => crate::meta_vars::all_metas_in_ty(tc, ty.get(), &mut ms),
        Constraint::HasBiggerSort(t) | Constraint::HasPTSRule(t) | Constraint::CheckSizeLtSat(t) => {
            crate::meta_vars::all_metas_in(tc, t.get(), &mut ms)
        }
        Constraint::CheckDataSort { sort, .. } => {
            crate::meta_vars::all_metas_in(tc, sort.get(), &mut ms)
        }
        Constraint::UsableAtModality { sort, term, .. } => {
            if let Some(s) = sort {
                crate::meta_vars::all_metas_in(tc, s.get(), &mut ms);
            }
            crate::meta_vars::all_metas_in(tc, term.get(), &mut ms)
        }
        Constraint::CheckMetaInst(m) => ms.push(*m),
        // A postponed definition: its metas do not exist yet.
        Constraint::CheckFunDef { .. } => {}
        _ => {
            let mut set = rustc_hash::FxHashSet::default();
            if crate::generalize::constraint_metas(tc, c, &mut set).is_err() {
                tc.st.poison_constrained();
            }
            ms.extend(set);
        }
    }
    for m in ms {
        tc.st.mark_constrained(m);
    }
}

/// `reduce =<< instantiateFull c` on a constraint about to be parked
/// (`addConstraintTCM`, `Constraints.hs:85`), with `instance Reduce
/// Constraint` (`Reduce.hs:1072`): each side of a comparison, the type it is
/// at, and each argument of an `ElimCmp` spine to weak-head normal form.
///
/// It is observable: `constraintMetas` (generalisation's `isConstrained`)
/// reads the parked terms, so `P x =< x ∈ P` must be parked as
/// `P x =< P x'`.  Kept unreduced, the implicit arguments of `_∈_` made the
/// metas of `P`'s own type "constrained", so they were neither generalised
/// nor solved (stdlib `Data.List.Relation.Unary.Any.Properties`).
///
/// # Deviation from the Haskell original
///
/// Sort and level constraints (`SortCmp`, `LevelCmp`, `HasBiggerSort`,
/// `HasPTSRule`, `CheckDataSort`) are instantiated but not reduced: their
/// solvers reduce on entry, and this port has no `Reduce` on a stored sort
/// node.  `UsableAtModality`, `CheckLockedVars` and `UnquoteTactic` are kept
/// as filed.
fn reduce_constraint(tc: &mut Tc<'_>, c: Constraint) -> TCM<Constraint> {
    use crate::meta_vars::instantiate_full::{instantiate_full, instantiate_full_type};
    fn term(tc: &mut Tc<'_>, t: TermId) -> TCM<crate::syntax_internal::Persistent<TermId>> {
        let t = instantiate_full(tc, t)?;
        let t = crate::reduce::reduce(tc, t)?;
        Ok(tc.st.terms.promote(t))
    }
    // `instance Reduce Type`: `workOnTypes $ El s <$> reduce' t`.
    fn ty(tc: &mut Tc<'_>, a: Type) -> TCM<crate::syntax_internal::Persistent<Type>> {
        let a = instantiate_full_type(tc, a)?;
        let t = crate::reduce::whnf_type(tc, a.term)?.ignore();
        Ok(tc.st.terms.promote_ty(Type { sort: a.sort, term: t }))
    }
    fn inst(tc: &mut Tc<'_>, t: TermId) -> TCM<crate::syntax_internal::Persistent<TermId>> {
        let t = instantiate_full(tc, t)?;
        Ok(tc.st.terms.promote(t))
    }
    fn elims(tc: &mut Tc<'_>, es: &[Elim]) -> TCM<Box<[Elim]>> {
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            out.push(match *e {
                Elim::Apply(i, t) => Elim::Apply(i, term(tc, t)?.get()),
                Elim::Proj(o, f) => Elim::Proj(o, f),
                Elim::IApply(x, y, r) => {
                    Elim::IApply(term(tc, x)?.get(), term(tc, y)?.get(), term(tc, r)?.get())
                }
            });
        }
        Ok(out.into_boxed_slice())
    }
    Ok(match c {
        Constraint::ValueCmp { cmp, as_kind, ty: a, lhs, rhs } => {
            // `instance Reduce CompareAs`: only `AsTermsOf a` carries a type.
            let a = match as_kind {
                crate::monad::state::CompareAsKind::TermsOf => ty(tc, a.get())?,
                _ => a,
            };
            Constraint::ValueCmp {
                cmp,
                as_kind,
                ty: a,
                lhs: term(tc, lhs.get())?,
                rhs: term(tc, rhs.get())?,
            }
        }
        Constraint::ValueCmpOnFace { cmp, phi, ty: a, lhs, rhs } => Constraint::ValueCmpOnFace {
            cmp,
            phi: term(tc, phi.get())?,
            ty: ty(tc, a.get())?,
            lhs: term(tc, lhs.get())?,
            rhs: term(tc, rhs.get())?,
        },
        Constraint::ElimCmp { pols, fors, ty: a, head, es1, es2 } => Constraint::ElimCmp {
            pols,
            fors,
            ty: ty(tc, a.get())?,
            head: term(tc, head.get())?,
            es1: elims(tc, &es1)?,
            es2: elims(tc, &es2)?,
        },
        Constraint::IsEmpty(r, a) => Constraint::IsEmpty(r, ty(tc, a.get())?),
        // `reduce' (FindInstance r m cs) = FindInstance r m <$> mapM reduce' cs`
        // with `instance Reduce Candidate` (`Reduce.hs:1108`):
        // `Candidate q <$> reduce' u <*> reduce' t <*> pure ov` — the term and
        // its type, to weak-head normal form.  This is what offers 1lab's
        // `instance ShowL = mk go` as `λ … → mk go` on the retry; see
        // `instance_arguments::find_instance_`.
        Constraint::FindInstance { meta, candidates: Some(cs), vars, scope } => {
            let mut out = Vec::with_capacity(cs.len());
            for c in cs.iter() {
                out.push(crate::instance_arguments::StoredCandidate {
                    kind: c.kind,
                    term: term(tc, c.term.get())?,
                    ty: ty(tc, c.ty.get())?,
                    overlap: c.overlap,
                });
            }
            Constraint::FindInstance { meta, candidates: Some(out.into()), vars, scope }
        }
        Constraint::SortCmp { cmp, lhs, rhs } => Constraint::SortCmp {
            cmp,
            lhs: inst(tc, lhs.get())?,
            rhs: inst(tc, rhs.get())?,
        },
        Constraint::LevelCmp { cmp, lhs, rhs } => Constraint::LevelCmp {
            cmp,
            lhs: inst(tc, lhs.get())?,
            rhs: inst(tc, rhs.get())?,
        },
        other => other,
    })
}

/// `addConstraint`: park `c` until `blocker` fires.
///
/// The constraint goes on the *sleeping* list whatever its blocker
/// (`addConstraint' = addConstraintTo stSleepingConstraints`,
/// `Monad/Constraints.hs:232`): an `alwaysUnblock` one sleeps until the next
/// wake-up of any kind.  This port used to put an `alwaysUnblock` constraint
/// straight on the awake queue, which is the same thing only for a constraint
/// that does not re-add itself when retried.  Two that do, both busy loops:
///
/// * `UnBlock` on a frozen meta (`Constraints.hs:304`): TypeTopology's
///   `Locales.InitialFrame` re-added `UnBlock _718` 1.4 million times in 30 s.
/// * any comparison under `dontAssignMetas`, whose assignment is refused with
///   `patternViolation alwaysUnblock` (`assignWrapper`) and whose closure
///   keeps `envAssignMetas`: `f x rewrite bla ? = ?`
///   (`test/interaction/Issue1110b`), where rewrite's `isReflexive` test
///   compares the meta with `zero`, re-added it until the process was killed
///   at 4 GB.  Parked, `noConstraints` finds it and the test fails, as
///   upstream's does.
pub fn add_constraint(tc: &mut Tc<'_>, blocker: Blocker, c: Constraint) -> TCM<()> {
    add_constraint_with(tc, blocker, c, true)
}

/// `addAwakeConstraint` (`addAwakeConstraint' = addConstraintTo
/// stAwakeConstraints`, `Monad/Constraints.hs:235`): straight onto the awake
/// queue.  Upstream has one caller, `newInstanceMetaCtx`
/// (`MetaVars.hs:264`), always with `alwaysUnblock`.
pub fn add_awake_constraint(tc: &mut Tc<'_>, blocker: Blocker, c: Constraint) -> TCM<()> {
    add_constraint_with(tc, blocker, c, false)
}

fn add_constraint_with(tc: &mut Tc<'_>, blocker: Blocker, c: Constraint, asleep: bool) -> TCM<()> {
    mark_constraint_metas(tc, &blocker, &c);
    // `addConstraint u c = ifImpureConv (addConstraintTCM u c) $ patternViolation u`
    // (`Constraints.hs:50`).
    if tc.env.flags.pure_conversion() {
        return pattern_violation(blocker);
    }
    // "Need to reduce to reveal possibly blocking metas":
    // `c <- reduce =<< instantiateFull c` (`Constraints.hs:85`).
    let c = reduce_constraint(tc, c)?;
    // `caseMaybeM (simpl c) {-no-} (addConstraint' unblock c) $ {-yes-} \ cs ->
    //    mapM_ solveConstraint_ cs` (`Constraints.hs:82`): a level inequality
    // whose reverse is already parked is an equality, solved here.
    if let Constraint::LevelCmp { cmp, lhs, rhs } = &c {
        let (cmp, lhs, rhs) = (*cmp, lhs.get(), rhs.get());
        if let Some(cs) = crate::level_constraints::simplify(tc, cmp, lhs, rhs)? {
            for (cmp, a, b) in cs {
                crate::conversion::levels::compare_level(tc, cmp, &a, &b)?;
            }
            return Ok(());
        }
    }
    // Upstream's precondition, which `TCState::add_constraint` asserts: the
    // blocker must not mention an already-solved meta.
    let blocker = update_blocker(tc, blocker)?;
    let problems: SmallVec<[ProblemId; 2]> = match &tc.env.active_problems {
        Some(ps) => ps.iter().copied().collect(),
        None => SmallVec::new(),
    };
    let cl = closure(tc, c);
    let pc = ProblemConstraint {
        problems,
        unblocker: blocker,
        constraint: cl,
        vars: crate::rules::VarsSnapshot(tc.env.vars.clone()),
        depths: crate::monad::state::EnvDepths {
            instance: tc.env.cold.instance_depth,
            injectivity: tc.env.cold.injectivity_depth,
            syntactic_equality_spent: tc.env.cold.syntactic_equality_spent,
        },
    };
    let id = if asleep {
        tc.st.add_constraint(pc)
    } else {
        tc.st.add_awake_constraint(pc)
    };
    record_constraint_site(tc, id);
    Ok(())
}

/// What `buildClosure` keeps of the environment for *printing* constraint
/// `id`, which the closure here does not carry.
fn record_constraint_site(tc: &mut Tc<'_>, id: crate::monad::state::ConstraintId) {
    // `buildClosure`'s `envCall` and names, for error rendering only.
    crate::error_pretty::record_constraint(tc, id);
    // `buildClosure`'s scope and names, for printing the constraint in the
    // goal buffer (`Pretty/Constraint.hs` `prettyConstraint`) or a batch
    // run's `NonFatalErrors` (`DisplaySites::print_sites`), as `newMeta`
    // records `DisplaySites::meta_sites`.
    if tc.st.display.as_deref().is_some_and(|d| d.print_sites) {
        let here = (
            tc.st.display.as_deref().map_or(crate::monad::base::ScopeId(0), |d| d.current),
            crate::monad::state::MetaSite {
                vars: tc.env.vars.clone(),
                module: tc.env.cold.current_module,
                cold: tc.env.cold.clone(),
            },
        );
        if let Some(d) = tc.st.display.as_deref_mut() {
            match d.constraint_site_override.clone() {
                None => {
                    d.constraint_sites.insert(id, here);
                }
                Some(Some(site)) => {
                    d.constraint_sites.insert(id, site);
                }
                Some(None) => {
                    d.constraint_sites.remove(&id);
                }
            }
        }
    }
}

/// The twin link of a blocked term or a postponed problem
/// (`blockTermOnProblem`, `MetaVars.hs:596-600`; `postponeTypeCheckingProblem`,
/// `:656-659`):
///
/// ```haskell
/// cmp <- buildProblemConstraint_ (unblockOnMeta x) (ValueCmp CmpEq (AsTermsOf t) v (MetaV x es))
/// listenToMeta (CheckConstraint i cmp) x
/// ```
///
/// `buildProblemConstraint_` is `ProblemConstraint Set.empty unblock <$>
/// buildClosure c` (`Monad/Constraints.hs:211`): no problems ("this
/// constraint is woken up when unblocking, so it doesn't need a problem id"),
/// and none of `addConstraint`'s reduction or simplification.  The constraint
/// is a *listener* on `x`, not a sleeping constraint: see
/// [`crate::monad::state::TCState::listen_check_constraint`].
pub fn listen_to_meta(tc: &mut Tc<'_>, x: MetaId, c: Constraint) -> TCM<()> {
    let blocker = Blocker::UnblockOnMeta(x);
    mark_constraint_metas(tc, &blocker, &c);
    let cl = closure(tc, c);
    let pc = ProblemConstraint {
        problems: SmallVec::new(),
        unblocker: blocker,
        constraint: cl,
        vars: crate::rules::VarsSnapshot(tc.env.vars.clone()),
        depths: crate::monad::state::EnvDepths {
            instance: tc.env.cold.instance_depth,
            injectivity: tc.env.cold.injectivity_depth,
            syntactic_equality_spent: tc.env.cold.syntactic_equality_spent,
        },
    };
    let id = tc.st.listen_check_constraint(x, pc);
    record_constraint_site(tc, id);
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

/// `addConstraint b $ CheckDataSort name s` (`Rules/Data.hs:237`).
pub fn add_check_data_sort(
    tc: &mut Tc<'_>,
    blocker: Blocker,
    name: crate::syntax_internal::QNameId,
    s: crate::syntax_internal::SortId,
) -> TCM<()> {
    let t = tc.st.terms.sort_term(Tier::Scratch, s);
    let sort = tc.st.terms.promote(t);
    add_constraint(tc, blocker, Constraint::CheckDataSort { name, sort })
}

/// `addConstraint blocker (HasPTSRule a s)`, with the pair packed into a
/// `Pi` term — see [`Constraint::HasPTSRule`].
pub fn add_has_pts_rule(
    tc: &mut Tc<'_>,
    blocker: Blocker,
    d: crate::syntax_internal::DomId,
    s1: SortId,
    cod: crate::syntax_internal::Abs<SortId>,
) -> TCM<()> {
    let dd = crate::syntax_internal::Dom { sort: Some(s1), ..*tc.st.terms.dom(d) };
    let d = tc.st.terms.alloc_dom(Tier::Scratch, dd);
    let body = tc.st.terms.sort_term(Tier::Scratch, cod.body);
    let ds = tc.st.terms.dummy_s(Tier::Scratch, agda_utils::intern("HasPTSRule"));
    let cod_ty = crate::syntax_internal::Abs {
        name: cod.name,
        kind: cod.kind,
        body: crate::syntax_internal::Type { sort: ds, term: body },
    };
    let t = tc.st.terms.pi(Tier::Scratch, d, cod_ty);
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
#[track_caller]
pub fn fresh_problem(tc: &mut Tc<'_>) -> ProblemId {
    let p = ProblemId(tc.st.fresh(crate::monad::state::Counter::Problem) as u64);
    // `solvingProblem`'s `verboseBracket "tc.constr.solve" 50 ("working on
    // problem " ++ show pid)`, numbered as `agda` prints it: for comparing
    // the two supplies draw for draw (`PrintSites::problem_numbers_base`).
    static DEBUG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if *DEBUG.get_or_init(|| std::env::var_os("RAGDA_PROBLEM_DEBUG").is_some()) {
        if let Some(base) = tc.st.printing.problem_numbers_base {
            eprintln!("working on problem {} {}", p.0 + 1 - u64::from(base), std::panic::Location::caller());
        }
    }
    p
}

/// `newProblem_`: run `k` with a fresh problem id active, then solve the awake
/// queue.
#[track_caller]
pub fn new_problem(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<ProblemId> {
    let pid = new_problem_dont_wake(tc, k)?;
    // `solvingProblem pid` (`Monad/Constraints.hs:25-33`): once the action
    // is done, a problem with nothing left wakes what was waiting on it.
    wake_if_problem_solved(tc, pid);
    solve_awake_constraints(tc, false)?;
    Ok(pid)
}

/// The tail of `solvingProblem`/`solvingProblems` (`Monad/Constraints.hs:28-32,
/// 40-44`):
///
/// ```haskell
/// ifNotM (isProblemSolved pid) (return ()) $
///   wakeConstraints (wakeIfBlockedOnProblem pid . constraintUnblocker)
/// ```
///
/// # This was missing, and every `UnblockOnProblem` slept for ever
///
/// [`crate::monad::state::TCState::wake_constraints_on_problem`] existed and
/// was correct, but had no caller: nothing ever woke a constraint parked on a
/// problem.  A postponed checking problem guarded on a problem
/// (`guard_constraint`, `block_term_on_problem`'s `UnBlock`) therefore stayed
/// parked even once every constraint of that problem had been solved, and
/// `check_solved` reported it.  It is `wakeConstraints`, not
/// `wakeConstraints'`: upstream does not hold back instance constraints here.
pub fn wake_if_problem_solved(tc: &mut Tc<'_>, pid: ProblemId) {
    if is_problem_solved(tc, pid) {
        tc.st.wake_constraints_on_problem(pid);
    }
}

/// `newProblemDontWake_`.
#[track_caller]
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
    Ok(pid)
}

/// `isProblemSolved` (`Monad/Constraints.hs:47`):
///
/// ```haskell
/// isProblemSolved' completely pid = do
///   active <- viewTC eActiveProblems
///   pure $! not (Set.member pid active)
///        && not (any belongsToUs (tc ^. stAwakeConstraints))
///        && not (any belongsToUs (tc ^. stSleepingConstraints))
///   where
///     belongsToUs c
///       | Set.notMember pid (constraintProblems c)         = False
///       | isBlockingConstraint (clValue $ theConstraint c) = True
///       | otherwise                                        = completely
/// ```
///
/// with `completely = False`: a problem is solved once no *blocking*
/// constraint of it is left.  A leftover `LevelCmp`/`SortCmp` does not
/// block the term the problem was guarding (`blockTermOnProblem`), it stays
/// a constraint of its own.
#[must_use]
pub fn is_problem_solved(tc: &Tc<'_>, pid: ProblemId) -> bool {
    let active = tc
        .env
        .active_problems
        .as_ref()
        .is_some_and(|ps| ps.contains(&pid));
    !active && is_problem_solved_pp(tc, pid)
}

/// `isProblemSolved''` (`Monad/Constraints.hs:66`): the same without the
/// active-problems test.
#[must_use]
pub fn is_problem_solved_pp(tc: &Tc<'_>, pid: ProblemId) -> bool {
    !tc.st
        .constraints_for_problem(pid)
        .into_iter()
        .any(|c| is_blocking_constraint(&tc.st.constraint(c).constraint.value))
}

/// `isBlockingConstraint` (`Monad/Constraints.hs:251`).
#[must_use]
pub fn is_blocking_constraint(c: &crate::monad::state::Constraint) -> bool {
    use crate::monad::state::Constraint as C;
    !matches!(
        c,
        C::SortCmp { .. }
            | C::LevelCmp { .. }
            | C::FindInstance { .. }
            | C::ResolveInstanceHead { .. }
            | C::HasBiggerSort(..)
            | C::HasPTSRule(..)
            | C::CheckDataSort { .. }
    )
}

/// `stealConstraints pid`: hand `pid`'s remaining constraints to the enclosing
/// problems.
pub fn steal_constraints(tc: &mut Tc<'_>, pid: ProblemId) {
    // `ifImpureConv (stealConstraintsTCM w) $ return ()` (`Constraints.hs:62`).
    if tc.env.flags.pure_conversion() {
        return;
    }
    let into: Vec<ProblemId> = match &tc.env.active_problems {
        Some(v) => v.to_vec(),
        None => Vec::new(),
    };
    if into.is_empty() {
        return;
    }
    tc.st.steal_constraints(pid, &into);
}

/// `nonConstraining = dontAssignMetas . noConstraints`
/// (`Constraints.hs:192`): run `k` with meta assignment off, and fail if it
/// leaves constraints behind.
///
/// # Deviation: no `solveAwakeConstraints` at the end
///
/// [`no_constraints`] finishes by waking and solving the problem's
/// constraints.  With assignment off, an assignment attempt postpones with
/// `Blocker::always()` (`assign_wrapper`), so the woken constraint postpones
/// again, and this port's solver loops forever on it (it hung
/// `test/Fail/Issue4135`).  Nothing can make progress on such a constraint
/// while assignment is off. Any constraint the problem still has after `k`
/// would survive that solve, so `k` fails here as soon as it leaves one.
#[track_caller]
pub fn non_constraining<T>(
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
            e.flags.set_assign_metas(false);
        },
        k,
    )?;
    let left = tc.st.constraints_for_problem(pid);
    if left.is_empty() {
        Ok(r)
    } else {
        Err(TCErr::TypeError(Box::new(
            crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range: tc.error_cold_range(),
                context: crate::monad::context::ContextId::EMPTY,
                checkpoint: tc.env.current_checkpoint,
                site: 0,
                kind: crate::monad::base::TypeError::UnsolvedConstraints(
                    left.into_boxed_slice(),
                ),
            },
        )))
    }
}

/// `noConstraints`: run `k` and fail if it leaves constraints behind.
#[track_caller]
pub fn no_constraints<T>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    no_constraints_(tc, false, k)
}

/// `reallyNoConstraints = noConstraints' True` (`Constraints.hs:164`): "As
/// 'noConstraints' but also fail for non-blocking constraints."
#[track_caller]
pub fn really_no_constraints<T>(
    tc: &mut Tc<'_>,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
) -> TCM<T> {
    no_constraints_(tc, true, k)
}

/// `noConstraints' includingNonBlocking problem` (`Constraints.hs:171`).
#[track_caller]
fn no_constraints_<T>(
    tc: &mut Tc<'_>,
    including_non_blocking: bool,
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
    wake_if_problem_solved(tc, pid);
    solve_awake_constraints(tc, false)?;
    // `noConstraints = noConstraints' False` (`Constraints.hs:161`, `:174`):
    // "Consider only blocking constraints unless includingNonBlocking".  A
    // non-blocking constraint (`LevelCmp`, `SortCmp`, `FindInstance`, …) is
    // not an error here; it stays in the store, to be solved or reported as
    // unsolved later, exactly as upstream.  Without the filter a frozen
    // level meta in a type-based with-abstraction (`hole : u ≡ w` against
    // `_≡_ {lzero} …`) failed the check, and the inspect idiom's `refl` was
    // not abstracted (`test/Succeed/Issue8312`).
    let left: Vec<_> = tc
        .st
        .constraints_for_problem(pid)
        .into_iter()
        .filter(|&c| {
            including_non_blocking
                || is_blocking_constraint(&tc.st.constraint(c).constraint.value)
        })
        .collect();
    // `RAGDA_NC_DEBUG`: what the problem left, for triage (the ids in the
    // error are often gone by the time it is reported).
    if !left.is_empty() && std::env::var_os("RAGDA_NC_DEBUG").is_some() {
        for &c in &left {
            let pc = tc.st.constraint(c).clone();
            let body = match &pc.constraint.value {
                Constraint::ValueCmp { cmp, lhs, rhs, .. } => {
                    // Instantiated, so that a solved blocker shows.
                    let mut t = |x: crate::syntax_internal::TermId| {
                        let x = crate::meta_vars::instantiate_full::instantiate_full(tc, x).unwrap_or(x);
                        agda_syntax::common::pretty::render(&crate::pretty::raw_term(&tc.st.terms, x))
                    };
                    let (l, r) = (t(lhs.get()), t(rhs.get()));
                    format!("ValueCmp {cmp:?} {l} =?= {r}")
                }
                other => format!("{other:?}").chars().take(600).collect(),
            };
            eprintln!("[noConstraints] left {c:?} blocked {:?}: {body}", pc.unblocker);
        }
    }
    if left.is_empty() {
        Ok(r)
    } else {
        Err(TCErr::TypeError(Box::new(
            crate::monad::base::TypeErrorData {
                call: tc.env.call.clone(),
                range: tc.error_cold_range(),
                context: crate::monad::context::ContextId::EMPTY,
                checkpoint: tc.env.current_checkpoint,
                site: 0,
                kind: crate::monad::base::TypeError::UnsolvedConstraints(
                    left.into_boxed_slice(),
                ),
            },
        )))
    }
}

/// `guardConstraint c blocker`: run `blocker`; solve `c` if it left nothing
/// behind, otherwise park `c` on the problem.
#[track_caller]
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
    // `wakeConstraints` and `solveSomeAwakeConstraints` are both
    // `ifImpureConv … $ return ()` (`Constraints.hs:56,59`).
    if tc.env.flags.pure_conversion() {
        return Ok(());
    }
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
    solve_some_awake_constraints(tc, |_| true, force)
}

/// `solveSomeAwakeConstraints solveThis force` (`Constraints.hs:265`): solve
/// the awake constraints satisfying `solve_this`, each time the first such
/// one (`takeAwakeConstraint' solveThis`).  The others stay awake, in order,
/// for the next `solveAwakeConstraints`.
pub fn solve_some_awake_constraints(
    tc: &mut Tc<'_>,
    solve_this: impl Fn(&crate::monad::state::Constraint) -> bool + Copy,
    force: bool,
) -> TCM<()> {
    // `solveSomeAwakeConstraints s f = ifImpureConv (…) $ return ()`
    // (`Constraints.hs:56`).
    if tc.env.flags.pure_conversion() {
        return Ok(());
    }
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
            while let Some(c) = tc.st.take_awake_constraint_where(solve_this) {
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
/// Upstream re-`addConstraint`s on `alwaysUnblock`, which puts the constraint
/// on the *sleeping* list (`addConstraint'`, `Monad/Constraints.hs:232`) to be
/// woken by the next wake-up of any kind.  Retrying on the spot first is this
/// port's shortcut; past the bound the constraint goes where upstream puts it
/// at once, asleep on `alwaysUnblock`.
///
/// It used to go to sleep on `neverUnblock` instead, which no blocker-driven
/// wake-up reaches: a constraint upstream would retry was then reported
/// unsolved, an exit-42 verdict made by the bound rather than by upstream.
const MAX_IMMEDIATE_RETRIES: u32 = 8;

/// `enterClosure (theConstraint c)`: run `k` in the constraint's closure
/// (context, names, checkpoint, reducibility, depth counters, range), the
/// same environment [`with_constraint`] re-solves it in.
pub fn in_constraint_closure<R>(
    tc: &mut Tc<'_>,
    c: ConstraintId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<R>,
) -> TCM<R> {
    let pc = tc.st.constraint(c).clone();
    let entries = tc.st.contexts.entries(pc.constraint.context);
    let mut cx = crate::monad::context::Context::empty();
    for e in entries.into_iter().rev() {
        cx.push(e);
    }
    let vars = pc.vars.0.clone();
    let cp = pc.constraint.checkpoint;
    let range = pc.constraint.range;
    let red = tc.st.side.red_env(pc.constraint.red);
    let allowed = pc.constraint.allowed;
    let depths = pc.depths;
    tc.scoped(
        |e| {
            e.context = cx;
            e.vars = vars;
            e.current_checkpoint = cp;
            red.restore(e);
            if depths != crate::monad::state::EnvDepths::of(&e.cold) {
                let c = std::rc::Rc::make_mut(&mut e.cold);
                c.instance_depth = depths.instance;
                c.injectivity_depth = depths.injectivity;
                c.syntactic_equality_spent = depths.syntactic_equality_spent;
            }
            e.allowed_reductions = allowed;
        },
        |tc| tc.enter_closure_range(range, k),
    )
}

/// `withConstraint solveConstraint c`: restore the constraint's context, then
/// re-run it.
pub(crate) fn with_constraint(tc: &mut Tc<'_>, c: ConstraintId) -> TCM<()> {
    for _ in 0..MAX_IMMEDIATE_RETRIES {
        match with_constraint_once(tc, c)? {
            Retry::Done => return Ok(()),
            Retry::Again => {}
        }
    }
    tc.st.resleep_constraint_always(c);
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
    // `enterClosure`: the context's names too (see `VarsSnapshot`).
    let vars = pc.vars.0.clone();
    let cp = pc.constraint.checkpoint;
    let range = pc.constraint.range;
    // `enterClosure`'s `clEnv`, as far as reducibility goes: the abstract
    // mode, module and opaque block the constraint was created in.
    let red = tc.st.side.red_env(pc.constraint.red);
    let allowed = pc.constraint.allowed;
    let depths = pc.depths;
    // Printing only: a constraint re-parked while this one is re-solved was
    // made in this one's closure, so it inherits this one's recorded site.
    let site = tc
        .st
        .display
        .as_deref()
        .filter(|d| d.print_sites)
        .map(|d| d.constraint_sites.get(&c).cloned());
    let saved_site = match site {
        Some(s) => tc
            .st
            .display
            .as_deref_mut()
            .map(|d| std::mem::replace(&mut d.constraint_site_override, Some(s))),
        None => None,
    };
    let r = tc.scoped(
        |e| {
            e.context = cx;
            e.vars = vars;
            e.current_checkpoint = cp;
            e.active_problems = Some(problems);
            red.restore(e);
            // `withEnv clEnv`: the closure's whole environment, of which these
            // three counters are the part that bounds a search or a shortcut
            // (`eInstanceDepth`, `eInjectivityDepth`, `eSyntacticEqualityFuel`).
            if depths != crate::monad::state::EnvDepths::of(&e.cold) {
                let c = std::rc::Rc::make_mut(&mut e.cold);
                c.instance_depth = depths.instance;
                c.injectivity_depth = depths.injectivity;
                c.syntactic_equality_spent = depths.syntactic_equality_spent;
            }
            e.allowed_reductions = allowed;
        },
        // `enterClosure`'s `envRange`.
        |tc| {
            tc.enter_closure_range(range, |tc| {
                crate::error_pretty::in_constraint(tc, c, |tc| solve_constraint(tc, value))
            })
        },
    );
    if let (Some(saved), Some(d)) = (saved_site, tc.st.display.as_deref_mut()) {
        d.constraint_site_override = saved;
    }
    // `solvingProblems pids (f c)`: upstream's `f c` re-parks a blocked
    // comparison itself (`catchConstraint`), so the problem check below runs
    // after a re-park too.  Here the re-park is the `resleep_constraint` in
    // the `PatternErr` arm; either way the woken constraints land on the
    // awake queue, which the caller is draining.
    let r = match r {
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
        Ok(()) => Ok(Retry::Done),
    };
    // Only once the attempt is settled: during `Retry::Again` the constraint
    // is off both queues, so its own problems would look spuriously solved.
    if let Ok(Retry::Done) = r {
        // Solved for good unless it went back to sleep: out of the index.
        tc.st.retire_constraint(c);
        for pid in pc.problems.iter() {
            wake_if_problem_solved(tc, *pid);
        }
    }
    r
}

/// `solveConstraint_`: the dispatcher.
pub fn solve_constraint(tc: &mut Tc<'_>, c: Constraint) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::SolveConstraint);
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
        // `solveConstraint_ (CheckLockedVars a b c d) = checkLockedVars a b c d`
        // (`Constraints.hs:335`).
        Constraint::CheckLockedVars { t, ty, lk } => {
            crate::lock::check_locked_vars(tc, t.get(), ty.get(), lk.get())
        }
        Constraint::HasBiggerSort(s) => {
            let Term::Sort(s) = tc.st.terms.view(s.get()) else {
                return crate::monad::base::impossible();
            };
            crate::conversion::sorts::has_bigger_sort(tc, s)
        }
        // `solveConstraint_ (CheckDataSort q s) = checkDataSort q s`
        // (`Constraints.hs:338`).
        Constraint::CheckDataSort { name, sort } => {
            let Term::Sort(s) = tc.st.terms.view(sort.get()) else {
                return crate::monad::base::impossible();
            };
            crate::rules::data::check_data_sort(tc, name, s)
        }
        // `solveConstraint_ (UsableAtModality cc ms mod t) =
        // usableAtModality' ms cc mod t` (`Constraints.hs:341`).
        Constraint::UsableAtModality { what, sort, modality, term } => {
            let ms = match sort {
                None => None,
                Some(p) => {
                    let Term::Sort(s) = tc.st.terms.view(p.get()) else {
                        return crate::monad::base::impossible();
                    };
                    Some(s)
                }
            };
            crate::rules::data::usable_at_modality(tc, what, ms, &modality, term.get())
        }
        // `solveConstraint_ (HasPTSRule a s) = hasPTSRule a s`
        // (`Conversion.hs`'s `solveConstraint_`).  The payload is the pair
        // packed as a `Pi` term (`add_has_pts_rule`); unpack it into
        // upstream's `(a, s)` plus the domain sort and re-run.
        Constraint::HasPTSRule(p) => {
            let Term::Pi(d, cod) = tc.st.terms.view(p.get()) else {
                return crate::monad::base::impossible();
            };
            let Some(s1) = tc.st.terms.dom(d).sort else {
                return crate::monad::base::impossible();
            };
            let Term::Sort(s2) = tc.st.terms.view(cod.body.term) else {
                return crate::monad::base::impossible();
            };
            let cod = crate::syntax_internal::Abs { name: cod.name, kind: cod.kind, body: s2 };
            crate::conversion::sorts::has_pts_rule(tc, d, s1, cod)
        }
        // `solveConstraint_ (CheckSizeLtSat t) = checkSizeLtSat t`.
        Constraint::CheckSizeLtSat(t) => crate::sized_types::check_size_lt_sat(tc, t.get()),
        // `checkMetaInst x`: its `CheckMetaSolution` call is traced in
        // `checkSolutionForMeta` (`MetaVars.hs:1461`).
        Constraint::CheckMetaInst(m) => crate::meta_vars::check_meta_inst(tc, m),
        Constraint::UnBlock(m) => solve_unblock(tc, m),
        // `solveConstraint_ (FindInstance m cands)`.
        //
        // `cands` is `None` until a round parks with a list; see
        // `instance_arguments::find_instance`.  Note also what *not* to do in this arm: it
        // used to answer `patternViolation (UnblockOnMeta m)`, which says
        // "retry when `m` is solved" — but `m` is the very meta instance
        // search was supposed to solve, so the constraint slept forever and
        // the argument was never resolved.
        //
        // `enterClosure`'s `envLetBindings` half: the search reads the `let`
        // instances of the site that created the meta, not of whoever woke
        // the constraint (see `Constraint::FindInstance::vars`).
        //
        // `withScope_ (clScope cl)`: the creation site's scope, restored
        // afterwards.
        Constraint::FindInstance { meta, candidates, vars, scope } => {
            let saved = tc.st.swap_scope(scope);
            let r = tc.scoped(
                |e| e.vars = vars.0,
                // No call of its own: `solveConstraint_ (FindInstance _ m
                // cands) = findInstance m cands` (`Constraints.hs:329`); an
                // error prints under the constraint's closure call.
                |tc| crate::instance_arguments::find_instance(tc, meta, candidates),
            );
            tc.st.swap_scope(saved);
            r
        }
        // `solveConstraint_ (CheckFunDef i q cs _err) = withoutCache $ checkFunDef i q cs`
        // (`Constraints.hs:331`), in the environment the definition was first
        // checked in.
        Constraint::CheckFunDef { def, vars, scope, cold, .. } => {
            let fd = tc.st.exprs.get_fundef(def);
            let saved = tc.st.swap_scope(scope);
            let r = tc.scoped(
                |e| {
                    e.vars = vars.0;
                    e.cold = cold.0;
                },
                |tc| {
                    crate::interaction::highlighting::without_cache(tc, |tc| {
                        crate::rules::def::check_fun_def_resumed(tc, &fd.0, &fd.1, &fd.2)
                    })
                },
            );
            tc.st.swap_scope(saved);
            r
        }
        // `solveConstraint_ (UnquoteTactic tac hole goal) = unquoteTactic tac
        // hole goal` (`Constraints.hs`), in the environment the tactic was
        // first run in. It may post the constraint again.
        Constraint::UnquoteTactic { tac, hole, goal, vars, scope, cold } => {
            let saved = tc.st.swap_scope(scope);
            let r = tc.scoped(
                |e| {
                    e.vars = vars.0;
                    e.cold = cold.0;
                },
                |tc| {
                    crate::reflection::eval::unquote_tactic(tc, tac.get(), hole.get(), goal.get())
                },
            );
            tc.st.swap_scope(saved);
            r
        }
        // `solveConstraint_ (IsEmpty r t) = ensureEmptyType r t`
        // (`Constraints.hs:297`): decide it again, which either discharges
        // it, rejects with `ShouldBeEmpty`, or re-posts it on a new blocker.
        Constraint::IsEmpty(r, t) => crate::empty::ensure_empty_type(tc, r, t.get()),
        // `solveConstraint_ (ResolveInstanceHead kwr q) = resolveInstanceHead
        // kwr q` (`Constraints.hs:330`).
        Constraint::ResolveInstanceHead { q, range } => {
            crate::instance_arguments::resolve_instance_head(tc, q, range)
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
        // `BlockedConst t -> assignTerm m [] t`, where upstream's `t` is
        // `abstract tel v` -- already closed over the meta's context
        // (`blockTermOnProblem`).  Here `meta_vars::block_term_on_problem`
        // stores `v` itself, in that context, so the abstraction happens on
        // assignment: `telToArgs` of the meta's own telescope, exactly as
        // `rules::solve_postponed` does for a postponed problem.  With `[]` the
        // body was stored unabstracted and `_x a b` instantiated to
        // `body a b` -- `q j` in a context `(i j)` came back as `q j i j`.
        // That was latent while only anti-unification blocked terms; it
        // surfaced when `coerce` started to.
        MetaInstantiation::BlockedConst(t) => {
            let tel = crate::meta_vars::meta_teletype(tc, m).tel;
            let args = crate::meta_vars::tele_to_args(tc, &tel);
            crate::meta_vars::assign_term(tc, m, &args, t.get())
        }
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

/// Is `c` a boundary face constraint on an open meta that upstream can
/// never solve, so that it stays exactly as this build keeps it?
///
/// `checkIApplyConfluence_` (`Rules/Decl.hs` `mutualChecks`, after the
/// termination check) compares each clause with an interval pattern at its
/// endpoints, and for `f (loop i) = {! !}` that is `?0 i0 = base` and
/// `?0 i1 = base`.  `assign` cannot invert `i0` (a constructor, no pattern
/// variable), so the comparison is postponed; on the way,
/// `isFaceConstraint`/`tryAddBoundary` (`MetaVars.hs:1830-1946`) record
/// the face in the interaction point's `ipBoundary`, which is display only.
/// The same happens to an ordinary `_` in such a clause body
/// (`what h x y i = h _ _ i` leaves `_x h x y i0 = x`).  Nothing else can
/// unblock it: the other side, the arguments and the type are meta-free, so
/// no assignment from this constraint can happen on either side (upstream
/// may prune the meta's other arguments, `_x := λ … → _x' x`, which leaves
/// the same face on `_x'`).  1lab's `Talks.Topos2024` has both: under
/// `--allow-unsolved-metas` `agda` accepts with these left.
///
/// The shape, after `instantiateFull`: `ValueCmp CmpEq` at a type, one side
/// `MetaV x es` with `x` an open ordinary meta of this module (a hole or a
/// `_`, not an instance meta or a postponed problem's alias), every `es` an
/// `Apply` and at least one of them `i0` or `i1` (`isFaceConstraint`'s
/// `guard (not (IntMap.null endps))`), and no meta in the other side, in any
/// argument, or in the type.
pub fn inert_boundary_constraint(tc: &mut Tc<'_>, c: ConstraintId) -> bool {
    let pc = tc.st.constraint(c).clone();
    let Constraint::ValueCmp { cmp, as_kind, ty, lhs, rhs } = &pc.constraint.value else {
        return false;
    };
    if *cmp != crate::monad::base::Comparison::CmpEq
        || *as_kind != crate::monad::state::CompareAsKind::TermsOf
    {
        return false;
    }
    let inst = |tc: &mut Tc<'_>, t: TermId| crate::meta_vars::instantiate_full::instantiate_full(tc, t).ok();
    let (Some(l), Some(r)) = (inst(tc, lhs.get()), inst(tc, rhs.get())) else {
        return false;
    };
    let Ok(ty) = crate::meta_vars::instantiate_full::instantiate_full_type(tc, ty.get()) else {
        return false;
    };
    let mut ms: Vec<MetaId> = Vec::new();
    crate::meta_vars::all_metas_in_ty(tc, ty, &mut ms);
    if !ms.is_empty() {
        return false;
    }
    let face = |tc: &mut Tc<'_>, side: TermId, other: TermId| -> bool {
        let Term::MetaV(x, _) = tc.st.terms.view(side) else {
            return false;
        };
        if x.module != agda_syntax::top_level_module_name::ModuleNameHash::NONE
            || !matches!(
                tc.st.meta(x).instantiation,
                crate::monad::base::MetaInstantiation::OpenMeta(crate::monad::base::MetaKind::Normal)
            )
            // Frozen: nothing, in this declaration or a later one, can
            // assign it any more, so the face is never woken against a
            // solution.  `checkIApplyConfluence_` runs in `mutualChecks`,
            // after the block's `freezeMetas`, so upstream's faces are on
            // frozen metas too; a face on a meta still thawed (a sibling of
            // the same block could solve it, `RejHoleFaceSolvedInBlock`) is
            // not one this vouches for.
            || tc.st.meta(x).frozen != crate::monad::base::Frozen::Frozen
        {
            return false;
        }
        let es = tc.st.terms.spine(side);
        let mut args: Vec<TermId> = Vec::with_capacity(es.len());
        for e in es.iter() {
            match e.is_apply() {
                Some(a) => args.push(a),
                None => return false,
            }
        }
        let mut endpoint = false;
        for &a in &args {
            let mut ms: Vec<MetaId> = Vec::new();
            crate::meta_vars::all_metas_in(tc, a, &mut ms);
            if !ms.is_empty() {
                return false;
            }
            if matches!(
                crate::conversion::cubical::interval_view(tc, a),
                crate::conversion::cubical::IntervalView::IZero
                    | crate::conversion::cubical::IntervalView::IOne
            ) {
                endpoint = true;
            }
        }
        let mut ms: Vec<MetaId> = Vec::new();
        crate::meta_vars::all_metas_in(tc, other, &mut ms);
        endpoint && ms.is_empty()
    };
    face(tc, l, r) || face(tc, r, l)
}

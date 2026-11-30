//! `Agda.TypeChecking.Lock`: the side conditions of Guarded Cubical's ticks.
//!
//! A `@tick`/`@lock` binder `(@tick α : κ) → A` may be applied only to a lock
//! *variable* `α`, and the term it is applied to (the "later" term) may only
//! mention variables bound **before** `α`, or variables whose type is timeless
//! (the interval and `IsOne`).  That is the whole of what stops guarded
//! recursion proving `⊥`: using a tick twice (`test/Fail/TickJoin`) or a
//! variable bound after the tick (`test/Fail/TickVariableAfter`) would make
//! `▹ ▹ A → ▹ A` and `▹ A → A` inhabitable.
//!
//! # Postponement
//!
//! As upstream, [`check_locked_vars`] runs under `catchConstraint
//! (CheckLockedVars t ty lk lk_ty)`: a pattern violation (a meta in the lock,
//! a meta among the later term's offending variables, a blocked context type
//! in `isTimeless`) files a [`Constraint::CheckLockedVars`] that is retried
//! when its blocker is solved.  An application spine that is itself
//! postponed while holding a lock argument is refused instead
//! (`rules::application::check_arguments_e`), because its head constraints
//! would not survive the postponement.
//!
//! [`Constraint::CheckLockedVars`]: crate::monad::state::Constraint::CheckLockedVars

use crate::free::{all_vars, flexible_vars, free_var_map_ignore_ann, rigid_vars};
use crate::monad::base::{pattern_violation, Tc, TypeError, TCM};
use crate::syntax_internal::{Blocker, Term, TermId, Type};
use agda_syntax::common::{LensLock, Lock};
use agda_utils::VarSet;

/// Is context variable `i` bound with a lock annotation?
///
/// `isLock i = fmap (getLock . domInfo) (domOfBV i)` (`Lock.hs:113`).
fn is_lock_var(tc: &Tc<'_>, i: u32) -> bool {
    let Some(d) = crate::conversion::elims::dom_of_bv(tc, i) else {
        return false;
    };
    let info = tc.st.terms.arg_info(tc.st.terms.dom(d).info);
    matches!(info.get_lock(), Lock::IsLock(_))
}

/// `getLockVar` (`Lock.hs:107`).  Precondition: `lk` is fully instantiated.
///
/// A flexible occurrence (a variable under a meta) is a pattern violation on
/// those metas, as upstream; the lock variable that determines the available
/// context is the *left-most* (largest de Bruijn index) lock variable among
/// the rigid ones.
pub fn get_lock_var(tc: &mut Tc<'_>, lk: TermId) -> TCM<Option<u32>> {
    let fv = free_var_map_ignore_ann(&mut tc.st.terms, &lk);
    let flex = flexible_vars(&fv);
    if !flex.is_empty() {
        let metas = flex
            .iter()
            .flat_map(|(_, ms)| ms.iter().copied())
            .map(Blocker::UnblockOnMeta);
        return pattern_violation(Blocker::any(metas));
    }
    let rigid = rigid_vars(&fv);
    let mut best: Option<u32> = None;
    for i in rigid.iter() {
        let i = i as u32;
        if is_lock_var(tc, i) {
            best = Some(best.map_or(i, |b| b.max(i)));
        }
    }
    Ok(best)
}

/// `isTimeless` (`Lock.hs:138`): is the (already raised) type the interval or
/// `IsOne`?  `abortIfBlocked` first, so a blocked type is a pattern violation.
pub fn is_timeless(tc: &mut Tc<'_>, t: Type) -> TCM<bool> {
    let t = crate::conversion::elims::abort_if_blocked(tc, t)?;
    use agda_syntax::builtin::BuiltinId as B;
    let timeless = [
        crate::monad::builtin::get_builtin_name(&*tc, B::BuiltinInterval),
        crate::monad::builtin::get_builtin_name(&*tc, B::BuiltinIsOne),
    ];
    Ok(match tc.st.terms.view(t.term) {
        Term::Def(q, _) => timeless.contains(&Some(q)),
        _ => false,
    })
}

/// `checkEarlierThan` (`Lock.hs:145`): if `lk` mentions a lock variable `i`,
/// every variable of `fvs` at index `≤ i` must have a timeless type.
pub fn check_earlier_than(tc: &mut Tc<'_>, lk: TermId, fvs: &VarSet) -> TCM<bool> {
    let Some(i) = get_lock_var(tc, lk)? else {
        return Ok(true);
    };
    for j in fvs.iter() {
        let j = j as u32;
        if j > i {
            continue;
        }
        let Some(ty) = crate::conversion::elims::type_of_bv_shifted(tc, j) else {
            return Ok(false);
        };
        if !is_timeless(tc, ty)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `checkLockedVars t ty lk lk_ty` (`Lock.hs:36`): `t : ty`, `lk : lk_ty`,
/// and `t lk` is well typed; check that `t` and `ty` only mention variables
/// bound before the lock variable in `lk`, or timeless ones.
///
/// See the module header for why a pattern violation here is a refusal.
pub fn check_locked_vars(tc: &mut Tc<'_>, t: TermId, ty: Type, lk: TermId) -> TCM<()> {
    // "Have to instantiate the lock ... need even full instantiation."
    let lk = crate::meta_vars::instantiate_full::instantiate_full(tc, lk)?;
    // `catchConstraint (CheckLockedVars t ty lk lk_ty) do …`.
    crate::monad::base::catch_pattern_err(
        tc,
        |tc| check_locked_vars_(tc, t, ty, lk),
        move |tc, b| {
            let t = tc.st.terms.promote(t);
            let ty = tc.st.terms.promote_ty(ty);
            let lk = tc.st.terms.promote(lk);
            crate::constraints::add_constraint(
                tc,
                b,
                crate::monad::state::Constraint::CheckLockedVars { t, ty, lk },
            )
        },
    )
}

fn check_locked_vars_(tc: &mut Tc<'_>, t: TermId, ty: Type, lk: TermId) -> TCM<()> {

    // Strategy: compute allowed variables, check that @t@ doesn't use more.
    let Some(i) = get_lock_var(tc, lk)? else {
        return crate::rules::type_error(tc, TypeError::DoesNotMentionTicks);
    };
    let size = tc.env.context.len() as usize;

    // Deviation: `t` and `ty` are fully instantiated first.  Upstream reads
    // them as they stand, and a meta that is solved but not yet instantiated
    // (an implicit argument of the head, say, created in a context that
    // includes the lock) makes every context variable a *flexible*
    // occurrence; with no illegal rigid variable that is a pattern violation,
    // and the postponed `CheckLockedVars` is retried once the metas are
    // instantiated.  This port cannot postpone, so it takes the retry's view
    // now.  Instantiation only replaces solved `MetaV` nodes, so every rigid
    // occurrence upstream would see is still here: no illegal variable is
    // lost by it.
    let t = crate::meta_vars::instantiate_full::instantiate_full(tc, t)?;
    let ty = Type {
        sort: ty.sort,
        term: crate::meta_vars::instantiate_full::instantiate_full(tc, ty.term)?,
    };
    let fv = free_var_map_ignore_ann(&mut tc.st.terms, &(t, ty));
    let rigid = rigid_vars(&fv);
    let term_vars = all_vars(&fv);
    let earlier_vars = VarSet::range(i as usize, size);
    if term_vars.is_subset_of(&earlier_vars) {
        return Ok(());
    }

    // `toCheck = zip [0..] $ zipWith raise [1..] $ cxTake i cxt`.
    let mut allowed = earlier_vars;
    for j in 0..i {
        let Some(tj) = crate::conversion::elims::type_of_bv_shifted(tc, j) else {
            return crate::monad::base::impossible();
        };
        if is_timeless(tc, tj)? {
            allowed.insert(j as usize);
        }
    }

    if term_vars.is_subset_of(&allowed) {
        return Ok(());
    }
    let illegal = &rigid - &allowed;
    if illegal.is_empty() {
        // Only flexible variables are infringing.  Upstream blocks on
        // `alwaysUnblock` ("TODO: be more precise about which metas"); this
        // port takes the precise blocker its own comment sketches, the metas
        // the infringing flexible variables occur under, because an
        // always-unblocked constraint is re-solved on every wake-up pass and
        // `test/Succeed/LaterPrims` spun on one.  The verdict cannot differ:
        // the check's answer can change only when one of those metas is
        // solved.
        let metas = flexible_vars(&fv)
            .into_iter()
            .filter(|(j, _)| !allowed.member(*j as usize))
            .flat_map(|(_, ms)| ms.iter().copied().collect::<Vec<_>>())
            .map(Blocker::UnblockOnMeta);
        return pattern_violation(Blocker::any(metas));
    }
    crate::rules::type_error(tc, TypeError::ReferencesFutureVariables)
}

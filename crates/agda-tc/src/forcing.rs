//! `Agda.TypeChecking.Forcing`: which constructor arguments are *forced*.
//!
//! "A constructor argument is forced if it appears as pattern variable in an
//! index of the target."  For `suc : (n : Nat) (i : Fin n) → Fin (suc n)`
//! the `n` is forced: a value of `Fin (suc n)` built by `suc` already says
//! what `n` is.
//!
//! The analysis is upstream's `computeForcingAnnotations`
//! (`Forcing.hs:96-150`), and so are the things it refuses to mark forced:
//!
//! * an argument whose modality is irrelevant ("in that case it isn't really
//!   forced");
//! * an occurrence that is not a bare variable reached through *constructor*
//!   applications only — under a definition, a lambda, a type constructor or
//!   a projection nothing is forced ("forcing uses equality (I) and does not
//!   search for forced variables under type constructors", issue 1441);
//! * anything under a constructor of a higher inductive type (`consOfHIT`);
//! * a path application (`IApply`);
//! * an occurrence whose accumulated modality is *less* usable than the
//!   argument's own (#2819: the value could not actually be read off the
//!   type).
//!
//! `--erasure`'s extra condition (only `@0` arguments may be forced, #6867)
//! is outside ragda's scope and that option does not reach this crate, so the
//! erasure test is upstream's `erasureOn = False` arm.  `--no-forcing`
//! (`optForcing`) is refused by the driver, so the analysis always runs, as
//! it does by default upstream.
//!
//! # Who reads the answer
//!
//! `ConstructorData::forced`, read by: conversion (`compareElims` does not
//! compare a forced argument), `fitsIn` (a forced argument skips the sort
//! check *only* under `--large-indices`), termination (a forced argument is
//! dropped from the structural order) and the unifier (`flexForced`, the
//! `chooseFlex` preference and `patternBindingForcedVars`).

use crate::monad::base::{Tc, TCM};
use crate::monad::state::IsForced;
use crate::syntax_internal::{Elim, Term, TermId, Type};
use agda_syntax::common::Modality;

/// `computeForcingAnnotations c t`: `t` is the constructor's type *without*
/// the data type's parameters.  The answer has one entry per argument of
/// `telViewPath t`, in telescope order.
///
/// ```haskell
/// TelV tel (El _ a) <- telViewPath t
/// let forcedArgCands = listArray (0,n-1)
///       [ if (erasureOn `implies` hasQuantity0 m) && not (isIrrelevant m)
///         then Just m else Nothing
///       | m <- map getModality $ reverse $ telToList tel ]
/// let vs = case a of Def _ us -> us; _ -> __IMPOSSIBLE__
/// forcedVars <- if all isNothing forcedArgCands then pure IntSet.empty
///   else runReduceM $ execForcedVariableCollection forcedArgCands $ forcedVariables vs
/// return [ if IntSet.member i forcedVars then Forced else NotForced | i <- downFrom n ]
/// ```
///
/// The `__IMPOSSIBLE__` (a target that is not a `Def`) answers "nothing
/// forced", which is the reading every consumer treats as the conservative
/// one.
pub fn compute_forcing_annotations(tc: &mut Tc<'_>, t: Type) -> TCM<Vec<IsForced>> {
    // `ifNotM (optForcing <$> pragmaOptions) (return [])` (`Forcing.hs:102`).
    if !tc.st.pragma_options().forcing {
        return Ok(Vec::new());
    }
    let (tel, core, _) = crate::rules::lhs::tel_view_up_to_path_boundary(tc, usize::MAX, t)?;
    let n = tel.len();
    // `forcedArgCands`, indexed by de Bruijn index: entry `j` of the
    // telescope is variable `n - 1 - j`.
    let mut cands: Vec<Option<Modality>> = vec![None; n];
    for (j, e) in tel.entries.iter().enumerate() {
        let info = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).clone();
        if !agda_syntax::common::is_irrelevant(&info) {
            cands[n - 1 - j] = Some(info.modality.clone());
        }
    }
    let mut forced = vec![false; n];
    if cands.iter().any(Option::is_some) {
        let Term::Def(_, _) = tc.st.terms.view(core.term) else {
            return Ok(vec![IsForced::NotForced; n]);
        };
        let es: Vec<Elim> = tc.st.terms.spine(core.term).to_vec();
        tc.add_context_tele(&tel, |tc| collect(tc, &cands, &es, &mut forced))?;
    }
    Ok((0..n)
        .map(|j| {
            if forced[n - 1 - j] {
                IsForced::Forced
            } else {
                IsForced::NotForced
            }
        })
        .collect())
}

/// `execForcedVariableCollection cands $ forcedVariables vs`, as a worklist of
/// `(term, modality of the position)`.  The descent follows constructor
/// applications in the target's indices, which is bounded by the
/// constructor's *type*, but it is still explicit.
fn collect(
    tc: &mut Tc<'_>,
    cands: &[Option<Modality>],
    es: &[Elim],
    forced: &mut [bool],
) -> TCM<()> {
    let unit = agda_syntax::common::unit_modality();
    let mut work: Vec<(TermId, Modality)> = Vec::new();
    push_elims(tc, &unit, es, &mut work);
    while let Some((v, mc)) = work.pop() {
        // "Andreas, 2024-07-07, issue #6744, add reduction."
        let v = crate::reduce::reduce(tc, v)?;
        match tc.st.terms.view(v) {
            Term::Var(i, _) if tc.st.terms.spine(v).is_empty() => {
                // `singleton (i, unitModality)`: candidate `i`, reached at
                // modality `mc`, is forced if `composeModality mc unit` is at
                // least as usable as the argument's own modality (#2819).
                if let Some(Some(m0)) = cands.get(i as usize) {
                    let here = agda_syntax::common::compose_modality(&mc, &unit);
                    if agda_syntax::common::more_usable_modality(&here, m0) {
                        forced[i as usize] = true;
                    }
                }
            }
            Term::Con(c, _, _) => {
                let name = tc.st.terms.con_head(c).name;
                if crate::rules::data::cons_of_hit(tc, name) {
                    continue;
                }
                // `forcedVariables (DontCare _) = mempty`: upstream's
                // elaborator wraps an argument of `Prop` type in `DontCare`,
                // this port's does not, so such arguments are skipped by their
                // constructor domain instead (`Fail/Issue8699Prop`: `m` in
                // `fzero : (m : Nat) → PseudoFin (sq (suc m))`, `Nat` a
                // `Prop`, is not forced).  An unknown shape skips them all.
                let keep = crate::rules::lhs::unify::con_args_not_dont_care(tc, name)?
                    .unwrap_or_default();
                let args: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let kept: Vec<Elim> = args
                    .into_iter()
                    .enumerate()
                    .filter(|(k, _)| keep.get(*k).copied().unwrap_or(false))
                    .map(|(_, e)| e)
                    .collect();
                push_elims(tc, &mc, &kept, &mut work);
            }
            _ => {}
        }
    }
    Ok(())
}

/// `forcedVariables` on `Elims`: `Apply x` under the argument's modality,
/// `IApply` and `Proj` contribute nothing.
fn push_elims(tc: &Tc<'_>, mc: &Modality, es: &[Elim], work: &mut Vec<(TermId, Modality)>) {
    for e in es {
        if let Elim::Apply(info, x) = e {
            let m = &tc.st.terms.arg_info(*info).modality;
            work.push((*x, agda_syntax::common::compose_modality(mc, m)));
        }
    }
}

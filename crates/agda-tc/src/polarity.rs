//! `Agda.TypeChecking.Polarity`: the variance of a definition's arguments.
//!
//! # Why this module is a soundness fix and not a parity gain
//!
//! [`crate::conversion`] already consults
//! [`Definition::polarity`](crate::monad::state::Definition::polarity):
//! `compareDef` reads it through `getPolarity'` and `compareElims` skips an
//! argument whose polarity is
//! [`Polarity::Nonvariant`](crate::monad::state::Polarity::Nonvariant).  What
//! was missing was the *writer* — nothing set the field, so it was `[]`,
//! `nextPolarity []` is `Invariant`, and every argument of every definition was
//! compared.
//!
//! Comparing more than upstream sounds conservative.  It is not.  Comparing an
//! argument **solves the metavariables in it**, and upstream leaves them
//! unsolved on purpose:
//!
//! ```agda
//! ConstA : Unit → Set → Set
//! ConstA tt _ = A          -- second argument Unused, hence Nonvariant
//! a : ConstA x B
//! a = f _                  -- f : (Z : Set) → ConstA x Z
//! ```
//!
//! `agda` skips the `Nonvariant` argument when it compares `ConstA x ?0` with
//! `ConstA x B`, so `?0` is still open at the end of the module and
//! `[UnsolvedMetaVariables]` fires.  Without polarity the port unified `?0 := B`,
//! the meta closed, `checkSolvedMetas` had nothing to report, and
//! `test/Fail/Issue7669Unify` — a file `agda` rejects — **exited 0**.
//!
//! # Deviations from the Haskell original
//!
//! * **`sizePolarity` is not ported.**  It is guarded by `sizedTypesOption`
//!   upstream and `--sized-types` is off by default in 2.9.0, so the whole
//!   function is `return pol0` under the flags this port supports.  It is also
//!   the only caller of `isSizeType` here, which is `Monad/SizedTypes.hs`,
//!   unported.  The same absence shows up inside [`dependent_polarity`]'s
//!   `phantom`, where upstream asks `isSizeType` to decide whether a
//!   data parameter that positivity called `Unused` should stay `Nonvariant`
//!   rather than becoming a phantom: with sized types off the answer is always
//!   "not a size type", i.e. the `q` branch, which is the *less* `Nonvariant`
//!   and therefore the safer one.
//! * **`dependentPolarity` is iterative.**  Upstream recurses down the `Pi`
//!   spine in `StateT VarSet ReduceM`; here the spine is collected in a forward
//!   pass and the polarities are decided in a backward one, which is the same
//!   order of effects on the `VarSet` and respects PORTING.md's ban on
//!   recursion over user-controlled depth.  The spine is cut at
//!   `ps.len()` either way, so the two agree on where they stop.
//! * **`inConcreteOrAbstractMode` is not available.**  Upstream runs both
//!   passes under it so that an `abstract` definition is analysed by its real
//!   body.  This port has no abstract mode in `TCEnv`, so
//!   [`concrete_defn`] unwraps
//!   [`Defn::AbstractDefn`](crate::monad::state::Defn::AbstractDefn)
//!   directly.  That matters for `enablePhantomTypes`, which has to see
//!   `Datatype`/`Record` to turn a `Nonvariant` parameter back into a
//!   `Covariant` one; leaving it wrapped would leave parameters `Nonvariant`,
//!   which is the direction that *skips* comparisons.

use agda_utils::VarSet;

use crate::free;
use crate::monad::base::{Tc, TCM};
use crate::monad::state::{DefId, Defn, DefnPatch, Definition, Polarity};
use crate::positivity::occurrence::Occurrence;
use crate::syntax_internal::{AbsKind, DomId, QNameId, Tele, Term, Type};

/* -------------------------------------------------------------------------- */
/* The polarity lattice                                                       */
/* -------------------------------------------------------------------------- */

/// `neg`: swap monotone and antitone.
#[must_use]
pub fn neg(p: Polarity) -> Polarity {
    match p {
        Polarity::Covariant => Polarity::Contravariant,
        Polarity::Contravariant => Polarity::Covariant,
        Polarity::Invariant => Polarity::Invariant,
        Polarity::Nonvariant => Polarity::Nonvariant,
    }
}

/// `composePol`: the polarity of a composition.
#[must_use]
pub fn compose_pol(a: Polarity, b: Polarity) -> Polarity {
    match (a, b) {
        (Polarity::Nonvariant, _) | (_, Polarity::Nonvariant) => Polarity::Nonvariant,
        (Polarity::Invariant, _) => Polarity::Invariant,
        (Polarity::Covariant, x) => x,
        (Polarity::Contravariant, x) => neg(x),
    }
}

/// `polFromOcc`: the positivity checker's verdict, read as a variance.
#[must_use]
pub fn pol_from_occ(o: Occurrence) -> Polarity {
    match o {
        Occurrence::GuardPos | Occurrence::StrictPos | Occurrence::JustPos => Polarity::Covariant,
        Occurrence::JustNeg => Polarity::Contravariant,
        Occurrence::Mixed => Polarity::Invariant,
        Occurrence::Unused => Polarity::Nonvariant,
    }
}

/// `purgeNonvariant`: replace `Nonvariant` by `Covariant`.
fn purge_nonvariant(ps: &mut [Polarity]) {
    for p in ps {
        if *p == Polarity::Nonvariant {
            *p = Polarity::Covariant;
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Auxiliary                                                                  */
/* -------------------------------------------------------------------------- */

/// `theDef` after `inConcreteOrAbstractMode`; see the module note.
fn concrete_defn(d: &Defn) -> &Defn {
    let mut d = d;
    while let Defn::AbstractDefn(inner) = d {
        d = inner;
    }
    d
}

/// `droppedPars` (`Monad/Signature.hs:1612`): how many leading arguments the
/// *recorded type* has that the definition's own argument occurrences do not
/// cover.
fn dropped_pars(def: &Definition) -> usize {
    match concrete_defn(&def.the_def) {
        // `projectionArgs = maybe 0 (max 0 . pred . projIndex) . isRelevantProjection_`
        Defn::Function(f) => f
            .projection
            .as_ref()
            .map_or(0, |p| p.index.saturating_sub(1) as usize),
        Defn::Constructor(c) => c.n_pars as usize,
        _ => 0,
    }
}

/// `enablePhantomTypes`: a data or record *parameter* that positivity called
/// `Unused` becomes `Covariant`, because parameters are used as phantom
/// arguments all over the test suite.
fn enable_phantom_types(d: &Defn, pol: &[Polarity]) -> Vec<Polarity> {
    let np = match concrete_defn(d) {
        Defn::Datatype(dt) => dt.n_pars as usize,
        // `recPars`.  `RecordData` has no such field; `recTel` is
        // `parameters ++ fields` and `fields` has one entry per field, so the
        // count comes from the two things that must agree — the same
        // derivation `positivity::check` and `termination::term_check` make,
        // and for the same reason.
        Defn::Record(r) => r.tel.entries.len().saturating_sub(r.fields.len()),
        _ => return pol.to_vec(),
    };
    let mut out = pol.to_vec();
    let np = np.min(out.len());
    purge_nonvariant(&mut out[..np]);
    out
}

/* -------------------------------------------------------------------------- */
/* The pass                                                                   */
/* -------------------------------------------------------------------------- */

/// `setPolarity q ps`.
fn set_polarity(tc: &mut Tc<'_>, d: DefId, ps: &[Polarity]) {
    let same = tc
        .st
        .definition(d)
        .is_some_and(|def| &*def.polarity == ps);
    if same {
        return;
    }
    tc.st
        .patch_defn(d, DefnPatch::DefPolarity(ps.to_vec().into_boxed_slice()));
}

/// `replicate npars Nonvariant ++ map polFromOcc (defArgOccurrences def)`.
fn pol_from_positivity(def: &Definition) -> (usize, Vec<Polarity>) {
    let npars = dropped_pars(def);
    let mut pol0: Vec<Polarity> = vec![Polarity::Nonvariant; npars];
    pol0.extend(def.arg_occurrences.iter().copied().map(pol_from_occ));
    (npars, pol0)
}

/// `polarityFromPositivity`: the crude first approximation a mutual block needs
/// before any member of it can be refined.
fn polarity_from_positivity(tc: &mut Tc<'_>, x: QNameId) {
    let Some(did) = tc.st.def_id(x) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    let (npars, pol0) = pol_from_positivity(def);
    set_polarity(tc, did, &pol0[npars.min(pol0.len())..]);
}

/// `computePolarity`: the main function of `TypeChecking/Polarity.hs`.
///
/// Runs after `checkStrictlyPositive` on the same mutual block, because it is
/// the argument occurrences that pass computes that it reads.
pub fn compute_polarity(tc: &mut Tc<'_>, xs: &[QNameId]) -> TCM<()> {
    if !tc.st.policy().polarity_inference {
        return Ok(());
    }

    // `when (length xs >= 2) $ mapM_ polarityFromPositivity xs` (issue #2554).
    if xs.len() >= 2 {
        for &x in xs {
            polarity_from_positivity(tc, x);
        }
    }

    for &x in xs {
        let Some(did) = tc.st.def_id(x) else { continue };
        let Some(def) = tc.st.definition(did) else {
            continue;
        };
        let (npars, pol1) = pol_from_positivity(def);
        // `pol1 <- sizePolarity x pol0` is the identity here; see the module
        // note.
        let qs = enable_phantom_types(&def.the_def, &pol1);
        let ty = def.ty.get();
        let pol = dependent_polarity(tc, ty, &qs, &pol1)?;
        set_polarity(tc, did, &pol[npars.min(pol.len())..]);
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* dependentPolarity                                                          */
/* -------------------------------------------------------------------------- */

/// One `Pi` of the spine, as the forward pass recorded it.
struct Step {
    dom: DomId,
    /// `Abs` (the binder extends the context) rather than `NoAbs`.
    is_abs: bool,
    p: Polarity,
    q: Polarity,
}

/// The `phantom` of upstream's `dependentPolarity`.
///
/// `ifM (isJust <$> isSizeType (unDom dom)) (pure p) (pure q)` with
/// `isSizeType` always `Nothing`; see the module note.
fn phantom(p: Polarity, q: Polarity) -> Polarity {
    if p == q {
        p
    } else {
        q
    }
}

/// `dependentPolarity t qs ps`: make an argument `Invariant` if the type of a
/// later, not-`Nonvariant` argument depends on it.
///
/// The `VarSet` is upstream's state and holds, of the binders inserted so far,
/// exactly those that have **not** been seen to occur relevantly in anything
/// examined since — `setRelInIgnoring` returns the variables that do *not*
/// occur.  So "still a member" means "does not occur in the rest", which is the
/// condition under which the argument may keep its inferred polarity.
fn dependent_polarity(
    tc: &mut Tc<'_>,
    t0: Type,
    qs: &[Polarity],
    ps: &[Polarity],
) -> TCM<Vec<Polarity>> {
    // `all (== Invariant) qs && all (== Invariant) ps`: nothing can be adjusted.
    if qs.iter().all(|p| *p == Polarity::Invariant)
        && ps.iter().all(|p| *p == Polarity::Invariant)
    {
        return Ok(ps.to_vec());
    }

    let mut steps: Vec<Step> = Vec::with_capacity(ps.len());
    let mut s = VarSet::new();
    let mut t = t0;
    let mut i = 0usize;
    // Upstream's `extendEnv x a`: the `reduce` below runs under the binders
    // already peeled, so the context has to carry them.
    let mut under = Tele::empty();
    // The type that the innermost `setRelInIgnoring` sees: the *unreduced*
    // remainder when the polarity list ran out (upstream's `(_, [])` arm, which
    // is matched before the `reduce`), and the *reduced* term when the spine
    // did (upstream's fall-through, which binds the reduced `unEl t`).
    let tail = loop {
        if i >= ps.len() {
            break t;
        }
        let red = tc.add_context_tele(&under, |tc| crate::reduce::reduce(tc, t.term))?;
        let Term::Pi(d, cod) = tc.st.terms.term(red) else {
            break Type {
                sort: t.sort,
                term: red,
            };
        };
        let p = ps[i];
        let q = qs.get(i).copied().unwrap_or(Polarity::Invariant);
        let is_abs = cod.kind == AbsKind::Abs;
        if is_abs {
            s = s.weaken(1);
            if p != Polarity::Invariant {
                s.insert(0);
            }
            under.extend(cod.name, d);
        }
        steps.push(Step {
            dom: d,
            is_abs,
            p,
            q,
        });
        t = cod.body;
        i += 1;
    };
    s = free::set_rel_in_ignoring(&tc.st.terms, s, &tail);

    let mut rev: Vec<Polarity> = Vec::with_capacity(steps.len());
    for st in steps.into_iter().rev() {
        let p = if st.is_abs && st.p != Polarity::Invariant && !s.member(0) {
            // The binder occurs relevantly in a later argument's type, so this
            // argument is not free to vary.
            Polarity::Invariant
        } else {
            phantom(st.p, st.q)
        };
        if st.is_abs {
            s = s.strengthen(1);
        }
        // `finish`: a domain we are going to compare pins its free variables.
        if p != Polarity::Nonvariant {
            s = free::set_rel_in_ignoring(&tc.st.terms, s, &st.dom);
        }
        rev.push(p);
    }
    rev.reverse();
    rev.extend_from_slice(&ps[i..]);
    Ok(rev)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pol_from_occ_is_upstreams_transliteration() {
        assert_eq!(pol_from_occ(Occurrence::Unused), Polarity::Nonvariant);
        assert_eq!(pol_from_occ(Occurrence::Mixed), Polarity::Invariant);
        assert_eq!(pol_from_occ(Occurrence::JustNeg), Polarity::Contravariant);
        assert_eq!(pol_from_occ(Occurrence::JustPos), Polarity::Covariant);
        assert_eq!(pol_from_occ(Occurrence::StrictPos), Polarity::Covariant);
        assert_eq!(pol_from_occ(Occurrence::GuardPos), Polarity::Covariant);
    }

    #[test]
    fn compose_pol_is_absorbing_on_nonvariant_and_neutral_on_covariant() {
        for p in [
            Polarity::Covariant,
            Polarity::Contravariant,
            Polarity::Invariant,
            Polarity::Nonvariant,
        ] {
            assert_eq!(compose_pol(Polarity::Nonvariant, p), Polarity::Nonvariant);
            assert_eq!(compose_pol(p, Polarity::Nonvariant), Polarity::Nonvariant);
            // `getPolarity' CmpLeq` relies on this: composing with `Covariant`
            // is the identity, which is why it does not compose at all.
            assert_eq!(compose_pol(Polarity::Covariant, p), p);
        }
        assert_eq!(
            compose_pol(Polarity::Contravariant, Polarity::Covariant),
            Polarity::Contravariant
        );
        assert_eq!(
            compose_pol(Polarity::Contravariant, Polarity::Contravariant),
            Polarity::Covariant
        );
    }

    #[test]
    fn neg_is_an_involution() {
        for p in [
            Polarity::Covariant,
            Polarity::Contravariant,
            Polarity::Invariant,
            Polarity::Nonvariant,
        ] {
            assert_eq!(neg(neg(p)), p);
        }
    }

    #[test]
    fn purge_nonvariant_only_touches_nonvariant() {
        let mut ps = [
            Polarity::Nonvariant,
            Polarity::Invariant,
            Polarity::Contravariant,
        ];
        purge_nonvariant(&mut ps);
        assert_eq!(
            ps,
            [
                Polarity::Covariant,
                Polarity::Invariant,
                Polarity::Contravariant
            ]
        );
    }
}

//! `checkSystemCoverage` (`Rules/Def.hs:573`): the two checks that make a
//! cubical **system** sound.
//!
//! A function whose clauses were split by
//! [`crate::rules::lhs::partial`]'s `split_partial` is not an ordinary
//! function.  Its clauses are not tried in order and the first match taken;
//! they are *simultaneous* definitions, each on a face of the cube, and the
//! ordinary coverage checker has nothing to say about them.  Two things have
//! to hold instead, and neither is implied by the clauses type-checking:
//!
//! 1. **Coverage.** The disjunction `ψ` of the clause faces must be *equal* to
//!    the `φ` of the `Partial φ A` being defined — not merely below it.  Too
//!    small and the function is undefined somewhere it claims to be defined;
//!    too large and it claims a face it was not given.
//! 2. **Agreement.** Where two clauses' faces overlap, their bodies must be
//!    definitionally equal *on the intersection*.
//!
//! # Why "it typechecks" is not evidence here
//!
//! Both failures produce perfectly well-typed terms.  A system that omits a
//! face still has every clause well typed; a system whose two clauses disagree
//! on `i = i1 ∧ j = i1` has both bodies well typed at the same type.  What
//! goes wrong is downstream: `Partial` elements are *definitionally* extended,
//! so a disagreeing system makes the two bodies convertible, and from
//! `Type₀ ≡ Type₀ → Type₀` everything follows.  The definition is
//! **inconsistent**, not mistyped.  That is why this file exists and why
//! `scripts/partial-lhs-oracle.sh` has an `Acc`/`Rej` pair that differs only
//! in whether the overlapping clauses agree.
//!
//! # What is ported and what is refused
//!
//! Both checks above are ported.  What is *not* is the `System` value upstream
//! returns and stores in `funExtLam`'s `extLamSys`, which
//! `Substitute.hs` transports; nothing in this port reads it, so building it
//! would be a producer with no consumer (`PORTING.md`'s signature defect).
//! Upstream also appends an absurd catch-all clause for the faces outside `φ`;
//! this port does not, and the cost is that a system does not reduce where
//! upstream's does — the over-rejecting direction.

use std::collections::BTreeMap;

use crate::conversion::cubical::{interval_unview, IntervalView};
use crate::monad::base::{Tc, TCErr, TCM};
use crate::primitive::cubical::base::prim_interval_type;
use crate::syntax_internal::{Clause, Pattern, Term, TermId, Tier, Type};

/// `checkSystemCoverage f [n] t cs`.
///
/// `n` is the number of arguments before the `IsOne` proof — upstream's single
/// element of `lhsPartialSplit` — and `t` the definition's *full* type, so
/// this runs with an empty context (upstream's `inTopContext`).
pub(crate) fn check_system_coverage(
    tc: &mut Tc<'_>,
    n: usize,
    t: Type,
    cs: &[Clause],
) -> TCM<()> {
    // `TelV gamma t <- telViewUpTo n t`.  The *reducing* view: a `Partial φ A`
    // is a `Def`, not a syntactic `Pi`, until `primPartial` has computed it,
    // and a system's own domain is exactly that.
    let (gamma, t1) = crate::telescope::tele_view_up_to_m(tc, n, t)?;
    if gamma.len() != n {
        // Upstream reaches this only with a type it built itself.
        return crate::monad::base::impossible();
    }

    // `TelV (ExtendTel a _) _ <- telViewUpTo 1 t; a <- reduce $ unEl $ unDom a`
    // and then `case a of Def q [Apply phi] -> …`, where `q` is `IsOne`.
    let phi = {
        let g = gamma.clone();
        tc.add_context_tele(&g, |tc| {
            let (dtel, _) = crate::telescope::tele_view_up_to_m(tc, 1, t1)?;
            let Some(e) = dtel.entries.first() else {
                return crate::monad::base::impossible();
            };
            let dom_ty = crate::rules::term::dom_type(tc, e.dom);
            let a = crate::reduce::reduce(tc, dom_ty.term)?;
            let is_one = tc.st.cubical_names().is_one;
            match tc.st.terms.term(a) {
                Term::Def(q, _) if Some(q) == is_one => {
                    let es = tc.st.terms.spine(a);
                    let args: Vec<TermId> = es.iter().filter_map(|x| x.is_apply()).collect();
                    match args.as_slice() {
                        [phi] => Ok(*phi),
                        _ => crate::monad::base::impossible(),
                    }
                }
                // Upstream `__IMPOSSIBLE__`s: the only way to get a partial
                // split is through a `dIsFinite` domain, which `pPi'` builds
                // out of `IsOne`.  A refusal rather than a panic, because
                // "unreachable" is an argument about another module.
                _ => Err(TCErr::NotImplemented(
                    "a partial split whose argument is not an `IsOne` proof \
                     (Rules/Def.hs checkSystemCoverage's __IMPOSSIBLE__)",
                )),
            }
        })?
    };

    // `alphas = map' (collectDirs (downFrom n)) pats`: the face map of each
    // clause, read straight off its first `n` patterns.  Position `j` of the
    // first `n` is de Bruijn index `n - 1 - j` **in `gamma`**, which is the
    // context `phi` lives in, so that is the index `dir` turns into a
    // variable.
    let mut alphas: Vec<BTreeMap<u32, bool>> = Vec::with_capacity(cs.len());
    for cl in cs {
        if cl.named_pats.len() < n {
            return crate::monad::base::impossible();
        }
        let mut alpha = BTreeMap::new();
        for (j, p) in cl.named_pats[..n].iter().enumerate() {
            if let Some(b) = is_dir(tc, &p.thing.thing) {
                alpha.insert((n - 1 - j) as u32, b);
            }
        }
        alphas.push(alpha);
    }

    let g = gamma.clone();
    let phis: Vec<TermId> = tc.add_context_tele(&g, |tc| {
        let mut out = Vec::with_capacity(alphas.len());
        for alpha in &alphas {
            out.push(and_i(tc, alpha)?);
        }
        Ok::<_, TCErr>(out)
    })?;

    // `equalTerm interval (unArg phi) psi` — the coverage half.
    let g = gamma.clone();
    let phis_for_psi = phis.clone();
    tc.add_context_tele(&g, |tc| {
        let psi = or_i(tc, &phis_for_psi)?;
        let interval = prim_interval_type(tc)?;
        crate::conversion::equal_term(tc, interval, phi, psi)
    })?;

    // The agreement half.  `body cl` is upstream's `appDef'` of the single
    // clause at the face-substituted arguments; here the same term is built
    // directly by putting the variables the face removed back
    // ([`weakened_body`]) and comparing **on the face**, which is what
    // `forallFaceMaps` + `equalTerm` amounts to.  See that function's note.
    let g = gamma.clone();
    let mut bodies: Vec<TermId> = Vec::with_capacity(cs.len());
    for (cl, alpha) in cs.iter().zip(alphas.iter()) {
        let b = tc.add_context_tele(&g, |tc| weakened_body(tc, n, t1, cl, alpha))?;
        bodies.push(b);
    }
    tc.add_context_tele(&g, |tc| {
        for i in 0..cs.len() {
            for j in (i + 1)..cs.len() {
                let phi12 = imin(tc, phis[i], phis[j])?;
                let phi12 = crate::reduce::reduce(tc, phi12)?;
                // `compare_term_on_face` skips a face whose conjunct is stuck
                // on a neutral that can never unblock.  For a `phi12` built
                // out of variables and `primINeg` there are none — but if one
                // did appear, skipping it would skip *this* comparison, which
                // is the one that decides whether the definition is
                // consistent.  So it is checked here rather than trusted.
                let faces = crate::conversion::cubical::consistent_face_maps(tc, phi12)?;
                if faces.iter().any(|(_, leftover)| !leftover.is_empty()) {
                    return Err(TCErr::NotImplemented(
                        "a system whose clause faces intersect in a neutral \
                         interval expression (the overlap-agreement check \
                         cannot be discharged)",
                    ));
                }
                crate::conversion::cubical::equal_term_on_face(
                    tc, phi12, t1, bodies[i], bodies[j],
                )?;
            }
        }
        Ok::<_, TCErr>(())
    })?;

    Ok(())
}

/// `isDir`: is this pattern the constructor `i0` or `i1`?
fn is_dir(tc: &Tc<'_>, p: &crate::syntax_internal::DeBruijnPattern) -> Option<bool> {
    let Pattern::ConP(c, _, ps) = p else {
        return None;
    };
    if !ps.is_empty() {
        return None;
    }
    let name = tc.st.terms.con_head(*c).name;
    let n = tc.st.cubical_names();
    if Some(name) == n.izero {
        Some(false)
    } else if Some(name) == n.ione {
        Some(true)
    } else {
        None
    }
}

/// `andI . map dir`: the face map, as an interval term in `gamma`.
///
/// ```haskell
/// dir (i,False) = ineg `apply` [argN $ var i]
/// dir (i,True)  = var i
/// andI [] = i1 ; andI [t] = t ; andI (t:ts) = imin t (andI ts)
/// ```
fn and_i(tc: &mut Tc<'_>, alpha: &BTreeMap<u32, bool>) -> TCM<TermId> {
    let mut acc: Option<TermId> = None;
    // Descending, so the fold is `imin t₀ (imin t₁ …)` as upstream's is.
    for (i, b) in alpha.iter().rev() {
        let v = tc.st.terms.var(Tier::Scratch, *i, &[]);
        let d = if *b {
            v
        } else {
            unview(tc, IntervalView::INeg(v))?
        };
        acc = Some(match acc {
            None => d,
            Some(r) => imin(tc, d, r)?,
        });
    }
    match acc {
        Some(t) => Ok(t),
        None => unview(tc, IntervalView::IOne),
    }
}

/// `orI`: `i0` when empty, otherwise `imax`-folded from the right.
fn or_i(tc: &mut Tc<'_>, ts: &[TermId]) -> TCM<TermId> {
    let mut acc: Option<TermId> = None;
    for t in ts.iter().rev() {
        acc = Some(match acc {
            None => *t,
            Some(r) => unview(tc, IntervalView::IMax(*t, r))?,
        });
    }
    match acc {
        Some(t) => Ok(t),
        None => unview(tc, IntervalView::IZero),
    }
}

fn imin(tc: &mut Tc<'_>, a: TermId, b: TermId) -> TCM<TermId> {
    unview(tc, IntervalView::IMin(a, b))
}

fn unview(tc: &mut Tc<'_>, v: IntervalView) -> TCM<TermId> {
    interval_unview(tc, v).ok_or(TCErr::NotImplemented(
        "a cubical system with the interval primitives unbound",
    ))
}

/// The clause's body, moved from its *face-restricted* telescope back into the
/// full one and abstracted over the arguments after the `IsOne` proof.
///
/// # Why this rather than upstream's `appDef'`
///
/// Upstream computes `v1`, `v2` by *running* each clause at arguments that the
/// face substitution has already been applied to:
///
/// ```haskell
/// forallFaceMaps phi12 __IMPOSSIBLE__ $ \_ sigma -> do
///   let args = sigma `applySubst` teleArgs gamma
///   …  appDef' f (Def f []) [cl] [] (raise (size delta) args ++! teleArgs delta)
/// ```
///
/// Matching a system clause against those arguments cannot fail and cannot
/// choose: every pattern in the first `n` positions is either a variable or
/// the very endpoint `sigma` substituted, so the result is the clause body
/// with its variables renamed to `gamma`'s — which is what this builds
/// directly, once, per clause, instead of once per pair.  The comparison then
/// happens under [`crate::conversion::cubical::equal_term_on_face`], which
/// applies the same `sigma` to both sides.  `sigma` is idempotent on these
/// terms, so the two routes agree; what is gained is that no clause matcher
/// and no `appDef'` is needed.
///
/// The substitution is upstream's `weak`, built as an explicit parallel
/// substitution rather than a composition of `liftS`es, because the source and
/// target contexts differ in the *middle* (the face removed interior binders)
/// and a parallel list says exactly where each variable goes.
fn weakened_body(
    tc: &mut Tc<'_>,
    n: usize,
    t1: Type,
    cl: &Clause,
    alpha: &BTreeMap<u32, bool>,
) -> TCM<TermId> {
    let Some(body) = cl.body else {
        // An absurd clause in a system: upstream's `Just b = clauseBody cl` is
        // a partial pattern match, so it does not arise for it.  Refuse.
        return Err(TCErr::NotImplemented(
            "a system with an absurd clause (Rules/Def.hs checkSystemCoverage \
             assumes every clause has a body)",
        ));
    };
    // `extra = length (drop n $ namedClausePats cl)` — the patterns after
    // `gamma`, i.e. the `IsOne` dot pattern and whatever follows it.
    let extra = cl.named_pats.len() - n;
    let (delta, _) = crate::telescope::tele_view_up_to_m(tc, extra, t1)?;
    if delta.len() != extra {
        return crate::monad::base::impossible();
    }
    // The `IsOne` argument is a *dot* pattern, so it binds nothing: the clause
    // telescope is `gamma∖α` followed by the `extra - 1` trailing variables.
    let trailing = extra
        .checked_sub(1)
        .ok_or(TCErr::NotImplemented("a system clause with no IsOne pattern"))?;
    let gamma_alpha = n - alpha.len();
    if cl.tel.len() != gamma_alpha + trailing {
        return Err(TCErr::NotImplemented(
            "a system clause whose telescope is not `gamma∖α` plus its \
             trailing arguments (a pattern bound a variable the system \
             analysis does not model)",
        ));
    }

    // `gamma∖α` index `g` is `gamma` index `unconstrained[g]`.
    let unconstrained: Vec<u32> = (0..n as u32).filter(|i| !alpha.contains_key(i)).collect();

    let mut us: Vec<TermId> = Vec::with_capacity(cl.tel.len());
    for d in 0..cl.tel.len() {
        let target = if d < trailing {
            // A trailing variable keeps its index: both contexts end with the
            // same `trailing` binders.
            d as u32
        } else {
            let g = d - trailing;
            let Some(i) = unconstrained.get(g) else {
                return crate::monad::base::impossible();
            };
            extra as u32 + *i
        };
        us.push(tc.st.terms.var(Tier::Scratch, target, &[]));
    }
    let rho = crate::substitute::parallel_s(&mut tc.st.terms, &us);
    let b2 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, body);
    Ok(crate::telescope::tele_lam(
        &mut tc.st.terms,
        Tier::Scratch,
        &delta,
        b2,
    ))
}

/// `PatternInSystem`: "If there is a partial match ('system'), no proper
/// (co)pattern matching is allowed."
///
/// ```haskell
/// allowed = \case
///   VarP{} -> True
///   ConP _ cpi [] | conPFallThrough cpi -> True  -- inserted by splitPartial
///   DotP{} -> True
///   _      -> False
/// ```
///
/// Without this a system could contain an ordinary constructor split, and
/// [`check_system_coverage`]'s reading of the clause telescope — "`gamma∖α`
/// plus the trailing variables" — would stop holding, which is the shape in
/// which a wrong answer gets computed rather than refused.
pub(crate) fn check_pattern_in_system(tc: &mut Tc<'_>, cs: &[Clause]) -> TCM<()> {
    fn allowed(p: &crate::syntax_internal::DeBruijnPattern) -> bool {
        match p {
            Pattern::VarP(..) | Pattern::DotP(..) => true,
            Pattern::ConP(_, cpi, ps) => ps.is_empty() && cpi.fall_through,
            _ => false,
        }
    }
    let ok = cs
        .iter()
        .all(|cl| cl.named_pats.iter().all(|p| allowed(&p.thing.thing)));
    if ok {
        Ok(())
    } else {
        crate::rules::generic_error(
            tc,
            "PatternInSystem: Pattern matching is not allowed in a system \
             (a function defined by face constraints)",
        )
    }
}

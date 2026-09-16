//! `splitPartial`: the cubical `Partial` left-hand side (`Rules/LHS.hs:1186`).
//!
//! A clause of a function into `Partial φ A` may constrain interval variables:
//!
//! ```agda
//! g : ∀ i j → Partial (i ∨ j) A
//! g i j (i = i1) = a i j
//! g i j (j = i1) = b i j
//! ```
//!
//! The face-constraint pattern `(i = i1)` is `A.EqualP`.  It does not match on
//! the argument it stands in — that argument has type `IsOne φ`, which is
//! proof-irrelevant and has exactly one inhabitant, `itIsOne`.  What it does is
//! *restrict the clause to a face of the cube*: it says "this clause is the
//! definition only where `i = i1`".
//!
//! So splitting on it does three things at once:
//!
//! 1. the `IsOne φ` argument becomes a dot pattern `.itIsOne`;
//! 2. each constrained interval variable becomes a constructor pattern `i0` or
//!    `i1`, marked `conPFallThrough` so the matcher may fall through to a later
//!    clause rather than block;
//! 3. the constrained variables *leave the telescope*, and every type after
//!    them is substituted.
//!
//! # Soundness: what this module does **not** decide
//!
//! A `Partial` left-hand side is the one place in a left-hand side where
//! getting the answer wrong makes a definition *inconsistent* rather than
//! merely ill-typed, and the reason is that the clauses of a system are not
//! ordered: they all hold, simultaneously, on their own faces.  Two clauses
//! whose faces overlap must therefore **agree** on the intersection, and the
//! disjunction of the faces must be **exactly** φ.  Neither check is here.
//! Both are in [`crate::rules::def`]'s `check_system_coverage`, which is
//! upstream's arrangement too (`Rules/Def.hs:573`) and is not a stylistic
//! choice: the checks are about a *set* of clauses, and this function sees one
//! clause at a time.
//!
//! What this module owes that caller is the position of the `IsOne` argument,
//! which is what [`super::LHSState::psplit`] carries out.  If that number never
//! arrived, `check_fun_def_s` would treat a system as an ordinary function and
//! run ordinary coverage on it — which would *pass*, because every clause's
//! patterns are variables and fall-through constructors, and would never ask
//! whether the clauses agree.  That is the wrong accept the field exists to
//! prevent.
//!
//! It is pinned by measurement rather than by a unit test:
//! `scripts/partial-lhs-oracle.sh`'s `RejOverlapClauses` and
//! `RejOverlapDefEq` reject at 42, and with
//! [`crate::rules::def::system::check_system_coverage`]'s two comparisons
//! stubbed out they stop rejecting and run to completion.  A unit test would
//! need a whole signature with the cubical builtins bound, which is what the
//! oracle is for.

use agda_syntax::abstract_syntax as a;
use agda_syntax::builtin::BuiltinId;

use crate::conversion::cubical::{interval_unview, interval_view, IntervalView};
use crate::monad::base::{Tc, TCErr, TypeError, TCM};
use crate::primitive::cubical::base::{prim_interval_type, prim_ione};
use crate::substitute::{apply_subst_dom, cons_s, id_s, lift_s};
use crate::syntax_internal::{
    DBPatVar, DomId, Pattern, PatternInfoId, Tele, TeleEntry, Telescope, Tier,
};

use super::unify::PatSubst;
use super::{rebuild, LHSState};

/// `splitPartial delta1 dom adelta2 ts`.
///
/// Returns the new state; its [`LHSState::psplit`] has been extended with the
/// argument position of the `IsOne` proof, which is what tells
/// [`crate::rules::def`] that this definition is a *system* and must have its
/// coverage and its overlaps checked by `check_system_coverage` rather than by
/// the ordinary coverage checker.
pub(super) fn split_partial(
    tc: &mut Tc<'_>,
    st: &LHSState,
    delta1: &Telescope,
    dom: DomId,
    delta2: &Telescope,
    ts: &[(a::Expr, a::Expr)],
) -> TCM<LHSState> {
    // ```haskell
    // unless (domIsFinite dom) $ liftTCM $ addContext delta1 $
    //   softTypeError $ SplitOnPartial dom
    // ```
    //
    // `dIsFinite` is set by `pPi'` (`primitive::cubical`'s `ppi`) and by
    // nothing else, so it is exactly "this domain is an `IsOne` proof that
    // `Partial`/`PartialP` produced".  Without the guard a face pattern in an
    // *ordinary* function argument would be silently accepted and then
    // substituted into, which is a wrong accept, not a missing feature.
    if !tc.st.terms.dom(dom).is_finite {
        return crate::rules::type_error(tc, TypeError::SplitOnPartial);
    }

    let n1 = delta1.len() as u32;

    // Upstream's `computeLHSContext names delta1`: `checkExpr` below has to
    // resolve the user's *names* for the interval variables, and
    // `Tc::add_context_tele` alone does not touch `crate::rules::VarStack`,
    // which is where the elaborator looks them up.  `take' (size delta1)` of
    // the whole telescope's names is Δ₁'s share, because `names` is indexed by
    // telescope position, outermost first.
    let names = {
        let tel = st.tel.clone();
        let eqs = st.eqs.clone();
        let lo = tc.add_context_tele(&tel, |tc| super::get_leftover_patterns(tc, &eqs))?;
        let (mut names, _extra) = super::get_user_variable_names(tc, &tel, &lo.vars);
        names.truncate(delta1.len());
        names
    };

    // ```haskell
    // ts <- forM ts $ \ (lhs, rhs) -> do
    //         t <- checkExpr lhs tInterval
    //         u <- checkExpr rhs tInterval
    //         reduce u >>= intervalView >>= \case
    //           IZero -> primINeg <@> pure t
    //           IOne  -> return t
    //           _     -> typeError $ ExpectedIntervalLiteral rhs
    // phi <- foldl (\ x y -> primIMin <@> x <@> y) primIOne (fmap pure ts)
    // ```
    let d1 = delta1.clone();
    let eqs: Vec<(a::Expr, a::Expr)> = ts.to_vec();
    let phi = with_prefix_context(tc, &d1, &names, move |tc| {
        let interval = prim_interval_type(tc)?;
        let mut phi = prim_ione(tc)?;
        for (lhs, rhs) in &eqs {
            let t = crate::rules::term::check_expr(tc, lhs, interval)?;
            let u = crate::rules::term::check_expr(tc, rhs, interval)?;
            let u = crate::reduce::reduce(tc, u)?;
            let f = match interval_view(tc, u) {
                IntervalView::IZero => unview(tc, IntervalView::INeg(t))?,
                IntervalView::IOne => t,
                _ => return crate::rules::type_error(tc, TypeError::ExpectedIntervalLiteral),
            };
            phi = unview(tc, IntervalView::IMin(phi, f))?;
        }
        crate::reduce::reduce(tc, phi)
    })?;

    // ```haskell
    // refined <- forallFaceMaps phi (\ bs m t -> patternViolation m)
    //                    (\_ sigma -> (,sigma) <$> getContextTelescope)
    // case refined of
    //   [(gamma,sigma)] -> return (gamma,sigma)
    //   []              -> typeError FaceConstraintUnsatisfiable
    //   _               -> typeError FaceConstraintDisjunction
    // ```
    let faces = crate::conversion::cubical::consistent_face_maps(tc, phi)?;
    if faces.iter().any(|(_, leftover)| !leftover.is_empty()) {
        // Upstream's blocked branch is `patternViolation m`, which postpones
        // the whole left-hand side until the neutral reduces.  A face that is
        // stuck on something that is *not* a meta will never unblock, and
        // upstream then proceeds with the face map and ignores the leftover —
        // which for a *split* would drop a constraint the clause is supposed
        // to be restricted by.  Refusing is the over-rejecting direction.
        return Err(TCErr::NotImplemented(
            "a face constraint that is stuck on a neutral interval expression \
             (Rules/LHS.hs splitPartial via forallFaceMaps' blocked branch)",
        ));
    }
    let face = match faces.len() {
        0 => return crate::rules::type_error(tc, TypeError::FaceConstraintUnsatisfiable),
        1 => faces.into_iter().next().expect("length 1").0,
        // `g i j (i ∨ j = i1)`: several substitutions correspond to φ, so
        // there is no single refinement to make.
        _ => return crate::rules::type_error(tc, TypeError::FaceConstraintDisjunction),
    };

    // Every constrained variable must live in Δ₁.  An index at or past `n1`
    // names an *ambient* variable — a module parameter, or the context of the
    // extended lambda this clause belongs to — which upstream can substitute
    // because it flattens Γ into the problem, and this port cannot because it
    // deliberately does not (see `check_left_hand_side`'s deviation note).
    // Refusing is the over-rejecting direction.
    //
    // # What still lands here, and what no longer does
    //
    // A **pattern-matching lambda** system — `λ { (i = i1) → … }` — used to
    // land here always, because `check_extended_lambda` lifts the enclosing
    // clause's pattern variables into the generated definition's *ambient*
    // context while the lambda's own telescope holds only the `IsOne` proof.
    // That is how the cubical library writes almost every system (`hfill`,
    // `fill`, `Cubical.Core.Primitives`' `sys'`), so it was not a corner.
    // [`crate::rules::def`]'s `flatten_gamma` now does upstream's flattening
    // for exactly that spelling — a pattern-matching lambda *whose clauses
    // carry a face constraint* — so `i` is a Δ₁ variable there and this
    // refusal is not reached.  `scripts/partial-lhs-oracle.sh`'s
    // `AccOverlapLam`/`RejOverlapLam` and
    // `AccWhichBranchLam`/`RejWhichBranchLam` twins discriminate because of it,
    // and its `blind` list is empty.
    //
    // What is still refused, and is the honest remainder:
    //
    // * a **module parameter** or any other ambient variable constrained by a
    //   *top-level clause* — `module M (i : I) where  f (i = i1) = …`.  That
    //   needs Γ flattened into every split, which is the deviation
    //   `check_left_hand_side` documents and declines;
    // * a pattern-matching-lambda system under a `let` binding, which
    //   `flatten_gamma` refuses by name rather than carry a let-bound value
    //   into the top context;
    // * a face constraint on a variable of an *enclosing* pattern-matching
    //   lambda two levels out, for the same reason as the first bullet once
    //   the inner lambda's own Γ has been flattened.
    if face.keys().any(|d| *d >= n1) {
        return Err(TCErr::NotImplemented(
            "a face constraint on a variable outside the clause telescope — an \
             ambient variable such as a module parameter, which upstream can \
             substitute because it flattens Γ into every left-hand side (see \
             check_left_hand_side's deviation note, and rules::def's \
             flatten_gamma, which does the flattening for a \
             pattern-matching-lambda system)",
        ));
    }

    // `oix = size adelta2`, the de Bruijn index of the `IsOne` argument, and
    // `o_n` its *argument position* in the pattern list.  Taken before
    // `rebuild` rewrites `ip`.
    let oix = delta2.len() as u32;
    let Some(o_n) = st
        .ip
        .iter()
        .position(|q| matches!(&q.thing.thing, Pattern::VarP(_, x) if x.index == oix))
    else {
        return crate::monad::base::impossible();
    };

    let (gamma, rho0) = refine(tc, delta1, &face)?;

    // `rho = liftS (size delta2) $ consS (DotP defaultPatternInfo itisone) rho0`.
    // The `liftS` is `rebuild`'s, and `absApp adelta2 itisone` is what the
    // `consS` does to Δ₂ when `rebuild` substitutes it.
    let itisone = crate::monad::builtin::get_builtin_(tc.st, BuiltinId::BuiltinItIsOne)?;
    let rho3 = PatSubst::cons(Pattern::DotP(PatternInfoId(0), itisone), rho0);

    let mut out = rebuild(tc, st, gamma, delta2, rho3)?;
    out.psplit.push(o_n);
    Ok(out)
}

/// Build the refined prefix telescope `gamma` and the pattern substitution
/// `rho0 : gamma ⊢ Δ₁` that a face map induces.
///
/// This is upstream's `substContextN` and `rho0 = fmap mkConP sigma` together.
/// The two have to be built in one pass because each entry of Δ₁ is typed in
/// the context of the entries before it, so the substitution has to be
/// extended as the telescope is walked.
///
/// # The shape of `rho0`
///
/// Δ₁ has `n` entries and `k` of them are constrained, so `gamma` has `n - k`.
/// `rho0` is `n` cons cells followed by `Wk (n - k)`:
///
/// * a constrained de Bruijn index `d` maps to `ConP i0`/`ConP i1`, with
///   `conPFallThrough = True` — upstream's `mkConP (Con c _ [])`;
/// * an unconstrained `d` maps to `VarP` at `d` minus the number of
///   constrained indices below it;
/// * the tail re-indexes the *ambient* variables, which are at `n + j` before
///   and at `(n - k) + j` after.
fn refine(
    tc: &mut Tc<'_>,
    delta1: &Telescope,
    face: &crate::conversion::cubical::FaceMap,
) -> TCM<(Telescope, PatSubst)> {
    let n1 = delta1.len() as u32;
    let k = face.len() as u32;
    let i0 = unview(tc, IntervalView::IZero)?;
    let i1 = unview(tc, IntervalView::IOne)?;
    let interval = prim_interval_type(tc)?;

    // `substContextN`, outermost entry first, carrying `sigma` as it goes.
    // `sigma` maps `Γ.Δ₁[0..pos)` to `Γ.gamma`; `cons_s` drops the binder the
    // face has fixed, `lift_s` keeps the one it has not.
    let mut gamma = Tele::empty();
    let mut sigma = id_s();
    for pos in 0..delta1.len() {
        let e = delta1.entries[pos];
        let d = n1 - 1 - pos as u32;
        match face.get(&d) {
            Some(b) => {
                let end = if *b { i1 } else { i0 };
                sigma = cons_s(&mut tc.st.terms, end, sigma);
            }
            None => {
                let dom = apply_subst_dom(&mut tc.st.terms, Tier::Scratch, sigma, e.dom);
                gamma.entries.push(TeleEntry { name: e.name, dom });
                sigma = lift_s(&mut tc.st.terms, 1, sigma);
            }
        }
    }

    // The same thing again as *patterns*.  Built innermost-index-first so the
    // cons cells come out in de Bruijn order.
    let con_info = |fall_through: bool| {
        Box::new(crate::syntax_internal::ConPatternInfo {
            info: PatternInfoId(0),
            record: false,
            fall_through,
            ty: Some(agda_syntax::common::Arg::new(
                agda_syntax::common::default_arg_info(),
                interval,
            )),
            lazy: false,
        })
    };
    let mut rho0 = PatSubst::raise(n1 - k);
    for d in (0..n1).rev() {
        let p = match face.get(&d) {
            Some(b) => {
                let name = if *b {
                    tc.st.cubical_names().ione
                } else {
                    tc.st.cubical_names().izero
                };
                let Some(c) = name.and_then(|q| tc.st.terms.lookup_con_head(q)) else {
                    return Err(TCErr::NotImplemented(
                        "a face constraint with no BUILTIN IZERO/IONE constructor bound",
                    ));
                };
                // `conPFallThrough = True`: a clause restricted to a face must
                // not *block* the matcher on a neutral interval expression, or
                // a later clause of the same system could never be reached.
                Pattern::ConP(c, con_info(true), Box::new([]))
            }
            None => {
                let below = face.keys().filter(|c| **c < d).count() as u32;
                let pos = (n1 - 1 - d) as usize;
                Pattern::VarP(
                    PatternInfoId(0),
                    DBPatVar {
                        name: delta1.entries[pos].name,
                        index: d - below,
                    },
                )
            }
        };
        rho0 = PatSubst::cons(p, rho0);
    }

    Ok((gamma, rho0))
}

/// [`interval_unview`], as a `TCM`: the interval builtins have to be bound for
/// a face constraint to mean anything, and `None` here means they are not.
fn unview(tc: &mut Tc<'_>, v: IntervalView) -> TCM<crate::syntax_internal::TermId> {
    interval_unview(tc, v).ok_or(TCErr::NotImplemented(
        "a face constraint with the interval primitives unbound",
    ))
}

/// `computeLHSContext names delta1` plus `addContext`, for a *prefix* of the
/// pattern telescope.
///
/// The body of [`super::with_lhs_context`], which does the same for the whole
/// of it; kept separate rather than generalised because that one takes an
/// [`super::LHSResult`], which does not exist yet at this point in the split.
fn with_prefix_context<R>(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    names: &[Option<a::name::Name>],
    k: impl FnOnce(&mut Tc<'_>) -> R,
) -> R {
    let mut vs = tc.env.vars.clone();
    for (e, nm) in tel.entries.iter().zip(names.iter()) {
        let modality = {
            let info = tc.st.terms.dom(e.dom).info;
            tc.st.terms.arg_info(info).modality.clone()
        };
        vs = Some(crate::rules::VarStack::push(
            &vs,
            crate::rules::VarEntry::Bound {
                name: nm.as_ref().map(|n| n.id),
                modality,
            },
        ));
    }
    let tel = tel.clone();
    tc.add_context_tele(&tel, |tc| tc.scoped(|e| e.vars = vs, k))
}

/// The `A.EqualP` equations, as the pairs `splitPartial` wants.
pub(super) fn equations(p: &a::pat::EqualP<a::Expr>) -> Vec<(a::Expr, a::Expr)> {
    p.equations.iter().cloned().collect()
}

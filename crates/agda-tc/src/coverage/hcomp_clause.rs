//! The `hcomp` branch of a split on a higher inductive type or an indexed
//! family under `--cubical-compatible`: `computeHCompSplit`
//! (`Coverage.hs:905`) and `createMissingHCompClause`
//! (`Coverage/Cubical.hs:906`).
//!
//! Splitting `x : D pars ixs` adds one branch beside the constructors, the
//! pattern `hcomp {l} {D pars ixs} φ u u0` (a `DefP`), whose clause the
//! checker writes itself:
//!
//! ```text
//! f … (hcomp φ u u0) δ = comp (λ i → T[x = hfill φ u u0 i, δ_fill i])
//!                             (λ i o → f … (u i o) (δ_fill i))
//!                             (f … u0 (δ_fill i0))
//! ```
//!
//! with `δ_fill` the later arguments transported along `hfill`.
//!
//! When the patterns before the split already bind interval variables (a
//! path-constructor case, upstream's `alphab`), the clause also carries the
//! function's boundary on those variables: the system gains the faces
//! `i = i0` and `i = i1` of each such variable, with the function's own
//! reducts there (`Coverage/Cubical.hs:986-992`, `:1090-1113`).

use agda_syntax::common::{Arg, NamedArg};

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_name, get_primitive_term_};
use crate::primitive::build::Build;
use crate::substitute as S;
use crate::syntax_internal::{
    Clause, ClauseRecursive, Elim, Pattern, PatternInfoId, QNameId, Sort, Telescope,
    TermId, Tier, Type, Univ,
};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};

use super::split_clause::SplitClause;
use super::split_pattern::{from_split_patterns, SplitPatSubst, SplitPattern};

/// `computeHCompSplit`: the split clause for the `hcomp` branch, or `None`
/// when the data type's sort has no `hcomp` (`hasHComp dsort`, not `Type l`).
///
/// ```haskell
/// TelV gamma _ <- telView (theHCompT `piApply` [setHiding Hidden $ defaultArg $ dlvl , defaultArg $ dterm])
/// let (rho1,rho2) = splitS (size gamma) $ toSplitPSubst IdS
///     defp = DefP defaultPatternInfo hCompName . map (setOrigin Inserted) $
///              map (fmap unnamed) [setHiding Hidden $ defaultArg $ applySubst rho1 $ DotP _ dlvl
///                                 ,setHiding Hidden $ defaultArg $ applySubst rho1 $ DotP _ dterm]
///              ++ applySubst rho2 (teleNamedArgs gamma)
///     rho3    = consS defp rho1
///     delta2' = applySplitPSubst rho3 delta2
///     delta'  = delta1' `abstract` delta2'
///     rho     = liftS (size delta2) rho3
/// return $ Just (SplitCon hCompName, SClause delta' (applySubst rho ps) rho cps' Nothing)
/// ```
pub(crate) fn compute_hcomp_split(
    tc: &mut Tc<'_>,
    delta1: &Telescope,
    delta2: &Telescope,
    dom: crate::syntax_internal::DomId,
    ps: &[NamedArg<SplitPattern>],
) -> TCM<Option<(QNameId, SplitClause)>> {
    let Some(hcomp_q) = get_primitive_name(tc.st, PrimitiveId::PrimHComp) else {
        return Ok(None);
    };
    let a = crate::rules::term::dom_type(tc, dom);
    let d1 = delta1.clone();
    // `hasHComp dsort`: the sort of `D pars ixs`, reduced, is `Type l`.
    let lvl = tc.add_context_tele(&d1, |tc| {
        let s = crate::conversion::sorts::reduce_sort(tc, a.sort)?.ignore();
        match tc.st.terms.view_sort(s) {
            Sort::Univ(Univ::UType, _) => crate::primitive::cubical::kan::ltype_level(tc, s),
            _ => Ok(None),
        }
    })?;
    let Some(lvl) = lvl else {
        return Ok(None);
    };
    let Some(hdef) = tc.st.def_id(hcomp_q).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let hty = hdef.ty.get();
    let Some(t) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, hty, &[lvl, a.term])
    else {
        return crate::monad::base::impossible();
    };
    let (gamma, _) = tc.add_context_tele(&d1, |tc| super::split::pi_view(tc, t))?;
    if gamma.len() != 3 {
        return crate::monad::base::impossible();
    }
    let lvl3 = S::raise(&mut tc.st.terms, Tier::Scratch, 3, lvl);
    let dterm3 = S::raise(&mut tc.st.terms, Tier::Scratch, 3, a.term);
    let mut hidden = agda_syntax::common::default_arg_info();
    hidden.hiding = agda_syntax::common::Hiding::Hidden;
    hidden.origin = agda_syntax::common::Origin::Inserted;
    let mut args: Vec<NamedArg<SplitPattern>> = vec![
        Arg::new(
            hidden.clone(),
            agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), lvl3)),
        ),
        Arg::new(
            hidden,
            agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), dterm3)),
        ),
    ];
    for mut p in super::split::tele_split_patterns(tc, &gamma) {
        p.info.origin = agda_syntax::common::Origin::Inserted;
        args.push(p);
    }
    let defp = Pattern::DefP(PatternInfoId(0), hcomp_q, args.into_boxed_slice());
    let rho3 = SplitPatSubst::raise(3).then_cons(defp);
    let delta2p = rho3.apply_tele(tc, delta2)?;
    let mut tel = delta1.clone();
    tel.entries.extend(gamma.entries.iter().copied());
    tel.entries.extend(delta2p.entries.iter().copied());
    let rho = rho3.then_lift(delta2.len() as u32);
    let pats = rho.apply_patterns(tc, ps)?;
    Ok(Some((
        hcomp_q,
        SplitClause {
            tel,
            pats,
            subst: rho,
            target: None,
        },
    )))
}

/// `createMissingHCompClause f n x old_sc new_sc cs`: the clause for the
/// `hcomp` branch.  `old_sc` is the clause before the split, `x` the
/// de Bruijn index of the split variable in it, `new_sc` the `hcomp` branch
/// (target fixed, trailing arguments inserted).
///
/// `Ok(None)` is the unported `alphab` case (see the module header).
pub(crate) fn create_missing_hcomp_clause(
    tc: &mut Tc<'_>,
    f: QNameId,
    old_sc: &SplitClause,
    x: u32,
    new_sc: &SplitClause,
) -> TCM<Option<Clause>> {
    let old_ps = from_split_patterns(&old_sc.pats);
    // `vs = iApplyVars (scPats old_sc)`.
    let vs = crate::iapply_confluence::iapply_vars(&old_ps);
    let (Some(old_t), Some(new_t)) = (old_sc.target, new_sc.target) else {
        return Err(TCErr::NotImplemented(
            "an hcomp clause for a split clause without a target type",
        ));
    };
    let old_tel = &old_sc.tel;
    let Some(pos) = old_tel.len().checked_sub(x as usize + 1) else {
        return crate::monad::base::impossible();
    };
    let gamma = Telescope {
        entries: old_tel.entries[..pos].to_vec(),
    };
    let hdom = old_tel.entries[pos].dom;
    let delta = Telescope {
        entries: old_tel.entries[pos + 1..].to_vec(),
    };
    let m = delta.len();
    let wlen = pos + 3 + m;
    if new_sc.tel.len() < wlen {
        return crate::monad::base::impossible();
    }
    let working = Telescope {
        entries: new_sc.tel.entries[..wlen].to_vec(),
    };
    let n_extra = new_sc.tel.len() - wlen;

    // `H`, its level, in Γ.
    let h = crate::rules::term::dom_type(tc, hdom);
    let lvl_g = tc.add_context_tele(&gamma, |tc| {
        let s = crate::conversion::sorts::reduce_sort(tc, h.sort)?.ignore();
        match tc.st.terms.view_sort(s) {
            Sort::Univ(Univ::UType, _) => crate::primitive::cubical::kan::ltype_level(tc, s),
            _ => Ok(None),
        }
    })?;
    let Some(lvl_g) = lvl_g else {
        return Err(TCErr::NotImplemented(
            "an hcomp clause at a split variable whose sort is not Type _",
        ));
    };
    let r = (3 + m) as u32;
    let h_w = S::raise(&mut tc.st.terms, Tier::Scratch, r, h.term);
    let lvl_w = S::raise(&mut tc.st.terms, Tier::Scratch, r, lvl_g);
    let f_old = {
        let es = crate::rules::lhs::patterns_to_elims(tc, &old_ps)?;
        tc.st.terms.def(Tier::Scratch, f, &es)
    };
    let old_ty = crate::rules::term::dom_type(tc, old_t);

    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    // `alphab` (`Coverage/Cubical.hs:986`), in Γ(x:H)Δ:
    //
    //   alphab <- forM vs $ \ i -> do
    //     let tm = Def f old_ps
    //     (l,r) <- reduce (inplaceS i iz `applySubst` tm, inplaceS i io `applySubst` tm)
    //     return (var i, (l, r))
    let mut alphab: Vec<(u32, TermId, TermId)> = Vec::with_capacity(vs.len());
    for &i in &vs {
        let at = |tc: &mut Tc<'_>, e: TermId| -> TermId {
            let up = S::raise_s(&mut tc.st.terms, 1);
            let s = S::cons_s(&mut tc.st.terms, e, up);
            let s = S::lift_s(&mut tc.st.terms, i, s);
            S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, s, f_old)
        };
        let (l0, r0) = (at(tc, iz), at(tc, io));
        let (l, r) = tc.add_context_tele(old_tel, |tc| {
            TCM::Ok((crate::reduce::reduce(tc, l0)?, crate::reduce::reduce(tc, r0)?))
        })?;
        alphab.push((i, l, r));
    }

    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let t_por = get_primitive_term_(tc, PrimitiveId::PrimPOr)?;
    if get_primitive_name(tc.st, PrimitiveId::PrimComp).is_none() {
        return Err(TCErr::NotImplemented(
            "an hcomp clause with no primComp bound (mkCompLazy's getTerm)",
        ));
    }
    let t_comp = get_primitive_term_(tc, PrimitiveId::PrimComp)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;

    // Instantiate a term of Γ(x:H)Δ at depth `d` over W: x := v, δ := ds.
    let inst_old = |tc: &mut Tc<'_>, t: TermId, v: TermId, ds: &[TermId], d: u32| -> TermId {
        let mut rho = S::raise_s(&mut tc.st.terms, (m + 3) as u32 + d);
        rho = S::cons_s(&mut tc.st.terms, v, rho);
        for dj in ds {
            rho = S::cons_s(&mut tc.st.terms, *dj, rho);
        }
        S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t)
    };
    let inst_old_sort =
        |tc: &mut Tc<'_>, s: crate::syntax_internal::SortId, v: TermId, ds: &[TermId], d: u32| {
            let mut rho = S::raise_s(&mut tc.st.terms, (m + 3) as u32 + d);
            rho = S::cons_s(&mut tc.st.terms, v, rho);
            for dj in ds {
                rho = S::cons_s(&mut tc.st.terms, *dj, rho);
            }
            S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s)
        };

    // `hfill la bA phi u u0 i`, at the builder's depth.
    fn hfill(
        b: &mut Build<'_, '_>,
        t_hcomp: TermId,
        t_por: TermId,
        lvl: crate::primitive::build::Opened,
        ht: crate::primitive::build::Opened,
        phi: crate::primitive::build::Opened,
        u: crate::primitive::build::Opened,
        u0: crate::primitive::build::Opened,
        i: TermId,
    ) -> TCM<TermId> {
        let i_o = b.open(i);
        let (lv, hv, pv) = (b.get(lvl), b.get(ht), b.get(phi));
        let ni = b.ineg(i)?;
        let face = b.imax(pv, ni)?;
        let sys = b.lam("j", |b, j| {
            let (lv, pv, iv) = (b.get(lvl), b.get(phi), b.get(i_o));
            let ni = b.ineg(iv)?;
            let ty = b.ilam("o", |b, _| Ok(b.get(ht)))?;
            let e1 = b.ilam("o", |b, o| {
                let (uv, iv, jv, ov) = (b.get(u), b.get(i_o), b.var(j), b.var(o));
                let ij = b.imin(iv, jv)?;
                let t = b.app(uv, ij);
                Ok(b.iapp(t, ov))
            })?;
            let e2 = b.ilam("o", |b, _| Ok(b.get(u0)))?;
            let t = b.happ(t_por, lv);
            let t = b.app(t, pv);
            let t = b.app(t, ni);
            let t = b.happ(t, ty);
            let t = b.app(t, e1);
            Ok(b.app(t, e2))
        })?;
        let u0v = b.get(u0);
        let t = b.happ(t_hcomp, lv);
        let t = b.happ(t, hv);
        let t = b.happ(t, face);
        let t = b.app(t, sys);
        Ok(b.app(t, u0v))
    }

    let phi_w = tc.st.terms.var(Tier::Scratch, (m + 2) as u32, &[]);
    let u_w = tc.st.terms.var(Tier::Scratch, (m + 1) as u32, &[]);
    let u0_w = tc.st.terms.var(Tier::Scratch, m as u32, &[]);
    let delta_args: Vec<TermId> = (0..m)
        .map(|k| tc.st.terms.var(Tier::Scratch, (m - 1 - k) as u32, &[]))
        .collect();

    // `deltaf = i.Δ[x = hfill φ u u0 (~ i)]`, in W, i.
    let deltaf: Telescope = {
        let mut b = Build::new(tc);
        let (lo, ho, po, uo, u0o) = (
            b.open(lvl_w),
            b.open(h_w),
            b.open(phi_w),
            b.open(u_w),
            b.open(u0_w),
        );
        let abs = b.bind("i", |b, i| {
            let iv = b.var(i);
            let ni = b.ineg(iv)?;
            let v = hfill(b, t_hcomp, t_por, lo, ho, po, uo, u0o, ni)?;
            // Δ is in Γ,x; here at depth 1 over W.
            let rho = S::raise_s(&mut b.tc.st.terms, (m + 3) as u32 + 1);
            let rho = S::cons_s(&mut b.tc.st.terms, v, rho);
            Ok(S::apply_subst_tele(&mut b.tc.st.terms, Tier::Scratch, rho, &delta))
        })?;
        abs.body
    };
    // `delta_fill i = trFillTel deltaf i0 args (~ i)`, in W, i: the fill at
    // `r = i`, then `i := ~ i`.
    let delta_fill: Vec<TermId> = {
        let fill = tc.add_context_tele(&working, |tc| {
            crate::primitive::cubical::kan::tr_fill_tel(tc, &deltaf, iz, &delta_args)
        })?;
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let nv0 = crate::primitive::cubical::base::ineg(tc, v0)?;
        let up = S::raise_s(&mut tc.st.terms, 1);
        let flip = S::cons_s(&mut tc.st.terms, nv0, up);
        fill.iter()
            .map(|t| S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, flip, *t))
            .collect()
    };
    let dfill_rev: Vec<TermId> = delta_fill.iter().copied().collect();

    // `ty i = old_t[x = hfill φ u u0 i, δ_fill i]`, in W, i; and its level.
    let (ty_i, ty_sort_i) = {
        let mut b = Build::new(tc);
        let (lo, ho, po, uo, u0o) = (
            b.open(lvl_w),
            b.open(h_w),
            b.open(phi_w),
            b.open(u_w),
            b.open(u0_w),
        );
        let abs = b.bind("i", |b, i| {
            let iv = b.var(i);
            let v = hfill(b, t_hcomp, t_por, lo, ho, po, uo, u0o, iv)?;
            let t = inst_old(b.tc, old_ty.term, v, &dfill_rev, 1);
            let s = inst_old_sort(b.tc, old_ty.sort, v, &dfill_rev, 1);
            Ok((t, s))
        })?;
        abs.body
    };
    let mut wi = working.clone();
    let idom = {
        let it = crate::primitive::cubical::base::prim_interval_type(tc)?;
        crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), it)
    };
    wi.extend(agda_utils::intern("i"), idom);
    let lvl_i = tc.add_context_tele(&wi, |tc| {
        let s = crate::conversion::sorts::reduce_sort(tc, ty_sort_i)?.ignore();
        match tc.st.terms.view_sort(s) {
            Sort::Univ(Univ::UType, _) => crate::primitive::cubical::kan::ltype_level(tc, s),
            _ => Ok(None),
        }
    })?;
    let Some(lvl_i) = lvl_i else {
        // "Cannot compose with type family:".
        return crate::rules::type_error(
            tc,
            crate::monad::base::TypeError::SplitError(
                crate::monad::base::SplitError::CannotCreateMissingClause,
            ),
        );
    };

    // `comp ty_level (lam "i" ty) (phi ∨ alpha) (λ i o → call (u i o) i) (call u0 i0)`.
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let sym_i = agda_utils::intern("i");
    let lfam = tc
        .st
        .terms
        .lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym_i, lvl_i));
    let tfam = tc
        .st
        .terms
        .lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym_i, ty_i));
    let dfill_at_i0: Vec<TermId> = {
        let sig = S::cons_s(&mut tc.st.terms, iz, S::id_s());
        delta_fill
            .iter()
            .map(|t| S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, *t))
            .collect()
    };
    let base = inst_old(tc, f_old, u0_w, &dfill_at_i0, 0);
    let rhs = {
        let mut b = Build::new(tc);
        let uo = b.open(u_w);
        let (lo, ho, po, u0o) = (b.open(lvl_w), b.open(h_w), b.open(phi_w), b.open(u0_w));
        // `hcompS` on an interval variable of Γ(x:H)Δ: one of Δ stays, one
        // of Γ is raised past φ, u, u0 (and loses `x`).
        let psis: Vec<TermId> = alphab
            .iter()
            .map(|(i, _, _)| {
                let k = if (*i as usize) < m { *i } else { *i + 2 };
                b.tc.st.terms.var(Tier::Scratch, k, &[])
            })
            .collect();
        // `alpha = foldr (imax . (\ v -> v `imax` ineg v)) (pure iz) vars`.
        let mut alpha = iz;
        for psi in psis.iter().rev() {
            let n = b.ineg(*psi)?;
            let v = b.imax(*psi, n)?;
            alpha = b.imax(v, alpha)?;
        }
        let alpha_o = b.open(alpha);
        let psi_os: Vec<_> = psis.iter().map(|p| b.open(*p)).collect();
        let face = b.imax(phi_w, alpha)?;
        // `pOr_ty i phi psi u0 u1 = tPOr <#> (ty_level <@> i) <@> phi <@> psi
        //                                <#> ilam "o" (\ _ -> unEl <$> ty i) <@> u0 <@> u1`,
        // under the system's `i` (the builder's outermost binder: `lvl_i`
        // and `ty_i` are in W, i).
        fn por_ty(
            b: &mut Build<'_, '_>,
            t_por: TermId,
            lvl_i: TermId,
            ty_i: TermId,
            phi: TermId,
            psi: TermId,
            u0: TermId,
            u1: TermId,
        ) -> TCM<TermId> {
            let d = b.depth();
            let lv = S::raise(&mut b.tc.st.terms, Tier::Scratch, d - 1, lvl_i);
            let ty = b.ilam("o", |b, _| {
                let d = b.depth();
                Ok(S::raise(&mut b.tc.st.terms, Tier::Scratch, d - 1, ty_i))
            })?;
            let t = b.happ(t_por, lv);
            let t = b.app(t, phi);
            let t = b.app(t, psi);
            let t = b.happ(t, ty);
            let t = b.app(t, u0);
            Ok(b.app(t, u1))
        }
        let sys = b.lam("i", |b, i| {
            let rhs = b.ilam("o", |b, o| {
                let (uv, iv, ov) = (b.get(uo), b.var(i), b.var(o));
                let t = b.app(uv, iv);
                let v = b.iapp(t, ov);
                // δ_fill i, in W, i, raised past `o`.
                let ds: Vec<TermId> = dfill_rev
                    .iter()
                    .map(|t| S::raise(&mut b.tc.st.terms, Tier::Scratch, 1, *t))
                    .collect();
                Ok(inst_old(b.tc, f_old, v, &ds, 2))
            })?;
            // `if null alphab then rhs else pOr_ty i phi alpha rhs (b i)`.
            if alphab.is_empty() {
                return Ok(rhs);
            }
            // `sides`: for each `(psi, (side0, side1))`,
            //   (ineg psi `imax` psi,
            //    \ i -> pOr_ty i (ineg psi) psi
            //             (ilam "o" $ \ _ -> apply_delta_fill i $ side0 <@> hfill lvl htype phi u u0 i)
            //             (ilam "o" $ \ _ -> apply_delta_fill i $ side1 <@> hfill lvl htype phi u u0 i))
            let mut sides: Vec<(TermId, TermId)> = Vec::with_capacity(alphab.len());
            for (k, (_, s0, s1)) in alphab.iter().enumerate() {
                let side = |b: &mut Build<'_, '_>, s: TermId| -> TCM<TermId> {
                    b.ilam("o", |b, _| {
                        let iv = b.var(i);
                        let v = hfill(b, t_hcomp, t_por, lo, ho, po, uo, u0o, iv)?;
                        let ds: Vec<TermId> = dfill_rev
                            .iter()
                            .map(|t| S::raise(&mut b.tc.st.terms, Tier::Scratch, 1, *t))
                            .collect();
                        Ok(inst_old(b.tc, s, v, &ds, 2))
                    })
                };
                let e0 = side(b, *s0)?;
                let e1 = side(b, *s1)?;
                let psi = b.get(psi_os[k]);
                let npsi = b.ineg(psi)?;
                let fc = b.imax(npsi, psi)?;
                let u = por_ty(b, t_por, lvl_i, ty_i, npsi, psi, e0, e1)?;
                sides.push((fc, u));
            }
            // recurse [(psi,u)]    i = u i
            // recurse ((psi,u):xs) i = pOr_ty i psi (foldr (imax . fst) (pure iz) xs) (u i) (recurse xs i)
            let Some(&(_, mut acc)) = sides.last() else {
                return crate::monad::base::impossible();
            };
            for idx in (0..sides.len() - 1).rev() {
                let mut rest = iz;
                for (p, _) in sides[idx + 1..].iter().rev() {
                    rest = b.imax(*p, rest)?;
                }
                let (psi, u) = sides[idx];
                acc = por_ty(b, t_por, lvl_i, ty_i, psi, rest, u, acc)?;
            }
            let (pv, av) = (b.get(po), b.get(alpha_o));
            por_ty(b, t_por, lvl_i, ty_i, pv, av, rhs, acc)
        })?;
        let t = b.happ(t_comp, lfam);
        let t = b.happ(t, tfam);
        let t = b.happ(t, face);
        let t = b.app(t, sys);
        b.app(t, base)
    };
    let _ = io;

    // `(TelV deltaEx t, bs) <- telViewUpToPathBoundary' n ty; rhs <- raise n rhs `applyE` teleElims deltaEx bs`.
    let rhs = if n_extra == 0 {
        rhs
    } else {
        let ty1 = {
            let sig = S::cons_s(&mut tc.st.terms, io, S::id_s());
            Type {
                sort: S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, sig, ty_sort_i),
                term: S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, ty_i),
            }
        };
        let (dex, _, bs) = tc.add_context_tele(&working, |tc| {
            crate::rules::lhs::tel_view_up_to_path_boundary(tc, n_extra, ty1)
        })?;
        if dex.len() != n_extra {
            return Err(TCErr::NotImplemented(
                "an hcomp clause whose extra arguments are not a telescope of the target",
            ));
        }
        let raised = S::raise(&mut tc.st.terms, Tier::Scratch, n_extra as u32, rhs);
        let mut es = Vec::with_capacity(n_extra);
        for (j, e) in dex.entries.iter().enumerate() {
            let k = (n_extra - 1 - j) as u32;
            let v = tc.st.terms.var(Tier::Scratch, k, &[]);
            match bs.iter().find(|(r, _, _)| *r == k) {
                Some(&(_, l, rr)) => es.push(Elim::IApply(l, rr, v)),
                None => {
                    let ai = tc.st.terms.dom(e.dom).info;
                    es.push(Elim::Apply(ai, v));
                }
            }
        }
        S::apply_elims(&mut tc.st.terms, Tier::Scratch, raised, &es)
    };

    let t = crate::rules::term::dom_type(tc, new_t);

    Ok(Some(Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel: new_sc.tel.clone(),
        named_pats: from_split_patterns(&new_sc.pats).into_boxed_slice(),
        body: Some(rhs),
        ty: Some(Arg::new(agda_syntax::common::default_arg_info(), t)),
        catchall: agda_syntax::common::Catchall::NoCatchall,
        // "TODO: can it be recursive?" -- upstream's own MaybeRecursive.
        recursive: ClauseRecursive::MaybeRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    }))
}

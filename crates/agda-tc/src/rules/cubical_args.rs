//! `cubicalPrimitiveArgsCheck` (`Rules/Application.hs:451`): the side
//! conditions on the arguments of the six *constrained* cubical primitives.
//!
//! | head | upstream | what it forbids |
//! |---|---|---|
//! | `primComp`   | `checkPrimComp`  (`:1757`) | the system must meet the base at `i0` |
//! | `primHComp`  | `checkPrimHComp` (`:1778`) | the same |
//! | `primTransp` | `checkPrimTrans` (`:1800`) | `φ ⊢ A i = A i0`, the family constant on `φ` |
//! | `primPOr`    | `checkPOr`       (`:1833`) | `u = v` wherever `φ₁ ∧ φ₂` |
//! | `prim^glue`  | `check_glue`     (`:1861`) | `φ ⊢ a = e 1=1 (t 1=1)` |
//! | `prim^glueU` | `check_glueU`    (`:1894`) | `φ ⊢ a = transp (λ i → T 1=1 (~ i)) i0 (t 1=1)` |
//!
//! None of these is a typing rule: each primitive's *type* admits arguments
//! that violate its condition, and a violating application is a well-typed
//! term that computes to the wrong face.  Until the explicit import of
//! `Agda.Primitive.Cubical` was certified, no program could reach any of them
//! and be accepted; `scripts/cubical-oracle.sh`'s `RejGlueIntroIncoherent` is
//! the program that showed the gate had been the only thing in the way.
//!
//! # `blockArg`
//!
//! Upstream wraps each check in `blockArg` (`Rules/Application.hs:1822`),
//! i.e. `blockTerm`: the check runs as a problem of its own, and if it leaves
//! a constraint behind the checked argument is *replaced* in the spine by a
//! meta blocked on that problem.  [`check_cubical_primitive_args`] therefore
//! returns the spine to rebuild the application from.  (Until 2026-11 this
//! port ran the check on the finished term and kept the argument; the same
//! "same verdict, later error" reasoning was wrong twice elsewhere,
//! `checkPath` and `useTargetType`.)  `blockArg`'s `setCurrentRange` is on
//! the checked argument's `caRange`.
//!
//! # Deviation: comparison at a partial type
//!
//! Upstream compares two partial elements at `Partial φ A` with
//! `compareTermOnFace φ`; this port's `equal_fun` compares them as plain
//! functions (its `is_finite` arm falls through).  That requires agreement
//! everywhere rather than on `φ`, which can only reject more.

use crate::monad::base::{Tc, TCM, TypeError};
use crate::primitive::build::Build;
use crate::syntax_internal::{Elim, QNameId, TermId, Tier, Type};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};

/// Which of the six, if any, `q` names (`cubicalPrimitiveArgsCheck`'s
/// `loop` over `getNameOfConstrained`).
fn which(tc: &Tc<'_>, q: QNameId) -> Option<PrimitiveId> {
    [
        PrimitiveId::PrimComp,
        PrimitiveId::PrimHComp,
        PrimitiveId::PrimTrans,
        PrimitiveId::PrimPOr,
        PrimitiveId::Prim_glue,
        PrimitiveId::Prim_glueU,
    ]
    .into_iter()
    .find(|p| crate::monad::builtin::get_primitive_name(tc.st, *p) == Some(q))
}

/// `checkCubicalPrimitiveArgs mk st` for a head `q` applied to `es`.
///
/// `allApplyElims` failing (a projection or an `IApply` in the spine) is
/// upstream's `Nothing`: no check.
///
/// Returns `Some(es')` when `q` is one of the six and the spine was checked:
/// `es` with the checked argument replaced by `blockArg`'s result
/// (`setACElims`, `Rules/Application.hs:485`).
pub fn check_cubical_primitive_args(
    tc: &mut Tc<'_>,
    q: QNameId,
    es: &[Elim],
    rs: &[agda_syntax::position::Range],
) -> TCM<Option<Vec<Elim>>> {
    let Some(p) = which(tc, q) else {
        return Ok(None);
    };
    let mut vs: Vec<TermId> = Vec::with_capacity(es.len());
    for e in es {
        match e {
            Elim::Apply(_, v) => vs.push(*v),
            _ => return Ok(None),
        }
    }
    let need = match p {
        PrimitiveId::PrimComp | PrimitiveId::PrimHComp => 5,
        PrimitiveId::PrimTrans => 3,
        PrimitiveId::PrimPOr | PrimitiveId::Prim_glueU => 6,
        PrimitiveId::Prim_glue => 8,
        _ => return Ok(None),
    };
    if vs.len() < need {
        // `typeError $ CubicalPrimitiveNotFullyApplied c`.
        return crate::rules::type_error(tc, TypeError::CubicalPrimitiveNotFullyApplied);
    }
    // `blockArg t (rs !!! k) …` is `setCurrentRange (getRange $ rs !!! k)`
    // around the check: `k` is the index each `check_*` hands [`block_arg`].
    let k = match p {
        PrimitiveId::PrimComp | PrimitiveId::PrimHComp => 4,
        PrimitiveId::PrimTrans => 1,
        PrimitiveId::PrimPOr | PrimitiveId::Prim_glueU => 5,
        PrimitiveId::Prim_glue => 7,
        _ => return Ok(None),
    };
    let r = rs.get(k).cloned().unwrap_or(agda_syntax::position::Range::None);
    let (i, v) = tc.trace_range(crate::monad::base::CallRange::of(r), |tc| match p {
        PrimitiveId::PrimComp => check_prim_comp(tc, &vs),
        PrimitiveId::PrimHComp => check_prim_hcomp(tc, &vs),
        PrimitiveId::PrimTrans => check_prim_trans(tc, &vs),
        PrimitiveId::PrimPOr => check_por(tc, &vs),
        PrimitiveId::Prim_glue => check_glue(tc, &vs),
        PrimitiveId::Prim_glueU => check_glue_u(tc, &vs),
        _ => crate::monad::base::impossible(),
    })?;
    debug_assert_eq!(i, k);
    let mut es = es.to_vec();
    if let Elim::Apply(info, _) = es[i] {
        es[i] = Elim::Apply(info, v);
    }
    Ok(Some(es))
}

/// ```haskell
/// blockArg :: HasRange r => Type -> r -> Arg Term -> TCM () -> TCM (Arg Term)
/// blockArg t r a m =
///   setCurrentRange (getRange $ r) $ fmap (a $>) $ blockTerm t $ m >> return (unArg a)
/// ```
///
/// (`Rules/Application.hs:1822`), with `blockTerm` (`MetaVars.hs:152`) a
/// fresh problem plus `blockTermOnProblem`.  Returns the argument's index
/// with the (possibly blocked) argument.
fn block_arg(
    tc: &mut Tc<'_>,
    t: Type,
    i: usize,
    a: TermId,
    m: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<(usize, TermId)> {
    let pid = crate::constraints::new_problem(tc, m)?;
    let v = crate::meta_vars::block_term_on_problem(tc, t, a, pid)?;
    Ok((i, v))
}

/// A term from the ambient context, used under `b.depth()` binders.
fn lift(b: &mut Build<'_, '_>, t: TermId) -> TermId {
    let d = b.depth();
    if d == 0 {
        return t;
    }
    crate::substitute::raise(&mut b.tc.st.terms, Tier::Scratch, d, t)
}

fn prim(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<TermId> {
    crate::monad::builtin::get_primitive_term_(tc, p)
}

fn builtin(tc: &mut Tc<'_>, b: BuiltinId) -> TCM<TermId> {
    crate::monad::builtin::get_builtin_(tc.st, b)
}

/// `λ _ → x` (`Lam defaultArgInfo $ NoAbs "_" x`), or with
/// `defaultIrrelevantArgInfo` when `irr`.
fn const_lam(tc: &mut Tc<'_>, irr: bool, x: TermId) -> TermId {
    let mut info = agda_syntax::common::default_arg_info();
    if irr {
        agda_syntax::common::LensRelevance::set_relevance(&mut info, agda_syntax::common::irrelevant());
    }
    let i = tc.st.terms.intern_arg_info(info);
    tc.st.terms.lam(
        Tier::Scratch,
        i,
        crate::syntax_internal::Abs::no_abs(agda_utils::intern("_"), x),
    )
}

/// ```haskell
/// checkPrimComp c rs vs _ = case vs of
///   l : a : phi : u : a0 : rest -> do
///     iz <- Arg defaultArgInfo <$> intervalUnview IZero
///     ty <- el's (pure (l `apply` [iz])) $
///             primPartial <#> pure (l `apply` [iz]) <@> pure phi <@> pure (a `apply` [iz])
///     equalTerm ty (Lam defaultArgInfo $ NoAbs "_" a0) (u `apply` [iz])
/// ```
fn check_prim_comp(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (l, a, phi, u, a0) = (vs[0], vs[1], vs[2], vs[3], vs[4]);
    let iz = builtin(tc, BuiltinId::BuiltinIZero)?;
    let partial = prim(tc, PrimitiveId::PrimPartial)?;
    let mut b = Build::new(tc);
    let lz = b.app(l, iz);
    let az = b.app(a, iz);
    let p1 = b.happ(partial, lz);
    let p2 = b.app(p1, phi);
    let p3 = b.app(p2, az);
    let ty = b.els_at(lz, p3);
    // `bAz <- el' (pure lz) (pure az)`; `a0 <- blockArg bAz (rs !!! 4) a0 $ …`.
    let b_az = b.el_at(lz, az);
    let uz = b.app(u, iz);
    let lhs = const_lam(tc, false, a0);
    block_arg(tc, b_az, 4, a0, |tc| crate::conversion::equal_term(tc, ty, lhs, uz))
}

/// ```haskell
/// checkPrimHComp c rs vs _ = case vs of
///   l : a : phi : u : a0 : rest -> do
///     ty <- el's (pure l) $ primPartial <#> pure l <@> pure phi <@> pure a
///     equalTerm ty (Lam defaultArgInfo $ NoAbs "_" a0) (u `apply` [iz])
/// ```
fn check_prim_hcomp(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (l, a, phi, u, a0) = (vs[0], vs[1], vs[2], vs[3], vs[4]);
    let iz = builtin(tc, BuiltinId::BuiltinIZero)?;
    let partial = prim(tc, PrimitiveId::PrimPartial)?;
    let mut b = Build::new(tc);
    let p1 = b.happ(partial, l);
    let p2 = b.app(p1, phi);
    let p3 = b.app(p2, a);
    let ty = b.els_at(l, p3);
    // `bA <- el' (pure l) (pure a)`; `a0 <- blockArg bA (rs !!! 4) a0 $ …`.
    let b_a = b.el_at(l, a);
    let uz = b.app(u, iz);
    let lhs = const_lam(tc, false, a0);
    block_arg(tc, b_a, 4, a0, |tc| crate::conversion::equal_term(tc, ty, lhs, uz))
}

/// ```haskell
/// checkPrimTrans c rs vs _ = case vs of
///   l : a : phi : rest -> do
///     ty <- nPi' "i" primIntervalType $ \ i -> (sort . tmSort <$> (l <@> i))
///     equalTermOnFace phi ty a (Lam defaultArgInfo $ NoAbs "_" $ apply a [iz])
/// ```
fn check_prim_trans(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (l, a, phi) = (vs[0], vs[1], vs[2]);
    let iz = builtin(tc, BuiltinId::BuiltinIZero)?;
    let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let mut b = Build::new(tc);
    let ty = b.npi("i", interval, |b, i| {
        let lv = lift(b, l);
        let iv = b.var(i);
        let li = b.app(lv, iv);
        let s = b.tm_sort(li);
        Ok(b.sort_as_type(s))
    })?;
    let az = b.app(a, iz);
    let rhs = const_lam(tc, false, az);
    // `a <- blockArg ty (rs !!! 1) a $ …`.
    block_arg(tc, ty, 1, a, |tc| {
        crate::conversion::cubical::equal_term_on_face(tc, phi, ty, a, rhs)
    })
}

/// ```haskell
/// checkPOr c rs vs _ = case vs of
///   l : phi1 : phi2 : a : u : v : rest -> do
///     phi <- intervalUnview (IMin phi1 phi2)
///     t1 <- runNamesT [] $ do
///            psi <- open =<< intervalUnview (IMax phi1 phi2)
///            pPi' "o" psi $ \ o -> el' l (a <..> o)
///     equalTermOnFace phi t1 u v
/// ```
fn check_por(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (l, phi1, phi2, a, u, v) = (vs[0], vs[1], vs[2], vs[3], vs[4], vs[5]);
    let phi = crate::primitive::cubical::base::imin(tc, phi1, phi2)?;
    let psi = crate::primitive::cubical::base::imax(tc, phi1, phi2)?;
    let t1 = p_pi(tc, psi, |b, o| {
        let lv = lift(b, l);
        let av = lift(b, a);
        let ov = b.var(o);
        let ao = b.iapp(av, ov);
        Ok(b.el_at(lv, ao))
    })?;
    // ```haskell
    // tv <- runNamesT [] $
    //        pPi' "o" phi2 $ \ o -> el' l (a <..> (cl primIsOne2 <@> phi1 <@> phi2 <@> o))
    // v <- blockArg tv (rs !!! 5) v $ equalTermOnFace phi t1 (unArg u) (unArg v)
    // ```
    let is_one2 = builtin(tc, BuiltinId::BuiltinIsOne2)?;
    let tv = p_pi(tc, phi2, |b, o| {
        let lv = lift(b, l);
        let av = lift(b, a);
        let (p1, p2) = (lift(b, phi1), lift(b, phi2));
        let ov = b.var(o);
        let w1 = b.app(is_one2, p1);
        let w2 = b.app(w1, p2);
        let w3 = b.app(w2, ov);
        let ao = b.iapp(av, w3);
        Ok(b.el_at(lv, ao))
    })?;
    block_arg(tc, tv, 5, v, |tc| {
        crate::conversion::cubical::equal_term_on_face(tc, phi, t1, u, v)
    })
}

/// `pPi' "o" phi b`: `toFinitePi <$> nPi' "o" (elSSet $ cl isOne <@> phi) b`.
fn p_pi(
    tc: &mut Tc<'_>,
    phi: TermId,
    body: impl FnOnce(&mut Build<'_, '_>, u32) -> TCM<Type>,
) -> TCM<Type> {
    let is_one = builtin(tc, BuiltinId::BuiltinIsOne)?;
    let mut b = Build::new(tc);
    let io = b.app(is_one, phi);
    let dom = b.el_sset0(io);
    b.pi_general(
        agda_syntax::common::Hiding::NotHidden,
        false,
        true,
        "o",
        dom,
        |b, o| body(b, o),
    )
}

/// ```haskell
/// check_glue c rs vs _ = case vs of
///   la : lb : bA : phi : bT : e : t : a : rest -> do
///     v <- runNamesT [] $ do
///           let f o = cl primEquivFun <#> lb <#> la <#> (bT <..> o) <#> bA <@> (e <..> o)
///           glam defaultIrrelevantArgInfo "o" $ \ o -> f o <@> (t <..> o)
///     ty <- runNamesT [] $
///           el's lb $ cl primPartialP <#> lb <@> phi <@> glam defaultIrrelevantArgInfo "o" (\ _ -> bA)
///     let a' = Lam defaultIrrelevantArgInfo (NoAbs "o" a)
///     equalTerm ty a' v
/// ```
fn check_glue(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (la, lb, ba, phi, bt, e, t, a) =
        (vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7]);
    let equiv_fun = builtin(tc, BuiltinId::BuiltinEquivFun)?;
    let partial_p = prim(tc, PrimitiveId::PrimPartialP)?;
    let mut b = Build::new(tc);
    let v = b.ilam("o", |b, o| {
        let ov = b.var(o);
        let (lbv, lav, btv, bav, ev, tv) =
            (lift(b, lb), lift(b, la), lift(b, bt), lift(b, ba), lift(b, e), lift(b, t));
        let f1 = b.happ(equiv_fun, lbv);
        let f2 = b.happ(f1, lav);
        let bto = b.iapp(btv, ov);
        let f3 = b.happ(f2, bto);
        let f4 = b.happ(f3, bav);
        let eo = b.iapp(ev, ov);
        let f5 = b.app(f4, eo);
        let to = b.iapp(tv, ov);
        Ok(b.app(f5, to))
    })?;
    let line = b.ilam("o", |b, _| Ok(lift(b, ba)))?;
    let p1 = b.happ(partial_p, lb);
    let p2 = b.app(p1, phi);
    let p3 = b.app(p2, line);
    let ty = b.els_at(lb, p3);
    // `ta <- el' (pure la) (pure bA)`; `a <- blockArg ta (rs !!! 7) a $ equalTerm ty a' v`.
    let ta = b.el_at(la, ba);
    let a2 = const_lam(tc, true, a);
    block_arg(tc, ta, 7, a, |tc| crate::conversion::equal_term(tc, ty, a2, v))
}

/// ```haskell
/// check_glueU c rs vs _ = case vs of
///   la : phi : bT : bA : t : a : rest -> do
///     v <- runNamesT [] $ do
///           let f o = cl primTrans <#> lam "i" (const la)
///                       <@> lam "i" (\ i -> bT <@> (cl primINeg <@> i) <..> o) <@> cl primIZero
///           glam defaultIrrelevantArgInfo "o" $ \ o -> f o <@> (t <..> o)
///     ty <- runNamesT [] $ pPi' "o" phi $ \ o -> el' la (bT <@> cl primIZero <..> o)
///     let a' = Lam defaultIrrelevantArgInfo (NoAbs "o" a)
///     equalTerm ty a' v
/// ```
fn check_glue_u(tc: &mut Tc<'_>, vs: &[TermId]) -> TCM<(usize, TermId)> {
    let (la, phi, bt, ba, t, a) = (vs[0], vs[1], vs[2], vs[3], vs[4], vs[5]);
    let trans = prim(tc, PrimitiveId::PrimTrans)?;
    let ineg = prim(tc, PrimitiveId::PrimINeg)?;
    let iz = builtin(tc, BuiltinId::BuiltinIZero)?;
    let mut b = Build::new(tc);
    let v = b.ilam("o", |b, o| {
        let ov = b.var(o);
        let lline = b.lam("i", |b, _| Ok(lift(b, la)))?;
        let tline = b.lam("i", |b, i| {
            let iv = b.var(i);
            let ni = b.app(ineg, iv);
            let btv = lift(b, bt);
            let bti = b.app(btv, ni);
            let ov2 = b.var(o);
            Ok(b.iapp(bti, ov2))
        })?;
        let f1 = b.happ(trans, lline);
        let f2 = b.app(f1, tline);
        let f3 = b.app(f2, iz);
        let tv = lift(b, t);
        let to = b.iapp(tv, ov);
        Ok(b.app(f3, to))
    })?;
    let ty = p_pi(tc, phi, |b, o| {
        let lav = lift(b, la);
        let btv = lift(b, bt);
        let b0 = b.app(btv, iz);
        let ov = b.var(o);
        let b0o = b.iapp(b0, ov);
        Ok(b.el_at(lav, b0o))
    })?;
    // ```haskell
    // ta <- runNamesT [] $
    //   el' la (cl primSubOut <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
    //                         <#> phi <#> (bT <@> cl primIZero) <@> bA)
    // a <- blockArg ta (rs !!! 5) a $ equalTerm ty a' v
    // ```
    let sub_out = prim(tc, PrimitiveId::PrimSubOut)?;
    let lsuc = builtin(tc, BuiltinId::BuiltinLevelSuc)?;
    let mut b = Build::new(tc);
    let sla = b.app(lsuc, la);
    let s = b.tm_sort(la);
    let set_la = b.tc.st.terms.sort_term(Tier::Scratch, s);
    let bt0 = b.app(bt, iz);
    let o1 = b.happ(sub_out, sla);
    let o2 = b.happ(o1, set_la);
    let o3 = b.happ(o2, phi);
    let o4 = b.happ(o3, bt0);
    let o5 = b.app(o4, ba);
    let ta = b.el_at(la, o5);
    let a2 = const_lam(tc, true, a);
    block_arg(tc, ta, 5, a, |tc| crate::conversion::equal_term(tc, ty, a2, v))
}

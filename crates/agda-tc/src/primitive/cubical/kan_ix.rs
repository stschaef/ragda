//! Transport at an indexed family: `defineTranspFun`'s `trD` with
//! `mtrX = Just trX` (`Rules/Data.hs:841`), run at its clauses, and the
//! telescope transports those clauses are written with
//! (`Primitive/Cubical.hs`: `transpSysTel'`, `transpPathPTel'`,
//! `transpPathTel'`, `trFillPathTel'`).
//!
//! `trX` is the family's generated `transpX-D` (`defineTranspIx`, see
//! `crate::rules::data_comp::define_transp_ix`), a real signature
//! definition with one clause, `transpX-D δ x i1 t = t`; everywhere else it
//! is a neutral, which is the point: transport at an indexed family of a
//! constructor is `transpX-D` of the constructor of the transported fields,
//! and stays there unless φ is i1.
//!
//! As for non-indexed data (`kan::data_transp`), `trD` itself is not
//! generated: `compData (Just trD) … DoTransp` rewrites every transport at
//! the family to `trD`, so `trD δ x φ u` is written here as the transport
//! over the family it came from, which reduces to what `trD`'s clauses say.
//!
//! A path constructor of an indexed higher inductive type has its boundary
//! corrected through `trX` (`Rules/Data.hs:1243`): [`indexed_squeeze`], with
//! `trFillPathPTel'` ([`tr_fill_path_p_tel`]).

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_};
use crate::primitive::build::Build;
use crate::primitive::cubical::kan::{
    combine_sys, field_sort, refuse, tr_d, ConFields, KanArgs,
};
use crate::substitute as S;
use crate::syntax_internal::{
    Abs, ArgInfoId, Elim, QNameId, Sort, Telescope, Term, TermId, Tier, Univ,
};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};

/// What the transport at an indexed family needs to know about it.
pub(crate) struct IxData {
    pub dname: QNameId,
    /// `dataTranspIx`.
    pub trx: QNameId,
    /// `X`, the index telescope, in the context of the parameters.
    pub ixs: Telescope,
    pub par_infos: Vec<ArgInfoId>,
    pub ix_infos: Vec<ArgInfoId>,
}

/// `defineTranspFun`'s preconditions for an indexed family that are not the
/// constructors' (`mixs <- traverse toLType ixs`, and `mtrX` itself).
///
/// `Ok(None)` is `caseMaybe mixs (return Nothing)` (`Rules/Data.hs:864`):
/// an index whose type is not in `Type _` (a `Prop`, say), so the family has
/// no `trD`, and the transport is `compData`'s last `DoTransp` equation
/// ([`crate::primitive::cubical::kan`]'s `data_transp_no_trd`).
pub(crate) fn ix_data(
    tc: &mut Tc<'_>,
    dname: QNameId,
    d: &crate::monad::state::DatatypeData,
) -> TCM<Option<IxData>> {
    let Some(def) = tc.st.def_id(dname).and_then(|i| tc.st.definition(i)) else {
        return refuse("transp at an indexed family not in the signature");
    };
    let ty = def.ty.get();
    let (n_pars, n_ixs) = (d.n_pars as usize, d.n_ixs as usize);
    let (params, rest) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_pars, ty);
    let (ixs, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_ixs, rest);
    if params.len() != n_pars || ixs.len() != n_ixs {
        return refuse("transp at an indexed family whose type is not a telescope of its arity");
    }
    for e in &ixs.entries {
        let Some(s) = tc.st.terms.dom(e.dom).sort else {
            return refuse("transp at an indexed family with an index without a sort");
        };
        if !matches!(field_sort(tc, s)?, Sort::Univ(Univ::UType, _)) {
            return Ok(None);
        }
    }
    let Some(trx) = d.transp_ix else {
        return refuse(
            "transp at an indexed family without its transpX-D (defineTranspIx did not \
             generate one here; see rules::data_comp::define_transp_ix)",
        );
    };
    let par_infos = params
        .entries
        .iter()
        .map(|e| tc.st.terms.dom(e.dom).info)
        .collect();
    let ix_infos = ixs.entries.iter().map(|e| tc.st.terms.dom(e.dom).info).collect();
    Ok(Some(IxData {
        dname,
        trx,
        ixs,
        par_infos,
        ix_infos,
    }))
}

/* -------------------------------------------------------------------------- */
/* Small helpers                                                              */
/* -------------------------------------------------------------------------- */

fn default_info(tc: &mut Tc<'_>) -> ArgInfoId {
    tc.st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info())
}

fn hidden_info(tc: &mut Tc<'_>, i: ArgInfoId) -> ArgInfoId {
    let mut ai = tc.st.terms.arg_info(i).clone();
    ai.hiding = agda_syntax::common::Hiding::Hidden;
    tc.st.terms.intern_arg_info(ai)
}

/// A visible lambda over a body one binder deeper.
fn lam(tc: &mut Tc<'_>, name: &str, body: TermId) -> TermId {
    let info = default_info(tc);
    tc.st
        .terms
        .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern(name), body))
}

fn subst_all(tc: &mut Tc<'_>, sig: crate::syntax_internal::SubstId, ts: &[TermId]) -> Vec<TermId> {
    ts.iter()
        .map(|t| S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, *t))
        .collect()
}

fn raise_all(tc: &mut Tc<'_>, n: u32, ts: &[TermId]) -> Vec<TermId> {
    ts.iter()
        .map(|t| S::raise(&mut tc.st.terms, Tier::Scratch, n, *t))
        .collect()
}

/// A term stated in Γ, x_{n-1}, …, x_0 (`vals[k]` for variable `k`), at the
/// builder's current depth over Γ.
fn inst(b: &mut Build<'_, '_>, t: TermId, vals: &[TermId]) -> TermId {
    let k = b.depth();
    let mut sig = S::raise_s(&mut b.tc.st.terms, k);
    for v in vals.iter().rev() {
        sig = S::cons_s(&mut b.tc.st.terms, *v, sig);
    }
    S::apply_subst_term(&mut b.tc.st.terms, Tier::Scratch, sig, t)
}

/// `D δ(r) x(r)` at the builder's depth, from the parameter and index lines
/// (each a term in Γ, i).
fn fam_at(b: &mut Build<'_, '_>, ix: &IxData, delta: &[TermId], xs: &[TermId], r: TermId) -> TermId {
    let mut es = Vec::with_capacity(delta.len() + xs.len());
    for (p, info) in delta.iter().zip(&ix.par_infos) {
        let v = inst(b, *p, &[r]);
        es.push(Elim::Apply(*info, v));
    }
    for (x, info) in xs.iter().zip(&ix.ix_infos) {
        let v = inst(b, *x, &[r]);
        es.push(Elim::Apply(*info, v));
    }
    b.tc.st.terms.def(Tier::Scratch, ix.dname, &es)
}

/* -------------------------------------------------------------------------- */
/* transpSysTel'                                                              */
/* -------------------------------------------------------------------------- */

/// One face of a system on a telescope: `(ψ, i.δ)`, `ψ` in Γ, the
/// components (one per field) in Γ, i.
pub(crate) struct TelSys {
    pub psi: TermId,
    pub comps: Vec<TermId>,
}

/// `transpSysTel' flag` (`Primitive/Cubical.hs:855`), all of it but
/// `gTransp Nothing` at a function type (refused).  `Ok(None)` is upstream's
/// `noTranspError` (the `ExceptT (Closure (Abs Type))` failure), which each
/// caller reads its own way.
///
/// ```haskell
/// go (ExtendTel t delta) (u:us) phi (a:args) = do
///   s <- reduce $ getSort t
///   l <- case s of Univ UType l -> Just (lam_i (Level l)); Univ USSet _ -> Nothing
///                  Inf UType _ / Inf USSet _ / IntervalUniv / LevelUniv / LockUniv / SizeUniv -> Nothing
///                  _ -> noTranspError
///   b  <- gTransp l t u phi a
///   bf <- bind "i" $ \ i -> gTransp ((<$> l) $ \ l -> lam "j" $ \ j -> l <@> (i ∧ j))
///                                  (bind "j" $ \ j -> t `bapp` (i ∧ j)) u (~ i ∨ phi) a
///   (:) (b <$ a) <$> go (lazyAbsApp delta bf) us phi args
///
/// gTransp (Just l) t u phi a
///  | flag = case (0 `freeIn` t, 0 `freeIn` us) of (False,False) -> a; _ -> doGTransp l t u phi a
///  | otherwise = doGTransp l t u phi a
/// ```
///
/// `gTransp Nothing t sys phi a` at a type that is not a function type: `Ξ`
/// is empty, so `b' = t`, `axi = a` and `usxi = us`; at `Type l` it is
/// `gTransp (Just l)`, at any other sort `noTranspSort` (`a` when neither the
/// type nor the system mentions the line, else `noTranspError`).
///
/// `tel` is in Γ, i; `sys`'s faces and `phi` and `args` in Γ.
pub(crate) fn transp_sys_tel_flag(
    tc: &mut Tc<'_>,
    flag: bool,
    tel: &Telescope,
    sys: &[TelSys],
    phi: TermId,
    args: &[TermId],
) -> TCM<Option<Vec<TermId>>> {
    let n = tel.len();
    if args.len() != n || sys.iter().any(|s| s.comps.len() != n) {
        return crate::monad::base::impossible();
    }
    let mut fills: Vec<TermId> = Vec::with_capacity(n);
    let mut out = Vec::with_capacity(n);
    for (k, e) in tel.entries.iter().enumerate() {
        // `lazyAbsApp delta bf`, for every earlier field at once.
        let rev: Vec<TermId> = fills.iter().rev().copied().collect();
        let rho = S::parallel_s(&mut tc.st.terms, &rev);
        let dk = S::apply_subst_dom(&mut tc.st.terms, Tier::Scratch, rho, e.dom);
        let dd = tc.st.terms.dom(dk).clone();
        let Some(s) = dd.sort else {
            return refuse("transpSysTel': a field without a sort");
        };
        let ty = dd.value;
        let ak = args[k];
        let lsort: Option<TermId> = match field_sort(tc, s)? {
            Sort::Univ(Univ::UType, l) => Some(tc.st.terms.level_term(Tier::Scratch, l)),
            Sort::Univ(Univ::USSet, _)
            | Sort::Inf(Univ::UType | Univ::USSet, _)
            | Sort::IntervalUniv
            | Sort::LevelUniv
            | Sort::LockUniv
            | Sort::SizeUniv => None,
            _ => return Ok(None),
        };
        let comps: Vec<(TermId, TermId)> = sys.iter().map(|s| (s.psi, s.comps[k])).collect();
        // `b`, in Γ.
        let Some(b) = g_transp_any(tc, flag, lsort, ty, &comps, phi, ak)? else {
            return Ok(None);
        };
        // `bf`, in Γ, i: the line at `i ∧ j`, `~ i ∨ φ`.
        let bf = {
            let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
            let v1 = tc.st.terms.var(Tier::Scratch, 1, &[]);
            let ij = crate::primitive::cubical::base::imin(tc, v1, v0)?;
            let r2 = S::raise_s(&mut tc.st.terms, 2);
            let sig = S::cons_s(&mut tc.st.terms, ij, r2);
            let l_ij = lsort.map(|l| S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, l));
            let t_ij = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sig, ty);
            let ni = crate::primitive::cubical::base::ineg(tc, v0)?;
            let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi);
            let r = crate::primitive::cubical::base::imax(tc, ni, phi1)?;
            let a1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, ak);
            // The system is passed unchanged (its lines are read at `bf`'s
            // own binder), raised past `i`: under its own binder `j` that
            // is `liftS 1 (raiseS 1)`.
            let up = S::raise_s(&mut tc.st.terms, 1);
            let lift = S::lift_s(&mut tc.st.terms, 1, up);
            let comps1: Vec<(TermId, TermId)> = comps
                .iter()
                .map(|(p, u)| {
                    (
                        S::raise(&mut tc.st.terms, Tier::Scratch, 1, *p),
                        S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, lift, *u),
                    )
                })
                .collect();
            match g_transp_any(tc, flag, l_ij, t_ij, &comps1, r, a1)? {
                Some(t) => t,
                None => return Ok(None),
            }
        };
        fills.push(bf);
        out.push(b);
    }
    Ok(Some(out))
}

/// `gTransp l t u phi a`, both arms, with the line's level and type and the
/// system's components given as bodies over the line (`ty`, `l`, each
/// component in Γ, j; `phi`, `a` and the faces in Γ).  `None` is
/// `noTranspError`.
fn g_transp_any(
    tc: &mut Tc<'_>,
    flag: bool,
    l: Option<TermId>,
    ty: TermId,
    sys: &[(TermId, TermId)],
    phi: TermId,
    a: TermId,
) -> TCM<Option<TermId>> {
    let lam_j = |tc: &mut Tc<'_>, body: TermId| lam(tc, "i", body);
    let line_free = |tc: &mut Tc<'_>, ty: TermId, sys: &[(TermId, TermId)]| {
        (
            crate::free::free_in(&mut tc.st.terms, 0, &ty),
            sys.iter().any(|(_, u)| crate::free::free_in(&mut tc.st.terms, 0, u)),
        )
    };
    match l {
        Some(l) => {
            if flag {
                // `(False, False) -> a`.
                if line_free(tc, ty, sys) == (false, false) {
                    return Ok(Some(a));
                }
            }
            let lfam = lam_j(tc, l);
            let tfam = lam_j(tc, ty);
            let ufams: Vec<(TermId, TermId)> =
                sys.iter().map(|(p, u)| (*p, lam_j(tc, *u))).collect();
            Ok(Some(g_transp(tc, lfam, tfam, &ufams, phi, a)?))
        }
        None => {
            // `TelV xi _ <- telView (t `bapp` i)`.
            let w = crate::reduce::whnf(tc, ty)?;
            if matches!(tc.st.terms.view(*w.value()), Term::Pi(..)) {
                return refuse(
                    "transpSysTel' at a function type outside Type _ \
                     (Primitive/Cubical.hs gTransp Nothing with a non-empty Ξ)",
                );
            }
            // Ξ empty: `b' = t`, `axi = a`, `usxi = us`; `s <- reduce (getSort b')`
            // is the field's sort, already known not to be `Type l` (a
            // `Type l` field takes `Just l` in `go`).  `noTranspSort`.
            if line_free(tc, ty, sys) != (false, false) {
                return Ok(None);
            }
            Ok(Some(a))
        }
    }
}

/// `transpSysTel' False` (`Primitive/Cubical.hs:855`), for fields in
/// `Type l` (and, with no system, the interval itself, which transports to
/// itself: `IntervalUniv -> pure Nothing`, `gTransp Nothing` at a type that
/// does not mention `i` is `axi`):
///
/// ```haskell
/// go (ExtendTel t delta) (u:us) phi (a:args) = do
///   … Univ UType l -> l = lam_i (Level l)
///   b  <- gTransp l (Abs "i" t) u phi a
///   bf <- bind "i" $ \ i -> gTransp (λ j → l (i ∧ j)) (λ j → t[i ∧ j]) u (~ i ∨ phi) a
///   (:) (b <$ a) <$> go (lazyAbsApp delta bf) us phi args
/// ```
///
/// `tel` is in Γ, i; `sys`'s faces and `phi` and `args` in Γ.  Note that
/// `bf` passes the system `u` unchanged, as upstream does: its lines are
/// read at `bf`'s own binder, not at `i ∧ j`.
pub(crate) fn transp_sys_tel(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    sys: &[TelSys],
    phi: TermId,
    args: &[TermId],
) -> TCM<Vec<TermId>> {
    match transp_sys_tel_flag(tc, false, tel, sys, phi, args)? {
        Some(out) => Ok(out),
        None => refuse(
            "transpTel at a field that cannot be transported \
             (Primitive/Cubical.hs:842 noTranspError)",
        ),
    }
}

/// `doGTransp` (`gTransp (Just l)` with `flag = False`):
///
/// ```haskell
/// doGTransp l t us phi a
///   | null us   = pure tTransp <#> l <@> (Lam … t) <@> phi <@> a
///   | otherwise = pure tComp <#> l <@> (Lam … t) <#> face <@> uphi <@> a
///   where face = foldr (\ x y -> pure imax <@> x <@> y) (pure iz) (phi : map fst us)
///         uphi = lam "i" $ \ i -> ilam "o" $ \ o -> do
///           let sys' = (phi , a) : map (second (`bapp` i)) us
///               sys  = map (second $ ilam "o" . const) sys'
///           combine (l <@> i) (unEl <$> bapp t i) __IMPOSSIBLE__ sys <..> o
/// ```
///
/// `lfam`, `tfam` and every `ufam` are lambdas over the line; all terms are
/// in the same context.
fn g_transp(
    tc: &mut Tc<'_>,
    lfam: TermId,
    tfam: TermId,
    sys: &[(TermId, TermId)],
    phi: TermId,
    a: TermId,
) -> TCM<TermId> {
    if sys.is_empty() {
        let t_trans = get_primitive_term_(tc, PrimitiveId::PrimTrans)?;
        let mut b = Build::new(tc);
        let t = b.happ(t_trans, lfam);
        let t = b.app(t, tfam);
        let t = b.app(t, phi);
        return Ok(b.app(t, a));
    }
    let Some(_) = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimComp) else {
        return refuse("transpSysTel' with a system and no primComp (getTerm \"transpSys\" builtinComp)");
    };
    let t_comp = get_primitive_term_(tc, PrimitiveId::PrimComp)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let mut b = Build::new(tc);
    let mut face = iz;
    for (psi, _) in sys.iter().rev() {
        face = b.imax(*psi, face)?;
    }
    face = b.imax(phi, face)?;
    let (l_o, t_o, phi_o, a_o) = (b.open(lfam), b.open(tfam), b.open(phi), b.open(a));
    let sys_o: Vec<_> = sys.iter().map(|(p, u)| (b.open(*p), b.open(*u))).collect();
    let uphi = b.lam("i", |b, i| {
        b.ilam("o", |b, o| {
            let iv = b.var(i);
            let lv = b.get(l_o);
            let li = b.app(lv, iv);
            let tv = b.get(t_o);
            let ti = b.app(tv, iv);
            let mut elems = Vec::with_capacity(sys_o.len() + 1);
            let pv = b.get(phi_o);
            let ea = b.ilam("o", |b, _| Ok(b.get(a_o)))?;
            elems.push((pv, ea));
            for (p_o, u_o) in &sys_o {
                let pv = b.get(*p_o);
                let eu = b.ilam("o", |b, _| {
                    let uv = b.get(*u_o);
                    let iv = b.var(i);
                    Ok(b.app(uv, iv))
                })?;
                elems.push((pv, eu));
            }
            let c = combine_tel(b, li, ti, &elems)?;
            let ov = b.var(o);
            Ok(b.iapp(c, ov))
        })
    })?;
    let t = b.happ(t_comp, lfam);
    let t = b.app(t, tfam);
    let t = b.happ(t, face);
    let t = b.app(t, uphi);
    Ok(b.app(t, a))
}

/// `transpSysTel'`'s `combine`:
///
/// ```haskell
/// combine l ty d [(psi,u)] = u
/// combine l ty d ((psi,u):xs)
///   = pure tPOr <#> l <@> psi <@> (foldr (\ x y -> pure imax <@> x <@> y) (pure iz) (map fst xs))
///               <#> ilam "o" (\ _ -> ty) <@> u <@> (combine l ty d xs)
/// ```
fn combine_tel(
    b: &mut Build<'_, '_>,
    l: TermId,
    ty: TermId,
    xs: &[(TermId, TermId)],
) -> TCM<TermId> {
    let Some(&(_, last)) = xs.last() else {
        return crate::monad::base::impossible();
    };
    let t_por = get_primitive_term_(b.tc, PrimitiveId::PrimPOr)?;
    let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
    let ty_o = b.open(ty);
    let mut acc = last;
    for idx in (0..xs.len() - 1).rev() {
        let mut rest = iz;
        for (p, _) in xs[idx + 1..].iter().rev() {
            rest = b.imax(*p, rest)?;
        }
        let (psi, u) = xs[idx];
        let tyl = b.ilam("o", |b, _| Ok(b.get(ty_o)))?;
        let t = b.happ(t_por, l);
        let t = b.app(t, psi);
        let t = b.app(t, rest);
        let t = b.happ(t, tyl);
        let t = b.app(t, u);
        acc = b.app(t, acc);
    }
    Ok(acc)
}

/* -------------------------------------------------------------------------- */
/* transpPathPTel', transpPathTel', trFillPathTel'                            */
/* -------------------------------------------------------------------------- */

/// `transpPathPTel' theTel x y phi p` (`Primitive/Cubical.hs:1095`):
///
/// ```haskell
/// qs <- bind "j" $ \ j -> do
///   theTel <- absApp <$> theTel <*> j
///   faces  <- sequence [neg j, j]
///   us     <- forM [x,y] $ \ z -> bind "i" $ \ i -> forM z (<@> i)
///   transpSysTel' False theTel (zip faces us) phi (p <@> j)
/// ```
///
/// `the_tel` is in Γ, j, i; `x`, `y` (lines, as bodies) in Γ, i; `phi` in Γ;
/// `p0` (`p <@> j`) in Γ, j.  The result's components are in Γ, j.
pub(crate) fn transp_path_p_tel(
    tc: &mut Tc<'_>,
    the_tel: &Telescope,
    x: &[TermId],
    y: &[TermId],
    phi: TermId,
    p0: &[TermId],
) -> TCM<Vec<TermId>> {
    let jv = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let nj = crate::primitive::cubical::base::ineg(tc, jv)?;
    let r1 = S::raise_s(&mut tc.st.terms, 1);
    let lift = S::lift_s(&mut tc.st.terms, 1, r1);
    let xs = subst_all(tc, lift, x);
    let ys = subst_all(tc, lift, y);
    let sys = [TelSys { psi: nj, comps: xs }, TelSys { psi: jv, comps: ys }];
    let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi);
    transp_sys_tel(tc, the_tel, &sys, phi1, p0)
}

/// `transpPathTel'` (`Primitive/Cubical.hs:1121`): `transpPathPTel'` with a
/// telescope that does not depend on `j`.  `tel` is in Γ, i.
pub(crate) fn transp_path_tel(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    x: &[TermId],
    y: &[TermId],
    phi: TermId,
    p0: &[TermId],
) -> TCM<Vec<TermId>> {
    let r1 = S::raise_s(&mut tc.st.terms, 1);
    let lift = S::lift_s(&mut tc.st.terms, 1, r1);
    let the_tel = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, lift, tel);
    transp_path_p_tel(tc, &the_tel, x, y, phi, p0)
}

/// `trFillPathTel' tel x y phi p r` (`Primitive/Cubical.hs:1147`):
///
/// ```haskell
/// let max i j = cl primIMin <@> i <@> j     -- sic
/// let min i j = cl primIMin <@> i <@> j
/// x' <- lamTel $ bind "i" $ \ i -> forM x (<@> (min r i))
/// y' <- lamTel $ bind "i" $ \ i -> forM y (<@> (min r i))
/// transpPathTel' (bind "i" $ \ i -> absApp <$> tel <*> min r i) x' y' (max phi (neg r)) p
/// ```
///
/// Upstream's local `max` is `primIMin`, so the face is `phi ∧ ~ r`; ported
/// as written.  `tel`, `x`, `y` in Γ, i; `phi`, `r` in Γ; `p0` in Γ, j.
pub(crate) fn tr_fill_path_tel(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    x: &[TermId],
    y: &[TermId],
    phi: TermId,
    p0: &[TermId],
    r: TermId,
) -> TCM<Vec<TermId>> {
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let r1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, r);
    let ri = crate::primitive::cubical::base::imin(tc, r1, v0)?;
    let up = S::raise_s(&mut tc.st.terms, 1);
    let sig = S::cons_s(&mut tc.st.terms, ri, up);
    let tel1 = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sig, tel);
    let x1 = subst_all(tc, sig, x);
    let y1 = subst_all(tc, sig, y);
    let nr = crate::primitive::cubical::base::ineg(tc, r)?;
    let face = crate::primitive::cubical::base::imin(tc, phi, nr)?;
    transp_path_tel(tc, &tel1, &x1, &y1, face, p0)
}

/// `trFillPathPTel' tel x y phi p r` (`Primitive/Cubical.hs:1167`):
///
/// ```haskell
/// let max i j = cl primIMin <@> i <@> j     -- sic
/// let min i j = cl primIMin <@> i <@> j
/// x' <- lamTel $ bind "i" $ \ i -> forM x (<@> (min r i))
/// y' <- lamTel $ bind "i" $ \ i -> forM y (<@> (min r i))
/// transpPathPTel' (bind "j" $ \ j -> bind "i" $ \ i -> absApp <$> (absApp <$> tel <*> j) <*> min r i)
///                 x' y' (max phi (neg r)) p
/// ```
///
/// As [`tr_fill_path_tel`], over a telescope that depends on `j`: `tel` in
/// Γ, j, i; `x`, `y` in Γ, i; `phi`, `r` in Γ; `p0` in Γ, j.  The result's
/// components are in Γ, j.
pub(crate) fn tr_fill_path_p_tel(
    tc: &mut Tc<'_>,
    tel: &Telescope,
    x: &[TermId],
    y: &[TermId],
    phi: TermId,
    p0: &[TermId],
    r: TermId,
) -> TCM<Vec<TermId>> {
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let up = S::raise_s(&mut tc.st.terms, 1);
    // Γ, i: i := r ∧ i.
    let r1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, r);
    let ri = crate::primitive::cubical::base::imin(tc, r1, v0)?;
    let sig = S::cons_s(&mut tc.st.terms, ri, up);
    let x1 = subst_all(tc, sig, x);
    let y1 = subst_all(tc, sig, y);
    // Γ, j, i: i := r ∧ i.
    let r2 = S::raise(&mut tc.st.terms, Tier::Scratch, 2, r);
    let ri2 = crate::primitive::cubical::base::imin(tc, r2, v0)?;
    let sig2 = S::cons_s(&mut tc.st.terms, ri2, up);
    let tel1 = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, sig2, tel);
    let nr = crate::primitive::cubical::base::ineg(tc, r)?;
    let face = crate::primitive::cubical::base::imin(tc, phi, nr)?;
    transp_path_p_tel(tc, &tel1, &x1, &y1, face, p0)
}

/* -------------------------------------------------------------------------- */
/* trD's clauses                                                              */
/* -------------------------------------------------------------------------- */

/// [`indexed_con_base`]'s result, with what the boundary correction of a
/// path constructor reads again (`bline`, `Rules/Data.hs:1234`).
pub(crate) struct IxCon {
    /// `trX (δ i1) (λ i → q (~ i)) phi cas1`, in Γ.
    pub base: TermId,
    /// `theTel`, in Γ, j, i.
    the_tel: Telescope,
    /// `theLeft`, `theRight`: the lines' bodies, in Γ, i.
    the_left: Vec<TermId>,
    the_right: Vec<TermId>,
    /// `transpPathPTel' theTel x theRight phi theLeft`, in Γ, j.
    q: Vec<TermId>,
    /// `δ i1`, in Γ.
    delta1: Vec<TermId>,
}

/// `q2_f = bind "i" $ \ i -> trFillPathPTel' theTel x theRight phi theLeft i`
/// (`Rules/Data.hs:1243`): the components in Γ, r, j (`r` the fill's
/// argument, `j` the path variable).  `as_` is the family's arguments in
/// Γ, i.
pub(crate) fn indexed_con_fill(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    ix: &IxData,
    as_: &[TermId],
    con: &IxCon,
) -> TCM<Vec<TermId>> {
    let n_pars = ix.par_infos.len();
    let x = &as_[n_pars..];
    let r1 = S::raise_s(&mut tc.st.terms, 1);
    let lift1 = S::lift_s(&mut tc.st.terms, 1, r1);
    let lift2 = S::lift_s(&mut tc.st.terms, 2, r1);
    let tel = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, lift2, &con.the_tel);
    let x1 = subst_all(tc, lift1, x);
    let right = subst_all(tc, lift1, &con.the_right);
    let left = subst_all(tc, lift1, &con.the_left);
    let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, a.phi);
    let r = tc.st.terms.var(Tier::Scratch, 0, &[]);
    tr_fill_path_p_tel(tc, &tel, &x1, &right, phi1, &left, r)
}

/// `bline`'s element at an indexed higher inductive type
/// (`Rules/Data.hs:1246-1263`), under `ilam "o"`, with `r` for `bline`'s
/// argument and `vo` for `v0 <..> o`:
///
/// ```haskell
/// squeezedv0 = ilam "o" $ \ o -> do
///   let delta_f = for delta $ \ p -> lam "j" $ \ j -> p <@> (j `max` i)
///   x_f <- (mapM open =<<) $ lamTel $ bind "j" $ \ j -> (absApp <$> q2_f <*> j) `appTel` i
///   trD `applyN` delta_f `applyN` x_f `applyN` [phi `max` i, v0 <..> o]
/// caseMaybe mtrX squeezedv0 $ \ trX -> ilam "o" $ \ o -> do
///   q2 <- transpPathPTel' theTel x theRight phi theLeft
///   let args = hidden (delta <@> io) ++ [λ j → q' (neg j `min` i) | q' <- q2]
///   (apply (Def trX []) <$> args) <@> (neg i `max` phi) <@> (squeezedv0 <..> o)
/// ```
///
/// `as_` is the family's arguments in Γ, i; `fill` is [`indexed_con_fill`]'s;
/// the builder's depth 0 is Γ.
#[allow(clippy::too_many_arguments)]
pub(crate) fn indexed_squeeze(
    b: &mut Build<'_, '_>,
    a: &KanArgs,
    ix: &IxData,
    as_: &[TermId],
    con: &IxCon,
    fill: &[TermId],
    r: TermId,
    vo: TermId,
) -> TCM<TermId> {
    let n_pars = ix.par_infos.len();
    let delta = &as_[..n_pars];
    let d0 = b.depth();
    let (r_o, vo_o) = (b.open(r), b.open(vo));
    // Γ's own terms, at the current depth.
    let l_here = S::raise(&mut b.tc.st.terms, Tier::Scratch, d0, a.l);
    let phi_here = S::raise(&mut b.tc.st.terms, Tier::Scratch, d0, a.phi);
    let (l_o, phi_o) = (b.open(l_here), b.open(phi_here));
    // `trD delta_f x_f (phi ∨ i) (v0 <..> o)`.
    let lf = b.lam("j", |b, j| {
        let (jv, rv) = (b.var(j), b.get(r_o));
        let x = b.imax(jv, rv)?;
        let lv = b.get(l_o);
        Ok(b.app(lv, x))
    })?;
    let af = b.lam("j", |b, j| {
        let (jv, rv) = (b.var(j), b.get(r_o));
        let jr = b.imax(jv, rv)?;
        let mut es = Vec::with_capacity(delta.len() + fill.len());
        for (p, info) in delta.iter().zip(&ix.par_infos) {
            let v = inst(b, *p, &[jr]);
            es.push(Elim::Apply(*info, v));
        }
        for (fk, info) in fill.iter().zip(&ix.ix_infos) {
            // The path variable is `i`, the fill's argument `j`.
            let v = inst(b, *fk, &[rv, jv]);
            es.push(Elim::Apply(*info, v));
        }
        Ok(b.tc.st.terms.def(Tier::Scratch, ix.dname, &es))
    })?;
    let (pv, rv) = (b.get(phi_o), b.get(r_o));
    let pr = b.imax(pv, rv)?;
    let vov = b.get(vo_o);
    let squeezed = tr_d(b, lf, af, pr, vov)?;
    // `trX (δ i1) (λ j → q' (~ j ∧ i)) (~ i ∨ phi) squeezed`.
    let info = default_info(b.tc);
    let mut es = Vec::with_capacity(n_pars + fill.len() + 2);
    for (p, pi) in con.delta1.iter().zip(&ix.par_infos) {
        let h = hidden_info(b.tc, *pi);
        let v = S::raise(&mut b.tc.st.terms, Tier::Scratch, d0, *p);
        es.push(Elim::Apply(h, v));
    }
    for (qk, xi) in con.q.iter().zip(&ix.ix_infos) {
        let line = b.lam("j", |b, j| {
            let (jv, rv) = (b.var(j), b.get(r_o));
            let nj = b.ineg(jv)?;
            let at = b.imin(nj, rv)?;
            Ok(inst(b, *qk, &[at]))
        })?;
        es.push(Elim::Apply(*xi, line));
    }
    let (pv, rv) = (b.get(phi_o), b.get(r_o));
    let nr = b.ineg(rv)?;
    let face = b.imax(nr, pv)?;
    es.push(Elim::Apply(info, face));
    es.push(Elim::Apply(info, squeezed));
    Ok(b.tc.st.terms.def(Tier::Scratch, ix.trx, &es))
}

/// The constructor clause's `base` for an indexed family
/// (`defineConClause`, `Rules/Data.hs:1215`):
///
/// ```haskell
/// base | Just trX <- mtrX = do
///   let theTel   = bind "j" $ \ j -> bind "i" $ \ i -> applyN xTel (map (<@> max i j) delta)
///   let theLeft  = lamTel $ bind "i" $ \ i -> con_ixs `applyN` (map (<@> i) delta ++ as01 i)
///   let theRight = lamTel $ bind "i" $ \ i -> con_ixs `applyN` (map (<@> pure io) delta ++ as1)
///   trx' <- transpPathPTel' theTel x theRight phi theLeft
///   (apply (Def trX []) <$> (hidden (delta <@> io) ++ [λ i → q' <@> neg i | q' <- trx'])) <@> phi <@> cas1
/// ```
///
/// `as_` is the family's arguments in Γ, i (parameters, then indices);
/// `sigma1` is Γ ⊢ (δ i1, as1) : Δ.aTel; `as01` the fields' filler in Γ, i.
#[allow(clippy::too_many_arguments)]
pub(crate) fn indexed_con_base(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    ix: &IxData,
    as_: &[TermId],
    cf: &ConFields,
    sigma1: crate::syntax_internal::SubstId,
    as01: &[TermId],
    cas1: TermId,
) -> TCM<IxCon> {
    let n_pars = ix.par_infos.len();
    let nx = ix.ix_infos.len();
    if as_.len() != n_pars + nx {
        return crate::monad::base::impossible();
    }
    let delta = &as_[..n_pars];
    let x = &as_[n_pars..];
    // `Def _ es <- unEl <$> reduce ty; con_ixs = drop npars es`.
    let tgt = cf.target.term;
    let con_ixs: Vec<TermId> = match tc.st.terms.view(tgt) {
        Term::Def(q, _) if q == ix.dname => {
            let es: Vec<Elim> = tc.st.terms.spine(tgt).to_vec();
            let Some(all) = crate::primitive::cubical::kan::all_apply(&es) else {
                return refuse("transp at an indexed family whose constructor target is projected");
            };
            if all.len() != n_pars + nx {
                return refuse("transp at an indexed family whose constructor target is not fully applied");
            }
            all[n_pars..].to_vec()
        }
        _ => {
            return refuse("transp at an indexed family whose constructor target is not the family")
        }
    };
    // σ_i : Γ, i ⊢ (δ i, as01 i) : Δ.aTel.
    let mut si: Vec<TermId> = as01.iter().rev().copied().collect();
    si.extend(delta.iter().rev().copied());
    let sigma_i = S::parallel_s(&mut tc.st.terms, &si);
    let the_left = subst_all(tc, sigma_i, &con_ixs);
    let right0 = subst_all(tc, sigma1, &con_ixs);
    let the_right = raise_all(tc, 1, &right0);
    // `theTel`, in Γ, j, i: X[δ (i ∨ j)].
    let the_tel = {
        let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let v1 = tc.st.terms.var(Tier::Scratch, 1, &[]);
        let ij = crate::primitive::cubical::base::imax(tc, v0, v1)?;
        let r2 = S::raise_s(&mut tc.st.terms, 2);
        let sig = S::cons_s(&mut tc.st.terms, ij, r2);
        let dji: Vec<TermId> = subst_all(tc, sig, delta);
        let rev: Vec<TermId> = dji.iter().rev().copied().collect();
        let rho = S::parallel_s(&mut tc.st.terms, &rev);
        S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &ix.ixs)
    };
    let q = transp_path_p_tel(tc, &the_tel, x, &the_right, a.phi, &the_left)?;
    // `trX (δ i1) (λ i → q' (~ i)) phi cas1`.
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let sub_i1 = S::cons_s(&mut tc.st.terms, io, S::id_s());
    let delta1 = subst_all(tc, sub_i1, delta);
    let info = default_info(tc);
    let mut es = Vec::with_capacity(n_pars + nx + 2);
    for (p, pi) in delta1.iter().zip(&ix.par_infos) {
        let h = hidden_info(tc, *pi);
        es.push(Elim::Apply(h, *p));
    }
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let nv0 = crate::primitive::cubical::base::ineg(tc, v0)?;
    let up = S::raise_s(&mut tc.st.terms, 1);
    let flip = S::cons_s(&mut tc.st.terms, nv0, up);
    for (qk, xi) in q.iter().zip(&ix.ix_infos) {
        let body = S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, flip, *qk);
        let line = lam(tc, "i", body);
        es.push(Elim::Apply(*xi, line));
    }
    es.push(Elim::Apply(info, a.phi));
    es.push(Elim::Apply(info, cas1));
    let base = tc.st.terms.def(Tier::Scratch, ix.trx, &es);
    Ok(IxCon {
        base,
        the_tel,
        the_left,
        the_right,
        q,
        delta1,
    })
}

/// `c_trX` (`Rules/Data.hs:1052`):
///
/// ```haskell
/// -- trD δ x φ (trX x' φ' t) ↦ rhsTrX
/// telXdeltai = bind "i" $ \ i -> applyN xTel (map (<@> i) delta)
/// reflx1 = for x  $ \ q  -> lam "i" $ \ _ -> q <@> pure io
/// symx'  = for x' $ \ q' -> lam "i" $ \ i -> q' <@> neg i
/// x_tr  <- transpPathTel' telXdeltai symx' reflx1 phi' x
/// baseTrX = trD delta x_tr (phi `min` phi') t
/// sideTrX = lam "j" $ \ j -> ilam "o" $ \ _ ->
///   trX (δ i1) x_tr_f (phi' `max` neg j) trD_f
///   where trD_f  = trD (λ i → δ (i ∧ ~ j)) (λ i → x_tr (i ∧ ~ j)) ((phi `min` phi') `max` j) t
///         x_tr_f = λ i → trFillPathTel' telXdeltai symx' reflx1 phi' x (neg i) <@> j
/// hcomp rhsTy [(phi,sideTrX),(phi',lam "i" $ \ _ -> ilam "o" $ \ _ -> baseTrX)] baseTrX
/// ```
///
/// `as_` is the family's arguments in Γ, i; `xs` the base's `trX` arguments
/// (hidden parameters at i0, index lines, φ', t), in Γ.
pub(crate) fn transp_over_trx(
    tc: &mut Tc<'_>,
    a: &KanArgs,
    ix: &IxData,
    as_: &[TermId],
    xs: &[TermId],
) -> TCM<TermId> {
    let n_pars = ix.par_infos.len();
    let nx = ix.ix_infos.len();
    if as_.len() != n_pars + nx || xs.len() != n_pars + nx + 2 {
        return crate::monad::base::impossible();
    }
    let delta = &as_[..n_pars];
    let x = &as_[n_pars..];
    let xprime = &xs[n_pars..n_pars + nx];
    let phi_p = xs[n_pars + nx];
    let t = xs[n_pars + nx + 1];
    let io = get_builtin_(tc.st, BuiltinId::BuiltinIOne)?;
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let info = default_info(tc);

    // `telXdeltai`, in Γ, i.
    let rev: Vec<TermId> = delta.iter().rev().copied().collect();
    let rho = S::parallel_s(&mut tc.st.terms, &rev);
    let tel_xdi = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &ix.ixs);
    // `symx'`, `reflx1`, in Γ, i.
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let nv0 = crate::primitive::cubical::base::ineg(tc, v0)?;
    let mut symx = Vec::with_capacity(nx);
    for q in xprime {
        let q1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, *q);
        symx.push(S::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            q1,
            &[Elim::Apply(info, nv0)],
        ));
    }
    let sub_i1 = S::cons_s(&mut tc.st.terms, io, S::id_s());
    let x1 = subst_all(tc, sub_i1, x);
    let reflx1 = raise_all(tc, 1, &x1);
    // `x_tr`, in Γ, j.
    let x_tr = transp_path_tel(tc, &tel_xdi, &symx, &reflx1, phi_p, x)?;
    // `trFillPathTel' … (neg i)`, in Γ, i0, j'.
    let fill = {
        let r1 = S::raise_s(&mut tc.st.terms, 1);
        let lift = S::lift_s(&mut tc.st.terms, 1, r1);
        let tel1 = S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, lift, &tel_xdi);
        let symx1 = subst_all(tc, lift, &symx);
        let refl1 = subst_all(tc, lift, &reflx1);
        let p01 = subst_all(tc, lift, x);
        let phi1 = S::raise(&mut tc.st.terms, Tier::Scratch, 1, phi_p);
        let r = crate::primitive::cubical::base::ineg(tc, v0)?;
        tr_fill_path_tel(tc, &tel1, &symx1, &refl1, phi1, &p01, r)?
    };
    let delta1 = subst_all(tc, sub_i1, delta);
    let hinfos: Vec<ArgInfoId> = ix.par_infos.iter().map(|i| hidden_info(tc, *i)).collect();

    let t_hcomp = get_primitive_term_(tc, PrimitiveId::PrimHComp)?;
    let mut b = Build::new(tc);
    let (l_o, phi_o, phip_o, t_o) = (b.open(a.l), b.open(a.phi), b.open(phi_p), b.open(t));
    let delta1_o: Vec<_> = delta1.iter().map(|d| b.open(*d)).collect();
    let l1 = b.app(a.l, io);
    let ty1 = b.app(a.ba, io);
    let (l1_o, ty1_o) = (b.open(l1), b.open(ty1));
    let pp = b.imin(a.phi, phi_p)?;
    let pp_o = b.open(pp);
    // `baseTrX = trD delta x_tr (phi ∧ phi') t`.
    let base_fam = b.lam("i", |b, i| {
        let iv = b.var(i);
        Ok(fam_at(b, ix, delta, &x_tr, iv))
    })?;
    let base = tr_d(&mut b, a.l, base_fam, pp, t)?;
    let base_o = b.open(base);
    let phi_iz = b.imax(phi_p, iz)?;
    let face = b.imax(a.phi, phi_iz)?;
    let sys = b.lam("i'", |b, jl| {
        let side = b.ilam("o", |b, _o| {
            let jv = b.var(jl);
            let nj = b.ineg(jv)?;
            let nj_o = b.open(nj);
            // `trD_f`.
            let lf = b.lam("i", |b, i| {
                let iv = b.var(i);
                let njv = b.get(nj_o);
                let r = b.imin(iv, njv)?;
                let lv = b.get(l_o);
                Ok(b.app(lv, r))
            })?;
            let af = b.lam("i", |b, i| {
                let iv = b.var(i);
                let njv = b.get(nj_o);
                let r = b.imin(iv, njv)?;
                Ok(fam_at(b, ix, delta, &x_tr, r))
            })?;
            let ppv = b.get(pp_o);
            let jv = b.var(jl);
            let pr = b.imax(ppv, jv)?;
            let tv = b.get(t_o);
            let trdf = tr_d(b, lf, af, pr, tv)?;
            // `trX (δ i1) x_tr_f (phi' ∨ ~ j) trD_f`.
            let mut es = Vec::with_capacity(n_pars + nx + 2);
            for (d_o, h) in delta1_o.iter().zip(&hinfos) {
                let dv = b.get(*d_o);
                es.push(Elim::Apply(*h, dv));
            }
            for (fk, xi) in fill.iter().zip(&ix.ix_infos) {
                let line = b.lam("i", |b, i| {
                    let iv = b.var(i);
                    let jv = b.var(jl);
                    Ok(inst(b, *fk, &[jv, iv]))
                })?;
                es.push(Elim::Apply(*xi, line));
            }
            let ppv = b.get(phip_o);
            let njv = b.get(nj_o);
            let f2 = b.imax(ppv, njv)?;
            es.push(Elim::Apply(info, f2));
            es.push(Elim::Apply(info, trdf));
            Ok(b.tc.st.terms.def(Tier::Scratch, ix.trx, &es))
        })?;
        let s2 = b.ilam("o", |b, _| Ok(b.get(base_o)))?;
        let (l1v, ty1v) = (b.get(l1_o), b.get(ty1_o));
        let (pv, ppv) = (b.get(phi_o), b.get(phip_o));
        combine_sys(b, l1v, ty1v, &[(pv, side), (ppv, s2)])
    })?;
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, ty1);
    let t = b.happ(t, face);
    let t = b.app(t, sys);
    Ok(b.app(t, base))
}

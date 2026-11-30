//! `createMissingTrXTrXClause` (`Coverage/Cubical.hs:107`) and
//! `createMissingTrXHCompClause` (`:363`): two of the three clauses
//! `createMissingIndexedClauses` writes when a function splits a variable of
//! an indexed family under `--cubical-compatible` and the unifier built the
//! index equivalence for at least one constructor
//! (`crate::coverage::indexed`).  They define the function on a
//! `transpX-D` value whose argument is itself a `transpX-D` value or an
//! `hcomp`:
//!
//! ```text
//! f … (trX p φ (trX q ψ x0)) δ           = hcomp … (comp-along pat_rec … (f … x0 …))
//! f … (trX p φ (hcomp {ψ} u u0)) δ       = comp (λ j → T[pat_rec (~ j), δ_f (~ j)]) … (f … pat_rec i0 …)
//! ```
//!
//! Both are transcribed term for term from upstream's `NamesT` code.  The
//! `NamesT` binders become [`Build`] binders; the ones whose body calls
//! something that reads the context (`covFillTele`, `transpSysTel'`,
//! `toLType`) are also added to the type checker's context
//! ([`Build::bind_cx`]).
//!
//! # Deviation from the Haskell original
//!
//! * The boundary of the function on the interval variables the patterns
//!   before the split already bind (`old_sides`, `mkBndry`, upstream's
//!   `iApplyVars`) is not ported.  When there are such variables the clause
//!   is still computed, so that every failure upstream would raise is raised
//!   here (`covFillTele`'s `CannotGenerateTransportClause`, `hcomp`'s
//!   `CannotGenerateHCompClause`), and then dropped: the split tree has no
//!   branch for it and a call on such a value stays stuck where upstream
//!   reduces it -- an over-rejection, never a different reduct.
//! * `transpSys`'s `__DUMMY_LEVEL__` (its target is not in `Type l`) is
//!   not ported: a clause that would carry one refuses.  In `trX-trX` it
//!   cannot be built anyway, since the closing `hcomp` at the same target
//!   raises `CannotGenerateHCompClause` first.

use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::common::{Arg, LensRelevance as _, NamedArg};

use crate::monad::base::{Tc, TCErr, TCM, TypeError};
use crate::monad::builtin::{get_builtin_, get_primitive_term_};
use crate::primitive::build::{Build, Opened};
use crate::primitive::cubical::kan_ix::TelSys;
use crate::rules::lhs::unify::PatSubst;
use crate::substitute as S;
use crate::syntax_internal::{
    ArgInfoId, Clause, ClauseRecursive, DBPatVar, DeBruijnPattern, DomId, Elim, Pattern,
    PatternInfoId, QNameId, Sort, SortId, Telescope, Term, TermId, Tier, Type, Univ,
};

use super::split_clause::SplitClause;
use super::split_pattern::from_split_patterns;

fn refuse<T>(why: &'static str) -> TCM<T> {
    Err(TCErr::NotImplemented(why))
}

fn debug(what: &str) {
    if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
        eprintln!("LEFTINVDEBUG {what}");
    }
}

/* -------------------------------------------------------------------------- */
/* The split clause, cut at the split variable                                */
/* -------------------------------------------------------------------------- */

/// What both generators read off `old_sc`:
///
/// ```haskell
/// old_tel = scTel old_sc                 -- Γ1, (x : D η v), Δ
/// (gamma1x,delta') = splitTelescopeAt (size old_tel - blockingVarNo x) old_tel
/// (gamma1,ExtendTel dType' _) = splitTelescopeAt gamma1_size gamma1x
/// (params,xTel,dT) <- addContext gamma1 $ do
///   Just (d, ps, _is) <- getDatatypeArgs . unDom =<< reduce dType'
///   …
/// ```
struct Old {
    f: QNameId,
    trx: QNameId,
    old_ps: Vec<NamedArg<DeBruijnPattern>>,
    /// The target, `Dom Type`, in `old_tel`.
    old_t: DomId,
    old_ty: Type,
    gamma1: Telescope,
    /// Δ, in Γ1, x.
    delta: Telescope,
    n1: usize,
    nd: usize,
    /// `iApplyVars old_ps` is not empty: see the module header.
    has_sides: bool,
    /// `Def f (patternsToElims old_ps)`, in `old_tel`.
    f_old: TermId,
    dname: QNameId,
    /// The parameters `η`, in Γ1, with their `ArgInfo`s.
    params: Vec<(ArgInfoId, TermId)>,
    /// `xTel`: the index telescope at `η`, in Γ1.
    xtel: Telescope,
    nx: usize,
    /// `dataSort`, in the context of the parameters and the indices.
    dsort: SortId,
}

fn old_setup(tc: &mut Tc<'_>, trx: QNameId, f: QNameId, x: u32, old_sc: &SplitClause) -> TCM<Old> {
    let old_ps = from_split_patterns(&old_sc.pats);
    let Some(old_t) = old_sc.target else {
        // `fromMaybe __IMPOSSIBLE__ $ scTarget old_sc`.
        return refuse("a transpX-D clause for a split clause without a target");
    };
    let old_tel = old_sc.tel.clone();
    let n = old_tel.len();
    let Some(pos) = n.checked_sub(x as usize + 1) else {
        return crate::monad::base::impossible();
    };
    let gamma1 = Telescope {
        entries: old_tel.entries[..pos].to_vec(),
    };
    let xdom = old_tel.entries[pos].dom;
    let delta = Telescope {
        entries: old_tel.entries[pos + 1..].to_vec(),
    };
    let nd = delta.len();
    // `getDatatypeArgs . unDom =<< reduce dType'`.
    let xty = crate::rules::term::dom_type(tc, xdom);
    let (dname, args) = tc.add_context_tele(&gamma1, |tc| {
        let w = crate::reduce::whnf(tc, xty.term)?;
        let v = *w.value();
        let Term::Def(d, es) = tc.st.terms.view(v) else {
            return refuse("a transpX-D clause: the split variable's type is not a data type");
        };
        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
        let mut out = Vec::with_capacity(es.len());
        for e in &es {
            match e {
                Elim::Apply(i, u) => out.push((*i, *u)),
                _ => return refuse("a transpX-D clause: a data type applied to a projection"),
            }
        }
        Ok((d, out))
    })?;
    let Some(def) = tc.st.def_id(dname).and_then(|i| tc.st.definition(i)) else {
        return crate::monad::base::impossible();
    };
    let crate::monad::state::Defn::Datatype(dd) = &def.the_def else {
        return crate::monad::base::impossible();
    };
    let (n_pars, nx) = (dd.n_pars as usize, dd.n_ixs as usize);
    let dty = def.ty.get();
    if args.len() < n_pars {
        return refuse("a transpX-D clause: a data type applied to too few parameters");
    }
    let params: Vec<(ArgInfoId, TermId)> = args[..n_pars].to_vec();
    // `TelV tel _ <- telView dTy; xTel = tel `apply` ps`; `dataSort`.
    let (full, target) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n_pars + nx, dty);
    if full.len() != n_pars + nx {
        return refuse("a transpX-D clause: a data type whose type is not a telescope of its arity");
    }
    let Term::Sort(dsort) = tc.st.terms.view(target.term) else {
        return refuse("a transpX-D clause: a data type whose type does not end in a sort");
    };
    let par_terms: Vec<TermId> = params.iter().map(|(_, t)| *t).collect();
    let Some(xty_at) = crate::telescope::pi_apply(&mut tc.st.terms, Tier::Scratch, dty, &par_terms) else {
        return crate::monad::base::impossible();
    };
    let (xtel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, nx, xty_at);
    if xtel.len() != nx {
        return crate::monad::base::impossible();
    }
    let f_old = {
        let es = crate::rules::lhs::patterns_to_elims(tc, &old_ps)?;
        tc.st.terms.def(Tier::Scratch, f, &es)
    };
    let old_ty = crate::rules::term::dom_type(tc, old_t);
    let has_sides = crate::iapply_confluence::has_iapply_vars(&old_ps);
    Ok(Old {
        f,
        trx,
        old_ps,
        old_t,
        old_ty,
        gamma1,
        delta,
        n1: pos,
        nd,
        has_sides,
        f_old,
        dname,
        params,
        xtel,
        nx,
        dsort,
    })
}

/* -------------------------------------------------------------------------- */
/* Terms over Ξ                                                               */
/* -------------------------------------------------------------------------- */

/// The clause telescope Ξ is `Γ1, <the generator's own binders>, Δ[…]`; a
/// [`Build`] started in context Ξ is at depth 0 there.  `xi_extra` is
/// `|Ξ| - |Γ1|`, so a term of Γ1 is raised by `xi_extra + depth`.
struct Cx<'o> {
    o: &'o Old,
    xi_extra: u32,
    idom: DomId,
    /// Δ's variables, outermost first, opened at depth 0.
    d: Vec<Opened>,
    /// A `__DUMMY_LEVEL__` was used (see the module header).
    dummy_level: std::cell::Cell<bool>,
}

fn hidden_info(tc: &mut Tc<'_>, i: ArgInfoId) -> ArgInfoId {
    let mut ai = tc.st.terms.arg_info(i).clone();
    ai.hiding = agda_syntax::common::Hiding::Hidden;
    tc.st.terms.intern_arg_info(ai)
}

fn default_info(tc: &mut Tc<'_>) -> ArgInfoId {
    tc.st.terms.intern_arg_info(agda_syntax::common::default_arg_info())
}

fn interval_dom(tc: &mut Tc<'_>) -> TCM<DomId> {
    let it = crate::primitive::cubical::base::prim_interval_type(tc)?;
    Ok(crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), it))
}

/// `IsOne φ`, irrelevant, as the domain of an `o` binder in context.
fn is_one_dom(b: &mut Build<'_, '_>, phi: TermId) -> TCM<DomId> {
    let is_one = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOne)?;
    let t = b.app(is_one, phi);
    let ty = b.el_sset0(t);
    let mut ai = agda_syntax::common::default_arg_info();
    ai.set_relevance(agda_syntax::common::irrelevant());
    Ok(crate::rules::term::mk_dom(b.tc, &ai, ty))
}

fn raise_tele(tc: &mut Tc<'_>, k: u32, tel: &Telescope) -> Telescope {
    let rho = S::raise_s(&mut tc.st.terms, k);
    S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, tel)
}

impl Old {
    fn ix_infos(&self, tc: &Tc<'_>) -> Vec<ArgInfoId> {
        self.xtel.entries.iter().map(|e| tc.st.terms.dom(e.dom).info).collect()
    }

    /// `η`, raised by `k` out of Γ1.
    fn params_at(&self, tc: &mut Tc<'_>, k: u32) -> Vec<(ArgInfoId, TermId)> {
        self.params
            .iter()
            .map(|(i, t)| (*i, S::raise(&mut tc.st.terms, Tier::Scratch, k, *t)))
            .collect()
    }

    /// `dT g1 ixs = El (dataSort[η, ixs]) (D η ixs)`, η raised by `k`.
    fn data_ty(&self, tc: &mut Tc<'_>, k: u32, ixs: &[TermId]) -> Type {
        let pars = self.params_at(tc, k);
        let infos = self.ix_infos(tc);
        let mut es: Vec<Elim> = Vec::with_capacity(pars.len() + ixs.len());
        let mut vals: Vec<TermId> = Vec::with_capacity(pars.len() + ixs.len());
        for (i, t) in &pars {
            es.push(Elim::Apply(*i, *t));
            vals.push(*t);
        }
        for (i, t) in infos.iter().zip(ixs) {
            es.push(Elim::Apply(*i, *t));
            vals.push(*t);
        }
        vals.reverse();
        let rho = S::parallel_s(&mut tc.st.terms, &vals);
        let sort = S::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, self.dsort);
        let term = tc.st.terms.def(Tier::Scratch, self.dname, &es);
        Type { sort, term }
    }

    /// `trX g1 (phi : ps) [x0]` as a term, η raised by `k`: the parameters
    /// hidden (`setHiding Hidden . dotP`), the lines at the index
    /// telescope's `ArgInfo`s, `phi` and `x0` at `defaultArg`.
    fn trx_term(&self, tc: &mut Tc<'_>, k: u32, phi: TermId, ps: &[TermId], x0: TermId) -> TermId {
        let pars = self.params_at(tc, k);
        let infos = self.ix_infos(tc);
        let dflt = default_info(tc);
        let mut es: Vec<Elim> = Vec::with_capacity(pars.len() + ps.len() + 2);
        for (i, t) in pars {
            let h = hidden_info(tc, i);
            es.push(Elim::Apply(h, t));
        }
        for (i, t) in infos.iter().zip(ps) {
            es.push(Elim::Apply(*i, *t));
        }
        es.push(Elim::Apply(dflt, phi));
        es.push(Elim::Apply(dflt, x0));
        tc.st.terms.def(Tier::Scratch, self.trx, &es)
    }

    /// The parameter patterns of a `transpX-D` `DefP`, η raised by `k`.
    fn param_pats(&self, tc: &mut Tc<'_>, k: u32) -> Vec<NamedArg<DeBruijnPattern>> {
        let pars = self.params_at(tc, k);
        pars.into_iter()
            .map(|(i, t)| {
                let mut ai = tc.st.terms.arg_info(i).clone();
                ai.hiding = agda_syntax::common::Hiding::Hidden;
                Arg::new(ai, agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), t)))
            })
            .collect()
    }

    /// `delta `applyN` (g1 ++ [x])`: Δ with Γ1 raised by `k`.
    fn delta_at(&self, tc: &mut Tc<'_>, k: u32, x: TermId) -> Telescope {
        let up = S::raise_s(&mut tc.st.terms, k);
        let rho = S::cons_s(&mut tc.st.terms, x, up);
        S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &self.delta)
    }

    /// `[g1 ++ x : ds]` for the old telescope, Γ1 raised by `k`.
    fn old_inst(&self, tc: &mut Tc<'_>, k: u32, x: TermId, ds: &[TermId]) -> crate::syntax_internal::SubstId {
        let mut rho = S::raise_s(&mut tc.st.terms, k);
        rho = S::cons_s(&mut tc.st.terms, x, rho);
        for d in ds {
            rho = S::cons_s(&mut tc.st.terms, *d, rho);
        }
        rho
    }
}

impl Cx<'_> {
    fn shift(&self, b: &Build<'_, '_>) -> u32 {
        self.xi_extra + b.depth()
    }

    fn trx(&self, b: &mut Build<'_, '_>, phi: TermId, ps: &[TermId], x0: TermId) -> TermId {
        let k = self.shift(b);
        self.o.trx_term(b.tc, k, phi, ps, x0)
    }

    fn data_ty(&self, b: &mut Build<'_, '_>, ixs: &[TermId]) -> Type {
        let k = self.shift(b);
        self.o.data_ty(b.tc, k, ixs)
    }

    fn delta_at(&self, b: &mut Build<'_, '_>, x: TermId) -> Telescope {
        let k = self.shift(b);
        self.o.delta_at(b.tc, k, x)
    }

    fn ds(&self, b: &mut Build<'_, '_>) -> Vec<TermId> {
        self.d.iter().map(|o| b.get(*o)).collect()
    }

    /// `unDom (old_ty `applyN` (g1 ++ x : ds))`.
    fn old_ty_at(&self, b: &mut Build<'_, '_>, x: TermId, ds: &[TermId]) -> Type {
        let k = self.shift(b);
        let rho = self.o.old_inst(b.tc, k, x, ds);
        S::apply_subst_type(&mut b.tc.st.terms, Tier::Scratch, rho, self.o.old_ty)
    }

    /// `Def f (patternsToElims (old_ps `applyN` (g1 ++ x : ds)))`.
    fn f_at(&self, b: &mut Build<'_, '_>, x: TermId, ds: &[TermId]) -> TermId {
        let k = self.shift(b);
        let rho = self.o.old_inst(b.tc, k, x, ds);
        S::apply_subst_term(&mut b.tc.st.terms, Tier::Scratch, rho, self.o.f_old)
    }

    /// `covFillTele f tel face d j` (`Coverage/Cubical.hs:101`), `tel` in
    /// the current context and the line.
    fn cov_fill_tele(
        &self,
        b: &mut Build<'_, '_>,
        tel: &Telescope,
        face: TermId,
        ds: &[TermId],
        j: TermId,
    ) -> TCM<Vec<TermId>> {
        match crate::rules::lhs::left_inverse::tr_fill_tel_at(b.tc, false, tel, face, ds, j)? {
            Some(v) => Ok(v),
            None => crate::rules::type_error(b.tc, TypeError::CannotGenerateTransportClause(self.o.f)),
        }
    }

    /// `toLType` for `transpSys`: the level, or `__DUMMY_LEVEL__`.
    fn ltype_or_dummy(&self, b: &mut Build<'_, '_>, ty: Type) -> TCM<TermId> {
        match ltype(b.tc, ty)? {
            Some(l) => Ok(l),
            None => {
                self.dummy_level.set(true);
                Ok(b.tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("__DUMMY_LEVEL__"), &[]))
            }
        }
    }

    /// `transpSys ty sys phi u` (`Primitive/Cubical.hs:1294`), `ty` the
    /// body of the line (one binder deeper than `b`).
    ///
    /// ```haskell
    /// l_ty <- bind "i" $ \ i -> toLType (absApp ty i) …
    /// if null sys then pure tTransp <#> l <@> ty <@> phi <@> u else do
    /// let face = max phi (foldr max (pure iz) $ map fst $ sys)
    /// sys <- (open =<<) $ lam "i'" $ \ i -> do
    ///   let base = (phi, ilam "o" $ \ _ -> u)
    ///   combineSys l ty $ base : [(phi, u <@> i) | (phi,u) <- sys]
    /// pure tComp <#> l <@> ty <#> face <@> sys <@> u
    /// ```
    ///
    /// (`combineSys` is given the *lines* `l` and `ty`, as upstream.)
    fn transp_sys(
        &self,
        b: &mut Build<'_, '_>,
        ty: Type,
        sys: &[(TermId, TermId)],
        phi: TermId,
        u: TermId,
    ) -> TCM<TermId> {
        let (l_body, t_body) = {
            let r = b.bind_cx("i", self.idom, |b, _| {
                let l = self.ltype_or_dummy(b, ty)?;
                Ok((l, ty.term))
            })?;
            r.body
        };
        let info = default_info(b.tc);
        let sym = agda_utils::intern("i");
        let l = b.tc.st.terms.lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym, l_body));
        let tyl = b.tc.st.terms.lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym, t_body));
        if sys.is_empty() {
            let t_trans = get_primitive_term_(b.tc, PrimitiveId::PrimTrans)?;
            let t = b.happ(t_trans, l);
            let t = b.app(t, tyl);
            let t = b.app(t, phi);
            return Ok(b.app(t, u));
        }
        let t_comp = get_primitive_term_(b.tc, PrimitiveId::PrimComp)?;
        let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
        let mut acc = iz;
        for (f, _) in sys.iter().rev() {
            acc = b.imax(*f, acc)?;
        }
        let face = b.imax(phi, acc)?;
        let (lo, to, po, uo) = (b.open(l), b.open(tyl), b.open(phi), b.open(u));
        let so: Vec<(Opened, Opened)> = sys.iter().map(|(f, s)| (b.open(*f), b.open(*s))).collect();
        let sys2 = b.lam("i'", |b, li| {
            let mut xs = Vec::with_capacity(so.len() + 1);
            let p = b.get(po);
            let base = b.ilam("o", |b, _| Ok(b.get(uo)))?;
            xs.push((p, base));
            for (f, s) in &so {
                let fv = b.get(*f);
                let sv = b.get(*s);
                let iv = b.var(li);
                xs.push((fv, b.app(sv, iv)));
            }
            let (lv, tv) = (b.get(lo), b.get(to));
            crate::primitive::cubical::kan::combine_sys(b, lv, tv, &xs)
        })?;
        let t = b.happ(t_comp, l);
        let t = b.app(t, tyl);
        let t = b.happ(t, face);
        let t = b.app(t, sys2);
        Ok(b.app(t, u))
    }
}

/// `toLType ty`'s level: `Just (Level l)` at `Type l`.
fn ltype(tc: &mut Tc<'_>, ty: Type) -> TCM<Option<TermId>> {
    let s = crate::conversion::sorts::reduce_sort(tc, ty.sort)?.ignore();
    match tc.st.terms.view_sort(s) {
        Sort::Univ(Univ::UType, _) => crate::primitive::cubical::kan::ltype_level(tc, s),
        _ => Ok(None),
    }
}

/// `hcomp ty sys u0` (`Primitive/Cubical.hs:1274`):
///
/// ```haskell
/// (l, ty) <- toLType ty >>= \case
///   Just (LEl l ty) -> return (l, ty)
///   Nothing -> typeError $ CannotGenerateHCompClause ty
/// face <- (foldr max (pure iz) $ map fst $ sys)
/// sys <- lam "i'" $ \ i -> combineSys l ty [(phi, u <@> i) | (phi,u) <- sys]
/// pure tHComp <#> l <#> ty <#> pure face <@> pure sys <@> u0
/// ```
fn hcomp_sys(b: &mut Build<'_, '_>, ty: Type, sys: &[(TermId, TermId)], u0: TermId) -> TCM<TermId> {
    let Some(l) = ltype(b.tc, ty)? else {
        return crate::rules::type_error(b.tc, TypeError::CannotGenerateHCompClause);
    };
    let t_hcomp = get_primitive_term_(b.tc, PrimitiveId::PrimHComp)?;
    let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
    let mut face = iz;
    for (f, _) in sys.iter().rev() {
        face = b.imax(*f, face)?;
    }
    let (lo, to) = (b.open(l), b.open(ty.term));
    let so: Vec<(Opened, Opened)> = sys.iter().map(|(f, s)| (b.open(*f), b.open(*s))).collect();
    let sys2 = b.lam("i'", |b, li| {
        let mut xs = Vec::with_capacity(so.len());
        for (f, s) in &so {
            let fv = b.get(*f);
            let sv = b.get(*s);
            let iv = b.var(li);
            xs.push((fv, b.app(sv, iv)));
        }
        let (lv, tv) = (b.get(lo), b.get(to));
        crate::primitive::cubical::kan::combine_sys(b, lv, tv, &xs)
    })?;
    let t = b.happ(t_hcomp, l);
    let t = b.happ(t, ty.term);
    let t = b.happ(t, face);
    let t = b.app(t, sys2);
    Ok(b.app(t, u0))
}

/// An `Abs` built at depth `depth`: `body` is one binder deeper.
#[derive(Clone, Copy)]
struct AbsAt<T> {
    body: T,
    depth: u32,
}

/// `absApp a u`, `u` at the builder's current depth.
fn abs_app(b: &mut Build<'_, '_>, a: AbsAt<TermId>, u: TermId) -> TermId {
    let rho = abs_subst(b, a.depth, u);
    S::apply_subst_term(&mut b.tc.st.terms, Tier::Scratch, rho, a.body)
}

fn abs_app_all(b: &mut Build<'_, '_>, depth: u32, body: &[TermId], u: TermId) -> Vec<TermId> {
    let rho = abs_subst(b, depth, u);
    body.iter()
        .map(|t| S::apply_subst_term(&mut b.tc.st.terms, Tier::Scratch, rho, *t))
        .collect()
}

fn abs_subst(b: &mut Build<'_, '_>, depth: u32, u: TermId) -> crate::syntax_internal::SubstId {
    let e = b.depth();
    assert!(e >= depth, "trx_clauses: an Abs applied outside its scope");
    let up = S::raise_s(&mut b.tc.st.terms, e - depth);
    S::cons_s(&mut b.tc.st.terms, u, up)
}

/// `lam "j" t`, at `defaultArgInfo`, for a body built by hand.
fn lam_raw(tc: &mut Tc<'_>, name: &str, body: TermId) -> TermId {
    let info = default_info(tc);
    tc.st
        .terms
        .lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(agda_utils::intern(name), body))
}

fn var_pat(name: agda_utils::Symbol, index: usize, info: agda_syntax::common::ArgInfo) -> NamedArg<DeBruijnPattern> {
    Arg::new(
        info,
        agda_syntax::common::unnamed(Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name,
                index: index as u32,
            },
        )),
    )
}

/// `old_ps `applyN` (g1 ++ [pat'] ++ d)` and the same on the target, with
/// `pat` (in Ξ₀ = Γ1 plus `up` binders) and Δ lifted over.
fn clause_patterns(
    tc: &mut Tc<'_>,
    o: &Old,
    up: u32,
    pat_p: DeBruijnPattern,
) -> TCM<(Vec<NamedArg<DeBruijnPattern>>, Type)> {
    let ps_sub = PatSubst::lift(o.nd as u32, PatSubst::cons(pat_p, PatSubst::raise(up)));
    let mut ps: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(o.old_ps.len());
    for p in &o.old_ps {
        let q = crate::rules::lhs::unify::apply_pat_subst_pattern(tc, &ps_sub, p.thing.thing.clone())?;
        ps.push(Arg::new(
            p.info.clone(),
            agda_syntax::common::Named {
                name: p.thing.name.clone(),
                thing: q,
            },
        ));
    }
    let rho = ps_sub.to_terms(tc)?;
    let ty = S::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, o.old_ty);
    Ok((ps, ty))
}

fn make_clause(tc: &Tc<'_>, o: &Old, tel: Telescope, ps: Vec<NamedArg<DeBruijnPattern>>, ty: Type, rhs: TermId) -> Clause {
    // `clauseType = Just $ Arg (getArgInfo ty) (unDom ty)`.
    let info = tc.st.terms.arg_info(tc.st.terms.dom(o.old_t).info).clone();
    Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel,
        named_pats: ps.into_boxed_slice(),
        body: Some(rhs),
        ty: Some(Arg::new(info, ty)),
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: ClauseRecursive::YesRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    }
}

fn debug_clause(tc: &mut Tc<'_>, what: &str, f: QNameId, cl: &Clause) -> TCM<()> {
    if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
        let r = |d| agda_syntax::common::pretty::render(&d);
        let es = crate::rules::lhs::patterns_to_elims(tc, &cl.named_pats)?;
        let lhs = tc.st.terms.def(Tier::Scratch, f, &es);
        let rhs = cl.body.unwrap_or(lhs);
        eprintln!(
            "LEFTINVDEBUG {what} clause: {} = {}",
            r(crate::pretty::raw_term(&tc.st.terms, lhs)),
            r(crate::pretty::raw_term(&tc.st.terms, rhs))
        );
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* trX-trX                                                                    */
/* -------------------------------------------------------------------------- */

/// `createMissingTrXTrXClause q_trX f n x old_sc` (`Coverage/Cubical.hs:107`).
/// `Ok(None)` when the clause is computed but dropped (see the module
/// header).
pub(crate) fn create_missing_trx_trx_clause(
    tc: &mut Tc<'_>,
    trx: QNameId,
    f: QNameId,
    x: u32,
    old_sc: &SplitClause,
) -> TCM<Option<Clause>> {
    let o = old_setup(tc, trx, f, x, old_sc)?;
    let (n1, nx, nd) = (o.n1, o.nx, o.nd);
    let idom = interval_dom(tc)?;
    let default = agda_syntax::common::default_arg_info();

    // `xTelI = expTelescope interval <$> xTel`, in Γ1.
    let Some(xteli) = crate::rules::data_comp::exp_telescope(tc, &o.xtel, idom) else {
        return refuse("a trX-trX clause: an index without a sort");
    };
    let ix_infos = o.ix_infos(tc);

    // Ξ = Γ1, φ : I, p : xTelI, ψ : I, q : xTelI, x0 : dT g1 (q i0), Δ[γ1, x = pat].
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let mut c_tel = o.gamma1.clone();
    c_tel.extend(agda_utils::intern("φ"), idom);
    c_tel.entries.extend(raise_tele(tc, 1, &xteli).entries);
    c_tel.extend(agda_utils::intern("ψ"), idom);
    c_tel.entries.extend(raise_tele(tc, (nx + 2) as u32, &xteli).entries);
    {
        let dflt = default_info(tc);
        let q0: Vec<TermId> = (0..nx)
            .map(|k| tc.st.terms.var(Tier::Scratch, (nx - 1 - k) as u32, &[Elim::Apply(dflt, iz)]))
            .collect();
        let t = o.data_ty(tc, (2 * nx + 2) as u32, &q0);
        let d = crate::rules::term::mk_dom(tc, &default, t);
        c_tel.extend(agda_utils::intern("x0"), d);
    }
    let up = (2 * nx + 3) as u32;
    // In Ξ₀ = Γ1, φ, p, ψ, q, x0: x0 = 0, q_k = 1 + (nx-1-k), ψ = nx+1,
    // p_k = nx+2+(nx-1-k), φ = 2nx+2.
    let (pat_p, pat_t) = {
        let names: Vec<agda_utils::Symbol> = o.xtel.entries.iter().map(|e| e.name).collect();
        let infos: Vec<agda_syntax::common::ArgInfo> =
            ix_infos.iter().map(|i| tc.st.terms.arg_info(*i).clone()).collect();
        let mut inner = o.param_pats(tc, up);
        for k in 0..nx {
            inner.push(var_pat(names[k], 1 + (nx - 1 - k), infos[k].clone()));
        }
        inner.push(var_pat(agda_utils::intern("ψ"), nx + 1, default.clone()));
        inner.push(var_pat(agda_utils::intern("x0"), 0, default.clone()));
        let inner_p = Pattern::DefP(PatternInfoId(0), trx, inner.into_boxed_slice());
        let mut outer = o.param_pats(tc, up);
        for k in 0..nx {
            outer.push(var_pat(names[k], nx + 2 + (nx - 1 - k), infos[k].clone()));
        }
        outer.push(var_pat(agda_utils::intern("φ"), 2 * nx + 2, default.clone()));
        outer.push(Arg::new(default.clone(), agda_syntax::common::unnamed(inner_p)));
        let pat_p = Pattern::DefP(PatternInfoId(0), trx, outer.into_boxed_slice());
        let v = |tc: &mut Tc<'_>, k: usize| tc.st.terms.var(Tier::Scratch, k as u32, &[]);
        let qs: Vec<TermId> = (0..nx).map(|k| v(tc, 1 + (nx - 1 - k))).collect();
        let ps: Vec<TermId> = (0..nx).map(|k| v(tc, nx + 2 + (nx - 1 - k))).collect();
        let (psi, x0, phi) = (v(tc, nx + 1), v(tc, 0), v(tc, 2 * nx + 2));
        let inner_t = o.trx_term(tc, up, psi, &qs, x0);
        let pat_t = o.trx_term(tc, up, phi, &ps, inner_t);
        (pat_p, pat_t)
    };
    let delta_pat = o.delta_at(tc, up, pat_t);
    c_tel.entries.extend(delta_pat.entries);
    let (ps, rhs_ty) = clause_patterns(tc, &o, up, pat_p)?;
    debug(&format!("trX-trX: |Γ1|={n1} nx={nx} nd={nd} |Ξ|={}", c_tel.len()));

    let ct = c_tel.clone();
    let (rhs, dummy) = tc.add_context_tele(&ct, |tc| -> TCM<(TermId, bool)> {
        let mut b = Build::new(tc);
        let b = &mut b;
        let vo = |b: &mut Build<'_, '_>, k: usize| {
            let t = b.tc.st.terms.var(Tier::Scratch, k as u32, &[]);
            b.open(t)
        };
        // Ξ: d_k = nd-1-k; x0 = nd; q_k = nd+1+(nx-1-k); ψ = nd+1+nx;
        // p_k = nd+2+nx+(nx-1-k); φ = nd+2+2nx.
        let d: Vec<Opened> = (0..nd).map(|k| vo(b, nd - 1 - k)).collect();
        let x0 = vo(b, nd);
        let q: Vec<Opened> = (0..nx).map(|k| vo(b, nd + 1 + (nx - 1 - k))).collect();
        let psi = vo(b, nd + 1 + nx);
        let p: Vec<Opened> = (0..nx).map(|k| vo(b, nd + 2 + nx + (nx - 1 - k))).collect();
        let phi = vo(b, nd + 2 + 2 * nx);
        let cx = Cx {
            o: &o,
            xi_extra: (c_tel.len() - n1) as u32,
            idom,
            d,
            dummy_level: std::cell::Cell::new(false),
        };
        let cx = &cx;
        let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;

        // q4_f <- bind "i" $ \ i -> lamTel $ bind "j" $ \ j -> do
        //   ty <- bind "i" $ \ _ -> xTel
        //   face <- max phi $ max (neg j) (neg i)
        //   base <- map defaultArg <$> appTel (sequence q) j
        //   u  <- liftM2 (,) (max j psi) $ bind "h" $ \ h -> appTel (sequence p) (min j (min h i))
        //   xs <- fromRight __IMPOSSIBLE__ <$> transpSysTel' False ty [u] face base
        let q4_f: AbsAt<Vec<TermId>> = {
            let r = b.bind_cx("i", idom, |b, li| {
                let xs = b.bind_cx("j", idom, |b, lj| {
                    let (i, j) = (b.var(li), b.var(lj));
                    let ph = b.get(phi);
                    let nj = b.ineg(j)?;
                    let ni = b.ineg(i)?;
                    let m = b.imax(nj, ni)?;
                    let face = b.imax(ph, m)?;
                    let base: Vec<TermId> = q
                        .iter()
                        .map(|qo| {
                            let qv = b.get(*qo);
                            b.app(qv, j)
                        })
                        .collect();
                    let ps = b.get(psi);
                    let psi_u = b.imax(j, ps)?;
                    let comps = b
                        .bind_cx("h", idom, |b, lh| {
                            let (i, j, h) = (b.var(li), b.var(lj), b.var(lh));
                            let hi = b.imin(h, i)?;
                            let jhi = b.imin(j, hi)?;
                            Ok(p
                                .iter()
                                .map(|po| {
                                    let pv = b.get(*po);
                                    b.app(pv, jhi)
                                })
                                .collect::<Vec<TermId>>())
                        })?
                        .body;
                    // `bind "i" $ \ _ -> xTel`: constant along the line.
                    let k = cx.shift(b) + 1;
                    let tel = raise_tele(b.tc, k, &o.xtel);
                    let sys = [TelSys { psi: psi_u, comps }];
                    match crate::primitive::cubical::kan_ix::transp_sys_tel_flag(b.tc, false, &tel, &sys, face, &base)? {
                        Some(xs) => Ok(xs),
                        None => refuse(
                            "a trX-trX clause: transpSysTel' at the index telescope failed \
                             (upstream's fromRight __IMPOSSIBLE__)",
                        ),
                    }
                })?;
                Ok(xs.body.into_iter().map(|t| lam_raw(b.tc, "j", t)).collect::<Vec<TermId>>())
            })?;
            AbsAt { body: r.body, depth: 0 }
        };

        // pat_rec <- bind "i" $ \ i -> do
        //   p_conn <- lamTel $ bind "i" $ \ j -> sequence p `appTel` max i j
        //   q4_f' <- absApp <$> q4_f <*> i
        //   trX g1 (max i phi : p_conn) [trX g1 (min psi (max phi (neg i)) : q4_f') [x0]]
        let pat_rec: AbsAt<TermId> = {
            let r = b.bind_cx("i", idom, |b, li| {
                let mut p_conn = Vec::with_capacity(nx);
                for po in &p {
                    let t = b.lam("i", |b, lj| {
                        let (i, j) = (b.var(li), b.var(lj));
                        let ij = b.imax(i, j)?;
                        let pv = b.get(*po);
                        Ok(b.app(pv, ij))
                    })?;
                    p_conn.push(t);
                }
                let i = b.var(li);
                let q4 = abs_app_all(b, q4_f.depth, &q4_f.body, i);
                let (ph, ps, xz) = (b.get(phi), b.get(psi), b.get(x0));
                let ni = b.ineg(i)?;
                let a = b.imax(ph, ni)?;
                let a = b.imin(ps, a)?;
                let inner = cx.trx(b, a, &q4, xz);
                let a2 = b.imax(i, ph)?;
                Ok(cx.trx(b, a2, &p_conn, inner))
            })?;
            AbsAt { body: r.body, depth: 0 }
        };

        // syspsi <- lam "i" $ \ i -> ilam "o" $ \ _ -> do c <- mkComp $ …; absApp c i
        let syspsi = b.lam_cx("i", idom, |b, li| {
            let pv = b.get(psi);
            let odom = is_one_dom(b, pv)?;
            b.ilam_cx("o", odom, |b, _| {
                let pr = |b: &mut Build<'_, '_>, i: TermId, j: TermId| -> TCM<TermId> {
                    let (oi, oj) = (b.open(i), b.open(j));
                    let d0 = b.depth();
                    let res = b.bind_cx("k", idom, |b, lk| {
                        let k = b.var(lk);
                        let ph = b.get(phi);
                        let nk = b.ineg(k)?;
                        let phi_k = b.imax(ph, nk)?;
                        // p_k = for p $ \ p -> lam "h" $ \ h -> p <@> (min k h)
                        let mut p_k = Vec::with_capacity(nx);
                        for po in &p {
                            let t = b.lam("h", |b, lh| {
                                let (k, h) = (b.var(lk), b.var(lh));
                                let kh = b.imin(k, h)?;
                                let pv = b.get(*po);
                                Ok(b.app(pv, kh))
                            })?;
                            p_k.push(t);
                        }
                        let ixs: Vec<TermId> = p
                            .iter()
                            .map(|po| {
                                let pv = b.get(*po);
                                let k = b.var(lk);
                                b.app(pv, k)
                            })
                            .collect();
                        let data_ty = cx.data_ty(b, &ixs);
                        let xz = b.get(x0);
                        let line1 = cx.trx(b, phi_k, &p_k, xz);
                        let j = b.get(oj);
                        let pko: Vec<Opened> = p_k.iter().map(|t| b.open(*t)).collect();
                        let mut ps_max = Vec::with_capacity(nx);
                        let mut ps_min = Vec::with_capacity(nx);
                        for pk in &pko {
                            let t = b.lam("h", |b, lh| {
                                let (h, j) = (b.var(lh), b.get(oj));
                                let hj = b.imax(h, j)?;
                                let pv = b.get(*pk);
                                Ok(b.app(pv, hj))
                            })?;
                            ps_max.push(t);
                            let t = b.lam("h", |b, lh| {
                                let (h, j) = (b.var(lh), b.get(oj));
                                let hj = b.imin(h, j)?;
                                let pv = b.get(*pk);
                                Ok(b.app(pv, hj))
                            })?;
                            ps_min.push(t);
                        }
                        let nj = b.ineg(j)?;
                        let a_in = b.imax(phi_k, nj)?;
                        let inner = cx.trx(b, a_in, &ps_min, xz);
                        let a_out = b.imax(phi_k, j)?;
                        let line2 = cx.trx(b, a_out, &ps_max, inner);
                        Ok((data_ty, line1, line2))
                    })?;
                    let (data_ty, line1, line2) = res.body;
                    let (i, j) = (b.get(oi), b.get(oj));
                    let ph = b.get(phi);
                    let ni = b.ineg(i)?;
                    let nj = b.ineg(j)?;
                    // `neg j `max` j `max` i `max` phi`, left-nested.
                    let f2 = b.imax(nj, j)?;
                    let f2 = b.imax(f2, i)?;
                    let f2 = b.imax(f2, ph)?;
                    let l2 = AbsAt { body: line2, depth: d0 };
                    let l1 = AbsAt { body: line1, depth: d0 };
                    let u2 = b.lam("k", |b, lk| {
                        b.ilam("o", |b, _| {
                            let k = b.var(lk);
                            Ok(abs_app(b, l2, k))
                        })
                    })?;
                    let u1 = b.lam("k", |b, lk| {
                        b.ilam("o", |b, _| {
                            let k = b.var(lk);
                            Ok(abs_app(b, l1, k))
                        })
                    })?;
                    let xz = b.get(x0);
                    let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
                    cx.transp_sys(b, data_ty, &[(ni, u2), (f2, u1)], iz, xz)
                };
                let c = mk_comp(b, cx, phi, psi, &pr)?;
                let i = b.var(li);
                Ok(abs_app(b, c, i))
            })
        })?;

        // sysphi <- lam "i" $ \ i -> ilam "o" $ \ o -> do
        //   c <- mkComp $ bindN ["i","j"] $ \ _ij -> trX g1 (psi:q) [x0]
        //   absApp <$> pure c <*> i
        let sysphi = b.lam_cx("i", idom, |b, li| {
            let pv = b.get(phi);
            let odom = is_one_dom(b, pv)?;
            b.ilam_cx("o", odom, |b, _| {
                let pr = |b: &mut Build<'_, '_>, _i: TermId, _j: TermId| -> TCM<TermId> {
                    let ps = b.get(psi);
                    let qs: Vec<TermId> = q.iter().map(|o| b.get(*o)).collect();
                    let xz = b.get(x0);
                    Ok(cx.trx(b, ps, &qs, xz))
                };
                let c = mk_comp(b, cx, phi, psi, &pr)?;
                let i = b.var(li);
                Ok(abs_app(b, c, i))
            })
        })?;

        // w0 <- absApp <$> mkComp (bindN ["i","j"] $ \ [_i, j] -> absApp <$> pat_rec <*> j) <*> pure iz
        let w0 = {
            let pr = |b: &mut Build<'_, '_>, _i: TermId, j: TermId| -> TCM<TermId> { Ok(abs_app(b, pat_rec, j)) };
            let c = mk_comp(b, cx, phi, psi, &pr)?;
            abs_app(b, c, iz)
        };

        // rhs = hcomp (unDom <$> rhsTy) (syse ++ [(phi,sysphi)] ++ [(psi,syspsi)]) w0
        let rhs_ty_here = {
            let (ph, ps, xz) = (b.get(phi), b.get(psi), b.get(x0));
            let pv: Vec<TermId> = p.iter().map(|o| b.get(*o)).collect();
            let qv: Vec<TermId> = q.iter().map(|o| b.get(*o)).collect();
            let inner = cx.trx(b, ps, &qv, xz);
            let pat = cx.trx(b, ph, &pv, inner);
            let ds = cx.ds(b);
            cx.old_ty_at(b, pat, &ds)
        };
        let (ph, ps) = (b.get(phi), b.get(psi));
        let rhs = hcomp_sys(b, rhs_ty_here, &[(ph, sysphi), (ps, syspsi)], w0)?;
        Ok((rhs, cx.dummy_level.get()))
    })?;
    if dummy {
        return refuse(
            "a trX-trX clause whose transpSys needs __DUMMY_LEVEL__ (a target outside Type l)",
        );
    }
    let cl = make_clause(tc, &o, c_tel, ps, rhs_ty, rhs);
    debug_clause(tc, "trX-trX", f, &cl)?;
    if o.has_sides {
        debug("trX-trX clause dropped: the split clause has interval variables (old_sides)");
        return Ok(None);
    }
    Ok(Some(cl))
}

/// `mkComp pr` of `createMissingTrXTrXClause`, without `mkBndry`'s system
/// (see the module header): an `Abs` over `i` at the builder's depth.
///
/// ```haskell
/// mkComp pr = bind "i" $ \ i -> do
///   d_f <- (open =<<) $ bind "j" $ \ j -> do
///     tel <- bind "j" $ \ j -> delta `applyN` (g1 ++ [pr `applyN` [i,j]])
///     face <- min phi psi `max` (min i (max phi psi))
///     lift $ covFillTele f tel face d j
///   let args = bind "j" $ \ j -> g1 ++ (pr [i, neg j]) : (d_f (neg j))
///   ty <- (open =<<) $ bind "j" $ \ j -> unDom (old_ty `applyN` args j)
///   let face = max i (min phi psi)
///   base <- Def f (old_ps `applyN` args iz)
///   transpSys ty sys face base
/// ```
fn mk_comp<'b>(
    b: &mut Build<'_, 'b>,
    cx: &Cx<'_>,
    phi: Opened,
    psi: Opened,
    pr: &dyn Fn(&mut Build<'_, '_>, TermId, TermId) -> TCM<TermId>,
) -> TCM<AbsAt<TermId>> {
    let e = b.depth();
    let idom = cx.idom;
    let r = b.bind_cx("i", idom, |b, li| {
        let d_f = b
            .bind_cx("j", idom, |b, lj| {
                let tel = b
                    .bind_cx("j", idom, |b, ljl| {
                        let (i, jl) = (b.var(li), b.var(ljl));
                        let x = pr(b, i, jl)?;
                        Ok(cx.delta_at(b, x))
                    })?
                    .body;
                let (ph, ps, i, j) = (b.get(phi), b.get(psi), b.var(li), b.var(lj));
                let a = b.imin(ph, ps)?;
                let mx = b.imax(ph, ps)?;
                let c = b.imin(i, mx)?;
                let face = b.imax(a, c)?;
                let ds = cx.ds(b);
                cx.cov_fill_tele(b, &tel, face, &ds, j)
            })?
            .body;
        let d_f_depth = e + 1;
        let ty = b
            .bind_cx("j", idom, |b, lj| {
                let (i, j) = (b.var(li), b.var(lj));
                let nj = b.ineg(j)?;
                let x = pr(b, i, nj)?;
                let ds = abs_app_all(b, d_f_depth, &d_f, nj);
                Ok(cx.old_ty_at(b, x, &ds))
            })?
            .body;
        let (ph, ps, i) = (b.get(phi), b.get(psi), b.var(li));
        let a = b.imin(ph, ps)?;
        let face = b.imax(i, a)?;
        let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
        let niz = b.ineg(iz)?;
        let x = pr(b, i, niz)?;
        let ds = abs_app_all(b, d_f_depth, &d_f, niz);
        let base = cx.f_at(b, x, &ds);
        cx.transp_sys(b, ty, &[], face, base)
    })?;
    Ok(AbsAt { body: r.body, depth: e })
}

/* -------------------------------------------------------------------------- */
/* trX-hcomp                                                                  */
/* -------------------------------------------------------------------------- */

/// `createMissingTrXHCompClause q_trX f n x old_sc`
/// (`Coverage/Cubical.hs:363`).  `Ok(None)` when the clause is computed but
/// dropped (see the module header).
pub(crate) fn create_missing_trx_hcomp_clause(
    tc: &mut Tc<'_>,
    trx: QNameId,
    f: QNameId,
    x: u32,
    old_sc: &SplitClause,
) -> TCM<Option<Clause>> {
    let o = old_setup(tc, trx, f, x, old_sc)?;
    let (n1, nx, nd) = (o.n1, o.nx, o.nd);
    let idom = interval_dom(tc)?;
    let default = agda_syntax::common::default_arg_info();
    let Some(hcomp_q) = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimHComp) else {
        return refuse("a trX-hcomp clause with no primHComp bound");
    };
    let Some(xteli) = crate::rules::data_comp::exp_telescope(tc, &o.xtel, idom) else {
        return refuse("a trX-hcomp clause: an index without a sort");
    };
    let ix_infos = o.ix_infos(tc);
    let iz = get_builtin_(tc.st, BuiltinId::BuiltinIZero)?;
    let dflt = default_info(tc);

    // Ξ = Γ1, φ : I, p : xTelI, ψ : I, u : I → Partial ψ (dT g1 p0),
    //     u0 : dT g1 p0, Δ[γ1, x = pat].
    let mut c_tel = o.gamma1.clone();
    c_tel.extend(agda_utils::intern("φ"), idom);
    c_tel.entries.extend(raise_tele(tc, 1, &xteli).entries);
    c_tel.extend(agda_utils::intern("ψ"), idom);
    {
        // In Γ1, φ, p, ψ: p_k = 1 + (nx-1-k), ψ = 0.
        let p0: Vec<TermId> = (0..nx)
            .map(|k| tc.st.terms.var(Tier::Scratch, (1 + nx - 1 - k) as u32, &[Elim::Apply(dflt, iz)]))
            .collect();
        let ty = o.data_ty(tc, (nx + 2) as u32, &p0);
        let it = crate::primitive::cubical::base::prim_interval_type(tc)?;
        let ut = {
            let mut b = Build::new(tc);
            let psi = b.tc.st.terms.var(Tier::Scratch, 0, &[]);
            let part = crate::primitive::cubical::ppi(&mut b, "o", psi, |b, _| {
                let up1 = S::raise_s(&mut b.tc.st.terms, 1);
                Ok(S::apply_subst_type(&mut b.tc.st.terms, Tier::Scratch, up1, ty))
            })?;
            b.arrow(it, part)
        };
        let d = crate::rules::term::mk_dom(tc, &default, ut);
        c_tel.extend(agda_utils::intern("u"), d);
        // u0, one binder further.
        let p0: Vec<TermId> = (0..nx)
            .map(|k| tc.st.terms.var(Tier::Scratch, (2 + nx - 1 - k) as u32, &[Elim::Apply(dflt, iz)]))
            .collect();
        let ty = o.data_ty(tc, (nx + 3) as u32, &p0);
        let d = crate::rules::term::mk_dom(tc, &default, ty);
        c_tel.extend(agda_utils::intern("u0"), d);
    }
    let up = (nx + 4) as u32;
    // In Ξ₀ = Γ1, φ, p, ψ, u, u0: u0 = 0, u = 1, ψ = 2, p_k = 3+(nx-1-k), φ = nx+3.
    let (pat_p, pat_t) = {
        let v = |tc: &mut Tc<'_>, k: usize| tc.st.terms.var(Tier::Scratch, k as u32, &[]);
        let p0: Vec<TermId> = (0..nx)
            .map(|k| tc.st.terms.var(Tier::Scratch, (3 + nx - 1 - k) as u32, &[Elim::Apply(dflt, iz)]))
            .collect();
        // `LEl l t <- fromMaybe __IMPOSSIBLE__ <.> toLType =<< dT g1 p0`.
        let dt = o.data_ty(tc, up, &p0);
        let ct0 = Telescope {
            entries: c_tel.entries.clone(),
        };
        let Some(l) = tc.add_context_tele(&ct0, |tc| ltype(tc, dt))? else {
            return refuse("a trX-hcomp clause at a data type outside Type l");
        };
        let hidden = {
            let mut a = default.clone();
            a.hiding = agda_syntax::common::Hiding::Hidden;
            a
        };
        let hargs: Vec<NamedArg<DeBruijnPattern>> = vec![
            Arg::new(hidden.clone(), agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), l))),
            Arg::new(hidden.clone(), agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), dt.term))),
            var_pat(agda_utils::intern("ψ"), 2, hidden.clone()),
            var_pat(agda_utils::intern("u"), 1, default.clone()),
            var_pat(agda_utils::intern("u0"), 0, default.clone()),
        ];
        let hcomp_p = Pattern::DefP(PatternInfoId(0), hcomp_q, hargs.into_boxed_slice());
        let names: Vec<agda_utils::Symbol> = o.xtel.entries.iter().map(|e| e.name).collect();
        let infos: Vec<agda_syntax::common::ArgInfo> =
            ix_infos.iter().map(|i| tc.st.terms.arg_info(*i).clone()).collect();
        let mut outer = o.param_pats(tc, up);
        for k in 0..nx {
            outer.push(var_pat(names[k], 3 + (nx - 1 - k), infos[k].clone()));
        }
        outer.push(var_pat(agda_utils::intern("φ"), nx + 3, default.clone()));
        outer.push(Arg::new(default.clone(), agda_syntax::common::unnamed(hcomp_p)));
        let pat_p = Pattern::DefP(PatternInfoId(0), trx, outer.into_boxed_slice());
        // `patternToTerm`.
        let hinfo = tc.st.terms.intern_arg_info(hidden);
        let hc = {
            let (psi, u, u0) = (v(tc, 2), v(tc, 1), v(tc, 0));
            tc.st.terms.def(
                Tier::Scratch,
                hcomp_q,
                &[
                    Elim::Apply(hinfo, l),
                    Elim::Apply(hinfo, dt.term),
                    Elim::Apply(hinfo, psi),
                    Elim::Apply(dflt, u),
                    Elim::Apply(dflt, u0),
                ],
            )
        };
        let ps: Vec<TermId> = (0..nx).map(|k| v(tc, 3 + (nx - 1 - k))).collect();
        let phi = v(tc, nx + 3);
        let pat_t = o.trx_term(tc, up, phi, &ps, hc);
        (pat_p, pat_t)
    };
    let delta_pat = o.delta_at(tc, up, pat_t);
    c_tel.entries.extend(delta_pat.entries);
    let (ps, rhs_ty) = clause_patterns(tc, &o, up, pat_p)?;
    debug(&format!("trX-hcomp: |Γ1|={n1} nx={nx} nd={nd} |Ξ|={}", c_tel.len()));

    let ct = c_tel.clone();
    let (rhs, dummy) = tc.add_context_tele(&ct, |tc| -> TCM<(TermId, bool)> {
        let mut b = Build::new(tc);
        let b = &mut b;
        let vo = |b: &mut Build<'_, '_>, k: usize| {
            let t = b.tc.st.terms.var(Tier::Scratch, k as u32, &[]);
            b.open(t)
        };
        // Ξ: d_k = nd-1-k; u0 = nd; u = nd+1; ψ = nd+2; p_k = nd+3+(nx-1-k); φ = nd+3+nx.
        let d: Vec<Opened> = (0..nd).map(|k| vo(b, nd - 1 - k)).collect();
        let u0 = vo(b, nd);
        let u = vo(b, nd + 1);
        let psi = vo(b, nd + 2);
        let p: Vec<Opened> = (0..nx).map(|k| vo(b, nd + 3 + (nx - 1 - k))).collect();
        let phi = vo(b, nd + 3 + nx);
        let cx = Cx {
            o: &o,
            xi_extra: (c_tel.len() - n1) as u32,
            idom,
            d,
            dummy_level: std::cell::Cell::new(false),
        };
        let cx = &cx;
        let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;

        // pat_rec <- bind "i" $ \ i -> do
        //   let tr x = trX g1 (phi:p) [x]
        //   let p0 = for p $ \ p -> p <@> pure iz
        //   tr (hcomp (dT g1 p0) [(psi, lam "j" $ \ j -> u <@> (min j (neg i)))
        //                        ,(i  , lam "j" $ \ _ -> ilam "o" $ \ _ -> u0)] u0)
        let pat_rec: AbsAt<TermId> = {
            let r = b.bind_cx("i", idom, |b, li| {
                let iz0 = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
                let p0: Vec<TermId> = p
                    .iter()
                    .map(|po| {
                        let pv = b.get(*po);
                        b.app(pv, iz0)
                    })
                    .collect();
                let dt = cx.data_ty(b, &p0);
                let s1 = b.lam("j", |b, lj| {
                    let (i, j) = (b.var(li), b.var(lj));
                    let ni = b.ineg(i)?;
                    let a = b.imin(j, ni)?;
                    let uv = b.get(u);
                    Ok(b.app(uv, a))
                })?;
                let s2 = b.lam("j", |b, _| b.ilam("o", |b, _| Ok(b.get(u0))))?;
                let (ps, i, u0v) = (b.get(psi), b.var(li), b.get(u0));
                let h = hcomp_sys(b, dt, &[(ps, s1), (i, s2)], u0v)?;
                let ph = b.get(phi);
                let pv: Vec<TermId> = p.iter().map(|o| b.get(*o)).collect();
                Ok(cx.trx(b, ph, &pv, h))
            })?;
            AbsAt { body: r.body, depth: 0 }
        };

        // d_f <- bind "j" $ \ j -> do
        //   tel <- bind "j" $ \ j -> delta `applyN` (g1 ++ [absApp <$> pat_rec <*> j])
        //   covFillTele f tel iz d j
        let d_f = b
            .bind_cx("j", idom, |b, lj| {
                let tel = b
                    .bind_cx("j", idom, |b, ljl| {
                        let jl = b.var(ljl);
                        let x = abs_app(b, pat_rec, jl);
                        Ok(cx.delta_at(b, x))
                    })?
                    .body;
                let j = b.var(lj);
                let ds = cx.ds(b);
                let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
                cx.cov_fill_tele(b, &tel, iz, &ds, j)
            })?
            .body;
        // args j = g1 ++ (pat_rec (neg j)) : d_f (neg j)
        let ty = b
            .bind_cx("j", idom, |b, lj| {
                let j = b.var(lj);
                let nj = b.ineg(j)?;
                let x = abs_app(b, pat_rec, nj);
                let ds = abs_app_all(b, 0, &d_f, nj);
                Ok(cx.old_ty_at(b, x, &ds))
            })?
            .body;
        // othersys <- lam "j" $ \ j -> ilam "o" $ \ _ -> Def f (old_ps `applyN` args j)
        let othersys = b.lam("j", |b, lj| {
            b.ilam("o", |b, _| {
                let j = b.var(lj);
                let nj = b.ineg(j)?;
                let x = abs_app(b, pat_rec, nj);
                let ds = abs_app_all(b, 0, &d_f, nj);
                Ok(cx.f_at(b, x, &ds))
            })
        })?;
        // base <- Def f (old_ps `applyN` args iz)
        let base = {
            let niz = b.ineg(iz)?;
            let x = abs_app(b, pat_rec, niz);
            let ds = abs_app_all(b, 0, &d_f, niz);
            cx.f_at(b, x, &ds)
        };
        // transpSys ty ((phi,sysphi):(psi,syspsi):sys) face base, face = iz.
        let (ph, ps) = (b.get(phi), b.get(psi));
        let rhs = cx.transp_sys(b, ty, &[(ph, othersys), (ps, othersys)], iz, base)?;
        Ok((rhs, cx.dummy_level.get()))
    })?;
    if dummy {
        return refuse(
            "a trX-hcomp clause whose transpSys needs __DUMMY_LEVEL__ (a target outside Type l)",
        );
    }
    let cl = make_clause(tc, &o, c_tel, ps, rhs_ty, rhs);
    debug_clause(tc, "trX-hcomp", f, &cl)?;
    if o.has_sides {
        debug("trX-hcomp clause dropped: the split clause has interval variables (old_sides)");
        return Ok(None);
    }
    Ok(Some(cl))
}

//! `createMissingIndexedClauses` (`Coverage/Cubical.hs:50`): when a function
//! splits a variable of an indexed family `D η v` under
//! `--cubical-compatible`, and the unifier built the index equivalence for a
//! constructor (`IInfo = TheInfo UnifyEquiv`, `Coverage.hs:1066-1076`), the
//! checker writes the function's clause for a `transpX-D` value of that
//! constructor itself:
//!
//! ```text
//! f … (transpX-D p φ (c a)) δ = transp (λ i → T[γ₁[leftInv i], pat[leftInv i], δ_f[~ i]]) φ
//!                                      (f … (c a)[leftInv i0] δ_f[1])
//! ```
//!
//! (`createMissingTrXConClause`, `Coverage/Cubical.hs:632`), with `δ_f` the
//! later arguments transported back along the left inverse
//! (`crate::rules::lhs::left_inverse`).
//!
//! The `trX-trX` and `trX-hcomp` clauses (`:107`, `:363`) are built by
//! `super::trx_clauses`, before the `trX-con` ones, as upstream orders them.
//!
//! # Deviation from the Haskell original
//!
//! A constructor whose left inverse this port does not build gets no clause,
//! and a clause whose split clause binds interval variables is computed (for
//! its failures) and dropped (`old_sides`/`sys`, not ported): the split
//! tree's `transpX-D` branch then has fewer children than upstream's.  A
//! call on such a value stays stuck where upstream reduces it -- an
//! over-rejection, never a different reduct.

use agda_syntax::common::{Arg, NamedArg};

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::Defn;
use crate::rules::lhs::unify::PatSubst;
use crate::substitute as S;
use crate::syntax_internal::{
    Clause, ClauseRecursive, DBPatVar, DeBruijnPattern, Elim, Pattern, PatternInfoId, QNameId,
    SubstId, Telescope, Term, TermId, Tier, Type,
};

use super::split_clause::SplitClause;
use super::split_pattern::from_split_patterns;
use super::split_tree::{LazySplit, SplitArg, SplitTag, SplitTree};

/// `UnifyEquiv` (`Rules/LHS/Problem.hs`), the parts `createMissingTrXConClause`
/// reads: `Γ = Δ₁Γ` (the split clause's prefix and the constructor's
/// arguments), the index telescope `xTel` in `Γ`, and `leftInv`
/// (`Γ, φ, xTel-paths, i ⊢ leftInv : Γ, φ, xTel-paths`).
#[derive(Clone, Debug)]
pub struct UnifyEquiv {
    pub(crate) gamma: Telescope,
    pub(crate) xtel: Telescope,
    pub(crate) left_inv: SubstId,
}

fn debug(what: &str) {
    if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
        eprintln!("LEFTINVDEBUG {what}");
    }
}

fn concat(a: &Telescope, b: &Telescope) -> Telescope {
    let mut t = a.clone();
    t.entries.extend(b.entries.iter().copied());
    t
}

fn slice(tel: &Telescope, from: usize, to: usize) -> Telescope {
    Telescope {
        entries: tel.entries[from..to].to_vec(),
    }
}

/// `xs ++# raiseS k`, `xs` first-first.
fn prepend_raise(tc: &mut Tc<'_>, xs: &[TermId], k: u32) -> SubstId {
    let mut rho = S::raise_s(&mut tc.st.terms, k);
    for t in xs {
        rho = S::cons_s(&mut tc.st.terms, *t, rho);
    }
    rho
}

fn sub(tc: &mut Tc<'_>, rho: SubstId, t: TermId) -> TermId {
    S::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, t)
}

fn interval_tel(tc: &mut Tc<'_>, name: &str) -> TCM<Telescope> {
    let it = crate::primitive::cubical::base::prim_interval_type(tc)?;
    let dom = crate::rules::term::mk_dom(tc, &agda_syntax::common::default_arg_info(), it);
    Ok(Telescope {
        entries: vec![crate::syntax_internal::TeleEntry {
            name: agda_utils::intern(name),
            dom,
        }],
    })
}

/// `createMissingIndexedClauses f n x old_sc scs cs`: the `transpX-D`
/// branch of the split (its subtree) and the clauses that go with it, or
/// `None` when no constructor has a `UnifyEquiv` (upstream's `xs |
/// otherwise -> return ([], cs)`) or none of their clauses was built here.
pub(crate) fn create_missing_indexed_clauses(
    tc: &mut Tc<'_>,
    f: QNameId,
    n: SplitArg,
    x: u32,
    old_sc: &SplitClause,
    infos: &[(QNameId, UnifyEquiv)],
) -> TCM<Option<((SplitTag, SplitTree), Vec<Clause>)>> {
    let Some((c0, _)) = infos.first() else {
        return Ok(None);
    };
    let def_of = |tc: &Tc<'_>, q: QNameId| tc.st.def_id(q).and_then(|i| tc.st.definition(i)).map(|d| d.the_def.clone());
    let Some(Defn::Constructor(cd)) = def_of(tc, *c0) else {
        return crate::monad::base::impossible();
    };
    let Some(Defn::Datatype(dd)) = def_of(tc, cd.data_name) else {
        return crate::monad::base::impossible();
    };
    let Some(trx) = dd.transp_ix else {
        return crate::monad::base::impossible();
    };
    let (pars, nixs) = (dd.n_pars, dd.n_ixs);
    // ```haskell
    // trX_cl <- createMissingTrXTrXClause trX f n x old_sc
    // hcomp_cl <- createMissingTrXHCompClause trX f n x old_sc
    // (trees,cls) <- fmap unzip . forM infos $ \ (c,i) -> createMissingTrXConClause …
    // let extra = [ (SplitCon trX, SplittingDone $ size $ clauseTel trX_cl)
    //             , (SplitCon hcomp, SplittingDone $ size $ clauseTel hcomp_cl) ]
    // let clauses = cls ++ extraCl
    // ```
    //
    // In that order, since each can fail with a type error.
    let trx_cl = super::trx_clauses::create_missing_trx_trx_clause(tc, trx, f, x, old_sc)?;
    let hcomp_cl = super::trx_clauses::create_missing_trx_hcomp_clause(tc, trx, f, x, old_sc)?;
    let mut trees = Vec::new();
    let mut cls = Vec::new();
    for (c, ue) in infos {
        match create_missing_trx_con_clause(tc, trx, f, x, old_sc, *c, ue) {
            Ok(Some(cl)) => {
                trees.push((
                    SplitTag::SplitCon(*c),
                    SplitTree::SplittingDone {
                        bindings: cl.tel.len() as u32,
                    },
                ));
                cls.push(cl);
            }
            Ok(None) => {}
            Err(TCErr::NotImplemented(why)) => debug(&format!("trX-con clause refused: {why}")),
            Err(e) => return Err(e),
        }
    }
    if let Some(cl) = trx_cl {
        trees.push((
            SplitTag::SplitCon(trx),
            SplitTree::SplittingDone {
                bindings: cl.tel.len() as u32,
            },
        ));
        cls.push(cl);
    }
    if let Some(cl) = hcomp_cl {
        let Some(hq) = crate::monad::builtin::get_primitive_name(tc.st, agda_syntax::builtin::PrimitiveId::PrimHComp) else {
            return crate::monad::base::impossible();
        };
        trees.push((
            SplitTag::SplitCon(hq),
            SplitTree::SplittingDone {
                bindings: cl.tel.len() as u32,
            },
        ));
        cls.push(cl);
    }
    if cls.is_empty() {
        return Ok(None);
    }
    // `SplitAt (n <&> (+ (pars + nixs + 1))) StrictSplit trees`.
    let tree = SplitTree::SplitAt {
        arg: SplitArg {
            info: n.info,
            arg: n.arg + pars + nixs + 1,
        },
        lazy: LazySplit::StrictSplit,
        trees,
    };
    Ok(Some(((SplitTag::SplitCon(trx), tree), cls)))
}

/// `createMissingTrXConClause q_trX f n x old_sc c (UE gamma gamma' xTel u v
/// rho tau leftInv)` (`Coverage/Cubical.hs:632`).  `Ok(None)` where this
/// port builds no clause (see the module header).
fn create_missing_trx_con_clause(
    tc: &mut Tc<'_>,
    trx: QNameId,
    f: QNameId,
    x: u32,
    old_sc: &SplitClause,
    c: QNameId,
    ue: &UnifyEquiv,
) -> TCM<Option<Clause>> {
    let old_ps = from_split_patterns(&old_sc.pats);
    // `sys` over `iApplyVars ps` is not ported (as `hcomp_clause`'s
    // `alphab`): with such variables the clause is still computed, so that
    // `covFillTele` and `usableAtModality` give their verdicts on the part of
    // the right-hand side that is built (a subterm of upstream's), and is
    // then dropped below.
    let has_sides = crate::iapply_confluence::has_iapply_vars(&old_ps);
    let Some(old_t) = old_sc.target else {
        return Err(TCErr::NotImplemented("a trX-con clause for a split clause without a target"));
    };
    let Some(Defn::Constructor(cd)) =
        tc.st.def_id(c).and_then(|i| tc.st.definition(i)).map(|d| d.the_def.clone())
    else {
        return crate::monad::base::impossible();
    };
    let chead = cd.src_con;
    let old_tel = old_sc.tel.clone();
    let nn = old_tel.len();
    let Some(pos) = nn.checked_sub(x as usize + 1) else {
        return crate::monad::base::impossible();
    };
    // Γ1 (x : D η v) Δ.
    let gamma1 = slice(&old_tel, 0, pos);
    let xdom = old_tel.entries[pos].dom;
    let delta = slice(&old_tel, pos + 1, nn);
    let nd = delta.len();
    let gamma = ue.gamma.clone();
    let ng = gamma.len();
    let Some(na) = ng.checked_sub(pos) else {
        return crate::monad::base::impossible();
    };
    let nx = ue.xtel.len();

    // `params <- addContext gamma1 $ getDatatypeArgs . unDom =<< reduce dType'`.
    let xty = crate::rules::term::dom_type(tc, xdom);
    let params: Vec<(crate::syntax_internal::ArgInfoId, TermId)> = tc.add_context_tele(&gamma1, |tc| {
        let w = crate::reduce::whnf(tc, xty.term)?;
        let v = *w.value();
        let Term::Def(_, es) = tc.st.terms.view(v) else {
            return Err(TCErr::NotImplemented("trX-con: the split variable's type is not a data type"));
        };
        let es: Vec<Elim> = tc.st.terms.elims(Tier::of(v.raw()), es).to_vec();
        let n_pars = cd.n_pars as usize;
        let mut out = Vec::with_capacity(n_pars);
        for e in es.iter().take(n_pars) {
            match e {
                Elim::Apply(i, u) => out.push((*i, *u)),
                _ => return Err(TCErr::NotImplemented("trX-con: a data type applied to a projection")),
            }
        }
        if out.len() != n_pars {
            return Err(TCErr::NotImplemented("trX-con: a data type with too few parameters"));
        }
        Ok(out)
    })?;

    // Ξ₀ = Γ, φ : I, p : xTel^I.
    let idom_tel = interval_tel(tc, "φ")?;
    let p_tel = {
        let Some(e) = crate::rules::data_comp::exp_telescope(tc, &ue.xtel, idom_tel.entries[0].dom) else {
            return Err(TCErr::NotImplemented("trX-con: an index without a sort"));
        };
        let up = S::raise_s(&mut tc.st.terms, 1);
        S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, up, &e)
    };
    let xi0 = concat(&concat(&gamma, &idom_tel), &p_tel);
    let nxi0 = xi0.len();
    let up_g1 = (na + 1 + nx) as u32;

    // `pat`, as a pattern and as a term, in Ξ₀.
    let hidden_q0 = {
        let mut ai = agda_syntax::common::default_arg_info();
        ai.hiding = agda_syntax::common::Hiding::Hidden;
        ai.modality.quantity = agda_syntax::common::Quantity::Quantity0(
            agda_syntax::common::Q0Origin::Q0Inferred,
        );
        ai
    };
    let default = agda_syntax::common::default_arg_info();
    let (pat_p, pat_t) = {
        let mut ps: Vec<NamedArg<DeBruijnPattern>> = Vec::new();
        let mut es: Vec<Elim> = Vec::new();
        let hq = tc.st.terms.intern_arg_info(hidden_q0.clone());
        for (_, p) in &params {
            let p1 = S::raise(&mut tc.st.terms, Tier::Scratch, up_g1, *p);
            ps.push(Arg::new(
                hidden_q0.clone(),
                agda_syntax::common::unnamed(Pattern::DotP(PatternInfoId(0), p1)),
            ));
            es.push(Elim::Apply(hq, p1));
        }
        for (j, e) in ue.xtel.entries.iter().enumerate() {
            let info_id = tc.st.terms.dom(e.dom).info;
            let info = tc.st.terms.arg_info(info_id).clone();
            let idx = (nx - 1 - j) as u32;
            ps.push(Arg::new(
                info,
                agda_syntax::common::unnamed(Pattern::VarP(
                    PatternInfoId(0),
                    DBPatVar { name: e.name, index: idx },
                )),
            ));
            let v = tc.st.terms.var(Tier::Scratch, idx, &[]);
            es.push(Elim::Apply(info_id, v));
        }
        let dinfo = tc.st.terms.intern_arg_info(default.clone());
        ps.push(Arg::new(
            default.clone(),
            agda_syntax::common::unnamed(Pattern::VarP(
                PatternInfoId(0),
                DBPatVar {
                    name: idom_tel.entries[0].name,
                    index: nx as u32,
                },
            )),
        ));
        let vphi = tc.st.terms.var(Tier::Scratch, nx as u32, &[]);
        es.push(Elim::Apply(dinfo, vphi));
        // `ConP chead noConPatternInfo args`, args the constructor's
        // arguments (Γ's last `na` variables).
        let mut cps: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(na);
        let mut ces: Vec<Elim> = Vec::with_capacity(na);
        for j in 0..na {
            let e = gamma.entries[pos + j];
            let info_id = tc.st.terms.dom(e.dom).info;
            let info = tc.st.terms.arg_info(info_id).clone();
            let idx = ((na - 1 - j) + 1 + nx) as u32;
            cps.push(Arg::new(
                info,
                agda_syntax::common::unnamed(Pattern::VarP(
                    PatternInfoId(0),
                    DBPatVar { name: e.name, index: idx },
                )),
            ));
            let v = tc.st.terms.var(Tier::Scratch, idx, &[]);
            ces.push(Elim::Apply(info_id, v));
        }
        let conp = Pattern::ConP(
            chead,
            crate::rules::lhs::unify::con_pattern_info(false, None),
            cps.into_boxed_slice(),
        );
        ps.push(Arg::new(default.clone(), agda_syntax::common::unnamed(conp)));
        let cont = tc.st.terms.con(
            Tier::Scratch,
            chead,
            agda_syntax::common::ConOrigin::ConOSystem,
            &ces,
        );
        es.push(Elim::Apply(dinfo, cont));
        let pat_p = Pattern::DefP(PatternInfoId(0), trx, ps.into_boxed_slice());
        let pat_t = tc.st.terms.def(Tier::Scratch, trx, &es);
        (pat_p, pat_t)
    };

    // `deltaPat`: Δ[γ1, x = pat], in Ξ₀.
    let delta_pat = {
        let rho = prepend_raise(tc, &[pat_t], up_g1);
        S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &delta)
    };
    // Ξ = cTel.
    let c_tel = concat(&xi0, &delta_pat);
    let nxi = c_tel.len();
    debug(&format!("trX-con: |Γ1|={pos} na={na} nx={nx} nd={nd} |Ξ|={nxi}"));

    // `ps = old_ps[γ1, x = pat', δ]`, and the same substitution on terms.
    let ps_sub = PatSubst::lift(
        nd as u32,
        PatSubst::cons(pat_p, PatSubst::raise(up_g1)),
    );
    let mut ps: Vec<NamedArg<DeBruijnPattern>> = Vec::with_capacity(old_ps.len());
    for p in &old_ps {
        let q = crate::rules::lhs::unify::apply_pat_subst_pattern(tc, &ps_sub, p.thing.thing.clone())?;
        ps.push(Arg::new(
            p.info.clone(),
            agda_syntax::common::Named {
                name: p.thing.name.clone(),
                thing: q,
            },
        ));
    }
    let old_ty = crate::rules::term::dom_type(tc, old_t);
    let rhs_ty = {
        let rho = ps_sub.to_terms(tc)?;
        S::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, old_ty)
    };

    // In Ξ, i (i = var 0).  `L` takes a term of Ξ₀, i there.
    let l_up = {
        let up = S::raise_s(&mut tc.st.terms, nd as u32);
        S::lift_s(&mut tc.st.terms, 1, up)
    };
    let g1_left: Vec<TermId> = (0..pos)
        .map(|j| {
            let t = S::lookup(&mut tc.st.terms, Tier::Scratch, ue.left_inv, (nxi0 - 1 - j) as u32);
            sub(tc, l_up, t)
        })
        .collect();
    let pat_left = {
        let t = sub(tc, ue.left_inv, pat_t);
        sub(tc, l_up, t)
    };
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let nv0 = crate::primitive::cubical::base::ineg(tc, v0)?;
    let flip = {
        let up = S::raise_s(&mut tc.st.terms, 1);
        S::cons_s(&mut tc.st.terms, nv0, up)
    };
    let g1_left_n: Vec<TermId> = g1_left.iter().map(|t| sub(tc, flip, *t)).collect();
    let pat_left_n = sub(tc, flip, pat_left);
    // `delta_f`: i. Δ[γ1[leftInv (~ i)], pat[leftInv (~ i)]], in Ξ, i.
    let delta_f = {
        let mut vals = g1_left_n.clone();
        vals.push(pat_left_n);
        let rho = prepend_raise(tc, &vals, (nxi + 1) as u32);
        S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, rho, &delta)
    };
    // `d_f`: i. trFillTel delta_f φ δ i, in Ξ, i.
    let mut ctx_i = c_tel.clone();
    ctx_i.entries.extend(interval_tel(tc, "i")?.entries);
    let d_f: Vec<TermId> = {
        let delta_f_up = {
            let up = S::raise_s(&mut tc.st.terms, 1);
            let lift = S::lift_s(&mut tc.st.terms, 1, up);
            S::apply_subst_tele(&mut tc.st.terms, Tier::Scratch, lift, &delta_f)
        };
        let phi1 = tc.st.terms.var(Tier::Scratch, (nx + nd + 1) as u32, &[]);
        let ds: Vec<TermId> = (0..nd)
            .map(|j| tc.st.terms.var(Tier::Scratch, (nd - 1 - j + 1) as u32, &[]))
            .collect();
        let r = tc.add_context_tele(&ctx_i, |tc| {
            crate::rules::lhs::left_inverse::tr_fill_tel_at(tc, false, &delta_f_up, phi1, &ds, v0)
        })?;
        match r {
            Some(v) => v,
            // `covFillTele`'s `CannotGenerateTransportClause`.
            None => {
                return crate::rules::type_error(
                    tc,
                    crate::monad::base::TypeError::CannotGenerateTransportClause(f),
                )
            }
        }
    };
    let d_f_n: Vec<TermId> = d_f.iter().map(|t| sub(tc, flip, *t)).collect();
    // The old telescope's variables at `γ1[leftInv i], pat[leftInv i], d_f[~ i]`.
    let at_i = {
        let mut vals = g1_left.clone();
        vals.push(pat_left);
        vals.extend(d_f_n.iter().copied());
        prepend_raise(tc, &vals, (nxi + 1) as u32)
    };
    // `w`, `ty`, in Ξ, i.
    let old_es = crate::rules::lhs::patterns_to_elims(tc, &old_ps)?;
    let f_old = tc.st.terms.def(Tier::Scratch, f, &old_es);
    let w_i = sub(tc, at_i, f_old);
    let ty_i = S::apply_subst_type(&mut tc.st.terms, Tier::Scratch, at_i, old_ty);
    // `transpSys ty [] φ (w i0)`: `transp (λ i → ty i) φ (w i0)`.
    let lvl_i = tc.add_context_tele(&ctx_i, |tc| {
        let s = crate::conversion::sorts::reduce_sort(tc, ty_i.sort)?.ignore();
        match tc.st.terms.view_sort(s) {
            crate::syntax_internal::Sort::Univ(crate::syntax_internal::Univ::UType, _) => {
                crate::primitive::cubical::kan::ltype_level(tc, s)
            }
            _ => Ok(None),
        }
    })?;
    let Some(lvl_i) = lvl_i else {
        // `toLType` fails: upstream uses `__DUMMY_LEVEL__` ("TODO: properly
        // support Setω").  Not ported.
        return Ok(None);
    };
    let iz = crate::monad::builtin::get_builtin_(tc.st, agda_syntax::builtin::BuiltinId::BuiltinIZero)?;
    let w0 = {
        let s0 = S::singleton_s(&mut tc.st.terms, iz);
        sub(tc, s0, w_i)
    };
    let phi = tc.st.terms.var(Tier::Scratch, (nx + nd) as u32, &[]);
    let rhs = {
        let t_trans = crate::monad::builtin::get_primitive_term_(tc, agda_syntax::builtin::PrimitiveId::PrimTrans)?;
        let info = tc.st.terms.intern_arg_info(default.clone());
        let sym_i = agda_utils::intern("i");
        let lfam = tc.st.terms.lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym_i, lvl_i));
        let tfam = tc.st.terms.lam(Tier::Scratch, info, crate::syntax_internal::Abs::abs(sym_i, ty_i.term));
        let mut b = crate::primitive::build::Build::new(tc);
        let t = b.happ(t_trans, lfam);
        let t = b.app(t, tfam);
        let t = b.app(t, phi);
        b.app(t, w0)
    };
    // `locallyReduceDefs (OnlyReduceDefs (Set.fromList $ q_trX : qs)) $ normalise rhs`.
    let rhs = {
        use agda_syntax::builtin::PrimitiveId as P;
        let mut only: rustc_hash::FxHashSet<QNameId> = rustc_hash::FxHashSet::default();
        only.insert(trx);
        for p in [P::PrimINeg, P::PrimIMax, P::PrimIMin] {
            if let Some(q) = crate::monad::builtin::get_primitive_name(tc.st, p) {
                only.insert(q);
            }
        }
        let ct = c_tel.clone();
        tc.add_context_tele(&ct, |tc| {
            tc.scoped(
                |e| {
                    std::rc::Rc::make_mut(&mut e.cold).reduce_defs =
                        crate::monad::base::ReduceDefs::OnlyReduceDefs(std::rc::Rc::new(only))
                },
                |tc| crate::reduce::normalise(tc, rhs),
            )
        })?
    };

    // `usableAtModality IndexedClause mod rhs`, `mod` the target's modality
    // with irrelevance (#5611), under `applyDomToContext dom`: an erased
    // target makes every variable usable, so only a non-erased one checks.
    {
        let tinfo = tc.st.terms.arg_info(tc.st.terms.dom(old_t).info).clone();
        if agda_syntax::common::usable_quantity(&tinfo) {
            let mut md = tinfo.modality.clone();
            agda_syntax::common::set_relevance_mod(agda_syntax::common::irrelevant(), &mut md);
            let ct = c_tel.clone();
            // `usableAtModality` is `usableAtModality' Nothing`, whose body
            // runs under `catchConstraint (UsableAtModality why ms mod t)`
            // (`Irrelevance.hs:314`): a check blocked on a meta is filed as a
            // constraint in `cTel`, not thrown.  Thrown, it left the
            // declaration as a bare pattern violation (grammars
            // `Combinator.Grammars.PolyGrammar`: a where-function matching
            // `Eq.refl` whose signature has an ambiguous constructor at a
            // type the use site solves).
            let md2 = md.clone();
            tc.add_context_tele(&ct, |tc| {
                crate::monad::base::catch_pattern_err(
                    tc,
                    |tc| {
                        if crate::rules::data::usable_mod(tc, &md, rhs)? {
                            return Ok(());
                        }
                        crate::rules::type_error(
                            tc,
                            crate::monad::base::TypeError::UnusableAtModality(f),
                        )
                    },
                    move |tc, b| {
                        let term = tc.st.terms.promote(rhs);
                        crate::constraints::add_constraint(
                            tc,
                            b,
                            crate::monad::state::Constraint::UsableAtModality {
                                what: f,
                                sort: None,
                                modality: md2,
                                term,
                            },
                        )
                    },
                )
            })?;
        }
    }

    if std::env::var_os("RAGDA_LEFTINV_DEBUG").is_some() {
        let r = |d| agda_syntax::common::pretty::render(&d);
        let es = crate::rules::lhs::patterns_to_elims(tc, &ps)?;
        let lhs = tc.st.terms.def(Tier::Scratch, f, &es);
        eprintln!(
            "LEFTINVDEBUG trX-con clause: {} = {}",
            r(crate::pretty::raw_term(&tc.st.terms, lhs)),
            r(crate::pretty::raw_term(&tc.st.terms, rhs))
        );
    }
    if has_sides {
        debug("trX-con clause dropped: the split clause has interval variables (sys)");
        return Ok(None);
    }
    // `clauseType = Just $ Arg (getArgInfo ty) (unDom ty)`.
    let ty_arg = Arg::new(tc.st.terms.arg_info(tc.st.terms.dom(old_t).info).clone(), rhs_ty);
    Ok(Some(Clause {
        lhs_range: agda_syntax::position::Range::None,
        full_range: agda_syntax::position::Range::None,
        tel: c_tel,
        named_pats: ps.into_boxed_slice(),
        body: Some(rhs),
        ty: Some(ty_arg),
        catchall: agda_syntax::common::Catchall::NoCatchall,
        recursive: ClauseRecursive::YesRecursive,
        unreachable: Some(false),
        ellipsis: agda_syntax::common::ExpandedEllipsis::NoEllipsis,
        where_module: None,
    }))
}

#[allow(dead_code)]
fn _ty(_: Type) {}

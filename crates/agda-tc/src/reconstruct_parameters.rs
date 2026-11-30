//! `Agda.TypeChecking.ReconstructParameters`: put back the parameters that
//! internal syntax drops from constructor and projection applications.
//!
//! Upstream's only callers in Agda 2.9.0 are the reflection primitives run
//! under `withReconstructed true` (`TypeChecking/Unquote.hs:783-990`), which
//! reconstruct before quoting so that a macro sees `con c (pars ++ args)`
//! rather than `con c args`.  The term is *invalid* internal syntax after
//! reconstruction; it is only ever quoted.
//!
//! | upstream | here |
//! |---|---|
//! | `reconstructParameters` | [`reconstruct_parameters`] |
//! | `reconstructParametersInType` | [`reconstruct_parameters_in_type`] |
//! | `reconstructAction` (`postAction = reconstruct`) | `check_internal::Action::Reconstruct` |
//! | `reconstruct` | [`reconstruct`] |
//! | `extractParameters` | `extract_parameters` |
//! | `dropParameters` | [`drop_parameters`] |
//!
//! `reconstructParametersInTel` and `reconstructParametersInEqView` have no
//! caller on the reflection path, so they are not ported.
//!
//! # Soundness
//!
//! A macro can compare a reconstructed parameter with `refl`, so a wrong
//! parameter is a wrong accept.  Every place upstream reaches
//! `__IMPOSSIBLE__`, a failed lazy pattern, or a `MonadFail` pattern-match
//! failure is a refusal here; none of them falls through to a guess.

use crate::check_internal::Action;
use crate::monad::base::{Comparison, TCErr, Tc, TCM};
use crate::monad::state::Defn;
use crate::projection_like::{proj_view, ProjectionView};
use crate::syntax_internal::{
    Abs, ArgInfoId, Elim, PlusLevel, QNameId, Sort, Term, TermId, Tier, Type,
};
use agda_syntax::common::{self, ProjOrigin};

fn refuse<A>(what: &'static str) -> TCM<A> {
    Err(TCErr::NotImplemented(what))
}

/// `reconstructParametersInType a = traverse (reconstructParameters (sort $
/// getSort a)) a`: the term of the type, checked at its own sort.  The sort
/// itself is left alone (`traverse` on `Type''` maps the term only).
pub fn reconstruct_parameters_in_type(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    let s = crate::check_internal::sort_as_type(tc, a.sort);
    let term = reconstruct_parameters(tc, s, a.term)?;
    Ok(Type { sort: a.sort, term })
}

/// `reconstructParameters a v = checkInternal' reconstructAction v CmpLeq a`.
pub fn reconstruct_parameters(tc: &mut Tc<'_>, a: Type, v: TermId) -> TCM<TermId> {
    crate::check_internal::check_internal_with(tc, Action::Reconstruct, v, Comparison::CmpLeq, a)
}

/// The head `f` of `loop ty f es`: what upstream writes as a function
/// `Elims -> Term`, here the head plus the eliminations consumed so far.
enum Head {
    Var(u32),
    Def(QNameId),
    MetaV(common::MetaId),
}

fn build(tc: &mut Tc<'_>, h: &Head, es: &[Elim]) -> TermId {
    match *h {
        Head::Var(i) => tc.st.terms.var(Tier::Scratch, i, es),
        Head::Def(f) => tc.st.terms.def(Tier::Scratch, f, es),
        Head::MetaV(m) => tc.st.terms.meta_v(Tier::Scratch, m, es),
    }
}

/// `reconstruct ty v` (`ReconstructParameters.hs:78`): the `postAction`, run
/// on a subterm *after* `checkInternal'` has checked (and reconstructed) its
/// children against `ty`.
pub fn reconstruct(tc: &mut Tc<'_>, ty: Type, v: TermId) -> TCM<TermId> {
    match tc.st.terms.view(v) {
        Term::Con(h, ci, _) => {
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            let cname = tc.st.terms.con_head(h).name;
            // `hh <- fromRight __IMPOSSIBLE__ <$> getConHead (conName h)`:
            // the head is only ever quoted, which reads its name alone.
            // `TelV tel dataTy <- telView ty` (reducing, `Telescope.hs`).
            let (tel, data_ty) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, ty)?;
            let n = tel.len() as u32;
            let pars = tc.add_context_tele(&tel, |tc| extract_parameters(tc, cname, data_ty))?;
            // "If the constructor is underapplied, we need to escape from the
            // telescope": `applySubst $ strengthenS __IMPOSSIBLE__ $ size tel`.
            let mut es: Vec<Elim> = Vec::with_capacity(pars.len() + vs.len());
            for (i, p) in pars {
                let p = if n == 0 {
                    p
                } else {
                    if crate::free::any_free_var(&mut tc.st.terms, |x| x < n, &p) {
                        return refuse(
                            "reconstruct: a parameter of an underapplied constructor mentions \
                             the missing arguments (strengthenS __IMPOSSIBLE__)",
                        );
                    }
                    let rho = crate::substitute::strengthen_s(
                        &mut tc.st.terms,
                        n,
                        crate::substitute::id_s(),
                    );
                    crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, p)
                };
                es.push(Elim::Apply(i, p));
            }
            es.extend(vs);
            Ok(tc.st.terms.con(Tier::Scratch, h, ci, &es))
        }
        Term::Def(f, _) => match proj_view(tc, v)? {
            ProjectionView::NoProjection(_) => {
                // `ty <- defType <$> getConstInfo f; loop ty (Def f) es`
                let a = crate::conversion::atom::compute_def_head_type(tc, f)?;
                let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                recon_loop(tc, a, Head::Def(f), &es)
            }
            // `checkInternal'` hands `postAction` a term that has been through
            // `elimView LoneProjectionLikeToLambda`, so a relevant projection
            // (proper or projection-like) is postfix or a lambda by now; and
            // `checkSpine` rebuilds with the *original* head (see
            // `check_internal::check_spine`).  These two arms are therefore
            // not reached on the reflection path.  Upstream's `ProjectionView`
            // arm also walks `es` from the type of the *whole* term, which is
            // not a type `es` eliminates; neither arm is guessed at.
            ProjectionView::ProjectionView { .. } => refuse(
                "reconstruct: a prefix projection application after elimView \
                 (ReconstructParameters.hs ProjectionView arm)",
            ),
            ProjectionView::LoneProjectionLike(_) => refuse(
                "reconstruct: a lone projection-like function after elimView \
                 (ReconstructParameters.hs LoneProjectionLike arm)",
            ),
        },
        Term::Var(i, _) => {
            // `ty <- typeOfBV i; loop ty (Var i) es`
            let Some(a) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return refuse("reconstruct: de Bruijn index out of range");
            };
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            recon_loop(tc, a, Head::Var(i), &es)
        }
        Term::MetaV(m, _) => {
            // `ty <- getMetaType m; loop ty (MetaV m) es`
            let a = crate::meta_vars::meta_type(tc, m)?;
            let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            recon_loop(tc, a, Head::MetaV(m), &es)
        }
        _ => Ok(v),
    }
}

/// `loop ty f es`: `ty` is the type of `f []`, and `es` are valid arguments
/// to something of type `ty`.  Iterative: a spine is user-sized.
fn recon_loop(tc: &mut Tc<'_>, ty: Type, head: Head, es: &[Elim]) -> TCM<TermId> {
    let mut ty = ty;
    let mut head = head;
    let mut acc: Vec<Elim> = Vec::new();
    for e in es {
        match *e {
            Elim::Apply(_, u) => {
                // `uu <- dropParameters u; ty' <- piApplyM ty uu`.
                let uu = drop_parameters(tc, u)?;
                let Some(t2) = crate::telescope::pi_apply_m(tc, ty, &[uu])? else {
                    return refuse("reconstruct: piApplyM on a type that is not a function type");
                };
                ty = t2;
                acc.push(*e);
            }
            Elim::Proj(_, p) => {
                // `pars <- extractParameters p ty`
                let pars = extract_parameters(tc, p, ty)?;
                // `~(Just (El _ (Pi _ b))) <- getDefType p =<< reduce ty`
                let red = crate::reduce::reduce(tc, ty.term)?;
                let Some(pt) = crate::conversion::elims::def_type_at(
                    tc,
                    p,
                    Type {
                        sort: ty.sort,
                        term: red,
                    },
                )?
                else {
                    return refuse("reconstruct: getDefType of a projection failed (lazy pattern)");
                };
                let Term::Pi(_, b) = tc.st.terms.view(pt.term) else {
                    return refuse("reconstruct: a projection type that is not a Pi (lazy pattern)");
                };
                // `fTm = f []; fe <- dropParameters fTm`
                let f_tm = build(tc, &head, &acc);
                let fe = drop_parameters(tc, f_tm)?;
                ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, b, fe);
                // `Def p . (map Apply pars ++) . (Apply (defaultArg fTm) :)`
                let def_info = tc.st.terms.intern_arg_info(common::default_arg_info());
                acc = pars.into_iter().map(|(i, t)| Elim::Apply(i, t)).collect();
                acc.push(Elim::Apply(def_info, f_tm));
                head = Head::Def(p);
            }
            // `loop ty _ (IApply {}:vs) = __IMPOSSIBLE__`.
            Elim::IApply(..) => {
                return refuse("reconstruct: a path application (IApply, __IMPOSSIBLE__ upstream)")
            }
        }
    }
    Ok(build(tc, &head, &acc))
}

/// `mkParam erasure = applyWhen erasure (applyQuantity zeroQuantity) .
/// hideAndRelParams . isApplyElim' __IMPOSSIBLE__`.
fn mk_param(tc: &mut Tc<'_>, erasure: bool, e: Elim) -> TCM<(ArgInfoId, TermId)> {
    let Elim::Apply(i, v) = e else {
        return refuse("extractParameters: a parameter that is not an application (isApplyElim')");
    };
    if erasure {
        return refuse("extractParameters: a parameter under --erasure (out of scope)");
    }
    let mut info = tc.st.terms.arg_info(i).clone();
    // `hideAndRelParams = hideOrKeepInstance . mapRelevance
    // shapeIrrelevantToIrrelevant`; which way shape-irrelevance maps in the
    // 2.9.0 binary is not established here, so it is refused.
    if matches!(info.modality.relevance, common::Relevance::ShapeIrrelevant(_)) {
        return refuse("extractParameters: a shape-irrelevant parameter (hideAndRelParams)");
    }
    common::hide_or_keep_instance(&mut info);
    Ok((tc.st.terms.intern_arg_info(info), v))
}

/// `extractParameters q ty`: the parameters of a constructor application or
/// of the principal argument of a projection, read off `ty` (the type of the
/// constructor application / of the principal argument) and themselves
/// reconstructed.
fn extract_parameters(tc: &mut Tc<'_>, q: QNameId, ty: Type) -> TCM<Vec<(ArgInfoId, TermId)>> {
    let red = crate::reduce::reduce(tc, ty.term)?;
    let Term::Def(d, _) = tc.st.terms.view(red) else {
        return refuse("extractParameters: the type does not reduce to a defined type (__IMPOSSIBLE__)");
    };
    let pre_ps: Vec<Elim> = tc.st.terms.spine(red).to_vec();
    // `dt <- defType <$> getConstInfo d`
    let dt = crate::conversion::atom::compute_def_head_type(tc, d)?;
    // `postPs <- checkInternal' reconstructAction prePs CmpEq (dt , Def d)`
    let post_ps = crate::check_internal::infer_spine_def_with(tc, Action::Reconstruct, dt, d, &pre_ps)?;
    // `info <- getConstInfo q`
    let Some(info) = tc
        .st
        .def_id(q)
        .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
        .map(|d| (d.the_def.clone(), d.ty.get()))
    else {
        return refuse("extractParameters: getConstInfo of an unknown or hidden name");
    };
    let (the_def, qty) = info;
    match &the_def {
        // Case: data or record constructor.
        Defn::Constructor(cd) => {
            let n = cd.n_pars as usize;
            let erasure = cd.erasure;
            let mut out = Vec::with_capacity(n);
            for e in post_ps.into_iter().take(n) {
                out.push(mk_param(tc, erasure, e)?);
            }
            Ok(out)
        }
        // Case: regular projection (`isProperProjection`).  `funErasure` is
        // `optErasure` at the definition; `--erasure` is out of ragda's scope.
        Defn::Function(fd)
            if fd.projection.as_deref().is_some_and(|p| p.index > 0 && p.orig.is_some()) =>
        {
            let mut out = Vec::with_capacity(post_ps.len());
            for e in post_ps {
                out.push(mk_param(tc, false, e)?);
            }
            Ok(out)
        }
        Defn::AbstractDefn(_) => {
            refuse("extractParameters: an abstract definition (getConstInfo's AbstractDefn)")
        }
        // Case: projection-like function.
        _ => {
            // `TelV tel _ <- telViewUpTo (size postPs) $ defType info`
            let (tel, _) = crate::telescope::tele_view_up_to_m(tc, post_ps.len(), qty)?;
            // `zipWith ($>) (teleArgs tel) $ map (unArg . isApplyElim'
            // __IMPOSSIBLE__) postPs`.  `isApplyElim'` is forced on every
            // element, so a non-`Apply` is the `__IMPOSSIBLE__` even past
            // the zip's length.
            let mut vals = Vec::with_capacity(post_ps.len());
            for e in post_ps {
                let Elim::Apply(_, v) = e else {
                    return refuse("extractParameters: a parameter that is not an application");
                };
                vals.push(v);
            }
            let mut out = Vec::with_capacity(tel.len().min(vals.len()));
            for (te, v) in tel.entries.iter().zip(vals) {
                out.push((tc.st.terms.dom(te.dom).info, v));
            }
            Ok(out)
        }
    }
}

/// `defParameters <$> getConstInfo d`, for the data type or record of a
/// constructor; `None` is upstream's failed `Just n <-` pattern.
fn data_parameters(tc: &Tc<'_>, d: QNameId) -> Option<usize> {
    let def = tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))?;
    match &def.the_def {
        Defn::Datatype(dt) => Some(dt.n_pars as usize),
        // `recPars`: `recTel` is parameters ++ fields (see
        // `polarity::enable_phantom_types`).
        Defn::Record(r) => Some(r.tel.entries.len().checked_sub(r.fields.len())?),
        _ => None,
    }
}

/// `dropParameters = traverseTermM step`: undo [`reconstruct`], bottom-up.
pub fn drop_parameters(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    drop_go(tc, v, 0)
}

fn drop_step(tc: &mut Tc<'_>, v: TermId) -> TCM<TermId> {
    match tc.st.terms.view(v) {
        Term::Con(c, ci, _) => {
            // `Constructor{ conData = d } <- theDef <$> getConstInfo (conName c)`
            // `Just n <- defParameters <$> getConstInfo d`
            let cname = tc.st.terms.con_head(c).name;
            let d = match tc
                .st
                .def_id(cname)
                .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
                .map(|d| d.the_def.clone())
            {
                Some(Defn::Constructor(cd)) => cd.data_name,
                _ => return refuse("dropParameters: a constructor without a visible definition"),
            };
            let Some(n) = data_parameters(tc, d) else {
                return refuse("dropParameters: a constructor whose data type has no visible parameters");
            };
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            let kept: Vec<Elim> = vs.into_iter().skip(n).collect();
            Ok(tc.st.terms.con(Tier::Scratch, c, ci, &kept))
        }
        Term::Def(f, _) => {
            // `isRelevantProjection f >>= \case Nothing -> return v; Just pr ->
            // return $ applyE (projDropPars pr ProjSystem) vs`.
            let Some(pr) = crate::projection_like::is_relevant_projection(tc, f) else {
                return Ok(v);
            };
            let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            let n = pr.index as usize;
            if n == 0 {
                // `initLast [] = Nothing`: `Def d []` (proper) or
                // `initWithDefault __IMPOSSIBLE__` (projection-like).
                return refuse("dropParameters: a projection with projIndex 0");
            }
            // `projDropPars` is `n - 1` `NoAbs` lambdas and a core of one more
            // lambda; fewer arguments than that leaves lambdas, which no
            // reconstructed term has.
            if vs.len() < n || vs[..n].iter().any(|e| !matches!(e, Elim::Apply(..))) {
                return refuse("dropParameters: an under-applied projection");
            }
            let Elim::Apply(ri, r) = vs[n - 1] else {
                return crate::monad::base::impossible();
            };
            let rest = &vs[n..];
            match pr.orig {
                // Proper: `Lam i $ Abs y $ Var 0 [Proj o d]` applied to `r`.
                Some(d) => {
                    let mut es = Vec::with_capacity(rest.len() + 1);
                    es.push(Elim::Proj(ProjOrigin::ProjSystem, d));
                    es.extend_from_slice(rest);
                    Ok(crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, r, &es))
                }
                // Projection-like: `Def d []` applied to `r : rest`.
                None => {
                    let d = pr.like_orig.unwrap_or(f);
                    let mut es = Vec::with_capacity(rest.len() + 1);
                    es.push(Elim::Apply(ri, r));
                    es.extend_from_slice(rest);
                    Ok(tc.st.terms.def(Tier::Scratch, d, &es))
                }
            }
        }
        _ => Ok(v),
    }
}

fn drop_spine(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<Vec<Elim>> {
    let es: Vec<Elim> = tc.st.terms.spine(t).to_vec();
    let mut out = Vec::with_capacity(es.len());
    for e in es {
        out.push(match e {
            Elim::Apply(i, u) => Elim::Apply(i, drop_go(tc, u, d + 1)?),
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(x, y, r) => Elim::IApply(
                drop_go(tc, x, d + 1)?,
                drop_go(tc, y, d + 1)?,
                drop_go(tc, r, d + 1)?,
            ),
        });
    }
    Ok(out)
}

fn drop_sort(
    tc: &mut Tc<'_>,
    s: crate::syntax_internal::SortId,
    d: u32,
) -> TCM<crate::syntax_internal::SortId> {
    crate::reflection::depth_check(tc, d, "dropParameters")?;
    Ok(match tc.st.terms.view_sort(s) {
        Sort::Univ(u, l) => {
            let l = drop_level(tc, l, d + 1)?;
            tc.st.terms.univ_sort(Tier::Scratch, u, l)
        }
        _ => s,
    })
}

fn drop_level(
    tc: &mut Tc<'_>,
    l: crate::syntax_internal::LevelId,
    d: u32,
) -> TCM<crate::syntax_internal::LevelId> {
    let lv = tc.st.terms.level(l);
    let ps: Vec<PlusLevel> = tc.st.terms.level_plus(l).to_vec();
    let mut out = Vec::with_capacity(ps.len());
    for p in ps {
        out.push(PlusLevel {
            n: p.n,
            atom: drop_go(tc, p.atom, d + 1)?,
        });
    }
    Ok(tc.st.terms.max_level(Tier::Scratch, lv.constant, &out))
}

/// The traversal of `traverseTermM`, shaped as `reflection::eta`'s: children
/// first, then [`drop_step`] on the rebuilt node.  Depth-budgeted.
fn drop_go(tc: &mut Tc<'_>, t: TermId, d: u32) -> TCM<TermId> {
    crate::reflection::depth_check(tc, d, "dropParameters")?;
    let rebuilt = match tc.st.terms.view(t) {
        Term::Var(i, _) => {
            let es = drop_spine(tc, t, d)?;
            tc.st.terms.var(Tier::Scratch, i, &es)
        }
        Term::Def(f, _) => {
            let es = drop_spine(tc, t, d)?;
            tc.st.terms.def(Tier::Scratch, f, &es)
        }
        Term::Con(c, ci, _) => {
            let es = drop_spine(tc, t, d)?;
            tc.st.terms.con(Tier::Scratch, c, ci, &es)
        }
        Term::MetaV(m, _) => {
            let es = drop_spine(tc, t, d)?;
            tc.st.terms.meta_v(Tier::Scratch, m, &es)
        }
        Term::Lam(info, b) => {
            let body = drop_go(tc, b.body, d + 1)?;
            tc.st.terms.lam(Tier::Scratch, info, Abs { body, ..b })
        }
        Term::Pi(dom, cod) => {
            let dm = *tc.st.terms.dom(dom);
            let value = drop_go(tc, dm.value, d + 1)?;
            let sort = match dm.sort {
                Some(s) => Some(drop_sort(tc, s, d + 1)?),
                None => None,
            };
            let dom = tc.st.terms.alloc_dom(
                Tier::Scratch,
                crate::syntax_internal::Dom { value, sort, ..dm },
            );
            let bt = drop_go(tc, cod.body.term, d + 1)?;
            let bs = drop_sort(tc, cod.body.sort, d + 1)?;
            tc.st.terms.pi(
                Tier::Scratch,
                dom,
                Abs {
                    body: Type { sort: bs, term: bt },
                    ..cod
                },
            )
        }
        Term::Sort(s) => {
            let s = drop_sort(tc, s, d + 1)?;
            tc.st.terms.sort_term(Tier::Scratch, s)
        }
        Term::Level(l) => {
            let l = drop_level(tc, l, d + 1)?;
            tc.st.terms.level_term(Tier::Scratch, l)
        }
        Term::DontCare(u) => {
            let u = drop_go(tc, u, d + 1)?;
            tc.st.terms.dont_care(Tier::Scratch, u)
        }
        Term::Lit(_) | Term::Dummy(..) => t,
    };
    drop_step(tc, rebuilt)
}

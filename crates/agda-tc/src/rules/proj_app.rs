//! Overloaded projection applications: `checkProjApp`, `inferProjApp` and
//! `inferOrCheckProjApp(ToKnownPrincipalArg)` (`Rules/Application.hs:1333-1600`).
//!
//! A sibling of [`crate::rules::application`] rather than a part of it only to
//! keep that file's size in check; the spine machinery it calls is there.
//!
//! # Why this refuses more than upstream does
//!
//! Disambiguation decides which *definition* a name means, and a wrong pick
//! can type-check the wrong program.  Each step below either reproduces
//! upstream's filter or refuses (`NotImplemented`); in particular:
//!
//! * upstream's `catchError` around `projectTyped` turns any error into "not
//!   this candidate".  An error here might be this port's own rather than
//!   upstream's, and dropping a candidate is the direction that can leave one
//!   survivor where upstream had two, so errors propagate;
//! * within one `groupOn fst` group upstream takes the first name in scope
//!   order; a group of *different* names is refused unless the choice
//!   provably cannot matter (every member agrees on what explicit parameters
//!   are checked against, and
//!   projects to the same term at the same type).

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::{self, NamedArg};

use crate::monad::base::{Comparison, Tc, TCErr, TCM};
use crate::monad::state::{ArgsContinuation, Defn, HeadApp, TypeCheckingProblem};
use crate::rules::application::{
    check_arguments_e, check_head_application, persist_elims, postpone_args, CheckedTarget,
};
use crate::rules::{apply_head, term, ExpandHidden};
use crate::syntax_internal::{Blocker, Elim, Term, TermId, Tier, Type};

/// `refuseProj*` (`Rules/Application.hs:1588-1600`):
/// `typeError $ AmbiguousOverloadedProjection ds reason`.
fn refuse_proj<T>(tc: &mut Tc<'_>, ds: &a::name::AmbiguousQName, why: &'static str) -> TCM<T> {
    // The reason is upstream's `Doc`; only the tag is printed here.
    let _ = why;
    let first = ds.get_ambiguous().into_iter().next();
    let Some(q) = first else {
        return crate::monad::base::impossible();
    };
    let qid = tc.st.terms.intern_qname(q);
    crate::rules::type_error(tc, crate::monad::base::TypeError::AmbiguousOverloadedProjection(qid))
}

/// Could upstream's `makeProjection` have made the function `d`
/// projection-like for the record `q`?  `candidateArgs` only ever picks an
/// argument whose type is headed by a data or record name, so a function
/// none of whose argument types reduces to `q …` cannot be one.  Anything
/// else -- including a definition this port cannot read -- answers `true`.
///
/// Errors from the reduction are rolled back and answer `true`: the caller
/// refuses on `true`, which is the over-rejecting direction.
fn may_be_projection_like_for(
    tc: &mut Tc<'_>,
    d: crate::syntax_internal::QNameId,
    q: crate::syntax_internal::QNameId,
) -> bool {
    let Some(def) = tc.st.def_id(d).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
        return true;
    };
    if !matches!(def.the_def, Defn::Function(_)) {
        return false;
    }
    let ty = def.ty.get();
    let (tel, _) = crate::telescope::tele_view(&mut tc.st.terms, ty);
    let r = crate::monad::base::try_speculative(tc, |tc| {
        let mut prefix = crate::syntax_internal::Tele { entries: Vec::new() };
        for e in &tel.entries {
            let dt = term::dom_type(tc, e.dom);
            let p = prefix.clone();
            let head = tc.in_top_context(|tc| {
                tc.add_context_tele(&p, |tc| crate::reduce::whnf(tc, dt.term))
            })?;
            if let Term::Def(h, _) = tc.st.terms.view(head.ignore()) {
                if h == q {
                    return Ok(true);
                }
            }
            prefix.entries.push(*e);
        }
        Ok(false)
    });
    // A refusal answers `true` too: the caller refuses on it.
    !matches!(r, Ok(Some(false)))
}

/// `isRecordType t` (`TypeChecking/Records.hs`'s `tryRecordType`):
/// `ifBlocked t` (a bare meta included) is `Nothing`, as is any head that is
/// not a record visible here.
fn is_record_type_name(tc: &mut Tc<'_>, t: Type) -> TCM<Option<crate::syntax_internal::QNameId>> {
    Ok(is_record_type(tc, t)?.map(|(r, _)| r))
}

/// [`is_record_type_name`] with the record's arguments (`pars`).
fn is_record_type(
    tc: &mut Tc<'_>,
    t: Type,
) -> TCM<Option<(crate::syntax_internal::QNameId, Vec<TermId>)>> {
    let b = crate::reduce::whnf(tc, t.term)?;
    if let crate::syntax_internal::Blocked::Blocked(..) = b {
        return Ok(None);
    }
    let v = b.ignore();
    let Term::Def(r, _) = tc.st.terms.view(v) else {
        return Ok(None);
    };
    match crate::opacity::visible_defn(tc.st, &tc.env, r) {
        Some(Defn::Record(_)) => {}
        _ => return Ok(None),
    }
    // `fromMaybe __IMPOSSIBLE__ $ allApplyElims es`.
    let Some(vs) = crate::conversion::all_apply_elims(tc.st.terms.spine(v)) else {
        return crate::monad::base::impossible();
    };
    // Promoted: they outlive the argument checks `checkKnownArguments` runs.
    let pars = vs.iter().map(|(_, x)| tc.st.terms.promote(*x).get()).collect();
    Ok(Some((r, pars)))
}

/// `checkKnownArguments args vs t` (`Rules/Term.hs:1822-1859`): check
/// user-supplied parameters whose values are already known (the record's
/// parameters, read off the principal argument's type) and equate each with
/// its known value.  `vs` and `t` are walked together; an argument skips the
/// known values whose domain it does not `fittingNamedArg`.
fn check_known_arguments(
    tc: &mut Tc<'_>,
    args: &[&NamedArg<a::Expr>],
    vs: &[TermId],
    t: Type,
) -> TCM<()> {
    let mut vs = vs;
    let mut t = t;
    for arg in args {
        // `setCurrentRange arg $ checkKnownArgument arg vs t`: the two places
        // below that can raise run at the argument's range.
        let r = crate::monad::base::CallRange::of(agda_syntax::position::HasRange::range(*arg));
        loop {
            let Some((&v, rest)) = vs.split_first() else {
                // `typeError $ InvalidProjectionParameter arg`.
                return tc.trace_range(r, |tc| {
                    crate::rules::type_error(
                        tc,
                        crate::monad::base::TypeError::InvalidProjectionParameter,
                    )
                });
            };
            vs = rest;
            // `mustBePi t`.
            let tr = crate::reduce::reduce(tc, t.term)?;
            let Term::Pi(dom, cod) = tc.st.terms.view(tr) else {
                return crate::monad::base::impossible();
            };
            let a_ty = term::dom_type(tc, dom);
            let t_next = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, v);
            // `fittingNamedArg arg dom`, with the binder name standing in for
            // an absent `domName` (see `application::dom_label`).
            let h = tc.st.terms.arg_info(tc.st.terms.dom(dom).info).hiding;
            let fits = if !common::same_hiding(&h, &arg.info.hiding) {
                false
            } else if common::visible(&arg.info.hiding) {
                true
            } else {
                match common::bare_name_of(*arg) {
                    None => true,
                    Some(x) => x == crate::rules::application::dom_label(tc, dom, cod.name),
                }
            };
            t = t_next;
            if fits {
                // `u <- checkNamedArg arg a; equalTerm a u v`.
                tc.trace_range(r, |tc| {
                    let u = term::check_named_arg(tc, arg, a_ty)?;
                    crate::conversion::equal_term(tc, a_ty, u, v)
                })?;
                break;
            }
        }
    }
    Ok(())
}

/// `(defType, isProjection_ . theDef)` of a name visible here; `None` is a
/// name this port has no visible `Definition` for.
fn def_type_and_projection(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
) -> Option<(Type, Option<crate::monad::state::Projection>)> {
    let d = tc.st.def_id(f).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))?;
    let p = match &d.the_def {
        Defn::Function(fd) => fd.projection.as_deref().cloned(),
        _ => None,
    };
    Some((d.ty.get(), p))
}

/// `getDefType f t` (`TypeChecking/Records.hs:305`), with its
/// `origProjection` (issue #1973: a module copy of a projection expects the
/// parameters of the *unreduced* record type, which `t` no longer is, so the
/// original projection's type is the one instantiated) and its
/// `eligibleForProjectionLike` check on the head of `t`.
///
/// Not [`crate::conversion::elims::def_type_at`], which has neither.
/// `t` must be reduced (upstream's precondition).
fn get_def_type_orig(
    tc: &mut Tc<'_>,
    f: crate::syntax_internal::QNameId,
    t: Type,
) -> TCM<Option<Type>> {
    let Some((ty0, p0)) = def_type_and_projection(tc, f) else {
        return Err(TCErr::NotImplemented(
            "a candidate of an overloaded projection has no visible Definition here",
        ));
    };
    // `origProjection f`.
    //
    // # Deviation: a copied projection-*like* function reads its original too
    //
    // Upstream's `origProjection` falls back to `f` itself when `projProper
    // = Nothing`, and then takes `projIndex f - 1` parameters from `t` for
    // `defType f`.  For a module copy `y` of a projection-like `x` made under
    // a telescope whose length differs from the number of arguments the
    // application supplied, that count and that type do not line up with the
    // arguments of `t` (which are `x`'s parameters).  `y es` and `x es` are
    // the same term up to `y`'s one clause, so `x`'s type at `x`'s parameters
    // is the type of the rest of the spine, and is what is used here.
    let p0 = match p0 {
        Some(p) if p.orig.is_none() && p.like_orig.is_some_and(|x| x != f) => {
            let x = p.like_orig.expect("guarded");
            match def_type_and_projection(tc, x) {
                Some((tx, Some(px))) if px.orig.is_none() => {
                    return get_def_type_orig_at(tc, tx, px, t);
                }
                _ => {
                    return Err(TCErr::NotImplemented(
                        "the original of a copied projection-like function is not \
                         projection-like here",
                    ))
                }
            }
        }
        p => p,
    };
    let (a, mp) = match p0 {
        Some(p) if p.orig.is_some() && p.orig != Some(f) => {
            let f1 = p.orig.expect("guarded");
            match def_type_and_projection(tc, f1) {
                Some(x) => x,
                None => {
                    return Err(TCErr::NotImplemented(
                        "the original of a copied projection has no visible Definition here",
                    ))
                }
            }
        }
        p => (ty0, p),
    };
    let Some(p) = mp else {
        return Ok(Some(a));
    };
    get_def_type_orig_at(tc, a, p, t)
}

/// The `caseMaybe mp fallback` half of [`get_def_type_orig`]: instantiate
/// `a` (the original's type) at the parameters `t` supplies.
fn get_def_type_orig_at(
    tc: &mut Tc<'_>,
    a: Type,
    p: crate::monad::state::Projection,
    t: Type,
) -> TCM<Option<Type>> {
    if p.index == 0 {
        return Ok(Some(a));
    }
    let npars = (p.index - 1) as usize;
    let Term::Def(d, _) = tc.st.terms.view(t.term) else {
        // `failNotDef`: `Nothing`, except `Just __DUMMY_TYPE__` for a
        // `Dummy`, which this port does not reproduce.
        if let Term::Dummy(..) = tc.st.terms.view(t.term) {
            return Err(TCErr::NotImplemented("getDefType at a Dummy type"));
        }
        return Ok(None);
    };
    // `eligibleForProjectionLike d`.
    let eligible = match crate::opacity::visible_defn(tc.st, &tc.env, d) {
        Some(Defn::Datatype(_) | Defn::Record(_) | Defn::Axiom { .. } | Defn::DataOrRecSig { .. }) => {
            true
        }
        Some(Defn::AbstractDefn(inner)) => matches!(
            *inner,
            Defn::Datatype(_) | Defn::Record(_) | Defn::Axiom { .. } | Defn::DataOrRecSig { .. }
        ),
        Some(_) => false,
        None => {
            return Err(TCErr::NotImplemented(
                "getDefType: the principal argument's type head has no visible Definition",
            ))
        }
    };
    if !eligible {
        return Ok(None);
    }
    // `pars = mustAllApplyElims $ take npars es`.
    let es: Vec<Elim> = tc.st.terms.spine(t.term).to_vec();
    let take = &es[..npars.min(es.len())];
    let Some(pars) = crate::conversion::all_apply_elims(take) else {
        return crate::monad::base::impossible();
    };
    if pars.len() < npars {
        return Ok(None);
    }
    // # Deviation: a candidate of another record is dropped *before* `piApply`
    //
    // This function's only caller is the candidate loop of
    // `inferOrCheckProjAppToKnownPrincipalArg`, which keeps a candidate only
    // if its principal domain is the record `q` of `t`
    // (`guard (q == q')`, `Rules/Application.hs:1528`).  Upstream reaches that
    // guard with `a `piApplyM` pars` built from *`t`'s* parameters even for a
    // candidate of another record -- an ill-typed instantiation, harmless
    // there only because Haskell never forces the codomain.  Substituting
    // eagerly is not harmless: with `open Σω` beside `Σ`, `Σω.snd`'s
    // `B (p .fst)` received `Σ`'s level parameter for `B` and
    // `apply_elims` aborted on eliminating a `Level` (ccl
    // `Cubical.Categories.LocallySmall.Category.Base`, `inv .snd .fst`).
    // When the principal domain is, before any substitution, a data or
    // record type other than `d`, substitution cannot change its head, so
    // the guard fails for certain; answer `Nothing` now, which the caller
    // treats exactly as that failed guard.
    if principal_domain_head_differs(tc, a, npars, d) {
        return Ok(None);
    }
    let vs: Vec<TermId> = pars.iter().map(|(_, v)| *v).collect();
    match crate::telescope::pi_apply_m(tc, a, &vs)? {
        Some(t) => Ok(Some(t)),
        // `piApplyM` on too few `Pi`s is `__IMPOSSIBLE__` upstream.
        None => crate::monad::base::impossible(),
    }
}

/// Is the domain of `a`'s `npars`-th `Pi` (the principal argument's type,
/// read *without* substituting the parameters) headed by a data or record
/// type other than `d`?  Reads the stored `Pi` chain only; any other shape
/// (a variable or function head, a type that needs reducing to show its
/// `Pi`s) answers `false`, i.e. "not known to differ".
fn principal_domain_head_differs(
    tc: &mut Tc<'_>,
    a: Type,
    npars: usize,
    d: crate::syntax_internal::QNameId,
) -> bool {
    let mut t = a.term;
    for i in 0..=npars {
        let Term::Pi(dom, cod) = tc.st.terms.view(t) else {
            return false;
        };
        if i < npars {
            t = cod.body.term;
            continue;
        }
        let dt = tc.st.terms.dom(dom).value;
        let Term::Def(h, _) = tc.st.terms.view(dt) else {
            return false;
        };
        if h == d {
            return false;
        }
        return matches!(
            crate::opacity::visible_defn(tc.st, &tc.env, h),
            Some(Defn::Datatype(_) | Defn::Record(_))
        );
    }
    false
}

/// `projectTyped v t o f` (`TypeChecking/Records.hs:388`): the principal
/// domain, the projected value (`applyDef o f`) and its type.
fn project_typed_dom(
    tc: &mut Tc<'_>,
    v: TermId,
    t: Type,
    o: common::ProjOrigin,
    f: crate::syntax_internal::QNameId,
) -> TCM<Option<(Type, TermId, Type)>> {
    let Some(tf) = get_def_type_orig(tc, f, t)? else {
        return Ok(None);
    };
    // `ifNotPiType tf (const Nothing)`: reduces first.
    let tfr = crate::reduce::reduce(tc, tf.term)?;
    let Term::Pi(dom, cod) = tc.st.terms.view(tfr) else {
        return Ok(None);
    };
    let dom_ty = term::dom_type(tc, dom);
    // `applyDef o f (argFromDom dom $> v)`.
    let u = match def_type_and_projection(tc, f).and_then(|(_, p)| p) {
        Some(crate::monad::state::Projection {
            orig: Some(orig),
            index,
            ..
        }) if index > 0 => {
            crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v, &[Elim::Proj(o, orig)])
        }
        _ => {
            let info = tc.st.terms.dom(dom).info;
            tc.st.terms.def(Tier::Scratch, f, &[Elim::Apply(info, v)])
        }
    };
    let tb = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, v);
    Ok(Some((dom_ty, u, tb)))
}

/// `inferProjApp e o ds hd args` (`Rules/Application.hs:1335`).
pub(crate) fn infer_proj_app(
    tc: &mut Tc<'_>,
    o: common::ProjOrigin,
    ds: &a::name::AmbiguousQName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
) -> TCM<(TermId, Type)> {
    let (v, t, _) = infer_or_check_proj_app(tc, o, ds, hd, args, None)?;
    Ok((v, t))
}

/// `checkProjAppToKnownPrincipalArg cmp e o ds hd args t k v0 pt patm`
/// (`Rules/Application.hs:1364`): the resumption of a postponed
/// [`TypeCheckingProblem::CheckProjAppToKnownPrincipalArg`].
#[allow(clippy::too_many_arguments)]
pub(crate) fn check_proj_app_to_known_principal_arg(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
    k: usize,
    v0: TermId,
    pt: Type,
    patm: (Vec<Elim>, Type),
) -> TCM<TermId> {
    let a::Expr::Proj(p) = term::scoped_expr(hd) else {
        return crate::monad::base::impossible();
    };
    let (o, ds) = (p.origin, p.name.clone());
    let (v, ti, target) =
        infer_or_check_proj_app_known(tc, o, &ds, hd, args, Some((cmp, t)), cmp, k, v0, pt, Some(patm))?;
    coerce_checked(tc, cmp, target, v, ti, t)
}

/// `checkProjApp cmp e o ds hd args t` (`Rules/Application.hs:1343`).
pub(crate) fn check_proj_app(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    o: common::ProjOrigin,
    ds: &a::name::AmbiguousQName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    t: Type,
) -> TCM<TermId> {
    let (v, ti, target) = infer_or_check_proj_app(tc, o, ds, hd, args, Some((cmp, t)))?;
    coerce_checked(tc, cmp, target, v, ti, t)
}

/// `coerce' cmp targetCheck v ti t`.
fn coerce_checked(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    target: CheckedTarget,
    v: TermId,
    ti: Type,
    t: Type,
) -> TCM<TermId> {
    match target {
        CheckedTarget::NotChecked => crate::conversion::coerce(tc, cmp, v, ti, t),
        CheckedTarget::Checked(None) => Ok(v),
        CheckedTarget::Checked(Some(pid)) => crate::meta_vars::block_term_on_problem(tc, t, v, pid),
    }
}

/// `inferOrCheckProjApp e o ds hd args mt` (`Rules/Application.hs:1373`).
///
/// "The overloaded projection is disambiguated by inferring the type of its
/// principal argument, which is the first visible argument."
fn infer_or_check_proj_app(
    tc: &mut Tc<'_>,
    o: common::ProjOrigin,
    ds: &a::name::AmbiguousQName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    mt: Option<(Comparison, Type)>,
) -> TCM<(TermId, Type, CheckedTarget)> {
    let cmp = mt.map_or(Comparison::CmpEq, |(c, _)| c);
    let first_visible = args
        .iter()
        .position(|a| common::visible(&a.info.hiding));
    match first_visible {
        // Case: we have no visible argument to the projection.
        None => {
            let Some((cmp, t)) = mt else {
                return refuse_proj(tc, ds,
                    "an overloaded projection that is not applied to a visible \
                     argument, in inference position (upstream: \
                     AmbiguousOverloadedProjection)",
                );
            };
            // `postpone b`: `CheckExpr cmp e t`, with `e` the application
            // rebuilt from its view.
            let postpone = |tc: &mut Tc<'_>, b: Blocker| -> TCM<(TermId, Type, CheckedTarget)> {
                let e = agda_syntax::abstract_syntax::views::un_app_view(
                    agda_syntax::abstract_syntax::views::AppView_ {
                        head: hd.clone(),
                        args: args.iter().map(|a| (*a).clone()).collect(),
                    },
                );
                let expr = tc.st.exprs.intern(&e);
                let ty = tc.st.terms.promote_ty(t);
                let v = crate::rules::postpone_type_checking_problem(
                    tc,
                    TypeCheckingProblem::CheckExpr { cmp, expr, ty },
                    b,
                )?;
                Ok((v, t, CheckedTarget::NotChecked))
            };
            // `TelV _ptel core <- telViewUpTo' (-1) (not . visible) t`.
            let (_, core) = tel_view_up_to_hidden(tc, t)?;
            // The rest runs under `_ptel`'s binders, like upstream's (which
            // does not `addContext` either: only names and blockers come out).
            let cb = crate::reduce::whnf(tc, core.term)?;
            if let crate::syntax_internal::Blocked::Blocked(b, _) = cb {
                return postpone(tc, b);
            }
            let core_v = cb.ignore();
            if let Term::MetaV(m, _) = tc.st.terms.view(core_v) {
                return postpone(tc, Blocker::UnblockOnMeta(m));
            }
            let Term::Pi(dom, _) = tc.st.terms.view(core_v) else {
                return refuse_proj(tc, ds,
                    "an overloaded projection that is not applied to a visible \
                     argument, at a non-function type (upstream: \
                     AmbiguousOverloadedProjection)",
                );
            };
            let dt = term::dom_type(tc, dom);
            let db = crate::reduce::whnf(tc, dt.term)?;
            if let crate::syntax_internal::Blocked::Blocked(b, _) = db {
                return postpone(tc, b);
            }
            let dv = db.ignore();
            if let Term::MetaV(m, _) = tc.st.terms.view(dv) {
                return postpone(tc, Blocker::UnblockOnMeta(m));
            }
            let ta = Type { sort: dt.sort, term: dv };
            let Some(r) = is_record_type_name(tc, ta)? else {
                return refuse_proj(tc, ds,
                    "an overloaded projection whose principal argument type is \
                     not a record type (upstream: AmbiguousOverloadedProjection)",
                );
            };
            let fields: Vec<crate::syntax_internal::QNameId> =
                match crate::opacity::visible_defn(tc.st, &tc.env, r) {
                    Some(Defn::Record(rd)) => rd.fields.iter().map(|f| f.thing).collect(),
                    _ => return crate::monad::base::impossible(),
                };
            // `forMaybe fs $ \ f -> Fold.find (unDom f ==) (getAmbiguous ds)`.
            let mut hits: Vec<a::name::QName> = Vec::new();
            for f in fields {
                for q in ds.get_ambiguous() {
                    if tc.st.terms.intern_qname(q.clone()) == f {
                        hits.push(q);
                        break;
                    }
                }
            }
            match &hits[..] {
                [] => refuse_proj(tc, ds,
                    "an overloaded projection with no matching candidate (upstream: \
                     AmbiguousOverloadedProjection)",
                ),
                [d] => {
                    // `storeDisambiguatedProjection d` (`Rules/Application.hs:1430`).
                    crate::interaction::highlighting::store_disambiguated_projection(tc, d);
                    let hd1 = a::Expr::Proj(Box::new(a::expr::Proj {
                        origin: o,
                        name: a::name::AmbiguousQName::unambiguous(d.clone()),
                    }));
                    let v = check_head_application(tc, cmp, t, &hd1, args)?;
                    Ok((v, t, CheckedTarget::Checked(None)))
                }
                _ => crate::monad::base::impossible(),
            }
        }
        // Case: we have a visible argument.
        Some(k) => {
            let (v0, ta) = term::infer_expr(tc, &args[k].thing.thing)?;
            infer_or_check_proj_app_known(tc, o, ds, hd, args, mt, cmp, k, v0, ta, None)
        }
    }
}

/// `telViewUpTo' (-1) (not . visible) t`, returning only the core.
fn tel_view_up_to_hidden(tc: &mut Tc<'_>, t: Type) -> TCM<(usize, Type)> {
    let mut t = t;
    let mut k = 0usize;
    loop {
        let r = crate::reduce::reduce(tc, t.term)?;
        t = Type { sort: t.sort, term: r };
        let Term::Pi(d, cod) = tc.st.terms.view(r) else {
            return Ok((k, t));
        };
        let h = tc.st.terms.arg_info(tc.st.terms.dom(d).info).hiding;
        if common::visible(&h) {
            return Ok((k, t));
        }
        t = if cod.is_no_abs() {
            let rho = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
        k += 1;
    }
}

/// `inferOrCheckProjAppToKnownPrincipalArg e o ds hd args mt k v0 ta mpatm`
/// (`Rules/Application.hs:1471`).  `patm` is `Some` when a postponed problem
/// is picked up again: the metas made for the principal argument's hidden
/// arguments the first time are reused (issue #4924).
#[allow(clippy::too_many_arguments)]
pub(crate) fn infer_or_check_proj_app_known(
    tc: &mut Tc<'_>,
    o: common::ProjOrigin,
    ds: &a::name::AmbiguousQName,
    hd: &a::Expr,
    args: &[&NamedArg<a::Expr>],
    mt: Option<(Comparison, Type)>,
    cmp: Comparison,
    k: usize,
    v0: TermId,
    pt: Type,
    patm: Option<(Vec<Elim>, Type)>,
) -> TCM<(TermId, Type, CheckedTarget)> {
    // `implicitArgs (-1) (not . visible) ta`, or the metas from last time.
    let (vargs, ta) = match patm {
        Some(p) => p,
        None => crate::instance_arguments::implicit_args(tc, pt)?,
    };
    let v = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v0, &vargs);
    // `ifBlocked ta (\ m _ -> postpone m patm)`.
    let tb_ = crate::reduce::whnf(tc, ta.term)?;
    let blocker = match &tb_ {
        crate::syntax_internal::Blocked::Blocked(b, _) => Some(b.clone()),
        crate::syntax_internal::Blocked::NotBlocked(_, x) => match tc.st.terms.view(*x) {
            Term::MetaV(m, _) => Some(Blocker::UnblockOnMeta(m)),
            _ => None,
        },
    };
    if let Some(b) = blocker {
        let tcty = match mt {
            Some((_, t)) => t,
            None => term::new_type_meta(tc)?,
        };
        let head = tc.st.exprs.intern(hd);
        let owned: Vec<NamedArg<a::Expr>> = args.iter().map(|x| (*x).clone()).collect();
        let args_ref = tc.st.exprs.intern_args(&owned);
        let p = TypeCheckingProblem::CheckProjAppToKnownPrincipalArg {
            cmp,
            head,
            args: args_ref,
            ty: tc.st.terms.promote_ty(tcty),
            k: k as u32,
            v0: tc.st.terms.promote(v0),
            pt: tc.st.terms.promote_ty(pt),
            vargs: persist_elims(tc, &vargs),
            ta: tc.st.terms.promote_ty(ta),
        };
        let v = crate::rules::postpone_type_checking_problem(tc, p, b)?;
        return Ok((v, tcty, CheckedTarget::NotChecked));
    }
    let ta = Type { sort: ta.sort, term: tb_.ignore() };
    let Some(q) = is_record_type_name(tc, ta)? else {
        return refuse_proj(tc, ds,
            "an overloaded projection whose principal argument is not of a \
             record type (upstream: AmbiguousOverloadedProjection)",
        );
    };

    // `cands <- List1.groupOn fst . List1.catMaybes <$> mapM (runMaybeT . try) (getAmbiguous ds)`.
    // `(orig, d, dom-record, u, tb)` per surviving candidate.
    let mut cands: Vec<(crate::syntax_internal::QNameId, a::name::QName, TermId, Type, Vec<TermId>)> = Vec::new();
    for dq in ds.get_ambiguous() {
        let d = tc.st.terms.intern_qname(dq.clone());
        let Some((_, isp)) = def_type_and_projection(tc, d) else {
            return Err(TCErr::NotImplemented(
                "a candidate of an overloaded projection has no visible Definition here",
            ));
        };
        // `orig = caseMaybe isP d projOrig`.  A projection-like function
        // (`projProper = Nothing`) is not created by this port.
        let orig = match &isp {
            Some(p) => match (p.orig, p.like_orig) {
                (Some(o1), _) => o1,
                // A projection-like function's `projOrig`.
                (None, Some(o1)) => o1,
                (None, None) => {
                    return Err(TCErr::NotImplemented(
                        "a projection-like candidate of an overloaded projection \
                         with no recorded projOrig",
                    ))
                }
            },
            None => d,
        };
        // A function that is not a projection here may be one upstream:
        // `makeProjection` (`TypeChecking/ProjectionLike.hs:251`), which is
        // not ported, runs on every function and on every module copy whose
        // projection got its record argument applied (`applySection`'s
        // `Left MaybeProjection`, `Monad/Signature.hs:737`, followed by
        // `makeProjection y` at `:655`) -- e.g. `IsGroup._.is-set`, the
        // composition `open IsMonoid isMonoid public` re-exports.  Upstream
        // then reads its principal argument through `getDefType`'s
        // `projIndex` and keeps it as a candidate of record `q`; this port
        // would read its first (hidden) parameter, find no record, and drop
        // it.  Dropping it can turn upstream's single answer into
        // "no matching candidate" (a wrong `AmbiguousOverloadedProjection`,
        // ccl `Cubical.Algebra.AbGroup.Base`'s `grp .is-set`), or upstream's
        // two groups into one (a wrong accept).  So a non-projection function
        // with an argument of type `q …` -- the one shape `candidateArgs` can
        // make projection-like for `q` -- is a refusal *when this port would
        // drop it*.  When it is kept (its first argument is the principal
        // one, as `Succeed/Issue2422`'s `S._.f : S → A`), `projIndex` is 1,
        // no parameter is dropped, and upstream reads the same domain.
        //
        // With `makeProjection` ported
        // ([`crate::projection_like::make_projection`]), a non-projection
        // candidate is only a risk when the reason it is not projection-like
        // here is not upstream's: this port's own restrictions
        // (`Decision::No { port_only: true }`), or a definition that *would*
        // be made projection-like now but was not (one read from an interface
        // written before makeProjection ran).  Under `--no-projection-like` upstream
        // makes nothing projection-like either, so there is no risk.
        let pl_risk = isp.is_none()
            && tc.st.pragma_options().projection_like
            && may_be_projection_like_for(tc, d, q)
            && !matches!(
                crate::projection_like::decide_projection_like(tc, d),
                Ok(crate::projection_like::Decision::No { port_only: false, .. })
            );
        if pl_risk && std::env::var_os("RAGDA_PROJECTION_LIKE_TRACE").is_some() {
            let dec = crate::projection_like::decide_projection_like(tc, d);
            eprintln!(
                "tc.proj.like: overloaded candidate {} for {}: {:?}",
                tc.st.terms.qname(d),
                tc.st.terms.qname(q),
                dec.map_err(|_| ())
            );
        }
        let dropped = |pl_risk: bool| -> TCM<()> {
            if pl_risk {
                return Err(TCErr::NotImplemented(
                    "a candidate of an overloaded projection that upstream may have made \
                     projection-like (TypeChecking/ProjectionLike.hs makeProjection is not \
                     ported)",
                ));
            }
            Ok(())
        };
        // `MaybeT (projectTyped v ta o d `catchError` \ _ -> return Nothing)`.
        // Upstream turns *any* error into "not this candidate".  An error here
        // might be this port's own and not upstream's, and dropping a
        // candidate is the direction that can leave one where upstream had
        // two, so every error is a refusal instead.
        let Some((dom_ty, u, tb)) = project_typed_dom(tc, v, ta, o, d)? else {
            dropped(pl_risk)?;
            continue;
        };
        // `(q', pars, _) <- MaybeT $ isRecordType $ unDom dom; guard (q == q')`.
        let pars = match is_record_type(tc, dom_ty)? {
            Some((q1, pars)) if q1 == q => pars,
            _ => {
                dropped(pl_risk)?;
                continue;
            }
        };
        // `guard =<< do isNothing <$> do lift $ checkModality' d def`.
        let modality = tc
            .st
            .def_id(d)
            .and_then(|i| tc.st.definition(i))
            .map(|df| df.modality.clone());
        if let Some(m) = modality {
            match crate::rules::modality::check_definition_modality(tc, &dq, &m, isp.is_some()) {
                Ok(()) => {}
                Err(TCErr::TypeError(_)) => continue,
                Err(e) => return Err(e),
            }
        }
        cands.push((orig, dq.clone(), u, tb, pars));
    }
    // `groupOn fst`: candidates with the same original projection are one
    // group.  Two different originals are two groups however they are
    // ordered, so that verdict is order-independent; within one group
    // upstream takes the *first*, which depends on the order of
    // `getAmbiguous`, so a group of different names is refused rather than
    // trusted to this port's order.
    let Some((orig0, d0, u, tb, pars)) = cands.first().cloned() else {
        return refuse_proj(tc, ds,
            "an overloaded projection with no matching candidate (upstream: \
             AmbiguousOverloadedProjection)",
        );
    };
    if cands.iter().any(|(o1, _, _, _, _)| *o1 != orig0) {
        return refuse_proj(tc, ds,
            "an overloaded projection with several matching candidates (upstream: \
             AmbiguousOverloadedProjection)",
        );
    }
    // Which name of the group is picked matters only through what it feeds
    // forward: `u` and `tb` (from `projectTyped`, which goes through
    // `origProjection`/`projOrig` and so usually agrees across the group),
    // and `tfull` for `checkKnownArguments`.  So the order is irrelevant —
    // and the first is taken, as upstream — exactly when there are no
    // explicit parameters and every member yields the same `u` and `tb`
    // (compared as hash-consed persistent terms).  `Fail/Issue1944-instance`'s
    // `open Testable {{...}}; open Testable` is that case.
    //
    // `u` is compared after `reduceDefCopies` (`Reduce.hs:880`): members of
    // one group are module-application copies of the same original, so their
    // `u`s are `copy₁ v` and `copy₂ v`, which differ only by copy
    // indirections -- inline, always-unfolding definitions whose unfolding
    // the reducer takes as a δ-step.  agda-categories' `Categories.Diagram.End`
    // (`wedge.dinatural.α` from `module wedge = Wedge wedge` beside
    // `Wedge.dinatural.α` from `open Wedge`) is that case.  A copy that does
    // not unfold here (`None`) is not compared, and the group is refused.
    let same_result = |tc: &mut Tc<'_>,
                       cands: &[(_, a::name::QName, TermId, Type, Vec<TermId>)]|
     -> TCM<bool> {
        let mut key = None;
        for (_, _, u1, tb1, _) in cands {
            let Some(u1) = crate::projection_like::reduce_def_copies(tc, *u1)? else {
                return Ok(false);
            };
            let k = (
                tc.st.terms.promote(u1).get(),
                tc.st.terms.promote(tb1.term).get(),
                tc.st.terms.promote_sort(tb1.sort),
            );
            // `Eq Term`, which ignores the spelling of a name's occurrence;
            // promoted handles carry it (t307), so equal handles are only
            // the fast path.
            match key {
                None => key = Some(k),
                Some(k0) if k0 == k => {}
                Some(k0)
                    if crate::rules::with::equal_sy(&tc.st.terms, k0.0, k.0)
                        && crate::rules::with::equal_sy(&tc.st.terms, k0.1, k.1)
                        && crate::rules::with::equal_sy_sort(&tc.st.terms, k0.2, k.2) => {}
                Some(_) => return Ok(false),
            }
        }
        Ok(true)
    };
    // With explicit parameters, `checkKnownArguments args0 pars tfull` also
    // reads the chosen name's `tfull`, but only its first `|pars|` domains
    // (hiding, name and type) and `pars`.  If those agree across the group,
    // so does everything `checkKnownArguments` does.
    let same_known_args = |tc: &mut Tc<'_>,
                           cands: &[(_, a::name::QName, TermId, Type, Vec<TermId>)]|
     -> TCM<bool> {
        let mut key: Option<(Vec<TermId>, Vec<(common::Hiding, agda_utils::Symbol, TermId)>)> = None;
        for (_, dq, _, _, pars) in cands {
            let Some((_, tfull, _, _)) = term::const_info(tc, dq)? else {
                return Ok(false);
            };
            let (tel, _) = crate::telescope::tele_view_up_to_m(tc, pars.len(), tfull)?;
            let mut doms = Vec::with_capacity(tel.entries.len());
            for e in &tel.entries {
                let h = tc.st.terms.arg_info(tc.st.terms.dom(e.dom).info).hiding;
                let n = crate::rules::application::dom_label(tc, e.dom, e.name);
                let ty = term::dom_type(tc, e.dom);
                let ty_i = crate::meta_vars::instantiate_full::instantiate_full(tc, ty.term)?;
                doms.push((h, n, tc.st.terms.promote(ty_i).get()));
            }
            let pars: Vec<TermId> = pars.iter().map(|&p| tc.st.terms.promote(p).get()).collect();
            let k1 = (pars, doms);
            let terms = &tc.st.terms;
            match &key {
                None => key = Some(k1),
                Some(k0) if *k0 == k1 => {}
                // `Eq Term` up to the occurrence's spelling (t307).
                Some(k0)
                    if k0.0.len() == k1.0.len()
                        && k0.0.iter().zip(&k1.0).all(|(a, b)| crate::rules::with::equal_sy(terms, *a, *b))
                        && k0.1.len() == k1.1.len()
                        && k0.1.iter().zip(&k1.1).all(|(a, b)| {
                            a.0 == b.0 && a.1 == b.1 && crate::rules::with::equal_sy(terms, a.2, b.2)
                        }) => {}
                Some(_) => return Ok(false),
            }
        }
        Ok(true)
    };
    if cands.iter().any(|(_, d1, _, _, _)| *d1 != d0)
        && !(same_result(tc, &cands)? && (k == 0 || same_known_args(tc, &cands)?))
    {
        return Err(TCErr::NotImplemented(
            "an overloaded projection whose surviving candidates are different \
             names for one original projection (upstream picks the first in \
             scope order, which this port does not vouch for)",
        ));
    }
    // `storeDisambiguatedProjection d` (`Rules/Application.hs:1553`).
    crate::interaction::highlighting::store_disambiguated_projection(tc, &d0);

    // `(args0, princArg : args') <- pure $ splitAt' k args;
    //  checkKnownArguments args0 pars tfull`.
    let (args0, rest) = args.split_at(k);
    let Some((princ, args1)) = rest.split_first() else {
        return crate::monad::base::impossible();
    };
    // `tfull <- typeOfConst d`: the instantiated type.
    let Some((_, tfull, _, _)) = term::const_info(tc, &d0)? else {
        return crate::monad::base::impossible();
    };
    check_known_arguments(tc, args0, &pars, tfull)?;
    // `fun = A.App (A.defaultAppInfo $ getRange (hd, args0, princArg))
    //   (A.unAppView $ A.Application hd args0) princArg`: the outer
    // application has the range of the three (the `CheckArguments fun …`
    // call's, which the `Interactive` highlighting level prints).
    let fun = {
        use agda_syntax::position::HasRange;
        let inner = agda_syntax::abstract_syntax::views::un_app_view(
            agda_syntax::abstract_syntax::views::AppView_ {
                head: hd.clone(),
                args: args0.iter().map(|a| (*a).clone()).collect(),
            },
        );
        let range = args0
            .iter()
            .fold(hd.range(), |r, a| r.fuse(&a.range()))
            .fuse(&princ.range());
        a::Expr::App(Box::new(a::expr::App {
            info: agda_syntax::info::default_app_info(range),
            fun: inner,
            arg: (*princ).clone(),
        }))
    };
    let u = tc.st.terms.promote(u);
    let target = mt.map(|(c, t)| (c, t));
    match check_arguments_e(tc, ExpandHidden::ExpandLast, &fun, args1, tb, target)? {
        Ok(st) => {
            // `checkHeadConstraints (u `applyE`) st`: the cubical side
            // conditions, which concern `A.Def` heads only.
            let v = apply_head(tc, HeadApp::Term(u), &st.elims)?;
            crate::rules::application::check_head_constraints(tc, HeadApp::Term(u), &[], &st)?;
            Ok((v, st.fun_type, st.checked))
        }
        Err(blocked) => {
            let tcty = match mt {
                Some((_, t)) => t,
                None => term::new_type_meta(tc)?,
            };
            let tail = &args1[args1.len() - blocked.remaining..];
            let v = postpone_args(
                tc,
                blocked,
                cmp,
                ExpandHidden::ExpandLast,
                &fun,
                tail,
                tcty,
                ArgsContinuation::CoerceHead(HeadApp::Term(u)),
            )?;
            Ok((v, tcty, CheckedTarget::NotChecked))
        }
    }
}

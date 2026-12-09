//! `Agda.TypeChecking.IApplyConfluence`: a clause that matches an interval
//! variable `i` must agree with the path's boundary at `i = i0` and `i = i1`.
//!
//! A clause `p i = e` for `p : x ≡ y` is two equations at once: the one the
//! user wrote, and the `IApply` reduction `p i0 ⟶ x` (resp. `y`) that every
//! path has (`reduceIApply`).  Unless `e[i0] = x` and `e[i1] = y`, the two
//! disagree and `p i0` has two normal forms; `bad : zero ≡ suc zero ; bad i =
//! zero` would prove `zero ≡ suc zero`.  This pass is the check that rules it
//! out, and it is the *only* one: nothing in `Rules/LHS.hs` or the coverage
//! checker looks at the boundary.
//!
//! # Over the covering clauses, as upstream
//!
//! The obligation is checked on `funCovering` -- the clauses the coverage
//! checker produced ([`crate::coverage::apply_cl`], stored in
//! [`TCState::covering`](crate::monad::state::TCState::covering)) -- and not
//! on the user's clauses.  The difference is the point once higher inductive
//! types can be matched on:
//!
//! ```agda
//! f : S¹ → Bool
//! f base = true
//! f x    = false
//! ```
//!
//! has no interval variable in any *user* clause.  Its covering clauses are
//! `f base = true` and `f (loop i) = false`, and the second disagrees with
//! `f base` at `i = i0`; that is the rejection.  A check over user clauses
//! accepts the program, and with it `true ≡ false` (`f (loop i)` is `false`,
//! `f (loop i0)` is `f base` is `true`).
//!
//! # A function with no covering clauses
//!
//! Upstream asserts it cannot have interval variables (`when (null cls && any
//! (not . null . iApplyVars . namedClausePats) cls') __IMPOSSIBLE__`).  Here
//! the one such shape is a *system* (`compileClauses Nothing`), whose clauses
//! split on faces, not on data.  For it the user clauses are checked -- a
//! covering clause is a substitution instance of its user clause, so that is
//! sound as long as coverage would not have split on a path constructor --
//! and a clause that *does* match on a constructor of a higher inductive type
//! is refused, because there the covering clauses are what matter and there
//! are none.

use agda_syntax::common::NamedArg;
use crate::monad::base::{Comparison, Tc, TCM};
use crate::monad::state::Defn;
use crate::syntax_internal::{
    Clause, DeBruijnPattern, Pattern, QNameId, Tier, Type,
};

/// `iApplyVars`: the de Bruijn indices of the interval variables a clause's
/// patterns bind, depth-first.  Iterative; pattern depth is user-sized.
pub(crate) fn iapply_vars(ps: &[NamedArg<DeBruijnPattern>]) -> Vec<u32> {
    let mut out = Vec::new();
    let mut work: Vec<&DeBruijnPattern> = ps.iter().rev().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::IApplyP(_, _, _, x) => out.push(x.index),
            Pattern::ConP(_, _, qs) | Pattern::DefP(_, _, qs) => {
                work.extend(qs.iter().rev().map(|q| &q.thing.thing));
            }
            _ => {}
        }
    }
    out
}

/// Does any pattern match on a constructor of a higher inductive type?
fn matches_hit_constructor(tc: &Tc<'_>, ps: &[NamedArg<DeBruijnPattern>]) -> bool {
    let mut work: Vec<&DeBruijnPattern> = ps.iter().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        if let Pattern::ConP(c, _, qs) = p {
            if crate::rules::data::cons_of_hit(tc, tc.st.terms.con_head(*c).name) {
                return true;
            }
            work.extend(qs.iter().map(|q| &q.thing.thing));
        }
    }
    false
}

/// Move a covering clause to the persistent tier, so that it survives until
/// `mutualChecks` reads it: the coverage checker builds it in scratch, which
/// is reclaimed between declarations.  The telescope goes through
/// `telePi`/`promote_ty`/`telViewUpTo`, as `rules::def`'s `build_clause` does.
pub(crate) fn promote_clause(tc: &mut Tc<'_>, cl: &Clause) -> TCM<Clause> {
    let n = cl.tel.len();
    let dummy = {
        let s = tc.st.terms.dummy_s(Tier::Scratch, agda_utils::intern("covering"));
        let t = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("covering"), &[]);
        Type { sort: s, term: t }
    };
    let full = crate::telescope::tele_pi(&mut tc.st.terms, Tier::Scratch, &cl.tel, dummy);
    let full = tc.st.terms.promote_ty(full).get();
    let (tel, _) = crate::telescope::tele_view_up_to(&mut tc.st.terms, n, full);
    if tel.len() != n {
        return crate::monad::base::impossible();
    }
    let named_pats = crate::rules::def::promote_patterns(tc, &cl.named_pats).into_boxed_slice();
    let body = cl.body.map(|b| tc.st.terms.promote(b).get());
    let ty = cl.ty.as_ref().map(|t| {
        agda_syntax::common::Arg::new(t.info.clone(), tc.st.terms.promote_ty(*t.un_arg()).get())
    });
    Ok(Clause {
        tel,
        named_pats,
        body,
        ty,
        ..cl.clone()
    })
}

/// `hasDefP`: an hcomp/transp-generated clause.
/// `not (null (iApplyVars ps))`.
pub(crate) fn has_iapply_vars(ps: &[NamedArg<DeBruijnPattern>]) -> bool {
    !iapply_vars(ps).is_empty()
}

pub(crate) fn has_def_p(ps: &[NamedArg<DeBruijnPattern>]) -> bool {
    let mut work: Vec<&DeBruijnPattern> = ps.iter().map(|p| &p.thing.thing).collect();
    while let Some(p) = work.pop() {
        match p {
            Pattern::DefP(..) => return true,
            Pattern::ConP(_, _, qs) => work.extend(qs.iter().map(|q| &q.thing.thing)),
            _ => {}
        }
    }
    false
}

/// `checkIApplyConfluence_ f` (`IApplyConfluence.hs:45`).
///
/// ```haskell
/// checkIApplyConfluence_ f = whenM (isJust <$> cubicalOption) $ do
///   inConcreteOrAbstractMode f $ \ d -> do
///   case theDef d of
///     Function{funClauses = cls', funCovering = cls} -> do
///       traceCall (CheckFunDefCall (getRange f) f False) $
///         forM_ cls $ checkIApplyConfluence f
///     _ -> return ()
/// ```
///
/// `cls` is `funCovering`; see the module header for a function without one.
/// The entry is dropped afterwards (`updateCovering (const [])`).
pub fn check_iapply_confluence_(tc: &mut Tc<'_>, f: QNameId) -> TCM<()> {
    if tc.st.pragma_options().cubical.is_none() {
        return Ok(());
    }
    // `__CRASH_WHEN__ "tc.cover.iapply.confluence.crash" 666`
    // (`IApplyConfluence.hs:52`): agda fails with an internal error here.
    if tc.st.pragma_options().crash_iapply_confluence {
        return Err(crate::monad::base::TCErr::NotImplemented(
            "__CRASH_WHEN__ tc.cover.iapply.confluence.crash 666 reached \
             (IApplyConfluence.hs:52): agda fails with an internal error here",
        ));
    }
    let Some(did) = tc.st.def_id(f) else {
        return Ok(());
    };
    let Some(def) = tc.st.definition(did) else {
        return Ok(());
    };
    // `inConcreteOrAbstractMode f $ \ d -> …`: the raw definition, and the
    // comparisons below run in `f`'s own abstract/opaque mode, so that an
    // abstract `f`'s clauses see the abstract definitions they were checked
    // against.
    let Defn::Function(fd) = &def.the_def else {
        return Ok(());
    };
    let user: Vec<Clause> = fd.clauses.to_vec();
    let cls: Vec<Clause> = match tc.st.covering.remove(&f) {
        Some(cov) => cov.to_vec(),
        None => {
            // No covering clauses: see the module header.
            if user.iter().any(|cl| matches_hit_constructor(tc, &cl.named_pats)) {
                return Err(crate::monad::base::TCErr::NotImplemented(
                    "IApply confluence of a definition that matches on a higher inductive \
                     type but has no covering clauses (a system, or a definition compiled \
                     without coverage)",
                ));
            }
            user
        }
    };
    crate::opacity::in_concrete_or_abstract_mode(tc, did, |tc| {
        // `traceCall (CheckFunDefCall (getRange f) f False) $ forM_ cls $
        // checkIApplyConfluence f`.
        crate::error_pretty::fun_def_call(tc, f, |tc| {
            for cl in &cls {
                // `checkIApplyConfluence`'s `setCurrentRange (clauseLHSRange
                // cl)`; the `CheckIApplyConfluence (getRange cl) …` call
                // around each face's comparison has the same range
                // (`getRange = clauseLHSRange`).
                let r = cl.lhs_range.clone();
                crate::error_pretty::set_range_call(
                    tc,
                    || r.clone(),
                    |tc| tc.trace_range(crate::monad::base::CallRange::of(r.clone()), |tc| check_iapply_confluence(tc, f, cl)),
                )?;
            }
            Ok(())
        })
    })
}

/// `checkIApplyConfluence f cl` (`IApplyConfluence.hs:70`).
///
/// ```haskell
/// checkIApplyConfluence f cl = case cl of
///   Clause {clauseBody = Nothing} -> return ()
///   Clause {clauseType = Nothing} -> __IMPOSSIBLE__
///   Clause {namedClausePats = ps} | hasDefP ps -> pure ()
///   cl@Clause { clauseTel = clTel, namedClausePats = ps
///             , clauseType = Just t, clauseBody = Just body } -> do
///       let trhs = unArg t
///       ps    <- normaliseProjP ps
///       ...
///       forM_ (iApplyVars ps) $ \ i -> do
///         unview <- intervalUnview'
///         let phi = unview $ IMax (argN $ unview (INeg $ argN $ var i)) $ argN $ var i
///         let es = patternsToElims ps
///         let lhs = Def f es
///         updateContext clSub (const clCxt) $
///           compareTermOnFace' k CmpEq phi trhs lhs body
/// ```
///
/// The context is the clause telescope, entered from the **top** context.
/// Upstream instead stays in the ambient (module-parameter) context and
/// re-indexes with `buildLHSSubstitutions`; here a stored clause is already
/// absolute -- `rules::def`'s `build_clause` prepends one variable pattern
/// per module parameter, and an extended lambda's clauses carry the lifted
/// context the same way -- so the top context plus `clauseTel` is the whole
/// of it, and the ambient context must *not* sit underneath.
///
/// `ps <- normaliseProjP ps` (`Records.hs:1040`): every `ProjP o d` becomes
/// `ProjP o (projOrig d)`.  It matters to the comparison: the left-hand side
/// at an endpoint is the endpoint *eliminated by the rest of the spine*, and
/// when that endpoint is a constructor (`c (mk a) (mk b) e i .fld`) `conApp`
/// finds the field by its original name (`Substitute.hs:109`).  A copattern
/// written with a copied projection (`SliceHom.S-hom` out of the module
/// application `Slice C c`) was left as the copy, and the reduction refused
/// ("a projection that is not a field of the constructor it eliminates",
/// `Cubical.Categories.Instances.SubObject`).
pub fn check_iapply_confluence(tc: &mut Tc<'_>, f: QNameId, cl: &Clause) -> TCM<()> {
    let Some(body) = cl.body else {
        return Ok(());
    };
    if has_def_p(&cl.named_pats) {
        return Ok(());
    }
    let is = iapply_vars(&cl.named_pats);
    if is.is_empty() {
        return Ok(());
    }
    let Some(t) = cl.ty.as_ref() else {
        return crate::monad::base::impossible();
    };
    let trhs: Type = *t.un_arg();
    // `clCxt <- inTopContext $ addContext clTel $ getContext`: the
    // `AddContext Telescope` instance goes `underAbstraction'`, whose
    // `realName s = if isNoName s then "x" else argNameToString s`
    // (`Monad/Context.hs:592`) names an unnamed binder `x` in the context
    // that the endpoints are printed in.
    let mut tel = cl.tel.clone();
    for e in &mut tel.entries {
        if agda_utils::resolve(e.name) == "_" {
            e.name = agda_utils::intern("x");
        }
    }
    // `normaliseProjP`.  A `ProjP` sits only at the top of a clause's pattern
    // list (see `rules::lhs`'s `split_rest`), so this is a flat pass.
    let mut ps = cl.named_pats.clone();
    for p in &mut ps {
        if let Pattern::ProjP(o, d) = &p.thing.thing {
            let (o, d) = (o.clone(), *d);
            let d = crate::monad::signature::get_original_projection(tc, d);
            p.thing.thing = Pattern::ProjP(o, d);
        }
    }
    tc.in_top_context(|tc| {
        tc.add_context_tele(&tel, |tc| {
            for i in is {
                let es = crate::rules::lhs::patterns_to_elims(tc, &ps)?;
                let lhs = tc.st.terms.def(Tier::Scratch, f, &es);
                let vi = tc.st.terms.var(Tier::Scratch, i, &[]);
                let nvi = crate::primitive::cubical::base::ineg(tc, vi)?;
                let phi = crate::primitive::cubical::base::imax(tc, nvi, vi)?;
                // `compareTermOnFace' k CmpEq phi trhs lhs body`, with `k`
                // tracing `CheckIApplyConfluence (getRange cl) f (applySubst
                // phi lhs) u_e v_e ty` around the comparison.
                crate::conversion::cubical::compare_term_on_face_k(
                    tc,
                    Comparison::CmpEq,
                    phi,
                    trhs,
                    lhs,
                    body,
                    &mut |tc, alpha, cmp, ty, u, v| {
                        let fn_ = crate::substitute::defer(&mut tc.st.terms, alpha, lhs);
                        crate::error_pretty::iapply_confluence_call(tc, f, fn_, u, v, |tc| {
                            crate::conversion::compare_term(tc, cmp, ty, u, v)
                        })
                    },
                )?;
            }
            Ok(())
        })
    })
}

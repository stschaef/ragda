//! `Conversion.hs`'s spine comparison: `compareElims`, `compareArgs`,
//! `compareIrrelevant` and `antiUnify`.
//!
//! # Deviation from the Haskell original
//!
//! **`compareElims` is a loop, not a recursion.**  Upstream's every branch
//! ends in a tail call to `compareElims`, and the depth of that recursion is
//! the length of an *elimination spine*, which is a property of a normal form
//! rather than of the source text: `Data.Vec` code routinely produces spines
//! of hundreds of eliminations and `reduce.rs` already learned this lesson the
//! hard way (`the_machine_is_iterative_far_past_the_rust_stack`).  So the walk
//! is a `while` loop over two cursors, and only the genuinely nested calls —
//! comparing one argument against another — recurse.

use crate::conversion::{opts, CompareAs};
use crate::monad::base::{pattern_violation, Comparison, Tc, TCM};
use crate::monad::state::{Defn, IsForced, Polarity};
use crate::syntax_internal::{
    AbsKind, Blocker, Elim, QNameId, Term, TermId, Tier, Type,
};
use agda_syntax::common::{ProblemId, ProjOrigin};

/* -------------------------------------------------------------------------- */
/* Projections                                                                */
/* -------------------------------------------------------------------------- */

/// `getDefType f a`: the type of `f` instantiated to the parameters that the
/// type `a` of its principal argument supplies.
///
/// Returns `None` when `a` is not an application of the record/data type that
/// `f` projects out of — upstream's `Nothing`, meaning "cannot retrieve the
/// parameters", not "ill-typed".
pub fn def_type_at(tc: &mut Tc<'_>, f: QNameId, a: Type) -> TCM<Option<Type>> {
    let Some(d) = tc.st.def_id(f).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i)) else {
        return Ok(None);
    };
    let ty = d.ty.get();
    let proj = match &d.the_def {
        Defn::Function(fd) => fd.projection.clone(),
        _ => None,
    };
    let Some(p) = proj else {
        return Ok(Some(ty));
    };
    // A module copy `y` of a projection-like `x`: the principal argument's
    // type carries `x`'s parameters, so `x`'s type is the one instantiated
    // (see `rules::proj_app::get_def_type_orig`'s deviation note).
    if p.orig.is_none() {
        if let Some(x) = p.like_orig.filter(|x| *x != f) {
            let x_is_like = tc
                .st
                .def_id(x)
                .and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))
                .is_some_and(|dx| match &dx.the_def {
                    Defn::Function(fd) => fd
                        .projection
                        .as_deref()
                        .is_some_and(|q| q.orig.is_none() && q.like_orig == Some(x)),
                    _ => false,
                });
            if !x_is_like {
                return Ok(None);
            }
            return def_type_at(tc, x, a);
        }
    }
    // `projIndex` counts the principal argument too, so the number of
    // parameters to instantiate is one less.
    let n_pars = p.index.saturating_sub(1) as usize;
    if n_pars == 0 {
        return Ok(Some(ty));
    }
    let ab = crate::reduce::whnf_type(tc, a.term)?;
    let head = *ab.value();
    let Term::Def(r, _) = tc.st.terms.view(head) else {
        return Ok(None);
    };
    if r != p.from_type {
        return Ok(None);
    }
    let es: Vec<Elim> = tc.st.terms.spine(head).to_vec();
    let Some(args) = crate::conversion::all_apply_elims(&es) else {
        return Ok(None);
    };
    if args.len() < n_pars {
        return Ok(None);
    }
    let vs: Vec<TermId> = args[..n_pars].iter().map(|(_, t)| *t).collect();
    Ok(crate::telescope::pi_apply(
        &mut tc.st.terms,
        Tier::Scratch,
        ty,
        &vs,
    ))
}

/// Is `projectTyped v a o f` (`Records.hs:395`) a `Just`, for `a` *as given*
/// (`getDefType f a`, `Records.hs:305-361`, reads `unEl a` without reducing
/// it)?  Only the projection-index branch of `getDefType` can answer
/// `Nothing`; the instantiated type of a projection with `projIndex > 0` is
/// always a `Pi`, so `ifNotPiType` cannot.
///
/// Refuses what [`def_type_at`] also handles specially: a name with no
/// visible definition, and a module copy of a projection-like function.
fn project_typed_is_just(tc: &mut Tc<'_>, f: QNameId, a: Type) -> TCM<bool> {
    use crate::monad::base::TCErr;
    let proj_of = |tc: &Tc<'_>, f: QNameId| -> Option<Option<crate::monad::state::Projection>> {
        let d = tc.st.def_id(f).and_then(|i| crate::opacity::visible_def(tc.st, &tc.env, i))?;
        Some(match &d.the_def {
            Defn::Function(fd) => fd.projection.as_deref().cloned(),
            _ => None,
        })
    };
    let Some(p0) = proj_of(tc, f) else {
        return Err(TCErr::NotImplemented("getDefType: a projection with no visible Definition here"));
    };
    // `origProjection f`: a proper projection's original.
    let p = match p0 {
        Some(p) if p.orig.is_none() && p.like_orig.is_some_and(|x| x != f) => {
            return Err(TCErr::NotImplemented(
                "getDefType: a module copy of a projection-like function (MismatchedProjectionsError)",
            ));
        }
        Some(p) if p.orig.is_some_and(|o| o != f) => {
            let o = p.orig.expect("guarded");
            let Some(p1) = proj_of(tc, o) else {
                return Err(TCErr::NotImplemented(
                    "getDefType: the original of a copied projection has no visible Definition here",
                ));
            };
            p1
        }
        p => p,
    };
    let Some(p) = p else { return Ok(true) };
    if p.index == 0 {
        return Ok(true);
    }
    let npars = (p.index - 1) as usize;
    match tc.st.terms.view(a.term) {
        Term::Def(d, _) => {
            if crate::opacity::visible_defn(tc.st, &tc.env, d).is_none() {
                return Err(TCErr::NotImplemented(
                    "getDefType: the principal argument's type head has no visible Definition",
                ));
            }
            if !crate::projection_like::eligible_for_projection_like(tc, d) {
                return Ok(false);
            }
            let es: Vec<Elim> = tc.st.terms.spine(a.term).to_vec();
            let take = &es[..npars.min(es.len())];
            let Some(pars) = crate::conversion::all_apply_elims(take) else {
                return crate::monad::base::impossible();
            };
            Ok(pars.len() >= npars)
        }
        // `failure`: `Just __DUMMY_TYPE__` for a `Dummy`, else `Nothing`.
        Term::Dummy(..) => Ok(true),
        _ => Ok(false),
    }
}

/// `mismatchedProjections t1 v1 e1 t2 v2 e2` (`Conversion/Errors.hs:448`):
/// the conversion error between `v1 e1 : t1` and `v2 e2 : t2`, with the types
/// eliminated by the further eliminations (`eliminateLhsRhs`).
///
/// This port's `UnequalTerms` carries one type, and prints "are not equal at
/// type" for it, which upstream does only when the two types are equal
/// (`pureBlockOrEqualTypePureTCM`).  So the type is kept only when there are
/// no further eliminations and the two projections' types are syntactically
/// equal; otherwise it is left out (`ty: None`), which raises the same tag
/// and leaves the body unrendered.
fn mismatched_projections<T>(
    tc: &mut Tc<'_>,
    t1: Type,
    v1: TermId,
    e1: &[Elim],
    t2: Type,
    v2: TermId,
    e2: &[Elim],
) -> TCM<T> {
    if e1.is_empty() && e2.is_empty() && crate::conversion::syn_eq::syntactic_equal(tc, t1.term, t2.term)? {
        crate::conversion::fail_conversion(tc, Comparison::CmpEq, v1, v2, CompareAs::AsTermsOf(t1))?;
        // `fail_conversion` always raises for a comparison of terms.
        return crate::monad::base::impossible();
    }
    let x = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v1, e1);
    let y = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v2, e2);
    let (lhs, rhs) = (tc.st.terms.promote(x), tc.st.terms.promote(y));
    Err(crate::monad::base::TCErr::TypeError(Box::new(crate::monad::base::TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.error_cold_range(),
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        site: 0,
        kind: crate::monad::base::TypeError::UnequalTerms {
            cmp: Comparison::CmpEq,
            lhs,
            rhs,
            ty: None,
            zip: crate::monad::base::ConvZip::stop(),
        },
    })))
}

/// `typeError $ MismatchedProjectionsError f f'`, with the printing site
/// recorded for its body.
fn mismatched_projections_error<T>(tc: &mut Tc<'_>, f: QNameId, g: QNameId) -> TCM<T> {
    let site = crate::error_pretty::record_error_site(tc, &[]);
    let context = tc.intern_context();
    Err(crate::monad::base::TCErr::TypeError(Box::new(crate::monad::base::TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.error_cold_range(),
        context,
        checkpoint: tc.env.current_checkpoint,
        site,
        kind: crate::monad::base::TypeError::MismatchedProjectionsError(f, g),
    })))
}

/// `projectTyped self a o f`: eliminate `self : a` by the projection `f`.
pub fn project_typed(
    tc: &mut Tc<'_>,
    self_: TermId,
    a: Type,
    o: ProjOrigin,
    f: QNameId,
) -> TCM<Option<(TermId, Type)>> {
    let Some(t) = def_type_at(tc, f, a)? else {
        return Ok(None);
    };
    let Term::Pi(dom, cod) = tc.st.terms.view(t.term) else {
        return Ok(None);
    };
    // `u <- applyDef o f (argFromDom dom $> v)` (`Records.hs:398`,
    // `Monad/Signature.hs:1677`): postfix only for a relevant *proper*
    // projection; a projection-like function (`projProper = Nothing`) is
    // applied in prefix form, `Def f [Apply v]`.
    let prefix = crate::projection_like::is_relevant_projection(tc, f)
        .is_some_and(|p| p.index > 0 && p.orig.is_none());
    let u = if prefix {
        let info = tc.st.terms.dom(dom).info;
        tc.st.terms.def(Tier::Scratch, f, &[Elim::Apply(info, self_)])
    } else {
        crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            self_,
            &[Elim::Proj(o, f)],
        )
    };
    let ty = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, self_);
    Ok(Some((u, ty)))
}

/* -------------------------------------------------------------------------- */
/* Polarity                                                                   */
/* -------------------------------------------------------------------------- */

/// `nextPolarity`: the head of the polarity list, defaulting to `Invariant`.
fn next_polarity(pols: &[Polarity]) -> (Polarity, &[Polarity]) {
    match pols.split_first() {
        Some((p, rest)) => (*p, rest),
        None => (Polarity::Invariant, &[]),
    }
}

fn next_forced(fors: &[IsForced]) -> (IsForced, &[IsForced]) {
    match fors.split_first() {
        Some((f, rest)) => (*f, rest),
        None => (IsForced::NotForced, &[]),
    }
}

/// `polFromCmp`.
#[must_use]
pub fn pol_from_cmp(cmp: Comparison) -> Polarity {
    match cmp {
        Comparison::CmpLeq => Polarity::Covariant,
        Comparison::CmpEq => Polarity::Invariant,
    }
}

/// `compareWithPol`.
pub fn compare_with_pol<A>(
    tc: &mut Tc<'_>,
    pol: Polarity,
    cmp: impl FnOnce(&mut Tc<'_>, Comparison, A, A) -> TCM<()>,
    x: A,
    y: A,
) -> TCM<()> {
    match pol {
        Polarity::Invariant => cmp(tc, Comparison::CmpEq, x, y),
        Polarity::Covariant => cmp(tc, Comparison::CmpLeq, x, y),
        Polarity::Contravariant => cmp(tc, Comparison::CmpLeq, y, x),
        Polarity::Nonvariant => Ok(()),
    }
}

/* -------------------------------------------------------------------------- */
/* compareElims                                                               */
/* -------------------------------------------------------------------------- */

/// `compareArgs`.
pub fn compare_args(
    tc: &mut Tc<'_>,
    pols: &[Polarity],
    fors: &[IsForced],
    a: Type,
    v: TermId,
    args1: &[(crate::syntax_internal::ArgInfoId, TermId)],
    args2: &[(crate::syntax_internal::ArgInfoId, TermId)],
) -> TCM<()> {
    let es1: Vec<Elim> = args1.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    let es2: Vec<Elim> = args2.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    compare_elims(tc, pols, fors, a, v, &es1, &es2)
}

/// `compareElims pols fors a v els1 els2`: type-directed equality on spines.
///
/// `a` is the type of the head `v`.  See the module header for why this is a
/// loop.
pub fn compare_elims(
    tc: &mut Tc<'_>,
    pols0: &[Polarity],
    fors0: &[IsForced],
    a0: Type,
    v0: TermId,
    els01: &[Elim],
    els02: &[Elim],
) -> TCM<()> {
    let (pols, fors) = (pols0.to_vec(), fors0.to_vec());
    let (e1, e2) = (els01.to_vec(), els02.to_vec());
    crate::constraints::catch_elim_constraint(
        tc,
        pols0,
        fors0,
        a0,
        v0,
        els01,
        els02,
        move |tc| compare_elims_go(tc, &pols, &fors, a0, v0, &e1, &e2),
    )
}

/// The `ConvApply` frame for comparing an argument of the neutral `v` at a
/// domain with arg-info `info`: what `seek`/`reify` read off it
/// (`Conversion/Errors.hs:560-640`).
fn conv_apply_frame(
    tc: &Tc<'_>,
    v: TermId,
    info: crate::syntax_internal::ArgInfoId,
) -> crate::monad::base::ConvFrame {
    let visible = agda_syntax::common::visible(tc.st.terms.arg_info(info));
    let (record_con, ext_lam) = match tc.st.terms.term(v) {
        Term::Con(c, _, _) => (
            matches!(
                tc.st.terms.con_head(c).data_record,
                agda_syntax::common::DataOrRecord::IsRecord(_)
            ),
            false,
        ),
        Term::Def(q, _) => (
            false,
            tc.st
                .def_id(q)
                .and_then(|i| tc.st.definition(i))
                .is_some_and(|d| {
                    matches!(&d.the_def, crate::monad::state::Defn::Function(f) if f.ext_lam.is_some())
                }),
        ),
        _ => (false, false),
    };
    crate::monad::base::ConvFrame::Apply {
        visible,
        record_con,
        ext_lam,
    }
}

fn compare_elims_go(
    tc: &mut Tc<'_>,
    pols0: &[Polarity],
    fors0: &[IsForced],
    a0: Type,
    v0: TermId,
    els01: &[Elim],
    els02: &[Elim],
) -> TCM<()> {
    let mut pols: &[Polarity] = pols0;
    let mut fors: &[IsForced] = fors0;
    let mut a = a0;
    let mut v = v0;
    let mut i1 = 0usize;
    let mut i2 = 0usize;

    // Owned so that the loop can rebuild the tail after a projection step.
    let els1 = els01.to_vec();
    // `a`'s sort, when it is still the codomain's sort with the last
    // argument to be substituted in.  The `Apply` steps read only `a`'s term
    // (`abortIfBlocked`, the `Pi` view), so each step's `absApp` used to
    // substitute into a sort, eagerly and down to its level atoms, that the
    // next step threw away; upstream's `lazyAbsApp` leaves it a thunk.  It is
    // substituted when something reads the whole type.
    //
    // Held as a sort and the substitution still to apply to it: `absApp`
    // is `applySubst (singletonS u)`, and a codomain read through a
    // deferred `Pi` (below) is still under that node's substitution too.
    let mut pending_sort: Option<(crate::syntax_internal::SortId, crate::syntax_internal::SubstId)> = None;
    macro_rules! force_sort {
        () => {
            if let Some((s, rho)) = pending_sort.take() {
                a.sort = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, s);
            }
        };
    }
    // `absApp (Abs cod) u` for a codomain read by `peek_deferred_pi`, `cod`
    // under `cod_rho`: the term deferred under the composed substitution,
    // and that substitution, for the sort.  (`lazyAbsApp`, as above; the
    // substitution `absApp` of the forced codomain builds composes the same
    // two, `Substitute.hs:901`.)
    let lazy_abs_app = |tc: &mut Tc<'_>, p: &crate::substitute::lazy::DeferredPi, u: TermId| {
        let terms = &mut tc.st.terms;
        let rho = match p.kind {
            AbsKind::NoAbs => p.cod_rho,
            AbsKind::Abs => {
                let sg = crate::substitute::singleton_s(terms, u);
                crate::substitute::lazy::compose_flat(terms, sg, p.cod_rho)
            }
        };
        (crate::substitute::lazy::defer_flat(terms, rho, p.cod_term), rho)
    };

    let els2 = els02.to_vec();

    loop {
        let (h1, h2) = (els1.get(i1).copied(), els2.get(i2).copied());
        if !matches!((h1, h2), (Some(Elim::Apply(..)), Some(Elim::Apply(..))) | (None, None)) {
            force_sort!();
        }
        match (h1, h2) {
            (None, None) => return Ok(()),
            // One spine ran out: not impossible, see Agda issues 821, 878.
            (None, Some(_)) | (Some(_), None) => {
                let x = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    v0,
                    &els1[..],
                );
                let y = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    v0,
                    &els2[..],
                );
                return crate::conversion::fail_conversion(
                    tc,
                    Comparison::CmpEq,
                    x,
                    y,
                    CompareAs::AsTermsOf(a),
                );
            }
            // An application against a projection is a well-formedness failure
            // that only shows up when constraints have gone wrong (Agda #889,
            // #1467): upstream is `__IMPOSSIBLE__ <$ solveAwakeConstraints'
            // True` (`Conversion.hs:1013-1016`).  The forced solve is what
            // reports the real error (#1467's [UnequalTerms]); the lazy
            // `__IMPOSSIBLE__` is a `()` nobody forces, so when the solve
            // succeeds upstream carries on as if the spines were equal.  We
            // run the same forced solve, but if it succeeds we refuse rather
            // than accept a comparison nothing checked.
            (Some(Elim::Proj(..)), Some(Elim::Apply(..)))
            | (Some(Elim::Apply(..)), Some(Elim::Proj(..)))
            | (Some(Elim::Proj(..)), Some(Elim::IApply(..)))
            | (Some(Elim::IApply(..)), Some(Elim::Proj(..))) => {
                crate::constraints::solve_awake_constraints(tc, true)?;
                return crate::monad::base::impossible();
            }

            (Some(Elim::Apply(info1, u1)), Some(Elim::Apply(_, u2))) => {
                let (pol, pols_rest) = next_polarity(pols);
                let (for_, fors_rest) = next_forced(fors);
                // A type that is a substitution still pending over a `Pi`
                // is read without building that `Pi` (whose codomain sort
                // it would substitute, for nothing: see `pending_sort`).
                // It is already a weak head normal form, so not blocked:
                // `abortIfBlocked` would return it as it is.
                let peeked = crate::substitute::lazy::peek_deferred_pi(&mut tc.st.terms, a.term);
                let (dom, cod) = match &peeked {
                    Some(p) => {
                        let term = crate::substitute::lazy::defer(&mut tc.st.terms, p.cod_rho, p.cod_term);
                        // The sort is not substituted: nothing below reads
                        // `cod.body.sort` on this path.
                        let body = Type { sort: p.cod_sort, term };
                        (p.dom, crate::syntax_internal::Abs { name: p.name, kind: p.kind, body })
                    }
                    None => {
                        let ab = abort_if_blocked(tc, a)?;
                        a = ab;
                        let Term::Pi(dom, cod) = tc.st.terms.view(a.term) else {
                            // Disabled reductions (e.g. a failing termination check)
                            // can leave us stuck here; fail gently rather than crash.
                            force_sort!();
                            let b = crate::meta_vars::unblock_on_any_meta_in_ty(tc, a)?;
                            return pattern_violation(b);
                        };
                        (dom, cod)
                    }
                };
                // `absApp codom arg`, the term now and the sort when read.
                let abs_app_cod = |tc: &mut Tc<'_>, arg: TermId| -> (TermId, (crate::syntax_internal::SortId, crate::syntax_internal::SubstId)) {
                    match &peeked {
                        Some(p) => {
                            let (t, rho) = lazy_abs_app(tc, p, arg);
                            (t, (p.cod_sort, rho))
                        }
                        // Deferred, not built a layer deep: the next step
                        // reads it through `peek_deferred_pi` when it is a
                        // `Pi`, and forces it otherwise.
                        None => {
                            let terms = &mut tc.st.terms;
                            match cod.kind {
                                AbsKind::NoAbs => (cod.body.term, (cod.body.sort, crate::syntax_internal::SubstId::ID)),
                                AbsKind::Abs => {
                                    let rho = crate::substitute::singleton_s(terms, arg);
                                    let t = crate::substitute::lazy::defer_flat(terms, rho, cod.body.term);
                                    (t, (cod.body.sort, rho))
                                }
                            }
                        }
                    }
                };
                let b = tc.st.terms.dom(dom).as_type();
                let info = tc.st.terms.dom(dom).info;

                // Is the codomain dependent?  Upstream notes that this free
                // variable test is a trade-off: it is believed cheaper than
                // creating a blocking problem.  Here it is *free*, because the
                // arena caches each node's loose-variable bound.
                //
                // "Level-polymorphism (x : Level) -> ... does not count as
                // dependency here": `pure $! Just (unEl b) /= mlvl`
                // (`Conversion.hs:1104-1112`), with `mlvl <- getBuiltin'
                // BuiltinLevel`.  A syntactic test on the domain, unreduced,
                // as upstream's `Term` equality: `Def Level []`.
                //
                // The level test goes first.  Upstream runs the free-variable
                // test first (`Conversion.hs:1101-1107`), but both are pure,
                // so the conjunction is the same either way; only the cost
                // differs.  A level variable occurs only in sorts, which the
                // test ignores, so for a `(x : Level) -> ...` domain (every
                // argument of a universe-polymorphic head) the free-variable
                // test always walks, and forces, the whole remaining codomain
                // to answer `False`: 30% of the instructions of checking
                // TypeTopology `Locales.PatchProperties`.
                let dependent = cod.kind == AbsKind::Abs
                    && !is_builtin_level_term(tc, b.term)
                    && crate::free::free_in_ignoring_sorts_ty(&mut tc.st.terms, 0, &cod.body);

                // `addConversionContext (\z -> ConvApply v codom (Arg info z)
                // els1 els2)` around the argument's comparison
                // (`Conversion.hs:1119`, `:1164`).
                let frame = conv_apply_frame(tc, v, info);
                if dependent {
                    let pid = crate::conversion::add_conversion_context(tc, frame, |tc| {
                        crate::constraints::new_problem_dont_wake(tc, |tc| {
                            compare_one_arg(tc, pol, for_, info1, b, u1, u2)
                        })
                    })?;
                    let solved = crate::constraints::is_problem_solved_pp(tc, pid);
                    // `applyModalityToContext info $ antiUnify pid b arg1 arg2`
                    // (`Conversion.hs:1136`).
                    let arg = if solved {
                        u1
                    } else {
                        let m = agda_syntax::common::LensModality::get_modality(
                            tc.st.terms.arg_info(info),
                        );
                        crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
                            anti_unify(tc, pid, b, u1, u2)
                        })?
                    };
                    let (t, s) = abs_app_cod(tc, arg);
                    a.term = t;
                    pending_sort = Some(s);
                    v = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        v,
                        &[Elim::Apply(info, arg)],
                    );
                    if !solved {
                        // Associate any left-over constraints of the argument
                        // with the enclosing comparison; see upstream's note
                        // about test/fail/DontPrune.
                        crate::constraints::steal_constraints(tc, pid);
                    }
                } else {
                    crate::conversion::add_conversion_context(tc, frame, |tc| {
                        compare_one_arg(tc, pol, for_, info1, b, u1, u2)
                    })?;
                    let (t, s) = abs_app_cod(tc, u1);
                    a.term = t;
                    pending_sort = Some(s);
                    v = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        v,
                        &[Elim::Apply(info, u1)],
                    );
                }
                pols = pols_rest;
                fors = fors_rest;
                i1 += 1;
                i2 += 1;
            }

            // `IApply` against `IApply`, or mixed with `Apply`
            // (`Conversion.hs:1018-1068`):
            //
            //     (e@(IApply x1 y1 r1) : els1, IApply x2 y2 r2 : els2) -> do
            //       a  <- abortIfBlocked a
            //       va <- pathView a
            //       case va of
            //         PathType s path l bA x y -> do
            //           compareWithPol pol (flip compareTerm b) r1 r2
            //           codom <- el' (pure . unArg $ l) ((pure . unArg $ bA) <@> pure r1)
            //           compareElims pols [] codom (applyE v [e]) els1 els2
            //         OType t@(El _ Pi{}) -> compareElims pols0 fors0 t v
            //                                  (Apply (defaultArg r1) : els1) (Apply (defaultArg r2) : els2)
            //         OType t -> __IMPOSSIBLE__
            //
            // and the two mixed arms, which compare an `IApply`'s interval
            // against an `Apply`'s argument the same way.  The `Pi` branch is
            // what `etaContract` can produce; the `PathType` branch is a
            // genuine path head.  (`Apply` against `Apply` is the arm above,
            // so every pair reaching here has at least one `IApply`.)
            //
            // `codom` is built at the path's own sort rather than `el' l`:
            // the path view carries that sort, and it is the same `Type l`.
            (
                Some(e1 @ (Elim::IApply(..) | Elim::Apply(..))),
                Some(e2 @ (Elim::IApply(..) | Elim::Apply(..))),
            ) => {
                let ab = abort_if_blocked(tc, a)?;
                a = ab;
                let (Some(r1), Some(r2)) = (e1.is_apply(), e2.is_apply()) else {
                    return crate::monad::base::impossible();
                };
                if let Term::Pi(dom, _) = tc.st.terms.view(a.term) {
                    let info = tc.st.terms.dom(dom).info;
                    let re1 = if matches!(e1, Elim::IApply(..)) {
                        Elim::Apply(info, r1)
                    } else {
                        e1
                    };
                    let re2 = if matches!(e2, Elim::IApply(..)) {
                        Elim::Apply(info, r2)
                    } else {
                        e2
                    };
                    return compare_elims_go(
                        tc,
                        pols,
                        fors,
                        a,
                        v,
                        &splice(&els1, i1, re1),
                        &splice(&els2, i2, re2),
                    );
                }
                let pv = crate::monad::builtin::path_view(tc, a);
                let crate::monad::builtin::PathView::PathType {
                    sort, ty: (_, ba), ..
                } = pv
                else {
                    // `__IMPOSSIBLE__` upstream; a stuck head type here is
                    // reported, never guessed at.
                    let b = crate::meta_vars::unblock_on_any_meta_in_ty(tc, a)?;
                    return pattern_violation(b);
                };
                let (pol, pols_rest) = next_polarity(pols);
                let interval = crate::primitive::cubical::base::prim_interval_type(tc)?;
                compare_with_pol(
                    tc,
                    pol,
                    |tc, cmp, x, y| crate::conversion::compare_term(tc, cmp, interval, x, y),
                    r1,
                    r2,
                )?;
                // The elimination applied to the head is the `IApply`; in a
                // mixed pair that is the side that has one, and its interval
                // is the one the codomain is instantiated at.
                let (r, e) = match (e1, e2) {
                    (Elim::IApply(..), _) => (r1, e1),
                    (_, Elim::IApply(..)) => (r2, e2),
                    _ => return crate::monad::base::impossible(),
                };
                let info = tc
                    .st
                    .terms
                    .intern_arg_info(agda_syntax::common::default_arg_info());
                let ty = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    ba,
                    &[Elim::Apply(info, r)],
                );
                a = Type { sort, term: ty };
                v = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, v, &[e]);
                pols = pols_rest;
                fors = &[];
                i1 += 1;
                i2 += 1;
            }

            (Some(Elim::Proj(o, f)), Some(Elim::Proj(_, f2))) => {
                if f != f2 {
                    // ```haskell
                    // | f /= f' -> do
                    //     t1 <- projectTyped v a o f
                    //     t2 <- projectTyped v a o f'
                    //     case (,) <$> t1 <*> t2 of
                    //       Just ((_, lhs, t1), (_, rhs, t2)) -> mismatchedProjections ...
                    //       Nothing -> typeError $ MismatchedProjectionsError f f'
                    // ```
                    // (`Conversion.hs:1190-1204`).  The `a <- reduce a` the
                    // source has before `projectTyped` is newer than the
                    // 2.9.0 release this port follows: there, `a` is the type
                    // as the caller passed it, and a principal argument whose
                    // type is a (reducible) function application such as
                    // `ℕ × ℕ` makes `getDefType` answer `Nothing`.
                    // An instantiated meta is looked through (`instantiate`,
                    // not `reduce`): 2.9.0 answers `UnequalTerms` for the
                    // generalisation record's fields (`test/Fail/Issue8126`),
                    // whose type this port still holds as the solved meta.
                    let a = Type { sort: a.sort, term: crate::reduce::instantiate(tc, a.term)? };
                    if !project_typed_is_just(tc, f, a)? || !project_typed_is_just(tc, f2, a)? {
                        return mismatched_projections_error(tc, f, f2);
                    }
                    let (Some((u1, t1)), Some((u2, t2))) =
                        (project_typed(tc, v, a, o, f)?, project_typed(tc, v, a, o, f2)?)
                    else {
                        return crate::monad::base::impossible();
                    };
                    return mismatched_projections(tc, t1, u1, &els1[i1 + 1..], t2, u2, &els2[i2 + 1..]);
                }
                a = abort_if_blocked(tc, a)?;
                match project_typed(tc, v, a, o, f)? {
                    Some((u, t)) => {
                        // The arguments following a projection's principal
                        // argument are invariant.
                        v = u;
                        a = t;
                        pols = &[];
                        fors = &[];
                        i1 += 1;
                        i2 += 1;
                    }
                    None => {
                        let b = crate::meta_vars::unblock_on_any_meta_in_ty(tc, a)?;
                        return pattern_violation(b);
                    }
                }
            }
        }
    }
}

/// Replace element `i` of a spine and return the tail from `i` onwards.
fn splice(es: &[Elim], i: usize, e: Elim) -> Vec<Elim> {
    let mut out = Vec::with_capacity(es.len() - i);
    out.push(e);
    out.extend_from_slice(&es[i + 1..]);
    out
}

/// One argument of an `Apply`/`Apply` step.
fn compare_one_arg(
    tc: &mut Tc<'_>,
    pol: Polarity,
    for_: IsForced,
    info: crate::syntax_internal::ArgInfoId,
    b: Type,
    u1: TermId,
    u2: TermId,
) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::CompareArg);
    if for_ == IsForced::Forced {
        // A forced argument is determined by the others; nothing to compare.
        return Ok(());
    }
    let ai = tc.st.terms.arg_info(info).clone();
    if agda_syntax::common::is_irrelevant(&ai) {
        return compare_irrelevant(tc, b, u1, u2);
    }
    tc.scoped(
        |e| {
            let cold = std::rc::Rc::make_mut(&mut e.cold);
            cold.modality =
                agda_syntax::common::compose_modality(&cold.modality, &ai.modality);
        },
        |tc| {
            compare_with_pol(
                tc,
                pol,
                |tc, cmp, x, y| crate::conversion::compare_term(tc, cmp, b, x, y),
                u1,
                u2,
            )
        },
    )
}

/// `abortIfBlocked`: reduce a type and refuse to continue if a meta is in the
/// way.
pub fn abort_if_blocked(tc: &mut Tc<'_>, a: Type) -> TCM<Type> {
    let ab = crate::reduce::whnf_type(tc, a.term)?;
    if let crate::syntax_internal::Blocked::Blocked(b, _) = &ab {
        return pattern_violation(b.clone());
    }
    Ok(Type {
        sort: a.sort,
        term: *ab.value(),
    })
}

/* -------------------------------------------------------------------------- */
/* Irrelevant comparison                                                      */
/* -------------------------------------------------------------------------- */

/// `compareIrrelevant`: always succeeds, but digs for solutions of irrelevant
/// metas on the way.
pub fn compare_irrelevant(tc: &mut Tc<'_>, t: Type, v0: TermId, w0: TermId) -> TCM<()> {
    let v = strip_dont_care(tc, v0);
    let w = strip_dont_care(tc, w0);
    if try_irrelevant(tc, t, v, w)? {
        return Ok(());
    }
    try_irrelevant(tc, t, w, v)?;
    Ok(())
}

fn strip_dont_care(tc: &mut Tc<'_>, t: TermId) -> TermId {
    match tc.st.terms.view(t) {
        Term::DontCare(u) => u,
        _ => t,
    }
}

/// Returns `true` if the assignment was attempted and succeeded.
fn try_irrelevant(tc: &mut Tc<'_>, t: Type, v: TermId, w: TermId) -> TCM<bool> {
    let Term::MetaV(x, _) = tc.st.terms.view(v) else {
        return Ok(false);
    };
    if !tc.st.is_open_meta(x) {
        return Ok(false);
    }
    let mv = tc.st.meta(x);
    if !agda_syntax::common::is_irrelevant(&mv.info.modality) {
        return Ok(false);
    }
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    // Agda #2131: mining for solutions of irrelevant metas is not definite,
    // so an error here leaves the meta unsolved rather than propagating.
    let r = crate::conversion::assign_e(
        tc,
        crate::conversion::CompareDirection::DirEq,
        x,
        &es,
        w,
        CompareAs::AsTermsOf(t),
        |tc, u, z| compare_irrelevant(tc, t, u, z),
    );
    Ok(r.is_ok())
}

/* -------------------------------------------------------------------------- */
/* Anti-unification                                                           */
/* -------------------------------------------------------------------------- */

/// `antiUnify pid a u v` (`Conversion.hs:904`): the most specific term both
/// `u` and `v` refine to.
///
/// A crutch that lets the checker get away with things that would otherwise
/// need heterogeneous conversion checking (Agda #2384).  The simplest correct
/// answer is always a fresh meta blocked on the problem (`fallback`); the
/// structural cases just expose the shared structure so that fewer metas are
/// created.
///
/// ```haskell
/// antiUnify pid a u v = do
///   SynEq.checkSyntacticEquality u v (\u _ -> return u) $ \u v -> do
///   (u, v) <- reduce (u, v)
///   case (u, v) of
///     (Pi ua ub, Pi va vb) -> do
///       wa0 <- antiUnifyType pid (unDom ua) (unDom va)
///       let wa = wa0 <$ ua
///       wb <- addContext wa $ antiUnifyType pid (absBody ub) (absBody vb)
///       return $ Pi wa (mkAbs (absName ub) wb)
///     (Lam i u, Lam _ v) ->
///       reduce (unEl a) >>= \case
///         Pi a b -> Lam i . (mkAbs (absName u)) <$> addContext a (antiUnify pid (absBody b) (absBody u) (absBody v))
///         _      -> fallback
///     (Var i us, Var j vs) | i == j -> maybeGiveUp $ do
///       a <- typeOfBV i
///       antiUnifyElims pid a (var i) us vs
///     (Con x ci us, Con y _ vs) | x == y -> maybeGiveUp $ do
///       a <- maybe abort (return . snd) =<< getConType x a
///       antiUnifyElims pid a (Con x ci []) us vs
///     (Def f [], Def g []) | f == g -> return (Def f [])
///     (Def f us, Def g vs) | f == g, length us == length vs -> maybeGiveUp $ do
///       a <- computeElimHeadType f us vs
///       antiUnifyElims pid a (Def f []) us vs
///     _ -> fallback
///   where
///     maybeGiveUp = catchPatternErr $ \ _ -> fallback
///     abort = patternViolation neverUnblock -- caught by maybeGiveUp
///     fallback = blockTermOnProblem a u pid
/// ```
///
/// The `Lam` arm is what keeps a stuck comparison of two type *families*
/// from blocking the whole family: `compareElims` anti-unifies `PathP`'s
/// family argument `λ _ → fibre f (f (g b))` against `λ i → fibre f b`, and the
/// endpoints are then compared at the family's (known, record) type with only
/// the stuck subterm blocked.  Without it the family was one blocked meta, and
/// every endpoint comparison parked on it for good (1lab `1Lab.Type.Sigma`).
///
/// # Deviation
///
/// `getConType` at a type that is still a function or path type (a
/// constructor that is not fully applied, `fullyApplyCon'`'s non-empty
/// telescope) is `abort`ed here, i.e. falls back to the blocked term.  That is
/// only less informative, never wrong: the fallback is always a valid answer.
pub fn anti_unify(
    tc: &mut Tc<'_>,
    pid: ProblemId,
    a: Type,
    u: TermId,
    v: TermId,
) -> TCM<TermId> {
    // `SynEq.checkSyntacticEquality u v (\u _ -> return u)`.
    crate::conversion::syn_eq::check_syntactic_equality(
        tc,
        |tc| {
            Ok((crate::conversion::syntactically_equal(u, v)
                || crate::conversion::syn_eq::syntactic_equal(tc, u, v)?)
            .then_some(u))
        },
        |tc| anti_unify_unequal(tc, pid, a, u, v),
    )
}

/// `Just t == mlvl` for `mlvl <- getBuiltin' BuiltinLevel`: is `t`, as it
/// stands, the builtin `Level` term (`Def Level []`)?  Not reduced, as
/// upstream's `Term` equality is not.  `False` when `LEVEL` is unbound
/// (`mlvl = Nothing`).
fn is_builtin_level_term(tc: &mut Tc<'_>, t: TermId) -> bool {
    let Some(lvl) = crate::monad::builtin::get_builtin_name(
        tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinLevel,
    ) else {
        return false;
    };
    matches!(tc.st.terms.view(t), Term::Def(f, es) if f == lvl && es.is_empty())
}

/// `antiUnify`'s failure continuation of `checkSyntacticEquality`.
fn anti_unify_unequal(
    tc: &mut Tc<'_>,
    pid: ProblemId,
    a: Type,
    u: TermId,
    v: TermId,
) -> TCM<TermId> {
    crate::conversion::deeper(tc, "antiUnify", |tc| {
        let u = crate::reduce::reduce(tc, u)?;
        let v = crate::reduce::reduce(tc, v)?;
        let fallback = |tc: &mut Tc<'_>| crate::meta_vars::block_term_on_problem(tc, a, u, pid);
        // `maybeGiveUp = catchPatternErr $ \ _ -> fallback`.
        let maybe_give_up = |tc: &mut Tc<'_>, r: TCM<TermId>| match r {
            Err(crate::monad::base::TCErr::PatternErr(_)) => fallback(tc),
            r => r,
        };
        match (tc.st.terms.view(u), tc.st.terms.view(v)) {
            (Term::Pi(d1, b1), Term::Pi(d2, b2)) => {
                let (t1, t2) = (tc.st.terms.dom(d1).as_type(), tc.st.terms.dom(d2).as_type());
                let wa = anti_unify_type(tc, pid, t1, t2)?;
                // `wa0 <$ ua`.
                let d = *tc.st.terms.dom(d1);
                let dom = tc.st.terms.alloc_dom(
                    Tier::Scratch,
                    crate::syntax_internal::Dom {
                        value: wa.term,
                        sort: Some(wa.sort),
                        ..d
                    },
                );
                let entry = crate::monad::context::CxEntry { name: b1.name, dom };
                // `absBody`, not `unAbs`: a `NoAbs` body is raised.
                let bb1 = crate::conversion::open_abs_type(tc, b1);
                let bb2 = crate::conversion::open_abs_type(tc, b2);
                let wb = tc.add_context(entry, |tc| anti_unify_type(tc, pid, bb1, bb2))?;
                let cod = mk_abs_type(tc, b1.name, wb);
                Ok(tc.st.terms.pi(Tier::Scratch, dom, cod))
            }
            (Term::Lam(info, b1), Term::Lam(_, b2)) => {
                let at = crate::reduce::reduce(tc, a.term)?;
                let Term::Pi(dom, cod) = tc.st.terms.view(at) else {
                    return fallback(tc);
                };
                let body_ty = crate::conversion::open_abs_type(tc, cod);
                let x = crate::conversion::open_abs(tc, b1);
                let y = crate::conversion::open_abs(tc, b2);
                let entry = crate::monad::context::CxEntry { name: b1.name, dom };
                let w = tc.add_context(entry, |tc| anti_unify(tc, pid, body_ty, x, y))?;
                let body = mk_abs_term(tc, b1.name, w);
                Ok(tc.st.terms.lam(Tier::Scratch, info, body))
            }
            (Term::Var(i, _), Term::Var(j, _)) if i == j => {
                let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let r = (|| {
                    // `typeOfBV i`: the type in the *current* context.
                    let Some(ty) = type_of_bv_shifted(tc, i) else {
                        return pattern_violation(Blocker::never());
                    };
                    let head = tc.st.terms.var(Tier::Scratch, i, &[]);
                    anti_unify_elims(tc, pid, ty, head, &us, &vs)
                })();
                maybe_give_up(tc, r)
            }
            (Term::Con(x, ci, _), Term::Con(y, _, _)) if x == y => {
                let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let r = (|| {
                    // `maybe abort (return . snd) =<< getConType x a`.
                    let Some(ct) = get_con_type(tc, x, a)? else {
                        return pattern_violation(Blocker::never());
                    };
                    let head = tc.st.terms.con(Tier::Scratch, x, ci, &[]);
                    anti_unify_elims(tc, pid, ct, head, &us, &vs)
                })();
                maybe_give_up(tc, r)
            }
            (Term::Def(f, _), Term::Def(g, _)) if f == g => {
                let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                if us.is_empty() && vs.is_empty() {
                    return Ok(u);
                }
                if us.len() != vs.len() {
                    return fallback(tc);
                }
                let r = (|| {
                    // `computeElimHeadType f us vs` (`Conversion.hs:938`).
                    let ty = crate::conversion::atom::compute_elim_head_type(tc, f, &us, &vs)?;
                    let head = tc.st.terms.def(Tier::Scratch, f, &[]);
                    anti_unify_elims(tc, pid, ty, head, &us, &vs)
                })();
                maybe_give_up(tc, r)
            }
            _ => fallback(tc),
        }
    })
}

/// `getConType c t` (`Datatypes.hs:188`), the `snd` of it: the type of
/// constructor `c` instantiated to the parameters `t` carries.
///
/// `Nothing` (here `None`) when `t` is not headed by `c`'s data or record
/// type.  A blocked `t` is `abortIfBlocked`'s pattern violation, which every
/// caller here turns into the fallback.  See [`anti_unify`]'s deviation for a
/// `t` that is still a function or path type.
fn get_con_type(
    tc: &mut Tc<'_>,
    c: crate::syntax_internal::ConHeadId,
    t: Type,
) -> TCM<Option<Type>> {
    let cname = tc.st.terms.con_head(c).name;
    let Some(cdef) = tc.st.def_id(cname).and_then(|i| tc.st.definition(i)) else {
        return Ok(None);
    };
    let Defn::Constructor(cd) = &cdef.the_def else {
        return Ok(None);
    };
    // "Optimization: if the constructor has no parameters, there is no need
    // to reduce the type."
    if cd.n_pars == 0 {
        return Ok(Some(cdef.ty.get()));
    }
    // `fullyApplyCon' ch [] t`: `telViewPathBoundary t`, then
    // `abortIfBlocked` on the target.  Only the empty telescope is taken.
    let t = abort_if_blocked(tc, t)?;
    if matches!(tc.st.terms.view(t.term), Term::Pi(..)) {
        return Ok(None);
    }
    Ok(crate::rules::lhs::fully_applied_con_type(tc, c, t)?.map(|(_, _, ct)| ct))
}

/// `mkAbs x v`: `Abs x v` if `0` is free in `v`, otherwise `NoAbs x` of the
/// strengthened body.
fn mk_abs_term(
    tc: &mut Tc<'_>,
    name: agda_utils::Symbol,
    v: TermId,
) -> crate::syntax_internal::Abs<TermId> {
    let a = crate::syntax_internal::Abs::abs(name, v);
    if crate::free::is_binder_used(&mut tc.st.terms, &a) {
        return a;
    }
    let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::syntax_internal::SubstId::ID);
    let body = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
    crate::syntax_internal::Abs::no_abs(name, body)
}

/// [`mk_abs_term`] at `Abs Type`.
fn mk_abs_type(
    tc: &mut Tc<'_>,
    name: agda_utils::Symbol,
    b: Type,
) -> crate::syntax_internal::Abs<Type> {
    let a = crate::syntax_internal::Abs::abs(name, b);
    if crate::free::is_binder_used(&mut tc.st.terms, &a) {
        return a;
    }
    let rho = crate::substitute::strengthen_s(&mut tc.st.terms, 1, crate::syntax_internal::SubstId::ID);
    let body = crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b);
    crate::syntax_internal::Abs::no_abs(name, body)
}

/// `antiUnifyType pid (El s a) (El _ b) = workOnTypes $ El s <$> antiUnify pid (sort s) a b`.
fn anti_unify_type(tc: &mut Tc<'_>, pid: ProblemId, a: Type, b: Type) -> TCM<Type> {
    crate::rules::modality::work_on_types(tc, |tc| {
        let s = tc.st.terms.sort_term(Tier::Scratch, a.sort);
        let sort_ty = Type { sort: a.sort, term: s };
        let w = anti_unify(tc, pid, sort_ty, a.term, b.term)?;
        Ok(Type { sort: a.sort, term: w })
    })
}

/// `antiUnifyArgs pid dom u v` (`Conversion.hs:946`).
///
/// ```haskell
/// antiUnifyArgs pid dom u v
///   | not (sameModality (getModality u) (getModality v))
///               = patternViolation neverUnblock
///   | otherwise = applyModalityToContext u $
///     ifM (isIrrelevantOrPropM dom)
///     {-then-} (return u)
///     {-else-} ((<$ u) <$> antiUnify pid (unDom dom) (unArg u) (unArg v))
/// ```
fn anti_unify_args(
    tc: &mut Tc<'_>,
    pid: ProblemId,
    dom: crate::syntax_internal::DomId,
    (iu, u): (crate::syntax_internal::ArgInfoId, TermId),
    (iv, v): (crate::syntax_internal::ArgInfoId, TermId),
) -> TCM<TermId> {
    let ui = tc.st.terms.arg_info(iu).clone();
    let vi = tc.st.terms.arg_info(iv).clone();
    if !agda_syntax::common::same_modality(&ui, &vi) {
        return pattern_violation(Blocker::never());
    }
    let m = agda_syntax::common::LensModality::get_modality(&ui);
    crate::rules::modality::apply_modality_to_context(tc, &m, |tc| {
        let d = *tc.st.terms.dom(dom);
        let b = d.as_type();
        // `isIrrelevantOrPropM dom = return (isIrrelevant dom) `or2M` isPropM dom`,
        // `isPropM a = isProp <$> abortIfBlocked (getSort a)`.
        if agda_syntax::common::is_irrelevant(tc.st.terms.arg_info(d.info)) {
            return Ok(u);
        }
        let sb = crate::conversion::sorts::reduce_sort(tc, b.sort)?;
        if let crate::syntax_internal::Blocked::Blocked(bl, _) = &sb {
            return pattern_violation(bl.clone());
        }
        if tc.st.terms.view_sort(*sb.value()).is_prop() {
            return Ok(u);
        }
        anti_unify(tc, pid, b, u, v)
    })
}

fn anti_unify_elims(
    tc: &mut Tc<'_>,
    pid: ProblemId,
    a0: Type,
    self0: TermId,
    es1: &[Elim],
    es2: &[Elim],
) -> TCM<TermId> {
    let mut a = a0;
    let mut me = self0;
    let mut i = 0usize;
    while i < es1.len() || i < es2.len() {
        match (es1.get(i).copied(), es2.get(i).copied()) {
            (None, None) => break,
            (Some(Elim::Proj(o, f)), Some(Elim::Proj(_, g))) if f == g => {
                // Agda #8532: `projectTyped` expects a reduced type.
                a = Type {
                    sort: a.sort,
                    term: crate::reduce::reduce(tc, a.term)?,
                };
                match project_typed(tc, me, a, o, f)? {
                    Some((u, t)) => {
                        me = u;
                        a = t;
                    }
                    None => return pattern_violation(Blocker::never()),
                }
            }
            (Some(Elim::Apply(info, x)), Some(Elim::Apply(info2, y))) => {
                let at = crate::reduce::reduce(tc, a.term)?;
                let Term::Pi(dom, cod) = tc.st.terms.view(at) else {
                    return pattern_violation(Blocker::never());
                };
                let w = anti_unify_args(tc, pid, dom, (info, x), (info2, y))?;
                a = crate::substitute::abs_app_ty(&mut tc.st.terms, Tier::Scratch, cod, w);
                me = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    me,
                    &[Elim::Apply(info, w)],
                );
            }
            _ => return pattern_violation(Blocker::never()),
        }
        i += 1;
    }
    Ok(me)
}

/// `typeOfBV`.
#[must_use]
pub fn type_of_bv(tc: &Tc<'_>, i: u32) -> Option<Type> {
    let e = tc.env.context.lookup(i)?;
    let ty = tc.st.terms.dom(e.dom).as_type();
    Some(ty)
}

/// `typeOfBV` with the de Bruijn shift applied, which is what every caller
/// wants: the entry is stored relative to its own position in the context.
pub fn type_of_bv_shifted(tc: &mut Tc<'_>, i: u32) -> Option<Type> {
    let ty = type_of_bv(tc, i)?;
    let rho = crate::substitute::raise_s(&mut tc.st.terms, i + 1);
    Some(crate::substitute::apply_subst_type(
        &mut tc.st.terms,
        Tier::Scratch,
        rho,
        ty,
    ))
}

/// `domOfBV`: the domain record of a context variable, for the lock and
/// modality checks in `assign`.
#[must_use]
pub fn dom_of_bv(tc: &Tc<'_>, i: u32) -> Option<crate::syntax_internal::DomId> {
    tc.env.context.lookup(i).map(|e| e.dom)
}

/// Whether cumulativity is on, for `compareElims`' callers.
#[must_use]
pub fn cumulativity(tc: &Tc<'_>) -> bool {
    opts(tc).cumulativity
}

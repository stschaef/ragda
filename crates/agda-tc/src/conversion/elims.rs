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
    let Some(d) = tc.st.def_id(f).and_then(|i| tc.st.definition(i)) else {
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
    // `projIndex` counts the principal argument too, so the number of
    // parameters to instantiate is one less.
    let n_pars = p.index.saturating_sub(1) as usize;
    if n_pars == 0 {
        return Ok(Some(ty));
    }
    let ab = crate::reduce::whnf(tc, a.term)?;
    let head = *ab.value();
    let Term::Def(r, _) = tc.st.terms.term(head) else {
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
    let Term::Pi(_, cod) = tc.st.terms.term(t.term) else {
        return Ok(None);
    };
    let u = crate::substitute::apply_elims(
        &mut tc.st.terms,
        Tier::Scratch,
        self_,
        &[Elim::Proj(o, f)],
    );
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
    let els2 = els02.to_vec();

    loop {
        let (h1, h2) = (els1.get(i1).copied(), els2.get(i2).copied());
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
            // #1467): upstream solves the awake constraints and then hits
            // `__IMPOSSIBLE__`.  We report it as an internal error without the
            // re-entrant solve, which would be a reentrancy hazard here.
            (Some(Elim::Proj(..)), Some(Elim::Apply(..)))
            | (Some(Elim::Apply(..)), Some(Elim::Proj(..)))
            | (Some(Elim::Proj(..)), Some(Elim::IApply(..)))
            | (Some(Elim::IApply(..)), Some(Elim::Proj(..))) => {
                return crate::monad::base::impossible()
            }

            (Some(Elim::Apply(info1, u1)), Some(Elim::Apply(_, u2))) => {
                let (pol, pols_rest) = next_polarity(pols);
                let (for_, fors_rest) = next_forced(fors);
                let ab = abort_if_blocked(tc, a)?;
                a = ab;
                let Term::Pi(dom, cod) = tc.st.terms.term(a.term) else {
                    // Disabled reductions (e.g. a failing termination check)
                    // can leave us stuck here; fail gently rather than crash.
                    let b = crate::meta_vars::unblock_on_any_meta_in_ty(tc, a)?;
                    return pattern_violation(b);
                };
                let b = tc.st.terms.dom(dom).as_type();
                let info = tc.st.terms.dom(dom).info;

                // Is the codomain dependent?  Upstream notes that this free
                // variable test is a trade-off: it is believed cheaper than
                // creating a blocking problem.  Here it is *free*, because the
                // arena caches each node's loose-variable bound.
                let dependent = cod.kind == AbsKind::Abs
                    && crate::free::free_in_ignoring_sorts(&tc.st.terms, 0, &cod.body);

                if dependent {
                    let pid = crate::constraints::new_problem_dont_wake(tc, |tc| {
                        compare_one_arg(tc, pol, for_, info1, b, u1, u2)
                    })?;
                    let solved = crate::constraints::is_problem_solved(tc, pid);
                    let arg = if solved {
                        u1
                    } else {
                        anti_unify(tc, pid, b, u1, u2)?
                    };
                    a = crate::substitute::abs_app_ty(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        cod,
                        arg,
                    );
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
                    compare_one_arg(tc, pol, for_, info1, b, u1, u2)?;
                    a = crate::substitute::abs_app_ty(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        cod,
                        u1,
                    );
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
            // (`Conversion.hs:1018`-`:1068`).  "Mismatched IApply/Apply is
            // possible: Cubical.Foundations.Prelude.compPathP, Issue3601.
            // Either keep comparing as functions or as paths depending on the
            // type of the head."  At a path type the interval arguments are
            // compared at `I` and the spine continues at `El l (bA r)`; at a
            // `Pi` (which `etaContract` can produce) an `IApply` is an
            // ordinary application.
            (Some(e1 @ Elim::IApply(..)), Some(e2 @ Elim::IApply(..)))
            | (Some(e1 @ Elim::IApply(..)), Some(e2 @ Elim::Apply(..)))
            | (Some(e1 @ Elim::Apply(..)), Some(e2 @ Elim::IApply(..))) => {
                let r_of = |e: Elim| match e {
                    Elim::IApply(_, _, r) | Elim::Apply(_, r) => r,
                    Elim::Proj(..) => unreachable!(),
                };
                let (r1, r2) = (r_of(e1), r_of(e2));
                let ab = abort_if_blocked(tc, a)?;
                a = ab;
                if let Term::Pi(dom, _) = tc.st.terms.term(a.term) {
                    // `OType t@(El _ Pi{}) -> compareElims pols0 fors0 t v
                    //   (Apply (defaultArg r1) : els1) (Apply (defaultArg r2) : els2)`
                    let info = tc.st.terms.dom(dom).info;
                    let l1 = if matches!(e1, Elim::IApply(..)) {
                        splice(&els1, i1, Elim::Apply(info, r1))
                    } else {
                        els1[i1..].to_vec()
                    };
                    let l2 = if matches!(e2, Elim::IApply(..)) {
                        splice(&els2, i2, Elim::Apply(info, r2))
                    } else {
                        els2[i2..].to_vec()
                    };
                    return compare_elims_go(tc, pols, fors, a, v, &l1, &l2);
                }
                match crate::monad::builtin::path_view(tc, a) {
                    crate::monad::builtin::PathView::PathType {
                        level: (_, l),
                        ty: (_, ba),
                        ..
                    } => {
                        // `compareWithPol pol (flip compareTerm b) r1 r2`.
                        let (pol, pols_rest) = next_polarity(pols);
                        let ity = crate::primitive::cubical::base::prim_interval_type(tc)?;
                        compare_with_pol(
                            tc,
                            pol,
                            |tc, cmp, x, y| crate::conversion::compare_term(tc, cmp, ity, x, y),
                            r1,
                            r2,
                        )?;
                        // The `IApply` side is the one kept on `v`: upstream
                        // writes `applyE v [e]` with `e` the `IApply`
                        // eliminator in both mixed arms, and `r1` in the
                        // `IApply`/`IApply` arm.
                        let (e, r) = if matches!(e1, Elim::IApply(..)) {
                            (e1, r1)
                        } else {
                            (e2, r2)
                        };
                        // `codom <- el' (pure l) (pure bA <@> pure r)`.
                        let info = tc
                            .st
                            .terms
                            .intern_arg_info(agda_syntax::common::default_arg_info());
                        let term = crate::substitute::apply_elims(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            ba,
                            &[Elim::Apply(info, r)],
                        );
                        let sort = crate::primitive::build::Build::new(tc).tm_sort(l);
                        a = Type { sort, term };
                        v = crate::substitute::apply_elims(
                            &mut tc.st.terms,
                            Tier::Scratch,
                            v,
                            &[e],
                        );
                        pols = pols_rest;
                        // `compareElims pols [] codom …`: the forced list is dropped.
                        fors = &[];
                        i1 += 1;
                        i2 += 1;
                    }
                    crate::monad::builtin::PathView::OType(_) => {
                        return crate::monad::base::impossible();
                    }
                }
            }

            (Some(Elim::Proj(o, f)), Some(Elim::Proj(_, f2))) => {
                if f != f2 {
                    let x = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        v,
                        &els1[i1..],
                    );
                    let y = crate::substitute::apply_elims(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        v,
                        &els2[i2..],
                    );
                    return crate::conversion::fail_conversion(
                        tc,
                        Comparison::CmpEq,
                        x,
                        y,
                        CompareAs::AsTermsOf(a),
                    );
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
    let ab = crate::reduce::whnf(tc, a.term)?;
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

fn strip_dont_care(tc: &Tc<'_>, t: TermId) -> TermId {
    match tc.st.terms.term(t) {
        Term::DontCare(u) => u,
        _ => t,
    }
}

/// Returns `true` if the assignment was attempted and succeeded.
fn try_irrelevant(tc: &mut Tc<'_>, t: Type, v: TermId, w: TermId) -> TCM<bool> {
    let Term::MetaV(x, _) = tc.st.terms.term(v) else {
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

/// `antiUnify pid a u v`: the most specific term both `u` and `v` refine to.
///
/// A crutch that lets the checker get away with things that would otherwise
/// need heterogeneous conversion checking (Agda #2384).  The simplest correct
/// answer is always a fresh meta blocked on the problem; the structural cases
/// just expose the shared structure so that fewer metas are created.
pub fn anti_unify(
    tc: &mut Tc<'_>,
    pid: ProblemId,
    a: Type,
    u: TermId,
    v: TermId,
) -> TCM<TermId> {
    if crate::conversion::syntactically_equal(u, v) {
        return Ok(u);
    }
    crate::conversion::deeper(tc, "antiUnify", |tc| {
        let u = crate::reduce::reduce(tc, u)?;
        let v = crate::reduce::reduce(tc, v)?;
        if crate::conversion::syntactically_equal(u, v) {
            return Ok(u);
        }
        let fallback = |tc: &mut Tc<'_>| crate::meta_vars::block_term_on_problem(tc, a, u, pid);
        match (tc.st.terms.term(u), tc.st.terms.term(v)) {
            (Term::Pi(d1, b1), Term::Pi(d2, b2)) => {
                let (t1, t2) = (tc.st.terms.dom(d1).as_type(), tc.st.terms.dom(d2).as_type());
                let sa = tc.st.terms.sort_term(Tier::Scratch, t1.sort);
                let sort_ty = Type {
                    sort: t1.sort,
                    term: sa,
                };
                let wa = anti_unify(tc, pid, sort_ty, t1.term, t2.term)?;
                let d = *tc.st.terms.dom(d1);
                let dom = tc.st.terms.alloc_dom(
                    Tier::Scratch,
                    crate::syntax_internal::Dom { value: wa, ..d },
                );
                let entry = crate::monad::context::CxEntry {
                    name: b1.name,
                    dom,
                };
                let bb1 = b1.body;
                let bb2 = b2.body;
                let wb = tc.add_context(entry, |tc| {
                    let s = tc.st.terms.sort_term(Tier::Scratch, bb1.sort);
                    let st = Type {
                        sort: bb1.sort,
                        term: s,
                    };
                    anti_unify(tc, pid, st, bb1.term, bb2.term)
                })?;
                let cod = crate::syntax_internal::Abs {
                    name: b1.name,
                    kind: b1.kind,
                    body: Type {
                        sort: bb1.sort,
                        term: wb,
                    },
                };
                Ok(tc.st.terms.pi(Tier::Scratch, dom, cod))
            }
            (Term::Var(i, _), Term::Var(j, _)) if i == j => {
                let Some(ty) = type_of_bv(tc, i) else {
                    return fallback(tc);
                };
                let us: Vec<Elim> = tc.st.terms.spine(u).to_vec();
                let vs: Vec<Elim> = tc.st.terms.spine(v).to_vec();
                let head = tc.st.terms.var(Tier::Scratch, i, &[]);
                match anti_unify_elims(tc, pid, ty, head, &us, &vs) {
                    Ok(t) => Ok(t),
                    Err(crate::monad::base::TCErr::PatternErr(_)) => fallback(tc),
                    Err(e) => Err(e),
                }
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
                let ty = crate::conversion::atom::compute_def_head_type(tc, f)?;
                let head = tc.st.terms.def(Tier::Scratch, f, &[]);
                match anti_unify_elims(tc, pid, ty, head, &us, &vs) {
                    Ok(t) => Ok(t),
                    Err(crate::monad::base::TCErr::PatternErr(_)) => fallback(tc),
                    Err(e) => Err(e),
                }
            }
            _ => fallback(tc),
        }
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
            (Some(Elim::Apply(info, x)), Some(Elim::Apply(_, y))) => {
                let at = crate::reduce::reduce(tc, a.term)?;
                let Term::Pi(dom, cod) = tc.st.terms.term(at) else {
                    return pattern_violation(Blocker::never());
                };
                let b = tc.st.terms.dom(dom).as_type();
                let ai = tc.st.terms.arg_info(info).clone();
                let w = if agda_syntax::common::is_irrelevant(&ai) {
                    x
                } else {
                    anti_unify(tc, pid, b, x, y)?
                };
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

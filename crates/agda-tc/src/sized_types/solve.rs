//! `TypeChecking/SizedTypes/Solve.hs`: solving size constraints under
//! hypotheses.
//!
//! The steps are upstream's (see its module header): take the size
//! constraints out, cluster them by common size metas, cast each cluster to
//! the longest context, convert to the solver's syntax with the `SIZELT`
//! hypotheses of that context, run [`super::warshall::iterate_solver`],
//! assign the solution, optionally default the rest to `∞`, and finally
//! re-solve every constraint that was taken out.
//!
//! The last step is what the soundness of this module rests on: whatever the
//! solver assigns, every original constraint is checked again by the ordinary
//! conversion checker in its own closure (`forM_ cs0 $ withConstraint
//! solveConstraint`, `Solve.hs:214`), and a cluster that claims to be fully
//! solved is double-checked under `noConstraints` (`Solve.hs:567`).
//!
//! # Deviation from the Haskell original
//!
//! `castConstraintToCurrentContext`'s fallback, matching contexts by variable
//! *name* when the constraint's checkpoint is not an ancestor of the current
//! one ("Here be dragons!!", `Solve.hs:330`), is not ported: it is refused.

use super::syntax::{simplify1, Cmp, Constraint as SC, NamedRigid, SizeConstraint, SizeExpr, SizeMeta};
use super::warshall;
use crate::monad::base::{Comparison, Frozen, Judgement, MetaInstantiation, Tc, TCM};
use crate::monad::state::{CompareAsKind, Constraint, ConstraintId};
use crate::syntax_internal::{Persistent, Term, TermId, Tier, Type};
use agda_syntax::common::MetaId;
use rustc_hash::FxHashSet;
use std::collections::{BTreeMap, BTreeSet};

/// `DefaultToInfty`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DefaultToInfty {
    DefaultToInfty,
    DontDefaultToInfty,
}

/// A size constraint as the solver sees it: `u ≤ v`, with where it lives.
#[derive(Clone, Debug)]
struct SizePc {
    /// The stored constraint it came from.
    origin: ConstraintId,
    /// `true` once cast to the current context (`castConstraintToCurrentContext`
    /// builds a fresh closure there); `false` while it lives in the
    /// closure of `origin`.
    here: bool,
    lhs: Persistent<TermId>,
    rhs: Persistent<TermId>,
    /// The `ty` of a `TermsOf` comparison (for `allMetas`), if any.
    ty: Option<Persistent<Type>>,
}

/// `HypSizeConstraint`.
#[derive(Clone, Debug)]
struct HypSizeConstraint {
    ctx_len: u32,
    hyps: Vec<SizeConstraint>,
    c: SizeConstraint,
}

fn flex_ids(c: &HypSizeConstraint) -> BTreeSet<MetaId> {
    let mut s = BTreeSet::new();
    for k in c.hyps.iter().chain(std::iter::once(&c.c)) {
        for e in [&k.left, &k.right] {
            if let SizeExpr::Flex(m, _) = e {
                s.insert(m.id);
            }
        }
    }
    s
}

/// `cluster'`: group items by shared keys (connected components), in the
/// order of each component's first item.
fn cluster<T: Clone>(items: &[(T, Vec<MetaId>)]) -> Vec<Vec<T>> {
    let n = items.len();
    let mut parent: Vec<usize> = (0..n).collect();
    fn find(p: &mut [usize], mut i: usize) -> usize {
        while p[i] != i {
            p[i] = p[p[i]];
            i = p[i];
        }
        i
    }
    let mut owner: BTreeMap<MetaId, usize> = BTreeMap::new();
    for (i, (_, ks)) in items.iter().enumerate() {
        for k in ks {
            match owner.get(k) {
                Some(&j) => {
                    let (a, b) = (find(&mut parent, i), find(&mut parent, j));
                    if a != b {
                        parent[a.max(b)] = a.min(b);
                    }
                }
                None => {
                    owner.insert(*k, i);
                }
            }
        }
    }
    let mut groups: BTreeMap<usize, Vec<T>> = BTreeMap::new();
    for (i, (t, _)) in items.iter().enumerate() {
        let r = find(&mut parent, i);
        groups.entry(r).or_default().push(t.clone());
    }
    groups.into_values().collect()
}

fn named_error<T>(tc: &mut Tc<'_>, name: &str, msg: &str) -> TCM<T> {
    crate::rules::generic_error(tc, format!("{name}: {msg}"))
}

/// `getSizeMetas interactionMetas`: open size metas with their types and
/// telescopes.
fn get_size_metas(tc: &mut Tc<'_>, interaction_metas: bool) -> TCM<Vec<(MetaId, Type, usize)>> {
    let Some(test) = super::is_size_type_test(tc) else {
        return Ok(Vec::new());
    };
    let ims = crate::interaction::goals::interaction_metas(&tc.st);
    let open: Vec<MetaId> = tc.st.open_metas().collect();
    let mut out = Vec::new();
    for m in open {
        let mv = tc.st.meta(m);
        if matches!(mv.instantiation, MetaInstantiation::BlockedConst(_)) {
            continue;
        }
        if !matches!(mv.judgement, Judgement::HasType { .. }) {
            continue;
        }
        let a = crate::meta_vars::meta_type(tc, m)?;
        let (tel, b) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, a)?;
        let b = crate::reduce::reduce(tc, b.term)?;
        if test.test(&mut tc.st.terms, b).is_none() {
            continue;
        }
        if !interaction_metas && ims.contains_key(&m) {
            continue;
        }
        out.push((m, a, tel.len()));
    }
    Ok(out)
}

/// `isFrozen m`.
fn is_frozen(tc: &Tc<'_>, m: MetaId) -> bool {
    tc.st.meta(m).frozen == Frozen::Frozen
}

/// `assignMeta 0 m t (downFrom $ size tel) inf`.
fn assign_infty(tc: &mut Tc<'_>, m: MetaId, k: usize) -> TCM<()> {
    let inf = super::prim_size_inf(tc)?;
    assign_meta_ids(tc, 0, m, &(0..k as u32).rev().collect::<Vec<_>>(), inf)
}

/// `assignMeta m x t ids v`: `cand = sort $ zip ids $ map var $ downFrom n`.
fn assign_meta_ids(tc: &mut Tc<'_>, ctx_len: u32, x: MetaId, ids: &[u32], v: TermId) -> TCM<()> {
    let n = ids.len();
    let mut cand: crate::meta_vars::SubstCand = Vec::with_capacity(n);
    for (k, &i) in ids.iter().enumerate() {
        let var = tc.st.terms.var(Tier::Scratch, (n - 1 - k) as u32, &[]);
        cand.push((i, var));
    }
    cand.sort_by_key(|p| p.0);
    crate::meta_vars::assign_meta(tc, ctx_len, x, n, &cand, v)
}

/// The `CmpLeq` size constraints, as `takeSizeConstraints (== CmpLeq)`
/// selects them.
fn size_constraint_ids(tc: &mut Tc<'_>) -> Vec<ConstraintId> {
    let Some(test) = super::is_size_type_test(tc) else {
        return Vec::new();
    };
    let live: Vec<ConstraintId> = tc.st.live_constraints().collect();
    let mut out = Vec::new();
    for c in live {
        let k = tc.st.constraint(c).constraint.value.clone();
        if super::is_size_constraint(tc, &test, |cmp| cmp == Comparison::CmpLeq, &k) {
            out.push(c);
        }
    }
    out
}

/// `solveSizeConstraints flag` (`Solve.hs:113`).
pub fn solve_size_constraints(tc: &mut Tc<'_>, flag: DefaultToInfty) -> TCM<()> {
    if !super::sized_types_option(tc) {
        // `isSizeTypeTest` is `const Nothing`: no constraint is taken, there
        // are no size metas, and nothing is assigned.
        return Ok(());
    }
    // 1. Take out the size constraints, normalised.
    let ids = size_constraint_ids(tc);
    let held = tc.st.hold_constraint_ids(&ids.iter().copied().collect::<FxHashSet<_>>());
    let ids = held.ids();
    let mut cs0: Vec<SizePc> = Vec::with_capacity(ids.len());
    for &c in &ids {
        let Constraint::ValueCmp { as_kind, ty, lhs, rhs, .. } = tc.st.constraint(c).constraint.value.clone()
        else {
            return crate::monad::base::impossible();
        };
        let (l, r, t) = crate::constraints::in_constraint_closure(tc, c, |tc| {
            let l = crate::reduce::normalise(tc, lhs.get())?;
            let r = crate::reduce::normalise(tc, rhs.get())?;
            let t = match as_kind {
                CompareAsKind::TermsOf => {
                    let t = ty.get();
                    let tt = crate::reduce::normalise(tc, t.term)?;
                    Some(tc.st.terms.promote_ty(Type { sort: t.sort, term: tt }))
                }
                _ => None,
            };
            Ok((tc.st.terms.promote(l), tc.st.terms.promote(r), t))
        })?;
        cs0.push(SizePc { origin: c, here: false, lhs: l, rhs: r, ty: t });
    }

    // 2. Cluster the constraints by common size metas.
    let size_meta_set: BTreeSet<MetaId> =
        get_size_metas(tc, true)?.into_iter().map(|(m, _, _)| m).collect();
    let mut clcs: Vec<SizePc> = Vec::new();
    let mut othercs: Vec<(SizePc, Vec<MetaId>)> = Vec::new();
    for pc in &cs0 {
        let mut ms = Vec::new();
        crate::meta_vars::all_metas_in(tc, pc.lhs.get(), &mut ms);
        crate::meta_vars::all_metas_in(tc, pc.rhs.get(), &mut ms);
        if let Some(t) = pc.ty {
            crate::meta_vars::all_metas_in_ty(tc, t.get(), &mut ms);
        }
        let set: BTreeSet<MetaId> = ms.into_iter().filter(|m| size_meta_set.contains(m)).collect();
        if set.is_empty() {
            clcs.push(pc.clone());
        } else {
            othercs.push((pc.clone(), set.into_iter().collect()));
        }
    }
    let ccs = cluster(&othercs);

    // 3. Solve each cluster: the closed constraints one by one, in their own
    //    closures.
    for c in &clcs {
        let c = c.clone();
        crate::constraints::in_constraint_closure(tc, c.origin, |tc| {
            solve_size_constraints_(tc, flag, std::slice::from_ref(&c)).map(|_| ())
        })?;
    }
    let mut constrained_metas: BTreeSet<MetaId> = BTreeSet::new();
    for cs in ccs {
        // "Convert each constraint in the cluster to the largest context."
        // `Fold.maximumBy` keeps the last maximal element.
        let mut best = 0usize;
        let mut best_len = 0u32;
        for (k, c) in cs.iter().enumerate() {
            let len = tc.st.contexts.len(tc.st.constraint(c.origin).constraint.context);
            if k == 0 || len >= best_len {
                best = k;
                best_len = len;
            }
        }
        let target = cs[best].origin;
        let solved = crate::constraints::in_constraint_closure(tc, target, |tc| {
            let mut cast = Vec::with_capacity(cs.len());
            for c in &cs {
                if let Some(c2) = cast_constraint_to_current_context(tc, c)? {
                    cast.push(c2);
                }
            }
            solve_size_constraints_(tc, flag, &cast)
        })?;
        constrained_metas.extend(solved);
    }

    // 4. Possibly set the remaining metas to infinity.
    if flag == DefaultToInfty::DefaultToInfty {
        let ms = get_size_metas(tc, false)?;
        for (m, _, k) in ms {
            if constrained_metas.contains(&m) || is_frozen(tc, m) {
                continue;
            }
            if !tc.st.meta(m).instantiation.is_open() {
                continue;
            }
            assign_infty(tc, m, k)?;
        }
    }

    // 5. Make sure we did not lose any constraints.
    for c in ids {
        crate::constraints::with_constraint(tc, c)?;
    }
    Ok(())
}

/// `castConstraintToCurrentContext c`: the checkpoint substitution from the
/// constraint's closure to the current context.  The name-matching fallback
/// is refused (see the module header).
fn cast_constraint_to_current_context(tc: &mut Tc<'_>, c: &SizePc) -> TCM<Option<SizePc>> {
    if c.here {
        return Ok(Some(c.clone()));
    }
    let cp = tc.st.constraint(c.origin).constraint.checkpoint;
    let (l0, r0, t0) = (c.lhs.get(), c.rhs.get(), c.ty.map(|t| t.get()));
    let (sigma, l0, r0, t0) = match tc.checkpoint_substitution_opt(cp) {
        Some(sigma) => (sigma, l0, r0, t0),
        None => {
            // "We are not in a descendant of the constraint checkpoint.  Here
            // be dragons!!"  Upstream matches the two contexts by variable
            // name.  Here: the deepest common ancestor `A` of the two
            // checkpoints, when the constraint's context is a pure extension
            // of `A` by `k` variables and the constraint mentions none of
            // them, is the shared part of both contexts (the variables a
            // name match would find); the constraint is strengthened to `A`
            // and moved to the current context along `A`'s substitution.
            // Anything else is upstream's `mzero`: the constraint is not used
            // for solving (it is still re-checked in its own closure at the
            // end of `solveSizeConstraints`).
            // The shared part is the longest common outermost prefix of the
            // two contexts, entry by entry (name and domain).
            let delta: Vec<crate::monad::context::CxEntry> = {
                let mut v = tc.st.contexts.entries(tc.st.constraint(c.origin).constraint.context);
                v.reverse();
                v
            };
            let gamma: Vec<crate::monad::context::CxEntry> = {
                let mut v = tc.env.context.entries_inner_first();
                v.reverse();
                v
            };
            let shared = delta.iter().zip(gamma.iter()).take_while(|(a, b)| a == b).count();
            let k = (delta.len() - shared) as u32;
            let up = (gamma.len() - shared) as u32;
            let only_shared = |tc: &mut Tc<'_>, t: TermId| {
                tc.st.terms.force_deep(t);
                crate::free::all_free_var(&mut tc.st.terms, |x| x >= k, &t)
            };
            if !only_shared(tc, l0) || !only_shared(tc, r0) || t0.is_some_and(|t| !only_shared(tc, t.term)) {
                return Ok(None);
            }
            let sigma = crate::substitute::raise_s(&mut tc.st.terms, up);
            let st = crate::substitute::strengthen_s(&mut tc.st.terms, k, crate::substitute::id_s());
            let l = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, st, l0);
            let r = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, st, r0);
            let t = t0.map(|t| Type {
                sort: t.sort,
                term: crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, st, t.term),
            });
            (sigma, l, r, t)
        }
    };
    // The substitution may strengthen away variables the constraint still
    // mentions (a context `generalize` rebuilt, `Succeed/Issue4944`), where
    // `applySubst` would hit `__IMPOSSIBLE__`.  Such a constraint is not
    // castable: upstream's `mzero`.
    let mut fvs: Vec<u32> = Vec::new();
    for t in [Some(l0), Some(r0), t0.map(|t| t.term)].into_iter().flatten() {
        tc.st.terms.force_deep(t);
        crate::free::any_free_var(
            &mut tc.st.terms,
            |x| {
                fvs.push(x);
                false
            },
            &t,
        );
    }
    for x in fvs {
        if crate::substitute::lazy::lookup_lazy_opt(&mut tc.st.terms, sigma, x).is_none() {
            return Ok(None);
        }
    }
    let l = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, l0);
    let r = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, r0);
    let t = t0.map(|t| {
        let tt = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, sigma, t.term);
        tc.st.terms.promote_ty(Type { sort: t.sort, term: tt })
    });
    Ok(Some(SizePc {
        origin: c.origin,
        here: true,
        lhs: tc.st.terms.promote(l),
        rhs: tc.st.terms.promote(r),
        ty: t,
    }))
}

/// `solveSizeConstraints_ flag cs0` (`Solve.hs:360`): the size metas
/// occurring in the simplified constraints.  Runs in the context every
/// constraint of `cs0` lives in.
fn solve_size_constraints_(
    tc: &mut Tc<'_>,
    flag: DefaultToInfty,
    cs0: &[SizePc],
) -> TCM<BTreeSet<MetaId>> {
    // Pair constraints with their representation as size constraints.
    let mut ccs: Vec<(SizePc, HypSizeConstraint)> = Vec::new();
    for c in cs0 {
        if let Some(h) = compute_size_constraint(tc, c)? {
            ccs.push((c.clone(), h));
        }
    }
    // Simplify constraints and check for obvious inconsistencies.
    let mut ccs2: Vec<(SizePc, HypSizeConstraint)> = Vec::new();
    for (c0, h) in ccs {
        match simplify1(&mut |sc| Some(vec![sc]), h.c.clone()) {
            None => {
                return named_error(tc, "ContradictorySizeConstraint", "Contradictory size constraint");
            }
            Some(cs) => {
                for sc in cs {
                    ccs2.push((c0.clone(), HypSizeConstraint { ctx_len: h.ctx_len, hyps: h.hyps.clone(), c: sc }));
                }
            }
        }
    }
    let mut cs_no_m: Vec<(SizePc, HypSizeConstraint)> = Vec::new();
    let mut cs_ms: Vec<((SizePc, HypSizeConstraint), Vec<MetaId>)> = Vec::new();
    for p in ccs2 {
        let fs: Vec<MetaId> = flex_ids(&p.1).into_iter().collect();
        if fs.is_empty() {
            cs_no_m.push(p);
        } else {
            cs_ms.push((p, fs));
        }
    }
    let css = cluster(&cs_ms);
    if !cs_no_m.is_empty() {
        solve_cluster(tc, flag, &cs_no_m)?;
    }
    for cl in &css {
        solve_cluster(tc, flag, cl)?;
    }
    let mut out = BTreeSet::new();
    for ((_, h), _) in &cs_ms {
        out.extend(flex_ids(h));
    }
    Ok(out)
}

fn raise_rigid(e: &SizeExpr<NamedRigid, SizeMeta>, k: u32) -> SizeExpr<NamedRigid, SizeMeta> {
    match e {
        SizeExpr::Rigid(r, n) => SizeExpr::Rigid(NamedRigid { name: r.name.clone(), index: r.index + k }, *n),
        SizeExpr::Flex(m, n) => SizeExpr::Flex(
            SizeMeta { id: m.id, args: m.args.iter().map(|i| i + k).collect() },
            *n,
        ),
        e => e.clone(),
    }
}

/// `solveCluster flag ccs` (`Solve.hs:392`).
fn solve_cluster(tc: &mut Tc<'_>, flag: DefaultToInfty, ccs: &[(SizePc, HypSizeConstraint)]) -> TCM<()> {
    let cannot = |tc: &mut Tc<'_>, why: &str| -> TCM<()> {
        named_error(tc, "CannotSolveSizeConstraints", &format!("Cannot solve size constraints: {why}"))
    };
    // "Just take the longest context" (`Fold.maximumBy`: the last maximum).
    let mut best = 0usize;
    for (k, (_, h)) in ccs.iter().enumerate() {
        if h.ctx_len >= ccs[best].1.ctx_len {
            best = k;
        }
    }
    let n = ccs[best].1.ctx_len;
    let hs = ccs[best].1.hyps.clone();
    // Convert all size constraints to the largest context.
    let cs_l: Vec<SizeConstraint> = ccs
        .iter()
        .map(|(_, h)| {
            let k = n - h.ctx_len;
            SC::new(raise_rigid(&h.c.left, k), h.c.cmp, raise_rigid(&h.c.right, k))
        })
        .collect();
    // `canonicalizeSizeConstraint` is `Just` (deactivated upstream).
    let metas: Vec<SizeMeta> = cs_l
        .iter()
        .flat_map(|c| [&c.left, &c.right])
        .filter_map(|e| match e {
            SizeExpr::Flex(m, _) => Some(m.clone()),
            _ => None,
        })
        .collect();
    let cs_f: Vec<SC<NamedRigid, MetaId>> = cs_l.iter().map(|c| c.map_flex(|m| m.id)).collect();
    let hyps: Vec<SC<NamedRigid, MetaId>> = hs.iter().map(|c| c.map_flex(|m| m.id)).collect();
    // "There cannot be negative cycles in hypotheses graph due to scoping."
    let hg = match warshall::hyp_graph(&super::syntax::rigids(&cs_f), &hyps) {
        Ok(g) => g,
        Err(_) => return crate::monad::base::impossible(),
    };
    let sol = match warshall::iterate_solver(&hg, &cs_f, super::syntax::Solution::empty()) {
        Ok(s) => s,
        Err(e) => return cannot(tc, &e),
    };
    // Convert the solution to meta instantiations.
    let mut solved: BTreeSet<MetaId> = BTreeSet::new();
    for (m, a) in &sol.the_solution {
        if !a.valid_offset() {
            return crate::monad::base::impossible();
        }
        let Some(sm) = metas.iter().find(|s| s.id == *m) else {
            return crate::monad::base::impossible();
        };
        let xs = sm.args.clone();
        let ys: Vec<u32> = match a {
            SizeExpr::Rigid(r, _) => vec![r.index],
            _ => vec![],
        };
        let ok = ys.iter().all(|y| xs.contains(y));
        let u = if ok { un_size_expr(tc, a)? } else { super::prim_size_inf(tc)? };
        if is_frozen(tc, *m) || !tc.env.flags.assign_metas() {
            continue;
        }
        assign_meta_ids(tc, n, *m, &xs, u)?;
        solved.insert(*m);
    }
    // Possibly set remaining size metas to ∞ (issue 1862), unless we have an
    // interaction meta in the cluster (issue 2095).
    let ims = crate::interaction::goals::interaction_metas(&tc.st);
    let ms: BTreeSet<MetaId> = metas.iter().map(|s| s.id).filter(|m| !solved.contains(m)).collect();
    let no_ip = ms.iter().all(|m| !ims.contains_key(m));
    let solved_all = if ms.is_empty() {
        true
    } else if flag == DefaultToInfty::DontDefaultToInfty || !no_ip {
        false
    } else {
        let mut all = true;
        for m in &ms {
            if is_frozen(tc, *m) || !tc.env.flags.assign_metas() {
                all = false;
                continue;
            }
            // `and <$> forM`: every meta is visited, the answer is the
            // conjunction.
            let t = crate::meta_vars::meta_type(tc, *m)?;
            let (tel, core) = crate::telescope::tele_view_up_to_m(tc, usize::MAX, t)?;
            let core = crate::reduce::reduce(tc, core.term)?;
            if super::is_size_type_term(tc, core).is_none() {
                return crate::monad::base::impossible();
            }
            assign_infty(tc, *m, tel.len())?;
        }
        all
    };
    // Double check.
    if solved_all {
        let r = crate::constraints::no_constraints(tc, |tc| {
            for (c, _) in ccs {
                resolve_size_pc(tc, c)?;
            }
            Ok(())
        });
        match r {
            Ok(()) => {}
            Err(e) if e.is_refusal() => return Err(e),
            Err(_) => return cannot(tc, "double check failed"),
        }
    }
    Ok(())
}

/// `withConstraint solveConstraint` on a constraint the solver holds: the
/// comparison `lhs ≤ rhs : Size`, in its closure (or here, once cast).
fn resolve_size_pc(tc: &mut Tc<'_>, c: &SizePc) -> TCM<()> {
    let (l, r) = (c.lhs.get(), c.rhs.get());
    let a = match c.ty {
        Some(t) => crate::conversion::CompareAs::AsTermsOf(t.get()),
        None => crate::conversion::CompareAs::AsSizes,
    };
    if c.here {
        crate::conversion::compare_as(tc, Comparison::CmpLeq, a, l, r)
    } else {
        crate::constraints::in_constraint_closure(tc, c.origin, |tc| {
            crate::conversion::compare_as(tc, Comparison::CmpLeq, a, l, r)
        })
    }
}

/// `unSizeExpr a` (`SizedTypes/Pretty.hs:20`), for a solution (no flexibles).
fn un_size_expr(tc: &mut Tc<'_>, a: &SizeExpr<NamedRigid, MetaId>) -> TCM<TermId> {
    match a {
        SizeExpr::Infty => super::prim_size_inf(tc),
        SizeExpr::Rigid(r, n) if *n >= 0 => {
            let v = tc.st.terms.var(Tier::Scratch, r.index, &[]);
            super::size_suc(tc, *n as u32, v)
        }
        _ => crate::monad::base::impossible(),
    }
}

/// `getSizeHypotheses gamma`: the `SIZELT` hypotheses of the current
/// context, `(i, i < a)`.
fn get_size_hypotheses(tc: &mut Tc<'_>) -> TCM<Vec<SizeConstraint>> {
    let (_, sizelt) = super::get_builtin_size(tc);
    let Some(sizelt) = sizelt else { return Ok(Vec::new()) };
    let n = tc.env.context.len();
    let mut out = Vec::new();
    for i in 0..n {
        let Some(t) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
            return crate::monad::base::impossible();
        };
        let t = crate::reduce::reduce(tc, t.term)?;
        let t = tc.st.terms.force(t);
        if let Term::Def(d, _) = tc.st.terms.view(t) {
            let es = tc.st.terms.spine(t).to_vec();
            if d == sizelt && es.len() == 1 {
                if let crate::syntax_internal::Elim::Apply(_, u) = es[0] {
                    if let Some(a) = size_expr(tc, u)? {
                        out.push(SC::new(
                            SizeExpr::Rigid(NamedRigid { name: String::new(), index: i }, 0),
                            Cmp::Lt,
                            a,
                        ));
                    }
                }
            }
        }
    }
    Ok(out)
}

/// `computeSizeConstraint c` (`Solve.hs:680`), in the context `c` lives in.
fn compute_size_constraint(tc: &mut Tc<'_>, c: &SizePc) -> TCM<Option<HypSizeConstraint>> {
    let ma = size_expr(tc, c.lhs.get())?;
    let mb = size_expr(tc, c.rhs.get())?;
    let hs = get_size_hypotheses(tc)?;
    let ctx_len = tc.env.context.len();
    Ok(match (ma, mb) {
        (Some(a), Some(b)) => Some(HypSizeConstraint { ctx_len, hyps: hs, c: SC::new(a, Cmp::Le, b) }),
        _ => None,
    })
}

/// `sizeExpr u`: a size expression, or `None`.
fn size_expr(tc: &mut Tc<'_>, u: TermId) -> TCM<Option<SizeExpr<NamedRigid, SizeMeta>>> {
    let mut off = 0i64;
    let mut u = u;
    loop {
        let w = crate::reduce::reduce(tc, u)?;
        match super::size_view(tc, w)? {
            super::SizeView::SizeInf => return Ok(Some(SizeExpr::Infty)),
            super::SizeView::SizeSuc(v) => {
                off += 1;
                u = v;
            }
            super::SizeView::OtherSize(w) => {
                let w = tc.st.terms.force(w);
                let r = match tc.st.terms.view(w) {
                    Term::Var(i, _) if tc.st.terms.spine(w).is_empty() => {
                        Some(SizeExpr::Rigid(NamedRigid { name: String::new(), index: i }, 0))
                    }
                    Term::MetaV(m, _) => {
                        let es = tc.st.terms.spine(w).to_vec();
                        match super::meta_args_as_vars(tc, &es) {
                            Some(xs) if super::fast_distinct(&xs) => {
                                Some(SizeExpr::Flex(SizeMeta { id: m, args: xs }, 0))
                            }
                            _ => None,
                        }
                    }
                    _ => None,
                };
                // `fmap (`plus` 1)` once per successor peeled.
                return Ok(r.map(|e| e.plus(off)));
            }
        }
    }
}

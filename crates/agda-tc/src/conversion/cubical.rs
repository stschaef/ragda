//! `Conversion.hs`'s cubical half: the interval lattice
//! (`compareInterval`, `leqInterval`, `leqConj`, `isCanonical`) and
//! comparison under a cofibration (`forallFaceMaps`, `compareTermOnFace`).
//!
//! # Recognising the interval primitives
//!
//! Upstream asks `Monad/Builtin.hs`.  That module is unported, so the names
//! come off [`crate::monad::state::CubicalNames`], which a caller registers
//! once — the same arrangement `reduce.rs` uses for `zero`/`suc`.  With no
//! names registered every interval expression is an opaque atom, which is
//! sound (nothing is decided that should not be) and simply decides less.
//!
//! # What is deferred
//!
//! `cmpDef`'s `Glue` / `hcomp` / `Sub` special cases and `compareEtaPrims`'
//! `unglue` / `unglueU` / `subOut` shortcuts need whole *terms* from the
//! builtin table (`primSubOut`, `prim_unglue`, …), not just names, plus
//! `TypeChecking/Primitive/Cubical.hs`.  They are optimisations and
//! completeness aids: without them those types are compared atomically, which
//! is sound.

use crate::conversion::CompareAs;
use crate::monad::base::{pattern_violation, Comparison, Tc, TCM};
use crate::syntax_internal::{Blocked, Blocker, Elim, Term, TermId, Tier, Type};
use std::collections::BTreeMap;

/* -------------------------------------------------------------------------- */
/* The interval view                                                          */
/* -------------------------------------------------------------------------- */

/// `IntervalView`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum IntervalView {
    IZero,
    IOne,
    IMin(TermId, TermId),
    IMax(TermId, TermId),
    INeg(TermId),
    /// Anything else.
    OTerm(TermId),
}

/// `intervalView'`.
#[must_use]
pub fn interval_view(tc: &mut Tc<'_>, t: TermId) -> IntervalView {
    let n = tc.st.cubical_names();
    match tc.st.terms.view(t) {
        Term::Def(q, _) => {
            let es = tc.st.terms.spine(t);
            let args: Vec<TermId> = es.iter().filter_map(|e| e.is_apply()).collect();
            if Some(q) == n.imin && args.len() == 2 {
                IntervalView::IMin(args[0], args[1])
            } else if Some(q) == n.imax && args.len() == 2 {
                IntervalView::IMax(args[0], args[1])
            } else if Some(q) == n.ineg && args.len() == 1 {
                IntervalView::INeg(args[0])
            } else {
                IntervalView::OTerm(t)
            }
        }
        Term::Con(c, _, es) => {
            let name = tc.st.terms.con_head(c).name;
            if es.is_empty() && Some(name) == n.izero {
                IntervalView::IZero
            } else if es.is_empty() && Some(name) == n.ione {
                IntervalView::IOne
            } else {
                IntervalView::OTerm(t)
            }
        }
        _ => IntervalView::OTerm(t),
    }
}

/// Rebuild a term from an [`IntervalView`].
pub fn interval_unview(tc: &mut Tc<'_>, v: IntervalView) -> Option<TermId> {
    let n = tc.st.cubical_names();
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    Some(match v {
        IntervalView::IZero => {
            let c = tc.st.terms.lookup_con_head(n.izero?)?;
            tc.st
                .terms
                .con(Tier::Scratch, c, agda_syntax::common::ConOrigin::ConOSystem, &[])
        }
        IntervalView::IOne => {
            let c = tc.st.terms.lookup_con_head(n.ione?)?;
            tc.st
                .terms
                .con(Tier::Scratch, c, agda_syntax::common::ConOrigin::ConOSystem, &[])
        }
        IntervalView::IMin(a, b) => {
            tc.st
                .terms
                .def(Tier::Scratch, n.imin?, &[Elim::Apply(info, a), Elim::Apply(info, b)])
        }
        IntervalView::IMax(a, b) => {
            tc.st
                .terms
                .def(Tier::Scratch, n.imax?, &[Elim::Apply(info, a), Elim::Apply(info, b)])
        }
        IntervalView::INeg(a) => tc
            .st
            .terms
            .def(Tier::Scratch, n.ineg?, &[Elim::Apply(info, a)]),
        IntervalView::OTerm(t) => t,
    })
}

/* -------------------------------------------------------------------------- */
/* Decomposition                                                              */
/* -------------------------------------------------------------------------- */

/// `BoolSet`: which endpoints a variable is constrained to.
///
/// Two bits.  A variable constrained to *both* `i0` and `i1` makes the whole
/// conjunct inconsistent, which is why the set rather than a single `Bool` is
/// what `leqConj` compares.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct BoolSet(u8);

impl BoolSet {
    #[must_use]
    pub fn singleton(b: bool) -> BoolSet {
        BoolSet(if b { 2 } else { 1 })
    }
    #[must_use]
    pub fn union(self, other: BoolSet) -> BoolSet {
        BoolSet(self.0 | other.0)
    }
    #[must_use]
    pub fn is_subset_of(self, other: BoolSet) -> bool {
        self.0 & !other.0 == 0
    }
    /// The single element, if there is exactly one.
    #[must_use]
    pub fn to_singleton(self) -> Option<bool> {
        match self.0 {
            1 => Some(false),
            2 => Some(true),
            _ => None,
        }
    }
}

/// `Conj = (IntMap BoolSet, [Term])`: one conjunct of the disjunctive normal
/// form — a set of variable/endpoint constraints plus any leftover neutrals.
pub type Conj = (BTreeMap<u32, BoolSet>, Vec<TermId>);

/// `decomposeInterval'`.
///
/// Iterative rather than recursive: an interval expression is built by
/// reduction and so its depth is a normal-form property (trap 5).
pub fn decompose_interval(tc: &mut Tc<'_>, t: TermId) -> TCM<Vec<Conj>> {
    // A literal of the DNF: a variable/endpoint pair, or a neutral term.
    enum Lit {
        Var(u32, bool),
        Term(TermId),
    }
    // Recursive on the interval expression's depth: the stack grows on
    // demand (`agda_utils::stack`).
    fn go(tc: &mut Tc<'_>, t: TermId, neg: bool, depth: u32) -> TCM<Vec<Vec<Lit>>> {
        agda_utils::stack::ensure_sufficient_stack(|| go_(tc, t, neg, depth))
    }
    fn go_(tc: &mut Tc<'_>, t: TermId, neg: bool, depth: u32) -> TCM<Vec<Vec<Lit>>> {
        Ok(match interval_view(tc, t) {
            // No assignment is possible / necessary.
            IntervalView::IZero => {
                if neg {
                    vec![vec![]]
                } else {
                    vec![]
                }
            }
            IntervalView::IOne => {
                if neg {
                    vec![]
                } else {
                    vec![vec![]]
                }
            }
            // Under a negation, `∧` and `∨` swap: `view` has already applied
            // De Morgan wherever it could, so this only fires on a stuck
            // `primINeg` applied to a compound.
            IntervalView::IMin(x, y) if !neg => {
                let xs = go(tc, x, false, depth + 1)?;
                let ys = go(tc, y, false, depth + 1)?;
                cartesian(xs, ys)
            }
            IntervalView::IMax(x, y) if neg => {
                let xs = go(tc, x, true, depth + 1)?;
                let ys = go(tc, y, true, depth + 1)?;
                cartesian(xs, ys)
            }
            IntervalView::IMax(x, y) => {
                let mut xs = go(tc, x, false, depth + 1)?;
                xs.extend(go(tc, y, false, depth + 1)?);
                xs
            }
            IntervalView::IMin(x, y) => {
                let mut xs = go(tc, x, true, depth + 1)?;
                xs.extend(go(tc, y, true, depth + 1)?);
                xs
            }
            IntervalView::INeg(x) => go(tc, x, !neg, depth + 1)?,
            IntervalView::OTerm(u) => match tc.st.terms.view(u) {
                Term::Var(i, es) if es.is_empty() => vec![vec![Lit::Var(i, !neg)]],
                _ => {
                    let u = if neg {
                        interval_unview(tc, IntervalView::INeg(u)).unwrap_or(u)
                    } else {
                        u
                    };
                    vec![vec![Lit::Term(u)]]
                }
            },
        })
    }
    fn cartesian(xs: Vec<Vec<Lit>>, ys: Vec<Vec<Lit>>) -> Vec<Vec<Lit>> {
        let mut out = Vec::with_capacity(xs.len() * ys.len());
        for x in &xs {
            for y in &ys {
                let mut c: Vec<Lit> = Vec::with_capacity(x.len() + y.len());
                c.extend(x.iter().map(|l| match l {
                    Lit::Var(i, b) => Lit::Var(*i, *b),
                    Lit::Term(t) => Lit::Term(*t),
                }));
                c.extend(y.iter().map(|l| match l {
                    Lit::Var(i, b) => Lit::Var(*i, *b),
                    Lit::Term(t) => Lit::Term(*t),
                }));
                out.push(c);
            }
        }
        out
    }

    let dnf = go(tc, t, false, 0)?;
    Ok(dnf
        .into_iter()
        .map(|lits| {
            let mut bs: BTreeMap<u32, BoolSet> = BTreeMap::new();
            let mut ts: Vec<TermId> = Vec::new();
            for l in lits {
                match l {
                    Lit::Var(i, b) => {
                        let e = bs.entry(i).or_default();
                        *e = e.union(BoolSet::singleton(b));
                    }
                    Lit::Term(t) => ts.push(t),
                }
            }
            (bs, ts)
        })
        .collect())
}

/// `decomposeInterval` (unprimed, `Primitive/Cubical/Base.hs:345-348`):
/// [`decompose_interval`] with every conjunct that constrains some variable to
/// *both* endpoints dropped (`traverse BoolSet.toSingleton`), so `i ∧ ~ i`
/// decomposes to no conjunct at all.  Each surviving conjunct maps its
/// variables to a single endpoint.
pub fn decompose_interval_consistent(
    tc: &mut Tc<'_>,
    t: TermId,
) -> TCM<Vec<(BTreeMap<u32, bool>, Vec<TermId>)>> {
    let mut out = Vec::new();
    'conj: for (bsm, ts) in decompose_interval(tc, t)? {
        let mut m = BTreeMap::new();
        for (v, bs) in bsm {
            match bs.to_singleton() {
                Some(b) => {
                    m.insert(v, b);
                }
                None => continue 'conj,
            }
        }
        out.push((m, ts));
    }
    Ok(out)
}

/// `isCanonical`: no leftover neutrals anywhere.
#[must_use]
pub fn is_canonical(cs: &[Conj]) -> bool {
    cs.iter().all(|(_, ts)| ts.is_empty())
}

/// `leqInterval r q`: `r ≤ q` in the interval lattice.
///
/// `(∨ rᵢ) ≤ (∨ qⱼ)` iff for every `i` there is a `j` with `rᵢ ≤ qⱼ`.
pub fn leq_interval(tc: &mut Tc<'_>, r: &[Conj], q: &[Conj]) -> TCM<bool> {
    for ri in r {
        let mut ok = false;
        for qj in q {
            if leq_conj(tc, ri, qj)? {
                ok = true;
                break;
            }
        }
        if !ok {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `leqConj r q`: `(∧ rᵢ) ≤ (∧ qⱼ)` iff `{qⱼ} ⊆ {rᵢ}`.
pub fn leq_conj(tc: &mut Tc<'_>, r: &Conj, q: &Conj) -> TCM<bool> {
    // `IntMap.isSubmapOfBy BoolSet.isSubsetOf qs rs`.
    for (k, qv) in &q.0 {
        match r.0.get(k) {
            Some(rv) if qv.is_subset_of(*rv) => {}
            _ => return Ok(false),
        }
    }
    let interval = interval_type(tc);
    // Deliberately no new constraints here: the same constraint would
    // otherwise be generated twice, and unless everything is accepted
    // `compareInterval` throws a pattern violation anyway.
    for t in &q.1 {
        let mut found = false;
        for u in &r.1 {
            let (t, u) = (*t, *u);
            if crate::conversion::try_conversion(tc, |tc| {
                crate::conversion::atom::compare_atom(
                    tc,
                    Comparison::CmpEq,
                    CompareAs::AsTermsOf(interval),
                    t,
                    u,
                )
            })? {
                found = true;
                break;
            }
        }
        if !found {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The type `I`, for labelling comparisons.  Falls back to a dummy when the
/// builtin is not registered; see the module header.
pub(crate) fn interval_type(tc: &mut Tc<'_>) -> Type {
    let s = tc
        .st
        .terms
        .nullary_sort(Tier::Persistent, crate::syntax_internal::NodeTag::IntervalUniv);
    match tc.st.cubical_names().interval {
        Some(q) => {
            let term = tc.st.terms.def(Tier::Persistent, q, &[]);
            Type { sort: s, term }
        }
        None => {
            let term = tc
                .st
                .terms
                .dummy(Tier::Persistent, agda_utils::intern("I"), &[]);
            Type { sort: s, term }
        }
    }
}

/// `compareInterval`.
pub fn compare_interval(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    i: Type,
    t0: TermId,
    u0: TermId,
) -> TCM<()> {
    let tb = crate::reduce::whnf(tc, t0)?;
    let ub = crate::reduce::whnf(tc, u0)?;
    let (t, u) = (*tb.value(), *ub.value());
    let blocked =
        matches!(tb, Blocked::Blocked(..)) || matches!(ub, Blocked::Blocked(..));
    if blocked {
        // With metas around, decomposition generates constraints that are
        // sufficient but not necessary, so compare atomically instead: that
        // can still prune and solve, and will not wrongly reject.
        let interval = interval_type(tc);
        return crate::conversion::atom::compare_atom(
            tc,
            Comparison::CmpEq,
            CompareAs::AsTermsOf(interval),
            t,
            u,
        );
    }
    let it = decompose_interval(tc, t)?;
    let iu = decompose_interval(tc, u)?;
    let x = leq_interval(tc, &it, &iu)?;
    let y = leq_interval(tc, &iu, &it)?;
    if x && y {
        return Ok(());
    }
    if is_canonical(&it) && is_canonical(&iu) {
        return crate::conversion::fail_conversion(tc, cmp, t, u, CompareAs::AsTermsOf(i));
    }
    let b1 = crate::meta_vars::unblock_on_any_meta_in(tc, t)?;
    let b2 = crate::meta_vars::unblock_on_any_meta_in(tc, u)?;
    pattern_violation(b1.either(b2))
}

/* -------------------------------------------------------------------------- */
/* Comparison on a face                                                       */
/* -------------------------------------------------------------------------- */

/// `inplaceS i t`: the substitution that maps variable `i` to `t` and leaves
/// every other variable alone.
///
/// # Deviation from the Haskell original
///
/// Upstream's `forallFaceMaps` builds a *shorter* context (`substContextN`)
/// and re-binds the constrained variables as let-bindings.  Here the context
/// length is preserved and the constrained variable simply becomes unused.
/// What is preserved is the meaning — the comparison happens under the
/// assumption `i = i0`/`i = i1` — and what is gained is that no context
/// surgery, no `updateContext` and no let-binding machinery is needed; what is
/// lost is that error messages mention a variable that the face has fixed.
fn inplace_s(tc: &mut Tc<'_>, i: u32, t: TermId) -> crate::syntax_internal::SubstId {
    let wk = crate::substitute::raise_s(&mut tc.st.terms, 1);
    let c = crate::substitute::cons_s(&mut tc.st.terms, t, wk);
    crate::substitute::lift_s(&mut tc.st.terms, i, c)
}

/// The substitution a face map induces.
fn face_subst(
    tc: &mut Tc<'_>,
    face: &BTreeMap<u32, BoolSet>,
) -> Option<crate::syntax_internal::SubstId> {
    let mut rho = crate::syntax_internal::SubstId::ID;
    // Descending, so that each `inplaceS` is independent of the others.
    for (i, bs) in face.iter().rev() {
        let b = bs.to_singleton()?;
        let end = interval_unview(
            tc,
            if b {
                IntervalView::IOne
            } else {
                IntervalView::IZero
            },
        )?;
        let s = inplace_s(tc, *i, end);
        rho = crate::substitute::compose_subst(&mut tc.st.terms, Tier::Scratch, rho, s);
    }
    Some(rho)
}

/// `equalTermOnFace`.
pub fn equal_term_on_face(
    tc: &mut Tc<'_>,
    phi: TermId,
    ty: Type,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    compare_term_on_face(tc, Comparison::CmpEq, phi, ty, u, v)
}

/// `compareTermOnFace`: `φ ⊢ u = v : A`.
pub fn compare_term_on_face(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    phi: TermId,
    ty: Type,
    u: TermId,
    v: TermId,
) -> TCM<()> {
    compare_term_on_face_k(tc, cmp, phi, ty, u, v, &mut |tc, _, cmp, ty, u, v| {
        crate::conversion::compare_term(tc, cmp, ty, u, v)
    })
}

/// `compareTermOnFace' k cmp phi ty u v` (`Conversion.hs:2341`): `k alpha
/// cmp (applySubst alpha ty) (applySubst alpha u) (applySubst alpha v)` on
/// every face map `alpha` of `phi`.
pub fn compare_term_on_face_k(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    phi: TermId,
    ty: Type,
    u: TermId,
    v: TermId,
    k: &mut dyn FnMut(&mut Tc<'_>, crate::syntax_internal::SubstId, Comparison, Type, TermId, TermId) -> TCM<()>,
) -> TCM<()> {
    let phi = crate::reduce::reduce(tc, phi)?;
    let faces = decompose_interval(tc, phi)?;
    for (face, leftover) in faces {
        if !leftover.is_empty() {
            // Some conjunct is still stuck on a neutral.  Upstream's
            // `ifBlockeds ts (kb ms) unblocked` asks whether the *conjunction*
            // of the leftovers is blocked, and the two answers are different
            // things:
            let mut b = Blocker::never();
            for t in &leftover {
                b = b.either(crate::meta_vars::unblock_on_any_meta_in(tc, *t)?);
            }
            if !b.is_never() {
                // Blocked on a meta: postpone, which is `kb ms` — upstream's
                // `postponed`, i.e. `addConstraint blocker (ValueCmpOnFace …)`.
                return crate::constraints::add_value_cmp_on_face(tc, b, cmp, phi, ty, u, v);
            }
            // Not blocked, merely neutral.  Upstream takes the `unblocked`
            // branch, which **ignores the leftovers and compares anyway**,
            // under the substitution the variable half of the conjunct gives
            // (`substContextN cxt xs`, with `xs` from `ms` alone).  So this
            // falls through to the comparison below rather than skipping it.
            //
            // # This used to be a `continue`, and the comment said it was safe
            //
            // "Nothing will ever unblock it: the face is a genuine hypothesis
            // we cannot discharge, so accept it rather than park an unsolvable
            // constraint."  That skipped the comparison outright, which is
            // **strictly more accepting than upstream** on every face whose
            // conjunct mentions a neutral interval expression — a wrong
            // accept, not a missing feature, and on the one comparison
            // (`rules::def::system`'s overlap-agreement check) where a wrong
            // accept makes a definition inconsistent rather than mistyped.
            // Comparing under the partial face map is what upstream does and
            // is never *less* sound than not comparing at all.
        }
        let Some(rho) = face_subst(tc, &face) else {
            // An inconsistent face (`i = i0 ∧ i = i1`): vacuously true.
            continue;
        };
        let site = crate::syntax_internal::subst_stats::site(crate::syntax_internal::subst_stats::Site::OnFace);
        // Lazy: the comparison forces only
        // what it inspects.  The sort is strict.
        let ty2 = Type {
            sort: crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, ty.sort),
            term: crate::substitute::defer(&mut tc.st.terms, rho, ty.term),
        };
        let u2 = crate::substitute::defer(&mut tc.st.terms, rho, u);
        let v2 = crate::substitute::defer(&mut tc.st.terms, rho, v);
        drop(site);
        k(tc, rho, cmp, ty2, u2, v2)?;
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* forallFaceMaps                                                             */
/* -------------------------------------------------------------------------- */

/// One face map: a *consistent* assignment of interval variables to endpoints.
///
/// This is the `IntMap Bool` that upstream's `forallFaceMaps` hands to its
/// continuation.
pub type FaceMap = BTreeMap<u32, bool>;

/// `decomposeInterval` (no prime): the consistent face maps of `phi`, each
/// paired with the neutral leftovers of its conjunct.
///
/// [`decompose_interval`] is upstream's `decomposeInterval'`, which keeps a
/// [`BoolSet`] per variable; this is the wrapper that drops the *inconsistent*
/// conjuncts — a variable pinned to both `i0` and `i1` describes the empty
/// face, and the empty face entails anything:
///
/// ```haskell
/// decomposeInterval t = do
///   xs <- decomposeInterval' t
///   let isConsistent xs = all (\ xs -> Set.size xs == 1) $ IntMap.elems xs
///   return [ (IntMap.map (head . Set.toList) bs, ts) | (bs,ts) <- xs, isConsistent bs ]
/// ```
///
/// # Why this is not itself `forallFaceMaps`
///
/// Upstream's `forallFaceMaps` also *enters* each face's context — it builds a
/// shortened context with `substContextN`, re-binds the constrained variables
/// as let-bindings and runs a continuation there.  The two callers in this
/// port each need a different half of that: [`compare_term_on_face`] wants the
/// substitution only (and keeps the context length, see [`inplace_s`]), and
/// [`crate::rules::lhs::partial`]'s `split_partial` wants the face map itself,
/// because what it builds from it is a *pattern* substitution and a shorter
/// telescope, not a context.  Sharing the decomposition and not the context
/// surgery is what keeps both honest.
pub fn consistent_face_maps(
    tc: &mut Tc<'_>,
    phi: TermId,
) -> TCM<Vec<(FaceMap, Vec<TermId>)>> {
    let cs = decompose_interval(tc, phi)?;
    let mut out = Vec::with_capacity(cs.len());
    'next: for (bs, ts) in cs {
        let mut m = FaceMap::new();
        for (i, b) in &bs {
            match b.to_singleton() {
                Some(v) => {
                    m.insert(*i, v);
                }
                None => continue 'next,
            }
        }
        out.push((m, ts));
    }
    Ok(out)
}

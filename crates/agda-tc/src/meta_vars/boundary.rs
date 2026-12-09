//! An interaction point's boundary: `isInteractionMetaB`
//! (`MetaVars.hs:1170`), `isFaceConstraint` (`MetaVars.hs:1830`) and
//! `tryAddBoundary` (`MetaVars.hs:1898`).
//!
//! Under `--cubical`, an equation `?0 Δ (i = i0) Γ = t` on an interaction
//! point that `assign` cannot solve (a frozen meta, or `inverseSubst` hitting
//! the endpoint) is recorded in the point's `ipBoundary`: the face `i = i0`
//! and `t`, abstracted over the meta's telescope.  The record is display
//! only (`getIPBoundary`, `typeAndFacesInMeta`, `getConstraintsMentioning`'s
//! redundant faces) and decides which unsolved constraints are reported as
//! `InteractionMetaBoundaries` rather than `UnsolvedConstraints`
//! (`isBoundaryConstraint`, `Pretty/Warning.hs:971`).
//!
//! # Deviation from the Haskell original
//!
//! `isInteractionMetaB`'s second route, `instantiateBlockingFull`, looks
//! through `BlockedConst` metas, which this port's `instantiate_full` does
//! not.  Where that route reaches one, the answer is [`Imb::Unknown`]: the
//! assignment goes on as upstream's (the boundary never decides a
//! verdict), and [`TCState::mark_ip_boundary_unknown`] makes every reader of
//! a boundary refuse.  So does a refusal inside the face computation.

use super::{check_linearity, inverse_subst_skip, meta_tel_up_to_path, meta_teletype, SubstCand};
use crate::monad::base::{MetaInstantiation, Tc, TCErr, TCM};
use crate::syntax_internal::{ArgInfoId, Elim, Subst, Term, TermId, Tier};
use crate::monad::state::InteractionId;
use agda_syntax::common::MetaId;

/// The arguments of a meta application, all `Apply`s.
pub type Args = Vec<(ArgInfoId, TermId)>;

/// `isInteractionMetaB`'s answer.
pub enum Imb {
    Yes(MetaId, InteractionId, Args),
    No,
    /// The `instantiateBlockingFull` route met a blocked meta.
    Unknown,
}

/// `isInteractionMeta`: the interaction point of `m`, if any
/// (`BiMap.invLookup`, solved points included).
fn interaction_of(tc: &Tc<'_>, m: MetaId) -> Option<InteractionId> {
    tc.st.interaction_points().find(|(_, ip)| ip.meta == Some(m)).map(|(ii, _)| ii)
}

fn any_interaction_point(tc: &Tc<'_>) -> bool {
    tc.st.interaction_points().any(|(_, ip)| ip.meta.is_some())
}

/// `isInteractionMetaB mid args`:
///
/// ```haskell
/// isInteractionMetaB mid args =
///   runMaybeT $ here mid args `mplus` do
///     lift (instantiateBlockingFull (MetaV mid (Apply <$> args))) >>= there
///   where
///     here mid args = do iid <- MaybeT (isInteractionMeta mid); pure (mid, iid, args)
///     there (MetaV m args) = do iid <- MaybeT (isInteractionMeta m)
///                               args <- MaybeT (pure (allApplyElims args))
///                               pure (m, iid, args)
///     there (Lam _ as) = there (absApp as (var 0))
///     there _ = mzero
/// ```
pub fn is_interaction_meta_b(tc: &mut Tc<'_>, mid: MetaId, args: &[(ArgInfoId, TermId)]) -> TCM<Imb> {
    if let Some(ii) = interaction_of(tc, mid) {
        return Ok(Imb::Yes(mid, ii, args.to_vec()));
    }
    // Neither route can succeed without an interaction point.
    if !any_interaction_point(tc) {
        return Ok(Imb::No);
    }
    let spine: Vec<Elim> = args.iter().map(|(i, t)| Elim::Apply(*i, *t)).collect();
    let t = tc.st.terms.meta_v(Tier::Scratch, mid, &spine);
    let t = super::instantiate_full::instantiate_full(tc, t)?;
    let mut ms = Vec::new();
    super::all_metas_in(tc, t, &mut ms);
    if ms.iter().any(|m| matches!(tc.st.meta(*m).instantiation, MetaInstantiation::BlockedConst(_))) {
        return Ok(Imb::Unknown);
    }
    let mut t = t;
    // A bound on the lambdas peeled.
    for _ in 0..4096 {
        match tc.st.terms.view(t) {
            Term::MetaV(m, _) => {
                let Some(ii) = interaction_of(tc, m) else {
                    return Ok(Imb::No);
                };
                let mut out = Vec::new();
                for e in tc.st.terms.spine(t).iter() {
                    match e {
                        Elim::Apply(i, a) => out.push((*i, *a)),
                        _ => return Ok(Imb::No),
                    }
                }
                return Ok(Imb::Yes(m, ii, out));
            }
            Term::Lam(_, b) => {
                let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
                t = crate::substitute::abs_app(&mut tc.st.terms, Tier::Scratch, b, v0);
            }
            _ => return Ok(Imb::No),
        }
    }
    Ok(Imb::Unknown)
}

/// What `isFaceConstraint` returns: the face (`IntMap Bool`, ascending), the
/// substitution candidate, and the context size `m` `rho` is built for.
pub struct Face {
    pub endps: Vec<(u32, bool)>,
    pub ids: SubstCand,
    pub ctx_len: usize,
}

/// `isFaceConstraint mid args` (`MetaVars.hs:1830`), in the current
/// context.  `Err(())`: [`Imb::Unknown`].
pub fn is_face_constraint(
    tc: &mut Tc<'_>,
    mid: MetaId,
    args: &[(ArgInfoId, TermId)],
) -> TCM<Result<Option<Face>, ()>> {
    use crate::conversion::cubical::{interval_view, IntervalView};
    // `(_, _, _) <- MaybeT $ isInteractionMetaB mid args`.
    match is_interaction_meta_b(tc, mid, args)? {
        Imb::Yes(..) => {}
        Imb::No => return Ok(Ok(None)),
        Imb::Unknown => return Ok(Err(())),
    }
    let n = args.len();
    // `m <- getContextSize`.
    let m = tc.env.context.len();
    // `TelV tel' _ <- telViewUpToPath n t`.
    let (tel1, _, _) = meta_tel_up_to_path(tc, mid, n)?;
    // `sub <- inverseSubst' isEndpoint tel' args`; `ids <- checkLinearity sub`.
    let Ok(sub) = inverse_subst_skip(tc, &tel1, args, true)? else {
        return Ok(Ok(None));
    };
    let Ok(ids) = check_linearity(tc, sub)? else {
        return Ok(Ok(None));
    };
    // `tel'' <- enterClosure mvar $ \_ -> getContextTelescope`.
    let tel2_len = meta_teletype(tc, mid).tel.len() as i64;
    let over = tel1.len() as i64 - tel2_len;
    // `endps = IntMap.fromList $ catMaybes $ zipWith' (\a i -> fin a (i -
    // over)) args (downFrom n)`: a later duplicate key wins.
    let mut endps: std::collections::BTreeMap<i64, bool> = std::collections::BTreeMap::new();
    for (j, (_, a)) in args.iter().enumerate() {
        let i = (n - 1 - j) as i64 - over;
        match interval_view(tc, *a) {
            IntervalView::IOne => {
                endps.insert(i, true);
            }
            IntervalView::IZero => {
                endps.insert(i, false);
            }
            _ => {}
        }
    }
    // `guard (not (IntMap.null endps))`; `guard (all (>= 0) (IntMap.keys endps))`.
    if endps.is_empty() || endps.keys().any(|k| *k < 0) {
        return Ok(Ok(None));
    }
    Ok(Ok(Some(Face {
        endps: endps.into_iter().map(|(k, b)| (k as u32, b)).collect(),
        ids,
        ctx_len: m as usize,
    })))
}

/// `boundary v` of `assign` (`MetaVars.hs:864`), run where upstream runs it
/// (a frozen meta, an argument `inverseSubst` cannot invert):
///
/// ```haskell
/// boundary v = runMaybeT do
///   _ <- MaybeT cubicalOption
///   (x, ip, args) <- MaybeT (isInteractionMetaB x args)
///   lift $ tryAddBoundary dir x ip args v target
/// ```
///
/// Never fails: a refusal or an undecidable step marks the boundaries
/// unknown instead (see the module header).
pub fn boundary(tc: &mut Tc<'_>, x: MetaId, args: &[(ArgInfoId, TermId)], v: TermId) {
    if tc.st.pragma_options().cubical.is_none() {
        return;
    }
    let r = (|| -> TCM<bool> {
        match is_interaction_meta_b(tc, x, args)? {
            Imb::Yes(x, ii, args) => try_add_boundary(tc, x, ii, &args, v),
            Imb::No => Ok(true),
            Imb::Unknown => Ok(false),
        }
    })();
    match r {
        Ok(true) => {}
        Ok(false) | Err(TCErr::NotImplemented(_)) => tc.st.mark_ip_boundary_unknown(),
        // Upstream's errors here are `__IMPOSSIBLE__`s or propagate; this
        // port keeps the assignment's own outcome and the boundary unknown.
        Err(_) => tc.st.mark_ip_boundary_unknown(),
    }
}

/// `tryAddBoundary dir x iid args v target` (`MetaVars.hs:1898`).
/// `Ok(false)`: undecidable here.
fn try_add_boundary(
    tc: &mut Tc<'_>,
    x: MetaId,
    ii: InteractionId,
    args: &[(ArgInfoId, TermId)],
    v: TermId,
) -> TCM<bool> {
    let n = args.len();
    // `rhsv = freeVarSet v`.
    let rhsv = crate::free::free_var_set(&mut tc.st.terms, &v);
    // `TelV tel' _ <- telViewUpToPath n t`.
    let (tel1, _, _) = meta_tel_up_to_path(tc, x, n)?;
    // `(_, endps, ids, rho) <- MaybeT $ isFaceConstraint x args`.
    let face = match is_face_constraint(tc, x, args)? {
        Err(()) => return Ok(false),
        Ok(None) => return Ok(true),
        Ok(Some(f)) => f,
    };
    // `guard (allVars ids)`.
    if !rhsv.iter().all(|i| face.ids.iter().any(|(j, _)| *j as usize == i)) {
        return Ok(true);
    }
    // `rho = prependS impossible ivs $ raiseS n`, `ivs = assocToList 0
    // ids` over the `m` variables of the constraint's context.  The gaps are
    // never read: every free variable of `v` is in `ids`.
    let hole = tc.st.terms.dummy(Tier::Scratch, agda_utils::intern("tryAddBoundary:gap"), &[]);
    let mut ivs: Vec<TermId> = vec![hole; face.ctx_len];
    for (i, u) in &face.ids {
        if (*i as usize) < ivs.len() {
            ivs[*i as usize] = *u;
        }
    }
    let tail = crate::substitute::raise_s(&mut tc.st.terms, n as u32);
    let rho = if ivs.is_empty() {
        tail
    } else {
        let run = tc.st.terms.push_subst_run(&ivs);
        tc.st.terms.push_subst(Subst::Cons { terms: run, tail })
    };
    // `v' = abstract tel' $ applySubst rho v`.
    let v1 = crate::substitute::apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, v);
    let v2 = crate::telescope::tele_lam(&mut tc.st.terms, Tier::Scratch, &tel1, v1);
    let Some(new_size) = term_size(tc, v2) else {
        return Ok(false);
    };
    // "Always store the constraint with the smaller termSize":
    // `if termSize t < termSize v' then keep else insert`.
    let old = tc
        .st
        .interaction_points()
        .find(|(i, _)| *i == ii)
        .and_then(|(_, ip)| ip.boundary.get(&face.endps).copied());
    if let Some(t) = old {
        let Some(old_size) = term_size(tc, t) else {
            return Ok(false);
        };
        if old_size < new_size {
            return Ok(true);
        }
    }
    let v2 = tc.st.terms.promote(v2).get();
    tc.st.set_interaction_point_face(ii, face.endps, v2);
    Ok(true)
}

/// `termSize` (`Syntax/Internal.hs:1575`): the nodes of a term, not
/// counting sort annotations or projections.  `None` past a bound (the
/// count is of the tree, and sharing can make it exponential).
pub fn term_size(tc: &mut Tc<'_>, root: TermId) -> Option<u64> {
    use crate::syntax_internal::Sort;
    tc.st.terms.force_deep(root);
    enum It {
        T(TermId),
        S(crate::syntax_internal::SortId),
        L(crate::syntax_internal::LevelId),
    }
    const BOUND: u64 = 1 << 22;
    let mut n: u64 = 0;
    let mut stack = vec![It::T(root)];
    let push_es = |stack: &mut Vec<It>, es: &[Elim]| {
        for e in es {
            match *e {
                Elim::Apply(_, t) => stack.push(It::T(t)),
                Elim::Proj(..) => {}
                Elim::IApply(a, b, r) => {
                    stack.push(It::T(a));
                    stack.push(It::T(b));
                    stack.push(It::T(r));
                }
            }
        }
    };
    while let Some(it) = stack.pop() {
        if n > BOUND {
            return None;
        }
        match it {
            It::T(t) => match tc.st.terms.term(t) {
                Term::Var(..) | Term::Def(..) | Term::Con(..) | Term::MetaV(..) => {
                    n += 1;
                    push_es(&mut stack, tc.st.terms.spine(t));
                }
                Term::Level(l) => stack.push(It::L(l)),
                Term::Lam(_, b) => {
                    n += 1;
                    stack.push(It::T(b.body));
                }
                Term::Lit(_) => n += 1,
                Term::Pi(d, b) => {
                    n += 1;
                    stack.push(It::T(tc.st.terms.dom(d).value));
                    stack.push(It::T(b.body.term));
                }
                Term::Sort(s) => stack.push(It::S(s)),
                Term::DontCare(u) => stack.push(It::T(u)),
                Term::Dummy(..) => n += 1,
            },
            It::S(s) => match tc.st.terms.sort(s) {
                Sort::Univ(_, l) => {
                    n += 1;
                    stack.push(It::L(l));
                }
                Sort::Inf(..)
                | Sort::SizeUniv
                | Sort::LockUniv
                | Sort::LevelUniv
                | Sort::IntervalUniv
                | Sort::DummyS(_) => n += 1,
                Sort::PiSort(d, s1, s2) => {
                    n += 1;
                    stack.push(It::T(tc.st.terms.dom(d).value));
                    stack.push(It::S(s1));
                    stack.push(It::S(s2.body));
                }
                Sort::FunSort(a, b) => {
                    n += 1;
                    stack.push(It::S(a));
                    stack.push(It::S(b));
                }
                Sort::UnivSort(a) => {
                    n += 1;
                    stack.push(It::S(a));
                }
                Sort::MetaS(..) | Sort::DefS(..) => {
                    n += 1;
                    push_es(&mut stack, tc.st.terms.sort_spine(s));
                }
            },
            It::L(l) => {
                n += 1;
                for p in tc.st.terms.level_plus(l) {
                    stack.push(It::T(p.atom));
                }
            }
        }
    }
    Some(n)
}

/// The arguments of `t` if it is `MetaV m es` with every `es` an `Apply`;
/// `Some(None)` if it is `MetaV m` with another elimination.
fn meta_app(tc: &mut Tc<'_>, t: TermId) -> Option<(MetaId, Option<Args>)> {
    let Term::MetaV(m, _) = tc.st.terms.view(t) else {
        return None;
    };
    let mut out = Vec::new();
    for e in tc.st.terms.spine(t).iter() {
        match e {
            Elim::Apply(i, a) => out.push((*i, *a)),
            _ => return Some((m, None)),
        }
    }
    Some((m, Some(out)))
}

/// `isBoundaryConstraint c` (`Pretty/Warning.hs:971`):
///
/// ```haskell
/// isBoundaryConstraint c =
///   enterClosure (theConstraint c) $ \case
///     ValueCmp _ _ (MetaV mid xs) y | Just xs <- allApplyElims xs ->
///       fmap g <$> liftTCM (isFaceConstraint mid xs)
///     ValueCmp _ _ y (MetaV mid xs) | Just xs <- allApplyElims xs ->
///       fmap g <$> liftTCM (isFaceConstraint mid xs)
///     _ -> pure Nothing
///   where g (a, _, _, _) = getRange a
/// ```
///
/// `Ok(Some(m))`: a boundary constraint on the meta `m` (whose range is
/// the warning's).  `Err(())`: not decidable here ([`Imb::Unknown`]).
pub fn is_boundary_constraint(
    tc: &mut Tc<'_>,
    c: crate::monad::state::ConstraintId,
) -> TCM<Result<Option<MetaId>, ()>> {
    use crate::monad::state::Constraint;
    let pc = tc.st.constraint(c).clone();
    let Constraint::ValueCmp { lhs, rhs, .. } = &pc.constraint.value else {
        return Ok(Ok(None));
    };
    let (lhs, rhs) = (lhs.get(), rhs.get());
    crate::constraints::in_constraint_closure(tc, c, |tc| {
        // The first arm whose guard holds; a failed `isFaceConstraint` is
        // the answer, the second arm is not tried after it.
        let pick = match meta_app(tc, lhs) {
            Some((m, Some(xs))) => Some((m, xs)),
            _ => match meta_app(tc, rhs) {
                Some((m, Some(xs))) => Some((m, xs)),
                _ => None,
            },
        };
        let Some((m, xs)) = pick else {
            return Ok(Ok(None));
        };
        Ok(is_face_constraint(tc, m, &xs)?.map(|f| f.map(|_| m)))
    })
}

/// `getConstraintsMentioning`'s `isRedundant` (`BasicOps.hs:706`) for the
/// interaction meta `m` whose `ipBoundary` has the faces `keys`:
///
/// ```haskell
/// isRedundant c = case allApplyElims =<< hasHeadMeta c of
///   Just apps -> caseMaybeM (isFaceConstraint m apps) (pure False) $ \(_, endps, _, _) ->
///     pure $ Set.member endps boundary
///   Nothing -> pure False
/// ```
///
/// over the constraint after `instantiateBlockingFull`, in its closure.
/// Only the `ValueCmp`/`ValueCmpOnFace` arms of `hasHeadMeta` are taken;
/// any other constraint is not redundant here (the caller then treats it
/// as possibly mentioning `m`).  A blocked meta in a side, which
/// `instantiateBlockingFull` would look through, is not redundant either.
pub fn is_redundant_face(
    tc: &mut Tc<'_>,
    c: crate::monad::state::ConstraintId,
    m: MetaId,
    keys: &[Vec<(u32, bool)>],
) -> TCM<bool> {
    use crate::monad::state::Constraint;
    if keys.is_empty() {
        return Ok(false);
    }
    let pc = tc.st.constraint(c).clone();
    let (lhs, rhs) = match &pc.constraint.value {
        Constraint::ValueCmp { lhs, rhs, .. } | Constraint::ValueCmpOnFace { lhs, rhs, .. } => {
            (lhs.get(), rhs.get())
        }
        _ => return Ok(false),
    };
    crate::constraints::in_constraint_closure(tc, c, |tc| {
        let mut sides = Vec::with_capacity(2);
        for s in [lhs, rhs] {
            let s = super::instantiate_full::instantiate_full(tc, s)?;
            let mut ms = Vec::new();
            super::all_metas_in(tc, s, &mut ms);
            if ms.iter().any(|x| matches!(tc.st.meta(*x).instantiation, MetaInstantiation::BlockedConst(_))) {
                return Ok(false);
            }
            sides.push(s);
        }
        // `isMeta u `mplus` isMeta v`, then `allApplyElims`.
        let hm = match meta_app(tc, sides[0]) {
            Some((x, a)) if x == m => Some(a),
            _ => match meta_app(tc, sides[1]) {
                Some((x, a)) if x == m => Some(a),
                _ => None,
            },
        };
        let Some(Some(apps)) = hm else {
            return Ok(false);
        };
        Ok(match is_face_constraint(tc, m, &apps)? {
            Ok(Some(f)) => keys.contains(&f.endps),
            _ => false,
        })
    })
}

//! The path-boundary half of `Agda.TypeChecking.Telescope`:
//! `telViewUpToPathBoundary'`, `fullBoundary`, `teleElims`, `telePatterns`
//! and `pathViewAsPi'whnf`.
//!
//! A private submodule of [`crate::telescope`], re-exported from there, so the
//! public paths are upstream's (`crate::telescope::tel_view_path_boundary`
//! and so on).  It is split out only because `telescope.rs` would otherwise
//! pass PORTING.md's ~1500-line threshold.
//!
//! # What a boundary is
//!
//! ```haskell
//! -- | Boundary conditions @[[ (i,(x,y)) ]] = [(i=0) -> x, (i=1) -> y]@.
//! newtype Boundary' x a = Boundary { theBoundary :: [(x,(a,a))] }
//! type Boundary = Boundary' Int Term
//! ```
//!
//! Peeling `PathP A x y` as though it were `(i : I) → A i` loses the fact
//! that the result must be `x` at `i0` and `y` at `i1`.  A boundary is where
//! that fact is kept: one entry per peeled path, keyed by the de Bruijn index
//! of the interval variable the path was read as binding.  The left-hand-side
//! checker turns each entry into an [`Pattern::IApplyP`], and every consumer
//! of an `IApplyP` — the reducer's endpoint rule, `patternsToElims`,
//! `checkIApplyConfluence` — reads the endpoints back out of it.  **Dropping
//! a boundary is the over-accepting direction**: it is exactly what would let
//! `bad : x ≡ y; bad i = x` through.

use agda_syntax::common::{ArgInfo, NamedArg};

use crate::monad::base::{Tc, TCM};
use crate::substitute::{apply_elims, apply_subst_term, apply_subst_type, raise, raise_s};
use crate::syntax_internal::{
    Abs, DBPatVar, DeBruijnPattern, Dom, DomId, Elim, NamedNameId, NodeTag, Pattern,
    PatternInfoId, Tele, Telescope, Term, TermId, Terms, Tier, Type,
};

/// `Boundary` (`Boundary' Int Term`).
///
/// `entries[k] = (i, (x, y))`: the interval variable with de Bruijn index `i`
/// must be `x` at `i0` and `y` at `i1`.  Outermost path first, as upstream's
/// list is.
///
/// # Deviation from the Haskell original
///
/// Upstream's `Boundary'` is polymorphic in the dimension so that a
/// substitution can pass through `TmBoundary` (dimensions as terms) and come
/// back with `varBoundary`, which is partial.  Nothing in this port
/// substitutes into a boundary — the one consumer, `update_problem_rest`,
/// turns it into patterns immediately, and patterns carry their own
/// substitution (`applyPatSubst` on `IApplyP`) — so only the `Int` instance
/// exists, and the partial conversion is not written.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Boundary {
    pub entries: Vec<(u32, (TermId, TermId))>,
}

impl Boundary {
    /// `null`.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// `snd <$> find ((i ==) . fst) boundary`.
    #[must_use]
    pub fn lookup(&self, i: u32) -> Option<(TermId, TermId)> {
        self.entries.iter().find(|(j, _)| *j == i).map(|(_, xy)| *xy)
    }
}

/// `pathViewAsPi'whnf`: read a **weak-head-normal** type `PathP A x y` as the
/// function type `(i : I) → A i`, together with its endpoints `(x, y)`.
///
/// ```haskell
/// (view -> PathType s l p a x y) | Just interval <- minterval ->
///   let name | Lam _ (Abs n _) <- unArg a = n
///            | otherwise = "i"
///   in Left ( ( defaultDom $ El intervalSort interval
///             , Abs name $ El (raise 1 s) $ raise 1 (unArg a) `apply` [defaultArg $ var 0] )
///           , (unArg x, unArg y) )
/// ```
///
/// `None` is upstream's `Right t`: not a path (or `INTERVAL` is not bound).
pub fn path_view_as_pi_whnf(
    tc: &mut Tc<'_>,
    t: Type,
) -> Option<((DomId, Abs<Type>), (TermId, TermId))> {
    let crate::monad::builtin::PathView::PathType { sort, ty, lhs, rhs, .. } =
        crate::monad::builtin::path_view(tc, t)
    else {
        return None;
    };
    let interval = crate::monad::builtin::get_builtin(
        tc.st,
        agda_syntax::builtin::BuiltinId::BuiltinInterval,
    )?;
    let dom = interval_dom(&mut tc.st.terms, interval);
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let rho = raise_s(&mut tc.st.terms, 1);
    let a1 = apply_subst_term(&mut tc.st.terms, Tier::Scratch, rho, ty.1);
    let s1 = crate::substitute::apply_subst_sort(&mut tc.st.terms, Tier::Scratch, rho, sort);
    let v0 = tc.st.terms.var(Tier::Scratch, 0, &[]);
    let body = apply_elims(&mut tc.st.terms, Tier::Scratch, a1, &[Elim::Apply(info, v0)]);
    let name = match tc.st.terms.term(ty.1) {
        Term::Lam(_, b) => b.name,
        _ => agda_utils::intern("i"),
    };
    Some((
        (dom, Abs::abs(name, Type { sort: s1, term: body })),
        (lhs.1, rhs.1),
    ))
}

/// `defaultDom $ El intervalSort interval`.
fn interval_dom(terms: &mut Terms, interval: TermId) -> DomId {
    let isort = terms.nullary_sort(Tier::Scratch, NodeTag::IntervalUniv);
    let info = terms.intern_arg_info(agda_syntax::common::default_arg_info());
    terms.alloc_dom(
        Tier::Scratch,
        Dom {
            info,
            name: NamedNameId::NONE,
            is_finite: false,
            tactic: None,
            sort: Some(isort),
            value: interval,
        },
    )
}

/// `telViewUpToPathBoundary' n t`: peel up to `n` (all, if `None`) function
/// domains **or path types** off `t`, reducing before each step, and return
/// the boundary the peeled paths impose.
///
/// ```haskell
/// telViewUpToPathBoundary' n t = if n == 0 then done t else do
///   pathViewAsPi' t >>= \case
///     Left ((a, b), xy)     -> addEndPoints xy <$> recurse a b
///     Right (El _ (Pi a b)) -> recurse a b
///     Right t               -> done t
///   where
///     done t      = return (TelV EmptyTel t, empty)
///     recurse a b = first (absV a (absName b)) <$> do
///       underAbstractionAbs a b $ \b -> telViewUpToPathBoundary' (n - 1) b
///     addEndPoints xy (telv@(TelV tel _), Boundary cs) =
///       let !s = size tel - 1
///       in (telv, Boundary $ (s, raise (size tel) xy) : cs)
/// ```
///
/// Input `Δ ⊢ t`; output `Δ.Γ ⊢ b`, and for each `(i, (x, y))` in the
/// boundary, `Δ.Γ ⊢ i : I` and `Δ.Γ ⊢ [(i=0) → x; (i=1) → y] : T` where `T`
/// is the codomain of the `PathP` at `i` — i.e. the endpoints are *not*
/// applied to the variables bound after `i`; [`full_boundary`] does that.
///
/// # Deviation from the Haskell original
///
/// A loop rather than recursion (the telescope is user-sized), so
/// `addEndPoints`' arithmetic is done once at the end: a path peeled when
/// `k` binders had already been peeled, out of `N` in total, is variable
/// `N - 1 - k` and its endpoints — which live under those `k` binders — are
/// raised by `N - k`.  That is upstream's `size tel - 1` and `raise (size
/// tel)`, with `size tel = N - k` the length of the telescope from that
/// binder inwards.
///
/// Each step reduces with `whnf` under the telescope peeled so far, as
/// `rules::lhs`'s `pi_view` always has; upstream's `reduce` is the same
/// weak-head step.
pub fn tel_view_up_to_path_boundary_(
    tc: &mut Tc<'_>,
    n: Option<usize>,
    t0: Type,
) -> TCM<(Telescope, Type, Boundary)> {
    let mut tel = Tele::empty();
    let mut marks: Vec<(usize, TermId, TermId)> = Vec::new();
    let mut t = t0;
    while n.is_none_or(|n| tel.len() < n) {
        let so_far = tel.clone();
        let b = tc.add_context_tele(&so_far, |tc| crate::reduce::whnf(tc, t.term))?;
        t = Type {
            sort: t.sort,
            term: b.ignore(),
        };
        if let Some(((dom, cod), (x, y))) = path_view_as_pi_whnf(tc, t) {
            marks.push((tel.len(), x, y));
            tel.extend(cod.name, dom);
            t = cod.body;
            continue;
        }
        let Term::Pi(dom, cod) = tc.st.terms.term(t.term) else {
            break;
        };
        tel.extend(cod.name, dom);
        t = if cod.is_no_abs() {
            let rho = raise_s(&mut tc.st.terms, 1);
            apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, cod.body)
        } else {
            cod.body
        };
    }
    let big_n = tel.len();
    let mut bs = Boundary::default();
    for (k, x, y) in marks {
        let by = (big_n - k) as u32;
        let x = raise(&mut tc.st.terms, Tier::Scratch, by, x);
        let y = raise(&mut tc.st.terms, Tier::Scratch, by, y);
        bs.entries.push(((big_n - 1 - k) as u32, (x, y)));
    }
    Ok((tel, t, bs))
}

/// `telViewPathBoundary = telViewUpToPathBoundary' (-1)`.
pub fn tel_view_path_boundary(tc: &mut Tc<'_>, t: Type) -> TCM<(Telescope, Type, Boundary)> {
    tel_view_up_to_path_boundary_(tc, None, t)
}

/// `telViewUpToPathBoundary n a`: [`tel_view_up_to_path_boundary_`] followed
/// by [`full_boundary`], so that every endpoint has the type of the final
/// codomain `b` rather than of its own path's codomain.
pub fn tel_view_up_to_path_boundary(
    tc: &mut Tc<'_>,
    n: Option<usize>,
    t: Type,
) -> TCM<(Telescope, Type, Boundary)> {
    let (tel, b, bs) = tel_view_up_to_path_boundary_(tc, n, t)?;
    let full = full_boundary(&mut tc.st.terms, &tel, &bs);
    Ok((tel, b, full))
}

/// `teleElims tel bs`: the telescope's own variables as a spine, with the
/// variables the boundary mentions eliminated by `IApply` rather than `Apply`.
///
/// ```haskell
/// teleElims tel (Boundary []) = map' Apply $ teleArgs tel
/// teleElims tel (Boundary boundary) = map' updateArg $ teleArgs tel
///   where
///     matchVar i = snd <$> find ((i ==) . fst) boundary
///     updateArg a@(Arg info p) =
///       case deBruijnView p of
///         Just i | Just (t,u) <- matchVar i -> IApply t u p
///         _                                 -> Apply a
/// ```
pub fn tele_elims(terms: &mut Terms, tel: &Telescope, bs: &Boundary) -> Vec<Elim> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        let i = (n - j - 1) as u32;
        let v = terms.var(Tier::Scratch, i, &[]);
        match bs.lookup(i) {
            Some((t, u)) => out.push(Elim::IApply(t, u, v)),
            None => out.push(Elim::Apply(terms.dom(e.dom).info, v)),
        }
    }
    out
}

/// `fullBoundary tel bs`: apply each endpoint to the variables bound *after*
/// its own interval variable, so that it has the type of the telescope's
/// final codomain.
///
/// ```haskell
/// fullBoundary tel bs =
///    let es = teleElims tel bs
///        l  = size tel
///    in Boundary $ map' (\ (i, xy) -> (i, xy `applyE` (drop (l - i) es))) $ theBoundary bs
/// ```
pub fn full_boundary(terms: &mut Terms, tel: &Telescope, bs: &Boundary) -> Boundary {
    let es = tele_elims(terms, tel, bs);
    let l = tel.len();
    let mut out = Boundary::default();
    for &(i, (x, y)) in &bs.entries {
        let rest = &es[(l - i as usize).min(es.len())..];
        let x = apply_elims(terms, Tier::Scratch, x, rest);
        let y = apply_elims(terms, Tier::Scratch, y, rest);
        out.entries.push((i, (x, y)));
    }
    out
}

/// `telePatterns tel bs`: the telescope's own variables as patterns, with the
/// variables the boundary mentions as `IApplyP`s carrying their endpoints.
///
/// ```haskell
/// telePatterns' f tel (Boundary []) = f tel
/// telePatterns' f tel (Boundary boundary) = recurse $ f tel
///   where
///     recurse = (fmap . fmap . fmap) updateVar
///     matchVar i = snd <$> find ((i ==) . fst) boundary
///     updateVar x =
///       case deBruijnView x of
///         Just i | Just (t,u) <- matchVar i -> IApplyP defaultPatternInfo t u x
///         _                                 -> VarP defaultPatternInfo x
/// ```
///
/// Entry `j` of an `n`-entry telescope is variable `n - j - 1`, the pattern
/// variable is named after the binder, and the `ArgInfo` is the domain's
/// (`teleNamedArgs`).
pub fn tele_patterns(
    terms: &Terms,
    tel: &Telescope,
    bs: &Boundary,
) -> Vec<NamedArg<DeBruijnPattern>> {
    let n = tel.len();
    let mut out = Vec::with_capacity(n);
    for (j, e) in tel.entries.iter().enumerate() {
        let info: ArgInfo = terms.arg_info(terms.dom(e.dom).info).clone();
        let i = (n - j - 1) as u32;
        let x = DBPatVar {
            name: e.name,
            index: i,
        };
        let p = match bs.lookup(i) {
            Some((t, u)) => Pattern::IApplyP(PatternInfoId(0), t, u, x),
            None => Pattern::VarP(PatternInfoId(0), x),
        };
        out.push(agda_syntax::common::Arg::new(
            info,
            agda_syntax::common::unnamed(p),
        ));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::default_arg_info;

    fn fixture() -> (Terms, Telescope) {
        let mut t = Terms::new();
        let info = t.intern_arg_info(default_arg_info());
        let l = t.closed_level(Tier::Persistent, 0);
        let set0 = t.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
        let ty = t.sort_term(Tier::Persistent, set0);
        let mut tel = Tele::empty();
        for k in 0..3 {
            let d = t.alloc_dom(
                Tier::Persistent,
                Dom {
                    info,
                    name: NamedNameId::NONE,
                    is_finite: false,
                    tactic: None,
                    sort: Some(set0),
                    value: ty,
                },
            );
            tel.extend(agda_utils::Symbol::from_index(k), d);
        }
        (t, tel)
    }

    /// With no boundary, `telePatterns` is `teleNamedArgs` and `teleElims` is
    /// `teleArgs`: all `VarP`/`Apply`, indices counting down.
    #[test]
    fn empty_boundary_is_the_plain_view() {
        let (mut t, tel) = fixture();
        let ps = tele_patterns(&t, &tel, &Boundary::default());
        let ixs: Vec<u32> = ps
            .iter()
            .map(|p| match &p.thing.thing {
                Pattern::VarP(_, x) => x.index,
                other => panic!("expected VarP, got {other:?}"),
            })
            .collect();
        assert_eq!(ixs, vec![2, 1, 0]);
        let es = tele_elims(&mut t, &tel, &Boundary::default());
        assert!(es.iter().all(|e| matches!(e, Elim::Apply(..))));
    }

    /// The variables the boundary names — and only those — become `IApplyP`
    /// with exactly the boundary's endpoints; the others stay `VarP`.
    #[test]
    fn boundary_variables_become_iapply_patterns() {
        let (mut t, tel) = fixture();
        let x = t.var(Tier::Scratch, 7, &[]);
        let y = t.var(Tier::Scratch, 8, &[]);
        let bs = Boundary {
            entries: vec![(1, (x, y))],
        };
        let ps = tele_patterns(&t, &tel, &bs);
        match &ps[1].thing.thing {
            Pattern::IApplyP(_, a, b, v) => {
                assert_eq!((*a, *b, v.index), (x, y, 1));
            }
            other => panic!("expected IApplyP, got {other:?}"),
        }
        assert!(matches!(ps[0].thing.thing, Pattern::VarP(..)));
        assert!(matches!(ps[2].thing.thing, Pattern::VarP(..)));
        let es = tele_elims(&mut t, &tel, &bs);
        assert!(matches!(es[1], Elim::IApply(a, b, _) if a == x && b == y));
        assert!(matches!(es[0], Elim::Apply(..)));
    }

    /// `fullBoundary` applies an endpoint to exactly the variables bound
    /// *after* its own dimension (`drop (l - i) es`), and the innermost
    /// dimension's endpoints are left alone.
    #[test]
    fn full_boundary_applies_the_inner_variables() {
        let (mut t, tel) = fixture();
        // Endpoints are neutral heads so that applying them extends a spine.
        let x = t.var(Tier::Scratch, 10, &[]);
        let y = t.var(Tier::Scratch, 11, &[]);
        let u = t.var(Tier::Scratch, 12, &[]);
        let w = t.var(Tier::Scratch, 13, &[]);
        let bs = Boundary {
            entries: vec![(2, (x, y)), (0, (u, w))],
        };
        let full = full_boundary(&mut t, &tel, &bs);
        let (i_outer, (x2, _)) = full.entries[0];
        assert_eq!(i_outer, 2);
        // Variable 2 is outermost, so its endpoints get the two inner ones:
        // `Apply (var 1)` and — because 0 is a dimension — `IApply u w (var 0)`.
        let sp = t.spine(x2).to_vec();
        assert_eq!(sp.len(), 2);
        assert!(matches!(sp[0], Elim::Apply(..)));
        assert!(matches!(sp[1], Elim::IApply(a, b, _) if a == u && b == w));
        let (i_inner, (u2, w2)) = full.entries[1];
        assert_eq!((i_inner, u2, w2), (0, u, w));
    }
}

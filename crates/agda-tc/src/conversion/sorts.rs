//! `Conversion.hs`'s `compareSort` / `leqSort` / `equalSort`, and the sort
//! arithmetic they need.
//!
//! # Why the sort *reducer* lives here
//!
//! `reduce.rs` is the term evaluator and does not touch sorts at all: nothing
//! in `Term` reduction ever needs to look inside a `Sort`, because a `Sort`
//! node is already a value as far as the abstract machine is concerned.  But
//! `PiSort`, `FunSort`, `UnivSort` and `MetaS` are *not* values — they are
//! stuck sort-level redexes, and upstream reduces them in
//! `instance Reduce Sort` (`Substitute.hs`), which is the same module that
//! holds `univSort'`/`funSort'`/`piSort'`.  So the whole sort-normalisation
//! story is one unit and it belongs next to the only caller that needs it.
//! [`reduce_sort`] is that instance.

use crate::conversion::{opts, CompareAs, Options};
use crate::monad::base::{pattern_violation, Comparison, Tc, TCM};
use crate::syntax_internal::{
    AbsKind, Blocked, Blocker, Elim, IsFibrant, SortId, Term, TermId, Tier, Univ as U,
};

use super::levels::{self, LevelView};

/* -------------------------------------------------------------------------- */
/* Sort arithmetic                                                            */
/* -------------------------------------------------------------------------- */

/// `SizeOfSort`: is a sort small (`Set l`, `Prop l`, …) or large (`Setωₙ`)?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SortSize {
    /// `SmallSort u`.
    Small(U),
    /// `LargeSort u n`, i.e. `Univωₙ`.
    Large(U, u32),
}

impl SortSize {
    #[must_use]
    pub fn univ(self) -> U {
        match self {
            SortSize::Small(u) | SortSize::Large(u, _) => u,
        }
    }
    /// The `n` of `Setωₙ`; a small sort counts as below every `Setωₙ`.
    #[must_use]
    pub fn level(self) -> Option<u32> {
        match self {
            SortSize::Small(_) => None,
            SortSize::Large(_, n) => Some(n),
        }
    }
}

/// `univFibrancy`.
#[must_use]
pub fn univ_fibrancy(u: U) -> IsFibrant {
    match u {
        U::UProp | U::UType => IsFibrant::IsFibrant,
        U::USSet => IsFibrant::IsStrict,
    }
}

/// `sizeOfSort`.
pub fn size_of_sort(tc: &mut Tc<'_>, s: SortId) -> Result<SortSize, Blocker> {
    use crate::syntax_internal::Sort::*;
    match tc.st.terms.view_sort(s) {
        Univ(u, _) => Ok(SortSize::Small(u)),
        SizeUniv | LockUniv | LevelUniv => Ok(SortSize::Small(U::UType)),
        IntervalUniv => Ok(SortSize::Small(U::USSet)),
        Inf(u, n) => Ok(SortSize::Large(u, n)),
        MetaS(m, _) => Err(Blocker::UnblockOnMeta(m)),
        FunSort(..) | PiSort(..) | UnivSort(_) | DefS(..) | DummyS(_) => Err(Blocker::never()),
    }
}

/// `isSmallSort`.
pub fn is_small_sort(tc: &mut Tc<'_>, s: SortId) -> bool {
    matches!(size_of_sort(tc, s), Ok(SortSize::Small(_)))
}

/// `univSort'`: the successor sort, if it computes.
pub fn univ_sort_of(tc: &mut Tc<'_>, tier: Tier, s: SortId) -> Result<SortId, Blocker> {
    use crate::syntax_internal::Sort::*;
    match tc.st.terms.view_sort(s) {
        Univ(u, l) => {
            let lv = levels::view(&tc.st.terms, l);
            let l1 = levels::alloc(&mut tc.st.terms, tier, &levels::level_suc(&lv));
            Ok(tc.st.terms.univ_sort(tier, u.univ_univ(), l1))
        }
        Inf(u, n) => Ok(tc.st.terms.inf_sort(tier, u.univ_univ(), n + 1)),
        // `SizeUniv : Setω`.
        SizeUniv => Ok(tc.st.terms.inf_sort(tier, U::UType, 0)),
        LockUniv | LevelUniv => {
            let l1 = tc.st.terms.closed_level(tier, 1);
            Ok(tc.st.terms.univ_sort(tier, U::UType, l1))
        }
        IntervalUniv => {
            let l1 = tc.st.terms.closed_level(tier, 1);
            Ok(tc.st.terms.univ_sort(tier, U::USSet, l1))
        }
        MetaS(..) | FunSort(..) | PiSort(..) | UnivSort(_) | DefS(..) | DummyS(_) => {
            Err(Blocker::never())
        }
    }
}

/// `funSort'`: the sort of a non-dependent function type, if it computes.
pub fn fun_sort_of(
    tc: &mut Tc<'_>,
    tier: Tier,
    a: SortId,
    b: SortId,
) -> Result<SortId, Blocker> {
    use crate::syntax_internal::Sort::*;
    let o = opts(tc);
    // `normLU`: without `--level-universe`, `LevelUniv` behaves as `Set 0`.
    let norm = |tc: &mut Tc<'_>, s: SortId| -> SortId {
        if !o.level_universe && matches!(tc.st.terms.view_sort(s), LevelUniv) {
            let l0 = tc.st.terms.closed_level(tier, 0);
            tc.st.terms.univ_sort(tier, U::UType, l0)
        } else {
            s
        }
    };
    let a = norm(tc, a);
    let b = norm(tc, b);
    let (sa, sb) = (tc.st.terms.view_sort(a), tc.st.terms.view_sort(b));
    match (sa, sb) {
        (Univ(u, la), Univ(u2, lb)) => {
            let va = levels::view(&tc.st.terms, la);
            let vb = levels::view(&tc.st.terms, lb);
            let v = levels::level_lub(&mut tc.st.terms, tier, &va, &vb);
            let l = levels::alloc(&mut tc.st.terms, tier, &v);
            Ok(tc.st.terms.univ_sort(tier, u.fun_univ(u2), l))
        }
        (Inf(ua, m), _) => {
            let sz = size_of_sort(tc, b)?;
            let n = sz.level().unwrap_or(0);
            Ok(tc
                .st
                .terms
                .inf_sort(tier, ua.fun_univ(sz.univ()), std::cmp::max(m, n)))
        }
        (_, Inf(ub, n)) => {
            let sz = size_of_sort(tc, a)?;
            let m = sz.level().unwrap_or(0);
            Ok(tc
                .st
                .terms
                .inf_sort(tier, sz.univ().fun_univ(ub), std::cmp::max(m, n)))
        }
        (LockUniv, LevelUniv) => Err(Blocker::never()),
        (LockUniv, _) => Ok(b),
        // No functions into lock types.
        (_, LockUniv) => Err(Blocker::never()),
        (IntervalUniv, IntervalUniv) => {
            let l0 = tc.st.terms.closed_level(tier, 0);
            Ok(tc.st.terms.univ_sort(tier, U::USSet, l0))
        }
        (IntervalUniv, Univ(..)) => Ok(b),
        (IntervalUniv, _) => Err(Blocker::never()),
        (Univ(_, la), IntervalUniv) => Ok(tc.st.terms.univ_sort(tier, U::USSet, la)),
        (_, IntervalUniv) => Err(Blocker::never()),
        (SizeUniv, _) => Ok(b),
        (_, SizeUniv) => match size_of_sort(tc, a)? {
            SortSize::Small(_) => Ok(tc
                .st
                .terms
                .nullary_sort(tier, crate::syntax_internal::NodeTag::SizeUniv)),
            SortSize::Large(..) => Err(Blocker::never()),
        },
        (LevelUniv, LevelUniv) => Ok(a),
        (_, LevelUniv) => Err(Blocker::never()),
        (LevelUniv, _) => match size_of_sort(tc, b)? {
            SortSize::Small(ub) => Ok(tc.st.terms.inf_sort(tier, ub, 0)),
            SortSize::Large(..) => Ok(b),
        },
        (MetaS(m, _), _) | (_, MetaS(m, _)) => Err(Blocker::UnblockOnMeta(m)),
        _ => Err(Blocker::never()),
    }
}

/// `piSort'`: the sort of a dependent function type, if it computes.
pub fn pi_sort_of(
    tc: &mut Tc<'_>,
    tier: Tier,
    s1: SortId,
    cod: crate::syntax_internal::Abs<SortId>,
) -> Result<SortId, Blocker> {
    if cod.kind == AbsKind::NoAbs {
        return fun_sort_of(tc, tier, s1, cod.body);
    }
    let occ = crate::free::var_occurrence_in(&mut tc.st.terms, 0, &cod.body);
    let Some(occ) = occ else {
        // The binder is not used after all; strengthen and fall back to
        // `funSort`.  `NoAbs` is the arena's own encoding of that, so the
        // strengthening is the substitution the `Abs` carries implicitly.
        let rho = crate::substitute::strengthen_s(
            &mut tc.st.terms,
            1,
            crate::syntax_internal::SubstId::ID,
        );
        let b = crate::substitute::apply_subst_sort(&mut tc.st.terms, tier, rho, cod.body);
        return fun_sort_of(tc, tier, s1, b);
    };
    pi_sort_abs(tc, tier, s1, cod.body, &occ.flex_rig, false)
}

/// `piSortAbs a s1 (Abs x s2) occ norm` (`Substitute.hs:1921`): the sort of a
/// pi type whose codomain sort `s2` (under the binder) mentions the bound
/// variable with occurrence `occ`.  `normalised` is `CodomainNormalised`:
/// the reducer passes it after `forceNoAbsSort` has reduced `s2`, and only
/// then may a weakly rigid occurrence be taken as final.
pub fn pi_sort_abs(
    tc: &mut Tc<'_>,
    tier: Tier,
    s1: SortId,
    s2: SortId,
    occ: &crate::free::FlexRig,
    normalised: bool,
) -> Result<SortId, Blocker> {
    let sz1 = size_of_sort(tc, s1);
    let sz2 = size_of_sort(tc, s2);
    match (sz1, sz2) {
        (Ok(SortSize::Small(u1)), Ok(SortSize::Small(u2))) => {
            use crate::free::FlexRig;
            match occ {
                FlexRig::StronglyRigid | FlexRig::Unguarded => {
                    Ok(tc.st.terms.inf_sort(tier, u1.fun_univ(u2), 0))
                }
                // "A weakly rigid occurrence might disappear after
                // normalisation (see #8393) so we refrain from making a final
                // verdict here, unless we are sure further normalisation will
                // not remove the dependency."
                FlexRig::WeaklyRigid if normalised => {
                    Ok(tc.st.terms.inf_sort(tier, u1.fun_univ(u2), 0))
                }
                FlexRig::WeaklyRigid => Err(Blocker::always()),
                FlexRig::Flexible(ms) => Err(ms.to_blocker()),
            }
        }
        (Ok(SortSize::Large(u1, n)), Ok(SortSize::Small(u2))) => {
            Ok(tc.st.terms.inf_sort(tier, u1.fun_univ(u2), n))
        }
        // A large codomain sort cannot depend on the domain variable.
        (_, Ok(SortSize::Large(..))) => Err(Blocker::never()),
        (Err(b), Ok(_)) | (Ok(_), Err(b)) => Err(b),
        (Err(b1), Err(b2)) => Err(b1.both(b2)),
    }
}

/* -------------------------------------------------------------------------- */
/* Sort reduction                                                             */
/* -------------------------------------------------------------------------- */

/// `instance Reduce Sort`: weak-head normalise a sort.
///
/// The result is always a sort that is *not* a reducible `PiSort`, `FunSort`,
/// `UnivSort` or instantiated `MetaS`.  The [`Blocked`] wrapper says which meta
/// is in the way when it is one, exactly as for terms.
pub fn reduce_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<Blocked<SortId>> {
    reduce_sort_at(tc, Tier::Scratch, s, 0)
}


/// `instance Reduce Level`:
///
/// ```haskell
/// reduce' (Max m as) = levelMax m <$> mapM reduce' as   -- Level
/// reduce' (Plus n l) = Plus n <$> reduce' l             -- PlusLevel
/// ```
///
/// [`levels::level_view`] is `reduce'` on the atom followed by the
/// `levelMax`-flattening that upstream's `Plus n (Level l)` case needs, and
/// [`levels::level_lub`] is `levelMax`'s own `⊔`.  The fold is a loop rather
/// than a fold over an owned list because the summand list is user-sized.
/// [`reduce_level`] at the scratch tier, for callers outside conversion
/// (`Mimer`'s `trySet`).
pub fn reduce_level_pub(
    tc: &mut Tc<'_>,
    l: crate::syntax_internal::LevelId,
) -> TCM<crate::syntax_internal::LevelId> {
    reduce_level(tc, Tier::Scratch, l)
}

fn reduce_level(
    tc: &mut Tc<'_>,
    tier: Tier,
    l: crate::syntax_internal::LevelId,
) -> TCM<crate::syntax_internal::LevelId> {
    let v = levels::view(&tc.st.terms, l);
    // The common case by far: a closed level has nothing to reduce.
    if v.plus.is_empty() {
        return Ok(l);
    }
    let mut acc = LevelView::closed(v.constant);
    for p in v.plus.clone() {
        let a = levels::level_view(tc, p.atom)?;
        let a = levels::level_plus(&a, p.n);
        acc = levels::level_lub(&mut tc.st.terms, tier, &acc, &a);
    }
    Ok(levels::alloc(&mut tc.st.terms, tier, &acc))
}

fn reduce_sort_at(
    tc: &mut Tc<'_>,
    tier: Tier,
    s: SortId,
    depth: u32,
) -> TCM<Blocked<SortId>> {
    // Recursive on the sort's structure (a 1000-ary `Pi` nests 1000
    // `FunSort`s); `reduce` on sorts has no limit upstream (`Reduce.hs:494`),
    // so the stack grows on demand (`agda_utils::stack`).
    agda_utils::stack::ensure_sufficient_stack(|| reduce_sort_go(tc, tier, s, depth))
}

fn reduce_sort_go(
    tc: &mut Tc<'_>,
    tier: Tier,
    s: SortId,
    depth: u32,
) -> TCM<Blocked<SortId>> {
    use crate::syntax_internal::Sort::*;
    // A deferred sort is forced first, so
    // that a sort handed back unchanged is the forced one.
    let s = tc.st.terms.force_sort(s);
    match tc.st.terms.view_sort(s) {
        // `Univ u l -> notBlocked . Univ u <$> reduce l` (`Reduce.hs:496`).
        //
        // This arm used to be folded in with the value sorts below, i.e. the
        // level was left alone.  That is not an optimisation, it is a missing
        // reduction with a visible consequence: the occurrence check in
        // [`pi_sort_of`] reads the level *structurally*, so `Set (?m x)` with
        // `?m` already solved to something not mentioning `x` still looks like
        // a flexible occurrence of `x`.  The `PiSort` then stays stuck for
        // ever, and the `HasPTSRule` constraint [`has_pts_rule`] files on it
        // can never make progress — it wakes on `?m`, re-derives the same
        // blocker, and `update_blocker` (which must drop a solved meta) turns
        // that into `alwaysUnblock`, i.e. an immediately-awake constraint that
        // re-runs identically.  Reducing the level is what makes the re-check
        // terminate.
        Univ(u, l) => {
            let l = reduce_level(tc, tier, l)?;
            Ok(Blocked::not_blocked(tc.st.terms.univ_sort(tier, u, l)))
        }
        // ```haskell
        // LevelUniv -> ifM isLevelUniverseEnabled done $
        //   return $ notBlocked (mkType 0)
        // ```
        // (`Reduce.hs:500`).  `Agda.Primitive` declares `Level : LevelUniv`,
        // and without `--level-universe` that sort *is* `Set`, so `List Level`
        // and `lzero ≡ lzero` are well-sorted.  Left un-reduced, every
        // comparison of `LevelUniv` against a `Set ?ℓ` failed (`UnequalTypes`).
        LevelUniv if !opts(tc).level_universe => {
            let l0 = tc.st.terms.closed_level(tier, 0);
            Ok(Blocked::not_blocked(tc.st.terms.univ_sort(tier, U::UType, l0)))
        }
        Inf(..) | SizeUniv | LockUniv | LevelUniv | IntervalUniv | DefS(..) | DummyS(_) => {
            Ok(Blocked::not_blocked(s))
        }
        // `instantiate' (MetaS x es)` (`Reduce.hs:280`):
        //
        // ```haskell
        // MetaS x es -> instantiate' (MetaV x es) >>= \case
        //   Sort s'      -> return s'
        //   MetaV x' es' -> return $ MetaS x' es'
        //   Def d es'    -> return $ DefS d es'
        // ```
        //
        // The `MetaV x' es'` arm used to answer `Blocked::on_meta(x', s)` —
        // blocked on the *new* meta but returning the *old* sort `MetaS x es`.
        // That is exactly the shape `killArgs` leaves: `performKill` solves a
        // sort meta `_9` with the term `MetaV _10 vars` (`Occurs.hs`), so
        // every reader after a prune got `MetaS _9 es` back, still looking
        // open.  `compareSort` then assigned `_9` a *second* time — over its
        // own instantiation — and `_10`, the meta that was supposed to carry
        // the solution, was left open for ever:
        // `postulate return : ∀ {A} → A → M A` was `[UnsolvedMetaVariables]`.
        // [`crate::reduce::instantiate_sort`] is the faithful port of the
        // whole `instance Instantiate Sort`, so read through it.
        MetaS(m, _) => {
            let s2 = crate::reduce::instantiate_sort(tc, s)?;
            match tc.st.terms.view_sort(s2) {
                MetaS(m2, _) if m2 == m => Ok(Blocked::on_meta(m, s)),
                _ => reduce_sort_at(tc, tier, s2, depth + 1),
            }
        }
        UnivSort(a) => {
            let ab = reduce_sort_at(tc, tier, a, depth + 1)?;
            let a = *ab.value();
            match univ_sort_of(tc, tier, a) {
                Ok(r) => reduce_sort_at(tc, tier, r, depth + 1),
                Err(_) => {
                    let rebuilt = tc.st.terms.univ_sort_of(tier, a);
                    Ok(ab.map(|_| rebuilt))
                }
            }
        }
        FunSort(a, b) => {
            let ab = reduce_sort_at(tc, tier, a, depth + 1)?;
            let bb = reduce_sort_at(tc, tier, b, depth + 1)?;
            let (a, b) = (*ab.value(), *bb.value());
            let blocked = ab.combine(bb, |_, _| ());
            match fun_sort_of(tc, tier, a, b) {
                Ok(r) => reduce_sort_at(tc, tier, r, depth + 1),
                Err(_) => {
                    let rebuilt = tc.st.terms.fun_sort(tier, a, b);
                    Ok(blocked.map(|()| rebuilt))
                }
            }
        }
        PiSort(d, s1, cod) => {
            let s1b = reduce_sort_at(tc, tier, s1, depth + 1)?;
            let codb = reduce_sort_at(tc, tier, cod.body, depth + 1)?;
            let s1 = *s1b.value();
            let cod = crate::syntax_internal::Abs {
                name: cod.name,
                kind: cod.kind,
                body: *codb.value(),
            };
            let blocked = s1b.combine(codb, |_, _| ());
            let mut cod = cod;
            // ```haskell
            // NotBlocked _ (s1 , s2Abs) -> do
            //   let dom = El s1 <$> a
            //   forceNoAbsSort dom s2Abs >>= \case
            //     Right s2 -> reduceB' $ FunSort s1 s2
            //     Left (s2Abs, flexRig) ->
            //       case piSortAbs a s1 s2Abs flexRig CodomainNormalised of …
            // ```
            // (`Reduce.hs:466-484`).  `forceNoAbsSort` reduces, under the
            // binder, every subterm of the codomain sort that mentions the
            // bound variable; an occurrence that survives is then final, so a
            // weakly rigid one (`Type (ℓ i)` for a variable `ℓ`) is the
            // `Inf` sort rather than a stuck `PiSort`.  Done on scratch sorts
            // only, where the reduct may live.
            if let (Blocked::NotBlocked(..), AbsKind::Abs, Tier::Scratch) =
                (&blocked, cod.kind, tier)
            {
                let mut dd = tc.st.terms.dom(d).clone();
                dd.sort = Some(s1);
                let dom_ty = tc.st.terms.alloc_dom(Tier::Scratch, dd);
                let under = crate::syntax_internal::Telescope {
                    entries: vec![crate::syntax_internal::TeleEntry { name: cod.name, dom: dom_ty }],
                };
                let (fvm, b) = tc.add_context_tele(&under, |tc| {
                    crate::free::reduce::force_not_free_sort(
                        tc,
                        &crate::free::VarSet::singleton(0),
                        cod.body,
                    )
                })?;
                {
                    cod.body = b;
                    match fvm.get(&0) {
                        Some(crate::free::reduce::IsFree::MaybeFree(_)) => {
                            // # Deviation
                            //
                            // `forceNotFree` reports the `FlexRig` of the
                            // variable's *last* occurrence (`IntMap.insert x'
                            // fr`), so which metas a flexible verdict blocks on
                            // depends on the traversal order, and level atoms
                            // are not ordered as upstream's.  The occurrence of
                            // the *reduced* codomain, combined over all
                            // occurrences (`varOccurrenceIn`), is used instead:
                            // its blocker is a superset, which only wakes more
                            // often (`Succeed/Issue3889` stalled on the
                            // one-meta blocker).
                            let Some(occ) = crate::free::var_occurrence_in(&mut tc.st.terms, 0, &b) else {
                                return crate::monad::base::impossible();
                            };
                            let fr = occ.flex_rig;
                            match pi_sort_abs(tc, tier, s1, b, &fr, true) {
                                Ok(r) => return reduce_sort_at(tc, tier, r, depth + 1),
                                Err(_) => {
                                    // `Left _ -> return $! blockedOn blockOcc $ PiSort a s1 s2Abs`.
                                    let occ = match fr {
                                        crate::free::FlexRig::Flexible(ms) => ms.to_blocker(),
                                        _ => Blocker::never(),
                                    };
                                    // The occurrence is flexible under a
                                    // meta that is *already solved* (the
                                    // reduced codomain still names it):
                                    // that blocker is satisfied before it
                                    // is filed, and the `HasPTSRule`
                                    // constraint postponed on it wakes at
                                    // once, comes back here and spins for
                                    // ever (TypeTopology's
                                    // `ReflexiveGraphs.Properties`: 300
                                    // thousand rounds, then out of memory).
                                    // As for the stuck `pi_sort_of` below:
                                    // instantiate the codomain fully and
                                    // decide again.  Once: afterwards it
                                    // names no solved meta.
                                    if !occ.is_never()
                                        && crate::constraints::update_blocker(tc, occ.clone())? != occ
                                    {
                                        let t = tc.st.terms.sort_term(Tier::Scratch, b);
                                        let t = crate::meta_vars::instantiate_full::instantiate_full(tc, t)?;
                                        if let Term::Sort(b2) = tc.st.terms.view(t) {
                                            if b2 != b {
                                                cod.body = b2;
                                                let again = tc.st.terms.pi_sort(tier, d, s1, cod);
                                                return reduce_sort_at(tc, tier, again, depth + 1);
                                            }
                                        }
                                    }
                                    let rebuilt = tc.st.terms.pi_sort(tier, d, s1, cod);
                                    return Ok(Blocked::on(occ, rebuilt));
                                }
                            }
                        }
                        // `Right s2 -> reduceB' $ FunSort s1 s2`: the variable
                        // was reduced away, so strengthen.
                        _ => {
                            let rho = crate::substitute::strengthen_s(
                                &mut tc.st.terms,
                                1,
                                crate::syntax_internal::SubstId::ID,
                            );
                            let b2 = crate::substitute::apply_subst_sort(&mut tc.st.terms, tier, rho, b);
                            let f = tc.st.terms.fun_sort(tier, s1, b2);
                            return reduce_sort_at(tc, tier, f, depth + 1);
                        }
                    }
                }
            }
            let mut res = pi_sort_of(tc, tier, s1, cod);
            // `forceNoAbsSort` is `forceNotFree`, which `reduce`s every
            // subterm the bound variable occurs in (`Free/Reduce.hs:16`,
            // `reduceIfFreeVars`), and `reduce` instantiates metas.  The
            // syntactic occurrence check in [`pi_sort_of`] does not, so an
            // occurrence under an *already solved* meta came back as
            // `Flexible {that meta}`: a blocker that is satisfied before it
            // is filed.  The `SortCmp` postponed on it was woken at once,
            // re-reduced to the same stale blocker, and spun for ever
            // (`Succeed/Issue4066`).  When the blocker mentions a solved
            // meta, instantiate the codomain fully — definitional, so it can
            // only remove occurrences upstream's reduction also removes —
            // and decide again, once.  This is weaker than upstream's
            // reduction (no δ/β), never stronger.
            if let Err(occ) = &res {
                let occ = occ.clone();
                if tier == Tier::Scratch
                    && crate::constraints::update_blocker(tc, occ.clone())? != occ
                {
                    let t = tc.st.terms.sort_term(Tier::Scratch, cod.body);
                    let t = crate::meta_vars::instantiate_full::instantiate_full(tc, t)?;
                    if let Term::Sort(b) = tc.st.terms.view(t) {
                        cod.body = b;
                        res = pi_sort_of(tc, tier, s1, cod);
                    }
                }
            }
            match res {
                Ok(r) => reduce_sort_at(tc, tier, r, depth + 1),
                Err(occ) => {
                    let rebuilt = tc.st.terms.pi_sort(tier, d, s1, cod);
                    // `Reduce.hs:477-482`.  When the two sub-sorts came back
                    // unblocked, the blocker that remains is the *occurrence*
                    // one — upstream's
                    //
                    //     let blockOcc = flexRigToBlocker flexRig
                    //     case piSortAbs … of
                    //       Left _  -> return $! blockedOn blockOcc $ PiSort a s1 s2Abs
                    //
                    // and `piSort'`'s `Left` carries exactly that blocker
                    // (`piSortAbs`'s `Flexible ms -> Left $! metaSetToBlocker ms`).
                    // Dropping it — which this arm used to do — turned a
                    // `PiSort` stuck only on an unsolved level meta into a
                    // *`NotBlocked` `PiSort`*, and `has_pts_rule`'s
                    // `NotBlocked _ t@PiSort{} -> no sb t` then reported
                    // `[InvalidTypeSort]` on a program upstream merely
                    // postpones.  `Blocked::on` keeps `Blocker::always` —
                    // which `pi_sort_of` returns for the weakly-rigid
                    // `CodomainNotNormalised` case that upstream's reducer
                    // cannot reach — degenerating to `NotBlocked`, so that
                    // case is left exactly as it was.
                    match blocked {
                        Blocked::Blocked(..) => Ok(blocked.map(|()| rebuilt)),
                        Blocked::NotBlocked(..) => Ok(Blocked::on(occ, rebuilt)),
                    }
                }
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Comparison                                                                 */
/* -------------------------------------------------------------------------- */

/// `compareSort`.
pub fn compare_sort(tc: &mut Tc<'_>, cmp: Comparison, s1: SortId, s2: SortId) -> TCM<()> {
    match cmp {
        Comparison::CmpEq => equal_sort(tc, s1, s2),
        Comparison::CmpLeq => leq_sort(tc, s1, s2),
    }
}

/// Turn a `PatternErr` out of a sort comparison into either a hard conversion
/// error (`neverUnblock`: nothing can make this true) or a postponed
/// `SortCmp` constraint.  This is upstream's `postponeIfBlocked`.
///
/// # The two `postponeIfBlocked`s are not the same function
///
/// `leqSort` and `equalSort` each define their own, and they differ in exactly
/// the error they raise (`Conversion.hs:1442` and `:1875`):
///
/// ```haskell
/// -- leqSort
/// if | blocker == neverUnblock -> typeError $ NotLeqSort s1 s2
/// -- equalSort
/// if | blocker == neverUnblock -> failConversion CmpEq (Sort s1) (Sort s2) AsTypes
/// ```
///
/// so the split is on the `Comparison` this was entered with — which is the
/// same key `fail_conversion` uses, and for the same reason: it is the
/// comparison that decides, not the shape of the operands.
fn postpone_if_blocked(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    s1: SortId,
    s2: SortId,
    k: impl FnOnce(&mut Tc<'_>) -> TCM<()>,
) -> TCM<()> {
    crate::monad::base::catch_pattern_err(tc, k, move |tc, blocker| {
        if blocker.is_never() {
            match cmp {
                Comparison::CmpLeq => crate::conversion::not_leq_sort(tc, s1, s2),
                Comparison::CmpEq => {
                    let t1 = tc.st.terms.sort_term(Tier::Scratch, s1);
                    let t2 = tc.st.terms.sort_term(Tier::Scratch, s2);
                    crate::conversion::fail_conversion(
                        tc,
                        Comparison::CmpEq,
                        t1,
                        t2,
                        CompareAs::AsTypes,
                    )
                }
            }
        } else {
            // Agda #7034: recompute the blocker, because solving a meta during
            // the failed attempt may already have unblocked it.
            //
            // # Deviation: an `alwaysUnblock` blocker is a refusal
            //
            // Upstream files the `SortCmp` even then (`Conversion.hs:1883`),
            // and `addConstraint'` puts it on the awake queue.  That is only
            // safe if the retry can make progress.  Where this port's sort
            // reducer reports a blocker upstream's would not (a stale
            // occurrence blocker, `pi_sort_of`'s weakly-rigid `always`), the
            // retry re-derives the same satisfied blocker and the awake queue
            // spins for ever — measured on `Succeed/Issue4066` before the
            // `PiSort` arm of `reduce_sort_at` learnt to instantiate.  So the
            // satisfied blocker escapes as a pattern violation: a refusal,
            // never an accept.
            let blocker = crate::constraints::update_blocker(tc, blocker)?;
            if blocker.is_always() {
                return pattern_violation(Blocker::always());
            }
            crate::constraints::add_sort_constraint(tc, blocker, cmp, s1, s2)
        }
    })
}

/// `leqSort`.
pub fn leq_sort(tc: &mut Tc<'_>, s1: SortId, s2: SortId) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::CompareSorts);
    crate::conversion::syn_eq::check_syntactic_equality(
        tc,
        |tc| {
            if s1 == s2 && !s1.is_scratch() {
                // Hash-consing makes id equality a sound syntactic-equality
                // test on the persistent tier; the fast path of upstream's
                // `checkSyntacticEquality`.
                return Ok(Some(()));
            }
            // `SynEq.checkSyntacticEquality s1 s2 (\_ _ -> return ())`
            // (`Conversion.hs:1432`): equal up to instantiating solved
            // metas.  Without it two scratch copies of one unreducible sort
            // (a `PiSort` over an open sort meta, compared by
            // `checkInternal`'s `compareSort` on a with-function's type,
            // `Succeed/Issue4570`) were each parked as a `SortCmp` constraint
            // that upstream never makes.
            Ok(crate::conversion::syn_eq::syntactic_equal_sort(tc, s1, s2)?.then_some(()))
        },
        |tc| leq_sort_unequal(tc, s1, s2),
    )
}

/// `leqSort`'s failure continuation.
fn leq_sort_unequal(tc: &mut Tc<'_>, s1: SortId, s2: SortId) -> TCM<()> {
    let s1b = reduce_sort(tc, s1)?;
    let s2b = reduce_sort(tc, s2)?;
    let (s1, s2) = (*s1b.value(), *s2b.value());
    let blocker = s1b.blocker().either(s2b.blocker());
    postpone_if_blocked(tc, Comparison::CmpLeq, s1, s2, |tc| {
        leq_sort_go(tc, s1, s2, blocker)
    })
}

fn leq_sort_go(tc: &mut Tc<'_>, s1: SortId, s2: SortId, blocker: Blocker) -> TCM<()> {
    use crate::syntax_internal::Sort::*;
    let o = opts(tc);
    let inf_in_inf = o.type_in_type || o.omega_in_omega;
    let no = |_tc: &mut Tc<'_>| pattern_violation::<()>(Blocker::never());
    let answer = |tc: &mut Tc<'_>, b: bool| if b { Ok(()) } else { no(tc) };
    let postpone = |_tc: &mut Tc<'_>| pattern_violation::<()>(blocker.clone());

    let (a, b) = (tc.st.terms.view_sort(s1), tc.st.terms.view_sort(s2));
    match (a, b) {
        (DummyS(_), _) | (_, DummyS(_)) => crate::monad::base::impossible(),

        (Univ(u, la), Univ(u2, lb)) => {
            if u <= u2 {
                let va = levels::view(&tc.st.terms, la);
                let vb = levels::view(&tc.st.terms, lb);
                levels::leq_level(tc, &va, &vb)
            } else {
                no(tc)
            }
        }
        (Inf(u, m), Inf(u2, n)) => answer(tc, u <= u2 && (m <= n || inf_in_inf)),
        (Univ(u, _), Inf(u2, _)) => answer(tc, u <= u2),
        (Inf(u, _), Univ(u2, _)) => answer(tc, u == u2 && o.type_in_type),

        // The bottom sorts: `s1 =< s2` can only hold by equality.
        (_, LockUniv) | (_, LevelUniv) | (_, IntervalUniv) | (_, SizeUniv) => {
            equal_sort(tc, s1, s2)
        }
        (_, Univ(U::UProp, l)) if is_closed_zero(tc, l) => equal_sort(tc, s1, s2),
        (_, Univ(U::UType, l)) if !o.prop && is_closed_zero(tc, l) => equal_sort(tc, s1, s2),

        (SizeUniv, Univ(..)) | (SizeUniv, Inf(..)) => no(tc),
        (LockUniv, Univ(..)) | (LockUniv, Inf(..)) => no(tc),
        (LevelUniv, Univ(..)) | (LevelUniv, Inf(..)) => no(tc),

        (IntervalUniv, Univ(U::UType, _)) | (IntervalUniv, Univ(U::UProp, _)) => no(tc),
        (IntervalUniv, Inf(u, _)) => answer(tc, univ_fibrancy(u) == IsFibrant::IsStrict),
        (IntervalUniv, Univ(U::USSet, lb)) => {
            let vb = levels::view(&tc.st.terms, lb);
            levels::leq_level(tc, &LevelView::closed(0), &vb)
        }

        (PiSort(..), _) | (_, PiSort(..)) => postpone(tc),
        (FunSort(..), _) | (_, FunSort(..)) => postpone(tc),
        (UnivSort(_), _) | (_, UnivSort(_)) => postpone(tc),
        (MetaS(..), _) | (_, MetaS(..)) => postpone(tc),

        // Postulated sorts do not reduce.
        (DefS(..), _) | (_, DefS(..)) => no(tc),
    }
}

fn is_closed_zero(tc: &Tc<'_>, l: crate::syntax_internal::LevelId) -> bool {
    let lv = tc.st.terms.level(l);
    lv.constant == 0 && lv.plus.is_empty()
}

/// `equalSort`.
pub fn equal_sort(tc: &mut Tc<'_>, s1: SortId, s2: SortId) -> TCM<()> {
    crate::stats::bump(crate::stats::Counter::CompareSorts);
    // `guardPointerEquality … $ SynEq.checkSyntacticEquality s1 s2 …`
    // (`Conversion.hs:1865`); see [`leq_sort`].  The pointer test is outside
    // the fuelled check, as in `compareAs`.
    if s1 == s2 && !s1.is_scratch() {
        return Ok(());
    }
    crate::conversion::syn_eq::check_syntactic_equality(
        tc,
        |tc| Ok(crate::conversion::syn_eq::syntactic_equal_sort(tc, s1, s2)?.then_some(())),
        |tc| equal_sort_unequal(tc, s1, s2),
    )
}

/// `equalSort`'s failure continuation.
fn equal_sort_unequal(tc: &mut Tc<'_>, s1: SortId, s2: SortId) -> TCM<()> {
    let s1b = reduce_sort(tc, s1)?;
    let s2b = reduce_sort(tc, s2)?;
    let (s1, s2) = (*s1b.value(), *s2b.value());
    if s1 == s2 && !s1.is_scratch() {
        return Ok(());
    }
    let blocker = s1b.blocker().either(s2b.blocker());
    postpone_if_blocked(tc, Comparison::CmpEq, s1, s2, |tc| {
        equal_sort_go(tc, s1, s2, blocker)
    })
}

fn equal_sort_go(tc: &mut Tc<'_>, s1: SortId, s2: SortId, blocker: Blocker) -> TCM<()> {
    use crate::syntax_internal::Sort::*;
    crate::conversion::deeper(tc, "equalSort", |tc| {
        let o = opts(tc);
        let inf_in_inf = o.type_in_type || o.omega_in_omega;
        let (a, b) = (tc.st.terms.view_sort(s1), tc.st.terms.view_sort(s2));
        match (a, b) {
            (DummyS(_), _) | (_, DummyS(_)) => crate::monad::base::impossible(),

            (MetaS(x, _), MetaS(y, _)) => {
                let xs: Vec<Elim> = tc.st.terms.view_sort_spine(s1).to_vec();
                let ys: Vec<Elim> = tc.st.terms.view_sort_spine(s2).to_vec();
                crate::conversion::atom::compare_metas(
                    tc,
                    Comparison::CmpEq,
                    CompareAs::AsTypes,
                    x,
                    &xs,
                    y,
                    &ys,
                )
            }
            (MetaS(x, _), _) => {
                let xs: Vec<Elim> = tc.st.terms.view_sort_spine(s1).to_vec();
                assign_sort_meta(tc, x, &xs, s2)
            }
            (_, MetaS(x, _)) => {
                let xs: Vec<Elim> = tc.st.terms.view_sort_spine(s2).to_vec();
                assign_sort_meta(tc, x, &xs, s1)
            }

            // `(Univ u a, Univ u' b) | u == u' -> equalLevel a b
            //  \`catchInequalLevel\` no` (`Conversion.hs:1905`), with
            //
            // ```haskell
            // catchInequalLevel m fail = m `catchError` \case
            //   TypeError{} -> fail
            //   err         -> throwError err
            // ```
            //
            // This is load-bearing and was missing.  `equalLevel`'s own
            // failure is `failConversion CmpEq (Level a) (Level b)
            // (AsTermsOf lvl)`, i.e. `[UnequalTerms]` *about the levels*; the
            // catch throws it away and re-enters `postponeIfBlocked`, which
            // reports `failConversion CmpEq (Sort s1) (Sort s2) AsTypes`,
            // i.e. `[UnequalTypes]` about the two sorts.  That is why
            // `Fail/Issue113`'s golden reads "The types Set₂ and Set are not
            // equal" and not "the levels 2 and 0".  Without the catch every
            // `Set m == Set n` mismatch in the corpus was labelled with the
            // level comparison that happened to be innermost.
            (Univ(u, la), Univ(u2, lb)) if u == u2 => {
                let va = levels::view(&tc.st.terms, la);
                let vb = levels::view(&tc.st.terms, lb);
                match levels::equal_level(tc, &va, &vb) {
                    Err(crate::monad::base::TCErr::TypeError(_)) => {
                        pattern_violation(Blocker::never())
                    }
                    r => r,
                }
            }
            (SizeUniv, SizeUniv)
            | (LockUniv, LockUniv)
            | (LevelUniv, LevelUniv)
            | (IntervalUniv, IntervalUniv) => Ok(()),
            (Inf(u, m), Inf(u2, n)) => {
                if u == u2 && (m == n || inf_in_inf) {
                    Ok(())
                } else {
                    pattern_violation(Blocker::never())
                }
            }
            (Univ(u, _), Inf(u2, _)) | (Inf(u, _), Univ(u2, _)) => {
                if u == u2 && o.type_in_type {
                    Ok(())
                } else {
                    pattern_violation(Blocker::never())
                }
            }

            (_, PiSort(d, sa, cod)) => pi_sort_equals(tc, s1, d, sa, cod, &blocker),
            (PiSort(d, sa, cod), _) => pi_sort_equals(tc, s2, d, sa, cod, &blocker),

            (_, FunSort(sa, sb)) => fun_sort_equals(tc, s1, sa, sb, &blocker),
            (FunSort(sa, sb), _) => fun_sort_equals(tc, s2, sa, sb, &blocker),

            (_, UnivSort(sb)) => univ_sort_equals(tc, s1, sb, &blocker),
            (UnivSort(sa), _) => univ_sort_equals(tc, s2, sa, &blocker),

            (DefS(d, _), DefS(d2, _)) if d == d2 => {
                let es1: Vec<Elim> = tc.st.terms.view_sort_spine(s1).to_vec();
                let es2: Vec<Elim> = tc.st.terms.view_sort_spine(s2).to_vec();
                // `computeElimHeadType d es es'` (`Conversion.hs:1933`).
                let ty = crate::conversion::atom::compute_elim_head_type(tc, d, &es1, &es2)?;
                let head = tc.st.terms.def(Tier::Scratch, d, &[]);
                crate::conversion::elims::compare_elims(tc, &[], &[], ty, head, &es1, &es2)
            }

            _ => pattern_violation(Blocker::never()),
        }
    })
}

/// `assignE DirEq x es (Sort s) AsTypes __IMPOSSIBLE__`.
fn assign_sort_meta(
    tc: &mut Tc<'_>,
    x: agda_syntax::common::MetaId,
    es: &[Elim],
    s: SortId,
) -> TCM<()> {
    let v = tc.st.terms.sort_term(Tier::Scratch, s);
    crate::conversion::assign_e(
        tc,
        crate::conversion::CompareDirection::DirEq,
        x,
        es,
        v,
        CompareAs::AsTypes,
        // Upstream passes `__IMPOSSIBLE__` for the retry continuation: a sort
        // meta that eta-expands is not a thing.
        |_tc, _u, _w| crate::monad::base::impossible(),
    )
}

/// `univSortEquals`: equate `s1` with `univSort s2`.
fn univ_sort_equals(
    tc: &mut Tc<'_>,
    s1: SortId,
    s2: SortId,
    blocker: &Blocker,
) -> TCM<()> {
    use crate::syntax_internal::Sort::*;
    let o = opts(tc);
    let inf_in_inf = o.type_in_type || o.omega_in_omega;
    let no = pattern_violation::<()>(Blocker::never());
    match tc.st.terms.view_sort(s1) {
        // Not successor sorts.
        Univ(U::UProp, _) | Inf(U::UProp, _) | SizeUniv | LevelUniv | LockUniv
        | IntervalUniv => no,
        Univ(U::UType, l1) => {
            if !(o.prop || o.guarded || o.level_universe) {
                let v1 = levels::view(&tc.st.terms, l1);
                let v2 = match levels::sub_level(1, &v1) {
                    Some(v) => v,
                    None => {
                        let l2 = crate::meta_vars::new_level_meta(tc)?;
                        let v2 = levels::view(&tc.st.terms, l2);
                        levels::equal_level(tc, &v1, &levels::level_suc(&v2))?;
                        v2
                    }
                };
                let l2 = levels::alloc(&mut tc.st.terms, Tier::Scratch, &v2);
                let lhs = tc.st.terms.univ_sort(Tier::Scratch, U::UType, l2);
                equal_sort(tc, lhs, s2)
            } else {
                pattern_violation(blocker.clone())
            }
        }
        Inf(u, 0) => {
            // Compute the predecessor(s) of `(S)Setω`; unique or bust.
            let mut cands: Vec<SortId> = Vec::new();
            if u != U::UProp && inf_in_inf {
                cands.push(s1);
            }
            if u == U::UType && inf_in_inf && o.prop {
                let d = tc.st.terms.inf_sort(Tier::Scratch, U::UProp, 0);
                cands.push(d);
            }
            if u == U::UType && o.sized_types {
                let d = tc
                    .st
                    .terms
                    .nullary_sort(Tier::Scratch, crate::syntax_internal::NodeTag::SizeUniv);
                cands.push(d);
            }
            match cands.len() {
                1 => equal_sort(tc, cands[0], s2),
                0 => no,
                _ => pattern_violation(blocker.clone()),
            }
        }
        Inf(u, n) if n > 0 && invertible_sort(o, u) => {
            let pred = tc.st.terms.inf_sort(Tier::Scratch, u, n - 1);
            equal_sort(tc, pred, s2)
        }
        _ => pattern_violation(blocker.clone()),
    }
}

/// Sorts that are the successor of exactly one other sort.
fn invertible_sort(o: Options, u: U) -> bool {
    match u {
        U::USSet => true,
        U::UType => !o.prop,
        U::UProp => false,
    }
}

/// `piSortEquals`: equate `s` with `piSort a s1 s2`.
fn pi_sort_equals(
    tc: &mut Tc<'_>,
    s: SortId,
    dom: crate::syntax_internal::DomId,
    s1: SortId,
    cod: crate::syntax_internal::Abs<SortId>,
    blocker: &Blocker,
) -> TCM<()> {
    if cod.kind == AbsKind::NoAbs {
        return crate::monad::base::impossible();
    }
    if !is_small_sort(tc, s) {
        return pattern_violation(blocker.clone());
    }
    // Force the codomain sort to be non-dependent by unifying it with a fresh
    // meta that cannot mention `x : a`.
    let s2p = crate::meta_vars::new_sort_meta(tc)?;
    let d = *tc.st.terms.dom(dom);
    let dom_ty = crate::syntax_internal::Type {
        sort: s1,
        term: d.value,
    };
    let entry = crate::monad::context::CxEntry {
        name: cod.name,
        dom: tc.st.terms.alloc_dom(
            Tier::Scratch,
            crate::syntax_internal::Dom {
                sort: Some(dom_ty.sort),
                ..d
            },
        ),
    };
    let raised = crate::substitute::raise_s(&mut tc.st.terms, 1);
    let s2p_raised = crate::substitute::apply_subst_sort(
        &mut tc.st.terms,
        Tier::Scratch,
        raised,
        s2p,
    );
    tc.add_context(entry, |tc| equal_sort(tc, cod.body, s2p_raised))?;
    fun_sort_equals(tc, s, s1, s2p, blocker)
}

/// `funSortEquals`' `err` (`Conversion.hs:2074`):
///
/// ```haskell
/// err = failConversion CmpEq (Sort s0) (Sort (FunSort s1 s2)) AsTypes
/// ```
///
/// `AsTypes`, so the tag is `UnequalTypes`.  The right-hand side is the
/// *unreduced* `funSort s1 s2`, which is the whole point of the message:
/// it says which PTS rule could not be satisfied.
fn fun_sort_err(tc: &mut Tc<'_>, s0: SortId, s1: SortId, s2: SortId) -> TCM<()> {
    let fs = tc.st.terms.fun_sort(Tier::Scratch, s1, s2);
    let lhs = tc.st.terms.sort_term(Tier::Scratch, s0);
    let rhs = tc.st.terms.sort_term(Tier::Scratch, fs);
    crate::conversion::fail_conversion(tc, Comparison::CmpEq, lhs, rhs, CompareAs::AsTypes)
}

/// `funSortEquals`: equate `s0` with `funSort s1 s2`.
fn fun_sort_equals(
    tc: &mut Tc<'_>,
    s0: SortId,
    s1: SortId,
    s2: SortId,
    blocker: &Blocker,
) -> TCM<()> {
    use crate::syntax_internal::Sort::*;
    let o = opts(tc);
    match tc.st.terms.view_sort(s0) {
        Inf(u, n) => {
            let z1 = size_of_sort(tc, s1);
            let z2 = size_of_sort(tc, s2);
            // Both sorts must be at most `n` in size and at most `u` in
            // fibrancy.
            for sz in [&z1, &z2].into_iter().flatten() {
                if let Some(n2) = sz.level() {
                    if n2 > n {
                        return fun_sort_err(tc, s0, s1, s2);
                    }
                }
                if univ_fibrancy(sz.univ()) > univ_fibrancy(u) {
                    return fun_sort_err(tc, s0, s1, s2);
                }
            }
            if let Ok(sz) = &z2 {
                if u != U::USSet && u != sz.univ() {
                    return fun_sort_err(tc, s0, s1, s2);
                }
            }
            match (&z1, &z2) {
                (Ok(a), Ok(b)) => {
                    let na = a.level();
                    let nb = b.level();
                    if na.is_none_or(|m| m < n) && nb.is_none_or(|m| m < n) {
                        return fun_sort_err(tc, s0, s1, s2);
                    }
                    if u != a.univ().fun_univ(b.univ()) {
                        return fun_sort_err(tc, s0, s1, s2);
                    }
                    pattern_violation(blocker.clone())
                }
                (Ok(a), Err(_)) => {
                    if a.univ() != U::USSet && a.level().is_none_or(|m| m < n) {
                        equal_sort(tc, s0, s2)
                    } else {
                        pattern_violation(blocker.clone())
                    }
                }
                (Err(_), Ok(b)) => {
                    if b.univ() == U::USSet {
                        return pattern_violation(blocker.clone());
                    }
                    let small = b.level().is_none_or(|m| m < n);
                    if small && u == U::USSet {
                        equal_sort(tc, s1, s2)
                    } else if small && !o.prop && (!o.level_universe || n > 0) {
                        let inf = tc.st.terms.inf_sort(Tier::Scratch, U::UType, n);
                        equal_sort(tc, inf, s1)
                    } else {
                        pattern_violation(blocker.clone())
                    }
                }
                _ => pattern_violation(blocker.clone()),
            }
        }
        Univ(u @ (U::UType | U::UProp), l) => {
            let l2 = force_univ(tc, u, s2)?;
            let vl = levels::view(&tc.st.terms, l);
            let vl2 = levels::view(&tc.st.terms, l2);
            levels::leq_level(tc, &vl2, &vl)?;
            // Agda #6211: the two steps above may have solved metas, so the
            // blocker must be recomputed from a freshly reduced `s1`.
            let s1b = reduce_sort(tc, s1)?;
            let s1 = *s1b.value();
            let blocker2 = s1b.blocker();
            let rhs = tc.st.terms.univ_sort(Tier::Scratch, u, l2);
            if u == U::UProp || o.prop || o.cubical || o.sized_types {
                match fun_sort_of(tc, Tier::Scratch, s1, rhs) {
                    Ok(s) => {
                        let lhs = tc.st.terms.univ_sort(Tier::Scratch, u, l);
                        equal_sort(tc, lhs, s)
                    }
                    Err(b) => pattern_violation(blocker2.either(b)),
                }
            } else {
                let l1 = force_univ(tc, U::UType, s1)?;
                let v1 = levels::view(&tc.st.terms, l1);
                let lub = levels::level_lub(&mut tc.st.terms, Tier::Scratch, &v1, &vl2);
                levels::equal_level(tc, &vl, &lub)
            }
        }
        SizeUniv => equal_sort(tc, s0, s2),
        LevelUniv => equal_sort(tc, s0, s2),
        _ => pattern_violation(blocker.clone()),
    }
}

/// `forceUniv u s`: read `s` as `Univ u l`, creating a level meta and a sort
/// constraint if it is not already of that shape.
fn force_univ(
    tc: &mut Tc<'_>,
    u: U,
    s: SortId,
) -> TCM<crate::syntax_internal::LevelId> {
    if let crate::syntax_internal::Sort::Univ(u2, l) = tc.st.terms.view_sort(s) {
        if u == u2 {
            return Ok(l);
        }
    }
    let l = crate::meta_vars::new_level_meta(tc)?;
    let target = tc.st.terms.univ_sort(Tier::Scratch, u, l);
    equal_sort(tc, s, target)?;
    Ok(l)
}

/// `inferUnivSort` (`TypeChecking/Sort.hs:64`): the sort of a sort.
///
/// # This function cannot fail, and that is the point
///
/// `univSort'` (`Substitute.hs:1761`) answers `Left neverUnblock` for
/// `MetaS`, `FunSort`, `PiSort`, `UnivSort`, `DefS` and `DummyS` — the six
/// stuck sorts.  Upstream **discards** that `Left` and answers `UnivSort s`:
///
/// ```haskell
/// inferUnivSort s = do
///   s <- reduce s
///   case univSort' s of
///     Right s' -> return s'
///     Left _ -> do
///       -- Jesper, 2020-04-19: With the addition of Setωᵢ and the PTS
///       -- rule SizeUniv : Setω, every sort (with no metas) now has a
///       -- bigger sort, so we do not need to add a constraint.
///       -- addConstraint $ HasBiggerSort s
///       return $ UnivSort s
/// ```
///
/// and `univSort` (`Substitute.hs:1775`) is the pure version of the same:
/// `fromRight (const $ UnivSort s) $ univSort' s`.  So *every* sort has a
/// successor sort in Agda 2.9.0, and neither `hasBiggerSort` nor `sortOf` has
/// a failure mode.
fn infer_univ_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<SortId> {
    let sb = reduce_sort(tc, s)?;
    let s = *sb.value();
    Ok(univ_sort_of(tc, Tier::Scratch, s)
        .unwrap_or_else(|_| tc.st.terms.univ_sort_of(Tier::Scratch, s)))
}

/// `hasBiggerSort = void . inferUnivSort` (`TypeChecking/Sort.hs:83`).
///
/// # Deviation from the Haskell original: removed, not renamed
///
/// This used to raise a conversion error when `univSort'` came back blocked on
/// `neverUnblock`, and add a `HasBiggerSort` constraint otherwise.  Both are
/// wrong: see [`infer_univ_sort`] for upstream's text, in which the error does
/// not exist and the constraint is commented out.  The raise site accounted
/// for **16 of the 1849 `test/Fail` cases and 20 of the 2002 `test/Succeed`
/// cases** that reached `agda-tc`'s `GenericError` catch-all, i.e. a fifth of
/// the whole bucket, and every one of them was a rejection `agda` cannot make:
/// `assign`'s `(Sort s, HasType{}) -> hasBiggerSort s` is the only caller that
/// matters, and upstream it is a no-op that exists to force the reduction.
pub fn has_bigger_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<()> {
    infer_univ_sort(tc, s).map(|_| ())
}

/// `alwaysValidCodomain`, the `where` clause of [`has_pts_rule`]
/// (`TypeChecking/Sort.hs:129`):
///
/// ```haskell
/// alwaysValidCodomain = \case
///   Inf{} -> True
///   Univ{} -> True
///   FunSort _ s -> alwaysValidCodomain s
///   PiSort _ _ s -> alwaysValidCodomain $ unAbs s
///   _ -> False
/// ```
///
/// Iterative rather than recursive, as user-sized data must be: the
/// `FunSort`/`PiSort` chain is as deep as the user's telescope, and this walks
/// only the right spine, so a loop is exact rather than approximate.
///
/// The fall-through is spelled out instead of a wildcard so that a sort added
/// to [`crate::syntax_internal::Sort`] has to be classified here.  Answering
/// `false` by default is the *checking* direction — it sends the caller to the
/// reduction below rather than letting it through — so the wildcard would be
/// safe; it would just be silent.
fn always_valid_codomain(tc: &Tc<'_>, mut s: SortId) -> bool {
    use crate::syntax_internal::Sort::*;
    loop {
        match tc.st.terms.sort(s) {
            Inf(..) | Univ(..) => return true,
            FunSort(_, b) => s = b,
            PiSort(_, _, cod) => s = cod.body,
            SizeUniv | LockUniv | LevelUniv | IntervalUniv | UnivSort(_) | MetaS(..)
            | DefS(..) | DummyS(_) => return false,
        }
    }
}

/// `hasPTSRule a x.s` (`TypeChecking/Sort.hs:108`): can we form the Pi type
/// `(x : a) → b` where `b : s`?
///
/// ```haskell
/// hasPTSRule a s = do
///   hasLevelUniv <- isLevelUniverseEnabled
///   if not hasLevelUniv || alwaysValidCodomain (unAbs s)
///   then yes
///   else do
///     sb <- reduceB =<< piSortM (unEl <$> a) (getSort a) s
///     case sb of
///       Blocked b t | neverUnblock == b -> no sb t
///                   | otherwise         -> postpone b
///       NotBlocked _ t@FunSort{}        -> no sb t
///       NotBlocked _ t@PiSort{}         -> no sb t
///       NotBlocked{}                    -> yes
///   where no sb t = typeError $ InvalidTypeSort t
/// ```
///
/// # Why this exists, and why it is `--level-universe`'s whole risk
///
/// The first line is the entire safety argument for honouring
/// `--level-universe`: **without** the option every PTS rule is valid and this
/// function is `Ok(())` before it looks at anything, so it cannot change a
/// default run.  **With** the option, `agda` runs a check that *rejects* Pi
/// types whose sort does not compute — `Set → Level` is `funSort Set₁
/// LevelUniv`, which is stuck, and `~/agda/test/Fail/LevelUnivFunSorts` and
/// `Fail/Issue5810` are exactly that, both `[InvalidTypeSort]`.
///
/// So an unported `hasPTSRule` plus an honoured `--level-universe` is a *wrong
/// accept*, and it is the only one the option has: the other four upstream
/// readers of `optLevelUniverse` were already here (`funSort'`'s `normLU` at
/// [`fun_sort_of`], and `Conversion.hs:1987`/`:2072` at [`univ_sort_equals`]
/// and [`fun_sort_equals`]).
///
/// # The blocked case
///
/// `postpone b = addConstraint b $ HasPTSRule a s`.  This used to raise a
/// [`pattern_violation`] instead, because the port had the constraint *kind*
/// but no solver arm, and dropping the obligation on the floor would have been
/// the wrong-accept shape one step removed.  That over-rejected: a Pi type
/// whose sort is stuck only on an unsolved *level* meta is the ordinary case
/// for `data D {a} (A : Set a) : Set a` with a named constructor argument —
/// `Agda.Builtin.List`'s `_∷_` is exactly it — and the pattern violation, with
/// no bracket to catch it, came out as a rejection.
///
/// [`crate::constraints::solve_constraint`] now has the arm, so this postpones
/// the way upstream does and the obligation is re-checked when the blocking
/// meta is solved.
pub fn has_pts_rule(
    tc: &mut Tc<'_>,
    d: crate::syntax_internal::DomId,
    s1: SortId,
    cod: crate::syntax_internal::Abs<SortId>,
) -> TCM<()> {
    let o = opts(tc);
    let cod_body = tc.st.terms.force_sort(cod.body);
    if !o.level_universe || always_valid_codomain(tc, cod_body) {
        return Ok(());
    }
    // `piSortM (unEl <$> a) (getSort a) s`, then `reduceB`.  `pi_sort_of`'s
    // `Err` is upstream's stuck `PiSort` smart constructor, so rebuild it and
    // let `reduce_sort` have the same look at it that `reduceB` does.
    let s = match pi_sort_of(tc, Tier::Scratch, s1, cod) {
        Ok(s) => s,
        Err(_) => tc.st.terms.pi_sort(Tier::Scratch, d, s1, cod),
    };
    let sb = reduce_sort(tc, s)?;
    let r = *sb.value();
    let blocker = sb.blocker();
    if matches!(sb, Blocked::Blocked(..)) {
        if blocker.is_never() {
            return invalid_type_sort(tc, r);
        }
        // `postpone b = addConstraint b $ HasPTSRule a s`.  The constraint's
        // payload is the *unreduced* Pi sort, matching upstream's `a`/`s`
        // being `hasPTSRule`'s own arguments rather than `reduceB`'s output.
        return crate::constraints::add_has_pts_rule(tc, blocker, d, s1, cod);
    }
    use crate::syntax_internal::Sort::*;
    match tc.st.terms.view_sort(r) {
        FunSort(..) | PiSort(..) => invalid_type_sort(tc, r),
        _ => Ok(()),
    }
}

/// `no sb t = typeError $ InvalidTypeSort t`, with the sort promoted out of
/// the scratch tier so the message survives it.
fn invalid_type_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<()> {
    use crate::monad::base::{TCErr, TypeError, TypeErrorData};
    let t = tc.st.terms.sort_term(Tier::Scratch, s);
    let p = tc.st.terms.promote(t);
    Err(TCErr::TypeError(Box::new(TypeErrorData {
        call: tc.env.call.clone(),
        range: tc.error_cold_range(),
        context: crate::monad::context::ContextId::EMPTY,
        checkpoint: tc.env.current_checkpoint,
        site: 0,
        kind: TypeError::InvalidTypeSort(p),
    })))
}

/// `sortOf`, restricted to what `assign` needs: the sort a *sort* lives in.
///
/// # What is deferred
///
/// Upstream's `sortOf` infers the sort of an arbitrary term, which needs the
/// whole of `CheckInternal.hs`.  `assign`'s `checkSolutionSort` is the only
/// caller in this wave, and there the solution is either a `Sort` — handled
/// here exactly — or something whose sort the conversion checker has already
/// guaranteed.  See `meta_vars::check_solution_sort`.
///
/// The arm that is *not* deferred is `sortOfT (Sort s) = return $ univSort s`
/// (`Sort.hs:195`), and `univSort` is total — see [`infer_univ_sort`].  This
/// used to raise a conversion error on a `neverUnblock` `univSort'`, which is
/// a rejection upstream cannot make; it never fired in either corpus, but it
/// is the same wrong raise site as the one `has_bigger_sort` carried.
pub fn sort_of_sort(tc: &mut Tc<'_>, s: SortId) -> TCM<SortId> {
    infer_univ_sort(tc, s)
}

/// `sortOf`, for the three head shapes `assign`'s `checkSolutionSort` meets in
/// practice.  `None` means "this port cannot infer it", and the caller then
/// checks nothing — which under-constrains rather than over-constrains.
///
/// ```haskell
/// sortOfT = \case
///   Sort s     -> return $ univSort s
///   Var i es   -> do t <- typeOfBV i;                 sortOfE t (Var i) es
///   Def f es   -> do t <- defType <$> getConstInfo f; sortOfE t (Def f) es
///   …
/// sortOfE a hd (e:es) = … applies the elim to `a` and recurses …
/// sortOfE a _  []     = return $ getSort a
/// ```
///
/// # Why the `Def`/`Var` arms are not optional
///
/// Without them `newTypeMeta_`'s sort meta is never solved.  `postulate q : ∀
/// x → T x` creates `_A : Sort _s`, solves `_A := T`'s domain by pattern
/// unification, and leaves `_s` open forever — so a correct file is rejected
/// with `[UnsolvedMetaVariables]`.  `agda` solves `_s` here, from the sort of
/// the *solution*, which is exactly what `newTypeMeta_`'s own comment says:
/// "If a type meta gets solved, then we do not have to check that it has a
/// sort.  The sort comes from the solution."
///
/// This is not a cubical gap — the same three lines reject the non-cubical
/// control `postulate Q : Set; T : Q → Set; q : ∀ x → T x` — but it is what
/// `Agda.Primitive.Cubical` hits first, at `IsOne1 : ∀ i j → IsOne i → …`.
///
/// # What is still deferred
///
/// `Lam`, `Con`, `Lit`, `Level` and `DontCare` return `None`; upstream has
/// `__IMPOSSIBLE__` there (`Sort.hs:205`).  A projection in the spine also
/// returns `None` (see `sortOfE` below).  `Pi` and `MetaV` have arms below.
pub fn sort_of(tc: &mut Tc<'_>, v: TermId) -> TCM<Option<SortId>> {
    use crate::syntax_internal::Term;
    // `sortOf t = … sortOfT =<< elimView LoneProjectionLikeToLambda t`
    // (`Sort.hs:186`): a projection-like application is turned postfix, so
    // that the head type below is never walked along a parameter-dropped
    // spine.  Only done when the head drops parameters, so that every other
    // term is untouched (`elimView` is the identity on it).
    let v = match tc.st.terms.view(v) {
        Term::Def(f, _) if crate::projection_like::drops_parameters(tc, f) => {
            crate::projection_like::elim_view(
                tc,
                crate::projection_like::LoneProjectionLike::ToLambda,
                v,
            )?
        }
        _ => v,
    };
    let mut skip = 0usize;
    let (head_ty, mut hd) = match tc.st.terms.view(v) {
        Term::Sort(s) => return Ok(Some(infer_univ_sort(tc, s)?)),
        Term::Def(f, _) => (
            crate::conversion::atom::compute_def_head_type(tc, f)?,
            tc.st.terms.def(Tier::Scratch, f, &[]),
        ),
        // ```haskell
        // Pi adom b -> do
        //   sa <- sortOf $ unEl $ unDom adom
        //   sb <- mapAbstraction adom (sortOf . unEl) b
        //   piSortM (unEl <$> adom) sa sb
        // ```
        //
        // # Deviation: the stored sorts, not a recursive re-inference
        //
        // Upstream recurses into the domain and the codomain because its
        // `Type` can carry `__DUMMY_SORT__`.  Here the two sorts are read off
        // the `Dom`'s type and the codomain `Type` directly, for two reasons.
        // The recursion would be over a `Pi` chain the user wrote and would
        // have to push a context entry per binder to make `typeOfBV` work
        // underneath: banned recursion over user-sized data, and
        // not a small amount of machinery for a `piSort` the arena already
        // computed when it built the node.  And getting it *wrong* costs an
        // over-rejection and never an over-acceptance: `checkSolutionSort`'s
        // `compareSort` either fails (the assignment is refused, which is what
        // a stuck sort already did) or leaves a sort meta open, as before.
        //
        // # Why the arm is here at all
        //
        // It is what solves `newTypeMeta_`'s sort meta for an unascribed
        // binder whose type turns out to be a function type — `∀ {ℓ}` in
        // `primComp : ∀ {ℓ} (A : (i : I) → Set (ℓ i)) → …`, where `ℓ` is
        // `I → Level`.  Without it that sort meta stays open for ever and
        // `Agda.Primitive.Cubical` is rejected `[UnsolvedMetaVariables]`,
        // which is the last thing holding the cubical prelude.
        Term::Pi(dom, cod) => {
            // # The stored sorts must be *reduced* first
            //
            // A stored sort is whatever `isType_` wrote when the `Pi` was
            // built, and for a domain checked through `isType_`'s `fallback`
            // (`isType' CmpEq e =<< newSortMeta`, `Term.hs:119`) that is the
            // sort *meta*, instantiated later — `postulate f : A → A` stores
            // `_7 → _8` with `_7 := Set 0`.  Upstream's recursive
            // `sortOf $ unEl $ unDom adom` never sees the meta (it asks `A`'s
            // type, `Set`), and `piSort'`/`funSort'` pattern-match on the
            // *reduced* sorts.  Without the `reduce_sort` both arguments were
            // `MetaS`, `pi_sort_of` answered `Err`, `sort_of` answered `None`,
            // and the sort meta of every unascribed definition whose value is
            // a function type — `id2 = id` — stayed open for ever
            // (`[UnsolvedMetaVariables]` on a correct file).  Instantiating an
            // already-solved meta is the same sort, so this can only make the
            // `compareSort` below see what upstream sees.
            //
            // # A sort still blocked after that is returned *stuck*
            //
            // `piSortM` (`Substitute.hs:1980`) never fails: when `piSort'`
            // cannot decide it returns the unevaluated `PiSort va s1 s2`, and
            // `checkSolutionSort` hands *that* to `compareSort`, which solves a
            // sort meta to it.  This arm used to answer `None` instead, so
            // `_A := (x : _a) → _b` with `_a`'s sort still open left `_A`'s own
            // sort meta unconstrained for ever — `Id₁ (λ f → λ a b → f a b)`,
            // all fifteen metas of `~/agda/test/Succeed/Issue1951`.  The stuck
            // node is the exact sort of this `Pi` (it is how the `Pi` itself
            // was built, in `rules::term`'s `checkPiTelescope` and
            // `check_internal`'s `sortOf`), so equating a meta with it is
            // what upstream does and not a guess.
            let sa = tc.st.terms.dom(dom).as_type().sort;
            let sa = *reduce_sort(tc, sa)?.value();
            let sb = crate::syntax_internal::Abs {
                name: cod.name,
                kind: cod.kind,
                body: *reduce_sort(tc, cod.body.sort)?.value(),
            };
            // `piSort' a s1 (NoAbs _ s2) = Right $ FunSort s1 s2`
            // (`Substitute.hs:1909`), and
            //
            // ```haskell
            // piSort' a s1 s2Abs@(Abs _ s2) = case varOccurrenceIn 0 s2 of
            //   Nothing -> Right $ FunSort s1 $ noabsApp __IMPOSSIBLE__ s2Abs
            //   Just o  -> piSortAbs a s1 s2Abs (varFlexRig o) CodomainNotNormalised
            // ```
            //
            // so a non-dependent codomain — `NoAbs`, or an `Abs` whose
            // variable does not occur — is a stuck `FunSort` (`funSortM`),
            // never a `PiSort`; `piSortEquals` treats a `NoAbs` one as
            // `__IMPOSSIBLE__`.
            //
            // # Deviation: a genuinely dependent stuck sort answers `None`
            //
            // Upstream would return the stuck `PiSort` there too.  Here
            // `compareSort` then goes down `piSortEquals`, which makes a fresh
            // `s2'` sort meta, equates the codomain sort with it, and — when
            // that first step prunes and asks for a retry, as it does when the
            // codomain sort is a meta applied to the bound variable — leaves
            // `s2'` behind, unreferenced and open for ever: measured on
            // `~/agda/test/Succeed/Inference-of-implicit-function-space`
            // (`λ r {x} → r {x = x}`), which that turned from exit 0 into
            // `[UnsolvedMetaVariables]`.  `None` is what this arm answered
            // before: the sort meta is left for something else to solve, which
            // can only under-solve.
            let fun = |tc: &mut Tc<'_>| -> Option<SortId> {
                if sb.kind == AbsKind::NoAbs {
                    Some(tc.st.terms.fun_sort(Tier::Scratch, sa, sb.body))
                } else if !crate::free::free_in(&mut tc.st.terms, 0, &sb.body) {
                    let rho = crate::substitute::strengthen_s(
                        &mut tc.st.terms,
                        1,
                        crate::syntax_internal::SubstId::ID,
                    );
                    let b = crate::substitute::apply_subst_sort(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        rho,
                        sb.body,
                    );
                    Some(tc.st.terms.fun_sort(Tier::Scratch, sa, b))
                } else {
                    None
                }
            };
            let _ = dom;
            return Ok(match pi_sort_of(tc, Tier::Scratch, sa, sb) {
                Ok(s) => Some(s),
                Err(_) => fun(tc),
            });
        }
        // `Var i es -> do a <- typeOfBV i; sortOfE a (Var i) es`.
        //
        // # Why this arm is here, and what it costs
        //
        // It is the *only* thing that solves the level meta in
        // `{-# BUILTIN ISONEEMPTY isOneEmpty #-}`.  `checkExpr isOneEmpty`
        // against `{ℓ} {A : Partial i0 (Set ℓ)} → PartialP i0 A` inserts `_l`
        // and `_A`; the conversion that follows is
        // `(o : IsOne i0) → _A o =?= (o : IsOne i0) → A o`, and `compareType`
        // (`Conversion.hs:1291`) compares the codomain *terms* only — it does
        // **not** compare their sorts.  So `_l` occurs nowhere in that
        // comparison.  What constrains it is `assign`'s `checkSolutionSort`:
        // the meta's own type `Partial i0 (Set _l)` applied to `o` is `Set _l`,
        // and `sortOf` of the solution `A o` is `Set ℓ`, so `compareSort CmpEq`
        // there is what gives `_l := ℓ`.  With the head a bound variable, that
        // is this arm and nothing else.
        //
        // An earlier attempt at this arm rejected `LevelUnification.agda` and
        // twenty more correct files with `[UnequalTypes]`.  The cause was the
        // bulk [`crate::telescope::pi_apply`] below: it walked the whole spine
        // against the *unreduced* head type, so a head type that only becomes
        // a `Pi` after unfolding either fell off the end (harmless `None`) or
        // — worse — skipped the reduction that upstream does *between* elims
        // and ended on a different `Sort`.  `sortOfE` reduces at every step
        // (`Sort.hs:222`), and the loop below now does the same.
        Term::Var(i, _) => {
            let Some(t) = crate::conversion::elims::type_of_bv_shifted(tc, i) else {
                return Ok(None);
            };
            (t, tc.st.terms.var(Tier::Scratch, i, &[]))
        }
        // `MetaV x es -> do a <- metaType x; sortOfE a (MetaV x) es`
        // (`Sort.hs:202`).
        //
        // # Why this arm is here
        //
        // `assign`'s `checkSolutionSort` meets it whenever one type meta is
        // solved by another: `data Singleton {a} {A : Set a} : A → Set where
        // [_] : ∀ x → Singleton x` elaborates the target's parameters as
        // `_a`, `_A`, and `_A := _X` (the type meta of the unascribed `x`)
        // is what solves `_X`'s sort meta `_s := Set _a`.  Without the arm
        // `_s` stayed open into `fitsIn`, the `leqSort` there was postponed
        // instead of failing, and `Fail/LargeIndicesWithoutK` lost its
        // `ConstructorDoesNotFitInData` to a later `NotLeqSort`.  The same arm
        // closes the unascribed `let F X = X` of
        // `~/agda/test/Succeed/Issue1028` (`_12 := _10`).  It was ported on
        // two branches independently; this is the merged version.
        //
        // An `IsSort` meta has no type (`__DUMMY_TYPE__` upstream), and a
        // `MetaV` *term* never names one; `None` there rather than a guess.
        Term::MetaV(x, _) => {
            let crate::monad::base::Judgement::HasType { ty: tt, .. } =
                tc.st.meta(x).judgement.clone()
            else {
                return Ok(None);
            };
            // # Not through `meta_type` when the spine covers the telescope
            //
            // `meta_type` *forces* the meta's `Teletype` into an iterated
            // `Pi` (the quadratic operation the `Teletype` representation
            // exists to avoid) and the loop below then takes it apart again
            // one binder at a time.  The telescope's binders are syntactic,
            // so applying the first `|tel|` arguments is one parallel
            // substitution into the stored body; the loop carries on from
            // there with whatever eliminations remain.
            let es0: Vec<Elim> = tc.st.terms.spine(v).to_vec();
            let n = tt.tel.len();
            let first: Option<Vec<TermId>> = es0
                .iter()
                .take(n)
                .map(|e| match e {
                    Elim::Apply(_, u) => Some(*u),
                    _ => None,
                })
                .collect();
            match first {
                Some(vs) if vs.len() == n => {
                    let rev: Vec<TermId> = vs.iter().rev().copied().collect();
                    let rho = crate::substitute::parallel_s(&mut tc.st.terms, &rev);
                    let a = crate::substitute::apply_subst_type(
                        &mut tc.st.terms,
                        Tier::Scratch,
                        rho,
                        tt.ty,
                    );
                    skip = n;
                    (a, tc.st.terms.meta_v(Tier::Scratch, x, &es0[..n]))
                }
                _ => (
                    crate::meta_vars::meta_type(tc, x)?,
                    tc.st.terms.meta_v(Tier::Scratch, x, &[]),
                ),
            }
        }
        _ => return Ok(None),
    };
    // `sortOfE`: apply the eliminations one at a time, reducing the type
    // before each one, then
    //
    //     sortOfE a hd [] = ifIsSort a return __IMPOSSIBLE__
    //
    // — **`unEl a`, not `getSort a`**.  The sort of `Q : Set` is `Set`, which
    // is `unEl (El (Set 1) (Sort (Set 0)))`; `getSort` of the same type is
    // `Set 1`, one universe too high, and feeding that to `compareSort`
    // against a sort meta would solve the meta to the wrong universe.
    //
    // A projection is upstream's
    //
    // ```haskell
    // Proj o f -> case unEl a' of
    //   Def{} -> do
    //     ~(El _ (Pi b c)) <- fromMaybe __IMPOSSIBLE__ <$> getDefType f a'
    //     hd' <- applyE <$> applyDef o f (argFromDom b $> hd [])
    //     sortOfE (c `absApp` (hd [])) hd' es
    // ```
    //
    // i.e. [`crate::conversion::elims::project_typed`] on the head built so
    // far — `Ω .Shape` in `~/agda/test/Succeed/Issue1292`'s
    // `p : ∀ {s} → Position Ω s`, whose binder's type meta is solved by
    // `Shape Ω`.  It used to answer `None` here, which left that sort meta
    // open.  An `IApply`, or a `Pi`/`Def` that fails to appear, still yields
    // `None`: upstream's `fallback` there is `patternViolation` /
    // `__IMPOSSIBLE__`, and "this port got the precondition wrong" must not
    // become "your program is wrong".
    //
    // The loop is over the spine the user wrote, so it is a loop and not a
    // recursion.
    let es: Vec<Elim> = tc.st.terms.spine(v).to_vec();
    let mut a = head_ty;
    for e in &es[skip..] {
        match *e {
            // `ba <- reduceB a; case unEl a' of Pi b c -> sortOfE (c `absApp` v) …`:
            // one reduction per elimination, which is
            // [`crate::telescope::pi_apply_m`].
            Elim::Apply(_, u) => {
                let Some(a2) = crate::telescope::pi_apply_m(tc, a, &[u])? else {
                    return Ok(None);
                };
                a = a2;
            }
            Elim::Proj(o, f) => {
                let ab = crate::reduce::whnf(tc, a.term)?;
                let a1 = crate::syntax_internal::Type { sort: a.sort, term: *ab.value() };
                if !matches!(tc.st.terms.view(a1.term), Term::Def(..)) {
                    return Ok(None);
                }
                let Some((_, a2)) = crate::conversion::elims::project_typed(tc, hd, a1, o, f)?
                else {
                    return Ok(None);
                };
                a = a2;
            }
            // ```haskell
            // IApply x y r -> do
            //   (b , c) <- fromMaybe __IMPOSSIBLE__ <$> isPath a'
            //   sortOfE (c `absApp` r) (hd . (e:)) es
            // ```
            //
            // (`Sort.hs:246`).  `isPath` is `pathViewAsPi'whnf`: `PathP A x y`
            // read as `(i : I) → A i`, so `c `absApp` r` is `A r`.  This is
            // what solves a type meta to `p i` for a path `p : A ≡ B`
            // (`Cubical.Data.Sigma.Properties`' `Σ-cong-fst`, whose
            // `B ∘ transp (λ j → p (i ∨ j)) i` makes `_∘_`'s domain meta
            // `p i`).  This arm used to answer `None`, so `checkSolutionSort`
            // postponed that assignment for ever.  A type that is not a path
            // still answers `None` (upstream's `__IMPOSSIBLE__`), which
            // postpones rather than guesses.
            Elim::IApply(_, _, r) => {
                let red = crate::reduce::reduce(tc, a.term)?;
                let t_red = crate::syntax_internal::Type { sort: a.sort, term: red };
                let crate::monad::builtin::PathView::PathType { sort, ty, .. } =
                    crate::monad::builtin::path_view(tc, t_red)
                else {
                    return Ok(None);
                };
                let info = tc
                    .st
                    .terms
                    .intern_arg_info(agda_syntax::common::default_arg_info());
                let term = crate::substitute::apply_elims(
                    &mut tc.st.terms,
                    Tier::Scratch,
                    ty.1,
                    &[Elim::Apply(info, r)],
                );
                a = crate::syntax_internal::Type { sort, term };
            }
        }
        hd = crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, hd, &[*e]);
    }
    let a = crate::reduce::reduce(tc, a.term)?;
    match tc.st.terms.view(a) {
        Term::Sort(s) => Ok(Some(s)),
        _ => Ok(None),
    }
}

/// Used by `constraints.rs` when it re-runs a stored `SortCmp`: the two sides
/// are `Term::Sort` nodes.
pub fn compare_sort_terms(
    tc: &mut Tc<'_>,
    cmp: Comparison,
    a: TermId,
    b: TermId,
) -> TCM<()> {
    let (Term::Sort(sa), Term::Sort(sb)) = (tc.st.terms.view(a), tc.st.terms.view(b)) else {
        return crate::monad::base::impossible();
    };
    compare_sort(tc, cmp, sa, sb)
}

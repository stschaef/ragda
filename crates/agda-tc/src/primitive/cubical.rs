//! `Agda.TypeChecking.Primitive.Cubical`: the types of the cubical primitives.
//!
//! Each function here is the *type* half of upstream's `primFoo'`, i.e. the
//! `runNamesT [] $ hPi' … nPi' …` block, transcribed binder for binder.  The
//! reduction half lives in [`crate::reduce`], which dispatches on
//! [`PrimitiveId`]; see [`crate::primitive`]'s deviation note on why the two
//! halves are separated here and not upstream.
//!
//! # What computes and what refuses
//!
//! `primIMin`, `primIMax`, `primINeg`, `primPOr`, `primPartial` and
//! `primPartialP` compute — the first three are `primIBin`/De Morgan, the next
//! is the `φ ∨ ψ` case split, and the last two are arity-0 unfoldings to a
//! fixed lambda.
//!
//! `primTransp`, `primHComp` and `primComp` **compute**.  The dispatch —
//! upstream's `primTransHComp` and `primComp` — is in `reduce/kan.rs`, and the
//! terms each equation produces are built by the pure builders at the bottom
//! of this file (`doPiKanOp`, `doPathPKanOp`, `mkComp`, and `compData`'s
//! `transp`-of-`hcomp`), with `combineSys` and `KanOperation` in [`base`].
//! The two remaining dispatch targets live in the submodules named after
//! their upstream modules: `doGlueKanOp` and `mkGComp` (a family that is a
//! `Glue` type) in [`glue`], `doHCompUKanOp` (an `hcomp` in the universe) in
//! [`hcompu`], with `hfill`, `fiber`, `headStop` and `TermPosition` in
//! [`base`].  The rule stays the one this port runs on: a Kan operation that computed the
//! wrong face would be a *wrong accept*, so where an equation is missing it
//! refuses, and where upstream answers `NoReduction` the term is stuck.

pub mod base;
pub mod glue;
pub mod hcompu;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::get_builtin_;
use crate::positivity::occurrence::Occurrence;
use crate::primitive::build::{Build, Open};
use crate::primitive::PrimitiveImpl;
use crate::syntax_internal::{Abs, AbsKind, DomId, Sort, SortId, Term, TermId, Tier, Type, Univ};
use agda_syntax::builtin::BuiltinId;
use agda_syntax::common::{Cubical, Hiding};

use base::{prim_interval_type, require_cubical};

/* -------------------------------------------------------------------------- */
/* Small builders shared by the signatures below                              */
/* -------------------------------------------------------------------------- */

/// `el $ cl primLevel`: `El (mkType 0) Level`.
pub(super) fn t_level(b: &mut Build<'_, '_>) -> TCM<Type> {
    let term = get_builtin_(b.tc.st, BuiltinId::BuiltinLevel)?;
    let sort = b.set_at(0);
    Ok(b.el_sort(sort, term))
}

/// `els (pure LevelUniv) (cl primLevel)`: `El LevelUniv Level`, which is what
/// the cubical signatures use for a level binder (`Rules/Builtin.hs` uses
/// `el primLevel` for the same binder in *its* table; both spellings occur
/// upstream and each site is transcribed as written).
fn t_level_in_level_univ(b: &mut Build<'_, '_>) -> TCM<Type> {
    use crate::syntax_internal::NodeTag;
    let term = get_builtin_(b.tc.st, BuiltinId::BuiltinLevel)?;
    let sort = b.tc.st.terms.nullary_sort(Tier::Scratch, NodeTag::LevelUniv);
    Ok(b.el_sort(sort, term))
}

/// `cl primLevelSuc <@> l`.
pub(super) fn lsuc(b: &mut Build<'_, '_>, l: TermId) -> TCM<TermId> {
    let f = crate::monad::builtin::get_builtin(b.tc.st, BuiltinId::BuiltinLevelSuc)
        .ok_or(TCErr::NotImplemented("BUILTIN LEVELSUC is not bound"))?;
    Ok(b.app(f, l))
}

/// `pPi' n φ body`:
///
/// ```haskell
/// pPi' n phi b = toFinitePi <$> nPi' n (elSSet $ cl isOne <@> phi) b
/// toFinitePi (El s (Pi d b)) = El s $ Pi (setRelevance irrelevant $ set dIsFinite True d) b
/// ```
///
/// The two flags are the whole content of the combinator: the domain is
/// `IsOne φ` marked **irrelevant** and **finite**, and it is `dIsFinite` that
/// makes the result a partial element rather than a function.  Dropping either
/// would make `Partial` a plain function type and silently admit a total
/// element where a partial one is required.
pub(crate) fn ppi<F>(b: &mut Build<'_, '_>, name: &str, phi: TermId, body: F) -> TCM<Type>
where
    F: FnOnce(&mut Build<'_, '_>, u32) -> TCM<Type>,
{
    let is_one = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOne)?;
    let applied = b.app(is_one, phi);
    let dom = b.el_sset0(applied);
    b.pi_general(Hiding::NotHidden, true, true, name, dom, body)
}

/// `sort . tmSort <$> l`: `Set l`, as a *type*.
pub(super) fn set_of_level(b: &mut Build<'_, '_>, l: TermId) -> Type {
    let s = b.tm_sort(l);
    b.sort_as_type(s)
}

/// `sort . tmSSort <$> l`: `SSet l`, as a *type*.
fn sset_of_level(b: &mut Build<'_, '_>, l: TermId) -> Type {
    let s = b.tm_ssort(l);
    b.sort_as_type(s)
}

pub(super) fn impl_of(ty: Type, arity: u32, occs: Vec<Occurrence>) -> PrimitiveImpl {
    PrimitiveImpl {
        ty: Some(ty),
        arity,
        arg_occurrences: occs,
    }
}

/* -------------------------------------------------------------------------- */
/* The interval                                                               */
/* -------------------------------------------------------------------------- */

/// `primIBin`'s type: `I → I → I`.
fn t_i_bin(tc: &mut Tc<'_>) -> TCM<Type> {
    let mut b = Build::new(tc);
    let i1 = prim_interval_type(b.tc)?;
    let i2 = prim_interval_type(b.tc)?;
    let i3 = prim_interval_type(b.tc)?;
    let inner = b.arrow(i2, i3);
    Ok(b.arrow(i1, inner))
}

/// `primIMin' = requireCubical CWithoutGlue >> primIBin IOne IZero`.
pub fn prim_imin(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    Ok(impl_of(t_i_bin(tc)?, 2, Vec::new()))
}

/// `primIMax' = requireCubical CWithoutGlue >> primIBin IZero IOne`.
pub fn prim_imax(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    Ok(impl_of(t_i_bin(tc)?, 2, Vec::new()))
}

/// `primINeg' : I → I`.
pub fn prim_ineg(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let a = prim_interval_type(b.tc)?;
    let r = prim_interval_type(b.tc)?;
    let t = b.arrow(a, r);
    Ok(impl_of(t, 1, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* Partial elements                                                           */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// primPartial' = ... hPi' "a" (els (pure LevelUniv) (cl primLevel)) (\ a ->
///                     nPi' "φ" primIntervalType $ \ _ ->
///                     nPi' "A" (sort . tmSort <$> a) $ \ bA ->
///                     (sort . tmSSort <$> a))
/// ```
///
/// Arity 0: the implementation is a constant, `λ a φ A → (o : IsOne φ) → A`.
pub fn prim_partial(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level_in_level_univ(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let i = prim_interval_type(b.tc)?;
        b.npi("φ", i, |b, _phi| {
            let av = b.var(a);
            let set_a = set_of_level(b, av);
            b.npi("A", set_a, |b, _ba| {
                let av = b.var(a);
                Ok(sset_of_level(b, av))
            })
        })
    })?;
    Ok(impl_of(t, 0, Vec::new()))
}

/// ```haskell
/// primPartialP' = ... hPi' "a" (els (pure LevelUniv) (cl primLevel)) (\ a ->
///                      nPi' "φ" primIntervalType $ \ phi ->
///                      nPi' "A" (pPi' "o" phi $ \ _ ->
///                                el' (cl primLevelSuc <@> a) (Sort . tmSort <$> a)) $ \ bA ->
///                      (sort . tmSSort <$> a))
/// ```
pub fn prim_partial_p(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level_in_level_univ(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let i = prim_interval_type(b.tc)?;
        b.npi("φ", i, |b, phi| {
            let phiv = b.var(phi);
            let dom = ppi(b, "o", phiv, |b, _o| {
                let av = b.var(a);
                let ls = lsuc(b, av)?;
                let s = b.tm_sort(av);
                let set_a = b.tc.st.terms.sort_term(Tier::Scratch, s);
                Ok(b.el_at(ls, set_a))
            })?;
            b.npi("A", dom, |b, _ba| {
                let av = b.var(a);
                Ok(sset_of_level(b, av))
            })
        })
    })?;
    Ok(impl_of(t, 0, Vec::new()))
}

/// ```haskell
/// primPOr = ... hPi' "a" (els (pure LevelUniv) (cl primLevel)) $ \ a ->
///               nPi' "i" primIntervalType $ \ i ->
///               nPi' "j" primIntervalType $ \ j ->
///               hPi' "A" (pPi' "o" (imax i j) $ \o ->
///                           el' (cl primLevelSuc <@> a) (Sort . tmSort <$> a)) $ \ bA ->
///               ((pPi' "i1" i $ \ i1 -> el' a $ bA <..> (cl primIsOne1 <@> i <@> j <@> i1))) -->
///               ((pPi' "j1" j $ \ j1 -> el' a $ bA <..> (cl primIsOne2 <@> i <@> j <@> j1))) -->
///               pPi' "o" (imax i j) (\ o -> el' a $ bA <..> o)
/// ```
pub fn prim_por(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level_in_level_univ(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let ti = prim_interval_type(b.tc)?;
        b.npi("i", ti, |b, i| {
            let tj = prim_interval_type(b.tc)?;
            b.npi("j", tj, |b, j| {
                let (iv, jv) = (b.var(i), b.var(j));
                let ij = base::imax(b.tc, iv, jv)?;
                let dom = ppi(b, "o", ij, |b, _o| {
                    let av = b.var(a);
                    let ls = lsuc(b, av)?;
                    let s = b.tm_sort(av);
                    let set_a = b.tc.st.terms.sort_term(Tier::Scratch, s);
                    Ok(b.el_at(ls, set_a))
                })?;
                b.hpi("A", dom, |b, ba| {
                    // (u : PartialP i (λ i1 → A (IsOne1 i j i1)))
                    let iv = b.var(i);
                    let u = ppi(b, "i1", iv, |b, i1| {
                        let one1 = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOne1)?;
                        let (iv, jv, i1v) = (b.var(i), b.var(j), b.var(i1));
                        let p = b.app(one1, iv);
                        let p = b.app(p, jv);
                        let p = b.app(p, i1v);
                        let bav = b.var(ba);
                        let applied = b.iapp(bav, p);
                        let av = b.var(a);
                        Ok(b.el_at(av, applied))
                    })?;
                    // (v : PartialP j (λ j1 → A (IsOne2 i j j1)))
                    let jv = b.var(j);
                    let v = ppi(b, "j1", jv, |b, j1| {
                        let one2 = get_builtin_(b.tc.st, BuiltinId::BuiltinIsOne2)?;
                        let (iv, jv, j1v) = (b.var(i), b.var(j), b.var(j1));
                        let p = b.app(one2, iv);
                        let p = b.app(p, jv);
                        let p = b.app(p, j1v);
                        let bav = b.var(ba);
                        let applied = b.iapp(bav, p);
                        let av = b.var(a);
                        Ok(b.el_at(av, applied))
                    })?;
                    // PartialP (i ∨ j) A
                    let (iv, jv) = (b.var(i), b.var(j));
                    let ij = base::imax(b.tc, iv, jv)?;
                    let res = ppi(b, "o", ij, |b, o| {
                        let (bav, ov) = (b.var(ba), b.var(o));
                        let applied = b.iapp(bav, ov);
                        let av = b.var(a);
                        Ok(b.el_at(av, applied))
                    })?;
                    let inner = b.arrow(v, res);
                    Ok(b.arrow(u, inner))
                })
            })
        })
    })?;
    Ok(impl_of(t, 6, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* Sub                                                                        */
/* -------------------------------------------------------------------------- */

/// `cl primPartial <#> a <@> phi <@> bA`.
fn partial_app(b: &mut Build<'_, '_>, a: TermId, phi: TermId, ba: TermId) -> TCM<TermId> {
    let p = get_builtin_(b.tc.st, BuiltinId::BuiltinPartial)?;
    let t = b.happ(p, a);
    let t = b.app(t, phi);
    Ok(b.app(t, ba))
}

/// ```haskell
/// primSubOut' = do
///   requireCubical CWithoutGlue
///   t <- runNamesT [] $
///        hPi' "a" (els (pure LevelUniv) (cl primLevel)) $ \ a ->
///        hPi' "A" (el' (cl primLevelSuc <@> a) (Sort . tmSort <$> a)) $ \ bA ->
///        hPi' "φ" primIntervalType $ \ phi ->
///        hPi' "u" (el's a $ cl primPartial <#> a <@> phi <@> bA) $ \ u ->
///        el's a (cl primSub <#> a <@> bA <@> phi <@> u) --> el' a bA
/// ```
///
/// **Computes, in full.**  Unlike the Kan operations this one has only two
/// equations and both are ported: `φ = i1` makes the subtype's element the
/// partial element at `1=1`, and an `inS x` under the eliminator is `x`.  See
/// [`crate::reduce`]'s `PrimSubOut` arm.
pub fn prim_sub_out(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let sub = get_builtin_(tc.st, BuiltinId::BuiltinSub)?;
    let mut b = Build::new(tc);
    let lvl = t_level_in_level_univ(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let ls = lsuc(b, av)?;
        let s = b.tm_sort(av);
        let set_a = b.tc.st.terms.sort_term(Tier::Scratch, s);
        let dom = b.el_at(ls, set_a);
        b.hpi("A", dom, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.hpi("φ", ti, |b, phi| {
                let (av, phiv, bav) = (b.var(a), b.var(phi), b.var(ba));
                let p = partial_app(b, av, phiv, bav)?;
                let av = b.var(a);
                let udom = b.els_at(av, p);
                b.hpi("u", udom, |b, u| {
                    // `cl primSub <#> a <@> bA <@> phi <@> u`
                    let av = b.var(a);
                    let t = b.happ(sub, av);
                    let bav = b.var(ba);
                    let t = b.app(t, bav);
                    let phiv = b.var(phi);
                    let t = b.app(t, phiv);
                    let uv = b.var(u);
                    let t = b.app(t, uv);
                    let av = b.var(a);
                    let dom = b.els_at(av, t);
                    let (av, bav) = (b.var(a), b.var(ba));
                    let cod = b.el_at(av, bav);
                    Ok(b.arrow(dom, cod))
                })
            })
        })
    })?;
    Ok(impl_of(t, 5, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* The Kan operations: the types (the reduction is in reduce/kan.rs)       */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// primTrans' = ... hPi' "a" (primIntervalType --> els (pure LevelUniv) (cl primLevel)) $ \ a ->
///                  nPi' "A" (nPi' "i" primIntervalType $ \ i -> (sort . tmSort <$> (a <@> i))) $ \ bA ->
///                  nPi' "φ" primIntervalType $ \ phi ->
///                  (el' (a <@> primIZero) (bA <@> primIZero) --> el' (a <@> primIOne) (bA <@> primIOne))
/// ```
///
/// **Computes**: `primTransHComp DoTransp`, in `reduce/kan.rs`.
pub fn prim_trans(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let ti = prim_interval_type(b.tc)?;
    let lvl = t_level_in_level_univ(&mut b)?;
    let lvl_fam = b.arrow(ti, lvl);
    let t = b.hpi("a", lvl_fam, |b, a| {
        let ti = prim_interval_type(b.tc)?;
        let a_fam = b.npi("i", ti, |b, i| {
            let (av, iv) = (b.var(a), b.var(i));
            let ai = b.app(av, iv);
            Ok(set_of_level(b, ai))
        })?;
        b.npi("A", a_fam, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.npi("φ", ti, |b, _phi| {
                let dom = at_endpoint(b, a, ba, BuiltinId::BuiltinIZero)?;
                let cod = at_endpoint(b, a, ba, BuiltinId::BuiltinIOne)?;
                Ok(b.arrow(dom, cod))
            })
        })
    })?;
    Ok(impl_of(t, 4, Vec::new()))
}

/// `el' (a <@> e) (bA <@> e)` for an endpoint builtin `e`.
fn at_endpoint(
    b: &mut Build<'_, '_>,
    a: u32,
    ba: u32,
    e: BuiltinId,
) -> TCM<Type> {
    let ep = get_builtin_(b.tc.st, e)?;
    let av = b.var(a);
    let le = b.app(av, ep);
    let bav = b.var(ba);
    let ae = b.app(bav, ep);
    Ok(b.el_at(le, ae))
}

/// ```haskell
/// primHComp' = ... hPi' "a" (els (pure LevelUniv) (cl primLevel)) $ \ a ->
///                  hPi' "A" (sort . tmSort <$> a) $ \ bA ->
///                  hPi' "φ" primIntervalType $ \ phi ->
///                  nPi' "i" primIntervalType (\ i -> pPi' "o" phi $ \ _ -> el' a bA) -->
///                  (el' a bA --> el' a bA)
/// occs = [Mixed, StrictPos, Mixed, StrictPos, StrictPos]
/// ```
///
/// **Computes**: `primTransHComp DoHComp`, in `reduce/kan.rs`.
pub fn prim_hcomp(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let lvl = t_level_in_level_univ(&mut b)?;
    let t = b.hpi("a", lvl, |b, a| {
        let av = b.var(a);
        let set_a = set_of_level(b, av);
        b.hpi("A", set_a, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.hpi("φ", ti, |b, phi| {
                let ti = prim_interval_type(b.tc)?;
                let sides = b.npi("i", ti, |b, _i| {
                    let phiv = b.var(phi);
                    ppi(b, "o", phiv, |b, _o| {
                        let (av, bav) = (b.var(a), b.var(ba));
                        Ok(b.el_at(av, bav))
                    })
                })?;
                let (av, bav) = (b.var(a), b.var(ba));
                let base_ty = b.el_at(av, bav);
                let (av, bav) = (b.var(a), b.var(ba));
                let res = b.el_at(av, bav);
                let inner = b.arrow(base_ty, res);
                Ok(b.arrow(sides, inner))
            })
        })
    })?;
    use Occurrence as O;
    Ok(impl_of(
        t,
        5,
        vec![O::Mixed, O::StrictPos, O::Mixed, O::StrictPos, O::StrictPos],
    ))
}

/// ```haskell
/// primComp = ... hPi' "a" (primIntervalType --> els (pure LevelUniv) (cl primLevel)) $ \ a ->
///                nPi' "A" (nPi' "i" primIntervalType $ \ i -> (sort . tmSort <$> (a <@> i))) $ \ bA ->
///                hPi' "φ" primIntervalType $ \ phi ->
///                nPi' "i" primIntervalType (\ i -> pPi' "o" phi $ \ _ -> el' (a <@> i) (bA <@> i)) -->
///                (el' (a <@> primIZero) (bA <@> primIZero) --> el' (a <@> primIOne) (bA <@> primIOne))
/// ```
///
/// **Computes**: the `IOne` short-circuit, and otherwise [`mk_comp`] (`hcomp`
/// of `transp`s), in `reduce/kan.rs`.
pub fn prim_comp(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let ti = prim_interval_type(b.tc)?;
    let lvl = t_level_in_level_univ(&mut b)?;
    let lvl_fam = b.arrow(ti, lvl);
    let t = b.hpi("a", lvl_fam, |b, a| {
        let ti = prim_interval_type(b.tc)?;
        let a_fam = b.npi("i", ti, |b, i| {
            let (av, iv) = (b.var(a), b.var(i));
            let ai = b.app(av, iv);
            Ok(set_of_level(b, ai))
        })?;
        b.npi("A", a_fam, |b, ba| {
            let ti = prim_interval_type(b.tc)?;
            b.hpi("φ", ti, |b, phi| {
                let ti = prim_interval_type(b.tc)?;
                let sides = b.npi("i", ti, |b, i| {
                    let phiv = b.var(phi);
                    ppi(b, "o", phiv, |b, _o| {
                        let (av, iv) = (b.var(a), b.var(i));
                        let ai = b.app(av, iv);
                        let (bav, iv) = (b.var(ba), b.var(i));
                        let bai = b.app(bav, iv);
                        Ok(b.el_at(ai, bai))
                    })
                })?;
                let dom = at_endpoint(b, a, ba, BuiltinId::BuiltinIZero)?;
                let cod = at_endpoint(b, a, ba, BuiltinId::BuiltinIOne)?;
                let inner = b.arrow(dom, cod);
                Ok(b.arrow(sides, inner))
            })
        })
    })?;
    Ok(impl_of(t, 5, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* The arity-0 unfoldings                                                     */
/* -------------------------------------------------------------------------- */

/// `primPartial`'s value:
///
/// ```haskell
/// v <- runNamesT [] $ lam "a" $ \ l -> lam "φ" $ \ phi -> lam "A" $ \ a ->
///        unEl <$> pPi' "p" phi (\_ -> el' l a)
/// ```
pub fn partial_value(tc: &mut Tc<'_>) -> TCM<TermId> {
    let mut b = Build::new(tc);
    b.lam("a", |b, l| {
        b.lam("φ", |b, phi| {
            b.lam("A", |b, a| {
                let phiv = b.var(phi);
                let t = ppi(b, "p", phiv, |b, _p| {
                    let (lv, av) = (b.var(l), b.var(a));
                    Ok(b.el_at(lv, av))
                })?;
                Ok(t.term)
            })
        })
    })
}

/// `primPartialP`'s value:
///
/// ```haskell
/// v <- runNamesT [] $ lam "a" $ \ l -> lam "φ" $ \ phi -> lam "A" $ \ a ->
///        unEl <$> pPi' "p" phi (\ p -> el' l (a <@> p))
/// ```
pub fn partial_p_value(tc: &mut Tc<'_>) -> TCM<TermId> {
    let mut b = Build::new(tc);
    b.lam("a", |b, l| {
        b.lam("φ", |b, phi| {
            b.lam("A", |b, a| {
                let phiv = b.var(phi);
                let t = ppi(b, "p", phiv, |b, p| {
                    let (av, pv) = (b.var(a), b.var(p));
                    let ap = b.iapp(av, pv);
                    let lv = b.var(l);
                    Ok(b.el_at(lv, ap))
                })?;
                Ok(t.term)
            })
        })
    })
}


/* -------------------------------------------------------------------------- */
/* primFaceForall                                                             */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// primFaceForall' = do
///   requireCubical CWithoutGlue
///   t <- (primIntervalType --> primIntervalType) --> primIntervalType
///   return $ PrimImpl t $ primFun __IMPOSSIBLE__ 1 $ …
/// ```
///
/// **Computes, in full.**  Every equation of `primFaceForall'` is ported: the
/// `NoAbs` case (a constant family, where `∀ i. φ` is `φ`), the `Abs` case
/// through `toFaceMapsPrim`, and the two `NoReduction`s — for a `φ` that is not
/// a lambda at all, and for the one `toFaceMapsPrim` declines to rebuild.  See
/// [`crate::reduce`]'s `PrimFaceForall` arm and `face_forall` beside it.
///
/// It is declared in `Agda/Builtin/Cubical/HCompU.agda`, in the same
/// `primitive` block as `prim^glueU` and `prim^unglueU` — "Needed for transp",
/// as the comment there says — so the module cannot load without it whatever
/// happens to the other two.
pub fn prim_face_forall(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let mut b = Build::new(tc);
    let i1 = prim_interval_type(b.tc)?;
    let i2 = prim_interval_type(b.tc)?;
    let i3 = prim_interval_type(b.tc)?;
    let fam = b.arrow(i1, i2);
    let t = b.arrow(fam, i3);
    Ok(impl_of(t, 1, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* The Kan operations: the term builders                                      */
/* -------------------------------------------------------------------------- */
//
// Everything below is a *pure term builder*: given the pieces of a Kan problem
// it returns the term upstream's `runNamesT [] $ …` block returns.  The
// decisions — which face, which family head, whether there are enough
// eliminations — are made by the caller in `crate::reduce`, which is where
// upstream's `primTransHComp` makes them too.  Every input term lives in the
// ambient context Γ of the reduction (depth 0 of the builder).

/// `absBody` at a [`Type`]: the body in the extended context, raising a
/// `NoAbs` body by one so that it is.
pub(crate) fn abs_body_ty(tc: &mut Tc<'_>, b: Abs<Type>) -> Type {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => {
            let r = crate::substitute::raise_s(&mut tc.st.terms, 1);
            crate::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, r, b.body)
        }
    }
}

/// `absBody` at a term.
pub(crate) fn abs_body_term(tc: &mut Tc<'_>, b: Abs<TermId>) -> TermId {
    match b.kind {
        AbsKind::Abs => b.body,
        AbsKind::NoAbs => crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, b.body),
    }
}

/// `Lam defaultArgInfo (Abs "i" t)`, **capturing** variable 0 of `t`.
///
/// This is upstream's `runNames [] $ lam "i" (const (pure t))` and its
/// `lam_i = Lam defaultArgInfo . Abs "i"`: neither raises `t`, so the new
/// binder *is* `t`'s variable 0.  It turns a term in `Γ, i` into a line in Γ.
pub(crate) fn lam_i(tc: &mut Tc<'_>, t: TermId) -> TermId {
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    tc.st
        .terms
        .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("i"), t))
}

/// `toLevel'`: the level of a sort that reduces to `Type l`, as a `Level l`
/// term; `None` for any other sort.
pub(crate) fn to_level(tc: &mut Tc<'_>, s: SortId) -> TCM<Option<TermId>> {
    let s = crate::conversion::sorts::reduce_sort(tc, s)?.ignore();
    Ok(match tc.st.terms.sort(s) {
        Sort::Univ(Univ::UType, l) => Some(tc.st.terms.level_term(Tier::Scratch, l)),
        _ => None,
    })
}

/// `toLevel`: [`to_level`] where upstream has `fromMaybe __IMPOSSIBLE__`.
fn to_level_(tc: &mut Tc<'_>, s: SortId) -> TCM<TermId> {
    match to_level(tc, s)? {
        Some(l) => Ok(l),
        None => crate::monad::base::impossible(),
    }
}

/// `trFibrantDomain`'s answer: how to transport *backwards* along a Pi
/// type's domain.
#[derive(Clone, Copy)]
enum TrFibrant {
    /// A fibrant domain `Type lx`: `transp (λ j → la (iOrNot j)) (λ j → bA
    /// (iOrNot j)) φ a0`.  `la` and `ba` are lines in Γ.
    Transp { la: TermId, ba: TermId },
    /// A lock, or the interval itself: nothing to do.
    Identity,
}

/// `doPiKanOp`: `transp` and `hcomp` in a Π type.
///
/// ```haskell
/// -- hcomp u u0 x = hcomp (λ i o → u i o x) (u0 x)
/// -- transp (λ i → (a : A i) → B i x) φ f u1 =
/// --   transp (λ i → B i (transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u1)) φ
/// --          (f (transp (λ j → A (~ j)) φ u1))
/// ```
///
/// `fam` is `IsFam` (a `transp`, whose `dom`/`cod` live in `Γ, i`) against
/// `IsNot` (an `hcomp`, whose `dom`/`cod` live in Γ).  `None` is upstream's
/// `Nothing`: the codomain is not in a `Type l`, or the domain is not one of
/// the three sorts a fibrant Π can have, and the caller falls back.
pub fn do_pi_kan_op(
    tc: &mut Tc<'_>,
    op: base::KanOperation,
    fam: bool,
    dom: DomId,
    cod: Abs<Type>,
) -> TCM<Option<TermId>> {
    use agda_syntax::builtin::PrimitiveId;
    use base::KanOperation as K;
    let what = match op {
        K::TranspOp { .. } => "primTransp for function types",
        K::HCompOp { .. } => "primHComp for function types",
    };
    let t_trans = crate::monad::builtin::get_term_(tc, what, PrimitiveId::PrimTrans)?;
    let t_hcomp = crate::monad::builtin::get_term_(tc, what, PrimitiveId::PrimHComp)?;
    let iz = base::prim_izero(tc)?;

    // "We must guarantee that the codomain is a fibrant type."
    if to_level(tc, cod.body.sort)?.is_none() {
        return Ok(None);
    }

    // `trFibrantDomain`.
    let d = *tc.st.terms.dom(dom);
    let Some(dsort) = d.sort else {
        // A `Pi` domain always carries its sort; `Dom::sort` is `None` only
        // for a `PiSort`'s term domain.
        return crate::monad::base::impossible();
    };
    let s = crate::conversion::sorts::reduce_sort(tc, dsort)?.ignore();
    let tra = match tc.st.terms.sort(s) {
        Sort::Univ(Univ::UType, lx) => {
            let lxt = tc.st.terms.level_term(Tier::Scratch, lx);
            let (la, ba) = if fam {
                (lam_i(tc, lxt), lam_i(tc, d.value))
            } else {
                (lxt, d.value)
            };
            TrFibrant::Transp { la, ba }
        }
        Sort::LockUniv => TrFibrant::Identity,
        Sort::IntervalUniv => {
            let x = crate::reduce::whnf(tc, d.value)?.ignore();
            let interval = crate::monad::builtin::get_builtin_name(tc.st, BuiltinId::BuiltinInterval);
            match tc.st.terms.term(x) {
                Term::Def(q, es) if es.is_empty() && Some(q) == interval => TrFibrant::Identity,
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };

    let hiding = tc.st.terms.arg_info(d.info).hiding;
    let mut b = Build::new(tc);
    let hinfo = b.info(hiding, false);
    let phi = b.open(op.cofib());
    let u0 = b.open(op.base());
    // `u <- open (raise 1 (unArg u))` inside the binder is the same as
    // opening it here, outside.
    let sides = match op {
        K::HCompOp { sides, .. } => b.open(sides),
        K::TranspOp { base, .. } => b.open(base),
    };
    let tra = match tra {
        TrFibrant::Transp { la, ba } => Some((b.open(la), b.open(ba))),
        TrFibrant::Identity => None,
    };

    // `trA iOrNot phi a0`, specialised to the one call shape used below:
    // `v i = trA (imax i . ineg) (imax phi i) u1`.
    let v = |b: &mut Build<'_, '_>, i: Open, u1: u32| -> TCM<TermId> {
        let a0 = b.var(u1);
        let Some((la, ba)) = tra else { return Ok(a0) };
        let line = |b: &mut Build<'_, '_>, f: Open| {
            b.lam("j", |b, j| {
                let fv = b.get(f);
                let iv = b.get(i);
                let jv = b.var(j);
                let nj = base::ineg(b.tc, jv)?;
                let ij = base::imax(b.tc, iv, nj)?;
                Ok(b.app(fv, ij))
            })
        };
        let l_line = line(b, la)?;
        let a_line = line(b, ba)?;
        let (pv, iv) = (b.get(phi), b.get(i));
        let ph = base::imax(b.tc, pv, iv)?;
        let t = b.happ(t_trans, l_line);
        let t = b.app(t, a_line);
        let t = b.app(t, ph);
        Ok(b.app(t, a0))
    };

    let t = b.lam_info(d.info, cod.name, |b, u1| match (op, fam) {
        // hcomp u u0 x = hcomp (λ i o → u i o x) (u0 x).  Short and sweet :)
        (K::HCompOp { .. }, false) => {
            // `bT <- (raise 1 b `absApp`) <$> u1`: the codomain with its
            // variable being `u1`, i.e. `absBody b` at this depth.
            let bt = abs_body_ty(b.tc, cod);
            let lvl = to_level_(b.tc, bt.sort)?;
            let u = sides;
            let pv = b.get(phi);
            let t = b.happ(t_hcomp, lvl);
            let t = b.happ(t, bt.term);
            let t = b.happ(t, pv);
            let side = b.lam("i", |b, i| {
                b.ilam("o", |b, o| {
                    let uv = b.get(u);
                    let iv = b.var(i);
                    let t = b.app(uv, iv);
                    let ov = b.var(o);
                    let t = b.iapp(t, ov);
                    let xv = b.var(u1);
                    Ok(b.gapp(hinfo, t, xv))
                })
            })?;
            let t = b.app(t, side);
            let u0v = b.get(u0);
            let xv = b.var(u1);
            let base = b.gapp(hinfo, u0v, xv);
            Ok(b.app(t, base))
        }
        // transp (λ i → (a : A i) → B i x) φ f u1 =
        //   transp (λ i → B i (transp (λ j → A (i ∨ ~ j)) (φ ∨ i) u1)) φ
        //     (f (transp (λ j → A (~ j)) φ u1))
        (K::TranspOp { .. }, true) => {
            // `bB v = consS v (liftS 1 $ raiseS 1) `applySubst` absBody b`,
            // taking `Γ, i, x` to `Γ, u1, i`.
            let cod_body = abs_body_ty(b.tc, cod);
            let mut bt_term: Option<TermId> = None;
            let lvl_lam = b.lam("i", |b, i| {
                let iv = b.var(i);
                let io = b.open(iv);
                let vi = v(b, io, u1)?;
                let terms = &mut b.tc.st.terms;
                let r1 = crate::substitute::raise_s(terms, 1);
                let l1 = crate::substitute::lift_s(terms, 1, r1);
                let rho = crate::substitute::cons_s(terms, vi, l1);
                let bb = crate::substitute::apply_subst_type(terms, Tier::Scratch, rho, cod_body);
                bt_term = Some(bb.term);
                to_level_(b.tc, bb.sort)
            })?;
            let Some(bt_term) = bt_term else {
                return crate::monad::base::impossible();
            };
            // Same depth as the body above, so the term is reused as it is.
            let ty_lam = b.lam("i", |_b, _i| Ok(bt_term))?;
            let izo = b.open(iz);
            let v0 = v(b, izo, u1)?;
            let u0v = b.get(u0);
            let arg = b.gapp(hinfo, u0v, v0);
            let pv = b.get(phi);
            let t = b.happ(t_trans, lvl_lam);
            let t = b.app(t, ty_lam);
            let t = b.app(t, pv);
            Ok(b.app(t, arg))
        }
        // `__IMPOSSIBLE_VERBOSE__ "Invalid Kan operation in doPiKanOp"`.
        _ => crate::monad::base::impossible(),
    })?;
    Ok(Some(t))
}

/// `mkComp`: CCHM composition, defined by `hcomp` and `transp`.
///
/// ```haskell
/// forward la bA r u = pure tTrans <#> lam "i" (\i -> la <@> (i `imax` r))
///                                 <@> lam "i" (\i -> bA <@> (i `imax` r))
///                                 <@> r <@> u
/// \la bA phi u u0 ->
///   pure tHComp <#> (la <@> pure io) <#> (bA <@> pure io) <#> phi
///               <@> lam "i" (\i -> ilam "o" $ \o -> forward la bA i (u <@> i <..> o))
///               <@> forward la bA (pure iz) u0
/// ```
pub fn mk_comp(
    b: &mut Build<'_, '_>,
    la: Open,
    ba: Open,
    phi: Open,
    u: Open,
    u0: Open,
) -> TCM<TermId> {
    use agda_syntax::builtin::PrimitiveId;
    let t_hcomp = crate::monad::builtin::get_term_(b.tc, "mkComp", PrimitiveId::PrimHComp)?;
    let t_trans = crate::monad::builtin::get_term_(b.tc, "mkComp", PrimitiveId::PrimTrans)?;
    let io = base::prim_ione(b.tc)?;
    let iz = base::prim_izero(b.tc)?;
    fn forward(
        b: &mut Build<'_, '_>,
        t_trans: TermId,
        la: Open,
        ba: Open,
        r: Open,
        u: Open,
    ) -> TCM<TermId> {
        let line = |b: &mut Build<'_, '_>, f: Open| {
            b.lam("i", |b, i| {
                let fv = b.get(f);
                let iv = b.var(i);
                let rv = b.get(r);
                let ir = base::imax(b.tc, iv, rv)?;
                Ok(b.app(fv, ir))
            })
        };
        let l_line = line(b, la)?;
        let a_line = line(b, ba)?;
        let t = b.happ(t_trans, l_line);
        let t = b.app(t, a_line);
        let rv = b.get(r);
        let t = b.app(t, rv);
        let uv = b.get(u);
        Ok(b.app(t, uv))
    }
    let lav = b.get(la);
    let la1 = b.app(lav, io);
    let bav = b.get(ba);
    let ba1 = b.app(bav, io);
    let pv = b.get(phi);
    let side = b.lam("i", |b, i| {
        b.ilam("o", |b, o| {
            let uv = b.get(u);
            let iv = b.var(i);
            let t = b.app(uv, iv);
            let ov = b.var(o);
            let t = b.iapp(t, ov);
            let io_ = b.var(i);
            let ro = b.open(io_);
            let uo = b.open(t);
            forward(b, t_trans, la, ba, ro, uo)
        })
    })?;
    let izo = b.open(iz);
    let base = forward(b, t_trans, la, ba, izo, u0)?;
    let t = b.happ(t_hcomp, la1);
    let t = b.happ(t, ba1);
    let t = b.happ(t, pv);
    let t = b.app(t, side);
    Ok(b.app(t, base))
}

/// `primComp`'s non-`i1` equation: `redReturnNoSimpl =<< mkComp …` applied to
/// the primitive's own five arguments.
pub fn prim_comp_value(
    tc: &mut Tc<'_>,
    l: TermId,
    c: TermId,
    phi: TermId,
    u: TermId,
    a0: TermId,
) -> TCM<TermId> {
    let mut b = Build::new(tc);
    let (l, c, phi, u, a0) = (b.open(l), b.open(c), b.open(phi), b.open(u), b.open(a0));
    mk_comp(&mut b, l, c, phi, u, a0)
}

/// `doPathPKanOp`: `hcomp` and `transp` in a type of dependent paths.
///
/// For `HCompOp` (`fam = false`), `l` is the `hcomp`'s level and `ba`, `x`,
/// `y` are the `PathP`'s line and endpoints, all in Γ:
///
/// ```haskell
/// lam "j" $ \ j ->
///   pure tHComp <#> l <#> (bA <@> j) <#> (phi `imax` (ineg j `imax` j))
///     <@> lam "i'" (\i -> combineSys l (bA <@> i)
///       [ (phi,    ilam "o" (\ o -> u <@> i <..> o <@@> (x, y, j)))
///       , (j,      ilam "o" (const y))
///       , (ineg j, ilam "o" (const x)) ])
///     <@> (u0 <@@> (x, y, j))
/// ```
///
/// For `TranspOp` (`fam = true`), `l` is the `transp`'s level *line* in Γ and
/// `ba`, `x`, `y` come from the family's body, in `Γ, i`:
///
/// ```haskell
/// lam "j" $ \ j ->
///   comp l (lam "i" $ \ i -> bA <@> i <@> j) (phi `imax` (ineg j `imax` j))
///     (lam "i'" $ \i -> combineSys (l <@> i) (bA <@> i <@> j)
///       [ (phi, ilam "o" (\o -> u0 <@@> (x <@> pure iz, y <@> pure iz, j)))
///       , (j,      ilam "_" (const (y <@> i)))
///       , (ineg j, ilam "_" (const (x <@> i))) ])
///     (u0 <@@> (x <@> pure iz, y <@> pure iz, j))
/// ```
///
/// Note `combineSys l (bA <@> i)` in the `hcomp` case — the line applied to
/// the *composition* direction, where the element's type is `bA j`.  That is
/// upstream's text; the argument is the implicit type annotation of the
/// `primPOr` spine, and it is transcribed as written so that the stuck terms
/// this builds are the ones `agda` builds.
#[allow(clippy::too_many_arguments)]
pub fn do_path_p_kan_op(
    tc: &mut Tc<'_>,
    op: base::KanOperation,
    fam: bool,
    l: TermId,
    ba: TermId,
    x: TermId,
    y: TermId,
) -> TCM<TermId> {
    use agda_syntax::builtin::PrimitiveId;
    use base::KanOperation as K;
    match (op, fam) {
        (K::HCompOp { cofib, sides, base: u0 }, false) => {
            let t_hcomp =
                crate::monad::builtin::get_term_(tc, "primHComp for path types", PrimitiveId::PrimHComp)?;
            let mut b = Build::new(tc);
            let (l, u, u0, phi) = (b.open(l), b.open(sides), b.open(u0), b.open(cofib));
            let (ba, x, y) = (b.open(ba), b.open(x), b.open(y));
            b.lam("j", |b, j| {
                let jv = b.var(j);
                let nj = base::ineg(b.tc, jv)?;
                let jv = b.var(j);
                let njj = base::imax(b.tc, nj, jv)?;
                let pv = b.get(phi);
                let ext = base::imax(b.tc, pv, njj)?;
                let bav = b.get(ba);
                let jv = b.var(j);
                let baj = b.app(bav, jv);
                let side = b.lam("i'", |b, i| {
                    let lv = b.get(l);
                    let bav = b.get(ba);
                    let iv = b.var(i);
                    let ty = b.app(bav, iv);
                    let f1 = b.ilam("o", |b, o| {
                        let uv = b.get(u);
                        let iv = b.var(i);
                        let t = b.app(uv, iv);
                        let ov = b.var(o);
                        let t = b.iapp(t, ov);
                        let (xv, yv, jv) = (b.get(x), b.get(y), b.var(j));
                        Ok(b.papp(t, xv, yv, jv))
                    })?;
                    let f2 = b.ilam("o", |b, _| Ok(b.get(y)))?;
                    let f3 = b.ilam("o", |b, _| Ok(b.get(x)))?;
                    let pv = b.get(phi);
                    let jv = b.var(j);
                    let nj = base::ineg(b.tc, jv)?;
                    let jv = b.var(j);
                    base::combine_sys(b, lv, ty, &[(pv, f1), (jv, f2), (nj, f3)])
                })?;
                let (u0v, xv, yv, jv) = (b.get(u0), b.get(x), b.get(y), b.var(j));
                let base = b.papp(u0v, xv, yv, jv);
                let lv = b.get(l);
                let t = b.happ(t_hcomp, lv);
                let t = b.happ(t, baj);
                let t = b.happ(t, ext);
                let t = b.app(t, side);
                Ok(b.app(t, base))
            })
        }
        (K::TranspOp { cofib, base: u0 }, true) => {
            let iz = base::prim_izero(tc)?;
            // `lami = open . runNames [] . lam "i" . const . pure . unArg`.
            let (ba, x, y) = (lam_i(tc, ba), lam_i(tc, x), lam_i(tc, y));
            let mut b = Build::new(tc);
            let (l, u0, phi) = (b.open(l), b.open(u0), b.open(cofib));
            let (ba, x, y) = (b.open(ba), b.open(x), b.open(y));
            b.lam("j", |b, j| {
                let fam_line = b.lam("i", |b, i| {
                    let bav = b.get(ba);
                    let iv = b.var(i);
                    let t = b.app(bav, iv);
                    let jv = b.var(j);
                    Ok(b.app(t, jv))
                })?;
                let fam_line = b.open(fam_line);
                let jv = b.var(j);
                let nj = base::ineg(b.tc, jv)?;
                let jv = b.var(j);
                let njj = base::imax(b.tc, nj, jv)?;
                let pv = b.get(phi);
                let ext = base::imax(b.tc, pv, njj)?;
                let ext = b.open(ext);
                let side = b.lam("i'", |b, i| {
                    let lv = b.get(l);
                    let iv = b.var(i);
                    let li = b.app(lv, iv);
                    let bav = b.get(ba);
                    let iv = b.var(i);
                    let t = b.app(bav, iv);
                    let jv = b.var(j);
                    let ty = b.app(t, jv);
                    let f1 = b.ilam("o", |b, _o| {
                        let (u0v, xv, yv) = (b.get(u0), b.get(x), b.get(y));
                        let x0 = b.app(xv, iz);
                        let y0 = b.app(yv, iz);
                        let jv = b.var(j);
                        Ok(b.papp(u0v, x0, y0, jv))
                    })?;
                    let f2 = b.ilam("_", |b, _| {
                        let yv = b.get(y);
                        let iv = b.var(i);
                        Ok(b.app(yv, iv))
                    })?;
                    let f3 = b.ilam("_", |b, _| {
                        let xv = b.get(x);
                        let iv = b.var(i);
                        Ok(b.app(xv, iv))
                    })?;
                    let pv = b.get(phi);
                    let jv = b.var(j);
                    let nj = base::ineg(b.tc, jv)?;
                    let jv = b.var(j);
                    base::combine_sys(b, li, ty, &[(pv, f1), (jv, f2), (nj, f3)])
                })?;
                let side = b.open(side);
                let (u0v, xv, yv) = (b.get(u0), b.get(x), b.get(y));
                let x0 = b.app(xv, iz);
                let y0 = b.app(yv, iz);
                let jv = b.var(j);
                let base = b.papp(u0v, x0, y0, jv);
                let base = b.open(base);
                mk_comp(b, l, fam_line, ext, side, base)
            })
        }
        // `doPathPKanOp a0 _ _ = __IMPOSSIBLE__`.
        _ => crate::monad::base::impossible(),
    }
}

/// `compData`'s `transp`-of-an-`hcomp` equation, for a higher inductive or
/// indexed family:
///
/// ```haskell
/// -- hcomp (sc 1) [psi |-> transp sc phi u] (transp sc phi u0)
/// pure hcomp <#> (l <@> pure io) <#> (bC <@> pure io) <#> psi
///       <@> lam "j" (\ j -> ilam "o" $ \ o ->
///            pure transp <#> l <@> bC <@> phi <@> (u <@> j <..> o))
///       <@> (pure transp <#> l <@> bC <@> phi <@> u0)
/// ```
#[allow(clippy::too_many_arguments)]
pub fn transp_of_hcomp(
    tc: &mut Tc<'_>,
    l: TermId,
    bc: TermId,
    phi: TermId,
    psi: TermId,
    u: TermId,
    u0: TermId,
) -> TCM<TermId> {
    use agda_syntax::builtin::PrimitiveId;
    let what = "primTransp for data types";
    let t_hcomp = crate::monad::builtin::get_term_(tc, what, PrimitiveId::PrimHComp)?;
    let t_trans = crate::monad::builtin::get_term_(tc, what, PrimitiveId::PrimTrans)?;
    let io = base::prim_ione(tc)?;
    let mut b = Build::new(tc);
    let (l, bc, phi, psi, u, u0) = (
        b.open(l),
        b.open(bc),
        b.open(phi),
        b.open(psi),
        b.open(u),
        b.open(u0),
    );
    let lv = b.get(l);
    let l1 = b.app(lv, io);
    let bcv = b.get(bc);
    let bc1 = b.app(bcv, io);
    let psiv = b.get(psi);
    let side = b.lam("j", |b, j| {
        b.ilam("o", |b, o| {
            let uv = b.get(u);
            let jv = b.var(j);
            let t = b.app(uv, jv);
            let ov = b.var(o);
            let uo = b.iapp(t, ov);
            let (lv, bcv, pv) = (b.get(l), b.get(bc), b.get(phi));
            let t = b.happ(t_trans, lv);
            let t = b.app(t, bcv);
            let t = b.app(t, pv);
            Ok(b.app(t, uo))
        })
    })?;
    let (lv, bcv, pv, u0v) = (b.get(l), b.get(bc), b.get(phi), b.get(u0));
    let t = b.happ(t_trans, lv);
    let t = b.app(t, bcv);
    let t = b.app(t, pv);
    let base = b.app(t, u0v);
    let t = b.happ(t_hcomp, l1);
    let t = b.happ(t, bc1);
    let t = b.happ(t, psiv);
    let t = b.app(t, side);
    Ok(b.app(t, base))
}

/// The partial element `primTransHComp`'s fallback substitutes at `φ = i0`:
///
/// ```haskell
/// -- "If φ=i0 then tabulating equality for Partial φ A guarantees that u =
/// -- is constantly isOneEmpty, regardless of how big the original term is,
/// -- and isOneEmpty is *tiny*, so let's use that:"
/// lam "i" $ \ i -> clP builtinIsOneEmpty <#> l <#> ilam "o" (\ _ -> c)
/// ```
pub fn empty_system(tc: &mut Tc<'_>, l: TermId, c: TermId) -> TCM<TermId> {
    let empty = get_builtin_(tc.st, BuiltinId::BuiltinIsOneEmpty)?;
    let mut b = Build::new(tc);
    let (l, c) = (b.open(l), b.open(c));
    b.lam("i", |b, _i| {
        let lv = b.get(l);
        let t = b.happ(empty, lv);
        let fam = b.ilam("o", |b, _| Ok(b.get(c)))?;
        Ok(b.happ(t, fam))
    })
}

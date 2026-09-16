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
//! `primTransp`, `primHComp` and `primComp` **declare but do not compute**.
//! Their types are here so that `Agda.Primitive.Cubical` loads and a file that
//! never reduces a Kan operation can still be checked; a reduction that needs
//! one raises `TCErr::NotImplemented` in `reduce.rs`.  That asymmetry is
//! deliberate and is the rule this port runs on: a Kan operation that computed
//! the wrong face would be a *wrong accept*, and refusing is the only other
//! option, because the whole content of `transp` and `hcomp` is that they
//! compute.

pub mod base;
pub mod glue;
pub mod hcompu;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::builtin::get_builtin_;
use crate::positivity::occurrence::Occurrence;
use crate::primitive::build::Build;
use crate::primitive::PrimitiveImpl;
use crate::syntax_internal::{TermId, Tier, Type};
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
pub(super) fn ppi<F>(b: &mut Build<'_, '_>, name: &str, phi: TermId, body: F) -> TCM<Type>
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
/* The Kan operations: declared, φ = i1 computed                              */
/* -------------------------------------------------------------------------- */

/// ```haskell
/// primTrans' = ... hPi' "a" (primIntervalType --> els (pure LevelUniv) (cl primLevel)) $ \ a ->
///                  nPi' "A" (nPi' "i" primIntervalType $ \ i -> (sort . tmSort <$> (a <@> i))) $ \ bA ->
///                  nPi' "φ" primIntervalType $ \ phi ->
///                  (el' (a <@> primIZero) (bA <@> primIZero) --> el' (a <@> primIOne) (bA <@> primIOne))
/// ```
///
/// **Does not compute.**  See the module header.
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
/// **Does not compute.**  See the module header.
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
/// **Does not compute.**  Upstream's implementation is `mkComp`, which is a
/// pure term builder over `primHComp` and `primTransp` — so it could be ported
/// today and would build a perfectly well-formed term.  It is *not* ported,
/// deliberately: the term it builds would then be stuck on the two operations
/// that do not compute, and the file would fail with a conversion error naming
/// `hcomp` rather than with "this port does not implement `comp`".  Refusing at
/// the head is the honest answer and the one a census can act on.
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

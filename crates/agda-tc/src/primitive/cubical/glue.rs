//! `Agda.TypeChecking.Primitive.Cubical.Glue`: the types of `primGlue`,
//! `prim^glue` and `prim^unglue`.
//!
//! As in the parent module, each function here is the *type* half of upstream's
//! `primFoo'` — the `runNamesT [] $ hPi' … nPi' …` block, transcribed binder
//! for binder.  The reduction half lives in [`crate::reduce`]'s `step_prim`.
//!
//! # What computes and what refuses
//!
//! `primGlue` and `prim^glue` compute **in full**: each has exactly two
//! equations upstream — `φ = i1` and `NoReduction` — and both are ported.  A
//! `Glue` type at `φ ≠ i1` genuinely *is* a neutral type former and a `glue t a`
//! genuinely *is* a constructor, so `NoReduction` there is upstream's real
//! behaviour and not an approximation.  That is the same argument that keeps
//! `primSubOut` out of `must_refuse_rather_than_stick`, and it is **not** the
//! argument that applies to `transp`/`hcomp`, whose whole content is that they
//! compute.
//!
//! `prim^unglue` has four equations.  Three are ported: `φ = i1` (which is
//! `equivFun (e 1=1) b`), the `unglue (glue t a) ≡ a` projection, and the
//! genuine `NoReduction` for a `b` that is none of the recognised heads.  The
//! two that defer to `doGlueKanOp` — `unglue (transp (λ i → Glue …) r u0)` and
//! `unglue (hcomp {Glue …} u u0)` — **refuse**, because `doGlueKanOp` builds a
//! term out of `primHComp`/`primTransp` and those do not compute past `φ = i1`
//! in this port; landing on the wrong face there is a well-typed term and
//! therefore a wrong accept that nothing downstream would catch.
//!
//! Neither refusal is reachable today, and the reason is worth writing down
//! rather than trusting a comment: to *see* a `Def primTransp …` in `b` at all,
//! the machine must first have reduced `b` to whnf, and `primTransp` at
//! `φ ≠ i1` raises [`crate::monad::base::TCErr::NotImplemented`] from its own
//! arm before ever returning a stuck `Def`.  The arms are written anyway — they
//! are the honest transcription of those two cases, and they become live the
//! moment `primTransp`/`primHComp` gain an equation that can go stuck.
//!
//! # The obligation this port skips, which is not in this file
//!
//! `prim^glue` is one of `constrainedPrims`: checking an *application* of it
//! must also check `φ ⊢ a = e 1=1 (t 1=1)`, and that check lives in
//! `Rules/Application.hs`'s `cubicalPrimitiveArgsCheck`, which is unported —
//! for all six of its heads, four of which (`primComp`, `primHComp`,
//! `primTransp`, `primPOr`) were already declarable before this module
//! existed.  So an incoherent `glue` type-checks here.  It is not a wrong
//! accept today only because the certification post-pass refuses the file
//! anyway; `scripts/cubical-oracle.sh`'s `RejGlueIntroIncoherent` is the case
//! that will say so the day that changes, and `scripts/cubical-glue-depth.sh`
//! fails if any *other* `Rej*` joins it.  Nothing in this file can close it:
//! the type is right, and it is the application rule that is missing.
//!
//! # Not ported here
//!
//! `mkGComp` and `doGlueKanOp`.  Both are pure term builders over `primHComp`
//! and `primTransp`, so both *could* be transcribed today and would produce
//! well-formed terms — and those terms would then be stuck on the two
//! operations that do not compute, so the error a user saw would name `hcomp`
//! rather than saying that this port does not implement `transp` over `Glue`.
//! That is the same call [`crate::primitive::cubical::prim_comp`] records, for
//! the same reason.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_};
use crate::primitive::build::Build;
use crate::primitive::cubical::{impl_of, lsuc, ppi, set_of_level, t_level};
use crate::primitive::PrimitiveImpl;
use crate::syntax_internal::{TermId, Tier, Type};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::common::Cubical;

use super::base::{prim_interval_type, require_cubical};

/// `el' (cl primLevelSuc <@> lb) (Sort . tmSort <$> lb)`: the type `Set lb`
/// seen as living in `Set (lsuc lb)`, which is what a `Partial φ (Set lb)`
/// codomain is.
fn set_at_level_suc(b: &mut Build<'_, '_>, lb: u32) -> TCM<Type> {
    let lbv = b.var(lb);
    let ls = lsuc(b, lbv)?;
    let lbv = b.var(lb);
    let s = b.tm_sort(lbv);
    let set_lb = b.tc.st.terms.sort_term(Tier::Scratch, s);
    Ok(b.el_at(ls, set_lb))
}

/// `cl primLevelMax <@> la <@> lb`.
fn lmax(b: &mut Build<'_, '_>, la: TermId, lb: TermId) -> TCM<TermId> {
    let f = get_builtin_(b.tc.st, BuiltinId::BuiltinLevelMax)?;
    let t = b.app(f, la);
    Ok(b.app(t, lb))
}

/// `pPi' "o" φ $ \ o -> el' (cl primLevelSuc <@> lb) (Sort . tmSort <$> lb)`:
/// the domain of the `T` binder, identical in all three signatures.
fn t_binder_type(b: &mut Build<'_, '_>, phi: u32, lb: u32) -> TCM<Type> {
    let phiv = b.var(phi);
    ppi(b, "o", phiv, |b, _o| set_at_level_suc(b, lb))
}

/// ```haskell
/// pPi' "o" φ (\ o -> el' (cl primLevelMax <@> la <@> lb) $
///                      cl primEquiv <#> lb <#> la <@> (t <@> o) <@> a)
/// ```
///
/// the domain of the `e` binder, identical in all three signatures.
///
/// Note `t <@> o` and not `t <..> o`: upstream applies the partial family to
/// its `IsOne` proof **visibly and relevantly** at this site, even though the
/// `pPi'` domain the proof came from is irrelevant.  Both spellings occur
/// upstream and each site is transcribed as written — `prim^glueU`'s
/// `t <@> i1 <..> o`, one module over, is the other one.
fn e_binder_type(b: &mut Build<'_, '_>, phi: u32, la: u32, lb: u32, t: u32, a: u32) -> TCM<Type> {
    let equiv = get_builtin_(b.tc.st, BuiltinId::BuiltinEquiv)?;
    let phiv = b.var(phi);
    ppi(b, "o", phiv, move |b, o| {
        let (lav, lbv) = (b.var(la), b.var(lb));
        let lvl = lmax(b, lav, lbv)?;
        let lbv = b.var(lb);
        let x = b.happ(equiv, lbv);
        let lav = b.var(la);
        let x = b.happ(x, lav);
        let (tv, ov) = (b.var(t), b.var(o));
        let to = b.app(tv, ov);
        let x = b.app(x, to);
        let av = b.var(a);
        let x = b.app(x, av);
        Ok(b.el_at(lvl, x))
    })
}

/// `cl primGlue <#> la <#> lb <@> a <#> φ <@> t <@> e`, as a term.
fn glue_app(
    b: &mut Build<'_, '_>,
    la: u32,
    lb: u32,
    a: u32,
    phi: u32,
    t: u32,
    e: u32,
) -> TCM<TermId> {
    let g = get_primitive_term_(b.tc, PrimitiveId::PrimGlue)?;
    let lav = b.var(la);
    let x = b.happ(g, lav);
    let lbv = b.var(lb);
    let x = b.happ(x, lbv);
    let av = b.var(a);
    let x = b.app(x, av);
    let phiv = b.var(phi);
    let x = b.happ(x, phiv);
    let tv = b.var(t);
    let x = b.app(x, tv);
    let ev = b.var(e);
    Ok(b.app(x, ev))
}

/// ```haskell
/// primGlue' = do
///   requireCubical CFull
///   t <- runNamesT [] $
///        hPi' "la" (el $ cl primLevel) (\ la ->
///        hPi' "lb" (el $ cl primLevel) $ \ lb ->
///        nPi' "A" (sort . tmSort <$> la) $ \ a ->
///        hPi' "φ" primIntervalType $ \ φ ->
///        nPi' "T" (pPi' "o" φ $ \ o -> el' (cl primLevelSuc <@> lb) (Sort . tmSort <$> lb)) $ \ t ->
///        pPi' "o" φ (\ o -> el' (cl primLevelMax <@> la <@> lb) $
///                      cl primEquiv <#> lb <#> la <@> (t <@> o) <@> a)
///        --> (sort . tmSort <$> lb))
/// ```
///
/// Arity 6.  **Computes, in full** — see the module header.
///
/// `requireCubical CFull` and not `CWithoutGlue`: `--cubical=no-glue` exists
/// precisely so that `Agda.Builtin.Cubical.HCompU` and `.Equiv` can be checked
/// without this one, and getting the argument wrong here would let a
/// `no-glue` module declare `primGlue`.
pub fn prim_glue(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CFull)?;
    let mut b = Build::new(tc);
    let lvl = t_level(&mut b)?;
    let t = b.hpi("la", lvl, |b, la| {
        let lvl = t_level(b)?;
        b.hpi("lb", lvl, |b, lb| {
            let lav = b.var(la);
            let set_la = set_of_level(b, lav);
            b.npi("A", set_la, |b, a| {
                let ti = prim_interval_type(b.tc)?;
                b.hpi("φ", ti, |b, phi| {
                    let tdom = t_binder_type(b, phi, lb)?;
                    b.npi("T", tdom, |b, t| {
                        let edom = e_binder_type(b, phi, la, lb, t, a)?;
                        let lbv = b.var(lb);
                        let cod = set_of_level(b, lbv);
                        Ok(b.arrow(edom, cod))
                    })
                })
            })
        })
    })?;
    Ok(impl_of(t, 6, Vec::new()))
}

/// ```haskell
/// prim_glue' = do
///   requireCubical CFull
///   t <- runNamesT [] $
///        hPi' "la" (el $ cl primLevel) (\ la ->
///        hPi' "lb" (el $ cl primLevel) $ \ lb ->
///        hPi' "A" (sort . tmSort <$> la) $ \ a ->
///        hPi' "φ" primIntervalType $ \ φ ->
///        hPi' "T" (pPi' "o" φ $ \ o -> el' (cl primLevelSuc <@> lb) (Sort . tmSort <$> lb)) $ \ t ->
///        hPi' "e" (pPi' "o" φ $ \ o -> el' (cl primLevelMax <@> la <@> lb) $
///                    cl primEquiv <#> lb <#> la <@> (t <@> o) <@> a) $ \ e ->
///        pPi' "o" φ (\ o -> el' lb (t <@> o))
///          --> (el' la a --> el' lb (cl primGlue <#> la <#> lb <@> a <#> φ <@> t <@> e)))
/// ```
///
/// Arity 8.  **Computes, in full** — see the module header.
///
/// The type mentions `primGlue`, so `primGlue` has to be bound already when
/// this runs.  It is: `Agda/Builtin/Cubical/Glue.agda` declares the two in one
/// `primitive` block with `primGlue` first, and `checkPrimitive` binds each
/// declaration in the block as it reaches it.  If that ever stopped holding the
/// failure would be a loud `NoBindingForBuiltin`, not a silent wrong type.
pub fn prim_glue_intro(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CFull)?;
    let mut b = Build::new(tc);
    let lvl = t_level(&mut b)?;
    let t = b.hpi("la", lvl, |b, la| {
        let lvl = t_level(b)?;
        b.hpi("lb", lvl, |b, lb| {
            let lav = b.var(la);
            let set_la = set_of_level(b, lav);
            b.hpi("A", set_la, |b, a| {
                let ti = prim_interval_type(b.tc)?;
                b.hpi("φ", ti, |b, phi| {
                    let tdom = t_binder_type(b, phi, lb)?;
                    b.hpi("T", tdom, |b, t| {
                        let edom = e_binder_type(b, phi, la, lb, t, a)?;
                        b.hpi("e", edom, |b, e| {
                            // `pPi' "o" φ (\ o -> el' lb (t <@> o))`
                            let phiv = b.var(phi);
                            let sides = ppi(b, "o", phiv, |b, o| {
                                let (tv, ov) = (b.var(t), b.var(o));
                                let to = b.app(tv, ov);
                                let lbv = b.var(lb);
                                Ok(b.el_at(lbv, to))
                            })?;
                            let (lav, av) = (b.var(la), b.var(a));
                            let base = b.el_at(lav, av);
                            let g = glue_app(b, la, lb, a, phi, t, e)?;
                            let lbv = b.var(lb);
                            let res = b.el_at(lbv, g);
                            let inner = b.arrow(base, res);
                            Ok(b.arrow(sides, inner))
                        })
                    })
                })
            })
        })
    })?;
    Ok(impl_of(t, 8, Vec::new()))
}

/// ```haskell
/// prim_unglue' = do
///   requireCubical CFull
///   t <- runNamesT [] $ … the six binders of prim_glue' …
///        (el' lb (cl primGlue <#> la <#> lb <@> a <#> φ <@> t <@> e)) --> el' la a
/// ```
///
/// Arity 7.  **Computes three of its four equations**; the two `doGlueKanOp`
/// cases refuse.  See the module header.
pub fn prim_unglue(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CFull)?;
    let mut b = Build::new(tc);
    let lvl = t_level(&mut b)?;
    let t = b.hpi("la", lvl, |b, la| {
        let lvl = t_level(b)?;
        b.hpi("lb", lvl, |b, lb| {
            let lav = b.var(la);
            let set_la = set_of_level(b, lav);
            b.hpi("A", set_la, |b, a| {
                let ti = prim_interval_type(b.tc)?;
                b.hpi("φ", ti, |b, phi| {
                    let tdom = t_binder_type(b, phi, lb)?;
                    b.hpi("T", tdom, |b, t| {
                        let edom = e_binder_type(b, phi, la, lb, t, a)?;
                        b.hpi("e", edom, |b, e| {
                            let g = glue_app(b, la, lb, a, phi, t, e)?;
                            let lbv = b.var(lb);
                            let dom = b.el_at(lbv, g);
                            let (lav, av) = (b.var(la), b.var(a));
                            let cod = b.el_at(lav, av);
                            Ok(b.arrow(dom, cod))
                        })
                    })
                })
            })
        })
    })?;
    Ok(impl_of(t, 7, Vec::new()))
}

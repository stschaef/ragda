//! `Agda.TypeChecking.Primitive.Cubical.HCompU`: the types of `prim^glueU` and
//! `prim^unglueU`, the introduction and elimination forms for an `hcomp` in a
//! universe.
//!
//! `Glue φ A (T, e)` glues along an arbitrary partial *equivalence*;
//! `hcomp {A = Set la} T A` glues along the one equivalence that `transp`
//! already supplies, so upstream keeps a second, specialised copy of the same
//! algorithm ("literally the same algorithm as doGlueKanOp, but specialised for
//! using transport as the equivalence" — HCompU.hs's own TODO).  The type half
//! is a different shape, though, because the base is a `Sub` rather than a
//! plain type, and that is what this module transcribes.
//!
//! # WITHHELD: neither of these two is registered
//!
//! `primitive_impl` does **not** dispatch to this module, and `computes` does
//! not list `Prim_glueU` or `Prim_unglueU`.  Both are still refused by
//! `not_ported`, exactly as before this file existed.
//!
//! The reason is measured, not suspected.  The types below are transcribed
//! binder for binder from `HCompU.hs`, and `checkPrimitive` cannot match either
//! of them against the very declaration they are transcribed from:
//!
//! ```agda
//! {-# OPTIONS --cubical #-}
//! module B2 where
//! open import Agda.Primitive
//! open import Agda.Primitive.Cubical
//! open import Agda.Builtin.Cubical.Sub
//! primitive
//!   prim^glueU : {la : Level} {φ : I} {T : I → Partial φ (Set la)}
//!                  {A : Sub (Set la) φ (T i0)} →
//!                  PartialP φ (T i1) → primSubOut A → primHComp T (primSubOut A)
//! ```
//!
//! `agda` 2.9.0 accepts that file; this port answers `[UnequalTerms]` at
//! exit 42.  The same file with the primitive replaced by a `postulate` of the
//! identical type **checks here**, so the surface spelling is right and the
//! disagreement is between the declaration and what the builder below
//! produces.  Dumped side by side (`raw_term`), the two are structurally
//! identical binder for binder — same heads, same arities, same hiding, same
//! de Bruijn indices — and differ only in that the declared side carries
//! unsolved level and sort metas where this side has `lsuc la` and `Set la`
//! written out.  The sibling primitives whose types have the *same* shape of
//! meta (`primSubOut`, whose declaration contains four of them) match without
//! trouble, so "meta solving" is not on its own the answer either, and the
//! difference was not localised.
//!
//! Registering them anyway was considered and rejected.  It costs nothing
//! measurable — the corpus scorecard is identical either way (961/4375 before
//! and after) and no `Fail` case declares them — but it converts an honest
//! "this port has not ported that" (exit 86) into a `[UnequalTerms]` at exit
//! 42 that blames the user's program for a gap in the checker.  The `Fail`
//! column is scored by error *name*; a refusal that lies about whose fault it
//! is, is worse than a refusal.
//!
//! This is `Rules/Builtin.hs`'s `LIST`/`NIL`/`CONS` situation again, and the
//! same disposition: **written, measured and withheld**.  Flipping them on is
//! two lines in `primitive::primitive_impl` and two in `primitive::computes`,
//! and the first thing to run afterwards is the file above.
//!
//! What is *not* withheld and does work: `primGlue`, `prim^glue`,
//! `prim^unglue` (in [`super::glue`]) and `primFaceForall`, all four verified
//! by `scripts/cubical-oracle.sh`'s `glue/` half and
//! `scripts/cubical-glue-depth.sh`.
//!
//! # What computes and what refuses
//!
//! `prim^glueU` computes **in full**: two equations upstream, `φ = i1` and
//! `NoReduction`, and both are ported.
//!
//! `prim^unglueU` has four.  Three are ported — `φ = i1` (which is a `transp`
//! *term*, built and returned, not evaluated here), the
//! `unglueU (glueU t a) ≡ a` projection, and the genuine `NoReduction` — and
//! the two `doHCompUKanOp` cases refuse, for the reason
//! [`super::glue`]'s header gives for `prim^unglue`.
//!
//! Note what the `φ = i1` equation does and does not claim.  It *builds*
//! `transp (λ i → la) (λ i → T (~ i) 1=1) i0 b` and returns it; whether that
//! transport then computes is `primTransp`'s business, and today it refuses
//! unless its own `φ` is `i1`.  So the equation is complete as an equation and
//! the refusal, when it comes, comes from the operation that actually owes the
//! face.  That is the opposite of approximating: nothing here decides a face.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_};
use crate::primitive::build::Build;
use crate::primitive::cubical::{impl_of, lsuc, ppi, t_level};
use crate::primitive::PrimitiveImpl;
use crate::syntax_internal::{TermId, Tier, Type};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::common::Cubical;

use super::base::{prim_interval_type, require_cubical};

/// `Sort . tmSort <$> la`, as a *term*: `Set la`.
fn set_la_term(b: &mut Build<'_, '_>, la: u32) -> TermId {
    let lav = b.var(la);
    let s = b.tm_sort(lav);
    b.tc.st.terms.sort_term(Tier::Scratch, s)
}

/// `t <@> primIZero`: the partial family at the `i0` end.
fn t_at_izero(b: &mut Build<'_, '_>, t: u32) -> TCM<TermId> {
    let iz = get_builtin_(b.tc.st, BuiltinId::BuiltinIZero)?;
    let tv = b.var(t);
    Ok(b.app(tv, iz))
}

/// ```haskell
/// let bA = cl primSubOut <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///            <#> φ <#> (t <@> primIZero) <@> a
/// ```
///
/// The base type, recovered from the `Sub` the `A` binder carries.  Four hidden
/// arguments and one visible one, in that order; `primSubOut` is a
/// *primitive* term (`getPrimitiveTerm`), not a builtin.
fn base_type_term(b: &mut Build<'_, '_>, la: u32, phi: u32, t: u32, a: u32) -> TCM<TermId> {
    let sub_out = get_primitive_term_(b.tc, PrimitiveId::PrimSubOut)?;
    let lav = b.var(la);
    let ls = lsuc(b, lav)?;
    let x = b.happ(sub_out, ls);
    let set_la = set_la_term(b, la);
    let x = b.happ(x, set_la);
    let phiv = b.var(phi);
    let x = b.happ(x, phiv);
    let t0 = t_at_izero(b, t)?;
    let x = b.happ(x, t0);
    let av = b.var(a);
    Ok(b.app(x, av))
}

/// ```haskell
/// el' la (cl primHComp <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///           <#> φ <@> t <@> bA)
/// ```
///
/// The glued type itself: an `hcomp` **in the universe**.  `primHComp` is a
/// primitive term here, not a builtin.
fn hcomp_of_types(b: &mut Build<'_, '_>, la: u32, phi: u32, t: u32, a: u32) -> TCM<Type> {
    let hcomp = get_primitive_term_(b.tc, PrimitiveId::PrimHComp)?;
    let lav = b.var(la);
    let ls = lsuc(b, lav)?;
    let x = b.happ(hcomp, ls);
    let set_la = set_la_term(b, la);
    let x = b.happ(x, set_la);
    let phiv = b.var(phi);
    let x = b.happ(x, phiv);
    let tv = b.var(t);
    let x = b.app(x, tv);
    let ba = base_type_term(b, la, phi, t, a)?;
    let x = b.app(x, ba);
    let lav = b.var(la);
    Ok(b.el_at(lav, x))
}

/// `el' la bA`, the type of the base.
fn base_type(b: &mut Build<'_, '_>, la: u32, phi: u32, t: u32, a: u32) -> TCM<Type> {
    let ba = base_type_term(b, la, phi, t, a)?;
    let lav = b.var(la);
    Ok(b.el_at(lav, ba))
}

/// The four binders `la`, `φ`, `T`, `A` that both signatures open with, with
/// `body` built inside all four.  They are identical text upstream, twice.
fn four_binders<'b, F>(tc: &mut Tc<'b>, body: F) -> TCM<Type>
where
    F: FnOnce(&mut Build<'_, 'b>, u32, u32, u32, u32) -> TCM<Type>,
{
    let mut b = Build::new(tc);
    let lvl = t_level(&mut b)?;
    b.hpi("la", lvl, |b, la| {
        let ti = prim_interval_type(b.tc)?;
        b.hpi("φ", ti, |b, phi| {
            // `nPi' "i" primIntervalType $ \ _ -> pPi' "o" φ $ \ o -> sort . tmSort <$> la`
            let ti = prim_interval_type(b.tc)?;
            let tdom = b.npi("i", ti, |b, _i| {
                let phiv = b.var(phi);
                ppi(b, "o", phiv, |b, _o| {
                    let lav = b.var(la);
                    let s = b.tm_sort(lav);
                    Ok(b.sort_as_type(s))
                })
            })?;
            b.hpi("T", tdom, |b, t| {
                // `el's (cl primLevelSuc <@> la) $
                //    cl primSub <#> (cl primLevelSuc <@> la) <@> (Sort . tmSort <$> la)
                //      <@> φ <@> (t <@> primIZero)`
                let sub = get_builtin_(b.tc.st, BuiltinId::BuiltinSub)?;
                let lav = b.var(la);
                let ls = lsuc(b, lav)?;
                let x = b.happ(sub, ls);
                let set_la = set_la_term(b, la);
                let x = b.app(x, set_la);
                let phiv = b.var(phi);
                let x = b.app(x, phiv);
                let t0 = t_at_izero(b, t)?;
                let x = b.app(x, t0);
                let lav = b.var(la);
                let ls = lsuc(b, lav)?;
                let adom = b.els_at(ls, x);
                b.hpi("A", adom, move |b, a| body(b, la, phi, t, a))
            })
        })
    })
}

/// ```haskell
/// prim_glueU' = do
///   requireCubical CWithoutGlue
///   t <- runNamesT [] $
///        hPi' "la" (el $ cl primLevel) (\ la ->
///        hPi' "φ" primIntervalType $ \ φ ->
///        hPi' "T" (nPi' "i" primIntervalType $ \ _ -> pPi' "o" φ $ \ o -> sort . tmSort <$> la) $ \ t ->
///        hPi' "A" (el's (cl primLevelSuc <@> la) $ cl primSub <#> (cl primLevelSuc <@> la)
///                    <@> (Sort . tmSort <$> la) <@> φ <@> (t <@> primIZero)) $ \ a -> do
///        let bA = cl primSubOut <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///                   <#> φ <#> (t <@> primIZero) <@> a
///        pPi' "o" φ (\ o -> el' la (t <@> cl primIOne <..> o))
///          --> (el' la bA)
///          --> el' la (cl primHComp <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///                        <#> φ <@> t <@> bA))
/// ```
///
/// Arity 6.  **Computes, in full** — see the module header.
///
/// `requireCubical CWithoutGlue`, not `CFull`: this one *is* available under
/// `--cubical=no-glue`, which is exactly what lets
/// `Agda/Builtin/Cubical/HCompU.agda` carry that flag on its own header.
pub fn prim_glue_u(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let t = four_binders(tc, |b, la, phi, t, a| {
        // `pPi' "o" φ (\ o -> el' la (t <@> cl primIOne <..> o))`.  Note the
        // `<..>`: *here* the `IsOne` proof is applied irrelevantly, where
        // `Glue.hs`'s `t <@> o` applies it relevantly.  Transcribed per site.
        let io = get_builtin_(b.tc.st, BuiltinId::BuiltinIOne)?;
        let phiv = b.var(phi);
        let sides = ppi(b, "o", phiv, |b, o| {
            let tv = b.var(t);
            let t1 = b.app(tv, io);
            let ov = b.var(o);
            let t1o = b.iapp(t1, ov);
            let lav = b.var(la);
            Ok(b.el_at(lav, t1o))
        })?;
        let base = base_type(b, la, phi, t, a)?;
        let res = hcomp_of_types(b, la, phi, t, a)?;
        let inner = b.arrow(base, res);
        Ok(b.arrow(sides, inner))
    })?;
    Ok(impl_of(t, 6, Vec::new()))
}

/// ```haskell
/// prim_unglueU' = do
///   requireCubical CWithoutGlue
///   t <- runNamesT [] $ … the same four binders …
///        el' la (cl primHComp <#> (cl primLevelSuc <@> la) <#> (Sort . tmSort <$> la)
///                  <#> φ <@> t <@> bA)
///          --> el' la bA
/// ```
///
/// Arity 5.  **Computes three of its four equations** — see the module header.
pub fn prim_unglue_u(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let t = four_binders(tc, |b, la, phi, t, a| {
        let dom = hcomp_of_types(b, la, phi, t, a)?;
        let cod = base_type(b, la, phi, t, a)?;
        Ok(b.arrow(dom, cod))
    })?;
    Ok(impl_of(t, 5, Vec::new()))
}

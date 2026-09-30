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
//! # Registered since paths are checked
//!
//! These two were withheld because `checkPrimitive` answered `[UnequalTerms]`
//! on the very declaration they are transcribed from
//! (`Agda/Builtin/Cubical/HCompU.agda`'s `prim^glueU`).  The declaration
//! mentions `primHComp T (primSubOut A)`, and its sibling definitions in the
//! same module are path lambdas and path applications, which this port could
//! neither check (`rules::term::check_path` was missing) nor compare
//! (`conversion::equal_path` and the `IApply` arms of `compareElims` were
//! missing).  With those ported the declaration is matched, and the module
//! now stops at the genuine gap: `primHComp` must compute.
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
//! `prim^unglueU` has four, and all four are ported — `φ = i1` (which is a
//! `transp` *term*, built and returned, not evaluated here), the
//! `unglueU (glueU t a) ≡ a` projection, the genuine `NoReduction`, and the
//! two that defer to [`do_hcomp_u_kan_op`] at `TermPosition::Eliminated`.
//!
//! [`do_hcomp_u_kan_op`] itself — the Kan operations on an `hcomp` in the
//! universe — is at the bottom of this file, and is also called from
//! `reduce/kan.rs`'s `primTransHComp` at `TermPosition::Head`.
//!
//! Note what the `φ = i1` equation does and does not claim.  It *builds*
//! `transp (λ i → la) (λ i → T (~ i) 1=1) i0 b` and returns it; whether that
//! transport then computes is `primTransp`'s business.  Nothing here decides a
//! face.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_, get_term_};
use crate::primitive::build::{Build, Open};
use super::base::open_var;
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
/// Arity 5.  **Computes all four of its equations** — see the module header.
pub fn prim_unglue_u(tc: &mut Tc<'_>) -> TCM<PrimitiveImpl> {
    require_cubical(tc, Cubical::CWithoutGlue)?;
    let t = four_binders(tc, |b, la, phi, t, a| {
        let dom = hcomp_of_types(b, la, phi, t, a)?;
        let cod = base_type(b, la, phi, t, a)?;
        Ok(b.arrow(dom, cod))
    })?;
    Ok(impl_of(t, 5, Vec::new()))
}

/* -------------------------------------------------------------------------- */
/* Kan operations                                                             */
/* -------------------------------------------------------------------------- */

/// `Sort . tmSort <$> l`, as a term, for an `l` at the current depth.
fn set_term(b: &mut Build<'_, '_>, l: TermId) -> TermId {
    let s = b.tm_sort(l);
    b.tc.st.terms.sort_term(Tier::Scratch, s)
}

/// `transp la bA a0 = pure tTrans <#> lam "i" (const la) <@> lam "i" bA
/// <@> pure iz <@> a0`, the local helper of both equations.  `fam` builds
/// `bA`'s body given its bound variable; `a0 = None` is the partial
/// application `transp la bA` that `w` wraps in `lam "x"`, and is then applied
/// to the innermost variable by the caller.
fn transp_const(
    b: &mut Build<'_, '_>,
    t_trans: TermId,
    iz: TermId,
    la: Open,
    fam: &dyn Fn(&mut Build<'_, '_>, Open) -> TCM<TermId>,
    a0: TermId,
) -> TCM<TermId> {
    let l_line = b.lam("i", |b, _| Ok(b.get(la)))?;
    let a_line = b.lam("i", |b, i| {
        let i = open_var(b, i);
        fam(b, i)
    })?;
    let t = b.happ(t_trans, l_line);
    let t = b.app(t, a_line);
    let t = b.app(t, iz);
    Ok(b.app(t, a0))
}

/// `doHCompUKanOp`: "perform the Kan operations for an @hcomp {A = Type} {φ}
/// u u0@ type."
///
/// `hcu` is `(la, φ, T, A)`: the universe level, the extent, the tube and the
/// base of the `hcomp` in the universe — in Γ for an `hcomp` (`fam = false`,
/// `IsNot`), in `Γ, i` for a `transp` (`fam = true`, `IsFam`).  `None` is
/// upstream's `Nothing`, which only `TermPosition::Head` can produce.
///
/// ```haskell
/// -- TODO (Amy, 2022-08-17): This is literally the same algorithm as
/// -- doGlueKanOp, but specialised for using transport as the equivalence.
/// doHCompUKanOp (HCompOp psi u u0) (IsNot (la, phi, bT, bA)) tpos = do
///   …
///     ifM (headStop tpos phi) (return Nothing) $ Just <$> do
///     let
///       transp la bA a0 = pure tTransp <#> lam "i" (const la) <@> lam "i" bA <@> pure iz <@> a0
///       tf i o = hfill la (bT <@> pure io <..> o) psi u u0 i
///       bAS = pure tSubIn <#> (pure tLSuc <@> la) <#> (Sort . tmSort <$> la) <#> phi <@> bA
///       unglue g = pure tunglue <#> la <#> phi <#> bT <#> bAS <@> g
///       a1 = pure tHComp <#> la <#> bA <#> (imax psi phi)
///         <@> lam "i" (\i -> combineSys la bA
///             [ (psi, ilam "o" (\o -> unglue (u <@> i <..> o)))
///             , (phi, ilam "o" (\ o -> transp la (\i -> bT <@> (ineg i) <..> o) (tf i o)))
///             ])
///         <@> unglue u0
///       t1 = tf (pure io)
///     case tpos of
///       Eliminated -> a1
///       Head       -> t1 (pure tItIsOne)
/// ```
///
/// and the `transp` equation, whose shape is [`HCompUTransp`]'s methods one
/// for one.  The deviation note on [`super::glue::do_glue_kan_op`] (terms that
/// do not depend on a local binder are built once and opened) applies here
/// too.
///
/// # Levels
///
/// `la` is whatever the caller passes, as upstream: `primTransHComp` passes
/// the universe's level (`Level la <$ s` for `s = Sort (Type la)`), while
/// `prim^unglueU`'s two deferring cases pass the `hcomp`'s *own* first
/// argument, which for `hcomp {lsuc la} {Set la}` is `lsuc la`.  That is
/// upstream's text (`Just [la,_,phi,bT,bA] <- allApplyElims es`) and is
/// transcribed rather than corrected: a different level in a hidden argument
/// can only make a later comparison with upstream's own normal form *fail*,
/// never succeed where upstream's fails.
pub fn do_hcomp_u_kan_op(
    tc: &mut Tc<'_>,
    op: super::base::KanOperation,
    fam: bool,
    hcu: [TermId; 4],
    tpos: super::base::TermPosition,
) -> TCM<Option<TermId>> {
    use super::base::{combine_sys, head_stop, hfill, imax, ineg, KanOperation as K, TermPosition};
    use super::glue::at_o;
    let [la, phi, bt, ba] = hcu;
    match (op, fam) {
        (K::HCompOp { cofib, sides, base }, false) => {
            let what = "primHComp for primHComp of Set";
            let io = get_term_(tc, what, BuiltinId::BuiltinIOne)?;
            let iz = get_term_(tc, what, BuiltinId::BuiltinIZero)?;
            let t_hcomp = get_term_(tc, what, PrimitiveId::PrimHComp)?;
            let t_transp = get_term_(tc, what, PrimitiveId::PrimTrans)?;
            let t_unglue = get_term_(tc, what, PrimitiveId::Prim_unglueU)?;
            let t_lsuc = get_term_(tc, what, BuiltinId::BuiltinLevelSuc)?;
            let t_sub_in = get_term_(tc, what, BuiltinId::BuiltinSubIn)?;
            let t_it_is_one = get_term_(tc, what, BuiltinId::BuiltinItIsOne)?;
            let mut b = Build::new(tc);
            let (psi, u, u0) = (b.open(cofib), b.open(sides), b.open(base));
            let (la, phio, bt, ba) = (b.open(la), b.open(phi), b.open(bt), b.open(ba));
            if head_stop(b.tc, tpos, phi)? {
                return Ok(None);
            }
            let ioo = b.open(io);
            // `tf i o = hfill la (bT <@> pure io <..> o) psi u u0 i`.
            let tf = |b: &mut Build<'_, '_>, i: Open, o: Open| -> TCM<TermId> {
                let t = at_o(b, bt, ioo);
                let ov = b.get(o);
                let t = b.iapp(t, ov);
                let t = b.open(t);
                hfill(b, la, t, psi, u, u0, i)
            };
            // `unglue g = pure tunglue <#> la <#> phi <#> bT <#> bAS <@> g`.
            let unglue = |b: &mut Build<'_, '_>, g: TermId| -> TermId {
                let lav = b.get(la);
                let ls = b.app(t_lsuc, lav);
                let s = b.happ(t_sub_in, ls);
                let lav = b.get(la);
                let st = set_term(b, lav);
                let s = b.happ(s, st);
                let phv = b.get(phio);
                let s = b.happ(s, phv);
                let bav = b.get(ba);
                let bas = b.app(s, bav);
                let lav = b.get(la);
                let t = b.happ(t_unglue, lav);
                let phv = b.get(phio);
                let t = b.happ(t, phv);
                let btv = b.get(bt);
                let t = b.happ(t, btv);
                let t = b.happ(t, bas);
                b.app(t, g)
            };
            let v = match tpos {
                TermPosition::Head => {
                    let one = b.open(t_it_is_one);
                    tf(&mut b, ioo, one)?
                }
                TermPosition::Eliminated => {
                    let side = b.lam("i", |b, i| {
                        let i = open_var(b, i);
                        let f1 = b.ilam("o", |b, o| {
                            let t = at_o(b, u, i);
                            let ov = b.var(o);
                            let t = b.iapp(t, ov);
                            Ok(unglue(b, t))
                        })?;
                        let f2 = b.ilam("o", |b, o| {
                            let o = open_var(b, o);
                            let tfv = tf(b, i, o)?;
                            let fam = |b: &mut Build<'_, '_>, i2: Open| -> TCM<TermId> {
                                let i2v = b.get(i2);
                                let ni = ineg(b.tc, i2v)?;
                                let btv = b.get(bt);
                                let t = b.app(btv, ni);
                                let ov = b.get(o);
                                Ok(b.iapp(t, ov))
                            };
                            transp_const(b, t_transp, iz, la, &fam, tfv)
                        })?;
                        let (lav, bav, pv, phv) = (b.get(la), b.get(ba), b.get(psi), b.get(phio));
                        combine_sys(b, lav, bav, &[(pv, f1), (phv, f2)])
                    })?;
                    let u0v = b.get(u0);
                    let base = unglue(&mut b, u0v);
                    let (lav, bav, pv, phv) = (b.get(la), b.get(ba), b.get(psi), b.get(phio));
                    let ext = imax(b.tc, pv, phv)?;
                    let t = b.happ(t_hcomp, lav);
                    let t = b.happ(t, bav);
                    let t = b.happ(t, ext);
                    let t = b.app(t, side);
                    b.app(t, base)
                }
            };
            Ok(Some(v))
        }
        (K::TranspOp { cofib, base }, true) => {
            let what = "primTransp for primHComp of Set";
            let k = HCompUTranspKit::fetch(tc, what)?;
            let mut b = Build::new(tc);
            let psi = b.open(cofib);
            let u0 = b.open(base);
            let lami = |b: &mut Build<'_, '_>, t: TermId| {
                let l = crate::primitive::cubical::lam_i(b.tc, t);
                b.open(l)
            };
            let (la, phi, bt, ba) = (lami(&mut b, la), lami(&mut b, phi), lami(&mut b, bt), lami(&mut b, ba));
            // `tunglue <- cl $ getTermLocal builtin_unglueU`.
            let t_unglue = get_term_(b.tc, what, PrimitiveId::Prim_unglueU)?;
            let (io, iz) = (b.open(k.io), b.open(k.iz));
            let phi1 = at_o(&mut b, phi, io);
            if head_stop(b.tc, tpos, phi1)? {
                return Ok(None);
            }
            let phi1 = b.open(phi1);
            let phiv = b.get(phi);
            let forallphi = b.app(k.t_forall, phiv);
            let psiv = b.get(psi);
            let psi_or_all = imax(b.tc, psiv, forallphi)?;
            let (forallphi, psi_or_all) = (b.open(forallphi), b.open(psi_or_all));
            let mut g = HCompUTransp {
                k,
                t_unglue,
                psi,
                u0,
                la,
                phi,
                bt,
                ba,
                io,
                iz,
                forallphi,
                psi_or_all,
                a1: iz,
            };
            let a1 = g.a1(&mut b, what)?;
            g.a1 = b.open(a1);
            let v = match tpos {
                TermPosition::Eliminated => g.a1_prime(&mut b, phi1)?,
                TermPosition::Head => {
                    let one = b.open(g.k.t_it_is_one);
                    g.t1_prime(&mut b, one)?
                }
            };
            Ok(Some(v))
        }
        // `doHCompUKanOp _ _ _ = __IMPOSSIBLE__`.
        _ => crate::monad::base::impossible(),
    }
}

/// The builtins `doHCompUKanOp`'s `transp` equation fetches, in upstream's
/// order, all through `getTermLocal`.
#[derive(Clone, Copy)]
struct HCompUTranspKit {
    t_hcomp: TermId,
    t_trans: TermId,
    t_transp_proof: TermId,
    t_sub_in: TermId,
    t_forall: TermId,
    io: TermId,
    iz: TermId,
    t_lsuc: TermId,
    t_it_is_one: TermId,
    kit: crate::primitive::build::SigmaKit,
}

impl HCompUTranspKit {
    fn fetch(tc: &mut Tc<'_>, what: &str) -> TCM<HCompUTranspKit> {
        // `tPOr`, `tIMax`, `tIMin`, `tINeg`: fetched and unused upstream.
        for p in [
            PrimitiveId::PrimPOr,
            PrimitiveId::PrimIMax,
            PrimitiveId::PrimIMin,
            PrimitiveId::PrimINeg,
        ] {
            get_term_(tc, what, p)?;
        }
        let t_hcomp = get_term_(tc, what, PrimitiveId::PrimHComp)?;
        let t_trans = get_term_(tc, what, PrimitiveId::PrimTrans)?;
        let t_transp_proof = super::base::get_proof_builtin(tc, BuiltinId::BuiltinTranspProof)?;
        let t_sub_in = get_term_(tc, what, BuiltinId::BuiltinSubIn)?;
        let t_forall = get_term_(tc, what, PrimitiveId::PrimFaceForall)?;
        let io = get_term_(tc, what, BuiltinId::BuiltinIOne)?;
        let iz = get_term_(tc, what, BuiltinId::BuiltinIZero)?;
        let t_lsuc = get_term_(tc, what, BuiltinId::BuiltinLevelSuc)?;
        // `tPath`: fetched and unused upstream.
        get_term_(tc, what, BuiltinId::BuiltinPath)?;
        let t_it_is_one = get_term_(tc, what, BuiltinId::BuiltinItIsOne)?;
        let Some(kit) = crate::primitive::build::get_sigma_kit(tc)? else {
            return crate::monad::base::impossible();
        };
        Ok(HCompUTranspKit {
            t_hcomp,
            t_trans,
            t_transp_proof,
            t_sub_in,
            t_forall,
            io,
            iz,
            t_lsuc,
            t_it_is_one,
            kit,
        })
    }
}

/// The `runNamesT` scope of `doHCompUKanOp`'s `transp` equation; `la`, `phi`,
/// `bt`, `ba` are the `lami`-wrapped lines.  Each method is the `let`-bound
/// function of the same name upstream.
#[derive(Clone, Copy)]
struct HCompUTransp {
    k: HCompUTranspKit,
    t_unglue: TermId,
    psi: Open,
    u0: Open,
    la: Open,
    phi: Open,
    bt: Open,
    ba: Open,
    io: Open,
    iz: Open,
    forallphi: Open,
    psi_or_all: Open,
    /// Only valid once [`HCompUTransp::a1`] has been built and opened.
    a1: Open,
}

impl HCompUTransp {
    /// ```haskell
    /// transpFill la bA phi u0 i = pure tTrans
    ///   <#> ilam "j" (\ j -> la <@> imin i j)
    ///   <@> ilam "j" (\ j -> bA <@> imin i j)
    ///   <@> (imax phi (ineg i))
    ///   <@> u0
    /// ```
    ///
    /// `ilam`, irrelevant lambdas, where `doGlueKanOp`'s `transpFill` has
    /// `lam`: both are upstream's spelling, each transcribed at its site.
    fn transp_fill(
        &self,
        b: &mut Build<'_, '_>,
        la: Open,
        ba: Open,
        phi: Open,
        u0: Open,
        i: Open,
    ) -> TCM<TermId> {
        use super::glue::at;
        let line = |b: &mut Build<'_, '_>, f: Open| {
            b.ilam("j", |b, j| {
                let (iv, jv) = (b.get(i), b.var(j));
                let ij = super::base::imin(b.tc, iv, jv)?;
                Ok(at(b, f, ij))
            })
        };
        let l_line = line(b, la)?;
        let a_line = line(b, ba)?;
        let (pv, iv) = (b.get(phi), b.get(i));
        let ni = super::base::ineg(b.tc, iv)?;
        let ext = super::base::imax(b.tc, pv, ni)?;
        let t = b.happ(self.k.t_trans, l_line);
        let t = b.app(t, a_line);
        let t = b.app(t, ext);
        let u0v = b.get(u0);
        Ok(b.app(t, u0v))
    }

    /// `transp la bA a0` with the family `λ j → bT <@> i <@> ineg j <..> o`,
    /// the one family both `a1` and `w` transport along.
    fn transp_back(&self, b: &mut Build<'_, '_>, i: Open, o: Open, a0: TermId) -> TCM<TermId> {
        use super::glue::at_o;
        let lai = at_o(b, self.la, i);
        let lai = b.open(lai);
        let bt = self.bt;
        let fam = |b: &mut Build<'_, '_>, j: Open| -> TCM<TermId> {
            let t = at_o(b, bt, i);
            let jv = b.get(j);
            let nj = super::base::ineg(b.tc, jv)?;
            let t = b.app(t, nj);
            let ov = b.get(o);
            Ok(b.iapp(t, ov))
        };
        transp_const(b, self.k.t_trans, self.k.iz, lai, &fam, a0)
    }

    /// ```haskell
    /// bAS i = pure tSubIn
    ///   <#> (pure tLSuc <@> (la <@> i)) <#> (Sort . tmSort <$> (la <@> i)) <#> (phi <@> i)
    ///   <@> (bA <@> i)
    /// unglue_u0 i = pure tunglue
    ///   <#> (la <@> i) <#> (phi <@> i) <#> (bT <@> i)
    ///   <#> bAS i <@> u0
    /// ```
    fn unglue_u0(&self, b: &mut Build<'_, '_>, i: Open) -> TermId {
        use super::glue::at_o;
        let lai = at_o(b, self.la, i);
        let ls = b.app(self.k.t_lsuc, lai);
        let s = b.happ(self.k.t_sub_in, ls);
        let lai = at_o(b, self.la, i);
        let st = set_term(b, lai);
        let s = b.happ(s, st);
        let phii = at_o(b, self.phi, i);
        let s = b.happ(s, phii);
        let bai = at_o(b, self.ba, i);
        let bas = b.app(s, bai);
        let lai = at_o(b, self.la, i);
        let t = b.happ(self.t_unglue, lai);
        let phii = at_o(b, self.phi, i);
        let t = b.happ(t, phii);
        let bti = at_o(b, self.bt, i);
        let t = b.happ(t, bti);
        let t = b.happ(t, bas);
        let u0v = b.get(self.u0);
        b.app(t, u0v)
    }

    /// `tf i o = transpFill la (lam "i" $ \ i -> bT <@> i <@> pure io <..> o) psi u0 i`.
    fn tf(&self, b: &mut Build<'_, '_>, i: Open, o: Open) -> TCM<TermId> {
        use super::glue::at_o;
        let (bt, io) = (self.bt, self.io);
        let fam = b.lam("i", |b, i2| {
            let i2 = open_var(b, i2);
            let t = at_o(b, bt, i2);
            let iov = b.get(io);
            let t = b.app(t, iov);
            let ov = b.get(o);
            Ok(b.iapp(t, ov))
        })?;
        let fam = b.open(fam);
        self.transp_fill(b, self.la, fam, self.psi, self.u0, i)
    }

    /// `t1 o = tf (pure io) o`.
    fn t1(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        self.tf(b, self.io, o)
    }

    /// ```haskell
    /// a1 = gcomp la bA (imax psi forallphi)
    ///   (lam "i" $ \ i -> combineSys (la <@> i) (bA <@> i)
    ///     [ (psi,       ilam "o" $ \_ -> unglue_u0 i)
    ///     , (forallphi, ilam "o" (\o -> transp (la <@> i) (\j -> bT <@> i <@> ineg j <..> o) (tf i o)))
    ///     ])
    ///     (unglue_u0 (pure iz))
    /// ```
    fn a1(&self, b: &mut Build<'_, '_>, what: &str) -> TCM<TermId> {
        use super::glue::at_o;
        let side = b.lam("i", |b, i| {
            let i = open_var(b, i);
            let f1 = b.ilam("o", |b, _| Ok(self.unglue_u0(b, i)))?;
            let f2 = b.ilam("o", |b, o| {
                let o = open_var(b, o);
                let tfv = self.tf(b, i, o)?;
                self.transp_back(b, i, o, tfv)
            })?;
            let li = at_o(b, self.la, i);
            let bai = at_o(b, self.ba, i);
            let (pv, fv) = (b.get(self.psi), b.get(self.forallphi));
            super::base::combine_sys(b, li, bai, &[(pv, f1), (fv, f2)])
        })?;
        let side = b.open(side);
        let base = self.unglue_u0(b, self.iz);
        let base = b.open(base);
        super::glue::mk_gcomp(b, what, self.la, self.ba, self.psi_or_all, side, base)
    }

    /// `w i o = lam "x" $ transp (la <@> i) (\j -> bT <@> i <@> ineg j <..> o)`.
    fn w(&self, b: &mut Build<'_, '_>, i: Open, o: Open) -> TCM<TermId> {
        b.lam("x", |b, x| {
            let xv = b.var(x);
            self.transp_back(b, i, o, xv)
        })
    }

    /// ```haskell
    /// pt o = combineSys (la <@> pure io) (bT <@> pure io <@> pure io <..> o)
    ///   [ (psi       , ilam "o" $ \_ -> u0)
    ///   , (forallphi , ilam "o" $ \o -> t1 o)
    ///   ]
    /// ```
    fn pt(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        use super::glue::at_o;
        let la1 = at_o(b, self.la, self.io);
        let t = at_o(b, self.bt, self.io);
        let iov = b.get(self.io);
        let t = b.app(t, iov);
        let ov = b.get(o);
        let ty = b.iapp(t, ov);
        let f1 = b.ilam("o", |b, _| Ok(b.get(self.u0)))?;
        let f2 = b.ilam("o", |b, o2| {
            let o2 = open_var(b, o2);
            self.t1(b, o2)
        })?;
        let (pv, fv) = (b.get(self.psi), b.get(self.forallphi));
        super::base::combine_sys(b, la1, ty, &[(pv, f1), (fv, f2)])
    }

    /// ```haskell
    /// t1'alpha o =
    ///    pure tTranspProof
    ///     <#> (la <@> pure io) <@> lam "i" (\i -> bT <@> pure io <@> ineg i <..> o)
    ///     <@> imax psi forallphi
    ///     <@> pt o
    ///     <@> (pure tSubIn <#> (la <@> pure io) <#> (bA <@> pure io) <#> imax psi forallphi
    ///           <@> a1)
    /// ```
    ///
    /// `tSubIn <#> (la <@> pure io)` is upstream's: `inS`'s level argument
    /// here is the level of the *elements*, where `bAS` above passes its
    /// successor.  Transcribed as written.
    fn t1_alpha(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        use super::glue::at_o;
        let la1 = at_o(b, self.la, self.io);
        let t = b.happ(self.k.t_transp_proof, la1);
        let (bt, io) = (self.bt, self.io);
        let fam = b.lam("i", |b, i| {
            let t = at_o(b, bt, io);
            let iv = b.var(i);
            let ni = super::base::ineg(b.tc, iv)?;
            let t = b.app(t, ni);
            let ov = b.get(o);
            Ok(b.iapp(t, ov))
        })?;
        let t = b.app(t, fam);
        let pa = b.get(self.psi_or_all);
        let t = b.app(t, pa);
        let pto = self.pt(b, o)?;
        let t = b.app(t, pto);
        let la1 = at_o(b, self.la, self.io);
        let s = b.happ(self.k.t_sub_in, la1);
        let ba1 = at_o(b, self.ba, self.io);
        let s = b.happ(s, ba1);
        let pa = b.get(self.psi_or_all);
        let s = b.happ(s, pa);
        let a1 = b.get(self.a1);
        let s = b.app(s, a1);
        Ok(b.app(t, s))
    }

    /// `t1'alpha o <&> (`applyE` [Proj ProjSystem f])`.
    fn project(&self, b: &mut Build<'_, '_>, o: Open, f: crate::syntax_internal::QNameId) -> TCM<TermId> {
        let t = self.t1_alpha(b, o)?;
        Ok(crate::substitute::apply_elims(
            &mut b.tc.st.terms,
            Tier::Scratch,
            t,
            &[crate::syntax_internal::Elim::Proj(
                agda_syntax::common::ProjOrigin::ProjSystem,
                f,
            )],
        ))
    }

    /// `t1' o = t1'alpha o <&> (`applyE` [Proj ProjSystem (sigmaFst kit)])`.
    fn t1_prime(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        self.project(b, o, self.k.kit.fst)
    }

    /// `alpha o = t1'alpha o <&> (`applyE` [Proj ProjSystem (sigmaSnd kit)])`.
    fn alpha(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        self.project(b, o, self.k.kit.snd)
    }

    /// ```haskell
    /// a1' = pure tHComp <#> (la <@> pure io) <#> (bA <@> pure io)
    ///   <#> imax (phi <@> pure io) psi
    ///   <@> lam "j" (\j -> combineSys (la <@> pure io) (bA <@> pure io)
    ///     [ (phi <@> pure io, ilam "o" $ \o -> alpha o <@@> (w (pure io) o <@> t1' o, a1, ineg j))
    ///     , (psi,             ilam "o" $ \o -> a1)
    ///     ])
    ///   <@> a1
    /// ```
    fn a1_prime(&self, b: &mut Build<'_, '_>, phi1: Open) -> TCM<TermId> {
        use super::glue::at_o;
        let side = b.lam("j", |b, j| {
            let f1 = b.ilam("o", |b, o| {
                let o = open_var(b, o);
                let al = self.alpha(b, o)?;
                let wv = self.w(b, self.io, o)?;
                let t1p = self.t1_prime(b, o)?;
                let x = b.app(wv, t1p);
                let y = b.get(self.a1);
                let jv = b.var(j);
                let nj = super::base::ineg(b.tc, jv)?;
                Ok(b.papp(al, x, y, nj))
            })?;
            let f2 = b.ilam("o", |b, _| Ok(b.get(self.a1)))?;
            let la1 = at_o(b, self.la, self.io);
            let ba1 = at_o(b, self.ba, self.io);
            let (p1, pv) = (b.get(phi1), b.get(self.psi));
            super::base::combine_sys(b, la1, ba1, &[(p1, f1), (pv, f2)])
        })?;
        let la1 = at_o(b, self.la, self.io);
        let ba1 = at_o(b, self.ba, self.io);
        let (p1, pv) = (b.get(phi1), b.get(self.psi));
        let ext = super::base::imax(b.tc, p1, pv)?;
        let t = b.happ(self.k.t_hcomp, la1);
        let t = b.happ(t, ba1);
        let t = b.happ(t, ext);
        let t = b.app(t, side);
        let a1 = b.get(self.a1);
        Ok(b.app(t, a1))
    }
}

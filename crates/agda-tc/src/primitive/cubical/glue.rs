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
//! `prim^unglue` has four equations, and all four are ported: `φ = i1` (which
//! is `equivFun (e 1=1) b`), the `unglue (glue t a) ≡ a` projection, the
//! genuine `NoReduction` for a `b` that is none of the recognised heads, and
//! the two that defer to [`do_glue_kan_op`] at `TermPosition::Eliminated` —
//! `unglue (transp (λ i → Glue …) r u0)` and `unglue (hcomp {Glue …} u u0)`.
//!
//! # The Kan operations
//!
//! [`mk_gcomp`] and [`do_glue_kan_op`] are the pure term builders of
//! upstream's module of the same name.  They are *called* from two places:
//! `reduce/kan.rs`'s `primTransHComp` (at `Head`, where upstream's `headStop`
//! makes them answer only when the glued face is `i1`) and `reduce.rs`'s
//! `prim^unglue` (at `Eliminated`, where they always answer).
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
use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_, get_term_};
use crate::primitive::build::{Build, Open};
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

/* -------------------------------------------------------------------------- */
/* Kan operations                                                             */
/* -------------------------------------------------------------------------- */

/// `f <@> x` for an opened `f`.
pub(super) fn at(b: &mut Build<'_, '_>, f: Open, x: TermId) -> TermId {
    let fv = b.get(f);
    b.app(fv, x)
}

/// `f <@> x` for an opened `f` and `x`.
pub(super) fn at_o(b: &mut Build<'_, '_>, f: Open, x: Open) -> TermId {
    let xv = b.get(x);
    at(b, f, xv)
}

/// `pure tTrans <#> lam "i" (\ i -> la <@> (i `imax` r))
///               <@> lam "i" (\ i -> bA <@> (i `imax` r)) <@> r <@> u`:
/// `mkGComp`'s (and `mkComp`'s) local `forward`.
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
            let iv = b.var(i);
            let rv = b.get(r);
            let ir = super::base::imax(b.tc, iv, rv)?;
            Ok(at(b, f, ir))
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

/// `mkGComp s`: "a 'ghcomp' version of gcomp".
///
/// ```haskell
/// -- gcomp^i A [ phi -> u ] u0 = hcomp^i A(1/i) [ phi -> forward A i u,
/// --                                               ~ phi -> forward A 0 u0 ] (forward A 0 u0)
/// return $ \ la bA phi u u0 ->
///   pure tHComp <#> (la <@> pure io)
///               <#> (bA <@> pure io)
///               <#> imax phi (ineg phi)
///               <@> lam "i" (\ i -> combineSys (la <@> i) (bA <@> i)
///                                     [ (phi,      ilam "o" $ \o -> forward la bA i (u <@> i <..> o))
///                                     , (ineg phi, ilam "o" $ \o -> forward la bA (pure iz) u0)
///                                     ])
///               <@> forward la bA (pure iz) u0
/// ```
///
/// "The point of this is that gcomp does not produce any empty systems (if
/// phi = 0 it will reduce to 'forward A 0 u'."  `s` names the use, for the
/// message of a missing builtin; upstream fetches `primPOr`, `primIMax`,
/// `primIMin` and `primINeg` with it too, and so does this, so that a missing
/// one is reported by name here rather than as a failed `intervalUnview`.
pub fn mk_gcomp(
    b: &mut Build<'_, '_>,
    s: &str,
    la: Open,
    ba: Open,
    phi: Open,
    u: Open,
    u0: Open,
) -> TCM<TermId> {
    for p in [
        PrimitiveId::PrimPOr,
        PrimitiveId::PrimIMax,
        PrimitiveId::PrimIMin,
        PrimitiveId::PrimINeg,
    ] {
        get_term_(b.tc, s, p)?;
    }
    let t_hcomp = get_term_(b.tc, s, PrimitiveId::PrimHComp)?;
    let t_trans = get_term_(b.tc, s, PrimitiveId::PrimTrans)?;
    let io = get_term_(b.tc, s, BuiltinId::BuiltinIOne)?;
    let iz = get_term_(b.tc, s, BuiltinId::BuiltinIZero)?;
    let izo = b.open(iz);
    let side = b.lam("i", |b, i| {
        let io_ = super::base::open_var(b, i);
        let f1 = b.ilam("o", |b, o| {
            let t = at_o(b, u, io_);
            let ov = b.var(o);
            let t = b.iapp(t, ov);
            let t = b.open(t);
            forward(b, t_trans, la, ba, io_, t)
        })?;
        let f2 = b.ilam("o", |b, _o| forward(b, t_trans, la, ba, izo, u0))?;
        let li = at_o(b, la, io_);
        let bai = at_o(b, ba, io_);
        let pv = b.get(phi);
        let pv2 = b.get(phi);
        let npv = super::base::ineg(b.tc, pv2)?;
        super::base::combine_sys(b, li, bai, &[(pv, f1), (npv, f2)])
    })?;
    let base = forward(b, t_trans, la, ba, izo, u0)?;
    let la1 = at(b, la, io);
    let ba1 = at(b, ba, io);
    let pv = b.get(phi);
    let pv2 = b.get(phi);
    let npv = super::base::ineg(b.tc, pv2)?;
    let ext = super::base::imax(b.tc, pv, npv)?;
    let t = b.happ(t_hcomp, la1);
    let t = b.happ(t, ba1);
    let t = b.happ(t, ext);
    let t = b.app(t, side);
    Ok(b.app(t, base))
}

/// `doGlueKanOp`: "perform the Kan operations for a @Glue φ A (T , e)@ type."
///
/// `glue` is `(la, lb, bA, φ, T, e)`, the six arguments of the `Glue` type —
/// in Γ for an `hcomp` (`fam = false`, upstream's `IsNot`), in `Γ, i` for a
/// `transp` (`fam = true`, `IsFam`).  `None` is upstream's `Nothing`, which
/// only `TermPosition::Head` can produce (see [`super::base::head_stop`]).
///
/// The two equations, transcribed:
///
/// ```haskell
/// doGlueKanOp (HCompOp psi u u0) (IsNot (la, lb, bA, phi, bT, e)) tpos = do
///   …
///     ifM (headStop tpos phi) (return Nothing) $ Just <$> do
///     let
///       tf i o   = hfill lb (bT <..> o) psi u u0 i
///       unglue g = pure tunglue <#> la <#> lb <#> bA <#> phi <#> bT <#> e <@> g
///       a1 = pure tHComp <#> la <#> bA <#> (imax psi phi)
///         <@> lam "i" (\i -> combineSys la bA
///             [ (psi, ilam "o" (\o -> unglue (u <@> i <..> o)))
///             , (phi, ilam "o" (\o -> pure tEFun <#> lb <#> la <#> (bT <..> o) <#> bA
///                                       <@> (e <..> o) <@> tf i o))
///             ])
///         <@> unglue u0
///       t1 = tf (pure io)
///     case tpos of
///       Head       -> t1 (pure tItIsOne)
///       Eliminated -> a1
/// ```
///
/// and the `transp` equation (Andreas' 2022 fix of #5838, following Huber's
/// note), whose shape is [`GlueTransp`]'s methods one for one.
///
/// # Deviation from the Haskell original
///
/// Upstream's `NamesT` re-runs a `let`-bound action at every use, so `a1` is
/// *rebuilt* (and raised) at each of its six occurrences in `a1'`.  Here the
/// terms that do not depend on a local binder (`a1`, `∀ i. φ`, `ψ ∨ ∀ i. φ`)
/// are built once at depth 0 and [`Build::open`]ed; [`Build::get`] raises
/// them exactly as `NamesT` would.  The result is the same term; the builder
/// allocates each once rather than six times.
pub fn do_glue_kan_op(
    tc: &mut Tc<'_>,
    op: super::base::KanOperation,
    fam: bool,
    glue: [TermId; 6],
    tpos: super::base::TermPosition,
) -> TCM<Option<TermId>> {
    use super::base::{combine_sys, head_stop, hfill, imax, open_var, KanOperation as K, TermPosition};
    let [la, lb, ba, phi, bt, e] = glue;
    match (op, fam) {
        (K::HCompOp { cofib, sides, base }, false) => {
            let what = "primHComp for primGlue";
            let t_hcomp = get_term_(tc, what, PrimitiveId::PrimHComp)?;
            let t_efun = get_term_(tc, what, BuiltinId::BuiltinEquivFun)?;
            let t_unglue = get_term_(tc, what, PrimitiveId::Prim_unglue)?;
            let io = get_term_(tc, what, BuiltinId::BuiltinIOne)?;
            let t_it_is_one = get_term_(tc, what, BuiltinId::BuiltinItIsOne)?;
            let mut b = Build::new(tc);
            let (psi, u, u0) = (b.open(cofib), b.open(sides), b.open(base));
            let (la, lb, ba) = (b.open(la), b.open(lb), b.open(ba));
            let (phio, bt, e) = (b.open(phi), b.open(bt), b.open(e));
            if head_stop(b.tc, tpos, phi)? {
                return Ok(None);
            }
            // `tf i o = hfill lb (bT <..> o) psi u u0 i`.
            let tf = |b: &mut Build<'_, '_>, i: Open, o: Open| -> TCM<TermId> {
                let btv = b.get(bt);
                let ov = b.get(o);
                let bto = b.iapp(btv, ov);
                let bto = b.open(bto);
                hfill(b, lb, bto, psi, u, u0, i)
            };
            // `unglue g = pure tunglue <#> la <#> lb <#> bA <#> phi <#> bT <#> e <@> g`.
            let unglue = |b: &mut Build<'_, '_>, g: TermId| -> TermId {
                let mut t = t_unglue;
                for x in [la, lb, ba, phio, bt, e] {
                    let xv = b.get(x);
                    t = b.happ(t, xv);
                }
                b.app(t, g)
            };
            let v = match tpos {
                TermPosition::Head => {
                    let (ioo, one) = (b.open(io), b.open(t_it_is_one));
                    tf(&mut b, ioo, one)?
                }
                TermPosition::Eliminated => {
                    let side = b.lam("i", |b, i| {
                        let io_ = open_var(b, i);
                        let f1 = b.ilam("o", |b, o| {
                            let t = at_o(b, u, io_);
                            let ov = b.var(o);
                            let t = b.iapp(t, ov);
                            Ok(unglue(b, t))
                        })?;
                        let f2 = b.ilam("o", |b, o| {
                            let oo = open_var(b, o);
                            let (lbv, lav) = (b.get(lb), b.get(la));
                            let t = b.happ(t_efun, lbv);
                            let t = b.happ(t, lav);
                            let (btv, ov) = (b.get(bt), b.var(o));
                            let bto = b.iapp(btv, ov);
                            let t = b.happ(t, bto);
                            let bav = b.get(ba);
                            let t = b.happ(t, bav);
                            let (ev, ov) = (b.get(e), b.var(o));
                            let eo = b.iapp(ev, ov);
                            let t = b.app(t, eo);
                            let tfv = tf(b, io_, oo)?;
                            Ok(b.app(t, tfv))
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
            let what = "primTransp for primGlue";
            let k = GlueTranspKit::fetch(tc, what)?;
            let mut b = Build::new(tc);
            let psi = b.open(cofib);
            let u0 = b.open(base);
            // `lami = open . runNames [] . lam "i" . const . pure . unArg`.
            let lami = |b: &mut Build<'_, '_>, t: TermId| {
                let l = crate::primitive::cubical::lam_i(b.tc, t);
                b.open(l)
            };
            let (la, lb, ba) = (lami(&mut b, la), lami(&mut b, lb), lami(&mut b, ba));
            let (phi, bt, e) = (lami(&mut b, phi), lami(&mut b, bt), lami(&mut b, e));
            let (io, iz) = (b.open(k.io), b.open(k.iz));
            // `headStop tpos (phi <@> pure io)`.
            let phi1 = at_o(&mut b, phi, io);
            if head_stop(b.tc, tpos, phi1)? {
                return Ok(None);
            }
            let phi1 = b.open(phi1);
            // `forallphi = pure tForall <@> phi`, and `imax psi forallphi`.
            let phiv = b.get(phi);
            let forallphi = b.app(k.t_forall, phiv);
            let psiv = b.get(psi);
            let psi_or_all = imax(b.tc, psiv, forallphi)?;
            let (forallphi, psi_or_all) = (b.open(forallphi), b.open(psi_or_all));
            let mut g = GlueTransp {
                k,
                psi,
                u0,
                la,
                lb,
                ba,
                phi,
                bt,
                e,
                io,
                iz,
                forallphi,
                psi_or_all,
                a1: iz,
            };
            let a1 = g.a1(&mut b, what)?;
            g.a1 = b.open(a1);
            let v = match tpos {
                TermPosition::Head => {
                    let one = b.open(g.k.t_it_is_one);
                    g.t1_prime(&mut b, one)?
                }
                TermPosition::Eliminated => g.a1_prime(&mut b, phi1)?,
            };
            Ok(Some(v))
        }
        // `doGlueKanOp _ _ _ = __IMPOSSIBLE__`.
        _ => crate::monad::base::impossible(),
    }
}

/// The builtins `doGlueKanOp`'s `transp` equation fetches, all through
/// `getTermLocal` (so a missing one is an error naming the use).
#[derive(Clone, Copy)]
struct GlueTranspKit {
    t_hcomp: TermId,
    t_trans: TermId,
    t_forall: TermId,
    t_efun: TermId,
    t_eproof: TermId,
    t_outs: TermId,
    t_unglue: TermId,
    io: TermId,
    iz: TermId,
    t_lmax: TermId,
    t_it_is_one: TermId,
    kit: crate::primitive::build::SigmaKit,
}

impl GlueTranspKit {
    fn fetch(tc: &mut Tc<'_>, what: &str) -> TCM<GlueTranspKit> {
        let t_hcomp = get_term_(tc, what, PrimitiveId::PrimHComp)?;
        let t_trans = get_term_(tc, what, PrimitiveId::PrimTrans)?;
        let t_forall = get_term_(tc, what, PrimitiveId::PrimFaceForall)?;
        let t_efun = get_term_(tc, what, BuiltinId::BuiltinEquivFun)?;
        let t_eproof = super::base::get_proof_builtin(tc, BuiltinId::BuiltinEquivProof)?;
        let t_outs = get_term_(tc, what, PrimitiveId::PrimSubOut)?;
        let t_unglue = get_term_(tc, what, PrimitiveId::Prim_unglue)?;
        let io = get_term_(tc, what, BuiltinId::BuiltinIOne)?;
        let iz = get_term_(tc, what, BuiltinId::BuiltinIZero)?;
        let t_lmax = get_term_(tc, what, BuiltinId::BuiltinLevelMax)?;
        // `tTransp <- getTermLocal builtinTranspProof`: fetched and unused
        // upstream, so an unbound `TRANSPPROOF` is an error here too.
        super::base::get_proof_builtin(tc, BuiltinId::BuiltinTranspProof)?;
        let t_it_is_one = get_term_(tc, what, BuiltinId::BuiltinItIsOne)?;
        let Some(kit) = crate::primitive::build::get_sigma_kit(tc)? else {
            return crate::monad::base::impossible();
        };
        Ok(GlueTranspKit {
            t_hcomp,
            t_trans,
            t_forall,
            t_efun,
            t_eproof,
            t_outs,
            t_unglue,
            io,
            iz,
            t_lmax,
            t_it_is_one,
            kit,
        })
    }
}

/// The `runNamesT` scope of `doGlueKanOp`'s `transp` equation: every name it
/// binds, opened at depth 0.  `la` … `e` are the `lami`-wrapped lines, so
/// `la <@> i` is `la[i/i]`.  Each method is the `let`-bound function of the
/// same name upstream.
#[derive(Clone, Copy)]
struct GlueTransp {
    k: GlueTranspKit,
    psi: Open,
    u0: Open,
    la: Open,
    lb: Open,
    ba: Open,
    phi: Open,
    bt: Open,
    e: Open,
    io: Open,
    iz: Open,
    forallphi: Open,
    psi_or_all: Open,
    /// Only valid once [`GlueTransp::a1`] has been built and opened.
    a1: Open,
}

impl GlueTransp {
    /// `line <@> i <..> o`.
    fn at_io(b: &mut Build<'_, '_>, line: Open, i: Open, o: Open) -> TermId {
        let t = at_o(b, line, i);
        let ov = b.get(o);
        b.iapp(t, ov)
    }

    /// ```haskell
    /// transpFill la bA phi u0 i =
    ///   pure tTrans <#> lam "j" (\ j -> la <@> imin i j)
    ///               <@> lam "j" (\ j -> bA <@> imin i j)
    ///               <@> (imax phi (ineg i))
    ///               <@> u0
    /// ```
    fn transp_fill(
        &self,
        b: &mut Build<'_, '_>,
        la: Open,
        ba: Open,
        phi: Open,
        u0: Open,
        i: Open,
    ) -> TCM<TermId> {
        let line = |b: &mut Build<'_, '_>, f: Open| {
            b.lam("j", |b, j| {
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

    /// `unglue_u0 i = foldl (<#>) (pure tunglue) (map (<@> i) [la, lb, bA, phi, bT, e]) <@> u0`.
    fn unglue_u0(&self, b: &mut Build<'_, '_>, i: Open) -> TermId {
        let mut t = self.k.t_unglue;
        for x in [self.la, self.lb, self.ba, self.phi, self.bt, self.e] {
            let xi = at_o(b, x, i);
            t = b.happ(t, xi);
        }
        let u0v = b.get(self.u0);
        b.app(t, u0v)
    }

    /// `tf i o = transpFill lb (lam "i" $ \ i -> bT <@> i <..> o) psi u0 i`.
    fn tf(&self, b: &mut Build<'_, '_>, i: Open, o: Open) -> TCM<TermId> {
        let bt = self.bt;
        let fam = b.lam("i", |b, i2| {
            let i2 = super::base::open_var(b, i2);
            Ok(Self::at_io(b, bt, i2, o))
        })?;
        let fam = b.open(fam);
        self.transp_fill(b, self.lb, fam, self.psi, self.u0, i)
    }

    /// `t1 o = tf (pure io) o`.
    fn t1(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        self.tf(b, self.io, o)
    }

    /// ```haskell
    /// w i o = pure tEFun <#> (lb <@> i) <#> (la <@> i) <#> (bT <@> i <..> o) <#> (bA <@> i)
    ///                    <@> (e <@> i <..> o)
    /// ```
    fn w(&self, b: &mut Build<'_, '_>, i: Open, o: Open) -> TermId {
        let lbi = at_o(b, self.lb, i);
        let t = b.happ(self.k.t_efun, lbi);
        let lai = at_o(b, self.la, i);
        let t = b.happ(t, lai);
        let bto = Self::at_io(b, self.bt, i, o);
        let t = b.happ(t, bto);
        let bai = at_o(b, self.ba, i);
        let t = b.happ(t, bai);
        let eo = Self::at_io(b, self.e, i, o);
        b.app(t, eo)
    }

    /// ```haskell
    /// a1 = gcomp la bA (imax psi forallphi)
    ///   (lam "i" $ \ i -> combineSys (la <@> i) (bA <@> i)
    ///     [ (psi,       ilam "o" $ \_ -> unglue_u0 i)
    ///     , (forallphi, ilam "o" $ \o -> w i o <@> (tf i o))
    ///     ])
    ///   (unglue_u0 (pure iz))
    /// ```
    fn a1(&self, b: &mut Build<'_, '_>, what: &str) -> TCM<TermId> {
        let side = b.lam("i", |b, i| {
            let i = super::base::open_var(b, i);
            let f1 = b.ilam("o", |b, _| Ok(self.unglue_u0(b, i)))?;
            let f2 = b.ilam("o", |b, o| {
                let o = super::base::open_var(b, o);
                let wv = self.w(b, i, o);
                let tfv = self.tf(b, i, o)?;
                Ok(b.app(wv, tfv))
            })?;
            let li = at_o(b, self.la, i);
            let bai = at_o(b, self.ba, i);
            let (pv, fv) = (b.get(self.psi), b.get(self.forallphi));
            super::base::combine_sys(b, li, bai, &[(pv, f1), (fv, f2)])
        })?;
        let side = b.open(side);
        let base = self.unglue_u0(b, self.iz);
        let base = b.open(base);
        mk_gcomp(b, what, self.la, self.ba, self.psi_or_all, side, base)
    }

    /// `max l l' = pure tLMax <@> l <@> l'`, at `(la <@> io, lb <@> io)`.
    fn max_io(&self, b: &mut Build<'_, '_>) -> TermId {
        let la1 = at_o(b, self.la, self.io);
        let lb1 = at_o(b, self.lb, self.io);
        let t = b.app(self.k.t_lmax, la1);
        b.app(t, lb1)
    }

    /// `sigCon x y = pure (Con (sigmaCon kit) ConOSystem []) <@> x <@> y`.
    fn sig_con(&self, b: &mut Build<'_, '_>, x: TermId, y: TermId) -> TermId {
        let c = b.tc.st.terms.con(
            Tier::Scratch,
            self.k.kit.con,
            crate::syntax_internal::ConInfo::ConOSystem,
            &[],
        );
        let t = b.app(c, x);
        b.app(t, y)
    }

    /// ```haskell
    /// fiberT o = fiber (lb <@> pure io) (la <@> pure io)
    ///   (bT <@> (pure io) <..> o) (bA <@> pure io)
    ///   (w (pure io) o)
    ///   a1
    /// ```
    fn fiber_t(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        let lb1 = at_o(b, self.lb, self.io);
        let la1 = at_o(b, self.la, self.io);
        let bto = Self::at_io(b, self.bt, self.io, o);
        let ba1 = at_o(b, self.ba, self.io);
        let wv = self.w(b, self.io, o);
        let (lb1, la1, bto, ba1, wv) = (b.open(lb1), b.open(la1), b.open(bto), b.open(ba1), b.open(wv));
        super::base::fiber(b, lb1, la1, bto, ba1, wv, self.a1)
    }

    /// ```haskell
    /// pe o = combineSys (max (la <@> pure io) (lb <@> pure io)) (fiberT o)
    ///   [ (psi       , ilam "o" $ \_ -> sigCon u0     (lam "_" $ \_ -> a1))
    ///   , (forallphi , ilam "o" $ \o -> sigCon (t1 o) (lam "_" $ \_ -> a1))
    ///   ]
    /// ```
    ///
    /// Note the second face's `o` shadows the argument: `t1` is applied to the
    /// face's own proof, `fiberT` to the outer one.
    fn pe(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        let l = self.max_io(b);
        let ty = self.fiber_t(b, o)?;
        let a1 = self.a1;
        let f1 = b.ilam("o", |b, _| {
            let u0v = b.get(self.u0);
            let p = b.lam("_", |b, _| Ok(b.get(a1)))?;
            Ok(self.sig_con(b, u0v, p))
        })?;
        let f2 = b.ilam("o", |b, o2| {
            let o2 = super::base::open_var(b, o2);
            let t1 = self.t1(b, o2)?;
            let p = b.lam("_", |b, _| Ok(b.get(a1)))?;
            Ok(self.sig_con(b, t1, p))
        })?;
        let (pv, fv) = (b.get(self.psi), b.get(self.forallphi));
        super::base::combine_sys(b, l, ty, &[(pv, f1), (fv, f2)])
    }

    /// ```haskell
    /// t1'alpha o =
    ///    pure toutS <#> (max (la <@> pure io) (lb <@> pure io)) <#> fiberT o
    ///     <#> imax psi forallphi
    ///     <#> pe o
    ///     <@> (pure tEProof
    ///           <#> (lb <@> pure io)        <#> (la <@> pure io)
    ///           <@> (bT <@> pure io <..> o) <@> (bA <@> pure io)
    ///           <@> (e <@> pure io <..> o)  <@> a1
    ///           <@> (imax psi forallphi)
    ///           <@> pe o)
    /// ```
    fn t1_alpha(&self, b: &mut Build<'_, '_>, o: Open) -> TCM<TermId> {
        let lmax = self.max_io(b);
        let t = b.happ(self.k.t_outs, lmax);
        let ft = self.fiber_t(b, o)?;
        let t = b.happ(t, ft);
        let pa = b.get(self.psi_or_all);
        let t = b.happ(t, pa);
        let peo = self.pe(b, o)?;
        let t = b.happ(t, peo);

        let lb1 = at_o(b, self.lb, self.io);
        let p = b.happ(self.k.t_eproof, lb1);
        let la1 = at_o(b, self.la, self.io);
        let p = b.happ(p, la1);
        let bto = Self::at_io(b, self.bt, self.io, o);
        let p = b.app(p, bto);
        let ba1 = at_o(b, self.ba, self.io);
        let p = b.app(p, ba1);
        let eo = Self::at_io(b, self.e, self.io, o);
        let p = b.app(p, eo);
        let a1 = b.get(self.a1);
        let p = b.app(p, a1);
        let pa = b.get(self.psi_or_all);
        let p = b.app(p, pa);
        let peo = self.pe(b, o)?;
        let p = b.app(p, peo);
        Ok(b.app(t, p))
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
    ///
    /// `phi1` is `phi <@> pure io`, opened.
    fn a1_prime(&self, b: &mut Build<'_, '_>, phi1: Open) -> TCM<TermId> {
        let side = b.lam("j", |b, j| {
            let f1 = b.ilam("o", |b, o| {
                let o = super::base::open_var(b, o);
                let al = self.alpha(b, o)?;
                let wv = self.w(b, self.io, o);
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

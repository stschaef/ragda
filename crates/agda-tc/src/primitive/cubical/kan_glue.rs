//! The Kan operations of the two "unstable" type formers: `Glue`
//! (`Primitive/Cubical/Glue.hs` `doGlueKanOp`, `mkGComp`) and `hcomp` in a
//! universe (`Primitive/Cubical/HCompU.hs` `doHCompUKanOp`).
//!
//! Both are transcribed term for term.  They are reached from two places,
//! exactly as upstream:
//!
//! * `primTransHComp` at a `Glue`/`hcomp {Type}` family, in [`TermPosition::Head`]:
//!   the operation only produces a term when the glued face is `i1` at the
//!   end (`headStop`), and otherwise the Kan operation stays stuck;
//! * `prim^unglue`/`prim^unglueU` of a `transp`/`hcomp` at such a family, in
//!   [`TermPosition::Eliminated`]: the operation *is* computed, and what comes
//!   back is the base component.
//!
//! Every term is built with [`Build`], whose `open`/`get` is `NamesT`'s; each
//! helper below takes and returns terms at the builder's current depth.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::{get_builtin_, get_primitive_term_};
use crate::primitive::build::{Build, Opened};
use crate::primitive::cubical::base::{interval_view, IntervalView};
use crate::primitive::cubical::kan::{combine_sys, kan_whnf, Cmd};
use crate::syntax_internal::{Abs, Elim, TermId, Tier};
use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::common::ProjOrigin;

/// `TermPosition`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum TermPosition {
    Head,
    Eliminated,
}

/// The constants every operation here reads.
struct K {
    hcomp: TermId,
    trans: TermId,
    io: TermId,
    iz: TermId,
    one: TermId,
}

fn consts(tc: &mut Tc<'_>) -> TCM<K> {
    Ok(K {
        hcomp: get_primitive_term_(tc, PrimitiveId::PrimHComp)?,
        trans: get_primitive_term_(tc, PrimitiveId::PrimTrans)?,
        io: get_builtin_(tc.st, BuiltinId::BuiltinIOne)?,
        iz: get_builtin_(tc.st, BuiltinId::BuiltinIZero)?,
        one: get_builtin_(tc.st, BuiltinId::BuiltinItIsOne)?,
    })
}

/// `headStop tpos phi`: in head position, the operation only goes ahead when
/// `phi` reduces to `i1`.
fn head_stop(tc: &mut Tc<'_>, tpos: TermPosition, phi: TermId) -> TCM<bool> {
    if tpos != TermPosition::Head {
        return Ok(false);
    }
    let p = kan_whnf(tc, phi)?.ignore();
    Ok(!matches!(interval_view(tc, p), IntervalView::IOne))
}

/// `λ i → t`, rebinding the free variable 0 of `t` (`lam "i" . const . pure`).
fn lami(tc: &mut Tc<'_>, t: TermId) -> TermId {
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    tc.st
        .terms
        .lam(Tier::Scratch, info, Abs::abs(agda_utils::intern("i"), t))
}

fn proj(b: &mut Build<'_, '_>, t: TermId, f: crate::syntax_internal::QNameId) -> TermId {
    crate::substitute::apply_elims(
        &mut b.tc.st.terms,
        Tier::Scratch,
        t,
        &[Elim::Proj(ProjOrigin::ProjSystem, f)],
    )
}

/// ```haskell
/// hfill la bA phi u u0 i = hcomp <#> la <#> bA <#> (imax phi (ineg i))
///   <@> lam "j" (\ j -> combineSys la bA
///         [ (phi,    ilam "o" (\o -> u <@> (imin i j) <..> o))
///         , (ineg i, ilam "o" (\_ -> u0)) ])
///   <@> u0
/// ```
fn hfill(
    b: &mut Build<'_, '_>,
    k: &K,
    la: TermId,
    ba: TermId,
    phi: TermId,
    u: TermId,
    u0: TermId,
    i: TermId,
) -> TCM<TermId> {
    let (la_o, ba_o, phi_o, u_o, u0_o, i_o) =
        (b.open(la), b.open(ba), b.open(phi), b.open(u), b.open(u0), b.open(i));
    let ni = b.ineg(i)?;
    let psi = b.imax(phi, ni)?;
    let sys = b.lam("j", |b, j| {
        let s1 = b.ilam("o", |b, o| {
            let (uv, iv) = (b.get(u_o), b.get(i_o));
            let jv = b.var(j);
            let ij = b.imin(iv, jv)?;
            let t = b.app(uv, ij);
            let ov = b.var(o);
            Ok(b.iapp(t, ov))
        })?;
        let s2 = b.ilam("o", |b, _| Ok(b.get(u0_o)))?;
        let (l, a, p, iv) = (b.get(la_o), b.get(ba_o), b.get(phi_o), b.get(i_o));
        let ni = b.ineg(iv)?;
        combine_sys(b, l, a, &[(p, s1), (ni, s2)])
    })?;
    let t = b.happ(k.hcomp, la);
    let t = b.happ(t, ba);
    let t = b.happ(t, psi);
    let t = b.app(t, sys);
    Ok(b.app(t, u0))
}

/// `forward la bA r u = transp (λ i → la (i ∨ r)) (λ i → bA (i ∨ r)) r u`.
fn forward(
    b: &mut Build<'_, '_>,
    k: &K,
    la: TermId,
    ba: TermId,
    r: TermId,
    u: TermId,
) -> TCM<TermId> {
    let (la_o, ba_o, r_o) = (b.open(la), b.open(ba), b.open(r));
    let fam = |b: &mut Build<'_, '_>, f: Opened| -> TCM<TermId> {
        b.lam("i", |b, i| {
            let fv = b.get(f);
            let iv = b.var(i);
            let rv = b.get(r_o);
            let x = b.imax(iv, rv)?;
            Ok(b.app(fv, x))
        })
    };
    let lf = fam(b, la_o)?;
    let af = fam(b, ba_o)?;
    let t = b.happ(k.trans, lf);
    let t = b.app(t, af);
    let t = b.app(t, r);
    Ok(b.app(t, u))
}

/// `mkGComp` (`Glue.hs:62`):
///
/// ```haskell
/// \ la bA phi u u0 ->
///   pure tHComp <#> (la <@> pure io) <#> (bA <@> pure io) <#> imax phi (ineg phi)
///     <@> lam "i" (\ i -> combineSys (la <@> i) (bA <@> i)
///           [ (phi,      ilam "o" $ \o -> forward la bA i (u <@> i <..> o))
///           , (ineg phi, ilam "o" $ \o -> forward la bA (pure iz) u0) ])
///     <@> forward la bA (pure iz) u0
/// ```
fn gcomp(
    b: &mut Build<'_, '_>,
    k: &K,
    la: TermId,
    ba: TermId,
    phi: TermId,
    u: TermId,
    u0: TermId,
) -> TCM<TermId> {
    let (la_o, ba_o, phi_o, u_o, u0_o) =
        (b.open(la), b.open(ba), b.open(phi), b.open(u), b.open(u0));
    let iz = k.iz;
    let sys = b.lam("i", |b, i| {
        let i_o = {
            let iv = b.var(i);
            b.open(iv)
        };
        let s1 = b.ilam("o", |b, o| {
            let (l, a, uv, iv) = (b.get(la_o), b.get(ba_o), b.get(u_o), b.get(i_o));
            let ov = b.var(o);
            let t = b.app(uv, iv);
            let t = b.iapp(t, ov);
            forward(b, k, l, a, iv, t)
        })?;
        let s2 = b.ilam("o", |b, _| {
            let (l, a, u0v) = (b.get(la_o), b.get(ba_o), b.get(u0_o));
            forward(b, k, l, a, iz, u0v)
        })?;
        let (l, a, p, iv) = (b.get(la_o), b.get(ba_o), b.get(phi_o), b.get(i_o));
        let li = b.app(l, iv);
        let ai = b.app(a, iv);
        let np = b.ineg(p)?;
        combine_sys(b, li, ai, &[(p, s1), (np, s2)])
    })?;
    let base = forward(b, k, la, ba, iz, u0)?;
    let l1 = b.app(la, k.io);
    let a1 = b.app(ba, k.io);
    let np = b.ineg(phi)?;
    let psi = b.imax(phi, np)?;
    let t = b.happ(k.hcomp, l1);
    let t = b.happ(t, a1);
    let t = b.happ(t, psi);
    let t = b.app(t, sys);
    Ok(b.app(t, base))
}

/// `fiber la lb bA bB f b = Σ {la} {lb} bA (λ a → Path {lb} bB (f a) b)`
/// (`Primitive/Cubical/Base.hs`).
fn fiber(
    b: &mut Build<'_, '_>,
    kit: &crate::primitive::build::SigmaKit,
    la: TermId,
    lb: TermId,
    ba: TermId,
    bb: TermId,
    f: TermId,
    y: TermId,
) -> TCM<TermId> {
    let path = get_builtin_(b.tc.st, BuiltinId::BuiltinPath)?;
    let (lb_o, bb_o, f_o, y_o) = (b.open(lb), b.open(bb), b.open(f), b.open(y));
    let fam = b.lam("a", |b, a| {
        let (lbv, bbv, fv, yv) = (b.get(lb_o), b.get(bb_o), b.get(f_o), b.get(y_o));
        let av = b.var(a);
        let fa = b.app(fv, av);
        let t = b.happ(path, lbv);
        let t = b.happ(t, bbv);
        let t = b.app(t, fa);
        Ok(b.app(t, yv))
    })?;
    let sigma = b.tc.st.terms.def(Tier::Scratch, kit.name, &[]);
    let t = b.happ(sigma, la);
    let t = b.happ(t, lb);
    let t = b.app(t, ba);
    Ok(b.app(t, fam))
}

fn sig_con(
    b: &mut Build<'_, '_>,
    kit: &crate::primitive::build::SigmaKit,
    x: TermId,
    y: TermId,
) -> TermId {
    let c = b.tc.st.terms.con(
        Tier::Scratch,
        kit.con,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[],
    );
    let t = b.app(c, x);
    b.app(t, y)
}

fn level_max(b: &mut Build<'_, '_>, x: TermId, y: TermId) -> TCM<TermId> {
    let f = get_builtin_(b.tc.st, BuiltinId::BuiltinLevelMax)?;
    let t = b.app(f, x);
    Ok(b.app(t, y))
}

/* -------------------------------------------------------------------------- */
/* doGlueKanOp                                                                */
/* -------------------------------------------------------------------------- */

/// `doGlueKanOp cmd glue tpos`.  `glue` is `(la, lb, bA, phi, bT, e)`: for
/// `transp` each is a term in the family's context (variable 0 the family
/// binder); for `hcomp`, a term in the ambient one.  `psi` is the Kan
/// operation's own (reduced) cofibration.
pub(crate) fn do_glue_kan_op(
    tc: &mut Tc<'_>,
    cmd: Cmd,
    psi: TermId,
    u: Option<TermId>,
    u0: TermId,
    glue: [TermId; 6],
    tpos: TermPosition,
) -> TCM<Option<TermId>> {
    let k = consts(tc)?;
    let tunglue = get_primitive_term_(tc, PrimitiveId::Prim_unglue)?;
    let tefun = get_builtin_(tc.st, BuiltinId::BuiltinEquivFun)?;
    match cmd {
        Cmd::HComp => {
            let Some(u) = u else {
                return crate::monad::base::impossible();
            };
            let [la, lb, ba, phi, bt, e] = glue;
            if head_stop(tc, tpos, phi)? {
                return Ok(None);
            }
            let mut b = Build::new(tc);
            let tf = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TCM<TermId> {
                // `hfill lb (bT <..> o) psi u u0 i`
                let bto = b.iapp(bt, o);
                hfill(b, &k, lb, bto, psi, u, u0, i)
            };
            let ungl = |b: &mut Build<'_, '_>, g: TermId| -> TermId {
                let t = b.happ(tunglue, la);
                let t = b.happ(t, lb);
                let t = b.happ(t, ba);
                let t = b.happ(t, phi);
                let t = b.happ(t, bt);
                let t = b.happ(t, e);
                b.app(t, g)
            };
            match tpos {
                TermPosition::Head => Ok(Some(tf(&mut b, k.io, k.one)?)),
                TermPosition::Eliminated => {
                    let o = [la, lb, ba, phi, bt, e, psi, u, u0].map(|t| b.open(t));
                    let [la_o, lb_o, ba_o, phi_o, bt_o, e_o, psi_o, u_o, u0_o] = o;
                    let sys = b.lam("i", |b, i| {
                        let i_o = {
                            let iv = b.var(i);
                            b.open(iv)
                        };
                        let s1 = b.ilam("o", |b, o| {
                            let (uv, iv) = (b.get(u_o), b.get(i_o));
                            let ov = b.var(o);
                            let t = b.app(uv, iv);
                            let t = b.iapp(t, ov);
                            let (la, lb, ba, phi, bt, e) = (
                                b.get(la_o),
                                b.get(lb_o),
                                b.get(ba_o),
                                b.get(phi_o),
                                b.get(bt_o),
                                b.get(e_o),
                            );
                            let g = b.happ(tunglue, la);
                            let g = b.happ(g, lb);
                            let g = b.happ(g, ba);
                            let g = b.happ(g, phi);
                            let g = b.happ(g, bt);
                            let g = b.happ(g, e);
                            Ok(b.app(g, t))
                        })?;
                        let s2 = b.ilam("o", |b, o| {
                            let ov = b.var(o);
                            let (la, lb, ba, bt, e, iv) = (
                                b.get(la_o),
                                b.get(lb_o),
                                b.get(ba_o),
                                b.get(bt_o),
                                b.get(e_o),
                                b.get(i_o),
                            );
                            let bto = b.iapp(bt, ov);
                            let eo = b.iapp(e, ov);
                            let (psi, u, u0) = (b.get(psi_o), b.get(u_o), b.get(u0_o));
                            let fill = hfill(b, &k, lb, bto, psi, u, u0, iv)?;
                            let t = b.happ(tefun, lb);
                            let t = b.happ(t, la);
                            let t = b.happ(t, bto);
                            let t = b.happ(t, ba);
                            let t = b.app(t, eo);
                            Ok(b.app(t, fill))
                        })?;
                        let (la, ba, psi, phi) =
                            (b.get(la_o), b.get(ba_o), b.get(psi_o), b.get(phi_o));
                        combine_sys(b, la, ba, &[(psi, s1), (phi, s2)])
                    })?;
                    let base = ungl(&mut b, u0);
                    let ext = b.imax(psi, phi)?;
                    let t = b.happ(k.hcomp, la);
                    let t = b.happ(t, ba);
                    let t = b.happ(t, ext);
                    let t = b.app(t, sys);
                    Ok(Some(b.app(t, base)))
                }
            }
        }
        Cmd::Transp => {
            let [la, lb, ba, phi, bt, e] = glue.map(|t| lami(tc, t));
            let phi1 = {
                let mut b = Build::new(tc);
                b.app(phi, k.io)
            };
            if head_stop(tc, tpos, phi1)? {
                return Ok(None);
            }
            let Some(kit) = crate::primitive::build::get_sigma_kit(tc)? else {
                return crate::monad::base::impossible();
            };
            let tforall = get_primitive_term_(tc, PrimitiveId::PrimFaceForall)?;
            let teproof = get_builtin_(tc.st, BuiltinId::BuiltinEquivProof)?;
            let touts = get_primitive_term_(tc, PrimitiveId::PrimSubOut)?;
            let mut b = Build::new(tc);
            glue_transp(
                &mut b, &k, &kit, tunglue, tefun, tforall, teproof, touts, psi, u0, la, lb, ba,
                phi, bt, e, tpos,
            )
            .map(Some)
        }
    }
}

/// `transpFill la bA phi u0 i = transp (λ j → la (i ∧ j)) (λ j → bA (i ∧ j)) (phi ∨ ~ i) u0`,
/// with `irr` selecting `ilam` for the two families (HCompU.hs writes `ilam`
/// there, Glue.hs `lam`; each is transcribed as written).
fn transp_fill(
    b: &mut Build<'_, '_>,
    k: &K,
    irr: bool,
    la: TermId,
    ba: TermId,
    phi: TermId,
    u0: TermId,
    i: TermId,
) -> TCM<TermId> {
    let (la_o, ba_o, i_o) = (b.open(la), b.open(ba), b.open(i));
    let fam = |b: &mut Build<'_, '_>, f: Opened| -> TCM<TermId> {
        let body = |b: &mut Build<'_, '_>, j: u32| -> TCM<TermId> {
            let fv = b.get(f);
            let iv = b.get(i_o);
            let jv = b.var(j);
            let x = b.imin(iv, jv)?;
            Ok(b.app(fv, x))
        };
        if irr {
            b.ilam("j", body)
        } else {
            b.lam("j", body)
        }
    };
    let lf = fam(b, la_o)?;
    let af = fam(b, ba_o)?;
    let ni = b.ineg(i)?;
    let r = b.imax(phi, ni)?;
    let t = b.happ(k.trans, lf);
    let t = b.app(t, af);
    let t = b.app(t, r);
    Ok(b.app(t, u0))
}

/// `doGlueKanOp (TranspOp psi u0) (IsFam (la, lb, bA, phi, bT, e)) tpos`,
/// after `headStop`.  All the `glue` components are the `lami`-wrapped
/// lines.
#[allow(clippy::too_many_arguments)]
fn glue_transp(
    b: &mut Build<'_, '_>,
    k: &K,
    kit: &crate::primitive::build::SigmaKit,
    tunglue: TermId,
    tefun: TermId,
    tforall: TermId,
    teproof: TermId,
    touts: TermId,
    psi: TermId,
    u0: TermId,
    la: TermId,
    lb: TermId,
    ba: TermId,
    phi: TermId,
    bt: TermId,
    e: TermId,
    tpos: TermPosition,
) -> TCM<TermId> {
    let names = [psi, u0, la, lb, ba, phi, bt, e].map(|t| b.open(t));
    let [psi_o, u0_o, la_o, lb_o, ba_o, phi_o, bt_o, e_o] = names;
    let (io, iz, one) = (k.io, k.iz, k.one);

    // `unglue_u0 i = foldl (<#>) tunglue (map (<@> i) [la,lb,bA,phi,bT,e]) <@> u0`
    let unglue_u0 = |b: &mut Build<'_, '_>, i: TermId| -> TermId {
        let mut t = tunglue;
        for x in [la_o, lb_o, ba_o, phi_o, bt_o, e_o] {
            let xv = b.get(x);
            let xi = b.app(xv, i);
            t = b.happ(t, xi);
        }
        let u0v = b.get(u0_o);
        b.app(t, u0v)
    };
    // `tf i o = transpFill lb (lam "i" $ \ i -> bT <@> i <..> o) psi u0 i`
    let tf = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TCM<TermId> {
        let o_o = b.open(o);
        let fam = b.lam("i", |b, i2| {
            let btv = b.get(bt_o);
            let iv = b.var(i2);
            let t = b.app(btv, iv);
            let ov = b.get(o_o);
            Ok(b.iapp(t, ov))
        })?;
        let (lbv, psiv, u0v) = (b.get(lb_o), b.get(psi_o), b.get(u0_o));
        transp_fill(b, k, false, lbv, fam, psiv, u0v, i)
    };
    // `w i o = equivFun {lb i} {la i} {bT i o} {bA i} (e i o)`
    let w = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TermId {
        let (lbv, lav, btv, bav, ev) =
            (b.get(lb_o), b.get(la_o), b.get(bt_o), b.get(ba_o), b.get(e_o));
        let lbi = b.app(lbv, i);
        let lai = b.app(lav, i);
        let bti = b.app(btv, i);
        let btio = b.iapp(bti, o);
        let bai = b.app(bav, i);
        let ei = b.app(ev, i);
        let eio = b.iapp(ei, o);
        let t = b.happ(tefun, lbi);
        let t = b.happ(t, lai);
        let t = b.happ(t, btio);
        let t = b.happ(t, bai);
        b.app(t, eio)
    };
    let forallphi = |b: &mut Build<'_, '_>| -> TermId {
        let p = b.get(phi_o);
        b.app(tforall, p)
    };

    // `a1 = gcomp la bA (imax psi forallphi) (lam "i" …) (unglue_u0 (pure iz))`
    let a1 = {
        let sys = b.lam("i", |b, i| {
            let i_o = {
                let iv = b.var(i);
                b.open(iv)
            };
            let s1 = b.ilam("o", |b, _| {
                let iv = b.get(i_o);
                Ok(unglue_u0(b, iv))
            })?;
            let s2 = b.ilam("o", |b, o| {
                let iv = b.get(i_o);
                let ov = b.var(o);
                let wv = w(b, iv, ov);
                let t = tf(b, iv, ov)?;
                Ok(b.app(wv, t))
            })?;
            let (lav, bav, psiv, iv) = (b.get(la_o), b.get(ba_o), b.get(psi_o), b.get(i_o));
            let lai = b.app(lav, iv);
            let bai = b.app(bav, iv);
            let fp = forallphi(b);
            combine_sys(b, lai, bai, &[(psiv, s1), (fp, s2)])
        })?;
        let base = unglue_u0(b, iz);
        let fp = forallphi(b);
        let ext = b.imax(psi, fp)?;
        gcomp(b, k, la, ba, ext, sys, base)?
    };
    let a1_o = b.open(a1);

    // `fiberT o`, `pe o`, `t1'alpha o`, at whatever depth `o` lives.
    let fiber_t = |b: &mut Build<'_, '_>, o: TermId| -> TCM<TermId> {
        let (lbv, lav, btv, bav, a1v) =
            (b.get(lb_o), b.get(la_o), b.get(bt_o), b.get(ba_o), b.get(a1_o));
        let lb1 = b.app(lbv, io);
        let la1 = b.app(lav, io);
        let bt1 = b.app(btv, io);
        let bt1o = b.iapp(bt1, o);
        let ba1 = b.app(bav, io);
        let w1 = w(b, io, o);
        fiber(b, kit, lb1, la1, bt1o, ba1, w1, a1v)
    };
    let max1 = |b: &mut Build<'_, '_>| -> TCM<TermId> {
        let (lav, lbv) = (b.get(la_o), b.get(lb_o));
        let la1 = b.app(lav, io);
        let lb1 = b.app(lbv, io);
        level_max(b, la1, lb1)
    };
    let pe = |b: &mut Build<'_, '_>, o: TermId| -> TCM<TermId> {
        let s1 = b.ilam("o", |b, _| {
            let a1v_o = a1_o;
            let k_a1 = b.lam("_", |b, _| Ok(b.get(a1v_o)))?;
            let u0v = b.get(u0_o);
            Ok(sig_con(b, kit, u0v, k_a1))
        })?;
        let s2 = b.ilam("o", |b, o2| {
            let ov = b.var(o2);
            let t1 = tf(b, io, ov)?;
            let k_a1 = b.lam("_", |b, _| Ok(b.get(a1_o)))?;
            Ok(sig_con(b, kit, t1, k_a1))
        })?;
        let m = max1(b)?;
        let ft = fiber_t(b, o)?;
        let psiv = b.get(psi_o);
        let fp = forallphi(b);
        combine_sys(b, m, ft, &[(psiv, s1), (fp, s2)])
    };
    let t1alpha = |b: &mut Build<'_, '_>, o: TermId| -> TCM<TermId> {
        let m = max1(b)?;
        let ft = fiber_t(b, o)?;
        let psiv = b.get(psi_o);
        let fp = forallphi(b);
        let ext = b.imax(psiv, fp)?;
        let peo = pe(b, o)?;
        let (lbv, lav, btv, bav, ev, a1v) = (
            b.get(lb_o),
            b.get(la_o),
            b.get(bt_o),
            b.get(ba_o),
            b.get(e_o),
            b.get(a1_o),
        );
        let lb1 = b.app(lbv, io);
        let la1 = b.app(lav, io);
        let bt1 = b.app(btv, io);
        let bt1o = b.iapp(bt1, o);
        let ba1 = b.app(bav, io);
        let e1 = b.app(ev, io);
        let e1o = b.iapp(e1, o);
        let p = b.happ(teproof, lb1);
        let p = b.happ(p, la1);
        let p = b.app(p, bt1o);
        let p = b.app(p, ba1);
        let p = b.app(p, e1o);
        let p = b.app(p, a1v);
        let p = b.app(p, ext);
        let p = b.app(p, peo);
        let t = b.happ(touts, m);
        let t = b.happ(t, ft);
        let t = b.happ(t, ext);
        let t = b.happ(t, peo);
        Ok(b.app(t, p))
    };

    match tpos {
        TermPosition::Head => {
            let t = t1alpha(b, one)?;
            Ok(proj(b, t, kit.fst))
        }
        TermPosition::Eliminated => {
            // `a1' = hcomp {la i1} {bA i1} {phi i1 ∨ psi} (λ j → …) a1`
            let sys = b.lam("j", |b, j| {
                let j_o = {
                    let jv = b.var(j);
                    b.open(jv)
                };
                let s1 = b.ilam("o", |b, o| {
                    let ov = b.var(o);
                    let ta = t1alpha(b, ov)?;
                    let alpha = proj(b, ta, kit.snd);
                    let t1p = proj(b, ta, kit.fst);
                    let w1 = w(b, io, ov);
                    let x = b.app(w1, t1p);
                    let a1v = b.get(a1_o);
                    let jv = b.get(j_o);
                    let nj = b.ineg(jv)?;
                    Ok(b.papp(alpha, x, a1v, nj))
                })?;
                let s2 = b.ilam("o", |b, _| Ok(b.get(a1_o)))?;
                let (lav, bav, phiv, psiv) =
                    (b.get(la_o), b.get(ba_o), b.get(phi_o), b.get(psi_o));
                let la1 = b.app(lav, io);
                let ba1 = b.app(bav, io);
                let phi1 = b.app(phiv, io);
                combine_sys(b, la1, ba1, &[(phi1, s1), (psiv, s2)])
            })?;
            let la1 = b.app(la, io);
            let ba1 = b.app(ba, io);
            let phi1 = b.app(phi, io);
            let ext = b.imax(phi1, psi)?;
            let t = b.happ(k.hcomp, la1);
            let t = b.happ(t, ba1);
            let t = b.happ(t, ext);
            let t = b.app(t, sys);
            Ok(b.app(t, a1))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* doHCompUKanOp                                                              */
/* -------------------------------------------------------------------------- */

/// `doHCompUKanOp cmd (la, phi, bT, bA) tpos`, the `Glue` algorithm with
/// transport as the equivalence (`HCompU.hs:43`).
pub(crate) fn do_hcomp_u_kan_op(
    tc: &mut Tc<'_>,
    cmd: Cmd,
    psi: TermId,
    u: Option<TermId>,
    u0: TermId,
    data: [TermId; 4],
    tpos: TermPosition,
) -> TCM<Option<TermId>> {
    let k = consts(tc)?;
    let tunglue = get_primitive_term_(tc, PrimitiveId::Prim_unglueU)?;
    let tsubin = get_builtin_(tc.st, BuiltinId::BuiltinSubIn)?;
    let tlsuc = get_builtin_(tc.st, BuiltinId::BuiltinLevelSuc)?;
    match cmd {
        Cmd::HComp => {
            let Some(u) = u else {
                return crate::monad::base::impossible();
            };
            let [la, phi, bt, ba] = data;
            if head_stop(tc, tpos, phi)? {
                return Ok(None);
            }
            let mut b = Build::new(tc);
            let names = [la, phi, bt, ba, psi, u, u0].map(|t| b.open(t));
            let [la_o, phi_o, bt_o, ba_o, psi_o, u_o, u0_o] = names;
            // `tf i o = hfill la (bT <@> pure io <..> o) psi u u0 i`
            let tf = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TCM<TermId> {
                let (lav, btv, psiv, uv, u0v) =
                    (b.get(la_o), b.get(bt_o), b.get(psi_o), b.get(u_o), b.get(u0_o));
                let bt1 = b.app(btv, k.io);
                let bt1o = b.iapp(bt1, o);
                hfill(b, &k, lav, bt1o, psiv, uv, u0v, i)
            };
            // `unglue g = tunglue <#> la <#> phi <#> bT <#> bAS <@> g`
            let unglue = |b: &mut Build<'_, '_>, g: TermId| -> TermId {
                let (lav, phiv, btv, bav) = (b.get(la_o), b.get(phi_o), b.get(bt_o), b.get(ba_o));
                let ls = b.app(tlsuc, lav);
                let st = b.tm_sort(lav);
                let set_la = b.tc.st.terms.sort_term(Tier::Scratch, st);
                let bas = b.happ(tsubin, ls);
                let bas = b.happ(bas, set_la);
                let bas = b.happ(bas, phiv);
                let bas = b.app(bas, bav);
                let t = b.happ(tunglue, lav);
                let t = b.happ(t, phiv);
                let t = b.happ(t, btv);
                let t = b.happ(t, bas);
                b.app(t, g)
            };
            match tpos {
                TermPosition::Head => Ok(Some(tf(&mut b, k.io, k.one)?)),
                TermPosition::Eliminated => {
                    let sys = b.lam("i", |b, i| {
                        let i_o = {
                            let iv = b.var(i);
                            b.open(iv)
                        };
                        let s1 = b.ilam("o", |b, o| {
                            let (uv, iv) = (b.get(u_o), b.get(i_o));
                            let ov = b.var(o);
                            let t = b.app(uv, iv);
                            let t = b.iapp(t, ov);
                            Ok(unglue(b, t))
                        })?;
                        let s2 = b.ilam("o", |b, o| {
                            let ov = b.var(o);
                            let o_o = b.open(ov);
                            let iv = b.get(i_o);
                            let fill = tf(b, iv, ov)?;
                            // `transp la (\i -> bT <@> (ineg i) <..> o) (tf i o)`
                            let lav = b.get(la_o);
                            let la_o2 = b.open(lav);
                            let lf = b.lam("i", |b, _| Ok(b.get(la_o2)))?;
                            let af = b.lam("i", |b, i2| {
                                let btv = b.get(bt_o);
                                let iv2 = b.var(i2);
                                let ni = b.ineg(iv2)?;
                                let t = b.app(btv, ni);
                                let ov = b.get(o_o);
                                Ok(b.iapp(t, ov))
                            })?;
                            let t = b.happ(k.trans, lf);
                            let t = b.app(t, af);
                            let t = b.app(t, k.iz);
                            Ok(b.app(t, fill))
                        })?;
                        let (lav, bav, psiv, phiv) =
                            (b.get(la_o), b.get(ba_o), b.get(psi_o), b.get(phi_o));
                        combine_sys(b, lav, bav, &[(psiv, s1), (phiv, s2)])
                    })?;
                    let base = unglue(&mut b, u0);
                    let ext = b.imax(psi, phi)?;
                    let t = b.happ(k.hcomp, la);
                    let t = b.happ(t, ba);
                    let t = b.happ(t, ext);
                    let t = b.app(t, sys);
                    Ok(Some(b.app(t, base)))
                }
            }
        }
        Cmd::Transp => {
            let [la, phi, bt, ba] = data.map(|t| lami(tc, t));
            let phi1 = {
                let mut b = Build::new(tc);
                b.app(phi, k.io)
            };
            if head_stop(tc, tpos, phi1)? {
                return Ok(None);
            }
            let Some(kit) = crate::primitive::build::get_sigma_kit(tc)? else {
                return crate::monad::base::impossible();
            };
            let tforall = get_primitive_term_(tc, PrimitiveId::PrimFaceForall)?;
            let ttproof = get_builtin_(tc.st, BuiltinId::BuiltinTranspProof)?;
            let mut b = Build::new(tc);
            hcompu_transp(
                &mut b, &k, &kit, tunglue, tsubin, tlsuc, tforall, ttproof, psi, u0, la, phi, bt,
                ba, tpos,
            )
            .map(Some)
        }
    }
}

/// `transp la bA a0 = transp <#> lam "i" (const la) <@> lam "i" bA <@> iz <@> a0`,
/// `bA` given as a builder of the family body at the new binder.
fn transp_const_level<F>(
    b: &mut Build<'_, '_>,
    k: &K,
    la: TermId,
    ba: F,
    a0: Option<TermId>,
) -> TCM<TermId>
where
    F: FnOnce(&mut Build<'_, '_>, u32) -> TCM<TermId>,
{
    let la_o = b.open(la);
    let lf = b.lam("i", |b, _| Ok(b.get(la_o)))?;
    let af = b.lam("i", ba)?;
    let t = b.happ(k.trans, lf);
    let t = b.app(t, af);
    let t = b.app(t, k.iz);
    Ok(match a0 {
        Some(a) => b.app(t, a),
        None => t,
    })
}

#[allow(clippy::too_many_arguments)]
fn hcompu_transp(
    b: &mut Build<'_, '_>,
    k: &K,
    kit: &crate::primitive::build::SigmaKit,
    tunglue: TermId,
    tsubin: TermId,
    tlsuc: TermId,
    tforall: TermId,
    ttproof: TermId,
    psi: TermId,
    u0: TermId,
    la: TermId,
    phi: TermId,
    bt: TermId,
    ba: TermId,
    tpos: TermPosition,
) -> TCM<TermId> {
    let names = [psi, u0, la, phi, bt, ba].map(|t| b.open(t));
    let [psi_o, u0_o, la_o, phi_o, bt_o, ba_o] = names;
    let (io, iz, one) = (k.io, k.iz, k.one);

    // `bAS i` and `unglue_u0 i`.
    let unglue_u0 = |b: &mut Build<'_, '_>, i: TermId| -> TermId {
        let (lav, phiv, btv, bav, u0v) =
            (b.get(la_o), b.get(phi_o), b.get(bt_o), b.get(ba_o), b.get(u0_o));
        let lai = b.app(lav, i);
        let phii = b.app(phiv, i);
        let bti = b.app(btv, i);
        let bai = b.app(bav, i);
        let ls = b.app(tlsuc, lai);
        let st = b.tm_sort(lai);
        let set_la = b.tc.st.terms.sort_term(Tier::Scratch, st);
        let bas = b.happ(tsubin, ls);
        let bas = b.happ(bas, set_la);
        let bas = b.happ(bas, phii);
        let bas = b.app(bas, bai);
        let t = b.happ(tunglue, lai);
        let t = b.happ(t, phii);
        let t = b.happ(t, bti);
        let t = b.happ(t, bas);
        b.app(t, u0v)
    };
    // `tf i o = transpFill la (lam "i" $ \ i -> bT <@> i <@> pure io <..> o) psi u0 i`
    let tf = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TCM<TermId> {
        let o_o = b.open(o);
        let fam = b.lam("i", |b, i2| {
            let btv = b.get(bt_o);
            let iv = b.var(i2);
            let t = b.app(btv, iv);
            let t = b.app(t, io);
            let ov = b.get(o_o);
            Ok(b.iapp(t, ov))
        })?;
        let (lav, psiv, u0v) = (b.get(la_o), b.get(psi_o), b.get(u0_o));
        transp_fill(b, k, true, lav, fam, psiv, u0v, i)
    };
    // `transp (la <@> i) (\j -> bT <@> i <@> ineg j <..> o)`, optionally applied.
    let tr_bt = |b: &mut Build<'_, '_>, i: TermId, o: TermId, a0: Option<TermId>| -> TCM<TermId> {
        let (i_o, o_o) = (b.open(i), b.open(o));
        let lav = b.get(la_o);
        let lai = b.app(lav, i);
        transp_const_level(
            b,
            k,
            lai,
            |b, j| {
                let btv = b.get(bt_o);
                let iv = b.get(i_o);
                let jv = b.var(j);
                let nj = b.ineg(jv)?;
                let t = b.app(btv, iv);
                let t = b.app(t, nj);
                let ov = b.get(o_o);
                Ok(b.iapp(t, ov))
            },
            a0,
        )
    };
    let forallphi = |b: &mut Build<'_, '_>| -> TermId {
        let p = b.get(phi_o);
        b.app(tforall, p)
    };

    let a1 = {
        let sys = b.lam("i", |b, i| {
            let i_o = {
                let iv = b.var(i);
                b.open(iv)
            };
            let s1 = b.ilam("o", |b, _| {
                let iv = b.get(i_o);
                Ok(unglue_u0(b, iv))
            })?;
            let s2 = b.ilam("o", |b, o| {
                let iv = b.get(i_o);
                let ov = b.var(o);
                let fill = tf(b, iv, ov)?;
                tr_bt(b, iv, ov, Some(fill))
            })?;
            let (lav, bav, psiv, iv) = (b.get(la_o), b.get(ba_o), b.get(psi_o), b.get(i_o));
            let lai = b.app(lav, iv);
            let bai = b.app(bav, iv);
            let fp = forallphi(b);
            combine_sys(b, lai, bai, &[(psiv, s1), (fp, s2)])
        })?;
        let base = unglue_u0(b, iz);
        let fp = forallphi(b);
        let ext = b.imax(psi, fp)?;
        gcomp(b, k, la, ba, ext, sys, base)?
    };
    let a1_o = b.open(a1);

    // `w i o = lam "x" $ transp (la <@> i) (\j -> bT <@> i <@> ineg j <..> o)`
    let w = |b: &mut Build<'_, '_>, i: TermId, o: TermId| -> TCM<TermId> {
        let (i_o, o_o) = (b.open(i), b.open(o));
        b.lam("x", |b, x| {
            let (iv, ov) = (b.get(i_o), b.get(o_o));
            let xv = b.var(x);
            tr_bt(b, iv, ov, Some(xv))
        })
    };
    // `pt o = combineSys (la <@> pure io) (bT <@> pure io <@> pure io <..> o)
    //           [ (psi, ilam "o" $ \_ -> u0), (forallphi, ilam "o" $ \o -> t1 o) ]`
    let pt = |b: &mut Build<'_, '_>, o: TermId| -> TCM<TermId> {
        let s1 = b.ilam("o", |b, _| Ok(b.get(u0_o)))?;
        let s2 = b.ilam("o", |b, o2| {
            let ov = b.var(o2);
            tf(b, io, ov)
        })?;
        let (lav, btv, psiv) = (b.get(la_o), b.get(bt_o), b.get(psi_o));
        let la1 = b.app(lav, io);
        let ty = b.app(btv, io);
        let ty = b.app(ty, io);
        let ty = b.iapp(ty, o);
        let fp = forallphi(b);
        combine_sys(b, la1, ty, &[(psiv, s1), (fp, s2)])
    };
    // `t1'alpha o = tTranspProof <#> (la <@> pure io)
    //     <@> lam "i" (\i -> bT <@> pure io <@> ineg i <..> o)
    //     <@> imax psi forallphi <@> pt o
    //     <@> (tSubIn <#> (la <@> pure io) <#> (bA <@> pure io) <#> imax psi forallphi <@> a1)`
    let t1alpha = |b: &mut Build<'_, '_>, o: TermId| -> TCM<TermId> {
        let o_o = b.open(o);
        let fam = b.lam("i", |b, i| {
            let btv = b.get(bt_o);
            let t = b.app(btv, io);
            let iv = b.var(i);
            let ni = b.ineg(iv)?;
            let t = b.app(t, ni);
            let ov = b.get(o_o);
            Ok(b.iapp(t, ov))
        })?;
        let psiv = b.get(psi_o);
        let fp = forallphi(b);
        let ext = b.imax(psiv, fp)?;
        let pto = pt(b, o)?;
        let (lav, bav, a1v) = (b.get(la_o), b.get(ba_o), b.get(a1_o));
        let la1 = b.app(lav, io);
        let ba1 = b.app(bav, io);
        let si = b.happ(tsubin, la1);
        let si = b.happ(si, ba1);
        let si = b.happ(si, ext);
        let si = b.app(si, a1v);
        let t = b.happ(ttproof, la1);
        let t = b.app(t, fam);
        let t = b.app(t, ext);
        let t = b.app(t, pto);
        Ok(b.app(t, si))
    };

    match tpos {
        TermPosition::Head => {
            let t = t1alpha(b, one)?;
            Ok(proj(b, t, kit.fst))
        }
        TermPosition::Eliminated => {
            let sys = b.lam("j", |b, j| {
                let j_o = {
                    let jv = b.var(j);
                    b.open(jv)
                };
                let s1 = b.ilam("o", |b, o| {
                    let ov = b.var(o);
                    let ta = t1alpha(b, ov)?;
                    let alpha = proj(b, ta, kit.snd);
                    let t1p = proj(b, ta, kit.fst);
                    let w1 = w(b, io, ov)?;
                    let x = b.app(w1, t1p);
                    let a1v = b.get(a1_o);
                    let jv = b.get(j_o);
                    let nj = b.ineg(jv)?;
                    Ok(b.papp(alpha, x, a1v, nj))
                })?;
                let s2 = b.ilam("o", |b, _| Ok(b.get(a1_o)))?;
                let (lav, bav, phiv, psiv) =
                    (b.get(la_o), b.get(ba_o), b.get(phi_o), b.get(psi_o));
                let la1 = b.app(lav, io);
                let ba1 = b.app(bav, io);
                let phi1 = b.app(phiv, io);
                combine_sys(b, la1, ba1, &[(phi1, s1), (psiv, s2)])
            })?;
            let la1 = b.app(la, io);
            let ba1 = b.app(ba, io);
            let phi1 = b.app(phi, io);
            let ext = b.imax(phi1, psi)?;
            let t = b.happ(k.hcomp, la1);
            let t = b.happ(t, ba1);
            let t = b.happ(t, ext);
            let t = b.app(t, sys);
            Ok(b.app(t, a1))
        }
    }
}

/* -------------------------------------------------------------------------- */
/* prim^unglue / prim^unglueU of a Kan operation                              */
/* -------------------------------------------------------------------------- */

/// `prim^unglue`'s cases 2 and 3 (`Glue.hs`) and `prim^unglueU`'s
/// "Transport"/"Compose" cases (`HCompU.hs`): `b` is the whnf of the glued
/// argument.  `Some v` is `redReturn v`; `None` is the `fallback`, i.e. stuck.
///
/// ```haskell
/// Def q [Apply l, Apply bA, Apply r, Apply u0] | Just q == mtransp -> do
///   sbA <- reduceB' bA
///   case unArg $ ignoreBlocking sbA of
///     Lam _ t -> do
///       st <- reduceB' (absBody t)
///       case ignoreBlocking st of
///         Def g es | Just [la', lb', bA', phi', bT', e'] <- allApplyElims es, Just g == mGlue ->
///           redReturn . fromMaybe __IMPOSSIBLE__ =<<
///             doGlueKanOp (TranspOp (notBlocked r) u0) (IsFam (la',lb',bA',phi',bT',e')) Eliminated
///         _ -> fallback (st *> sbA)
///     _ -> fallback sbA
/// Def q [Apply l,Apply bA,Apply r,Apply u,Apply u0] | Just q == mhcomp -> do
///   sbA <- reduceB' bA
///   case unArg $ ignoreBlocking sbA of
///     Def g es | Just [la', lb', bA', phi', bT', e'] <- allApplyElims es, Just g == mGlue ->
///       redReturn . fromMaybe __IMPOSSIBLE__ =<<
///         doGlueKanOp (HCompOp (notBlocked r) u u0) (IsNot (la',lb',bA',phi',bT',e')) Eliminated
///     _ -> fallback sbA
/// ```
///
/// and the same for `unglueU` with `Def h [la,_,phi,bT,bA]` at `hcomp` and
/// `doHCompUKanOp`.  The fallback's reduced arguments are not threaded back
/// (the stuck term keeps the unreduced ones), which changes only the shape of
/// a stuck term.
pub(crate) fn unglue_kan(tc: &mut Tc<'_>, glue_u: bool, b: TermId) -> TCM<Option<TermId>> {
    use crate::syntax_internal::Term;
    let crate::syntax_internal::Term::Def(q, _) = tc.st.terms.view(b) else {
        return Ok(None);
    };
    let es: Vec<Elim> = tc.st.terms.spine(b).to_vec();
    let transp = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimTrans);
    let hcomp = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimHComp);
    let glue = crate::monad::builtin::get_primitive_name(tc.st, PrimitiveId::PrimGlue);
    let apps = |es: &[Elim]| -> Option<Vec<TermId>> {
        es.iter()
            .map(|e| match e {
                Elim::Apply(_, t) => Some(*t),
                _ => None,
            })
            .collect()
    };
    // The type former the Kan operation is at: `Glue` with six arguments,
    // or `hcomp {Type}` with five (`[la,_,phi,bT,bA]`).
    let former = |tc: &mut Tc<'_>, t: TermId| -> Option<Vec<TermId>> {
        let Term::Def(g, _) = tc.st.terms.view(t) else {
            return None;
        };
        let es = tc.st.terms.spine(t).to_vec();
        let xs = apps(&es)?;
        if !glue_u && Some(g) == glue && xs.len() == 6 {
            Some(xs)
        } else if glue_u && Some(g) == hcomp && xs.len() == 5 {
            Some(vec![xs[0], xs[2], xs[3], xs[4]])
        } else {
            None
        }
    };
    let run = |tc: &mut Tc<'_>, cmd: Cmd, r: TermId, u: Option<TermId>, u0: TermId, xs: Vec<TermId>| -> TCM<Option<TermId>> {
        let v = if glue_u {
            let d = [xs[0], xs[1], xs[2], xs[3]];
            do_hcomp_u_kan_op(tc, cmd, r, u, u0, d, TermPosition::Eliminated)?
        } else {
            let d = [xs[0], xs[1], xs[2], xs[3], xs[4], xs[5]];
            do_glue_kan_op(tc, cmd, r, u, u0, d, TermPosition::Eliminated)?
        };
        // `fromMaybe __IMPOSSIBLE__`: `Eliminated` never stops at the head.
        match v {
            Some(v) => Ok(Some(v)),
            None => crate::monad::base::impossible(),
        }
    };
    let Some(xs) = apps(&es) else {
        return Ok(None);
    };
    if Some(q) == transp && xs.len() == 4 {
        let (ba, r, u0) = (xs[1], xs[2], xs[3]);
        let sba = kan_whnf(tc, ba)?.ignore();
        let Term::Lam(_, body) = tc.st.terms.view(sba) else {
            return Ok(None);
        };
        let body = match body.kind {
            crate::syntax_internal::AbsKind::Abs => body.body,
            crate::syntax_internal::AbsKind::NoAbs => {
                crate::substitute::raise(&mut tc.st.terms, Tier::Scratch, 1, body.body)
            }
        };
        let st = kan_whnf(tc, body)?.ignore();
        return match former(tc, st) {
            Some(xs) => run(tc, Cmd::Transp, r, None, u0, xs),
            None => Ok(None),
        };
    }
    if Some(q) == hcomp && xs.len() == 5 {
        let (ba, r, u, u0) = (xs[1], xs[2], xs[3], xs[4]);
        let sba = kan_whnf(tc, ba)?.ignore();
        return match former(tc, sba) {
            Some(xs) => run(tc, Cmd::HComp, r, Some(u), u0, xs),
            None => Ok(None),
        };
    }
    Ok(None)
}

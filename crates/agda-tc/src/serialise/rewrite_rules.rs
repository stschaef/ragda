//! The `REWRITE_RULES` section: `sigRewriteRules` of the module's own
//! signature (`instance EmbPrj GlobalRewriteRule`,
//! `Serialise/Instances/Internal.hs`).
//!
//! One record per rule, in the order the module added them:
//!
//! ```text
//! name:qname  head:qname  tel  ty  rhs:term  top:uvar  pats
//! pats  = uvar n, n × elim
//! elim  = uvar (arginfo + 1) pat   -- Apply
//!       | 0 origin:u8 f:qname       -- Proj
//! pat   = 0 sing i bvs        -- PVar, bvs = uvar m, m × (arginfo, uvar j)
//!       | 1 arginfo sym pat   -- PLam
//!       | 2 i pats            -- PBoundVar
//!       | 3 f:qname pats      -- PDef
//!       | 4 term              -- PTerm
//!       | 5 arginfo sym ptype ptype  -- PPi (codomain under one more binder)
//!       | 6 psort             -- PSort
//! ptype = psort pat
//! psort = 0 univ pat | 1 univ uvar | 2 SizeUniv | 3 LockUniv | 4 LevelUniv | 5 IntervalUniv
//! sing  = 0 Never | 1 Maybe | 2 Always
//! ```
//!
//! Patterns are at most `rewriting::MAX_PATTERN_DEPTH` deep by
//! construction, and the decoder enforces the same bound, so the recursion
//! here is bounded.
//!
//! On import the rules are replayed through `rewriting::register_rule`,
//! which also redoes `updateDefsForRewrites` and `setMatchableSymbols'` on
//! the definitions they touch (`importSignature`'s `fixupDefs`,
//! `Interaction/Imports.hs:430`): a rule may live in another module than the
//! head it makes non-injective.

use super::bytes::{Reader, Writer};
use super::defs::{Dec, Enc};
use super::graph::Ref;
use super::{Error, Result};
use crate::monad::state::{DefSing, NLPSort, NLPType, NLPat, PElim, RewriteRule};
use crate::syntax_internal::{ArgInfoId, Persistent};

/// The decoder's nesting bound; the same as the builder's.
const MAX_DEPTH: u32 = 32;

/// Every `PTerm` of `pats` as a graph root.
pub(super) fn push_pat_roots(out: &mut Vec<Ref>, pats: &[PElim<NLPat>]) {
    let mut stack: Vec<&NLPat> = pats.iter().flat_map(|e| e.pats()).collect();
    while let Some(p) = stack.pop() {
        match p {
            NLPat::Var { .. } => {}
            NLPat::Lam { body, .. } => stack.push(body),
            NLPat::BoundVar { args, .. } | NLPat::Def { args, .. } => {
                stack.extend(args.iter().flat_map(|e| e.pats()))
            }
            NLPat::Term(t) => out.push(Ref::Term(t.get())),
            NLPat::Pi { dom, cod, .. } => {
                for t in [dom, cod] {
                    stack.extend(t.sort.level());
                    stack.push(&t.el);
                }
            }
            NLPat::Sort(s) => stack.extend(s.level()),
        }
    }
}

fn sing_code(s: DefSing) -> u8 {
    match s {
        DefSing::Never => 0,
        DefSing::Maybe => 1,
        DefSing::Always => 2,
    }
}

fn sing_of(c: u8) -> Result<DefSing> {
    Ok(match c {
        0 => DefSing::Never,
        1 => DefSing::Maybe,
        2 => DefSing::Always,
        _ => return Err(Error::Unsupported { what: "a DefSing code" }),
    })
}

pub(super) fn encode(e: &mut Enc<'_>, rules: &[RewriteRule]) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.uvar(rules.len() as u64);
    for r in rules {
        let n = e.qname_ix(r.name);
        w.uvar(u64::from(n));
        let h = e.qname_ix(r.head);
        w.uvar(u64::from(h));
        e.tele_pub(&mut w, &r.tel)?;
        e.ty(&mut w, r.ty.get())?;
        let rhs = e.term_ix(r.rhs.get())?;
        w.uvar(u64::from(rhs));
        // `grTopModule`: the module that added the rule (#4343).
        w.uvar(r.top.0);
        pats(e, &mut w, &r.pats)?;
    }
    Ok(w.into_vec())
}

fn pats(e: &mut Enc<'_>, w: &mut Writer, ps: &[PElim<NLPat>]) -> Result<()> {
    w.uvar(ps.len() as u64);
    for el in ps {
        match el {
            // `Apply`: its arginfo index + 2.
            PElim::Apply(info, p) => {
                let i = e.g.arg_infos.intern(*info);
                w.uvar(u64::from(i) + 2);
                pat(e, w, p)?;
            }
            // `IApply x y r`: 1, then the three patterns.
            PElim::IApply(x, y, r) => {
                w.uvar(1);
                pat(e, w, x)?;
                pat(e, w, y)?;
                pat(e, w, r)?;
            }
            // `Proj o f`: 0, the origin, the projection.
            PElim::Proj(o, f) => {
                w.uvar(0);
                w.u8(super::tables::proj_origin_code(*o));
                let q = e.qname_ix(*f);
                w.uvar(u64::from(q));
            }
        }
    }
    Ok(())
}

fn pat(e: &mut Enc<'_>, w: &mut Writer, p: &NLPat) -> Result<()> {
    match p {
        NLPat::Var { sing, i, bvs } => {
            w.u8(0);
            w.u8(sing_code(*sing));
            w.uvar(u64::from(*i));
            w.uvar(bvs.len() as u64);
            for (info, j) in bvs.iter() {
                let a = e.g.arg_infos.intern(*info);
                w.uvar(u64::from(a));
                w.uvar(u64::from(*j));
            }
        }
        NLPat::Lam { info, name, body } => {
            w.u8(1);
            let a = e.g.arg_infos.intern(*info);
            w.uvar(u64::from(a));
            let s = e.sym_ix(*name);
            w.uvar(u64::from(s));
            pat(e, w, body)?;
        }
        NLPat::BoundVar { i, args } => {
            w.u8(2);
            w.uvar(u64::from(*i));
            pats(e, w, args)?;
        }
        NLPat::Def { f, args } => {
            w.u8(3);
            let q = e.qname_ix(*f);
            w.uvar(u64::from(q));
            pats(e, w, args)?;
        }
        NLPat::Term(t) => {
            w.u8(4);
            let x = e.term_ix(t.get())?;
            w.uvar(u64::from(x));
        }
        NLPat::Pi { info, name, dom, cod } => {
            w.u8(5);
            let a = e.g.arg_infos.intern(*info);
            w.uvar(u64::from(a));
            let s = e.sym_ix(*name);
            w.uvar(u64::from(s));
            ptype(e, w, dom)?;
            ptype(e, w, cod)?;
        }
        NLPat::Sort(s) => {
            w.u8(6);
            psort(e, w, s)?;
        }
    }
    Ok(())
}

fn ptype(e: &mut Enc<'_>, w: &mut Writer, t: &NLPType<NLPat>) -> Result<()> {
    psort(e, w, &t.sort)?;
    pat(e, w, &t.el)
}

fn psort(e: &mut Enc<'_>, w: &mut Writer, s: &NLPSort<NLPat>) -> Result<()> {
    match s {
        NLPSort::Univ(u, l) => {
            w.u8(0);
            w.u8(super::tables::univ_code(*u));
            pat(e, w, l)?;
        }
        NLPSort::Inf(u, n) => {
            w.u8(1);
            w.u8(super::tables::univ_code(*u));
            w.uvar(u64::from(*n));
        }
        NLPSort::SizeUniv => w.u8(2),
        NLPSort::LockUniv => w.u8(3),
        NLPSort::LevelUniv => w.u8(4),
        NLPSort::IntervalUniv => w.u8(5),
    }
    Ok(())
}

fn dec_ptype(dec: &Dec<'_>, arg_infos: &[ArgInfoId], r: &mut Reader<'_>, depth: u32) -> Result<NLPType<NLPat>> {
    let sort = dec_psort(dec, arg_infos, r, depth + 1)?;
    let el = dec_pat(dec, arg_infos, r, depth + 1)?;
    Ok(NLPType { sort, el })
}

fn dec_psort(dec: &Dec<'_>, arg_infos: &[ArgInfoId], r: &mut Reader<'_>, depth: u32) -> Result<NLPSort<NLPat>> {
    if depth > MAX_DEPTH {
        return Err(Error::Unsupported { what: "a rewrite rule pattern nested too deeply" });
    }
    Ok(match r.u8()? {
        0 => {
            let u = super::tables::univ_of(r.u8()?)?;
            NLPSort::Univ(u, Box::new(dec_pat(dec, arg_infos, r, depth + 1)?))
        }
        1 => {
            let u = super::tables::univ_of(r.u8()?)?;
            NLPSort::Inf(u, r.uvar32()?)
        }
        2 => NLPSort::SizeUniv,
        3 => NLPSort::LockUniv,
        4 => NLPSort::LevelUniv,
        5 => NLPSort::IntervalUniv,
        _ => return Err(Error::Unsupported { what: "a rewrite rule sort pattern code" }),
    })
}

pub(super) fn decode(dec: &Dec<'_>, arg_infos: &[ArgInfoId], body: &[u8]) -> Result<Vec<RewriteRule>> {
    let mut r = Reader::new(body, "REWRITE_RULES");
    let n = r.seq_len()?;
    let mut out = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let name = dec.qname_at(r.uvar32()?)?;
        let head = dec.qname_at(r.uvar32()?)?;
        let tel = dec.tele_pub(&mut r)?;
        let ty = dec.ty_at(&mut r)?;
        let rhs = dec.term_at(r.uvar32()?)?;
        let top = agda_syntax::top_level_module_name::ModuleNameHash(r.uvar()?);
        let ps = dec_pats(dec, arg_infos, &mut r, 0)?;
        out.push(RewriteRule {
            name,
            tel,
            head,
            pats: ps.into_boxed_slice(),
            rhs: Persistent::assume(rhs),
            ty: Persistent::assume_ty(ty),
            top,
            range: agda_syntax::position::Range::None,
        });
    }
    r.finish()?;
    Ok(out)
}

fn arg_info_at(arg_infos: &[ArgInfoId], i: u32) -> Result<ArgInfoId> {
    arg_infos
        .get(i as usize)
        .copied()
        .ok_or(Error::BadIndex { what: "arginfo", i })
}

fn dec_pats(
    dec: &Dec<'_>,
    arg_infos: &[ArgInfoId],
    r: &mut Reader<'_>,
    depth: u32,
) -> Result<Vec<PElim<NLPat>>> {
    if depth > MAX_DEPTH {
        return Err(Error::Unsupported { what: "a rewrite rule pattern nested too deeply" });
    }
    let n = r.seq_len()?;
    let mut out = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        match r.uvar32()? {
            0 => {
                let o = super::tables::proj_origin_of(r.u8()?)?;
                let f = dec.qname_at(r.uvar32()?)?;
                out.push(PElim::Proj(o, f));
            }
            1 => {
                let x = dec_pat(dec, arg_infos, r, depth + 1)?;
                let y = dec_pat(dec, arg_infos, r, depth + 1)?;
                let p = dec_pat(dec, arg_infos, r, depth + 1)?;
                out.push(PElim::IApply(Box::new(x), Box::new(y), Box::new(p)));
            }
            i => {
                let info = arg_info_at(arg_infos, i - 2)?;
                let p = dec_pat(dec, arg_infos, r, depth + 1)?;
                out.push(PElim::Apply(info, p));
            }
        }
    }
    Ok(out)
}

fn dec_pat(dec: &Dec<'_>, arg_infos: &[ArgInfoId], r: &mut Reader<'_>, depth: u32) -> Result<NLPat> {
    if depth > MAX_DEPTH {
        return Err(Error::Unsupported { what: "a rewrite rule pattern nested too deeply" });
    }
    Ok(match r.u8()? {
        0 => {
            let sing = sing_of(r.u8()?)?;
            let i = r.uvar32()?;
            let m = r.seq_len()?;
            let mut bvs = Vec::new();
            bvs.try_reserve(m).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..m {
                let a = arg_info_at(arg_infos, r.uvar32()?)?;
                let j = r.uvar32()?;
                bvs.push((a, j));
            }
            NLPat::Var { sing, i, bvs: bvs.into_boxed_slice() }
        }
        1 => {
            let info = arg_info_at(arg_infos, r.uvar32()?)?;
            let name = dec.sym_at(r.uvar32()?)?;
            let body = dec_pat(dec, arg_infos, r, depth + 1)?;
            NLPat::Lam { info, name, body: Box::new(body) }
        }
        2 => {
            let i = r.uvar32()?;
            let args = dec_pats(dec, arg_infos, r, depth + 1)?;
            NLPat::BoundVar { i, args: args.into_boxed_slice() }
        }
        3 => {
            let f = dec.qname_at(r.uvar32()?)?;
            let args = dec_pats(dec, arg_infos, r, depth + 1)?;
            NLPat::Def { f, args: args.into_boxed_slice() }
        }
        4 => NLPat::Term(Persistent::assume(dec.term_at(r.uvar32()?)?)),
        5 => {
            let info = arg_info_at(arg_infos, r.uvar32()?)?;
            let name = dec.sym_at(r.uvar32()?)?;
            let dom = dec_ptype(dec, arg_infos, r, depth + 1)?;
            let cod = dec_ptype(dec, arg_infos, r, depth + 1)?;
            NLPat::Pi { info, name, dom: Box::new(dom), cod: Box::new(cod) }
        }
        6 => NLPat::Sort(Box::new(dec_psort(dec, arg_infos, r, depth + 1)?)),
        _ => return Err(Error::Unsupported { what: "a rewrite rule pattern code" }),
    })
}

//! The two boxed recursive trees a `Definition` holds: `DeBruijnPattern` and
//! `CompiledClauses`.
//!
//! Everything else in a `Definition` is flat, a `Telescope`, or an arena
//! handle.  These two are not: a pattern nests as deeply as the user's
//! constructor patterns do, and a case tree nests as deeply as the clause
//! compiler split.  Both are therefore **user-sized data**, and both the
//! encoder and the decoder here are iterative.
//!
//! # Why not the obvious recursion
//!
//! The obvious encoder is `fn pat(&mut self, p: &Pattern) { … self.pat(child) }`
//! and it is wrong for the same reason a recursive `Drop` is: the depth is
//! whatever the input says.  `~/agda/test` has nothing pathological, which is
//! precisely why a recursive version would pass every test in this repository
//! and then overflow on somebody's generated code.  So both directions use an
//! explicit stack:
//!
//! * **encode** is a pre-order walk.  Pop a node, write its header and its
//!   child count, push its children in reverse so the first child is next off
//!   the stack.  The bytes come out in pre-order, which is what lets the
//!   decoder be a single forward pass.
//! * **decode** reads that forward pass into a stack of *frames*.  A frame is
//!   a node whose header has been read and whose children have not all
//!   arrived; when the last one does, the node is built and handed to its
//!   parent — in a `loop`, so that completing a chain of parents does not
//!   recurse either.
//!
//! # The shape of the wire format
//!
//! ```text
//! naps    := count:uvar, count * napat            -- pre-order, flattened
//! napat   := arg_info, opt(named_name), pattern
//! pattern := tag:u8, fields..., [nargs:uvar]      -- children follow inline
//!
//! ccs     := count:uvar, count * cc               -- one tree per entry
//! cc      := tag:u8, header..., [nkids implied]   -- children follow inline
//! ```
//!
//! The child count is written *in the header*, not as a terminator, so a
//! truncated file runs out of bytes rather than out of children and the error
//! is `Truncated` rather than a silently short tree.
//!
//! # Deviations from the Haskell original
//!
//! * **Ranges are dropped**, as everywhere else in this format.  The one place
//!   that shows is a named pattern argument (`f {x = p}`): its `NamedName`
//!   carries a `Range` and comes back with `Range::None`.  That is consistent
//!   with `SHAPE_STRING`'s `ranges=dropped` and it costs nothing here, because
//!   a `NamedName` in a pattern argument is a plain value and not an interned
//!   handle — unlike `Dom::name`, whose `NamedNameId` *is* interned and is
//!   therefore refused in [`graph`](super::graph) rather than round-tripped
//!   approximately.
//! * **`PatternInfo` is interned into the image**, in
//!   [`SectionKind::ARENA_PATTERN_INFOS`](super::section::SectionKind::ARENA_PATTERN_INFOS),
//!   and rebuilt through `Terms::intern_pattern_info`.  That is what makes the
//!   identity property hold: decoding into the arena the image came from
//!   returns the same `PatternInfoId`s, not merely equal ones.

use std::rc::Rc;

use super::bytes::{Reader, Writer};
use super::defs::{Dec, Enc};
use super::tables;
use super::{Error, Result};
use crate::compiled_clause::{CCDone, Case, CompiledClauses, WithArity};
use crate::syntax_internal::{
    ConPatternInfo, DBPatVar, DeBruijnPattern, LitId, NAPs, Pattern, QNameId, TermId,
};
use agda_syntax::common::{ArgName, Named, NamedArg, NamedName};
use agda_syntax::common::{Arg, Ranged, WithOrigin};
use agda_syntax::position::Range;
use agda_utils::Symbol;

/* -------------------------------------------------------------------------- */
/* The depth bound                                                            */
/* -------------------------------------------------------------------------- */

/// How deep a `Pattern` or a `CompiledClauses` may nest.
///
/// # The iterative decoder is not enough on its own
///
/// Everything in this module keeps its own recursion on the heap, so a deep
/// tree does not overflow the stack *while it is being decoded*.  It overflows
/// afterwards, when the decoded value is released: `CompiledClauses` and
/// `Pattern` are boxed recursive types with the compiler's **derived** drop
/// glue, and derived glue recurses.  So does derived `Clone` and derived
/// `PartialEq`, and this repository has already had one stack overflow from
/// exactly that — a derived impl recursing on a structure whose hand-written
/// methods were loops.
///
/// A hand-written iterative `Drop` would be the other fix, and it belongs to
/// whoever owns `compiled_clause.rs` and `syntax_internal.rs`, not here.  What
/// *this* module can do is refuse to produce a value nobody can drop.
///
/// The bound is enforced at **both** ends, and the encode side is the half
/// that is easy to leave out.  Without it, a legitimately deep tree would
/// encode and then fail to decode, breaking the invariant that nothing is
/// written which cannot be read back — which is the invariant every other
/// refusal in this subsystem exists to keep.
///
/// 1024 is far past anything real.  A case tree's depth is the number of
/// splits the clause compiler made, and a pattern's is what the user wrote;
/// the deepest in `~/agda/test` is in the low tens.  It is also far below the
/// ~100k frames an 8 MiB stack would take to overflow, so the margin is in the
/// safe direction on both sides.
pub const MAX_DEPTH: usize = 1024;

fn depth_ok(what: &'static str, depth: usize) -> Result<()> {
    if depth > MAX_DEPTH {
        return Err(Error::TooDeep { what, depth });
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Roots                                                                      */
/* -------------------------------------------------------------------------- */

/// Every arena reference a pattern list holds, pushed onto `out`.
///
/// Iterative for the reason in the module documentation; the recursive version
/// of this function would be the one that overflows first, because it runs on
/// *every* definition rather than only on the ones with a case tree.
pub fn pattern_roots(out: &mut Vec<super::graph::Ref>, ps: &NAPs) -> Result<()> {
    use super::graph::Ref;
    let mut stack: Vec<(usize, &NamedArg<DeBruijnPattern>)> =
        ps.iter().rev().map(|p| (1usize, p)).collect();
    while let Some((d, p)) = stack.pop() {
        // Refused here rather than at encode time proper, because this runs
        // first and a tree too deep to read back must never reach the writer.
        depth_ok("a pattern", d)?;
        match &p.thing.thing {
            Pattern::VarP(_, _) | Pattern::LitP(_, _) | Pattern::ProjP(_, _) => {}
            Pattern::DotP(_, t) => out.push(Ref::Term(*t)),
            Pattern::IApplyP(_, x, y, _) => {
                out.push(Ref::Term(*x));
                out.push(Ref::Term(*y));
            }
            Pattern::ConP(_, ci, args) => {
                if let Some(t) = &ci.ty {
                    out.push(Ref::Sort(t.thing.sort));
                    out.push(Ref::Term(t.thing.term));
                }
                stack.extend(args.iter().rev().map(|a| (d + 1, a)));
            }
            Pattern::DefP(_, _, args) => {
                stack.extend(args.iter().rev().map(|a| (d + 1, a)));
            }
        }
    }
    Ok(())
}

/// Every arena reference a compiled case tree holds.
///
/// Only `CCDone::body` is a term; the rest of the tree is names, literals and
/// arities.  Iterative all the same: a case tree's depth is the number of
/// splits the clause compiler made.
pub fn cc_roots(out: &mut Vec<super::graph::Ref>, cc: &CompiledClauses) -> Result<()> {
    use super::graph::Ref;
    let mut stack: Vec<(usize, &CompiledClauses)> = vec![(1, cc)];
    while let Some((d, c)) = stack.pop() {
        depth_ok("a compiled case tree", d)?;
        match c {
            CompiledClauses::Done(x) => out.push(Ref::Term(x.body)),
            CompiledClauses::Fail(_) => {}
            CompiledClauses::Case(_, case) => {
                for (_, b) in case.con_branches.iter() {
                    stack.push((d + 1, &b.content));
                }
                if let Some(e) = &case.eta_branch {
                    stack.push((d + 1, &e.1.content));
                }
                for (_, b) in case.lit_branches.iter() {
                    stack.push((d + 1, b));
                }
                if let Some(b) = &case.catchall_branch {
                    stack.push((d + 1, b));
                }
            }
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Patterns: encoding                                                         */
/* -------------------------------------------------------------------------- */

const P_VAR: u8 = 0;
const P_DOT: u8 = 1;
const P_CON: u8 = 2;
const P_LIT: u8 = 3;
const P_PROJ: u8 = 4;
const P_IAPPLY: u8 = 5;
const P_DEF: u8 = 6;

/// `naps`: a clause's pattern list, pre-order and flattened.
pub fn enc_naps(e: &mut Enc<'_>, w: &mut Writer, ps: &NAPs) -> Result<()> {
    w.uvar(ps.len() as u64);
    let mut stack: Vec<&NamedArg<DeBruijnPattern>> = ps.iter().rev().collect();
    while let Some(p) = stack.pop() {
        tables::enc_arg_info(w, &p.info);
        enc_opt_named_name(e, w, p.thing.name.as_ref());
        match &p.thing.thing {
            Pattern::VarP(i, v) => {
                w.u8(P_VAR);
                e.pattern_info_ix(w, *i)?;
                enc_db_var(e, w, v);
            }
            Pattern::DotP(i, t) => {
                w.u8(P_DOT);
                e.pattern_info_ix(w, *i)?;
                let x = e.term_ix(*t)?;
                w.uvar(u64::from(x));
            }
            Pattern::LitP(i, l) => {
                w.u8(P_LIT);
                e.pattern_info_ix(w, *i)?;
                let x = e.lit_ix(*l);
                w.uvar(u64::from(x));
            }
            Pattern::ProjP(o, q) => {
                w.u8(P_PROJ);
                w.u8(tables::proj_origin_code(*o));
                let x = e.qname_ix(*q);
                w.uvar(u64::from(x));
            }
            Pattern::IApplyP(i, x, y, v) => {
                w.u8(P_IAPPLY);
                e.pattern_info_ix(w, *i)?;
                let a = e.term_ix(*x)?;
                let b = e.term_ix(*y)?;
                w.uvar(u64::from(a));
                w.uvar(u64::from(b));
                enc_db_var(e, w, v);
            }
            Pattern::ConP(c, ci, args) => {
                w.u8(P_CON);
                let x = e.con_head_ix(*c);
                w.uvar(u64::from(x));
                enc_con_pattern_info(e, w, ci)?;
                w.uvar(args.len() as u64);
                stack.extend(args.iter().rev());
            }
            Pattern::DefP(i, q, args) => {
                w.u8(P_DEF);
                e.pattern_info_ix(w, *i)?;
                let x = e.qname_ix(*q);
                w.uvar(u64::from(x));
                w.uvar(args.len() as u64);
                stack.extend(args.iter().rev());
            }
        }
    }
    Ok(())
}

fn enc_db_var(e: &mut Enc<'_>, w: &mut Writer, v: &DBPatVar) {
    let s = e.sym_ix(v.name);
    w.uvar(u64::from(s));
    w.uvar(u64::from(v.index));
}

fn enc_opt_named_name(e: &mut Enc<'_>, w: &mut Writer, n: Option<&NamedName>) {
    match n {
        None => w.bool(false),
        Some(n) => {
            w.bool(true);
            w.u8(tables::origin_code(n.origin));
            // `n.thing.range` is dropped; see the module documentation.
            let s = e.sym_ix(n.thing.thing);
            w.uvar(u64::from(s));
        }
    }
}

fn enc_con_pattern_info(e: &mut Enc<'_>, w: &mut Writer, ci: &ConPatternInfo) -> Result<()> {
    e.pattern_info_ix(w, ci.info)?;
    w.bool(ci.record);
    w.bool(ci.fall_through);
    w.bool(ci.lazy);
    match &ci.ty {
        None => w.bool(false),
        Some(a) => {
            w.bool(true);
            tables::enc_arg_info(w, &a.info);
            e.ty(w, a.thing)?;
        }
    }
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Patterns: decoding                                                         */
/* -------------------------------------------------------------------------- */

/// A constructor or `DefP` node whose header has been read and whose children
/// have not all arrived.
enum PatHead {
    Con(super::defs::ConHeadRef, Box<ConPatternInfo>),
    Def(crate::syntax_internal::PatternInfoId, QNameId),
}

struct PatFrame {
    info: agda_syntax::common::ArgInfo,
    name: Option<NamedName>,
    head: PatHead,
    want: usize,
    kids: Vec<NamedArg<DeBruijnPattern>>,
}

/// The inverse of [`enc_naps`], in one forward pass.
pub fn dec_naps(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<NAPs> {
    let n = r.seq_len()?;
    let mut out: Vec<NamedArg<DeBruijnPattern>> = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    let mut stack: Vec<PatFrame> = Vec::new();

    // One more `napat` to read while either a frame is still waiting for a
    // child or the top-level list is short.
    while !stack.is_empty() || out.len() < n {
        depth_ok("a pattern", stack.len() + 1)?;
        let info = tables::dec_arg_info(r)?;
        let name = dec_opt_named_name(d, r)?;
        let tag = r.u8()?;
        let (head, want, leaf) = match tag {
            P_VAR => {
                let i = d.pattern_info(r.uvar32()?)?;
                let v = dec_db_var(d, r)?;
                (None, 0, Some(Pattern::VarP(i, v)))
            }
            P_DOT => {
                let i = d.pattern_info(r.uvar32()?)?;
                let t = d.term_at(r.uvar32()?)?;
                (None, 0, Some(Pattern::DotP(i, t)))
            }
            P_LIT => {
                let i = d.pattern_info(r.uvar32()?)?;
                let l = d.lit(r.uvar32()?)?;
                (None, 0, Some(Pattern::LitP(i, l)))
            }
            P_PROJ => {
                let o = tables::proj_origin_of(r.u8()?)?;
                let q = d.qname_at(r.uvar32()?)?;
                (None, 0, Some(Pattern::ProjP(o, q)))
            }
            P_IAPPLY => {
                let i = d.pattern_info(r.uvar32()?)?;
                let x = d.term_at(r.uvar32()?)?;
                let y = d.term_at(r.uvar32()?)?;
                let v = dec_db_var(d, r)?;
                (None, 0, Some(Pattern::IApplyP(i, x, y, v)))
            }
            P_CON => {
                let c = d.con_head_at(r.uvar32()?)?;
                let ci = dec_con_pattern_info(d, r)?;
                let want = r.seq_len()?;
                (Some(PatHead::Con(c, Box::new(ci))), want, None)
            }
            P_DEF => {
                let i = d.pattern_info(r.uvar32()?)?;
                let q = d.qname_at(r.uvar32()?)?;
                let want = r.seq_len()?;
                (Some(PatHead::Def(i, q)), want, None)
            }
            t => {
                return Err(Error::BadTag {
                    what: "Pattern",
                    tag: u32::from(t),
                })
            }
        };

        let complete = match (head, leaf) {
            (None, Some(p)) => wrap(info, name, p),
            (Some(head), None) => {
                if want > 0 {
                    let mut kids = Vec::new();
                    kids.try_reserve(want).map_err(|_| Error::OutOfMemory)?;
                    stack.push(PatFrame {
                        info,
                        name,
                        head,
                        want,
                        kids,
                    });
                    continue;
                }
                wrap(info, name, build_pat(head, Vec::new()))
            }
            // Unreachable: every arm above sets exactly one of the two.
            _ => return Err(Error::BadTag { what: "Pattern", tag: u32::from(tag) }),
        };
        settle_pat(&mut stack, &mut out, complete)?;
    }
    if !stack.is_empty() || out.len() != n {
        return Err(Error::Truncated {
            what: "pattern list",
            need: n,
            have: out.len(),
        });
    }
    Ok(out.into_boxed_slice())
}

fn wrap(
    info: agda_syntax::common::ArgInfo,
    name: Option<NamedName>,
    thing: DeBruijnPattern,
) -> NamedArg<DeBruijnPattern> {
    Arg {
        info,
        thing: Named { name, thing },
    }
}

fn build_pat(head: PatHead, kids: Vec<NamedArg<DeBruijnPattern>>) -> DeBruijnPattern {
    match head {
        PatHead::Con(c, ci) => Pattern::ConP(c, ci, kids.into_boxed_slice()),
        PatHead::Def(i, q) => Pattern::DefP(i, q, kids.into_boxed_slice()),
    }
}

/// Attach a finished node to its parent, completing parents in a loop until
/// one is still waiting for a sibling.  The loop is what keeps the *unwinding*
/// iterative, which matters as much as the descent: a left-nested chain
/// completes every ancestor at once.
fn settle_pat(
    stack: &mut Vec<PatFrame>,
    out: &mut Vec<NamedArg<DeBruijnPattern>>,
    mut v: NamedArg<DeBruijnPattern>,
) -> Result<()> {
    loop {
        match stack.last_mut() {
            None => {
                out.push(v);
                return Ok(());
            }
            Some(f) => {
                f.kids.push(v);
                if f.kids.len() < f.want {
                    return Ok(());
                }
                let f = stack.pop().expect("just inspected");
                v = wrap(f.info, f.name, build_pat(f.head, f.kids));
            }
        }
    }
}

fn dec_db_var(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<DBPatVar> {
    Ok(DBPatVar {
        name: d.sym_at(r.uvar32()?)?,
        index: r.uvar32()?,
    })
}

fn dec_opt_named_name(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<Option<NamedName>> {
    if !r.bool()? {
        return Ok(None);
    }
    let origin = tables::origin_of(r.u8()?)?;
    let thing: ArgName = d.sym_at(r.uvar32()?)?;
    Ok(Some(WithOrigin {
        origin,
        thing: Ranged {
            range: Range::None,
            thing,
        },
    }))
}

fn dec_con_pattern_info(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<ConPatternInfo> {
    let info = d.pattern_info(r.uvar32()?)?;
    let record = r.bool()?;
    let fall_through = r.bool()?;
    let lazy = r.bool()?;
    let ty = if r.bool()? {
        let ai = tables::dec_arg_info(r)?;
        let thing = d.ty_at(r)?;
        Some(Arg { info: ai, thing })
    } else {
        None
    };
    Ok(ConPatternInfo {
        info,
        record,
        fall_through,
        ty,
        lazy,
    })
}

/* -------------------------------------------------------------------------- */
/* Compiled clauses: encoding                                                 */
/* -------------------------------------------------------------------------- */

const CC_CASE: u8 = 0;
const CC_DONE: u8 = 1;
const CC_FAIL: u8 = 2;

/// One case tree, pre-order.
///
/// The children of a `Case` follow in a fixed order — constructor branches,
/// then the eta branch, then literal branches, then the catch-all — and the
/// header says how many of each, so the decoder knows which child is which
/// without a per-child tag.
pub fn enc_cc(e: &mut Enc<'_>, w: &mut Writer, cc: &CompiledClauses) -> Result<()> {
    let mut stack: Vec<&CompiledClauses> = vec![cc];
    while let Some(c) = stack.pop() {
        match c {
            CompiledClauses::Done(d) => {
                w.u8(CC_DONE);
                w.uvar(u64::from(d.clause_number));
                w.u8(tables::clause_recursive_code(d.clause_recursive));
                enc_arg_syms(e, w, &d.bound_vars);
                let b = e.term_ix(d.body)?;
                w.uvar(u64::from(b));
            }
            CompiledClauses::Fail(vs) => {
                w.u8(CC_FAIL);
                enc_arg_syms(e, w, vs);
            }
            CompiledClauses::Case(arg, case) => {
                w.u8(CC_CASE);
                tables::enc_arg_info(w, &arg.info);
                w.uvar(u64::from(arg.thing));
                w.bool(case.proj_patterns);
                w.bool(case.lazy_match);
                w.opt(case.fall_through, Writer::bool);
                w.uvar(case.con_branches.len() as u64);
                for (q, b) in case.con_branches.iter() {
                    let x = e.qname_ix(*q);
                    w.uvar(u64::from(x));
                    w.uvar(u64::from(b.arity));
                }
                match &case.eta_branch {
                    None => w.bool(false),
                    Some(b) => {
                        w.bool(true);
                        let x = e.con_head_ix(b.0);
                        w.uvar(u64::from(x));
                        w.uvar(u64::from(b.1.arity));
                    }
                }
                w.uvar(case.lit_branches.len() as u64);
                for (l, _) in case.lit_branches.iter() {
                    let x = e.lit_ix(*l);
                    w.uvar(u64::from(x));
                }
                w.bool(case.catchall_branch.is_some());

                // Children, in the order the decoder will expect them, pushed
                // in reverse so the first comes off the stack first.
                if let Some(b) = &case.catchall_branch {
                    stack.push(b);
                }
                for (_, b) in case.lit_branches.iter().rev() {
                    stack.push(b);
                }
                if let Some(b) = &case.eta_branch {
                    stack.push(&b.1.content);
                }
                for (_, b) in case.con_branches.iter().rev() {
                    stack.push(&b.content);
                }
            }
        }
    }
    Ok(())
}

fn enc_arg_syms(e: &mut Enc<'_>, w: &mut Writer, vs: &[Arg<Symbol>]) {
    w.uvar(vs.len() as u64);
    for v in vs {
        tables::enc_arg_info(w, &v.info);
        let s = e.sym_ix(v.thing);
        w.uvar(u64::from(s));
    }
}

/* -------------------------------------------------------------------------- */
/* Compiled clauses: decoding                                                 */
/* -------------------------------------------------------------------------- */

/// A `Case` whose header has been read and whose branches have not all
/// arrived.  The keys are kept beside the arities so the branches can be
/// rebuilt in the order the encoder wrote them.
struct CcFrame {
    arg: Arg<u32>,
    proj_patterns: bool,
    lazy_match: bool,
    fall_through: Option<bool>,
    con_keys: Vec<(QNameId, u32)>,
    eta: Option<(super::defs::ConHeadRef, u32)>,
    lit_keys: Vec<LitId>,
    catchall: bool,
    want: usize,
    kids: Vec<CompiledClauses>,
}

impl CcFrame {
    fn build(self) -> CompiledClauses {
        let mut kids = self.kids.into_iter();
        let con_branches: Box<[(QNameId, WithArity<CompiledClauses>)]> = self
            .con_keys
            .into_iter()
            .map(|(q, arity)| (q, WithArity::new(arity, kids.next().expect("counted"))))
            .collect();
        let eta_branch = self.eta.map(|(c, arity)| {
            Box::new((c, WithArity::new(arity, kids.next().expect("counted"))))
        });
        let lit_branches: Box<[(LitId, CompiledClauses)]> = self
            .lit_keys
            .into_iter()
            .map(|l| (l, kids.next().expect("counted")))
            .collect();
        let catchall_branch = self
            .catchall
            .then(|| Box::new(kids.next().expect("counted")));
        CompiledClauses::Case(
            self.arg,
            Box::new(Case {
                proj_patterns: self.proj_patterns,
                con_branches,
                eta_branch,
                lit_branches,
                catchall_branch,
                fall_through: self.fall_through,
                lazy_match: self.lazy_match,
            }),
        )
    }
}

/// The inverse of [`enc_cc`], in one forward pass.
pub fn dec_cc(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<CompiledClauses> {
    let mut stack: Vec<CcFrame> = Vec::new();
    let mut done: Option<CompiledClauses> = None;

    while done.is_none() || !stack.is_empty() {
        depth_ok("a compiled case tree", stack.len() + 1)?;
        let tag = r.u8()?;
        let leaf = match tag {
            CC_DONE => {
                let clause_number = r.uvar32()?;
                let clause_recursive = tables::clause_recursive_of(r.u8()?)?;
                let bound_vars = dec_arg_syms(d, r)?;
                let body: TermId = d.term_at(r.uvar32()?)?;
                Some(CompiledClauses::Done(CCDone {
                    clause_number,
                    clause_recursive,
                    bound_vars,
                    body,
                }))
            }
            CC_FAIL => Some(CompiledClauses::Fail(dec_arg_syms(d, r)?)),
            CC_CASE => {
                let info = tables::dec_arg_info(r)?;
                let thing = r.uvar32()?;
                let proj_patterns = r.bool()?;
                let lazy_match = r.bool()?;
                let fall_through = r.opt(Reader::bool)?;
                let n_con = r.seq_len()?;
                let mut con_keys = Vec::new();
                con_keys.try_reserve(n_con).map_err(|_| Error::OutOfMemory)?;
                for _ in 0..n_con {
                    let q = d.qname_at(r.uvar32()?)?;
                    con_keys.push((q, r.uvar32()?));
                }
                let eta = if r.bool()? {
                    let c = d.con_head_at(r.uvar32()?)?;
                    Some((c, r.uvar32()?))
                } else {
                    None
                };
                let n_lit = r.seq_len()?;
                let mut lit_keys = Vec::new();
                lit_keys.try_reserve(n_lit).map_err(|_| Error::OutOfMemory)?;
                for _ in 0..n_lit {
                    lit_keys.push(d.lit(r.uvar32()?)?);
                }
                let catchall = r.bool()?;
                let want = n_con + usize::from(eta.is_some()) + n_lit + usize::from(catchall);
                let mut kids = Vec::new();
                kids.try_reserve(want).map_err(|_| Error::OutOfMemory)?;
                let frame = CcFrame {
                    arg: Arg { info, thing },
                    proj_patterns,
                    lazy_match,
                    fall_through,
                    con_keys,
                    eta,
                    lit_keys,
                    catchall,
                    want,
                    kids,
                };
                if want > 0 {
                    stack.push(frame);
                    continue;
                }
                Some(frame.build())
            }
            t => {
                return Err(Error::BadTag {
                    what: "CompiledClauses",
                    tag: u32::from(t),
                })
            }
        };
        let mut v = leaf.expect("every arm either continues or yields a node");
        loop {
            match stack.last_mut() {
                None => {
                    if done.is_some() {
                        // A second root in a section that promised one tree.
                        return Err(Error::TrailingBytes {
                            what: "compiled clauses",
                            left: r.remaining(),
                        });
                    }
                    done = Some(v);
                    break;
                }
                Some(f) => {
                    f.kids.push(v);
                    if f.kids.len() < f.want {
                        break;
                    }
                    v = stack.pop().expect("just inspected").build();
                }
            }
        }
    }
    done.ok_or(Error::Truncated {
        what: "compiled clauses",
        need: 1,
        have: 0,
    })
}

fn dec_arg_syms(d: &Dec<'_>, r: &mut Reader<'_>) -> Result<Box<[Arg<Symbol>]>> {
    let n = r.seq_len()?;
    let mut v = Vec::new();
    v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let info = tables::dec_arg_info(r)?;
        let thing = d.sym_at(r.uvar32()?)?;
        v.push(Arg { info, thing });
    }
    Ok(v.into_boxed_slice())
}

/* -------------------------------------------------------------------------- */
/* The section                                                                */
/* -------------------------------------------------------------------------- */

/// Write every case tree the module's definitions refer to.
pub fn enc_cc_section(e: &mut Enc<'_>, trees: &[Rc<CompiledClauses>]) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.uvar(trees.len() as u64);
    for t in trees {
        enc_cc(e, &mut w, t)?;
    }
    Ok(w.into_vec())
}

/// Read it back.
pub fn dec_cc_section(d: &Dec<'_>, body: &[u8]) -> Result<Vec<CompiledClauses>> {
    let mut r = Reader::new(body, "COMPILED_CLAUSES");
    let n = r.seq_len()?;
    let mut out = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        out.push(dec_cc(d, &mut r)?);
    }
    r.finish()?;
    Ok(out)
}

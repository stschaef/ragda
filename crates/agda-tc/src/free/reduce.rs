//! Mirrors `Agda.TypeChecking.Free.Reduce`: the free-variable check that
//! *reduces* the subject to make certain variables not free.
//!
//! Upstream uses it for pruning (`MetaVars/Occurs.hs`) and for the
//! bound-variable check of higher-order rewrite-rule matching
//! (`Rewriting/NonLinMatch.hs:312`, `reallyFree`).  This port's first caller
//! is the matcher; the occurs check still has its own non-reducing
//! approximation (`meta_vars/occurs.rs`, `really_not_free_in`).
//!
//! # What is ported
//!
//! [`force_not_free`] (`forceNotFree`, `Free/Reduce.hs:72`) and
//! [`really_free`] (`reallyFree`, `Free/Reduce.hs:86`), with the traversal
//! of `instance ForceNotFree Term/Sort/Level/Dom/Abs/Elim'`.  The order of
//! the walk and the points where it reduces are upstream's, because the
//! result depends on them:
//!
//! * A node is reduced only at a `reduceIfFreeVars` point (`forceNotFreeR`:
//!   the root, every `Apply` argument, every `IApply` component, a `Dom`'s
//!   type, an `Abs` body, a `DontCare`), and only when a variable still in
//!   the *state's* not-free set occurs in it.  Elsewhere the walk descends
//!   without reducing.
//! * A variable of the original set met at `Var x es` is removed from the
//!   state set and its occurrence recorded with the current `FlexRig`
//!   (`IntMap.insert`, so the last occurrence visited wins).  Once removed,
//!   it no longer makes a subterm worth reducing (or visiting).
//!
//! # Deviation from the Haskell original
//!
//! * Iterative: an explicit frame stack and a value stack replace the
//!   recursion of the `ForceNotFree` instances (term depth is user-sized).
//! * Upstream's `precomputeFreeVars` caches each node's free variables in the
//!   node; here the "does an offending variable occur" test is
//!   [`crate::free::any_free_var`] on the node, with the O(1) `loose` bound
//!   as a fast path.  The answer is the same; the cost is a walk per
//!   `reduceIfFreeVars` point that has a free variable above `locals`.
//! * Upstream reduces under binders with a `__DUMMY_DOM__` context
//!   extension; ragda's `reduce` needs no context for that.
//! * `reduce` on a `Type` reduces its term only (`reduce' (El s t)`); on the
//!   `Abs Sort` of a `PiSort` it is `reduceSort`.

use crate::free::{constructor_flex_rig, FlexRig, MetaSet, VarSet};
use crate::monad::base::{Tc, TCM};
use crate::syntax_internal::{
    Abs, AbsKind, Blocker, Dom, DomId, Elim, LevelId, PlusLevel, Sort, SortId, Term, TermId, Tier,
    Type,
};
use rustc_hash::FxHashMap;

/// `IsFree`: a variable either does not occur, or occurs (`MaybeFree`), in
/// which case the occurrence may disappear depending on some metas.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum IsFree {
    MaybeFree(FlexRig),
    NotFree,
}

/// A node of the walk.
#[derive(Clone, Copy)]
enum Node {
    T(TermId),
    S(SortId),
    L(LevelId),
    /// `Dom Type` of a `Pi` (value and optional sort annotation).
    D(DomId),
    /// `Dom' Term Term` of a `PiSort`: only the value is walked.
    DT(DomId),
    Ty(Type),
}

/// The rebuilt node, on the value stack.
#[derive(Clone, Copy)]
enum Val {
    T(TermId),
    S(SortId),
    L(LevelId),
    D(DomId),
    Ty(Type),
}

/// How to rebuild a node from its children's values.
#[derive(Clone, Copy)]
enum Build {
    /// A spine head: pops one value per walked elimination.
    Spine(TermId),
    SortSpine(SortId),
    Lam(TermId),
    Pi(TermId),
    SortTerm(TermId),
    LevelTerm(TermId),
    DontCare(TermId),
    Univ(SortId),
    PiSort(SortId),
    FunSort(SortId),
    UnivSort(SortId),
    Level(LevelId),
    /// A `Dom Type`, after an optional reduction of its value.
    Dom(DomId, Dom),
    DomTerm(DomId, Dom),
    /// `El s t`: pops the sort then the term.
    Ty,
}

enum Frame {
    /// `reduce` (`true`, a `forceNotFreeR` point) or not, then walk.
    Visit { node: Node, locals: u32, fr: FlexRig, reduce_if: bool },
    Build(Build),
}

struct St {
    /// `FREnv`'s `VarSet`: the variables we want not free (fixed).
    want: VarSet,
    /// `FRState`'s `VarSet`: those not yet met.
    notfree: VarSet,
    /// `FRState`'s `IntMap FlexRig`: those met, with how.
    met: FxHashMap<u32, FlexRig>,
}

impl St {
    /// `noFreeInPrecomputed locals notfrees (precomputedFreeVars a)`, negated.
    fn offending(&self, tc: &mut Tc<'_>, locals: u32, n: Node) -> bool {
        if self.notfree.is_empty() {
            return false;
        }
        let terms = &mut tc.st.terms;
        let f = |x: u32| x >= locals && self.notfree.member((x - locals) as usize);
        match n {
            Node::T(t) => terms.loose(t) > locals && crate::free::any_free_var(terms, f, &t),
            Node::S(s) => terms.loose_sort(s) > locals && crate::free::any_free_var(terms, f, &s),
            Node::L(l) => terms.loose_level(l) > locals && crate::free::any_free_var(terms, f, &l),
            Node::D(d) | Node::DT(d) => crate::free::any_free_var(terms, f, &d),
            Node::Ty(a) => terms.loose_ty(a) > locals && crate::free::any_free_var(terms, f, &a),
        }
    }
}

/// `forceNotFree xs v` (`Free/Reduce.hs:72`): try to make the variables `xs`
/// not occur in `v` by reducing it.  Returns, for each variable of `xs`,
/// whether it is `NotFree` or `MaybeFree` (with how it occurs), and the
/// possibly reduced `v`.
pub fn force_not_free(
    tc: &mut Tc<'_>,
    xs: &VarSet,
    v: TermId,
) -> TCM<(FxHashMap<u32, IsFree>, TermId)> {
    let mut st = St { want: xs.clone(), notfree: xs.clone(), met: FxHashMap::default() };
    let v2 = match run(tc, &mut st, Node::T(v))? {
        Val::T(t) => t,
        _ => return crate::monad::base::impossible(),
    };
    Ok((st.into_is_free(), v2))
}

/// [`force_not_free`] at a `Type` (`instance ForceNotFree Type`,
/// `Free/Reduce.hs:208`): the root is a `forceNotFreeR` point, so the type is
/// reduced first when an offending variable occurs in it, then its sort and
/// term are walked.  `reallyNotFreeIn`'s caller (`MetaVars/Occurs.hs`).
pub fn force_not_free_type(
    tc: &mut Tc<'_>,
    xs: &VarSet,
    a: Type,
) -> TCM<(FxHashMap<u32, IsFree>, Type)> {
    let mut st = St { want: xs.clone(), notfree: xs.clone(), met: FxHashMap::default() };
    let a2 = match run(tc, &mut st, Node::Ty(a))? {
        Val::Ty(a) => a,
        _ => return crate::monad::base::impossible(),
    };
    Ok((st.into_is_free(), a2))
}

/// [`force_not_free`] at a `Sort` (`forceNoAbsSort`, `Free/Reduce.hs:117`):
/// the root is a `forceNotFreeR` point, so the sort is reduced (`instance
/// Reduce Sort`, which instantiates metas) when an offending variable occurs.
pub fn force_not_free_sort(
    tc: &mut Tc<'_>,
    xs: &VarSet,
    s: SortId,
) -> TCM<(FxHashMap<u32, IsFree>, SortId)> {
    let mut st = St { want: xs.clone(), notfree: xs.clone(), met: FxHashMap::default() };
    let s2 = match run(tc, &mut st, Node::S(s))? {
        Val::S(s) => s,
        _ => return crate::monad::base::impossible(),
    };
    Ok((st.into_is_free(), s2))
}

impl St {
    /// `mxs' =VarSet.foldl' (\k -> IntMap.insert k NotFree) (MaybeFree <$> mxs) notfree`.
    fn into_is_free(self) -> FxHashMap<u32, IsFree> {
        let mut out: FxHashMap<u32, IsFree> =
            self.met.into_iter().map(|(x, fr)| (x, IsFree::MaybeFree(fr))).collect();
        for x in self.notfree.iter() {
            out.insert(x as u32, IsFree::NotFree);
        }
        out
    }
}

/// `reallyFree xs v` (`Free/Reduce.hs:86`): `Ok(Some(v'))` when no variable
/// of `xs` occurs in the (possibly reduced) `v'`, `Ok(None)` when one occurs
/// other than only flexibly, and `Err(blocker)` when every occurrence is
/// under a meta (`MaybeFree (Flexible ms)`), i.e. the problem is blocked on
/// those metas.
pub fn really_free(tc: &mut Tc<'_>, xs: &VarSet, v: TermId) -> TCM<Result<Option<TermId>, Blocker>> {
    let (mxs, v2) = force_not_free(tc, xs, v)?;
    // `IntMap.foldr pickFree NotFree mxs`: `addFlexRig` on the occurring
    // variables (commutative, so the fold order does not matter).
    let mut acc: Option<FlexRig> = None;
    for occ in mxs.values() {
        if let IsFree::MaybeFree(fr) = occ {
            acc = Some(match acc {
                None => fr.clone(),
                Some(a) => a.add_flex_rig(fr),
            });
        }
    }
    Ok(match acc {
        // `metaSetToBlocker ms`.
        Some(FlexRig::Flexible(ms)) => Err(ms.to_blocker()),
        Some(_) => Ok(None),
        None => Ok(Some(v2)),
    })
}

fn push_elims(stack: &mut Vec<Frame>, es: &[Elim], locals: u32, fr: &FlexRig) {
    // Children are popped left to right, so pushed right to left.
    for e in es.iter().rev() {
        match *e {
            // `instance ForceNotFree (Arg a)`: `reduceIfFreeVars`.
            Elim::Apply(_, u) => stack.push(Frame::Visit { node: Node::T(u), locals, fr: fr.clone(), reduce_if: true }),
            Elim::Proj(..) => {}
            // `IApply <$> forceNotFreeR x <*> forceNotFreeR y <*> forceNotFreeR r`.
            Elim::IApply(x, y, r) => {
                for u in [r, y, x] {
                    stack.push(Frame::Visit { node: Node::T(u), locals, fr: fr.clone(), reduce_if: true });
                }
            }
        }
    }
}

fn walked_elims(es: &[Elim]) -> usize {
    es.iter()
        .map(|e| match e {
            Elim::Apply(..) => 1,
            Elim::Proj(..) => 0,
            Elim::IApply(..) => 3,
        })
        .sum()
}

/// `underFlexRig fr'`: `composeFlexRig fr' fr`.
fn under(new: FlexRig, fr: &FlexRig) -> FlexRig {
    new.compose_flex_rig(fr)
}

/// `forceNotFree'` on an `Abs`: a `NoAbs` body stays in the outer scope.
fn abs_locals(locals: u32, kind: AbsKind) -> u32 {
    match kind {
        AbsKind::Abs => locals + 1,
        AbsKind::NoAbs => locals,
    }
}

fn run(tc: &mut Tc<'_>, st: &mut St, root: Node) -> TCM<Val> {
    let mut stack: Vec<Frame> =
        vec![Frame::Visit { node: root, locals: 0, fr: FlexRig::one(), reduce_if: true }];
    let mut vals: Vec<Val> = Vec::new();
    while let Some(f) = stack.pop() {
        match f {
            Frame::Visit { node, locals, fr, reduce_if } => {
                let node = if reduce_if {
                    // `reduceIfFreeVars`: nothing offending, nothing to do.
                    if !st.offending(tc, locals, node) {
                        vals.push(match node {
                            Node::T(t) => Val::T(t),
                            Node::S(s) => Val::S(s),
                            Node::L(l) => Val::L(l),
                            Node::D(d) | Node::DT(d) => Val::D(d),
                            Node::Ty(a) => Val::Ty(a),
                        });
                        continue;
                    }
                    reduce_node(tc, node)?
                } else {
                    node
                };
                visit(tc, st, &mut stack, &mut vals, node, locals, fr);
            }
            Frame::Build(b) => build(tc, &mut vals, b),
        }
    }
    match vals.pop() {
        Some(v) if vals.is_empty() => Ok(v),
        _ => crate::monad::base::impossible(),
    }
}

/// `reduce` at a `forceNotFreeR` point.
fn reduce_node(tc: &mut Tc<'_>, n: Node) -> TCM<Node> {
    Ok(match n {
        Node::T(t) => Node::T(crate::reduce::reduce(tc, t)?),
        Node::Ty(a) => Node::Ty(Type { sort: a.sort, term: crate::reduce::reduce(tc, a.term)? }),
        Node::S(s) => Node::S(crate::conversion::sorts::reduce_sort(tc, s)?.ignore()),
        Node::D(d) | Node::DT(d) => {
            let dom: Dom = *tc.st.terms.dom(d);
            let value = crate::reduce::reduce(tc, dom.value)?;
            let d2 = if value == dom.value {
                d
            } else {
                tc.st.terms.alloc_dom(Tier::Scratch, Dom { value, ..dom })
            };
            match n {
                Node::D(_) => Node::D(d2),
                _ => Node::DT(d2),
            }
        }
        Node::L(l) => Node::L(l),
    })
}

/// `forceNotFree'` on one node: record a met variable, schedule the
/// children (left to right) and the rebuild.
fn visit(
    tc: &mut Tc<'_>,
    st: &mut St,
    stack: &mut Vec<Frame>,
    vals: &mut Vec<Val>,
    node: Node,
    locals: u32,
    fr: FlexRig,
) {
    let vf = |node, locals, fr, reduce_if| Frame::Visit { node, locals, fr, reduce_if };
    match node {
        Node::T(t) => match tc.st.terms.view(t) {
            Term::Var(x, _) => {
                if x >= locals && st.want.member((x - locals) as usize) {
                    st.notfree.delete((x - locals) as usize);
                    st.met.insert(x - locals, fr.clone());
                }
                let es = tc.st.terms.spine(t).to_vec();
                stack.push(Frame::Build(Build::Spine(t)));
                push_elims(stack, &es, locals, &under(FlexRig::WeaklyRigid, &fr));
            }
            Term::Def(..) => {
                let es = tc.st.terms.spine(t).to_vec();
                stack.push(Frame::Build(Build::Spine(t)));
                push_elims(stack, &es, locals, &under(FlexRig::WeaklyRigid, &fr));
            }
            Term::Con(c, _, _) => {
                let es = tc.st.terms.spine(t).to_vec();
                let cfr = constructor_flex_rig(tc.st.terms.con_head(c), es.len());
                stack.push(Frame::Build(Build::Spine(t)));
                push_elims(stack, &es, locals, &under(cfr, &fr));
            }
            Term::MetaV(m, _) => {
                let es = tc.st.terms.spine(t).to_vec();
                stack.push(Frame::Build(Build::Spine(t)));
                push_elims(stack, &es, locals, &under(FlexRig::Flexible(MetaSet::singleton(m)), &fr));
            }
            Term::Lam(_, b) => {
                stack.push(Frame::Build(Build::Lam(t)));
                let fr2 = under(FlexRig::WeaklyRigid, &fr);
                stack.push(vf(Node::T(b.body), abs_locals(locals, b.kind), fr2, true));
            }
            Term::Pi(d, cod) => {
                // `Pi <$> forceNotFree' a <*> forceNotFree' b`.
                stack.push(Frame::Build(Build::Pi(t)));
                stack.push(vf(Node::Ty(cod.body), abs_locals(locals, cod.kind), fr.clone(), true));
                stack.push(vf(Node::D(d), locals, fr, true));
            }
            Term::Sort(s) => {
                stack.push(Frame::Build(Build::SortTerm(t)));
                stack.push(vf(Node::S(s), locals, fr, false));
            }
            Term::Level(l) => {
                stack.push(Frame::Build(Build::LevelTerm(t)));
                stack.push(vf(Node::L(l), locals, fr, false));
            }
            Term::DontCare(u) => {
                stack.push(Frame::Build(Build::DontCare(t)));
                stack.push(vf(Node::T(u), locals, fr, true));
            }
            Term::Lit(_) | Term::Dummy(..) => vals.push(Val::T(t)),
        },
        Node::Ty(a) => {
            // `El <$> forceNotFree' s <*> forceNotFree' t`.
            stack.push(Frame::Build(Build::Ty));
            stack.push(vf(Node::T(a.term), locals, fr.clone(), false));
            stack.push(vf(Node::S(a.sort), locals, fr, false));
        }
        Node::D(d) => {
            // `traverse forceNotFreeR`: the reduction (if any) happened at
            // this node's own `reduce_if`; walk the type `El s t`.
            let dom: Dom = *tc.st.terms.dom(d);
            stack.push(Frame::Build(Build::Dom(d, dom)));
            stack.push(vf(Node::T(dom.value), locals, fr.clone(), false));
            if let Some(s) = dom.sort {
                stack.push(vf(Node::S(s), locals, fr, false));
            }
        }
        Node::DT(d) => {
            let dom: Dom = *tc.st.terms.dom(d);
            stack.push(Frame::Build(Build::DomTerm(d, dom)));
            stack.push(vf(Node::T(dom.value), locals, fr, false));
        }
        Node::S(s) => match tc.st.terms.view_sort(s) {
            Sort::Univ(_, l) => {
                stack.push(Frame::Build(Build::Univ(s)));
                stack.push(vf(Node::L(l), locals, fr, false));
            }
            Sort::PiSort(d, s1, cod) => {
                // `a <- underFlexRig (Flexible mempty) (forceNotFree' a)`;
                // `b`, `c` under `WeaklyRigid`.
                stack.push(Frame::Build(Build::PiSort(s)));
                let wr = under(FlexRig::WeaklyRigid, &fr);
                stack.push(vf(Node::S(cod.body), abs_locals(locals, cod.kind), wr.clone(), true));
                stack.push(vf(Node::S(s1), locals, wr, false));
                stack.push(vf(Node::DT(d), locals, under(FlexRig::Flexible(MetaSet::empty()), &fr), true));
            }
            Sort::FunSort(a, b) => {
                stack.push(Frame::Build(Build::FunSort(s)));
                stack.push(vf(Node::S(b), locals, fr.clone(), false));
                stack.push(vf(Node::S(a), locals, fr, false));
            }
            Sort::UnivSort(a) => {
                stack.push(Frame::Build(Build::UnivSort(s)));
                stack.push(vf(Node::S(a), locals, under(FlexRig::WeaklyRigid, &fr), false));
            }
            Sort::MetaS(m, _) => {
                let es = tc.st.terms.view_sort_spine(s).to_vec();
                stack.push(Frame::Build(Build::SortSpine(s)));
                push_elims(stack, &es, locals, &under(FlexRig::Flexible(MetaSet::singleton(m)), &fr));
            }
            Sort::DefS(..) => {
                let es = tc.st.terms.view_sort_spine(s).to_vec();
                stack.push(Frame::Build(Build::SortSpine(s)));
                push_elims(stack, &es, locals, &under(FlexRig::WeaklyRigid, &fr));
            }
            Sort::Inf(..)
            | Sort::SizeUniv
            | Sort::LockUniv
            | Sort::LevelUniv
            | Sort::IntervalUniv
            | Sort::DummyS(_) => vals.push(Val::S(s)),
        },
        Node::L(l) => {
            // `Max m as`: each `Plus k a` walks `a` without reducing.
            stack.push(Frame::Build(Build::Level(l)));
            for p in tc.st.terms.level_plus(l).to_vec().into_iter().rev() {
                stack.push(vf(Node::T(p.atom), locals, fr.clone(), false));
            }
        }
    }
}

fn pop_t(vals: &mut Vec<Val>) -> TermId {
    match vals.pop() {
        Some(Val::T(t)) => t,
        _ => unreachable!("free::reduce: value stack out of step"),
    }
}

fn pop_s(vals: &mut Vec<Val>) -> SortId {
    match vals.pop() {
        Some(Val::S(s)) => s,
        _ => unreachable!("free::reduce: value stack out of step"),
    }
}

/// Pop `n` term values, in the order they were pushed.
fn pop_ts(vals: &mut Vec<Val>, n: usize) -> Vec<TermId> {
    let at = vals.len() - n;
    vals.drain(at..)
        .map(|v| match v {
            Val::T(t) => t,
            _ => unreachable!("free::reduce: value stack out of step"),
        })
        .collect()
}

fn rebuild_elims(es: &[Elim], ts: &[TermId]) -> Vec<Elim> {
    let mut k = 0;
    es.iter()
        .map(|e| match *e {
            Elim::Apply(i, _) => {
                k += 1;
                Elim::Apply(i, ts[k - 1])
            }
            Elim::Proj(o, f) => Elim::Proj(o, f),
            Elim::IApply(..) => {
                k += 3;
                Elim::IApply(ts[k - 3], ts[k - 2], ts[k - 1])
            }
        })
        .collect()
}

fn build(tc: &mut Tc<'_>, vals: &mut Vec<Val>, b: Build) {
    let tier = Tier::Scratch;
    match b {
        Build::Spine(t) => {
            let terms = &mut tc.st.terms;
            let es = terms.spine(t).to_vec();
            let ts = pop_ts(vals, walked_elims(&es));
            let es2 = rebuild_elims(&es, &ts);
            let r = if es2 == es {
                t
            } else {
                match terms.view(t) {
                    Term::Var(i, _) => terms.var(tier, i, &es2),
                    Term::Def(f, _) => terms.def(tier, f, &es2),
                    Term::Con(c, ci, _) => terms.con(tier, c, ci, &es2),
                    Term::MetaV(m, _) => terms.meta_v(tier, m, &es2),
                    _ => t,
                }
            };
            vals.push(Val::T(r));
        }
        Build::SortSpine(s) => {
            let terms = &mut tc.st.terms;
            let es = terms.view_sort_spine(s).to_vec();
            let ts = pop_ts(vals, walked_elims(&es));
            let es2 = rebuild_elims(&es, &ts);
            let r = if es2 == es {
                s
            } else {
                match terms.view_sort(s) {
                    Sort::MetaS(m, _) => terms.meta_s(tier, m, &es2),
                    Sort::DefS(f, _) => terms.def_s(tier, f, &es2),
                    _ => s,
                }
            };
            vals.push(Val::S(r));
        }
        Build::Lam(t) => {
            let body = pop_t(vals);
            let terms = &mut tc.st.terms;
            let Term::Lam(info, b) = terms.view(t) else { unreachable!() };
            let r = if body == b.body { t } else { terms.lam(tier, info, Abs { body, ..b }) };
            vals.push(Val::T(r));
        }
        Build::Pi(t) => {
            let Some(Val::Ty(cod2)) = vals.pop() else { unreachable!() };
            let Some(Val::D(d2)) = vals.pop() else { unreachable!() };
            let terms = &mut tc.st.terms;
            let Term::Pi(d, cod) = terms.view(t) else { unreachable!() };
            let r = if d2 == d && cod2.sort == cod.body.sort && cod2.term == cod.body.term {
                t
            } else {
                terms.pi(tier, d2, Abs { body: cod2, ..cod })
            };
            vals.push(Val::T(r));
        }
        Build::SortTerm(t) => {
            let s2 = pop_s(vals);
            let terms = &mut tc.st.terms;
            let Term::Sort(s) = terms.view(t) else { unreachable!() };
            let r = if s2 == s { t } else { terms.sort_term(tier, s2) };
            vals.push(Val::T(r));
        }
        Build::LevelTerm(t) => {
            let Some(Val::L(l2)) = vals.pop() else { unreachable!() };
            let terms = &mut tc.st.terms;
            let Term::Level(l) = terms.view(t) else { unreachable!() };
            let r = if l2 == l { t } else { terms.level_term(tier, l2) };
            vals.push(Val::T(r));
        }
        Build::DontCare(t) => {
            let u2 = pop_t(vals);
            let terms = &mut tc.st.terms;
            let Term::DontCare(u) = terms.view(t) else { unreachable!() };
            let r = if u2 == u { t } else { terms.dont_care(tier, u2) };
            vals.push(Val::T(r));
        }
        Build::Univ(s) => {
            let Some(Val::L(l2)) = vals.pop() else { unreachable!() };
            let terms = &mut tc.st.terms;
            let Sort::Univ(u, l) = terms.view_sort(s) else { unreachable!() };
            let r = if l2 == l { s } else { terms.univ_sort(tier, u, l2) };
            vals.push(Val::S(r));
        }
        Build::PiSort(s) => {
            let c2 = pop_s(vals);
            let s12 = pop_s(vals);
            let Some(Val::D(d2)) = vals.pop() else { unreachable!() };
            let terms = &mut tc.st.terms;
            let Sort::PiSort(d, s1, cod) = terms.view_sort(s) else { unreachable!() };
            let r = if d2 == d && s12 == s1 && c2 == cod.body {
                s
            } else {
                terms.pi_sort(tier, d2, s12, Abs { body: c2, ..cod })
            };
            vals.push(Val::S(r));
        }
        Build::FunSort(s) => {
            let b2 = pop_s(vals);
            let a2 = pop_s(vals);
            let terms = &mut tc.st.terms;
            let Sort::FunSort(a, b) = terms.view_sort(s) else { unreachable!() };
            let r = if a2 == a && b2 == b { s } else { terms.fun_sort(tier, a2, b2) };
            vals.push(Val::S(r));
        }
        Build::UnivSort(s) => {
            let a2 = pop_s(vals);
            let terms = &mut tc.st.terms;
            let Sort::UnivSort(a) = terms.view_sort(s) else { unreachable!() };
            let r = if a2 == a { s } else { terms.univ_sort_of(tier, a2) };
            vals.push(Val::S(r));
        }
        Build::Level(l) => {
            let terms = &mut tc.st.terms;
            let ps: Vec<PlusLevel> = terms.level_plus(l).to_vec();
            let ts = pop_ts(vals, ps.len());
            let r = if ts.iter().zip(&ps).all(|(a, p)| *a == p.atom) {
                l
            } else {
                let lv = terms.level(l);
                let ps2: Vec<PlusLevel> =
                    ps.iter().zip(&ts).map(|(p, a)| PlusLevel { n: p.n, atom: *a }).collect();
                terms.max_level(tier, lv.constant, &ps2)
            };
            vals.push(Val::L(r));
        }
        Build::Dom(d, dom) => {
            let value = pop_t(vals);
            let sort = match dom.sort {
                Some(_) => Some(pop_s(vals)),
                None => None,
            };
            let r = if value == dom.value && sort == dom.sort {
                d
            } else {
                tc.st.terms.alloc_dom(tier, Dom { value, sort, ..dom })
            };
            vals.push(Val::D(r));
        }
        Build::DomTerm(d, dom) => {
            let value = pop_t(vals);
            let r = if value == dom.value { d } else { tc.st.terms.alloc_dom(tier, Dom { value, ..dom }) };
            vals.push(Val::D(r));
        }
        Build::Ty => {
            let term = pop_t(vals);
            let sort = pop_s(vals);
            vals.push(Val::Ty(Type { sort, term }));
        }
    }
}

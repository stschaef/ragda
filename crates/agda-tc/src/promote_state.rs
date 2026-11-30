//! Promotion of long-lived structures into the persistent tier, in place.
//!
//! The scratch tier is reclaimed at safe points (see
//! [`crate::monad::state::TCState::promote_since`] and
//! [`crate::syntax_internal::Terms::reclaim_scratch`]).  Before that, every
//! handle that long-lived state acquired since the mark must be persistent.
//! These are the walkers for the structures that carry bare (non-`Persistent`)
//! handles: telescopes, clauses and their patterns, case trees, meta types,
//! and substitutions.
//!
//! Every walker is iterative over the user-sized part (pattern and case-tree
//! depth), and idempotent: a persistent handle is left as it is, so walking
//! already-promoted state costs one bit test per handle.
//!
//! Promotion is semantically the identity — the persistent copy is the same
//! term, hash-consed — so a handle changing from scratch to persistent can
//! only make two handles that were structurally equal also *compare* equal.

use crate::compiled_clause::CompiledClauses;
use crate::monad::state::Defn;
use crate::syntax_internal::{
    Clause, Elim, Pattern, Subst, SubstId, Telescope, TermId, Terms, Type,
};
use crate::telescope::Teletype;

#[inline]
pub fn term(t: &mut Terms, x: &mut TermId) {
    if t.young(x.raw()) {
        *x = t.promote(*x).get();
    }
}

#[inline]
pub fn ty(t: &mut Terms, x: &mut Type) {
    if t.young(x.term.raw()) || t.young(x.sort.raw()) {
        *x = t.promote_ty(*x).get();
    }
}

pub fn elims(t: &mut Terms, es: &mut [Elim]) {
    for e in es.iter_mut() {
        match e {
            Elim::Apply(_, u) => term(t, u),
            Elim::Proj(..) => {}
            Elim::IApply(x, y, r) => {
                term(t, x);
                term(t, y);
                term(t, r);
            }
        }
    }
}

pub fn tele(t: &mut Terms, tel: &mut Telescope) {
    for e in tel.entries.iter_mut() {
        if t.young_dom(e.dom) {
            e.dom = t.promote_dom_pub(e.dom);
        }
    }
}

pub fn teletype(t: &mut Terms, tt: &mut Teletype) {
    tele(t, &mut tt.tel);
    ty(t, &mut tt.ty);
}

/// Does a telescope or type still hold a scratch handle at its roots?
#[must_use]
pub fn teletype_is_scratch(t: &Terms, tt: &Teletype) -> bool {
    t.young(tt.ty.term.raw())
        || t.young(tt.ty.sort.raw())
        || tt.tel.entries.iter().any(|e| t.young_dom(e.dom))
}

pub fn pattern<X>(t: &mut Terms, root: &mut Pattern<X>) {
    let mut stack: Vec<&mut Pattern<X>> = vec![root];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
            Pattern::DotP(_, u) => term(t, u),
            Pattern::IApplyP(_, x, y, _) => {
                term(t, x);
                term(t, y);
            }
            Pattern::ConP(_, ci, args) => {
                if let Some(a) = ci.ty.as_mut() {
                    ty(t, &mut a.thing);
                }
                for a in args.iter_mut() {
                    stack.push(&mut a.thing.thing);
                }
            }
            Pattern::DefP(_, _, args) => {
                for a in args.iter_mut() {
                    stack.push(&mut a.thing.thing);
                }
            }
        }
    }
}

pub fn clause(t: &mut Terms, c: &mut Clause) {
    tele(t, &mut c.tel);
    for p in c.named_pats.iter_mut() {
        pattern(t, &mut p.thing.thing);
    }
    if let Some(b) = c.body.as_mut() {
        term(t, b);
    }
    if let Some(a) = c.ty.as_mut() {
        ty(t, &mut a.thing);
    }
}

pub fn clauses(t: &mut Terms, cs: &mut [Clause]) {
    for c in cs.iter_mut() {
        clause(t, c);
    }
}

pub fn compiled(t: &mut Terms, root: &mut CompiledClauses) {
    let mut stack: Vec<&mut CompiledClauses> = vec![root];
    while let Some(c) = stack.pop() {
        match c {
            CompiledClauses::Done(d) => term(t, &mut d.body),
            CompiledClauses::Fail(_) => {}
            CompiledClauses::Case(_, bs) => {
                let bs = &mut **bs;
                for (_, w) in bs.con_branches.iter_mut() {
                    stack.push(&mut w.content);
                }
                if let Some(e) = bs.eta_branch.as_mut() {
                    stack.push(&mut e.1.content);
                }
                for (_, c) in bs.lit_branches.iter_mut() {
                    stack.push(c);
                }
                if let Some(c) = bs.catchall_branch.as_mut() {
                    stack.push(&mut **c);
                }
            }
        }
    }
}

/// Does a case tree still reach a scratch body?
#[must_use]
pub fn compiled_is_scratch(t: &Terms, root: &CompiledClauses) -> bool {
    let mut found = false;
    root.for_each_done(&mut |d| found |= t.young(d.body.raw()));
    found
}

/// The clauses of a `funInv`/`primInv`, promoted only if any is scratch.
fn inverse(t: &mut Terms, inv: &mut crate::injectivity::FunctionInverse) {
    if let crate::injectivity::FunctionInverse::Inverse(m) = inv {
        let needs = m
            .iter()
            .any(|(_, cs)| cs.iter().any(|c| clause_is_scratch(t, c)));
        if needs {
            let m = std::rc::Rc::make_mut(m);
            for (_, cs) in m.iter_mut() {
                clauses(t, cs);
            }
        }
    }
}

pub fn defn(t: &mut Terms, d: &mut Defn) {
    let mut d = d;
    loop {
        match d {
            Defn::AbstractDefn(inner) => {
                d = &mut **inner;
                continue;
            }
            Defn::Function(fd) => {
                clauses(t, &mut fd.clauses);
                inverse(t, &mut fd.inv);
            }
            Defn::Primitive(pd) => {
                clauses(t, &mut pd.clauses);
                inverse(t, &mut pd.inv);
            }
            Defn::Datatype(dd) => {
                if let Some(c) = dd.clause.as_mut() {
                    clause(t, c);
                }
            }
            Defn::Record(rd) => {
                if let Some(c) = rd.clause.as_mut() {
                    clause(t, c);
                }
                tele(t, &mut rd.tel);
            }
            Defn::Axiom { .. }
            | Defn::DataOrRecSig { .. }
            | Defn::GeneralizableVar { .. }
            | Defn::Constructor(_) => {}
        }
        return;
    }
}

/// A cheap root-level test, used to avoid cloning a shared inversion map.
fn clause_is_scratch(t: &Terms, c: &Clause) -> bool {
    c.body.is_some_and(|b| t.young(b.raw()))
        || c.tel.entries.iter().any(|e| t.young_dom(e.dom))
        || c.ty.as_ref().is_some_and(|a| t.young(a.thing.term.raw()) || t.young(a.thing.sort.raw()))
        || c.named_pats.iter().any(|p| pattern_is_scratch(t, &p.thing.thing))
}

fn pattern_is_scratch<X>(t: &Terms, root: &Pattern<X>) -> bool {
    let mut stack: Vec<&Pattern<X>> = vec![root];
    while let Some(p) = stack.pop() {
        match p {
            Pattern::VarP(..) | Pattern::LitP(..) | Pattern::ProjP(..) => {}
            Pattern::DotP(_, u) => {
                if t.young(u.raw()) {
                    return true;
                }
            }
            Pattern::IApplyP(_, x, y, _) => {
                if t.young(x.raw()) || t.young(y.raw()) {
                    return true;
                }
            }
            Pattern::ConP(_, ci, args) => {
                if ci
                    .ty
                    .as_ref()
                    .is_some_and(|a| t.young(a.thing.term.raw()) || t.young(a.thing.sort.raw()))
                {
                    return true;
                }
                stack.extend(args.iter().map(|a| &a.thing.thing));
            }
            Pattern::DefP(_, _, args) => stack.extend(args.iter().map(|a| &a.thing.thing)),
        }
    }
    false
}

/// Does a substitution chain hold a scratch handle at or above the floor?
/// Stops at the first young node without reading it, so it is safe to ask of
/// a chain whose young part has already been reclaimed.
#[must_use]
pub fn subst_is_scratch(t: &Terms, root: SubstId) -> bool {
    // A worklist, not a loop: a pending composition (`Subst::Compose`, lazy
    // mode) has two halves.
    let mut work: Vec<SubstId> = vec![root];
    while let Some(s) = work.pop() {
        if t.young_subst(s) {
            return true;
        }
        // A persistent node holds no scratch child (checked where it is
        // allocated), so its chain need not be walked.
        if s.0 & crate::syntax_internal::SCRATCH_BIT == 0 {
            continue;
        }
        match t.subst(s) {
            Subst::IdS | Subst::EmptyS => {}
            Subst::Cons { terms, tail } => {
                if t.young_subst_run(terms) || t.subst_run(terms).iter().any(|u| t.young(u.raw()))
                {
                    return true;
                }
                work.push(tail);
            }
            Subst::Compose { outer, inner } => {
                work.push(outer);
                work.push(inner);
            }
            Subst::Strengthen { tail, .. } | Subst::Wk { tail, .. } | Subst::Lift { tail, .. } => {
                work.push(tail);
            }
        }
    }
    false
}

/// A persistent-tier substitution with every term it mentions persistent:
/// the same substitution when it already is one, otherwise a rebuilt chain.
pub fn subst(t: &mut Terms, root: SubstId) -> SubstId {
    // Below the floor: older than every young node, so (a node never points
    // at a younger one) nothing it reaches needs promoting.  This is the
    // common case -- `Checkpoints::promote_since` revisits every checkpoint
    // since its mark, already-promoted ones included -- and it must not
    // allocate: `Succeed/Issue4044` (5000 nested lambdas) spent most of its
    // time collecting and uncomposing chains that were already persistent.
    if !t.young_subst(root) {
        return root;
    }
    // A pending composition (lazy mode) is carried out first: the
    // persistent tier never holds a `Subst::Compose`.
    let root = if t.subst_mode().is_lazy() { uncompose(t, root) } else { root };
    // Collect the chain, outermost first.
    let mut chain: Vec<Subst> = Vec::new();
    let mut s = root;
    let mut scratch = false;
    loop {
        scratch |= t.young_subst(s);
        let node = t.subst(s);
        chain.push(node);
        match node {
            Subst::IdS | Subst::EmptyS => break,
            Subst::Cons { terms, tail } => {
                scratch |= t.subst_run(terms).iter().any(|u| t.young(u.raw()));
                s = tail;
            }
            Subst::Compose { .. } => unreachable!("uncompose removed every Compose"),
            Subst::Strengthen { tail, .. } | Subst::Wk { tail, .. } | Subst::Lift { tail, .. } => {
                s = tail;
            }
        }
    }
    if !scratch {
        return root;
    }
    // Rebuild innermost first.
    let mut out = match chain.pop() {
        Some(Subst::EmptyS) => t.push_subst_persistent(Subst::EmptyS),
        _ => SubstId::ID,
    };
    while let Some(node) = chain.pop() {
        out = match node {
            Subst::IdS | Subst::EmptyS => out,
            Subst::Cons { terms, .. } => {
                let us: Vec<TermId> = t.subst_run(terms).to_vec();
                let us: Vec<TermId> = us.into_iter().map(|u| t.promote(u).get()).collect();
                let run = t.push_subst_run_persistent(&us);
                t.push_subst_persistent(Subst::Cons { terms: run, tail: out })
            }
            Subst::Strengthen { n, .. } => t.push_subst_persistent(Subst::Strengthen { n, tail: out }),
            Subst::Wk { n, .. } => t.push_subst_persistent(Subst::Wk { n, tail: out }),
            Subst::Lift { n, .. } => t.push_subst_persistent(Subst::Lift { n, tail: out }),
            Subst::Compose { .. } => unreachable!("uncompose removed every Compose"),
        };
    }
    out
}

/// The same substitution with no [`Subst::Compose`] anywhere in its chain:
/// each pending composition is carried out by the eager
/// [`crate::substitute::compose_subst`] (whose result may hold a composition
/// again, in its `outer` half, so this repeats until none is left).
pub fn uncompose(t: &mut Terms, root: SubstId) -> SubstId {
    use crate::syntax_internal::Tier;
    // The chain down to the first composition, outermost first.
    let mut prefix: Vec<Subst> = Vec::new();
    let mut root = root;
    'again: loop {
    prefix.clear();
    let mut s = root;
    loop {
        match t.subst(s) {
            Subst::IdS | Subst::EmptyS => return root,
            node @ (Subst::Cons { tail, .. }
            | Subst::Strengthen { tail, .. }
            | Subst::Wk { tail, .. }
            | Subst::Lift { tail, .. }) => {
                prefix.push(node);
                s = tail;
            }
            Subst::Compose { outer, inner } => {
                let c = crate::substitute::compose_subst(t, Tier::Scratch, outer, inner);
                // Rebuild the prefix over the composed tail, then look again.
                let mut out = c;
                while let Some(node) = prefix.pop() {
                    out = match node {
                        Subst::Cons { terms, .. } => t.push_subst(Subst::Cons { terms, tail: out }),
                        Subst::Strengthen { n, .. } => t.push_subst(Subst::Strengthen { n, tail: out }),
                        Subst::Wk { n, .. } => t.push_subst(Subst::Wk { n, tail: out }),
                        Subst::Lift { n, .. } => t.push_subst(Subst::Lift { n, tail: out }),
                        _ => unreachable!(),
                    };
                }
                root = out;
                continue 'again;
            }
        }
    }
    }
}

/// Is scratch reclamation on?  `RAGDA_NO_RECLAIM` turns it off, for
/// measurement and as a kill switch.  Read once.
#[must_use]
pub fn reclaim_enabled() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RAGDA_NO_RECLAIM").is_none())
}

/// A journaled definition patch (an `Undo::DefField`'s old value): the
/// variants that carry bare handles.
pub fn patch(t: &mut Terms, p: &mut crate::monad::state::DefnPatch) {
    use crate::monad::state::DefnPatch;
    match p {
        DefnPatch::FunClauses(cs) => clauses(t, cs),
        DefnPatch::RecTel(tel) => tele(t, tel),
        DefnPatch::TheDef(d) => defn(t, d),
        _ => {}
    }
}

/// `RAGDA_MEM_CENSUS=1`: print an arena census each time live scratch grows
/// by a tenth past its previous peak.  A diagnostic only (stderr).
pub fn census(t: &Terms) {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    if !*ON.get_or_init(|| std::env::var_os("RAGDA_MEM_CENSUS").is_some()) {
        return;
    }
    thread_local! { static PEAK: std::cell::Cell<usize> = const { std::cell::Cell::new(0) }; }
    let live = t.scratch_live().0;
    PEAK.with(|p| {
        if live > p.get() + p.get() / 10 + 10_000 {
            p.set(live);
            let rss = std::fs::read_to_string("/proc/self/statm")
                .ok()
                .and_then(|x| x.split_whitespace().nth(1).and_then(|v| v.parse::<u64>().ok()))
                .unwrap_or(0)
                * 4;
            eprintln!("[census] rss_kb={rss} {}", t.census());
            // `RAGDA_MEM_BT=<n>`: backtrace once live scratch passes n nodes
            // (default 20M when the value is not a number).
            let bt_at = std::env::var("RAGDA_MEM_BT")
                .ok()
                .map(|s| s.parse::<usize>().unwrap_or(20_000_000));
            if bt_at.is_some_and(|n| live > n) {
                eprintln!("[census-bt]\n{}", std::backtrace::Backtrace::force_capture());
            }
        }
    });
}

/// Is the scratch built since `mark` worth a reclamation?  Promotion and
/// reclamation cost little each, but the leaf comparisons are numerous and
/// small, and every reclamation leaves a hole; below this many nodes the
/// region is left to the enclosing reclamation point.
pub const RECLAIM_MIN_NODES: u32 = 1 << 14;

#[must_use]
pub fn worth_reclaiming(t: &Terms, mark: crate::syntax_internal::ScratchMark) -> bool {
    t.scratch_mark().nodes.saturating_sub(mark.nodes) >= RECLAIM_MIN_NODES
}

/// Current resident set size in KB, from `/proc/self/statm` (0 if unknown).
#[must_use]
pub fn rss_kb() -> u64 {
    std::fs::read_to_string("/proc/self/statm")
        .ok()
        .and_then(|x| x.split_whitespace().nth(1).and_then(|v| v.parse::<u64>().ok()))
        .unwrap_or(0)
        * 4
}

/// Is `RAGDA_MEM_CENSUS` set?  Read once.
#[must_use]
pub fn census_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("RAGDA_MEM_CENSUS").is_some())
}

/// `RAGDA_MEM_CENSUS`: what one declaration cost, printed when it allocated
/// at least 2^20 scratch nodes.  `before` is `(scratch_nodes_hw, meta_count)`
/// taken before the declaration.
pub fn decl_census(
    st: &crate::monad::state::TCState,
    before: (usize, usize),
    d: &agda_syntax::abstract_syntax::Declaration,
    ok: bool,
) {
    use agda_syntax::position::HasRange;
    let grew = st.terms.scratch_nodes_hw().saturating_sub(before.0);
    if grew < 1 << 20 {
        return;
    }
    // A `mutual` block the nicifier made has no range of its own; report the
    // first member that has one.
    let line = match d {
        agda_syntax::abstract_syntax::Declaration::Mutual(m) => {
            m.decls.iter().find_map(|x| x.range().start())
        }
        _ => d.range().start(),
    }
    .map_or(0, |p| p.line);
    eprintln!(
        "[decl] line={line} scratch_alloc={grew} metas={} rss_kb={} ok={ok}",
        st.meta_count().saturating_sub(before.1),
        rss_kb(),
    );
}

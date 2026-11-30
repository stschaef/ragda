//! Lazy substitution against eager: deferring agrees with eager substitution,
//! the deferred bound is sound, and a cut clears the memos it frees.

use super::*;
use crate::substitute::{cons_s, parallel_s, raise_s};
use crate::syntax_internal::{ArgInfoId, NamedNameId, QNameId, Univ};
use agda_syntax::common::default_arg_info;

fn lazy_terms() -> (Terms, ArgInfoId) {
    let mut t = Terms::new();
    t.set_subst_mode(SubstMode::Lazy);
    let i = t.intern_arg_info(default_arg_info());
    (t, i)
}

const REC_CON: QNameId = QNameId(20);
const REC_FST: QNameId = QNameId(21);
const REC_SND: QNameId = QNameId(22);

/// Register a record `pair` with fields `fst`, `snd`, so that [`gen`] also
/// builds record values and projection redexes, which substitution reduces
/// (`defApp`'s `canProject`).
fn with_record(t: &mut Terms) {
    use agda_syntax::common::{Arg, DataOrRecord, Induction, PatternOrCopattern};
    t.intern_con_head(crate::syntax_internal::ConHead {
        name: REC_CON,
        data_record: DataOrRecord::IsRecord(PatternOrCopattern::CopatternMatching),
        inductive: Induction::Inductive,
        fields: Box::new([Arg::new(default_arg_info(), REC_FST), Arg::new(default_arg_info(), REC_SND)]),
    });
}

/// A tiny deterministic generator (no dev-dependency needed).
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as u32
    }
    fn below(&mut self, n: u32) -> u32 {
        self.next() % n.max(1)
    }
}

/// A random term over `ctx` free variables, `tier` as given.
fn gen_term(t: &mut Terms, r: &mut Rng, i: ArgInfoId, tier: Tier, ctx: u32, depth: u32) -> TermId {
    gen(t, r, i, tier, ctx, depth, true)
}

/// `pi_ok`: may the head be a `Pi`?  Not where the term can end up applied
/// (a substitution entry, a lambda body, a `DontCare` payload).
fn gen(t: &mut Terms, r: &mut Rng, i: ArgInfoId, tier: Tier, ctx: u32, depth: u32, pi_ok: bool) -> TermId {
    // Projection redexes and record values only once `with_record` has
    // registered the record (other tests keep their random streams).
    let rec = t.lookup_con_head(REC_CON);
    let kinds = if rec.is_some() { 9 } else { 7 };
    let mut k = if depth == 0 { r.below(2) } else { r.below(kinds) };
    if k == 5 && !pi_ok {
        k = 3;
    }
    match k {
        // Record values and projections over atoms only (a variable or a
        // name): a lambda among them can build a looping beta-redex.
        7 => {
            // `pair a b`, a component sometimes the constant function
            // `λ _ → f`, which drops whatever it is applied to (and loops
            // on nothing).
            let es: Vec<Elim> = (0..2)
                .map(|_| {
                    let u = if r.below(3) == 0 {
                        let d = t.def(tier, QNameId(r.below(3)), &[]);
                        t.lam(tier, i, Abs { name: agda_utils::intern("_"), kind: AbsKind::Abs, body: d })
                    } else {
                        gen(t, r, i, tier, ctx, 0, false)
                    };
                    Elim::Apply(i, u)
                })
                .collect();
            t.con(tier, rec.unwrap(), agda_syntax::common::ConOrigin::ConOSystem, &es)
        }
        8 => {
            // `fst a es` / `snd a es`, `a` a record value or an atom.
            let f = if r.below(2) == 0 { REC_FST } else { REC_SND };
            let a = if r.below(2) == 0 {
                let es: Vec<Elim> =
                    (0..2).map(|_| Elim::Apply(i, gen(t, r, i, tier, ctx, 0, false))).collect();
                t.con(tier, rec.unwrap(), agda_syntax::common::ConOrigin::ConOSystem, &es)
            } else {
                gen(t, r, i, tier, ctx, 0, false)
            };
            let n = r.below(2);
            let mut es: Vec<Elim> = vec![Elim::Apply(i, a)];
            es.extend((0..n).map(|_| Elim::Apply(i, gen(t, r, i, tier, ctx, 0, false))));
            t.def(tier, f, &es)
        }
        0 if ctx > 0 => {
            let v = r.below(ctx);
            t.var(tier, v, &[])
        }
        0 | 1 => t.def(tier, QNameId(r.below(3)), &[]),
        2 if ctx > 0 => {
            let v = r.below(ctx);
            let n = 1 + r.below(2);
            let es: Vec<Elim> =
                (0..n).map(|_| Elim::Apply(i, gen(t, r, i, tier, ctx, depth - 1, false))).collect();
            t.var(tier, v, &es)
        }
        2 | 3 => {
            let n = r.below(3);
            let es: Vec<Elim> =
                (0..n).map(|_| Elim::Apply(i, gen_term(t, r, i, tier, ctx, depth - 1))).collect();
            t.def(tier, QNameId(r.below(3)), &es)
        }
        4 => {
            let body = gen(t, r, i, tier, ctx + 1, depth - 1, false);
            let kind = if r.below(4) == 0 && t.loose(body) == 0 { AbsKind::NoAbs } else { AbsKind::Abs };
            t.lam(tier, i, Abs { name: agda_utils::intern("x"), kind, body })
        }
        5 => {
            let lv = t.closed_level(tier, 0);
            let s = t.univ_sort(tier, Univ::UType, lv);
            let a = gen_term(t, r, i, tier, ctx, depth - 1);
            let d = t.alloc_dom(
                tier,
                Dom { info: i, name: NamedNameId::NONE, is_finite: false, tactic: None, sort: Some(s), value: a },
            );
            let b = gen_term(t, r, i, tier, ctx + 1, depth - 1);
            t.pi(tier, d, Abs::abs(agda_utils::intern("y"), Type { sort: s, term: b }))
        }
        _ => {
            let u = gen(t, r, i, tier, ctx, depth - 1, false);
            t.dont_care(tier, u)
        }
    }
}

/// A random substitution from a context of `to` variables into one of
/// `from` variables (`from |- rho : to`), built from the constructors
/// `defer` composes.
fn gen_subst(t: &mut Terms, r: &mut Rng, i: ArgInfoId, from: u32, to: u32, depth: u32) -> SubstId {
    match if depth == 0 { 0 } else { r.below(4) } {
        0 => {
            // Never a `Pi` at the top: a variable it replaces may be applied.
            let us: Vec<TermId> = (0..to)
                .map(|_| loop {
                    let u = gen(t, r, i, Tier::Scratch, from, 2, false);
                    if !matches!(t.view(u), Term::Pi(..)) {
                        break u;
                    }
                })
                .collect();
            if to == 0 {
                raise_s(t, from)
            } else {
                let rho = parallel_s(t, &us);
                // `parallelS us` maps `to` vars and then raises by 0: lift the
                // tail so it targets `from`.
                let _ = rho;
                let mut s = raise_s(t, from);
                for &u in us.iter().rev() {
                    s = cons_s(t, u, s);
                }
                s
            }
        }
        1 => {
            // Wk n: from = to + n.
            let n = r.below(3);
            let inner = gen_subst(t, r, i, from.saturating_sub(n), to, depth - 1);
            if from >= n { crate::substitute::wk_s(t, n, inner) } else { inner }
        }
        2 if to > 0 && from > 0 => {
            // Lift 1.
            let inner = gen_subst(t, r, i, from - 1, to - 1, depth - 1);
            lift_s(t, 1, inner)
        }
        _ => {
            // A composition of two.
            let mid = r.below(4);
            let s1 = gen_subst(t, r, i, from, mid, depth - 1);
            let s2 = gen_subst(t, r, i, mid, to, depth - 1);
            crate::substitute::compose_subst(t, Tier::Scratch, s1, s2)
        }
    }
}

/// Structural equality through `view`, including binder kinds and
/// every spine, ignoring handle identity.
fn same(t: &mut Terms, a: TermId, b: TermId) -> bool {
    let mut work = vec![(a, b)];
    while let Some((a, b)) = work.pop() {
        if a == b {
            continue;
        }
        let (va, vb) = (t.view(a), t.view(b));
        let sa: Vec<Elim> = t.spine(a).to_vec();
        let sb: Vec<Elim> = t.spine(b).to_vec();
        let ok = match (va, vb) {
            (Term::Var(i, _), Term::Var(j, _)) => i == j,
            (Term::Def(f, _), Term::Def(g, _)) => f == g,
            (Term::Lam(i, x), Term::Lam(j, y)) => {
                work.push((x.body, y.body));
                i == j && x.kind == y.kind
            }
            (Term::Pi(d, x), Term::Pi(e, y)) => {
                let (dv, ev) = (t.dom(d).value, t.dom(e).value);
                work.push((dv, ev));
                work.push((x.body.term, y.body.term));
                x.kind == y.kind
            }
            (Term::DontCare(x), Term::DontCare(y)) => {
                work.push((x, y));
                true
            }
            _ => false,
        };
        if !ok || sa.len() != sb.len() {
            return false;
        }
        for (x, y) in sa.iter().zip(&sb) {
            match (x, y) {
                (Elim::Apply(i, u), Elim::Apply(j, v)) if i == j => work.push((*u, *v)),
                _ => return false,
            }
        }
    }
    true
}

/// `materialise (defer rho t)` is `apply_subst_term rho t`, and the
/// deferred bound is sound, on random terms and substitutions.
#[test]
fn deferred_substitution_agrees_with_eager() {
    let (mut t, i) = lazy_terms();
    let mut r = Rng(0x5eed);
    for round in 0..3000 {
        let tier = if round % 3 == 0 { Tier::Persistent } else { Tier::Scratch };
        let to = r.below(4);
        let from = r.below(4);
        let body = gen_term(&mut t, &mut r, i, tier, to, 4);
        let rho = gen_subst(&mut t, &mut r, i, from, to, 3);
        let lazy = defer(&mut t, rho, body);
        // Apply a second substitution on top, half the time, to exercise
        // composition.
        let (lazy, eager) = if r.below(2) == 0 {
            let to2 = from;
            let from2 = r.below(4);
            let sg = gen_subst(&mut t, &mut r, i, from2, to2, 2);
            let lazy2 = defer(&mut t, sg, lazy);
            let e1 = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
            let e2 = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, sg, e1);
            (lazy2, e2)
        } else {
            (lazy, crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body))
        };
        // The generated substitutions may hold deferred terms themselves
        // (`compose_subst` substitutes through `apply_subst_term`, which
        // defers in lazy mode, step 5), so the eager reference's bound is
        // exact only once it is materialised too.
        let eager = t.materialise(eager);
        let bound = t.loose(lazy);
        let m = t.materialise(lazy);
        assert!(!t.is_lazy_raw(m.raw()), "round {round}: materialise left a deferred node");
        assert!(same(&mut t, m, eager), "round {round}: lazy and eager substitution disagree");
        assert_eq!(t.loose(m), t.loose(eager), "round {round}: materialised bound is not exact");
        assert!(
            bound == LOOSE_UNKNOWN || bound >= t.loose(eager),
            "round {round}: deferred bound {bound} below the exact {}",
            t.loose(eager)
        );
    }
}

/// `free_in_ignoring_sorts_ty` on `defer (liftS m rho) body`, which reads
/// through the deferred node without forcing it for an index below `m`,
/// agrees with `freeInIgnoringSorts` asked of the eagerly substituted term,
/// for every index, and so does the read-through alone where it decides
/// (at least 500 rounds).  The generated terms include applied variables whose
/// images are lambdas or record values, and projection redexes, where
/// substitution reduces and may drop an occurrence.
#[test]
fn free_in_through_a_lifted_deferred_node_agrees_with_eager() {
    let (mut t, i) = lazy_terms();
    with_record(&mut t);
    let lv = t.closed_level(Tier::Persistent, 0);
    let s = t.univ_sort(Tier::Persistent, Univ::UType, lv);
    let mut r = Rng(0xf1ef);
    let mut read_through = 0;
    for round in 0..8000 {
        let tier = if round % 3 == 0 { Tier::Persistent } else { Tier::Scratch };
        let m = 1 + r.below(2);
        let to = r.below(3);
        let from = r.below(3);
        let body = gen_term(&mut t, &mut r, i, tier, to + m, 3);
        let inner = gen_subst(&mut t, &mut r, i, from, to, 2);
        let rho = lift_s(&mut t, m, inner);
        // One index per round, asked before anything forces the node;
        // mostly one below `m`, which is what the read-through answers.
        let k = if r.below(4) == 0 { r.below(from + m + 1) } else { r.below(m) };
        let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
        let eager = t.materialise(eager);
        let e = crate::free::free_in_ignoring_sorts(&mut t, k, &Type { sort: s, term: eager });
        // The read-through alone, on a fresh deferred node, when it decides.
        let probe = defer(&mut t, rho, body);
        if let Some(b) = crate::free::free_in_lifted_read_through(&mut t, k, probe) {
            read_through += 1;
            assert_eq!(b, e, "round {round}, k {k}: read-through freeInIgnoringSorts");
        }
        let lazy = defer(&mut t, rho, body);
        let a = crate::free::free_in_ignoring_sorts_ty(&mut t, k, &Type { sort: s, term: lazy });
        assert_eq!(a, e, "round {round}, k {k}: freeInIgnoringSorts");
    }
    assert!(read_through > 500, "only {read_through} queries were decided by the read-through");
}

/// `peek_deferred_pi` of `defer rho (Pi d cod)` gives the pieces of the
/// forced node: the same domain, the codomain term once deferred under
/// `cod_rho`, and the same sort once substituted by `cod_rho`; and
/// `defer_flat` (with or without a deferred node underneath) denotes the
/// eager substitution.
#[test]
fn reading_a_deferred_pi_agrees_with_forcing_it() {
    let (mut t, i) = lazy_terms();
    let mut r = Rng(0x9e11);
    let mut peeked = 0;
    for round in 0..3000 {
        let tier = if round % 3 == 0 { Tier::Persistent } else { Tier::Scratch };
        let to = r.below(4);
        let from = r.below(4);
        let body = loop {
            let b = gen_term(&mut t, &mut r, i, tier, to, 4);
            if matches!(t.term(b), Term::Pi(..)) || r.below(4) == 0 {
                break b;
            }
        };
        let rho = gen_subst(&mut t, &mut r, i, from, to, 3);
        let lazy = defer(&mut t, rho, body);
        if let Some(p) = peek_deferred_pi(&mut t, lazy) {
            peeked += 1;
            let forced = t.force(lazy);
            let Term::Pi(d, cod) = t.term(forced) else { panic!("round {round}: not a Pi") };
            let (dv, pv) = (t.dom(d).value, t.dom(p.dom).value);
            let (dv, pv) = (t.materialise(dv), t.materialise(pv));
            assert!(same(&mut t, dv, pv), "round {round}: domains disagree");
            let (ds, ps) = (t.dom(d).sort.unwrap(), t.dom(p.dom).sort.unwrap());
            let (ds, ps) = (t.force_sort(ds), t.force_sort(ps));
            assert!(crate::rules::with::equal_sy_sort(&t, ds, ps), "round {round}: domain sorts");
            assert_eq!(cod.kind, p.kind, "round {round}: binders");
            let ct = defer(&mut t, p.cod_rho, p.cod_term);
            let (ct, ft) = (t.materialise(ct), t.materialise(cod.body.term));
            assert!(same(&mut t, ct, ft), "round {round}: codomains disagree");
            let s = crate::substitute::apply_subst_sort(&mut t, Tier::Scratch, p.cod_rho, p.cod_sort);
            let cs = t.force_sort(cod.body.sort);
            assert!(crate::rules::with::equal_sy_sort(&t, s, cs), "round {round}: codomain sorts");
        }
        // `defer_flat` over the deferred node and over the body.
        let from2 = r.below(4);
        let sg = gen_subst(&mut t, &mut r, i, from2, from, 2);
        let eager = {
            let e1 = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
            let e2 = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, sg, e1);
            t.materialise(e2)
        };
        let lazy2 = defer(&mut t, rho, body);
        let f = defer_flat(&mut t, sg, lazy2);
        let f = t.materialise(f);
        assert!(same(&mut t, f, eager), "round {round}: defer_flat disagrees with eager");
    }
    assert!(peeked > 300, "only {peeked} rounds read a deferred Pi");
}

/// The two places where substitution drops an occurrence, by hand:
/// `fst y x` and `y x` under `liftS 1 [y := pair (λ _ → f) f]` and
/// `liftS 1 [y := λ _ → f]` both lose `x` (index 0).  The read-through
/// must not answer "free"; an image that only extends a spine keeps it.
#[test]
fn the_read_through_gives_up_where_substitution_reduces() {
    let (mut t, i) = lazy_terms();
    with_record(&mut t);
    let lv = t.closed_level(Tier::Persistent, 0);
    let s = t.univ_sort(Tier::Persistent, Univ::UType, lv);
    let p = Tier::Persistent;
    let f = t.def(p, QNameId(0), &[]);
    let k = t.lam(p, i, Abs { name: agda_utils::intern("_"), kind: AbsKind::Abs, body: f });
    let pair = t.lookup_con_head(REC_CON).unwrap();
    let pr = t.con(p, pair, agda_syntax::common::ConOrigin::ConOSystem, &[Elim::Apply(i, k), Elim::Apply(i, f)]);
    let x = t.var(p, 0, &[]);
    let y = t.var(p, 1, &[]);
    let proj = t.def(p, REC_FST, &[Elim::Apply(i, y), Elim::Apply(i, x)]);
    let app = t.var(p, 1, &[Elim::Apply(i, x)]);
    let g = t.var(p, 5, &[]);
    for (body, image, kept) in [(proj, pr, false), (app, k, false), (app, g, true), (proj, g, true)] {
        let id = raise_s(&mut t, 0);
        let sg = cons_s(&mut t, image, id);
        let rho = lift_s(&mut t, 1, sg);
        let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
        let eager = t.materialise(eager);
        let e = crate::free::free_in_ignoring_sorts(&mut t, 0, &Type { sort: s, term: eager });
        assert_eq!(e, kept);
        let d = defer(&mut t, rho, body);
        let r = crate::free::free_in_lifted_read_through(&mut t, 0, d);
        assert!(r.is_none() || r == Some(e), "read-through {r:?}, eager {e}");
        if kept {
            assert_eq!(r, Some(true), "a neutral image should be read through");
        }
    }
}

/// Eager mode builds no deferred node.
#[test]
fn eager_mode_defers_nothing() {
    let mut t = Terms::new();
    t.set_subst_mode(SubstMode::Eager);
    let i = t.intern_arg_info(default_arg_info());
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let r = defer(&mut t, w, f);
    assert!(!t.is_deferred(r));
    assert!(!t.is_lazy_raw(r.raw()));
}

/// Forcing memoises: the same handle forces to the same handle.
#[test]
fn forcing_is_memoised() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let d = defer(&mut t, w, f);
    assert!(t.is_deferred(d));
    let a = t.force(d);
    let hw = t.scratch_nodes_hw();
    let b = t.force(d);
    // The slot now holds the result: forcing again builds nothing,
    // and reads the same node as the first force returned.
    assert_eq!(t.scratch_nodes_hw(), hw);
    assert_eq!(b, d);
    assert_eq!(t.term(a), t.term(b));
    assert_eq!(t.resolve(d), d);
}

/// Reading an unforced deferred node through `&Terms` panics with the typed
/// `UnforcedRead` payload (which the command line turns into exit 86); it
/// is never misread as some other term.
#[test]
fn an_unforced_read_panics() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let d = defer(&mut t, w, f);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = t.term(d);
    }));
    let payload = r.expect_err("an unforced read must not return");
    let u = payload
        .downcast_ref::<crate::syntax_internal::UnforcedRead>()
        .expect("the payload is UnforcedRead");
    assert_eq!(u.raw, d.raw());
}

/// Truncating between a deferred node and its memo clears the memo,
/// so the reused index can never be read as the forced term.
#[test]
fn truncation_below_a_memo_unforces() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let d = defer(&mut t, w, f);
    let mark = t.scratch_mark();
    let forced = t.force(d);
    // Forced in place: the slot reads as the forced term now; the
    // force hands out the result itself.
    assert_ne!(forced, d);
    assert!(!t.is_deferred(d));
    t.truncate_scratch(mark);
    // Reuse the indices with something unrelated.
    let _junk = t.def(Tier::Scratch, QNameId(7), &[]);
    assert!(t.is_deferred(d));
    let again = t.force(d);
    match t.term(again) {
        Term::Def(q, es) => {
            assert_eq!(q, QNameId(0));
            assert_eq!(es.len(), 1);
        }
        other => panic!("re-forced to {other:?}"),
    }
}

/// A force whose memo is older than the deferred node is not logged and
/// survives truncation; one whose memo is younger is.
#[test]
fn the_force_log_keeps_its_suffix_order() {
    let (mut t, i) = lazy_terms();
    let mut ds = Vec::new();
    for k in 0..20 {
        let v = t.var(Tier::Scratch, k % 3, &[]);
        let f = t.def(Tier::Scratch, QNameId(k), &[Elim::Apply(i, v)]);
        let w = raise_s(&mut t, 1 + k % 2);
        ds.push(defer(&mut t, w, f));
    }
    let mark = t.scratch_mark();
    // Force in an order other than allocation order.
    for k in [5usize, 2, 19, 0, 11] {
        t.force(ds[k]);
    }
    t.truncate_scratch(mark);
    for &d in &ds {
        assert_eq!(t.raw_node(d.raw()).c, 0, "a memo above the mark survived");
    }
}

/// Promotion materialises: the persistent tier never sees a deferred node.
#[test]
fn promotion_materialises() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let v1 = t.var(Tier::Scratch, 1, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0), Elim::Apply(i, v1)]);
    let w = raise_s(&mut t, 3);
    let d = defer(&mut t, w, f);
    let g = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, d)]);
    assert!(t.is_lazy_raw(g.raw()));
    let p = t.promote(g).get();
    assert!(!p.is_scratch());
    t.audit_persistent_tier();
    let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, w, f);
    let eager_g = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, eager)]);
    assert!(same(&mut t, p, eager_g));
}

/// A substitution applied to an unforced deferred node composes: the body
/// of the result is the original body, never another deferred node.
#[test]
fn composition_keeps_deferred_nodes_one_hop_deep() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let v1 = t.var(Tier::Scratch, 1, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0), Elim::Apply(i, v1)]);
    let mut x = f;
    for k in 1..10 {
        let w = raise_s(&mut t, k);
        x = defer(&mut t, w, x);
        let n = t.raw_node(x.raw());
        assert_eq!(n.tag, NodeTag::Deferred);
        assert_eq!(n.a, f.raw(), "deferred over deferred");
    }
    let eager = {
        let w = raise_s(&mut t, 45);
        crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, w, f)
    };
    let m = t.materialise(x);
    assert!(same(&mut t, m, eager));
}

/// A force overwrites the slot with its result, so the slot reads as
/// the forced term with no indirection.  The force hands out the result,
/// not the slot, and `materialise` of the slot is a fresh node: a cut can
/// restore the slot, and neither may then turn deferred under its holder.
#[test]
fn forcing_writes_the_slot_in_place() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let d = defer(&mut t, w, f);
    let mark = t.scratch_mark();
    let r = t.force(d);
    assert_ne!(r, d);
    assert_eq!(t.raw_node(d.raw()).tag, NodeTag::Def);
    assert!(t.is_lazy_raw(d.raw()), "a restorable slot counts as lazy");
    assert!(!t.is_lazy_raw(r.raw()));
    assert_eq!(t.loose(d), 3);
    let m = t.materialise(d);
    assert_ne!(m, d, "materialise never hands out a restorable slot");
    assert!(!t.is_lazy_raw(m.raw()));
    let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, w, f);
    assert!(same(&mut t, d, eager));
    assert!(same(&mut t, m, eager));
    // The cut restores the slot; it forces again to the same term.
    t.truncate_scratch(mark);
    assert!(t.is_deferred(d));
    let again = t.materialise(d);
    let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, w, f);
    assert!(same(&mut t, again, eager));
}


/// The collector restores slots forced in place before it traces,
/// both below its mark (not traced, so its contents would be freed under
/// it) and above (moved), and a survivor built over a slot's in-place
/// contents gets `FLAG_LAZY` back.
#[test]
fn collection_restores_slots_forced_in_place() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let below = defer(&mut t, w, f);
    let mark = t.scratch_mark();
    let above = defer(&mut t, w, f);
    let _garbage = t.def(Tier::Scratch, QNameId(9), &[Elim::Apply(i, v0)]);
    t.force(below);
    t.force(above);
    let parent = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, below), Elim::Apply(i, above)]);
    assert!(t.is_lazy_raw(parent.raw()), "built over restorable slots: lazy");
    let mut gc = t.gc_begin(mark).expect("a collection is possible");
    gc.root_term(parent);
    t.gc_unforce(&mut gc);
    assert!(t.is_deferred(below) && t.is_deferred(above), "restored before tracing");
    assert!(gc.trace(&t));
    gc.commit(&mut t);
    let p = gc.term(parent);
    assert!(t.is_lazy_raw(p.raw()), "the survivor's FLAG_LAZY was recomputed");
    let m = t.materialise(p);
    let e = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, w, f);
    let want = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, e), Elim::Apply(i, e)]);
    assert!(same(&mut t, m, want));
}

/// A strengthening over a deferred node whose substitution binds a variable
/// the body never mentions (`Cubical.Data.Nat.Coprime` panicked here in
/// lazy mode only).  Eager substitution applies the inner substitution to
/// the body first and never looks the strengthened variable up; lazy
/// composition must not look it up either (upstream's `lookupS rho 0 :# …`
/// is a lazy value).  Two shapes: the inner substitution is a `Lift`, and
/// it is a run whose unused entry is a bare variable.
#[test]
fn a_strengthening_composes_over_a_binding_the_body_does_not_use() {
    for shape in 0..2 {
        let (mut t, i) = lazy_terms();
        let v1 = t.var(Tier::Scratch, 1, &[]);
        let body = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v1), Elim::Apply(i, v1)]);
        let inner = if shape == 0 {
            // `Lift 1 (raiseS 1)`: 0 -> 0, k -> k + 1.
            let w = raise_s(&mut t, 1);
            crate::substitute::lift_s(&mut t, 1, w)
        } else {
            // `Var 0 :# raiseS 2`: 0 -> 0, k -> k + 1.
            let v0 = t.var(Tier::Scratch, 0, &[]);
            let w = raise_s(&mut t, 2);
            cons_s(&mut t, v0, w)
        };
        let d = defer(&mut t, inner, body);
        assert!(t.is_deferred(d), "shape {shape}: the fixture must stay deferred");
        // Variable 0 does not occur in `inner body`, so this is legitimate.
        let s = crate::substitute::strengthen_s(&mut t, 1, crate::substitute::id_s());
        let lazy = crate::substitute::apply_subst_term(&mut t, Tier::Scratch, s, d);
        let lazy = t.materialise(lazy);
        let e = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, inner, body);
        let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, s, e);
        assert!(same(&mut t, lazy, eager), "shape {shape}");
        let v1 = t.var(Tier::Scratch, 1, &[]);
        let want = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v1), Elim::Apply(i, v1)]);
        assert!(same(&mut t, eager, want), "shape {shape}");
    }
}

/// The other direction: a strengthening over a variable that *does* occur
/// is still an error once the occurrence is read.  A suspended lookup is a
/// refusal waiting to happen, never a term.
#[test]
#[should_panic(expected = "strengthening applied to a term with free variables")]
fn a_suspended_lookup_under_a_strengthening_panics_when_forced() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let body = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let s = crate::substitute::strengthen_s(&mut t, 1, crate::substitute::id_s());
    let d = crate::substitute::apply_subst_term(&mut t, Tier::Scratch, s, body);
    let _ = t.materialise(d);
}

/// One deferred node per `(body, rho)`: deferring the same pair again gives
/// the same handle, so a shared subterm stays shared.  And the memo is cut
/// with the arena: after a truncation has handed the deferred node's index
/// to an unrelated node, deferring the pair again must not return it.
#[test]
fn deferring_a_pair_twice_shares_the_node_until_a_cut_frees_it() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let v1 = t.var(Tier::Scratch, 1, &[]);
    let body = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0), Elim::Apply(i, v1)]);
    let rho = raise_s(&mut t, 3);
    let mark = t.scratch_mark();
    let d1 = defer(&mut t, rho, body);
    assert!(t.is_deferred(d1));
    let d2 = defer(&mut t, rho, body);
    assert_eq!(d1, d2, "the same pair was deferred into two nodes");
    // Forced through one handle, forced for the other.
    let _ = t.view(d1);
    assert_eq!(defer(&mut t, rho, body), d1);

    t.truncate_scratch(mark);
    // The freed index goes to something else entirely.
    let other = t.def(Tier::Scratch, QNameId(7), &[]);
    let d3 = defer(&mut t, rho, body);
    assert_ne!(d3, other, "a stale memo entry named a reused index");
    let got = t.materialise(d3);
    let want = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
    assert!(same(&mut t, got, want));

    // A reclamation (indices not reused) drops the entry as well: the old
    // node is a hole, and reading it would panic.
    let body2 = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, v1)]);
    let mark = t.scratch_mark();
    let d4 = defer(&mut t, rho, body2);
    assert!(t.is_deferred(d4));
    t.reclaim_scratch(mark);
    let d5 = defer(&mut t, rho, body2);
    assert_ne!(d5, d4, "a stale memo entry named a reclaimed node");
    let got = t.materialise(d5);
    let want = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body2);
    assert!(same(&mut t, got, want));
}

/// A force whose result is an *older* slot that was itself forced in place.
///
/// `set_memo` copies the result's fields into the forced slot.  When the
/// result is an older deferred slot `a` that an earlier force filled with
/// young nodes, the copy gives the newer slot `b` those young children too,
/// although `a` is older than `b`.  A cut between them restores `a` from the
/// force log and must restore `b` as well: otherwise `b` keeps handles into
/// the freed range (TypeTopology `DomainTheory.Basics.Curry`: "read of
/// reclaimed scratch slot" under `force_one`, or, once the indices are
/// re-used, an unrelated term read in silence).
#[test]
fn a_force_onto_an_older_forced_slot_is_restored_too() {
    let (mut t, i) = lazy_terms();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    // `a`: an ordinary deferred node.
    let a = defer(&mut t, w, f);
    // `b`: `Var 0` suspended under a substitution whose entry is `a`, as
    // `lookup_or_suspend` and a forced body that turns out to be a variable
    // both leave it.  Forcing it yields `a` itself.
    let rho = cons_s(&mut t, a, crate::substitute::id_s());
    let x0 = t.var(Tier::Scratch, 0, &[]);
    let b = t.alloc_deferred(x0, rho, u32::MAX);
    assert!(b.raw() > a.raw());
    let mark = t.scratch_mark();
    // `a` is forced in place: its slot now holds nodes above the mark.
    t.force(a);
    assert!(!t.is_deferred(a));
    // `b` is forced onto `a`'s contents.
    t.force(b);
    assert!(!t.is_deferred(b));
    t.truncate_scratch(mark);
    // Re-use the freed indices with something unrelated.
    for k in 0..8 {
        let _ = t.def(Tier::Scratch, QNameId(40 + k), &[]);
    }
    assert!(t.is_deferred(a), "the older slot is restored");
    assert!(t.is_deferred(b), "the newer slot that copied it is restored");
    let again = t.force(b);
    match t.term(again) {
        Term::Def(q, es) => {
            assert_eq!(q, QNameId(0));
            let es = t.elims(Tier::Scratch, es).to_vec();
            let [Elim::Apply(_, arg)] = es[..] else { panic!("one argument") };
            let arg = t.force(arg);
            assert!(matches!(t.term(arg), Term::Var(2, _)), "f (var 0) under raise 2");
        }
        other => panic!("re-forced to {other:?}"),
    }
}

/// The force log's key is never below the slot it restores.
///
/// `b` is forced onto the older slot `a`, whose own force is the last log
/// entry, at a key below `b`.  With `b`'s key taken from the result alone, a
/// cut that frees `b` (above the key) left `b`'s entry in the log, and the
/// next lower cut restored a slot that was already reclaimed: a write into a
/// hole (agda-categories `Categories.Functor.Monoidal.Properties` panicked
/// there).
#[test]
fn a_force_log_entry_goes_when_its_slot_goes() {
    let (mut t, i) = lazy_terms();
    let mark0 = t.scratch_mark();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let f = t.def(Tier::Scratch, QNameId(0), &[Elim::Apply(i, v0)]);
    let w = raise_s(&mut t, 2);
    let a = defer(&mut t, w, f);
    // `a` forced in place: logged at the index of its (younger) result.
    t.force(a);
    let rho = cons_s(&mut t, a, crate::substitute::id_s());
    let x0 = t.var(Tier::Scratch, 0, &[]);
    let mark1 = t.scratch_mark();
    // `b` is younger than everything `a` reaches.
    let b = t.alloc_deferred(x0, rho, u32::MAX);
    t.force(b);
    assert!(!t.is_deferred(b));
    // Frees `b`, and must drop its log entry with it.
    t.reclaim_scratch(mark1);
    // The lower cut pops what is left; before the fix that included `b`.
    t.reclaim_scratch(mark0);
}

/// `promote_state::subst` returns a substitution below the promotion floor
/// unchanged (it reaches nothing young), and still rebuilds a young one in
/// the persistent tier: a pending composition is carried out, its terms are
/// promoted, and the result survives the reclamation that follows.
#[test]
fn promoting_a_substitution_stops_at_the_floor_and_only_there() {
    let (mut t, i) = lazy_terms();
    let a = t.def(Tier::Scratch, QNameId(0), &[]);
    let old = cons_s(&mut t, a, crate::substitute::id_s());
    let mark = t.scratch_mark();
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let b = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, v0)]);
    let young = cons_s(&mut t, b, crate::substitute::id_s());
    let w = raise_s(&mut t, 2);
    let composed = compose_lazy(&mut t, w, young);
    assert!(matches!(t.subst(composed), Subst::Compose { .. }));

    t.set_floor(Some(mark));
    assert!(!t.young_subst(old) && t.young_subst(young) && t.young_subst(composed));
    assert_eq!(crate::promote_state::subst(&mut t, old), old, "below the floor: the same handle");
    let p = crate::promote_state::subst(&mut t, young);
    let pc = crate::promote_state::subst(&mut t, composed);
    t.set_floor(None);
    for s in [p, pc] {
        assert_eq!(s.0 & crate::syntax_internal::SCRATCH_BIT, 0, "a young substitution stayed scratch");
    }
    t.audit_persistent_tier();
    t.truncate_scratch(mark);
    // Read after the reclamation: `Var 0` under each.
    let x = t.var(Tier::Scratch, 0, &[]);
    let got = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, p, x);
    let v0 = t.var(Tier::Scratch, 0, &[]);
    let want = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, v0)]);
    assert!(same(&mut t, got, want));
    let got = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, pc, x);
    let v2 = t.var(Tier::Scratch, 2, &[]);
    let want = t.def(Tier::Scratch, QNameId(1), &[Elim::Apply(i, v2)]);
    assert!(same(&mut t, got, want));
}

/// `Set (x_k)`, a universe-polymorphic sort over variable `k`.
fn set_of_var(t: &mut Terms, tier: Tier, k: u32) -> SortId {
    let a = t.var(tier, k, &[]);
    let l = t.max_level(tier, 0, &[crate::syntax_internal::PlusLevel { n: 0, atom: a }]);
    t.univ_sort(tier, Univ::UType, l)
}

/// `f x_j`: no variable heads a spine, so substitution never beta-reduces
/// (a random image applied to a random argument can be a looping redex).
fn gen_def_of_var(t: &mut Terms, r: &mut Rng, i: ArgInfoId, tier: Tier, ctx: u32) -> TermId {
    let v = t.var(tier, r.below(ctx), &[]);
    t.def(tier, QNameId(r.below(3)), &[Elim::Apply(i, v)])
}

/// A `Pi` over `ctx` variables whose domain and codomain sorts mention
/// variables, so that substitution changes them.
fn gen_poly_pi(t: &mut Terms, r: &mut Rng, i: ArgInfoId, tier: Tier, ctx: u32) -> TermId {
    let ds = set_of_var(t, tier, r.below(ctx));
    let a = gen_def_of_var(t, r, i, tier, ctx);
    let d = t.alloc_dom(
        tier,
        Dom { info: i, name: NamedNameId::NONE, is_finite: false, tactic: None, sort: Some(ds), value: a },
    );
    let cs = set_of_var(t, tier, r.below(ctx + 1));
    let b = gen_def_of_var(t, r, i, tier, ctx + 1);
    t.pi(tier, d, Abs::abs(agda_utils::intern("y"), Type { sort: cs, term: b }))
}

fn is_deferred_sort(t: &Terms, s: SortId) -> bool {
    t.is_deferred(TermId::from_raw(s.raw()))
}

/// A forced `Pi`'s domain and codomain sorts are deferred, and
/// forcing them gives exactly the eager substitution's sorts, also after
/// `absApp`; materialise and promotion reach no deferred sort; an unforced
/// one is refused through `&Terms`, and `force_deep` makes it readable.
#[test]
fn deferred_sorts_agree_with_eager() {
    use crate::rules::with::equal_sy_sort;
    let (mut t, i) = lazy_terms();
    let mut r = Rng(0x50a7);
    let mut deferred = 0;
    for round in 0..2000 {
        let tier = if round % 3 == 0 { Tier::Persistent } else { Tier::Scratch };
        let to = 1 + r.below(3);
        let from = r.below(4);
        let body = gen_poly_pi(&mut t, &mut r, i, tier, to);
        let rho = gen_subst(&mut t, &mut r, i, from, to, 3);
        let eager = crate::substitute::apply_subst_term_eager(&mut t, Tier::Scratch, rho, body);
        let Term::Pi(ed, ecod) = t.view(eager) else { panic!("round {round}: eager not a Pi") };
        let lazy = defer(&mut t, rho, body);
        let Term::Pi(ld, lcod) = t.view(lazy) else { panic!("round {round}: lazy not a Pi") };
        let (es, ls) = (t.dom(ed).sort.unwrap(), t.dom(ld).sort.unwrap());
        let unforced = [ls, lcod.body.sort].into_iter().find(|&s| is_deferred_sort(&t, s));
        if let Some(s) = unforced {
            deferred += 1;
            let p = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let _ = t.sort(s);
            }));
            let e = p.expect_err("an unforced sort read must not return");
            assert!(e.downcast_ref::<crate::syntax_internal::UnforcedRead>().is_some());
        }
        let fs = t.force_sort(ls);
        assert!(equal_sy_sort(&t, es, fs), "round {round}: domain sorts");
        let fc = t.force_sort(lcod.body.sort);
        assert!(equal_sy_sort(&t, ecod.body.sort, fc), "round {round}: codomain sorts");
        // `absApp` of the codomain: its sort is deferred, and agrees.
        let u = gen(&mut t, &mut r, i, Tier::Scratch, from, 1, false);
        let one = crate::substitute::singleton_s(&mut t, u);
        let ea = crate::substitute::apply_subst_sort(&mut t, Tier::Scratch, one, ecod.body.sort);
        let la = crate::substitute::abs_app_ty(&mut t, Tier::Scratch, lcod, u);
        let las = t.force_sort(la.sort);
        assert!(equal_sy_sort(&t, ea, las), "round {round}: absApp sorts");
        // Materialise and promotion see no deferred sort.
        let lazy2 = defer(&mut t, rho, body);
        let m = t.materialise(lazy2);
        let Term::Pi(md, mcod) = t.term(m) else { panic!("round {round}: materialised not a Pi") };
        assert!(!is_deferred_sort(&t, t.dom(md).sort.unwrap()), "round {round}: materialised dom sort");
        assert!(!is_deferred_sort(&t, mcod.body.sort), "round {round}: materialised cod sort");
        let em = t.materialise(eager);
        assert_eq!(t.loose(m), t.loose(em), "round {round}: materialised bound");
        let lazy3 = defer(&mut t, rho, body);
        let _ = t.promote(lazy3);
        // `force_deep` makes the whole type readable through `&Terms`.
        let lazy4 = defer(&mut t, rho, body);
        t.force_deep(lazy4);
        let Term::Pi(d4, c4) = t.term(lazy4) else { panic!("round {round}: not a Pi") };
        let _ = t.sort(t.dom(d4).sort.unwrap());
        let _ = t.sort(c4.body.sort);
    }
    t.audit_persistent_tier();
    assert!(deferred > 500, "only {deferred} rounds deferred a sort");
}

/// A deferred sort is forced through an indirection, never in place;
/// a cut that frees the result clears the memo, and the slot forces again.
#[test]
fn a_cut_below_a_sort_memo_unforces_it() {
    let (mut t, _i) = lazy_terms();
    let s = set_of_var(&mut t, Tier::Scratch, 0);
    let w = raise_s(&mut t, 2);
    let d = defer_sort(&mut t, w, s);
    assert!(is_deferred_sort(&t, d));
    let mark = t.scratch_mark();
    let f = t.force_sort(d);
    assert_ne!(f, d);
    // Still a deferred node, read through its memo.
    assert!(is_deferred_sort(&t, d));
    assert_eq!(t.sort(d), t.sort(f));
    t.truncate_scratch(mark);
    assert_eq!(t.raw_node(d.raw()).c, 0, "the memo survived the cut");
    let _junk = t.def(Tier::Scratch, QNameId(7), &[]);
    let g = t.force_sort(d);
    let Sort::Univ(Univ::UType, l) = t.sort(g) else { panic!("re-forced to {:?}", t.sort(g)) };
    let ps = t.level_plus(l).to_vec();
    assert_eq!(ps.len(), 1);
    assert!(matches!(t.term(ps[0].atom), Term::Var(2, _)));
}

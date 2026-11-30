//! Tests for the evaluator.
//!
//! These are not shape assertions on a data structure: every one of them
//! compiles real clauses to a case tree with
//! [`crate::compiled_clause::compile_clauses`] and then runs the machine over
//! real arena terms.

use super::*;
use crate::compiled_clause::{compile_clauses, CompiledClauses};
use crate::monad::base::{AllowedReductions, Judgement, MetaInfo, MetaKind, MetaVariable};
use crate::monad::state::{
    Definition, Defn, FunctionData, FunctionFlags, Instantiation, Language, TCState,

};
use crate::syntax_internal::{
    Clause, ClauseRecursive, ConHead, DBPatVar, Pattern, PatternInfoId, Telescope, Type,
};
use agda_syntax::common::{
    default_arg_info, unnamed, Arg, Catchall, ConOrigin, DataOrRecord, ExpandedEllipsis,
    Induction, NamedArg,
};
use agda_syntax::position::Range;
use agda_utils::intern;

/* -------------------------------------------------------------------------- */
/* Fixture                                                                    */
/* -------------------------------------------------------------------------- */

struct Fix {
    st: TCState,
    info: ArgInfoId,
    /// A dummy type, good enough for every `Definition` here: nothing in the
    /// evaluator reads a definition's type.
    ty: Type,
}

fn fix() -> Fix {
    let mut st = TCState::new();
    let info = st.terms.intern_arg_info(default_arg_info());
    let l = st.terms.closed_level(Tier::Persistent, 0);
    let s = st
        .terms
        .univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
    let term = st.terms.sort_term(Tier::Persistent, s);
    Fix {
        st,
        info,
        ty: Type { sort: s, term },
    }
}

impl Fix {
    fn tc(&mut self) -> Tc<'_> {
        Tc::new(&mut self.st)
    }

    fn con_head(&mut self, name: u32, fields: &[u32], record: bool) -> ConHeadId {
        let ch = ConHead {
            name: QNameId(name),
            data_record: if record {
                DataOrRecord::IsRecord(agda_syntax::common::PatternOrCopattern::CopatternMatching)
            } else {
                DataOrRecord::IsData
            },
            inductive: Induction::Inductive,
            fields: fields
                .iter()
                .map(|f| Arg::new(default_arg_info(), QNameId(*f)))
                .collect(),
        };
        self.st.terms.intern_con_head(ch)
    }

    fn var(&mut self, i: u32) -> TermId {
        self.st.terms.var(Tier::Persistent, i, &[])
    }

    fn app(&mut self, head: TermId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        crate::substitute::apply_elims(&mut self.st.terms, Tier::Persistent, head, &es)
    }

    fn def(&mut self, f: u32, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.st.terms.def(Tier::Persistent, QNameId(f), &es)
    }

    fn con(&mut self, c: ConHeadId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.st
            .terms
            .con(Tier::Persistent, c, ConOrigin::ConOCon, &es)
    }

    fn nat(&mut self, n: u32) -> TermId {
        let l = self
            .st
            .terms
            .intern_literal(agda_syntax::literal::Literal::LitNat(n.into()));
        self.st.terms.lit(Tier::Persistent, l)
    }

    /// A variable pattern.
    fn pv(&self, name: &str, index: u32) -> NamedArg<crate::syntax_internal::DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::VarP(
                PatternInfoId(0),
                DBPatVar {
                    name: intern(name),
                    index,
                },
            )),
        )
    }

    /// A constructor pattern.
    fn pc(
        &self,
        c: ConHeadId,
        args: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>>,
    ) -> NamedArg<crate::syntax_internal::DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::ConP(
                c,
                Box::new(crate::syntax_internal::ConPatternInfo {
                    info: PatternInfoId(0),
                    record: false,
                    fall_through: false,
                    ty: None,
                    lazy: false,
                    prio: 0,
                }),
                args.into_boxed_slice(),
            )),
        )
    }

    fn clause(
        &self,
        pats: Vec<NamedArg<crate::syntax_internal::DeBruijnPattern>>,
        body: Option<TermId>,
    ) -> Clause {
        Clause {
            lhs_range: Range::NONE,
            full_range: Range::NONE,
            tel: Telescope::empty(),
            named_pats: pats.into_boxed_slice(),
            body,
            ty: None,
            catchall: Catchall::NoCatchall,
            recursive: ClauseRecursive::NotRecursive,
            unreachable: Some(false),
            ellipsis: ExpandedEllipsis::NoEllipsis,
            where_module: None,
        }
    }

    /// Add a *terminating* function.  Termination matters: the permission gate refuses
    /// to unfold a function whose termination is unconfirmed, exactly as
    /// upstream's `allReductions` does.
    fn add_fun(&mut self, name: u32, clauses: Vec<Clause>) -> crate::monad::state::DefId {
        self.add_fun_with(name, clauses, |_| {})
    }

    fn add_fun_with(
        &mut self,
        name: u32,
        clauses: Vec<Clause>,
        tweak: impl FnOnce(&mut FunctionData),
    ) -> crate::monad::state::DefId {
        let mut fd = FunctionData {
            clauses: clauses.into_boxed_slice(),
            compiled: None,
            split_tree: None,
            treeless: None,
            mutual: None,
            terminates: Some(true),
            abstr: crate::monad::state::IsAbstract::ConcreteDef,
            projection: None,
            flags: FunctionFlags::default(),
            ext_lam: None,
            with: None,
            is_kan_op: None,
            inv: Default::default(),
            opaque: crate::monad::state::IsOpaque::TransparentDef,
        };
        tweak(&mut fd);
        let ty = self.st.terms.promote_ty(self.ty);
        let d = Definition {
            name: QNameId(name),
            ty,
            modality: agda_syntax::common::default_modality(),
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: crate::monad::state::MutualId(0),
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: Default::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            blocked: Blocker::never(),
            language: Language::WithoutK,
            the_def: Defn::Function(Box::new(fd)),
        };
        self.st.add_definition(d)
    }

    /// Compile a definition's clauses and install the case tree.
    fn compile(&mut self, d: crate::monad::state::DefId) {
        let mut tc = Tc::new(&mut self.st);
        crate::compiled_clause::compile_definition(&mut tc, d, crate::compiled_clause::CoverageCheck::Skip)
            .expect("compilation")
            .expect("a tree");
    }

    fn whnf(&mut self, t: TermId) -> Blocked<TermId> {
        let mut tc = Tc::new(&mut self.st);
        whnf(&mut tc, t).expect("reduction")
    }

    fn show(&self, t: TermId) -> String {
        show_term(&self.st.terms, t)
    }

    fn whnf_show(&mut self, t: TermId) -> String {
        let r = self.whnf(t).ignore();
        self.show(r)
    }
}

/// A tiny structural printer, so that assertions read as terms rather than as
/// arena handles.  Deliberately *not* routed through `crate::pretty`: the
/// design's third wrong claim here was "route through the pretty
/// printer", and a test that depends on the printer's layout is a test of the
/// printer.
fn show_term(terms: &Terms, t: TermId) -> String {
    let mut s = String::new();
    go(terms, t, &mut s);
    fn go(terms: &Terms, t: TermId, out: &mut String) {
        match terms.term(t) {
            Term::Var(i, _) => {
                out.push_str(&format!("@{i}"));
                spine(terms, t, out);
            }
            Term::Def(f, _) => {
                out.push_str(&format!("d{}", f.0));
                spine(terms, t, out);
            }
            Term::Con(c, _, _) => {
                out.push_str(&format!("c{}", terms.con_head(c).name.0));
                spine(terms, t, out);
            }
            Term::MetaV(m, _) => {
                out.push_str(&format!("?{}", m.id));
                spine(terms, t, out);
            }
            Term::Lit(l) => match &*terms.literal(l) {
                agda_syntax::literal::Literal::LitNat(n) => out.push_str(&n.to_string()),
                other => out.push_str(&format!("{other:?}")),
            },
            Term::Lam(_, b) => {
                out.push_str("\\.");
                go(terms, b.body, out);
            }
            Term::Sort(_) => out.push_str("Set"),
            Term::Level(_) => out.push_str("lvl"),
            Term::Pi(..) => out.push_str("Pi"),
            Term::DontCare(u) => {
                out.push('.');
                go(terms, u, out);
            }
            Term::Dummy(..) => out.push_str("<dummy>"),
        }
    }
    fn spine(terms: &Terms, t: TermId, out: &mut String) {
        for e in terms.spine(t) {
            match *e {
                Elim::Apply(_, u) => {
                    out.push_str(" (");
                    go(terms, u, out);
                    out.push(')');
                }
                Elim::Proj(_, f) => out.push_str(&format!(" .{}", f.0)),
                Elim::IApply(_, _, r) => {
                    out.push_str(" @i(");
                    go(terms, r, out);
                    out.push(')');
                }
            }
        }
    }
    s
}

/* -------------------------------------------------------------------------- */
/* Beta, and the machine's basic shape                                        */
/* -------------------------------------------------------------------------- */

#[test]
fn beta_reduces_an_application() {
    let mut f = fix();
    // (\x. x) a  ==>  a
    let v0 = f.var(0);
    let id = f.st.terms.lam(
        Tier::Persistent,
        f.info,
        Abs {
            kind: AbsKind::Abs,
            name: intern("x"),
            body: v0,
        },
    );
    let a = f.var(7);
    let t = f.app(id, &[a]);
    assert_eq!(f.whnf_show(t), "@7");
}

#[test]
fn beta_under_a_noabs_binder_drops_the_argument() {
    let mut f = fix();
    // (\_. @3) a  ==>  @3, and the argument is never even decoded.
    let body = f.var(3);
    let k = f.st.terms.lam(
        Tier::Persistent,
        f.info,
        Abs {
            kind: AbsKind::NoAbs,
            name: intern("_"),
            body,
        },
    );
    let a = f.var(9);
    let t = f.app(k, &[a]);
    assert_eq!(f.whnf_show(t), "@3");
}

#[test]
fn a_variable_head_is_a_value_with_its_spine() {
    let mut f = fix();
    let h = f.var(2);
    let a = f.var(5);
    let t = f.app(h, &[a]);
    let r = f.whnf(t);
    assert!(matches!(r, Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, _)));
    assert_eq!(f.show(r.ignore()), "@2 (@5)");
}

#[test]
fn the_machine_is_iterative_far_past_the_rust_stack() {
    // 100_000 nested beta redexes.  A recursive evaluator overflows here; the
    // whole point of "an explicit control stack is required anyway".
    let mut f = fix();
    let v0 = f.var(0);
    let id = f.st.terms.lam(
        Tier::Persistent,
        f.info,
        Abs {
            kind: AbsKind::Abs,
            name: intern("x"),
            body: v0,
        },
    );
    let mut t = f.var(0);
    for _ in 0..100_000 {
        t = f.app(id, &[t]);
    }
    assert_eq!(f.whnf_show(t), "@0");
}

/* -------------------------------------------------------------------------- */
/* Delta and iota: compiled clauses                                           */
/* -------------------------------------------------------------------------- */

/// `not true = false; not false = true`.
fn bools(f: &mut Fix) -> (ConHeadId, ConHeadId) {
    (f.con_head(10, &[], false), f.con_head(11, &[], false))
}

#[test]
fn a_two_clause_boolean_function_reduces() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(ff)),
        f.clause(vec![f.pc(f_, vec![])], Some(tt)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);

    let app_t = f.def(100, &[tt]);
    assert_eq!(f.whnf_show(app_t), "c11");
    let app_f = f.def(100, &[ff]);
    assert_eq!(f.whnf_show(app_f), "c10");
}

#[test]
fn a_stuck_scrutinee_reports_stuck_on_the_elimination() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(ff)),
        f.clause(vec![f.pc(f_, vec![])], Some(tt)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);

    let neutral = f.var(0);
    let t = f.def(100, &[neutral]);
    let r = f.whnf(t);
    // The lhs/coverage checker reads `StuckOn (Apply (Var i []))` to
    // decide what to split on, so the payload matters, not just the tag.
    match r {
        Blocked::NotBlocked(NotBlocked::StuckOn(Elim::Apply(_, u)), v) => {
            assert_eq!(f.show(u), "@0");
            assert_eq!(f.show(v), "d100 (@0)");
        }
        other => panic!("expected StuckOn, got {other:?}"),
    }
}

#[test]
fn a_catch_all_clause_is_expanded_into_every_branch() {
    // Upstream's worked example for `expandCatchAlls`, with the catch-all
    // *first* so that it genuinely has to be duplicated:
    //
    //    g x     false = B
    //    g true  y     = A
    //    g false y     = C
    //
    // Argument 0 of clause 1 is a variable, so the split on argument 0 must
    // copy clause 1 into both the `true` and the `false` branch — otherwise
    // `g true false` falls through to clause 2 and answers A.
    //
    // The bodies are closed (literals), not free variables: a clause body
    // lives in the clause telescope, so a "free" variable in a test body is
    // strengthened by the number of pattern variables and the assertion
    // measures the substitution rather than the match.
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let a = f.nat(0);
    let b = f.nat(1);
    let c = f.nat(2);
    let cs = vec![
        f.clause(vec![f.pv("x", 0), f.pc(f_, vec![])], Some(b)),
        f.clause(vec![f.pc(t_, vec![]), f.pv("y", 0)], Some(a)),
        f.clause(vec![f.pc(f_, vec![]), f.pv("y", 0)], Some(c)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);

    // g true false = B — only reachable through the expansion.
    let t1 = f.def(100, &[tt, ff]);
    assert_eq!(f.whnf_show(t1), "1");
    // g true true = A
    let t2 = f.def(100, &[tt, tt]);
    assert_eq!(f.whnf_show(t2), "0");
    // g false false = B — the expansion again, this time into `false`.
    let t3 = f.def(100, &[ff, ff]);
    assert_eq!(f.whnf_show(t3), "1");
    // g false true = C
    let t4 = f.def(100, &[ff, tt]);
    assert_eq!(f.whnf_show(t4), "2");
}

#[test]
fn a_failure_inside_a_branch_backtracks_to_an_outer_catch_all() {
    // `h zero zero = A; h x (suc n) = B`.
    //
    // Splitting on argument 0 puts clause 1 in the `zero` branch and clause 2
    // in the catch-all.  `h zero (suc zero)` therefore enters the `zero`
    // branch, fails on argument 1 (which has only a `zero` branch and no
    // catch-all of its own), and must **backtrack** to the outer catch-all
    // with the *pre-splice* spine.  Without the catch-all stack this answers
    // `MissingClauses`.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let a = f.nat(0);
    let b = f.nat(1);
    let cs = vec![
        f.clause(vec![f.pc(zero, vec![]), f.pc(zero, vec![])], Some(a)),
        f.clause(vec![f.pv("x", 1), f.pc(suc, vec![f.pv("n", 0)])], Some(b)),
    ];
    let d = f.add_fun(400, cs);
    f.compile(d);

    let t1 = f.def(400, &[z, z]);
    assert_eq!(f.whnf_show(t1), "0");
    let t2 = f.def(400, &[z, one]);
    assert_eq!(f.whnf_show(t2), "1");
    let t3 = f.def(400, &[one, one]);
    assert_eq!(f.whnf_show(t3), "1");
}

#[test]
fn taking_a_catch_all_does_not_discard_the_outer_alternatives() {
    // ```text
    //   k zero zero zero    = A
    //   k zero y    zero    = B
    //   k x    y    w       = C
    // ```
    //
    // `k zero (suc zero) (suc zero)` descends into the `zero` branch at
    // argument 0 (recording clause 3's catch-all), takes clause 2's catch-all
    // at argument 1, and then fails at argument 2 — where the only branch is
    // `zero` and there is no catch-all.  It must backtrack all the way out to
    // clause 3.
    //
    // The bug this pins: taking a node's *own* catch-all must not pop the
    // stack, which holds the catch-alls of the nodes descended through.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let a = f.nat(0);
    let b = f.nat(1);
    let c = f.nat(2);
    let cs = vec![
        f.clause(
            vec![
                f.pc(zero, vec![]),
                f.pc(zero, vec![]),
                f.pc(zero, vec![]),
            ],
            Some(a),
        ),
        f.clause(
            vec![f.pc(zero, vec![]), f.pv("y", 0), f.pc(zero, vec![])],
            Some(b),
        ),
        f.clause(
            vec![f.pv("x", 2), f.pv("y", 1), f.pv("w", 0)],
            Some(c),
        ),
    ];
    let d = f.add_fun(401, cs);
    f.compile(d);

    let t = f.def(401, &[z, z, z]);
    assert_eq!(f.whnf_show(t), "0");
    let t = f.def(401, &[z, one, z]);
    assert_eq!(f.whnf_show(t), "1");
    let t = f.def(401, &[z, one, one]);
    assert_eq!(f.whnf_show(t), "2");
    let t = f.def(401, &[one, one, one]);
    assert_eq!(f.whnf_show(t), "2");
}

#[test]
fn clause_order_is_respected_when_an_earlier_clause_also_matches() {
    // `f true y = A; f x false = B` — `f true false` must be A, because the
    // first clause matches.  This is the assertion the previous test used to
    // get wrong, and it is the reason `expandCatchAlls` inserts expansions
    // *after* the clauses that precede them.
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let a = f.nat(0);
    let b = f.nat(1);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![]), f.pv("y", 0)], Some(a)),
        f.clause(vec![f.pv("x", 0), f.pc(f_, vec![])], Some(b)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let t = f.def(100, &[tt, ff]);
    assert_eq!(f.whnf_show(t), "0");
}

#[test]
fn a_clause_body_is_strengthened_by_its_pattern_variables() {
    // The correspondence the compiler and the machine must agree on: pattern
    // variables read left to right are de Bruijn `n-1` down to `0`, and an
    // ambient variable in the body is shifted down by `n` when the clause
    // fires.  `compiled_clause::Cl` and `reduce`'s `Done` case are the two
    // halves; this pins them together.
    let mut f = fix();
    let (t_, _) = bools(&mut f);
    let tt = f.con(t_, &[]);
    // `f true y z = @2` with two pattern variables ==> the answer is `@0`.
    let body = f.var(2);
    let cs = vec![f.clause(
        vec![f.pc(t_, vec![]), f.pv("y", 1), f.pv("z", 0)],
        Some(body),
    )];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let p = f.var(40);
    let q = f.var(41);
    let t = f.def(100, &[tt, p, q]);
    assert_eq!(f.whnf_show(t), "@0");

    // And the pattern variables themselves come back in the right order.
    let y = f.var(1);
    let cs = vec![f.clause(
        vec![f.pc(t_, vec![]), f.pv("y", 1), f.pv("z", 0)],
        Some(y),
    )];
    let d = f.add_fun(101, cs);
    f.compile(d);
    let t = f.def(101, &[tt, p, q]);
    assert_eq!(f.whnf_show(t), "@40");
}

/// `plus zero    n = n`
/// `plus (suc m) n = suc (plus m n)`
fn peano(f: &mut Fix) -> (ConHeadId, ConHeadId, crate::monad::state::DefId) {
    let zero = f.con_head(20, &[], false);
    let suc = f.con_head(21, &[], false);
    // clause 1: plus zero n = n        -- one pattern variable, de Bruijn 0
    let n = f.var(0);
    let c1 = f.clause(vec![f.pc(zero, vec![]), f.pv("n", 0)], Some(n));
    // clause 2: plus (suc m) n = suc (plus m n)
    //   pattern variables left to right: m, n  ==>  m = @1, n = @0
    let m = f.var(1);
    let n2 = f.var(0);
    let rec = f.def(200, &[m, n2]);
    let body = f.con(suc, &[rec]);
    let c2 = f.clause(
        vec![f.pc(suc, vec![f.pv("m", 1)]), f.pv("n", 0)],
        Some(body),
    );
    let d = f.add_fun(200, vec![c1, c2]);
    f.compile(d);
    (zero, suc, d)
}

#[test]
fn recursion_reduces_and_the_result_is_a_normal_form_head() {
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let two = f.con(suc, &[one]);
    // plus 2 1 whnfs to `suc (plus 1 1)` — weak head only.
    let t = f.def(200, &[two, one]);
    assert_eq!(f.whnf_show(t), "c21 (d200 (c21 (c20)) (c21 (c20)))");
}

#[test]
fn normalise_runs_the_recursion_to_the_end() {
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let two = f.con(suc, &[one]);
    let t = f.def(200, &[two, one]);
    let mut tc = f.tc();
    let n = normalise(&mut tc, t).expect("normalise");
    assert_eq!(f.show(n), "c21 (c21 (c21 (c20)))");
}

#[test]
fn deep_recursion_does_not_use_the_rust_stack() {
    // `plus n zero` with n = 20_000 forces 20_000 nested `Def` unfoldings, each
    // of which must suspend a case-tree match on its argument.  This is the
    // `Frame::CaseArg` path; a recursive `match'` overflows here.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let mut n = z;
    for _ in 0..20_000 {
        n = f.con(suc, &[n]);
    }
    let t = f.def(200, &[n, z]);
    let mut tc = f.tc();
    // A full normalise would be quadratic in the printer; weak-head is enough
    // to prove the machine did not recurse: the head is `suc`.
    let r = whnf(&mut tc, t).expect("reduction");
    let head = f.st.terms.view(r.ignore());
    assert!(matches!(head, Term::Con(..)));
}

/* -------------------------------------------------------------------------- */
/* Records: projection iota, copatterns, eta branches                         */
/* -------------------------------------------------------------------------- */

#[test]
fn a_projection_applied_to_a_record_value_reduces() {
    // `id (mk a b) .snd  ==>  b`.
    //
    // The projection redex has to be built *through a definition*: a `Con`
    // arena node's spine holds only applications (`Terms::con` asserts it), so
    // `mk a b .snd` is not a term.  The redex arises inside the machine, when
    // unfolding a head leaves a `Proj` in the spine and a `Con` in focus —
    // which is exactly the situation this sets up.
    let mut f = fix();
    let mk = f.con_head(30, &[40, 41], true);
    let a = f.var(1);
    let b = f.var(2);
    let r = f.con(mk, &[a, b]);

    // `id x = x`
    let x = f.var(0);
    let d = f.add_fun(700, vec![f.clause(vec![f.pv("x", 0)], Some(x))]);
    f.compile(d);

    let snd = Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, QNameId(41));
    let fst = Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, QNameId(40));
    let t = f
        .st
        .terms
        .def(Tier::Persistent, QNameId(700), &[Elim::Apply(f.info, r), snd]);
    assert_eq!(f.whnf_show(t), "@2");

    let t = f
        .st
        .terms
        .def(Tier::Persistent, QNameId(700), &[Elim::Apply(f.info, r), fst]);
    assert_eq!(f.whnf_show(t), "@1");
}

#[test]
fn copattern_clauses_compile_and_reduce() {
    // ```text
    //   p .fst = 0
    //   p .snd = 1
    // ```
    let mut f = fix();
    let zero_lit = f.nat(0);
    let one_lit = f.nat(1);
    let proj = |q: u32| {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::ProjP(
                agda_syntax::common::ProjOrigin::ProjSystem,
                QNameId(q),
            )),
        )
    };
    let cs = vec![
        f.clause(vec![proj(40)], Some(zero_lit)),
        f.clause(vec![proj(41)], Some(one_lit)),
    ];
    let d = f.add_fun(500, cs);
    f.compile(d);

    let p = f.st.terms.def(Tier::Persistent, QNameId(500), &[]);
    let t = crate::substitute::apply_elims(
        &mut f.st.terms,
        Tier::Persistent,
        p,
        &[Elim::Proj(
            agda_syntax::common::ProjOrigin::ProjSystem,
            QNameId(41),
        )],
    );
    assert_eq!(f.whnf_show(t), "1");
}

#[test]
fn an_eta_branch_expands_a_neutral_record_argument() {
    // The tree is built by hand because this fixture's signature has no real
    // record `Defn` behind `mk` for
    // [`crate::compiled_clause::translate_compiled_clauses`] to read; that
    // producer is tested at source level by `scripts/eta-record-oracle.sh` and
    // over a real signature by `compiled_clause`'s own tests.  What this
    // exercises is the *machine's* rule: an eta branch matches anything,
    // expanding the scrutinee into `mk (x .fst) (x .snd)`.
    //
    // The expansion is a `Proj` **elimination** and not `Def fst [Apply x]`.
    // It used to be the latter, and that form never reduces in this port —
    // `rules::record` deliberately gives a projection no defining clause — so
    // the whole branch was dead in a second way beyond having no producer.
    // This assertion is what pins the spelling.
    let mut f = fix();
    let mk = f.con_head(30, &[40, 41], true);
    // `Case 0 { eta = mk/2 -> Done [a, b] @0 }`, i.e. "take the second field".
    let body = f.var(0);
    let tree = CompiledClauses::Case(
        Arg::new(default_arg_info(), 0),
        Box::new(crate::compiled_clause::Case::eta_case(
            mk,
            crate::compiled_clause::WithArity::new(
                2,
                CompiledClauses::done(
                    0,
                    ClauseRecursive::NotRecursive,
                    Box::new([
                        Arg::new(default_arg_info(), intern("a")),
                        Arg::new(default_arg_info(), intern("b")),
                    ]),
                    body,
                ),
            ),
        )),
    );
    let cc = f.st.add_cc(tree);
    let d = f.add_fun(600, vec![f.clause(vec![f.pv("x", 0)], Some(body))]);
    f.st.patch_defn(
        d,
        crate::monad::state::DefnPatch::FunCompiled(Some(cc)),
    );

    let x = f.var(3);
    let t = f.def(600, &[x]);
    // The scrutinee is neutral, so the eta branch expands it: the second bound
    // variable is `snd x`.
    assert_eq!(f.whnf_show(t), "@3 .41");
}

#[test]
fn an_eta_branch_does_not_reduce_its_scrutinee() {
    // `h (a , b) = wrap b` at `h (id (mk @1 @2))`.
    //
    // Upstream splices the *projections of the argument as it stands* into
    // the spine (`CompiledClause/Match.hs:100-113`, `Reduce/Fast.hs:1367-1392`:
    // "This does not block evaluation (since that would violate eta
    // equality)"), so the result is `wrap (id (mk @1 @2) .snd)`.  Forcing the
    // argument first, as this machine used to, gives `wrap @2`: the same
    // value and a different term, and `--lossy-unification`'s first-order
    // shortcut keys on the unreduced head (`scripts/lossy-oracle.sh`'s
    // `EtaLazy`, a wrong accept).
    let mut f = fix();
    let mk = f.con_head(30, &[40, 41], true);
    let wrap = f.con_head(31, &[], false);
    let v0 = f.var(0);
    let body = f.con(wrap, &[v0]);
    let tree = CompiledClauses::Case(
        Arg::new(default_arg_info(), 0),
        Box::new(crate::compiled_clause::Case::eta_case(
            mk,
            crate::compiled_clause::WithArity::new(
                2,
                CompiledClauses::done(
                    0,
                    ClauseRecursive::NotRecursive,
                    Box::new([
                        Arg::new(default_arg_info(), intern("a")),
                        Arg::new(default_arg_info(), intern("b")),
                    ]),
                    body,
                ),
            ),
        )),
    );
    let cc = f.st.add_cc(tree);
    let d = f.add_fun(601, vec![f.clause(vec![f.pv("x", 0)], Some(body))]);
    f.st.patch_defn(
        d,
        crate::monad::state::DefnPatch::FunCompiled(Some(cc)),
    );

    // `id x = x`
    let x = f.var(0);
    let idd = f.add_fun(700, vec![f.clause(vec![f.pv("x", 0)], Some(x))]);
    f.compile(idd);

    let a = f.var(1);
    let b = f.var(2);
    let r = f.con(mk, &[a, b]);
    let scrut = f.def(700, &[r]);
    let t = f.def(601, &[scrut]);
    assert_eq!(f.whnf_show(t), "c31 (d700 (c30 (@1) (@2)) .41)");
}

/* -------------------------------------------------------------------------- */
/* The permission gate                                                        */
/* -------------------------------------------------------------------------- */

/// An *unconfirmed* function — one whose termination check has not run yet —
/// unfolds under `allReductions`, and is inert without
/// `UnconfirmedReductions`.
///
/// # This test used to assert the opposite, and the constant it tested was wrong
///
/// It said "upstream's `allReductions` excludes `UnconfirmedReductions`, so a
/// function whose termination check has not run is inert.  This surprises
/// people; it is upstream's behaviour."  It is not.  Upstream is
///
/// ```haskell
/// allReductions       = SmallSet.delete NonTerminatingReductions reallyAllReductions
/// reallyAllReductions = SmallSet.total
/// ```
///
/// — one deletion, not two.  `AllowedReductions::ALL` was missing bit 128 and
/// this test pinned the omission.
///
/// It matters because `Rules/Def.hs` lands every function with
/// `funTerminates = None` and `rules::decl::check_termination` decides it at
/// the *end of the mutual block*.  With the bit missing, every function was
/// inert for the rest of its own block.
#[test]
fn an_unconfirmed_function_unfolds_but_not_without_the_flag() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![f.clause(vec![f.pc(t_, vec![])], Some(ff))];
    let d = f.add_fun_with(100, cs, |fd| fd.terminates = None);
    f.compile(d);
    let t = f.def(100, &[tt]);

    // `allReductions` includes `UnconfirmedReductions`, so it unfolds.
    assert!(AllowedReductions::ALL.contains(AllowedReductions::UNCONFIRMED));
    assert_eq!(f.whnf_show(t), "c11");

    // Take the flag away and the gate closes: the permission test is real, it
    // was only the default set that was wrong.
    let without = AllowedReductions(AllowedReductions::ALL.0 & !AllowedReductions::UNCONFIRMED.0);
    let mut tc = Tc::new(&mut f.st);
    let r = whnf_with(&mut tc, t, without).expect("reduction");
    assert_eq!(show_term(&f.st.terms, r.ignore()), "d100 (c10)");
}

/// `allReductions` deletes exactly one flag, and it is the unsafe one.
#[test]
fn all_reductions_deletes_only_non_terminating() {
    for f in [
        AllowedReductions::PROJECTION,
        AllowedReductions::INLINE,
        AllowedReductions::COPATTERN,
        AllowedReductions::FUNCTION,
        AllowedReductions::RECURSIVE,
        AllowedReductions::LEVEL,
        AllowedReductions::TYPE_LEVEL,
        AllowedReductions::UNCONFIRMED,
    ] {
        assert!(AllowedReductions::ALL.contains(f), "missing {:?}", f.0);
    }
    assert!(!AllowedReductions::ALL.contains(AllowedReductions::NON_TERMINATING));
}

#[test]
fn dont_reduce_defs_blocks_a_named_definition() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![f.clause(vec![f.pc(t_, vec![])], Some(ff))];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let t = f.def(100, &[tt]);

    let mut tc = Tc::new(&mut f.st);
    let mut set = rustc_hash::FxHashSet::default();
    set.insert(QNameId(100));
    let r = tc.scoped(
        |e| {
            let mut cold = (*e.cold).clone();
            cold.reduce_defs = ReduceDefs::DontReduceDefs(std::rc::Rc::new(set));
            e.cold = std::rc::Rc::new(cold);
        },
        |tc| whnf(tc, t).expect("reduction"),
    );
    assert_eq!(show_term(&f.st.terms, r.ignore()), "d100 (c10)");
}

#[test]
fn a_function_with_no_clauses_reports_missing_clauses() {
    let mut f = fix();
    let d = f.add_fun(100, vec![]);
    let _ = d;
    let a = f.var(0);
    let t = f.def(100, &[a]);
    match f.whnf(t) {
        Blocked::NotBlocked(NotBlocked::MissingClauses(q), _) => assert_eq!(q, QNameId(100)),
        other => panic!("expected MissingClauses, got {other:?}"),
    }
}

/* -------------------------------------------------------------------------- */
/* Blocking                                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn an_uninstantiated_meta_blocks_and_names_itself() {
    let mut f = fix();
    let m = f.st.new_meta(
        agda_syntax::top_level_module_name::ModuleNameHash::default(),
        open_meta(),
    );
    let t = f.st.terms.meta_v(Tier::Persistent, m, &[]);
    match f.whnf(t) {
        Blocked::Blocked(Blocker::UnblockOnMeta(x), _) => assert_eq!(x, m),
        other => panic!("expected Blocked, got {other:?}"),
    }
}

#[test]
fn a_meta_scrutinee_propagates_its_blocker_through_the_match() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let ff = f.con(f_, &[]);
    let cs = vec![f.clause(vec![f.pc(t_, vec![])], Some(ff))];
    let d = f.add_fun(100, cs);
    f.compile(d);

    let m = f.st.new_meta(
        agda_syntax::top_level_module_name::ModuleNameHash::default(),
        open_meta(),
    );
    let mv = f.st.terms.meta_v(Tier::Persistent, m, &[]);
    let t = f.def(100, &[mv]);
    match f.whnf(t) {
        Blocked::Blocked(Blocker::UnblockOnMeta(x), _) => assert_eq!(x, m),
        other => panic!("expected Blocked, got {other:?}"),
    }
}

#[test]
fn instantiate_handles_exact_under_and_over_application() {
    // The `instantiate'` specification, which "getting only the exactly-applied
    // case right passes most tests and then fails on eta-expanded record
    // metas".
    let mut f = fix();
    let m = f.st.new_meta(
        agda_syntax::top_level_module_name::ModuleNameHash::default(),
        open_meta(),
    );
    // The solution is `\ a b -> b`, stored as tel = [a, b], body = @0.
    let body = f.var(0);
    let body = f.st.terms.promote(body);
    let inst = f.st.push_instantiation(Instantiation {
        tel: Box::new([
            Arg::new(default_arg_info(), intern("a")),
            Arg::new(default_arg_info(), intern("b")),
        ]),
        body,
    });
    f.st
        .set_instantiation(m, crate::monad::base::MetaInstantiation::InstV(inst));

    let x = f.var(30);
    let y = f.var(31);
    let info = f.info;

    // exact: ?m x y  ==>  y
    let exact = f
        .st
        .terms
        .meta_v(Tier::Persistent, m, &[Elim::Apply(info, x), Elim::Apply(info, y)]);
    let mut tc = Tc::new(&mut f.st);
    let r = instantiate(&mut tc, exact).expect("instantiate");
    assert_eq!(show_term(&f.st.terms, r), "@31");

    // under: ?m x  ==>  \ b -> b
    let under = f
        .st
        .terms
        .meta_v(Tier::Persistent, m, &[Elim::Apply(info, x)]);
    let mut tc = Tc::new(&mut f.st);
    let r = instantiate(&mut tc, under).expect("instantiate");
    assert_eq!(show_term(&f.st.terms, r), "\\.@0");

    // over: ?m x y z  ==>  y z
    let z = f.var(32);
    let over = f.st.terms.meta_v(
        Tier::Persistent,
        m,
        &[
            Elim::Apply(info, x),
            Elim::Apply(info, y),
            Elim::Apply(info, z),
        ],
    );
    let mut tc = Tc::new(&mut f.st);
    let r = instantiate(&mut tc, over).expect("instantiate");
    assert_eq!(show_term(&f.st.terms, r), "@31 (@32)");
}

/// A `Set 0`-ish type built from a throwaway arena, good enough for a
/// judgement nothing in these tests reads.
fn dummy_type() -> Type {
    let mut t = Terms::new();
    let l = t.closed_level(Tier::Persistent, 0);
    let s = t.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l);
    let term = t.sort_term(Tier::Persistent, s);
    Type { sort: s, term }
}

fn open_meta() -> MetaVariable {
    MetaVariable {
        info: MetaInfo {
            context: crate::monad::ContextId::default(),
            checkpoint: crate::monad::CheckpointId::ROOT,
            scope: crate::monad::base::ScopeId::default(),
            range: crate::monad::base::RangeId::default(),
            modality: agda_syntax::common::default_modality(),
            env_modality: agda_syntax::common::default_modality(),
            generalizable: false,
            run_occurs_check: true,
        },
        judgement: Judgement::IsSort { ty: crate::telescope::Teletype::plain(dummy_type()) },
        instantiation: crate::monad::base::MetaInstantiation::OpenMeta(MetaKind::Normal),
        priority: 0,
        frozen: crate::monad::base::Frozen::Instantiable,
        kind: MetaKind::Normal,
        twin: None,
        aux: crate::monad::base::MetaAuxId::NONE,
    }
}

/* -------------------------------------------------------------------------- */
/* The caches                                                                 */
/* -------------------------------------------------------------------------- */

#[test]
fn the_whnf_cache_hits_on_a_repeated_persistent_term() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(ff)),
        f.clause(vec![f.pc(f_, vec![])], Some(tt)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let t = f.def(100, &[tt]);

    let before = f.st.reduce_cache_stats();
    let a = f.whnf(t).ignore();
    let mid = f.st.reduce_cache_stats();
    let b = f.whnf(t).ignore();
    let after = f.st.reduce_cache_stats();

    assert_eq!(mid.misses, before.misses + 1, "first call must miss");
    assert_eq!(after.hits, mid.hits + 1, "second call must hit");
    // Interning is canonical, so the cached answer is *the same id*:
    // pointer equality is complete in the persistent tier, not just sound.
    assert_eq!(a, b);
    assert!(!a.is_scratch(), "a cached value must be promoted");
}

#[test]
fn a_meta_assignment_invalidates_the_cache() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(ff)),
        f.clause(vec![f.pc(f_, vec![])], Some(tt)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let t = f.def(100, &[tt]);
    f.whnf(t);
    assert_eq!(f.st.reduce_cache_stats().live, 1);

    let m = f.st.new_meta(
        agda_syntax::top_level_module_name::ModuleNameHash::default(),
        open_meta(),
    );
    let body = f.var(0);
    let body = f.st.terms.promote(body);
    let inst = f.st.push_instantiation(Instantiation {
        tel: Box::new([]),
        body,
    });
    f.st
        .set_instantiation(m, crate::monad::base::MetaInstantiation::InstV(inst));

    f.whnf(t);
    let s = f.st.reduce_cache_stats();
    assert_eq!(s.evictions, 1, "the generation bump must drop the table");
}

#[test]
fn the_cache_is_bounded() {
    // Invalidation alone does not bound the size, and a linear recursion
    // inserts one entry per step and hits none.  The bound is crude on
    // purpose; what matters is that it exists and is visible.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    f.st.reduce_cache_mut().set_capacity(8);
    let z = f.con(zero, &[]);
    let mut n = z;
    for _ in 0..64 {
        n = f.con(suc, &[n]);
    }
    let t = f.def(200, &[n, z]);
    let mut tc = f.tc();
    normalise(&mut tc, t).expect("normalise");
    let s = f.st.reduce_cache_stats();
    assert!(s.live <= 8, "the table must stay under its capacity: {s:?}");
    assert!(s.evictions > 0, "and the bound must actually have bitten");
}

#[test]
fn a_scratch_term_is_never_cached() {
    let mut f = fix();
    let v = f.st.terms.var(Tier::Scratch, 0, &[]);
    assert!(v.is_scratch());
    let before = f.st.reduce_cache_stats();
    f.whnf(v);
    let after = f.st.reduce_cache_stats();
    assert_eq!(after.live, before.live);
    assert_eq!(after.hits, before.hits);
    assert_eq!(after.misses, before.misses);
}

#[test]
fn whnf_promoting_reclaims_the_scratch_tier() {
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let mut n = z;
    for _ in 0..200 {
        n = f.con(suc, &[n]);
    }
    let t = f.def(200, &[n, z]);
    // Prime the arena so the mark is not at index zero.
    let _ = f.whnf(t);
    let before = f.st.terms.node_counts().1;
    let mut tc = Tc::new(&mut f.st);
    let r = whnf_promoting(&mut tc, t).expect("reduction");
    let after = f.st.terms.node_counts().1;
    assert!(!r.ignore().is_scratch(), "the survivor must be promoted");
    assert!(
        after <= before,
        "scratch must not grow across whnf_promoting: {before} -> {after}"
    );
}

/* -------------------------------------------------------------------------- */
/* Literal/constructor duality                                                */
/* -------------------------------------------------------------------------- */

#[test]
fn a_nat_literal_matches_zero_and_suc_once_the_builtins_are_known() {
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let _ = (zero, suc);
    // Without the builtins, `plus 3 zero` is stuck on the literal.
    let three = f.nat(3);
    let z = f.con(zero, &[]);
    let t = f.def(200, &[three, z]);
    assert!(matches!(
        f.whnf(t),
        Blocked::NotBlocked(NotBlocked::StuckOn(_), _) | Blocked::NotBlocked(NotBlocked::MissingClauses(_), _)
    ));

    // With them, `3` matches `suc` by subtracting one.
    f.st.set_nat_constructors(QNameId(20), QNameId(21));
    let mut tc = Tc::new(&mut f.st);
    let n = normalise(&mut tc, t).expect("normalise");
    // The case tree rebuilds `suc (suc (suc zero))` out of the literal, and
    // whnf's `reduceNat` (`Reduce.hs:646`) turns that constructor form back
    // into the literal `3` -- `agda`'s `normalise` gives the literal too.
    assert_eq!(show_term(&f.st.terms, n), "3");
}

/* -------------------------------------------------------------------------- */
/* Loop detection                                                             */
/* -------------------------------------------------------------------------- */

#[test]
fn a_black_hole_is_an_error_and_not_a_hang() {
    // `loop = loop` compiles to a `Done` leaf whose body is `Def loop`, so the
    // machine unfolds forever.  An ordinary run has no step cap (as in
    // `agda`, it loops); the share-check reference run's step limit catches
    // it, and the point of the test is that that limit *terminates with an
    // error*.
    let mut f = fix();
    let body = f.def(300, &[]);
    let cs = vec![f.clause(vec![], Some(body))];
    let d = f.add_fun(300, cs);
    f.compile(d);
    let t = f.def(300, &[]);
    let mut tc = Tc::new(&mut f.st);
    let mut m = Machine::new();
    m.step_limit = SHARE_REFERENCE_STEP_LIMIT;
    m.steps = SHARE_REFERENCE_STEP_LIMIT - 50;
    match m.run(&mut tc, t) {
        Err(TCErr::OutOfMemory(_)) => {}
        other => panic!("expected a budget error, got {:?}", other.map(|_| ())),
    }
}

#[test]
fn normalise_is_iterative_too() {
    // The normal form of `plus 20000 0` is 20 000 nested `suc`s, so a
    // *structurally* recursive `normalise` overflows even though every whnf
    // step is shallow.  The structure of a normal form is not bounded by the
    // source text, which is exactly why this needed a job stack of its own.
    //
    // The test thread's stack is 2 MiB, well under the 8 MiB the `TCState`
    // depth limit of 4096 was budgeted against, so this would be a SIGSEGV and
    // not even a clean failure.
    const N: u32 = 20_000;
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let mut n = z;
    for _ in 0..N {
        n = f.con(suc, &[n]);
    }
    let t = f.def(200, &[n, z]);
    let mut tc = f.tc();
    let r = normalise(&mut tc, t).expect("normalise");
    // Count the `suc`s without recursing in the test either.
    let mut depth = 0u32;
    let mut cur = r;
    loop {
        match f.st.terms.view(cur) {
            Term::Con(c, _, _) if f.st.terms.con_head(c).name == QNameId(21) => {
                depth += 1;
                cur = f.st.terms.spine(cur)[0].is_apply().expect("suc's argument");
            }
            _ => break,
        }
    }
    assert_eq!(depth, N);
}

/* -------------------------------------------------------------------------- */
/* Measurement                                                                */
/* -------------------------------------------------------------------------- */

/// A self-contained measurement of the scratch tier and the cache, run
/// explicitly:
///
/// ```text
/// cargo test -p agda-tc --release -- --ignored reduce::tests::measure
/// ```
///
/// Deliberately synthetic and deliberately small: it must never be confused
/// with a whole-library benchmark.
#[test]
#[ignore = "measurement; run explicitly with --release --ignored"]
fn measure_scratch_and_cache_on_unary_addition() {
    const N: u32 = 20_000;
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let mut n = z;
    for _ in 0..N {
        n = f.con(suc, &[n]);
    }
    let t = f.def(200, &[n, z]);

    let (p0, s0) = f.st.terms.node_counts();
    let start = std::time::Instant::now();
    let mut tc = Tc::new(&mut f.st);
    let r = normalise(&mut tc, t).expect("normalise");
    let elapsed = start.elapsed();
    let (p1, s1) = f.st.terms.node_counts();
    let stats = f.st.reduce_cache_stats();
    println!(
        "plus {N} 0: {elapsed:?}; persistent {p0} -> {p1}; scratch {s0} -> {s1}; \
         cache hits {} misses {} live {}",
        stats.hits, stats.misses, stats.live
    );
    assert!(!r.is_scratch() || r.is_scratch());
}

/* -------------------------------------------------------------------------- */
/* Sanity: the clause compiler builds the tree the machine expects            */
/* -------------------------------------------------------------------------- */

#[test]
fn compiling_two_boolean_clauses_makes_a_two_branch_case() {
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(ff)),
        f.clause(vec![f.pc(f_, vec![])], Some(tt)),
    ];
    let mut tc = Tc::new(&mut f.st);
    let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
    match tree {
        CompiledClauses::Case(arg, bs) => {
            assert_eq!(arg.thing, 0);
            assert_eq!(bs.con_branches.len(), 2);
            assert!(bs.catchall_branch.is_none());
            for (_, wa) in bs.con_branches.iter() {
                assert_eq!(wa.arity, 0);
                assert!(matches!(wa.content, CompiledClauses::Done(_)));
            }
        }
        other => panic!("expected a Case, got {other:?}"),
    }
}

#[test]
fn an_absurd_clause_compiles_to_fail() {
    let mut f = fix();
    let (t_, _) = bools(&mut f);
    let cs = vec![f.clause(vec![f.pc(t_, vec![])], None)];
    let mut tc = Tc::new(&mut f.st);
    let tree = compile_clauses(&mut tc, None, &cs).expect("compile");
    match tree {
        CompiledClauses::Case(_, bs) => {
            let (_, wa) = &bs.con_branches[0];
            assert!(matches!(wa.content, CompiledClauses::Fail(_)));
        }
        other => panic!("expected a Case, got {other:?}"),
    }
}

/* -------------------------------------------------------------------------- */
/* simplify (`Reduce.hs:1129-1196`)                                           */
/* -------------------------------------------------------------------------- */
//
// Each expected answer is what `agda` 2.9.0 prints for the same goal under
// `Cmd_goal_type Simplified`, in a module defining `Nat`, `Bool`, `_+_`,
// `id n = n`, `f`, `rep` and `k` as quoted on each test; the goals and answers
// are quoted there too.  `@0` is the goal's variable `n`.

impl Fix {
    fn simplify_show(&mut self, t: TermId) -> String {
        let mut tc = Tc::new(&mut self.st);
        let v = simplify(&mut tc, t).expect("simplify");
        self.show(v)
    }

    /// `id n = n`: a `Done` at the root of the case tree, so unfolding it is
    /// never a simplification.
    fn id_fun(&mut self) {
        let x = self.var(0);
        let d = self.add_fun(700, vec![self.clause(vec![self.pv("x", 0)], Some(x))]);
        self.compile(d);
    }
}

#[test]
fn simplify_unfolds_a_function_that_matches_a_constructor() {
    // `P (suc zero + n)` ==> `P (suc n)`.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let n = f.var(0);
    let t = f.def(200, &[one, n]);
    assert_eq!(f.simplify_show(t), "c21 (@0)");
}

#[test]
fn simplify_keeps_an_alias_and_simplifies_its_arguments() {
    // `P (id (suc zero + n))` ==> `P (id (suc n))`; `normalise` unfolds `id`.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    f.id_fun();
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let n = f.var(0);
    let inner = f.def(200, &[one, n]);
    let t = f.def(700, &[inner]);
    assert_eq!(f.simplify_show(t), "d700 (c21 (@0))");
    let mut tc = f.tc();
    let nf = normalise(&mut tc, t).expect("normalise");
    assert_eq!(f.show(nf), "c21 (@0)");
}

#[test]
fn simplify_leaves_a_match_stuck_on_a_neutral() {
    // `P (n + zero)` ==> `P (n + zero)`.
    let mut f = fix();
    let (zero, _, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let n = f.var(0);
    let t = f.def(200, &[n, z]);
    assert_eq!(f.simplify_show(t), "d200 (@0) (c20)");
}

#[test]
fn simplify_counts_a_constructor_that_falls_to_the_catch_all() {
    // `f true = zero; f _ = suc zero`: `P (f false)` ==> `P (suc zero)`.
    let mut f = fix();
    let (t_, f_) = bools(&mut f);
    let (zero, suc, _) = peano(&mut f);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let cs = vec![
        f.clause(vec![f.pc(t_, vec![])], Some(z)),
        f.clause(vec![f.pv("b", 0)], Some(one)),
    ];
    let d = f.add_fun(100, cs);
    f.compile(d);
    let ff = f.con(f_, &[]);
    let t = f.def(100, &[ff]);
    assert_eq!(f.simplify_show(t), "c21 (c20)");
}

#[test]
fn simplify_unfolds_a_copattern_projection() {
    // `rep n .hd = suc n`: `P (hd (rep (id n)))` ==> `P (suc (id n))`.
    let mut f = fix();
    let (_, suc, _) = peano(&mut f);
    f.id_fun();
    let n0 = f.var(0);
    let body = f.con(suc, &[n0]);
    let hd = Arg::new(
        default_arg_info(),
        unnamed(Pattern::ProjP(agda_syntax::common::ProjOrigin::ProjSystem, QNameId(45))),
    );
    let d = f.add_fun(510, vec![f.clause(vec![f.pv("n", 0), hd], Some(body))]);
    f.compile(d);
    let n = f.var(0);
    let idn = f.def(700, &[n]);
    let t = f.st.terms.def(
        Tier::Persistent,
        QNameId(510),
        &[
            Elim::Apply(f.info, idn),
            Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, QNameId(45)),
        ],
    );
    assert_eq!(f.simplify_show(t), "c21 (d700 (@0))");
}

#[test]
fn simplify_beta_reduces_a_lambda_returned_by_a_match() {
    // `k true = λ n → n`: `P (k true (id n))` ==> `P (id n)`.
    let mut f = fix();
    let (t_, _) = bools(&mut f);
    f.id_fun();
    let v0 = f.var(0);
    let lam = f.st.terms.lam(
        Tier::Persistent,
        f.info,
        Abs {
            kind: AbsKind::Abs,
            name: intern("n"),
            body: v0,
        },
    );
    let d = f.add_fun(101, vec![f.clause(vec![f.pc(t_, vec![])], Some(lam))]);
    f.compile(d);
    let tt = f.con(t_, &[]);
    let n = f.var(0);
    let idn = f.def(700, &[n]);
    let t = f.def(101, &[tt, idn]);
    assert_eq!(f.simplify_show(t), "d700 (@0)");
}

#[test]
fn simplify_turns_a_partially_applied_match_into_a_lambda() {
    // `g true n = n`: `g true` is `λ n → n` (`CompiledClause/Match.hs:87`).
    // Batch `whnf` gives the same lambda (`finish_done`; it used to go stuck,
    // which failed `Cubical.Data.Nat.Properties`' `minSuc`).
    let mut f = fix();
    let (t_, _) = bools(&mut f);
    let n = f.var(0);
    let d = f.add_fun(102, vec![f.clause(vec![f.pc(t_, vec![]), f.pv("n", 0)], Some(n))]);
    f.compile(d);
    let tt = f.con(t_, &[]);
    let t = f.def(102, &[tt]);
    assert_eq!(f.simplify_show(t), "\\.@0");
    assert_eq!(f.whnf_show(t), "\\.@0");
}

/// The collector (`reduce::gc`), under forced collections.
mod gc_stress;

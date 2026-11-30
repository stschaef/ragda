//! The collector (`reduce::gc`) under forced collections.
//!
//! Each test compares a reduction with a collection before every step (or
//! every few steps) against the same reduction with none.  A collection that
//! loses a root shows up either as a panic (a read of a hole, or a thunk id
//! below the base) or as a different answer; either fails the test.

use super::*;

/// Run `body` with a collection forced every `n` steps on this thread, and
/// say how many collections it ran.
fn with_gc_stress<R>(n: u64, body: impl FnOnce() -> R) -> (R, u64) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            crate::reduce::gc::TEST_STRESS.with(|c| c.set(0));
        }
    }
    crate::reduce::gc::TEST_STRESS.with(|c| c.set(n));
    let _reset = Reset;
    let before = crate::reduce::gc::TEST_RUNS.with(|c| c.get());
    let r = body();
    (r, crate::reduce::gc::TEST_RUNS.with(|c| c.get()) - before)
}

/// `not` (100), Peano `plus` (200), and
/// `count zero t = t; count (suc n) t = count n (not t)` (300): a tail loop
/// whose accumulator is a chain of unforced `not` thunks until the very end,
/// so the live heap grows while the garbage does too.  Returns
/// `(true, zero, suc)`.
fn count_fix(f: &mut Fix) -> (ConHeadId, ConHeadId, ConHeadId) {
    let (t_, f_) = bools(f);
    let tt = f.con(t_, &[]);
    let ff = f.con(f_, &[]);
    let nd = f.add_fun(
        100,
        vec![
            f.clause(vec![f.pc(t_, vec![])], Some(ff)),
            f.clause(vec![f.pc(f_, vec![])], Some(tt)),
        ],
    );
    f.compile(nd);
    let (zero, suc, _) = peano(f);
    let t0 = f.var(0);
    let c1 = f.clause(vec![f.pc(zero, vec![]), f.pv("t", 0)], Some(t0));
    let n = f.var(1);
    let t = f.var(0);
    let nt = f.def(100, &[t]);
    let rec = f.def(300, &[n, nt]);
    let c2 = f.clause(vec![f.pc(suc, vec![f.pv("n", 1)]), f.pv("t", 0)], Some(rec));
    let d = f.add_fun(300, vec![c1, c2]);
    f.compile(d);
    (t_, zero, suc)
}

fn unary(f: &mut Fix, zero: ConHeadId, suc: ConHeadId, n: u32) -> TermId {
    let mut t = f.con(zero, &[]);
    for _ in 0..n {
        t = f.con(suc, &[t]);
    }
    t
}

#[test]
fn a_collection_every_step_does_not_change_a_tail_loop() {
    for n in [0u32, 1, 2, 7, 1500, 1501] {
        let mut f = fix();
        let (t_, zero, suc) = count_fix(&mut f);
        let num = unary(&mut f, zero, suc, n);
        let tt = f.con(t_, &[]);
        let t = f.def(300, &[num, tt]);
        let plain = f.whnf_show(t);
        // Drop the whnf cache, or the second run never starts a machine.
        f.st.bump_reduce_generation();
        let (stressed, runs) = with_gc_stress(1, || f.whnf_show(t));
        assert_eq!(plain, stressed, "count {n}");
        assert_eq!(plain, if n % 2 == 0 { "c10" } else { "c11" }, "count {n}");
        assert!(runs > 0, "no collection ran for count {n}");
        let mut tc = f.tc();
        let a = normalise(&mut tc, t).expect("normalise");
        let a = show_term(&f.st.terms, a);
        f.st.bump_reduce_generation();
        let (b, _) = with_gc_stress(3, || {
            let mut tc = f.tc();
            let b = normalise(&mut tc, t).expect("normalise");
            show_term(&f.st.terms, b)
        });
        assert_eq!(a, b, "normalise count {n}");
    }
}

#[test]
fn a_collection_every_step_does_not_change_nested_recursion() {
    // `plus (plus 40 30) 20`: the inner `plus` is matched on through a
    // `CaseArg` frame, so collections run with a deep control stack.
    let mut f = fix();
    let (zero, suc, _) = peano(&mut f);
    let a = unary(&mut f, zero, suc, 40);
    let b = unary(&mut f, zero, suc, 30);
    let c = unary(&mut f, zero, suc, 20);
    let inner = f.def(200, &[a, b]);
    let t = f.def(200, &[inner, c]);
    let mut tc = f.tc();
    let plain = normalise(&mut tc, t).expect("normalise");
    let plain = show_term(&f.st.terms, plain);
    for n in [1u64, 2, 5] {
        f.st.bump_reduce_generation();
        let (stressed, runs) = with_gc_stress(n, || {
            let mut tc = f.tc();
            let r = normalise(&mut tc, t).expect("normalise");
            show_term(&f.st.terms, r)
        });
        assert_eq!(plain, stressed, "stress {n}");
        assert!(runs > 0);
    }
}

/// A collection frees: a long tail loop's live heap stays small.
#[test]
fn a_tail_loop_runs_in_bounded_space() {
    let mut f = fix();
    let (t_, zero, suc) = count_fix(&mut f);
    // A strict accumulator would be the obvious test, but `count`'s is
    // lazy; what must stay bounded is everything *but* the accumulator.
    // 1500: forcing the accumulator at the end takes two frames per `not`,
    // under the 4096-frame depth limit.
    let num = unary(&mut f, zero, suc, 1500);
    let tt = f.con(t_, &[]);
    let t = f.def(300, &[num, tt]);
    let before = f.st.terms.scratch_mark();
    let (r, runs) = with_gc_stress(64, || f.whnf_show(t));
    assert_eq!(r, "c10");
    assert!(runs > 10);
    // Everything the collections moved is a hole now; what is still held is
    // at most a few collections' worth, not the whole run.
    let held = f.st.terms.scratch_live_bytes_since(before);
    let total = f.st.terms.scratch_bytes_since(before);
    // (A sliding collection re-uses the index space: nothing to compare.
    // In values mode the loop decodes nothing and allocates next to no
    // scratch: nothing to compare either.)
    if !crate::syntax_internal::compact::slide_always() && total > 4096 {
        assert!(held * 2 < total, "held {held} of {total} bytes");
    }
}

/// `foo zero t = t; foo (suc n) t = foo n true` (`Succeed/Issue2159`'s
/// loop), with clause bodies evaluated in an environment (lazy mode): the
/// thunk of the closed argument `true` must not keep the environment it was
/// built under (`trimEnvironment`, `Fast.hs:859`), or every step's
/// environment stays reachable through the next one's and no collection
/// frees any.
#[test]
fn a_closed_argument_does_not_keep_its_environment() {
    let mut f = fix();
    f.st.terms.set_subst_mode(crate::substitute::lazy::SubstMode::Lazy);
    let (t_, _) = bools(&mut f);
    let (zero, suc, _) = peano(&mut f);
    let t0 = f.var(0);
    let c1 = f.clause(vec![f.pc(zero, vec![]), f.pv("t", 0)], Some(t0));
    let n = f.var(1);
    let tt = f.con(t_, &[]);
    let rec = f.def(310, &[n, tt]);
    let c2 = f.clause(vec![f.pc(suc, vec![f.pv("n", 1)]), f.pv("t", 0)], Some(rec));
    let d = f.add_fun(310, vec![c1, c2]);
    f.compile(d);
    let num = unary(&mut f, zero, suc, 1500);
    let t = f.def(310, &[num, tt]);
    crate::reduce::gc::TEST_KEPT_MAX.with(|c| c.set(0));
    let (r, runs) = with_gc_stress(64, || f.whnf_show(t));
    assert_eq!(r, "c10");
    assert!(runs > 10);
    let kept = crate::reduce::gc::TEST_KEPT_MAX.with(|c| c.get());
    assert!(kept < 64, "a collection kept {kept} thunks and environment cells");
}

/// Every other test of the module again, with a collection before every
/// step.
#[test]
fn every_reduction_test_passes_with_a_collection_every_step() {
    let tests: &[fn()] = &[
        beta_reduces_an_application,
        beta_under_a_noabs_binder_drops_the_argument,
        a_variable_head_is_a_value_with_its_spine,
        the_machine_is_iterative_far_past_the_rust_stack,
        a_two_clause_boolean_function_reduces,
        a_stuck_scrutinee_reports_stuck_on_the_elimination,
        a_catch_all_clause_is_expanded_into_every_branch,
        a_failure_inside_a_branch_backtracks_to_an_outer_catch_all,
        taking_a_catch_all_does_not_discard_the_outer_alternatives,
        clause_order_is_respected_when_an_earlier_clause_also_matches,
        a_clause_body_is_strengthened_by_its_pattern_variables,
        recursion_reduces_and_the_result_is_a_normal_form_head,
        normalise_runs_the_recursion_to_the_end,
        deep_recursion_does_not_use_the_rust_stack,
        a_projection_applied_to_a_record_value_reduces,
        copattern_clauses_compile_and_reduce,
        an_eta_branch_expands_a_neutral_record_argument,
        an_unconfirmed_function_unfolds_but_not_without_the_flag,
        all_reductions_deletes_only_non_terminating,
        dont_reduce_defs_blocks_a_named_definition,
        a_function_with_no_clauses_reports_missing_clauses,
        an_uninstantiated_meta_blocks_and_names_itself,
        a_meta_scrutinee_propagates_its_blocker_through_the_match,
        instantiate_handles_exact_under_and_over_application,
        the_whnf_cache_hits_on_a_repeated_persistent_term,
        a_meta_assignment_invalidates_the_cache,
        the_cache_is_bounded,
        a_scratch_term_is_never_cached,
        whnf_promoting_reclaims_the_scratch_tier,
        a_nat_literal_matches_zero_and_suc_once_the_builtins_are_known,
        a_black_hole_is_an_error_and_not_a_hang,
        normalise_is_iterative_too,
        simplify_unfolds_a_function_that_matches_a_constructor,
        simplify_keeps_an_alias_and_simplifies_its_arguments,
        simplify_leaves_a_match_stuck_on_a_neutral,
        simplify_counts_a_constructor_that_falls_to_the_catch_all,
        simplify_unfolds_a_copattern_projection,
        simplify_beta_reduces_a_lambda_returned_by_a_match,
        simplify_turns_a_partially_applied_match_into_a_lambda,
    ];
    let ((), runs) = with_gc_stress(1, || {
        for t in tests {
            t();
        }
    });
    assert!(runs > 1000, "only {runs} collections ran");
}

/// A truncation below a collection's hole re-uses its indices, as it would
/// any others above the mark (`Slab::truncate`).
#[test]
fn whnf_promoting_truncates_through_a_collection() {
    let mut f = fix();
    let (t_, zero, suc) = count_fix(&mut f);
    let num = unary(&mut f, zero, suc, 200);
    let tt = f.con(t_, &[]);
    let t = f.def(300, &[num, tt]);
    let before = f.st.terms.scratch_mark();
    let (r, runs) = with_gc_stress(7, || {
        let mut tc = f.tc();
        whnf_promoting(&mut tc, t).expect("whnf").ignore()
    });
    assert!(runs > 0);
    assert!(!r.is_scratch());
    // (`arena-paranoia` keeps the index space on truncation, by design.)
    if !crate::syntax_internal::arena::Paranoia::enabled() {
        assert_eq!(f.st.terms.scratch_mark(), before);
    }
    // And the index space is usable again.
    let again = f.whnf_show(t);
    assert_eq!(again, "c10");
}

/// White-box: every per-thunk and per-environment memo survives a
/// collection, by value.  A quoted form or a memoised substitution that is
/// not a root names a hole afterwards, and reading it back panics.
#[test]
fn memoised_quotes_and_substitutions_survive_a_collection() {
    use crate::syntax_internal::Subst;
    let mut f = fix();
    let info = f.info;
    let v1 = f.var(1);
    let mut tc = Tc::new(&mut f.st);
    let mark = tc.st.terms.scratch_mark();
    // A scratch value `S = d900 @1` bound in an environment.
    let s = tc
        .st
        .terms
        .def(Tier::Scratch, QNameId(900), &[Elim::Apply(info, v1)]);
    let mut m = Machine::new();
    m.gc_floor = Some(mark);
    m.gc_stamp = tc.st.long_lived_stamp();
    let p = m.value_thunk(s);
    let e = m.push_env(p, NIL_ENV);
    // `T = d901 @0` under that environment: quoting it builds a new scratch
    // node `d901 (d900 @1)`, memoised in the thunk only.
    let v0 = tc.st.terms.var(Tier::Persistent, 0, &[]);
    let body = tc
        .st
        .terms
        .def(Tier::Persistent, QNameId(901), &[Elim::Apply(info, v0)]);
    let t = m.new_thunk(body, e);
    let q = m.quote(&mut tc.st.terms, t);
    let rho = m.env_substitution(&mut tc.st.terms, e);
    // Lazy mode: the quote is a deferred node; force it for the &Terms printer.
    tc.st.terms.force_deep(q);
    let q_show = show_term(&tc.st.terms, q);
    assert_eq!(q_show, "d901 (d900 (@1))");
    assert!(matches!(tc.st.terms.subst(rho), Subst::Cons { .. }));
    // Garbage the collection must drop.
    for _ in 0..100 {
        let _ = tc
            .st
            .terms
            .def(Tier::Scratch, QNameId(902), &[Elim::Apply(info, v1)]);
    }
    let mut spine: Spine = SmallVec::new();
    spine.push(Slot {
        elim: SElim::Apply(info, t),
        reduced: Red::NONE,
    });
    // An Eval focus's spine lives on the machine's argument stack.
    let base = m.push_spine(&spine);
    let mut focus = Focus::Eval { term: body, env: e, base };
    m.collect(&mut tc, &mut focus).expect("collection");
    let Focus::Eval { env: e2, .. } = &focus else {
        unreachable!()
    };
    let e2 = *e2;
    let SElim::Apply(_, t2) = m.sp(0).elim else {
        unreachable!()
    };
    assert_ne!(t2, t, "the thunk moved");
    assert_ne!(e2, e, "the environment moved");
    // Read the memos directly: recomputing them would hide a lost root.
    let q2 = m.thunks[ti(m.thunk_base, t2)]
        .quoted
        .expect("the quote memo survives");
    if !crate::syntax_internal::compact::slide_always() {
        assert_ne!(q2, q, "the quoted form moved");
    }
    tc.st.terms.force_deep(q2);
    assert_eq!(show_term(&tc.st.terms, q2), q_show);
    let rho2 = m.envs[ei(m.env_base, e2)].subst().expect("the substitution memo survives");
    if !crate::syntax_internal::compact::slide_always() {
        assert_ne!(rho2, rho, "the substitution moved");
    }
    match tc.st.terms.subst(rho2) {
        Subst::Cons { terms, .. } => {
            let u = tc.st.terms.subst_run(terms)[0];
            assert_eq!(show_term(&tc.st.terms, u), "d900 (@1)");
        }
        other => panic!("expected a cons substitution, got {other:?}"),
    }
    // What was collected is gone: only the survivors are held.
    let held = tc.st.terms.scratch_live_bytes_since(mark);
    assert!(held < 10 * 24 + 4 * 16, "{held} bytes held");
}

/// Small naturals are immediate: canonical without a table entry, so a loop
/// counting a literal down leaves the literal table alone.
#[test]
fn small_naturals_are_immediate_and_a_countdown_interns_nothing() {
    use crate::syntax_internal::LIT_IMM_BIT;
    use agda_syntax::literal::Literal;
    use num_bigint::BigInt;
    let mut f = fix();
    let n0 = f.st.terms.literal_count();
    let a = f.st.terms.intern_literal(Literal::LitNat(BigInt::from(5)));
    let b = f.st.terms.intern_literal(Literal::LitNat(BigInt::from(5u64)));
    assert_eq!(a, b);
    assert_eq!(a.0, LIT_IMM_BIT | 5);
    assert_eq!(*f.st.terms.literal(a), Literal::LitNat(BigInt::from(5)));
    let top = f.st.terms.intern_literal(Literal::LitNat(BigInt::from(LIT_IMM_BIT - 1)));
    assert_eq!(top.0, u32::MAX);
    assert_eq!(f.st.terms.literal_count(), n0, "no table entry for a small natural");
    // At and above 2^31 the table takes over, canonically too.
    let big = Literal::LitNat(BigInt::from(LIT_IMM_BIT));
    let c = f.st.terms.intern_literal(big.clone());
    let d = f.st.terms.intern_literal(big.clone());
    assert_eq!(c, d);
    assert_eq!(c.0 & LIT_IMM_BIT, 0);
    assert_eq!(*f.st.terms.literal(c), big);
    assert_eq!(f.st.terms.literal_count(), n0 + 1);
    // Neither a negative "natural" nor another kind is immediate.
    let neg = f.st.terms.intern_literal(Literal::LitNat(BigInt::from(-1)));
    assert_eq!(neg.0 & LIT_IMM_BIT, 0);

    // `count 1500 true` on a *literal*: each step matches `suc` by
    // subtracting one, a fresh natural per step.
    let (t_, _zero, _suc) = count_fix(&mut f);
    f.st.set_nat_constructors(QNameId(20), QNameId(21));
    let num = f.nat(1500);
    let tt = f.con(t_, &[]);
    let t = f.def(300, &[num, tt]);
    let before = f.st.terms.literal_count();
    assert_eq!(f.whnf_show(t), "c10");
    assert_eq!(f.st.terms.literal_count(), before);
}

/// The control stack has no frame-count limit: forcing a lazy accumulator
/// 50 000 `not`s deep (two frames each) completes, as in `agda`.  It used
/// to stop at 4096 frames with `DepthExceeded`.
#[test]
fn a_deep_lazy_accumulator_is_forced_without_a_frame_limit() {
    let mut f = fix();
    let (t_, zero, suc) = count_fix(&mut f);
    let num = unary(&mut f, zero, suc, 50_000);
    let tt = f.con(t_, &[]);
    let t = f.def(300, &[num, tt]);
    assert_eq!(f.whnf_show(t), "c10");
}

/// ...and a genuinely unbounded nesting still refuses, on memory or steps,
/// never by overflowing anything: `bad x = plus (bad x) x` forces `bad x`
/// inside a match on it, forever.
#[test]
fn an_unbounded_nesting_still_refuses() {
    // The guard is the process's memory limit (`mem_guard`); this thread gets
    // one 256 MiB above what the process holds now.
    let rss = crate::mem_guard::rss_bytes().expect("/proc/self/status");
    crate::mem_guard::TEST_THRESHOLD.with(|c| c.set(Some(rss + (256 << 20))));
    let mut f = fix();
    let (_zero, _suc, _) = peano(&mut f);
    let x = f.var(0);
    let rec = f.def(400, &[x]);
    let body = f.def(200, &[rec, x]);
    let c = f.clause(vec![f.pv("x", 0)], Some(body));
    let d = f.add_fun(400, vec![c]);
    f.compile(d);
    let v = f.var(0);
    let t = f.def(400, &[v]);
    let mut tc = f.tc();
    match whnf(&mut tc, t) {
        Err(TCErr::OutOfMemory(_)) => {}
        other => panic!("expected a budget refusal, got {:?}", other.map(|_| ())),
    }
}

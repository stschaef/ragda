//! The constraint solver loop: parking, waking, discharging, and rollback.

use super::{fix, new_meta, Fix};
use crate::conversion::sorts;
use crate::monad::state::{Constraint, Defn};
use crate::syntax_internal::{Blocker, QNameId, Tier, Type, Univ};

/// A blocked type `?t : Set₀`, and the meta standing for it.
fn blocked_type(fx: &mut Fix) -> (agda_syntax::common::MetaId, Type) {
    let mut tc = fx.tc();
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
    let s0 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let s1 = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let set0_tm = tc.st.terms.sort_term(Tier::Persistent, s0);
    let (m, tt) = new_meta(
        &mut tc,
        Type {
            sort: s1,
            term: set0_tm,
        },
    );
    (m, Type { sort: s0, term: tt })
}

/// The happy path through the whole loop: a sort comparison parks a
/// `SortCmp`, solving the sort meta wakes it, re-running it succeeds, and the
/// sleeping queue empties.
#[test]
fn waking_a_sort_constraint_discharges_it() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let s1 = fx.set(1);
    let mut tc = fx.tc();
    let sm = crate::meta_vars::new_sort_meta(&mut tc).unwrap();

    // `?s =< Set 1`: `leqSort` has no rule for a meta on the left, so it
    // postpones on `?s`.
    //
    // `Set 1` rather than `Set 0` on purpose: `Set 0` is a *bottom* sort when
    // `--prop` is off, so `leqSort _ (Type (ClosedLevel 0))` is `equalSort`
    // and would solve the meta outright rather than postponing.
    sorts::leq_sort(&mut tc, sm, s1).unwrap();
    assert_eq!(
        tc.st.sleeping_constraints().count(),
        1,
        "the comparison must park a SortCmp"
    );
    let crate::syntax_internal::Sort::MetaS(m, _) = tc.st.terms.view_sort(sm) else {
        panic!("expected a sort meta");
    };

    // Solving `?s := Set 0` wakes it; re-running `Set 0 =< Set 1` succeeds.
    sorts::equal_sort(&mut tc, sm, s0).unwrap();
    assert!(!tc.st.is_open_meta(m));
    assert_eq!(
        tc.st.sleeping_constraints().count(),
        0,
        "the woken constraint must be discharged, not re-parked"
    );
}

/// The counterpart: `Set 0` *is* a bottom sort with `--prop` off, so
/// `?s =< Set 0` solves the meta on the spot rather than postponing.
#[test]
fn set_zero_is_a_bottom_sort() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let mut tc = fx.tc();
    let sm = crate::meta_vars::new_sort_meta(&mut tc).unwrap();
    sorts::leq_sort(&mut tc, sm, s0).unwrap();
    let crate::syntax_internal::Sort::MetaS(m, _) = tc.st.terms.view_sort(sm) else {
        panic!("expected a sort meta");
    };
    assert!(
        !tc.st.is_open_meta(m),
        "?s =< Set 0 forces ?s = Set 0 when Prop is off"
    );
    assert_eq!(tc.st.sleeping_constraints().count(), 0);
}

/// A constraint that wakes and still cannot be decided goes back to sleep in
/// its *own* arena slot, rather than allocating a second record.
#[test]
fn a_reparked_constraint_reuses_its_slot() {
    let mut fx = fix();
    let s1 = fx.set(1);
    let mut tc = fx.tc();
    let s_outer = crate::meta_vars::new_sort_meta(&mut tc).unwrap();
    let s_inner = crate::meta_vars::new_sort_meta(&mut tc).unwrap();

    // `?s1 =< Set 1` parks on `?s1`.
    sorts::leq_sort(&mut tc, s_outer, s1).unwrap();
    let before: Vec<_> = tc.st.sleeping_constraints().collect();
    assert_eq!(before.len(), 1);

    // Solve one of the two sort metas with the other, which wakes the
    // constraint; `?s =< Set 1` is still undecidable, so it sleeps again.
    sorts::equal_sort(&mut tc, s_outer, s_inner).unwrap();
    let after: Vec<_> = tc.st.sleeping_constraints().collect();
    assert_eq!(
        after, before,
        "the same arena slot is reused; upstream would allocate a second record"
    );
    // And it is indexed on whichever meta is still open.
    let mut ms = Vec::new();
    tc.st.constraint(after[0]).unblocker.blocking_metas(&mut ms);
    assert_eq!(ms.len(), 1);
    assert!(
        tc.st.is_open_meta(ms[0]),
        "a sleeping constraint never blocks on a solved meta"
    );
}

/// Rolling a speculative branch back removes the constraints it parked, and
/// leaves the arena and the wake-up index consistent.
#[test]
fn rollback_removes_a_speculatively_parked_constraint() {
    let mut fx = fix();
    let _a = fx.postulate_type(1);
    let _b = fx.postulate_type(2);
    let (tm, blocked_ty) = blocked_type(&mut fx);
    let mut tc = fx.tc();
    let u = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let v = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);

    let before = tc.st.sleeping_constraints().count();
    let mark = tc.st.undo_mark();
    // Park a constraint, then fail the branch for an unrelated reason.
    crate::conversion::equal_term(&mut tc, blocked_ty, u, v).unwrap();
    assert_eq!(tc.st.sleeping_constraints().count(), before + 1);
    tc.st.rollback(mark);
    assert_eq!(
        tc.st.sleeping_constraints().count(),
        before,
        "the rollback must take the constraint with it"
    );
    // The wake-up index must not hand out the dead id.
    assert!(tc.st.wake_constraints_on_meta(tm).is_empty());
    assert!(tc.st.constraints_for_problem(agda_syntax::common::ProblemId(0)).is_empty());
}

/// `addConstraint` must not be given a blocker that mentions an
/// already-solved meta; the solver calls `updateBlocker` first, and this pins
/// that it actually strips the solved one.
#[test]
fn update_blocker_drops_solved_metas() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let mut tc = fx.tc();
    let (m1, _) = new_meta(&mut tc, a);
    let (m2, _) = new_meta(&mut tc, a);
    let b = Blocker::all([Blocker::UnblockOnMeta(m1), Blocker::UnblockOnMeta(m2)]);
    // Nothing solved yet: unchanged.
    assert_eq!(
        crate::constraints::update_blocker(&mut tc, b.clone()).unwrap(),
        b
    );
    // Solve `m1`; the conjunction sheds it.
    let sol = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    crate::meta_vars::assign_term(&mut tc, m1, &[], sol).unwrap();
    assert_eq!(
        crate::constraints::update_blocker(&mut tc, b).unwrap(),
        Blocker::UnblockOnMeta(m2)
    );
    // A disjunction mentioning it collapses to `alwaysUnblock` instead.
    let any = Blocker::any([Blocker::UnblockOnMeta(m1), Blocker::UnblockOnMeta(m2)]);
    assert!(crate::constraints::update_blocker(&mut tc, any)
        .unwrap()
        .is_always());
}

/// `guardConstraint c m`: run `m`, and solve `c` only if `m` left nothing
/// behind.
#[test]
fn guard_constraint_defers_until_its_guard_is_discharged() {
    let mut fx = fix();
    let _a = fx.postulate_type(1);
    let _b = fx.postulate_type(2);
    let (_, blocked_ty) = blocked_type(&mut fx);
    let mut tc = fx.tc();
    let u = tc.st.terms.def(Tier::Persistent, QNameId(1), &[]);
    let v = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let (m3, _) = {
        let a = Type {
            sort: blocked_ty.sort,
            term: tc.st.terms.def(Tier::Persistent, QNameId(1), &[]),
        };
        new_meta(&mut tc, a)
    };

    // The guard postpones, so the guarded constraint is parked on the problem
    // rather than solved.
    crate::constraints::guard_constraint(
        &mut tc,
        Constraint::CheckMetaInst(m3),
        |tc| crate::conversion::equal_term(tc, blocked_ty, u, v),
    )
    .unwrap();
    let cs: Vec<_> = tc.st.sleeping_constraints().collect();
    assert_eq!(cs.len(), 2, "the guard's constraint and the guarded one");
    let mut ps = Vec::new();
    tc.st.constraint(cs[1]).unblocker.blocking_problems(&mut ps);
    assert_eq!(ps.len(), 1, "the guarded constraint blocks on the problem");
}

/// A definition that is not in the signature blocks on its name rather than
/// crashing, which is what `Blocker::UnblockOnDef` is for.
#[test]
fn an_unknown_head_blocks_on_its_name() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    fx.add_def(QNameId(2), a, Defn::Axiom { constr_transp: false });
    let mut tc = fx.tc();
    // `QNameId(99)` was never added.
    let r = crate::conversion::atom::compute_def_head_type(&mut tc, QNameId(99));
    assert!(matches!(
        r,
        Err(crate::monad::base::TCErr::PatternErr(ref b))
            if *b == Blocker::UnblockOnDef(QNameId(99))
    ));
}

/// Regression, `test/Succeed/Issue3859b.agda`: a **solved** sort metavariable
/// must never reach `metaCheck`, because `metaCheck`'s "meta is already
/// solved" arm blocks on it — and a blocker naming a solved meta is not a
/// blocker at all.
///
/// The chain, each link measured rather than assumed: `update_blocker`
/// rewrites a blocker on a solved meta to `alwaysUnblock`;
/// `TCState::add_constraint` files an always-blocked constraint on the
/// **awake** queue; and the enclosing `solve_awake_constraints` drains it
/// straight back into the same violation.  No progress, and one fresh
/// constraint, closure and batch of scratch nodes per turn: 6.5 GiB and a
/// 120 s timeout on a sixteen-line file.
///
/// Upstream never gets there, because `instance Occurs Sort` opens with
/// `unfold s` (`instantiate` under `NoUnfold`).  `occurs::unfold_sort` is that
/// call, and this is what pins it.  The irrelevant modality below is what
/// makes `metaCheck` look past its early `moreUsableModality` exit, which is
/// the configuration the failing file reached.
#[test]
fn a_solved_sort_meta_never_reaches_meta_check() {
    let mut fx = fix();
    let s0 = fx.set(0);
    let ty = fx.ty_set0;
    let mut tc = fx.tc();
    let (m, _) = new_meta(&mut tc, ty);

    let sm = crate::meta_vars::new_sort_meta(&mut tc).unwrap();
    let crate::syntax_internal::Sort::MetaS(ms, _) = tc.st.terms.view_sort(sm) else {
        panic!("new_sort_meta must produce a MetaS");
    };
    sorts::equal_sort(&mut tc, sm, s0).unwrap();
    assert!(!tc.st.is_open_meta(ms), "?s := Set 0 must have been recorded");

    let mut md = agda_syntax::common::default_modality();
    md.relevance = agda_syntax::common::irrelevant();
    tc.st.set_meta_modality(ms, md);

    // The candidate solution still *spells* `?s`: `instantiate` is term-shaped
    // and never looked inside a `Sort` node, so the occurs walker is the first
    // thing that sees it.
    let v = tc.st.terms.sort_term(Tier::Scratch, sm);
    let xs = crate::free::free_var_map(&mut tc.st.terms, &Vec::<crate::syntax_internal::Elim>::new());
    match crate::meta_vars::occurs::occurs_check(&mut tc, m, &xs, v) {
        Ok(_) => {}
        Err(crate::monad::base::TCErr::PatternErr(b)) => {
            let after = crate::constraints::update_blocker(&mut tc, b.clone()).unwrap();
            assert!(
                !after.is_always(),
                "the occurs check blocked on {b:?}; update_blocker collapses that to \
                 {after:?}, and an always-blocked constraint is re-queued awake for ever"
            );
        }
        Err(e) => panic!("unexpected error: {e:?}"),
    }
}

/// **A failed shortcut assignment must be undone.**
///
/// `compareAs`'s meta shortcut is wrapped in upstream's
///
/// ```haskell
/// orelse m h = catchError m (\_ -> h)
/// ```
///
/// and `catchError` — as opposed to `catchError_` — *restores the `TCState`*
/// for every error that is not a `PatternErr`.  That rollback is load-bearing,
/// because `assign` calls `wakeupConstraints`: a constraint parked earlier is
/// re-run **inside** the shortcut, and if it reports a genuine `TypeError` the
/// handler throws the error away.  Without the rollback the fallback then runs
/// on a state in which the offending meta is *already solved*, so it compares
/// the solution with itself, says yes, and the program is accepted.
///
/// The fixture is the smallest instance of the wrong accept found in
/// `~/agda/test`-shaped source:
///
/// ```agda
/// T true = Unit; T false = Empty
/// data D (b : Bool) : Set where mk : (x : T b) → D b
/// bad : Unit → D false
/// bad = mk          -- agda rejects; ragda accepted it
/// ```
///
/// There the parked constraint is `Unit ≤ T ?b` and the shortcut is
/// `?b := false` from `D ?b =?= D false`.  Here `p =?= ?m` stands in for the
/// parked constraint and `?m =?= q` for the shortcut; `p` and `q` are distinct
/// postulates, so waking must fail.
///
/// The second half is the guard against a blanket reject: the *same* shortcut
/// with a parked constraint that the solution satisfies still succeeds.
#[test]
fn a_failed_shortcut_assignment_is_rolled_back() {
    // `?m =?= q` with `p =?= ?m` parked: waking gives `p =?= q`, which is false.
    {
        let mut fx = fix();
        let a = fx.postulate_type(1);
        fx.add_def(QNameId(2), a, Defn::Axiom { constr_transp: false });
        fx.add_def(QNameId(3), a, Defn::Axiom { constr_transp: false });
        let mut tc = fx.tc();
        let p = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
        let q = tc.st.terms.def(Tier::Persistent, QNameId(3), &[]);
        let (m, mt) = super::new_meta(&mut tc, a);
        park_value_cmp(&mut tc, m, a, p, mt);

        let r = crate::conversion::equal_term(&mut tc, a, mt, q);
        assert!(
            r.is_err(),
            "the woken constraint says p /= q, so the comparison must fail; \
             swallowing it and retrying on the already-assigned meta is the wrong accept"
        );
    }

    // The same shape with a *satisfiable* parked constraint still succeeds.
    {
        let mut fx = fix();
        let a = fx.postulate_type(1);
        fx.add_def(QNameId(2), a, Defn::Axiom { constr_transp: false });
        let mut tc = fx.tc();
        let p = tc.st.terms.def(Tier::Persistent, QNameId(2), &[]);
        let (m, mt) = super::new_meta(&mut tc, a);
        park_value_cmp(&mut tc, m, a, p, mt);

        crate::conversion::equal_term(&mut tc, a, mt, p)
            .expect("?m := p discharges `p =?= ?m`; this must still be accepted");
        assert!(!tc.st.is_open_meta(m), "?m must have been solved");
        assert_eq!(
            tc.st.sleeping_constraints().count(),
            0,
            "the woken constraint must be discharged, not re-parked"
        );
    }
}

/// Park `lhs =?= rhs : ty` asleep on `m`, the way `catchConstraint` would.
fn park_value_cmp(
    tc: &mut crate::monad::base::Tc<'_>,
    m: agda_syntax::common::MetaId,
    ty: Type,
    lhs: crate::syntax_internal::TermId,
    rhs: crate::syntax_internal::TermId,
) {
    let pty = tc.st.terms.promote_ty(ty);
    let lhs = tc.st.terms.promote(lhs);
    let rhs = tc.st.terms.promote(rhs);
    crate::constraints::add_constraint(
        tc,
        Blocker::UnblockOnMeta(m),
        Constraint::ValueCmp {
            cmp: crate::monad::base::Comparison::CmpEq,
            as_kind: crate::monad::state::CompareAsKind::TermsOf,
            ty: pty,
            lhs,
            rhs,
        },
    )
    .unwrap();
}

/// `blockTermOnProblem`'s twin link is a *listener* on the blocked meta
/// (`listenToMeta (CheckConstraint i cmp) x`, `MetaVars.hs:600`), not a
/// sleeping constraint: `wakeupConstraints_` wakes every sleeping constraint
/// whose blocker names no problem, whatever metas it names, and must not
/// reach it.  When it did, `twin =?= x` ran against the still-blocked `x` and
/// solved `twin := x`.  Only `x`'s instantiation runs the link.
#[test]
fn a_blocked_terms_twin_is_linked_only_when_the_term_unblocks() {
    use crate::monad::base::{Comparison, Judgement, MetaInstantiation};
    use crate::syntax_internal::{Elim, Term};
    use crate::telescope::Teletype;
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let ch = fx.data_with_con(3, 4, a);
    let info = fx.info;
    let dty_term = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let dty = Type { sort: fx.set0, term: dty_term };
    super::in_context(&mut fx, a, 1, |tc| {
        // `?m : D` in the context `x : A`.
        let tel = tc.context_telescope();
        let mm = crate::meta_vars::new_meta_with(
            tc,
            Judgement::HasType {
                cmp: Comparison::CmpLeq,
                ty: Teletype { tel: tel.clone(), ty: dty },
            },
            crate::monad::base::MetaKind::Normal,
            MetaInstantiation::OpenMeta(crate::monad::base::MetaKind::Normal),
        )
        .unwrap();
        let x = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let cx = tc.st.terms.con(
            Tier::Scratch,
            ch,
            agda_syntax::common::ConOrigin::ConOCon,
            &[Elim::Apply(info, x)],
        );
        let mt = tc.st.terms.meta_v(Tier::Scratch, mm, &[Elim::Apply(info, cx)]);
        // The problem `?m (c x) =?= c x` is not a pattern: it sleeps on `?m`.
        let pid = crate::constraints::new_problem(tc, |tc| {
            crate::conversion::equal_term(tc, dty, mt, cx)
        })
        .unwrap();
        assert!(!crate::constraints::is_problem_solved(tc, pid));
        // `c x`, blocked on it.
        let w = crate::meta_vars::block_term_on_problem(tc, dty, cx, pid).unwrap();
        let Term::MetaV(twin, _) = tc.st.terms.view(w) else {
            panic!("a blocked term is a twin meta");
        };
        let blocked = tc.st.meta(twin).twin.expect("the twin knows the blocked meta");
        assert_eq!(
            tc.st.live_constraints().count(),
            2,
            "the problem's comparison and the UnBlock; the link is not a constraint"
        );

        // `wakeupConstraints_`.
        tc.st.wake_constraints_not_blocked_on_problems();
        crate::constraints::solve_awake_constraints(tc, true).unwrap();
        assert!(
            tc.st.is_open_meta(twin),
            "the twin was linked to a term that is still blocked"
        );
        assert!(matches!(
            tc.st.meta(blocked).instantiation,
            MetaInstantiation::BlockedConst(_)
        ));

        // `?m := λ x → x` solves the problem, which unblocks the term, which
        // runs the link.
        let args = crate::meta_vars::tele_to_args(tc, &tel);
        crate::meta_vars::assign_term(tc, mm, &args, x).unwrap();
        assert!(crate::constraints::is_problem_solved(tc, pid));
        assert!(
            !tc.st.is_open_meta(blocked),
            "the solved problem releases the blocked term"
        );
        assert!(!tc.st.is_open_meta(twin), "unblocking runs the twin link");
        assert_eq!(tc.st.live_constraints().count(), 0);
    });
}

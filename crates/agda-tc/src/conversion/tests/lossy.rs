//! `--lossy-unification`'s first-order approximation, and — the point of the
//! file — the proof that a *failed* approximation leaves nothing behind.
//!
//! The approximation solves metas.  That is not a side effect of it, it is
//! what it is for: comparing `f ?m b` with `f a b` argument-by-argument means
//! comparing `?m` with `a`, and comparing a meta with a term assigns it.  So
//! the only thing standing between this flag and a wrong accept is that an
//! attempt which then *fails* is undone, down to the meta store.  These tests
//! assert that on the state itself rather than on a return code, because the
//! failure mode is precisely a call that returns "no" on a state it has
//! already changed.

use super::{fix, new_meta, Fix};
use crate::conversion::lossy;
use crate::monad::base::Comparison;
use crate::monad::state::Defn;
use crate::syntax_internal::{Elim, QNameId, TermId, Tier, Type};

/// Turn `--lossy-unification` on.
fn lossy_on(fx: &mut Fix) {
    let mut o = fx.st.pragma_options();
    o.first_order = true;
    fx.st.set_pragma_options(o);
}

/// A postulate `x : A`.
fn postulate_val(fx: &mut Fix, q: u32, a: Type) {
    fx.add_def(
        QNameId(q),
        a,
        Defn::Axiom {
            constr_transp: false,
        },
    );
}

/// A postulate `f : A → A → A`.
///
/// A postulate rather than a defined function on purpose: the first-order
/// approximation never unfolds the head, so what the head *would* reduce to
/// is irrelevant to every claim below, and a postulate keeps the fixture from
/// depending on the clause compiler.  What the approximation does with a head
/// that has clauses is an end-to-end question, and `scripts/lossy-oracle.sh`
/// asks it end to end.
fn postulate_bin(fx: &mut Fix, q: u32, a: Type) {
    let inner = fx.arrow(a, a);
    let ty = fx.arrow(a, inner);
    fx.add_def(
        QNameId(q),
        ty,
        Defn::Axiom {
            constr_transp: false,
        },
    );
}

/// `f u v`, un-reduced, exactly as `compare_as` would see it.
fn app2(fx: &mut Fix, f: u32, u: TermId, v: TermId) -> TermId {
    let info = fx.info;
    fx.st.terms.def(
        Tier::Scratch,
        QNameId(f),
        &[Elim::Apply(info, u), Elim::Apply(info, v)],
    )
}

/// The fixture: `A : Set₀`, `a b c : A`, `f : A → A → A`.
///
/// Names are `QNameId(1..=5)`: `A`, `a`, `b`, `c`, `f`.
fn abc(fx: &mut Fix) -> Type {
    let a = fx.postulate_type(1);
    postulate_val(fx, 2, a);
    postulate_val(fx, 3, a);
    postulate_val(fx, 4, a);
    postulate_bin(fx, 5, a);
    a
}

/* -------------------------------------------------------------------------- */

/// **The soundness test.**  A first-order attempt that solves a meta and then
/// fails must leave that meta *open*.
///
/// `f ?m b =?= f a c` with `b` and `c` distinct postulates:
///
/// * `compareElims` compares the first arguments, `?m` against `a`, and
///   assigns `?m := a`;
/// * it then compares `b` against `c` and raises `[UnequalTerms]`;
/// * `try_speculative` — which *is* upstream's `catchError` — replays the undo
///   journal, and `Undo::MetaInstantiation` / `Undo::MetaOpen` put `?m` back.
///
/// If the rollback were missing, `?m` would still be `a` when the fallback
/// ran, and the fallback would be answering a *different question* from the
/// one it was asked.  That is the exact shape that made a closed
/// `boom : Empty` typecheck before [`crate::conversion`]'s `try_shortcut` grew
/// its `try_speculative`; this is the same assertion for the lossy path.
#[test]
fn a_failed_first_order_attempt_leaves_no_meta_solved() {
    let mut fx = fix();
    let a = abc(&mut fx);
    lossy_on(&mut fx);

    let va = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let vb = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let vc = fx.st.terms.def(Tier::Persistent, QNameId(4), &[]);

    let (m, mt) = {
        let mut tc = fx.tc();
        new_meta(&mut tc, a)
    };
    assert!(fx.st.is_open_meta(m), "fixture: the meta starts open");

    let u = app2(&mut fx, 5, mt, vb);
    let v = app2(&mut fx, 5, va, vc);

    let mut tc = fx.tc();
    let took = lossy::try_first_order(&mut tc, Comparison::CmpEq, u, v).unwrap();
    assert!(
        !took,
        "the approximation must fail: the second arguments are distinct postulates"
    );
    assert!(
        tc.st.is_open_meta(m),
        "a failed first-order attempt left ?m solved. The `try_speculative` \
         rollback is not covering `assign`, and every wrong accept this flag \
         can produce goes through exactly here."
    );
}

/// The flag is off by default, and with it off the approximation is never
/// attempted — so nothing above can fire on a file that did not ask for it.
///
/// The assertion is on the *journal length*, not on the return value: a
/// shortcut that declines must be indistinguishable from one that was never
/// called.
#[test]
fn the_approximation_is_not_attempted_without_the_flag() {
    let mut fx = fix();
    let a = abc(&mut fx);
    // deliberately NOT `lossy_on`.

    let va = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let vb = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let (m, mt) = {
        let mut tc = fx.tc();
        new_meta(&mut tc, a)
    };
    let u = app2(&mut fx, 5, mt, vb);
    let v = app2(&mut fx, 5, va, vb);

    let mut tc = fx.tc();
    let before = tc.st.journal_len();
    assert!(
        !lossy::try_first_order(&mut tc, Comparison::CmpEq, u, v).unwrap(),
        "`--lossy-unification` is off, so the shortcut must decline"
    );
    assert_eq!(
        before,
        tc.st.journal_len(),
        "declining the shortcut must not touch the state at all"
    );
    assert!(tc.st.is_open_meta(m), "and must not solve anything");
    let _ = a;
}

/// With the flag on, the approximation succeeds on a spine that agrees
/// pointwise, and *solves the meta in it*.
///
/// This is the behaviour the flag exists to buy, and it is also exactly why
/// the failing case has to roll back: the two tests are the same code path
/// with a different second argument.
#[test]
fn a_successful_first_order_attempt_commits_its_solution() {
    let mut fx = fix();
    let a = abc(&mut fx);
    lossy_on(&mut fx);

    let va = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let vb = fx.st.terms.def(Tier::Persistent, QNameId(3), &[]);
    let (m, mt) = {
        let mut tc = fx.tc();
        new_meta(&mut tc, a)
    };
    let u = app2(&mut fx, 5, mt, vb);
    let v = app2(&mut fx, 5, va, vb);

    let mut tc = fx.tc();
    assert!(
        lossy::try_first_order(&mut tc, Comparison::CmpEq, u, v).unwrap(),
        "the spines agree pointwise once `?m := a`"
    );
    assert!(
        !tc.st.is_open_meta(m),
        "the approximation is supposed to solve `?m`"
    );
    let _ = a;
}

/// Different heads are not the approximation's business, flag or no flag.
#[test]
fn different_heads_decline() {
    let mut fx = fix();
    let a = abc(&mut fx);
    postulate_bin(&mut fx, 6, a);
    lossy_on(&mut fx);

    let va = fx.st.terms.def(Tier::Persistent, QNameId(2), &[]);
    let u = app2(&mut fx, 5, va, va);
    let v = app2(&mut fx, 6, va, va);

    let mut tc = fx.tc();
    let before = tc.st.journal_len();
    assert!(!lossy::try_first_order(&mut tc, Comparison::CmpEq, u, v).unwrap());
    assert_eq!(before, tc.st.journal_len());
}

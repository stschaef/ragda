//! Record eta, dependent function types, and the sharing boundary.
//!
//! A child module of [`super`] so that it can use the fixture; split off
//! because the record fixture is itself substantial.

use super::{fix, in_context, new_meta, solution, Fix};
use crate::conversion;
use crate::monad::base::{Comparison, Judgement, MetaInstantiation};
use crate::monad::state::{Defn, FunctionData, FunctionFlags, IsAbstract, IsOpaque};
use crate::syntax_internal::{
    Abs, AbsKind, ArgInfoId, ConHead, Dom, Elim, QNameId, Tele, TeleEntry, Term, Tier, Type,
};
use crate::telescope::Teletype;
use agda_syntax::common::{
    default_arg_info, Arg, ConOrigin, DataOrRecord, Induction, ProjOrigin,
};
use agda_utils::intern;

impl Fix {
    /// An eta record `R` with two fields of type `a`, plus its constructor and
    /// its two projections.
    fn eta_record(&mut self, r: u32, con: u32, f1: u32, f2: u32, a: Type) -> Type {
        let rty_term = self.st.terms.def(Tier::Persistent, QNameId(r), &[]);
        let rty = Type {
            sort: self.set0,
            term: rty_term,
        };
        let dom = self.dom_of(a);
        let tel = Tele {
            entries: vec![
                TeleEntry {
                    name: intern("f1"),
                    dom,
                },
                TeleEntry {
                    name: intern("f2"),
                    dom,
                },
            ],
        };
        let ch = self.st.terms.intern_con_head(ConHead {
            name: QNameId(con),
            data_record: DataOrRecord::IsRecord(
                agda_syntax::common::PatternOrCopattern::CopatternMatching,
            ),
            inductive: Induction::Inductive,
            fields: Box::new([
                Arg::new(default_arg_info(), QNameId(f1)),
                Arg::new(default_arg_info(), QNameId(f2)),
            ]),
        });
        let ty_set0 = self.ty_set0;
        self.add_def(
            QNameId(r),
            ty_set0,
            Defn::Record(Box::new(crate::monad::state::RecordData {
positivity_checked: true,
                    universe_check_off: false,
                    termination_off: false,
                clause: None,
                con_head: ch,
                named_con: true,
                fields: Box::new([
                    Arg::new(default_arg_info(), QNameId(f1)),
                    Arg::new(default_arg_info(), QNameId(f2)),
                ]),
                tel,
                mutual: None,
                eta_equality: crate::monad::state::EtaEquality::Specified(true),
                pattern_matching: false,
                induction: Some(Induction::Inductive),
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                comp: None,
            })),
        );
        // The constructor `mk : A -> A -> R`.  `inverseSubst`'s record case
        // goes through `isEtaRecordConstructor`, which looks the *constructor*
        // up in the signature, so this is not optional.
        let inner = self.arrow(a, rty);
        let cty = self.arrow(a, inner);
        self.add_def(
            QNameId(con),
            cty,
            Defn::Constructor(Box::new(crate::monad::state::ConstructorData {
inline: false,
                n_pars: 0,
                arity: 2,
                src_con: ch,
                data_name: QNameId(r),
                abstr: IsAbstract::ConcreteDef,
                inductive: Induction::Inductive,
                comp: None,
                proj: Some(Box::new([QNameId(f1), QNameId(f2)])),
                forced: Box::new([]),
                erased: None,
                erasure: false,
            })),
        );
        // The two projections, `R -> A`, marked projection-like with
        // `projIndex = 1` (no parameters, one principal argument).
        for f in [f1, f2] {
            let pty = self.arrow(rty, a);
            self.add_def(
                QNameId(f),
                pty,
                Defn::Function(Box::new(FunctionData {
                    clauses: Box::new([]),
                    compiled: None,
                    split_tree: None,
                    treeless: None,
                    mutual: None,
                    terminates: Some(true),
                    abstr: IsAbstract::ConcreteDef,
                    projection: Some(Box::new(crate::monad::state::Projection {
                        orig: Some(QNameId(f)),
                        from_type: QNameId(r),
                        index: 1,
                        like_orig: None,
                    })),
                    flags: FunctionFlags(0),
                    ext_lam: None,
                    with: None,
                    is_kan_op: None,
                    inv: Default::default(),
                    opaque: IsOpaque::TransparentDef,
                })),
            );
        }
        rty
    }
}

#[test]
fn eta_holds_at_record_types() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let rty = fx.eta_record(10, 11, 12, 13, a);
    assert!(conversion::is_eta_record(&fx.tc(), QNameId(10)));
    let ch = conversion::record_con(&fx.tc(), QNameId(10)).unwrap();
    let info = fx.info;
    let x = fx.var(0);
    let p1 = fx.st.terms.var(
        Tier::Persistent,
        0,
        &[Elim::Proj(ProjOrigin::ProjSystem, QNameId(12))],
    );
    let p2 = fx.st.terms.var(
        Tier::Persistent,
        0,
        &[Elim::Proj(ProjOrigin::ProjSystem, QNameId(13))],
    );
    // `x = mk (x .f1) (x .f2)` by eta for records ...
    let mk = fx.st.terms.con(
        Tier::Persistent,
        ch,
        ConOrigin::ConOCon,
        &[Elim::Apply(info, p1), Elim::Apply(info, p2)],
    );
    // ... but `mk (x .f2) (x .f1)` is not.
    let swapped = fx.st.terms.con(
        Tier::Persistent,
        ch,
        ConOrigin::ConOCon,
        &[Elim::Apply(info, p2), Elim::Apply(info, p1)],
    );
    in_context(&mut fx, rty, 1, |tc| {
        assert!(
            conversion::equal_term(tc, rty, x, mk).is_ok(),
            "eta for records: x = mk (x .f1) (x .f2)"
        );
        assert!(conversion::equal_term(tc, rty, x, swapped).is_err());
    });
}

#[test]
fn a_record_constructor_in_a_meta_spine_is_inverted_field_by_field() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let rty = fx.eta_record(10, 11, 12, 13, a);
    let ch = conversion::record_con(&fx.tc(), QNameId(10)).unwrap();
    let info = fx.info;
    // Context `y z : A`; the meta is applied to the record `mk y z`, which
    // `inverseSubst` must invert into `y := _ .f1`, `z := _ .f2`.
    let m = in_context(&mut fx, a, 2, |tc| {
        let y = tc.st.terms.var(Tier::Scratch, 1, &[]);
        let z = tc.st.terms.var(Tier::Scratch, 0, &[]);
        let mk = tc.st.terms.con(
            Tier::Scratch,
            ch,
            ConOrigin::ConOCon,
            &[Elim::Apply(info, y), Elim::Apply(info, z)],
        );
        let dom = tc.st.terms.alloc_dom(
            Tier::Scratch,
            Dom {
                info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(rty.sort),
                value: rty.term,
            },
        );
        let tel = Tele {
            entries: vec![TeleEntry {
                name: intern("r"),
                dom,
            }],
        };
        let mm = crate::meta_vars::new_meta_with(
            tc,
            Judgement::HasType {
                cmp: Comparison::CmpLeq,
                ty: Teletype { tel, ty: a },
            },
            crate::monad::base::MetaKind::Normal,
            MetaInstantiation::OpenMeta(crate::monad::base::MetaKind::Normal),
        )
        .unwrap();
        let mt = tc
            .st
            .terms
            .meta_v(Tier::Scratch, mm, &[Elim::Apply(info, mk)]);
        // `?m (mk y z) =?= y` must solve `?m := λ r → r .f1`.
        conversion::equal_term(tc, a, mt, y).unwrap();
        mm
    });
    let (arity, body) = solution(&fx, m).expect("the record spine must be invertible");
    assert_eq!(arity, 1);
    let Term::Var(0, _) = fx.st.terms.view(body) else {
        panic!(
            "expected a projected variable, got {:?}",
            fx.st.terms.view(body)
        );
    };
    let spine = fx.st.terms.spine(body);
    assert_eq!(spine.len(), 1);
    assert_eq!(
        spine[0].is_proj().map(|(_, q)| q),
        Some(QNameId(12)),
        "the first field is the one that was projected"
    );
}

/* -------------------------------------------------------------------------- */
/* Dependent function types                                                   */
/* -------------------------------------------------------------------------- */

fn dep_pi(fx: &mut Fix, q: u32, dom: crate::syntax_internal::DomId, info: ArgInfoId) -> Type {
    let v0 = fx.st.terms.var(Tier::Persistent, 0, &[]);
    let body_tm = fx
        .st
        .terms
        .def(Tier::Persistent, QNameId(q), &[Elim::Apply(info, v0)]);
    let body = Type {
        sort: fx.set0,
        term: body_tm,
    };
    let cod = Abs {
        name: intern("x"),
        kind: AbsKind::Abs,
        body,
    };
    let pi = fx.st.terms.pi(Tier::Persistent, dom, cod);
    Type {
        sort: fx.set0,
        term: pi,
    }
}

#[test]
fn dependent_pi_types_compare_through_a_problem() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    // `B : A -> Set₀` and `C : A -> Set₀`, as postulates.
    let ty_set0 = fx.ty_set0;
    let ats = fx.arrow(a, ty_set0);
    fx.add_def(QNameId(30), ats, Defn::Axiom { constr_transp: false });
    fx.add_def(QNameId(31), ats, Defn::Axiom { constr_transp: false });
    let info = fx.info;
    let dom = fx.dom_of(a);
    let pb = dep_pi(&mut fx, 30, dom, info);
    let pc = dep_pi(&mut fx, 31, dom, info);
    let mut tc = fx.tc();
    assert!(conversion::equal_type(&mut tc, pb, pb).is_ok());
    assert!(
        conversion::equal_type(&mut tc, pb, pc).is_err(),
        "(x : A) -> B x  is not  (x : A) -> C x"
    );
}

/* -------------------------------------------------------------------------- */
/* The sharing boundary                                                       */
/* -------------------------------------------------------------------------- */

/// Parking a constraint is the one place a term crosses into long-lived state,
/// and therefore the one place it is promoted.  Promotion is memoised on the
/// scratch id: without that a dag with `2^n` paths is copied once per *path*
/// and the solver does not terminate.  This is the hazard the brief calls out
/// — "laziness was load-bearing for sharing" — at the one boundary in the
/// solver where it bites.
#[test]
fn parking_a_constraint_over_a_dag_is_linear_in_nodes_not_paths() {
    let mut fx = fix();
    let a = fx.postulate_type(1);
    let aa = fx.arrow(a, a);
    fx.add_def(QNameId(2), aa, Defn::Axiom { constr_transp: false });
    let info = fx.info;
    let mut tc = fx.tc();
    // A blocked type, so that the comparison postpones and the terms are
    // promoted into the constraint.
    let l0 = tc.st.terms.closed_level(Tier::Persistent, 0);
    let l1 = tc.st.terms.closed_level(Tier::Persistent, 1);
    let s0 = tc.st.terms.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l0);
    let s1 = tc.st.terms.univ_sort(Tier::Persistent, crate::syntax_internal::Univ::UType, l1);
    let set0_tm = tc.st.terms.sort_term(Tier::Persistent, s0);
    let (_, tt) = new_meta(
        &mut tc,
        Type {
            sort: s1,
            term: set0_tm,
        },
    );
    let blocked_ty = Type { sort: s0, term: tt };

    // `h t t` nested 32 deep, built in *scratch*: 2^32 paths, 32 nodes.
    let base = tc.st.terms.def(Tier::Scratch, QNameId(1), &[]);
    let mut t = base;
    for _ in 0..32 {
        t = tc.st.terms.def(
            Tier::Scratch,
            QNameId(2),
            &[Elim::Apply(info, t), Elim::Apply(info, t)],
        );
    }
    let other = tc
        .st
        .terms
        .def(Tier::Scratch, QNameId(2), &[Elim::Apply(info, base)]);

    let (before, _) = tc.st.terms.node_counts();
    conversion::equal_term(&mut tc, blocked_ty, t, other).unwrap();
    let (after, _) = tc.st.terms.node_counts();
    assert!(
        after - before < 1000,
        "promotion must copy each node once, not each path: {} new persistent nodes",
        after - before
    );
    assert_eq!(tc.st.sleeping_constraints().count(), 1);
}

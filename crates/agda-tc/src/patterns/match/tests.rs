//! Tests for `Agda.TypeChecking.Patterns.Match`.

use super::*;
use crate::monad::state::TCState;
use crate::monad::Tc;
use crate::syntax_internal::{
    ConHead, ConPatternInfo, DBPatVar, PatternInfoId, Terms, Tier,
};
use agda_syntax::common::{
    default_arg_info, unnamed, Arg, ConOrigin, DataOrRecord, Induction, NamedArg,
};
use agda_syntax::literal::Literal;
use agda_utils::intern;

struct Fix {
    st: TCState,
    info: crate::syntax_internal::ArgInfoId,
}

fn fix() -> Fix {
    let mut st = TCState::new();
    let info = st.terms.intern_arg_info(default_arg_info());
    Fix { st, info }
}

impl Fix {
    fn con_head(&mut self, name: u32) -> crate::syntax_internal::ConHeadId {
        self.st.terms.intern_con_head(ConHead {
            name: crate::syntax_internal::QNameId(name),
            data_record: DataOrRecord::IsData,
            inductive: Induction::Inductive,
            fields: Box::new([]),
        })
    }

    fn var(&mut self, i: u32) -> TermId {
        self.st.terms.var(Tier::Persistent, i, &[])
    }

    fn con(&mut self, c: crate::syntax_internal::ConHeadId, args: &[TermId]) -> TermId {
        let info = self.info;
        let es: Vec<Elim> = args.iter().map(|a| Elim::Apply(info, *a)).collect();
        self.st
            .terms
            .con(Tier::Persistent, c, ConOrigin::ConOCon, &es)
    }

    fn nat(&mut self, n: u32) -> TermId {
        let l = self.st.terms.intern_literal(Literal::LitNat(n.into()));
        self.st.terms.lit(Tier::Persistent, l)
    }

    fn apply(&self, t: TermId) -> Elim {
        Elim::Apply(self.info, t)
    }

    fn pv(&self, name: &str) -> NamedArg<DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::VarP(
                PatternInfoId(0),
                DBPatVar {
                    name: intern(name),
                    index: 0,
                },
            )),
        )
    }

    fn pc(
        &self,
        c: crate::syntax_internal::ConHeadId,
        args: Vec<NamedArg<DeBruijnPattern>>,
    ) -> NamedArg<DeBruijnPattern> {
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::ConP(
                c,
                Box::new(ConPatternInfo {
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

    fn plit(&mut self, n: u32) -> NamedArg<DeBruijnPattern> {
        let l = self.st.terms.intern_literal(Literal::LitNat(n.into()));
        Arg::new(
            default_arg_info(),
            unnamed(Pattern::LitP(PatternInfoId(0), l)),
        )
    }
}

/* -------------------------------------------------------------------------- */
/* The Monoid                                                                 */
/* -------------------------------------------------------------------------- */

fn dk(p: MatchPrio) -> Match {
    Match::DontKnow(p, OnlyLazy::NonLazy, unblocked())
}

#[test]
fn no_absorbs_yes() {
    let yes = Match::Yes(Simplification::YesSimplification, vec![]);
    assert!(matches!(Match::No(0).and_then(yes.clone()), Match::No(0)));
    assert!(matches!(yes.and_then(Match::No(0)), Match::No(0)));
}

/// "When combining `No` and `DontKnow`, the lower priority wins!"
/// (`Patterns/Match.hs:78`, issues #3054 / #8559.)
#[test]
fn the_lower_priority_wins_between_no_and_dont_know() {
    assert!(matches!(Match::No(1).and_then(dk(0)), Match::DontKnow(0, ..)));
    assert!(matches!(dk(0).and_then(Match::No(1)), Match::DontKnow(0, ..)));
    assert!(matches!(Match::No(0).and_then(dk(1)), Match::No(0)));
    assert!(matches!(dk(1).and_then(Match::No(0)), Match::No(0)));
    // A tie goes to `No`.
    assert!(matches!(Match::No(2).and_then(dk(2)), Match::No(2)));
    assert!(matches!(dk(2).and_then(Match::No(2)), Match::No(2)));
}

#[test]
fn dont_know_beats_yes() {
    let yes = Match::Yes(Simplification::NoSimplification, vec![]);
    assert!(matches!(yes.clone().and_then(dk(0)), Match::DontKnow(..)));
    assert!(matches!(dk(0).and_then(yes), Match::DontKnow(..)));
}

#[test]
fn simplification_is_an_or() {
    use Simplification::*;
    assert_eq!(NoSimplification.join(NoSimplification), NoSimplification);
    assert_eq!(NoSimplification.join(YesSimplification), YesSimplification);
    assert_eq!(YesSimplification.join(NoSimplification), YesSimplification);
}

/* -------------------------------------------------------------------------- */
/* Matching                                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn a_variable_pattern_binds_anything() {
    let mut f = fix();
    let v = f.var(3);
    let es = [f.apply(v)];
    let ps = vec![f.pv("x")];
    let mut tc = Tc::new(&mut f.st);
    let (m, out) = match_patterns(&mut tc, &ps, &es).expect("match");
    match m {
        Match::Yes(_, vs) => assert_eq!(vs, vec![(0, v)]),
        other => panic!("expected Yes, got {other:?}"),
    }
    assert_eq!(out.len(), 1);
}

#[test]
fn a_constructor_pattern_matches_its_constructor_and_binds_the_arguments() {
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let z = f.con(zero, &[]);
    let one = f.con(suc, &[z]);
    let es = [f.apply(one)];
    let ps = vec![f.pc(suc, vec![f.pv("m")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    match m {
        Match::Yes(Simplification::YesSimplification, vs) => assert_eq!(vs, vec![(0, z)]),
        other => panic!("expected Yes, got {other:?}"),
    }
}

#[test]
fn a_different_constructor_is_a_definite_mismatch() {
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let z = f.con(zero, &[]);
    let es = [f.apply(z)];
    let ps = vec![f.pc(suc, vec![f.pv("m")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(_)));
}

#[test]
fn a_neutral_argument_is_dont_know_and_says_what_it_is_stuck_on() {
    let mut f = fix();
    let suc = f.con_head(1);
    let v = f.var(0);
    let es = [f.apply(v)];
    let ps = vec![f.pc(suc, vec![f.pv("m")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    match m {
        Match::DontKnow(_, _, Blocked::NotBlocked(NotBlocked::StuckOn(Elim::Apply(_, u)), ())) => {
            assert_eq!(u, v)
        }
        other => panic!("expected a StuckOn DontKnow, got {other:?}"),
    }
}

#[test]
fn a_literal_pattern_matches_an_equal_literal() {
    let mut f = fix();
    let three = f.nat(3);
    let es = [f.apply(three)];
    let ps = vec![f.plit(3)];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(m.is_yes());

    let ps = vec![f.plit(4)];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(_)));
}

#[test]
fn too_few_arguments_is_underapplied_not_a_mismatch() {
    let mut f = fix();
    let ps = vec![f.pv("x"), f.pv("y")];
    let v = f.var(0);
    let es = [f.apply(v)];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(
        m,
        Match::DontKnow(_, _, Blocked::NotBlocked(NotBlocked::Underapplied, ()))
    ));
}

#[test]
fn a_stuck_match_stops_the_fold() {
    // `foldMatch`: `DontKnow prio NonLazy m -> return (DontKnow …)` -- a
    // non-lazy stuck match is final, whatever the later patterns would say.
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let neutral = f.var(0);
    let z = f.con(zero, &[]);
    let es = [f.apply(neutral), f.apply(z)];
    let ps = vec![f.pc(suc, vec![f.pv("m")]), f.pc(suc, vec![f.pv("n")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::DontKnow(..)));
}

#[test]
fn a_mismatch_continues_and_a_lower_priority_stuck_match_wins() {
    // `foldMatch`'s `No _ -> do (r', _) <- loop ps vs; return (r <> r', …)`
    // (issue 2964): after a mismatch the fold goes on, and a stuck match
    // whose split came earlier (lower priority) beats it.
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let neutral = f.var(0);
    let z = f.con(zero, &[]);
    let es = [f.apply(z), f.apply(neutral)];
    let mut p1 = f.pc(suc, vec![f.pv("m")]);
    let mut p2 = f.pc(suc, vec![f.pv("n")]);
    if let Pattern::ConP(_, ci, _) = &mut p1.thing.thing {
        ci.prio = 2;
    }
    if let Pattern::ConP(_, ci, _) = &mut p2.thing.thing {
        ci.prio = 1;
    }
    let ps = vec![p1.clone(), p2.clone()];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::DontKnow(1, ..)));
    // With the priorities the other way round the mismatch wins.
    if let Pattern::ConP(_, ci, _) = &mut p1.thing.thing {
        ci.prio = 0;
    }
    let ps = vec![p1, p2];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(0)));
}

#[test]
fn a_mismatch_beats_a_later_dont_know_of_equal_priority() {
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let neutral = f.var(0);
    let z = f.con(zero, &[]);
    let es = [f.apply(z), f.apply(neutral)];
    let ps = vec![f.pc(suc, vec![f.pv("m")]), f.pc(suc, vec![f.pv("n")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(_)));
}

#[test]
fn the_reduced_arguments_come_back_out() {
    // `MaybeReduced`: "when matching gets stuck, the `NoReduction`
    // result must carry the already-reduced arguments back out, or the caller
    // re-reduces them and the blocker is wrong."
    let mut f = fix();
    let suc = f.con_head(1);
    let zero = f.con_head(0);
    let z = f.con(zero, &[]);
    // `(\x. x) zero` in argument position: matching must reduce it, and the
    // spine that comes back must hold the *reduced* form.
    let v0 = f.var(0);
    let id = f.st.terms.lam(
        Tier::Persistent,
        f.info,
        crate::syntax_internal::Abs {
            kind: crate::syntax_internal::AbsKind::Abs,
            name: intern("x"),
            body: v0,
        },
    );
    let redex = crate::substitute::apply_elims(
        &mut f.st.terms,
        Tier::Persistent,
        id,
        &[Elim::Apply(f.info, z)],
    );
    let es = [f.apply(redex)];
    let ps = vec![f.pc(suc, vec![f.pv("m")])];
    let mut tc = Tc::new(&mut f.st);
    let (m, out) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(_)));
    let Some(reduced) = out[0].is_apply() else {
        panic!("expected an application")
    };
    assert!(
        matches!(f.st.terms.view(reduced), crate::syntax_internal::Term::Con(..)),
        "the spine must carry the reduced argument back out"
    );
    let _ = Terms::new;
}

#[test]
fn a_projection_copattern_matches_only_its_own_projection() {
    let mut f = fix();
    let p = crate::syntax_internal::QNameId(7);
    let q = crate::syntax_internal::QNameId(8);
    let ps = vec![Arg::new(
        default_arg_info(),
        unnamed(Pattern::ProjP(agda_syntax::common::ProjOrigin::ProjSystem, p)),
    )];
    let es = [Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, p)];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(m.is_yes());

    let es = [Elim::Proj(agda_syntax::common::ProjOrigin::ProjSystem, q)];
    let mut tc = Tc::new(&mut f.st);
    let (m, _) = match_patterns(&mut tc, &ps, &es).expect("match");
    assert!(matches!(m, Match::No(_)));
}

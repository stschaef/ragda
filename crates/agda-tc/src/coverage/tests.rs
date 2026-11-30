//! End-to-end tests for the coverage checker, over hand-built signatures.
//!
//! `compile_clauses` now calls `coverage_check` on every function definition,
//! so there *is* a path from a source file to a coverage check — but it runs
//! only on the fragment `rules/lhs.rs` elaborates, which is far narrower than
//! what this module decides.  These tests build the `Definition`s and
//! `Clause`s directly, which runs the real pipeline — `match`, `split'`,
//! `computeNeighbourhood`, the unifier — over shapes the front end cannot yet
//! hand it, and is the same instrument `positivity/check/tests.rs` uses.
//!
//! # The order of the tests
//!
//! The wrong-accept tests come first, because a coverage checker that says
//! "covered" when it should not is the most dangerous defect in this project.
//! Every one of them asserts `!verdict.is_covered()`; none of them asserts
//! *which* of the two other answers came back, because both are safe and which

use super::*;
use crate::monad::state::{
    ConstructorData, DatatypeData, Definition, Defn, IsAbstract, Language, MutualId, TCState,
};
use crate::syntax_internal::{
    Abs, AbsKind, Blocker, ClauseRecursive, ConHead, ConHeadId, ConPatternInfo, DBPatVar, Dom,
    DomId, Pattern, PatternInfoId, SortId, Tele, TeleEntry, Tier, Univ,
};
use agda_syntax::common::{
    default_arg_info, default_modality, unnamed, Arg, Catchall, DataOrRecord, ExpandedEllipsis,
    Induction,
};
use agda_utils::intern;

/* -------------------------------------------------------------------------- */
/* A signature built by hand                                                  */
/* -------------------------------------------------------------------------- */

struct Fix {
    st: TCState,
    info: crate::syntax_internal::ArgInfoId,
    set0: SortId,
    ty_set0: Type,
    next: u32,
}

fn fix() -> Fix {
    let mut st = TCState::new();
    let info = st.terms.intern_arg_info(default_arg_info());
    let l0 = st.terms.closed_level(Tier::Persistent, 0);
    let l1 = st.terms.closed_level(Tier::Persistent, 1);
    let set0 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l0);
    let set1 = st.terms.univ_sort(Tier::Persistent, Univ::UType, l1);
    let term = st.terms.sort_term(Tier::Persistent, set0);
    Fix {
        st,
        info,
        set0,
        ty_set0: Type { sort: set1, term },
        next: 1,
    }
}

impl Fix {
    fn fresh(&mut self) -> QNameId {
        let q = QNameId(self.next);
        self.next += 1;
        q
    }

    fn add_def(&mut self, name: QNameId, ty: Type, the_def: Defn) {
        self.add_def_with(name, ty, the_def, default_modality());
    }

    fn add_def_with(
        &mut self,
        name: QNameId,
        ty: Type,
        the_def: Defn,
        modality: agda_syntax::common::Modality,
    ) {
        let ty = self.st.terms.promote_ty(ty);
        self.st.add_definition(Definition {
            name,
            ty,
            modality,
            polarity: Box::new([]),
            arg_occurrences: Vec::new(),
            generalized_params: Box::new([]),
            display: Box::new([]),
            mutual: MutualId(0),
            compiled_rep: None,
            instance: None,
            instance_overlap: agda_syntax::common::OverlapMode::DefaultOverlap,
            instance_key: None,
            copy: false,
            matchable: Default::default(),
            no_compilation: false,
            injective: false,
            copattern_lhs: false,
            blocked: Blocker::always(),
            language: Language::WithoutK,
            the_def,
        });
    }

    fn dom_of(&mut self, a: Type) -> DomId {
        let info = self.info;
        self.st.terms.alloc_dom(
            Tier::Persistent,
            Dom {
                info,
                name: crate::syntax_internal::NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(a.sort),
                value: a.term,
            },
        )
    }

    /// `a -> b`, non-dependent.
    fn arrow(&mut self, a: Type, b: Type) -> Type {
        let dom = self.dom_of(a);
        let term = self.st.terms.pi(
            Tier::Persistent,
            dom,
            Abs {
                name: intern("x"),
                kind: AbsKind::NoAbs,
                body: b,
            },
        );
        Type {
            sort: self.set0,
            term,
        }
    }

    /// `data D : Set where c₀ ⋯ cₙ₋₁ : D`, a finite enumeration, and the
    /// type `D`.
    fn enumeration(&mut self, n_cons: usize) -> (Vec<QNameId>, Type) {
        let d = self.fresh();
        let cons: Vec<QNameId> = (0..n_cons).map(|_| self.fresh()).collect();
        let ty = self.ty_set0;
        let sort = self.st.terms.promote_ty(ty);
        self.add_def(
            d,
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                    universe_check_off: false,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: cons.clone().into_boxed_slice(),
                sort,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
                transp_ix: None,
            })),
        );
        let term = self.st.terms.def(Tier::Persistent, d, &[]);
        let dty = Type {
            sort: self.set0,
            term,
        };
        for c in &cons {
            let src_con = self.st.terms.intern_con_head(ConHead {
                name: *c,
                data_record: DataOrRecord::IsData,
                inductive: Induction::Inductive,
                fields: Box::new([]),
            });
            self.add_def(
                *c,
                dty,
                Defn::Constructor(Box::new(ConstructorData {
inline: false,
                    n_pars: 0,
                    arity: 0,
                    src_con,
                    data_name: d,
                    abstr: IsAbstract::ConcreteDef,
                    inductive: Induction::Inductive,
                    comp: None,
                    proj: None,
                    forced: Box::new([]),
                    erased: None,
                    erasure: false,
                })),
            );
        }
        (cons, dty)
    }

    /// The datatype a declared constructor belongs to.
    fn con_data_name(&self, c: QNameId) -> QNameId {
        match &self
            .st
            .def_id(c)
            .and_then(|i| self.st.definition(i))
            .expect("declared")
            .the_def
        {
            Defn::Constructor(cd) => cd.data_name,
            _ => panic!("not a constructor"),
        }
    }

    /// The `ConHeadId` of a declared constructor.
    /// `data N : Set where zero : N; suc : N -> N`.  Returns `(zero, suc, N)`.
    ///
    /// The recursive constructor is what exercises `computeNeighbourhood`'s
    /// substitution: splitting on `suc` binds a new variable and every pattern
    /// after the split point has to move past it.
    fn nat(&mut self) -> (QNameId, QNameId, Type) {
        let d = self.fresh();
        let zero = self.fresh();
        let suc = self.fresh();
        let ty = self.ty_set0;
        let sort = self.st.terms.promote_ty(ty);
        self.add_def(
            d,
            ty,
            Defn::Datatype(Box::new(DatatypeData {
positivity_checked: true,
                    universe_check_off: false,
                n_pars: 0,
                n_ixs: 0,
                clause: None,
                cons: Box::new([zero, suc]),
                sort,
                mutual: None,
                abstr: IsAbstract::ConcreteDef,
                path_cons: Box::new([]),
                transp: None,
                transp_ix: None,
            })),
        );
        let term = self.st.terms.def(Tier::Persistent, d, &[]);
        let dty = Type {
            sort: self.set0,
            term,
        };
        let suc_ty = self.arrow(dty, dty);
        for (c, cty, arity) in [(zero, dty, 0u32), (suc, suc_ty, 1)] {
            let src_con = self.st.terms.intern_con_head(ConHead {
                name: c,
                data_record: DataOrRecord::IsData,
                inductive: Induction::Inductive,
                fields: Box::new([]),
            });
            self.add_def(
                c,
                cty,
                Defn::Constructor(Box::new(ConstructorData {
inline: false,
                    n_pars: 0,
                    arity,
                    src_con,
                    data_name: d,
                    abstr: IsAbstract::ConcreteDef,
                    inductive: Induction::Inductive,
                    comp: None,
                    proj: None,
                    forced: Box::new([]),
                    erased: None,
                    erasure: false,
                })),
            );
        }
        (zero, suc, dty)
    }

    /// `c p₀ ⋯ pₙ₋₁` as a pattern.
    fn con_pat_args(&self, c: QNameId, args: Vec<DeBruijnPattern>) -> DeBruijnPattern {
        let info = default_arg_info();
        Pattern::ConP(
            self.con_head(c),
            Box::new(ConPatternInfo {
                info: PatternInfoId(0),
                record: false,
                fall_through: false,
                ty: None,
                lazy: false,
                prio: 0,
            }),
            args.into_iter()
                .map(|p| Arg::new(info.clone(), unnamed(p)))
                .collect(),
        )
    }

    fn con_head(&self, c: QNameId) -> ConHeadId {
        match &self
            .st
            .def_id(c)
            .and_then(|i| self.st.definition(i))
            .expect("declared")
            .the_def
        {
            Defn::Constructor(cd) => cd.src_con,
            _ => panic!("not a constructor"),
        }
    }

    fn con_pat(&self, c: QNameId) -> DeBruijnPattern {
        Pattern::ConP(
            self.con_head(c),
            Box::new(ConPatternInfo {
                info: PatternInfoId(0),
                record: false,
                fall_through: false,
                ty: None,
                lazy: false,
                prio: 0,
            }),
            Box::new([]),
        )
    }

    fn var_pat(&self, i: u32) -> DeBruijnPattern {
        Pattern::VarP(
            PatternInfoId(0),
            DBPatVar {
                name: intern("x"),
                index: i,
            },
        )
    }

    /// `(x : a)`.
    fn tel1(&mut self, a: Type) -> Telescope {
        let dom = self.dom_of(a);
        Tele {
            entries: vec![TeleEntry {
                name: intern("x"),
                dom,
            }],
        }
    }

    /// A clause with the given telescope and patterns, and a dummy body.
    fn clause(&mut self, tel: Telescope, pats: Vec<DeBruijnPattern>) -> Clause {
        let body = self.st.terms.dummy(Tier::Persistent, intern("rhs"), &[]);
        let info = default_arg_info();
        Clause {
            lhs_range: agda_syntax::position::Range::default(),
            full_range: agda_syntax::position::Range::default(),
            tel,
            named_pats: pats
                .into_iter()
                .map(|p| Arg::new(info.clone(), unnamed(p)))
                .collect(),
            body: Some(body),
            ty: None,
            catchall: Catchall::NoCatchall,
            recursive: ClauseRecursive::MaybeRecursive,
            unreachable: None,
            ellipsis: ExpandedEllipsis::NoEllipsis,
            where_module: None,
        }
    }

    /// `record R : Set where field f₀ … fₙ₋₁ : N`, with `N` a fresh
    /// enumeration type, plus the `n` projections.  Returns the field names
    /// and the type `R`.
    ///
    /// Enough of a record for [`super::split::split_result_record`]: it reads
    /// `_recFields` off the `Defn::Record`, and the type of each field off the
    /// field's own `Definition`.  `projIndex = 1` — no parameters, one
    /// principal argument — and `projProper`/`projOrig` is the field itself,
    /// which is what `rules/lhs.rs`'s `try_proj` and `match`'s
    /// `original_projection` both look at.
    fn record(&mut self, n_fields: usize) -> (Vec<QNameId>, Type, Type) {
        let (_, payload) = self.enumeration(1);
        let r = self.fresh();
        let con = self.fresh();
        let fields: Vec<QNameId> = (0..n_fields).map(|_| self.fresh()).collect();
        let farg: Box<[Arg<QNameId>]> = fields
            .iter()
            .map(|f| Arg::new(default_arg_info(), *f))
            .collect();
        let ch = self.st.terms.intern_con_head(ConHead {
            name: con,
            data_record: DataOrRecord::IsRecord(
                agda_syntax::common::PatternOrCopattern::CopatternMatching,
            ),
            inductive: Induction::CoInductive,
            fields: farg.clone(),
        });
        // `_recTel`: one entry per field, all at `payload`.
        let mut tel = Tele::empty();
        for _ in 0..n_fields {
            let dom = self.dom_of(payload);
            tel.entries.push(TeleEntry {
                name: intern("f"),
                dom,
            });
        }
        let ty = self.ty_set0;
        self.add_def(
            r,
            ty,
            Defn::Record(Box::new(crate::monad::state::RecordData {
positivity_checked: true,
                    universe_check_off: false,
                    termination_off: false,
                clause: None,
                con_head: ch,
                named_con: true,
                fields: farg,
                tel,
                mutual: None,
                // `no-eta-equality` + copattern matching: the shape
                // `disambiguate_projection`'s `comatching` test accepts
                // through `copatternMatchingAllowed`, not through eta.
                eta_equality: crate::monad::state::EtaEquality::Specified(false),
                pattern_matching: false,
                induction: Some(Induction::CoInductive),
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                comp: None,
            })),
        );
        let term = self.st.terms.def(Tier::Persistent, r, &[]);
        let rty = Type {
            sort: self.set0,
            term,
        };
        for f in &fields {
            let pty = self.arrow(rty, payload);
            self.add_def(
                *f,
                pty,
                Defn::Function(Box::new(crate::monad::state::FunctionData {
                    clauses: Box::new([]),
                    compiled: None,
                    split_tree: None,
                    treeless: None,
                    mutual: None,
                    terminates: Some(true),
                    abstr: IsAbstract::ConcreteDef,
                    projection: Some(Box::new(crate::monad::state::Projection {
                        orig: Some(*f),
                        from_type: r,
                        index: 1,
                        like_orig: None,
                    })),
                    flags: crate::monad::state::FunctionFlags(0),
                    ext_lam: None,
                    with: None,
                    is_kan_op: None,
                    inv: Default::default(),
                    opaque: crate::monad::state::IsOpaque::TransparentDef,
                })),
            );
        }
        (fields, rty, payload)
    }

    /// `record R : Set where constructor mk; field f₀ … fₙ₋₁ : N`, with `N` a
    /// fresh two-constructor enumeration.  Returns `(mk, R, N)`.
    ///
    /// Two things distinguish this from [`Fix::record`] above, and both are
    /// needed to *split on* an argument of record type rather than to split a
    /// record *result*:
    ///
    /// * the record is inductive with eta, so
    ///   [`super::split::is_datatype`]'s coinductive guard does not fire;
    /// * the constructor gets its own `Definition`.  `computeNeighbourhood`
    ///   reads the constructor's type and its `conForced` off the signature,
    ///   so a `ConHead` alone — which is all [`Fix::record`] interns — cannot
    ///   be split on.
    ///
    /// The payload has *two* constructors so that the branch below the record
    /// split is itself splittable: a record split that produced a telescope
    /// the next split cannot use would still pass a one-constructor test.
    ///
    /// Returns `(mk, R, N, [N's two constructors])`.
    fn splittable_record(
        &mut self,
        n_fields: usize,
        ind: Induction,
    ) -> (QNameId, Type, Type, Vec<QNameId>) {
        let (payload_cons, payload) = self.enumeration(2);
        let r = self.fresh();
        let con = self.fresh();
        let fields: Vec<QNameId> = (0..n_fields).map(|_| self.fresh()).collect();
        let farg: Box<[Arg<QNameId>]> = fields
            .iter()
            .map(|f| Arg::new(default_arg_info(), *f))
            .collect();
        let ch = self.st.terms.intern_con_head(ConHead {
            name: con,
            data_record: DataOrRecord::IsRecord(
                agda_syntax::common::PatternOrCopattern::PatternMatching,
            ),
            inductive: ind,
            fields: farg.clone(),
        });
        let mut tel = Tele::empty();
        for _ in 0..n_fields {
            let dom = self.dom_of(payload);
            tel.entries.push(TeleEntry {
                name: intern("f"),
                dom,
            });
        }
        let ty = self.ty_set0;
        self.add_def(
            r,
            ty,
            Defn::Record(Box::new(crate::monad::state::RecordData {
positivity_checked: true,
                    universe_check_off: false,
                    termination_off: false,
                clause: None,
                con_head: ch,
                named_con: true,
                fields: farg,
                tel,
                mutual: None,
                eta_equality: crate::monad::state::EtaEquality::Specified(true),
                pattern_matching: true,
                induction: Some(ind),
                terminates: Some(true),
                abstr: IsAbstract::ConcreteDef,
                comp: None,
            })),
        );
        let term = self.st.terms.def(Tier::Persistent, r, &[]);
        let rty = Type {
            sort: self.set0,
            term,
        };
        // `mk : N → ⋯ → N → R`, one argument per field.
        let mut cty = rty;
        for _ in 0..n_fields {
            cty = self.arrow(payload, cty);
        }
        self.add_def(
            con,
            cty,
            Defn::Constructor(Box::new(ConstructorData {
inline: false,
                n_pars: 0,
                arity: n_fields as u32,
                src_con: ch,
                data_name: r,
                abstr: IsAbstract::ConcreteDef,
                inductive: ind,
                comp: None,
                proj: Some(fields.clone().into_boxed_slice()),
                forced: (0..n_fields)
                    .map(|_| crate::monad::state::IsForced::NotForced)
                    .collect(),
                erased: None,
                erasure: false,
            })),
        );
        for f in &fields {
            let pty = self.arrow(rty, payload);
            self.add_def(
                *f,
                pty,
                Defn::Function(Box::new(crate::monad::state::FunctionData {
                    clauses: Box::new([]),
                    compiled: None,
                    split_tree: None,
                    treeless: None,
                    mutual: None,
                    terminates: Some(true),
                    abstr: IsAbstract::ConcreteDef,
                    projection: Some(Box::new(crate::monad::state::Projection {
                        orig: Some(*f),
                        from_type: r,
                        index: 1,
                        like_orig: None,
                    })),
                    flags: crate::monad::state::FunctionFlags(0),
                    ext_lam: None,
                    with: None,
                    is_kan_op: None,
                    inv: Default::default(),
                    opaque: crate::monad::state::IsOpaque::TransparentDef,
                })),
            );
        }
        (con, rty, payload, payload_cons)
    }

    /// A copattern clause `f … .d = rhs`, with no argument patterns.
    fn proj_clause(&mut self, d: QNameId) -> Clause {
        self.clause(
            Tele::empty(),
            vec![Pattern::ProjP(
                agda_syntax::common::ProjOrigin::ProjPostfix,
                d,
            )],
        )
    }

    fn check(&mut self, ty: Type, cs: &[Clause]) -> Coverage {
        let f = self.fresh();
        let mut tc = Tc::new(&mut self.st);
        coverage_check(&mut tc, f, ty, cs).expect("the coverage check runs")
    }
}

/* -------------------------------------------------------------------------- */
/* Wrong accepts                                                              */
/* -------------------------------------------------------------------------- */

/// The headline soundness property: a match that leaves a constructor out is
/// **never** reported covered.
///
/// This is what upstream's whole `CoverageIssue` family of `test/Fail` cases
/// asserts.  Most of them still cannot be run through the binary — they are
/// blocked in `rules/lhs.rs`, in `rules/decl.rs`'s parameterised modules, or
/// by the termination stand-in, not here — so the assertion is made on a
/// hand-built signature as well; `upstream_incomplete_pattern_matching` below
/// is a direct transcription of one of them.
/// **The copattern soundness property.**  A definition by copatterns that
/// omits a field is *not* covered.
///
/// `rules/lhs.rs`'s `split_rest` accepts one projection at a time and makes no
/// claim about completeness; the claim is made by
/// [`super::split::split_result_record`], which enumerates `_recFields` in
/// full.  Losing a field there would admit a record inhabited by something
/// that does not define all of its fields, which is an inconsistency: the
/// undefined projection is a stuck term at a type the record says is
/// inhabited.
#[test]
fn a_copattern_definition_missing_a_field_is_not_covered() {
    let mut f = fix();
    let (fields, rty, _) = f.record(2);
    let c0 = f.proj_clause(fields[0]);
    let v = f.check(rty, &[c0]);
    assert!(
        !v.is_covered(),
        "one of two fields defined, yet reported covered"
    );
}

/// …and the same shape with *every* field defined is covered, so the test
/// above is measuring the missing field and not merely the checker's refusal
/// to look at a projection at all.
#[test]
fn a_copattern_definition_with_every_field_is_covered() {
    let mut f = fix();
    let (fields, rty, _) = f.record(2);
    let c0 = f.proj_clause(fields[0]);
    let c1 = f.proj_clause(fields[1]);
    let v = f.check(rty, &[c0, c1]);
    assert!(v.is_covered(), "both fields defined: {v:?}");
}

/// A projection of the *wrong* record does not cover a field of this one.
/// `split_result_record` keys its branches on `_recFields`, and
/// [`super::r#match`] compares projection patterns through
/// `getOriginalProjection`; a clause projecting out of a different record must
/// match none of them.
#[test]
fn a_projection_of_another_record_covers_nothing() {
    let mut f = fix();
    let (fields, rty, _) = f.record(2);
    let (other, _, _) = f.record(1);
    let c0 = f.proj_clause(fields[0]);
    let c1 = f.proj_clause(fields[1]);
    let bad = f.proj_clause(other[0]);
    // With the two real clauses present the definition *is* covered, and the
    // stray clause is simply unreachable...
    let v = f.check(rty, &[c0, c1, bad]);
    assert!(v.is_covered());
    // ...but it cannot stand in for one of them.
    let mut f = fix();
    let (fields, rty, _) = f.record(2);
    let c0 = f.proj_clause(fields[0]);
    let (other, _, _) = f.record(1);
    let bad = f.proj_clause(other[0]);
    let v = f.check(rty, &[c0, bad]);
    assert!(
        !v.is_covered(),
        "a projection of another record was accepted as the missing field"
    );
}

#[test]
fn a_missing_constructor_is_not_covered() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let p0 = f.con_pat(cons[0]);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    let v = f.check(ty, &[c0]);
    assert!(
        !v.is_covered(),
        "WRONG ACCEPT: one of two constructors is unmatched.  {v:?}"
    );
}

/// The same with three constructors and two clauses, so that the answer is
/// not an artefact of the two-constructor case.
#[test]
fn one_of_three_constructors_missing_is_not_covered() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(3);
    let ty = f.arrow(dty, dty);
    let p0 = f.con_pat(cons[0]);
    let p1 = f.con_pat(cons[1]);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    let c1 = f.clause(Tele::empty(), vec![p1]);
    let v = f.check(ty, &[c0, c1]);
    assert!(!v.is_covered(), "WRONG ACCEPT: {v:?}");
}

/// And a match with *no* clauses at all, at an inhabited type.
#[test]
fn no_clauses_at_an_inhabited_type_is_not_covered() {
    let mut f = fix();
    let (_cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let v = f.check(ty, &[]);
    assert!(!v.is_covered(), "WRONG ACCEPT: no clauses.  {v:?}");
}

/* -------------------------------------------------------------------------- */
/* Right accepts                                                              */
/* -------------------------------------------------------------------------- */

/// A variable pattern covers everything.
#[test]
fn a_variable_clause_covers() {
    let mut f = fix();
    let (_cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let tel = f.tel1(dty);
    let p = f.var_pat(0);
    let c = f.clause(tel, vec![p]);
    let v = f.check(ty, &[c]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    assert!(v.result().missing().is_empty());
    assert!(v.result().incompleteness().is_empty());
}

/// Both constructors matched: covered, and the split tree has one branch per
/// constructor.
#[test]
fn matching_every_constructor_covers() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let p0 = f.con_pat(cons[0]);
    let p1 = f.con_pat(cons[1]);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    let c1 = f.clause(Tele::empty(), vec![p1]);
    let v = f.check(ty, &[c0, c1]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    let r = v.result();
    assert_eq!(r.used_clauses.len(), 2, "both clauses are used");
    assert_eq!(
        r.split_tree.children().len(),
        2,
        "one branch per constructor"
    );
}

/// Three constructors, three clauses.
#[test]
fn matching_three_constructors_covers() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(3);
    let ty = f.arrow(dty, dty);
    let cs: Vec<Clause> = cons
        .iter()
        .map(|c| {
            let p = f.con_pat(*c);
            f.clause(Tele::empty(), vec![p])
        })
        .collect();
    let v = f.check(ty, &cs);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    assert_eq!(v.result().split_tree.children().len(), 3);
}

/// A definition with no clauses at all, at an *uninhabited* type.
///
/// Upstream reports this case missing from `cover` too — `match [] ps` is
/// `No` — and then `coverageCheck` filters it out again with `checkEmptyTel`
/// (`Coverage.hs:169`, "filter out the missing clauses that are absurd"),
/// ported as `infer_absurd_clauses` over [`crate::empty`].  So the answer is
/// `Covered`.  Its inhabited twin is
/// [`no_clauses_at_an_inhabited_type_is_not_covered`] above.
#[test]
fn no_clauses_at_an_uninhabited_type_is_covered_by_an_inferred_absurd_clause() {
    let mut f = fix();
    let (_cons, dty) = f.enumeration(0);
    let ty = f.arrow(dty, dty);
    let v = f.check(ty, &[]);
    assert!(v.is_covered(), "{v:?}");
}

/// The same, with `--no-infer-absurd-clauses`: the case stays missing.
#[test]
fn no_clauses_at_an_uninhabited_type_without_inference_is_incomplete() {
    let mut f = fix();
    let mut o = f.st.pragma_options();
    o.infer_absurd_clauses = false;
    f.st.set_pragma_options(o);
    let (_cons, dty) = f.enumeration(0);
    let ty = f.arrow(dty, dty);
    let v = f.check(ty, &[]);
    assert!(matches!(v, Coverage::Incomplete(_)), "{v:?}");
}

/// Splitting a variable whose type has no constructors gives an *empty*
/// covering, which is the one absence `cover` reads as success.  `cover`
/// cannot be driven to it without the unifier's `Solution` step, so the
/// producer is tested directly.
#[test]
fn an_uninhabited_split_variable_yields_an_empty_covering() {
    use super::r#match::BlockingVar;
    use super::split_clause::SplitClause;
    let mut f = fix();
    let (_cons, dty) = f.enumeration(0);
    let tel = f.tel1(dty);
    let pats = {
        let mut tc = Tc::new(&mut f.st);
        super::split::tele_split_patterns(&mut tc, &tel)
    };
    let sc = SplitClause {
        tel,
        pats,
        subst: super::split_pattern::SplitPatSubst::id(),
        target: None,
    };
    let bv = BlockingVar {
        var: 0,
        cons: Vec::new(),
        lits: Vec::new(),
        overlap: false,
        lazy: false,
    };
    let mut tc = Tc::new(&mut f.st);
    let cov = super::split::split(
        &mut tc,
        super::split::AllowPartialCover::NoAllowPartialCover,
        &sc,
        &bv,
    )
    .expect("the split runs");
    assert!(
        cov.clauses.is_empty(),
        "a type with no constructors has no neighbourhoods"
    );
}

/// The clause after a complete match is unreachable.
#[test]
fn a_redundant_clause_is_reported_unreachable() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let tel = f.tel1(dty);
    let p0 = f.con_pat(cons[0]);
    let p1 = f.con_pat(cons[1]);
    let pv = f.var_pat(0);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    let c1 = f.clause(Tele::empty(), vec![p1]);
    let c2 = f.clause(tel, vec![pv]);
    let v = f.check(ty, &[c0, c1, c2]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    assert_eq!(v.result().unreachable_clauses(3), vec![2]);
}

/// Two arguments, four cases: the split tree is two levels deep and every
/// leaf is reached.
#[test]
fn a_two_argument_match_splits_twice() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty1 = f.arrow(dty, dty);
    let ty = f.arrow(dty, ty1);
    let mut cs = Vec::new();
    for a in 0..2 {
        for b in 0..2 {
            let pa = f.con_pat(cons[a]);
            let pb = f.con_pat(cons[b]);
            cs.push(f.clause(Tele::empty(), vec![pa, pb]));
        }
    }
    let v = f.check(ty, &cs);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    let r = v.result();
    assert_eq!(r.used_clauses.len(), 4);
    assert_eq!(r.split_tree.depth(), 3, "root, then two levels of split");
}

/// Dropping one of the four cases is not covered.
#[test]
fn a_two_argument_match_missing_one_case_is_not_covered() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty1 = f.arrow(dty, dty);
    let ty = f.arrow(dty, ty1);
    let mut cs = Vec::new();
    for a in 0..2 {
        for b in 0..2 {
            if a == 1 && b == 1 {
                continue;
            }
            let pa = f.con_pat(cons[a]);
            let pb = f.con_pat(cons[b]);
            cs.push(f.clause(Tele::empty(), vec![pa, pb]));
        }
    }
    let v = f.check(ty, &cs);
    assert!(!v.is_covered(), "WRONG ACCEPT: {v:?}");
    // And it is a *known* missing case, not an unanalysable one: the port
    // knows exactly which pattern is not handled.
    assert!(matches!(v, Coverage::Incomplete(_)), "{v:?}");
    let r = v.result();
    assert_eq!(r.missing().len(), 1);
    assert!(!r.missing()[0].unanalysed);
}

/// A clause with fewer patterns than the split clause is eta-expanded rather
/// than rejected.  Agda issues #842 and #1986:
///
/// ```agda
/// F : Bool -> Set1
/// F true = Set
/// F      = \ x -> Set
/// ```
#[test]
fn a_shorter_catchall_clause_covers_the_rest() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let p0 = f.con_pat(cons[0]);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    // The second clause has no patterns at all.
    let c1 = f.clause(Tele::empty(), vec![]);
    let v = f.check(ty, &[c0, c1]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
}

/* -------------------------------------------------------------------------- */
/* The verdict type itself                                                    */
/* -------------------------------------------------------------------------- */

/// `give_up` must make `Covered` unreachable *and* leave the missing-clause
/// list non-empty, so that a caller reading only `missing()` is not told the
/// match is complete.  This is the analogue of positivity's `Mixed` self-edge.
#[test]
fn giving_up_is_visible_both_ways() {
    let mut r = CoverResult::leaf(0);
    r.give_up(
        "a construct this port does not handle",
        Telescope::empty(),
        Vec::new(),
    );
    assert!(!r.missing().is_empty(), "the missing list must not be empty");
    assert!(r.missing()[0].unanalysed);
    let v = r.verdict();
    assert!(!v.is_covered());
    assert!(matches!(v, Coverage::CannotDecide(_)));
}

/// And the incompleteness is checked *before* the missing-clause list, so a
/// result that is both incomplete and has a real missing case still answers
/// `CannotDecide` rather than `Incomplete`.
#[test]
fn incompleteness_dominates_a_known_missing_case() {
    let mut r = CoverResult::leaf(0);
    r.add_missing(Telescope::empty(), Vec::new());
    r.give_up("unanalysable", Telescope::empty(), Vec::new());
    assert!(matches!(r.verdict(), Coverage::CannotDecide(_)));
}

/// A result with a real missing case and nothing unanalysed is `Incomplete`.
#[test]
fn a_known_missing_case_is_incomplete_not_cannot_decide() {
    let mut r = CoverResult::leaf(0);
    r.add_missing(Telescope::empty(), Vec::new());
    assert!(matches!(r.verdict(), Coverage::Incomplete(_)));
}

/// The empty result is the only one that is `Covered`.
#[test]
fn only_an_empty_result_is_covered() {
    assert!(CoverResult::leaf(0).verdict().is_covered());
}

/* -------------------------------------------------------------------------- */
/* A recursive datatype                                                       */
/* -------------------------------------------------------------------------- */

/// `f zero = _ ; f (suc n) = _` covers `N`.
#[test]
fn zero_and_suc_cover_the_naturals() {
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let pz = f.con_pat(zero);
    let tel = f.tel1(nty);
    let pv = f.var_pat(0);
    let ps = f.con_pat_args(suc, vec![pv]);
    let c0 = f.clause(Tele::empty(), vec![pz]);
    let c1 = f.clause(tel, vec![ps]);
    let v = f.check(ty, &[c0, c1]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    assert_eq!(v.result().split_tree.children().len(), 2);
}

/// `f zero = _` alone does not.
#[test]
fn zero_alone_does_not_cover_the_naturals() {
    let mut f = fix();
    let (zero, _suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let pz = f.con_pat(zero);
    let c0 = f.clause(Tele::empty(), vec![pz]);
    let v = f.check(ty, &[c0]);
    assert!(!v.is_covered(), "WRONG ACCEPT: {v:?}");
    assert!(matches!(v, Coverage::Incomplete(_)), "{v:?}");
}

/// `f (suc n) = _` alone does not either — the missing case is on the *other*
/// branch, which is the one a checker that only ever splits once would miss.
#[test]
fn suc_alone_does_not_cover_the_naturals() {
    let mut f = fix();
    let (_zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let tel = f.tel1(nty);
    let pv = f.var_pat(0);
    let ps = f.con_pat_args(suc, vec![pv]);
    let c0 = f.clause(tel, vec![ps]);
    let v = f.check(ty, &[c0]);
    assert!(!v.is_covered(), "WRONG ACCEPT: {v:?}");
}

/// Two levels deep: `f zero = _ ; f (suc zero) = _ ; f (suc (suc n)) = _`.
/// This is the case that exercises splitting *inside* a constructor pattern,
/// and therefore the pattern substitution.
#[test]
fn a_nested_match_on_the_naturals_covers() {
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let pz = f.con_pat(zero);
    let c0 = f.clause(Tele::empty(), vec![pz]);

    let pz2 = f.con_pat(zero);
    let p1 = f.con_pat_args(suc, vec![pz2]);
    let c1 = f.clause(Tele::empty(), vec![p1]);

    let tel = f.tel1(nty);
    let pv = f.var_pat(0);
    let inner = f.con_pat_args(suc, vec![pv]);
    let p2 = f.con_pat_args(suc, vec![inner]);
    let c2 = f.clause(tel, vec![p2]);

    let v = f.check(ty, &[c0, c1, c2]);
    assert!(v.is_covered(), "expected covered, got {v:?}");
    assert_eq!(v.result().used_clauses.len(), 3);
    assert_eq!(v.result().split_tree.depth(), 3, "two nested splits");
}

/// And dropping the middle clause is not covered.
#[test]
fn a_nested_match_missing_suc_zero_is_not_covered() {
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let pz = f.con_pat(zero);
    let c0 = f.clause(Tele::empty(), vec![pz]);

    let tel = f.tel1(nty);
    let pv = f.var_pat(0);
    let inner = f.con_pat_args(suc, vec![pv]);
    let p2 = f.con_pat_args(suc, vec![inner]);
    let c2 = f.clause(tel, vec![p2]);

    let v = f.check(ty, &[c0, c2]);
    assert!(!v.is_covered(), "WRONG ACCEPT: suc zero is unmatched.  {v:?}");
    assert!(matches!(v, Coverage::Incomplete(_)), "{v:?}");
}

/// The split tree records the constructors in `dataCons` order, which is what
/// the clause compiler will read.
#[test]
fn the_split_tree_is_tagged_with_the_constructors() {
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let pz = f.con_pat(zero);
    let tel = f.tel1(nty);
    let pv = f.var_pat(0);
    let ps = f.con_pat_args(suc, vec![pv]);
    let c0 = f.clause(Tele::empty(), vec![pz]);
    let c1 = f.clause(tel, vec![ps]);
    let v = f.check(ty, &[c0, c1]);
    let tags: Vec<SplitTag> = v
        .result()
        .split_tree
        .children()
        .iter()
        .map(|(t, _)| t.clone())
        .collect();
    assert_eq!(tags, vec![SplitTag::SplitCon(zero), SplitTag::SplitCon(suc)]);
}

/* -------------------------------------------------------------------------- */
/* The matcher                                                                */
/* -------------------------------------------------------------------------- */

/// A clause pattern that is a variable covers any split pattern, and records
/// the instantiation.
#[test]
fn a_variable_clause_pattern_matches_a_constructor_split_pattern() {
    use super::r#match::{match_pats, Match};
    let mut f = fix();
    let (cons, _dty) = f.enumeration(2);
    let p = f.var_pat(0);
    let q = f.con_pat(cons[0]);
    let info = default_arg_info();
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats(
        &mut tc,
        &[Arg::new(info.clone(), unnamed(p))],
        &[Arg::new(
            info,
            unnamed(super::split_pattern::to_split_pattern(&q)),
        )],
    )
    .expect("matches");
    match r {
        Match::Yes(xs) => assert_eq!(xs.len(), 1),
        r => panic!("expected Yes, got {r:?}"),
    }
}

/// Two *different* constructors do not match.
#[test]
fn different_constructors_do_not_match() {
    use super::r#match::{match_pats, Match};
    let mut f = fix();
    let (cons, _dty) = f.enumeration(2);
    let p = f.con_pat(cons[0]);
    let q = f.con_pat(cons[1]);
    let info = default_arg_info();
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats(
        &mut tc,
        &[Arg::new(info.clone(), unnamed(p))],
        &[Arg::new(
            info,
            unnamed(super::split_pattern::to_split_pattern(&q)),
        )],
    )
    .expect("matches");
    assert!(matches!(r, Match::No), "{r:?}");
}

/// A constructor clause pattern against a *variable* split pattern blocks on
/// that variable, naming the constructor.
#[test]
fn a_constructor_blocks_on_a_variable() {
    use super::r#match::{match_pats, Match};
    let mut f = fix();
    let (cons, _dty) = f.enumeration(2);
    let p = f.con_pat(cons[0]);
    let q = f.var_pat(3);
    let info = default_arg_info();
    let ch = f.con_head(cons[0]);
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats(
        &mut tc,
        &[Arg::new(info.clone(), unnamed(p))],
        &[Arg::new(
            info,
            unnamed(super::split_pattern::to_split_pattern(&q)),
        )],
    )
    .expect("matches");
    match r {
        Match::Block { on_vars, .. } => {
            assert_eq!(on_vars.len(), 1);
            assert_eq!(on_vars[0].var, 3);
            assert_eq!(on_vars[0].cons, vec![ch]);
        }
        r => panic!("expected Block, got {r:?}"),
    }
}

/// Agda issue #708: a literal a previous split has excluded does **not**
/// match, which is what stops the catchall branch of a literal split from
/// looking covered by the clause that produced it.
#[test]
fn an_excluded_literal_does_not_match_the_catchall_variable() {
    use super::r#match::{match_pats, Match};
    use super::split_pattern::{SplitPatVar, SplitPattern};
    let mut f = fix();
    let l = f
        .st
        .terms
        .intern_literal(agda_syntax::literal::Literal::LitWord64(3));
    let p: DeBruijnPattern = Pattern::LitP(PatternInfoId(0), l);
    let q: SplitPattern = Pattern::VarP(
        PatternInfoId(0),
        SplitPatVar {
            name: intern("_"),
            index: 0,
            excluded_lits: vec![l],
        },
    );
    let info = default_arg_info();
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats(
        &mut tc,
        &[Arg::new(info.clone(), unnamed(p))],
        &[Arg::new(info, unnamed(q))],
    )
    .expect("matches");
    assert!(
        matches!(r, Match::No),
        "an excluded literal must not match: {r:?}"
    );
}

/// Without the exclusion it blocks on the variable instead, asking for a
/// literal split.
#[test]
fn a_literal_blocks_on_an_unconstrained_variable() {
    use super::r#match::{match_pats, Match};
    use super::split_pattern::var_pat;
    let mut f = fix();
    let l = f
        .st
        .terms
        .intern_literal(agda_syntax::literal::Literal::LitWord64(3));
    let p: DeBruijnPattern = Pattern::LitP(PatternInfoId(0), l);
    let info = default_arg_info();
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats(
        &mut tc,
        &[Arg::new(info.clone(), unnamed(p))],
        &[Arg::new(info, unnamed(var_pat(0)))],
    )
    .expect("matches");
    match r {
        Match::Block { on_vars, .. } => {
            assert_eq!(on_vars.len(), 1);
            assert_eq!(on_vars[0].lits, vec![l]);
        }
        r => panic!("expected Block, got {r:?}"),
    }
}

/// Agda issues #842 / #1986, at the matcher: a clause with *fewer* patterns
/// than the split clause covers it, as long as the extra ones are not
/// projections.
#[test]
fn a_shorter_clause_pattern_vector_still_matches() {
    use super::r#match::{match_pats, Match};
    use super::split_pattern::var_pat;
    let mut f = fix();
    let info = default_arg_info();
    let mut tc = Tc::new(&mut f.st);
    let r = match_pats::<DBPatVar>(
        &mut tc,
        &[],
        &[Arg::new(info, unnamed(var_pat(0)))],
    )
    .expect("matches");
    assert!(matches!(r, Match::Yes(_)), "{r:?}");
}

/* -------------------------------------------------------------------------- */
/* Depth                                                                      */
/* -------------------------------------------------------------------------- */

/// The reason [`cover`] runs on an explicit stack.
///
/// `f 0 = _ ; f 1 = _ ; … ; f (n-1) = _ ; f n = _` over unary naturals makes
/// the coverage checker split `n` times, one inside the other, so the split
/// tree is `n` deep and so is upstream's recursion.  The machine here is
/// iterative, and [`SplitTree`]'s `Drop`/`Clone` are too, so the whole thing
/// runs on the default test stack.
///
/// `n` is kept modest because the *work* is quadratic in `n` (each split
/// re-matches every clause), not because of any depth limit.  The soundness
/// claim is the same at every `n`: the last clause is the catchall, so this
/// must be covered, and removing it must not be.
#[test]
fn a_deeply_nested_match_covers_without_recursion() {
    const N: usize = 40;
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);

    // `f (sucᵏ zero)` for k < N, then `f (sucᴺ x)`.
    let mut cs = Vec::new();
    for k in 0..N {
        let mut p = f.con_pat(zero);
        for _ in 0..k {
            p = f.con_pat_args(suc, vec![p]);
        }
        cs.push(f.clause(Tele::empty(), vec![p]));
    }
    let tel = f.tel1(nty);
    let mut p = f.var_pat(0);
    for _ in 0..N {
        p = f.con_pat_args(suc, vec![p]);
    }
    cs.push(f.clause(tel, vec![p]));

    let v = f.check(ty, &cs);
    assert!(v.is_covered(), "expected covered, got a non-Covered verdict");
    assert_eq!(v.result().split_tree.depth(), N + 1);
    assert_eq!(v.result().used_clauses.len(), N + 1);
}

/// And the same shape without the catchall is not covered.
#[test]
fn a_deeply_nested_match_without_the_catchall_is_not_covered() {
    const N: usize = 50;
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty = f.arrow(nty, nty);
    let mut cs = Vec::new();
    for k in 0..N {
        let mut p = f.con_pat(zero);
        for _ in 0..k {
            p = f.con_pat_args(suc, vec![p]);
        }
        cs.push(f.clause(Tele::empty(), vec![p]));
    }
    let v = f.check(ty, &cs);
    assert!(!v.is_covered(), "WRONG ACCEPT: sucᴺ is unmatched");
    assert!(matches!(v, Coverage::Incomplete(_)));
}

/// What the split-tree argument number counts.
///
/// `splitArg` is **not** the position of the argument in the function's
/// original pattern vector.  It is a de Bruijn level in the *current* split
/// clause counting only pattern variables and dot patterns: upstream's
/// `dbPatPerm` gives a constructor pattern with no subpatterns no position at
/// all (`getIndices (ConP c _ ps) = concatMap … ps`), and `addLazySplits`
/// counts the same way.
///
/// So for `f c0 c0 ; f c0 c1 ; f c1 c0 ; f c1 c1` the root splits at 0 and —
/// because the first argument has by then become a nullary `ConP`, which
/// occupies no position — so does *each* second-level split.  That is
/// surprising enough to be worth pinning down, and it is what upstream
/// computes; the assertion below is the port agreeing with it.
#[test]
fn the_split_argument_counts_pattern_variables_not_arguments() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty1 = f.arrow(dty, dty);
    let ty = f.arrow(dty, ty1);
    let mut cs = Vec::new();
    for a in 0..2 {
        for b in 0..2 {
            let pa = f.con_pat(cons[a]);
            let pb = f.con_pat(cons[b]);
            cs.push(f.clause(Tele::empty(), vec![pa, pb]));
        }
    }
    let v = f.check(ty, &cs);
    let t = &v.result().split_tree;
    match t {
        SplitTree::SplitAt { arg, trees, .. } => {
            assert_eq!(arg.arg, 0);
            assert_eq!(trees.len(), 2);
            for (_, c) in trees {
                match c {
                    SplitTree::SplitAt { arg, trees, .. } => {
                        assert_eq!(arg.arg, 0);
                        assert_eq!(trees.len(), 2);
                    }
                    c => panic!("expected a second split, got {c:?}"),
                }
            }
        }
        t => panic!("expected a split, got {t:?}"),
    }
}

/// `dbPatPerm` itself: two variable patterns give the identity permutation.
#[test]
fn db_pat_perm_on_two_variables_is_the_identity() {
    let f = fix();
    let ps: Vec<NamedArg<DeBruijnPattern>> = vec![
        Arg::new(default_arg_info(), unnamed(f.var_pat(1))),
        Arg::new(default_arg_info(), unnamed(f.var_pat(0))),
    ];
    let perm = super::split::db_pat_perm(&ps).expect("a permutation");
    assert_eq!(perm.picks(), &[0, 1]);
}

/// And a nullary constructor pattern occupies no position, which is the fact
/// the test above is about.
#[test]
fn db_pat_perm_skips_a_nullary_constructor() {
    let mut f = fix();
    let (cons, _dty) = f.enumeration(2);
    let ps: Vec<NamedArg<DeBruijnPattern>> = vec![
        Arg::new(default_arg_info(), unnamed(f.con_pat(cons[0]))),
        Arg::new(default_arg_info(), unnamed(f.var_pat(0))),
    ];
    let perm = super::split::db_pat_perm(&ps).expect("a permutation");
    assert_eq!(perm.picks(), &[0], "only the variable has a position");
}

/* -------------------------------------------------------------------------- */
/* Transcriptions of upstream test cases                                      */
/* -------------------------------------------------------------------------- */

/// `~/agda/test/Fail/IncompletePatternMatching.agda`, transcribed:
///
/// ```agda
/// data Nat : Set where
///   zero : Nat
///   suc  : Nat -> Nat
///
/// _==_ : Nat -> Nat -> Set
/// zero  == zero  = True
/// suc n == suc m = n == m
/// ```
///
/// `IncompletePatternMatching.err` says:
///
/// ```text
/// Incomplete pattern matching for _==_. Missing cases:
///   zero == suc x
///   suc x == zero
/// ```
///
/// So the port must report *two* missing cases, not one and not three.
#[test]
fn upstream_incomplete_pattern_matching() {
    let mut f = fix();
    let (zero, suc, nty) = f.nat();
    let ty1 = f.arrow(nty, nty);
    let ty = f.arrow(nty, ty1);

    // `zero == zero`
    let z1 = f.con_pat(zero);
    let z2 = f.con_pat(zero);
    let c0 = f.clause(Tele::empty(), vec![z1, z2]);

    // `suc n == suc m`
    let v1 = f.var_pat(1);
    let v0 = f.var_pat(0);
    let s1 = f.con_pat_args(suc, vec![v1]);
    let s2 = f.con_pat_args(suc, vec![v0]);
    let dom = f.dom_of(nty);
    let tel2 = Tele {
        entries: vec![
            TeleEntry {
                name: intern("n"),
                dom,
            },
            TeleEntry {
                name: intern("m"),
                dom,
            },
        ],
    };
    let c1 = f.clause(tel2, vec![s1, s2]);

    let v = f.check(ty, &[c0, c1]);
    assert!(!v.is_covered(), "WRONG ACCEPT: {v:?}");
    assert!(matches!(v, Coverage::Incomplete(_)), "{v:?}");
    let missing = v.result().missing();
    assert_eq!(
        missing.len(),
        2,
        "upstream reports exactly `zero == suc x` and `suc x == zero`"
    );
    assert!(missing.iter().all(|m| !m.unanalysed));
}

/// `~/agda/test/Fail/Issue7495.agda`, transcribed:
///
/// ```agda
/// {-# OPTIONS --exact-split -Werror #-}
/// not : Bool → Bool
/// not false = true
/// not = λ _ → false
/// ```
///
/// The definition *is* covered; what upstream reports is
/// `CoverageNoExactSplit` for the second clause, because the split clause it
/// covers has an extra non-trivial pattern (Agda issue #7495).  That is
/// `coverNoExactClauses`, so the port must put clause 1 in
/// [`CoverResult::no_exact_clauses`] and clause 0 not.
#[test]
fn upstream_issue_7495_exact_split() {
    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    let ty = f.arrow(dty, dty);
    let p0 = f.con_pat(cons[0]);
    let c0 = f.clause(Tele::empty(), vec![p0]);
    // `not = λ _ → false`: no patterns at all.
    let c1 = f.clause(Tele::empty(), vec![]);
    let v = f.check(ty, &[c0, c1]);
    assert!(v.is_covered(), "the definition is covered: {v:?}");
    let r = v.result();
    assert!(
        r.no_exact_clauses.contains(&1),
        "the catchall clause is not an exact split"
    );
    assert!(
        !r.no_exact_clauses.contains(&0),
        "the constructor clause is an exact split"
    );
}

/// Matching an **erased** constructor makes the right-hand side erased.
///
/// Upstream's `fixTargetType` composes `getQuantity (getOriginalConstInfo c)`
/// onto the target; dropping it would check the right-hand side in a more
/// permissive modality than it is entitled to, which is the accepting
/// direction.
#[test]
fn splitting_on_an_erased_constructor_erases_the_target() {
    use super::r#match::BlockingVar;
    use super::split_clause::SplitClause;
    use agda_syntax::common::{Quantity, Q0Origin};

    let mut f = fix();
    let (cons, dty) = f.enumeration(2);
    // Re-declare the *first* constructor as erased.  `add_definition` is
    // last-writer-wins for a name, which is what the real checker does when a
    // definition is patched.
    let src_con = f.con_head(cons[0]);
    let mut m = default_modality();
    m.quantity = Quantity::Quantity0(Q0Origin::Q0Inferred);
    f.add_def_with(
        cons[0],
        dty,
        Defn::Constructor(Box::new(ConstructorData {
inline: false,
            n_pars: 0,
            arity: 0,
            src_con,
            data_name: f.con_data_name(cons[0]),
            abstr: IsAbstract::ConcreteDef,
            inductive: Induction::Inductive,
            comp: None,
            proj: None,
            forced: Box::new([]),
            erased: None,
            erasure: true,
        })),
        m,
    );

    let tel = f.tel1(dty);
    let target = f.dom_of(dty);
    let pats = {
        let mut tc = Tc::new(&mut f.st);
        super::split::tele_split_patterns(&mut tc, &tel)
    };
    let sc = SplitClause {
        tel,
        pats,
        subst: super::split_pattern::SplitPatSubst::id(),
        target: Some(target),
    };
    let bv = BlockingVar {
        var: 0,
        cons: Vec::new(),
        lits: Vec::new(),
        overlap: true,
        lazy: false,
    };
    let mut tc = Tc::new(&mut f.st);
    let cov = super::split::split(
        &mut tc,
        super::split::AllowPartialCover::YesAllowPartialCover,
        &sc,
        &bv,
    )
    .expect("the split runs");
    assert_eq!(cov.clauses.len(), 2);
    for (tag, c) in &cov.clauses {
        let d = c.target.expect("the target was fixed");
        let info = tc.st.terms.arg_info(tc.st.terms.dom(d).info);
        let erased = agda_syntax::common::has_quantity0(&info.modality.quantity);
        match tag {
            SplitTag::SplitCon(q) if *q == cons[0] => {
                assert!(erased, "the erased constructor's branch has an erased target");
            }
            _ => assert!(!erased, "the other branch is untouched"),
        }
    }
}

/// `insertTrailingArgs` with a target that is still a function type.
///
/// Every split in the tests above has a non-function target, so only the
/// `n == 0` early return is exercised by them.  This drives the other branch:
/// the telescope grows, the existing patterns are raised past the new
/// variables (Agda issue #1298 — dot patterns would otherwise point at the
/// wrong binder), and the new variables are appended as patterns.
#[test]
fn insert_trailing_args_introduces_the_remaining_arguments() {
    use super::split_clause::SplitClause;
    let mut f = fix();
    let (_cons, dty) = f.enumeration(2);
    let tel = f.tel1(dty);
    // The target is `D -> D`, so one argument is still to be introduced.
    let fun = f.arrow(dty, dty);
    let target = f.dom_of(fun);
    let pats = {
        let mut tc = Tc::new(&mut f.st);
        super::split::tele_split_patterns(&mut tc, &tel)
    };
    let sc = SplitClause {
        tel,
        pats,
        subst: super::split_pattern::SplitPatSubst::id(),
        target: Some(target),
    };
    let mut tc = Tc::new(&mut f.st);
    let (introduced, sc2) =
        super::split::insert_trailing_args(&mut tc, &sc).expect("insertion runs");
    assert_eq!(introduced.len(), 1, "one argument was introduced");
    assert_eq!(sc2.tel.len(), 2, "the telescope grew by one");
    assert_eq!(sc2.pats.len(), 2, "and so did the pattern vector");
    // The original variable was raised past the new binder: it was index 0 in
    // a one-entry telescope and must now be index 1 in a two-entry one.
    match (&sc2.pats[0].thing.thing, &sc2.pats[1].thing.thing) {
        (Pattern::VarP(_, a), Pattern::VarP(_, b)) => {
            assert_eq!(a.index, 1, "the original pattern variable was raised");
            assert_eq!(b.index, 0, "the introduced one is innermost");
        }
        ps => panic!("expected two variable patterns, got {ps:?}"),
    }
    // And the new target is the codomain, not the function type.
    let t = sc2.target.expect("a target");
    assert!(
        !matches!(
            tc.st.terms.view(tc.st.terms.dom(t).value),
            crate::syntax_internal::Term::Pi(..)
        ),
        "the target is no longer a function type"
    );
}

/* -------------------------------------------------------------------------- */
/* Splitting an argument of record type                                       */
/* -------------------------------------------------------------------------- */
//
// `is_datatype`'s record arm.  The soundness question is *not* "does the split
// happen" — it is whether anything the record arm adds can make `cover` answer
// `Covered` where upstream would not.  A record is a one-constructor type with
// eta, so the tempting wrong answer is "a record pattern matches everything, so
// the branch below it needs no further analysis"; the middle pair below is what
// rules that out.

/// The record split happens at all, and a complete match through it is
/// covered.
///
/// The baseline, and readable only together with the two tests after it: a
/// checker that reported *everything* covered would pass this one.
#[test]
fn a_record_argument_splits_and_a_complete_match_is_covered() {
    let mut f = fix();
    let (mk, rty, payload, _) = f.splittable_record(2, Induction::Inductive);
    let ty = f.arrow(rty, payload);
    let x = f.var_pat(1);
    let y = f.var_pat(0);
    let p = f.con_pat_args(mk, vec![x, y]);
    let mut tel = f.tel1(payload);
    let dom = f.dom_of(payload);
    tel.entries.push(TeleEntry {
        name: intern("y"),
        dom,
    });
    let c = f.clause(tel, vec![p]);
    let v = f.check(ty, &[c]);
    assert!(
        v.is_covered(),
        "`f (mk x y) = rhs` is a complete match: {v:?}"
    );
}

/// **The wrong-accept test for the record arm.**  Eta makes the *record*
/// pattern irrefutable, but it says nothing about what is inside it: a match
/// covering only one of the payload's two constructors under `mk` is
/// incomplete, and calling it covered would admit a partial function.
#[test]
fn a_missing_constructor_below_a_record_split_is_not_covered() {
    let mut f = fix();
    let (mk, rty, payload, payload_cons) = f.splittable_record(2, Induction::Inductive);
    let ty = f.arrow(rty, payload);
    // `f (mk c₀ y) = rhs` — nothing matches `mk c₁ y`.
    let c0 = f.con_pat(payload_cons[0]);
    let y = f.var_pat(0);
    let p = f.con_pat_args(mk, vec![c0, y]);
    let tel = f.tel1(payload);
    let c = f.clause(tel, vec![p]);
    let v = f.check(ty, &[c]);
    assert!(
        !v.is_covered(),
        "WRONG ACCEPT: `mk c₁ y` is unmatched, yet the match was called \
         complete.  {v:?}"
    );
}

/// …and the same shape with both branches present *is* covered, so the test
/// above measures the missing constructor and not the checker refusing to look
/// below a record pattern at all.
#[test]
fn both_constructors_below_a_record_split_are_covered() {
    let mut f = fix();
    let (mk, rty, payload, payload_cons) = f.splittable_record(2, Induction::Inductive);
    let ty = f.arrow(rty, payload);
    let mut cs = Vec::new();
    for c in &payload_cons {
        let cp = f.con_pat(*c);
        let y = f.var_pat(0);
        let p = f.con_pat_args(mk, vec![cp, y]);
        let tel = f.tel1(payload);
        cs.push(f.clause(tel, vec![p]));
    }
    let v = f.check(ty, &cs);
    assert!(v.is_covered(), "both branches under `mk` are written: {v:?}");
}

/// A **coinductive** record argument is not split.
///
/// Upstream's `isDatatype` throws `CoinductiveDatatype` unless the caller asked
/// for a coinductive split, and `cover` never does.  Matching on a coinductive
/// record's constructor forces the value, which is precisely what the
/// guardedness checker's argument says cannot happen; `Rules/LHS.hs`'s
/// `checkMatchingAllowed` refuses it one layer up, and this is the second line
/// of defence for any path that does not go through `splitCon`.
#[test]
fn a_coinductive_record_argument_is_not_split() {
    let mut f = fix();
    let (mk, rty, payload, _) = f.splittable_record(2, Induction::CoInductive);
    let ty = f.arrow(rty, payload);
    let x = f.var_pat(1);
    let y = f.var_pat(0);
    let p = f.con_pat_args(mk, vec![x, y]);
    let mut tel = f.tel1(payload);
    let dom = f.dom_of(payload);
    tel.entries.push(TeleEntry {
        name: intern("y"),
        dom,
    });
    let c = f.clause(tel, vec![p]);
    let v = f.check(ty, &[c]);
    assert!(
        !v.is_covered(),
        "WRONG ACCEPT: a coinductive record constructor was split on.  {v:?}"
    );
    assert!(
        matches!(v, Coverage::CannotDecide(_)),
        "the coinductive record is *refused*, not reported incomplete: {v:?}"
    );
}

/// `is_datatype` reports a record as `IsRecord`, takes **every** argument as a
/// parameter, leaves no indices, and offers exactly the one constructor.
///
/// The parameter/index split is the part that would silently go wrong: a record
/// has no indices, so reusing the `data` arm's `take n_pars` would hand
/// `computeNeighbourhood` a short parameter list and `piApply` would fail to
/// strip the constructor's binders.  Asserting `ixs` empty also pins the
/// premise the empty-covering guard in `compute_neighbourhoods` rests on.
#[test]
fn is_datatype_reads_a_record_as_one_constructor_and_no_indices() {
    let mut f = fix();
    let (mk, rty, _, _) = f.splittable_record(2, Induction::Inductive);
    let dom = f.dom_of(rty);
    let mut tc = Tc::new(&mut f.st);
    let info = super::split::is_datatype(&mut tc, dom).expect("a record is a split target");
    assert_eq!(info.kind, super::split::SplitTarget::IsRecord);
    assert!(info.ixs.is_empty(), "a record has no indices");
    assert_eq!(info.cons, vec![mk], "the covering is `recConHead` alone");
}

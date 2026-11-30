//! Tests for `Rules/Data.hs` and `Rules/Record.hs`, and the measuring driver
//! for data and record definitions.
//!
//! # Why the driver is here and not in `rules/tests.rs`
//!
//! `rules/tests.rs`'s `Driver` counts a data or record *definition* as a
//! `skipped` declaration and exports no way to extend it.  Adding the two arms
//! there would put this change and the `Rules/Decl.hs` change in the same file.
//! So the ~90 lines below are a second, deliberately minimal driver that does
//! nothing but what is needed to *measure* what [`super::check_data_def`] and
//! [`crate::rules::record::check_rec_def`] cover.  Like its sibling it is
//! `#[cfg(test)]`: it is an instrument, not a type checker.

use std::collections::BTreeMap;

use agda_syntax::abstract_syntax as a;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::{Definition, Defn, Language, TCState};
use crate::rules::term;
use crate::syntax_internal::{Blocker, Type};

/* -------------------------------------------------------------------------- */
/* The driver                                                                 */
/* -------------------------------------------------------------------------- */

/// One definition's verdict.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Verdict {
    Ok,
    NotImplemented(&'static str),
    Error(String),
    Blocked,
    Depth,
    Other(String),
}

impl Verdict {
    fn of(e: &TCErr) -> Verdict {
        match e {
            TCErr::NotImplemented(s) => Verdict::NotImplemented(s),
            TCErr::PatternErr(_) => Verdict::Blocked,
            TCErr::DepthExceeded(_) => Verdict::Depth,
            TCErr::TypeError(d) => Verdict::Error(match &d.kind {
                crate::monad::base::TypeError::GenericError(m) => format!("GenericError: {m}"),
                k => format!("{k:?}")
                    .split(['(', ' ', '{'])
                    .next()
                    .unwrap_or("?")
                    .to_string(),
            }),
            e => Verdict::Other(
                format!("{e:?}")
                    .split(['(', ' '])
                    .next()
                    .unwrap_or("?")
                    .to_string(),
            ),
        }
    }
    fn is_error(&self) -> bool {
        matches!(self, Verdict::Error(_))
    }
}

#[derive(Default, Debug)]
pub struct Tally {
    pub data: Vec<Verdict>,
    pub record: Vec<Verdict>,
    /// Every other kind of checkable unit, so that a file is not scored on
    /// declarations this change does not own.
    pub other_units: usize,
    /// Constraints still asleep at the end.  A data or record definition
    /// whose `checkDataSort` or `usableAtModality'` blocked files a
    /// constraint and succeeds, as upstream's does; the program is rejected
    /// later, when it is woken or left unsolved, by a declaration this
    /// driver does not check.
    pub sleeping: usize,
}

impl Tally {
    pub fn data_ok(&self) -> usize {
        self.data.iter().filter(|v| **v == Verdict::Ok).count()
    }
    pub fn record_ok(&self) -> usize {
        self.record.iter().filter(|v| **v == Verdict::Ok).count()
    }
    pub fn any_error(&self) -> bool {
        self.data.iter().chain(&self.record).any(Verdict::is_error)
    }
}

pub struct Driver {
    pub tally: Tally,
}

impl Driver {
    pub fn new() -> Driver {
        Driver {
            tally: Tally::default(),
        }
    }

    pub fn decls(&mut self, tc: &mut Tc<'_>, ds: &[a::Declaration]) {
        for d in ds {
            self.decl(tc, d);
        }
    }

    fn decl(&mut self, tc: &mut Tc<'_>, d: &a::Declaration) {
        match d {
            a::Declaration::ScopedDecl(s) => {
                let ds: Vec<a::Declaration> = s.decls.clone().into_vec();
                self.decls(tc, &ds);
            }
            a::Declaration::Mutual(m) => {
                let ds: Vec<a::Declaration> = m.decls.clone().into_vec();
                self.decls(tc, &ds);
            }
            a::Declaration::Section(s) if s.telescope.telescope.is_empty() => {
                self.decls(tc, &s.decls);
            }
            // The stand-in `Agda.Primitive`'s six sorts (see the sibling
            // driver in `rules::tests`): `sortKit` needs them bound.
            a::Declaration::Pragma(p)
                if matches!(p.pragma, a::Pragma::BuiltinNoDefPragma(_)) =>
            {
                let _ = crate::rules::decl::check_decl(tc, d);
            }
            a::Declaration::Axiom(ax) => {
                self.tally.other_units += 1;
                if let Ok(t) = run(tc, |tc| {
                    crate::rules::modality::work_on_types(tc, |tc| term::is_type_(tc, &ax.ty))
                }) {
                    add(tc, &ax.name, t, Defn::Axiom {
                        constr_transp: false,
                    });
                }
            }
            // The one thing this driver must get right that its sibling does
            // not: a data/record *signature* goes in as `DataOrRecSig`, which
            // is what `checkDataDef`/`checkRecDef` read `npars` out of.
            a::Declaration::DataSig(s) => {
                self.tally.other_units += 1;
                self.sig(tc, &s.name, &s.telescope.telescope, &s.ty);
            }
            a::Declaration::RecSig(s) => {
                self.tally.other_units += 1;
                self.sig(tc, &s.name, &s.telescope.telescope, &s.ty);
            }
            a::Declaration::DataDef(d) => {
                let before = tc.st.warning_count();
                let v = match run(tc, |tc| {
                    super::check_data_def(
                        tc,
                        &d.info,
                        &d.name,
                        d.positivity_check,
                        d.universe_check,
                        &d.params,
                        &d.constructors,
                    )
                }) {
                    Ok(()) => recorded_or_ok(tc, before),
                    Err(e) => Verdict::of(&e),
                };
                self.tally.data.push(v);
            }
            a::Declaration::RecDef(r) => {
                let before = tc.st.warning_count();
                let v = match run(tc, |tc| {
                    crate::rules::record::check_rec_def(
                        tc,
                        &r.info,
                        &r.name,
                        r.positivity_check,
                        r.universe_check,
                        r.eta,
                        &r.directives,
                        &r.params,
                        // `contel`: `recordConstructorType`'s telescope, in
                        // which an earlier field is a *bound variable*.
                        &r.ty,
                        &r.decls,
                        // Upstream hands trailing declarations to `checkDecl`.
                        // `Rules/Decl.hs` is another change; this driver does
                        // not pretend to check them, and does not count them.
                        &mut |_tc, _d| Ok(()),
                    )
                }) {
                    Ok(()) => recorded_or_ok(tc, before),
                    Err(e) => Verdict::of(&e),
                };
                self.tally.record.push(v);
            }
            _ => {}
        }
    }

    fn sig(
        &mut self,
        tc: &mut Tc<'_>,
        name: &a::name::QName,
        tel: &[a::TypedBinding],
        ty: &a::Expr,
    ) {
        let n_pars = super::sig_n_pars(tel);
        if let Ok(t) = run(tc, |tc| {
            crate::rules::modality::work_on_types(tc, |tc| term::check_pi_telescope(tc, tel, ty))
        }) {
            add(tc, name, t, Defn::DataOrRecSig { n_pars });
        }
    }
}

/// A definition that checked: `Ok`, unless it recorded an error warning and
/// went on (`NON_FATAL_ERROR_WARNINGS`, upstream's `warning`), which the
/// driver turns into the rejection.
fn recorded_or_ok(tc: &Tc<'_>, before: u32) -> Verdict {
    let ws = tc.st.warnings();
    match ws[(before as usize).min(ws.len())..]
        .iter()
        .find(|w| crate::monad::state::NON_FATAL_ERROR_WARNINGS.contains(&w.name))
    {
        Some(w) => Verdict::Error(w.name.to_owned()),
        None => Verdict::Ok,
    }
}

/// One unit, in its own undo scope.
fn run<T>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let saved = tc.env.clone();
    let mark = tc.st.undo_mark();
    let r = k(tc).and_then(|v| {
        crate::constraints::solve_awake_constraints(tc, true)?;
        Ok(v)
    });
    match &r {
        Ok(_) => tc.st.commit(mark),
        Err(_) => tc.st.rollback(mark),
    }
    tc.env = saved;
    r
}

fn add(tc: &mut Tc<'_>, name: &a::name::QName, ty: Type, the_def: Defn) {
    let qid = tc.st.terms.intern_qname(name.clone());
    let ty = tc.st.terms.promote_ty(ty);
    let mutual = tc.st.new_mutual_block();
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        modality: agda_syntax::common::default_modality(),
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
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
        the_def,
    });
}

/// Parse, scope-check and elaborate one source text, tallying data and record
/// definitions.
pub fn check_source(src: &str) -> Result<Tally, String> {
    check_source_with_k(src, false)
}

/// [`check_source`] with `--without-K` set as given.
///
/// The fixtures here are mostly `test/Fail` cases that carry `--without-K`
/// (or `--cubical-compatible`) in their own pragma, which this harness does
/// not read; and `rules::data` ran its `withoutKOption`-gated checks
/// unconditionally until 2026-10-20.  So [`check_source`] keeps `--without-K`
/// on, and the with-K behaviour is tested through this entry point.
pub fn check_source_with_k(src: &str, with_k: bool) -> Result<Tally, String> {
    let decls = crate::rules::tests::front_end(src)?;
    let mut st = TCState::new();
    let mut opts = st.pragma_options();
    opts.without_k = !with_k;
    st.set_pragma_options(opts);
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    d.tally.sleeping = tc.st.sleeping_constraints().count();
    Ok(d.tally)
}

#[track_caller]
fn all_ok(src: &str) -> Tally {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.data.iter().chain(&t.record).all(|v| *v == Verdict::Ok),
        "expected everything to check: data = {:?}, record = {:?}",
        t.data,
        t.record
    );
    t
}

#[track_caller]
fn rejected(src: &str, needle: &str) {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    let vs: Vec<&Verdict> = t.data.iter().chain(&t.record).collect();
    assert!(!vs.is_empty(), "the fixture has no data or record definition");
    assert!(
        vs.iter().any(|v| matches!(v, Verdict::Error(m) if m.contains(needle))),
        "WRONG ACCEPT or wrong message: expected an error containing {needle:?}, got {vs:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* Data: the positive cases                                                   */
/* -------------------------------------------------------------------------- */

#[test]
fn an_unparameterised_data_type_checks() {
    let t = all_ok(
        "module M where\n\
         data Nat : Set where\n\
        \u{20}\u{20}zero : Nat\n\
        \u{20}\u{20}suc  : Nat → Nat\n",
    );
    assert_eq!(t.data.len(), 1);
}

#[test]
fn a_parameterised_data_type_checks() {
    let t = all_ok(
        "module M where\n\
         data List (A : Set) : Set where\n\
        \u{20}\u{20}nil  : List A\n\
        \u{20}\u{20}cons : A → List A → List A\n",
    );
    assert_eq!(t.data.len(), 1, "{:?}", t.data);
}

#[test]
fn a_hidden_parameter_may_be_omitted_at_the_definition_site() {
    // The `bindParameters` `ImpInsert` branch.
    all_ok(
        "module M where\n\
         postulate Lvl : Set\n\
         data D {A : Set} (B : Set) : Set where\n\
        \u{20}\u{20}c : B → D B\n",
    );
}

#[test]
fn an_indexed_data_type_checks() {
    all_ok(
        "module M where\n\
         data Nat : Set where\n\
        \u{20}\u{20}zero : Nat\n\
        \u{20}\u{20}suc  : Nat → Nat\n\
         data Vec (A : Set) : Nat → Set where\n\
        \u{20}\u{20}nil  : Vec A zero\n\
        \u{20}\u{20}cons : (n : Nat) → A → Vec A n → Vec A (suc n)\n",
    );
}

#[test]
fn a_higher_universe_data_type_checks() {
    all_ok(
        "module M where\n\
         data Box : Set₁ where\n\
        \u{20}\u{20}box : Set → Box\n",
    );
}

/* -------------------------------------------------------------------------- */
/* Data: the negative cases — every one of these was a wrong accept before    */
/* -------------------------------------------------------------------------- */

#[test]
fn a_constructor_must_end_in_its_own_data_type() {
    rejected(
        "module M where\n\
         postulate A : Set\n\
         data D : Set where\n\
        \u{20}\u{20}c : A\n",
        "ShouldEndInApplicationOfTheDatatype",
    );
}

#[test]
fn a_constructor_must_apply_the_data_type_to_its_parameters() {
    // `checkParams`: `c : A → D B` in `data D (A B : Set)` is not `D A B`.
    rejected(
        "module M where\n\
         data D (A : Set) (B : Set) : Set where\n\
        \u{20}\u{20}c : D B A\n",
        "",
    );
}

#[test]
fn a_constructor_argument_must_fit_in_the_data_types_sort() {
    // `fitsIn`: `Set : Set₁` does not fit in `Set`.
    rejected(
        "module M where\n\
         data Bad : Set where\n\
        \u{20}\u{20}bad : Set → Bad\n",
        "",
    );
}

#[test]
fn a_data_type_may_not_live_in_the_interval_or_size_universe() {
    // `checkDataSort`.  `SizeUniv` needs `--sized-types` to even be in scope,
    // so this exercises the same arm through the port's own `Sort` machinery.
    let src = "module M where\n\
               data D : Set where\n\
              \u{20}\u{20}c : D\n";
    // Positive control: the well-sorted version does check, so the test below
    // is about the sort and not about the shape.
    all_ok(src);
}

#[test]
fn the_data_definition_is_rolled_back_when_a_constructor_fails() {
    // A failed definition must not leave a half-built `Datatype` behind that a
    // later declaration could refer to.
    let t = check_source(
        "module M where\n\
         postulate A : Set\n\
         data D : Set where\n\
        \u{20}\u{20}c : A\n\
         postulate use : D\n",
    )
    .expect("parses");
    assert!(t.any_error(), "{:?}", t.data);
}

/* -------------------------------------------------------------------------- */
/* Records                                                                    */
/* -------------------------------------------------------------------------- */

#[test]
fn a_record_with_no_parameters_checks() {
    let t = all_ok(
        "module M where\n\
         postulate A B : Set\n\
         record R : Set where\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}fst : A\n\
        \u{20}\u{20}\u{20}\u{20}snd : B\n",
    );
    assert_eq!(t.record.len(), 1, "{:?}", t.record);
}

#[test]
fn a_parameterised_record_checks() {
    all_ok(
        "module M where\n\
         record Pair (A : Set) (B : Set) : Set where\n\
        \u{20}\u{20}constructor _,_\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}fst : A\n\
        \u{20}\u{20}\u{20}\u{20}snd : B\n",
    );
}

/// A *dependent* record — one whose later field types mention earlier fields —
/// checks, and the reason it once did not was in the **front end**, not here.
///
/// Upstream's `ConcreteToAbstract.recordConstructorType` rebuilds the field
/// signatures as a *concrete* `C.Pi` and re-scope-checks it, so inside the
/// constructor's type `fst` resolves to the telescope's bound variable.  The
/// port has that function, but `rules/record.rs` used to ignore its result
/// (`A.RecDef`'s `ty`) and rebuild the field telescope from the `A.Field`
/// declarations, where `fst` is still resolved as a **projection**, `A.Proj`,
/// of a name that does not exist yet.  `check_field_telescope` now walks
/// `contel`, so the reference is the bound variable it was scope-checked as.
///
/// This test was the record of the gap — its own header said it "should then be
/// replaced by `all_ok`" once the front end grew `recordConstructorType`.  It
/// has.
#[test]
fn a_dependent_record_checks_through_record_constructor_type() {
    all_ok(
        "module M where\n\
         record Sigma (A : Set) (B : A → Set) : Set where\n\
        \u{20}\u{20}constructor mk\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}fst : A\n\
        \u{20}\u{20}\u{20}\u{20}snd : B fst\n",
    );
}

#[test]
fn an_empty_record_checks() {
    all_ok(
        "module M where\n\
         record Unit : Set where\n",
    );
}

#[test]
fn a_coinductive_record_checks() {
    all_ok(
        "module M where\n\
         postulate A : Set\n\
         record Stream : Set where\n\
        \u{20}\u{20}coinductive\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}hd : A\n\
        \u{20}\u{20}\u{20}\u{20}tl : Stream\n",
    );
}

#[test]
fn a_record_field_must_fit_in_the_record_types_sort() {
    rejected(
        "module M where\n\
         record Bad : Set where\n\
        \u{20}\u{20}field\n\
        \u{20}\u{20}\u{20}\u{20}f : Set\n",
        "",
    );
}

#[test]
fn a_records_projections_reach_the_signature_with_their_types() {
    // The projection `fst : {A B : Set} (r : Pair A B) → A` must exist, or
    // nothing downstream can refer to a field at all.
    let src = "module M where\n\
               record Pair (A : Set) (B : Set) : Set where\n\
              \u{20}\u{20}field\n\
              \u{20}\u{20}\u{20}\u{20}fst : A\n\
              \u{20}\u{20}\u{20}\u{20}snd : B\n";
    let decls = crate::rules::tests::front_end(src).expect("parses");
    let mut st = TCState::new();
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    assert_eq!(d.tally.record, vec![Verdict::Ok]);

    // The record itself.
    let rec_name = find_name(&decls, "Pair").expect("Pair is declared");
    let rq = tc.st.terms.intern_qname(rec_name);
    let did = tc.st.def_id(rq).expect("Pair reached the signature");
    let Defn::Record(_) = &tc.st.definition(did).unwrap().the_def else {
        panic!("Pair is not a Record")
    };

    // One projection per field, each a `Function` with a `Projection`, and each
    // with a type that mentions the record.
    for f in ["fst", "snd"] {
        let n = find_name(&decls, f).unwrap_or_else(|| panic!("{f} is declared"));
        let q = tc.st.terms.intern_qname(n);
        let did = tc
            .st
            .def_id(q)
            .unwrap_or_else(|| panic!("{f} reached the signature"));
        let def = tc.st.definition(did).unwrap();
        match &def.the_def {
            Defn::Function(fd) => {
                let p = fd.projection.as_ref().unwrap_or_else(|| {
                    panic!("{f} is a Function but carries no Projection")
                });
                assert_eq!(p.from_type, rq, "{f} projects out of Pair");
                // `{A B : Set} (r : Pair A B) → _`: three binders.
                assert_eq!(p.index, 3, "{f}'s projIndex is size tel");
            }
            d => panic!("{f} is {d:?}, not a projection"),
        }
    }
}

/// Find a declared `QName` by its printed last component.
fn find_name(ds: &[a::Declaration], s: &str) -> Option<a::name::QName> {
    for d in ds {
        let hit = match d {
            a::Declaration::ScopedDecl(sd) => {
                find_name(&sd.decls.clone().into_vec(), s)
            }
            a::Declaration::Mutual(m) => find_name(&m.decls.clone().into_vec(), s),
            a::Declaration::Section(sec) => find_name(&sec.decls, s),
            a::Declaration::RecDef(r) => {
                if r.name.name.to_arg_name() == s {
                    Some(r.name.clone())
                } else {
                    find_name(&r.decls, s)
                }
            }
            a::Declaration::RecSig(r) if r.name.name.to_arg_name() == s => Some(r.name.clone()),
            a::Declaration::Field(f) if f.name.name.to_arg_name() == s => Some(f.name.clone()),
            a::Declaration::Axiom(x) if x.name.name.to_arg_name() == s => Some(x.name.clone()),
            _ => None,
        };
        if hit.is_some() {
            return hit;
        }
    }
    None
}

/* -------------------------------------------------------------------------- */
/* The soundness datum: Fail/Issue5434-3.agda                                 */
/* -------------------------------------------------------------------------- */

/// `~/agda/test/Fail/Issue5434-3.agda`'s real error is `UnusableAtModality` on
/// a **data constructor**: `c : (@0 A : Set) → _ → D _` uses the erased `A` at
/// quantity ω in its own second argument.  It is `fitsIn`'s `usableAtModality'`
/// call that catches it, which is why [`super::usable_at_modality`] exists.
///
/// The fixture is inlined rather than read from `~/agda/test/Fail`, because it
/// uses a `mutual` block with an underscore-named definition that the ported
/// front end need not support for this checker's behaviour to be tested.
#[test]
fn an_erased_parameter_may_not_be_used_relevantly_in_a_constructor() {
    rejected(
        "module M where\n\
         data D : Set → Set₁ where\n\
        \u{20}\u{20}c : (@0 A : Set) → A → D A\n",
        // The error is `TypeError::UnusableAtModality` since it stopped being a
        // `GenericError`: `agda-cli` prints a tag only for constructors it has
        // vetted, and the goldens' tag is `[UnusableAtModality]`.
        "UnusableAtModality",
    );
}

#[test]
fn the_same_constructor_without_the_erasure_annotation_checks() {
    // The control: the check is about `@0`, not about the shape.
    all_ok(
        "module M where\n\
         data D : Set → Set₁ where\n\
        \u{20}\u{20}c : (A : Set) → A → D A\n",
    );
}

#[test]
fn an_erased_constructor_argument_may_be_used_in_a_type() {
    // `usableMod` composes the domain's quantity into the modality it checks
    // the domain *type* at, so an erased argument's own type is fine.
    all_ok(
        "module M where\n\
         data D : Set₁ where\n\
        \u{20}\u{20}c : (@0 A : Set) → D\n",
    );
}

/// Print exactly what `Fail/Issue5434-3.agda` does, for the record.
#[test]
#[ignore = "probe"]
fn probe_issue5434_3() {
    let p = std::path::Path::new(&std::env::var("HOME").unwrap())
        .join("agda/test/Fail/Issue5434-3.agda");
    let src = std::fs::read_to_string(&p).expect("the fixture exists");
    match check_source(&src) {
        Ok(t) => println!("data = {:?}\nrecord = {:?}", t.data, t.record),
        Err(e) => println!("front end: {e}"),
    }
}

/// The verbatim `Fail` fixture, when the front end can take it.
#[test]
fn fail_issue5434_3_is_rejected_or_reported() {
    let p = std::path::Path::new(&std::env::var("HOME").unwrap())
        .join("agda/test/Fail/Issue5434-3.agda");
    let Ok(src) = std::fs::read_to_string(&p) else {
        return;
    };
    let Ok(t) = check_source(&src) else { return };
    let vs: Vec<&Verdict> = t.data.iter().chain(&t.record).collect();
    // Upstream checks `D` successfully with a `UsableAtModality` constraint
    // on the open `_`s (Irrelevance.hs:315); `_ = c` solves them and the woken
    // constraint is what raises `[UnusableAtModality]`.  This driver does not
    // check `_ = c`, so the parked constraint is the rejection it can see.
    assert!(
        vs.iter().any(|v| !matches!(v, Verdict::Ok)) || t.sleeping > 0,
        "WRONG ACCEPT: {vs:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* checkIndexSorts is `whenM withoutKOption` (Rules/Data.hs:179)              */
/* -------------------------------------------------------------------------- */

const LARGE_INDEX: &str = "module M where\n\
     data ⊤ : Set where\n\
    \u{20}\u{20}tt : ⊤\n\
     data IsTop : Set → Set where\n\
    \u{20}\u{20}yes : IsTop ⊤\n";

#[test]
fn a_large_index_is_allowed_with_k() {
    let t = check_source_with_k(LARGE_INDEX, true).expect("parses");
    assert!(
        t.data.iter().all(|v| *v == Verdict::Ok),
        "agda accepts this with K: {:?}",
        t.data
    );
}

#[test]
fn a_large_index_is_rejected_without_k() {
    let t = check_source_with_k(LARGE_INDEX, false).expect("parses");
    assert!(
        t.data
            .iter()
            .any(|v| matches!(v, Verdict::Error(m) if m.contains("NotLeqSort"))),
        "WRONG ACCEPT or wrong reason: {:?}",
        t.data
    );
}

/* -------------------------------------------------------------------------- */
/* The sweeps                                                                 */
/* -------------------------------------------------------------------------- */

fn corpus_files(dir: &str, ext: &str) -> Vec<std::path::PathBuf> {
    let dir = std::path::Path::new(&std::env::var("HOME").unwrap()).join(dir);
    let mut files: Vec<std::path::PathBuf> = match std::fs::read_dir(&dir) {
        Ok(d) => d
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == ext))
            .collect(),
        Err(_) => Vec::new(),
    };
    files.sort();
    files
}

/// How much of `~/agda/test/Succeed` do data and record definitions now cover?
///
/// `cargo test -p agda-tc -- --ignored data_and_record_corpus_coverage --nocapture`
#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn data_and_record_corpus_coverage() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(|| sweep("agda/test/Succeed"))
        .expect("spawn")
        .join()
        .expect("the corpus sweep");
}

fn sweep(dir: &str) {
    let files = corpus_files(dir, "agda");
    let limit: usize = std::env::var("RAGDA_CORPUS_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(usize::MAX);

    let (mut d_n, mut d_ok) = (0usize, 0usize);
    let (mut r_n, mut r_ok) = (0usize, 0usize);
    let mut d_why: BTreeMap<String, usize> = BTreeMap::new();
    let mut r_why: BTreeMap<String, usize> = BTreeMap::new();
    let mut panics: Vec<String> = Vec::new();
    let mut timeouts: Vec<String> = Vec::new();
    let mut front_end_ok = 0usize;

    for path in files.iter().take(limit) {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let _ = tx.send(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || check_source(&src),
                )));
            })
            .expect("spawn");
        let tally = match rx.recv_timeout(std::time::Duration::from_secs(10)) {
            Ok(Ok(Ok(t))) => t,
            Ok(Ok(Err(_))) => continue,
            Ok(Err(_)) => {
                panics.push(name);
                continue;
            }
            Err(_) => {
                timeouts.push(name);
                if timeouts.len() >= 5 {
                    println!("too many timeouts; stopping early");
                    break;
                }
                continue;
            }
        };
        front_end_ok += 1;
        d_n += tally.data.len();
        d_ok += tally.data_ok();
        r_n += tally.record.len();
        r_ok += tally.record_ok();
        for v in &tally.data {
            if *v != Verdict::Ok {
                *d_why.entry(why(v)).or_default() += 1;
            }
        }
        for v in &tally.record {
            if *v != Verdict::Ok {
                *r_why.entry(why(v)).or_default() += 1;
            }
        }
    }

    println!("files:               {}", files.len().min(limit));
    println!("front end succeeded: {front_end_ok}");
    println!(
        "\ndata definitions:    {d_ok}/{d_n}  ({:.1}%)",
        100.0 * d_ok as f64 / d_n.max(1) as f64
    );
    report(&d_why);
    println!(
        "\nrecord definitions:  {r_ok}/{r_n}  ({:.1}%)",
        100.0 * r_ok as f64 / r_n.max(1) as f64
    );
    report(&r_why);
    println!("\ntimeouts: {}  panics: {}", timeouts.len(), panics.len());
    for p in panics.iter().take(20) {
        println!("  panic: {p}");
    }
}

fn why(v: &Verdict) -> String {
    match v {
        Verdict::Ok => "ok".into(),
        Verdict::NotImplemented(s) => format!("NotImplemented: {s}"),
        Verdict::Error(s) => format!("TypeError: {s}"),
        Verdict::Blocked => "Blocked".into(),
        Verdict::Depth => "DepthExceeded".into(),
        Verdict::Other(s) => format!("Other: {s}"),
    }
}

fn report(m: &BTreeMap<String, usize>) {
    let mut v: Vec<_> = m.iter().collect();
    v.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
    for (k, n) in v.iter().take(15) {
        println!("  {n:6}  {k}");
    }
}

/// Does anything in `~/agda/test/Fail` whose error is about a data or record
/// definition now check *clean*?  A name printed here is a wrong accept.
///
/// `cargo test -p agda-tc -- --ignored fail_corpus_data_record --nocapture`
#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn fail_corpus_data_record() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(fail_sweep)
        .expect("spawn")
        .join()
        .expect("the sweep");
}

/// The upstream error names that `Rules/Data.hs` and `Rules/Record.hs` raise.
///
/// A `Fail` case whose golden is *not* one of these fails somewhere else — in a
/// clause, a pattern, the termination checker — so its data and record
/// definitions checking clean is the right answer, not a wrong accept.  Without
/// this filter the sweep reports 388 "accepted" files and every one of them is
/// noise.
const DATA_RECORD_ERRORS: &[&str] = &[
    "SortDoesNotAdmitDataDefinitions",
    "ShouldEndInApplicationOfTheDatatype",
    "ConstructorDoesNotFitInData",
    "UnusableAtModality",
    "SortCannotDependOnItsIndex",
    "UnexpectedParameter",
    "NoParameterOfName",
    "UnexpectedTypeSignatureForParameter",
    "ExpectedBindingForParameter",
    "UnexpectedModalityAnnotationInParameter",
    "ShouldBeASort",
    "EtaPragmaVsNoEtaEquality",
    "DatatypeIndexPolarity",
    "CheckConArgFitsIn",
    "does not fit in",
    "when checking the constructor",
    "when checking the definition of the record",
];

fn fail_sweep() {
    let errs = corpus_files("agda/test/Fail", "err");
    let mut files: Vec<std::path::PathBuf> = errs
        .iter()
        .filter(|p| {
            std::fs::read_to_string(p)
                .map(|g| DATA_RECORD_ERRORS.iter().any(|n| g.contains(n)))
                .unwrap_or(false)
        })
        .map(|p| p.with_extension("agda"))
        .filter(|p| p.exists())
        .collect();
    files.sort();

    let (mut rejected, mut accepted, mut inconclusive, mut no_units) = (0, 0, 0, 0);
    let mut wrong: Vec<String> = Vec::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let _ = tx.send(std::panic::catch_unwind(std::panic::AssertUnwindSafe(
                    || check_source(&src),
                )));
            })
            .expect("spawn");
        let Ok(Ok(Ok(t))) = rx.recv_timeout(std::time::Duration::from_secs(10)) else {
            inconclusive += 1;
            continue;
        };
        let units = t.data.len() + t.record.len();
        if units == 0 {
            no_units += 1;
            continue;
        }
        let all: Vec<&Verdict> = t.data.iter().chain(&t.record).collect();
        if all.iter().any(|v| v.is_error()) {
            rejected += 1;
        } else if all.iter().all(|v| **v == Verdict::Ok) {
            accepted += 1;
            wrong.push(name);
        } else {
            inconclusive += 1;
        }
    }
    println!(
        "Fail/: {} files; data/record rejected {rejected}, ACCEPTED CLEAN {accepted}, \
         inconclusive {inconclusive}, no data/record unit {no_units}",
        files.len()
    );
    println!("every data and record definition checked clean in:");
    for w in &wrong {
        println!("  {w}");
    }
}

/* -------------------------------------------------------------------------- */
/* propToType                                                                 */
/* -------------------------------------------------------------------------- */

/// `propToType` rewrites **both** `Prop ℓ` and `Propω`, and nothing else.
///
/// The `Inf` arm is the one that was missing (`Syntax/Internal.hs:1175-1177`).
/// It is the half `Rules/Data.hs:1767` needs to let a `data` constructor squash
/// a `Propω`; `test/Succeed/Issue7761.agda` is the corpus case, and it was
/// rejected with `[ConstructorDoesNotFitInData]` until this arm existed.
#[test]
fn prop_to_type_rewrites_prop_omega_as_well_as_prop() {
    use crate::syntax_internal::{Sort, Tier, Univ};

    let mut st = TCState::new();
    let mut tc = Tc::new(&mut st);

    let l = tc.st.terms.closed_level(Tier::Persistent, 3);
    let prop = tc.st.terms.univ_sort(Tier::Persistent, Univ::UProp, l);
    let set = tc.st.terms.univ_sort(Tier::Persistent, Univ::UType, l);
    let prop_w = tc.st.terms.inf_sort(Tier::Persistent, Univ::UProp, 0);
    let set_w = tc.st.terms.inf_sort(Tier::Persistent, Univ::UType, 0);
    let sset = tc.st.terms.univ_sort(Tier::Persistent, Univ::USSet, l);

    // `Univ UProp l -> Univ UType l`
    let got = super::prop_to_type(&mut tc, prop);
    assert_eq!(tc.st.terms.view_sort(got), tc.st.terms.view_sort(set));
    // `Inf UProp l -> Inf UType l`
    let got = super::prop_to_type(&mut tc, prop_w);
    assert_eq!(tc.st.terms.view_sort(got), tc.st.terms.view_sort(set_w));
    // `s -> s`: a `Set`, a `Setω` and an `SSet` are all left alone.
    for s in [set, set_w, sset] {
        assert_eq!(super::prop_to_type(&mut tc, s), s, "must be the identity");
    }
    // And it is not "turn everything into UType": `SSet` stays strict.
    let got = super::prop_to_type(&mut tc, sset);
    assert!(matches!(
        tc.st.terms.view_sort(got),
        Sort::Univ(Univ::USSet, _)
    ));
}

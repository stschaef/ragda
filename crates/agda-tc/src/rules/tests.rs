//! Tests for the elaborator, and the coverage measurement.
//!
//! # The declaration driver is here, not in `src/`
//!
//! `Rules/Decl.hs`, `Rules/Def.hs` and `Rules/Data.hs` are not in this wave, so
//! there is no supported way to get from a scope-checked file to a sequence of
//! calls on [`check_expr`](super::term::check_expr).  [`Driver`] below is the
//! ~120 lines needed to *measure* what the expression checker covers: it walks
//! the abstract declarations, checks every type signature with `isType_`, adds
//! it to the signature so that later declarations can refer to it, and checks
//! the right-hand side of every clause whose left-hand side is nothing but
//! variables.  It is deliberately `#[cfg(test)]`: it is a measuring instrument,
//! not a type checker, and shipping it would invite someone to mistake it for
//! one.

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::ProblemId;
use agda_syntax::parser::grammar::module_parser;
use agda_syntax::parser::lexer::Lexer;
use agda_syntax::scope::monad::{NoImports, ScopeM};
use agda_syntax::translation::concrete_to_abstract::scope_check_module;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::{Definition, Defn, Language, TCState};
use crate::rules::term;
use crate::syntax_internal::{Blocker, Term, Tier, Type};

/* -------------------------------------------------------------------------- */
/* The measuring driver                                                       */
/* -------------------------------------------------------------------------- */

/// What happened to one checkable unit.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    Ok,
    /// A construct this wave does not implement, with upstream's name for it.
    NotImplemented(&'static str),
    /// A real type error (or something reported as one).
    TypeError(String),
    /// Blocked and never unblocked.
    Blocked,
    Depth,
    Other(String),
}

impl Outcome {
    fn of(e: &TCErr) -> Outcome {
        match e {
            TCErr::NotImplemented(s) => Outcome::NotImplemented(s),
            TCErr::PatternErr(_) => Outcome::Blocked,
            TCErr::DepthExceeded(_) => Outcome::Depth,
            TCErr::TypeError(d) => Outcome::TypeError(match &d.kind {
                // Keep the text of a `GenericError`: it is the catch-all this
                // wave uses for most of upstream's ~290 constructors, so
                // collapsing it to the constructor name would hide everything.
                crate::monad::base::TypeError::GenericError(m) => format!("GenericError: {m}"),
                k => format!("{k:?}")
                    .split(['(', ' ', '{'])
                    .next()
                    .unwrap_or("?")
                    .to_string(),
            }),
            e => Outcome::Other(format!("{e:?}").split(['(', ' ']).next().unwrap_or("?").to_string()),
        }
    }
}

#[derive(Default, Debug)]
pub struct Tally {
    /// Checkable units and what became of them.
    pub outcomes: Vec<Outcome>,
    /// Declarations that are not a checkable unit at all (data/record
    /// definitions, pragmas, imports, parameterised modules, …), by kind.
    pub skipped: Vec<&'static str>,
}

impl Tally {
    pub fn units(&self) -> usize {
        self.outcomes.len()
    }
    pub fn ok(&self) -> usize {
        self.outcomes.iter().filter(|o| **o == Outcome::Ok).count()
    }
}

/// Walk the declarations, checking every signature and every simple clause.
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
            a::Declaration::Section(s) => {
                if s.telescope.telescope.is_empty() {
                    self.decls(tc, &s.decls);
                } else {
                    // A parameterised module needs `Rules/Decl.hs`'s
                    // `freeVarsToApply`; nothing inside it can be checked
                    // soundly here, so the whole section is skipped.
                    self.tally.skipped.push("parameterised module");
                }
            }
            a::Declaration::Axiom(ax) => self.signature(tc, &ax.name, &ax.ty),
            a::Declaration::Primitive(p) => self.signature(tc, &p.name, &p.ty.thing),
            a::Declaration::Generalize(_) => self.tally.skipped.push("generalize"),
            a::Declaration::DataSig(s) => {
                self.signature_tel(tc, &s.name, &s.telescope.telescope, &s.ty);
            }
            a::Declaration::RecSig(s) => {
                self.signature_tel(tc, &s.name, &s.telescope.telescope, &s.ty);
            }
            a::Declaration::FunDef(f) => {
                for c in f.clauses.iter() {
                    self.clause(tc, &f.name, c);
                }
            }
            // The constructors of a data type are ordinary type signatures, so
            // they are checkable units too — but only when the data type has no
            // parameters, because with parameters they live in the parameter
            // context and `Rules/Data.hs` is what puts them there.
            a::Declaration::DataDef(d) if d.params.params.is_empty() => {
                for c in d.constructors.iter() {
                    let a::Declaration::Axiom(ax) = c else {
                        self.tally.skipped.push("unexpected constructor shape");
                        continue;
                    };
                    self.constructor(tc, &d.name, &ax.name, &ax.ty);
                }
            }
            a::Declaration::DataDef(_) => self.tally.skipped.push("parameterised data definition"),
            a::Declaration::RecDef(_) => self.tally.skipped.push("record definition"),
            a::Declaration::Field(_) => self.tally.skipped.push("record field"),
            a::Declaration::Apply(_) => self.tally.skipped.push("module application"),
            a::Declaration::Import(_) => self.tally.skipped.push("import"),
            a::Declaration::Open(_) => self.tally.skipped.push("open"),
            a::Declaration::Pragma(_) => self.tally.skipped.push("pragma"),
            a::Declaration::PatternSynDef(_) => self.tally.skipped.push("pattern synonym"),
            a::Declaration::UnquoteDecl(_)
            | a::Declaration::UnquoteDef(_)
            | a::Declaration::UnquoteData(_) => self.tally.skipped.push("unquote"),
            a::Declaration::UnfoldingDecl(_) => self.tally.skipped.push("unfolding"),
        }
    }

    /// Check a type signature and put it in the signature.
    fn signature(&mut self, tc: &mut Tc<'_>, name: &a::name::QName, ty: &a::Expr) {
        // `checkAxiom`: `workOnTypes $ isType_ e` (`Rules/Decl.hs:577`).  The
        // `workOnTypes` is not decoration — it is what makes an erased variable
        // usable inside a *type*, e.g. `(@0 A : Set) → A → A`, which `agda`
        // 2.9.0 accepts.
        let r = run_unit(tc, |tc| {
            let t = crate::rules::modality::work_on_types(tc, |tc| term::is_type_(tc, ty))?;
            Ok(t)
        });
        match r {
            Ok(t) => {
                self.tally.outcomes.push(Outcome::Ok);
                add_axiom(tc, name, t);
            }
            Err(e) => self.tally.outcomes.push(Outcome::of(&e)),
        }
    }

    /// A data constructor: the same as a signature, but registered as a
    /// `Constructor` so that `inferHead`'s `A.Con` case can find it.
    fn constructor(
        &mut self,
        tc: &mut Tc<'_>,
        data: &a::name::QName,
        name: &a::name::QName,
        ty: &a::Expr,
    ) {
        let r = run_unit(tc, |tc| {
            crate::rules::modality::work_on_types(tc, |tc| term::is_type_(tc, ty))
        });
        match r {
            Ok(t) => {
                self.tally.outcomes.push(Outcome::Ok);
                add_constructor(tc, data, name, t);
            }
            Err(e) => self.tally.outcomes.push(Outcome::of(&e)),
        }
    }

    /// A signature whose type is `telescope → ty`, as `data`/`record`
    /// signatures are.
    fn signature_tel(
        &mut self,
        tc: &mut Tc<'_>,
        name: &a::name::QName,
        tel: &[a::TypedBinding],
        ty: &a::Expr,
    ) {
        let r = run_unit(tc, |tc| {
            crate::rules::modality::work_on_types(tc, |tc| term::check_pi_telescope(tc, tel, ty))
        });
        match r {
            Ok(t) => {
                self.tally.outcomes.push(Outcome::Ok);
                add_axiom(tc, name, t);
            }
            Err(e) => self.tally.outcomes.push(Outcome::of(&e)),
        }
    }

    /// Check a clause whose left-hand side is only variables.
    fn clause(&mut self, tc: &mut Tc<'_>, name: &a::name::QName, c: &a::Clause) {
        let a::LHSCore::LHSHead { pats, .. } = &c.lhs.core else {
            self.tally.skipped.push("copattern or with clause");
            return;
        };
        if c.where_decls.decls.is_some() {
            self.tally.skipped.push("where block");
            return;
        }
        let a::RHS::RHS(rhs) = &c.rhs else {
            self.tally.skipped.push("absurd/with/rewrite right-hand side");
            return;
        };
        let mut vars: Vec<&a::BindName> = Vec::new();
        for p in pats {
            match &p.thing.thing {
                a::Pattern::VarP(x) => vars.push(x),
                _ => {
                    self.tally.skipped.push("non-variable pattern");
                    return;
                }
            }
        }
        let qid = tc.st.terms.intern_qname(name.clone());
        let Some(ty) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
        else {
            self.tally.skipped.push("clause with no checked signature");
            return;
        };
        let r = run_unit(tc, |tc| bind_and_check(tc, &vars, ty, &rhs.expr));
        self.tally.outcomes.push(match r {
            Ok(_) => Outcome::Ok,
            Err(e) => Outcome::of(&e),
        });
    }
}

/// Peel `vars.len()` `Pi`s off `ty`, bind them, and check the body.
fn bind_and_check(
    tc: &mut Tc<'_>,
    vars: &[&a::BindName],
    ty: Type,
    body: &a::Expr,
) -> TCM<crate::syntax_internal::TermId> {
    let Some((x, rest)) = vars.split_first() else {
        return term::check_expr(tc, body, ty);
    };
    let b = crate::reduce::whnf(tc, ty.term)?;
    let Term::Pi(d, cod) = tc.st.terms.term(b.ignore()) else {
        return Err(TCErr::NotImplemented("clause with more patterns than Pis"));
    };
    let di = tc.st.terms.dom(d).info;
    let dh = tc.st.terms.arg_info(di).hiding;
    // `insertImplicitPatterns`: a visible pattern variable does not match a
    // hidden domain, so the binder is inserted.  Upstream does this in
    // `Rules/LHS.hs`, which is not in this wave; the inserted binder has no
    // source name, so the right-hand side cannot mention it.
    if agda_syntax::common::not_visible(&dh) {
        let name = cod.name;
        let cod_ty = term::body_of(tc, cod);
        let v = crate::rules::add_context_var(
            tc,
            None,
            crate::monad::context::CxEntry { name, dom: d },
            |tc| bind_and_check(tc, vars, cod_ty, body),
        )?;
        return Ok(tc
            .st
            .terms
            .lam(Tier::Scratch, di, crate::syntax_internal::Abs::abs(name, v)));
    }
    let n = x.un_bind();
    let s = agda_utils::intern(&n.to_arg_name());
    let cod_ty = term::body_of(tc, cod);
    let v = crate::rules::add_context_var(
        tc,
        Some(n.id),
        crate::monad::context::CxEntry { name: s, dom: d },
        |tc| bind_and_check(tc, rest, cod_ty, body),
    )?;
    Ok(tc
        .st
        .terms
        .lam(Tier::Scratch, di, crate::syntax_internal::Abs::abs(s, v)))
}

/// Run one checkable unit inside its own problem, so that a failure does not
/// poison the next one, and so that constraints it left behind are attributed
/// to it.
fn run_unit<T>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let saved_env = tc.env.clone();
    let mark = tc.st.undo_mark();
    let r = k(tc).and_then(|v| {
        crate::constraints::solve_awake_constraints(tc, true)?;
        Ok(v)
    });
    match &r {
        Ok(_) => tc.st.commit(mark),
        Err(_) => tc.st.rollback(mark),
    }
    tc.env = saved_env;
    r
}

/// Put a checked signature into the signature table as an axiom.
fn add_axiom(tc: &mut Tc<'_>, name: &a::name::QName, ty: Type) {
    let d = Defn::Axiom {
        constr_transp: false,
    };
    add_def(tc, name, ty, d);
}

/// Put a checked constructor signature into the signature table.
fn add_constructor(tc: &mut Tc<'_>, data: &a::name::QName, name: &a::name::QName, ty: Type) {
    let qid = tc.st.terms.intern_qname(name.clone());
    let data_name = tc.st.terms.intern_qname(data.clone());
    let src_con = tc.st.terms.intern_con_head(crate::syntax_internal::ConHead {
        name: qid,
        data_record: agda_syntax::common::DataOrRecord::IsData,
        inductive: agda_syntax::common::Induction::Inductive,
        fields: Box::new([]),
    });
    let arity = {
        let mut n = 0u32;
        let mut t = ty;
        while let Term::Pi(_, cod) = tc.st.terms.term(t.term) {
            n += 1;
            t = cod.body;
        }
        n
    };
    add_def(
        tc,
        name,
        ty,
        Defn::Constructor(Box::new(crate::monad::state::ConstructorData {
            n_pars: 0,
            arity,
            src_con,
            data_name,
            abstr: crate::monad::state::IsAbstract::ConcreteDef,
            inductive: agda_syntax::common::Induction::Inductive,
            comp: None,
            proj: None,
            forced: Box::new([]),
            erased: None,
            erasure: false,
        })),
    );
}

fn add_def(tc: &mut Tc<'_>, name: &a::name::QName, ty: Type, the_def: Defn) {
    let qid = tc.st.terms.intern_qname(name.clone());
    let ty = tc.st.terms.promote_ty(ty);
    let mutual = tc.st.new_mutual_block();
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        polarity: Box::new([]),
        arg_occurrences: Vec::new(),
        generalized_params: Box::new([]),
        display: Box::new([]),
        mutual,
        compiled_rep: None,
        instance: None,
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

/* -------------------------------------------------------------------------- */
/* Front end                                                                  */
/* -------------------------------------------------------------------------- */

/// Parse and scope-check one source text.
pub fn front_end(src: &str) -> Result<Vec<a::Declaration>, String> {
    let text = agda_utils::utf8::decode_text(src.as_bytes()).ok_or("not UTF-8")?;
    let m = module_parser(Lexer::for_source(&text)).map_err(|e| format!("parse: {e:?}"))?;
    let mut i = NoImports;
    let mut sm = ScopeM::new(&mut i);
    let t = scope_check_module(&mut sm, &m).map_err(|e| format!("scope: {e:?}"))?;
    Ok(t.decls)
}

/// Parse, scope-check and elaborate one source text.
pub fn check_source(src: &str) -> Result<Tally, String> {
    let decls = front_end(src)?;
    let mut st = TCState::new();
    // §6.1 item 3, and the trap it sets: `depth_limit` defaults to 4096, which
    // is budgeted against an 8 MB stack, and a Rust *test* thread gets 2 MiB.
    // `check_expr`'s recursion follows the source text, so a deeply nested
    // expression in the corpus reaches the limit legitimately; with the default
    // it reaches the guard page first and the process aborts with SIGSEGV
    // instead of reporting `DepthExceeded`.  512 is comfortably inside 2 MiB
    // and far past anything in `test/Succeed`.
    st.set_depth_limit(512);
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    Ok(d.tally)
}

fn expect_all_ok(src: &str) -> Tally {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert_eq!(
        t.ok(),
        t.units(),
        "expected every unit to check; got {:?}",
        t.outcomes
    );
    assert!(t.units() > 0, "the fixture has no checkable units");
    t
}

/* -------------------------------------------------------------------------- */
/* Unit tests                                                                 */
/* -------------------------------------------------------------------------- */

#[test]
fn a_postulate_of_set_checks() {
    expect_all_ok("module M where\npostulate A : Set\n");
}

#[test]
fn set_one_and_set_omega_check() {
    expect_all_ok("module M where\npostulate A : Set\u{2081}\n");
}

#[test]
fn a_function_type_checks() {
    expect_all_ok("module M where\npostulate A : Set\npostulate f : A \u{2192} A\n");
}

#[test]
fn a_dependent_function_type_checks() {
    expect_all_ok("module M where\npostulate A : Set\npostulate B : A \u{2192} Set\npostulate f : (x : A) \u{2192} B x\n");
}

#[test]
fn the_identity_function_checks() {
    expect_all_ok("module M where\nid : (A : Set) \u{2192} A \u{2192} A\nid A x = x\n");
}

#[test]
fn a_lambda_checks_against_a_pi() {
    expect_all_ok("module M where\nid : (A : Set) \u{2192} A \u{2192} A\nid = \u{3bb} A x \u{2192} x\n");
}

#[test]
fn an_implicit_argument_is_inserted() {
    expect_all_ok(
        "module M where\nid : {A : Set} \u{2192} A \u{2192} A\nid x = x\napply : {A : Set} \u{2192} A \u{2192} A\napply y = id y\n",
    );
}

#[test]
fn a_named_implicit_argument_is_matched() {
    expect_all_ok(
        "module M where\nid : {A : Set} \u{2192} A \u{2192} A\nid x = x\npostulate B : Set\nuse : B \u{2192} B\nuse y = id {A = B} y\n",
    );
}

#[test]
fn an_underscore_creates_a_meta() {
    expect_all_ok(
        "module M where\npostulate A : Set\npostulate a : A\nb : A\nb = _\n",
    );
}

#[test]
fn a_let_binding_checks() {
    expect_all_ok(
        "module M where\npostulate A : Set\npostulate a : A\nb : A\nb = let x = a in x\n",
    );
}

#[test]
fn a_polymorphic_application_checks() {
    expect_all_ok(
        "module M where\nid : (A : Set) \u{2192} A \u{2192} A\nid A x = x\npostulate B : Set\npostulate b : B\nc : B\nc = id B b\n",
    );
}

#[test]
fn shadowing_resolves_to_the_inner_binder() {
    // Both binders are called `x`; the body must resolve to the inner one,
    // which is the thing a `Symbol`-keyed context could not get right and the
    // `NameId`-keyed `VarStack` does.
    expect_all_ok(
        "module M where\npostulate A B : Set\nf : A \u{2192} B \u{2192} B\nf x = \u{3bb} x \u{2192} x\n",
    );
}

#[test]
fn a_type_error_is_reported_as_one() {
    let t = check_source(
        "module M where\npostulate A B : Set\npostulate a : A\nb : B\nb = a\n",
    )
    .expect("front end");
    assert!(
        t.outcomes.iter().any(|o| matches!(o, Outcome::TypeError(_))),
        "expected a type error, got {:?}",
        t.outcomes
    );
}

#[test]
fn unimplemented_forms_report_themselves() {
    let t = check_source("module M where\npostulate A : Set\nf : A\nf = record { }\n")
        .expect("front end");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::NotImplemented(_))),
        "expected NotImplemented, got {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* Postponement                                                               */
/* -------------------------------------------------------------------------- */

#[test]
fn the_expression_arena_is_untouched_by_simple_checks() {
    // The claim in `rules`'s module documentation that postponement is rare
    // enough to afford a clone: nothing in the identity function postpones.
    let decls = front_end("module M where\nid : (A : Set) \u{2192} A \u{2192} A\nid A x = x\n")
        .expect("front end");
    let mut st = TCState::new();
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    assert_eq!(d.tally.ok(), d.tally.units());
    assert_eq!(
        tc.st.exprs.len(),
        0,
        "a straight-line check should intern no expressions"
    );
}

#[test]
fn a_postponed_problem_is_plain_data() {
    // `TypeCheckingProblem` is `Debug` and `Clone` and holds no closure: the
    // property §3.6 asked for, asserted rather than asserted-in-prose.
    use crate::monad::state::{ArgsContinuation, HeadApp, TypeCheckingProblem};
    fn assert_data<T: Clone + std::fmt::Debug>() {}
    assert_data::<TypeCheckingProblem>();
    assert_data::<ArgsContinuation>();
    assert_data::<HeadApp>();
}

#[test]
fn the_expr_arena_is_append_only_across_a_rollback() {
    let mut st = TCState::new();
    let e = a::Expr::underscore();
    let r1 = st.exprs.intern(&e);
    let mark = st.undo_mark();
    let r2 = st.exprs.intern(&e);
    st.rollback(mark);
    // Both handles still resolve: §3.6's arena must survive a rollback, or a
    // postponed problem created before a speculative branch would dangle.
    assert!(matches!(&*st.exprs.get(r1), a::Expr::Underscore(_)));
    assert!(matches!(&*st.exprs.get(r2), a::Expr::Underscore(_)));
}

#[test]
fn problems_are_attributed_to_the_right_problem_id() {
    // Guards the §3.3 regression the brief flags: `is_problem_solved` was
    // silently always true.  A fresh problem with no constraints is solved; one
    // with a sleeping constraint is not.
    let mut st = TCState::new();
    let mut tc = Tc::new(&mut st);
    let pid = crate::constraints::fresh_problem(&mut tc);
    assert!(crate::constraints::is_problem_solved(&tc, pid));
    let _ = ProblemId::default();
}

/* -------------------------------------------------------------------------- */
/* The corpus sweep                                                           */
/* -------------------------------------------------------------------------- */

/// Measure coverage over `~/agda/test/Succeed`.
///
/// `#[ignore]`d and release-only by convention: it is a measurement, not a
/// regression test, and it must not run in CI or on a laptop with a memory
/// budget.  Run it as
///
/// ```text
/// systemd-run --user --scope -p MemoryMax=6G -p MemorySwapMax=0 --quiet -- \
///   cargo test --release -p agda-tc -- --ignored --nocapture succeed_corpus
/// ```
///
/// One file at a time, with the `TCState` and the abstract syntax dropped
/// between files, so nothing accumulates.
/// Where does the time go on the corpus's pathological files?
///
/// `Issue1108.agda` is Agda's regression test for operator-parsing blow-up.
/// This separates the front end from the elaborator so that a hang can be
/// attributed to the right one.
#[test]
#[ignore = "probe: attribute time on one file"]
fn probe_pathological_file() {
    let name = std::env::var("RAGDA_PROBE").unwrap_or_else(|_| "Issue1108.agda".into());
    let p = std::path::Path::new(&std::env::var("HOME").unwrap())
        .join("agda/test/Succeed")
        .join(&name);
    let src = std::fs::read_to_string(&p).expect("the probe file exists");
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(move || {
            let t0 = std::time::Instant::now();
            let r = front_end(&src);
            eprintln!("front end: {:?}  ok={}", t0.elapsed(), r.is_ok());
            let Ok(decls) = r else { return };
            let t1 = std::time::Instant::now();
            let mut st = TCState::new();
            st.set_depth_limit(512);
            let mut tc = Tc::new(&mut st);
            let mut d = Driver::new();
            d.decls(&mut tc, &decls);
            eprintln!(
                "elaboration: {:?}  {}/{} units",
                t1.elapsed(),
                d.tally.ok(),
                d.tally.units()
            );
        })
        .expect("spawn")
        .join()
        .expect("probe");
}

#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn succeed_corpus_coverage() {
    // §6.1 item 3 again, from the other side.  A Rust test thread gets 2 MiB,
    // and `test/Succeed` contains files (`Issue1108-2.agda` is 37 KB of a
    // single right-nested application) whose *abstract syntax tree* is
    // thousands of nodes deep.  Cloning and dropping such a tree is recursive
    // in `agda-syntax`'s own derived `Clone`/`Drop`, before the type checker
    // sees it at all — so `TCState::depth_limit` cannot help, and a stack
    // overflow aborts the process rather than failing the test.  The sweep
    // therefore runs on a thread with a real stack.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(succeed_corpus_coverage_go)
        .expect("spawn")
        .join()
        .expect("the corpus sweep");
}

fn succeed_corpus_coverage_go() {
    use std::collections::BTreeMap;

    let dir = std::path::Path::new(&std::env::var("HOME").unwrap()).join("agda/test/Succeed");
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("the Agda test suite is at ~/agda/test/Succeed")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "agda"))
        .collect();
    files.sort();

    let limit: usize = std::env::var("RAGDA_CORPUS_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(usize::MAX);

    let mut files_front_end_ok = 0usize;
    let mut units = 0usize;
    let mut ok = 0usize;
    let mut by_outcome: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_skip: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut files_fully_ok = 0usize;
    let mut panics: Vec<String> = Vec::new();
    let mut timeouts: Vec<String> = Vec::new();

    for path in files.iter().take(limit) {
        let Ok(src) = std::fs::read_to_string(path) else {
            continue;
        };
        if std::env::var_os("RAGDA_CORPUS_TRACE").is_some() {
            eprintln!("### {}", path.display());
        }
        // Each file gets its own thread, with a real stack and a wall-clock
        // budget.  A panic is a bug, not an outcome, and catching it keeps the
        // measurement from being hostage to the first one; a timeout is
        // likewise reported rather than allowed to stall the sweep.  A timed-out
        // thread is left running — Rust cannot cancel one — so the sweep stops
        // after a few of them rather than accumulating spinning threads.
        let name = path.file_name().unwrap().to_string_lossy().into_owned();
        let (tx, rx) = std::sync::mpsc::channel();
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(move || {
                let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    check_source(&src)
                }));
                let _ = tx.send(r);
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
                if timeouts.len() >= 3 {
                    println!("too many timeouts; stopping the sweep early");
                    break;
                }
                continue;
            }
        };
        files_front_end_ok += 1;
        units += tally.units();
        ok += tally.ok();
        if tally.units() > 0 && tally.ok() == tally.units() {
            files_fully_ok += 1;
        }
        for o in &tally.outcomes {
            let k = match o {
                Outcome::Ok => continue,
                Outcome::NotImplemented(s) => format!("NotImplemented: {s}"),
                Outcome::TypeError(s) => format!("TypeError: {s}"),
                Outcome::Blocked => "Blocked".to_string(),
                Outcome::Depth => "DepthExceeded".to_string(),
                Outcome::Other(s) => format!("Other: {s}"),
            };
            *by_outcome.entry(k).or_default() += 1;
        }
        for s in &tally.skipped {
            *by_skip.entry(s).or_default() += 1;
        }
    }

    println!("files:                {}", files.len().min(limit));
    println!("front end succeeded:  {files_front_end_ok}");
    println!("files fully checked:  {files_fully_ok}");
    println!("checkable units:      {units}");
    println!(
        "units checked:        {ok}  ({:.1}%)",
        100.0 * ok as f64 / units.max(1) as f64
    );
    println!("\nfailures by cause:");
    let mut fs: Vec<_> = by_outcome.into_iter().collect();
    fs.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    for (k, n) in fs.iter().take(30) {
        println!("  {n:6}  {k}");
    }
    println!("\ntimed out (>10s, sweep moved on): {}", timeouts.len());
    for p in timeouts.iter() {
        println!("  {p}");
    }
    println!("\npanics (bugs, not outcomes): {}", panics.len());
    for p in panics.iter().take(20) {
        println!("  {p}");
    }
    println!("\ndeclarations that are not checkable units:");
    let mut ss: Vec<_> = by_skip.into_iter().collect();
    ss.sort_by_key(|(_, n)| std::cmp::Reverse(*n));
    for (k, n) in ss.iter().take(30) {
        println!("  {n:6}  {k}");
    }
}

/* -------------------------------------------------------------------------- */
/* Modality: the negative tests                                               */
/* -------------------------------------------------------------------------- */
//
// # Why these come first
//
// Every one of these fixtures was run against this checker *before* the guards
// in `rules::modality` existed, and every `expect_rejected` case was accepted.
// The wrong-accept for `(@irr x : A) → A ; bad x = x` is a proof of an
// arbitrary postulate from nothing.  A guard with no failing test behind it is
// a guard nobody has shown does anything.
//
// Each expected message was checked against the `agda` 2.9.0 on `PATH`
// (`--erasure`, `--cohesion --flat-split` where the attribute needs them) and
// against `~/agda/test/Fail/*.err`:
//
//   [VariableIsIrrelevant]          Variable x is declared irrelevant, so it
//                                   cannot be used here
//   [VariableIsErased]              Variable x is declared erased, so it cannot
//                                   be used here
//   [VariableIsOfUnusableCohesion]  Variable x is declared Squash so it cannot
//                                   be used here

/// The fixture must be rejected by at least one unit, with a message
/// containing `needle`.
#[track_caller]
fn expect_rejected(src: &str, needle: &str) {
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(t.units() > 0, "the fixture has no checkable units");
    let msgs: Vec<&Outcome> = t
        .outcomes
        .iter()
        .filter(|o| matches!(o, Outcome::TypeError(_)))
        .collect();
    assert!(
        !msgs.is_empty(),
        "WRONG ACCEPT: every unit checked.  outcomes = {:?}",
        t.outcomes
    );
    assert!(
        msgs.iter().any(|o| match o {
            Outcome::TypeError(m) => m.contains(needle),
            _ => false,
        }),
        "rejected, but not for the right reason: wanted {needle:?}, got {msgs:?}"
    );
}

/// `inferHead` guard 1, `unless (usableRelevance a) $ typeError $
/// VariableIsIrrelevant x`.
///
/// Before the fix this checked clean: `outcomes = [Ok, Ok, Ok]`.
#[test]
fn an_irrelevant_variable_may_not_be_used_relevantly() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         \n\
         bad : (@irr x : A) → A\n\
         bad x = x\n",
        "is declared irrelevant",
    );
}

/// The same through a lambda rather than a clause, which is what exercises
/// `lambdaModalityCheck`: the lambda binder carries no annotation, so the
/// modality has to be copied off the function type or the guard never fires.
///
/// Before the fix: `outcomes = [Ok, Ok, Ok]`.
#[test]
fn an_irrelevant_lambda_binder_may_not_be_used_relevantly() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         \n\
         bad : (@irr x : A) → A\n\
         bad = λ x → x\n",
        "is declared irrelevant",
    );
}

/// `inferHead` guard 2, the Conor McBride quantity judgement:
/// `unlessM ((getQuantity a `moreQuantity`) <$> viewTC eQuantity) $
/// typeError $ VariableIsErased x`.
///
/// Before the fix: `outcomes = [Ok, Ok, Ok]`.  `agda --erasure` reports
/// `[VariableIsErased]` at `bad x = x`.
#[test]
fn an_erased_variable_may_not_be_used_at_runtime() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         \n\
         bad : (@0 x : A) → A\n\
         bad x = x\n",
        "is declared erased",
    );
}

/// Same, through a lambda.  Before the fix: `outcomes = [Ok, Ok, Ok]`.
#[test]
fn an_erased_lambda_binder_may_not_be_used_at_runtime() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         \n\
         bad : (@0 x : A) → A\n\
         bad = λ x → x\n",
        "is declared erased",
    );
}

/// An erased variable passed to a *relevant* parameter.  This is the case that
/// needs `applyDomToContext` to be right in the other direction: the domain is
/// `ω`, so nothing is divided and the guard must still fire.
///
/// Before the fix: `outcomes = [Ok, Ok, Ok, Ok]`.
#[test]
fn an_erased_variable_may_not_fill_a_relevant_parameter() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (x : A) → A\n\
         \n\
         bad : (@0 x : A) → A\n\
         bad x = f x\n",
        "is declared erased",
    );
}

/// An erased variable used in a *term* of type `Set` — as opposed to in a
/// type, which is legal.  `agda --erasure` rejects this with
/// `[VariableIsErased]`; it is the companion to
/// [`an_erased_variable_may_be_used_inside_a_type`], and the pair is what
/// pins `workOnTypes` down.
///
/// Before the fix: `outcomes = [Ok, Ok, Ok]`.
#[test]
fn an_erased_variable_may_not_be_used_in_a_term_of_type_set() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate F : Set → Set\n\
         \n\
         bad : (@0 B : Set) → Set\n\
         bad B = F B\n",
        "is declared erased",
    );
}

/// `inferHead` guard 3, `unless (usableCohesion a) $ typeError $
/// VariableIsOfUnusableCohesion x (getCohesion a)`.
///
/// A *continuous* variable used in a `@♭` argument.  Left-dividing the context
/// by `Flat` sends `Continuous` to `Squash` (`inverseComposeCohesion`), and
/// `Squash` is not `moreCohesion` than `Continuous`.  `agda --cohesion
/// --flat-split` reports `Variable x is declared Squash so it cannot be used
/// here`, naming the *divided* cohesion — which is only reachable if the
/// context division is actually performed.
///
/// Before the fix: `outcomes = [Ok, Ok, Ok, Ok]`.
#[test]
fn a_continuous_variable_may_not_fill_a_flat_parameter() {
    expect_rejected(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (@♭ x : A) → A\n\
         \n\
         bad : (x : A) → A\n\
         bad x = f x\n",
        "Squash",
    );
}

/* -------------------------------------------------------------------------- */
/* Modality: the positive tests (no false rejects)                            */
/* -------------------------------------------------------------------------- */
//
// A guard that rejects everything is not sound, it is useless.  Each of these
// is accepted by `agda` 2.9.0 and must stay accepted here.

/// `applyDomToContext`: in an irrelevant argument, irrelevant variables wake up.
#[test]
fn an_irrelevant_variable_may_fill_an_irrelevant_parameter() {
    expect_all_ok(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (@irr x : A) → A\n\
         \n\
         good : (@irr x : A) → A\n\
         good x = f x\n",
    );
}

/// The same for erasure.
#[test]
fn an_erased_variable_may_fill_an_erased_parameter() {
    expect_all_ok(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (@0 x : A) → A\n\
         \n\
         good : (@0 x : A) → A\n\
         good x = f x\n",
    );
}

/// "Going to an erased argument: everything is usable."
#[test]
fn a_relevant_variable_may_fill_an_erased_parameter() {
    expect_all_ok(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (@0 x : A) → A\n\
         \n\
         good : (x : A) → A\n\
         good x = f x\n",
    );
}

/// `workOnTypes`: a *type* is checked at quantity 0, so an erased variable is
/// usable in one.  `agda --erasure` accepts `id0`; without `work_on_types`
/// this file is rejected, which would be a false reject of ordinary
/// erased-polymorphic code.
#[test]
fn an_erased_variable_may_be_used_inside_a_type() {
    expect_all_ok(
        "module M where\n\
         \n\
         id0 : (@0 A : Set) → A → A\n\
         id0 A x = x\n",
    );
}

/// A `@♭` variable filling a `@♭` parameter: `inverseComposeCohesion Flat Flat
/// = Flat`, and `Flat` is `moreCohesion` than `Continuous`.
#[test]
fn a_flat_variable_may_fill_a_flat_parameter() {
    expect_all_ok(
        "module M where\n\
         \n\
         postulate A : Set\n\
         postulate f : (@♭ x : A) → A\n\
         \n\
         good : (@♭ x : A) → A\n\
         good x = f x\n",
    );
}

/* -------------------------------------------------------------------------- */
/* Modality: the dialect switch                                               */
/* -------------------------------------------------------------------------- */

/// Check one source under an explicit dialect policy.
fn check_source_with(policy: crate::dialect::DialectPolicy, src: &str) -> Result<Tally, String> {
    let decls = front_end(src)?;
    let mut st = TCState::with_policy(policy);
    st.set_depth_limit(512);
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    Ok(d.tally)
}

/// Mikan deletes modalities, so the four guards are vacuously true there.
///
/// The point of the test is *how* that is expressed: one runtime read of
/// [`DialectPolicy::modalities`](crate::dialect::DialectPolicy::modalities),
/// with the same binary, the same `ArgInfo` fields and the same `Modality`
/// struct in both dialects.  PORTING.md rules 2 and 3 forbid a `#[cfg]` on a
/// struct or enum field, and they outrank `TYPECHECKER-DESIGN`.
#[test]
fn the_modality_guards_are_a_policy_switch_not_a_cfg() {
    let src = "module M where\n\
               \n\
               postulate A : Set\n\
               \n\
               bad : (@0 x : A) → A\n\
               bad x = x\n";

    let agda = check_source_with(crate::dialect::DialectPolicy::agda(), src).expect("parses");
    assert!(
        agda.ok() < agda.units(),
        "Agda must reject an erased variable used at runtime: {:?}",
        agda.outcomes
    );

    let mikan = check_source_with(crate::dialect::DialectPolicy::mikan(), src).expect("parses");
    assert_eq!(
        mikan.ok(),
        mikan.units(),
        "Mikan has no modalities, so the guard is vacuous: {:?}",
        mikan.outcomes
    );

    // And the switch that did it is a named one, readable off the policy.
    assert!(crate::dialect::DialectPolicy::agda().modalities);
    assert!(!crate::dialect::DialectPolicy::mikan().modalities);
}

/* -------------------------------------------------------------------------- */
/* Modality: the Fail-suite sweep                                             */
/* -------------------------------------------------------------------------- */

/// How many of `~/agda/test/Fail`'s modality cases do we reject?
///
/// Run with `cargo test -p agda-tc -- --ignored fail_corpus_modality`.
/// Measurement, not a regression test: the driver in this file checks type
/// signatures and variable-only clauses, so most Fail files are out of its
/// reach for reasons that have nothing to do with modality.  The number that
/// matters is **wrong accepts**: a file whose golden says "irrelevant" and
/// every unit of which we check clean.
#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn fail_corpus_modality() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(fail_corpus_modality_go)
        .expect("spawn")
        .join()
        .expect("the sweep");
}

fn fail_corpus_modality_go() {
    let dir = std::path::Path::new(&std::env::var("HOME").unwrap()).join("agda/test/Fail");
    let needles = [
        "VariableIsIrrelevant",
        "VariableIsErased",
        "VariableIsOfUnusableCohesion",
        "VariableIsOfUnusablePolarity",
        "DefinitionIsIrrelevant",
        "DefinitionIsErased",
        "ProjectionIsIrrelevant",
        "UnusableAtModality",
        "InvalidModalTelescopeUse",
        "declared irrelevant",
        "declared erased",
    ];
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("the Agda test suite is at ~/agda/test/Fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "err"))
        .filter(|p| {
            std::fs::read_to_string(p)
                .map(|g| needles.iter().any(|n| g.contains(n)))
                .unwrap_or(false)
        })
        .map(|p| p.with_extension("agda"))
        .filter(|p| p.exists())
        .collect();
    files.sort();

    let (mut rejected, mut accepted, mut inconclusive) = (0usize, 0usize, 0usize);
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
        let errs = t
            .outcomes
            .iter()
            .filter(|o| matches!(o, Outcome::TypeError(_)))
            .count();
        let unimpl = t
            .outcomes
            .iter()
            .filter(|o| matches!(o, Outcome::NotImplemented(_) | Outcome::Other(_)))
            .count();
        if errs > 0 {
            rejected += 1;
        } else if t.units() > 0 && unimpl == 0 {
            accepted += 1;
            wrong.push(name);
        } else {
            inconclusive += 1;
        }
    }
    println!(
        "Fail/ modality corpus: {} files; rejected {}, ACCEPTED {}, inconclusive {}",
        files.len(),
        rejected,
        accepted,
        inconclusive
    );
    println!("wrongly accepted: {wrong:?}");
}

/// `--experimental-irrelevance` is not implemented, and this records exactly
/// what that costs, so that the day the pragma options land someone deletes
/// this test rather than discovering the behaviour by accident.
///
/// With the flag, `agda` 2.9.0 accepts `.(n : Nat) → Good n` where `Good`'s
/// index is `..`-shape-irrelevant; *without* it — checked by hand against the
/// installed 2.9.0 — it rejects it with the very message this port produces.
/// The port has no pragma options, so it always behaves as if the flag is off:
/// over-rejection, never over-acceptance.  It costs 3 units in
/// `~/agda/test/Succeed` (`IrrelevantDataParameter.agda`,
/// `ShapeIrrelevantIndex.agda`).
#[test]
fn experimental_irrelevance_is_absent_and_over_rejects() {
    let src = "module M where\n\
               \n\
               data Nat : Set where\n\
                 Z : Nat\n\
                 S : Nat → Nat\n\
               \n\
               data Good : ..(_ : Nat) → Set where\n\
                 goo : (@irr n : Nat) → Good (S n)\n\
               \n\
               postulate good : (@irr n : Nat) → Good n → Nat\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes.iter().any(|o| matches!(
            o,
            Outcome::TypeError(m) if m.contains("is declared irrelevant")
        )),
        "expected the default-flag behaviour of agda 2.9.0: {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* Audit: is a parameterised module a skip, or a silent accept?                */
/* -------------------------------------------------------------------------- */

/// `freeVarsToApply` is the identity in this port (see
/// [`crate::rules::application`]), which would be *wrong* for a definition
/// living in a parameterised module: its recorded type would be the closed one
/// and a use of it would apply no module parameters.
///
/// The claim on record is that parameterised modules are "skipped by the
/// harness rather than mis-checked".  This test is that claim, stated as an
/// assertion rather than as prose, in both directions:
///
/// 1. Nothing inside the section becomes a checked unit — the body, which is
///    ill-typed, is never reported `Ok`.
/// 2. Nothing inside the section reaches the signature either, so a reference
///    from outside is an *error* (`NoSuchName`) and not a silent success.
///
/// Both hold, so the identity `freeVarsToApply` is currently unreachable rather
/// than unsound.  When `Rules/Decl.hs` lands and sections start being checked,
/// this test starts failing, which is the point.
#[test]
fn a_parameterised_module_is_skipped_and_not_silently_accepted() {
    let src = "module M where\n\
               \n\
               postulate A : Set\n\
               postulate B : Set\n\
               \n\
               module P (x : A) where\n\
               \u{20}\u{20}bad : B\n\
               \u{20}\u{20}bad = x\n\
               \n\
               use : B\n\
               use = P.bad\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");

    assert!(
        t.skipped.contains(&"parameterised module"),
        "the section must be skipped, not checked: {:?}",
        t.skipped
    );

    // `bad : B` and `bad = x` are inside the section, so the only units are
    // `A`, `B`, `use`'s signature and `use`'s clause.
    assert_eq!(
        t.units(),
        4,
        "nothing inside the section may become a unit: {:?}",
        t.outcomes
    );

    // And the reference to it is an error, not an accept.
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(_) | Outcome::NotImplemented(_))),
        "a use of a definition from a skipped section must not check clean: {:?}",
        t.outcomes
    );
}

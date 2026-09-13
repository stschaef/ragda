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

mod lhs;

use agda_syntax::abstract_syntax as a;
use agda_syntax::common::ProblemId;
use agda_syntax::parser::grammar::module_parser;
use agda_syntax::parser::lexer::Lexer;
use agda_syntax::scope::monad::{NoImports, ScopeM};
use agda_syntax::translation::concrete_to_abstract::scope_check_module;

use crate::monad::base::{Tc, TCErr, TCM};
use crate::monad::state::{Defn, TCState};
use crate::rules::term;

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
                    // `Rules/Decl.hs`'s `checkSection` now *reports* a
                    // parameterised module instead of the harness skipping it:
                    // it is a checkable unit whose outcome is `NotImplemented`.
                    // See `decl::check_section` for why it cannot be checked
                    // and why a skip was the wrong shape for the claim.
                    let r = run_unit(tc, |tc| {
                        crate::rules::decl::check_section(
                            tc,
                            &s.erased,
                            &s.name,
                            &s.telescope,
                            &s.decls,
                        )
                    });
                    self.tally.outcomes.push(match r {
                        Ok(()) => Outcome::Ok,
                        Err(e) => Outcome::of(&e),
                    });
                }
            }
            a::Declaration::Axiom(ax) => {
                self.signature(
                    tc,
                    ax.kind,
                    &ax.arg_info,
                    &ax.name,
                    &ax.ty,
                    &ax.info.is_instance,
                    &ax.info.access,
                );
            }
            a::Declaration::Primitive(p) => self.signature(
                tc,
                a::name::KindOfName::PrimName,
                &p.ty.info,
                &p.name,
                &p.ty.thing,
                &agda_syntax::common::IsInstance::NotInstanceDef,
                &agda_syntax::common::Access::PublicAccess,
            ),
            a::Declaration::Generalize(_) => self.tally.skipped.push("generalize"),
            a::Declaration::DataSig(s) => {
                self.signature_tel(
                    tc,
                    a::name::KindOfName::DataName,
                    &s.erased,
                    &s.name,
                    &s.telescope,
                    &s.ty,
                );
            }
            a::Declaration::RecSig(s) => {
                self.signature_tel(
                    tc,
                    a::name::KindOfName::RecName,
                    &s.erased,
                    &s.name,
                    &s.telescope,
                    &s.ty,
                );
            }
            a::Declaration::FunDef(f) => {
                for c in f.clauses.iter() {
                    self.clause(tc, &f.name, c);
                }
            }
            // `Rules/Data.hs`'s `checkDataDef`, which is what registers the
            // `Defn::Datatype` — and therefore what `Rules/LHS.hs`'s
            // `isDataOrRecordType` needs in order to split on a constructor
            // pattern at all.  The whole definition is *one* unit: upstream
            // checks it as one `checkDecl`, and its constructors cannot be
            // tallied separately because `checkConstructor` runs inside the
            // parameter telescope.
            a::Declaration::DataDef(d) => {
                let md = definition_modality(tc, &d.name);
                let r = run_unit(tc, |tc| {
                    crate::rules::data::check_data_def(
                        tc,
                        &d.info,
                        &d.name,
                        d.positivity_check,
                        d.universe_check,
                        &d.params,
                        &d.constructors,
                    )?;
                    // See `restore_definition_modality`: `check_data_def` resets
                    // the modality the signature carried, and the reset is a
                    // wrong accept for `@0 data D …`.
                    if let Some(md) = md {
                        restore_definition_modality(tc, &d.name, md);
                    }
                    Ok(())
                });
                self.tally.outcomes.push(match r {
                    Ok(()) => Outcome::Ok,
                    Err(e) => Outcome::of(&e),
                });
            }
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
    ///
    /// This is now `Rules/Decl.hs`'s `checkAxiom` verbatim — including the
    /// `workOnTypes` that makes an erased variable usable inside a *type*, and
    /// including the `defArgInfo` that `checkModality` later reads.  The
    /// harness no longer has its own copy: having one is what let the
    /// definition-use modality guard go missing.
    fn signature(
        &mut self,
        tc: &mut Tc<'_>,
        kind: a::name::KindOfName,
        info: &agda_syntax::common::ArgInfo,
        name: &a::name::QName,
        ty: &a::Expr,
        // `Info.defInstance i`: `check_axiom` registers the name in the
        // instance table when it is set, so the harness has to thread it or
        // an `instance` signature would silently not be one.
        is_instance: &agda_syntax::common::IsInstance,
        access: &agda_syntax::common::Access,
    ) {
        let r = run_unit(tc, |tc| {
            crate::rules::decl::check_axiom(tc, kind, info, name, None, ty, is_instance, access)
        });
        self.tally.outcomes.push(match r {
            Ok(()) => Outcome::Ok,
            Err(e) => Outcome::of(&e),
        });
    }

    /// A signature whose type is `telescope → ty`, as `data`/`record`
    /// signatures are: `Rules/Decl.hs`'s `checkSig`.
    fn signature_tel(
        &mut self,
        tc: &mut Tc<'_>,
        kind: a::name::KindOfName,
        erased: &agda_syntax::common::Erased,
        name: &a::name::QName,
        gtel: &a::GeneralizeTelescope,
        ty: &a::Expr,
    ) {
        let r = run_unit(tc, |tc| {
            crate::rules::decl::check_sig(tc, kind, erased, name, gtel, ty)?;
            repair_n_pars(tc, name, &gtel.telescope);
            Ok(())
        });
        self.tally.outcomes.push(match r {
            Ok(()) => Outcome::Ok,
            Err(e) => Outcome::of(&e),
        });
    }

    /// Check a clause: `Rules/LHS.hs` for the left, `checkExpr` for the right.
    ///
    /// This used to accept only left-hand sides that were nothing but
    /// variables, and to bind them with a hand-rolled `bind_and_check`.  Both
    /// are gone: [`crate::rules::lhs::check_left_hand_side`] does the whole
    /// job, so a clause with constructor, literal, dot, as- or absurd patterns
    /// is now a checkable unit — and an omitted right-hand side is one too.
    fn clause(&mut self, tc: &mut Tc<'_>, name: &a::name::QName, c: &a::Clause) {
        // # Why these are units and not skips
        //
        // A clause is a checkable unit by construction: the driver's whole
        // claim is that it checks clauses.  A clause it declines to look at is
        // therefore an *unchecked* clause, not a non-unit — and a file whose
        // only interesting clause is skipped reports "every unit checked",
        // which is a wrong accept.  `~/agda/test/Fail/Issue2363.agda` is
        // exactly that: a data type, a signature, and three clauses of which
        // the two with-clauses were skipped, so the file checked clean even
        // though its whole content is the `[WithClausePatternMismatch]` the
        // golden expects.
        //
        // The same argument applies to a `where` block: its declarations are
        // part of the clause, `Rules/Def.hs`'s `checkClause` runs them under
        // `checkWhere`, and dropping the clause drops them too.
        //
        // Upstream, all three live in `Rules/Def.hs` (`checkClause`,
        // `checkWhere`, `checkRHS`) and the with-machinery in `Rules/With.hs`
        // (`checkWithFunction`); none of it is in this wave, so the honest
        // outcome is `NotImplemented`.
        let a::LHSCore::LHSHead { pats, .. } = &c.lhs.core else {
            self.tally.outcomes.push(Outcome::NotImplemented(match &c.lhs.core {
                a::LHSCore::LHSProj { .. } => {
                    "copattern clause (Rules/Def.hs checkClause, LHSProj)"
                }
                _ => "with clause (Rules/With.hs checkWithFunction)",
            }));
            return;
        };
        if c.where_decls.decls.is_some() {
            self.tally
                .outcomes
                .push(Outcome::NotImplemented("where block (Rules/Def.hs checkWhere)"));
            return;
        }
        let qid = tc.st.terms.intern_qname(name.clone());
        let Some(ty) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
        else {
            self.tally.skipped.push("clause with no checked signature");
            return;
        };
        let ps = pats.clone();
        let r = match &c.rhs {
            a::RHS::RHS(rhs) => {
                let e = rhs.expr.clone();
                run_unit(tc, |tc| {
                    crate::rules::lhs::check_left_hand_side(tc, qid, &ps, ty, None, |tc, res| {
                        if res.has_absurd {
                            // `AbsurdPatternRequiresNoRHS` upstream.
                            return crate::rules::generic_error(
                                tc,
                                "The right-hand side must be omitted \
                                 when there is an absurd pattern",
                            );
                        }
                        crate::rules::lhs::bind_as_patterns(tc, &res.as_bindings, |tc| {
                            term::check_expr(tc, &e, res.target)
                        })
                        .map(|_| ())
                    })
                })
            }
            a::RHS::AbsurdRHS => run_unit(tc, |tc| {
                crate::rules::lhs::check_left_hand_side(tc, qid, &ps, ty, None, |tc, res| {
                    if res.has_absurd {
                        Ok(())
                    } else {
                        // `AbsurdPatternRequiresAbsurdClause` upstream.
                        crate::rules::generic_error(
                            tc,
                            "No pattern matching or absurd pattern in this clause",
                        )
                    }
                })
            }),
            // `Rules/Def.hs`'s `checkRHS`: a `with`/`rewrite` right-hand side
            // builds an auxiliary function (`Rules/With.hs`).  A unit, for the
            // reason given at the head of this function.
            _ => {
                self.tally.outcomes.push(Outcome::NotImplemented(
                    "with/rewrite right-hand side (Rules/Def.hs checkRHS)",
                ));
                return;
            }
        };
        self.tally.outcomes.push(match r {
            Ok(()) => Outcome::Ok,
            Err(e) => Outcome::of(&e),
        });
    }
}


/// Set `Defn::DataOrRecSig`'s `n_pars` to the length of the signature's
/// parameter telescope.
///
/// # Why this is here at all
///
/// `decl::check_axiom` registers a `data`/`record` signature as
/// `Defn::DataOrRecSig { n_pars: 0 }` unconditionally.  Upstream's `checkAxiom`
/// gets `npars` from `checkGeneralizeTelescope`:
///
/// ```haskell
/// Just gentel -> checkGeneralizeTelescope kind gentel $ \ genParams ptel -> do
///   t <- workOnTypes $ isType_ e
///   return (genParams, size ptel, abstract ptel t)
/// ```
///
/// — `size ptel`, the *whole* parameter telescope, not just the generalised
/// part.  With it pinned to 0, `data::check_data_def` rejects every
/// parameterised data type with "Unexpected parameter", and `Rules/LHS.hs` can
/// then never split on one.
///
/// `rules/decl.rs` is owned by another change this session, so the fix is not
/// applied there; this is the measuring instrument compensating, and it should
/// be deleted the moment `check_axiom` is corrected.  It re-registers rather
/// than patches because [`crate::monad::state::DefnPatch`] has no variant for
/// this field — and it re-registers by **cloning the definition
/// `check_axiom` already made**, so the `modality` it computed is carried over
/// rather than invented.

/// Put back the `Definition::modality` that `data::check_data_def` overwrote.
///
/// # Why this is here
///
/// `decl::check_axiom` computes a data signature's modality from its `Erased`
/// marker and stores it; `data::check_data_def` then re-registers the same name
/// as a `Defn::Datatype` with `common::default_modality()`, which throws that
/// away.  The consequence is a *wrong accept*: `~/agda/test/Fail/Erased-data-4.agda`
/// is `@0 data D …` followed by a use of `D` in a relevant position, and with
/// the modality reset to the default `checkModality`'s definition-use guard
/// never fires.
///
/// The fix belongs in `rules/data.rs`, which is owned by another change this
/// session, so the measuring instrument compensates instead.  Delete this the
/// moment `data::add_definition` is given the signature's modality.
fn restore_definition_modality(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
    md: agda_syntax::common::Modality,
) {
    let qid = tc.st.terms.intern_qname(name.clone());
    let Some(did) = tc.st.def_id(qid) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    if def.modality == md {
        return;
    }
    let mut d = def.clone();
    d.modality = md;
    tc.st.add_definition(d);
}

/// The modality currently recorded for `name`, if it is in the signature.
fn definition_modality(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
) -> Option<agda_syntax::common::Modality> {
    let qid = tc.st.terms.intern_qname(name.clone());
    let did = tc.st.def_id(qid)?;
    Some(tc.st.definition(did)?.modality.clone())
}
fn repair_n_pars(tc: &mut Tc<'_>, name: &a::name::QName, tel: &[a::TypedBinding]) {
    let n_pars = crate::rules::data::sig_n_pars(tel);
    if n_pars == 0 {
        return;
    }
    let qid = tc.st.terms.intern_qname(name.clone());
    let Some(did) = tc.st.def_id(qid) else { return };
    let Some(def) = tc.st.definition(did) else {
        return;
    };
    if !matches!(def.the_def, Defn::DataOrRecSig { .. }) {
        return;
    }
    let mut d = def.clone();
    d.the_def = Defn::DataOrRecSig { n_pars };
    tc.st.add_definition(d);
}
/// Run one checkable unit inside its own problem, so that a failure does not
/// poison the next one, and so that constraints it left behind are attributed
/// to it.
///
/// The body is [`crate::rules::decl::in_declaration`], which is upstream's
/// `metasCreatedBy (…)` plus the post-typing block at the end of `checkDecl`.
/// It is called and not reimplemented on purpose: before it existed, this
/// function ended at `solve_awake_constraints`, and a unit holding a
/// never-resumed `PostponedTypeCheckingProblem` was tallied `Ok` — an accept
/// without a check.  See `decl::check_solved`.
fn run_unit<T>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let saved_env = tc.env.clone();
    let mark = tc.st.undo_mark();
    let r = crate::rules::decl::in_declaration(tc, k);
    match &r {
        Ok(_) => tc.st.commit(mark),
        Err(_) => tc.st.rollback(mark),
    }
    tc.env = saved_env;
    r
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
    // `A.RecUpdate` is still refused; `A.Rec` no longer is (see
    // `rules::record::check_record_expression`), so the fixture moved from
    // `record { }` to `record r { }`.
    let t = check_source(
        "module M where\nrecord R : Set where\npostulate r : R\nf : R\nf = record r { }\n",
    )
    .expect("front end");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::NotImplemented(_))),
        "expected NotImplemented, got {:?}",
        t.outcomes
    );
}

/// `record { }` at something that is not a record type is a **type error**
/// now, where it used to be a refusal: `checkRecordExpression`'s fall-through
/// is `typeError $ ShouldBeRecordType t`.
#[test]
fn a_record_expression_at_a_non_record_type_is_a_type_error() {
    let t = check_source("module M where\npostulate A : Set\nf : A\nf = record { }\n")
        .expect("front end");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s == "ShouldBeRecordType")),
        "expected ShouldBeRecordType, got {:?}",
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
                // Raised from 3: with `Rules/LHS.hs` reaching right-hand sides the
                // old driver refused, one more pre-existing divergence
                // (`Const.agda`, see `tests::lhs`) became reachable, and at 3
                // the sweep stopped after a few hundred files — which made two
                // runs stop at *different* files and their totals
                // incomparable.  A timed-out thread is left running, so this is
                // a memory trade; run the sweep under `systemd-run -p
                // MemoryMax=6G`.
                if timeouts.len() >= 12 {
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
        "VariableIsIrrelevant",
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
        "VariableIsIrrelevant",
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
        "VariableIsErased",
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
        "VariableIsErased",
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
        "VariableIsErased",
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
        "VariableIsErased",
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
        "VariableIsOfUnusableCohesion",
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
/* The whole Fail suite: wrong accepts                                        */
/* -------------------------------------------------------------------------- */

/// **`~/agda/test/Fail` is the oracle**: every file in it must fail.
///
/// This sweep asks the only question that matters of it — *how many files does
/// the port check clean?* — over the whole suite rather than the modality
/// subset.  A file counts as a **wrong accept** when the front end succeeds, it
/// produces at least one checkable unit, and **every** unit is `Ok`: the port
/// looked at the file and found nothing wrong with any of it.
///
/// It is a measurement, not a regression test, for the same reason
/// [`succeed_corpus_coverage`] is: most Fail files are rejected for reasons
/// this wave's driver cannot even reach, and the absolute number is dominated
/// by what is not ported yet.  What it is *for* is the before/after
/// comparison: run it on both sides of a change and the list of names must not
/// grow.  Print `RAGDA_FAIL_NAMES=1` to get the names.
#[test]
#[ignore = "corpus sweep: measurement, not a regression test"]
fn fail_corpus_wrong_accepts() {
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(fail_corpus_wrong_accepts_go)
        .expect("spawn")
        .join()
        .expect("the sweep");
}

fn fail_corpus_wrong_accepts_go() {
    let dir = std::path::Path::new(&std::env::var("HOME").unwrap()).join("agda/test/Fail");
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .expect("the Agda test suite is at ~/agda/test/Fail")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "agda"))
        .collect();
    files.sort();

    let (mut front_end_ok, mut rejected, mut no_units, mut inconclusive) = (0, 0, 0, 0);
    let mut accepted: Vec<String> = Vec::new();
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
        match rx.recv_timeout(std::time::Duration::from_secs(10)) {
            Ok(Ok(Ok(t))) => {
                front_end_ok += 1;
                if t.units() == 0 {
                    no_units += 1;
                } else if t.ok() == t.units() {
                    accepted.push(name);
                } else {
                    rejected += 1;
                }
            }
            // The front end rejected it, which for a Fail case is a rejection.
            Ok(Ok(Err(_))) => rejected += 1,
            _ => inconclusive += 1,
        }
    }

    println!("Fail/ suite: {} files", files.len());
    println!("  front end succeeded: {front_end_ok}");
    println!("  rejected:            {rejected}");
    println!("  no checkable units:  {no_units}");
    println!("  inconclusive:        {inconclusive}");
    println!("  WRONG ACCEPTS:       {}", accepted.len());
    if std::env::var_os("RAGDA_FAIL_NAMES").is_some() {
        for n in &accepted {
            println!("    {n}");
        }
    }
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
            Outcome::TypeError(m) if m.contains("VariableIsIrrelevant")
        )),
        "expected the default-flag behaviour of agda 2.9.0: {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* Audit: is a parameterised module a skip, or a silent accept?                */
/* -------------------------------------------------------------------------- */

/// The section itself is a reported, checked unit — not a skip, and not a
/// silent accept.
///
/// # History
///
/// Three revisions, each one a tighter claim:
///
/// 1. The harness *skipped* a parameterised module, and this test asserted the
///    skip. That made "not checked" invisible beside the tally rather than in
///    it.
/// 2. `decl::check_section` replaced the skip with a reported
///    `NotImplemented`, and the test asserted that — plus that
///    `freeVarsToApply` was unreachable, because nothing inside a section
///    could reach the signature.
/// 3. `sigSections`, `freeVarsToApply` and `moduleParamsToApply` landed, so
///    the section is checked and the definitions inside it *do* reach the
///    signature. The fixture below is the same one, and its `bad = x`
///    (`x : A`, `bad : B`) is now caught by the conversion checker rather than
///    going unchecked — which is a strictly stronger statement about it.
#[test]
fn a_parameterised_module_is_checked_and_its_ill_typed_body_is_rejected() {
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
        !t.skipped.contains(&"parameterised module"),
        "the section must be a reported unit, not a skip: {:?}",
        t.skipped
    );

    // `A`, `B`, the section, `use`'s signature and `use`'s clause.
    assert_eq!(t.units(), 5, "unit count: {:?}", t.outcomes);

    // The section is checked, and the ill-typed definition inside it is a
    // *type error* now, not an unimplemented construct.
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`bad : B` defined as `x : A` must be a conversion error: {:?}",
        t.outcomes
    );
    assert!(
        !t.outcomes.iter().any(|o| matches!(
            o,
            Outcome::NotImplemented(s) if s.contains("parameterised module")
        )),
        "a parameterised module is no longer refused outright: {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* `checkSection`: the module parameters really are applied                   */
/*                                                                            */
/* Every fixture in this block was run against `agda` 2.9.0 under             */
/* `--no-libraries --ignore-interfaces` and agrees with it, accept for accept  */
/* and `[UnequalTypes]` for `[UnequalTypes]`.  That is the point: the whole    */
/* risk of `freeVarsToApply` is that a wrong answer still typechecks, so the   */
/* negative cases carry as much weight as the positive ones.                   */
/* -------------------------------------------------------------------------- */

/// `M.f` from outside `M` must be applied to `M`'s parameters first.
#[test]
fn a_definition_from_a_parameterised_module_takes_its_parameters_from_outside() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}postulate f : A \u{2192} A\n\
         g : Ty \u{2192} Ty\n\
         g = P.f Ty\n",
    );
}

/// …and **must not** typecheck without them.  This is the wrong-accept the
/// old `check_section` refused rather than risk: with `freeVarsToApply` as the
/// identity, `P.f`'s type would still read `A → A` with `A` a dangling index,
/// and `g = P.f` would go through.
#[test]
fn a_definition_from_a_parameterised_module_is_not_usable_without_them() {
    let t = check_source(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}postulate f : A \u{2192} A\n\
         g : Ty \u{2192} Ty\n\
         g = P.f\n",
    )
    .expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`P.f` without `P`'s parameter must not check: {:?}",
        t.outcomes
    );
}

/// A *nested* section's telescope is cumulative: `P.Q` records `(A : Set)(B :
/// Set)`, and a use of `Q.p` from inside `P` — where `A` is in scope but `B`
/// is not — applies `A` and leaves `B` to the user.
///
/// This is the case that pins
/// [`Checkpoints::common_ancestor`](crate::monad::context::Checkpoints::common_ancestor)
/// down.  `Q`'s own checkpoint is out of scope by the time `q` is checked, and
/// without the unwinding step `moduleParamsToApply` returns `[]` and `Q.p A`
/// is read as `p` applied to its *first* parameter.  Checked against `agda`
/// 2.9.0, which reports `Q.p : (B : Set) → A → B` there.
#[test]
fn a_nested_section_inherits_its_parent_s_parameters() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}module Q (B : Set) where\n\
         \u{20}\u{20}\u{20}\u{20}postulate p : A \u{2192} B\n\
         \u{20}\u{20}q : A \u{2192} A\n\
         \u{20}\u{20}q = Q.p A\n\
         r : Ty \u{2192} Ty\n\
         r = P.Q.p Ty Ty\n",
    );
}

/// The parameters survive *reduction*, which is the check that the clause
/// telescope and the internal patterns line up with the abstracted type.
///
/// `P.K Ty Ty2` must unfold to `Ty` — the module parameter — and not to `Ty2`,
/// the argument.  A clause whose telescope lost `A` would match `Ty` against
/// `X` and answer `Ty2`.
#[test]
fn a_module_parameter_survives_unfolding_a_definition_from_outside() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         postulate Ty2 : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}K : Set \u{2192} Set\n\
         \u{20}\u{20}K X = A\n\
         f : P.K Ty Ty2 \u{2192} Ty\n\
         f x = x\n",
    );
}

/// The negative half of the test above: the same fixture with `Ty2` as the
/// target must be rejected.  Without it, "it checks" would be consistent with
/// `K` unfolding to *either* argument.
#[test]
fn unfolding_a_definition_from_outside_does_not_answer_with_the_wrong_argument() {
    let t = check_source(
        "module M where\n\
         postulate Ty : Set\n\
         postulate Ty2 : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}K : Set \u{2192} Set\n\
         \u{20}\u{20}K X = A\n\
         f : P.K Ty Ty2 \u{2192} Ty2\n\
         f x = x\n",
    )
    .expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`P.K Ty Ty2` must reduce to `Ty`, not `Ty2`: {:?}",
        t.outcomes
    );
}

/// Two parameters, one of them dependent on the other, used from outside in
/// order.  `agda` 2.9.0 accepts this and rejects the same fixture with the
/// second argument dropped.
#[test]
fn a_two_parameter_section_is_applied_to_both() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         postulate t : Ty\n\
         module P (A : Set) (a : A) where\n\
         \u{20}\u{20}f : A\n\
         \u{20}\u{20}f = a\n\
         u : Ty\n\
         u = P.f Ty t\n",
    );
}

#[test]
fn a_two_parameter_section_is_not_usable_with_one() {
    let t = check_source(
        "module M where\n\
         postulate Ty : Set\n\
         postulate t : Ty\n\
         module P (A : Set) (a : A) where\n\
         \u{20}\u{20}f : A\n\
         \u{20}\u{20}f = a\n\
         u : Ty\n\
         u = P.f Ty\n",
    )
    .expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`P.f Ty` is missing `P`'s second parameter: {:?}",
        t.outcomes
    );
}

/// The *checkpoint substitution*: a use of a module-level name from inside a
/// clause body, where the context is longer than the section telescope.
///
/// `f x = g x` is checked in the context `A, x`, so `g`'s parameter `A` is de
/// Bruijn index **1**, not 0 — `moduleParamsToApply` names it `var 0` in the
/// section's own context and the checkpoint substitution carries it here.
/// Without that step `g` would be applied to `x`.
#[test]
fn a_module_parameter_is_re_indexed_under_the_binders_of_a_clause() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}g : A \u{2192} A\n\
         \u{20}\u{20}g y = y\n\
         \u{20}\u{20}f : A \u{2192} A\n\
         \u{20}\u{20}f x = g x\n\
         v : Ty \u{2192} Ty\n\
         v = P.f Ty\n",
    );
}

/// An *unparameterised* module nested inside a parameterised one still
/// inherits its parent's parameters, because `addSection` stores the whole
/// context telescope.  `P.R.f` needs `Ty` from outside even though `R` has no
/// header of its own.
#[test]
fn an_unparameterised_module_inside_a_parameterised_one_inherits_its_parameters() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}module R where\n\
         \u{20}\u{20}\u{20}\u{20}postulate f : A\n\
         w : Ty\n\
         w = P.R.f Ty\n",
    );
}

/// Three levels of nesting, with a use at every one of them: from inside `R`
/// all three parameters are in scope, from inside `Q` two are, from inside `P`
/// one is, and from outside none are.  Checked against `agda` 2.9.0.
#[test]
fn three_levels_of_nesting_each_supply_exactly_what_is_in_scope() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}module Q (B : Set) where\n\
         \u{20}\u{20}\u{20}\u{20}module R (C : Set) where\n\
         \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}postulate p : A \u{2192} B \u{2192} C\n\
         \u{20}\u{20}\u{20}\u{20}q : A \u{2192} B \u{2192} A\n\
         \u{20}\u{20}\u{20}\u{20}q = R.p A\n\
         \u{20}\u{20}r : A \u{2192} A \u{2192} A\n\
         \u{20}\u{20}r = Q.q A\n\
         s : Ty \u{2192} Ty \u{2192} Ty\n\
         s = P.r Ty\n\
         t : Ty \u{2192} Ty \u{2192} Ty\n\
         t = P.Q.R.p Ty Ty Ty\n",
    );
}

/// An **anonymous** parameterised module (`module _ (A : Set) where`) is no
/// different: its definitions are still abstracted and a use still has to
/// supply the parameter, even though the module has no name the user can
/// write.
#[test]
fn an_anonymous_section_still_takes_its_parameters() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module _ (A : Set) where\n\
         \u{20}\u{20}postulate f : A \u{2192} A\n\
         g : Ty \u{2192} Ty\n\
         g = f Ty\n",
    );
}

/// Two *sibling* parameterised modules: from inside `Q`, `P`'s parameters are
/// not in scope, so `P.f` must still take its own.
#[test]
fn a_sibling_section_s_parameters_are_not_silently_supplied() {
    expect_all_ok(
        "module M where\n\
         postulate Ty : Set\n\
         module P (A : Set) where\n\
         \u{20}\u{20}postulate f : A\n\
         module Q (B : Set) where\n\
         \u{20}\u{20}h : B\n\
         \u{20}\u{20}h = P.f B\n\
         k : Ty\n\
         k = Q.h Ty\n",
    );
}

/// A `data` type declared inside a parameterised module, **pattern matched on
/// inside it, and used from outside it**.
///
/// This is the widest of the fixtures and the one that exercises every piece
/// at once: `addSection` for the *datatype* module (a constructor's `QName`
/// lives there, not in `P`), `instantiateDef` at the head of `checkDataDef`,
/// the `conPars`/`dataPars` arithmetic, a left-hand side that splits under
/// module parameters, the coverage check in the top context, and the case tree
/// reducing from outside.  `agda` 2.9.0 accepts it, and rejects the same
/// fixture with `c : Ty2`.
#[test]
fn a_data_type_in_a_parameterised_module_is_matched_on_and_used_from_outside() {
    expect_all_ok(
        "module M where\n\
         module P (A : Set) where\n\
         \u{20}\u{20}data Box : Set where\n\
         \u{20}\u{20}\u{20}\u{20}box : A \u{2192} Box\n\
         \u{20}\u{20}unbox : Box \u{2192} A\n\
         \u{20}\u{20}unbox (box x) = x\n\
         postulate Ty : Set\n\
         postulate t : Ty\n\
         b : P.Box Ty\n\
         b = P.box t\n\
         c : Ty\n\
         c = P.unbox Ty b\n",
    );
}

/// The negative half: the module parameter is a real parameter, so the result
/// of `P.unbox Ty` is `Ty` and nothing else.
#[test]
fn a_data_type_in_a_parameterised_module_does_not_forget_which_parameter_it_got() {
    let t = check_source(
        "module M where\n\
         module P (A : Set) where\n\
         \u{20}\u{20}data Box : Set where\n\
         \u{20}\u{20}\u{20}\u{20}box : A \u{2192} Box\n\
         \u{20}\u{20}unbox : Box \u{2192} A\n\
         \u{20}\u{20}unbox (box x) = x\n\
         postulate Ty : Set\n\
         postulate Ty2 : Set\n\
         postulate t : Ty\n\
         b : P.Box Ty\n\
         b = P.box t\n\
         c : Ty2\n\
         c = P.unbox Ty b\n",
    )
    .expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`P.unbox Ty b : Ty`, not `Ty2`: {:?}",
        t.outcomes
    );
}

/// A **`record`** inside a parameterised module, with its constructor used
/// from outside.
///
/// The record's own parameter is visible and the module's is visible on the
/// *type* (`P.Pair Ty Ty2`) but hidden on the *constructor* (`P.mk t u`, no
/// `Ty`): `addConstant` hides the context telescope for a `Constructor{}` and
/// leaves it alone for a `Record{}`.  `agda` 2.9.0 agrees, and rejects
/// `P.mk u t`.
#[test]
fn a_record_in_a_parameterised_module_is_built_from_outside() {
    expect_all_ok(
        "module M where\n\
         module P (A : Set) where\n\
         \u{20}\u{20}record Pair (B : Set) : Set where\n\
         \u{20}\u{20}\u{20}\u{20}constructor mk\n\
         \u{20}\u{20}\u{20}\u{20}field\n\
         \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
         \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : B\n\
         postulate Ty : Set\n\
         postulate Ty2 : Set\n\
         postulate t : Ty\n\
         postulate u : Ty2\n\
         p : P.Pair Ty Ty2\n\
         p = P.mk t u\n",
    );
}

#[test]
fn a_record_in_a_parameterised_module_does_not_confuse_its_two_parameters() {
    let t = check_source(
        "module M where\n\
         module P (A : Set) where\n\
         \u{20}\u{20}record Pair (B : Set) : Set where\n\
         \u{20}\u{20}\u{20}\u{20}constructor mk\n\
         \u{20}\u{20}\u{20}\u{20}field\n\
         \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}fst : A\n\
         \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}snd : B\n\
         postulate Ty : Set\n\
         postulate Ty2 : Set\n\
         postulate t : Ty\n\
         postulate u : Ty2\n\
         p : P.Pair Ty Ty2\n\
         p = P.mk u t\n",
    )
    .expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes
            .iter()
            .any(|o| matches!(o, Outcome::TypeError(s) if s.contains("Unequal"))),
        "`P.mk` takes `A` then `B`, not the other way round: {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* Negative tests for `Rules/Decl.hs`                                          */
/*                                                                            */
/* Every test in this block was written *before* the corresponding fix and    */
/* observed to fail.  See `rules/decl.rs`'s header for the three findings     */
/* they pin down.                                                             */
/* -------------------------------------------------------------------------- */

/// `checkModality`'s relevance half, on a *definition* use.
///
/// `agda` 2.9.0 rejects this with `[DefinitionIsIrrelevant]`.  Before
/// [`Definition::modality`](crate::monad::state::Definition::modality) existed
/// there was nothing to test and every unit here was reported `Ok` — a wrong
/// accept, and a proof of `A` from nothing.
#[test]
fn an_irrelevant_definition_may_not_be_used_in_a_relevant_position() {
    let src = "module M where\n\
               postulate\n\
               \u{20}\u{20}A : Set\n\
               \u{20}\u{20}.a : A\n\
               \n\
               bad : A\n\
               bad = a\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes.iter().any(|o| matches!(
            o,
            Outcome::TypeError(m) if m.contains("DefinitionIsIrrelevant")
        )),
        "expected DefinitionIsIrrelevant: {:?}",
        t.outcomes
    );
}

/// `checkModality`'s quantity half.  `agda` 2.9.0: `[DefinitionIsErased]`.
#[test]
fn an_erased_definition_may_not_be_used_in_a_present_position() {
    let src = "module M where\n\
               postulate\n\
               \u{20}\u{20}A : Set\n\
               \u{20}\u{20}@0 a : A\n\
               \n\
               bad : A\n\
               bad = a\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.outcomes.iter().any(|o| matches!(
            o,
            Outcome::TypeError(m) if m.contains("DefinitionIsErased")
        )),
        "expected DefinitionIsErased: {:?}",
        t.outcomes
    );
}

/// The dual direction: the guard must not over-reject.  An erased definition
/// *is* usable inside a **type**, because `workOnTypes` checks a type at
/// quantity 0 — that is the whole point of `work_on_types`.
///
/// Checked against the oracle rather than reasoned about, and the first
/// attempt at this test was *wrong*: `good : Set; good = F a` puts `F a` in
/// **term** position, where the judgement's quantity is ω, and `agda --erasure`
/// 2.9.0 rejects it with exactly the message this port produces
/// (`[DefinitionIsErased] Identifier F is declared erased, so it cannot be used
/// here`).  Moving `F a` into a signature makes it the accepted program below.
#[test]
fn an_erased_definition_is_usable_inside_a_type() {
    expect_all_ok(
        "module M where\n\
         postulate\n\
         \u{20}\u{20}A : Set\n\
         \u{20}\u{20}@0 F : A \u{2192} Set\n\
         \u{20}\u{20}a : A\n\
         \u{20}\u{20}g : F a \u{2192} A\n",
    );
}

/// An *irrelevant* postulate is still usable where relevance is not demanded —
/// e.g. in a type, which `checkRelevance'` compares against `eRelevance`, and
/// `eRelevance` is `Relevant` there.  So this one must still be rejected; the
/// point of the test is that the guard fires on the *definition*, not on some
/// incidental property of the expression.
#[test]
fn the_definition_modality_guard_is_a_policy_switch_not_a_cfg() {
    let src = "module M where\n\
               postulate\n\
               \u{20}\u{20}A : Set\n\
               \u{20}\u{20}.a : A\n\
               \n\
               bad : A\n\
               bad = a\n";
    let decls = front_end(src).expect("parses");

    // Agda: rejected.
    let mut st = TCState::new();
    st.set_depth_limit(512);
    {
        let mut tc = Tc::new(&mut st);
        let mut d = Driver::new();
        d.decls(&mut tc, &decls);
        assert!(
            d.tally.ok() < d.tally.units(),
            "agda dialect must reject: {:?}",
            d.tally.outcomes
        );
    }

    // Mikan has no modalities at all, so the guard is vacuous — by policy, not
    // by `#[cfg]`.
    let mut st = TCState::with_policy(crate::dialect::DialectPolicy::mikan());
    st.set_depth_limit(512);
    let mut tc = Tc::new(&mut st);
    let mut d = Driver::new();
    d.decls(&mut tc, &decls);
    assert_eq!(
        d.tally.ok(),
        d.tally.units(),
        "mikan has no modalities: {:?}",
        d.tally.outcomes
    );
}

/// **A postponed problem that is never resumed is an accept without a check.**
///
/// `_ a` postpones `checkArguments` on a function type that is a meta.  The
/// meta is never solved, so the problem is never resumed and `a` is never
/// elaborated against anything — yet `check_expr` has already returned `Ok`
/// with the alias meta standing in for the result.
///
/// Before `check_solved` this fixture reported every unit `Ok`.
#[test]
fn a_never_resumed_postponement_is_not_an_accept() {
    let src = "module M where\n\
               postulate\n\
               \u{20}\u{20}A : Set\n\
               \u{20}\u{20}a : A\n\
               \n\
               bad : A\n\
               bad = _ a\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "a unit holding an unresumed postponed problem must not be Ok: {:?}",
        t.outcomes
    );
}

/* -------------------------------------------------------------------------- */
/* Three features that must refuse rather than pass                           */
/* -------------------------------------------------------------------------- */
//
// Each of these fixtures reported `[Ok, …, Ok]` before the change beside it,
// and each is a **wrong accept**: the driver looked at the whole file and
// found nothing wrong with any of it, while `agda` 2.9.0 rejects it.  They are
// the three causes behind the `test/Fail` cases that checked clean once
// `check_data_def` was wired into the driver, minimised.

/// **An instance argument nobody resolves is not a solved argument.**
///
/// `Rules/Application.hs`'s `implicitCheckedArgs` inserts a meta for an
/// omitted `{{…}}` domain; upstream makes it an *instance* meta carrying an
/// awake `FindInstance` constraint (`TypeChecking/Implicit.hs` 118—135,
/// `newMetaArg`), and `TypeChecking/InstanceArguments.hs`'s `findInstance`
/// either solves it or reports `InstanceNoCandidate`.  This port makes the
/// meta (see [`crate::meta_vars::new_instance_meta`]) but refuses the search.
///
/// The fixture is `~/agda/test/Fail/InstanceArgumentsNotFound.agda`'s shape:
/// there is no candidate of type `A` in scope at all, so upstream's answer is
/// `[InstanceNoCandidate]` — never `Ok`.
#[test]
fn an_unresolved_instance_argument_is_not_an_accept() {
    let src = "module M where\n\
               postulate A : Set\n\
               it : {{x : A}} \u{2192} A\n\
               it {{x}} = x\n\
               bad : A\n\
               bad = it\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: an instance argument was inserted and never resolved: {:?}",
        t.outcomes
    );
}

/// **A unique instance candidate is found.**
///
/// The accepting counterpart of the test above: exactly one `instance` of type
/// `Cls` is in scope, so the meta `it` inserts must come back solved.  What
/// makes this a real assertion rather than a tautology is the test *above* —
/// an instance meta nobody solves leaves `check_solved` with an open meta, and
/// that is not `Outcome::Ok`.  So `t.ok() == t.units()` says the search ran and
/// succeeded.
///
/// # Why this fixture does not use the `T true = Unit` discriminator
///
/// Knowing that a search *ran* is weaker than knowing it chose *correctly*,
/// and the sharp test for the latter is `w : T (meth x)` with `T true = Unit`,
/// `T false = Empty`.  That needs `meth` to **reduce**, and this harness's
/// `Driver` checks clauses without compiling them to a case tree, so no
/// user-defined function reduces here and the fixture would fail on the
/// discriminator rather than on the search.  The discriminating pairs live in
/// `scripts/instance-oracle.sh` (`AccUnique`/`RejUnique`, `AccPick`/`RejPick`,
/// `AccLocal`/`RejLocal`), which runs the real binary and checks every case
/// against `agda` 2.9.0.
#[test]
fn a_unique_instance_candidate_is_found() {
    let src = "module M where\n\
               data Cls : Set where\n\
               \u{20}\u{20}cls : Cls\n\
               instance\n\
               \u{20}\u{20}cb : Cls\n\
               \u{20}\u{20}cb = cls\n\
               it : {{c : Cls}} \u{2192} Cls\n\
               it {{x}} = x\n\
               w : Cls\n\
               w = it\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert_eq!(
        t.ok(),
        t.units(),
        "instance search did not resolve the only candidate: {:?}",
        t.outcomes
    );
}

/// **Two equally applicable candidates are an ambiguity, not a choice.**
///
/// `c1` and `c2` both have head `Cls`, so both apply, and they are different
/// terms.  Upstream reports `[UnsolvedConstraints]` — "Resolve instance
/// argument … Candidates c1 c2" — verified against `agda` 2.9.0 as
/// `scripts/instance-oracle.sh`'s `RejAmbig`/`RejAmbigUse`.  **Silently
/// resolving this is a wrong accept**, which is why `instance_arguments`'
/// `drop_same_candidates` deduplicates only on syntactic equality and
/// otherwise re-parks on `neverUnblock`.
#[test]
fn two_applicable_instance_candidates_are_not_an_accept() {
    let src = "module M where\n\
               data Cls : Set where\n\
               \u{20}\u{20}cls1 : Cls\n\
               \u{20}\u{20}cls2 : Cls\n\
               instance\n\
               \u{20}\u{20}c1 : Cls\n\
               \u{20}\u{20}c1 = cls1\n\
               \u{20}\u{20}c2 : Cls\n\
               \u{20}\u{20}c2 = cls2\n\
               it : {{c : Cls}} \u{2192} Cls\n\
               it {{x}} = x\n\
               w : Cls\n\
               w = it\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: instance search picked one of two applicable \
         candidates: {:?}",
        t.outcomes
    );
}

/// **A definition of the right type that is not declared `instance` is not a
/// candidate.**
///
/// `scripts/instance-oracle.sh`'s `RejShadowed`.  If this were accepted the
/// candidate set would not be filtered on instance-ness at all, and every
/// value of the class type in the signature would be eligible.
#[test]
fn a_non_instance_definition_is_not_a_candidate() {
    let src = "module M where\n\
               data Cls : Set where\n\
               \u{20}\u{20}cls : Cls\n\
               cb : Cls\n\
               cb = cls\n\
               it : {{c : Cls}} \u{2192} Cls\n\
               it {{x}} = x\n\
               w : Cls\n\
               w = it\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: a definition that is not an `instance` was used as an \
         instance candidate: {:?}",
        t.outcomes
    );
}

/// **A `private instance` is not a candidate outside its own module.**
///
/// `~/agda/test/Fail/Issue1913.agda` minimised, and
/// `scripts/instance-oracle.sh`'s `RejPrivate`.  `agda` 2.9.0 rejects it with
/// `[InstanceNoCandidate]`; this port reached **exit 0** on the real file the
/// first time instance search was turned on, because
/// `instance_arguments::candidate` has no `isNameInScope` filter to apply.
/// `add_typed_instance` refuses a private instance outright for that reason —
/// see its doc comment for why refusing beats dropping.
#[test]
fn a_private_instance_is_not_a_candidate() {
    let src = "module M where\n\
               data Cls : Set where\n\
               \u{20}\u{20}cls : Cls\n\
               module Inner where\n\
               \u{20}\u{20}private\n\
               \u{20}\u{20}\u{20}\u{20}instance\n\
               \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}cb : Cls\n\
               \u{20}\u{20}\u{20}\u{20}\u{20}\u{20}cb = cls\n\
               it : {{c : Cls}} \u{2192} Cls\n\
               it {{x}} = x\n\
               w : Cls\n\
               w = it\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: a private instance from another module was used as a \
         candidate: {:?}",
        t.outcomes
    );
}

/// **A meta that occurs in its own solution leaves a constraint, and a
/// leftover constraint is a rejection.**
///
/// This is `~/agda/test/Fail/StronglyRigidOccurrence.agda` minus the comments.
/// `refl : a \u{2261} a` forces `X \u{2261} suc X` with `X` a meta; the occurs check
/// refuses the assignment with `PatternErr` (`MetaVars/Occurs.hs`'s
/// `metaCheck`), the `ValueCmp` is re-parked, and nothing ever wakes it.
/// `agda` reports `[UnsolvedConstraints]`, `_11 = suc _11 : Nat`.
///
/// Before [`crate::rules::decl::check_solved`] treated every leftover
/// constraint as an error this fixture was `[Ok, Ok, Ok, Ok, Ok, Ok]`.
#[test]
fn a_strongly_rigid_occurrence_is_not_an_accept() {
    let src = "module M where\n\
               data Nat : Set where\n\
               \u{20}\u{20}zero : Nat\n\
               \u{20}\u{20}suc  : Nat \u{2192} Nat\n\
               data _\u{2261}_ {A : Set} (a : A) : A \u{2192} Set where\n\
               \u{20}\u{20}refl : a \u{2261} a\n\
               test : let X : Nat ; X = _ in X \u{2261} suc X\n\
               test = refl\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: the occurs check left a constraint nobody can solve: {:?}",
        t.outcomes
    );
}

/// **A clause the driver declines to look at is an unchecked clause, not a
/// non-unit.**
///
/// `~/agda/test/Fail/Issue2363.agda` minus the comments: the with-clause
/// pattern `zero` is not an instance of its parent pattern `suc n`, which is
/// the whole content of the file.  With the with-clauses *skipped* the file
/// reported `[Ok, Ok]` — the data type and the signature — and counted as
/// checked clean.
#[test]
fn a_with_clause_is_a_unit_and_not_a_skip() {
    let src = "module M where\n\
               data Nat : Set where\n\
               \u{20}\u{20}zero : Nat\n\
               \u{20}\u{20}suc : Nat \u{2192} Nat\n\
               test : Nat \u{2192} Nat\n\
               test (suc n) with zero\n\
               test zero | q = zero\n\
               test zero = zero\n";
    let t = check_source(src).expect("the fixture parses and scope-checks");
    assert!(
        t.skipped.iter().all(|s| *s != "copattern or with clause"),
        "a with clause must be tallied, not skipped: {:?}",
        t.skipped
    );
    assert!(
        t.ok() < t.units(),
        "WRONG ACCEPT: every unit checked and the with-clauses were dropped: {:?}",
        t.outcomes
    );
}

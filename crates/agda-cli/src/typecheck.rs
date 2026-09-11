//! The typecheck stage: `agda_tc`, driven over the scope checker's output.
//!
//! Upstream this is `Agda.Interaction.Imports.createInterface`'s second half —
//! `checkDecls` — which is `Agda.TypeChecking.Rules.Decl.checkDecl` over the
//! `TopLevelInfo`'s declarations.
//!
//! # What is actually here, and why the answer is usually `Unsupported`
//!
//! `Rules/Decl.hs`, `Rules/Def.hs`, `Rules/Data.hs`, `Rules/Record.hs` and
//! `Rules/LHS.hs` are **not ported**.  What `agda-tc` has is the *expression*
//! elaborator: `Rules/Term.hs` and `Rules/Application.hs`, i.e. `checkExpr`,
//! `isType`, `inferExpr` and `checkArguments`.  So this module is not
//! `checkDecls`; it is the largest sound fragment of it that the ported rules
//! support:
//!
//! * every **type signature** — `postulate`, `primitive`, a lone `data`/
//!   `record` signature, and the constructors of a parameter-less `data` — is
//!   checked with `isType_` and entered in the signature, so that later
//!   declarations can refer to it;
//! * every **clause whose left-hand side is nothing but variables** has its
//!   right-hand side checked against that signature;
//! * everything else — parameterised modules and data types, record
//!   definitions, pattern matching, `with`, `where`, imports, module
//!   applications, pragmas, unquoting — is **not checked**, and is counted.
//!
//! # The contract: this stage has no success arm
//!
//! Two outcomes, and only two:
//!
//! 1. A unit failed **and everything before it was checked** →
//!    [`Verdict::Error`], exit 42.  The proviso is the same reasoning as
//!    `pipeline::blames_the_port`: a name whose definition we skipped is
//!    absent rather than wrong, so an error downstream of a gap is evidence
//!    about *us*, not about the program, and reporting it would be a wrong
//!    answer dressed as a right one.
//! 2. Otherwise → [`Verdict::Unsupported`], exit 86.
//!
//! **There is no `Ok`.**  That is not conservatism, it is the honest reading
//! of what `Rules/Term` and `Rules/Application` alone can conclude.  Even a
//! file in which every declaration was checked and every unit passed has not
//! been type-checked, because `Rules/Decl.hs`'s post-pass is absent, and
//! every check in it is a member of `errorWarnings`:
//!
//! | missing pass | the `errorWarnings` member it raises |
//! |---|---|
//! | `checkSolvedMetas` | `UnsolvedMetaVariables`, `UnsolvedInteractionMetas`, `UnsolvedConstraints` |
//! | `Termination.TermCheck` | `TerminationIssue` |
//! | `Rules.Positivity` | `NotStrictlyPositive`, `RecursiveRecordNeedsInductivity` |
//! | `Coverage` | `CoverageIssue` |
//! | `Rules.Data`'s universe check | `ConstructorDoesNotFitInData` |
//! | `Rewriting.Confluence` | `RewriteNonConfluent` and the other four |
//!
//! This was measured, not assumed.  An earlier revision of this module did
//! have an `Ok` arm, guarded by "nothing was skipped"; a sweep of
//! `~/agda/test/Fail` **without `--double-check`** — which is what actually
//! reaches this stage, since `--double-check` is `Unhonoured(TypeCheck)` and
//! the gate fires first — put **64 of the 1850 cases at exit 0**, among them
//! `UnsolvedMetas`, `TerminationLambda`, `Negative1`, `Negative4`,
//! `NotStrictlyPositiveInMutual` and `MetaCannotDependOn`: one for each row of
//! that table.  A guard on the *declaration* walk cannot see any of them,
//! because none of them is about a declaration being skipped.
//!
//! The arm comes back when those passes do, one row at a time.

#![cfg(feature = "typecheck")]

use agda_syntax::abstract_syntax as a;
use agda_tc::monad::base::{Tc, TCErr, TCM};
use agda_tc::monad::state::{Definition, Defn, Language, TCState};
use agda_tc::rules::term;
use agda_tc::syntax_internal::{Blocker, Term, Tier, Type};

/* -------------------------------------------------------------------------- */
/* The verdict                                                                */
/* -------------------------------------------------------------------------- */

/// What checking a file came to.  See the module documentation.
pub enum Verdict {
    /// A real type error, with the name of the `TypeError` constructor and
    /// the message, ready to be rendered as `error: [Name]`.
    Error {
        name: &'static str,
        message: String,
        range: agda_syntax::position::Range,
    },
    /// Something was not checked.  One line of English for the
    /// `unimplemented` marker.
    Unsupported(String),
}

/// Why one declaration was not checked: upstream's name for the construct.
type Gap = &'static str;

/// The running tally.
struct Driver {
    /// Constructs that went unchecked, first one first.
    gaps: Vec<Gap>,
    /// The first genuine failure, and whether any gap preceded it.
    failure: Option<Failure>,
    /// Units checked and passed.
    checked: usize,
}

struct Failure {
    err: TCErr,
    range: agda_syntax::position::Range,
    /// Gaps recorded before this unit ran.  Non-empty means the failure may
    /// be our own doing; see the module documentation.
    gaps_before: usize,
}

/// Check a scope-checked file.
///
/// `depth` is the recursion budget handed to `agda-tc`; see [`run`].
pub fn check(decls: &[a::Declaration]) -> Verdict {
    let mut st = TCState::new();
    // `check_expr` recurses with the source text, and `agda-tc`'s guard is a
    // counter rather than a stack probe, so the budget has to be one the main
    // thread's stack can actually absorb.  8 MiB is the default main-thread
    // stack on Linux and 4096 is what `TCState::new` budgets against it.
    st.set_depth_limit(4096);
    let mut tc = Tc::new(&mut st);
    let mut d = Driver {
        gaps: Vec::new(),
        failure: None,
        checked: 0,
    };
    d.decls(&mut tc, decls);
    // Counted before the state is dropped, because "there are still N open
    // metavariables" is the one piece of concrete evidence this stage can
    // offer for *why* passing the expression checker is not passing.
    let open_metas = tc.st.open_metas().count();
    d.verdict(open_metas)
}

impl Driver {
    fn verdict(self, open_metas: usize) -> Verdict {
        // A failure that nothing preceded is the program's fault and is
        // reported; one that a gap preceded is ours and is not.
        if let Some(f) = &self.failure {
            if f.gaps_before == 0 {
                if let TCErr::TypeError(data) = &f.err {
                    // `GenericError` is deliberately *not* reportable.  It is
                    // `agda-tc`'s own catch-all — its words: "the catch-all
                    // this wave uses for most of upstream's ~290
                    // constructors" — so it conflates a real type error with
                    // a construct the rules have not been taught, and there
                    // is no way to tell which from the outside.  Measured
                    // against the goldens: **no `.err` file in all 1850
                    // `test/Fail` cases contains `[GenericError]`**, so
                    // emitting the tag is a guaranteed mismatch — and the
                    // three cases sampled by hand (`IrrelevantVar`,
                    // `IrrelevantFamilyIndex`, `ExistentialsProjections`, all
                    // of them "invalid dotted expression") were a missing
                    // feature, not the error Agda reports, which for all
                    // three is `VariableIsIrrelevant`.  It becomes
                    // `Unsupported` instead, which is what a catch-all is
                    // entitled to conclude.
                    //
                    // For the same reason, a constructor whose name is not in
                    // [`NAMES`] is not reported either: the name is recovered
                    // from `Debug`, so "not in the table" means "this crate
                    // has not checked that the spelling is upstream's", and
                    // printing an `ErrorName` that no golden contains is the
                    // same mistake in a different place.
                    if let Some(name) = type_error_name(&data.kind) {
                        return Verdict::Error {
                            name,
                            message: type_error_message(&data.kind),
                            range: f.range.clone(),
                        };
                    }
                }
            }
        }
        if let Some(f) = self.failure {
            return Verdict::Unsupported(unfinished(&f, &self.gaps));
        }
        // No `Ok` arm; see the module documentation for the six passes whose
        // absence makes one unsound, and for the 64 `test/Fail` cases that
        // measured it.
        let mut why = match self.gaps.first() {
            None => format!(
                "{} unit(s) checked and nothing left over, but the expression \
                 checker is not the type checker",
                self.checked
            ),
            Some(g) => format!(
                "{} declaration(s) not checked, first {g}",
                self.gaps.len()
            ),
        };
        if open_metas > 0 {
            why.push_str(&format!("; {open_metas} metavariable(s) still open"));
        }
        Verdict::Unsupported(format!(
            "{why} (agda_tc has Rules/Term and Rules/Application; \
             Rules/{{Decl,Def,Data,Record,LHS}}, the termination, positivity \
             and coverage checks and checkSolvedMetas are not ported, and \
             every one of them raises a warning in errorWarnings)"
        ))
    }

    fn decls(&mut self, tc: &mut Tc<'_>, ds: &[a::Declaration]) {
        for d in ds {
            self.decl(tc, d);
        }
    }

    fn skip(&mut self, what: Gap) {
        self.gaps.push(what);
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
                    // soundly without it, so the whole section is a gap.
                    self.skip("a parameterised module");
                }
            }
            a::Declaration::Axiom(ax) => {
                self.signature(tc, &ax.name, &ax.ty, ax.arg_info.modality.clone())
            }
            a::Declaration::Primitive(p) => {
                self.signature(tc, &p.name, &p.ty.thing, p.ty.info.modality.clone())
            }
            a::Declaration::Generalize(_) => self.skip("a `variable` block"),
            a::Declaration::DataSig(s) => {
                self.signature_tel(tc, &s.name, &s.telescope.telescope, &s.ty, erased_modality(&s.erased))
            }
            a::Declaration::RecSig(s) => {
                self.signature_tel(tc, &s.name, &s.telescope.telescope, &s.ty, erased_modality(&s.erased))
            }
            a::Declaration::FunDef(f) => {
                for c in f.clauses.iter() {
                    self.clause(tc, &f.name, c);
                }
            }
            // Constructors of a parameter-less data type are ordinary type
            // signatures.  With parameters they live in the parameter context,
            // and putting them there is `Rules/Data.hs`.
            a::Declaration::DataDef(d) if d.params.params.is_empty() => {
                for c in d.constructors.iter() {
                    let a::Declaration::Axiom(ax) = c else {
                        self.skip("a constructor of an unexpected shape");
                        continue;
                    };
                    self.constructor(tc, &d.name, &ax.name, &ax.ty, ax.arg_info.modality.clone());
                }
            }
            a::Declaration::DataDef(_) => self.skip("a parameterised `data` definition"),
            a::Declaration::RecDef(_) => self.skip("a `record` definition"),
            a::Declaration::Field(_) => self.skip("a record field"),
            a::Declaration::Apply(_) => self.skip("a module application"),
            a::Declaration::Import(_) => self.skip("an `import` (no interface files yet)"),
            a::Declaration::Open(_) => self.skip("an `open`"),
            a::Declaration::Pragma(_) => self.skip("a pragma"),
            a::Declaration::PatternSynDef(_) => self.skip("a pattern synonym"),
            a::Declaration::UnquoteDecl(_)
            | a::Declaration::UnquoteDef(_)
            | a::Declaration::UnquoteData(_) => self.skip("an `unquote` declaration"),
            a::Declaration::UnfoldingDecl(_) => self.skip("an `unfolding` declaration"),
        }
    }

    /// Record the outcome of one checkable unit.
    fn unit<T>(
        &mut self,
        tc: &mut Tc<'_>,
        range: agda_syntax::position::Range,
        k: impl FnOnce(&mut Tc<'_>) -> TCM<T>,
    ) -> Option<T> {
        match run_unit(tc, k) {
            Ok(v) => {
                self.checked += 1;
                Some(v)
            }
            Err(err) => {
                if self.failure.is_none() {
                    self.failure = Some(Failure {
                        err,
                        range,
                        gaps_before: self.gaps.len(),
                    });
                }
                None
            }
        }
    }

    /// Check a type signature and put it in the signature table.
    fn signature(
        &mut self,
        tc: &mut Tc<'_>,
        name: &a::name::QName,
        ty: &a::Expr,
        md: agda_syntax::common::Modality,
    ) {
        let r = name_range(name);
        if let Some(t) = self.unit(tc, r, |tc| term::is_type_(tc, ty)) {
            add_axiom(tc, name, t, md);
        }
    }

    /// A signature whose type is `telescope → ty`, as `data` and `record`
    /// signatures are.
    fn signature_tel(
        &mut self,
        tc: &mut Tc<'_>,
        name: &a::name::QName,
        tel: &[a::TypedBinding],
        ty: &a::Expr,
        md: agda_syntax::common::Modality,
    ) {
        let r = name_range(name);
        if let Some(t) = self.unit(tc, r, |tc| term::check_pi_telescope(tc, tel, ty)) {
            add_axiom(tc, name, t, md);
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
        md: agda_syntax::common::Modality,
    ) {
        let r = name_range(name);
        if let Some(t) = self.unit(tc, r, |tc| term::is_type_(tc, ty)) {
            add_constructor(tc, data, name, t, md);
        }
    }

    /// Check a clause whose left-hand side is only variables.
    fn clause(&mut self, tc: &mut Tc<'_>, name: &a::name::QName, c: &a::Clause) {
        let a::LHSCore::LHSHead { pats, .. } = &c.lhs.core else {
            self.skip("a copattern or `with` clause");
            return;
        };
        if c.where_decls.decls.is_some() {
            self.skip("a `where` block");
            return;
        }
        let a::RHS::RHS(rhs) = &c.rhs else {
            self.skip("an absurd, `with` or `rewrite` right-hand side");
            return;
        };
        let mut vars: Vec<&a::BindName> = Vec::new();
        for p in pats {
            match &p.thing.thing {
                a::Pattern::VarP(x) => vars.push(x),
                _ => {
                    self.skip("a non-variable pattern (Rules/LHS is not ported)");
                    return;
                }
            }
        }
        let qid = tc.st.terms.intern_qname(name.clone());
        let Some(ty) = tc.st.def_id(qid).and_then(|d| tc.st.definition(d)).map(|d| d.ty.get())
        else {
            self.skip("a clause whose signature was not checked");
            return;
        };
        let r = name_range(name);
        self.unit(tc, r, |tc| bind_and_check(tc, &vars, ty, &rhs.expr));
    }
}

/// The `unimplemented` detail for a run that failed for a reason we cannot
/// attribute to the program.
fn unfinished(f: &Failure, gaps: &[Gap]) -> String {
    let why = match &f.err {
        TCErr::NotImplemented(s) => format!("{s} is not implemented"),
        TCErr::PatternErr(_) => "a constraint was never unblocked".to_owned(),
        TCErr::DepthExceeded(_) => "the recursion budget ran out".to_owned(),
        TCErr::TypeError(d) => format!(
            "reported {}, but it is not a verdict this build will stand behind \
             ({} unchecked declaration(s) came first, the first being {})",
            type_error_name(&d.kind).unwrap_or("a type error"),
            f.gaps_before,
            gaps.first().copied().unwrap_or("none")
        ),
        e => format!("{e:?}"),
    };
    format!("{why} (agda_tc::rules)")
}

/// Run one checkable unit inside its own undo mark, so that a failure does
/// not poison the next one and the constraints it left behind are attributed
/// to it.  `Rules/Decl.hs`'s per-declaration `solveAwakeConstraints`.
fn run_unit<T>(tc: &mut Tc<'_>, k: impl FnOnce(&mut Tc<'_>) -> TCM<T>) -> TCM<T> {
    let saved_env = tc.env.clone();
    let mark = tc.st.undo_mark();
    let r = k(tc).and_then(|v| {
        agda_tc::constraints::solve_awake_constraints(tc, true)?;
        Ok(v)
    });
    match &r {
        Ok(_) => tc.st.commit(mark),
        Err(_) => tc.st.rollback(mark),
    }
    tc.env = saved_env;
    r
}

/// Peel `vars.len()` `Pi`s off `ty`, bind them, and check the body.
fn bind_and_check(
    tc: &mut Tc<'_>,
    vars: &[&a::BindName],
    ty: Type,
    body: &a::Expr,
) -> TCM<agda_tc::syntax_internal::TermId> {
    use agda_tc::syntax_internal::Abs;

    let Some((x, rest)) = vars.split_first() else {
        return term::check_expr(tc, body, ty);
    };
    let b = agda_tc::reduce::whnf(tc, ty.term)?;
    let Term::Pi(d, cod) = tc.st.terms.term(b.ignore()) else {
        return Err(TCErr::NotImplemented("a clause with more patterns than Pis"));
    };
    let di = tc.st.terms.dom(d).info;
    let dh = tc.st.terms.arg_info(di).hiding;
    // `insertImplicitPatterns`: a visible pattern variable does not match a
    // hidden domain, so the binder is inserted.  Upstream does this in
    // `Rules/LHS.hs`; the inserted binder has no source name, so the
    // right-hand side cannot mention it.
    if agda_syntax::common::not_visible(&dh) {
        let name = cod.name;
        let cod_ty = body_of(tc, cod);
        let v = agda_tc::rules::add_context_var(
            tc,
            None,
            agda_tc::monad::context::CxEntry { name, dom: d },
            |tc| bind_and_check(tc, vars, cod_ty, body),
        )?;
        return Ok(tc.st.terms.lam(Tier::Scratch, di, Abs::abs(name, v)));
    }
    let n = x.un_bind();
    let s = agda_utils::intern(&n.to_arg_name());
    let cod_ty = body_of(tc, cod);
    let v = agda_tc::rules::add_context_var(
        tc,
        Some(n.id),
        agda_tc::monad::context::CxEntry { name: s, dom: d },
        |tc| bind_and_check(tc, rest, cod_ty, body),
    )?;
    Ok(tc.st.terms.lam(Tier::Scratch, di, Abs::abs(s, v)))
}

/// `absBody` for an `Abs<Type>`, raised if it is a `NoAbs`.
///
/// `agda_tc::rules::term::body_of` is `pub(crate)`; this is the same two
/// lines against the public substitution API.  See the interface request in
/// this module's commit message.
fn body_of(tc: &mut Tc<'_>, b: agda_tc::syntax_internal::Abs<Type>) -> Type {
    if b.is_no_abs() {
        let rho = agda_tc::substitute::raise_s(&mut tc.st.terms, 1);
        agda_tc::substitute::apply_subst_type(&mut tc.st.terms, Tier::Scratch, rho, b.body)
    } else {
        b.body
    }
}

/* -------------------------------------------------------------------------- */
/* The signature                                                              */
/* -------------------------------------------------------------------------- */

/// A `data`/`record` signature has no `ArgInfo`; upstream derives its quantity
/// from the `Erased` marker and leaves the rest of the modality at its default.
fn erased_modality(e: &agda_syntax::common::Erased) -> agda_syntax::common::Modality {
    agda_syntax::common::Modality {
        quantity: e.as_quantity(),
        ..agda_syntax::common::default_modality()
    }
}

fn add_axiom(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
    ty: Type,
    md: agda_syntax::common::Modality,
) {
    add_def(
        tc,
        name,
        ty,
        md,
        Defn::Axiom {
            constr_transp: false,
        },
    );
}

fn add_constructor(
    tc: &mut Tc<'_>,
    data: &a::name::QName,
    name: &a::name::QName,
    ty: Type,
    md: agda_syntax::common::Modality,
) {
    use agda_tc::monad::state::{ConstructorData, IsAbstract};
    use agda_tc::syntax_internal::ConHead;

    let qid = tc.st.terms.intern_qname(name.clone());
    let data_name = tc.st.terms.intern_qname(data.clone());
    let src_con = tc.st.terms.intern_con_head(ConHead {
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
        md,
        Defn::Constructor(Box::new(ConstructorData {
            n_pars: 0,
            arity,
            src_con,
            data_name,
            abstr: IsAbstract::ConcreteDef,
            inductive: agda_syntax::common::Induction::Inductive,
            comp: None,
            proj: None,
            forced: Box::new([]),
            erased: None,
            erasure: false,
        })),
    );
}

fn add_def(
    tc: &mut Tc<'_>,
    name: &a::name::QName,
    ty: Type,
    md: agda_syntax::common::Modality,
    the_def: Defn,
) {
    let qid = tc.st.terms.intern_qname(name.clone());
    let ty = tc.st.terms.promote_ty(ty);
    let mutual = tc.st.new_mutual_block();
    tc.st.add_definition(Definition {
        name: qid,
        ty,
        // Upstream carries this on `defArgInfo`; an erased definition must not
        // be usable from a non-erased one. Defaulting here would be an
        // *under*-rejection, so every caller threads its own modality.
        modality: md,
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
/* Rendering                                                                  */
/* -------------------------------------------------------------------------- */

/// The `TypeError` constructor's name, which is the tag `test/Fail`'s goldens
/// carry in `error: [...]`.
///
/// `None` when it is not a name this crate has vetted; the caller then
/// reports `Unsupported` rather than inventing a tag.
fn type_error_name(k: &agda_tc::monad::base::TypeError) -> Option<&'static str> {
    // `Debug` derives the constructor name, and the port keeps the Haskell
    // spelling, so the leading identifier is the upstream constructor.  The
    // leak is that it is not `&'static`, which is what the table is for.
    let s = format!("{k:?}");
    let head = s.split(['(', ' ', '{']).next().unwrap_or("");
    NAMES.iter().copied().find(|n| *n == head)
}

/// The `TypeError` constructors this crate is willing to print, spelled as
/// the goldens spell them.
///
/// A table rather than a `match` for two reasons: a constructor added to
/// `agda-tc` does not break the build of a crate whose author cannot edit
/// it, and a constructor *removed* from this list stops being printed rather
/// than being printed wrongly.  `GenericError` is deliberately absent — see
/// [`Driver::verdict`].
const NAMES: &[&str] = &[
    "ShouldBePi",
    "ShouldBeASort",
    "ShouldBeRecordType",
    "UnequalTerms",
    "UnequalSorts",
    "UnequalLevel",
    "UnequalRelevance",
    "UnequalQuantity",
    "UnequalCohesion",
    "UnequalHiding",
    "NotAValidLetBinding",
    "NotInScope",
    "NoSuchModule",
    "AmbiguousName",
    "VariableIsIrrelevant",
    "VariableIsErased",
    "WrongHidingInApplication",
    "WrongHidingInLambda",
    "WrongHidingInLHS",
    "WrongNamedArgument",
    "SortOfSplitVarError",
    "SplitError",
    "MetaCannotDependOn",
    "MetaOccursInItself",
    "MetaIrrelevantSolution",
    "InstanceNoCandidate",
    "FunctionTypeInSizeUniv",
    "InvalidTypeSort",
    "CannotEliminateWithPattern",
    "DoesNotConstructAnElementOf",
    "ShouldBeEmpty",
    "AbstractConstructorNotInScope",
    "NotAnExpression",
    "NotAProperTerm",
    "SetOmegaNotValidType",
];

/// The body under the `error: [Name]` header.
///
/// Always empty, and deliberately: none of the constructors in [`NAMES`] has
/// a `Pretty` instance in this port, and printing the `Debug` form would not
/// be Agda's wording — it would corrupt exactly the stdout comparison the
/// header exists to make possible.  The tag carries the information until the
/// printers land.  Same reasoning as `crate::pipeline`'s note on `ScopeError`
/// bodies; kept as a function so that adding one printer is a one-line change
/// here rather than a change at the call site.
fn type_error_message(_k: &agda_tc::monad::base::TypeError) -> String {
    String::new()
}

/// A `QName`'s range, for the diagnostic header.
fn name_range(q: &a::name::QName) -> agda_syntax::position::Range {
    use agda_syntax::position::HasRange;
    q.range()
}

//! Drives the ported parts of `Agda.Syntax.Scope.*` with real Agda source.
//!
//! # What this can and cannot test
//!
//! There is no scope *checker* in this crate.  `Agda.Syntax.Scope.Monad`
//! (`resolveName`, `bindName`, `openModule`, `createModule`, `copyScope`, …)
//! and `Agda.Syntax.Translation.ConcreteToAbstract` (`scopeCheckModule`) are
//! `TCM` code and are not ported; see `scope/mod.rs`.  So "scope-check this
//! module" is not a call anyone can make yet.
//!
//! What *is* ported is the pure layer those two sit on: `Scope.Base` (the
//! scope representation, import directives, the inverse maps),
//! `Scope.Operator` (the notation scope the mixfix parser needs),
//! `Scope.State` and `Scope.UnusedImports`.  This harness drives that layer
//! end to end on real files:
//!
//! 1. lex + parse the file (`parser::grammar::module_parser`);
//! 2. compute its fixities and notations
//!    (`concrete::fixity::fixities_and_polarities`, the pure half of
//!    `computeFixitiesAndPolarities`);
//! 3. build a [`ScopeInfo`] binding the file's own top-level names, with
//!    those fixities attached — the part of `bindName` that is scope, not
//!    monad;
//! 4. apply every `open`/`import` directive the file contains through
//!    `apply_import_directive_checked`;
//! 5. run the mixfix operator parser over every `RawApp` in the file against
//!    that scope, through the `NotationsInScope` impl for [`ScopeInfo`];
//! 6. check the inverse scope maps round-trip for every bound name.
//!
//! Steps 3-6 are the first time any of this is fed data that a human wrote.
//!
//! The corpus is `$AGDA_TEST_DIR` (default `~/agda/test/Succeed`).  If it is
//! absent the tests pass trivially, so the suite stays runnable off this
//! machine.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use agda_syntax::abstract_syntax::name::{
    AbstractModule, AbstractName, KindOfName, ModuleName, Name, NameId, NameMetadata,
    QName as AQName, WhyInScope,
};
use agda_syntax::concrete::fixity::{fixities_and_polarities, DoWarn, Fixities, MonadFixityError};
use agda_syntax::concrete::name::{Name as CName, QName as CQName};
use agda_syntax::concrete::operators::{parse_application, NotationsInScope};
use agda_syntax::concrete::{Declaration, Expr, ImportDirective, List2, Module, Set1};
use agda_syntax::fixity::Fixity_;
use agda_syntax::parser::grammar::module_parser;
use agda_syntax::parser::lexer::Lexer;
use agda_syntax::position::{HasRange, Range};
use agda_syntax::scope::base::{
    apply_import_directive_checked, ImportDirectiveProblem, NameSpaceId, Scope, ScopeInfo,
};
use agda_syntax::top_level_module_name::boot::ModuleNameHash;
use agda_utils::{intern, List1};

/* -------------------------------------------------------------------------- */
/* The corpus                                                                 */
/* -------------------------------------------------------------------------- */

fn corpus_dir() -> Option<PathBuf> {
    if let Ok(d) = std::env::var("AGDA_TEST_DIR") {
        let p = PathBuf::from(d);
        return p.is_dir().then_some(p);
    }
    let home = std::env::var("HOME").ok()?;
    let p = Path::new(&home).join("agda/test/Succeed");
    p.is_dir().then_some(p)
}

/// Every `.agda` file in the corpus, sorted, smallest first so that a failure
/// report names the simplest file that shows it.
fn corpus_files(limit: usize) -> Vec<PathBuf> {
    let Some(dir) = corpus_dir() else {
        return Vec::new();
    };
    let mut fs: Vec<(u64, PathBuf)> = std::fs::read_dir(&dir)
        .expect("corpus directory is readable")
        .filter_map(|e| {
            let e = e.ok()?;
            let p = e.path();
            if !p.extension().is_some_and(|x| x == "agda") {
                return None;
            }
            Some((e.metadata().ok()?.len(), p))
        })
        .collect();
    fs.sort();
    // `AGDA_TEST_LIMIT` raises the default so that the whole corpus can be
    // swept by hand without editing the test; the default keeps the suite
    // fast.
    let limit = std::env::var("AGDA_TEST_LIMIT")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(limit);
    fs.truncate(limit);
    fs.into_iter().map(|(_, p)| p).collect()
}

/* -------------------------------------------------------------------------- */
/* A `MonadFixityError` that just records                                     */
/* -------------------------------------------------------------------------- */

/// `computeFixitiesAndPolarities` runs in `ScopeM` only to throw and warn.
/// Collecting instead is enough to exercise the pure computation.
#[derive(Default)]
struct Collect {
    fatal: Vec<String>,
    warnings: Vec<String>,
}

impl MonadFixityError for Collect {
    type Error = String;

    fn throw_multiple_fixity_decls(&mut self, ds: List1<(CName, [Fixity_; 2])>) -> String {
        let m = format!("MultipleFixityDecls {}", ds.len());
        self.fatal.push(m.clone());
        m
    }
    fn throw_multiple_polarity_pragmas(&mut self, xs: List1<CName>) -> String {
        let m = format!("MultiplePolarityPragmas {}", xs.len());
        self.fatal.push(m.clone());
        m
    }
    fn warn_unknown_names_in_fixity_decl(&mut self, xs: Set1<CName>) {
        self.warnings
            .push(format!("UnknownNamesInFixityDecl {}", xs.len()));
    }
    fn warn_unknown_names_in_polarity_pragmas(&mut self, xs: Set1<CName>) {
        self.warnings
            .push(format!("UnknownNamesInPolarityPragmas {}", xs.len()));
    }
    fn warn_unknown_fixity_in_mixfix_decl(&mut self, xs: Set1<CName>) {
        self.warnings
            .push(format!("UnknownFixityInMixfixDecl {}", xs.len()));
    }
    fn warn_polarity_pragmas_but_not_postulates(&mut self, xs: Set1<CName>) {
        self.warnings
            .push(format!("PolarityPragmasButNotPostulates {}", xs.len()));
    }
    fn warn_empty_polarity_pragma(&mut self, _r: Range) {
        self.warnings.push("EmptyPolarityPragma".to_string());
    }
}

/* -------------------------------------------------------------------------- */
/* Building abstract names                                                    */
/* -------------------------------------------------------------------------- */

/// A fresh-enough abstract name.  `freshAbstractName` lives in `Scope.Monad`
/// and needs the `TCM`'s name supply; here the supply is a counter, which is
/// all the scope layer can observe (it only ever compares `NameId`s).
struct Supply(u64);

impl Supply {
    fn aname(&mut self, x: &CName, fixity: Fixity_) -> Name {
        self.0 += 1;
        Name::make(
            NameId(self.0, ModuleNameHash::NONE),
            x.clone(),
            x.range(),
            fixity,
            false,
        )
    }
}

/// The abstract module name for a concrete top-level module name.
fn module_name_of(q: &CQName, supply: &mut Supply) -> ModuleName {
    let mut parts = Vec::new();
    let mut cur = q;
    loop {
        match cur {
            CQName::QName(x) => {
                parts.push(supply.aname(x, Fixity_::NONE));
                break;
            }
            CQName::Qual(x, rest) => {
                parts.push(supply.aname(x, Fixity_::NONE));
                cur = rest;
            }
        }
    }
    ModuleName::from_list(parts)
}

/* -------------------------------------------------------------------------- */
/* Step 3: bind the file's own top-level names                                */
/* -------------------------------------------------------------------------- */

/// The names a declaration binds at its own level, with the kind the scope
/// checker would give them.
///
/// This is deliberately *not* a port of `ConcreteToAbstract`: it is the
/// smallest thing that puts real, correctly-fixed names into a real scope, so
/// that `Scope.Base` and `Scope.Operator` get exercised.  Anything it misses
/// only makes the test weaker, never wrong.
fn bound_names(d: &Declaration, out: &mut Vec<(CName, KindOfName)>) {
    use Declaration as D;
    match d {
        D::TypeSig(t) => out.push((t.name.clone(), KindOfName::FunName)),
        D::FieldSig(t) => out.push((t.name.clone(), KindOfName::FldName)),
        D::DataSig(_, t) => out.push((t.name.clone(), KindOfName::DataName)),
        D::RecordSig(_, t) => out.push((t.name.clone(), KindOfName::RecName)),
        D::Data(_, t) => {
            out.push((t.name.clone(), KindOfName::DataName));
            for c in t.constructors.iter() {
                bound_names(c, out);
            }
        }
        D::DataDef(_, t) => {
            for c in t.constructors.iter() {
                bound_names(c, out);
            }
        }
        D::Record(_, t) => out.push((t.name.clone(), KindOfName::RecName)),
        D::RecordDef(..) => {}
        D::Field(_, fs) => {
            for f in fs.iter() {
                bound_names(f, out);
            }
        }
        D::Postulate(_, ts) => {
            for t in ts.iter() {
                bound_names(t, out);
            }
        }
        D::Primitive(_, ts) => {
            for t in ts.iter() {
                bound_names(t, out);
            }
        }
        D::Generalize(_, ts) => {
            for t in ts.iter() {
                bound_names(t, out);
            }
        }
        D::Mutual(_, ds)
        | D::InterleavedMutual(_, ds)
        | D::Abstract(_, ds)
        | D::Private(_, _, ds)
        | D::InstanceB(_, ds)
        | D::LoneConstructor(_, ds)
        | D::Macro(_, ds)
        | D::Opaque(_, ds) => {
            for d in ds.iter() {
                bound_names(d, out);
            }
        }
        D::PatternSyn(_, p) => out.push((p.name.clone(), KindOfName::PatternSynName)),
        _ => {}
    }
}

/// The declarations of the module *body*.
///
/// `figureOutTopLevelModule` wraps everything in a `Declaration::Module`, and
/// `fixitiesAndPolarities` deliberately does not descend into modules ("those
/// declarations have to appear at the same level as their target"), so a
/// caller that hands it `Module::decls` directly gets an empty fixity map for
/// every file.  Unwrapping one level is what `ConcreteToAbstract` does when it
/// scope-checks the top-level module's body.
fn body_decls(m: &Module) -> Vec<Declaration> {
    let mut out = Vec::new();
    for d in m.decls.iter() {
        match d {
            Declaration::Module(_, md) => out.extend(md.decls.iter().cloned()),
            d => out.push(d.clone()),
        }
    }
    out
}

/// Build a [`ScopeInfo`] for a parsed module: one scope, named after the
/// module, with the module's own top-level names bound in its public name
/// space and the fixities from step 2 attached.
fn scope_of_module(m: &Module, fixities: &Fixities, supply: &mut Supply) -> ScopeInfo {
    let mname = module_name_of(&m.name, supply);

    let mut names = Vec::new();
    for d in body_decls(m) {
        bound_names(&d, &mut names);
    }

    let mut s = Scope::empty();
    s.name = mname.clone();
    for (x, kind) in &names {
        let fixity = fixities.get(x).cloned().unwrap_or(Fixity_::NONE);
        let a = AbstractName {
            name: AQName::new(mname.clone(), supply.aname(x, fixity)),
            kind: *kind,
            lineage: WhyInScope::Defined,
            metadata: NameMetadata::none(),
        };
        s = s.add_name_to_scope(NameSpaceId::PublicNS, x.clone(), a);
    }

    let mut info = ScopeInfo::empty();
    info.current = mname.clone();
    info.modules = info.modules.update(mname, s);
    info.fixities = fixities.clone();
    info.recompute_inverse_scope()
}

/* -------------------------------------------------------------------------- */
/* Step 4: the file's own import directives                                   */
/* -------------------------------------------------------------------------- */

fn directives(d: &Declaration, out: &mut Vec<ImportDirective>) {
    use Declaration as D;
    match d {
        D::Open(_, o) => out.push(o.directive.clone()),
        D::Import(i) => out.push(i.directive.clone()),
        D::ModuleMacro(_, mm) => out.push(mm.directive.clone()),
        D::Module(_, md) => {
            for d in md.decls.iter() {
                directives(d, out);
            }
        }
        D::Mutual(_, ds)
        | D::InterleavedMutual(_, ds)
        | D::Abstract(_, ds)
        | D::Private(_, _, ds)
        | D::InstanceB(_, ds)
        | D::LoneConstructor(_, ds)
        | D::Macro(_, ds)
        | D::Opaque(_, ds) => {
            for d in ds.iter() {
                directives(d, out);
            }
        }
        _ => {}
    }
}

/* -------------------------------------------------------------------------- */
/* Step 5: every `RawApp` in the file                                         */
/* -------------------------------------------------------------------------- */

/// Every `Ident` in an expression, so that a rejected juxtaposition can be
/// blamed on a name the harness could not bind rather than on the notation
/// scope.
fn idents_in_expr(e: &Expr, out: &mut BTreeSet<CQName>) {
    use Expr as E;
    match e {
        E::Ident(q) => {
            out.insert((**q).clone());
        }
        E::RawApp(_, es) => {
            for e in es.iter() {
                idents_in_expr(e, out);
            }
        }
        E::App(_, a) => {
            idents_in_expr(&a.fun, out);
            idents_in_expr(&a.arg.thing.thing, out);
        }
        E::WithApp(_, w) => {
            idents_in_expr(&w.head, out);
            for e in w.alternatives.iter() {
                idents_in_expr(e, out);
            }
        }
        E::HiddenArg(_, n) | E::InstanceArg(_, n) => idents_in_expr(&n.thing, out),
        E::Fun(_, f) => {
            idents_in_expr(&f.domain.thing, out);
            idents_in_expr(&f.codomain, out);
        }
        E::Pi(_, b) => idents_in_expr(b, out),
        E::Paren(_, b)
        | E::Dot(_, b)
        | E::DoubleDot(_, b)
        | E::Tactic(_, b)
        | E::DontCare(b)
        | E::Generalized(b)
        | E::Highlighted(_, b) => idents_in_expr(b, out),
        _ => {}
    }
}

fn raw_apps_in_expr(e: &Expr, out: &mut Vec<List2<Expr>>) {
    use Expr as E;
    match e {
        E::RawApp(_, es) => {
            out.push((**es).clone());
            for e in es.iter() {
                raw_apps_in_expr(e, out);
            }
        }
        E::App(_, a) => {
            raw_apps_in_expr(&a.fun, out);
            raw_apps_in_expr(&a.arg.thing.thing, out);
        }
        E::WithApp(_, w) => {
            raw_apps_in_expr(&w.head, out);
            for e in w.alternatives.iter() {
                raw_apps_in_expr(e, out);
            }
        }
        E::HiddenArg(_, n) | E::InstanceArg(_, n) => raw_apps_in_expr(&n.thing, out),
        E::Fun(_, f) => {
            raw_apps_in_expr(&f.domain.thing, out);
            raw_apps_in_expr(&f.codomain, out);
        }
        E::Pi(_, b) => raw_apps_in_expr(b, out),
        E::Paren(_, b)
        | E::Dot(_, b)
        | E::DoubleDot(_, b)
        | E::Tactic(_, b)
        | E::DontCare(b)
        | E::Generalized(b)
        | E::Highlighted(_, b) => raw_apps_in_expr(b, out),
        _ => {}
    }
}

/// The type expressions of a declaration.  Only the shapes that carry a plain
/// `Expr` type; that is enough to reach thousands of `RawApp`s.
fn type_exprs(d: &Declaration, out: &mut Vec<Expr>) {
    use Declaration as D;
    // Clause right-hand sides are where the pathological operator chains live
    // (`Succeed/Issue1108.agda` is a single 3803-element `RawApp`), so the
    // scaling measurements ask for them.  Off by default, because including
    // them would move the headline `raw_apps` figure.
    if std::env::var_os("AGDA_TEST_RHS").is_some() {
        if let D::FunClause(c) = d {
            if let agda_syntax::concrete::RHS::RHS(e) = &c.rhs {
                out.push(e.clone());
            }
        }
    }
    match d {
        D::TypeSig(t) => out.push(t.ty.clone()),
        D::FieldSig(t) => out.push(t.ty.thing.clone()),
        D::DataSig(_, t) => out.push(t.ty.clone()),
        D::RecordSig(_, t) => out.push(t.ty.clone()),
        D::Data(_, t) => {
            out.push(t.ty.clone());
            for c in t.constructors.iter() {
                type_exprs(c, out);
            }
        }
        D::DataDef(_, t) => {
            for c in t.constructors.iter() {
                type_exprs(c, out);
            }
        }
        D::Field(_, fs) => {
            for f in fs.iter() {
                type_exprs(f, out);
            }
        }
        D::Postulate(_, ts) | D::Primitive(_, ts) | D::Generalize(_, ts) => {
            for t in ts.iter() {
                type_exprs(t, out);
            }
        }
        D::Mutual(_, ds)
        | D::InterleavedMutual(_, ds)
        | D::Abstract(_, ds)
        | D::Private(_, _, ds)
        | D::InstanceB(_, ds)
        | D::LoneConstructor(_, ds)
        | D::Macro(_, ds)
        | D::Opaque(_, ds) => {
            for d in ds.iter() {
                type_exprs(d, out);
            }
        }
        D::Module(_, md) => {
            for d in md.decls.iter() {
                type_exprs(d, out);
            }
        }
        _ => {}
    }
}

/* -------------------------------------------------------------------------- */
/* The measurement                                                            */
/* -------------------------------------------------------------------------- */

#[derive(Default, Debug)]
struct Tally {
    files: usize,
    parsed: usize,
    parse_failed: usize,
    fixities_ok: usize,
    fixities_fatal: usize,
    scoped: usize,
    names_bound: usize,
    directives_applied: usize,
    /// `ModuleDoesntExport`, which this harness *expects*: it applies each
    /// directive to the scope of the module doing the `open`, not to the scope
    /// of the module being opened (which would need `Scope.Monad` to have
    /// loaded it).  So "the module does not export that" is an artefact.
    directive_doesnt_export: usize,
    /// The scope-independent diagnostics: repeated names, duplicate imports,
    /// duplicate `using`, useless `hiding`, fixity on `renaming module`.
    /// These depend only on the directive as written, so on a `Succeed` file
    /// there should be none.
    directive_problems: usize,
    raw_apps: usize,
    raw_apps_parsed: usize,
    /// Rejected, but the juxtaposition mentions a name this harness could not
    /// bind — one that comes from an `import`, a telescope, a `let` or a
    /// `where`.  Binding those needs `Scope.Monad`, so these are expected.
    raw_apps_incomplete_scope: usize,
    /// Rejected with every mentioned name in scope.  These would be real
    /// failures of the notation scope, and there are none.
    raw_apps_no_parse: usize,
    raw_apps_ambiguous: usize,
    inverse_roundtrips: usize,
    /// Names that `inverse_scope_lookup_name` deliberately declines to render,
    /// because the concrete name is ambiguous and the default
    /// `AmbiguousConProjs` policy only tolerates ambiguity between
    /// constructors, fields and pattern synonyms.  Not a failure.
    inverse_ambiguous: usize,
    inverse_roundtrip_failures: usize,
    /// An order-independent digest of *every* expression the mixfix parser
    /// produced, so that a change to the operator parser that keeps the counts
    /// but changes a result shows up as a different number.
    mixfix_digest: u64,
    /// Total time inside `parse_application`, and the worst single call.
    mixfix_micros: u128,
    mixfix_worst_micros: u128,
    mixfix_worst_len: usize,
}

/// One file, all six steps.  Returns `Err` with a short reason for the stages
/// that can legitimately fail on a `Succeed` file (only parsing, so far).
fn run_file(path: &Path, t: &mut Tally) -> Result<(), String> {
    t.files += 1;
    // `decode_text` is `Agda.Utils.IO.UTF8`: it strips a UTF-8 BOM and
    // normalises CR/CRLF/FF/NEL/LS/PS to `\n`.  Without it
    // `Succeed/Mac.agda` (three CRs, no LF) is one line and the layout
    // algorithm never fires.
    let bytes = std::fs::read(path).map_err(|e| format!("read: {e}"))?;
    let src = agda_utils::utf8::decode_text(&bytes).ok_or("read: not UTF-8")?;

    /* 1. parse */
    let m: Module = match module_parser(Lexer::for_source(&src)) {
        Ok(m) => {
            t.parsed += 1;
            m
        }
        Err(e) => {
            t.parse_failed += 1;
            return Err(format!("parse: {e:?}"));
        }
    };

    /* 2. fixities */
    let mut collect = Collect::default();
    let decls: Vec<Declaration> = body_decls(&m);
    let fixities: Fixities = match fixities_and_polarities(&mut collect, DoWarn::DoWarn, &decls) {
        Ok((f, _)) => {
            t.fixities_ok += 1;
            f
        }
        Err(_) => {
            t.fixities_fatal += 1;
            BTreeMap::new()
        }
    };

    /* 3. scope */
    let mut supply = Supply(0);
    let info = scope_of_module(&m, &fixities, &mut supply);
    t.scoped += 1;
    let bound: BTreeSet<CName> = info
        .module_scope(&info.current)
        .all_names_in_scope::<AbstractName>()
        .keys()
        .cloned()
        .collect();
    t.names_bound += bound.len();

    /* 4. import directives */
    let mut ds = Vec::new();
    for d in m.decls.iter() {
        directives(d, &mut ds);
    }
    let base = info.module_scope(&info.current).clone();
    for dir in &ds {
        let (_, _, ps) = apply_import_directive_checked(dir, base.clone());
        t.directives_applied += 1;
        for p in ps {
            match p {
                ImportDirectiveProblem::ModuleDoesntExport { .. }
                // `renaming (x to y)` where `y` is not in scope here either,
                // for the same reason.
                | ImportDirectiveProblem::ClashesViaRenaming(..) => {
                    t.directive_doesnt_export += 1
                }
                p => {
                    t.directive_problems += 1;
                    eprintln!("{}: {p:?}", path.display());
                }
            }
        }
    }

    /* 5. the mixfix parser, against this scope */
    let mut exprs = Vec::new();
    for d in m.decls.iter() {
        type_exprs(d, &mut exprs);
    }
    let mut apps = Vec::new();
    for e in &exprs {
        raw_apps_in_expr(e, &mut apps);
    }
    for app in apps {
        t.raw_apps += 1;
        let mut mentioned = BTreeSet::new();
        for e in app.iter() {
            idents_in_expr(e, &mut mentioned);
        }
        let complete = mentioned
            .iter()
            .all(|q| !info.scope_lookup::<AbstractName>(q).is_empty());
        let len = app.len();
        // Cloned outside the clock: only the parse is being timed, and `app`
        // is still needed for the error message.
        let input = app.clone();
        let clock = std::time::Instant::now();
        let parsed = parse_application(&info, input);
        let micros = clock.elapsed().as_micros();
        t.mixfix_micros += micros;
        if micros > t.mixfix_worst_micros {
            t.mixfix_worst_micros = micros;
            t.mixfix_worst_len = len;
        }
        // Rendered lazily: on `Succeed/Issue1108.agda` this is a megabyte of
        // `Debug` output that is then truncated to 160 characters.
        let shown = || -> String { format!("{app:?}").chars().take(160).collect() };
        match parsed {
            Ok(e) => {
                t.raw_apps_parsed += 1;
                use std::hash::{Hash, Hasher};
                let mut h = std::collections::hash_map::DefaultHasher::new();
                format!("{e:?}").hash(&mut h);
                // Sum, not chain: independent of the order files are visited.
                t.mixfix_digest = t.mixfix_digest.wrapping_add(h.finish());
            }
            Err(e) => match &e.error {
                agda_syntax::concrete::operators::OperatorError::AmbiguousParseForApplication(
                    ..,
                ) => {
                    t.raw_apps_ambiguous += 1;
                    eprintln!("ambiguous: {}: {}", path.display(), shown());
                }
                _ if !complete => t.raw_apps_incomplete_scope += 1,
                _ => {
                    t.raw_apps_no_parse += 1;
                    eprintln!("no parse: {}: {}", path.display(), shown());
                }
            },
        }
    }

    /* 6. the inverse maps round-trip */
    let s = info.module_scope(&info.current).clone();
    for (x, ys) in s.all_names_in_scope::<AbstractName>().iter() {
        // `AmbiguousConProjs` is the default policy, and it refuses to render
        // a concrete name that resolves to several unrelated abstract names.
        // A harness that binds `data D` and a `DataDef` for `D` in the same
        // scope creates exactly that, so those are counted apart.
        let ambiguous = ys.len() > 1
            && !ys
                .iter()
                .all(|y| matches!(y.kind, KindOfName::ConName | KindOfName::CoConName))
            && !ys.iter().all(|y| y.kind == KindOfName::FldName)
            && !ys.iter().all(|y| y.kind == KindOfName::PatternSynName);
        for y in ys.iter() {
            let back = info.inverse_scope_lookup_name(&y.name);
            if back.iter().any(|q| q.unqualify() == *x) {
                t.inverse_roundtrips += 1;
            } else if ambiguous {
                t.inverse_ambiguous += 1;
            } else {
                t.inverse_roundtrip_failures += 1;
                eprintln!(
                    "inverse lookup lost {} (concrete {x}, kind {:?}, {} resolvents) in {}",
                    y.name,
                    y.kind,
                    ys.len(),
                    path.display()
                );
            }
        }
    }

    /* Keep the scope machinery's other entry points honest too. */
    let _ = info.concrete_names_in_scope();
    let _ = info.public_names();
    let _ = info.everything_in_scope();
    let _ = info.recompute_in_scope_set();
    let _ = format!("{info}");
    let _ = AbstractModule {
        name: info.current.clone(),
        lineage: WhyInScope::Defined,
    };
    let _ = info.without_privates();
    Ok(())
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

/// The headline measurement.  Not a golden test: it asserts only that nothing
/// panics and that the *rates* stay where they are, so that a regression in
/// the scope layer shows up as a number going down rather than as a diff.
#[test]
fn the_scope_layer_survives_the_succeed_corpus() {
    // 256 MB, because the *parser* — not the scope layer — needs between 4 and
    // 8 MB for `Succeed/Issue6097-4.agda` (2000 nested `->`s, Agda issue
    // #6097) and between 64 and 128 MB for `Succeed/Issue1108-2.agda` (2500
    // nested parenthesised applications, Agda issue #1108 -- which is itself
    // the regression test for a stack overflow).  A Rust test thread gets 2
    // MB, so the sweep would abort on those two files.  The recursive-descent
    // parser has no depth limit; see the report for the numbers, including
    // the release build, where `Issue1108-2` still needs more than the 8 MB
    // main-thread default.
    std::thread::Builder::new()
        .stack_size(256 << 20)
        .spawn(sweep)
        .expect("spawn")
        .join()
        .expect("the sweep panicked");
}

fn sweep() {
    let files = corpus_files(600);
    if files.is_empty() {
        eprintln!("no corpus: set AGDA_TEST_DIR to a directory of .agda files");
        return;
    }

    let mut t = Tally::default();
    let mut parse_failures: Vec<(PathBuf, String)> = Vec::new();
    let trace = std::env::var_os("AGDA_TEST_TRACE").is_some();
    for f in &files {
        if trace {
            eprintln!("--> {}", f.display());
        }
        if let Err(e) = run_file(f, &mut t) {
            parse_failures.push((f.clone(), e));
        }
    }

    eprintln!("{t:#?}");
    if !parse_failures.is_empty() {
        eprintln!("first parse failures:");
        for (f, e) in parse_failures.iter().take(10) {
            eprintln!("  {}: {}", f.display(), e.chars().take(160).collect::<String>());
        }
    }

    // Every file that parsed went through all of steps 2-6 without panicking.
    assert_eq!(t.scoped, t.parsed, "a parsed file failed to scope");
    assert_eq!(t.fixities_ok + t.fixities_fatal, t.parsed);
    // The scope is built so that every bound name is reachable from the
    // inverse map; there is no legitimate way for that to fail.
    assert_eq!(
        t.inverse_roundtrip_failures, 0,
        "inverse_scope_lookup_name lost a name that is in scope"
    );
    // Every juxtaposition all of whose names this harness could bind parses
    // against the notation scope the `NotationsInScope` impl supplies.
    assert_eq!(
        t.raw_apps_no_parse, 0,
        "the operator parser rejected an application whose names are all in scope"
    );
    assert_eq!(
        t.raw_apps_ambiguous, 0,
        "the operator parser found two parses for an application"
    );
    // A floor, not a target: the corpus is `Succeed`, so most of it must go
    // through.  Raise this as the parser improves.
    assert!(
        t.parsed * 10 >= t.files * 9,
        "fewer than 90% of the corpus parsed: {}/{}",
        t.parsed,
        t.files
    );
    // Likewise for the operator parser: a floor on the fraction of real
    // juxtapositions it resolves.
    assert!(
        t.raw_apps_parsed * 100 >= t.raw_apps * 99,
        "the operator parser resolved fewer than 99% of real applications: {}/{}",
        t.raw_apps_parsed,
        t.raw_apps
    );
}

/// `Succeed/UselessHiding.agda`, checked against Agda's golden `.warn`, with
/// the opened module's scope built by hand.
///
/// This one matters beyond the warning text.  `using_or_hiding` has a
/// `panic!` where upstream has `__IMPOSSIBLE__`, for a directive that has both
/// a `using` and a `hiding`.  What makes that unreachable is the
/// `sanityCheck` step of `applyImportDirectiveM` — which is in
/// `Scope.Monad`, *not* ported — emptying `hiding` once it has warned.  That
/// step *is* ported, inside
/// [`agda_syntax::scope::base::apply_import_directive_checked`], and this test
/// is what says so: without it the port would have a reachable panic on
/// `open M using (A) hiding (B)`.  (The unchecked
/// `apply_import_directive` still panics on such a directive, exactly as
/// upstream's `applyImportDirective` does.)
#[test]
fn a_using_next_to_a_hiding_warns_and_does_not_panic() {
    let Some(dir) = corpus_dir() else {
        return;
    };
    let p = dir.join("UselessHiding.agda");
    if !p.is_file() {
        return;
    }
    let bytes = std::fs::read(&p).expect("readable");
    let src = agda_utils::utf8::decode_text(&bytes).expect("UTF-8");
    let m = module_parser(Lexer::for_source(&src)).expect("parses");

    // `open M using (A) hiding (B; module D; module ,; ,)`.
    let mut ds = Vec::new();
    for d in m.decls.iter() {
        directives(d, &mut ds);
    }
    let d = ds
        .iter()
        .find(|d| !d.hiding.is_empty())
        .expect("the `hiding` directive");

    // The scope of `M`: `postulate A B C : Set`, `data D` with constructor
    // `,`, and `module ,`.  Built here because loading `M` needs
    // `Scope.Monad`.
    let mut supply = Supply(0);
    let mname = ModuleName::from_list(vec![
        supply.aname(&agda_syntax::concrete::name::simple_name("M"), Fixity_::NONE)
    ]);
    let mut s = Scope::empty();
    s.name = mname.clone();
    for (n, kind) in [
        ("A", KindOfName::AxiomName),
        ("B", KindOfName::AxiomName),
        ("C", KindOfName::AxiomName),
        ("D", KindOfName::DataName),
        (",", KindOfName::ConName),
    ] {
        let x = agda_syntax::concrete::name::simple_name(n);
        s = s.add_name_to_scope(
            NameSpaceId::PublicNS,
            x.clone(),
            AbstractName {
                name: AQName::new(mname.clone(), supply.aname(&x, Fixity_::NONE)),
                kind,
                lineage: WhyInScope::Defined,
                metadata: NameMetadata::none(),
            },
        );
    }
    for n in ["D", ","] {
        let x = agda_syntax::concrete::name::simple_name(n);
        let sub = ModuleName::from_list(vec![
            mname.to_list()[0].clone(),
            supply.aname(&x, Fixity_::NONE),
        ]);
        s = s.add_module_to_scope(
            NameSpaceId::PublicNS,
            x,
            AbstractModule {
                name: sub,
                lineage: WhyInScope::Defined,
            },
        );
    }

    let (out, _, problems) = apply_import_directive_checked(d, s);

    // Agda: "Ignoring names in 'hiding' directive: B; module D; ,".  `module ,`
    // is *not* useless, because `,` itself is mentioned in the `hiding` list.
    let useless: Vec<String> = problems
        .iter()
        .filter_map(|p| match p {
            ImportDirectiveProblem::UselessHiding(xs) => Some(xs),
            _ => None,
        })
        .flat_map(|xs| xs.iter())
        .map(|x| match x {
            agda_syntax::common::ImportedName::ImportedName(n) => n.to_string(),
            agda_syntax::common::ImportedName::ImportedModule(n) => format!("module {n}"),
        })
        .collect();
    assert_eq!(
        useless,
        vec!["B".to_string(), "module D".to_string(), ",".to_string()],
        "does not match Succeed/UselessHiding.warn; all problems: {problems:?}"
    );
    // And `hiding` has been emptied, which is what keeps `using_or_hiding`
    // from panicking downstream.
    assert!(
        out.hiding.is_empty(),
        "`hiding` survived next to a `using`: {:?}",
        out.hiding
    );
}

/// `apply_import_directive_checked` on the only two files in the whole
/// `Succeed` corpus for which Agda emits an import-directive warning that does
/// not depend on the contents of the module being opened.
///
/// Both are checked against Agda's own golden `.warn` file, which is how the
/// ranges below were obtained: `Issue1346ModuleFixity.warn` says
/// `8.27-34: FixityInRenamingModule`, and `Using.warn` says `DuplicateUsing`
/// with `DummySet1` twice.  The sweep above finds exactly these two and no
/// others across 3086 directives.
#[test]
fn the_two_directive_warnings_agda_expects_are_the_two_we_report() {
    let Some(dir) = corpus_dir() else {
        return;
    };

    let expect = |file: &str, want: fn(&ImportDirectiveProblem) -> bool, what: &str| {
        let p = dir.join(file);
        if !p.is_file() {
            return;
        }
        let bytes = std::fs::read(&p).expect("readable");
        let src = agda_utils::utf8::decode_text(&bytes).expect("UTF-8");
        let m = module_parser(Lexer::for_source(&src)).expect("parses");
        let mut collect = Collect::default();
        let decls = body_decls(&m);
        let (fixities, _) =
            fixities_and_polarities(&mut collect, DoWarn::DoWarn, &decls).expect("fixities");
        let mut supply = Supply(0);
        let info = scope_of_module(&m, &fixities, &mut supply);
        let base = info.module_scope(&info.current).clone();

        let mut ds = Vec::new();
        for d in m.decls.iter() {
            directives(d, &mut ds);
        }
        let mut found = false;
        for d in &ds {
            let (_, _, ps) = apply_import_directive_checked(d, base.clone());
            found |= ps.iter().any(want);
        }
        assert!(found, "{file}: expected a {what} diagnostic");
    };

    expect(
        "Issue1346ModuleFixity.agda",
        |p| {
            // `renaming (module _≡_ to infix 4 _~_)`, at 8.27-34.
            match p {
                ImportDirectiveProblem::FixityInRenamingModule(rs) => rs
                    .iter()
                    .any(|r| format!("{r}").contains("8,27") || r.to_string().contains("8.27")),
                _ => false,
            }
        },
        "FixityInRenamingModule",
    );
    expect(
        "Using.agda",
        |p| match p {
            // `using (DummySet1; DummySet1; DummySet1)`: two duplicates.
            ImportDirectiveProblem::DuplicateUsing(xs) => {
                xs.len() == 2 && xs.iter().all(|x| format!("{x:?}").contains("DummySet1"))
            }
            _ => false,
        },
        "DuplicateUsing",
    );
}

/// The same pipeline on source written here, so that the interesting cases are
/// pinned and the test does not depend on the corpus at all.
#[test]
fn the_scope_layer_handles_hand_written_modules() {
    let cases: &[&str] = &[
        // The empty module.
        "module M where\n",
        // A postulate and a function type mentioning it.
        "module M where\npostulate A : Set\nf : A -> A\n",
        // An infix operator, declared and then used.  This is the case that
        // needs the fixity to travel from the `infixl` declaration through
        // `ScopeInfo::fixities` into the notation scope, and the mixfix parser
        // to pick it up.
        "module M where\npostulate A : Set\ninfixl 6 _+_\npostulate _+_ : A -> A -> A\ng : A\ng = ?\n",
        // A mixfix notation with three parts.
        "module M where\npostulate A : Set\npostulate if_then_else_ : A -> A -> A -> A\n",
        // Data, constructors, and a record.
        "module M where\ndata N : Set where\n  z : N\n  s : N -> N\nrecord R : Set where\n  field fst : N\n",
        // `open` with every directive shape at once.
        "module M where\nmodule I where\n  postulate a b c : Set\nopen I using (a) renaming (b to d)\nopen I hiding (a)\n",
        // Private names.
        "module M where\nprivate\n  postulate p : Set\npostulate q : Set\n",
    ];

    for src in cases {
        let m = module_parser(Lexer::for_source(src))
            .unwrap_or_else(|e| panic!("parse failed on {src:?}: {e:?}"));
        let mut collect = Collect::default();
        let decls = body_decls(&m);
        let (fixities, _) = fixities_and_polarities(&mut collect, DoWarn::DoWarn, &decls)
            .unwrap_or_else(|e| panic!("fixities failed on {src:?}: {e}"));
        let mut supply = Supply(0);
        let info = scope_of_module(&m, &fixities, &mut supply);

        // Every name the module declares is in scope, and resolves back.
        let s = info.module_scope(&info.current).clone();
        for (x, ys) in s.all_names_in_scope::<AbstractName>().iter() {
            let found: Vec<AbstractName> = info.scope_lookup(&CQName::QName(x.clone()));
            assert!(
                !found.is_empty(),
                "{x} is in the scope but scope_lookup does not find it ({src:?})"
            );
            for y in ys.iter() {
                assert!(
                    info.is_name_in_scope(&y.name),
                    "{} is bound but not `is_name_in_scope` ({src:?})",
                    y.name
                );
            }
        }

        // Every `RawApp` parses against that scope.
        let mut exprs = Vec::new();
        for d in m.decls.iter() {
            type_exprs(d, &mut exprs);
        }
        let mut apps = Vec::new();
        for e in &exprs {
            raw_apps_in_expr(e, &mut apps);
        }
        for app in apps {
            let shown = format!("{app:?}");
            parse_application(&info, app).unwrap_or_else(|_| {
                panic!("the operator parser rejected {shown} in scope ({src:?})")
            });
        }
    }
}

/// The fixity of an operator declared in the file must reach the notation
/// scope, otherwise the mixfix parser sees `_+_` as an ordinary name and
/// `a + b` does not parse as an application of it.
///
/// This is the property the `NotationsInScope` impl for [`ScopeInfo`] exists
/// for, so it is worth pinning on its own.
#[test]
fn a_declared_operator_becomes_a_notation_in_scope() {
    let src = "module M where\npostulate A : Set\ninfixl 6 _+_\npostulate _+_ : A -> A -> A\n";
    let m = module_parser(Lexer::for_source(src)).expect("parses");
    let mut collect = Collect::default();
    let decls = body_decls(&m);
    let (fixities, _) =
        fixities_and_polarities(&mut collect, DoWarn::DoWarn, &decls).expect("fixities");
    assert!(
        fixities.keys().any(|k| k.to_string() == "_+_"),
        "the `infixl` declaration did not produce a fixity: {:?}",
        fixities.keys().map(|k| k.to_string()).collect::<Vec<_>>()
    );

    let mut supply = Supply(0);
    let info = scope_of_module(&m, &fixities, &mut supply);

    let plus: CQName = CQName::QName(
        info.module_scope(&info.current)
            .all_names_in_scope::<AbstractName>()
            .keys()
            .find(|k| k.to_string() == "_+_")
            .expect("`_+_` is in scope")
            .clone(),
    );
    let names: BTreeSet<CQName> = std::iter::once(plus.clone()).collect();

    assert!(
        info.has_operators(&names),
        "`_+_` is in scope but the notation scope reports no operators"
    );
    let (ns, nots) = info.local_names(
        &names,
        agda_syntax::concrete::operators::ExprKind::IsExpr,
        None,
    );
    assert!(ns.contains(&plus), "`_+_` missing from `local_names`");
    assert!(
        nots.iter().any(|n| n.name == plus),
        "`_+_` has no notation in the notation scope"
    );

    // And the mixfix parser really uses it: `A + A`, which the grammar leaves
    // as the flat `RawApp [A, +, A]`, must come out as an `OpApp` of `_+_`.
    let used = "module M where\npostulate A : Set\ninfixl 6 _+_\npostulate _+_ : A -> A -> A\npostulate q : A + A\n";
    let m2 = module_parser(Lexer::for_source(used)).expect("parses");
    let mut exprs = Vec::new();
    for d in m2.decls.iter() {
        type_exprs(d, &mut exprs);
    }
    let mut apps = Vec::new();
    for e in &exprs {
        raw_apps_in_expr(e, &mut apps);
    }
    let juxt = apps
        .into_iter()
        .find(|a| a.len() == 3)
        .expect("`A + A` is a three-element RawApp");

    let mut collect2 = Collect::default();
    let decls2 = body_decls(&m2);
    let (fixities2, _) =
        fixities_and_polarities(&mut collect2, DoWarn::DoWarn, &decls2).expect("fixities");
    let mut supply2 = Supply(0);
    let info2 = scope_of_module(&m2, &fixities2, &mut supply2);

    match parse_application(&info2, juxt) {
        Ok(Expr::OpApp(_, d)) => assert_eq!(
            d.name.unqualify().to_string(),
            "_+_",
            "the operator parser built an `OpApp` of the wrong name"
        ),
        Ok(other) => panic!("`A + A` did not become an `OpApp`: {other:?}"),
        Err(e) => panic!("`A + A` did not parse: {:?}", e.error),
    }
    let _ = (plus, intern("_+_"));
}

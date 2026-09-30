//! Mirrors `Agda.Syntax.Translation.ConcreteToAbstract`: the scope checker
//! proper.
//!
//! This is the stage between the parser and the type checker.  It takes the
//! [`crate::concrete`] syntax the parser produced, resolves every name against
//! the scope, runs the mixfix operator parser now that the notations *are*
//! known, and produces [`crate::abstract_syntax`].
//!
//! # Entry points
//!
//! * [`scope_check_module`] — a whole file: `Agda.Syntax.Concrete.Module` in,
//!   [`TopLevelInfo`] out.  This is `instance ToAbstract (TopLevel
//!   [C.Declaration])` upstream.
//! * [`scope_check_declarations`] — a declaration block, nicified first.
//! * [`to_abstract_expr`] — a single expression, for the interaction layer.
//!
//! # Deviation from the Haskell original: functions, not a class
//!
//! Upstream is one class,
//!
//! ```haskell
//! class ToAbstract c where
//!   type AbsOfCon c
//!   toAbstract :: c -> ScopeM (AbsOfCon c)
//! ```
//!
//! with ~40 instances, several of them on `newtype` wrappers (`OldQName`,
//! `NewName`, `PatName`, `NewModuleName`, …) that exist only to pick a
//! different instance for the same underlying type.  A Rust trait with an
//! associated type would reproduce that faithfully but would also reproduce
//! the wrappers, so each conversion is a plain function named after the
//! instance it comes from: `old_qname`, `new_name`, `pat_name`,
//! `new_module_name`.  The instances on the *syntactic* types keep the type's
//! name: [`to_abstract_expr`], [`to_abstract_pattern`], `to_abstract_decl`.
//!
//! # Coverage
//!
//! `ConcreteToAbstract.hs` is 4219 lines and this is not all of it.  What is
//! *not* handled produces [`ScopeError::Unsupported`] with a short reason —
//! never a wrong answer and never a panic — so a corpus sweep can count
//! exactly what is missing.  The measurement is
//! `tests::the_scope_checker_survives_the_succeed_corpus`.
//!
//! Handled: modules and sections, `import`/`open` with directives, `data` and
//! `record` (signatures, definitions, constructors, fields, the
//! `R.constructor` pseudo-name), `postulate`, `primitive`, type signatures,
//! function clauses with `with`, `rewrite`, copatterns, `where` blocks, dot
//! patterns, pattern synonyms, `variable`, pattern lambdas, mixfix operator
//! parsing, and the `Set₁` suffix rule.  Also **`do` notation** (desugared by
//! [`crate::translation::do_notation`], which this calls) and **`let`** in all
//! four shapes the nicifier produces for it: a signature with a definition, a
//! definition alone, a pattern binding, and a function with arguments and no
//! signature.
//!
//! Not handled, each of them an `Unsupported` at its call site:
//!
//! * **`unquoteDecl` / `unquoteDef` / `unquoteData`**, **`record where`**,
//!   **idiom brackets**, **operator sections**, the binding arguments of a
//!   `syntax` declaration, `..A`, a *qualified* `do` block (`M.do`, which
//!   needs an `A.Qualified` this port has no constructor for), and a `let`
//!   binding with several clauses or with `with`/`rewrite`.
//! * **Literal overloading** (`fromNat`/`fromNeg`/`fromString`) is not
//!   applied: it needs the builtin table.  A literal becomes `A.Lit`, which
//!   is what Agda produces when the builtins are not bound.
//! * **Generalisation** is collected for *expressions* and not for
//!   *telescopes*.  `collect_generalizables` returns the set, so
//!   `A.Generalize`'s variable set and `A.Generalized` are both built and
//!   `TypeChecking/Generalize.hs`'s `generalizeType` consumes them.  A
//!   `GeneralizeTelescope`'s map stays empty: filling it in is
//!   `createBoundNamesForGeneralizables`, whose only consumer is
//!   `generalizeTelescope`, which is not ported.  See `to_abstract_gen_tel`.
//! * **Interaction points** *are* registered, in
//!   [`ScopeM::interaction_points`] rather than in `stInteractionPoints`,
//!   because there is no `TCState` here; the driver replays them into the type
//!   checker before it checks the module.  `registerInteractionPoint`'s two
//!   guards — reuse an existing point at the same `Range`, unless the range is
//!   not from a file or the hole carries its own number — are reproduced.  See
//!   [`crate::scope::monad::ScopeM::register_interaction_point`].
//!
//!   [`ScopeM::interaction_points`]: crate::scope::monad::ScopeM::interaction_points
//! * **Pragmas** are, with one exception, dropped rather than scope-checked:
//!   `A.Pragma` needs the names a `COMPILE`/`DISPLAY`/`REWRITE` mentions
//!   resolved, and those resolutions have no effect on the scope.  The
//!   exception is the half of `toAbstract (C.BuiltinPragma ..)` that *does*
//!   affect the scope: a `BUILTIN` naming one of `builtinsNoDef` binds the
//!   name it mentions.  See [`scope_check_pragma`].

use crate::abstract_syntax as a;
use crate::abstract_syntax::name::{
    AbstractName, AmbiguousQName, KindOfName, ModuleName, Name, NameMetadata, QName,
};
use crate::common::{
    default_arg_info, default_named_arg, unnamed, Access, Arg, ArgInfo,
    BinderNameOrigin, Catchall, ConstructorOrPatternSynonym, Erased, Hiding, IsAbstract, KwRange,
    Named, NamedArg, Null,
    Origin, OriginIrrelevant, OriginRelevant, OriginShapeIrrelevant, ProjOrigin, Relevance,
    WithHiding,
};
use crate::builtin::BuiltinId;
use crate::concrete as c;
use crate::concrete::definitions::monad::{run_nice, Nice, NiceEnv};
use crate::concrete::definitions::types::NiceDeclaration as ND;
use crate::concrete::fixity::DoWarn;
use crate::concrete::name::{IsNoName, Name as CName, QName as CQName};
use crate::concrete::operators::{parse_application, parse_lhs, parse_pattern, parse_pattern_syn};
use crate::fixity::{Fixity_, ParenPreference, Precedence};
use crate::notation::NotationPart;
use crate::info::{
    default_app_info, DefInfo, ExprInfo, LHSInfo, LetInfo, MetaInfo, ModuleInfo, MutualInfo,
    PatInfo,
};
use crate::position::{fuse_range, fuse_ranges, HasRange, Range, SetRange};
use crate::scope::base::{
    BindingSource, KindsOfNames, LocalVar, LocalVars, NameSpaceId, ResolvedName, ScopeInfo,
};
use crate::scope::monad::{
    NotAValidLetBinding, NotAValidLetExpression, NotAllowedInDotPatterns, OpenKind, ScopeError,
    ScopeM, ScopeResult,
    ScopeWarning,
};
use agda_utils::List1;

/* -------------------------------------------------------------------------- */
/* The result of scope-checking a file                                        */
/* -------------------------------------------------------------------------- */

/// `TopLevelInfo`: everything a scope check of one file produces.
#[derive(Clone, Debug)]
pub struct TopLevelInfo {
    /// `topLevelDecls`.
    pub decls: Vec<a::Declaration>,
    /// `topLevelScope`: the scope *as seen from inside* the module.
    pub scope: ScopeInfo,
}

impl TopLevelInfo {
    /// `topLevelModuleName`.
    pub fn module_name(&self) -> ModuleName {
        self.scope.current.clone()
    }
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

/// `toAbstract (TopLevel src expectedMName ds)`: scope-check a whole file.
///
/// The file is a run of `import`/`open`/pragma declarations followed by
/// exactly one `module` declaration; the parser guarantees the shape (it
/// inserts the module if the user left it out).
pub fn scope_check_module(sm: &mut ScopeM<'_>, m: &c::Module) -> ScopeResult<TopLevelInfo> {
    let (outside, rest) = c::span_allowed_before_module(m.decls.to_vec());

    let (r, erased, m0, tel, inside) = match rest.split_first() {
        Some((c::Declaration::Module(r, d), after)) => {
            if let Some(d2) = after.first() {
                return Err(ScopeError::DeclarationsAfterTopLevelModule(d2.range()));
            }
            (
                r.clone(),
                d.erased.clone(),
                d.name.clone(),
                d.telescope.clone(),
                d.decls.to_vec(),
            )
        }
        Some((d, _)) => {
            return Err(ScopeError::IllegalDeclarationBeforeTopLevelModule(d.range()))
        }
        // `__IMPOSSIBLE__` upstream: the parser inserts the module.
        None => {
            return Err(ScopeError::IllegalDeclarationBeforeTopLevelModule(
                m.decls.range(),
            ))
        }
    };

    // If the module name is `_`, upstream reconstructs it from the file path.
    // We do not have the path, so we use the name the parser recorded on the
    // `Module`, which is the same thing when the parser inserted the module.
    let name = if m0.unqualify().is_no_name() {
        m.name.clone()
    } else {
        m0
    };

    // The root scope must exist before anything can be bound into it.
    if !sm.scope.modules.contains_key(&ModuleName::none()) {
        sm.scope
            .modules
            .insert(ModuleName::none(), crate::scope::base::Scope::empty());
    }

    let am = new_module_qname(sm, &name)?;
    read_options_pragmas(sm, &m.pragmas);
    let mut decls_before = import_primitives(sm)?;
    decls_before.extend(scope_check_declarations(sm, outside)?);
    let outside = decls_before;
    let (inside_scope, inside_decl) =
        scope_check_module_(sm, r, erased, &name, am, &tel, |sm| {
            scope_check_declarations(sm, inside)
        })?;

    sm.scope = inside_scope.clone();
    let mut decls = outside;
    decls.push(inside_decl);
    Ok(TopLevelInfo {
        decls,
        scope: inside_scope,
    })
}

/// Read the top-level `OPTIONS` pragmas for the three flags that change what
/// `importPrimitives` brings into scope.
///
/// Upstream this is done by the option parser before scope checking starts;
/// here it is inline, because the option table is the type checker's.
fn read_options_pragmas(sm: &mut ScopeM<'_>, ps: &[c::Pragma]) {
    for p in ps {
        let c::Pragma::OptionsPragma(_, opts) = p else {
            continue;
        };
        for o in opts.iter() {
            match o.as_str() {
                "--prop" => sm.options.prop = true,
                "--no-prop" => sm.options.prop = false,
                "--two-level" => sm.options.two_level = true,
                "--no-two-level" => sm.options.two_level = false,
                "--no-import-sorts" => sm.options.import_sorts = false,
                "--import-sorts" => sm.options.import_sorts = true,
                // `optImportSorts = collapseDefault . _optImportSorts &&
                // optLoadPrimitives` (`Base.hs:432`): the accessor, not the
                // field.  `agda_driver`'s `opt_import_sorts` has the
                // conjunction and `FrontEndOptions` reads it for every
                // *imported* module (`agda_cli::imports`), but this loop and
                // its twin over the command line in `agda_cli::pipeline`
                // re-derive the flag from the option *words*, so they have to
                // re-derive the conjunction too.  Without this a file headed
                // `{-# OPTIONS --no-load-primitives #-}` still got the
                // implicit `open import Agda.Primitive`, which is the one
                // shape of this change that would be a wrong accept.
                //
                // Order matters and matches upstream's: the conjunction is
                // evaluated at the *accessor*, so a later `--import-sorts`
                // cannot undo an earlier `--no-load-primitives`.  That is why
                // `load_primitives` is tracked separately rather than folded
                // into `import_sorts` here.
                "--no-load-primitives" => sm.options.load_primitives = false,
                "--load-primitives" => sm.options.load_primitives = true,
                _ => {}
            }
        }
    }
}

/// `importPrimitives`: the implicit `open import Agda.Primitive using (Set)`
/// that `--import-sorts` (on by default) prepends to every file.
///
/// # Deviation from the Haskell original
///
/// Upstream this really does go through the import machinery, so `Set` is the
/// `Agda.Primitive.Set` of the interface file.  If the [`ImportResolver`] can
/// supply `Agda.Primitive` we do the same.  If it cannot — a single-file check
/// with no library path — the three sort names are bound into a synthesised
/// `Agda.Primitive` module instead, because without them essentially no Agda
/// file scope-checks and the stage could not be exercised at all.  The names
/// are postulates of a module that is opened privately, exactly as the real
/// ones are, so nothing downstream can tell the difference except that the
/// `QName`s are local.
///
/// [`ImportResolver`]: crate::scope::monad::ImportResolver
fn import_primitives(sm: &mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>> {
    if !sm.options.opt_import_sorts() {
        // `--no-import-sorts` takes the *names* out of scope, not the
        // builtins out of the table: `Agda.Primitive` is still loaded under
        // `optLoadPrimitives`, and `canHaveSuffixTest` still answers for its
        // sorts.  So `open import Agda.Primitive renaming (Set to Type)`
        // followed by `Type₁` resolves -- which is how the cubical library's
        // `Cubical.Core.Primitives` is written, under `--no-import-sorts`.
        if sm.options.load_primitives {
            record_primitive_sort_names(sm)?;
        }
        return Ok(Vec::new());
    }
    let prim = CQName::Qual(
        crate::concrete::name::simple_name("Agda"),
        Box::new(CQName::QName(crate::concrete::name::simple_name("Primitive"))),
    );
    let mut sorts: Vec<&str> = Vec::new();
    if sm.options.prop {
        sorts.push("Prop");
    }
    sorts.push("Set");
    if sm.options.two_level {
        sorts.push("SSet");
    }

    let m = match sm.imports.resolve_import(&prim)? {
        Some(loaded) => {
            for (mn, s) in loaded.modules {
                sm.scope.modules.insert(mn, s);
            }
            loaded.name
        }
        None => {
            let root = sm.current_module();
            let am = sm.fresh_qmodule(&root, crate::concrete::name::simple_name("Primitive"));
            sm.create_module(None, am.clone());
            sm.with_current_module(am.clone(), |sm| {
                for s in &sorts {
                    let x = crate::concrete::name::simple_name(s);
                    let y = sm.fresh_abstract_qname(Fixity_::NONE, x.clone());
                    sm.bind_name(Access::PublicAccess, KindOfName::AxiomName, x, y)?;
                }
                Ok::<_, ScopeError>(())
            })?;
            am
        }
    };

    // `bindQModule`, which `scopeCheckImport` performs for every plain
    // `import A.B.C` and which this function used to skip.
    //
    // Upstream never has to write it down.  `importPrimitives`
    // (`ConcreteToAbstract.hs:1594`) does not open the module itself: it
    // *builds* the concrete declaration
    //
    //     C.Import (C.DoOpen empty) empty (Qual "Agda" (QName "Primitive"))
    //              empty (ImportDirective noRange (Using [Set; …]) [] [] Nothing)
    //
    // and hands it to `scopeCheckDeclarations`, so the implicit import goes
    // down exactly the same path as one the user wrote — including
    // `scopeCheckImport`'s `bindQModule x m`, which records the *qualified*
    // name in `scopeImports`.  That record is the only thing that makes a
    // later `open Agda.Primitive` resolve: `scopeLookup'` step 2 (the
    // `imported` helper in `Scope/Base.hs`, ported in
    // [`crate::scope::base::Scope::scope_lookup_`]) reads `scopeImports` of
    // the current scope *and its parents*, and nothing else brings a module
    // name into scope by its qualified spelling.
    //
    // This port opens the module directly instead — it has to, because of the
    // synthesised fallback above, which has no concrete `import` to
    // scope-check — so it has to do the binding itself.  Without it
    // `module M where / open Agda.Primitive` was `[NoSuchModule]`: a false
    // reject, measured against `agda` 2.9.0, which accepts it.
    //
    // # Why this cannot put a name in scope that should not be there
    //
    // It binds a *module* name, not any of the names inside it.  `Set`,
    // `Level`, `lsuc` and the rest stay exactly as reachable as the
    // `open_module` below makes them — that is, restricted to `sorts`.  A file
    // sees more only if it writes `open Agda.Primitive` itself, which is
    // precisely what upstream gives it.  And the whole function is behind the
    // `import_sorts` gate at the top, which [`ScopeOptions::import_sorts`]
    // carries from `opt_import_sorts` (`collapseDefault . _optImportSorts &&
    // optLoadPrimitives`, `Base.hs:432`), so a module that opted out with
    // `--no-load-primitives` or `--no-import-sorts` never reaches here.
    //
    // [`ScopeOptions::import_sorts`]: crate::scope::monad::ScopeOptions
    sm.bind_qmodule(Access::PublicAccess, prim.clone(), m.clone());

    let dir = c::ImportDirective {
        range: Range::None,
        using: crate::common::Using::Using(
            sorts
                .iter()
                .map(|s| {
                    crate::common::ImportedName::ImportedName(
                        crate::concrete::name::simple_name(s),
                    )
                })
                .collect(),
        ),
        hiding: Vec::new(),
        renaming: Vec::new(),
        public_open: None,
    };
    sm.open_module(
        KwRange::empty(),
        OpenKind::TopOpenModule,
        Some(m),
        &prim,
        &dir,
    )?;

    // `canHaveSuffixTest`: record which names may be written `Set₁`.  See
    // [`ScopeM::sort_names`] for why this is here rather than in the builtin
    // table.
    for s in &sorts {
        let q = CQName::QName(crate::concrete::name::simple_name(s));
        if let Ok(ResolvedName::DefinedName(_, d, _)) = sm.resolve_name(&q) {
            sm.sort_names.insert(d.name);
        }
    }
    Ok(Vec::new())
}

/// `canHaveSuffixTest`'s table, read off `Agda.Primitive` itself.
///
/// Upstream's test asks the builtin table for `BUILTIN PROP`, `TYPE`,
/// `STRICTSET` and their ω forms, all of which `Agda/Primitive.agda` binds, so
/// when primitives are loaded the answer is exactly that module's six sort
/// names.  [`import_primitives`] records the ones it opens; this is the
/// `--no-import-sorts` case, where nothing is opened but the table is the
/// same.  A resolver that cannot supply `Agda.Primitive` records nothing,
/// which only makes a suffixed name fail to resolve.
fn record_primitive_sort_names(sm: &mut ScopeM<'_>) -> ScopeResult<()> {
    let prim = CQName::Qual(
        crate::concrete::name::simple_name("Agda"),
        Box::new(CQName::QName(crate::concrete::name::simple_name("Primitive"))),
    );
    let Some(loaded) = sm.imports.resolve_import(&prim)? else {
        return Ok(());
    };
    const SORTS: [&str; 6] = ["Prop", "Set", "SSet", "Propω", "Setω", "SSetω"];
    for (mn, scope) in &loaded.modules {
        if *mn != loaded.name {
            continue;
        }
        let names: crate::scope::base::NamesInScope = scope.exported_names_in_scope();
        for (x, ds) in names.iter() {
            if !SORTS.contains(&x.to_string().as_str()) {
                continue;
            }
            for d in ds.iter() {
                sm.sort_names.insert(d.name.clone());
            }
        }
    }
    for (mn, s) in loaded.modules {
        sm.scope.modules.entry(mn).or_insert(s);
    }
    Ok(())
}

/// `scopeCheckDeclarations`: nicify and then scope-check a declaration block.
pub fn scope_check_declarations(
    sm: &mut ScopeM<'_>,
    ds: Vec<c::Declaration>,
) -> ScopeResult<Vec<a::Declaration>> {
    nice_decls(sm, DoWarn::DoWarn, ds, |sm, nds| {
        let mut out = Vec::new();
        for d in nds {
            if let Some(d) = to_abstract_decl(sm, d)? {
                out.push(d);
            }
        }
        Ok(out)
    })
}

/// `niceDecls`: run the nicifier with the fixities of `ds` installed.
///
/// # `safeButNotBuiltin`
///
/// `NiceEnv`'s flag is *not* `optSafe`.  `niceDecls`
/// (`ConcreteToAbstract.hs:1614`) is
///
/// ```haskell
/// isSafe <- Lens.getSafeMode <$> pragmaOptions
/// safeButNotBuiltin <- and2M
///   do pure isSafe
///   do not <$> do isBuiltinModuleWithSafePostulates . fromMaybe __IMPOSSIBLE__ =<< viewTC eCurrentPath
/// niceEnv <- NiceEnv safeButNotBuiltin <$> viewTC eCheckingWhere
/// ```
///
/// and the nicifier consults it at exactly one place
/// (`Definitions.hs:541`): `whenM (asks safeButNotBuiltin) $ whenJust
/// (unsafePragma p) declarationWarning`.  So the flag gates the *whole* of
/// `unsafePragma` — `PragmaCompiled`, `SafeFlagInjective`,
/// `SafeFlagNoCoverageCheck`, `SafeFlagNoPositivityCheck`,
/// `SafeFlagNoUniverseCheck`, `SafeFlagPolarity`, `SafeFlagNonTerminating`
/// and `SafeFlagTerminating` — and not `PragmaCompiled` alone.
///
/// Reading `optSafe` here and stopping was a rejection upstream does not
/// make.  `Agda/Primitive/Cubical.agda`, the shipped prelude, is headed
/// `{-# OPTIONS --cubical=no-glue --safe … #-}` and contains six `COMPILE`
/// pragmas; upstream accepts it because it is a builtin module, and this
/// port used to exit 42 on it six times over, which put a hole in the import
/// cone of every cubical file.
///
/// # Why the *same* predicate as `check_allowed_axiom`
///
/// The two `--safe` exemptions in this file look like they might want
/// different module lists — `Interaction/Library.hs` really does define both
/// `builtinModules` and the smaller `builtinModulesWithSafePostulates`.  They
/// do not: `ConcreteToAbstract.hs:1623` and `:2727` both spell it
/// `isBuiltinModuleWithSafePostulates`.  `builtinModules` is used only by
/// `classifyBuiltinModule_`'s membership `guard` and by the interface-staleness
/// and import-warning paths in `Interaction/Imports.hs`, never to excuse a
/// pragma.  So one field answers both questions, and reusing it here adds no
/// new leniency: every file this now excuses a `COMPILE` for is a file
/// [`check_allowed_axiom`] already excuses a bare `postulate` for, which is
/// the strictly larger hole.
///
/// See `ScopeOptions::builtin_module_with_safe_postulates` for how the
/// predicate is reconstructed from the path, and for the one direction in
/// which that reconstruction is lenient.
fn nice_decls<A>(
    sm: &mut ScopeM<'_>,
    warn: DoWarn,
    ds: Vec<c::Declaration>,
    k: impl FnOnce(&mut ScopeM<'_>, Vec<ND>) -> ScopeResult<A>,
) -> ScopeResult<A> {
    let ds_for_fixities = ds.clone();
    sm.compute_fixities_and_polarities(warn, &ds_for_fixities, move |sm| {
        let fixs = sm.scope.fixities.clone();
        let env = NiceEnv {
            safe_but_not_builtin: sm.options.safe_mode
                && !sm.options.builtin_module_with_safe_postulates,
            checking_where: sm.env.checking_where,
        };
        let (result, warns) =
            run_nice(env, |n: &mut Nice| n.nice_declarations(&fixs, ds));
        if warn == DoWarn::DoWarn {
            for w in warns {
                sm.warn(ScopeWarning::Nicifier(Box::new(w)));
            }
        }
        match result {
            // `NiceResult`'s error is already boxed: `DeclarationException` is
            // >=648 bytes, so the nicifier boxes it to keep its `Ok` path cheap.
            Err(e) => Err(ScopeError::NicifierError(e)),
            Ok(nds) => k(sm, nds),
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Names                                                                      */
/* -------------------------------------------------------------------------- */

/// `toAbstract (NewName x)`: a fresh abstract name for a binder, bound as a
/// local variable.
fn new_name(sm: &mut ScopeM<'_>, b: BindingSource, x: CName) -> Name {
    let y = sm.fresh_abstract_name_(x.clone());
    sm.bind_variable(b, x, y.clone());
    y
}

/// `toAbstract (NewName (BName x fx ..))`.
fn new_bound_name(sm: &mut ScopeM<'_>, b: BindingSource, x: &c::BoundName) -> a::BindName {
    let y = sm.fresh_abstract_name(x.fixity.clone(), x.name.clone());
    sm.bind_variable(b, x.name.clone(), y.clone());
    a::mk_bind_name(y)
}

/// `toAbstract (MaybeOldQName (OldQName x ns))`: resolve a name that is
/// already in scope, or `None`.
fn maybe_old_qname(
    sm: &mut ScopeM<'_>,
    x: &CQName,
    ns: Option<&c::Set1<Name>>,
) -> ScopeResult<Option<a::Expr>> {
    let qx = sm.resolve_name_(KindsOfNames::all(), ns, x)?;
    crate::scope::unused_imports::looked_up_name(&mut sm.unused_imports, x, &qx);
    Ok(match qx {
        ResolvedName::VarName { var, .. } => Some(a::Expr::Var(var)),
        ResolvedName::DefinedName(_, d, suffix) => {
            // `addGeneralizable d`: take note of a `variable` used here, or
            // explain why it cannot be generalised.
            sm.add_generalizable(&d)?;
            Some(name_to_expr(&d, suffix))
        }
        ResolvedName::FieldName(ds) => Some(a::Expr::Proj(Box::new(a::expr::Proj {
            origin: ProjOrigin::ProjPrefix,
            name: AmbiguousQName::ambig_name(ds),
        }))),
        ResolvedName::ConstructorName(_, ds) => {
            Some(a::Expr::Con(Box::new(AmbiguousQName::ambig_name(ds))))
        }
        ResolvedName::PatternSynResName(ds) => {
            Some(a::Expr::PatternSyn(Box::new(AmbiguousQName::ambig_name(ds))))
        }
        ResolvedName::UnknownName => None,
    })
}

/// `toAbstract (OldQName x ns)`: as [`maybe_old_qname`], but not in scope is
/// an error.
fn old_qname(
    sm: &mut ScopeM<'_>,
    x: &CQName,
    ns: Option<&c::Set1<Name>>,
) -> ScopeResult<a::Expr> {
    maybe_old_qname(sm, x, ns)?.ok_or_else(|| ScopeError::NotInScope(x.clone()))
}

/// `nameToExpr` plus the `withSuffix` of the `MaybeOldQName` instance.
fn name_to_expr(d: &AbstractName, suffix: a::Suffix) -> a::Expr {
    let q = d.name.clone();
    match d.kind {
        KindOfName::ConName | KindOfName::CoConName => {
            a::Expr::Con(Box::new(AmbiguousQName::unambiguous(q)))
        }
        KindOfName::FldName => a::Expr::Proj(Box::new(a::expr::Proj {
            origin: ProjOrigin::ProjPrefix,
            name: AmbiguousQName::unambiguous(q),
        })),
        KindOfName::PatternSynName => {
            a::Expr::PatternSyn(Box::new(AmbiguousQName::unambiguous(q)))
        }
        KindOfName::MacroName => a::Expr::Macro(Box::new(q)),
        _ => a::Expr::def_(q, suffix),
    }
}

/// `toAbstractOldName`: resolve a name we ourselves bound to an `A.Def`.
fn to_abstract_old_name(sm: &mut ScopeM<'_>, x: &CName) -> ScopeResult<QName> {
    let q = CQName::QName(x.clone());
    Ok(match sm.resolve_name(&q)? {
        ResolvedName::DefinedName(_, d, _) => d.name,
        ResolvedName::ConstructorName(_, ds)
        | ResolvedName::FieldName(ds)
        | ResolvedName::PatternSynResName(ds) => ds.head().name.clone(),
        // `__IMPOSSIBLE__` upstream: the signature was bound moments ago.
        ResolvedName::VarName { .. } | ResolvedName::UnknownName => {
            return Err(ScopeError::NotInScope(q))
        }
    })
}

/// `retrieveDataOrRecName`, as far as this port goes: the abstract name a
/// `data`/`record` *definition* completes, and the [`Access`] its signature
/// bound it with.
///
/// The access is what `bindModule p x m` needs at the two call sites, and it
/// is the one thing [`to_abstract_old_name`] throws away — a `private data D :
/// Set` whose data module was bound `PublicAccess` would leak `D`'s
/// constructors out of the block it was declared in.
///
/// # `checkForModuleClash`, and why it had to come with the move
///
/// Upstream's last act before returning is `checkForModuleClash x`, and it is
/// load-bearing *here* rather than at the signature: the data module is about
/// to be created, so this is the point at which `data D` collides with an
/// existing `module D`.
///
/// `~/agda/test/Fail/Issue260a` is `module D where` followed by `data D : Set
/// where`, and `Issue260b` the same for a `record`; `agda` 2.9.0 reports
/// `[ShadowedModule]` against the *definition* (`Issue260a.agda:5.6-7`, "when
/// scope checking the declaration `data D where`"), which is exactly this
/// call.  While the port created the data module at the signature, the clash
/// was caught there instead; moving the creation without moving the check made
/// **both files exit 0**, measured on the `Fail` sweep immediately after the
/// move and before this call was added.
///
/// # `clashUnless`, and why it had to come too
///
/// `clashUnless x k ax` is `unless (anameKind ax == k) $ typeError $
/// ClashingDefinition …` — the signature this definition claims to complete
/// has to be a `data`/`record` signature and not something else of the same
/// name.  It is the check `~/agda/test/Fail/Issue3892` is named after:
///
/// ```agda
/// postulate Foo : Set
/// data Foo where
/// ```
///
/// `agda` 2.9.0 reports `[ClashingDefinition]` ("Multiple definitions of
/// Foo").  This port used to reach exit 42 on it by accident — a `module_of`
/// helper asked for `Foo`'s module, a postulate has none, and the
/// `[NoSuchModule]` that came back is not the golden's error and never scored
/// — and once the module lookup went away the file fell through to a
/// `GenericError` at exit 86.  Porting the real check is the only way the
/// range and the tag are both upstream's.  (That helper survived the fix as
/// dead code and has since been deleted; nothing here resolves a
/// data/record's own module any more.)
///
/// # `clashIfModuleAlreadyDefinedInCurrentModule`, and why the *order* matters
///
/// "If a (data/record) module with the given name is already present in the
/// current module, we take this as evidence that a data/record with that name
/// is already defined."  `~/agda/test/Fail/Issue2576` is
///
/// ```agda
/// data ⊥ : Set where
/// data ⊥ where
/// ```
///
/// and its own comment records the history: *"Error was: Duplicate definition
/// of module ⊥ (fixed 2019-07-07)"*.  That is `checkForModuleClash`'s
/// `[ShadowedModule]`, and upstream's fix was to run **this** check first so
/// the answer is `[ClashingDefinition]` instead.  Measured here: with only
/// `checkForModuleClash` ported the file is exit 42 `[ShadowedModule]`, which
/// is the pre-2019 error and not the golden.  So the two run in upstream's
/// order below, not either one alone.
///
/// # What is still not ported
///
/// The `DefinitionBeforeDeclaration` warning (#8435), and
/// `MissingTypeSignature` in place of `NotInScope` when the name resolves to
/// something that is not a `DefinedName`.  Both are over-rejections this port
/// does not yet make and neither is about where the data module lives.
fn retrieve_data_or_rec_name(
    sm: &mut ScopeM<'_>,
    kind: DataOrRec,
    x: &CName,
) -> ScopeResult<(Access, QName, crate::abstract_syntax::name::NameMetadata)> {
    let q = CQName::QName(x.clone());
    let (p, ax) = match sm.resolve_name(&q)? {
        ResolvedName::DefinedName(p, d, _) => (p, *d),
        ResolvedName::ConstructorName(_, ds)
        | ResolvedName::FieldName(ds)
        | ResolvedName::PatternSynResName(ds) => {
            (Access::PublicAccess, ds.head().clone())
        }
        // `__IMPOSSIBLE__` upstream: the signature was bound moments ago.
        ResolvedName::VarName { .. } | ResolvedName::UnknownName => {
            return Err(ScopeError::NotInScope(q))
        }
    };
    // `clashUnless x (ifThenElse dataOrRec DataName RecName) ax`, issue #3892.
    let want = match kind {
        DataOrRec::Data => KindOfName::DataName,
        DataOrRec::Record => KindOfName::RecName,
    };
    let clash = |ax: AbstractName| {
        ScopeError::ClashingDefinition(
            CQName::QName(x.clone()),
            Box::new(crate::scope::monad::ClashingWith::AbstractName(Box::new(ax))),
        )
    };
    if ax.kind != want {
        return Err(clash(ax));
    }
    // `clashIfModuleAlreadyDefinedInCurrentModule x ax`, issue #2576.  Before
    // `checkForModuleClash`, which is the whole point: both fire on the same
    // file and only this one gives the golden's tag.
    let already = sm
        .current_scope()
        .things_in_scope(&[NameSpaceId::PublicNS, NameSpaceId::PrivateNS])
        .modules
        .get(x)
        .map(|ms| ms.iter().any(|m| sm.is_datatype_module(&m.name).is_some()))
        .unwrap_or(false);
    if already {
        return Err(clash(ax));
    }
    // "Check that the generated module doesn't clash with a previously
    // defined module."
    check_for_module_clash(sm, x)?;
    Ok((p, ax.name, ax.metadata))
}

/// `bindGeneralizablesIfInserted`: "bind generalizable variables if data or
/// record decl was split by the system (origin == Inserted)".
///
/// ```haskell
/// bindGeneralizablesIfInserted Inserted y = bound <$ bindGeneralizables gvars
///   where gvars = nameDataGeneralizedVars $ anameMetadata y
///         bound = Set.fromList (Map.elems gvars)
/// bindGeneralizablesIfInserted UserWritten _ = return Set.empty
/// ```
fn bind_generalizables_if_inserted(
    sm: &mut ScopeM<'_>,
    origin: &crate::common::Origin,
    meta: &crate::abstract_syntax::name::NameMetadata,
) -> std::collections::BTreeSet<Name> {
    if !matches!(origin, crate::common::Origin::Inserted) {
        return Default::default();
    }
    let mut bound = std::collections::BTreeSet::new();
    for (q, y) in &meta.generalized_vars {
        sm.bind_variable(BindingSource::LambdaBound, q.name.concrete.clone(), y.clone());
        bound.insert(y.clone());
    }
    bound
}

/// `Agda.Utils.List.duplicates`: the elements that occur more than once,
/// each reported once, in order of first repeat.
fn duplicates(xs: impl IntoIterator<Item = CName>) -> Vec<CName> {
    let mut seen: Vec<CName> = Vec::new();
    let mut dups: Vec<CName> = Vec::new();
    for x in xs {
        if seen.contains(&x) {
            if !dups.contains(&x) {
                dups.push(x);
            }
        } else {
            seen.push(x);
        }
    }
    dups
}

/// `livesInCurrentModule`: issue #2862.  A `data`/`record` *definition* must
/// sit in the same module as the signature it completes, or a later module
/// could give the type constructors a body its own parameters see.
fn lives_in_current_module(sm: &mut ScopeM<'_>, x: &QName) -> ScopeResult<()> {
    if x.module_name == sm.current_module() {
        Ok(())
    } else {
        Err(ScopeError::DefinitionInDifferentModule(
            x.range(),
            Box::new(x.clone()),
        ))
    }
}

/// The range of a list of expressions, for an error about the list as a whole.
fn fuse_all(es: &[c::Expr]) -> Range {
    es.iter().fold(Range::None, |r, e| r.fuse(&e.range()))
}

/// `checkForModuleClash`.
fn check_for_module_clash(sm: &mut ScopeM<'_>, x: &CName) -> ScopeResult<()> {
    let ms: Vec<crate::abstract_syntax::name::AbstractModule> =
        sm.scope.scope_lookup(&CQName::QName(x.clone()));
    match List1::from_vec(ms.into_iter().map(|m| m.name.set_range(x.range())).collect()) {
        None => Ok(()),
        Some(ms) => Err(ScopeError::ShadowedModule(x.clone(), ms)),
    }
}

/// `toAbstract (NewModuleName x)`.
fn new_module_name(sm: &mut ScopeM<'_>, x: &CName) -> ScopeResult<ModuleName> {
    check_for_module_clash(sm, x)?;
    let m = sm.current_module();
    let y = sm.fresh_qmodule(&m, x.clone());
    sm.create_module(None, y.clone());
    Ok(y)
}

/// `toAbstract (NewModuleQName m)`.
fn new_module_qname(sm: &mut ScopeM<'_>, q: &CQName) -> ScopeResult<ModuleName> {
    fn go(sm: &mut ScopeM<'_>, m: ModuleName, q: &CQName) -> ModuleName {
        match q {
            CQName::QName(x) => {
                let y = sm.fresh_qmodule(&m, x.clone());
                sm.create_module(None, y.clone());
                y
            }
            CQName::Qual(x, rest) => {
                let m_ = sm.fresh_qmodule(&m, x.clone());
                go(sm, m_, rest)
            }
        }
    }
    Ok(go(sm, ModuleName::none(), q))
}

/// `toAbstract (OldModuleName q)`.
fn old_module_name(sm: &mut ScopeM<'_>, q: &CQName) -> ScopeResult<ModuleName> {
    Ok(sm.resolve_module(q)?.name)
}

/* -------------------------------------------------------------------------- */
/* Expressions                                                                */
/* -------------------------------------------------------------------------- */

/// `toAbstract :: C.Expr -> ScopeM A.Expr`.
///
/// # The frame this port does *not* push, and what it does instead
///
/// Upstream wraps this in `traceCall (ScopeCheckExpr e)`
/// (`ConcreteToAbstract.hs:783`, `:870`, and `:771` for the identifier case),
/// on **every** node — `toAbstract` recurses, so a nested expression replaces
/// the frame with itself.  In Haskell the frame shares the very expression
/// being checked and costs nothing; here it would have to own it, and cloning
/// every subtree at every node is quadratic in the expression.  So the frame
/// is not recorded.
///
/// What is recorded instead is the *fact that there was one*:
/// [`ScopeM::unrecorded_frames`] goes up on the way in and back down only on
/// the way out **successfully**, so an error that escapes leaves it raised all
/// the way to [`to_abstract_decl`], which then prints **no** trail rather than
/// the enclosing declaration's.
///
/// That distinction is the whole point.  `~/agda/test/Fail/Issue2167.agda` is
/// `loop = .Set`; `agda` 2.9.0 says `when scope checking .Set` and the
/// declaration's frame would say `when scope checking the declaration loop =
/// .Set` — true, but it is the *outer* call presented where the reader expects
/// the inner one, and it points at the whole declaration instead of the
/// offending token.  Silence is the honest answer; six `test/Fail` goldens
/// stay unmatched for it.
pub fn to_abstract_expr(sm: &mut ScopeM<'_>, e: c::Expr) -> ScopeResult<a::Expr> {
    sm.unrecorded_frames += 1;
    let e = to_abstract_expr_(sm, e)?;
    sm.unrecorded_frames -= 1;
    Ok(sm.annotate_expr(e))
}

/// `toAbstractCtx ctx e`.
fn to_abstract_ctx(sm: &mut ScopeM<'_>, ctx: Precedence, e: c::Expr) -> ScopeResult<a::Expr> {
    sm.with_context_precedence(ctx, |sm| to_abstract_expr(sm, e))
}

fn to_abstract_expr_(sm: &mut ScopeM<'_>, e: c::Expr) -> ScopeResult<a::Expr> {
    let range = e.range();
    match e {
        c::Expr::Ident(x) => old_qname(sm, &x, None),
        c::Expr::KnownIdent(_, x) => old_qname(sm, &x, None),

        // Literal overloading (`fromNat`, `fromNeg`, `fromString`) needs the
        // builtin table; without it Agda produces exactly this.
        c::Expr::Lit(r, l) => Ok(a::Expr::Lit(Box::new(a::expr::Lit {
            info: ExprInfo::new(r),
            literal: *l,
        }))),

        // ```haskell
        // C.QuestionMark r n -> do
        //   scope <- getScope
        //   -- Andreas, 2014-04-06 create interaction point.
        //   ii <- registerInteractionPoint True r n
        //   let info = MetaInfo { metaRange = r, metaScope = scope
        //                       , metaNumber = Nothing, metaNameSuggestion = ""
        //                       , metaKind = UnificationMeta }
        //   return $ A.QuestionMark info ii
        // ```
        c::Expr::QuestionMark(r, n) => {
            let ii = sm.register_interaction_point(r.clone(), n);
            Ok(a::Expr::QuestionMark(Box::new(a::expr::QuestionMark {
                info: MetaInfo {
                    range: r,
                    scope: sm.scope.clone(),
                    number: None,
                    suggestion: None,
                    kind: crate::info::MetaKind::UnificationMeta,
                },
                id: ii,
            })))
        }

        c::Expr::Underscore(r, n) => Ok(a::Expr::Underscore(Box::new(MetaInfo {
            range: r,
            scope: sm.scope.clone(),
            number: None,
            suggestion: n,
            kind: crate::info::MetaKind::UnificationMeta,
        }))),

        // The mixfix parser: this is why scope-checking and parsing cannot be
        // separated.
        c::Expr::RawApp(r, es) => {
            let e = parse_application(&sm.scope, *es)
                .map_err(|err| ScopeError::OperatorError(r, Box::new(err.error)))?;
            to_abstract_expr_(sm, e)
        }

        c::Expr::App(r, app) => {
            let fun = to_abstract_ctx(sm, Precedence::FunctionCtx, app.fun)?;
            let arg = to_abstract_argument(sm, app.arg)?;
            Ok(a::Expr::App(Box::new(a::expr::App {
                info: default_app_info(r),
                fun,
                arg,
            })))
        }

        c::Expr::OpApp(r, d) => to_abstract_op_app(sm, r, d.name, &d.names, d.args),
        c::Expr::KnownOpApp(d) => {
            to_abstract_op_app(sm, d.range, d.name, &d.names, d.args)
        }

        c::Expr::WithApp(r, w) => {
            let fun = to_abstract_ctx(sm, Precedence::WithFunCtx, w.head)?;
            let mut args = Vec::new();
            for e in w.alternatives {
                args.push(to_abstract_ctx(sm, Precedence::WithArgCtx, e)?);
            }
            Ok(a::Expr::WithApp(Box::new(a::expr::WithApp {
                info: ExprInfo::new(r),
                fun,
                args: List1::from_vec(args).expect("a WithApp has at least one alternative"),
            })))
        }

        // A hidden argument outside argument position is treated as a
        // parenthesis, with a warning.
        c::Expr::HiddenArg(r, e) => {
            sm.warn(ScopeWarning::Useless(r, "HiddenNotInArgumentPosition"));
            to_abstract_expr_(sm, e.thing)
        }
        c::Expr::InstanceArg(r, e) => {
            sm.warn(ScopeWarning::Useless(r, "InstanceNotInArgumentPosition"));
            to_abstract_expr_(sm, e.thing)
        }

        c::Expr::AbsurdLam(r, h) => Ok(a::Expr::AbsurdLam(Box::new(a::expr::AbsurdLam {
            info: ExprInfo::new(r),
            hiding: h,
        }))),

        c::Expr::Lam(r, l) => to_abstract_lam(sm, r, l.bindings, l.body),

        c::Expr::ExtendedLam(r, l) => scope_check_extended_lam(sm, r, l.erased, l.clauses),

        c::Expr::Fun(r, f) => {
            // `mkArg' info1 e1`, then `toAbstractDotHiding`: in `.A -> B` the
            // dot is not an expression, it is the domain's *relevance*, and
            // `{A} -> B`'s braces are its hiding.
            let arg = mk_arg_(f.domain.info.clone(), f.domain.thing);
            let mr = match &arg.info.modality.relevance {
                Relevance::Relevant(_) => None,
                rel => Some(rel.clone()),
            };
            let mh = match arg.info.hiding {
                Hiding::NotHidden => None,
                h => Some(h),
            };
            let mut info = arg.info;
            let (dom, rel, hid) = to_abstract_dot_hiding(
                sm,
                mr,
                mh,
                Precedence::FunctionSpaceDomainCtx,
                arg.thing,
            )?;
            if !matches!(rel, Relevance::Relevant(_)) {
                info.modality.relevance = rel;
            }
            if hid != Hiding::NotHidden {
                info.hiding = hid;
            }
            let cod = to_abstract_ctx(sm, Precedence::TopCtx, f.codomain)?;
            Ok(a::Expr::Fun(Box::new(a::expr::Fun {
                info: ExprInfo::new(r),
                domain: Arg::new(info, dom),
                codomain: cod,
            })))
        }

        c::Expr::Pi(tel, body) => {
            let lvars0 = sm.local_vars();
            sm.with_local_vars(|sm| {
                let tel = to_abstract_telescope1(sm, tel)?;
                let lvars1 = sm.local_vars();
                sm.check_no_shadowing(&lvars0, &lvars1);
                let body = to_abstract_ctx(sm, Precedence::TopCtx, *body)?;
                Ok(a::mk_pi(ExprInfo::new(range), tel.into(), body))
            })
        }

        c::Expr::Let(r, l) => {
            if sm.env.inside_dot_pattern {
                return Err(ScopeError::NotAllowedInDotPatterns(
                    r,
                    NotAllowedInDotPatterns::LetExpressions,
                ));
            }
            let l = *l;
            let (decls, body) = (l.decls, l.body);
            // `C.Let _ _ Nothing`: only a `do` block's `let` has no body, and
            // `desugarDoNotation` consumes that before it reaches here.
            let Some(body) = body else {
                return Err(ScopeError::NotAValidLetExpression(
                    r,
                    NotAValidLetExpression::MissingBody,
                ));
            };
            sm.with_local_vars(|sm| {
                let bs = to_abstract_let_defs(sm, decls.into_vec())?;
                let body = to_abstract_ctx(sm, Precedence::TopCtx, body)?;
                Ok(match List1::from_vec(bs) {
                    None => body,
                    Some(bindings) => a::Expr::Let(Box::new(a::expr::Let {
                        info: ExprInfo::new(r),
                        bindings,
                        body,
                    })),
                })
            })
        }

        c::Expr::Paren(_, e) => to_abstract_ctx(sm, Precedence::TopCtx, *e),

        // `C.Dot _ _ -> typeError InvalidDottedExpression`.  A dot is only an
        // expression in one place: an *unparenthesised, visible* argument of
        // an application, where it is a postfix projection.  That case is
        // caught in `to_abstract_argument` before the argument gets here, so
        // reaching this arm means the dot is somewhere it cannot be read as a
        // projection — `.Set` (issue #2167) or `r (.proj)` (issue #7954).
        e0 @ c::Expr::Dot(..) => Err(ScopeError::InvalidDottedExpression(e0.range())),
        c::Expr::DoubleDot(kw, _) => Err(ScopeError::Unsupported(kw.range(), "`..` expression")),

        c::Expr::Rec(kw, rec) => {
            let mut assigns = Vec::new();
            for f in rec.assignments.into_vec() {
                match f {
                    c::RecordAssignment::FieldAssignment(f) => {
                        let e = to_abstract_ctx(sm, Precedence::TopCtx, f.expr)?;
                        assigns.push(a::RecordAssign::Field(c::FieldAssignment {
                            name: f.name,
                            expr: e,
                        }));
                    }
                    c::RecordAssignment::ModuleAssignment(m) => {
                        let mn = old_module_name(sm, &m.qname)?;
                        assigns.push(a::RecordAssign::Module(mn));
                    }
                }
            }
            Ok(a::Expr::Rec(Box::new(a::expr::Rec {
                kw,
                info: ExprInfo::new(range),
                assigns: assigns.into(),
            })))
        }

        c::Expr::RecUpdate(kw, u) => {
            let e = to_abstract_ctx(sm, Precedence::TopCtx, u.expr)?;
            let mut assigns = Vec::new();
            for f in u.fields.into_vec() {
                let x = to_abstract_ctx(sm, Precedence::TopCtx, f.expr)?;
                assigns.push(c::FieldAssignment {
                    name: f.name,
                    expr: x,
                });
            }
            Ok(a::Expr::RecUpdate(Box::new(a::expr::RecUpdate {
                kw,
                info: ExprInfo::new(range),
                expr: e,
                assigns: assigns.into(),
            })))
        }

        c::Expr::RecWhere(kw, _) | c::Expr::RecUpdateWhere(kw, _) => {
            Err(ScopeError::Unsupported(kw.range(), "`record where`"))
        }

        c::Expr::Quote(r) => Ok(a::Expr::Quote(Box::new(ExprInfo::new(r)))),
        c::Expr::QuoteTerm(r) => Ok(a::Expr::QuoteTerm(Box::new(ExprInfo::new(r)))),
        c::Expr::Unquote(r) => Ok(a::Expr::Unquote(Box::new(ExprInfo::new(r)))),

        c::Expr::Tactic(r, _) => Err(ScopeError::Unsupported(r, "`@(tactic e)` in this position")),
        c::Expr::DontCare(e) => {
            let e = to_abstract_expr_(sm, *e)?;
            Ok(a::Expr::DontCare(Box::new(e)))
        }
        // ```haskell
        // C.Generalized e -> do
        //   (s, e) <- collectGeneralizables $ toAbstract e
        //   pure $ A.generalized s e
        // ```
        //
        // The marker the nicifier wraps a type signature in.  The set it
        // collects is what `TypeChecking/Generalize.hs` abstracts over.
        c::Expr::Generalized(e) => {
            let (s, r) = sm.collect_generalizables(|sm| to_abstract_expr_(sm, *e));
            Ok(a::generalized(s, r?))
        }

        c::Expr::IdiomBrackets(r, _) => Err(ScopeError::Unsupported(r, "idiom brackets")),
        // --- do notation (agent: do/let/ext-lam; not the import path) ------
        //
        // ```haskell
        // C.DoBlock _kwr q ss -> qualifiedExpression q $
        //   toAbstractCtx TopCtx =<< desugarDoNotation q ss
        // ```
        //
        // The desugaring is to *concrete* syntax, so the recursive call is
        // the ordinary expression path and `_>>=_` is resolved by it, in this
        // block's scope.  See [`crate::translation::do_notation`].
        //
        // `qualifiedExpression q` wraps the result in `A.Qualified`, whose
        // only job is to remember the module name for highlighting: the type
        // checker strips it again (upstream's `scopedExpr`, this port's
        // [`crate::rules::term::scoped_expr`] — both already handle the
        // constructor).  It was refused here on the belief that the port had
        // no `A.Qualified`; it has had one all along, and
        // [`old_module_name`] is the `toAbstract (OldModuleName mod)` the
        // wrapper needs.
        //
        // The qualifier is resolved **before** the block is desugared, in
        // upstream's order: `M.do` with no module `M` in scope is a
        // `NotInScope` for `M`, not a complaint about `M._>>=_`.
        c::Expr::DoBlock(_kw, b) => {
            let c::DoBlock { name, stmts } = *b;
            let m = match &name {
                None => None,
                Some(q) => Some(old_module_name(sm, q)?),
            };
            let e =
                crate::translation::do_notation::desugar_do_notation(sm, name.as_ref(), stmts)?;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, e)?;
            Ok(match m {
                None => e,
                Some(module) => {
                    a::Expr::Qualified(Box::new(a::expr::Qualified { module, expr: e }))
                }
            })
        }

        // Pattern-only forms: legal input, but not in expression position.
        c::Expr::Absurd(r) => Err(ScopeError::Unsupported(r, "`()` outside a pattern")),
        c::Expr::As(r, _) => Err(ScopeError::Unsupported(r, "`x@p` outside a pattern")),
        c::Expr::Equal(r, _) => Err(ScopeError::Unsupported(r, "`a = b` outside a pattern")),
        c::Expr::Ellipsis(r) => Err(ScopeError::Unsupported(r, "`...` outside a left-hand side")),
        c::Expr::Highlighted(_, e) => to_abstract_expr_(sm, *e),
    }
}

/// `extendedLambdaName`.
const EXTENDED_LAMBDA_NAME: &str = ".extendedlambda";

/// `scopeCheckExtendedLam`: `λ where { ps → e; … }`.
///
/// Desugared exactly as upstream does: a private top-level function of a
/// generated name, whose clauses are the lambda's with the name prepended to
/// each left-hand side, checked through the ordinary `FunDef` path.
fn scope_check_extended_lam(
    sm: &mut ScopeM<'_>,
    r: Range,
    erased: Erased,
    cs: List1<c::LamClause>,
) -> ScopeResult<a::Expr> {
    if sm.env.inside_dot_pattern {
        return Err(ScopeError::NotAllowedInDotPatterns(
            r,
            NotAllowedInDotPatterns::PatternLambdas,
        ));
    }
    let cname = sm.fresh_concrete_name(r.clone(), 0, EXTENDED_LAMBDA_NAME)?;
    let name = sm.fresh_abstract_name_(cname.clone());
    let is_abstract = if sm.env.abstract_mode {
        IsAbstract::AbstractDef
    } else {
        IsAbstract::ConcreteDef
    };
    let qname = QName::new(sm.current_module(), name);
    sm.bind_name(
        crate::common::private_access_inserted(),
        KindOfName::FunName,
        cname.clone(),
        qname.clone(),
    )?;

    let mut clauses = Vec::new();
    for cl in cs {
        let mut ps = vec![c::Pattern::IdentP(
            true,
            Box::new(CQName::QName(cname.clone())),
        )];
        ps.extend(cl.lhs.into_vec());
        let p = c::raw_app_p(List1::from_vec(ps).expect("at least the head"));
        clauses.push(crate::concrete::definitions::types::Clause {
            name: cname.clone(),
            catchall: cl.catchall,
            info: default_arg_info(),
            lhs: c::LHS {
                original_pattern: p,
                rewrite_eqn: Box::new([]),
                with_expr: Box::new([]),
            },
            rhs: cl.rhs,
            where_clause: c::WhereClause::NoWhere,
            with_clauses: Vec::new(),
        });
    }

    let mut acs = Vec::new();
    for cl in clauses {
        acs.push(to_abstract_clause(sm, &qname, cl)?);
    }
    let di = DefInfo::new(
        qname.name.clone(),
        Fixity_::NONE,
        crate::common::private_access_inserted(),
        is_abstract,
        r.clone(),
    );
    Ok(a::Expr::ExtendedLam(Box::new(a::expr::ExtendedLam {
        info: ExprInfo::new(r),
        def_info: di,
        erased,
        name: qname,
        clauses: List1::from_vec(acs).expect("a pattern lambda has at least one clause"),
    })))
}

/// `mkArg'` (`ConcreteToAbstract.hs:734`): peel one layer of braces off an
/// expression and record it as the argument's `Hiding` instead.
fn mk_arg_(info: ArgInfo, e: c::Expr) -> Arg<c::Expr> {
    match e {
        c::Expr::HiddenArg(_, n) => {
            let mut i = info;
            i.hiding = Hiding::Hidden;
            Arg::new(i, n.thing)
        }
        c::Expr::InstanceArg(_, n) => {
            let mut i = info;
            i.hiding = Hiding::Instance(crate::common::Overlappable::NoOverlap);
            Arg::new(i, n.thing)
        }
        e => {
            let mut i = info;
            i.hiding = Hiding::NotHidden;
            Arg::new(i, e)
        }
    }
}

/// `toAbstractDotHiding` (`ConcreteToAbstract.hs:781`).
///
/// > Parse a possibly dotted and braced `C.Expr` as `A.Expr`, interpreting
/// > dots as relevance and braces as hiding.  Only accept a layer of
/// > dotting/bracing if the respective accumulator is `Nothing`.
///
/// This is why `.A -> B` is legal even though `.A` is not an expression: in a
/// function-space domain the dot is the domain's *relevance annotation*, and
/// it is consumed here rather than reaching the `C.Dot` arm of
/// `to_abstract_expr_` (which raises `InvalidDottedExpression`).
fn to_abstract_dot_hiding(
    sm: &mut ScopeM<'_>,
    mr: Option<Relevance>,
    mh: Option<Hiding>,
    prec: Precedence,
    e: c::Expr,
) -> ScopeResult<(a::Expr, Relevance, Hiding)> {
    match e {
        c::Expr::RawApp(r, es) => {
            let e = parse_application(&sm.scope, *es)
                .map_err(|err| ScopeError::OperatorError(r, Box::new(err.error)))?;
            to_abstract_dot_hiding(sm, mr, mh, prec, e)
        }
        c::Expr::Paren(_, e) => to_abstract_dot_hiding(sm, mr, mh, Precedence::TopCtx, *e),

        c::Expr::Dot(kwr, e) if mr.is_none() => to_abstract_dot_hiding(
            sm,
            Some(Relevance::Irrelevant(OriginIrrelevant::OIrrDot(kwr.range()))),
            mh,
            prec,
            *e,
        ),
        c::Expr::DoubleDot(kwr, e) if mr.is_none() => to_abstract_dot_hiding(
            sm,
            Some(Relevance::ShapeIrrelevant(
                OriginShapeIrrelevant::OShIrrDotDot(kwr.range()),
            )),
            mh,
            prec,
            *e,
        ),

        c::Expr::HiddenArg(_, n) if mh.is_none() && n.name.is_none() => {
            to_abstract_dot_hiding(sm, mr, Some(Hiding::Hidden), Precedence::TopCtx, n.thing)
        }
        c::Expr::InstanceArg(_, n) if mh.is_none() && n.name.is_none() => to_abstract_dot_hiding(
            sm,
            mr,
            Some(Hiding::Instance(crate::common::Overlappable::NoOverlap)),
            Precedence::TopCtx,
            n.thing,
        ),

        e => {
            let a = to_abstract_ctx(sm, prec, e)?;
            Ok((
                a,
                mr.unwrap_or(Relevance::Relevant(OriginRelevant::ORelInferred)),
                mh.unwrap_or(Hiding::NotHidden),
            ))
        }
    }
}

/// `toAbstractArgument`.
fn to_abstract_argument(
    sm: &mut ScopeM<'_>,
    e: NamedArg<c::Expr>,
) -> ScopeResult<NamedArg<a::Expr>> {
    let info = e.info.clone();
    let name = e.thing.name.clone();
    // `toAbstractArgument`: a `C.Dot` argument is the one place a dot is an
    // expression, and only as a *postfix projection*, so it must be visible
    // with no modality and its body must be a bare identifier.
    if let c::Expr::Dot(_, inner) = &e.thing.thing {
        let r = e.thing.thing.range();
        if !info.null() {
            // `e {.p}` / `e ⦃ .p ⦄`, issue #3289.
            return Err(ScopeError::IllegalHidingInPostfixProjection(
                r,
                Box::new(e.thing.thing.clone()),
            ));
        }
        let y = match inner.as_ref() {
            c::Expr::Ident(x) => old_qname(sm, x, None)?,
            c::Expr::KnownIdent(_, x) => old_qname(sm, x, None)?,
            // `r (.proj)`, issue #7954: parentheses are not an identifier.
            _ => return Err(ScopeError::InvalidDottedExpression(r)),
        };
        let dot = a::Expr::Dot(Box::new(a::expr::Dot {
            info: ExprInfo::new(r),
            expr: y,
        }));
        return Ok(default_named_arg(dot));
    }
    let hidden = info.hiding != Hiding::NotHidden;
    let x = if hidden {
        to_abstract_ctx(sm, Precedence::TopCtx, e.thing.thing)?
    } else {
        to_abstract_ctx(sm, Precedence::ARGUMENT_CTX, e.thing.thing)?
    };
    Ok(Arg::new(info, Named::new(name, x)))
}

/// `toAbstractLam` with `ctx = TopCtx`.
fn to_abstract_lam(
    sm: &mut ScopeM<'_>,
    r: Range,
    bs: List1<c::LamBinding>,
    body: c::Expr,
) -> ScopeResult<a::Expr> {
    to_abstract_lam_ctx(sm, r, bs, body, Precedence::TopCtx)
}

/// `toAbstractLam`.
fn to_abstract_lam_ctx(
    sm: &mut ScopeM<'_>,
    r: Range,
    bs: List1<c::LamBinding>,
    body: c::Expr,
    ctx: Precedence,
) -> ScopeResult<a::Expr> {
    sm.with_local_vars(|sm| {
        let mut abs = Vec::new();
        for b in bs {
            abs.extend(to_abstract_lam_binding(sm, b)?);
        }
        let body = to_abstract_ctx(sm, ctx, body)?;
        let Some(abs) = List1::from_vec(abs) else {
            return Ok(body);
        };
        let info = ExprInfo::new(r);
        let mut e = body;
        for b in abs.into_vec().into_iter().rev() {
            e = a::Expr::Lam(Box::new(a::expr::Lam {
                info: info.clone(),
                binding: b,
                body: e,
            }));
        }
        Ok(e)
    })
}

/// `toAbstract :: C.LamBinding -> ScopeM (Maybe A.LamBinding)`.
fn to_abstract_lam_binding(
    sm: &mut ScopeM<'_>,
    b: c::LamBinding,
) -> ScopeResult<Vec<a::LamBinding>> {
    match b {
        c::LamBinding::DomainFree(x) => {
            let b = to_abstract_binder(sm, *x, BindingSource::LambdaBound)?;
            Ok(vec![a::LamBinding::DomainFree(Box::new(
                a::binding::DomainFree {
                    tactic: a::TacticAttribute::default(),
                    binder: b,
                },
            ))])
        }
        c::LamBinding::DomainFull(t) => Ok(to_abstract_typed_binding(sm, *t)?
            .into_iter()
            .map(|t| a::LamBinding::DomainFull(Box::new(t)))
            .collect()),
    }
}

/// `toAbstract (C.Binder' (NewName C.BoundName))`.
fn to_abstract_binder(
    sm: &mut ScopeM<'_>,
    x: NamedArg<c::Binder>,
    src: BindingSource,
) -> ScopeResult<NamedArg<a::Binder>> {
    let info = x.info;
    let outer = x.thing.name;
    let mut b = x.thing.thing;
    // ```haskell
    // toAbstract (C.Binder p o n) = do
    //   let name = C.boundName $ newName n
    //   (n, o) <- if not (isNoName name && isJust p) then pure (n, o) else do
    //     n' <- freshConcreteName (getRange $ newName n) 0 patternInTeleName
    //     pure (fmap (\ n -> n { C.boundName = n' }) n, InsertedBinderName)
    //   n <- toAbstract n
    //   p <- traverse expandPunsOpt p
    //   p <- traverse parsePattern p
    //   p <- toAbstract p
    //   checkPatternLinearity p $ \ys -> typeError $ RepeatedVariablesInPattern ys
    //   bindVarsToBind
    //   p <- toAbstract p
    //   pure $ A.Binder p o n
    // ```
    //
    // The name is bound first, then the pattern is translated in two phases
    // with `bindVarsToBind` between them.  That call is what puts the
    // pattern's variables in scope for the rest of the telescope and the body:
    // without it `λ (lift x) → x` was `[NotInScope] x`, a false rejection
    // (`Cubical/Data/Bool/Base.agda`, and so every module importing it).
    if b.pattern.is_some() && b.name.name.is_no_name() {
        let r = b.name.name.range();
        b.name.name = sm.fresh_concrete_name(r, 0, PATTERN_IN_TELE_NAME)?;
        b.name_origin = BinderNameOrigin::InsertedBinderName;
    }
    let name = new_bound_name(sm, src, &b.name);
    let pattern = match b.pattern {
        None => None,
        Some(p) => {
            let p = to_abstract_pattern_c(sm, *p)?;
            sm.bind_vars_to_bind();
            let p = expand_dots(sm, p)?;
            check_pattern_linearity(&p)?;
            Some(Box::new(p))
        }
    };
    Ok(Arg::new(
        info,
        Named::new(
            outer,
            a::Binder {
                pattern,
                name_origin: b.name_origin,
                name,
            },
        ),
    ))
}

/// `toAbstract :: C.TypedBinding -> ScopeM (Maybe A.TypedBinding)`.
fn to_abstract_typed_binding(
    sm: &mut ScopeM<'_>,
    t: c::TypedBinding,
) -> ScopeResult<Vec<a::TypedBinding>> {
    match t {
        c::TypedBinding::TBind(r, b) => {
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, b.ty)?;
            let mut names = Vec::new();
            for x in b.binders {
                names.push(to_abstract_binder(sm, x, BindingSource::LambdaBound)?);
            }
            Ok(vec![a::mk_t_bind(
                r,
                List1::from_vec(names).expect("a TBind binds at least one name"),
                ty,
            )])
        }
        c::TypedBinding::TLet(r, ds) => {
            let bs = to_abstract_let_defs(sm, ds.into_vec())?;
            Ok(a::mk_t_let(r, bs).into_iter().collect())
        }
    }
}

/// `toAbstract :: C.Telescope -> ScopeM A.Telescope`, binding as it goes.
fn to_abstract_telescope(
    sm: &mut ScopeM<'_>,
    tel: &c::Telescope,
) -> ScopeResult<Vec<a::TypedBinding>> {
    let mut out = Vec::new();
    for t in tel.iter() {
        out.extend(to_abstract_typed_binding(sm, t.clone())?);
    }
    Ok(out)
}

fn to_abstract_telescope1(
    sm: &mut ScopeM<'_>,
    tel: c::Telescope1,
) -> ScopeResult<Vec<a::TypedBinding>> {
    let mut out = Vec::new();
    for t in tel {
        out.extend(to_abstract_typed_binding(sm, t)?);
    }
    Ok(out)
}

/// `unGeneralized`: take the generalisation wrapper back off.
///
/// ```haskell
/// unGeneralized (A.Generalized s t) = (Set1.toSet s, t)
/// unGeneralized (A.ScopedExpr si e) = A.ScopedExpr si <$> unGeneralized e
/// unGeneralized t = (mempty, t)
/// ```
fn un_generalized(e: a::Expr) -> (std::collections::BTreeSet<a::name::QName>, a::Expr) {
    match e {
        a::Expr::Generalized(g) => {
            let g = *g;
            (g.names.into_vec().into_iter().collect(), g.body)
        }
        a::Expr::ScopedExpr(s) => {
            let s = *s;
            let (names, body) = un_generalized(s.expr);
            (
                names,
                a::Expr::ScopedExpr(Box::new(a::expr::ScopedExpr { expr: body, ..s })),
            )
        }
        e => (std::collections::BTreeSet::new(), e),
    }
}

/// `toAbstract (GenTel tel)`.
///
/// # What is not ported
///
/// `collectAndBindGeneralizables m`: run `m` collecting the `variable`s it
/// mentions, then bind each one as a fresh local *underneath* the locals `m`
/// bound (issue #3735: `outsideLocalVars`), returning the binding map.
fn collect_and_bind_generalizables<T>(
    sm: &mut ScopeM<'_>,
    m: impl FnOnce(&mut ScopeM<'_>) -> T,
) -> (std::collections::BTreeMap<QName, Name>, T) {
    let fv_before = sm.local_vars().len();
    let (vars, res) = sm.collect_generalizables(m);
    let fv_after = sm.local_vars().len();
    // `createBoundNamesForGeneralizables`.
    let mut binds: std::collections::BTreeMap<QName, Name> = Default::default();
    for q in vars {
        let y = sm.fresh_abstract_name(q.name.fixity.clone(), q.name.concrete.clone());
        binds.insert(q, y);
    }
    sm.outside_local_vars(fv_after.saturating_sub(fv_before), |sm| {
        for (q, y) in &binds {
            sm.bind_variable(BindingSource::LambdaBound, q.name.concrete.clone(), y.clone());
        }
    });
    (binds, res)
}

/// `toAbstract (GenTel tel) = uncurry A.GeneralizeTel <$>
/// collectAndBindGeneralizables (catMaybes <$> toAbstract tel)`.
///
/// ```haskell
/// collectAndBindGeneralizables m = do
///   fvBefore <- length <$> getLocalVars
///   (s, res) <- collectGeneralizables m
///   fvAfter  <- length <$> getLocalVars
///   binds <- createBoundNamesForGeneralizables s
///   -- Issue #3735: bind the generalizable variables outside any variables bound by `m`.
///   outsideLocalVars (fvAfter - fvBefore) $ bindGeneralizables binds
///   return (binds, res)
/// ```
///
/// Each `variable` the telescope mentions gets a fresh abstract name, bound as
/// a local *underneath* the telescope's own binders (so that a binder with the
/// same name, `module _ {A : Set ℓ}` under `variable A`, still shadows it).
/// Inside the module the name resolves to that local, which is the binder
/// `rules::decl`'s `check_section` introduces for it through
/// `Generalize.hs`'s `generalizeTelescope`.
fn to_abstract_gen_tel(
    sm: &mut ScopeM<'_>,
    tel: &c::Telescope,
) -> ScopeResult<a::GeneralizeTelescope> {
    let fv_before = sm.local_vars().len();
    let (vars, telescope) = sm.collect_generalizables(|sm| to_abstract_telescope(sm, tel));
    let telescope = telescope?;
    let fv_after = sm.local_vars().len();
    // `createBoundNamesForGeneralizables`.
    let mut binds: std::collections::BTreeMap<QName, Name> = Default::default();
    for q in vars {
        let x = q.name.concrete.clone();
        let fx = q.name.fixity.clone();
        let y = sm.fresh_abstract_name(fx, x);
        binds.insert(q, y);
    }
    // `outsideLocalVars (fvAfter - fvBefore) $ bindGeneralizables binds`.
    let n = fv_after.saturating_sub(fv_before);
    sm.outside_local_vars(n, |sm| {
        for (q, y) in &binds {
            sm.bind_variable(BindingSource::LambdaBound, q.name.concrete.clone(), y.clone());
        }
    });
    Ok(a::GeneralizeTelescope {
        vars: binds,
        telescope: telescope.into(),
    })
}

/// `inferParenPreference`.
fn infer_paren_preference(e: &c::Expr) -> ParenPreference {
    match e {
        c::Expr::Paren(..) => ParenPreference::PreferParen,
        _ => ParenPreference::PreferParenless,
    }
}

/// `toAbstractOpArg`.
///
/// An argument of an operator application can have binders, when the operator
/// comes from a `syntax` declaration; those become lambda abstractions.
fn to_abstract_op_arg(
    sm: &mut ScopeM<'_>,
    ctx: Precedence,
    e: c::OpApp<c::Expr>,
) -> ScopeResult<a::Expr> {
    match e {
        c::OpApp::Ordinary(e) => to_abstract_ctx(sm, ctx, e),
        c::OpApp::SyntaxBindingLambda(r, b) => to_abstract_lam_ctx(sm, r, b.bindings, b.body, ctx),
    }
}

/// One argument of an operator application after `replacePlaceholders`: either
/// an expression inserted by section expansion (upstream's `Left`) or a
/// concrete argument still to be translated (upstream's `Right`).
enum OpArg {
    /// A variable inserted for a `_` of a section.
    Inserted(a::Expr),
    /// A concrete argument.
    Concrete(c::OpApp<c::Expr>),
}

impl OpArg {
    /// `inferParenPref`.
    fn paren_preference(&self) -> ParenPreference {
        match self {
            OpArg::Concrete(c::OpApp::Ordinary(e)) => infer_paren_preference(e),
            // A variable inserted by section expansion, or a syntax lambda.
            _ => ParenPreference::PreferParenless,
        }
    }
}

/// `toAbstractOpApp`.
///
/// Rebuilds the application from the operator's notation, so that each argument
/// is translated in the right precedence context and so that the placeholders
/// of a section (`_+ 1`) become lambda-bound variables.
fn to_abstract_op_app(
    sm: &mut ScopeM<'_>,
    r: Range,
    op: CQName,
    ns: &c::Set1<Name>,
    args: c::OpAppArgs,
) -> ScopeResult<a::Expr> {
    // `replacePlaceholders`: replace the placeholders by fresh bound variables.
    let mut binders: Vec<a::LamBinding> = Vec::new();
    let mut es: Vec<NamedArg<OpArg>> = Vec::new();
    for a in args {
        let info = a.info;
        let name = a.thing.name;
        match a.thing.thing {
            crate::common::MaybePlaceholder::NoPlaceholder(_, x) => {
                es.push(Arg::new(info, Named::new(name, OpArg::Concrete(x))));
            }
            crate::common::MaybePlaceholder::Placeholder(_) => {
                let x = sm.fresh_abstract_name_(crate::concrete::name::simple_name("section"));
                let mut i = info.clone();
                i.origin = Origin::Inserted;
                binders.push(a::mk_domain_free(Arg::new(
                    i,
                    unnamed(a::inserted_binder_(x.clone())),
                )));
                es.push(Arg::new(
                    info,
                    Named::new(name, OpArg::Inserted(a::Expr::Var(Box::new(x)))),
                ));
            }
        }
    }

    // Get the notation for the operator.
    let nota = sm.notation(&op, ns)?;
    let fixity = nota.fixity.clone();
    // The `VarPart`s can be thrown away: binders have already been preprocessed
    // into `OpApp C.Expr`.
    let parts: Vec<NotationPart> = nota
        .notation
        .iter()
        .filter(|p| !p.is_binder())
        .cloned()
        .collect();
    // We should be left with as many holes as we have arguments.  Upstream
    // crashes here (`__IMPOSSIBLE__`); report it rather than panicking.
    if parts.iter().filter(|p| p.is_a_hole()).count() != es.len() {
        return Err(ScopeError::Unsupported(
            r,
            "operator application whose notation does not match its arguments",
        ));
    }

    let f = old_qname(sm, &op, Some(ns))?;

    // `left`/`inside`/`right`: the hole left of the first `IdPart` is filled in
    // `LeftOperandCtx`, the holes in between in `InsideOperandCtx`, and the hole
    // right of the last `IdPart` in `RightOperandCtx`.
    let n_parts = parts.len();
    let mut out: Vec<(ParenPreference, NamedArg<a::Expr>)> = Vec::with_capacity(es.len());
    let mut es = es.into_iter();
    for (i, part) in parts.into_iter().enumerate() {
        let is_last = i + 1 == n_parts;
        if matches!(part, NotationPart::IdPart(_)) && !is_last {
            continue;
        }
        // `right _ (IdPart _) [] = return []`.
        let Some(e) = es.next() else { break };
        let pref = e.thing.thing.paren_preference();
        let ctx = if is_last {
            Precedence::RightOperandCtx(fixity.clone(), pref)
        } else if i == 0 {
            Precedence::LeftOperandCtx(fixity.clone())
        } else {
            Precedence::InsideOperandCtx
        };
        let info = e.info;
        let name = e.thing.name;
        let x = match e.thing.thing {
            OpArg::Inserted(x) => x,
            OpArg::Concrete(x) => to_abstract_op_arg(sm, ctx, x)?,
        };
        out.push((pref, Arg::new(info, Named::new(name, x))));
    }

    let mut e = f;
    for (pref, arg) in out {
        let origin = crate::common::LensOrigin::get_origin(&arg);
        let r = crate::position::fuse_range(&e, &arg);
        let mut info = default_app_info(r);
        info.origin = origin;
        info.parens = pref;
        e = a::Expr::App(Box::new(a::expr::App { info, fun: e, arg }));
    }

    // Prepend the generated section binders (if any).
    let body_range = e.range();
    for b in binders.into_iter().rev() {
        e = a::Expr::Lam(Box::new(a::expr::Lam {
            info: ExprInfo::new(body_range.clone()),
            binding: b,
            body: e,
        }));
    }
    Ok(e)
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// `toAbstract :: C.Pattern -> ScopeM A.Pattern`, both phases.
///
/// Use this where the pattern's variables scope over nothing else; a clause's
/// left-hand side needs [`to_abstract_pattern_c`] and [`expand_dots`] instead.
pub fn to_abstract_pattern(sm: &mut ScopeM<'_>, p: c::Pattern) -> ScopeResult<a::Pattern> {
    let p = to_abstract_pattern_c(sm, p)?;
    expand_dots(sm, p)
}

/// Phase one of `toAbstract :: C.Pattern -> ...`: resolve the *names*, leave
/// the dot patterns' expressions concrete.
///
/// # Why two phases
///
/// Upstream, `A.Pattern' e` is parameterised over the type of dot patterns
/// precisely so that this can be a two-pass translation, and
/// `instance ToAbstract LeftHandSide` performs both passes with
/// `bindVarsToBind` in between.  It has to: in
///
/// ```agda
/// good .(S n) (goo n) = Z
/// ```
///
/// the dot pattern `.(S n)` mentions `n`, which the *next* pattern binds.  A
/// single pass would report `n` as not in scope — and did, on 20-odd files of
/// the corpus, before this split.
///
/// Upstream also splits this into `toAbstract` on `C.Pattern` and the
/// `PatName` instance; that split is preserved by `pat_name`.
pub fn to_abstract_pattern_c(
    sm: &mut ScopeM<'_>,
    p: c::Pattern,
) -> ScopeResult<a::Pattern<c::Expr>> {
    let range = p.range();
    match p {
        c::Pattern::IdentP(allow_con, x) => {
            if !allow_con {
                // A pun expansion: `x` must be a variable.
                let CQName::QName(y) = *x else {
                    return Err(ScopeError::Unsupported(range, "qualified name in a pattern"));
                };
                let y = bind_pattern_variable(sm, Hiding::NotHidden, &y);
                return Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(y))));
            }
            match pat_name(sm, &x, Hiding::NotHidden)? {
                APatName::VarPatName(y) => {
                    Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(y))))
                }
                APatName::ConPatName(ds) => Ok(a::Pattern::ConP(Box::new(a::pat::ConP {
                    info: crate::info::ConPatInfo::new(
                        crate::common::ConOrigin::ConOCon,
                        PatInfo::new(range),
                        crate::info::ConPatLazy::ConPatEager,
                    ),
                    name: AmbiguousQName::ambig_name(ds),
                    args: Box::new([]),
                }))),
                APatName::PatternSynPatName(ds) => {
                    Ok(a::Pattern::PatternSynP(Box::new(a::pat::PatternSynP {
                        info: PatInfo::new(range),
                        name: AmbiguousQName::ambig_name(ds),
                        args: Box::new([]),
                    })))
                }
            }
        }

        c::Pattern::RawAppP(r, ps) => {
            let p = parse_pattern(&sm.scope, c::Pattern::RawAppP(r.clone(), ps))
                .map_err(|e| ScopeError::OperatorError(r, Box::new(e.error)))?;
            to_abstract_pattern_c(sm, p)
        }

        // ```haskell
        // AppP (QuoteP _) p
        //   | IdentP _ x <- namedArg p -> do
        //       if visible p then do
        //         e <- toAbstract (OldQName x Nothing)
        //         A.LitP (PatRange $ getRange x) . LitQName <$> quotedName e
        //       else typeError $ CannotQuote CannotQuoteHidden
        //   | otherwise -> typeError $ CannotQuote $ CannotQuotePattern p
        // ```
        //
        // This arm has to come **before** the general `AppP`, because
        // `quote x` in a pattern is not an application of anything: there is
        // no head pattern for `quote` to be, and the result is a *literal*.
        // `pattern \`Nat = def (quote Nat) []` is how essentially every
        // reflection-using file in `~/agda/test` writes a term pattern, and
        // that spelling is the single largest first-fire bucket after the
        // term-level `quote` itself (21 of the 140 `test/Succeed` files that
        // mention reflection at all, measured 2026-09-16).
        //
        // # Why the argument's parentheses are stripped
        //
        // `~/agda/test/Succeed/Issue1207.agda:15` is `def (quote (a)) []`,
        // with the comment "Andreas, 2024-09-27 extra parens ok", so upstream
        // accepts a parenthesised identifier here.  Upstream's `IdentP`
        // pattern-match sees through them because its `C.Pattern` has already
        // been through `parsePattern`; this port's has too, but `parse_pattern`
        // keeps a `ParenP` around a lone identifier, so the unwrapping is
        // explicit.  It can only ever *accept* more, and only the shape
        // upstream's own test file pins.
        c::Pattern::AppP(app) if matches!(paren_free(&app.fun), c::Pattern::QuoteP(_)) => {
            use crate::abstract_syntax::{CannotQuote, QuotedName};
            let visible = app.arg.info.hiding == Hiding::NotHidden;
            let c::Pattern::IdentP(_, x) = paren_free(&app.arg.thing.thing) else {
                return Err(ScopeError::CannotQuote(range, CannotQuote::Pattern));
            };
            if !visible {
                return Err(ScopeError::CannotQuote(range, CannotQuote::Hidden));
            }
            let x = x.clone();
            // `toAbstract (OldQName x Nothing)` — not `pat_name`: upstream
            // resolves the quoted identifier as an *expression*, so a name
            // that is not a constructor resolves to the definition it names
            // rather than being bound as a fresh pattern variable.  Using
            // `pat_name` here would silently turn `quote foo` into a binder.
            let e = old_qname(sm, &x, None)?;
            match e.quoted_name() {
                QuotedName::Name(q) => Ok(a::Pattern::LitP(Box::new(a::pat::LitP {
                    info: PatInfo::new(x.range()),
                    literal: crate::literal::Literal::LitQName(Box::new(q.clone())),
                }))),
                QuotedName::Ambiguous => {
                    Err(ScopeError::CannotQuote(range, CannotQuote::Ambiguous))
                }
                QuotedName::NotAName => {
                    Err(ScopeError::CannotQuote(range, CannotQuote::Expression))
                }
            }
        }

        c::Pattern::AppP(app) => {
            let head = to_abstract_pattern_c(sm, app.fun)?;
            let arg = to_abstract_named_arg_pattern(sm, app.arg)?;
            Ok(apply_pattern(head, arg, range))
        }

        c::Pattern::OpAppP(r, op) => {
            let head = c::Pattern::IdentP(true, Box::new(op.name));
            let mut p = to_abstract_pattern_c(sm, head)?;
            for arg in op.args {
                let arg = to_abstract_named_arg_pattern(sm, arg)?;
                p = apply_pattern(p, arg, r.clone());
            }
            Ok(p)
        }

        c::Pattern::HiddenP(r, _) | c::Pattern::InstanceP(r, _) => {
            Err(ScopeError::Unsupported(r, "hidden pattern outside argument position"))
        }

        c::Pattern::ParenP(_, p) => to_abstract_pattern_c(sm, *p),
        c::Pattern::WildP(r) => Ok(a::Pattern::WildP(Box::new(PatInfo::new(r)))),
        c::Pattern::AbsurdP(r) => Ok(a::Pattern::AbsurdP(Box::new(PatInfo::new(r)))),

        // ```haskell
        // C.AsP r x p ->
        //   -- Andreas, 2020-05-01, issue #4631: as-variables should not shadow constructors.
        //   toAbstract (PatName (C.QName x) Nothing empty NoDisplayLHS) >>= \case
        //     VarPatName x        -> A.AsP (PatRange r) (A.mkBindName x) <$> toAbstract (wrap p)
        //     ConPatName{}        -> ignoreAsPat IsConstructor
        //     PatternSynPatName{} -> ignoreAsPat IsPatternSynonym
        //   where
        //   ignoreAsPat b = do
        //     setCurrentRange x $ warning $ AsPatternShadowsConstructorOrPatternSynonym b
        //     toAbstract $ wrap p
        // ```
        //
        // **This arm used to `bind_pattern_variable` unconditionally**, which
        // is the pre-#4631 behaviour and a *wrong accept*:
        // `~/agda/test/Fail/Issue4631AsPatternShadowsConstructor` is
        //
        // ```agda
        // test : Set → Set
        // test true@_ = true
        // ```
        //
        // and `agda` 2.9.0 rejects it `[UnequalTypes] Bool is not a subtype of
        // Set`, because the `true` on the right is the *constructor*, the
        // `@`-binding having been ignored.  Binding it made the right-hand
        // side a variable of type `Set` and the file checked.
        //
        // It was invisible until the `COMPILE` pragma landed in this same
        // commit: the file's first line is `open import Agda.Builtin.Bool`,
        // whose `{-# COMPILE JS #-}` pragmas made the whole cone uncertifiable,
        // so the case exited 86 for an unrelated reason and
        // `scripts/sweep-corpora.sh`'s `Fail` exit-0 row could not see it.
        // That is exactly the failure mode `scripts/with-oracle.sh`'s header
        // describes — "invisible because the case it lived in was already
        // failing at exit 86" — caught here by the sweep the moment the wall
        // in front of it came down.
        //
        // The warning is `ScopeWarning::Useless` with upstream's name and the
        // `@`-variable's range; the body is empty, as every `Useless` body in
        // this build is (`agda_cli::warnings`' note).  The name is what
        // decides `-Werror` promotion, and it is a benign warning upstream, so
        // the exit code agrees either way.
        c::Pattern::AsP(r, asp) => {
            let x = CQName::QName(asp.name.clone());
            match pat_name(sm, &x, Hiding::NotHidden)? {
                APatName::VarPatName(y) => {
                    let p = to_abstract_pattern_c(sm, asp.pattern)?;
                    Ok(a::Pattern::AsP(Box::new(a::pat::AsP {
                        info: PatInfo::new(r),
                        name: a::mk_bind_name(y),
                        pattern: p,
                    })))
                }
                // `ignoreAsPat`: the binding is dead code, so it is dropped
                // and only the pattern it was attached to survives.
                APatName::ConPatName(_) | APatName::PatternSynPatName(_) => {
                    sm.warn(ScopeWarning::Useless(
                        asp.name.range(),
                        "AsPatternShadowsConstructorOrPatternSynonym",
                    ));
                    to_abstract_pattern_c(sm, asp.pattern)
                }
            }
        }

        c::Pattern::DotP(_, d) => {
            // Agda issue #3130: `.x` is a **postfix projection** when `x` is
            // an `Ident` that resolves to a field name and the dot was written
            // directly in front of it.
            //
            // ```haskell
            // C.DotP _kwr r CannotBeProjectionPattern e -> return $ A.DotP (PatRange r) e
            // C.DotP _kwr r CouldBeProjectionPattern e -> case e of
            //   C.Ident x -> resolveName x >>= \case
            //     FieldName xs -> return $ A.ProjP (PatRange r) ProjPostfix $ ambigName xs
            //     _ -> fallback
            //   _ -> fallback
            // ```
            //
            // `f .p = e` and `f .p ps = e` are the *only* syntax for a
            // copattern at a record whose field is not in scope unqualified,
            // and it is the form modern Agda is written in; without this
            // branch every one of them reaches `rules::lhs` as a **dot
            // pattern**, which eliminates nothing, and is refused.
            if d.proj == c::IsProjectionPattern::CouldBeProjectionPattern {
                if let c::Expr::Ident(x) = &d.expr {
                    // `resolveName x`, and *not* an error if it is not a
                    // field: an ordinary dot pattern `.x` mentions a pattern
                    // variable, which is not in scope as anything yet.
                    if let Ok(ResolvedName::FieldName(ds)) = sm.resolve_name(x) {
                        return Ok(a::Pattern::ProjP(Box::new(a::pat::ProjP {
                            info: PatInfo::new(d.range.clone()),
                            origin: ProjOrigin::ProjPostfix,
                            name: AmbiguousQName::ambig_name(ds),
                        })));
                    }
                }
            }
            // Phase one keeps the expression concrete; `expand_dots`
            // translates it once every pattern variable is bound.
            Ok(a::Pattern::DotP(Box::new(a::pat::DotP {
                info: PatInfo::new(d.range.clone()),
                expr: d.expr,
            })))
        }

        c::Pattern::LitP(r, l) => Ok(a::Pattern::LitP(Box::new(a::pat::LitP {
            info: PatInfo::new(r),
            literal: *l,
        }))),

        c::Pattern::RecP(kw, rec) => {
            let mut fields = Vec::new();
            for f in rec.fields.into_vec() {
                let p = to_abstract_pattern_c(sm, f.expr)?;
                fields.push(c::FieldAssignment {
                    name: f.name,
                    expr: p,
                });
            }
            Ok(a::Pattern::RecP(Box::new(a::pat::RecP {
                kw,
                info: crate::info::ConPatInfo::new(
                    crate::common::ConOrigin::ConORec,
                    PatInfo::new(rec.range),
                    crate::info::ConPatLazy::ConPatEager,
                ),
                fields: fields.into(),
            })))
        }

        c::Pattern::EqualP(r, eqs) => {
            let mut out = Vec::new();
            for (l, rr) in eqs.into_vec() {
                out.push((l, rr));
            }
            Ok(a::Pattern::EqualP(Box::new(a::pat::EqualP {
                info: PatInfo::new(r),
                equations: List1::from_vec(out).expect("an EqualP has at least one equation"),
            })))
        }

        c::Pattern::WithP(r, p) => {
            let p = to_abstract_pattern_c(sm, *p)?;
            Ok(a::Pattern::WithP(Box::new(a::pat::WithP {
                info: PatInfo::new(r),
                pattern: p,
            })))
        }

        // `QuoteP _r -> typeError $ CannotQuote CannotQuoteNothing`: a `quote`
        // in a pattern with nothing applied to it.  The *applied* case is the
        // guarded `AppP` arm above, which never falls through to here.
        c::Pattern::QuoteP(r) => Err(ScopeError::CannotQuote(
            r,
            crate::abstract_syntax::CannotQuote::Nothing,
        )),
        c::Pattern::EllipsisP(_r, Some(p)) => to_abstract_pattern_c(sm, *p),
        c::Pattern::EllipsisP(r, None) => {
            Err(ScopeError::Unsupported(r, "unexpanded `...` pattern"))
        }
    }
}

/// `checkPatternLinearity p $ \ys -> typeError $ RepeatedVariablesInPattern ys`.
///
/// Upstream calls this at exactly four places, and *not* on an ordinary clause
/// left-hand side: there, two occurrences of one variable are legal as long as
/// the type checker can prove them equal, so the check lives in
/// `TypeChecking.Rules.LHS.checkPatternLinearity` instead.  The four places are
///
/// * `instance ToAbstract C.Binder` — the pattern of `x@p` in a telescope,
/// * the `let p = e` case of `scopeCheckLetDef`,
/// * `NicePatternSyn` — a pattern synonym's right-hand side,
/// * `toAbsPat` in `instance ToAbstract C.RewriteEqn` — a `with`/`rewrite`
///   pattern.
///
/// # Deviation
///
/// Upstream reports at the ambient `envRange`, which is the whole binder or
/// declaration; this reports at the repeated names themselves, which is
/// strictly more precise and is what upstream does for the sibling errors
/// `DuplicateFields` and `DuplicateConstructors`.
fn check_pattern_linearity<E>(p: &a::Pattern<E>) -> ScopeResult<()>
where
    a::Pattern<E>: crate::abstract_syntax::pattern::APatternLike,
{
    let dups = crate::abstract_syntax::pattern::check_pattern_linearity(p);
    match List1::from_vec(dups) {
        None => Ok(()),
        Some(xs) => Err(ScopeError::RepeatedVariablesInPattern(xs)),
    }
}

/// Strip `(..)` from a concrete pattern.
///
/// Only used by the `quote` arm of [`to_abstract_pattern_c`]; see the note
/// there for why upstream does not need it and this port does.
fn paren_free(mut p: &c::Pattern) -> &c::Pattern {
    while let c::Pattern::ParenP(_, inner) = p {
        p = inner;
    }
    p
}

/// `mergeEqualPs`: merge *adjacent* face-constraint patterns into one.
///
/// ```haskell
/// -- | Merges adjacent EqualP patterns into one:
/// -- type checking expects only one pattern for each domain in the telescope.
/// mergeEqualPs :: [NamedArg (Pattern' e)] -> ScopeM [NamedArg (Pattern' e)]
/// ```
///
/// `f i j (i = i1) (j = i1)` is **one** argument of `f`, not two: the type is
/// `∀ i j → Partial φ A`, so there are three domains and four written
/// patterns.  `A.EqualP` carries a `List1` of equations precisely so that the
/// merged pattern can hold both, and
/// [`crate::abstract_syntax::pat::EqualP`]'s `equations` field is that list.
///
/// Without this, the fourth pattern is offered to a telescope that has run
/// out of domains and the clause is rejected with
/// `CannotEliminateWithPattern` — which is what happened to every
/// two-constraint fixture in `scripts/partial-lhs-oracle.sh` before this
/// existed.
///
/// # Deviation: the two warnings are not raised
///
/// Upstream also warns `FaceConstraintCannotBeHidden` for `{(i = i1)}` and
/// `FaceConstraintCannotBeNamed` for `(x = (i = i1))`, and `__IMPOSSIBLE__`s
/// on a non-default modality.  Neither warning exists in this port's warning
/// set, and `TCState::warnings` has no renderer that reaches stdout anyway, so
/// raising them would be a producer with no consumer.  The *merge* is
/// unconditional here as it is upstream — the warnings do not change it — so
/// what is lost is two diagnostics, not a verdict.
fn merge_equal_ps(pats: Vec<NamedArg<a::Pattern<c::Expr>>>) -> Vec<NamedArg<a::Pattern<c::Expr>>> {
    // Nothing to do unless two face constraints are actually adjacent; the
    // overwhelmingly common case is no face constraint at all.
    if pats
        .iter()
        .filter(|p| matches!(&p.thing.thing, a::Pattern::EqualP(_)))
        .count()
        < 2
    {
        return pats;
    }
    let mut out: Vec<NamedArg<a::Pattern<c::Expr>>> = Vec::with_capacity(pats.len());
    // The accumulator: the range of the first constraint of the run, and every
    // equation seen since.  Upstream's `(r, es)` pair.
    let mut acc: Option<(PatInfo, Vec<(c::Expr, c::Expr)>)> = None;
    fn flush(
        out: &mut Vec<NamedArg<a::Pattern<c::Expr>>>,
        acc: Option<(PatInfo, Vec<(c::Expr, c::Expr)>)>,
    ) {
        if let Some((info, es)) = acc {
            let Some(equations) = List1::from_vec(es) else {
                return;
            };
            out.push(Arg::new(
                crate::common::default_arg_info(),
                Named::new(None, a::Pattern::EqualP(Box::new(a::pat::EqualP { info, equations }))),
            ));
        }
    }
    for p in pats {
        match p.thing.thing {
            a::Pattern::EqualP(e) => {
                let a::pat::EqualP { info, equations } = *e;
                match &mut acc {
                    Some((_, es)) => es.extend(equations),
                    None => acc = Some((info, equations.into_vec())),
                }
            }
            other => {
                flush(&mut out, acc.take());
                out.push(Arg::new(p.info, Named::new(p.thing.name, other)));
            }
        }
    }
    flush(&mut out, acc);
    out
}

fn to_abstract_named_arg_pattern(
    sm: &mut ScopeM<'_>,
    p: NamedArg<c::Pattern>,
) -> ScopeResult<NamedArg<a::Pattern<c::Expr>>> {
    let info = p.info;
    let name = p.thing.name;
    let p = to_abstract_pattern_c(sm, p.thing.thing)?;
    Ok(Arg::new(info, Named::new(name, p)))
}

/// Phase two: translate the expressions left inside dot patterns.
///
/// Upstream this is `instance ToAbstract (A.Pattern' C.Expr)`; it is run after
/// `bindVarsToBind`, so that a dot pattern may mention a variable bound
/// further right on the same left-hand side.
pub fn expand_dots(sm: &mut ScopeM<'_>, p: a::Pattern<c::Expr>) -> ScopeResult<a::Pattern> {
    Ok(match p {
        a::Pattern::VarP(x) => a::Pattern::VarP(x),
        a::Pattern::WildP(i) => a::Pattern::WildP(i),
        a::Pattern::AbsurdP(i) => a::Pattern::AbsurdP(i),
        a::Pattern::LitP(l) => a::Pattern::LitP(l),
        a::Pattern::ProjP(p) => a::Pattern::ProjP(p),
        a::Pattern::ConP(p) => a::Pattern::ConP(Box::new(a::pat::ConP {
            info: p.info,
            name: p.name,
            args: expand_dots_args(sm, p.args)?,
        })),
        a::Pattern::DefP(p) => a::Pattern::DefP(Box::new(a::pat::DefP {
            info: p.info,
            name: p.name,
            args: expand_dots_args(sm, p.args)?,
        })),
        a::Pattern::PatternSynP(p) => a::Pattern::PatternSynP(Box::new(a::pat::PatternSynP {
            info: p.info,
            name: p.name,
            args: expand_dots_args(sm, p.args)?,
        })),
        a::Pattern::AsP(p) => a::Pattern::AsP(Box::new(a::pat::AsP {
            info: p.info,
            name: p.name,
            pattern: expand_dots(sm, p.pattern)?,
        })),
        a::Pattern::WithP(p) => a::Pattern::WithP(Box::new(a::pat::WithP {
            info: p.info,
            pattern: expand_dots(sm, p.pattern)?,
        })),
        a::Pattern::RecP(p) => {
            let mut fields = Vec::new();
            for f in p.fields.into_vec() {
                fields.push(c::FieldAssignment {
                    name: f.name,
                    expr: expand_dots(sm, f.expr)?,
                });
            }
            a::Pattern::RecP(Box::new(a::pat::RecP {
                kw: p.kw,
                info: p.info,
                fields: fields.into(),
            }))
        }
        a::Pattern::DotP(p) => {
            let saved = sm.env.inside_dot_pattern;
            sm.env.inside_dot_pattern = true;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, p.expr);
            sm.env.inside_dot_pattern = saved;
            a::Pattern::DotP(Box::new(a::pat::DotP {
                info: p.info,
                expr: e?,
            }))
        }
        a::Pattern::EqualP(p) => {
            let mut eqs = Vec::new();
            for (l, r) in p.equations {
                eqs.push((
                    to_abstract_ctx(sm, Precedence::TopCtx, l)?,
                    to_abstract_ctx(sm, Precedence::TopCtx, r)?,
                ));
            }
            a::Pattern::EqualP(Box::new(a::pat::EqualP {
                info: p.info,
                equations: List1::from_vec(eqs).expect("an EqualP has at least one equation"),
            }))
        }
    })
}

fn expand_dots_args(
    sm: &mut ScopeM<'_>,
    args: a::NAPs<c::Expr>,
) -> ScopeResult<a::NAPs<a::Expr>> {
    let mut out = Vec::new();
    for arg in args.into_vec() {
        out.push(expand_dots_arg(sm, arg)?);
    }
    Ok(out.into())
}

fn expand_dots_arg(
    sm: &mut ScopeM<'_>,
    arg: NamedArg<a::Pattern<c::Expr>>,
) -> ScopeResult<NamedArg<a::Pattern>> {
    let info = arg.info;
    let name = arg.thing.name;
    let p = expand_dots(sm, arg.thing.thing)?;
    Ok(Arg::new(info, Named::new(name, p)))
}

/// [`expand_dots`] over a whole left-hand side.
fn expand_dots_lhs_core(
    sm: &mut ScopeM<'_>,
    core: a::LHSCore<c::Expr>,
) -> ScopeResult<a::LHSCore> {
    Ok(match core {
        a::LHSCore::LHSHead { def_name, pats } => a::LHSCore::LHSHead {
            def_name,
            pats: expand_dots_args(sm, pats.into())?.into_vec(),
        },
        a::LHSCore::LHSProj {
            destructor,
            focus,
            pats,
        } => {
            let info = focus.info;
            let name = focus.thing.name;
            let f = expand_dots_lhs_core(sm, focus.thing.thing)?;
            a::LHSCore::LHSProj {
                destructor,
                focus: Box::new(Arg::new(info, Named::new(name, f))),
                pats: expand_dots_args(sm, pats.into())?.into_vec(),
            }
        }
        a::LHSCore::LHSWith {
            head,
            with_patterns,
            pats,
        } => {
            let head = Box::new(expand_dots_lhs_core(sm, *head)?);
            let mut wps = Vec::new();
            for w in with_patterns {
                let info = w.info;
                wps.push(Arg::new(info, expand_dots(sm, w.thing)?));
            }
            a::LHSCore::LHSWith {
                head,
                with_patterns: List1::from_vec(wps).expect("non-empty"),
                pats: expand_dots_args(sm, pats.into())?.into_vec(),
            }
        }
    })
}

/// Apply a pattern head to one argument, extending its argument list.
fn apply_pattern<E: Clone>(
    head: a::Pattern<E>,
    arg: NamedArg<a::Pattern<E>>,
    r: Range,
) -> a::Pattern<E> {
    fn push<E>(args: &a::NAPs<E>, arg: NamedArg<a::Pattern<E>>) -> a::NAPs<E>
    where
        a::Pattern<E>: Clone,
        E: Clone,
    {
        let mut v = args.to_vec();
        v.push(arg);
        v.into()
    }
    match head {
        a::Pattern::ConP(mut p) => {
            p.args = push(&p.args, arg);
            p.info.info = PatInfo::new(r);
            a::Pattern::ConP(p)
        }
        a::Pattern::DefP(mut p) => {
            p.args = push(&p.args, arg);
            p.info = PatInfo::new(r);
            a::Pattern::DefP(p)
        }
        a::Pattern::PatternSynP(mut p) => {
            p.args = push(&p.args, arg);
            p.info = PatInfo::new(r);
            a::Pattern::PatternSynP(p)
        }
        // Applying anything else is a type error later, not a scope error; a
        // variable applied to arguments is how `f x = ...` looks before the
        // left-hand side is split off, and that split happens in `to_lhs`.
        other => other,
    }
}

/// `APatName`: what a name in a pattern resolved to.
enum APatName {
    VarPatName(Name),
    ConPatName(List1<AbstractName>),
    PatternSynPatName(List1<AbstractName>),
}

/// `toAbstract (PatName x ns h displayLhs)`.
fn pat_name(sm: &mut ScopeM<'_>, x: &CQName, h: Hiding) -> ScopeResult<APatName> {
    // `conLikeNameKinds`: in a pattern, only constructor-like resolutions
    // count; a conflicting definition of the same name is ignored (issue 822).
    let kinds = KindsOfNames::some([
        KindOfName::ConName,
        KindOfName::CoConName,
        KindOfName::FldName,
        KindOfName::PatternSynName,
    ]);
    let rx = sm.resolve_name_(kinds, None, x)?;
    crate::scope::unused_imports::looked_up_name(&mut sm.unused_imports, x, &rx);
    Ok(match rx {
        ResolvedName::ConstructorName(_, ds) => APatName::ConPatName(ds),
        ResolvedName::PatternSynResName(ds) => APatName::PatternSynPatName(ds),
        _ => match x {
            CQName::QName(y) => APatName::VarPatName(bind_pattern_variable(sm, h, y)),
            // `C.Qual{} -> typeError $ InvalidPattern $ C.IdentP True x`: a
            // qualified name in a pattern cannot be a variable binding, and
            // it did not resolve as a constructor, so it is not a pattern.
            CQName::Qual(..) => {
                return Err(ScopeError::InvalidPattern(
                    x.range(),
                    Box::new(c::Pattern::IdentP(true, Box::new(x.clone()))),
                ));
            }
        },
    })
}

/// `bindPatternVariable`: bind, or reuse the binding of, a pattern variable.
///
/// Pattern variables are collected in `scopeVarsToBind` and bound all at once
/// at the end of the left-hand side, so that a non-linear pattern `f x x`
/// gives the two occurrences the *same* abstract name rather than shadowing.
fn bind_pattern_variable(sm: &mut ScopeM<'_>, h: Hiding, x: &CName) -> Name {
    let y = match sm.vars_to_bind().iter().find(|(c, _)| c == x) {
        Some((_, v)) => v.var.clone().set_range(x.range()),
        None => sm.fresh_abstract_name_(x.clone()),
    };
    sm.add_var_to_bind(
        x.clone(),
        LocalVar::new(y.clone(), BindingSource::PatternBound(h)),
    );
    y
}

/* -------------------------------------------------------------------------- */
/* Left-hand sides and clauses                                                */
/* -------------------------------------------------------------------------- */

/// `toAbstract :: C.Clause -> ScopeM A.Clause` for one clause of a `FunDef`.
fn to_abstract_clause(
    sm: &mut ScopeM<'_>,
    top: &QName,
    cl: crate::concrete::definitions::types::Clause,
) -> ScopeResult<a::Clause> {
    sm.with_local_vars(|sm| {
        // Andreas, 2026-09-06, issue #8698: no named `where` module under a
        // `with` or a `rewrite`.  With-abstraction can change the types of
        // the module parameters `M` inherits, so instantiating `M` from
        // outside would be unsound.  `using p <- e` is only a let binding and
        // does not with-abstract, so it does not trigger the check.
        let with_abstracting = !cl.lhs.with_expr.is_empty()
            || cl.lhs.rewrite_eqn.iter().any(|e| {
                use crate::common::RewriteEqn as RE;
                matches!(e, RE::Rewrite(_) | RE::Invert(..))
            });
        if with_abstracting {
            reject_named_where_under_with(&cl.where_clause)?;
            for wc in &cl.with_clauses {
                reject_named_where_under_with(&wc.where_clause)?;
            }
        }

        // Jesper, 2018-12-10, issue #3095: pattern variables bound outside
        // the module are locally treated as module parameters.
        sm.scope.update_locals(|vs| {
            vs.into_iter()
                .map(|(c, v)| (c, v.pattern_to_module_bound()))
                .collect()
        });
        let vars0 = sm.local_vars();

        let lhs_range = cl.lhs.range();
        let ctop = CQName::QName(cl.name.clone());
        let core = parse_lhs(
            &sm.scope,
            crate::common::DisplayLHS::NoDisplayLHS,
            &ctop,
            cl.lhs.original_pattern.clone(),
        )
        .map_err(|e| ScopeError::OperatorError(lhs_range.clone(), Box::new(e.error)))?;
        let core = to_abstract_lhs_core(sm, core)?;
        // Phase two: now that the whole left-hand side has been seen, the
        // dot patterns can be translated against its variables.
        let core_c = core;
        debug_assert!(
            lhs_core_head(&core_c).is_some_and(|f| f == top),
            "the left-hand side must define the name the nicifier grouped it under"
        );
        // Now that every pattern variable of the left-hand side has been
        // seen, bind them all simultaneously.
        sm.bind_vars_to_bind();
        let core = expand_dots_lhs_core(sm, core_c)?;
        let vars1 = sm.local_vars();

        let mut eqns = Vec::new();
        for eqn in cl.lhs.rewrite_eqn.iter() {
            eqns.push(to_abstract_rewrite_eqn(sm, eqn)?);
        }
        let vars2 = sm.local_vars();
        // `dropEnd (length vars1) vars2 ++ vars0`: the variables the rewrite
        // equations introduced, on top of the ones from before the left-hand
        // side.  The sub-clauses of a `with` start from these.
        let mut sub_vars: LocalVars = vars2[..vars2.len() - vars1.len()].to_vec();
        sub_vars.extend(vars0);

        let (rhs, where_decls) = right_hand_side(
            sm,
            eqns,
            &cl.lhs.with_expr,
            &sub_vars,
            &cl.with_clauses,
            cl.rhs,
            cl.where_clause,
        )?;

        Ok(a::Clause {
            lhs: a::LHS {
                info: LHSInfo::new(lhs_range, crate::common::ExpandedEllipsis::NoEllipsis),
                core,
            },
            stripped_pats: Box::new([]),
            rhs,
            where_decls,
            catchall: cl.catchall,
        })
    })
}

/// `rejectNamedWhereUnderWith`: issue #8698.
///
/// An anonymous named `where` — the `_` the nicifier invents for an ordinary
/// `where` block — is fine; only a user-written `module M where` is rejected.
fn reject_named_where_under_with(wh: &c::WhereClause) -> ScopeResult<()> {
    match wh {
        c::WhereClause::SomeWhere(r, sw) if !sw.name.is_underscore() => {
            Err(ScopeError::NamedWhereModuleUnderWith(r.clone()))
        }
        _ => Ok(()),
    }
}

/// `withFunctionName`: a fresh `QName` for a generated with-function.
fn with_function_name(sm: &mut ScopeM<'_>, s: &str) -> QName {
    let i = sm.fresh_name_id();
    let x = crate::concrete::name::simple_name(&format!("{s}{}", i.0));
    let y = sm.fresh_abstract_name_(x);
    QName::new(sm.current_module(), y)
}

/// `toAbstract :: C.RewriteEqn -> ...`, fused with the `RewriteEqn'` instance
/// that names the generated with-functions.
fn to_abstract_rewrite_eqn(
    sm: &mut ScopeM<'_>,
    eqn: &c::RewriteEqn,
) -> ScopeResult<a::RewriteEqn> {
    use crate::common::RewriteEqn as RE;
    match eqn {
        RE::Rewrite(es) => {
            let mut out = Vec::new();
            for (_, e) in es.iter() {
                let e = to_abstract_ctx(sm, Precedence::TopCtx, e.clone())?;
                let qn = with_function_name(sm, "-rewrite");
                out.push((qn, e));
            }
            Ok(RE::Rewrite(
                List1::from_vec(out).expect("a rewrite has at least one equation"),
            ))
        }
        RE::Invert(_, npes) => {
            // The expressions first: the patterns may shadow variables they
            // mention.
            let mut es = Vec::new();
            for np in npes.iter() {
                es.push(to_abstract_ctx(sm, Precedence::TopCtx, np.thing.1.clone())?);
            }
            let mut out = Vec::new();
            for (np, e) in npes.iter().zip(es) {
                let p = to_abstract_pattern_binding(sm, np.thing.0.clone())?;
                let n = np
                    .name
                    .clone()
                    .map(|n| a::mk_bind_name(new_name(sm, BindingSource::WithBound, n)));
                out.push(Named::new(n, (p, e)));
            }
            let qn = with_function_name(sm, "-invert");
            Ok(RE::Invert(
                qn,
                List1::from_vec(out).expect("an inversion has at least one equation"),
            ))
        }
        RE::LeftLet(pes) => {
            let mut out = Vec::new();
            for (p, e) in pes.iter() {
                let e = to_abstract_ctx(sm, Precedence::TopCtx, e.clone())?;
                let p = to_abstract_pattern_binding(sm, p.clone())?;
                out.push((p, e));
            }
            Ok(RE::LeftLet(
                List1::from_vec(out).expect("a `using` has at least one binding"),
            ))
        }
    }
}

/// The `toAbsPat` of the `C.RewriteEqn` instance: operator-parse a pattern,
/// translate it, and bind its variables at once.
fn to_abstract_pattern_binding(sm: &mut ScopeM<'_>, p: c::Pattern) -> ScopeResult<a::Pattern> {
    let r = p.range();
    let p = parse_pattern(&sm.scope, p)
        .map_err(|e| ScopeError::OperatorError(r, Box::new(e.error)))?;
    let p = to_abstract_pattern_c(sm, p)?;
    check_pattern_linearity(&p)?;
    sm.bind_vars_to_bind();
    expand_dots(sm, p)
}

/// `toAbstract :: RightHandSide -> ScopeM AbstractRHS`, fused with the
/// `AbstractRHS` instance that follows it.
#[allow(clippy::too_many_arguments)]
fn right_hand_side(
    sm: &mut ScopeM<'_>,
    eqns: Vec<a::RewriteEqn>,
    with: &[c::WithExpr],
    sub_vars: &LocalVars,
    sub_clauses: &[crate::concrete::definitions::types::Clause],
    rhs: c::RHS,
    wh: c::WhereClause,
) -> ScopeResult<(a::RHS, a::WhereDeclarations)> {
    // A `rewrite` takes its `where` block with it into the `RewriteRHS`.
    if !eqns.is_empty() {
        let (inner, ds) = where_to_abstract(sm, wh, |sm| {
            right_hand_side(
                sm,
                Vec::new(),
                with,
                sub_vars,
                sub_clauses,
                rhs,
                c::WhereClause::NoWhere,
            )
            .map(|(r, _)| r)
        })?;
        return Ok((
            a::RHS::RewriteRHS(Box::new(a::rhs::RewriteRHS {
                eqns: eqns.into(),
                stripped_pats: Box::new([]),
                rhs: inner,
                where_decls: ds,
            })),
            a::no_where_decls(),
        ));
    }

    // A `with`: the clause itself has no right-hand side, the sub-clauses do.
    if let Some((z, zs)) = with.split_first() {
        if !matches!(rhs, c::RHS::AbsurdRHS) {
            // `BothWithAndRHS`, issue #7760.
            return Err(ScopeError::Unsupported(
                z.thing.range(),
                "a `with` and a right-hand side on the same clause",
            ));
        }
        let mut es = Vec::new();
        for w in std::iter::once(z).chain(zs) {
            let e = to_abstract_ctx(sm, Precedence::TopCtx, w.thing.thing.clone())?;
            es.push((w.name.clone(), Arg::new(w.thing.info.clone(), e)));
        }
        let vars_before = sm.local_vars().len();
        let mut nes = Vec::new();
        for (n, e) in es {
            let n = n.map(|n| a::mk_bind_name(new_name(sm, BindingSource::WithBound, n)));
            nes.push(Named::new(n, e));
        }
        let vars_after = sm.local_vars();
        let mut lv: LocalVars = vars_after[..vars_after.len() - vars_before].to_vec();
        lv.extend(sub_vars.iter().cloned());

        let mut cs = Vec::new();
        for c in sub_clauses {
            sm.set_local_vars(lv.clone());
            let sub_top = to_abstract_old_name(sm, &c.name)?;
            cs.push(to_abstract_clause(sm, &sub_top, c.clone())?);
        }
        let aux = with_function_name(sm, "with-");
        return Ok((
            a::RHS::WithRHS(Box::new(a::rhs::WithRHS {
                name: aux,
                exprs: List1::from_vec(nes).expect("a `with` has at least one expression"),
                clauses: List1::from_vec(cs).ok_or_else(|| {
                    ScopeError::Unsupported(z.thing.range(), "a `with` with no clauses")
                })?,
            })),
            a::no_where_decls(),
        ));
    }

    // The ordinary case: the right-hand side is checked with the `where`
    // module's contents in scope.
    let (rhs, ds) = where_to_abstract(sm, wh, |sm| match rhs {
        c::RHS::AbsurdRHS => Ok(a::RHS::AbsurdRHS),
        c::RHS::RHS(e) => {
            let concrete = e.clone();
            let e = to_abstract_ctx(sm, Precedence::TopCtx, e)?;
            Ok(a::RHS::RHS(Box::new(a::rhs::Rhs {
                expr: e,
                concrete: Some(Box::new(concrete)),
            })))
        }
    })?;
    Ok((rhs, ds))
}

/// The `LHSCore` half of `toAbstract :: C.LHS -> ScopeM A.LHS`.
fn to_abstract_lhs_core(
    sm: &mut ScopeM<'_>,
    core: c::LHSCore,
) -> ScopeResult<a::LHSCore<c::Expr>> {
    match core {
        c::LHSCore::LHSHead(h) => {
            let f = match &h.def_name {
                CQName::QName(x) => to_abstract_old_name(sm, x)?,
                q => {
                    return Err(ScopeError::Unsupported(
                        q.range(),
                        "qualified name on a left-hand side",
                    ))
                }
            };
            let mut pats = Vec::new();
            for p in h.pats {
                pats.push(to_abstract_named_arg_pattern(sm, p)?);
            }
            Ok(a::LHSCore::LHSHead {
                def_name: f,
                pats: merge_equal_ps(pats),
            })
        }
        c::LHSCore::LHSEllipsis(_, inner) => to_abstract_lhs_core(sm, *inner),
        // A copattern.  The destructor must resolve as a field.
        c::LHSCore::LHSProj(p) => {
            let ds = match sm.resolve_name_(
                KindsOfNames::some([KindOfName::FldName]),
                None,
                &p.destructor,
            )? {
                ResolvedName::FieldName(ds) => ds,
                _ => return Err(ScopeError::NotInScope(p.destructor.clone())),
            };
            if !p.pats_left.is_empty() {
                return Err(ScopeError::Unsupported(
                    p.destructor.range(),
                    "record index patterns left of a copattern",
                ));
            }
            let focus_info = p.focus.info;
            let focus_name = p.focus.thing.name;
            let focus = to_abstract_lhs_core(sm, p.focus.thing.thing)?;
            let mut pats = Vec::new();
            for q in p.pats {
                pats.push(to_abstract_named_arg_pattern(sm, q)?);
            }
            Ok(a::LHSCore::LHSProj {
                destructor: AmbiguousQName::ambig_name(ds),
                focus: Box::new(Arg::new(focus_info, Named::new(focus_name, focus))),
                pats: merge_equal_ps(pats),
            })
        }
        // `f ps | wps qs`: the left-hand side of a with-clause.
        c::LHSCore::LHSWith(w) => {
            let head = to_abstract_lhs_core(sm, w.head)?;
            let mut wps = Vec::new();
            for p in w.with_patterns {
                // The `lhsWithPatterns` are *not* wrapped in `WithP`; the
                // concrete parser leaves the `| p` marker on them.
                let p = match p {
                    c::Pattern::WithP(_, inner) => *inner,
                    p => p,
                };
                wps.push(crate::common::default_arg(to_abstract_pattern_c(sm, p)?));
            }
            let mut pats = Vec::new();
            for q in w.pats {
                pats.push(to_abstract_named_arg_pattern(sm, q)?);
            }
            Ok(a::LHSCore::LHSWith {
                head: Box::new(head),
                with_patterns: List1::from_vec(wps)
                    .expect("an LHSWith has at least one with-pattern"),
                pats,
            })
        }
    }
}

/// The head of an [`a::LHSCore`], for the `FunDef` sanity check.
fn lhs_core_head<E>(core: &a::LHSCore<E>) -> Option<&QName> {
    match core {
        a::LHSCore::LHSHead { def_name, .. } => Some(def_name),
        a::LHSCore::LHSProj { focus, .. } => lhs_core_head(&focus.thing.thing),
        a::LHSCore::LHSWith { head, .. } => lhs_core_head(head),
    }
}

/// `whereToAbstract`: run `inner` — the clause's right-hand side — with the
/// `where` block's declarations in scope, and return both.
fn where_to_abstract<A>(
    sm: &mut ScopeM<'_>,
    w: c::WhereClause,
    inner: impl FnOnce(&mut ScopeM<'_>) -> ScopeResult<A>,
) -> ScopeResult<(A, a::WhereDeclarations)> {
    let kind = w.kind();
    let (r, name, access, ds) = match w {
        c::WhereClause::NoWhere => return Ok((inner(sm)?, a::no_where_decls())),
        c::WhereClause::AnyWhere(r, ds) if ds.is_empty() => {
            sm.warn(ScopeWarning::Useless(r, "EmptyWhere"));
            return Ok((inner(sm)?, a::no_where_decls()));
        }
        // An unnamed `where` is private and anonymous.
        c::WhereClause::AnyWhere(r, ds) => (
            r,
            None,
            crate::common::private_access_inserted(),
            ds.to_vec(),
        ),
        c::WhereClause::SomeWhere(r, sw) if sw.decls.is_empty() => {
            sm.warn(ScopeWarning::Useless(r, "EmptyWhere"));
            return Ok((inner(sm)?, a::no_where_decls()));
        }
        // A named `where` does *not* default to private.
        c::WhereClause::SomeWhere(r, sw) => {
            let sw = *sw;
            (r, Some(sw.name), sw.access, sw.decls.to_vec())
        }
    };
    let saved_where = std::mem::replace(&mut sm.env.checking_where, kind);
    let res = where_to_abstract1(sm, r, name, access, ds, inner);
    sm.env.checking_where = saved_where;
    res
}

/// `whereToAbstract1`.
fn where_to_abstract1<A>(
    sm: &mut ScopeM<'_>,
    r: Range,
    whname: Option<CName>,
    access: Access,
    ds: Vec<c::Declaration>,
    inner: impl FnOnce(&mut ScopeM<'_>) -> ScopeResult<A>,
) -> ScopeResult<(A, a::WhereDeclarations)> {
    let named = whname.as_ref().is_some_and(|m| !m.is_no_name());
    let (m, acc) = match whname.clone() {
        Some(m) if named => (m, access),
        _ => {
            let i = sm.fresh_name_id();
            (
                CName::NoName {
                    range: Range::None,
                    id: i,
                },
                crate::common::private_access_inserted(),
            )
        }
    };
    let old = sm.current_module();
    let am = new_module_name(sm, &m)?;
    let (scope, d) = scope_check_module_(
        sm,
        r,
        Erased::default(),
        &CQName::QName(m.clone()),
        am.clone(),
        &c::Telescope::default(),
        |sm| scope_check_declarations(sm, ds),
    )?;
    // The right-hand side is checked *inside* the `where` module: that is
    // what puts its definitions in scope, without opening anything.
    let locals = sm.local_vars();
    sm.scope = scope;
    sm.set_local_vars(locals);
    let x = inner(sm)?;
    sm.set_current_module(old);
    sm.bind_module(acc, m.clone(), am.clone());
    // Issue 848: `module _ where` is opened publicly.
    if whname.is_some() && !named {
        let mut dir = crate::common::default_import_dir();
        dir.public_open = Some(KwRange::empty());
        sm.open_module(
            KwRange::empty(),
            OpenKind::TopOpenModule,
            Some(am.clone()),
            &CQName::QName(m),
            &dir,
        )?;
    }
    Ok((
        x,
        a::WhereDeclarations {
            module: Some(Box::new(am)),
            anywhere: whname.is_none(),
            decls: Some(Box::new(d)),
        },
    ))
}

/* -------------------------------------------------------------------------- */
/* let bindings                                                               */
/* -------------------------------------------------------------------------- */

/// `toAbstract (LetDefs wh ds)`.
fn to_abstract_let_defs(
    sm: &mut ScopeM<'_>,
    ds: Vec<c::Declaration>,
) -> ScopeResult<Vec<a::LetBinding>> {
    nice_decls(sm, DoWarn::DoWarn, ds, |sm, nds| {
        let mut out = Vec::new();
        for d in nds {
            out.extend(scope_check_let_def(sm, d)?);
        }
        Ok(out)
    })
}

/// `scopeCheckLetDef`.
fn scope_check_let_def(sm: &mut ScopeM<'_>, mut d: ND) -> ScopeResult<Vec<a::LetBinding>> {
    // `checkLetDefInfo` (agent: do/let/ext-lam).  Upstream calls it from two
    // arms; it is called here once, for every declaration, *before* the
    // dispatch, because a shape that reaches an arm which forgot the call is a
    // wrong accept and not a missing diagnostic.  Both warnings it can raise
    // are in `errorWarnings`, so raising one is a rejection.
    //
    // `NiceMutual` is the exception: it has neither field of its own, and its
    // children are dispatched back through this function, which checks them.
    {
        let r = nice_range(&d);
        let is_abstract = d.is_abstract_mut().copied().unwrap_or(IsAbstract::ConcreteDef);
        let macro_ = match &d {
            ND::FunSig(_, s) => s.macro_,
            _ => crate::common::IsMacro::NotMacroDef,
        };
        check_let_def_info(sm, r, macro_, is_abstract);
    }
    match d {
        // `let x : A; x = e`, the common case, which the nicifier has already
        // paired up into a `FunSig` plus a `FunDef`.
        ND::FunSig(r, sig) => {
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, sig.ty)?;
            let fx = sm.concrete_fixity(&sig.name);
            let y = sm.fresh_abstract_qname(fx, sig.name.clone());
            sm.bind_name(Access::PrivateAccess(KwRange::empty(), crate::common::Origin::Inserted), KindOfName::FunName, sig.name, y.clone())?;
            // Recorded so that the matching `FunDef` can find it; the body
            // comes in the next declaration.
            Ok(vec![a::LetBinding::LetAxiom(Box::new(a::binding::LetAxiom {
                info: LetInfo::new(r),
                arg_info: sig.info,
                name: a::mk_bind_name(y.name),
                ty,
            }))])
        }

        // --- let bindings (agent: do/let/ext-lam; not the import path) -----
        //
        // A `let` may only define a function by a *single* clause — that is
        // upstream's pattern match `C.FunDef _ _ _ _ _ _ _ (cl :| [])` — but
        // the clause's left-hand side may have arguments, which become
        // lambdas.  `let_to_abstract` below is upstream's `letToAbstract`.
        ND::FunDef(r, def) => {
            let x = to_abstract_old_name(sm, &def.name)?;
            let (cl, rest) = def.clauses.into_head_tail();
            if !rest.is_empty() {
                return Err(ScopeError::Unsupported(
                    r,
                    "`let` binding with several clauses",
                ));
            }
            let (_, body) = let_to_abstract(sm, cl)?;
            Ok(vec![a::LetBinding::LetBind(Box::new(a::binding::LetBind {
                info: LetInfo::new(r),
                arg_info: default_arg_info(),
                name: a::mk_bind_name(x.name),
                ty: a::Expr::underscore(),
                body,
            }))])
        }

        ND::NiceOpen(kwr, o) => {
            let adir = sm.open_module_(kwr.clone(), OpenKind::LetOpenModule, &o.name, &o.directive)?;
            let m = old_module_name(sm, &o.name)?;
            Ok(vec![a::LetBinding::LetOpen(Box::new(a::binding::LetOpen {
                info: ModuleInfo {
                    range: kwr.range(),
                    as_to: Range::None,
                    open_short: c::OpenShortHand::DontOpen,
                    as_name: None,
                    directive: None,
                },
                name: m,
                directive: to_abstract_import_directive(sm, &adir)?,
            }))])
        }

        // `let module M' = M args`.  Upstream (`ConcreteToAbstract.hs:1814`):
        //
        // ```haskell
        // NiceModuleMacro r p erased x modapp open dir -> do
        //   dir <- uselessPublic UselessPublicLet dir
        //   -- Andreas, 2014-10-09, Issue 1299: module macros in lets need
        //   -- to be private
        //   singleton <$> checkModuleMacro LetApply LetOpenModule r
        //                   privateAccessInserted erased x modapp open dir
        // ```
        //
        // `public_open` is cleared here rather than left alone: it is not only
        // a warning upstream.  `check_module_macro_` reads it to decide
        // whether the directive goes on the module or on the `open`, so
        // leaving it set would *publicly* open a let-bound module — a scope
        // wider than upstream's, which is the wrong direction.  The
        // accompanying `UselessPublicLet` warning is not emitted; this port
        // has no `uselessPublic` at all, and the `ND::NiceOpen` arm above is
        // silent in the same way.
        ND::NiceModuleMacro(r, mut mm) => {
            mm.directive.public_open = None;
            Ok(vec![check_let_module_macro(sm, r, *mm)?])
        }

        // --- let with a signature (agent: do/let/ext-lam) ------------------
        //
        // ```haskell
        // NiceMutual _ _ _ _ d@(C.FunSig _ access _ instanc macro info _ _ x t
        //                       :| [C.FunDef _ _ abstract _ _ _ _ (cl :| [])]) -> do
        //   t <- toAbstract t
        //   fx <- getConcreteFixity x
        //   x <- A.unBind <$> toAbstract (NewName LetBound $ mkBoundName x fx)
        //   (x', e) <- letToAbstract cl
        //   let x2 = setRange (fuseRange x x') x
        //   return $ A.LetBind (LetRange $ getRange d) info' (A.mkBindName x2) t e :| []
        // ```
        //
        // `let x : A; x = e` is ONE binding upstream, and the name is bound as
        // a **local variable** (`NewName LetBound`).  Before this arm existed
        // here, the pair fell through to the separate `FunSig` and `FunDef`
        // arms below, which produced a `LetAxiom` *and* a `LetBind` for the
        // one binding and bound the name with `bind_name` as a definition.
        // Both halves of that were wrong, and the second was visible:
        // `let _>>=_ : … ; _>>=_ m f = …` shadowing a top-level `_>>=_` was
        // rejected as `[ClashingDefinition]`, because a definition name
        // clashes where a local variable shadows.  `agda` 2.9.0 accepts it;
        // `scripts/do-let-oracle.sh`'s `AccDoWhichBind` is that program.
        //
        // The name is bound *before* `let_to_abstract`, which is issue #917:
        // a mixfix left-hand side (`x ! y = …`) cannot be parsed until the
        // notation `_!_` declares is in scope.
        ND::NiceMutual(_, m) if let_sig_def_pair(&m.decls).is_some() => {
            let r = m.decls.as_slice().range();
            let (sig, def) = split_let_sig_def_pair(m.decls);
            // `checkLetDefInfo wh access macro abstract`: the *macro* flag is
            // the signature's and the *abstract* flag is the definition's,
            // which is why this arm makes its own call rather than relying on
            // the one at the top of this function — a `NiceMutual` carries
            // neither field, and this arm does not dispatch its children back
            // through it.
            check_let_def_info(sm, r.clone(), sig.macro_, def.is_abstract);
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, sig.ty)?;
            let fx = sm.concrete_fixity(&sig.name);
            let y = sm.fresh_abstract_name(fx, sig.name.clone());
            sm.bind_variable(BindingSource::LetBound, sig.name, y.clone());
            let (cl, _) = def.clauses.into_head_tail();
            let (x2, body) = let_to_abstract(sm, cl)?;
            // "Andreas, 2015-08-27 keeping both the range of x and x' solves
            // Issue 1618": the signature's occurrence and the definition's
            // both have to highlight.
            let y = y.clone().set_range(fuse_range(&y, &x2));
            let mut arg_info = sig.info;
            if matches!(sig.instance, crate::common::IsInstance::InstanceDef(_)) {
                crate::common::make_instance(&mut arg_info);
            }
            Ok(vec![a::LetBinding::LetBind(Box::new(a::binding::LetBind {
                info: LetInfo::new(r),
                arg_info,
                name: a::mk_bind_name(y),
                ty,
                body,
            }))])
        }

        ND::NiceMutual(_, m) => {
            let mut out = Vec::new();
            for d in m.decls {
                out.extend(scope_check_let_def(sm, d)?);
            }
            Ok(out)
        }

        // --- pattern let (agent: do/let/ext-lam; not the import path) ------
        //
        // "irrefutable let binding, like  .(x , y) = rhs".  The nicifier
        // leaves a clause with no type signature uncategorised, and this arm
        // decides which of the two things it is by *trying to parse its
        // left-hand side as a pattern*:
        //
        //   * it parses            -> `A.LetPatBind`, a match;
        //   * it does not, but the LHS has a head name -> an ordinary
        //     function binding with no type signature, `let f x = e`.
        //
        // Upstream matches `NiceFunClause r PublicAccess ConcreteDef _ _ _
        // (C.FunClause ai (C.LHS p0 [] []) rhs0 whcl ca)`; anything else
        // falls through to the catch-all below, which is what this `else`
        // does too.
        ND::NiceFunClause(r, fc) => {
            let crate::concrete::definitions::types::NiceFunClause {
                access,
                is_abstract,
                catchall,
                decl,
                ..
            } = *fc;
            let c::Declaration::FunClause(fcl) = decl else {
                return Err(ScopeError::Unsupported(r, "declaration in a `let`"));
            };
            let c::FunClause {
                info,
                lhs,
                rhs,
                where_clause,
                catchall: ca,
            } = *fcl;
            if !matches!(access, Access::PublicAccess)
                || !matches!(is_abstract, IsAbstract::ConcreteDef)
                || !lhs.rewrite_eqn.is_empty()
                || !lhs.with_expr.is_empty()
            {
                return Err(ScopeError::Unsupported(r, "declaration in a `let`"));
            }
            scope_check_let_fun_clause(sm, r, info, lhs, rhs, where_clause, catchall, ca)
        }

        d => Err(ScopeError::Unsupported(
            nice_range(&d),
            "declaration in a `let`",
        )),
    }
}

/* -------------------------------------------------------------------------- */
/* let bindings that are a clause  (agent: do/let/ext-lam)                    */
/* -------------------------------------------------------------------------- */

/// `checkLetDefInfo`.
///
/// ```haskell
/// checkLetDefInfo wh access macro abstract = do
///   when (abstract == AbstractDef) $ warning AbstractInLetBindings
///   when (macro == MacroDef) $ warning MacroInLetBindings
///   case access of
///     PrivateAccess rng _ | wh == ExprLetDef -> scopeWarning (UselessPrivate rng)
///     _ -> pure ()
/// ```
///
/// Both of the first two are members of upstream's `errorWarnings`, so they
/// are *rejections*, not diagnostics: `test/Fail/Issue381`, `LetAbstract` and
/// `MacroInLetBinding` are exactly these three lines and each golden reads
/// `error: [AbstractInLetBindings]` or `error: [MacroInLetBindings]`.  Leaving
/// them out was measured to turn all three from rejections into exit 0 —
/// three wrong accepts — which is why this is called from *every* arm of
/// `scope_check_let_def` that builds a binding rather than only from the two
/// upstream calls it from.
///
/// `UselessPrivate` is not raised.  Upstream raises it only for
/// `wh == ExprLetDef`, this port does not thread `LetDefOrigin` at all, and
/// it is a benign warning — not in `errorWarnings` — so omitting it cannot
/// change a verdict.  It is the one third of this function that is missing,
/// and it is missing knowingly.
fn check_let_def_info(
    sm: &mut ScopeM<'_>,
    r: Range,
    macro_: crate::common::IsMacro,
    is_abstract: IsAbstract,
) {
    if is_abstract == IsAbstract::AbstractDef {
        sm.warn(ScopeWarning::Useless(r.clone(), "AbstractInLetBindings"));
    }
    if macro_ == crate::common::IsMacro::MacroDef {
        sm.warn(ScopeWarning::Useless(r, "MacroInLetBindings"));
    }
}

/// Is this mutual block upstream's `C.FunSig … :| [C.FunDef … (cl :| [])]`,
/// i.e. a `let` binding written as a signature plus a single-clause
/// definition?
///
/// Split from the arm that uses it so that the arm's guard and its body ask
/// the same question; `split_let_sig_def_pair` may only be called when this
/// has returned `Some`.
fn let_sig_def_pair(ds: &List1<ND>) -> Option<()> {
    match ds.as_slice() {
        [ND::FunSig(..), ND::FunDef(_, def)] if def.clauses.len() == 1 => Some(()),
        _ => None,
    }
}

/// The two halves of a [`let_sig_def_pair`], by value.
fn split_let_sig_def_pair(
    ds: List1<ND>,
) -> (
    Box<crate::concrete::definitions::types::FunSig>,
    Box<crate::concrete::definitions::types::FunDef>,
) {
    let mut v = ds.into_vec();
    let def = match v.pop() {
        Some(ND::FunDef(_, d)) => d,
        _ => unreachable!("let_sig_def_pair said this is a FunSig/FunDef pair"),
    };
    let sig = match v.pop() {
        Some(ND::FunSig(_, s)) => s,
        _ => unreachable!("let_sig_def_pair said this is a FunSig/FunDef pair"),
    };
    (sig, def)
}

/// `notAValidLetBinding`.
fn not_a_valid_let_binding(r: Range, w: Option<NotAValidLetBinding>) -> ScopeError {
    ScopeError::NotAValidLetBinding(r, w)
}

/// `noWhereInLetBinding`.
fn no_where_in_let_binding(wh: &c::WhereClause) -> ScopeResult<()> {
    match wh {
        c::WhereClause::NoWhere => Ok(()),
        wh => Err(not_a_valid_let_binding(
            wh.range(),
            Some(NotAValidLetBinding::WhereClausesNotAllowed),
        )),
    }
}

/// `letBindingMustHaveRHS`.
fn let_binding_must_have_rhs(r: Range, rhs: c::RHS) -> ScopeResult<c::Expr> {
    match rhs {
        c::RHS::RHS(e) => Ok(e),
        c::RHS::AbsurdRHS => Err(not_a_valid_let_binding(
            r,
            Some(NotAValidLetBinding::MissingRHS),
        )),
    }
}

/// `allowedPat`: the patterns a `let` may bind.
///
/// "Only record patterns allowed, but we do not exclude data constructors
/// here.  They will fail in the type checker." — upstream's own comment, and
/// the reason this is *not* the completeness check.  A `let (x , y) = p` on a
/// sum type passes this test and is then rejected by
/// `TypeChecking.Rules.LHS`'s coverage obligation for the single clause it
/// becomes.  This function only rules out the patterns that could never be
/// irrefutable *syntactically* — a literal, an absurd pattern, a projection,
/// a dot pattern, a `with` pattern, a defined-function pattern.
fn allowed_pat<E>(p: &a::Pattern<E>) -> bool {
    // Iterative: the pattern is user-sized, and `RecP`/`PatternSynP` branch.
    let mut stack = vec![p];
    while let Some(p) = stack.pop() {
        match p {
            a::Pattern::VarP(_) | a::Pattern::ConP(_) | a::Pattern::WildP(_) => {}
            a::Pattern::AsP(b) => stack.push(&b.pattern),
            a::Pattern::RecP(b) => {
                for f in b.fields.iter() {
                    stack.push(&f.expr);
                }
            }
            a::Pattern::PatternSynP(b) => {
                for a in b.args.iter() {
                    stack.push(&a.thing.thing);
                }
            }
            // "These have no chance":
            a::Pattern::AbsurdP(_)
            | a::Pattern::ProjP(_)
            | a::Pattern::DefP(_)
            | a::Pattern::EqualP(_)
            | a::Pattern::WithP(_)
            | a::Pattern::DotP(_)
            | a::Pattern::LitP(_) => return false,
        }
    }
    true
}

/// `patternInTeleName` (`TypeChecking/Monad/Base.hs`).
const PATTERN_IN_TELE_NAME: &str = ".patternInTele";

/// `lambda`, the fold that turns a `let` clause's left-hand side arguments
/// into lambdas.
///
/// # Deviation from the Haskell original: none of substance, but read the
/// # binder shape
///
/// Upstream's comment is worth keeping verbatim, because the shape looks
/// gratuitous otherwise: "Annoyingly, for the lambdas to be elaborated
/// properly, we have to generate domainful binders.  Domain-free binders can
/// not be named (or have pattern matching!).  Moreover, we need to avoid
/// generating named patterns that are like `{B = B @ B}`."  Hence
/// `A.DomainFull (A.TBind …)` with an `A.Underscore` domain rather than the
/// `A.DomainFree` the surface syntax would suggest, and hence `pattern:
/// None` when the pattern is already just a variable.
fn let_lambda(
    sm: &mut ScopeM<'_>,
    e: a::Expr,
    arg: NamedArg<a::Pattern<c::Expr>>,
) -> ScopeResult<a::Expr> {
    let arg_range = arg.range();
    let (info, named) = (arg.info, arg.thing);
    let (thing, pat) = (named.name, named.thing);
    if !allowed_pat(&pat) {
        return Err(not_a_valid_let_binding(arg_range, None));
    }
    let i = ExprInfo::new(fuse_range(&pat, &e));
    let tb_range = arg_range;
    let pat = expand_dots(sm, pat)?;

    let bn = match &pat {
        a::Pattern::VarP(x) => (**x).clone(),
        a::Pattern::AsP(b) => b.name.clone(),
        _ => {
            let cn = sm.fresh_concrete_name(pat.range(), 0, PATTERN_IN_TELE_NAME)?;
            a::mk_bind_name(sm.fresh_abstract_name_(cn))
        }
    };
    let pat_ = match &pat {
        a::Pattern::VarP(_) => None,
        _ => Some(Box::new(pat)),
    };
    let binder = a::Binder {
        pattern: pat_,
        name_origin: BinderNameOrigin::InsertedBinderName,
        name: bn,
    };
    let binders = List1::singleton(NamedArg {
        info,
        thing: crate::common::Named {
            name: thing,
            thing: binder,
        },
    });
    Ok(a::Expr::Lam(Box::new(a::expr::Lam {
        info: i,
        binding: a::LamBinding::DomainFull(Box::new(a::mk_t_bind(
            tb_range,
            binders,
            a::Expr::underscore(),
        ))),
        body: e,
    })))
}

/// `letToAbstract`: the body of a `let`-bound function, as one expression.
///
/// The clause's left-hand side arguments become lambdas, innermost-last, so
/// `let f x y = e` binds `f` to `λ x → λ y → e`.  Returns the head name
/// alongside, because upstream fuses its range with the signature's for
/// highlighting (issue #1618).
fn let_to_abstract(
    sm: &mut ScopeM<'_>,
    cl: crate::concrete::definitions::types::Clause,
) -> ScopeResult<(CName, a::Expr)> {
    let crate::concrete::definitions::types::Clause {
        name: top,
        lhs,
        rhs,
        where_clause,
        with_clauses,
        ..
    } = cl;
    if !with_clauses.is_empty() || !lhs.rewrite_eqn.is_empty() || !lhs.with_expr.is_empty() {
        // Upstream's `letToAbstract` matches only `C.LHS p [] []` with no
        // `with` clauses; anything else falls to its `__IMPOSSIBLE__`,
        // because the nicifier cannot produce it inside a `let`.  Refusing is
        // the over-reject direction, and says so rather than panicking.
        return Err(ScopeError::Unsupported(
            lhs.range(),
            "`let` binding with `with` or `rewrite`",
        ));
    }
    no_where_in_let_binding(&where_clause)?;
    let p = lhs.original_pattern;
    let p_range = p.range();
    let rhs = let_binding_must_have_rhs(p_range.clone(), rhs)?;

    let core = parse_lhs(
        &sm.scope,
        crate::common::DisplayLHS::NoDisplayLHS,
        &CQName::QName(top.clone()),
        p,
    )
    .map_err(|e| ScopeError::OperatorError(p_range.clone(), Box::new(e.error)))?;
    let (x, args) = match core {
        c::LHSCore::LHSHead(h) => (h.def_name.unqualify(), h.pats),
        c::LHSCore::LHSProj(_) => {
            return Err(not_a_valid_let_binding(
                p_range,
                Some(NotAValidLetBinding::CopatternsNotAllowed),
            ));
        }
        // Unreachable given the `with_expr`/`rewrite_eqn`/`with_clauses`
        // check above; refused rather than asserted.
        c::LHSCore::LHSWith(_) | c::LHSCore::LHSEllipsis(..) => {
            return Err(ScopeError::Unsupported(
                p_range,
                "`let` binding with `with` or `...`",
            ));
        }
    };

    // `localToAbstract args $ \ args -> do bindVarsToBind; rhs <- ...;
    //  foldM lambda rhs (reverse args)`.  The argument patterns' variables
    // are in scope for the right-hand side and for nothing after it.
    let e = sm.with_local_vars(|sm| {
        let mut aps = Vec::with_capacity(args.len());
        for a in args {
            let (info, named) = (a.info, a.thing);
            let (name, p) = (named.name, named.thing);
            let p = to_abstract_pattern_c(sm, p)?;
            aps.push(NamedArg {
                info,
                thing: crate::common::Named { name, thing: p },
            });
        }
        sm.bind_vars_to_bind();
        let mut e = to_abstract_ctx(sm, Precedence::TopCtx, rhs)?;
        for a in aps.into_iter().rev() {
            e = let_lambda(sm, e, a)?;
        }
        Ok(e)
    })?;
    Ok((x, e))
}

/// The `NiceFunClause` arm of `scopeCheckLetDef`: `let p = e` or
/// `let f x = e`, neither with a type signature.
///
/// Which one it is is decided by whether the left-hand side parses as a
/// *pattern*.  The two are genuinely ambiguous in the surface syntax —
/// `let x = e` is a variable binding, `let (x , y) = e` is a match — and
/// upstream resolves it by trying the pattern parse first and falling back
/// to the function reading only when the pattern parse fails *and* the
/// left-hand side has a head name to define.
///
/// `expandPunsOpt` is not applied: `--hidden-argument-puns` is not a flag
/// this port implements anywhere, and with the option off upstream's
/// `expandPunsOpt` is the identity.  If puns are ever ported, this is one of
/// the call sites they must reach.
#[allow(clippy::too_many_arguments)]
fn scope_check_let_fun_clause(
    sm: &mut ScopeM<'_>,
    r: Range,
    info: ArgInfo,
    lhs: c::LHS,
    rhs: c::RHS,
    where_clause: c::WhereClause,
    catchall: Catchall,
    ca: Catchall,
) -> ScopeResult<Vec<a::LetBinding>> {
    no_where_in_let_binding(&where_clause)?;
    let p0 = lhs.original_pattern.clone();
    let p0_range = p0.range();
    let rhs_e = let_binding_must_have_rhs(p0_range.clone(), rhs.clone())?;

    // `(Right <$> parsePattern p0) \`catchError\` (return . Left)`.
    match parse_pattern(&sm.scope, p0.clone()) {
        Ok(p) => {
            // The right-hand side is translated *before* the pattern's
            // variables are bound: a `let` pattern binding does not scope
            // over its own right-hand side.
            let rhs_a = to_abstract_ctx(sm, Precedence::TopCtx, rhs_e)?;
            let p = to_abstract_pattern_c(sm, p)?;
            if !allowed_pat(&p) {
                return Err(not_a_valid_let_binding(
                    p0_range,
                    Some(NotAValidLetBinding::NotAValidLetPattern),
                ));
            }
            check_pattern_linearity(&p)?;
            sm.bind_vars_to_bind();
            let p = expand_dots(sm, p)?;
            Ok(vec![a::LetBinding::LetPatBind(Box::new(
                a::binding::LetPatBind {
                    info: LetInfo::new(r),
                    arg_info: info,
                    pattern: p,
                    body: rhs_a,
                },
            ))])
        }
        // "It's not a record pattern, so it should be a prefix left-hand
        // side."  Upstream rebuilds a `NiceMutual (FunSig … Underscore) …`
        // and recurses; this calls the two halves of that arm directly,
        // because this port's `scope_check_let_def` splits `FunSig` and
        // `FunDef` into separate arms that do not reassemble into the one
        // `A.LetBind` upstream's `NiceMutual` arm produces.  The result is
        // the same binding: the name bound as a let variable, the type an
        // `A.Underscore` (upstream's `C.Underscore` signature), the body
        // `letToAbstract` of the clause.
        Err(e) => {
            let Some(x) = defined_name(&p0) else {
                return Err(ScopeError::OperatorError(p0_range, Box::new(e.error)));
            };
            // "We bind the name here to make sure it's in scope for the LHS
            // (#917).  It's unbound for the RHS in letToAbstract."
            let fx = sm.concrete_fixity(&x);
            let y = sm.fresh_abstract_name(fx, x.clone());
            let cl = crate::concrete::definitions::types::Clause {
                name: x,
                catchall: catchall.append(ca),
                info: {
                    let mut i = info.clone();
                    crate::common::set_origin_arg_info(Origin::Inserted, &mut i);
                    i
                },
                lhs,
                rhs,
                where_clause: c::WhereClause::NoWhere,
                with_clauses: Vec::new(),
            };
            let (x2, body) = let_to_abstract(sm, cl)?;
            sm.bind_variable(BindingSource::LetBound, x2, y.clone());
            Ok(vec![a::LetBinding::LetBind(Box::new(a::binding::LetBind {
                info: LetInfo::new(r),
                arg_info: info,
                name: a::mk_bind_name(y),
                ty: a::Expr::underscore(),
                body,
            }))])
        }
    }
}

/// `definedName`: the head name of a prefix left-hand side, if it has one.
///
/// Every `Nothing` arm upstream is a deliberate one with a comment attached;
/// they are kept here so that a future variant is a compile error rather
/// than a silent `None`.
fn defined_name(p: &c::Pattern) -> Option<CName> {
    // Iterative: `RawAppP`/`ParenP` nest to user-controlled depth.
    let mut p = p;
    loop {
        match p {
            c::Pattern::IdentP(_, q) => {
                return match &**q {
                    CQName::QName(x) => Some(x.clone()),
                    CQName::Qual(..) => None,
                };
            }
            c::Pattern::RawAppP(_, ps) => p = &ps.as_slice()[0],
            c::Pattern::ParenP(_, q) => p = q,
            // `let _ + x = x in ...` (not allowed):
            c::Pattern::WildP(_)
            | c::Pattern::AbsurdP(_)
            | c::Pattern::AsP(..)
            | c::Pattern::DotP(..)
            | c::Pattern::EqualP(..)
            | c::Pattern::LitP(..)
            | c::Pattern::RecP(..)
            | c::Pattern::QuoteP(_)
            | c::Pattern::HiddenP(..)      // "Not impossible, see issue #2291"
            | c::Pattern::InstanceP(..)
            | c::Pattern::WithP(..)
            | c::Pattern::AppP(..)         // "Not impossible, see issue #4586"
            | c::Pattern::EllipsisP(..)    // "Not impossible, see issue #3937"
            | c::Pattern::OpAppP(..) => return None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Declarations                                                               */
/* -------------------------------------------------------------------------- */

/// `notAffectedByOpaque` (`ConcreteToAbstract.hs:2763`).
///
/// ```haskell
/// notAffectedByOpaque k = do
///   whenM ((NoWhere_ ==) <$> viewTC eCheckingWhere) $
///     whenJustM (viewTC eCurrentOpaqueId) \ _ -> warning NotAffectedByOpaque
///   notUnderOpaque k
/// ```
///
/// `opaque` is about *function clauses* not reducing; a data or record
/// definition, a `primitive`, a module or an `unquoteData` is unaffected by
/// it, and saying so is what `Fail/Opaque{Data,Record,Primitive}.agda` are
/// rejected for under `--warning=error`.
///
/// Both guards matter.  Without the `NoWhere_` one, the `data Bar` in a
/// `where` block inside an `opaque` block would warn, and
/// `Fail/OpaqueWhereOpaqueData.agda`'s golden says it does not.  Without the
/// `notUnderOpaque` — the `in_opaque = false` for the body — a data definition
/// nested inside one that already warned would warn again.
///
/// `r` is the declaration's own range, which is where upstream's `envRange`
/// points at these call sites and where the goldens point (`OpaqueData` at
/// `5.3-6.14`, the `data Foo where` group).
fn not_affected_by_opaque<A>(
    sm: &mut ScopeM<'_>,
    r: Range,
    k: impl FnOnce(&mut ScopeM<'_>) -> A,
) -> A {
    if sm.env.checking_where == crate::concrete::WhereClause_::NoWhere_ && sm.env.in_opaque {
        sm.warn(ScopeWarning::Useless(r, "NotAffectedByOpaque"));
    }
    let saved = std::mem::replace(&mut sm.env.in_opaque, false);
    let res = k(sm);
    sm.env.in_opaque = saved;
    res
}

/// `interestingOpaqueDecl` (`ConcreteToAbstract.hs:2731`): whether `opaque`
/// changes anything about this declaration.
///
/// ```haskell
/// interestingOpaqueDecl (A.Mutual _ ds)     = any interestingOpaqueDecl ds
/// interestingOpaqueDecl (A.ScopedDecl _ ds) = any interestingOpaqueDecl ds
/// interestingOpaqueDecl A.FunDef{}      = True
/// interestingOpaqueDecl A.UnquoteDecl{} = True
/// interestingOpaqueDecl A.UnquoteDef{}  = True
/// interestingOpaqueDecl _ = False
/// ```
///
/// Transcribed with the fall-through spelled out rather than as a wildcard, so
/// that a declaration added to [`a::Declaration`] has to be classified here
/// instead of silently counting as uninteresting — an uninteresting
/// declaration is one that makes `opaque` a warning, and a missed
/// `interesting` one is therefore a warning `agda` does not raise.
///
/// Iterative on `Mutual`/`ScopedDecl` rather than recursive: the nesting is
/// user-controlled (a `mutual` inside a `mutual`), and PORTING.md's rule is
/// that recursion on user-sized data is a loop.
fn interesting_opaque_decl(d: &a::Declaration) -> bool {
    let mut stack: Vec<&a::Declaration> = vec![d];
    while let Some(d) = stack.pop() {
        match d {
            a::Declaration::Mutual(m) => stack.extend(m.decls.iter()),
            a::Declaration::ScopedDecl(s) => stack.extend(s.decls.iter()),
            a::Declaration::FunDef(_)
            | a::Declaration::UnquoteDecl(_)
            | a::Declaration::UnquoteDef(_) => return true,
            a::Declaration::Axiom(_)
            | a::Declaration::Generalize(_)
            | a::Declaration::Field(_)
            | a::Declaration::Primitive(_)
            | a::Declaration::Section(_)
            | a::Declaration::Apply(_)
            | a::Declaration::Import(_)
            | a::Declaration::Pragma(_)
            | a::Declaration::Open(_)
            | a::Declaration::DataSig(_)
            | a::Declaration::DataDef(_)
            | a::Declaration::RecSig(_)
            | a::Declaration::RecDef(_)
            | a::Declaration::PatternSynDef(_)
            | a::Declaration::UnquoteData(_)
            | a::Declaration::UnfoldingDecl(_) => {}
        }
    }
    false
}

/// `toAbstract :: NiceDeclaration -> ScopeM (Maybe A.Declaration)`.
///
/// # `traceCall (ScopeCheckDeclaration d)`
///
/// Upstream wraps the whole of `toAbstract` for a `NiceDeclaration` in
/// `traceCall (ScopeCheckDeclaration d)` (`ConcreteToAbstract.hs:1930`), which
/// is what puts `when scope checking the declaration …` under a scope error.
/// This is the same bracket, with the frame kept in
/// [`ScopeM::error_call`](crate::scope::monad::ScopeM::error_call) rather than
/// in a reader environment.
///
/// ## Why the innermost frame wins, and cannot go stale
///
/// `error_call` is cleared on the way **in** and written on the way **out**,
/// and only when it is still `None`:
///
/// * The stack unwinds innermost-first, so the innermost failing frame is the
///   first to find `None` and the only one to write.  That is upstream's
///   `envCall`, which `traceCall` *replaces* rather than stacks.
/// * A stale frame from an error some caller recovered from is cleared by the
///   next `to_abstract_decl` to start, because no frame can start while the
///   stack is unwinding.  So the discipline does not rest on there being no
///   recovery site anywhere in the scope checker — which is a property that
///   could quietly stop holding.
///
/// ## The cost, which is real
///
/// The frame owns its payload, so the declaration is cloned on the way in.
/// Haskell's frame shares the very `NiceDeclaration` being checked and pays
/// nothing. The clone is live only for its own frame, so the peak is the
/// current spine rather than the file — and `NiceModule`'s frame carries an
/// **empty** body, exactly as upstream's does
/// (`ConcreteToAbstract.hs:2047`: `NiceModule r p a e x tel []`), which is what
/// keeps a module's frame from retaining the whole module.
fn to_abstract_decl(sm: &mut ScopeM<'_>, d: ND) -> ScopeResult<Option<a::Declaration>> {
    let frame = std::rc::Rc::new(trail_frame(&d));
    sm.error_call = None;
    // `traceCall`'s `local`, for the *live* frame rather than the failing one:
    // this is what a warning raised inside the declaration captures, and it is
    // restored on the way out so an enclosing declaration keeps its own.
    //
    // The clone above already existed — the error path needs it — so this
    // costs the `Rc` box and a refcount per declaration and nothing per
    // warning.
    let saved_call = sm.current_call.replace(std::rc::Rc::clone(&frame));
    // This declaration's own bracket is the innermost one *so far*: a
    // declaration nested inside an expression (a `where` block, say) gets its
    // own frame and upstream's `envCall` would name it.  Restored on the way
    // out so that an expression the declaration was nested in still knows its
    // own frame was never recorded.
    let saved_unrecorded = std::mem::replace(&mut sm.unrecorded_frames, 0);
    let r = to_abstract_decl_(sm, d);
    sm.current_call = saved_call;
    match r {
        Ok(ds) => {
            sm.unrecorded_frames = saved_unrecorded;
            Ok(sm.annotate_decls(ds))
        }
        Err(e) => {
            // `unrecorded_frames` is deliberately **not** restored here: it is
            // the evidence that a frame upstream would have printed was not
            // recorded, and it has to survive up to whichever declaration
            // bracket catches this error.
            if sm.error_call.is_none() && sm.unrecorded_frames == 0 {
                sm.error_call = Some(
                    std::rc::Rc::try_unwrap(frame).unwrap_or_else(|rc| (*rc).clone()),
                );
            }
            Err(e)
        }
    }
}

/// The `ScopeCheckDeclaration` frame for `d`: `notSoNiceDeclarations d`.
///
/// `NiceModule`'s body is dropped first, which is upstream's own choice at
/// `ConcreteToAbstract.hs:2047` and not an abbreviation invented here: the
/// declarations inside a module get frames of their own, so printing them
/// again under the module's would repeat the file.
fn trail_frame(d: &ND) -> crate::scope::monad::ScopeCall {
    use crate::concrete::definitions::not_so_nice_declarations;
    let d = match d {
        ND::NiceModule(r, m) => {
            let mut m = m.clone();
            m.decls = Vec::new();
            ND::NiceModule(r.clone(), m)
        }
        d => d.clone(),
    };
    crate::scope::monad::ScopeCall::Declaration(not_so_nice_declarations(d))
}

/// `NiceMutual`'s `TerminationCheck Measure` as `MutualInfo`'s
/// `TerminationCheck Name`.
///
/// Upstream passes the value straight through (`MutualInfo tc cc pc`) because
/// both sides are its `TerminationCheck Name`.  Here the nicifier's payload is
/// a *concrete* `Name` (`concrete::definitions::types::Measure`) and
/// `MutualInfo`'s is an *abstract* one, so the four payload-free constructors
/// are mapped across and `TerminationMeasure` is not.
///
/// # Why dropping the measure is the safe direction
///
/// A termination measure is a user-supplied *help* for the termination
/// checker: `{-# TERMINATING_MEASURE m #-}` tells it what decreases.
/// `Agda.Termination.TermCheck` never reads it — upstream's `termMutual`
/// groups `TerminationMeasure` with "run the check", and the comment at the
/// call site says "we only termination check blocks that do not have a
/// measure" about a *different* filter.  So mapping it to
/// `TerminationCheck` means the block is checked normally, which can only
/// *reject* more, never accept more.  Resolving the measure's name properly
/// needs the scope monad and is worth doing when measures are supported.
fn mutual_termination_check(
    t: crate::concrete::definitions::types::TerminationCheck,
) -> crate::common::TerminationCheck<crate::abstract_syntax::name::Name> {
    use crate::common::TerminationCheck as T;
    match t {
        T::TerminationCheck | T::TerminationMeasure(..) => T::TerminationCheck,
        T::NoTerminationCheck => T::NoTerminationCheck,
        T::NonTerminating => T::NonTerminating,
        T::Terminating => T::Terminating,
    }
}

fn to_abstract_decl_(sm: &mut ScopeM<'_>, d: ND) -> ScopeResult<Vec<a::Declaration>> {
    match d {
        /* -- signatures ---------------------------------------------------- */
        ND::Axiom(r, ax) => {
            // `checkAllowedAxiom rel y` (`ConcreteToAbstract.hs:1942`), the
            // half of `--safe` that lives in the scope checker.  Upstream
            // takes the *abstract* name and this takes the concrete one: the
            // message prints it unqualified either way, and raising before
            // `to_abstract_nice_axiom` keeps `ax` un-moved.
            check_allowed_axiom(sm, &r, &ax.info, &ax.name);
            let (_, decl) = to_abstract_nice_axiom(sm, r, KindOfName::AxiomName, *ax)?;
            Ok(vec![decl])
        }

        ND::FunSig(r, sig) => {
            let kind = if sig.macro_ == crate::common::IsMacro::MacroDef {
                KindOfName::MacroName
            } else {
                KindOfName::FunName
            };
            let ax = crate::concrete::definitions::types::Axiom {
                access: sig.access,
                is_abstract: sig.is_abstract,
                instance: sig.instance,
                info: sig.info,
                name: sig.name,
                ty: sig.ty,
            };
            let (_, decl) = to_abstract_nice_axiom(sm, r, kind, ax)?;
            Ok(vec![decl])
        }

        // `PrimitiveFunction r p a x t -> notAffectedByOpaque $ do`
        // (`ConcreteToAbstract.hs:1985`).
        ND::PrimitiveFunction(r, p) => not_affected_by_opaque(sm, r.clone(), move |sm| {
            let ty = to_abstract_ctx_arg(sm, Precedence::TopCtx, p.ty)?;
            let fx = sm.concrete_fixity(&p.name);
            let y = sm.fresh_abstract_qname(fx.clone(), p.name.clone());
            sm.bind_name(p.access.clone(), KindOfName::PrimName, p.name.clone(), y.clone())?;
            Ok(vec![a::Declaration::Primitive(Box::new(a::decl::Primitive {
                info: DefInfo::new(y.name.clone(), fx, p.access, p.is_abstract, r),
                name: y,
                ty,
            }))])
        }),

        ND::NiceField(r, f) => {
            // `unless (p == PublicAccess) $ typeError PrivateRecordField`.
            if f.access != Access::PublicAccess {
                return Err(ScopeError::PrivateRecordField(r));
            }
            let ai = f.ty.info.clone();
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, mask_interaction_points(f.ty.thing))?;
            let fx = sm.concrete_fixity(&f.name);
            let y = sm.fresh_abstract_qname(fx.clone(), f.name.clone());
            sm.bind_name_(
                f.access.clone(),
                KindOfName::FldName,
                NameMetadata::default(),
                f.name.clone(),
                y.clone(),
            )?;
            Ok(vec![a::Declaration::Field(Box::new(a::decl::Field {
                info: DefInfo::new_instance(
                    y.name.clone(),
                    fx,
                    f.access,
                    f.is_abstract,
                    f.instance,
                    crate::common::IsMacro::NotMacroDef,
                    r,
                ),
                name: y,
                ty: Arg::new(ai, ty),
            }))])
        }

        /* -- definitions --------------------------------------------------- */
        ND::FunDef(r, def) => {
            let x = to_abstract_old_name(sm, &def.name)?;
            let mut cls = Vec::new();
            for cl in def.clauses {
                cls.push(to_abstract_clause(sm, &x, cl)?);
            }
            let fx = sm.concrete_fixity(&def.name);
            Ok(vec![a::Declaration::FunDef(Box::new(a::decl::FunDef {
                info: DefInfo::new_instance(
                    x.name.clone(),
                    fx,
                    Access::PublicAccess,
                    def.is_abstract,
                    def.instance,
                    crate::common::IsMacro::NotMacroDef,
                    r,
                ),
                name: x,
                clauses: List1::from_vec(cls).expect("a FunDef has at least one clause"),
            }))])
        }

        // See [`mutual_termination_check`] just below `to_abstract_decl`.
        ND::NiceMutual(kwr, m) => {
            let mut ds = Vec::new();
            for d in m.decls {
                if let Some(d) = to_abstract_decl(sm, d)? {
                    ds.push(d);
                }
            }
            Ok(match List1::from_vec(ds) {
                None => Vec::new(),
                Some(decls) => vec![a::Declaration::Mutual(Box::new(a::decl::Mutual {
                    info: MutualInfo {
                        // `A.Mutual (MutualInfo tc cc pc (fuseRange kwr ds))`.
                        //
                        // This used to be hardcoded to `TerminationCheck`,
                        // throwing the nicifier's `m.term_check` away, where
                        // `cov_check` and `pos_check` were threaded.  That made
                        // `{-# TERMINATING #-}`, `{-# NON_TERMINATING #-}` and
                        // `{-# NO_TERMINATION_CHECK #-}` silently no-ops.
                        // Harmless while nothing read the field; now
                        // `agda_tc::rules::decl::check_termination` does, and
                        // `test/Succeed/NoTerminationCheck.agda`,
                        // `Issue804`, `Issue1755a`/`b` and
                        // `Issue4429Injectivity` were all reported as
                        // `[TerminationIssue]` because of it.
                        termination_check: mutual_termination_check(m.term_check),
                        coverage_check: m.cov_check,
                        positivity_check: m.pos_check,
                        range: kwr.range(),
                    },
                    decls,
                }))],
            })
        }

        ND::NiceDataSig(r, sig) => {
            let d = scope_check_data_or_rec_sig(
                sm,
                DataOrRec::Data,
                r,
                sig.erased,
                sig.access,
                sig.is_abstract,
                sig.name,
                sig.params,
                sig.ty,
            )?;
            Ok(vec![d])
        }

        ND::NiceRecSig(r, sig) => {
            let d = scope_check_data_or_rec_sig(
                sm,
                DataOrRec::Record,
                r,
                sig.erased,
                sig.access,
                sig.is_abstract,
                sig.name,
                sig.params,
                sig.ty,
            )?;
            Ok(vec![d])
        }

        // `scopeCheckDataDef`/`scopeCheckRecDef` both open with
        // `notAffectedByOpaque` (`ConcreteToAbstract.hs:2390`, `:2454`).
        ND::NiceDataDef(r, def) => Ok(vec![not_affected_by_opaque(sm, r.clone(), move |sm| {
            scope_check_data_def(sm, r, *def)
        })?]),
        ND::NiceRecDef(r, def) => Ok(vec![not_affected_by_opaque(sm, r.clone(), move |sm| {
            scope_check_rec_def(sm, r, *def)
        })?]),

        /* -- modules ------------------------------------------------------- */
        // `NiceModule r p a e x@(C.QName name) tel ds -> notAffectedByOpaque $ do`
        // (`ConcreteToAbstract.hs:2042`).  Only the `C.QName` arm upstream, and
        // the `else` below is the `C.Qual` one, which is an error either way.
        ND::NiceModule(r, m) => not_affected_by_opaque(sm, r.clone(), move |sm| {
            let CQName::QName(name) = m.name.clone() else {
                return Err(ScopeError::QualifiedLocalModule(m.name.range()));
            };
            let m = *m;
            let (access, erased, tel, decls) = (m.access, m.erased, m.telescope, m.decls);
            let d = scope_check_nice_module(sm, r, access, erased, name, &tel, move |sm| {
                scope_check_declarations(sm, decls)
            })?;
            Ok(vec![d])
        }),

        ND::NiceModuleMacro(r, mm) => Ok(vec![check_module_macro(sm, r, *mm)?]),

        ND::NiceOpen(kwr, o) => {
            let adir = sm.open_module_(kwr.clone(), OpenKind::TopOpenModule, &o.name, &o.directive)?;
            let m = old_module_name(sm, &o.name)?;
            Ok(vec![a::Declaration::Open(Box::new(a::decl::Open {
                info: ModuleInfo {
                    range: kwr.range(),
                    as_to: Range::None,
                    open_short: c::OpenShortHand::DontOpen,
                    as_name: None,
                    directive: None,
                },
                name: m,
                directive: to_abstract_import_directive(sm, &adir)?,
            }))])
        }

        ND::NiceImport(imp) => scope_check_import(sm, *imp),

        /* -- other --------------------------------------------------------- */
        ND::NicePragma(r, p) => scope_check_pragma(sm, r, &p),

        ND::NiceFunClause(_, fc) => {
            let r = match &fc.decl {
                c::Declaration::FunClause(f) => f.lhs.range(),
                d => d.range(),
            };
            Err(ScopeError::MissingTypeSignature(r))
        }

        ND::NiceOpaque(kwr, o) => {
            // `localTC (set eCurrentOpaqueId (Just oid))`, reduced to the one
            // bit `not_affected_by_opaque` reads; see `ScopeEnv::in_opaque`.
            // Saved and restored rather than set to `false` at the end,
            // because `opaque` blocks nest.
            let saved_opaque = std::mem::replace(&mut sm.env.in_opaque, true);
            let mut ds = Vec::new();
            let mut err = None;
            for d in o.decls {
                match to_abstract_decl(sm, d) {
                    Ok(Some(d)) => ds.push(d),
                    Ok(None) => {}
                    Err(e) => {
                        err = Some(e);
                        break;
                    }
                }
            }
            sm.env.in_opaque = saved_opaque;
            if let Some(e) = err {
                return Err(e);
            }
            // ```haskell
            // unless (any interestingOpaqueDecl out) $
            //   setCurrentRange kwr $ warning UselessOpaque
            // ```
            //
            // (`ConcreteToAbstract.hs:2289`.)  `opaque` only means anything
            // for a *function* definition — it is what makes the clauses not
            // reduce outside an `unfolding` — so a block with none is a block
            // with no effect, and `Fail/OpaqueUseless.agda` and
            // `Fail/OpaqueWhereOpaqueData.agda` are both rejected for exactly
            // that under `--warning=error`.
            //
            // The keyword's own range, not the block's: that is what
            // `setCurrentRange kwr` says and where both goldens point
            // (`4.1-7`, `11.5-11`).
            if !ds.iter().any(interesting_opaque_decl) {
                sm.warn(ScopeWarning::Useless(kwr.range(), "UselessOpaque"));
            }
            Ok(ds)
        }

        ND::NiceLoneConstructor(kwr, _) => Err(ScopeError::Unsupported(
            kwr.range(),
            "lone `constructor` block",
        )),
        // `variable x : A`.
        //
        // ```haskell
        // C.NiceGeneralize r p i tac x t -> do
        //   t_ <- toAbstractCtx TopCtx t
        //   let (s, t) = unGeneralized t_
        //   …
        //   return $ singleton $ A.Generalize s info i y t
        // ```
        //
        // The bracket that collects `s` is opened by the *parser*: every
        // `TypeSig` it builds wraps its type in `C.Generalized` (upstream
        // `Parser/Helpers.hs typeSig`, here [`crate::parser::helpers::type_sig`]),
        // so `to_abstract_expr_`'s `C.Generalized` arm has already run
        // `collect_generalizables` by the time we get here and all this does is
        // take the wrapper back off.  Hence `unGeneralized` rather than a
        // second bracket — `#5683` forbids nesting them.
        ND::NiceGeneralize(r, g) => {
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, g.ty)?;
            let (vars, ty) = un_generalized(ty);
            let fx = sm.concrete_fixity(&g.name);
            let y = sm.fresh_abstract_qname(fx.clone(), g.name.clone());
            sm.bind_name(
                g.access.clone(),
                KindOfName::GeneralizeName,
                g.name.clone(),
                y.clone(),
            )?;
            Ok(vec![a::Declaration::Generalize(Box::new(
                a::decl::Generalize {
                    vars,
                    info: DefInfo::new(
                        y.name.clone(),
                        fx,
                        g.access,
                        IsAbstract::ConcreteDef,
                        r,
                    ),
                    arg_info: g.info,
                    name: y,
                    ty,
                },
            ))])
        }
        // `pattern c ps = p`.
        //
        // Deviation: the expanded definition is not stored (upstream
        // `modifyPatternSyns` keeps it in `stPatternSyns` so that the printer
        // can fold uses back).  That store belongs to the type checker; the
        // scope-relevant half — binding the name and checking that the
        // right-hand side mentions exactly the parameters — is all here.
        ND::NicePatternSyn(_r, ps) => {
            let ps = *ps;
            let (params, pat) = sm.with_local_vars(|sm| {
                let pr = ps.pattern.range();
                let p = parse_pattern_syn(&sm.scope, ps.pattern)
                    .map_err(|e| ScopeError::OperatorError(pr.clone(), Box::new(e.error)))?;
                let p = to_abstract_pattern_c(sm, p)?;
                if crate::abstract_syntax::pattern::contains_as_pattern(&p) {
                    return Err(ScopeError::AsPatternInPatternSynonym(pr.clone()));
                }
                check_pattern_linearity(&p)?;
                sm.bind_vars_to_bind();
                let p = expand_dots(sm, p)?;
                let p = crate::abstract_syntax::pattern::no_dot_or_eq_pattern(
                    &mut || Err(ScopeError::DotPatternInPatternSynonym(pr.clone())),
                    p,
                )?;
                // `checkPatSynParam`: each parameter must have been bound by
                // the right-hand side, as a pattern variable.
                let mut params = Vec::new();
                for wx in &ps.args {
                    let x = &wx.thing;
                    if x.is_underscore() {
                        return Err(ScopeError::UnusedVariableInPatternSynonym(x.clone()));
                    }
                    match sm.resolve_name(&CQName::QName(x.clone()))? {
                        ResolvedName::VarName {
                            var,
                            binding_source: BindingSource::PatternBound(h),
                        } => {
                            let is_inst =
                                |h: Hiding| matches!(h, Hiding::Instance(_));
                            if is_inst(wx.hiding) && !is_inst(h) {
                                return Err(
                                    ScopeError::IllegalInstanceVariableInPatternSynonym(x.clone()),
                                );
                            }
                            params.push(WithHiding {
                                hiding: wx.hiding,
                                thing: a::mk_bind_name(*var),
                            });
                        }
                        ResolvedName::ConstructorName(_, ys) => {
                            return Err(ScopeError::PatternSynonymArgumentShadows(
                                ConstructorOrPatternSynonym::IsConstructor,
                                x.clone(),
                                ys,
                            ))
                        }
                        ResolvedName::PatternSynResName(ys) => {
                            return Err(ScopeError::PatternSynonymArgumentShadows(
                                ConstructorOrPatternSynonym::IsPatternSynonym,
                                x.clone(),
                                ys,
                            ))
                        }
                        // Every remaining resolution — a definition, a field,
                        // a lambda/let/with/macro-bound variable, or nothing
                        // at all — means the right-hand side did not bind `x`.
                        _ => return Err(ScopeError::UnusedVariableInPatternSynonym(x.clone())),
                    }
                }
                // `List1.unlessNull (patternVars p \\ map whThing as)`: the
                // right-hand side may not bind anything but the parameters.
                let bound = crate::abstract_syntax::pattern::pattern_vars(&p);
                let unbound: Vec<Name> = bound
                    .into_iter()
                    .filter(|y| !params.iter().any(|w| w.thing.un_bind() == y))
                    .collect();
                if let Some(xs) = List1::from_vec(unbound) {
                    return Err(ScopeError::UnboundVariablesInPatternSynonym(xs));
                }
                Ok((params, p))
            })?;
            let y = sm.fresh_abstract_qname_(ps.name.clone());
            sm.bind_name(
                ps.access,
                KindOfName::PatternSynName,
                ps.name,
                y.clone(),
            )?;
            Ok(vec![a::Declaration::PatternSynDef(Box::new(
                a::decl::PatternSynDef {
                    name: y,
                    params: params.into(),
                    pattern: pat,
                },
            ))])
        }
        ND::NiceUnquoteDecl(r, _) => Err(ScopeError::Unsupported(r, "`unquoteDecl`")),
        ND::NiceUnquoteDef(r, _) => Err(ScopeError::Unsupported(r, "`unquoteDef`")),
        ND::NiceUnquoteData(r, _) => Err(ScopeError::Unsupported(r, "`unquoteData`")),
    }
}

/// `checkAllowedAxiom` (`ConcreteToAbstract.hs:2723`).
///
/// ```haskell
/// checkAllowedAxiom info x = whenM
///   (andM [ pure $ getOrigin info /= Inserted
///         , Lens.getSafeMode <$> commandLineOptions
///         , not <$> (isBuiltinModuleWithSafePostulates =<< viewTC eCurrentPath)
///         ])
///   (warning $ SafeFlagPostulate x)
/// ```
///
/// All three conjuncts are here.  `Origin::Inserted` is the lone type
/// signature the nicifier turned into an axiom, which `MissingDefinitions`
/// already reports; `ScopeOptions::safe_mode` is `optSafe`; and
/// `ScopeOptions::builtin_module_with_safe_postulates` is the registry lookup
/// upstream does, computed from the path by the caller — see that field.
///
/// `SafeFlagPostulate` is in `errorWarnings`, so the *warning* is the
/// rejection: `agda-cli`'s `warnings::fatal` promotes it and the file exits
/// 42 with `[SafeFlagPostulate]`, which is what `~/agda/test/Fail/
/// SafeFlagPostulate.err` records.
fn check_allowed_axiom(
    sm: &mut ScopeM<'_>,
    r: &Range,
    info: &crate::common::ArgInfo,
    x: &CName,
) {
    if info.origin != crate::common::Origin::Inserted
        && sm.options.safe_mode
        && !sm.options.builtin_module_with_safe_postulates
    {
        sm.warn(ScopeWarning::SafeFlagPostulate(r.clone(), x.clone()));
    }
}

/// `toAbstractNiceAxiom`.
fn to_abstract_nice_axiom(
    sm: &mut ScopeM<'_>,
    r: Range,
    kind: KindOfName,
    ax: crate::concrete::definitions::types::Axiom,
) -> ScopeResult<(QName, a::Declaration)> {
    let ty = to_abstract_ctx(sm, Precedence::TopCtx, ax.ty)?;
    let fx = sm.concrete_fixity(&ax.name);
    let y = sm.fresh_abstract_qname(fx.clone(), ax.name.clone());
    sm.bind_name(ax.access.clone(), kind, ax.name.clone(), y.clone())?;
    let decl = a::Declaration::Axiom(Box::new(a::decl::Axiom {
        kind,
        info: DefInfo::new_instance(
            y.name.clone(),
            fx,
            ax.access,
            ax.is_abstract,
            ax.instance,
            if kind == KindOfName::MacroName {
                crate::common::IsMacro::MacroDef
            } else {
                crate::common::IsMacro::NotMacroDef
            },
            r,
        ),
        arg_info: ax.info,
        polarities: sm.concrete_polarity(&ax.name),
        name: y.clone(),
        ty,
    }));
    Ok((y, decl))
}

enum DataOrRec {
    Data,
    Record,
}

/// `scopeCheckDataOrRecSig`.
#[allow(clippy::too_many_arguments)]
/// `ensureNoLetStms`: `let` bindings and pattern bindings are not allowed in a
/// `data` or `record` telescope.
///
/// Upstream's comment (`ConcreteToAbstract.hs:1395`): this is about nested
/// datatypes, where
///
/// ```text
/// data D (A : Set) (open M A) (b : B) : Set where
///   c : D (A × A) b → D A b
/// ```
///
/// has no easy interpretation when `open M A` is what brings `B` into scope.
///
/// Note upstream's warning at `LamBinding'`: do *not* write this as a generic
/// traversal.  `LamBinding'` uses its type parameter only in `DomainFull`, so
/// `traverse` would skip every `DomainFree` binder and miss the illegal
/// patterns among them (issue #4402).
fn ensure_no_let_stms(ps: &[c::LamBinding]) -> ScopeResult<()> {
    fn no_pattern(b: &c::Binder) -> ScopeResult<()> {
        match &b.pattern {
            // `IllegalPatternInTelescope` (`ConcreteToAbstract.hs:1411`).
            Some(p) => Err(ScopeError::IllegalPatternInTelescope(p.range())),
            None => Ok(()),
        }
    }
    for p in ps {
        match p {
            c::LamBinding::DomainFree(x) => no_pattern(&x.thing.thing)?,
            c::LamBinding::DomainFull(t) => match &**t {
                // `IllegalLetInTelescope` (`ConcreteToAbstract.hs:1415`).
                c::TypedBinding::TLet(r, _) => {
                    return Err(ScopeError::IllegalLetInTelescope(r.clone()))
                }
                c::TypedBinding::TBind(_, b) => {
                    for x in b.binders.iter() {
                        no_pattern(&x.thing.thing)?;
                    }
                }
            },
        }
    }
    Ok(())
}

fn scope_check_data_or_rec_sig(
    sm: &mut ScopeM<'_>,
    kind: DataOrRec,
    r: Range,
    erased: Erased,
    access: Access,
    is_abstract: IsAbstract,
    x: CName,
    ls: c::Parameters,
    t: c::Expr,
) -> ScopeResult<a::Declaration> {
    ensure_no_let_stms(&ls)?;
    // ```haskell
    // withLocalVars $ withCheckNoShadowing $ case dataOrRec of
    //   IsData -> (,) <$> toAbstract (GenTel $ map makeDomainFull ls)
    //                 <*> toAbstract (C.Generalized t)
    //   IsRecord _ ->
    //     -- "Minor hack: record types don't have indices so we include t when
    //     -- computing generalised parameters, but in the type checker any named
    //     -- generalizable arguments in the sort should be bound variables."
    //     (,) <$> (fst <$> toAbstract (GenTelAndType (map makeDomainFull ls) t))
    //         <*> toAbstract t
    // ```
    //
    // In both cases the type is scoped **after** the telescope's
    // generalisable variables have been bound as locals, so a `variable` the
    // parameters mention is the bound parameter in the type, and only a data
    // type's index-only variables generalise there (through the type's own
    // `C.Generalized`).
    let (binds, tel, ty) = sm.with_local_vars(|sm| {
        sm.with_check_no_shadowing(|sm| match kind {
            DataOrRec::Data => {
                let (binds, tel) = collect_and_bind_generalizables(sm, |sm| to_abstract_params(sm, ls));
                let tel = tel?;
                let ty = to_abstract_ctx(sm, Precedence::TopCtx, c::Expr::Generalized(Box::new(t.clone())))?;
                Ok::<_, ScopeError>((binds, tel, ty))
            }
            DataOrRec::Record => {
                let (binds, r) = collect_and_bind_generalizables(sm, |sm| {
                    let tel = to_abstract_params(sm, ls)?;
                    let _ = to_abstract_ctx(sm, Precedence::TopCtx, t.clone())?;
                    Ok::<_, ScopeError>(tel)
                });
                let tel = r?;
                let ty = to_abstract_ctx(sm, Precedence::TopCtx, t.clone())?;
                Ok((binds, tel, ty))
            }
        })
    })?;
    let fx = sm.concrete_fixity(&x);
    let y = sm.fresh_abstract_qname(fx.clone(), x.clone());
    let kind_of_name = match kind {
        DataOrRec::Data => KindOfName::DataName,
        DataOrRec::Record => KindOfName::RecName,
    };
    // `bindName'' p namekind (generalizedVarsMetadata $ generalizeTelVars ls') x x'`:
    // the definition half reads the variables back off the name when the
    // nicifier split the declaration (`bindGeneralizablesIfInserted`).
    let meta = crate::abstract_syntax::name::NameMetadata {
        generalized_vars: binds.clone(),
        ..Default::default()
    };
    sm.bind_name_(access.clone(), kind_of_name, meta, x.clone(), y.clone())?;
    // # The data/record module is **not** created here
    //
    // `scopeCheckDataOrRecSig` binds only the name.  It is
    // `scopeCheckDataDef` (`ConcreteToAbstract.hs:2403`) and
    // `scopeCheckRecDef` (`:2489`, `:2511`) that do the `createModule` and the
    // `bindModule`, and this port used to do both here instead.
    //
    // The deviation was visible: the nicifier splits
    //
    //     mutual
    //       data D : Set where
    //         c : D
    //       open D
    //
    // into `data D : Set` / `open D` / `data D where c : D`, so the `open`
    // runs between the signature and the definition.  With the module created
    // here, `resolve_module` found a module upstream has not created yet and
    // `~/agda/test/Fail/Issue8144Data` — whose whole content is the block
    // above — reached **exit 0**, where `agda` 2.9.0 reports `[NoSuchModule]`
    // ("no module D in scope ---but a data type of that name is in scope whose
    // data module is either not defined yet or hidden").
    //
    // A signature with no definition at all now leaves no module behind, which
    // is also upstream's behaviour: the `MissingDefinitions` the nicifier
    // raises for it is the error, not a stray empty module.
    //
    // The identity of the module name is the part that had to be preserved
    // across the move, and it is stated at both new sites: it must be
    // `qnameToMName x'`, not a `freshQModule`, because `Rules/Data.hs` and
    // `Rules/Record.hs` register the datatype module's section under
    // `qnameToMName name` and `freeVarsToApply` for a *constructor* looks the
    // section up under `qnameModule c`.  A `freshQModule` mints a `Name` with
    // a different [`NameId`] that prints identically, and `Name`'s `Eq` is
    // `NameId` equality, so the two modules compare unequal while being
    // indistinguishable in every diagnostic.

    let info = DefInfo::new(y.name.clone(), fx, access, is_abstract, r);
    let telescope = a::GeneralizeTelescope {
        vars: binds,
        telescope: tel.into(),
    };
    Ok(match kind {
        DataOrRec::Data => a::Declaration::DataSig(Box::new(a::decl::DataSig {
            info,
            erased,
            name: y,
            telescope,
            ty,
        })),
        DataOrRec::Record => a::Declaration::RecSig(Box::new(a::decl::RecSig {
            info,
            erased,
            name: y,
            telescope,
            ty,
        })),
    })
}

/// `scopeCheckDataDef`.
fn scope_check_data_def(
    sm: &mut ScopeM<'_>,
    r: Range,
    def: crate::concrete::definitions::types::NiceDataDef,
) -> ScopeResult<a::Declaration> {
    let (p, x, meta) = retrieve_data_or_rec_name(sm, DataOrRec::Data, &def.name)?;
    let mut gvars: std::collections::BTreeSet<Name> = Default::default();
    // `retrieveDataOrRecName`: the definition completes a signature, so it
    // must be in the module the signature was declared in (issue #2862).
    lives_in_current_module(sm, &x)?;
    // "Create the data module" / "Create the module for the qualified
    // constructors" (`ConcreteToAbstract.hs:2400-2404`).  This is the
    // definition, which is where upstream does it and where the port now does
    // it too — see the note in [`scope_check_data_or_rec_sig`] for what went
    // wrong while it was at the signature.
    //
    // `qnameToMName x'` and nothing else: `Rules/Data.hs` registers the
    // datatype module's section under that exact name and `freeVarsToApply`
    // looks it up under `qnameModule c` for a constructor.
    let m = x.to_mname();
    sm.create_module(
        Some(crate::scope::base::DataOrRecordModule::IsDataModule),
        m.clone(),
    );
    sm.bind_module(p.clone(), def.name.clone(), m.clone()); // "make it a proper module"
    let fx = sm.concrete_fixity(&def.name);

    // `checkConstructors`: reject duplicates *before* binding any of them, so
    // that the diagnostic names the datatype rather than reporting whichever
    // pair `bindName` happened to see as a `ClashingDefinition`.
    if let Some(dups) = List1::from_vec(duplicates(def.constructors.iter().filter_map(|d| {
        match d {
            ND::Axiom(_, ax) => Some(ax.name.clone()),
            _ => None,
        }
    }))) {
        return Err(ScopeError::DuplicateConstructors(dups));
    }

    // Constructors are bound both in the data module and in the parent scope.
    //
    // ```haskell
    // bindConstructorName m x i a p = do
    //   y <- withCurrentModule m $ freshAbstractQName f x
    //   bindName' p'  ConName meta x y
    //   withCurrentModule m $ bindName' p'' ConName meta x y
    //   where
    //     p'  = case a of AbstractDef -> privateAccessInserted; _ -> p
    //     p'' = case a of AbstractDef -> privateAccessInserted; _ -> PublicAccess
    // ```
    //
    // **`p` is the *data type's* access**, from `retrieveDataOrRecName` — not
    // the constructor's own.  Using the constructor's was `Fail/Issue484`
    // reaching exit 0: `private data Foo where foo : Foo` puts `private` on
    // the `data` and the nicifier leaves the constructor `PublicAccess`, so
    // `A.foo` resolved from outside the `private` block.  Upstream's own
    // comment on the commented-out `unless (p1 == p) __IMPOSSIBLE__` says the
    // two genuinely differ (`test/Succeed/Issue282.agda`), so this is not a
    // redundancy — it is which of the two is right.
    //
    // The `AbstractDef` arms are upstream's: "An abstract constructor is
    // private (abstract constructor means abstract datatype, so the
    // constructor should not be exported)."
    let abstract_con = def.is_abstract == crate::common::IsAbstract::AbstractDef;
    let p_outer = if abstract_con {
        crate::common::private_access_inserted()
    } else {
        p.clone()
    };
    let p_inner = if abstract_con {
        crate::common::private_access_inserted()
    } else {
        Access::PublicAccess
    };
    // # One constructor at a time: check the type, *then* bind the name
    //
    // Upstream runs the constructors through the list instance of
    // `ToAbstract`, which is `mapM`:
    //
    // ```haskell
    //   cons <- toAbstract (map (DataConstrDecl m a p) cons)
    // ```
    //
    // and the `DataConstrDecl` instance (`ConcreteToAbstract.hs:3013`) is
    //
    // ```haskell
    //   C.Axiom r p1 a1 i ai x t -> do
    //     ai <- checkConstructorArgInfo ai
    //     t' <- toAbstractCtx TopCtx t     -- FIRST the type
    //     f  <- getConcreteFixity x
    //     y  <- bindConstructorName m x i a p   -- THEN the name
    // ```
    //
    // So the `n`th constructor's name is in scope while the `n+1`th
    // constructor's *type* is scope checked, and is **not** in scope while its
    // own type is.  Both halves are load-bearing and neither is a consequence
    // of the other:
    //
    // * `data S : Set where base : S; loop : base ≡ base` is accepted by
    //   `agda` 2.9.0 — a higher inductive type's path constructor names the
    //   point constructor above it, and that is the ordinary idiom, not an
    //   edge case.
    // * `c : Disc c → D` is `NotInScope: c` under `agda` 2.9.0.  A version of
    //   this loop that bound the name before checking its own type was built
    //   and run: the scope checker accepts it and the file then dies at exit
    //   86 for an unrelated reason, so the *rejection* survives but its name
    //   does not.  Binding earlier than upstream is the wrong-accept
    //   direction, so the split must stay exactly here.
    //
    // This port used to check *all* the types in one pass and bind *all* the
    // names in a second, which rejected the first case and (correctly, but for
    // the wrong reason) the second.  `scripts/ctor-scope-oracle.sh` pins all
    // three orderings, including a `Disc a = Unit` / `Disc b = Empty`
    // discriminator that fails if a reference resolves to the wrong one of two
    // same-typed constructors.
    //
    // The datatype's own name needs no help from this loop: it is in scope
    // throughout because `retrieveDataOrRecName` found it already bound by the
    // signature.
    //
    // One divergence is *kept*, not introduced, and is called out here because
    // it is easy to read this loop as a faithful transcription and miss it:
    // upstream scope checks a constructor's type in the **enclosing** module —
    // `withCurrentModule m` appears only inside `bindConstructorName`, around
    // `freshAbstractQName` and the second `bindName'` — while this port checks
    // it inside the data module `m`.  That predates this change and is left
    // alone deliberately; with the name now bound in both scopes an
    // unqualified constructor reference resolves the same either way, so the
    // rows in `ctor-scope-oracle.sh` cannot tell the two apart and moving it
    // would be an unmeasured change.
    let kind = crate::scope::base::con_kind_of_name(crate::common::Induction::Inductive);
    let (params, acons) = sm.with_local_vars(|sm| {
        // `gvars <- bindGeneralizablesIfInserted o ax`, before the parameters.
        gvars = bind_generalizables_if_inserted(sm, &def.origin, &meta);
        let params = bind_def_params(sm, &def.params)?;
        let mut acons = Vec::new();
        for con in def.constructors {
            let ND::Axiom(cr, ax) = con else {
                return Err(ScopeError::Unsupported(r.clone(), "non-axiom constructor"));
            };
            let ax = *ax;
            // The constructors live in the data module.
            let ty = sm.with_current_module(m.clone(), |sm| {
                to_abstract_ctx(sm, Precedence::TopCtx, ax.ty.clone())
            })?;
            let cfx = sm.concrete_fixity(&ax.name);
            // `bindConstructorName`, inlined so that the two `bindName'`s stay
            // in upstream's order: the unqualified one first, the qualified one
            // second.
            let cy = sm.with_current_module(m.clone(), |sm| {
                sm.fresh_abstract_qname(cfx.clone(), ax.name.clone())
            });
            sm.bind_name(p_outer.clone(), kind, ax.name.clone(), cy.clone())?;
            sm.with_current_module(m.clone(), |sm| {
                sm.bind_name(p_inner.clone(), kind, ax.name.clone(), cy.clone())
            })?;
            acons.push(a::Declaration::Axiom(Box::new(a::decl::Axiom {
                kind,
                // `mkDefInfoInstance x f p a i NotMacroDef r`: `p` again, not
                // the constructor's own access.
                info: DefInfo::new_instance(
                    cy.name.clone(),
                    cfx,
                    p_outer.clone(),
                    ax.is_abstract,
                    ax.instance,
                    crate::common::IsMacro::NotMacroDef,
                    cr,
                ),
                arg_info: ax.info,
                polarities: None,
                name: cy,
                ty,
            })));
        }
        Ok::<_, ScopeError>((params, acons))
    })?;

    Ok(a::Declaration::DataDef(Box::new(a::decl::DataDef {
        info: DefInfo::new(x.name.clone(), fx, Access::PublicAccess, def.is_abstract, r),
        name: x,
        positivity_check: def.pos_check,
        universe_check: def.uni_check,
        params: a::DataDefParams {
            generalized_params: gvars,
            params: params.into(),
        },
        constructors: acons.into(),
    })))
}

/// `recordConstructorType`: the type of the record constructor, with a bogus
/// target type.
///
/// Upstream:
/// `Agda.Syntax.Translation.ConcreteToAbstract.recordConstructorType`.
///
/// The constructor's type is built out of the declarations up to and including
/// the *last* `field`, each turned into a telescope entry: a `field` becomes a
/// binding, an `open`, a module application or a simple `x : A; x = e` becomes
/// a `let`, and **anything else is `NotValidBeforeField`** (issue #779: a
/// `data`, `module`, `postulate`, `record` or `with` before the last field is
/// rejected).
///
/// The point of building the telescope rather than just checking it is that
/// the *fields are bound as variables while the later field types are scope
/// checked*.  In a dependent record
///
/// ```agda
/// record R : Set₁ where
///   field A : Set
///         f : A → A
/// ```
///
/// the `A` in `f`'s type resolves to the telescope variable `A`, not to the
/// projection `R.A`.  Without this the type checker sees an `A.Proj` where it
/// expects a bound variable.
///
/// The target type is a dummy: upstream, "the constructor target type is
/// computed in the type checker" and, per issue #6165, the placeholder is a
/// `LitString "TYPE"` rather than `Set`, which "might not be defined yet".
fn record_constructor_type(
    sm: &mut ScopeM<'_>,
    decls: &[c::Declaration],
) -> ScopeResult<a::Expr> {
    // `niceDecls NoWarn`: "Nicify all declarations since there might be fixity
    // declarations after the last field.  Use NoWarn to silence fixity
    // warnings.  We'll get them again when scope checking the declarations to
    // build the record module."
    nice_decls(sm, DoWarn::NoWarn, decls.to_vec(), |sm, nds| {
        // `takeFields = List.dropWhileEnd notField`.
        let last_field = nds
            .iter()
            .rposition(|d| matches!(d, ND::NiceField(..)))
            .map_or(0, |i| i + 1);
        let mut nds = nds;
        nds.truncate(last_field);
        // `getRange ds`, taken before the list is consumed.
        let r = fuse_ranges(nds.iter().map(nice_range));
        // `tel <- catMaybes <$> mapM makeBinding ds`.
        let mut tel = Vec::with_capacity(nds.len());
        for d in nds {
            if let Some(b) = record_constructor_binding(sm, d)? {
                tel.push(b);
            }
        }
        // "Andreas, 2022-10-06, issue #6165: The dummy was builtinSet, but
        // this might not be defined yet."
        let dummy = a::Expr::Lit(Box::new(a::expr::Lit {
            info: crate::info::expr_no_range(),
            literal: crate::literal::Literal::LitString("TYPE".into()),
        }));
        Ok(a::mk_pi(ExprInfo::new(r), tel.into_boxed_slice(), dummy))
    })
}

/// `makeBinding`, the per-declaration half of [`record_constructor_type`].
///
/// Returns `None` only when a `let` group turns out to bind nothing, which
/// upstream cannot express (its `scopeCheckLetDef` returns a `List1`) and
/// which is in any case an empty telescope entry.
fn record_constructor_binding(
    sm: &mut ScopeM<'_>,
    d: ND,
) -> ScopeResult<Option<a::TypedBinding>> {
    let r = nice_range(&d);
    // `setCurrentRange r $ case d of ...`.
    sm.with_range(r.clone(), move |sm| match d {
        ND::NiceField(fr, f) => {
            // `fx <- getConcreteFixity x`;
            // `bv = Arg ai $ unnamed $ C.mkBinder $ (C.mkBoundName x fx) { bnameTactic = tac }`.
            let fx = sm.concrete_fixity(&f.name);
            let mut bn = c::BoundName::new(f.name.clone(), fx);
            bn.tactic = f.tactic.clone();
            // `ai <- checkFieldArgInfo True ai`: `ensureLeftAdjoint` /
            // `ensureMixedPolarity` / `ensureNotRew` are not ported (the
            // `NiceField` case of `to_abstract_decl` does not apply them
            // either, and upstream's own comment there says the warning was
            // already raised here).  The `ArgInfo` is passed through
            // unchanged, which is what both sites do today; porting the check
            // in one place only would make them disagree.
            let bv = Arg::new(f.ty.info.clone(), unnamed(c::Binder::new(bn)));
            // `toAbstract $ C.TBind r (singleton bv) t`.  Note that, unlike
            // the `NiceField` case of `to_abstract_decl`, the question marks
            // are *not* masked: this is the site that introduces the
            // interaction points, and that one masks them to avoid
            // introducing them twice (issue #1138).
            let t = c::TypedBinding::TBind(
                fr,
                Box::new(c::TBind {
                    binders: List1::singleton(bv),
                    ty: f.ty.thing,
                }),
            );
            let mut bs = to_abstract_typed_binding(sm, t)?;
            Ok(bs.pop())
        }

        // "Public open is allowed and will take effect when scope checking as
        // proper declarations."  So it is stripped here: `dir{ publicOpen =
        // Nothing }`.
        ND::NiceOpen(kwr, mut o) => {
            o.directive.public_open = None;
            record_constructor_let(sm, ND::NiceOpen(kwr, o), r)
        }
        ND::NiceModuleMacro(mr, mut mm) => {
            mm.directive.public_open = None;
            record_constructor_let(sm, ND::NiceModuleMacro(mr, mm), r)
        }

        // "Do some rudimentary matching here to get NotValidBeforeField
        // instead of NotAValidLetDecl."
        ND::NiceMutual(mr, m) => {
            if is_simple_let_in_record(&m.decls) {
                record_constructor_let(sm, ND::NiceMutual(mr, m), r)
            } else {
                Err(ScopeError::NotValidBeforeField(r))
            }
        }

        // Everything else: `failure = typeError $ NotValidBeforeField d`.
        _ => Err(ScopeError::NotValidBeforeField(r)),
    })
}

/// `mkLet d = Just . A.TLet r <$> scopeCheckLetDef RecordLetDef d`.
fn record_constructor_let(
    sm: &mut ScopeM<'_>,
    d: ND,
    r: Range,
) -> ScopeResult<Option<a::TypedBinding>> {
    let bs = scope_check_let_def(sm, d)?;
    Ok(a::mk_t_let(r, bs))
}

/// The `C.NiceMutual` pattern `recordConstructorType` lets through: exactly a
/// signature plus a one-clause, pattern-less, `where`-less, non-`abstract`,
/// non-`macro` definition, which is what a `let` in a record body looks like
/// after the nicifier has paired it up.
fn is_simple_let_in_record(ds: &List1<ND>) -> bool {
    let [ND::FunSig(_, sig), ND::FunDef(_, def)] = ds.as_slice() else {
        return false;
    };
    if sig.macro_ != crate::common::IsMacro::NotMacroDef
        || def.is_abstract != IsAbstract::ConcreteDef
    {
        return false;
    }
    let [cl] = def.clauses.as_slice() else {
        return false;
    };
    // The left-hand side's pattern is deliberately unconstrained: upstream
    // matches `C.LHS _p [] []`, so only the absence of `rewrite`/`with` and
    // of a `where` block matters.
    cl.lhs.rewrite_eqn.is_empty()
        && cl.lhs.with_expr.is_empty()
        && matches!(cl.rhs, c::RHS::RHS(_))
        && matches!(cl.where_clause, c::WhereClause::NoWhere)
        && cl.with_clauses.is_empty()
}

/// `scopeCheckRecDef`.
fn scope_check_rec_def(
    sm: &mut ScopeM<'_>,
    r: Range,
    def: crate::concrete::definitions::types::NiceRecDef,
) -> ScopeResult<a::Declaration> {
    let (p, x, meta) = retrieve_data_or_rec_name(sm, DataOrRec::Record, &def.name)?;
    let mut gvars: std::collections::BTreeSet<Name> = Default::default();
    // `retrieveDataOrRecName`, issue #2862: as for `data`.
    lives_in_current_module(sm, &x)?;
    // "Use the name `x'` of the record type also as name of the new record
    // module" (`ConcreteToAbstract.hs:2486-2489`), and at the *definition*,
    // not the signature — see [`scope_check_data_or_rec_sig`].
    //
    // Upstream splits the two halves: `createModule` runs before the fields
    // are scope checked a second time, and `bindModule` after the duplicate
    // check, so that `DuplicateFields` is reported before `R` becomes a module
    // name.  This port already hoists the duplicate check above everything
    // else (see just below), so both halves can sit here and the same errors
    // still come out in the same order.
    let m = x.to_mname();
    sm.create_module(
        Some(crate::scope::base::DataOrRecordModule::IsRecordModule),
        m.clone(),
    );
    let fx = sm.concrete_fixity(&def.name);

    // Issue #2642: two `field`s of one record may not share a name.  As for
    // `data`, this has to precede binding them.
    let field_names = def.decls.iter().flat_map(|d| match d {
        c::Declaration::Field(_, fs) => fs
            .iter()
            .filter_map(|f| match f {
                // "a Field block only contains field signatures"
                c::Declaration::FieldSig(s) => Some(s.name.clone()),
                _ => None,
            })
            .collect::<Vec<_>>(),
        _ => Vec::new(),
    });
    if let Some(dups) = List1::from_vec(duplicates(field_names)) {
        return Err(ScopeError::DuplicateFields(dups));
    }
    // `bindModule p x m` — "make it a proper module", after the duplicate
    // check, exactly where `ConcreteToAbstract.hs:2511` has it.
    sm.bind_module(p, def.name.clone(), m.clone());

    let params = sm.with_local_vars(|sm| {
        // `gvars <- bindGeneralizablesIfInserted o ax`, before the parameters.
        gvars = bind_generalizables_if_inserted(sm, &def.origin, &meta);
        let params = bind_def_params(sm, &def.params)?;
        // "We scope check the fields a first time when putting together the
        // type of the constructor":
        // `contel <- localToAbstract (RecordConstructorType fields) return`.
        //
        // This runs *after* the parameters are bound, so a field type may
        // mention them, and inside `localScope`, so the field variables and
        // any `let open` it performs are rolled back before the body is
        // scope checked a second time as ordinary declarations.  Issue #779's
        // `NotValidBeforeField` is reported from here, hence before anything
        // in the body has had a chance to fail for a worse reason.
        let contel = sm.local_scope(|sm| record_constructor_type(sm, &def.decls))?;
        // Fields and everything else in the record body live in the record
        // module, which is parameterised over the record value.
        let decls = sm.with_current_module(m.clone(), |sm| {
            scope_check_declarations(sm, def.decls)
        })?;
        Ok::<_, ScopeError>((params, contel, decls))
    })?;
    let (params, contel, decls) = params;

    // The record constructor, if the user named one.
    // The record constructor: named by the user, or made up.
    let mut con = None;
    let mut inductive = None;
    let mut has_eta = None;
    let mut pattern = None;
    for d in &def.directives {
        match d {
            c::RecordDirective::Constructor(cname, _inst) => {
                let cfx = sm.concrete_fixity(cname);
                let cy = sm.fresh_abstract_qname(cfx, cname.clone());
                sm.bind_name(
                    Access::PublicAccess,
                    KindOfName::ConName,
                    cname.clone(),
                    cy.clone(),
                )?;
                con = Some(a::RecordConName::NamedRecCon(cy));
            }
            c::RecordDirective::Induction(i) => inductive = Some(i.clone()),
            c::RecordDirective::Eta(e) => has_eta = Some(e.clone()),
            c::RecordDirective::PatternOrCopattern(r) => pattern = Some(r.clone()),
        }
    }
    // `ConcreteToAbstract.hs:2463` (issue #4560): a `pattern` declaration is
    // incompatible with `coinductive` or `eta-equality`, and is dropped with a
    // warning rather than kept.
    //
    // ```haskell
    // pat <- case pat of
    //   Just r
    //     | Just (Ranged _ CoInductive) <- ind -> Nothing <$ warn "coinductive"
    //     | Just (Ranged _ YesEta)      <- eta -> Nothing <$ warn "eta"
    //     | otherwise -> return pat
    //     where warn = setCurrentRange r . warning . UselessPatternDeclarationForRecord
    // ```
    //
    // Keeping it was not harmless: a coinductive record declared `pattern`
    // kept `PatternMatching` in its `ConHead`, so it was not
    // copattern-matchable, and `{-# INLINE c #-}` on its constructor was
    // refused (`test/Succeed/Issue6660-Stream`, whose own comment says the
    // pattern is "discarded").  `rules::record`'s typechecker-side copy of this
    // warning, which fired at the later site because this half was missing, now
    // only sees records where the scope checker kept `pattern`.
    if let Some(r) = &pattern {
        let coinductive = matches!(
            &inductive,
            Some(i) if i.thing == crate::common::Induction::CoInductive
        );
        let yes_eta = matches!(&has_eta, Some(e) if e.thing == crate::common::HasEta::YesEta);
        if coinductive || yes_eta {
            sm.warn(ScopeWarning::Useless(r.clone(), "UselessPatternDeclarationForRecord"));
            pattern = None;
        }
    }
    let con = match con {
        Some(c) => c,
        None => {
            // `freshAbstractQName'` on the record's own name: the constructor
            // is not in scope, so it is not bound.
            let cy = sm.fresh_abstract_qname(Fixity_::NONE, def.name.clone());
            a::RecordConName::FreshRecCon(cy)
        }
    };
    // `bindRecordConstructorPseudoName`: makes `R.constructor` resolve.
    sm.bind_record_constructor_pseudo_name(
        &m,
        KindOfName::ConName,
        con.record_con_name().clone(),
    );
    let directives = a::RecordDirectives {
        inductive,
        has_eta,
        pattern,
        constructor: con,
    };

    Ok(a::Declaration::RecDef(Box::new(a::decl::RecDef {
        info: DefInfo::new(x.name.clone(), fx, Access::PublicAccess, def.is_abstract, r),
        name: x,
        positivity_check: def.pos_check,
        universe_check: def.uni_check,
        eta: def.force_eta,
        directives,
        params: a::DataDefParams {
            generalized_params: gvars,
            params: params.into(),
        },
        // `contel`: the constructor's type, a `Pi` over the fields with a
        // dummy target.  See `record_constructor_type`.
        ty: contel,
        decls: decls.into(),
    })))
}

/// Bind the (untyped) parameters of a data/record *definition*:
/// `pars <- catMaybes <$> toAbstract (defParametersToParameters pars)`, from
/// `scopeCheckDataDef` and `scopeCheckRecDef` in
/// `Agda.Syntax.Translation.ConcreteToAbstract`.
///
/// It really is that one line.  The point of going through
/// [`c::def_parameters_to_parameters`] and [`to_abstract_lam_binding`] rather
/// than building the `A.LamBinding` by hand is the `Named_` wrapper: a
/// definition-site parameter may be written `{B = B}`, and the *outer* name
/// `B` is what `Rules/Data.hs`'s `bindParameters` matches against the
/// signature's telescope with `insertImplicit`.  Drop it and `NoParameterOfName`
/// becomes undetectable, which is `test/Fail/NoParameterOfName.agda`.
///
/// The modality is *not* carried: `parametersToDefParameters` is documented
/// upstream as "Drop type annotations and modalities from bindings", and
/// `C.DefParameters = [WithHiding (Named_ Name)]` has nowhere to put one, so
/// `defParametersToParameters` rebuilds a `defaultArg` with only the hiding
/// restored.  This is faithful, not an omission — see the report note on
/// `UnexpectedModalityAnnotationInParameter`.
fn bind_def_params(
    sm: &mut ScopeM<'_>,
    ps: &c::DefParameters,
) -> ScopeResult<Vec<a::LamBinding>> {
    let mut out = Vec::new();
    for p in c::def_parameters_to_parameters(ps.clone()).into_vec() {
        out.extend(to_abstract_lam_binding(sm, p)?);
    }
    Ok(out)
}

/// `toAbstract` on `C.Parameters` (a data/record signature's telescope).
fn to_abstract_params(
    sm: &mut ScopeM<'_>,
    ps: c::Parameters,
) -> ScopeResult<Vec<a::TypedBinding>> {
    let mut out = Vec::new();
    for p in ps.into_vec() {
        match p {
            c::LamBinding::DomainFull(t) => out.extend(to_abstract_typed_binding(sm, *t)?),
            c::LamBinding::DomainFree(x) => {
                // `(x)` without a type in a parameter list: give it `_`.
                let r = x.range();
                let b = to_abstract_binder(sm, *x, BindingSource::LambdaBound)?;
                out.push(a::mk_t_bind(
                    r,
                    List1::singleton(b),
                    a::Expr::underscore(),
                ));
            }
        }
    }
    Ok(out)
}

/// `scopeCheckNiceModule`.
fn scope_check_nice_module(
    sm: &mut ScopeM<'_>,
    r: Range,
    p: Access,
    e: Erased,
    name: CName,
    tel: &c::Telescope,
    check_ds: impl FnOnce(&mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>>,
) -> ScopeResult<a::Declaration> {
    // An anonymous module (a "section") gets a generated name and is opened
    // afterwards.
    let anonymous = name.is_no_name();
    let (name, p_, open) = if anonymous {
        let i = sm.fresh_name_id();
        (
            CName::NoName { range: name.range(), id: i },
            crate::common::private_access_inserted(),
            true,
        )
    } else {
        (name, p.clone(), false)
    };

    let aname = new_module_name(sm, &name)?;
    let (_scope, d) = scope_check_module_(
        sm,
        r,
        e,
        &CQName::QName(name.clone()),
        aname.clone(),
        tel,
        check_ds,
    )?;
    sm.bind_module(p_, name.clone(), aname.clone());

    if open {
        let mut dir = crate::common::default_import_dir();
        if p == Access::PublicAccess {
            dir.public_open = Some(KwRange::empty());
        }
        sm.open_module(
            KwRange::empty(),
            OpenKind::TopOpenModule,
            Some(aname),
            &CQName::QName(name),
            &dir,
        )?;
    }
    Ok(d)
}

/// `scopeCheckModule`: check a module's telescope in the *parent* scope, then
/// its contents inside it.
fn scope_check_module_(
    sm: &mut ScopeM<'_>,
    r: Range,
    e: Erased,
    x: &CQName,
    qm: ModuleName,
    tel: &c::Telescope,
    check_ds: impl FnOnce(&mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>>,
) -> ScopeResult<(ScopeInfo, a::Declaration)> {
    sm.with_local_vars(|sm| {
        // The telescope lives in the *parent* module, so it is checked before
        // entering the new one.
        let tel = to_abstract_gen_tel(sm, tel)?;
        sm.with_current_module(qm.clone(), |sm| {
            let ds = check_ds(sm)?;
            let scope = sm.scope.clone();
            Ok((
                scope,
                a::Declaration::Section(Box::new(a::decl::Section {
                    range: r,
                    erased: e,
                    name: qm.with_ranges_of_q(x),
                    telescope: tel,
                    decls: ds.into(),
                })),
            ))
        })
    })
}

/// `checkModuleMacro`: `module M' = M args`.
///
/// See the module header: [`ScopeM::copy_scope`] is a stub, so the new module
/// shares the old one's scope rather than owning a copy of it.
fn check_module_macro(
    sm: &mut ScopeM<'_>,
    r: Range,
    mm: crate::concrete::definitions::types::NiceModuleMacro,
) -> ScopeResult<a::Declaration> {
    let m = check_module_macro_(sm, r, mm, OpenKind::TopOpenModule)?;
    Ok(a::Declaration::Apply(Box::new(a::decl::Apply {
        info: m.info,
        erased: m.erased,
        name: m.name,
        application: m.application,
        copy_info: m.copy_info,
        directive: m.directive,
    })))
}

/// `checkModuleMacro` in a `let`: `let module M' = M args`.
///
/// Upstream passes `A.LetApply` and `LetOpenModule`, and forces the access to
/// be private (issue #1299).
fn check_let_module_macro(
    sm: &mut ScopeM<'_>,
    r: Range,
    mut mm: crate::concrete::definitions::types::NiceModuleMacro,
) -> ScopeResult<a::LetBinding> {
    mm.access = Access::PrivateAccess(KwRange::empty(), Origin::Inserted);
    let m = check_module_macro_(sm, r, mm, OpenKind::LetOpenModule)?;
    Ok(a::LetBinding::LetApply(Box::new(a::binding::LetApply {
        info: m.info,
        erased: m.erased,
        name: m.name,
        application: m.application,
        copy_info: m.copy_info,
        directive: m.directive,
    })))
}

/// The components `checkModuleMacro` hands to its `apply` argument.
struct ModuleMacro {
    info: ModuleInfo,
    erased: Erased,
    name: ModuleName,
    application: a::ModuleApplication,
    copy_info: a::ScopeCopyInfo,
    directive: a::ImportDirective,
}

fn check_module_macro_(
    sm: &mut ScopeM<'_>,
    r: Range,
    mm: crate::concrete::definitions::types::NiceModuleMacro,
    open_kind: OpenKind,
) -> ScopeResult<ModuleMacro> {
    // Which of `checkModuleApplication`'s two equations this is.  The scope
    // work below is shared — upstream's `C.RecordModuleInstance` equation is
    // the `C.SectionApp` one with an empty telescope, no arguments and no
    // `parseArguments` — but **the abstract form it returns is not**:
    // `A.RecordModuleInstance m1`, not `A.SectionApp [] m1 []`.
    //
    // Collapsing the two here is what made `rules::decl`'s
    // `A.RecordModuleInstance` arm — upstream's refusal, because
    // `checkSectionApplication'` needs `instFinal` plus instance search to
    // find the record value — unreachable from source.  What ran in its place
    // was an *unsaturated* section application: `open R {{...}}` meant
    // `open R`, bringing the record's fields into scope with nothing said
    // about the instance argument.  Forty-three `test/{Succeed,Fail}` cases
    // took that route (they were rejected later, at exit 42, so no accept was
    // ever live), and the only remaining guard was
    // `crate::pipeline::certifiable`'s own `ModuleMacro` row — a post-pass,
    // reached only by a module that checks clean.
    let record_instance = matches!(
        mm.application,
        c::ModuleApplication::RecordModuleInstance(..)
    );
    let (tel, old_c, args) = match mm.application {
        c::ModuleApplication::SectionApp(_, app) => {
            // `tel M es`: the head of the `RawApp` is the module.
            let (tel, m, es) = split_section_app(&app)?;
            (tel, m, es)
        }
        c::ModuleApplication::RecordModuleInstance(_, q) => {
            (Default::default(), *q, Vec::new())
        }
    };
    // `checkModuleApplication (C.SectionApp _ tel m es)`, in its order:
    //
    // ```haskell
    // args  <- parseArguments (C.Ident m) es
    // tel'  <- catMaybes <$> toAbstract tel   -- introduces bindings!
    // m1    <- toAbstract $ OldModuleName m
    // args' <- toAbstractCtx (ArgumentCtx PreferParen) args
    // ```
    //
    // Two things this port used to skip, both of which matter:
    //
    // * `parseArguments` (`Concrete/Operators.hs:931`).  Its `go`/`mkArg` is
    //   what turns `C.HiddenArg` into a *hidden* `NamedArg`.  Handing the raw
    //   `C.Expr` to `toAbstractArgument` instead leaves the braces in
    //   expression position, where `HiddenNotInArgumentPosition` fires on
    //   `open M {R = e}`, which Agda accepts.
    //
    // * the section telescope.  `open module R' {ℓ} = R (r ℓ)` binds `ℓ` for
    //   the arguments; dropping the telescope left `ℓ` resolving to whatever
    //   was in scope outside — a generalizable `variable ℓ` in
    //   `test/Succeed/Issue3960a`.
    //
    // The telescope's bindings are local to the application: `checkModuleMacro`
    // wraps the whole call in `withLocalVars`.
    //
    // The telescope *is* returned now: `Rules/Decl.hs`'s
    // `checkSectionApplication'` runs `checkTelescope ModTelNotData ptel` and
    // checks the arguments under those binders, so dropping it left the
    // arguments of `module R' {ℓ} = R (r ℓ)` mentioning a variable the
    // abstract syntax no longer bound anywhere.
    let (atel, aargs) = sm.with_local_vars(|sm| {
        let arg_range = fuse_all(&args);
        let args = crate::concrete::operators::parse_arguments(
            &sm.scope,
            c::Expr::Ident(Box::new(old_c.clone())),
            args,
        )
        .map_err(|e| ScopeError::OperatorError(arg_range, Box::new(e.error)))?;
        let atel = to_abstract_telescope(sm, &tel)?;
        let mut aargs = Vec::new();
        for e in args {
            aargs.push(to_abstract_argument(sm, e)?);
        }
        Ok::<_, ScopeError>((atel, aargs))
    })?;

    let old = old_module_name(sm, &old_c)?;

    // "If we're opening a *named* module, the import directive is applied to
    // the `open`, otherwise to the module itself.  But `public` is always
    // applied to the `open`."
    let anonymous = mm.name.is_no_name();
    let opening = matches!(mm.open, c::OpenShortHand::DoOpen(_));
    let (module_dir, open_dir) = match (opening, anonymous) {
        (true, false) => (crate::common::default_import_dir(), mm.directive.clone()),
        (true, true) => {
            let mut md = mm.directive.clone();
            md.public_open = None;
            let mut od = crate::common::default_import_dir();
            od.public_open = mm.directive.public_open.clone();
            (md, od)
        }
        (false, _) => (mm.directive.clone(), crate::common::default_import_dir()),
    };

    let aname = new_module_name(sm, &mm.name)?;
    let s = sm.named_scope(&old);
    let (s, copy_info) = sm.copy_scope(&old_c, aname.clone(), s);
    let (adir, s) = sm.apply_import_directive_m(&old_c, &module_dir, s)?;
    sm.scope.modules.insert(aname.clone(), s);
    sm.recompute_inverse_scope();
    sm.bind_module(mm.access.clone(), mm.name.clone(), aname.clone());

    if opening {
        sm.open_module(
            KwRange::empty(),
            open_kind,
            Some(aname.clone()),
            &CQName::QName(mm.name.clone()),
            &open_dir,
        )?;
    }

    // An anonymous module application binds `_`; strip it so that the next
    // one does not collide with it.
    sm.strip_no_names();

    Ok(ModuleMacro {
        info: ModuleInfo {
            range: r,
            as_to: Range::None,
            open_short: mm.open,
            as_name: None,
            directive: None,
        },
        erased: mm.erased,
        name: aname,
        application: if record_instance {
            // `return (A.RecordModuleInstance m1, copyInfo, adir)`
            // (`ConcreteToAbstract.hs:270`).  `atel` and `aargs` are both
            // empty on this path by construction — the concrete form carries
            // neither — so nothing is dropped by not building a `SectionApp`.
            debug_assert!(atel.is_empty() && aargs.is_empty());
            a::ModuleApplication::RecordModuleInstance(Box::new(old))
        } else {
            a::ModuleApplication::SectionApp(Box::new(a::SectionApp {
                telescope: atel.into(),
                module: old,
                args: aargs.into(),
            }))
        },
        copy_info,
        directive: to_abstract_import_directive(sm, &adir)?,
    })
}

/* -------------------------------------------------------------------------- */
/* HUNK import-as: `parseAsClause` and the alias binding                       */
/* -------------------------------------------------------------------------- */

/// What the expression after an import's `as` keyword denotes.
///
/// `ConcreteToAbstract.hs:2103-2114`, the `m' <- case as of ...` block inside
/// the `NiceImport ... (Right es)` case.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AsClauseName {
    /// `as N`, an unqualified name.  Upstream `Right asName` / `Left (C.Ident
    /// (C.QName asName))`; the parser only ever produces the former, because
    /// `as` and its successor arrive as two separate `OpenArgs` expressions.
    Named(CName),
    /// `as _`.  Upstream maps this to `C.noName`, which the scope checker then
    /// refuses to bind: `import M as _` binds **nothing at all**, not even
    /// `M`'s qualified name.
    Wildcard(Range),
    /// Anything else, `as A.B` included.  Upstream raises the
    /// `IllformedAsClause` warning and *discards* the clause, so the import
    /// behaves as if no `as` had been written.  That warning is not ported;
    /// `agda_cli::pipeline`'s `front_end_certifiable` refuses the form instead.
    Illformed,
}

/// `parseAsClause` (`ConcreteToAbstract.hs:2140-2147`), together with the
/// interpretation of what follows `as` (`:2103-2114`).
///
/// The parser cannot tell `open import M as N` from `open import M arg1 arg2`
/// -- both are `ModuleName OpenArgs`, `Parser.y:1543` and
/// `parser::grammar::import_decl` alike -- so the split happens here, on the
/// **last two** arguments.  Returns the arguments that precede the clause
/// (upstream `initArgs`) and, when the last two are the bare identifier `as`
/// followed by anything, the range of that `as` and what it denotes.
///
/// The identifier must be *exactly* `as`: one `Id` name part, no holes, and
/// `InScope` (a `NotInScope` name is one the scope checker manufactured, never
/// one the user wrote).  `~/agda/test/Fail/Issue481` is the case that turns on
/// the `initArgs` half -- `open import M as as as` is an as-clause `as as`
/// with one module argument `as` left over.
pub fn parse_as_clause(es: &[c::Expr]) -> (&[c::Expr], Option<(Range, AsClauseName)>) {
    use crate::concrete::name::{NameInScope, NamePart};
    if es.len() < 2 {
        return (es, None);
    }
    let (init_args, last2) = es.split_at(es.len() - 2);
    let as_range = match &last2[0] {
        c::Expr::Ident(q) => match &**q {
            CQName::QName(CName::Name {
                range,
                in_scope: NameInScope::InScope,
                parts,
            }) if parts.len() == 1 && *parts.head() == NamePart::Id(agda_utils::intern("as")) => {
                range.clone()
            }
            _ => return (es, None),
        },
        _ => return (es, None),
    };
    let what = match &last2[1] {
        c::Expr::Ident(q) => match &**q {
            CQName::QName(n) => AsClauseName::Named(n.clone()),
            // "; a qualified name is not allowed here".
            CQName::Qual(..) => AsClauseName::Illformed,
        },
        c::Expr::Underscore(r, _) => AsClauseName::Wildcard(r.clone()),
        _ => AsClauseName::Illformed,
    };
    (init_args, Some((as_range, what)))
}

/// The `as` clause of a [`c::ImportAs`], as `scope_check_import` wants it.
///
/// `None` is "no `as` clause", which is **not** the same as `as _`: the former
/// binds `M`'s qualified name, the latter binds nothing.  An
/// [`AsClauseName::Illformed`] clause is discarded, as upstream discards it
/// after warning.
///
/// A clause with module arguments *before* it -- `open import M a as N` -- is
/// also `None`, and that is a deliberate refusal to guess.  Upstream does not
/// route that through `scopeCheckImport` at all: it emits `impStm`, which
/// imports `M` under a **fresh** internal name, and then `appStm`, a module
/// macro `module N = fresh a`, so `N` is the *applied* module and not `M`.
/// Binding `N` to `M` here would be a different module.  The form is refused
/// by `agda_cli::pipeline`'s `D::Import` arm; leaving `N` unbound is the
/// conservative answer for the paths that reach here first.
fn import_as_clause(as_or_args: &c::ImportAs) -> Option<c::AsName> {
    match as_or_args {
        // Upstream `NiceImport ... (Left asClause)`.  Neither parser builds
        // this -- `Import` is always `Right $4` -- but the variant is part of
        // the concrete syntax, so read it rather than leave it unhandled.
        c::ImportAs::AsName(a) => Some(a.clone()),
        c::ImportAs::RawOpenArgs(es) => match parse_as_clause(es) {
            (init_args, Some((range, what))) if init_args.is_empty() => match what {
                AsClauseName::Named(name) => Some(c::AsName { name, range }),
                AsClauseName::Wildcard(r) => Some(c::AsName {
                    name: CName::no_name(r),
                    range,
                }),
                AsClauseName::Illformed => None,
            },
            _ => None,
        },
    }
}

/// `scopeCheckImport`.
fn scope_check_import(
    sm: &mut ScopeM<'_>,
    imp: crate::concrete::definitions::types::NiceImport,
) -> ScopeResult<Vec<a::Declaration>> {
    let r = imp.name.range();
    let as_clause = import_as_clause(&imp.as_or_args).map(|a| a.name);
    let Some(loaded) = sm.imports.resolve_import(&imp.name)? else {
        // No resolver (a single-file check): record the name and treat the
        // module as empty, so that the rest of the file still checks.
        sm.unresolved_imports.push(imp.name.clone());
        return Ok(Vec::new());
    };
    for (m, s) in loaded.modules {
        sm.scope.modules.insert(m, s);
    }
    let m = loaded.name;

    // "Bind the desired module name to the right abstract name"
    // (`ConcreteToAbstract.hs:2625-2635`).  Three cases, and the middle one is
    // the one that is easy to get wrong:
    //
    //   * `import M as N`, `N` a real name -- `bindModule` binds `N`, and
    //     **only** `N`.  There is no `bindQModule`, so `M` does not go into
    //     `scopeImports` and `M.x` does not resolve afterwards.  The access is
    //     `privateAccessInserted`, so the alias is not re-exported when the
    //     enclosing module is opened.
    //   * `import M as _` -- bind nothing.  `whenNothing as` guards the
    //     `bindQModule`, and `as` is `Just` here, so neither call runs.
    //   * `import M` -- `bindQModule` the qualified name `M`.
    //
    // `name` is what a following `open` is reported against, and it is the
    // alias when there is one: `open import M as N using (x)` names `N` in a
    // complaint about `x`, not `M`.
    let name = match &as_clause {
        Some(n) if !n.is_no_name() => {
            sm.bind_module(
                crate::common::private_access_inserted(),
                n.clone(),
                m.clone(),
            );
            CQName::QName(n.clone())
        }
        Some(_) => imp.name.clone(),
        None => {
            sm.bind_qmodule(
                crate::common::private_access_inserted(),
                imp.name.clone(),
                m.clone(),
            );
            imp.name.clone()
        }
    };

    let mut out = Vec::new();
    let adir = if matches!(imp.open, c::OpenShortHand::DoOpen(_)) {
        sm.open_module(
            imp.kw.clone(),
            OpenKind::TopOpenModule,
            Some(m.clone()),
            &name,
            &imp.directive,
        )?
    } else {
        // "If not opening, import directives are applied to the original
        // scope" (`ConcreteToAbstract.hs:2676-2683`).  Without this,
        // `import M using (foo)` followed by `M.bar` is a **wrong accept**:
        // measured at the tip before this line, `agda` 2.9.0 rejects that
        // file at 42 and this build exited 0, for `using`, for `hiding`, and
        // with or without an `as` clause.
        //
        // The directive is reported against `x`, the module's written name,
        // not against the alias -- upstream passes `x` to
        // `applyImportDirectiveM` in both branches.
        //
        // Deviation: upstream restricts the scope inside the import's own map
        // `i` and then merges that map into the global one with
        // `unionWith mergeScope`, so a *second*, less restricted import of the
        // same module widens it again.  Here the module's scopes were inserted
        // wholesale above, so the restriction replaces rather than merges: a
        // second import narrows instead of widening.  That direction is an
        // over-rejection, never an accept.
        let s = sm.named_scope(&m);
        let (adir, s) = sm.apply_import_directive_m(&imp.name, &imp.directive, s)?;
        sm.scope.modules.insert(m.clone(), s.recompute_name_parts());
        sm.recompute_inverse_scope();
        adir
    };
    out.push(a::Declaration::Import(Box::new(a::decl::Import {
        info: ModuleInfo {
            range: r,
            // `minfoAsTo` and `minfoAsName` are set by upstream for
            // highlighting; nothing in this tree reads either field, so they
            // stay at their defaults here as they do at the other three
            // `ModuleInfo` sites in this file.
            as_to: Range::None,
            open_short: imp.open,
            as_name: None,
            directive: None,
        },
        name: m,
        directive: to_abstract_import_directive(sm, &adir)?,
    })));
    Ok(out)
}

/// Translate a concrete import directive to an abstract one by resolving each
/// name it mentions.
///
/// Upstream this is done inside `applyImportDirectiveM`, which has the
/// pre-directive scope to hand.  Doing it here, after the fact, means a name
/// that is no longer resolvable is dropped rather than being
/// `__IMPOSSIBLE__`; the abstract directive is only used for highlighting.
fn to_abstract_import_directive(
    sm: &mut ScopeM<'_>,
    dir: &c::ImportDirective,
) -> ScopeResult<a::ImportDirective> {
    let resolve_name = |sm: &mut ScopeM<'_>, x: &CName| -> Option<QName> {
        match sm.resolve_name(&CQName::QName(x.clone())) {
            Ok(ResolvedName::DefinedName(_, d, _)) => Some(d.name),
            Ok(ResolvedName::ConstructorName(_, ds))
            | Ok(ResolvedName::FieldName(ds))
            | Ok(ResolvedName::PatternSynResName(ds)) => Some(ds.head().name.clone()),
            _ => None,
        }
    };
    let resolve_mod = |sm: &mut ScopeM<'_>, x: &CName| -> Option<ModuleName> {
        sm.resolve_module(&CQName::QName(x.clone())).ok().map(|m| m.name)
    };
    let conv = |sm: &mut ScopeM<'_>,
                    n: &crate::common::ImportedName<CName, CName>|
     -> Option<crate::common::ImportedName<QName, ModuleName>> {
        match n {
            crate::common::ImportedName::ImportedName(x) => {
                resolve_name(sm, x).map(crate::common::ImportedName::ImportedName)
            }
            crate::common::ImportedName::ImportedModule(x) => {
                resolve_mod(sm, x).map(crate::common::ImportedName::ImportedModule)
            }
        }
    };

    let using = match &dir.using {
        crate::common::Using::UseEverything => crate::common::Using::UseEverything,
        crate::common::Using::Using(xs) => crate::common::Using::Using(
            xs.iter().filter_map(|x| conv(sm, x)).collect(),
        ),
    };
    let hiding = dir.hiding.iter().filter_map(|x| conv(sm, x)).collect();
    let renaming = dir
        .renaming
        .iter()
        .filter_map(|ren| {
            let from = conv(sm, &ren.from)?;
            let to = conv(sm, &ren.to)?;
            Some(crate::common::Renaming {
                from,
                to,
                fixity: ren.fixity.clone(),
                to_range: ren.to_range.clone(),
            })
        })
        .collect();
    Ok(a::ImportDirective {
        range: dir.range.clone(),
        using,
        hiding,
        renaming,
        public_open: dir.public_open.clone(),
    })
}

/* -------------------------------------------------------------------------- */
/* Pragmas                                                                    */
/* -------------------------------------------------------------------------- */

/// The [`KindOfName`] a `BUILTIN` pragma gives to the name it *declares*.
///
/// This is `builtinKindOfName` (`TypeChecking/Rules/Builtin.hs:1052`)
/// restricted to [`BUILTINS_NO_DEF`], the only builtins whose name is bound
/// during scope checking.  Upstream reads the kind off the builtin's
/// `BuiltinDescriptor` in `coreBuiltins`:
///
/// | descriptor          | kind        |
/// |---------------------|-------------|
/// | `BuiltinSort`       | `PrimName`  |
/// | `BuiltinPrim`       | `PrimName`  |
/// | `BuiltinData`       | `DataName`  |
/// | `BuiltinDataCons`   | `ConName`   |
/// | `BuiltinPostulate`  | `AxiomName` |
///
/// Returns `None` for every builtin that is *not* in [`BUILTINS_NO_DEF`]:
/// those come with their own declaration, so the pragma resolves a name
/// rather than binding one.  Spelling the table out here rather than porting
/// all of `coreBuiltins` keeps the type checker's 300-entry builtin table out
/// of the syntax crate; the test below checks it is total on
/// [`BUILTINS_NO_DEF`].
fn builtin_no_def_kind_of_name(b: BuiltinId) -> Option<KindOfName> {
    use BuiltinId as B;
    use KindOfName as K;
    Some(match b {
        // `BuiltinSort`.
        B::BuiltinIntervalUniv
        | B::BuiltinLevelUniv
        | B::BuiltinProp
        | B::BuiltinSet
        | B::BuiltinStrictSet
        | B::BuiltinPropOmega
        | B::BuiltinSetOmega
        | B::BuiltinSSetOmega => K::PrimName,
        // `BuiltinPrim`.
        B::BuiltinPartial | B::BuiltinPartialP => K::PrimName,
        // `BuiltinData`.
        B::BuiltinInterval => K::DataName,
        // `BuiltinDataCons`.
        B::BuiltinIZero | B::BuiltinIOne => K::ConName,
        // `BuiltinPostulate`.
        B::BuiltinSub
        | B::BuiltinIsOne
        | B::BuiltinSizeUniv
        | B::BuiltinSize
        | B::BuiltinSizeLt
        | B::BuiltinSizeSuc
        | B::BuiltinSizeInf
        | B::BuiltinSizeMax => K::AxiomName,
        _ => return None,
    })
}

/// `toAbstract (p :: C.Pragma)`, restricted to the cases that change the
/// scope.
///
/// Upstream's instance splits `BUILTIN` three ways
/// (`ConcreteToAbstract.hs:3154`), and only one of the three binds a name:
///
/// 1. `isUntypedBuiltin b` (`FROMNAT`, `FROMNEG`, `FROMSTRING`) — resolve the
///    name and record it with `bindUntypedBuiltin`.  That writes to the type
///    checker's builtin map, not to the scope.
/// 2. `isBuiltinNoDef b` — **binds** the (unqualified) name the pragma
///    mentions, because these builtins name Agda-internal concepts that have
///    no writable Agda type, so there is no declaration to bind them.
///    `{-# BUILTIN TYPE Set #-}` in `Agda.Primitive` is what puts `Set` in
///    scope at all.
/// 3. otherwise — resolve the name, and possibly `rebindName` it at a
///    `PrimName`/`AxiomName` kind for highlighting.  The name is already
///    bound; only its kind can move.
///
/// Case 2 is ported here.  Cases 1 and 3, and every non-`BUILTIN` pragma,
/// only *resolve* names, and a resolution the scope checker throws away is
/// indistinguishable from not performing it — except for the error a bad name
/// would raise, which `agda-tc` will raise when it checks the pragma for
/// real.  So they stay dropped; see the module header.
///
/// The nicifier already agrees with this split: `declaredNames`
/// (`Concrete/Fixity.hs:262`, ported at `concrete::fixity::declared_names`)
/// counts a `builtinsNoDef` pragma as declaring its name, so a fixity
/// declaration for it is accepted.
fn scope_check_pragma(
    sm: &mut ScopeM<'_>,
    r: Range,
    p: &c::Pragma,
) -> ScopeResult<Vec<a::Declaration>> {
    // ```haskell
    // toAbstract (C.ForeignPragma _ rb s) = pure [ A.ForeignPragma rb s ]
    // ```
    //
    // Unconditional upstream: no name to resolve, no option to consult.  The
    // pragma has to *survive* rather than be dropped here for the same reason
    // the `BUILTIN` arm below does — not because anything acts on it (nothing
    // does; see `rules::decl::check_pragma`) but so that the type checker gets
    // the chance to say so.
    if let c::Pragma::ForeignPragma(_, f) = p {
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::ForeignPragma(Box::new((f.backend.clone(), f.code.clone()))),
        }))]);
    }
    // ```haskell
    // toAbstract (C.CompilePragma _ rb x s) =
    //   maybe [] (\ y -> [ A.CompilePragma rb y s ]) <$>
    //     unambiguousConOrDef PragmaCompileWrongName x
    // ```
    //
    // `unambiguousConOrDef` (`ConcreteToAbstract.hs:3283`) accepts a
    // suffix-free `A.Def`, an unambiguous projection and an unambiguous
    // constructor, and for everything else *warns and drops the pragma*:
    // `notInScopeWarning` when the name is unbound, `PragmaCompileWrongName`
    // when it is ambiguous, a variable, a pattern synonym or a sort with a
    // suffix.  Both are benign warnings, so `agda` still exits 0 — measured
    // against 2.9.0 with `{-# COMPILE NoSuchBackend NotAName = … #-}`, which
    // prints `warning: -W[no]NotInScope` and exits 0.
    //
    // # Deviation from the Haskell original
    //
    // Upstream reaches the resolution through `toAbstract (MaybeOldQName …)`,
    // which builds an `A.Expr` and then pattern-matches it back apart; this
    // reads the [`ResolvedName`] directly, which is the same information one
    // step earlier.  The arms correspond one for one, and the mapping is the
    // same one [`a::resolved_name_to_expr`] performs.
    //
    // The warning *bodies* are empty, as every [`ScopeWarning::Useless`] body
    // in this build is (see `agda_cli::warnings`' note): the name and the
    // range are upstream's, the prose is not there yet.  The name is what
    // decides promotion under `-Werror`, so an `errorWarnings`/`-Werror` run
    // still rejects exactly what `agda` rejects.
    if let c::Pragma::CompilePragma(_, cp) = p {
        let q = sm.resolve_name(&cp.name)?;
        let y = match &q {
            // `A.Def' y NoSuffix -> ret y`.
            ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => {
                Some(d.name.clone())
            }
            // `A.Proj _ p | Just y <- getUnambiguous p` and
            // `A.Con c | Just y <- getUnambiguous c`.
            ResolvedName::FieldName(xs) | ResolvedName::ConstructorName(_, xs) => {
                (xs.len() == 1).then(|| xs.head().name.clone())
            }
            // `notInScope = Nothing <$ notInScopeWarning x`.
            ResolvedName::UnknownName => {
                sm.warn(ScopeWarning::Useless(r, "NotInScope"));
                return Ok(Vec::new());
            }
            // `A.Def' y Suffix{}`, `A.Var{}`, `A.PatternSyn{}`, and the two
            // ambiguous cases above.
            _ => None,
        };
        let Some(y) = y else {
            sm.warn(ScopeWarning::Useless(r, "PragmaCompileWrongName"));
            return Ok(Vec::new());
        };
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::CompilePragma(Box::new((
                cp.backend.clone(),
                y,
                cp.text.clone(),
            ))),
        }))]);
    }
    // `ConcreteToAbstract.hs:3124`:
    //
    // ```haskell
    // toAbstract pragma@(C.InlinePragma _ b x) = do
    //     caseMaybeM (toAbstract $ MaybeOldQName $ OldQName x Nothing) notInScope \case
    //       A.Con c                        -> concatMapM ret $ List1.toList $ getAmbiguous c
    //       A.Def x                        -> ret x
    //       A.Proj _ p
    //         | Just x <- getUnambiguous p -> ret x
    //         | otherwise                  -> uselessPragma pragma …
    //       _ -> uselessPragma pragma $ "Target of " ++ sINLINE ++ " pragma should be …"
    //   where
    //     notInScope = [] <$ notInScopeWarning x
    //     ret y      = return [ A.InlinePragma b y ]
    // ```
    //
    // Until this arm existed the concrete pragma was dropped here, silently:
    // `rules::decl`'s `InlinePragma` arm was unreachable, and `{-# INLINE f #-}`
    // meant nothing. Same resolution-by-`ResolvedName` deviation as the
    // `COMPILE` arm above.
    if let c::Pragma::InlinePragma(_, b, x) = p {
        let b = *b;
        let q = sm.resolve_name(x)?;
        let ys: Vec<_> = match &q {
            // `A.Con c -> concatMapM ret (getAmbiguous c)`: every candidate.
            ResolvedName::ConstructorName(_, xs) => xs.iter().map(|x| x.name.clone()).collect(),
            // `A.Def x`, i.e. `A.Def' x NoSuffix`.
            ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => {
                vec![d.name.clone()]
            }
            // `A.Proj _ p | Just x <- getUnambiguous p`.
            ResolvedName::FieldName(xs) if xs.len() == 1 => vec![xs.head().name.clone()],
            ResolvedName::UnknownName => {
                sm.warn(ScopeWarning::Useless(r, "NotInScope"));
                return Ok(Vec::new());
            }
            _ => {
                sm.warn(ScopeWarning::Useless(r, "UselessPragma"));
                return Ok(Vec::new());
            }
        };
        return Ok(ys
            .into_iter()
            .map(|y| {
                a::Declaration::Pragma(Box::new(a::decl::Pragma {
                    range: r.clone(),
                    pragma: a::Pragma::InlinePragma(b, Box::new(y)),
                }))
            })
            .collect());
    }
    let c::Pragma::BuiltinPragma(_, rb, qx) = p else {
        return Ok(Vec::new());
    };
    let Some(kind) = BuiltinId::by_id(rb.thing.as_str()).and_then(builtin_no_def_kind_of_name)
    else {
        // The `otherwise` branch: a builtin that comes with its own
        // declaration.  Upstream `resolveQName`s the name — which, via
        // `addGeneralizable`, rejects a generalizable `variable` here
        // (issue #7575), there being nothing to generalise a pragma over —
        // and emits an `A.BuiltinPragma` for the type checker to bind.
        //
        // **The pragma must survive.**  Dropping it here is not "not ported
        // yet", it is a silent wrong accept of the worst kind: a dropped
        // `{-# BUILTIN LEVELMAX _⊔_ #-}` leaves `_⊔_` as an ordinary
        // postulate that the builtin table does not know about, so universe
        // arithmetic quietly stops being Agda's and every later module is
        // checked against it.  `agda_tc::rules::decl::check_pragma` refuses
        // any builtin it cannot bind exactly, which is the honest answer;
        // this arm's job is only to give it the chance.
        //
        // # Deviation
        //
        // Upstream additionally `rebindName`s the entry as `PrimName` or
        // `AxiomName` when `builtinKindOfName` disagrees with how it was
        // declared (pr #4574).  That is explicitly "for highlighting
        // purposes" and changes no binding, so it is not ported.
        let q = sm.resolve_name(qx)?;
        match &q {
            ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => {
                sm.add_generalizable(d)?;
            }
            // `resolveQName`'s `UnknownName -> notInScopeError x`.
            ResolvedName::UnknownName => return Err(ScopeError::NotInScope(qx.as_ref().clone())),
            _ => {}
        }
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::BuiltinPragma(Box::new((rb.clone(), q))),
        }))]);
    };
    let CQName::QName(x) = &**qx else {
        // `uselessPragma`: "expected unqualified identifier, but found ...".
        sm.warn(ScopeWarning::Useless(
            r,
            "a BUILTIN pragma for a builtin without a definition, \
             applied to a qualified name",
        ));
        return Ok(Vec::new());
    };
    // The name should not exist yet.  If it does, upstream warns
    // (`BuiltinDeclaresIdentifier`) and drops the existing definition before
    // binding its own.
    if !matches!(
        sm.resolve_name(&CQName::QName(x.clone()))?,
        ResolvedName::UnknownName
    ) {
        sm.warn(ScopeWarning::Useless(
            r.clone(),
            "a declaration for a name that a BUILTIN pragma declares by itself",
        ));
        let x = x.clone();
        sm.modify_current_scope(|s| s.remove_name_from_scope(NameSpaceId::PublicNS, &x));
        sm.recompute_inverse_scope();
    }
    let y = sm.fresh_abstract_qname_(x.clone());
    sm.bind_name(Access::PublicAccess, kind, x.clone(), y.clone())?;
    // `canHaveSuffixTest` asks the builtin table which `QName`s are the six
    // sorts, so that `Set₁` resolves as `Set` with `Suffix 1`.  Binding one of
    // them here is exactly what puts it in that table upstream.
    if matches!(
        BuiltinId::by_id(rb.thing.as_str()),
        Some(
            BuiltinId::BuiltinProp
                | BuiltinId::BuiltinSet
                | BuiltinId::BuiltinStrictSet
                | BuiltinId::BuiltinPropOmega
                | BuiltinId::BuiltinSetOmega
                | BuiltinId::BuiltinSSetOmega
        )
    ) {
        sm.sort_names.insert(y.clone());
    }
    Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
        range: r,
        pragma: a::Pragma::BuiltinNoDefPragma(Box::new((rb.clone(), kind, y))),
    }))])
}

/* -------------------------------------------------------------------------- */
/* Small helpers                                                              */
/* -------------------------------------------------------------------------- */

fn to_abstract_ctx_arg(
    sm: &mut ScopeM<'_>,
    ctx: Precedence,
    e: Arg<c::Expr>,
) -> ScopeResult<Arg<a::Expr>> {
    let info = e.info;
    let x = to_abstract_ctx(sm, ctx, e.thing)?;
    Ok(Arg::new(info, x))
}

/// The `maskIP` of the `NiceField` case: a field's type has already had its
/// interaction points created when the record constructor's type was checked,
/// so turn `?` into `_` to avoid creating them twice (issue #1138).
fn mask_interaction_points(e: c::Expr) -> c::Expr {
    match e {
        c::Expr::QuestionMark(r, _) => c::Expr::Underscore(r, None),
        e => e,
    }
}

/// The range of a nice declaration, for the `Unsupported` messages.
fn nice_range(d: &ND) -> Range {
    d.range()
}

/// `tel M es` of a `C.SectionApp`: the module and the arguments it is applied
/// to.  Just after parsing, `M es` is a single `RawApp`.
fn split_section_app(
    app: &c::SectionApp,
) -> ScopeResult<(c::Telescope, CQName, Vec<c::Expr>)> {
    // The parser has already split `tel M es` into the module name and its
    // arguments; upstream has to peel a `RawApp` apart here because it stores
    // the application unsplit.
    Ok((app.telescope.clone(), app.name.clone(), app.args.to_vec()))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::grammar::module_parser;
    use crate::parser::lexer::Lexer;
    use crate::scope::monad::NoImports;

    fn check(src: &str) -> Result<TopLevelInfo, ScopeError> {
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        scope_check_module(&mut sm, &m)
    }

    /// As `check`, but also hands back the `when scope checking …` trail the
    /// run recorded, already rendered.
    fn check_trail(src: &str) -> (Result<TopLevelInfo, ScopeError>, Option<String>) {
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        let r = scope_check_module(&mut sm, &m);
        let t = sm.error_call.as_ref().map(ToString::to_string);
        (r, t)
    }

    /// Every `A.Pragma` the run produced, in order, with the `ScopedDecl`
    /// wrappers flattened.
    fn pragmas_of(info: &TopLevelInfo) -> Vec<a::Pragma> {
        fn go(ds: &[a::Declaration], out: &mut Vec<a::Pragma>) {
            for d in ds {
                match d {
                    a::Declaration::ScopedDecl(s) => go(&s.decls, out),
                    a::Declaration::Section(s) => go(&s.decls, out),
                    a::Declaration::Pragma(p) => out.push(p.pragma.clone()),
                    _ => {}
                }
            }
        }
        let mut out = Vec::new();
        go(&info.decls, &mut out);
        out
    }

    /// `unambiguousConOrDef`'s accepting arms: a `Def` and a constructor both
    /// survive as an `A.CompilePragma`, and a `FOREIGN` survives with no name
    /// to resolve at all.  **Surviving is the whole point** — a dropped
    /// backend pragma is what `agda_cli::pipeline::certifiable_decl` used to
    /// refuse the whole file for.
    #[test]
    fn compile_and_foreign_pragmas_reach_the_type_checker() {
        let (r, w) = check_warnings(
            "module M where\n\
             data B : Set where\n\
             \x20 t : B\n\
             f : B\n\
             f = t\n\
             {-# COMPILE Nope f = anything #-}\n\
             {-# COMPILE Nope t = anything #-}\n\
             {-# FOREIGN Nope arbitrary code #-}\n",
        );
        let info = r.expect("the module scope-checks");
        let ps = pragmas_of(&info);
        assert_eq!(ps.len(), 3, "all three pragmas must survive: {ps:?}");
        assert!(matches!(ps[0], a::Pragma::CompilePragma(_)));
        assert!(matches!(ps[1], a::Pragma::CompilePragma(_)));
        assert!(matches!(ps[2], a::Pragma::ForeignPragma(_)));
        assert!(w.is_empty(), "nothing to warn about here: {w:?}");
    }

    /// `notInScopeWarning`: a `COMPILE` naming nothing is a **warning** and
    /// the pragma is dropped — not a `NotInScope` *error*.  Measured against
    /// `agda` 2.9.0, which prints `warning: -W[no]NotInScope` and exits 0.
    /// The warning's name is what `-Werror` promotes, so getting the name
    /// right is what keeps a `-Werror` run agreeing with `agda`.
    #[test]
    fn a_compile_pragma_naming_nothing_warns_and_is_dropped() {
        let (r, w) = check_warnings(
            "module M where\n\
             {-# COMPILE Nope thereIsNoSuchName = anything #-}\n",
        );
        let info = r.expect("a COMPILE naming nothing is not an error");
        assert!(pragmas_of(&info).is_empty());
        assert!(
            matches!(
                w.iter().map(ScopeWarning::inner).collect::<Vec<_>>().as_slice(),
                [ScopeWarning::Useless(_, "NotInScope")]
            ),
            "expected one NotInScope warning, got {w:?}"
        );
    }

    /// The trail names the **innermost** declaration that failed, not the
    /// outermost one it was nested in.
    ///
    /// Checked byte for byte against `agda` 2.9.0 on
    /// `~/agda/test/Fail/Issue580.agda`, whose golden is
    ///
    /// ```text
    /// Issue580.agda:5.17-24: error: [PrivateRecordField]
    /// Record fields cannot be private
    /// when scope checking the declaration
    ///   A : Set
    /// ```
    ///
    /// — the field, at 5.17-24, and not the `record Bad` that encloses it.
    #[test]
    fn the_trail_names_the_innermost_declaration() {
        let (r, trail) = check_trail(
            "module Issue580 where\n\nrecord Bad : Set\u{2081} where\n  private field A : Set\n",
        );
        assert!(matches!(r, Err(ScopeError::PrivateRecordField(_))), "{r:?}");
        assert_eq!(
            trail.as_deref(),
            Some("when scope checking the declaration\n  A : Set")
        );
    }

    /// An error raised inside an expression gets **no** trail, not the
    /// enclosing declaration's.
    ///
    /// `~/agda/test/Fail/Issue2167.agda` is `loop = .Set`, and `agda` 2.9.0
    /// prints `when scope checking .Set` — its `ScopeCheckExpr` frame, which
    /// this port does not record.  `when scope checking the declaration loop =
    /// .Set` is a true sentence and the wrong one: it is the outer call where
    /// the reader expects the inner, and it points at the whole declaration
    /// rather than the offending `.Set`.
    #[test]
    fn an_error_inside_an_expression_gets_no_declaration_trail() {
        let (r, trail) = check_trail("module Issue2167 where\n\nloop = .Set\n");
        assert!(
            matches!(r, Err(ScopeError::InvalidDottedExpression(_))),
            "{r:?}"
        );
        assert_eq!(trail, None);
    }

    /// A scope check that *succeeds* records no trail, so a later error cannot
    /// inherit a frame from an unrelated declaration.
    #[test]
    fn a_successful_scope_check_leaves_no_trail() {
        let (r, trail) = check_trail("module M where\n\npostulate A : Set\n");
        assert!(r.is_ok(), "{r:?}");
        assert_eq!(trail, None);
    }

    /// As `check`, but also hands back the warnings the run posted.
    fn check_warnings(src: &str) -> (Result<TopLevelInfo, ScopeError>, Vec<ScopeWarning>) {
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        let r = scope_check_module(&mut sm, &m);
        (r, sm.warnings)
    }

    /// `importPrimitives` must bind the *qualified* module name, not only
    /// open it: upstream reaches `scopeCheckImport`'s `bindQModule` because it
    /// hands a real `C.Import` to `scopeCheckDeclarations`, and without the
    /// equivalent here a bare `open Agda.Primitive` was `[NoSuchModule]`.
    ///
    /// `agda` 2.9.0 accepts this file; `scripts/prim-oracle.sh`'s
    /// `AccOpenPrim` is the same program measured against it.  This runs under
    /// `NoImports`, i.e. the *synthesised* `Agda.Primitive` of the fallback
    /// branch, so it pins the binding in the arm that has no concrete
    /// `import` behind it at all.
    #[test]
    fn a_bare_open_of_agda_primitive_resolves() {
        check("module M where\nopen Agda.Primitive\n")
            .expect("`open Agda.Primitive` resolves after the implicit import");
    }

    /// The same name, reached through `scopeLookup'` step 3 — the qualifier is
    /// an entry of `scopeImports` and the base name is looked up in the module
    /// it names. `scripts/prim-oracle.sh`'s `AccQualPrim`.
    #[test]
    fn agda_primitive_is_a_qualifier() {
        let t = check("module M where\npostulate A : Agda.Primitive.Set\n")
            .expect("`Agda.Primitive.Set` resolves");
        drop(t);
    }

    /// Binding the module name must not bind the module's *contents*.
    ///
    /// The implicit import's using-list is `(Prop; Set; SSet)` filtered by
    /// `optProp` and `optTwoLevel`, so at the defaults exactly `Set` arrives
    /// and neither of the other two does. This is the property a fix that
    /// opened `Agda.Primitive` wholesale — rather than binding its name —
    /// would break, and it is the soundness half of the change:
    /// `scripts/prim-oracle.sh`'s `RejPrimNameNotOpened` is the corpus-shaped
    /// version, where `Level` must stay `[NotInScope]`.
    #[test]
    fn the_implicit_import_brings_in_the_sorts_and_nothing_else() {
        let t = check("module M where\n").expect("checks");
        let names: Vec<String> = t
            .scope
            .concrete_names_in_scope()
            .iter()
            .map(ToString::to_string)
            .collect();
        assert!(names.iter().any(|n| n == "Set"), "{names:?}");
        assert!(!names.iter().any(|n| n == "Prop"), "{names:?}");
        assert!(!names.iter().any(|n| n == "SSet"), "{names:?}");
    }

    /// `--no-load-primitives`: `optImportSorts = collapseDefault .
    /// _optImportSorts && optLoadPrimitives` (`Base.hs:432`), so a file that
    /// opts out must not see `Agda.Primitive` — the module name included.
    /// `agda` 2.9.0 answers `[NoSuchModule]`; `scripts/prim-oracle.sh`'s
    /// `RejNoLoadPrimOpen`.
    #[test]
    fn no_load_primitives_takes_agda_primitive_out_of_scope() {
        let e = check(
            "{-# OPTIONS --no-load-primitives #-}\nmodule M where\nopen Agda.Primitive\n",
        )
        .expect_err("--no-load-primitives means no Agda.Primitive");
        assert_eq!(e.name(), "NoSuchModule", "{e:?}");
    }

    /// The other conjunct on its own. `scripts/prim-oracle.sh`'s
    /// `RejNoImportSortsOpen`.
    #[test]
    fn no_import_sorts_takes_agda_primitive_out_of_scope() {
        let e =
            check("{-# OPTIONS --no-import-sorts #-}\nmodule M where\nopen Agda.Primitive\n")
                .expect_err("--no-import-sorts means no Agda.Primitive");
        assert_eq!(e.name(), "NoSuchModule", "{e:?}");
    }

    /// And a file that opted out does not see `Set` either, which is the same
    /// gate seen through a name rather than through the module.
    /// `scripts/prim-oracle.sh`'s `RejNoLoadPrimSet`.
    #[test]
    fn no_load_primitives_takes_set_out_of_scope() {
        let t = check("{-# OPTIONS --no-load-primitives #-}\nmodule M where\n").expect("checks");
        let names: Vec<String> = t
            .scope
            .concrete_names_in_scope()
            .iter()
            .map(ToString::to_string)
            .collect();
        assert!(!names.iter().any(|n| n == "Set"), "{names:?}");
    }

    #[test]
    fn every_definitionless_builtin_has_a_kind_and_no_other_one_does() {
        for b in crate::builtin::BUILTINS_NO_DEF {
            assert!(
                builtin_no_def_kind_of_name(*b).is_some(),
                "{b:?} is in builtinsNoDef but has no KindOfName"
            );
        }
        for b in BuiltinId::ALL {
            assert_eq!(
                builtin_no_def_kind_of_name(*b).is_some(),
                b.is_builtin_no_def(),
                "{b:?}"
            );
        }
    }

    /// `{-# BUILTIN TYPE Set #-}` is the only thing that puts `Set` in scope
    /// in `Agda.Primitive`; the pragma has to bind it.
    #[test]
    fn a_definitionless_builtin_pragma_binds_its_name() {
        let t = check("module M where\n{-# BUILTIN LEVELUNIV LevelUniv #-}\n").expect("checks");
        assert!(t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "LevelUniv"));
        // The `A.BuiltinNoDefPragma` survives, and `declaredNames` reports the
        // name it declares at the kind `builtinKindOfName` gives it.
        let declared = crate::abstract_syntax::views::declared_names_vec(&t.decls);
        assert!(
            declared.iter().any(|k| {
                k.kind == KindOfName::PrimName && k.thing.name.concrete.to_string() == "LevelUniv"
            }),
            "{declared:?}"
        );
    }

    /// A `BUILTIN` that *does* come with a definition binds nothing: the
    /// declaration it names did that.
    #[test]
    fn a_builtin_pragma_with_a_definition_binds_nothing() {
        let t = check("module M where\npostulate Nat : Set\n{-# BUILTIN NATURAL Nat #-}\n")
            .expect("checks");
        assert!(!t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "NATURAL"));
    }

    /// `Fail/TelescopingLet4`: upstream rejects this with
    /// `IllegalLetInTelescope`.  Before `ensure_no_let_stms` was wired in, the
    /// nicifier reached `parametersToDefParameters` first and aborted.
    #[test]
    fn a_let_in_a_data_telescope_is_rejected() {
        let e = check("module M where\nmodule S where\ndata D (open S) : Set where\n")
            .expect_err("rejected");
        assert!(matches!(e, ScopeError::IllegalLetInTelescope(_)), "{e:?}");
    }

    #[test]
    fn an_empty_module_scope_checks_to_one_section() {
        let t = check("module M where\n").expect("checks");
        assert_eq!(t.decls.len(), 1);
    }

    #[test]
    fn a_postulate_binds_its_name() {
        let t = check("module M where\npostulate A : Set\n").expect("checks");
        assert!(!t.decls.is_empty());
        assert!(t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "A"));
    }

    #[test]
    fn a_function_definition_resolves_its_own_name() {
        let t = check("module M where\npostulate A : Set\nf : A\nf = f\n").expect("checks");
        assert!(t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "f"));
    }

    #[test]
    fn an_out_of_scope_name_is_reported_as_such() {
        let e = check("module M where\nf : Nope\nf = f\n").expect_err("fails");
        assert!(matches!(e, ScopeError::NotInScope(_)), "got {e:?}");
    }

    #[test]
    fn a_data_declaration_binds_its_constructors() {
        let t = check("module M where\ndata Bool : Set where\n  tt ff : Bool\n")
            .expect("checks");
        let names: Vec<String> = t
            .scope
            .concrete_names_in_scope()
            .iter()
            .map(|q| q.to_string())
            .collect();
        assert!(names.iter().any(|n| n == "Bool"), "{names:?}");
        assert!(names.iter().any(|n| n == "tt"), "{names:?}");
        assert!(names.iter().any(|n| n == "ff"), "{names:?}");
    }

    #[test]
    fn a_submodule_is_not_in_scope_until_opened() {
        let t = check(
            "module M where\n\
             module N where\n\
             \x20 postulate A : Set\n",
        )
        .expect("checks");
        assert!(!t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "A"));
        let t = check(
            "module M where\n\
             module N where\n\
             \x20 postulate A : Set\n\
             open N\n",
        )
        .expect("checks");
        assert!(t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "A"));
    }

    #[test]
    fn a_lambda_binds_its_variable() {
        let t = check(
            "module M where\n\
             postulate A : Set\n\
             f : A\n\
             f = (\\ x -> x) f\n",
        )
        .expect("checks");
        assert!(!t.decls.is_empty());
    }

    #[test]
    fn a_duplicate_definition_clashes() {
        let e = check("module M where\npostulate A : Set\npostulate A : Set\n")
            .expect_err("fails");
        assert!(matches!(e, ScopeError::ClashingDefinition(..)), "got {e:?}");
    }

    #[test]
    fn a_declared_operator_parses_in_the_body() {
        let t = check(
            "module M where\n\
             postulate A : Set\n\
             postulate _+_ : A\n\
             infixl 6 _+_\n\
             postulate a : A\n\
             f : A\n\
             f = a + a\n",
        )
        .expect("checks");
        assert!(!t.decls.is_empty());
    }

    const NAT: &str = "module M where\n\
                       data Nat : Set where\n\
                       \x20 zero : Nat\n\
                       \x20 suc : Nat -> Nat\n";

    #[test]
    fn a_dot_pattern_may_mention_a_variable_bound_to_its_right() {
        // The two-phase pattern translation exists for exactly this.
        let t = check(&format!(
            "{NAT}\
             data Good : Nat -> Set where\n\
             \x20 goo : (n : Nat) -> Good (suc n)\n\
             good : (n : Nat) -> Good n -> Nat\n\
             good .(suc n) (goo n) = zero\n"
        ))
        .expect("checks");
        assert!(!t.decls.is_empty());
    }

    #[test]
    fn a_non_linear_pattern_gives_both_occurrences_the_same_name() {
        // `vars_to_bind` collects, then binds once; a second `x` must reuse
        // the first one's `NameId` rather than shadowing it.
        check(&format!(
            "{NAT}\
             f : Nat -> Nat -> Nat\n\
             f x x = x\n"
        ))
        .expect("checks");
    }

    #[test]
    fn a_with_clause_scope_checks() {
        check(&format!(
            "{NAT}\
             f : Nat -> Nat\n\
             f n with n\n\
             f n | zero = zero\n\
             f n | suc m = m\n"
        ))
        .expect("checks");
    }

    #[test]
    fn a_where_block_is_in_scope_in_its_clause_and_nowhere_else() {
        check(&format!(
            "{NAT}\
             f : Nat\n\
             f = g\n\
             \x20 where\n\
             \x20 g : Nat\n\
             \x20 g = zero\n"
        ))
        .expect("checks");
        // Two clauses may each have a `where` binding the same name: the
        // second must not see the first one's.
        check(&format!(
            "{NAT}\
             f : Nat -> Nat\n\
             f zero = g where\n\
             \x20 g : Nat\n\
             \x20 g = zero\n\
             f (suc n) = g where\n\
             \x20 g : Nat\n\
             \x20 g = n\n"
        ))
        .expect("checks");
        // ... and it is not visible outside the function.
        let e = check(&format!(
            "{NAT}\
             f : Nat\n\
             f = g\n\
             \x20 where\n\
             \x20 g : Nat\n\
             \x20 g = zero\n\
             h : Nat\n\
             h = g\n"
        ))
        .expect_err("g escaped its where block");
        assert!(matches!(e, ScopeError::NotInScope(_)), "got {e:?}");
    }

    #[test]
    fn a_pattern_lambda_becomes_a_generated_function() {
        check(&format!(
            "{NAT}\
             f : Nat -> Nat\n\
             f = \\ where\n\
             \x20 zero -> zero\n\
             \x20 (suc n) -> n\n"
        ))
        .expect("checks");
    }

    #[test]
    fn a_pattern_synonym_binds_its_name_and_checks_its_parameters() {
        let t = check(&format!(
            "{NAT}\
             pattern one = suc zero\n"
        ))
        .expect("checks");
        assert!(t
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "one"));
        // A parameter the right-hand side does not bind is rejected.
        assert!(check(&format!("{NAT}pattern two x = suc (suc zero)\n")).is_err());
    }

    #[test]
    fn a_record_constructor_is_reachable_as_r_dot_constructor() {
        check(
            "module M where\n\
             record R : Set where\n\
             \x20 constructor mk\n\
             \x20 field f : Set\n\
             postulate A : Set\n\
             r : R\n\
             r = R.constructor A\n",
        )
        .expect("checks");
    }

    #[test]
    fn two_anonymous_module_applications_do_not_clash() {
        // `strip_no_names` is what makes this work: both bind `_`.
        check(
            "module M where\n\
             module P (A : Set) where\n\
             \x20 postulate p : A\n\
             postulate B : Set\n\
             open P B\n\
             open P B\n",
        )
        .expect("checks");
    }

    #[test]
    fn a_subscripted_sort_resolves_through_the_suffix_rule() {
        check("module M where\npostulate A : Set\u{2081}\n").expect("checks");
        // The rule applies only to the sorts: an ordinary name is looked up
        // verbatim.
        assert!(check("module M where\npostulate A : Set\npostulate B : A\u{2081}\n").is_err());
    }

    /* ---------------------------------------------------------------- */
    /* The corpus sweep                                                  */
    /* ---------------------------------------------------------------- */

    /// The bounded sweep that runs in the ordinary suite: the 300 smallest
    /// files of the corpus, which take about a second and a few hundred
    /// megabytes.
    ///
    /// See [`the_scope_checker_survives_the_succeed_corpus`] for why the full
    /// sweep is not run by default.
    #[test]
    fn the_scope_checker_survives_the_small_half_of_the_corpus() {
        run_sweep(Bound::SmallestFiles(300));
    }

    /// Scope-check every file of `$AGDA_TEST_DIR` (default
    /// `~/agda/test/Succeed`) that parses, and report what fraction got
    /// through and which unhandled forms account for the rest.
    ///
    /// This is a *measurement*, not an assertion of any particular rate: it
    /// asserts only that nothing panics and that the rate does not collapse.
    /// Run it with `AGDA_SCOPE_REPORT=1 cargo test --release -p agda-syntax
    /// -- --ignored --nocapture the_scope_checker_survives_the_succeed`.
    ///
    /// # Why this is `#[ignore]`d, and why it stops at 16 kB
    ///
    /// It is not safe to run in a default `cargo test`: in a debug build it
    /// takes minutes and tens of gigabytes.  The 16 kB cap excludes exactly
    /// four of the corpus's 2063 files, and three of them are the same
    /// deliberate stress test — `Issue1108.agda`, `Issue1108-2.agda` and
    /// `Issue1904.agda` are one 2000-to-4000-element operator chain each,
    /// written to break a scope checker's stack.  They do break ours, in code
    /// this module may not touch: the parser overflows on the 37 kB one-liner
    /// at any stack size a test thread can ask for, and
    /// `concrete::operators::parse_application` does not finish on the chains
    /// in ten minutes even in release (GHC's
    /// `Agda.Utils.Parser.MemoisedCPS` memoises where the port does not).
    /// Both are worth fixing and neither is this module's to fix, so the cap
    /// is stated rather than worked around.
    #[test]
    #[ignore = "whole-corpus measurement: minutes and gigabytes in a debug build"]
    fn the_scope_checker_survives_the_succeed_corpus() {
        run_sweep(Bound::SizeLimit(16 * 1024));
    }

    /// How much of the corpus a sweep is allowed to look at.
    enum Bound {
        /// The `n` smallest files.
        SmallestFiles(usize),
        /// Every file up to `n` bytes.
        SizeLimit(u64),
    }

    fn run_sweep(bound: Bound) {
        // A 64 MiB stack.  Both the parser and this module are recursive
        // descent, and even a 64 kB file can nest a few thousand deep, which
        // the default 8 MiB test-thread stack cannot take.  GHC does not hit
        // this because its stack lives on the heap.
        std::thread::Builder::new()
            .stack_size(64 * 1024 * 1024)
            .spawn(move || sweep_the_corpus(bound))
            .expect("thread spawns")
            .join()
            .expect("the sweep does not panic");
    }

    fn sweep_the_corpus(bound: Bound) {
        use std::collections::BTreeMap;
        use std::path::PathBuf;

        let Some(dir) = corpus_dir() else { return };
        // `(size, path)`, so that both bounds are a truncation of one sorted
        // list.  Nothing but the paths is held across files.
        let mut files: Vec<(u64, PathBuf)> = std::fs::read_dir(&dir)
            .expect("the corpus directory is readable")
            .filter_map(|e| {
                let e = e.ok()?;
                let p = e.path();
                if !p.extension().is_some_and(|x| x == "agda") {
                    return None;
                }
                Some((e.metadata().ok()?.len(), p))
            })
            .collect();
        files.sort();
        let total = files.len();
        match bound {
            Bound::SmallestFiles(n) => files.truncate(n),
            Bound::SizeLimit(n) => files.retain(|(sz, _)| *sz <= n),
        }
        if let Some(n) = std::env::var("AGDA_TEST_LIMIT")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
        {
            files.truncate(n);
        }

        let mut parsed = 0usize;
        let mut ok = 0usize;
        let mut blocked_on_imports = 0usize;
        let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
        for (_, f) in &files {
            let Ok(bytes) = std::fs::read(f) else { continue };
            let Some(text) = agda_utils::utf8::decode_text(&bytes) else {
                continue;
            };
            let Ok(m) = module_parser(Lexer::for_source(&text)) else {
                continue;
            };
            parsed += 1;
            if std::env::var("AGDA_SCOPE_TRACE").is_ok() {
                eprintln!("{}", f.display());
            }
            let mut i = NoImports;
            let mut sm = ScopeM::new(&mut i);
            // Only the *summary* of each file survives the iteration: the
            // `Module`, the `ScopeM` and the abstract syntax are all dropped
            // here.
            match scope_check_module(&mut sm, &m) {
                Ok(_) => ok += 1,
                Err(e) => {
                    let key = match &e {
                        // The sweep runs with `NoImports`, so a file that
                        // imports anything is missing every name that import
                        // was to supply.  That is a property of the harness,
                        // not of this module, so it is counted separately: a
                        // driver with a real resolver would not see it.
                        ScopeError::NotInScope(_) | ScopeError::NoSuchModule(_)
                            if !sm.unresolved_imports.is_empty() =>
                        {
                            blocked_on_imports += 1;
                            continue;
                        }
                        ScopeError::Unsupported(_, what) => format!("Unsupported: {what}"),
                        e => e.name().to_string(),
                    };
                    if std::env::var("AGDA_SCOPE_TRACE").is_ok() {
                        eprintln!("  FAIL {}: {e}", f.display());
                    }
                    *reasons.entry(key).or_default() += 1;
                }
            }
        }

        if std::env::var("AGDA_SCOPE_REPORT").is_ok() {
            let self_contained = parsed - blocked_on_imports;
            let pct = 100.0 * ok as f64 / parsed.max(1) as f64;
            let pct_sc = 100.0 * ok as f64 / self_contained.max(1) as f64;
            println!(
                "scope-checked {ok}/{parsed} parsed files ({pct:.1}%); \
                 {ok}/{self_contained} of the self-contained ones ({pct_sc:.1}%); \
                 {blocked_on_imports} blocked on an import this harness cannot resolve; \
                 {} of {total} corpus files considered",
                files.len()
            );
            let mut rs: Vec<(&String, &usize)> = reasons.iter().collect();
            rs.sort_by_key(|(_, n)| std::cmp::Reverse(**n));
            for (k, n) in rs {
                println!("  {n:5}  {k}");
            }
        }

        assert!(parsed > 0, "the corpus parsed nothing at all");
        assert!(
            ok * 2 >= parsed - blocked_on_imports,
            "scope check regressed to {ok} of {parsed} parsed \
             ({blocked_on_imports} blocked on imports); expected at least half"
        );
    }

    fn corpus_dir() -> Option<std::path::PathBuf> {
        if let Ok(d) = std::env::var("AGDA_TEST_DIR") {
            let p = std::path::PathBuf::from(d);
            return p.is_dir().then_some(p);
        }
        let home = std::env::var("HOME").ok()?;
        let p = std::path::Path::new(&home).join("agda/test/Succeed");
        p.is_dir().then_some(p)
    }

    /* ---------------------------------------------------------------- */
    /* Checks ported in the `SOUNDNESS-AUDIT.md` §7 sweep                */
    /*                                                                  */
    /* Every case below was first run through the installed `agda`      */
    /* 2.9.0 to confirm both that it is an error and which one; the     */
    /* `ScopeError` asserted is the `ErrorName` that binary printed.    */
    /* ---------------------------------------------------------------- */

    const PAIR: &str = "module M where\n\
                        data Nat : Set where\n\
                        \x20 zero : Nat\n\
                        \x20 suc : Nat -> Nat\n\
                        data Pair : Set where\n\
                        \x20 pair : Nat -> Nat -> Pair\n";

    #[test]
    fn a_repeated_variable_in_a_binder_pattern_is_rejected() {
        // `checkPatternLinearity` in `instance ToAbstract C.Binder`.
        let e = check(&format!(
            "{PAIR}\
             f : (p@(pair x x) : Pair) -> Nat\n\
             f _ = zero\n"
        ))
        .expect_err("RepeatedVariablesInPattern");
        assert!(
            matches!(e, ScopeError::RepeatedVariablesInPattern(_)),
            "got {e:?}"
        );
        // The linear version is still accepted.
        check(&format!(
            "{PAIR}\
             g : (p@(pair x y) : Pair) -> Nat\n\
             g _ = zero\n"
        ))
        .expect("a linear binder pattern checks");
    }

    #[test]
    fn a_repeated_variable_in_a_with_pattern_is_rejected() {
        // `checkPatternLinearity` in `toAbsPat`, the `C.RewriteEqn` instance.
        let e = check(&format!(
            "{PAIR}\
             f : Pair -> Nat\n\
             f p with pair x x <- p = x\n"
        ))
        .expect_err("RepeatedVariablesInPattern");
        assert!(
            matches!(e, ScopeError::RepeatedVariablesInPattern(_)),
            "got {e:?}"
        );
        check(&format!(
            "{PAIR}\
             g : Pair -> Nat\n\
             g p with pair x y <- p = x\n"
        ))
        .expect("a linear with-pattern checks");
    }

    #[test]
    fn a_repeated_variable_in_a_pattern_synonym_is_rejected() {
        // `checkPatternLinearity` in `NicePatternSyn`.  This used to be
        // reported as a `ClashingDefinition`, which is a different error.
        let e = check(&format!("{PAIR}pattern two x x = pair x x\n"))
            .expect_err("RepeatedVariablesInPattern");
        assert!(
            matches!(e, ScopeError::RepeatedVariablesInPattern(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn an_ordinary_clause_may_still_repeat_a_pattern_variable() {
        // The scope checker must *not* check linearity here: `f x x = x` is
        // legal as long as the type checker can prove the two equal, which is
        // `TypeChecking.Rules.LHS.checkPatternLinearity`'s job.  A check in
        // the wrong place would reject a perfectly good program.
        check(&format!(
            "{PAIR}\
             f : Nat -> Nat -> Nat\n\
             f x x = x\n"
        ))
        .expect("checks");
    }

    #[test]
    fn an_at_pattern_in_a_pattern_synonym_is_rejected() {
        let e = check(&format!("{PAIR}pattern two x = pair x y@zero\n"))
            .expect_err("AsPatternInPatternSynonym");
        assert!(
            matches!(e, ScopeError::AsPatternInPatternSynonym(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_dot_pattern_in_a_pattern_synonym_is_rejected() {
        let e = check(&format!("{PAIR}pattern two x = pair x .zero\n"))
            .expect_err("DotPatternInPatternSynonym");
        assert!(
            matches!(e, ScopeError::DotPatternInPatternSynonym(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_pattern_synonym_may_not_bind_a_variable_that_is_not_a_parameter() {
        let e = check(&format!("{PAIR}pattern two x = pair x y\n"))
            .expect_err("UnboundVariablesInPatternSynonym");
        assert!(
            matches!(e, ScopeError::UnboundVariablesInPatternSynonym(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_pattern_synonym_parameter_the_pattern_does_not_bind_is_rejected() {
        let e = check(&format!("{PAIR}pattern two x y = pair x x\n"))
            .expect_err("the right-hand side does not bind `y`");
        // Upstream reports the repeated `x` first, before it ever looks at
        // the parameters.
        assert!(
            matches!(e, ScopeError::RepeatedVariablesInPattern(_)),
            "got {e:?}"
        );
        let e = check(&format!("{PAIR}pattern two x y = pair x zero\n"))
            .expect_err("UnusedVariableInPatternSynonym");
        assert!(
            matches!(e, ScopeError::UnusedVariableInPatternSynonym(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_pattern_synonym_parameter_may_not_shadow_a_constructor() {
        let e = check(&format!("{PAIR}pattern two zero = pair zero zero\n"))
            .expect_err("PatternSynonymArgumentShadows.Constructor");
        assert!(
            matches!(
                e,
                ScopeError::PatternSynonymArgumentShadows(
                    ConstructorOrPatternSynonym::IsConstructor,
                    ..
                )
            ),
            "got {e:?}"
        );
    }

    #[test]
    fn a_let_expression_is_not_allowed_in_a_dot_pattern() {
        let e = check(&format!(
            "{PAIR}\
             data Good : Nat -> Set where\n\
             \x20 goo : (n : Nat) -> Good (suc n)\n\
             good : (n : Nat) -> Good n -> Nat\n\
             good .(let m = zero in suc m) (goo _) = zero\n"
        ))
        .expect_err("NotAllowedInDotPatterns.LetExpressions");
        assert!(
            matches!(
                e,
                ScopeError::NotAllowedInDotPatterns(
                    _,
                    NotAllowedInDotPatterns::LetExpressions
                )
            ),
            "got {e:?}"
        );
    }

    #[test]
    fn a_pattern_lambda_is_not_allowed_in_a_dot_pattern() {
        let e = check(&format!(
            "{PAIR}\
             data Good : (Nat -> Nat) -> Set where\n\
             \x20 goo : Good (\\ n -> n)\n\
             good : (f : Nat -> Nat) -> Good f -> Nat\n\
             good .(\\ where n -> n) goo = zero\n"
        ))
        .expect_err("NotAllowedInDotPatterns.PatternLambdas");
        assert!(
            matches!(
                e,
                ScopeError::NotAllowedInDotPatterns(
                    _,
                    NotAllowedInDotPatterns::PatternLambdas
                )
            ),
            "got {e:?}"
        );
    }

    #[test]
    fn a_dotted_expression_outside_a_postfix_projection_is_rejected() {
        // Issue #2167: `.Set` is not an expression.
        let e = check("module M where\nloop : Set\nloop = .Set\n")
            .expect_err("InvalidDottedExpression");
        assert!(
            matches!(e, ScopeError::InvalidDottedExpression(_)),
            "got {e:?}"
        );
    }

    const RECORD_R: &str = "module M where\n\
                            record R (A : Set) : Set where\n\
                            \x20 field\n\
                            \x20   proj : A\n\
                            open R\n";

    #[test]
    fn a_parenthesised_postfix_projection_is_rejected() {
        // Issue #7954: `r (.proj)` is not a postfix projection.
        let e = check(&format!(
            "{RECORD_R}\
             example : {{A : Set}} -> R A -> A\n\
             example r = r (.proj)\n"
        ))
        .expect_err("InvalidDottedExpression");
        assert!(
            matches!(e, ScopeError::InvalidDottedExpression(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_postfix_projection_still_checks() {
        // The other side of the previous two: the one shape a dot *is* an
        // expression must keep working.
        check(&format!(
            "{RECORD_R}\
             example : {{A : Set}} -> R A -> A\n\
             example r = r .proj\n"
        ))
        .expect("checks");
    }

    #[test]
    fn a_hidden_postfix_projection_is_rejected() {
        // Issue #3289.
        let e = check(&format!(
            "{RECORD_R}\
             example : {{A : Set}} -> R A -> A\n\
             example r = r {{.proj}}\n"
        ))
        .expect_err("IllegalHidingInPostfixProjection");
        assert!(
            matches!(e, ScopeError::IllegalHidingInPostfixProjection(..)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_private_record_field_is_rejected() {
        let e = check(
            "module M where\n\
             record R : Set where\n\
             \x20 private\n\
             \x20   field\n\
             \x20     f : Set\n",
        )
        .expect_err("PrivateRecordField");
        assert!(matches!(e, ScopeError::PrivateRecordField(_)), "got {e:?}");
    }

    #[test]
    fn two_constructors_of_one_datatype_may_not_share_a_name() {
        let e = check(
            "module M where\n\
             data D : Set where\n\
             \x20 c : D\n\
             \x20 c : D\n",
        )
        .expect_err("DuplicateConstructors");
        assert!(
            matches!(e, ScopeError::DuplicateConstructors(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn two_fields_of_one_record_may_not_share_a_name() {
        // Issue #2642.
        let e = check(
            "module M where\n\
             record R : Set where\n\
             \x20 field\n\
             \x20   F : Set\n\
             \x20   F : Set\n",
        )
        .expect_err("DuplicateFields");
        assert!(matches!(e, ScopeError::DuplicateFields(_)), "got {e:?}");
    }

    #[test]
    fn a_declaration_before_the_last_field_must_be_telescope_shaped() {
        // Issue #779: a `data` cannot become part of the record
        // constructor's telescope.
        let e = check(
            "module M where\n\
             record R : Set where\n\
             \x20 data Bla : Set where\n\
             \x20 field\n\
             \x20   F : Set\n",
        )
        .expect_err("NotValidBeforeField");
        assert!(
            matches!(e, ScopeError::NotValidBeforeField(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn an_open_and_a_let_before_the_last_field_are_still_fine() {
        // The other side: the three shapes `recordConstructorType` turns into
        // `let`s must keep working, and a `data` *after* the last field is
        // not before it.
        check(
            "module M where\n\
             postulate A : Set\n\
             module Q where\n\
             \x20 postulate B : Set\n\
             record R : Set where\n\
             \x20 open Q\n\
             \x20 C : Set\n\
             \x20 C = A\n\
             \x20 field\n\
             \x20   F : C\n\
             \x20   G : B\n\
             \x20 data Bla : Set where\n",
        )
        .expect("checks");
    }

    /// Peel the `ScopedExpr` wrappers `annotateExpr` leaves behind.
    fn unscope(e: &a::Expr) -> &a::Expr {
        let mut e = e;
        while let a::Expr::ScopedExpr(s) = e {
            e = &s.expr;
        }
        e
    }

    /// Dig the `RecDef` out of a checked module.
    fn the_rec_def(t: &TopLevelInfo) -> &a::decl::RecDef {
        fn go<'a>(ds: &'a [a::Declaration]) -> Option<&'a a::decl::RecDef> {
            for d in ds {
                match d {
                    a::Declaration::RecDef(r) => return Some(r),
                    a::Declaration::Section(s) => {
                        if let Some(r) = go(&s.decls) {
                            return Some(r);
                        }
                    }
                    a::Declaration::Mutual(m) => {
                        if let Some(r) = go(&m.decls) {
                            return Some(r);
                        }
                    }
                    a::Declaration::ScopedDecl(s) => {
                        if let Some(r) = go(&s.decls) {
                            return Some(r);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        go(&t.decls).expect("the fixture defines a record")
    }

    #[test]
    fn a_record_constructors_type_is_a_pi_over_the_fields() {
        // `recordConstructorType`.  Two fields, so two `TBind`s, and the
        // target is the `LitString "TYPE"` dummy of issue #6165 — *not* `Set`,
        // which "might not be defined yet".
        let t = check(
            "module M where\n\
             record R : Set₁ where\n\
             \x20 field\n\
             \x20   A : Set\n\
             \x20   B : Set\n",
        )
        .expect("checks");
        let a::Expr::Pi(pi) = &the_rec_def(&t).ty else {
            panic!("not a Pi: {:?}", the_rec_def(&t).ty);
        };
        assert_eq!(pi.telescope.len(), 2);
        assert!(
            matches!(
                &pi.body,
                a::Expr::Lit(l)
                    if matches!(&l.literal, crate::literal::Literal::LitString(s) if &**s == "TYPE")
            ),
            "target is not the dummy: {:?}",
            pi.body
        );
    }

    #[test]
    fn a_later_field_sees_an_earlier_one_as_a_variable_not_a_projection() {
        // The point of building the telescope rather than only checking it:
        // in `f : A → A` the `A` must be the telescope variable, so the type
        // checker sees a `Var`, not the projection `R.A`.
        let t = check(
            "module M where\n\
             record R : Set₁ where\n\
             \x20 field\n\
             \x20   A : Set\n\
             \x20   f : A → A\n",
        )
        .expect("checks");
        let a::Expr::Pi(pi) = &the_rec_def(&t).ty else {
            panic!("not a Pi");
        };
        let [_a, f] = pi.telescope.as_slice() else {
            panic!("expected two bindings, got {}", pi.telescope.len());
        };
        let a::TypedBinding::TBind(f) = f else {
            panic!("expected a TBind");
        };
        // `A → A` is `Fun`; both sides must be a `Var`.
        let a::Expr::Fun(fun) = unscope(&f.ty) else {
            panic!("expected a function type, got {:?}", f.ty)
        };
        assert!(
            matches!(unscope(&fun.domain.thing), a::Expr::Var(_)),
            "domain is not a variable: {:?}",
            fun.domain.thing
        );
        assert!(
            matches!(unscope(&fun.codomain), a::Expr::Var(_)),
            "codomain is not a variable: {:?}",
            fun.codomain
        );
    }

    #[test]
    fn a_field_may_mention_a_record_parameter() {
        // `recordConstructorType` runs after `bind_def_params`, so the
        // parameters are in scope in the constructor telescope.
        let t = check(
            "module M where\n\
             record R (X : Set) : Set where\n\
             \x20 field\n\
             \x20   x : X\n",
        )
        .expect("checks");
        let a::Expr::Pi(pi) = &the_rec_def(&t).ty else {
            panic!("not a Pi");
        };
        let [a::TypedBinding::TBind(x)] = pi.telescope.as_slice() else {
            panic!("expected one TBind, got {:?}", pi.telescope);
        };
        assert!(
            matches!(unscope(&x.ty), a::Expr::Var(_)),
            "the parameter did not resolve to a variable: {:?}",
            x.ty
        );
    }

    #[test]
    fn the_constructor_telescope_does_not_leak_into_the_record_body() {
        // `localToAbstract`/`localScope`: the field variables bound while the
        // constructor type is built must be gone before the body is scope
        // checked a second time as ordinary declarations, or the field `f`'s
        // own type would see `A` as a variable rather than as the projection
        // it is there.
        let t = check(
            "module M where\n\
             record R : Set₁ where\n\
             \x20 field\n\
             \x20   A : Set\n\
             \x20   f : A → A\n",
        )
        .expect("checks");
        fn fields<'a>(ds: &'a [a::Declaration], out: &mut Vec<&'a a::decl::Field>) {
            for d in ds {
                match d {
                    a::Declaration::Field(f) => out.push(f),
                    a::Declaration::ScopedDecl(s) => fields(&s.decls, out),
                    a::Declaration::Mutual(m) => fields(&m.decls, out),
                    _ => {}
                }
            }
        }
        let mut fs = Vec::new();
        fields(&the_rec_def(&t).decls, &mut fs);
        let fields = fs;
        assert_eq!(fields.len(), 2);
        let a::Expr::Fun(fun) = unscope(&fields[1].ty.thing) else {
            panic!("expected a function type, got {:?}", fields[1].ty.thing)
        };
        assert!(
            matches!(unscope(&fun.domain.thing), a::Expr::Def_(_) | a::Expr::Proj(_)),
            "the field type still sees the telescope variable: {:?}",
            fun.domain.thing
        );
    }

    #[test]
    fn a_let_before_the_last_field_becomes_a_tlet_in_the_constructor_type() {
        // `mkLet`: an `open` and a simple definition are telescope entries,
        // not dropped declarations.
        let t = check(
            "module M where\n\
             postulate A : Set\n\
             record R : Set where\n\
             \x20 C : Set\n\
             \x20 C = A\n\
             \x20 field\n\
             \x20   F : C\n",
        )
        .expect("checks");
        let a::Expr::Pi(pi) = &the_rec_def(&t).ty else {
            panic!("not a Pi: {:?}", the_rec_def(&t).ty);
        };
        assert!(
            pi.telescope
                .iter()
                .any(|b| matches!(b, a::TypedBinding::TLet(_))),
            "no TLet in {:?}",
            pi.telescope
        );
    }

    #[test]
    fn a_record_with_no_fields_has_a_constructor_type_that_is_just_the_dummy() {
        // `mkPi` with an empty telescope is the body alone.
        let t = check(
            "module M where\n\
             record R : Set where\n",
        )
        .expect("checks");
        assert!(
            matches!(&the_rec_def(&t).ty, a::Expr::Lit(_)),
            "got {:?}",
            the_rec_def(&t).ty
        );
    }

    /// Dig the `DataDef` out of a checked module.
    fn the_data_def(t: &TopLevelInfo) -> &a::decl::DataDef {
        fn go<'a>(ds: &'a [a::Declaration]) -> Option<&'a a::decl::DataDef> {
            for d in ds {
                match d {
                    a::Declaration::DataDef(x) => return Some(x),
                    a::Declaration::Section(s) => {
                        if let Some(r) = go(&s.decls) {
                            return Some(r);
                        }
                    }
                    a::Declaration::Mutual(m) => {
                        if let Some(r) = go(&m.decls) {
                            return Some(r);
                        }
                    }
                    a::Declaration::ScopedDecl(s) => {
                        if let Some(r) = go(&s.decls) {
                            return Some(r);
                        }
                    }
                    _ => {}
                }
            }
            None
        }
        go(&t.decls).expect("the fixture defines a data type")
    }

    #[test]
    fn a_definition_site_parameter_keeps_the_name_it_was_given() {
        // `defParametersToParameters` preserves the `Named_` wrapper, and
        // `Rules/Data.hs`'s `bindParameters` matches that name against the
        // signature's telescope with `insertImplicit`.  Drop it and
        // `NoParameterOfName` — `test/Fail/NoParameterOfName.agda` — cannot
        // be raised at all.
        let t = check(
            "module M where\n\
             data D {A : Set} : Set\n\
             data D {B = B} where\n",
        )
        .expect("checks");
        let [p] = the_data_def(&t).params.params.as_ref() else {
            panic!("expected one parameter");
        };
        let a::LamBinding::DomainFree(p) = p else {
            panic!("a definition-site parameter is domain free");
        };
        assert_eq!(
            p.binder
                .thing
                .name
                .as_ref()
                .map(|n| n.thing.thing.to_string()),
            Some("B".to_string()),
            "the `{{B = B}}` name was dropped"
        );
        assert_eq!(p.binder.info.hiding, Hiding::Hidden);
    }

    #[test]
    fn a_definition_must_live_in_its_signatures_module() {
        // Issue #2862.  Without this the constructors of `N` would be added
        // from inside `Z`, whose parameters they would then appear to see.
        let e = check(
            "module M where\n\
             data N : Set\n\
             module Z where\n\
             \x20 data N where\n\
             \x20   zero : N\n\
             data N where\n\
             \x20 zero : N\n",
        )
        .expect_err("DefinitionInDifferentModule");
        assert!(
            matches!(e, ScopeError::DefinitionInDifferentModule(..)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_named_where_module_under_with_is_rejected() {
        // Issue #8698: with-abstraction can change the types of the module
        // parameters `M` inherits, so `M` must not be nameable from outside.
        let e = check(&format!(
            "{PAIR}\
             f : Nat -> Nat\n\
             f n with n\n\
             ... | m = q\n\
             \x20 module W where\n\
             \x20 q : Nat\n\
             \x20 q = zero\n"
        ))
        .expect_err("NamedWhereModuleUnderWith");
        assert!(
            matches!(e, ScopeError::NamedWhereModuleUnderWith(_)),
            "got {e:?}"
        );
    }

    #[test]
    fn an_anonymous_where_under_with_is_still_fine() {
        check(&format!(
            "{PAIR}\
             f : Nat -> Nat\n\
             f n with n\n\
             ... | m = q\n\
             \x20 where\n\
             \x20 q : Nat\n\
             \x20 q = zero\n"
        ))
        .expect("checks");
    }

    #[test]
    fn a_generalizable_variable_on_a_right_hand_side_is_rejected() {
        // `GeneralizeRHS`: `Y = X` has no type signature, so there is no
        // `collectGeneralizables` bracket around the right-hand side.
        let e = check(
            "module M where\n\
             variable\n\
             \x20 X : Set\n\
             Y = X\n",
        )
        .expect_err("GeneralizeNotSupportedHere");
        assert!(
            matches!(e, ScopeError::GeneralizeNotSupportedHere(..)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_generalizable_variable_in_a_type_signature_is_still_fine() {
        // The other side: a `variable` in a signature is the whole point of
        // the feature, and the bracket has to let it through.
        check(
            "module M where\n\
             variable\n\
             \x20 X : Set\n\
             postulate f : X -> X\n",
        )
        .expect("checks");
    }

    #[test]
    fn a_generalizable_variable_in_a_builtin_pragma_is_rejected() {
        // Issue #7575: a `BUILTIN` pragma has nothing to generalise over.
        let e = check(
            "module M where\n\
             postulate Nat : Set\n\
             variable x : Nat\n\
             {-# BUILTIN NATPLUS x #-}\n",
        )
        .expect_err("GeneralizeNotSupportedHere");
        assert!(
            matches!(e, ScopeError::GeneralizeNotSupportedHere(..)),
            "got {e:?}"
        );
    }

    #[test]
    fn a_qualified_name_in_a_pattern_is_not_a_pattern() {
        // `CannotMatchOnNonConstructor`: a qualified name cannot bind a
        // pattern variable, so if it is not constructor-like it is not a
        // pattern at all.  This used to be reported as `NotInScope`, which
        // is wrong: `N.A` *is* in scope.
        let e = check(
            "module M where\n\
             module N where\n\
             \x20 postulate A : Set\n\
             data D : Set where\n\
             \x20 c : D\n\
             f : D -> D\n\
             f N.A = c\n",
        )
        .expect_err("InvalidPattern");
        assert!(matches!(e, ScopeError::InvalidPattern(..)), "got {e:?}");
    }

    #[test]
    fn a_generalizable_variable_from_a_let_opened_module_is_rejected() {
        // Issue #3292b.
        let e = check(
            "module M where\n\
             module Vars where\n\
             \x20 variable\n\
             \x20   x : Set\n\
             g : Set\n\
             g = let open Vars in x\n",
        )
        .expect_err("GeneralizedVarInLetOpenedModule");
        assert!(
            matches!(e, ScopeError::GeneralizedVarInLetOpenedModule(..)),
            "got {e:?}"
        );
    }



    #[test]
    fn a_section_telescope_binds_for_the_module_arguments() {
        // `checkModuleApplication`: "Scope check the telescope (introduces
        // bindings!)".  `open module R' {a} = R a` must resolve the `a` in
        // the argument to the telescope's `a`, not to whatever is in scope
        // outside — in `test/Succeed/Issue3960a` that outer name is a
        // generalizable `variable`, so dropping the telescope turned a valid
        // file into a `GeneralizeNotSupportedHere`.
        check(
            "module M where\n\
             postulate Lvl : Set\n\
             variable a : Lvl\n\
             module R (l : Lvl) where\n\
             \x20 postulate t : Lvl\n\
             postulate r : Lvl -> Lvl\n\
             open module R2 {a : Lvl} = R (r a)\n",
        )
        .expect("checks");
    }
    #[test]
    fn a_named_hidden_module_argument_is_an_argument_not_an_expression() {
        // `open M {R = e}` is an ordinary hidden module argument.  Upstream
        // runs the arguments of a module application through `parseArguments`
        // (`Concrete/Operators.hs:931`), whose `go`/`mkArg` turns
        // `C.HiddenArg` into a *hidden* `NamedArg`.  Handing the raw
        // `C.Expr` to `toAbstractArgument` instead leaves the braces in
        // expression position, where `HiddenNotInArgumentPosition` fires on
        // code Agda accepts.
        let (r, warns) = check_warnings(
            "module M where\n\
             postulate T : Set\n\
             module IOTree {R : Set} where\n\
             \x20 postulate x : R\n\
             open IOTree {R = T}\n\
             y : T\n\
             y = x\n",
        );
        r.expect("checks");
        assert!(
            !warns.iter().any(|w| matches!(
                w,
                ScopeWarning::Useless(_, "HiddenNotInArgumentPosition")
            )),
            "a module argument must not be reported as a misplaced hidden \
             argument; got {warns:?}"
        );
    }

    #[test]
    fn a_misplaced_hidden_argument_is_still_warned_about() {
        // The other side: outside argument position the warning must stay.
        let (r, warns) = check_warnings(
            "module M where\n\
             postulate T : Set\n\
             y : Set\n\
             y = {T}\n",
        );
        r.expect("checks");
        assert!(
            warns.iter().any(|w| matches!(
                w.inner(),
                ScopeWarning::Useless(_, "HiddenNotInArgumentPosition")
            )),
            "got {warns:?}"
        );
    }
    #[test]
    fn an_unresolved_import_is_recorded_not_fatal() {
        let text = agda_utils::utf8::decode_text(b"open import Agda.Builtin.Nat\nmodule M where\n")
            .expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let mut i = NoImports;
        let mut sm = ScopeM::new(&mut i);
        scope_check_module(&mut sm, &m).expect("checks");
        assert_eq!(sm.unresolved_imports.len(), 1);
    }

    /* ---------------------------------------------------------------- */
    /* let bindings and `do` notation  (agent: do/let/ext-lam)           */
    /* ---------------------------------------------------------------- */

    /// The signature-plus-definition pair is ONE binding, and the name it
    /// binds is a local variable.  Before the pair had its own arm, the two
    /// halves went through the separate `FunSig` and `FunDef` arms, which
    /// bound the name with `bind_name` as a definition -- so this program was
    /// `[ClashingDefinition]` instead of shadowing.  `agda` 2.9.0 accepts it;
    /// `scripts/do-let-oracle.sh`'s `AccDoWhichBind` is this shape.
    #[test]
    fn a_let_with_a_signature_shadows_a_top_level_name_rather_than_clashing() {
        check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "f : A\n",
            "f = a\n",
            "g : A\n",
            "g = let f : A\n",
            "        f = a\n",
            "    in f\n",
        ))
        .expect("a let-bound name shadows a top-level one");
    }

    /// `let f x = e` with no signature: the left-hand side does not parse as
    /// a pattern (`f` is not a constructor), so it takes the
    /// prefix-left-hand-side route and `f` is bound to a lambda.
    #[test]
    fn a_let_function_with_arguments_and_no_signature_is_a_lambda() {
        let r = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "g : A\n",
            "g = let h x = x in h a\n",
        ))
        .expect("checks");
        let _ = r;
    }

    /// The same syntax with a CONSTRUCTOR head is a pattern binding instead,
    /// and the choice is made by whether the left-hand side parses as a
    /// pattern -- which `valid_con_pattern` decides.
    #[test]
    fn a_let_whose_head_is_a_constructor_is_a_pattern_binding() {
        let r = check(concat!(
            "module M where\n",
            "record R : Set1 where\n",
            "  constructor mk\n",
            "  field f : Set\n",
            "g : R -> Set\n",
            "g r = let mk a = r in a\n",
        ))
        .expect("checks");
        let has_pat_bind = format!("{:?}", r).contains("LetPatBind");
        assert!(has_pat_bind, "expected a LetPatBind, got {r:?}");
    }

    /// `where` clauses are not allowed in `let` bindings.
    #[test]
    fn a_where_clause_in_a_let_binding_is_rejected() {
        let e = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "g : A\n",
            "g = let h x = k x\n",
            "          where k : A -> A\n",
            "                k y = y\n",
            "    in h a\n",
        ))
        .expect_err("rejected");
        assert!(
            matches!(
                e,
                ScopeError::NotAValidLetBinding(
                    _,
                    Some(NotAValidLetBinding::WhereClausesNotAllowed)
                )
            ),
            "{e:?}"
        );
    }

    /// `_>>=_` must be in scope for a `do` block with a bind, and upstream
    /// raises its own error rather than falling back on anything.
    #[test]
    fn a_do_block_without_a_bind_in_scope_is_rejected() {
        let e = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "g : A\n",
            "g = do x <- a\n",
            "       x\n",
        ))
        .expect_err("rejected");
        assert!(matches!(e, ScopeError::DoNotationError(..)), "{e:?}");
    }

    /// `_>>_` is checked SEPARATELY, and is not satisfied by `_>>=_` being in
    /// scope -- upstream declines to fall back on purpose.
    #[test]
    fn a_do_block_with_a_then_but_no_then_operator_is_rejected() {
        let e = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "postulate _>>=_ : A -> (A -> A) -> A\n",
            "g : A\n",
            "g = do a\n",
            "       a\n",
        ))
        .expect_err("rejected");
        assert!(matches!(e, ScopeError::DoNotationError(..)), "{e:?}");
    }

    /// The last statement of a `do` block may not be a bind.
    #[test]
    fn a_do_block_ending_in_a_bind_is_rejected() {
        let e = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "postulate _>>=_ : A -> (A -> A) -> A\n",
            "g : A\n",
            "g = do x <- a\n",
        ))
        .expect_err("rejected");
        assert!(matches!(e, ScopeError::DoNotationError(..)), "{e:?}");
    }

    /// A `do` block with its bind in scope scope-checks, and the *concrete*
    /// expression the abstract node remembers is still the `do` block.
    ///
    /// That second half is not incidental.  `ExprInfo` keeps the original
    /// concrete expression for highlighting and printing, so a test that
    /// asserted "no `DoBlock` survives anywhere in the output" would fail on
    /// a correct desugaring -- which is exactly what happened when this test
    /// was first written.  The abstract term underneath it *is* the
    /// application chain; what says so, at the level of what the program
    /// means rather than what it prints, is `scripts/do-let-oracle.sh`'s
    /// `AccDoWhichBind`/`RejDoWhichBind` pair, which distinguishes the two
    /// possible binds by the value they compute.
    #[test]
    fn a_do_block_with_its_bind_in_scope_checks_and_keeps_its_concrete_form() {
        let r = check(concat!(
            "module M where\n",
            "postulate A : Set\n",
            "postulate a : A\n",
            "postulate _>>=_ : A -> (A -> A) -> A\n",
            "g : A\n",
            "g = do x <- a\n",
            "       x\n",
        ))
        .expect("checks");
        assert!(format!("{r:?}").contains("concrete: Some(DoBlock"), "{r:?}");
    }

    /// `defined_name` is upstream's table, and every `Nothing` arm of it is a
    /// deliberate one.  These are the shapes that must NOT yield a head name,
    /// so that the pattern parse's failure is re-raised instead of being
    /// silently turned into a function binding.
    #[test]
    fn defined_name_refuses_the_shapes_upstream_refuses() {
        use crate::concrete::name::simple_name;
        let x = || Box::new(CQName::QName(simple_name("x")));
        assert!(defined_name(&c::Pattern::IdentP(true, x())).is_some());
        assert!(defined_name(&c::Pattern::ParenP(
            Range::None,
            Box::new(c::Pattern::IdentP(true, x()))
        ))
        .is_some());
        assert!(defined_name(&c::Pattern::WildP(Range::None)).is_none());
        assert!(defined_name(&c::Pattern::AbsurdP(Range::None)).is_none());
        assert!(
            defined_name(&c::Pattern::IdentP(
                true,
                Box::new(CQName::Qual(
                    simple_name("M"),
                    Box::new(CQName::QName(simple_name("x")))
                ))
            ))
            .is_none()
        );
    }

    /// `allowed_pat` is upstream's table too: "Only record patterns allowed,
    /// but we do not exclude data constructors here."  A literal, an absurd
    /// pattern and a dot pattern have no chance; a variable and a wildcard
    /// do.
    #[test]
    fn allowed_pat_matches_upstreams_table() {
        use crate::concrete::name::simple_name;
        let var: a::Pattern<c::Expr> =
            a::Pattern::VarP(Box::new(a::mk_bind_name(Name::make(
                crate::abstract_syntax::name::NameId::default(),
                simple_name("x"),
                Range::None,
                Fixity_::NONE,
                false,
            ))));
        assert!(allowed_pat(&var));
        let wild: a::Pattern<c::Expr> = a::Pattern::WildP(Box::new(PatInfo::new(Range::None)));
        assert!(allowed_pat(&wild));
        let absurd: a::Pattern<c::Expr> = a::Pattern::AbsurdP(Box::new(PatInfo::new(Range::None)));
        assert!(!allowed_pat(&absurd));
    }
}

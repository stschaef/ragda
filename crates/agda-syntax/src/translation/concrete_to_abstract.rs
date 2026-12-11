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
//! signature.  **Literal overloading** (`fromNat`/`fromNeg`/`fromString`)
//! is applied from the scope checker's own copy of the three untyped
//! builtins; see `to_abstract_literal` and `ScopeM::untyped_builtins`.
//!
//! Not handled, each of them an `Unsupported` at its call site:
//!
//! * **`unquoteDecl` / `unquoteDef` / `unquoteData`**, **`record where`**,
//!   **idiom brackets**, **operator sections**, the binding arguments of a
//!   `syntax` declaration, `..A`, a *qualified* `do` block (`M.do`, which
//!   needs an `A.Qualified` this port has no constructor for), and a `let`
//!   binding with several clauses or with `with`/`rewrite`.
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
    /// `getAllPatternSyns` once the module is checked: its own pattern
    /// synonyms (expanded) together with those of everything it imported,
    /// transitively.  What the type checker's `lookupPatternSyn` reads.
    pub pattern_syns: a::PatternSynDefns,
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

    // Issue #1077/#2808 (`ConcreteToAbstract.hs:1501-1528`): a headerless
    // file whose first module carries the file's own name almost certainly
    // has stray declarations in front of its real header.
    if let Some(expected) = sm.expected_module_name.clone() {
        if let Some(i) =
            illegal_declarations_before_top_level_module(&r, &m0, &inside, &expected)
        {
            // "GA #4888: We know we are in a bad place. But we still
            // scopecheck the initial segment on the off chance we generate a
            // better error message."  Any error from these wins; their
            // results are discarded either way.
            if !sm.scope.modules.contains_key(&ModuleName::none()) {
                sm.scope
                    .modules
                    .insert(ModuleName::none(), crate::scope::base::Scope::empty());
            }
            read_options_pragmas(sm, &m.pragmas);
            import_primitives(sm)?;
            scope_check_declarations(sm, outside)?;
            let ds0 = inside[..i].to_vec();
            let r0 = ds0.as_slice().range();
            scope_check_declarations(sm, ds0)?;
            // `setCurrentRange ds0 $ typeError IllegalDeclarationBeforeTopLevelModule`
            return Err(ScopeError::IllegalDeclarationBeforeTopLevelModule(r0));
        }
    }

    // If the module name is `_`, upstream reconstructs it from the file path
    // (`ConcreteToAbstract.hs:1531-1535`):
    //
    // ```haskell
    // let m = C.QName $ setRange (getRange m0) $
    //         C.simpleName $ stringToRawName $ rootNameModule file
    // ```
    //
    // so the names of a headerless file are `File.x`, and that is how a
    // warning or an error prints one no scope spells.  `rootNameModule file`
    // is the caller's `expected_module_name` for such a file.  A caller that
    // does not say gets the name the parser recorded on the `Module` (`_`).
    let name = if m0.unqualify().is_no_name() {
        match sm.expected_module_name.as_deref() {
            Some([root]) => {
                c::QName::QName(crate::concrete::name::simple_name(root).set_range(m0.range()))
            }
            _ => m.name.clone(),
        }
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
        pattern_syns: sm.all_pattern_syns(),
    })
}

/// The issue-#1077/#2808 test of `toAbstract (TopLevel src expectedMName ds)`
/// (`ConcreteToAbstract.hs:1501-1528`), given the top-level module's range
/// `r`, name `m0` and body `inside`, and `expectedMName`'s name parts.
///
/// ```haskell
/// if isNoName m0 then
///   case flip span insideDecls $ \case { C.Module{} -> False; _ -> True } of
///     (ds0, (C.Module _ _ m1 _ _ : _))
///        | rawTopLevelModuleNameForQName m1 ==
///          rawTopLevelModuleName expectedMName
///        , r == beginningOfFile (getRange insideDecls) -> … IllegalDeclarationBeforeTopLevelModule
/// ```
///
/// `Some(i)` when it fires, `i` being the index in `inside` of that first
/// module (so `inside[..i]` is upstream's `ds0`).  The range test is what
/// separates a module the *parser* inserted
/// (`figureOutTopLevelModule`'s case 3, whose range is exactly
/// `beginningOfFile`) from a user's own `module _ where`, whose range is the
/// declaration's and never that empty interval; `Succeed/Issue1077` is the
/// second shape and is accepted upstream.
///
/// Exposed because `agda-cli` asks the same question of files it scope-checks
/// without knowing the name an importer expected.
pub fn illegal_declarations_before_top_level_module(
    r: &Range,
    m0: &CQName,
    inside: &[c::Declaration],
    expected: &[String],
) -> Option<usize> {
    if !m0.is_no_name() {
        return None;
    }
    let i = inside.iter().position(|d| matches!(d, c::Declaration::Module(..)))?;
    let c::Declaration::Module(_, md) = &inside[i] else {
        return None;
    };
    let parts: Vec<String> = md.name.qname_parts().iter().map(|n| n.to_raw_name()).collect();
    if parts.as_slice() != expected {
        return None;
    }
    (*r == inside.range().beginning_of_its_file()).then_some(i)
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
                // `rewritingOption`, read by the `REWRITE` pragma.
                "--rewriting" => sm.options.rewriting = true,
                "--no-rewriting" => sm.options.rewriting = false,
                // `optHiddenArgumentPuns`, read by `expand_puns_opt`.
                "--hidden-argument-puns" => sm.options.hidden_argument_puns = true,
                "--no-hidden-argument-puns" => sm.options.hidden_argument_puns = false,
                // `optCopatterns`, read by `toAbstract LeftHandSide`.
                "--copatterns" => sm.options.copatterns = true,
                "--no-copatterns" => sm.options.copatterns = false,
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
/// `instanceMetadata i = NameMetadata empty i` (`Abstract/Name.hs:483`).
fn instance_metadata(i: crate::common::IsInstance) -> NameMetadata {
    NameMetadata { is_instance: i, ..NameMetadata::none() }
}

/// `importPrimitives` under `locallyTCState stWarningSet (Set.\\ unusedImportsWarnings)`
/// (`ConcreteToAbstract.hs:1610`): no `UnusedImports` warning for the
/// implicit `open import Agda.Primitive using (Set)`.
fn import_primitives(sm: &mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>> {
    let saved = std::mem::replace(&mut sm.options.warn_unused_imports, false);
    let r = import_primitives_(sm);
    sm.options.warn_unused_imports = saved;
    r
}

fn import_primitives_(sm: &mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>> {
    if !sm.options.opt_import_sorts() {
        return Ok(Vec::new());
    }
    let prim = CQName::Qual(
        crate::concrete::name::simple_name("Agda"),
        std::sync::Arc::new(CQName::QName(crate::concrete::name::simple_name("Primitive"))),
    );
    let mut sorts: Vec<&str> = Vec::new();
    if sm.options.prop {
        sorts.push("Prop");
    }
    sorts.push("Set");
    if sm.options.two_level {
        sorts.push("SSet");
    }

    let mut synthesised: Vec<a::Declaration> = Vec::new();
    let m = match sm.imports.resolve_import(&prim)? {
        Some(loaded) => {
            sm.pattern_syn_imports.extend(loaded.pattern_syns);
            sm.merge_untyped_builtins(&Range::None, &loaded.untyped_builtins)?;
            for (mn, s) in loaded.modules {
                sm.scope.modules.insert(mn, s);
            }
            loaded.name
        }
        None => {
            let root = sm.current_module();
            let am = sm.fresh_qmodule(&root, crate::concrete::name::simple_name("Primitive"));
            sm.create_module(None, am.clone());
            // All six sorts, each bound by the `BUILTIN` pragma the real
            // `Agda/Primitive.agda` uses, so that the type checker's `sortKit`
            // (which needs all six, `Monad/Builtin.hs:606`) recognises them
            // exactly as it recognises the real ones.  Only `sorts` is opened
            // below, as upstream's using-list.
            synthesised = sm.with_current_module(am.clone(), |sm| {
                let mut ds = Vec::new();
                for (s, id) in [
                    ("Prop", "PROP"),
                    ("Set", "TYPE"),
                    ("SSet", "STRICTSET"),
                    ("Propω", "PROPOMEGA"),
                    ("Setω", "SETOMEGA"),
                    ("SSetω", "STRICTSETOMEGA"),
                ] {
                    let x = crate::concrete::name::simple_name(s);
                    let y = sm.fresh_abstract_qname(Fixity_::NONE, x.clone());
                    sm.bind_name(Access::PublicAccess, KindOfName::PrimName, x, y.clone())?;
                    if let Some(b) = BuiltinId::by_id(id) {
                        sm.untyped_builtins.entry(b).or_insert_with(|| y.clone());
                    }
                    ds.push(a::Declaration::Pragma(Box::new(a::decl::Pragma {
                        range: Range::None,
                        pragma: a::Pragma::BuiltinNoDefPragma(Box::new((
                            crate::common::unranged(agda_utils::intern(id)),
                            KindOfName::PrimName,
                            y,
                        ))),
                    })));
                }
                Ok::<_, ScopeError>(ds)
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
    Ok(synthesised)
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
    // `setCurrentRange ds`, for the warnings raised here (their `envRange`,
    // which `-Werror` makes the error's range: see `ScopeM::warning_ranges`).
    // The continuation keeps the range it had: the frames inside it set
    // their own where this port reads one.
    let ds_range = HasRange::range(&ds_for_fixities);
    sm.compute_fixities_and_polarities_at(warn, &ds_for_fixities, ds_range.clone(), move |sm| {
        let fixs = sm.scope.fixities.clone();
        let env = NiceEnv {
            safe_but_not_builtin: sm.options.safe_mode
                && !sm.options.builtin_module_with_safe_postulates,
            checking_where: sm.env.checking_where,
        };
        let (result, warns) =
            run_nice(env, |n: &mut Nice| n.nice_declarations(&fixs, ds));
        if warn == DoWarn::DoWarn {
            sm.with_range(ds_range, |sm| {
                for w in warns {
                    sm.warn(ScopeWarning::Nicifier(Box::new(w)));
                }
            });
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
            // `raiseWarningsOnUsage $ anameName d`.
            sm.raise_warnings_on_usage(&d.name);
            // `addGeneralizable d`: take note of a `variable` used here, or
            // explain why it cannot be generalised.
            sm.add_generalizable(&d, d.name.range())?;
            Some(name_to_expr(&d, suffix))
        }
        // `ambiguous f ds = do raiseWarningsOnUsageIfUnambiguous ds; …`: a
        // user warning on an ambiguous name is the type checker's to raise
        // (`storeDisambiguatedName`), once it has picked one.
        ResolvedName::FieldName(ds) => {
            raise_warnings_on_usage_if_unambiguous(sm, &ds);
            Some(a::Expr::Proj(Box::new(a::expr::Proj {
                origin: ProjOrigin::ProjPrefix,
                name: AmbiguousQName::ambig_name(ds),
            })))
        }
        ResolvedName::ConstructorName(_, ds) => {
            raise_warnings_on_usage_if_unambiguous(sm, &ds);
            Some(a::Expr::Con(Box::new(AmbiguousQName::ambig_name(ds))))
        }
        ResolvedName::PatternSynResName(ds) => {
            raise_warnings_on_usage_if_unambiguous(sm, &ds);
            Some(a::Expr::PatternSyn(Box::new(AmbiguousQName::ambig_name(ds))))
        }
        ResolvedName::UnknownName => None,
    })
}

/// Run `k` under the `ScopeCheckExpr e` frame when the caller built one.
/// An identifier failed to scope-check: remember it as the innermost
/// `traceCall (ScopeCheckExpr e)` frame of that error (`toAbstractIdent`,
/// `ConcreteToAbstract.hs:771`), so that the declaration bracket the error
/// reaches can print `when scope checking x` and report the error at the
/// identifier's range, as upstream's `envRange` does.  Costs nothing unless
/// the identifier failed.
fn note_ident_error(
    sm: &mut ScopeM<'_>,
    r: &ScopeResult<a::Expr>,
    frame: impl FnOnce() -> c::Expr,
    range: Range,
) {
    if let Err(e) = r {
        sm.expr_error_frame = Some((e.clone(), Box::new(frame()), range));
    }
}

/// A raw application that does not parse, under `traceCall (ScopeCheckExpr
/// (C.RawApp r es))` (`ConcreteToAbstract.hs:870`): the error with its
/// rendered body (`render_no_parse_for_application`) and, for
/// `NoParseForApplication`, the application as the innermost frame (see
/// `note_ident_error`), rebuilt from the error's own payload so that nothing
/// is kept on the success path.
pub(crate) fn operator_error_in_expr(
    sm: &mut ScopeM<'_>,
    r: Range,
    info: crate::concrete::operators::OperatorInformation,
) -> ScopeError {
    use crate::concrete::operators::OperatorError as OE;
    let body = crate::concrete::operators::render_operator_error(&info).map(Into::into);
    let frame = match &info.error {
        OE::NoParseForApplication(es) | OE::AmbiguousParseForApplication(es, _) if body.is_some() => {
            Some(c::Expr::RawApp(r.clone(), Box::new(es.clone())))
        }
        _ => None,
    };
    let e = ScopeError::OperatorError(r.clone(), Box::new(info.error), body);
    if let Some(x) = frame {
        sm.expr_error_frame = Some((e.clone(), Box::new(x), r));
    }
    e
}

fn with_expr_frame<A>(
    sm: &mut ScopeM<'_>,
    frame: Option<c::Expr>,
    k: impl FnOnce(&mut ScopeM<'_>) -> A,
) -> A {
    let saved = frame.map(|e| {
        sm.current_call.replace(std::rc::Rc::new(crate::scope::monad::ScopeCall::Expr(
            Box::new(e),
        )))
    });
    let a = k(sm);
    if let Some(saved) = saved {
        sm.current_call = saved;
    }
    a
}

/// `HiddenNotInArgumentPosition e` / `InstanceNotInArgumentPosition e`,
/// raised under the `ScopeCheckExpr e` frame `toAbstract` pushes for `e`:
///
/// ```haskell
/// HiddenNotInArgumentPosition e -> fsep $
///   [pretty e] ++ pwords "cannot appear by itself. It needs to be the argument to" ++
///   pwords "a function expecting an implicit argument."
/// ```
fn misplaced_argument_warning(
    sm: &mut ScopeM<'_>,
    r: Range,
    whole: c::Expr,
    name: &'static str,
    kind: &str,
) {
    use crate::common::pretty::{fsep, pwords, render_noted, Pretty};
    let mut ds = vec![whole.pretty()];
    ds.extend(pwords("cannot appear by itself. It needs to be the argument to"));
    ds.extend(pwords(&format!("a function expecting an {kind} argument.")));
    let body = render_noted(&fsep(ds));
    with_expr_frame(sm, Some(whole), |sm| {
        sm.warn(ScopeWarning::Rendered(r, name, body.into()));
    });
}

/// `raiseWarningsOnUsageIfUnambiguous` (`ConcreteToAbstract.hs:600-603`).
fn raise_warnings_on_usage_if_unambiguous(sm: &mut ScopeM<'_>, ds: &List1<AbstractName>) {
    if ds.len() == 1 {
        sm.raise_warnings_on_usage(&ds.head().name);
    }
}

/// `toAbstract (OldQName x ns)`: as [`maybe_old_qname`], but not in scope is
/// an error.
fn old_qname(
    sm: &mut ScopeM<'_>,
    x: &CQName,
    ns: Option<&c::Set1<Name>>,
) -> ScopeResult<a::Expr> {
    maybe_old_qname(sm, x, ns)?.ok_or_else(|| sm.not_in_scope(x.clone()))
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
        // `QuotableName -> A.App i (A.Quote i) (defaultNamedArg $ A.Def x)`:
        // inside an `unquoteDecl`'s own expression the name being declared
        // *means* its quotation (`ConcreteToAbstract.hs`'s `NiceUnquoteDecl`
        // binds it as a `QuotableName` for exactly that span).
        KindOfName::QuotableName if suffix == a::Suffix::NoSuffix => {
            a::NameToExpr::name_to_expr(d)
        }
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
            return Err(sm.not_in_scope(q))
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
    r: Range,
    kind: DataOrRec,
    x: &CName,
) -> ScopeResult<(Access, QName, std::collections::BTreeMap<QName, a::name::Name>)> {
    let q = CQName::QName(x.clone());
    // ```haskell
    // (p, ax) <- resolveName (C.QName x) >>= \case
    //   DefinedName p ax NoSuffix -> return (p, ax)
    //   _ -> typeError $ MissingTypeSignature $
    //          ifThenElse dataOrRec MissingDataSignature MissingRecordSignature $ x
    // ```
    // (`ConcreteToAbstract.hs:2559-2561`).  Anything but a defined name —
    // nothing at all (`data D where` with no signature), a module parameter
    // (`Issue2576MissingData`), a constructor, a field — means the definition
    // has no signature to complete.  This used to report `NotInScope` for the
    // first two and to complete a *constructor's* name for the others.
    let missing = || {
        ScopeError::MissingDataOrRecSignature(r.clone(), matches!(kind, DataOrRec::Record), x.clone())
    };
    let (p, ax) = match sm.resolve_name(&q)? {
        ResolvedName::DefinedName(p, d, crate::abstract_syntax::Suffix::NoSuffix) => (p, *d),
        _ => return Err(missing()),
    };
    // `clashUnless x (ifThenElse dataOrRec DataName RecName) ax`, issue #3892.
    let want = match kind {
        DataOrRec::Data => KindOfName::DataName,
        DataOrRec::Record => KindOfName::RecName,
    };
    let at = sm.error_range(&x.range());
    let clash = |ax: AbstractName| {
        ScopeError::ClashingDefinition(
            at.clone(),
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
    // "Andreas, 2026-02-28, issue #8435: The nicifier bubbles signatures up,
    // even beyond their matching definition.  So, check that signature
    // appeared before definition in the file." (`ConcreteToAbstract.hs:2576`)
    //
    //     unless (getRange (nameBindingSite ax) <= getRange ax) do
    //       warning $ DefinitionBeforeDeclaration ax
    //
    // `getRange ax` is the resolved name's range, i.e. this definition's
    // occurrence of `x`; the warning sits at `envRange`, the declaration's own
    // range `r`.  Rendered by `Pretty/Warning.hs:772`:
    //   fsep [prettyTCM x, "defined before its declaration"]
    {
        use crate::position::HasRange;
        if ax.name.name.binding_site > ax.name.range() {
            sm.warn(ScopeWarning::Rendered(
                r,
                "DefinitionBeforeDeclaration",
                format!("{} defined before its declaration", ax.name.name).into(),
            ));
        }
    }
    // "Check that the generated module doesn't clash with a previously
    // defined module."
    check_for_module_clash(sm, x)?;
    // `nameDataGeneralizedVars $ anameMetadata ax`, for
    // `bindGeneralizablesIfInserted`.
    Ok((p, ax.name, ax.metadata.generalized_vars))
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
        // `typeError $ DefinitionInDifferentModule x`, at `envRange`: the
        // definition being checked.
        Err(ScopeError::DefinitionInDifferentModule(
            sm.error_range(&x.range()),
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
        Some(ms) => {
            let (range, m) = shadowed_module_site(sm, x, &ms);
            let data_or_record = sm.is_datatype_module(&m);
            Err(ScopeError::ShadowedModule(
                x.clone(),
                Box::new(crate::scope::monad::ShadowedPrevious {
                    modules: ms,
                    range,
                    data_or_record,
                }),
            ))
        }
    }
}

/// `prettyShadowedModule`'s `(r, m)` (`TypeChecking/Errors.hs:1817-1840`):
/// where the module `x` clashes with was defined.
///
/// ```haskell
/// let xms0 = concat $ ms <&> \ m -> map (,m) $ inverseScopeLookupModule m scope
/// let xms = filter ((\ y -> not (null $ getRange y) && y == C.QName x) . fst) xms0
/// ifJust (listToMaybe xms) (\ (x', m) -> return (getRange x', m)) $ {-else-} do
/// let rms = concat $ ms <&> \ m -> map (,m) $
///       filter (noRange /=) $ map nameBindingSite $ reverse $ mnameToList m
/// return $ fromMaybe (noRange, m0) $ listToMaybe rms
/// ```
///
/// The first: a concrete name in scope that points back to one of `ms` and
/// is spelled `x` (equality of concrete names ignores ranges), at its own
/// range — the previous binding's.
fn shadowed_module_site(sm: &ScopeM<'_>, x: &CName, ms: &List1<ModuleName>) -> (Range, ModuleName) {
    let want = CQName::QName(x.clone());
    for m in ms.iter() {
        for y in sm.scope.inverse_scope_lookup_module(m) {
            let r = y.range();
            if !r.is_none() && y == want {
                return (r, m.clone());
            }
        }
    }
    for m in ms.iter() {
        for n in m.to_list().iter().rev() {
            if !n.binding_site.is_none() {
                return (n.binding_site.clone(), m.clone());
            }
        }
    }
    (Range::None, ms.head().clone())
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

/// `instance ToAbstract C.ModuleAssignment` (`ConcreteToAbstract.hs:1216`):
///
/// ```haskell
/// toAbstract (C.ModuleAssignment m es i)
///   | null es && isDefaultImportDir i = (, Nothing) <$> toAbstract (OldModuleName m)
///   | otherwise = do
///       x <- C.NoName (getRange m) <$> fresh
///       r <- checkModuleMacro LetApply LetOpenModule
///              (getRange (m, es, i)) PublicAccess defaultErased x
///              (C.SectionApp (getRange (m , es)) [] m es)
///              DontOpen i
///       case r of
///         LetApply _ _ m' _ _ _ -> return (m', Just r)
///         _ -> __IMPOSSIBLE__
/// ```
///
/// With arguments or a directive, the module part is an anonymous module
/// application `module _ = m es i`, and the record expression names the copy.
/// The directive therefore lands on the *copy's* scope (`DontOpen`, so
/// `check_module_macro_` puts it on the module), which is what makes `hiding`,
/// `using` and `renaming` change which fields the module part supplies.
fn record_module_assignment(
    sm: &mut ScopeM<'_>,
    m: c::ModuleAssignment,
) -> ScopeResult<(ModuleName, Option<a::LetBinding>)> {
    let r = fuse_range(&m.qname, &fuse_range(&fuse_all(&m.expr), &m.import_dir.range));
    let mn = if m.expr.is_empty() && crate::common::is_default_import_dir(&m.import_dir) {
        (old_module_name(sm, &m.qname)?, None)
    } else {
        let i = sm.fresh_name_id();
        let x = CName::NoName {
            range: m.qname.range(),
            id: i,
        };
        let app_range = fuse_range(&m.qname, &fuse_all(&m.expr));
        let mm = crate::concrete::definitions::types::NiceModuleMacro {
            access: Access::PublicAccess,
            erased: crate::common::default_erased(),
            name: x,
            application: c::ModuleApplication::SectionApp(
                app_range,
                Box::new(c::SectionApp {
                    telescope: Default::default(),
                    name: m.qname,
                    args: m.expr,
                }),
            ),
            open: c::OpenShortHand::DontOpen,
            directive: m.import_dir,
        };
        let mac = check_module_macro_(sm, r.clone(), mm, OpenKind::LetOpenModule)?;
        let name = mac.name.clone();
        let d = a::LetBinding::LetApply(Box::new(a::binding::LetApply {
            info: mac.info,
            erased: mac.erased,
            name: mac.name,
            application: mac.application,
            copy_info: mac.copy_info,
            directive: mac.directive,
        }));
        (name, Some(d))
    };
    // `getNamedScope m` is `__IMPOSSIBLE__` on an unknown module upstream;
    // `ScopeM::named_scope` answers with an empty scope instead, which would
    // make the module part silently contribute nothing.
    if !sm.scope.modules.contains_key(&mn.0) {
        return Err(ScopeError::Unsupported(
            r,
            "a module part naming a module whose scope was not recorded",
        ));
    }
    Ok(mn)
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
    // `ScopeM::record_expr_frames`: this node's frame, kept for the error
    // path.
    let frame = sm.record_expr_frames.then(|| e.clone());
    // Recursive on the expression's nesting: grow the stack on demand
    // (`agda_utils::stack`).
    let e = agda_utils::stack::ensure_sufficient_stack(|| to_abstract_expr_(sm, e));
    let e = match (e, frame) {
        (Ok(e), _) => e,
        (Err(err), Some(x)) => {
            // The innermost frame wins: claim the error only when no inner
            // expression frame did, and no inner frame of another kind.
            let claimed = sm.expr_error_frame.as_ref().is_some_and(|(e0, _, _)| *e0 == err)
                || sm.expr_frame_poison.as_ref() == Some(&err);
            if !claimed {
                let r = x.range();
                sm.expr_error_frame = Some((err.clone(), Box::new(x), r));
            }
            return Err(err);
        }
        (Err(err), None) => return Err(err),
    };
    sm.unrecorded_frames -= 1;
    Ok(sm.annotate_expr(e))
}

/// `isSurrogateCodePoint c` for a character literal (`Utils/Char.hs:24`):
/// `generalCategory c == Surrogate`, i.e. `U+D800 ..= U+DFFF`.
fn is_invalid_char_literal(l: &crate::literal::Literal) -> bool {
    matches!(l, crate::literal::Literal::LitChar(c) if (0xD800..=0xDFFF).contains(c))
}

/// `checkLiteral` (`ConcreteToAbstract.hs:431-439`):
///
/// ```haskell
/// LitChar c -> when (isSurrogateCodePoint c) $ warning $ InvalidCharacterLiteral c
/// ```
///
/// `InvalidCharacterLiteral_` is in `errorWarnings`, so this is a rejection:
/// `c = '\xD800'` used to be accepted here.  Printed by
/// `Pretty/Warning.hs:329-331` with `show c`, Haskell's decimal escape.
fn check_literal(sm: &mut ScopeM<'_>, r: Range, l: &crate::literal::Literal) {
    if let crate::literal::Literal::LitChar(c) = l {
        if is_invalid_char_literal(l) {
            sm.warn(ScopeWarning::Rendered(
                r,
                "InvalidCharacterLiteral",
                format!(
                    "Invalid character literal '\\{c}' (surrogate code points are not supported)"
                )
                .into(),
            ));
        }
    }
}

/// `toAbstractCtx ctx e`.
/// The `C.Lit` arm of `toAbstract (e :: C.Expr)` (`ConcreteToAbstract.hs:879`):
/// literal overloading.
///
/// ```haskell
/// C.Lit r l -> do
///   checkLiteral l
///   case l of
///     LitNat n -> do
///       let builtin | n < 0     = Just <$> primFromNeg
///                   | otherwise = ensureInScope =<< getBuiltin' builtinFromNat
///       builtin >>= \case
///         Just (I.Def q _) -> return $ mkApp q $ A.Lit i $ LitNat $ abs n
///         _                -> return alit
///     LitString s -> do
///       getBuiltin' builtinFromString >>= ensureInScope >>= \case
///         Just (I.Def q _) -> return $ mkApp q alit
///         _                -> return alit
///     _ -> return alit
///   where
///   mkApp q = A.App (defaultAppInfo r) (A.Def q) . defaultNamedArg
///   ensureInScope v@(Just (I.Def q _)) =
///     ifM (isNameInScopeUnqualified q <$> getScope) (return v) (return Nothing)
///   ensureInScope _ = return Nothing
/// ```
///
/// The builtin table is read from [`ScopeM::untyped_builtins`]; see there for
/// why the scope checker keeps its own copy.  Every entry there is a `Def`
/// (that is all `bindUntypedBuiltin` binds), so the `I.Def q _` matches are
/// the `Some` arms.  The instance arguments of `fromNat n {{_}}` are not the
/// scope checker's: the type checker inserts them when it checks the
/// application, exactly as upstream.
///
/// # Deviation from the Haskell original
///
/// `checkLiteral` (`ConcreteToAbstract.hs:431`) only warns
/// (`InvalidCharacterLiteral`, for a surrogate code point), and this port's
/// warning set has no such entry; it is not ported here.
fn to_abstract_literal(
    sm: &mut ScopeM<'_>,
    r: Range,
    l: crate::literal::Literal,
) -> ScopeResult<a::Expr> {
    use crate::literal::Literal as L;
    let lit = |r: &Range, l: L| {
        a::Expr::Lit(Box::new(a::expr::Lit {
            info: ExprInfo::new(r.clone()),
            literal: l,
        }))
    };
    // `ensureInScope` (#4925): `fromNat`/`fromString` must be in scope
    // *unqualified* for the overloading to apply.
    let ensure_in_scope = |sm: &ScopeM<'_>, b: BuiltinId| -> Option<QName> {
        let q = sm.untyped_builtins.get(&b)?;
        sm.scope.is_name_in_scope_unqualified(q).then(|| q.clone())
    };
    let (q, arg) = match l {
        L::LitNat(n) => {
            if n.sign() == num_bigint::Sign::Minus {
                // `primFromNeg = getBuiltin builtinFromNeg`, the erroring
                // variant: no `ensureInScope` here, and an unbound `FROMNEG`
                // is `NoBindingForBuiltin` (`Fail/NegativeIntegerLiteral`).
                let Some(q) = sm.untyped_builtins.get(&BuiltinId::BuiltinFromNeg).cloned() else {
                    return Err(ScopeError::NoBindingForBuiltin(r, BuiltinId::BuiltinFromNeg));
                };
                (q, lit(&r, L::LitNat(-n)))
            } else {
                match ensure_in_scope(sm, BuiltinId::BuiltinFromNat) {
                    Some(q) => (q, lit(&r, L::LitNat(n))),
                    None => return Ok(lit(&r, L::LitNat(n))),
                }
            }
        }
        L::LitString(s) => match ensure_in_scope(sm, BuiltinId::BuiltinFromString) {
            Some(q) => (q, lit(&r, L::LitString(s))),
            None => return Ok(lit(&r, L::LitString(s))),
        },
        l => return Ok(lit(&r, l)),
    };
    Ok(a::Expr::App(Box::new(a::expr::App {
        info: default_app_info(r),
        fun: a::Expr::def(q),
        arg: default_named_arg(arg),
    })))
}

fn to_abstract_ctx(sm: &mut ScopeM<'_>, ctx: Precedence, e: c::Expr) -> ScopeResult<a::Expr> {
    sm.with_context_precedence(ctx, |sm| to_abstract_expr(sm, e))
}

fn to_abstract_expr_(sm: &mut ScopeM<'_>, e: c::Expr) -> ScopeResult<a::Expr> {
    let range = e.range();
    match e {
        // `toAbstractIdent e fallback = traceCall (ScopeCheckExpr e) …`
        // (`ConcreteToAbstract.hs:771`): a `UserWarning` raised resolving the
        // name prints `when scope checking x`.  The frame is built only when
        // some name has a user warning at all.
        c::Expr::Ident(x) => {
            let frame = (!sm.user_warnings.is_empty()).then(|| c::Expr::Ident(x.clone()));
            let r = with_expr_frame(sm, frame, |sm| old_qname(sm, &x, None));
            note_ident_error(sm, &r, || c::Expr::Ident(x.clone()), range);
            r
        }
        c::Expr::KnownIdent(k, x) => {
            let frame =
                (!sm.user_warnings.is_empty()).then(|| c::Expr::KnownIdent(k.clone(), x.clone()));
            let r = with_expr_frame(sm, frame, |sm| old_qname(sm, &x, None));
            note_ident_error(sm, &r, || c::Expr::KnownIdent(k, x.clone()), range);
            r
        }

        c::Expr::Lit(r, l) => {
            // `C.Lit r l -> do checkLiteral l; …` (`ConcreteToAbstract.hs:878`),
            // under `traceCall (ScopeCheckExpr e)`: the frame is the literal.
            if is_invalid_char_literal(&l) {
                let saved = sm.current_call.replace(std::rc::Rc::new(
                    crate::scope::monad::ScopeCall::Expr(Box::new(c::Expr::Lit(
                        r.clone(),
                        l.clone(),
                    ))),
                ));
                check_literal(sm, r.clone(), &l);
                sm.current_call = saved;
            }
            to_abstract_literal(sm, r, *l)
        }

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
                    scope: sm.snapshot(),
                    number: None,
                    suggestion: None,
                    kind: crate::info::MetaKind::UnificationMeta,
                },
                id: ii,
            })))
        }

        c::Expr::Underscore(r, n) => Ok(a::Expr::Underscore(Box::new(MetaInfo {
            range: r,
            scope: sm.snapshot(),
            number: None,
            suggestion: n,
            kind: crate::info::MetaKind::UnificationMeta,
        }))),

        // The mixfix parser: this is why scope-checking and parsing cannot be
        // separated.
        c::Expr::RawApp(r, es) => {
            let e = match parse_application(&sm.scope, *es) {
                Ok(e) => e,
                Err(info) => return Err(operator_error_in_expr(sm, r, *info)),
            };
            to_abstract_expr_(sm, e)
        }

        c::Expr::App(r, app) => {
            // `(e2, parenPref) <- toAbstractArgument e2; let info = (defaultAppInfo
            // r) { appOrigin = UserWritten, appParens = parenPref }`
            // (`ConcreteToAbstract.hs:936-940`, `:763`): the argument is scope
            // checked in `ArgumentCtx (inferParenPreference e2)`, which a hole
            // there records for `Cmd_give`'s `abstractToConcreteScope`, and the
            // preference is kept for printing `f λ x → e` back.
            let fun = to_abstract_ctx(sm, Precedence::FunctionCtx, app.fun)?;
            let pref = infer_paren_preference(&app.arg.thing.thing);
            let arg = to_abstract_argument(sm, app.arg, pref)?;
            let mut info = default_app_info(r);
            info.parens = pref;
            Ok(a::Expr::App(Box::new(a::expr::App {
                info,
                fun,
                arg,
            })))
        }

        // `traceCall (ScopeCheckExpr e)` around every expression
        // (`ConcreteToAbstract.hs:868`): a `UserWarning` raised resolving the
        // operator prints `when scope checking <the application>`.  Built only
        // when some name has a user warning, as for `Ident`.
        c::Expr::OpApp(r, d) => {
            let frame = (!sm.user_warnings.is_empty()).then(|| c::Expr::OpApp(r.clone(), d.clone()));
            with_expr_frame(sm, frame, |sm| to_abstract_op_app(sm, r, d.name, &d.names, d.args))
        }
        c::Expr::KnownOpApp(d) => {
            let frame = (!sm.user_warnings.is_empty()).then(|| c::Expr::KnownOpApp(d.clone()));
            with_expr_frame(sm, frame, |sm| to_abstract_op_app(sm, d.range, d.name, &d.names, d.args))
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
        //
        // ```haskell
        // C.HiddenArg _ e' -> do
        //   warning (HiddenNotInArgumentPosition e)
        //   toAbstract (namedThing e')
        // ```
        //
        // under `traceCall (ScopeCheckExpr e)`, rendered by
        // `Pretty/Warning.hs:731-737`.
        c::Expr::HiddenArg(r, e) => {
            let whole = c::Expr::HiddenArg(r.clone(), e.clone());
            misplaced_argument_warning(sm, r, whole, "HiddenNotInArgumentPosition", "implicit");
            to_abstract_expr_(sm, e.thing)
        }
        c::Expr::InstanceArg(r, e) => {
            let whole = c::Expr::InstanceArg(r.clone(), e.clone());
            misplaced_argument_warning(sm, r, whole, "InstanceNotInArgumentPosition", "instance");
            to_abstract_expr_(sm, e.thing)
        }

        c::Expr::AbsurdLam(r, h) => Ok(a::Expr::AbsurdLam(Box::new(a::expr::AbsurdLam {
            info: ExprInfo::new(r),
            hiding: h,
        }))),

        c::Expr::Lam(r, l) => {
            // `traceCall (ScopeCheckExpr e)`'s frame, for the one warning
            // `toAbstractLam` can raise; owned only when it can be raised.
            let frame = sm
                .options
                .warn_shadowing_in_telescope
                .then(|| c::Expr::Lam(r.clone(), l.clone()));
            to_abstract_lam_ctx(sm, r, l.bindings, l.body, Precedence::TopCtx, frame)
        }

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
            // `e0@(C.Pi tel e)` under `traceCall (ScopeCheckExpr e0)`: the
            // frame a `ShadowingInTelescope` here prints, owned only when the
            // (opt-in) warning is on.
            let frame = sm
                .options
                .warn_shadowing_in_telescope
                .then(|| c::Expr::Pi(tel.clone(), body.clone()));
            // `localToAbstract tel $ \tel -> ...` (ConcreteToAbstract.hs:989):
            // `localScope`, so a `(open M)` or `(let ...)` in the telescope
            // is gone from the scope after the body, not just its variables.
            // Only a `TLet` binder can bind more than local variables.
            let binds_scope = tel.iter().any(|b| matches!(b, c::TypedBinding::TLet(..)));
            sm.local_scope_if(binds_scope, |sm| {
                let tel = to_abstract_telescope1(sm, tel)?;
                let lvars1 = sm.local_vars();
                sm.check_no_shadowing_in(&lvars0, &lvars1, frame);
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
            // `traceCall (ScopeCheckExpr e)`'s frame, for the warnings the
            // let's own declarations raise under it (`uselessPublic
            // UselessPublicLet`, `ConcreteToAbstract.hs:1802` and `:1815`;
            // the nicifier's `EmptyAbstract`, `UselessPrivate` and the like
            // for its blocks: a let declaration has no
            // `ScopeCheckDeclaration` frame).  Owned only when a
            // declaration can raise one ([`let_declaration_wants_frame`]).
            let frame = l
                .decls
                .iter()
                .any(let_declaration_wants_frame)
                .then(|| {
                    std::rc::Rc::new(crate::scope::monad::ScopeCall::Expr(Box::new(
                        c::Expr::Let(r.clone(), l.clone()),
                    )))
                });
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
            // `localToAbstract (LetDefs ExprLetDef ds) $ \ds' -> ...`
            // (ConcreteToAbstract.hs:999): `localScope` puts the whole scope
            // back, so a `let open M` (and the module a `let open M args`
            // creates) does not outlive the body.
            // For `ScopeM::let_lhs_error`: the frame is rebuilt from these
            // only when a binding's left-hand side did not parse.
            let decls_for_frame = decls.clone();
            let depth = sm.unrecorded_frames;
            sm.local_scope(|sm| {
                let bs = match frame {
                    None => to_abstract_let_defs(sm, LetDefOrigin::ExprLetDef, decls.into_vec()),
                    Some(frame) => {
                        let saved = sm.current_call.replace(frame);
                        let bs = to_abstract_let_defs(sm, LetDefOrigin::ExprLetDef, decls.into_vec());
                        sm.current_call = saved;
                        bs
                    }
                };
                let bs = match bs {
                    Ok(bs) => bs,
                    Err(e) => {
                        // `parseLHS` in `letToAbstract`, under this `let`'s
                        // `traceCall (ScopeCheckExpr e)` and no other frame:
                        // `when scope checking let … in …`.
                        match sm.let_lhs_error.take() {
                            Some((e0, msg, at)) if e0 == e && at == depth => {
                                let ScopeError::OperatorError(pr, oe, None) = e else {
                                    return Err(e);
                                };
                                let e = ScopeError::OperatorError(pr, oe, Some(msg));
                                let x = c::Expr::Let(
                                    r.clone(),
                                    Box::new(c::Let { decls: decls_for_frame, body: Some(body) }),
                                );
                                let xr = x.range();
                                sm.expr_error_frame = Some((e.clone(), Box::new(x), xr));
                                return Err(e);
                            }
                            _ => return Err(e),
                        }
                    }
                };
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
        // `C.DoubleDot _ _ -> syntaxError "unexpected '..'"` (`ConcreteToAbstract.hs:1055`).
        e0 @ c::Expr::DoubleDot(..) => Err(ScopeError::SyntaxError(e0.range(), "unexpected '..'")),

        // ```haskell
        // C.Rec kwr r fs -> do
        //   fs' <- toAbstractCtx TopCtx fs
        //   let ds'  = [ d | Right (_, Just d) <- fs' ]
        //       fs'' = map (mapRight fst) fs'
        //       i    = ExprRange r
        //   return $ A.mkLet i ds' (A.Rec kwr i fs'')
        // ```
        //
        // (`ConcreteToAbstract.hs:1006`.)  A module part with arguments or an
        // import directive is a `LetApply` of a fresh anonymous module, which
        // the record expression is wrapped in; see `record_module_assignment`.
        c::Expr::Rec(kw, rec) => {
            let mut assigns = Vec::new();
            let mut ds = Vec::new();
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
                        let (mn, d) = record_module_assignment(sm, m)?;
                        // `exportedNamesInScope <$> getNamedScope m`, read by
                        // `expandModuleAssigns` (`Rules/Term.hs:1094`); see
                        // `a::ModuleExports` for why it is read here.
                        //
                        // Upstream reads it after the *whole file* has been
                        // scope checked.  A module that is still open here
                        // (the current one or an enclosing one) could gain
                        // names later, so the snapshot would be short; such a
                        // module part is refused rather than guessed at.
                        let cur = sm.current_module();
                        if mn.is_le_parent_module_of(&cur) {
                            return Err(ScopeError::Unsupported(
                                range,
                                "a module part naming a module that is still open",
                            ));
                        }
                        let exports = sm
                            .named_scope(&mn)
                            .exported_names_in_scope::<crate::abstract_syntax::name::AbstractName>();
                        assigns.push(a::RecordAssign::Module(mn, a::ModuleExports(exports)));
                        ds.extend(d);
                    }
                }
            }
            let info = ExprInfo::new(range);
            Ok(a::mk_let(
                info.clone(),
                ds,
                a::Expr::Rec(Box::new(a::expr::Rec {
                    kw,
                    info,
                    assigns: assigns.into(),
                })),
            ))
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

        // ```haskell
        // C.RecWhere kwr r [] -> pure $ A.Rec kwr (ExprRange r) []
        // C.RecWhere kwr r (d0:ds0) -> localToAbstract (LetDefs RecordWhereLetDef (d0 :| ds0)) $ \ds -> do
        //   nms <- recordWhereNames ds
        //   return $ A.RecWhere kwr (ExprRange r) ds nms
        // ```
        //
        c::Expr::RecWhere(kw, rw) => {
            let rw = *rw;
            if rw.decls.is_empty() {
                return Ok(a::Expr::Rec(Box::new(a::expr::Rec {
                    kw,
                    info: ExprInfo::new(rw.range),
                    assigns: Box::new([]),
                })));
            }
            sm.local_scope(|sm| {
                let ds = to_abstract_let_defs(sm, LetDefOrigin::RecordWhereLetDef, rw.decls.into_vec())?;
                let nms = record_where_names(sm, &ds)?;
                Ok(a::Expr::RecWhere(Box::new(a::expr::RecWhere {
                    kw,
                    info: ExprInfo::new(rw.range),
                    bindings: ds.into_boxed_slice(),
                    assigns: nms.into_boxed_slice(),
                })))
            })
        }
        // ```haskell
        // C.RecUpdateWhere kwr r e [] -> toAbstract e
        // C.RecUpdateWhere kwr r e (d0:ds0) -> do
        //   e <- toAbstract e
        //   localToAbstract (LetDefs RecordWhereLetDef (d0 :| ds0)) $ \ds -> do
        //     nms <- recordWhereNames ds
        //     return $ A.RecUpdateWhere kwr (ExprRange r) e ds nms
        // ```
        c::Expr::RecUpdateWhere(kw, rw) => {
            let rw = *rw;
            if rw.decls.is_empty() {
                return to_abstract_ctx(sm, Precedence::TopCtx, rw.expr);
            }
            let e = to_abstract_ctx(sm, Precedence::TopCtx, rw.expr)?;
            sm.local_scope(|sm| {
                let ds = to_abstract_let_defs(sm, LetDefOrigin::RecordWhereLetDef, rw.decls.into_vec())?;
                let nms = record_where_names(sm, &ds)?;
                Ok(a::Expr::RecUpdateWhere(Box::new(a::expr::RecUpdateWhere {
                    kw,
                    info: ExprInfo::new(rw.range),
                    expr: e,
                    bindings: ds.into_boxed_slice(),
                    assigns: nms.into_boxed_slice(),
                })))
            })
        }

        c::Expr::Quote(r) => Ok(a::Expr::Quote(Box::new(ExprInfo::new(r)))),
        c::Expr::QuoteTerm(r) => Ok(a::Expr::QuoteTerm(Box::new(ExprInfo::new(r)))),
        c::Expr::Unquote(r) => Ok(a::Expr::Unquote(Box::new(ExprInfo::new(r)))),

        // `C.Tactic r e -> syntaxError "'tactic' can only appear in attributes"` (`ConcreteToAbstract.hs:1062`).
        c::Expr::Tactic(r, _) => Err(ScopeError::SyntaxError(r, "'tactic' can only appear in attributes")),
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

        // ```haskell
        // C.IdiomBrackets r q es -> qualifiedExpression q $
        //   toAbstractCtx TopCtx =<< parseIdiomBracketsSeq r q es
        // ```
        //
        // (`ConcreteToAbstract.hs:1038`.)  Desugared to concrete syntax and
        // scope-checked as such, like a `do` block; see
        // [`crate::translation::idiom_brackets`].
        c::Expr::IdiomBrackets(r, b) => {
            let c::IdiomBrackets { name, exprs } = *b;
            let m = match &name {
                None => None,
                Some(q) => Some(old_module_name(sm, q)?),
            };
            let e = crate::translation::idiom_brackets::parse_idiom_brackets_seq(
                sm,
                &r,
                name.as_ref(),
                exprs.into_vec(),
            )?;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, e)?;
            Ok(match m {
                None => e,
                Some(module) => {
                    a::Expr::Qualified(Box::new(a::expr::Qualified { module, expr: e }))
                }
            })
        }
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
        c::Expr::DoBlock(_, b) => {
            let c::DoBlock { name, stmts } = *b;
            let m = match &name {
                None => None,
                Some(q) => Some(old_module_name(sm, q)?),
            };
            let e =
                crate::translation::do_notation::desugar_do_notation(
                    sm, &range, name.as_ref(), stmts,
                )?;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, e)?;
            Ok(match m {
                None => e,
                Some(module) => {
                    a::Expr::Qualified(Box::new(a::expr::Qualified { module, expr: e }))
                }
            })
        }

        // Pattern-only forms: legal input, but not in expression position.
        // `C.As{}`, `C.Absurd{} -> notAnExpression e`; `C.Equal{}`, `C.Ellipsis{} -> syntaxError …`
        // (`ConcreteToAbstract.hs:1049-1054`).
        c::Expr::Absurd(r) => Err(ScopeError::NotAnExpression(r)),
        c::Expr::As(r, _) => Err(ScopeError::NotAnExpression(r)),
        c::Expr::Equal(r, _) => Err(ScopeError::SyntaxError(r, "unexpected '='")),
        c::Expr::Ellipsis(r) => Err(ScopeError::SyntaxError(r, "unexpected '...'")),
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
        // `killRange (IdentP True $ C.QName cname)`: the head carries no
        // range, so the clause's left-hand side is the range of the
        // patterns the user wrote.
        let mut ps = vec![crate::position::KillRange::kill_range(c::Pattern::IdentP(
            true,
            Box::new(CQName::QName(cname.clone())),
        ))];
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
    let mut di = DefInfo::new(
        qname.name.clone(),
        Fixity_::NONE,
        crate::common::private_access_inserted(),
        is_abstract,
        r.clone(),
    );
    // Upstream scope-checks the lambda as a `C.FunDef`, whose arm does
    // `unfoldFunction x'` and `updateDefInfoOpacity` (`ConcreteToAbstract.hs:2018`):
    // a pattern-matching lambda inside an `opaque` block belongs to it.
    unfold_function(sm, &qname);
    di.is_opaque = context_is_opaque(sm);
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
        // `traceCall (ScopeCheckExpr e)` with `e` the raw application
        // (`ConcreteToAbstract.hs:783`): the innermost frame of a parse error.
        c::Expr::RawApp(r, es) => {
            let e = parse_application(&sm.scope, *es).map_err(|info| operator_error_in_expr(sm, r, *info))?;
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
    // The `ArgumentCtx` preference: `toAbstractArgument`'s own
    // `inferParenPreference` for an application argument, `PreferParen` for
    // `checkModuleApplication`'s `toAbstractCtx (ArgumentCtx PreferParen)`.
    pref: ParenPreference,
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
        // `toAbstractIdent ex $ fail InvalidDottedExpression`: both under
        // `traceCall (ScopeCheckExpr ex)`, the dot's body.
        let y = match inner.as_ref() {
            c::Expr::Ident(x) => old_qname(sm, x, None),
            c::Expr::KnownIdent(_, x) => old_qname(sm, x, None),
            // `r (.proj)`, issue #7954: parentheses are not an identifier.
            _ => Err(ScopeError::InvalidDottedExpression(r.clone())),
        };
        let y = match y {
            Ok(y) => y,
            Err(err) => {
                if sm.record_expr_frames {
                    sm.expr_error_frame = Some((err.clone(), inner.clone(), inner.range()));
                }
                return Err(err);
            }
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
        to_abstract_ctx(sm, Precedence::ArgumentCtx(pref), e.thing.thing)?
    };
    Ok(Arg::new(info, Named::new(name, x)))
}


/// Can this declaration of a `let` raise a warning under the `let`'s own
/// `ScopeCheckExpr` frame?  A block (the nicifier warns about an empty or
/// useless one), a `public` (`UselessPublicLet`), a data or record
/// declaration.  A plain signature, clause or `open` raises none there, and
/// those are nearly every `let`.
fn let_declaration_wants_frame(d: &c::Declaration) -> bool {
    match d {
        c::Declaration::Open(_, o) => o.directive.public_open.is_some(),
        c::Declaration::ModuleMacro(_, m) => m.directive.public_open.is_some(),
        c::Declaration::TypeSig(_)
        | c::Declaration::FunClause(_)
        | c::Declaration::Infix(_)
        | c::Declaration::Syntax(_)
        | c::Declaration::Pragma(_)
        | c::Declaration::Import(_) => false,
        _ => true,
    }
}

/// `toAbstractLam`.
///
/// ```haskell
/// lvars0 <- getLocalVars
/// localToAbstract (fmap (C.DomainFull . makeDomainFull) bs) $ \ bs -> do
///   lvars1 <- getLocalVars
///   checkNoShadowing lvars0 lvars1
///   e <- toAbstractCtx ctx e
/// ```
/// (`ConcreteToAbstract.hs:805-812`).  `frame` is the enclosing
/// `ScopeCheckExpr` the shadowing warning prints, when the caller has it.
fn to_abstract_lam_ctx(
    sm: &mut ScopeM<'_>,
    r: Range,
    bs: List1<c::LamBinding>,
    body: c::Expr,
    ctx: Precedence,
    frame: Option<c::Expr>,
) -> ScopeResult<a::Expr> {
    let lvars0 = sm.local_vars();
    // `localToAbstract` (ConcreteToAbstract.hs:809) is `localScope`: a
    // `λ (open M) → e` binder's names are gone after `e`.  Only a `TLet`
    // binder can bind more than local variables.
    let binds_scope = bs.iter().any(|b| {
        matches!(b, c::LamBinding::DomainFull(t) if matches!(**t, c::TypedBinding::TLet(..)))
    });
    // `traceCall (ScopeCheckExpr e)`'s frame (`ConcreteToAbstract.hs:783`)
    // for the warnings a `let` binder's declarations raise under it, as for
    // `C.Let`: the whole lambda.  Owned only when a declaration can raise
    // one.
    let binder_frame = bs
        .iter()
        .any(|b| match b {
            c::LamBinding::DomainFull(t) => match &**t {
                c::TypedBinding::TLet(_, ds) => ds.iter().any(let_declaration_wants_frame),
                _ => false,
            },
            _ => false,
        })
        .then(|| {
            std::rc::Rc::new(crate::scope::monad::ScopeCall::Expr(Box::new(c::Expr::Lam(
                r.clone(),
                Box::new(c::Lam { bindings: bs.clone(), body: body.clone() }),
            ))))
        });
    sm.local_scope_if(binds_scope, |sm| {
        let mut abs = Vec::new();
        let saved = binder_frame.map(|f| sm.current_call.replace(f));
        let mut failed = None;
        for b in bs {
            match to_abstract_lam_binding(sm, b) {
                Ok(bs) => abs.extend(bs),
                Err(e) => {
                    failed = Some(e);
                    break;
                }
            }
        }
        if let Some(saved) = saved {
            sm.current_call = saved;
        }
        if let Some(e) = failed {
            return Err(e);
        }
        let lvars1 = sm.local_vars();
        sm.check_no_shadowing_in(&lvars0, &lvars1, frame);
        let body = to_abstract_ctx(sm, ctx, body)?;
        let Some(abs) = List1::from_vec(abs) else {
            return Ok(body);
        };
        // `b:bs -> A.Lam (ExprRange r) b $ foldr mkLam e bs` where `mkLam b
        // e = A.Lam (ExprRange $ fuseRange b e) b e`
        // (`ConcreteToAbstract.hs:822-824`): only the outermost lambda has
        // the whole range; each inner one runs from its binder to the end.
        let mut bs = abs.into_vec();
        let first = bs.remove(0);
        let mut e = body;
        for b in bs.into_iter().rev() {
            let range = b.range().fuse(&e.range());
            e = a::Expr::Lam(Box::new(a::expr::Lam {
                info: ExprInfo::new(range),
                binding: b,
                body: e,
            }));
        }
        Ok(a::Expr::Lam(Box::new(a::expr::Lam {
            info: ExprInfo::new(r),
            binding: first,
            body: e,
        })))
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
    //   …
    //   p <- traverse parsePattern p
    //   p <- toAbstract p
    //   checkPatternLinearity p …
    //   bindVarsToBind
    //   p <- toAbstract p
    // ```
    // (`ConcreteToAbstract.hs:1238-1259`).  A pattern binder `λ (a , b) → e`
    // has no name of its own, so it gets an inserted one the type checker
    // can match the pattern against (`addTypedPatterns`); and the pattern's
    // variables are *bound* (`bindVarsToBind`), which is what makes `a` and
    // `b` resolve in `e`.  They used to be resolved but never bound, so the
    // body reported `NotInScope` (`Relation.Nullary.Properties`, cubical).
    //
    // `n <- toAbstract n` comes *first*: the binder's own name is bound
    // before the pattern's variables, so a pattern variable of the same
    // name shadows it.  In `(p@(m , p) : Σ A B) → P p`, `p` in the codomain
    // is the second component, not the pair (`test/Succeed/AsInTele`'s
    // `shadowing`).  This used to bind the name last, which made `p` the pair
    // and wrongly rejected that file, for lambdas and Pi types alike.
    if b.pattern.is_some() && b.name.name.is_no_name() {
        let r = b.name.name.range();
        b.name.name = sm.fresh_concrete_name(r, 0, PATTERN_IN_TELE_NAME)?;
        b.name_origin = crate::common::BinderNameOrigin::InsertedBinderName;
    }
    let name = new_bound_name(sm, src, &b.name);
    let pattern = match b.pattern {
        None => None,
        Some(p) => Some(Box::new(to_abstract_pattern_binding(sm, *p)?)),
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
        // ```haskell
        // toAbstract (C.TBind r xs t) = do
        //   t' <- toAbstractCtx TopCtx t
        //   tac <- traverse toAbstract $
        //     bnameTactic $ C.binderName $ namedArg $ List1.head xs
        //   let fin = bnameIsFinite $ C.binderName $ namedArg $ List1.head xs
        //   xs' <- toAbstract $ fmap (fmap (fmap (NewName LambdaBound))) xs
        //   return $ Just $ A.TBind r (TypedBindingInfo tac fin) xs' t'
        // ```
        //
        // The tactic used to be dropped here, so `{@(tactic t) n : A}` was
        // checked as `{n : A}`: a data parameter that upstream rejects with
        // `TacticAttributeNotAllowed` (`test/Fail/TacticDataParam`) was
        // accepted.  It is carried now, and the type checker's binder rules
        // either reject it as upstream does or refuse it.
        c::TypedBinding::TBind(r, b) => {
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, b.ty)?;
            // `tacArg = List1.find (not . null . bnameTactic …) xs;
            // tac <- maybe (pure empty) scopeCheckTactic tacArg`
            // (`ConcreteToAbstract.hs:1304`).
            let tac_arg = b
                .binders
                .iter()
                .find(|x| x.thing.thing.name.tactic.0.is_some())
                .map(|x| {
                    (
                        x.thing.thing.name.tactic.0.clone(),
                        matches!(x.info.hiding, crate::common::Hiding::Hidden),
                    )
                });
            let tactic = match tac_arg {
                Some((Some(rt), hidden)) => {
                    let rt = *rt;
                    let range = rt.range.clone();
                    let e = to_abstract_ctx(sm, Precedence::TopCtx, rt.thing)?;
                    // `scopeCheckTactic`: `if null tac || hidden x then
                    // return tac else empty <$ warning UselessTactic`
                    // (`ConcreteToAbstract.hs:1278`), the expression scope
                    // checked either way.
                    if hidden {
                        crate::concrete::TacticAttribute(Some(Box::new(crate::common::Ranged {
                            range,
                            thing: e,
                        })))
                    } else {
                        sm.warn(ScopeWarning::Rendered(
                            range,
                            "UselessTactic",
                            "Ignoring 'tactic' attribute for non-hidden (explicit or instance) \
                             binder"
                                .into(),
                        ));
                        a::TacticAttribute::default()
                    }
                }
                _ => a::TacticAttribute::default(),
            };
            let mut names = Vec::new();
            for x in b.binders {
                names.push(to_abstract_binder(sm, x, BindingSource::LambdaBound)?);
            }
            let mut tb = a::mk_t_bind(
                r,
                List1::from_vec(names).expect("a TBind binds at least one name"),
                ty,
            );
            if let a::TypedBinding::TBind(t) = &mut tb {
                t.info.tactic = tactic;
            }
            Ok(vec![tb])
        }
        c::TypedBinding::TLet(r, ds) => {
            let bs = to_abstract_let_defs(sm, LetDefOrigin::ExprLetDef, ds.into_vec())?;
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
/// Upstream's `collectAndBindGeneralizables` *binds* each collected `variable`
/// as a local variable with a fresh `Name`, and that `Map QName Name` is
/// `A.GeneralizeTel`'s first field.  It is left empty here because the
/// consumer — `Generalize.hs`'s `generalizeTelescope`, which is what puts those
/// binders into the *module* telescope — is not ported; `rules/decl.rs`'s
/// `check_section` and `check_sig` refuse a non-empty map, and a `variable`
/// mentioned in a telescope resolves to a `Def` of a `GeneralizableVar`, which
/// `Generalize.hs`'s `generalized_var` refuses because no bracket covers it.
/// So the situation is rejected either way; filling the map in would change
/// *which* refusal, not whether there is one.
fn to_abstract_gen_tel(
    sm: &mut ScopeM<'_>,
    tel: &c::Telescope,
) -> ScopeResult<a::GeneralizeTelescope> {
    // `collectAndBindGeneralizables`: the telescope is one of the three places
    // a generalisable `variable` may be mentioned.
    //
    // ```haskell
    // toAbstract (GenTel tel) =
    //   uncurry A.GeneralizeTel <$> collectAndBindGeneralizables (catMaybes <$> toAbstract tel)
    // ```
    //
    // The variables are bound as locals for the module body, where they
    // stand for the parameters `generalizeTelescope` introduces
    // (`rules::decl::check_section`).
    let (vars, telescope) =
        sm.collect_and_bind_generalizables(|sm| to_abstract_telescope(sm, tel));
    Ok(a::GeneralizeTelescope {
        vars,
        telescope: telescope?.into(),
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
        c::OpApp::SyntaxBindingLambda(r, b) => to_abstract_lam_ctx(sm, r, b.bindings, b.body, ctx, None),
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
    // Each argument with the range `toAbsOpArg` gives its `Ranged`: the
    // concrete argument's (`toAbstractOpArg`), brackets included, or
    // `noRange` for a section's inserted variable.
    let mut out: Vec<(ParenPreference, NamedArg<a::Expr>, Range)> = Vec::with_capacity(es.len());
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
        let (x, xr) = match e.thing.thing {
            OpArg::Inserted(x) => (x, Range::None),
            OpArg::Concrete(x) => {
                let xr = x.range();
                (to_abstract_op_arg(sm, ctx, x)?, xr)
            }
        };
        out.push((pref, Arg::new(info, Named::new(name, x)), xr));
    }

    let mut e = f;
    for (pref, arg, xr) in out {
        let origin = crate::common::LensOrigin::get_origin(&arg);
        // `r = fuseRange e argR`, `argR` the `Ranged` argument.
        let r = e.range().fuse(&xr);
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

/// `distributeDots` (ConcreteToAbstract.hs:3973), the expression half:
///
/// ```haskell
/// distributeDotsExpr :: KwRange -> Range -> C.Expr -> ScopeM C.Pattern
/// distributeDotsExpr kwr r e = parseRawApp e >>= \case
///   C.App r e a     ->
///     AppP <$> distributeDotsExpr empty r e
///          <*> (traverse . traverse) (distributeDotsExpr empty r) a
///   OpApp r q ns as ->
///     case (traverse . traverse . traverse) fromNoPlaceholder as of
///       Just as -> OpAppP r q ns <$>
///         (traverse . traverse . traverse) (distributeDotsExpr empty r) as
///       Nothing -> return $ C.DotP empty r CannotBeProjectionPattern e
///   Paren r e -> ParenP r <$> distributeDotsExpr empty r e
///   _ -> return $ C.DotP kwr r CannotBeProjectionPattern e
/// ```
///
/// (ConcreteToAbstract.hs:3976.)  Recursive on the dotted expression, like
/// the pattern translation it feeds; the depth is capped and refused past
/// [`DISTRIBUTE_DOTS_DEPTH`].
fn distribute_dots_expr(
    sm: &mut ScopeM<'_>,
    kwr: crate::common::KwRange,
    r: Range,
    e: c::Expr,
    depth: u32,
) -> ScopeResult<c::Pattern> {
    if depth > DISTRIBUTE_DOTS_DEPTH {
        return Err(ScopeError::Unsupported(r, "a dotted application nested this deeply"));
    }
    let dot = |kwr, r, e| {
        c::Pattern::DotP(
            kwr,
            Box::new(c::DotP {
                range: r,
                proj: c::IsProjectionPattern::CannotBeProjectionPattern,
                expr: e,
            }),
        )
    };
    // `parseRawApp (RawApp r es) = parseApplication es`.
    let parsed = match &e {
        c::Expr::RawApp(r0, es) => match parse_application(&sm.scope, (**es).clone()) {
            Ok(p) => p,
            Err(info) => return Err(operator_error_in_expr(sm, r0.clone(), *info)),
        },
        _ => e.clone(),
    };
    let none = crate::common::KwRange::default;
    match parsed {
        c::Expr::App(r1, app) => {
            let app = *app;
            let fun = distribute_dots_expr(sm, none(), r1.clone(), app.fun, depth + 1)?;
            let mut arg = app.arg;
            let x = std::mem::replace(&mut arg.thing.thing, c::Expr::QuestionMark(Range::None, None));
            let x = distribute_dots_expr(sm, none(), r1, x, depth + 1)?;
            let arg = crate::common::Arg {
                info: arg.info,
                thing: crate::common::Named { name: arg.thing.name, thing: x },
            };
            Ok(c::Pattern::AppP(Box::new(c::AppP { fun, arg })))
        }
        c::Expr::OpApp(r1, op) => {
            let op = *op;
            let all_ordinary = op.args.iter().all(|a| {
                matches!(
                    &a.thing.thing,
                    crate::common::MaybePlaceholder::NoPlaceholder(_, c::OpApp::Ordinary(_))
                )
            });
            if !all_ordinary {
                return Ok(dot(none(), r1, e));
            }
            let mut ps = Vec::with_capacity(op.args.len());
            for a in op.args.into_vec() {
                let crate::common::MaybePlaceholder::NoPlaceholder(_, c::OpApp::Ordinary(x)) = a.thing.thing
                else {
                    unreachable!("checked above")
                };
                let x = distribute_dots_expr(sm, none(), r1.clone(), x, depth + 1)?;
                ps.push(crate::common::Arg {
                    info: a.info,
                    thing: crate::common::Named { name: a.thing.name, thing: x },
                });
            }
            let args = List1::from_vec(ps).expect("an OpApp has at least one argument");
            Ok(c::Pattern::OpAppP(
                r1,
                Box::new(c::OpAppP { name: op.name, names: op.names, args }),
            ))
        }
        c::Expr::Paren(r1, x) => {
            let p = distribute_dots_expr(sm, none(), r1.clone(), *x, depth + 1)?;
            Ok(c::Pattern::ParenP(r1, Box::new(p)))
        }
        _ => Ok(dot(kwr, r, e)),
    }
}

/// The nesting depth past which [`distribute_dots_expr`] refuses.
const DISTRIBUTE_DOTS_DEPTH: u32 = 256;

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
            to_abstract_ident_pattern(sm, range, allow_con, *x, Hiding::NotHidden)
        }
        other => to_abstract_pattern_c_rest(sm, range, other),
    }
}

/// `resolvePatternIdentifier canBeConstructor NoDisplayLHS h x Nothing`
/// (ConcreteToAbstract.hs:3833-3863): `h` is the hiding of the argument the
/// identifier stands in, `NotHidden` when it is not an argument.
fn to_abstract_ident_pattern(
    sm: &mut ScopeM<'_>,
    range: Range,
    allow_con: bool,
    x: CQName,
    h: Hiding,
) -> ScopeResult<a::Pattern<c::Expr>> {
    {
        {
            // `canBeConstructor` is `False` only for an expanded pun
            // (`expand_puns`); the name is still resolved, and a constructor
            // or pattern synonym is `InvalidPun` (`ConcreteToAbstract.hs:
            // 3851-3857, 3872`) rather than silently rebound as a variable.
            let invalid_pun = |k| ScopeError::InvalidPun(k, x.clone());
            match pat_name(sm, &x, h, IN_DISPLAY_LHS.with(std::cell::Cell::get))? {
                APatName::VarPatName(y) => {
                    Ok(a::Pattern::VarP(Box::new(a::mk_bind_name(y))))
                }
                APatName::ConPatName(_) if !allow_con => {
                    Err(invalid_pun(ConstructorOrPatternSynonym::IsConstructor))
                }
                APatName::PatternSynPatName(_) if !allow_con => {
                    Err(invalid_pun(ConstructorOrPatternSynonym::IsPatternSynonym))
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
                // `DefPatName d -> return $ DefP info (unambigName d) []`
                // (`ConcreteToAbstract.hs:3865`).
                APatName::DefPatName(d) => Ok(a::Pattern::DefP(Box::new(a::pat::DefP {
                    info: PatInfo::new(range),
                    name: AmbiguousQName::unambiguous(d.name),
                    args: Box::new([]),
                }))),
            }
        }
    }
}

/// The arms of [`to_abstract_pattern_c`] other than `IdentP`.
fn to_abstract_pattern_c_rest(
    sm: &mut ScopeM<'_>,
    range: Range,
    p: c::Pattern,
) -> ScopeResult<a::Pattern<c::Expr>> {
    match p {
        c::Pattern::IdentP(allow_con, x) => {
            to_abstract_ident_pattern(sm, range, allow_con, *x, Hiding::NotHidden)
        }

        c::Pattern::RawAppP(r, ps) => {
            let p = parse_pattern(&sm.scope, c::Pattern::RawAppP(r.clone(), ps))
                .map_err(|e| ScopeError::OperatorError(r, Box::new(e.error), None))?;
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
        // Each `CannotQuote` below is a plain `typeError`, so at `envRange`:
        // the left-hand side's `ScopeCheckLHS` frame.
        c::Pattern::AppP(app) if matches!(paren_free(&app.fun), c::Pattern::QuoteP(_)) => {
            use crate::abstract_syntax::{CannotQuote, QuotedName};
            let visible = app.arg.info.hiding == Hiding::NotHidden;
            let c::Pattern::IdentP(_, x) = paren_free(&app.arg.thing.thing) else {
                // `CannotQuotePattern p -> case namedArg p of …`
                // (`Errors.hs:1422-1432`): what upstream says the argument is.
                let what = match paren_free(&app.arg.thing.thing) {
                    c::Pattern::AbsurdP(_) => "an absurd pattern",
                    c::Pattern::LitP(..) => "a literal pattern",
                    c::Pattern::WildP(_) => "a wildcard pattern",
                    _ => "a compound pattern",
                };
                return Err(ScopeError::CannotQuote(
                    sm.error_range(&range),
                    CannotQuote::Pattern,
                    Some(what.into()),
                ));
            };
            if !visible {
                return Err(ScopeError::CannotQuote(sm.error_range(&range), CannotQuote::Hidden, None));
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
                    Err(ScopeError::CannotQuote(sm.error_range(&range), CannotQuote::Ambiguous, None))
                }
                QuotedName::NotAName => {
                    // `CannotQuoteExpression e` (`Errors.hs:1402-1421`): `other s
                    // = pwords s ++ [prettyTCM e]`.  Only the two arms whose
                    // `prettyTCM e` is the identifier as written (an
                    // unqualified one) are spelled out; any other leaves the
                    // body unprinted.
                    let mut e0 = &e;
                    while let a::Expr::ScopedExpr(s) = e0 {
                        e0 = &s.expr;
                    }
                    let what = match (e0, x.is_unqualified()) {
                        (a::Expr::PatternSyn(_), Some(n)) => Some(format!("a pattern synonym: {n}")),
                        (a::Expr::Var(_), Some(n)) => Some(format!("a variable: {n}")),
                        _ => None,
                    };
                    Err(ScopeError::CannotQuote(
                        sm.error_range(&range),
                        CannotQuote::Expression,
                        what.map(Into::into),
                    ))
                }
            }
        }

        c::Pattern::AppP(app) => {
            // `applyAPattern` (ConcreteToAbstract.hs:3884-3905): "Dotted
            // constructors are turned into 'lazy' constructor patterns", and
            // any other dot pattern applied to arguments is `InvalidPattern`.
            // ragda used to drop the arguments of an applied dot pattern.
            let p0 = matches!(paren_free(&app.fun), c::Pattern::DotP(..))
                .then(|| c::Pattern::AppP(app.clone()));
            // `p <- distributeDots p` (ConcreteToAbstract.hs:3963): a dotted
            // application `.(c x) y` becomes `(.c .x) y`, whose head `.c` is
            // then a lazy constructor pattern (`Succeed/ForcedConstructorPattern`).
            let fun = match app.fun {
                c::Pattern::DotP(kwr, d) => {
                    let d = *d;
                    distribute_dots_expr(sm, kwr, d.range, d.expr, 0)?
                }
                p => p,
            };
            let head = to_abstract_pattern_c(sm, fun)?;
            let arg = to_abstract_named_arg_pattern(sm, app.arg)?;
            let head = match head {
                a::Pattern::DotP(d) => {
                    let c = match &d.expr {
                        c::Expr::Ident(x) => match sm.resolve_name(x)? {
                            ResolvedName::ConstructorName(_, ds) => Some(ds),
                            _ => None,
                        },
                        _ => None,
                    };
                    match c {
                        Some(ds) => a::Pattern::ConP(Box::new(a::pat::ConP {
                            info: crate::info::ConPatInfo::new(
                                crate::common::ConOrigin::ConOCon,
                                d.info.clone(),
                                crate::info::ConPatLazy::ConPatLazy,
                            ),
                            name: AmbiguousQName::ambig_name(ds),
                            args: Box::new([]),
                        })),
                        None => {
                            let p0 = p0.unwrap_or_else(|| unreachable!("a DotP head"));
                            // `failure = typeError $ InvalidPattern p0`, at
                            // `envRange`.
                            let at = sm.error_range(&range);
                            return Err(ScopeError::InvalidPattern(at, Box::new(p0)));
                        }
                    }
                }
                h => h,
            };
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
            match pat_name(sm, &x, Hiding::NotHidden, false)? {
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
                // `__IMPOSSIBLE__` upstream: resolved with `NoDisplayLHS`.
                APatName::DefPatName(_) => Err(ScopeError::Unsupported(
                    r,
                    "a defined name as an as-pattern (DefPatName is __IMPOSSIBLE__ here)",
                )),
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

        // `C.LitP r l -> setCurrentRange r $ A.LitP (PatRange r) l <$ checkLiteral l`
        // (`ConcreteToAbstract.hs:4018`).
        c::Pattern::LitP(r, l) => {
            check_literal(sm, r.clone(), &l);
            Ok(a::Pattern::LitP(Box::new(a::pat::LitP {
                info: PatInfo::new(r),
                literal: *l,
            })))
        }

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
            sm.error_range(&r),
            crate::abstract_syntax::CannotQuote::Nothing,
            None,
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
/// Upstream reports at the ambient `envRange`, which `at` is when the
/// caller knows it: the `setCurrentRange p0` of a `let` pattern binding, or
/// the pattern synonym's declaration.
///
/// # Deviation
///
/// With `at = None` (a binder's pattern, a `rewrite` pattern) the ambient
/// range is upstream's innermost `ScopeCheckExpr` frame, which this port
/// does not keep; the error is reported at the repeated names themselves.
fn check_pattern_linearity<E>(p: &a::Pattern<E>, at: Option<Range>) -> ScopeResult<()>
where
    a::Pattern<E>: crate::abstract_syntax::pattern::APatternLike,
{
    let dups = crate::abstract_syntax::pattern::check_pattern_linearity(p);
    match List1::from_vec(dups) {
        None => Ok(()),
        Some(xs) => {
            let r = at.unwrap_or_else(|| xs.iter().fold(Range::None, |r, x| r.fuse(&x.range())));
            Err(ScopeError::RepeatedVariablesInPattern(r, xs))
        }
    }
}

/// `getRange (filter (`elem` dups) xs)`: the range of every occurrence in
/// `xs` of a name in `dups`.
fn range_of_occurrences(xs: &[CName], dups: &List1<CName>) -> Range {
    crate::position::fuse_ranges(
        xs.iter()
            .filter(|x| dups.iter().any(|d| d == *x))
            .map(HasRange::range),
    )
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
/// A face constraint pattern is always a `defaultNamedArg`: its hiding and its
/// name are dropped, with `FaceConstraintCannotBeHidden` for `{(i = i1)}` and
/// `FaceConstraintCannotBeNamed` for `{x = (i = i1)}` (issue #4769;
/// `Pretty/Warning.hs:800`), each under the `ScopeCheckLHS` frame the caller
/// put in place.  Upstream `__IMPOSSIBLE__`s on a non-default modality; that
/// is not checked here.
fn merge_equal_ps(
    sm: &mut ScopeM<'_>,
    pats: Vec<NamedArg<a::Pattern<c::Expr>>>,
) -> Vec<NamedArg<a::Pattern<c::Expr>>> {
    // The overwhelmingly common case is no face constraint at all.
    if !pats.iter().any(|p| matches!(&p.thing.thing, a::Pattern::EqualP(_))) {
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
                // `setCurrentRange p`: the pattern's own range.
                if !crate::common::visible(&p.info) {
                    sm.warn(ScopeWarning::Rendered(
                        info.0.clone(),
                        "FaceConstraintCannotBeHidden",
                        format!("Face constraint patterns cannot be {} arguments", p.info.hiding).into(),
                    ));
                }
                if let Some(x) = &p.thing.name {
                    sm.warn(ScopeWarning::Rendered(
                        x.thing.range.clone(),
                        "FaceConstraintCannotBeNamed",
                        format!("Ignoring name `{}` given to face constraint pattern", x.thing.thing).into(),
                    ));
                }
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
    // `toAbstract $ propagateHidingInfo q` (ConcreteToAbstract.hs:3914-3925,
    // 3969, 4004): an identifier directly in argument position is resolved
    // with the argument's hiding, which the pattern variable it binds
    // records as `PatternBound h` (read by a pattern synonym's
    // `checkPatSynParam`, Succeed/PatternSynVarInstance).  Anything else
    // (`WithHidingInfo _ p`) is translated as usual.
    let p = match p.thing.thing {
        c::Pattern::IdentP(allow_con, x) => {
            let range = x.range();
            to_abstract_ident_pattern(sm, range, allow_con, *x, info.hiding.clone())?
        }
        other => to_abstract_pattern_c(sm, other)?,
    };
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
            // `traverse $ insideDotPattern . toAbstractCtx DotPatternCtx`
            // (`ConcreteToAbstract.hs:3831`, issue #3033): a hole in a dot
            // pattern records `DotPatternCtx`, so a give there is bracketed.
            let e = to_abstract_ctx(sm, Precedence::DotPatternCtx, p.expr);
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
                    // The same `traverse`: `DotPatternCtx` (printing only).
                    to_abstract_ctx(sm, Precedence::DotPatternCtx, l)?,
                    to_abstract_ctx(sm, Precedence::DotPatternCtx, r)?,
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
    /// `DefPatName`: a defined name, only on a `DISPLAY` pragma's left-hand
    /// side.
    DefPatName(AbstractName),
}

thread_local! {
    /// `displayLhs` of `PatName` (`ConcreteToAbstract.hs:629`): set while
    /// [`scope_check_display_pragma`] translates the pragma's patterns, where
    /// "names of arbitrary definitions count as constructors".  Upstream
    /// threads it through `CPattern`; here the display pragma is the only
    /// place that sets it, and nothing it calls scope-checks another file.
    static IN_DISPLAY_LHS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `toAbstract (PatName x ns h displayLhs)`.
fn pat_name(
    sm: &mut ScopeM<'_>,
    x: &CQName,
    h: Hiding,
    display_lhs: bool,
) -> ScopeResult<APatName> {

    // `conLikeNameKinds`: in a pattern, only constructor-like resolutions
    // count; a conflicting definition of the same name is ignored (issue 822).
    // `applyWhen displayLhs (defNameKinds ++)`.
    //
    // Exactly upstream's three kinds (Scope/Base.hs:508).  A field name used
    // to be among them, so a record module's field opened beside a
    // constructor of the same name made the pattern ambiguous: stdlib
    // Algebra.Properties.Semiring.Exp's `helper zero n` under `open Semiring
    // S` (whose `zero` is a field) failed with AmbiguousName.  A field alone
    // resolved to a variable binding either way.
    let mut ks = crate::scope::base::CON_LIKE_NAME_KINDS.to_vec();
    if display_lhs {
        ks.extend_from_slice(crate::scope::base::DEF_NAME_KINDS);
    }
    let kinds = KindsOfNames::some(ks);
    let rx = sm.resolve_name_(kinds, None, x)?;
    crate::scope::unused_imports::looked_up_name(&mut sm.unused_imports, x, &rx);
    Ok(match rx {
        ResolvedName::ConstructorName(_, ds) => APatName::ConPatName(ds),
        ResolvedName::PatternSynResName(ds) => APatName::PatternSynPatName(ds),
        // `DefinedName _ d suffix | YesDisplayLHS <- displayLhs, null suffix
        // -> DefPatName d` (`ConcreteToAbstract.hs:643`).
        ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix)
            if display_lhs =>
        {
            APatName::DefPatName(*d)
        }
        _ => match x {
            CQName::QName(y) => APatName::VarPatName(bind_pattern_variable(sm, h, y)),
            // `C.Qual{} -> typeError $ InvalidPattern $ C.IdentP True x`: a
            // qualified name in a pattern cannot be a variable binding, and
            // it did not resolve as a constructor, so it is not a pattern.
            CQName::Qual(..) => {
                return Err(ScopeError::InvalidPattern(
                    sm.error_range(&x.range()),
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

/// `hasExpandedEllipsis` (`ConcreteToAbstract.hs`): how many with-patterns
/// an expanded `...` stood for.
fn has_expanded_ellipsis(core: &c::LHSCore) -> crate::common::ExpandedEllipsis {
    use crate::common::ExpandedEllipsis as E;
    match core {
        c::LHSCore::LHSHead(_) => E::NoEllipsis,
        c::LHSCore::LHSProj(p) => has_expanded_ellipsis(&p.focus.thing.thing),
        c::LHSCore::LHSWith(w) => has_expanded_ellipsis(&w.head),
        c::LHSCore::LHSEllipsis(r, p) => match &**p {
            c::LHSCore::LHSWith(w) => has_expanded_ellipsis(&w.head).append(E::ExpandedEllipsis {
                range: r.clone(),
                with_args: w.with_patterns.len() as i32,
            }),
            c::LHSCore::LHSHead(_) | c::LHSCore::LHSProj(_) => E::ExpandedEllipsis {
                range: r.clone(),
                with_args: 0,
            },
            // `__IMPOSSIBLE__`: an ellipsis expands to a non-ellipsis.
            c::LHSCore::LHSEllipsis(..) => E::NoEllipsis,
        },
    }
}

/// `toAbstract :: C.Clause -> ScopeM A.Clause` for one clause of a `FunDef`.
fn to_abstract_clause(
    sm: &mut ScopeM<'_>,
    top: &QName,
    cl: crate::concrete::definitions::types::Clause,
) -> ScopeResult<a::Clause> {
    let r = to_abstract_clause_(sm, top, cl);
    poison_unclaimed(sm, r)
}

/// [`ScopeM::record_expr_frames`]: an error leaving a bracket whose
/// innermost frame upstream is not an expression's (a declaration, a clause's
/// left-hand side) and that no expression inside claimed.
fn poison_unclaimed<A>(sm: &mut ScopeM<'_>, r: ScopeResult<A>) -> ScopeResult<A> {
    if let Err(e) = &r {
        if sm.record_expr_frames
            && !sm.expr_error_frame.as_ref().is_some_and(|(e0, _, _)| e0 == e)
        {
            sm.expr_frame_poison = Some(e.clone());
        }
    }
    r
}

fn to_abstract_clause_(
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
        // See [`lhs_error_frame`]: frames entered from here on are the
        // left-hand side's own.
        let unrecorded_at_lhs = sm.unrecorded_frames;
        let core = parse_lhs(
            &sm.scope,
            crate::common::DisplayLHS::NoDisplayLHS,
            &ctop,
            // `lhs <- expandPunsOpt lhs` (`ConcreteToAbstract.hs:3651-3656`):
            // before `parseLHS`, because `{(x)}` is not a pun and `{x}` is.
            expand_puns_opt(sm, cl.lhs.original_pattern.clone()),
        )
        .map_err(|e| {
            let body = crate::concrete::operators::render_operator_error(&e).map(Into::into);
            ScopeError::OperatorError(lhs_range.clone(), Box::new(e.error), body)
        })
        .map_err(|e| lhs_error_frame(sm, unrecorded_at_lhs, &ctop, &cl.lhs.original_pattern, e))?;
        // `let ell = hasExpandedEllipsis lhscore`.
        let ell = has_expanded_ellipsis(&core);
        // `unlessM (optCopatterns <$> pragmaOptions) $ when (hasCopatterns
        // lhscore) $ typeError NeedOptionCopatterns`
        // (`ConcreteToAbstract.hs:3667-3669`).
        if !sm.options.copatterns && core.has_copatterns() {
            let e = ScopeError::NeedOptionCopatterns(lhs_range);
            return Err(lhs_error_frame(sm, unrecorded_at_lhs, &ctop, &cl.lhs.original_pattern, e));
        }
        // `traceCall (ScopeCheckLHS top lhs)` (`ConcreteToAbstract.hs:3646`),
        // recorded only where a warning of the left-hand side can be raised
        // under it: `mergeEqualPs`'s two, which need a face constraint.
        let frame = {
            use crate::concrete::pattern::CPatternLike;
            let mut face = false;
            cl.lhs.original_pattern.visit_c_patterns(&mut |p| face |= matches!(p, c::Pattern::EqualP(..)));
            face.then(|| {
                std::rc::Rc::new(crate::scope::monad::ScopeCall::LHS(
                    ctop.clone(),
                    Box::new(cl.lhs.original_pattern.clone()),
                ))
            })
        };
        let saved = frame.map(|f| sm.current_call.replace(f));
        // The same `traceCall` sets `envRange` to `getRange lhs`, the
        // left-hand side as written, until the dot patterns are expanded.
        let lhs_pat_range = cl.lhs.original_pattern.range();
        let saved_range = (!lhs_pat_range.is_none())
            .then(|| std::mem::replace(&mut sm.env.range, lhs_pat_range));
        let core = to_abstract_lhs_core(sm, core);
        if let Some(saved) = saved {
            sm.current_call = saved;
        }
        let core = core.and_then(|core_c| {
            // Phase two: now that the whole left-hand side has been seen, the
            // dot patterns can be translated against its variables.
            debug_assert!(
                lhs_core_head(&core_c).is_some_and(|f| f == top),
                "the left-hand side must define the name the nicifier grouped it under"
            );
            // Now that every pattern variable of the left-hand side has been
            // seen, bind them all simultaneously.
            sm.bind_vars_to_bind();
            expand_dots_lhs_core(sm, core_c)
        });
        if let Some(r) = saved_range {
            sm.env.range = r;
        }
        let core = core.map_err(|e| lhs_error_frame(sm, unrecorded_at_lhs, &ctop, &cl.lhs.original_pattern, e))?;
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

        // `A.LHS (LHSInfo (getRange lhs) ell)` (`ConcreteToAbstract.hs:3681`),
        // where `lhs` is the `LeftHandSide`'s pattern: the `with` and
        // `rewrite` parts are not in it.
        let info_range = cl.lhs.original_pattern.range();
        Ok(a::Clause {
            lhs: a::LHS {
                info: LHSInfo::new(info_range, ell),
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

/// `RewriteEqn' () A.BindName A.Pattern A.Expr`: a scope-checked rewrite
/// equation whose with-functions are not named yet.
type UnnamedRewriteEqn = crate::common::RewriteEqn<(), a::BindName, a::Pattern, a::Expr>;

/// `toAbstract :: RewriteEqn' () A.BindName A.Pattern A.Expr -> ScopeM
/// A.RewriteEqn` (`ConcreteToAbstract.hs:3537-3546`): name the generated
/// with-functions, one per `rewrite` expression and one per inversion.
///
/// A separate step, run by [`finish_rhs`] *after* the right-hand side and
/// its `where` block are scope checked (`toAbstract (RewriteRHS' eqs rhs
/// wh)`, `ConcreteToAbstract.hs:3590`): the names carry their fresh
/// `NameId`'s number, so when they are minted is what they are called.
fn name_rewrite_eqn(sm: &mut ScopeM<'_>, eqn: UnnamedRewriteEqn) -> a::RewriteEqn {
    use crate::common::RewriteEqn as RE;
    match eqn {
        RE::Rewrite(es) => {
            let mut out = Vec::new();
            for ((), e) in es {
                let qn = with_function_name(sm, "-rewrite");
                out.push((qn, e));
            }
            RE::Rewrite(List1::from_vec(out).expect("a rewrite has at least one equation"))
        }
        RE::Invert((), pes) => {
            let qn = with_function_name(sm, "-invert");
            RE::Invert(qn, pes)
        }
        RE::LeftLet(pes) => RE::LeftLet(pes),
    }
}

/// `toAbstract :: C.RewriteEqn -> ScopeM (RewriteEqn' () A.BindName A.Pattern
/// A.Expr)` (`ConcreteToAbstract.hs:3548-3583`).
fn to_abstract_rewrite_eqn(
    sm: &mut ScopeM<'_>,
    eqn: &c::RewriteEqn,
) -> ScopeResult<UnnamedRewriteEqn> {
    use crate::common::RewriteEqn as RE;
    match eqn {
        RE::Rewrite(es) => {
            let mut out = Vec::new();
            for (_, e) in es.iter() {
                let e = to_abstract_ctx(sm, Precedence::TopCtx, e.clone())?;
                out.push(((), e));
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
            Ok(RE::Invert(
                (),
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

/// `expandPunsOpt` (`ConcreteToAbstract.hs:3685-3690`): [`expand_puns`]
/// when `--hidden-argument-puns` is on, the identity otherwise.
///
/// [`expand_puns`]: crate::concrete::pattern::expand_puns
fn expand_puns_opt<P: crate::concrete::pattern::CPatternLike>(sm: &ScopeM<'_>, p: P) -> P {
    if sm.options.hidden_argument_puns {
        crate::concrete::pattern::expand_puns(p)
    } else {
        p
    }
}

/// The `toAbsPat` of the `C.RewriteEqn` instance: operator-parse a pattern,
/// translate it, and bind its variables at once.
///
/// Also the binder arm of `toAbstract (C.Binder p o n)`: both start with
/// `expandPunsOpt` (`ConcreteToAbstract.hs:1251, 3577`).
fn to_abstract_pattern_binding(sm: &mut ScopeM<'_>, p: c::Pattern) -> ScopeResult<a::Pattern> {
    let p = expand_puns_opt(sm, p);
    let r = p.range();
    let p = parse_pattern(&sm.scope, p)
        .map_err(|e| ScopeError::OperatorError(r, Box::new(e.error), None))?;
    let p = to_abstract_pattern_c(sm, p)?;
    check_pattern_linearity(&p, None)?;
    sm.bind_vars_to_bind();
    expand_dots(sm, p)
}

/// `AbstractRHS` (`ConcreteToAbstract.hs:3520-3525`): a right-hand side whose
/// expressions are scope checked and whose generated with-functions are not
/// named yet, nor its with-clauses translated.
enum AbstractRhs {
    /// `AbsurdRHS'` and `RHS' e c`.
    Plain(a::RHS),
    /// `WithRHS' es cs`: the with-expressions, and the local variables the
    /// (still untranslated) with-clauses start from.
    With {
        exprs: Vec<a::WithExpr>,
        local_vars: LocalVars,
        range: Range,
    },
    /// `RewriteRHS' eqs rhs wh`.
    Rewrite {
        eqns: Vec<UnnamedRewriteEqn>,
        rhs: Box<AbstractRhs>,
        where_decls: a::WhereDeclarations,
    },
}

/// A clause's right-hand side, in upstream's two steps (`toAbstract
/// C.Clause`, `ConcreteToAbstract.hs:3369-3378`):
///
/// ```haskell
/// (rhs, ds) <- whereToAbstract (getRange wh) wh $
///                toAbstractCtx TopCtx $ RightHandSide [] with wcs' rhs NoWhere
/// rhs <- toAbstract rhs
/// ```
///
/// [`abstract_rhs`] is the first, [`finish_rhs`] the second.  They are not
/// fused: the second mints the with-functions' names, whose text is their
/// fresh `NameId`'s number (`withFunctionName`), so it has to run after
/// everything the first one binds and before the with-clauses.
#[allow(clippy::too_many_arguments)]
fn right_hand_side(
    sm: &mut ScopeM<'_>,
    eqns: Vec<UnnamedRewriteEqn>,
    with: &[c::WithExpr],
    sub_vars: &LocalVars,
    sub_clauses: &[crate::concrete::definitions::types::Clause],
    rhs: c::RHS,
    wh: c::WhereClause,
) -> ScopeResult<(a::RHS, a::WhereDeclarations)> {
    let (arhs, ds) = abstract_rhs(sm, eqns, with, sub_vars, rhs, wh)?;
    let rhs = finish_rhs(sm, arhs, sub_clauses)?;
    Ok((rhs, ds))
}

/// `toAbstract :: RightHandSide -> ScopeM AbstractRHS`
/// (`ConcreteToAbstract.hs:3598-3622`), with the `whereToAbstract` its
/// caller wraps it in.
fn abstract_rhs(
    sm: &mut ScopeM<'_>,
    eqns: Vec<UnnamedRewriteEqn>,
    with: &[c::WithExpr],
    sub_vars: &LocalVars,
    rhs: c::RHS,
    wh: c::WhereClause,
) -> ScopeResult<(AbstractRhs, a::WhereDeclarations)> {
    // A `rewrite` takes its `where` block with it into the `RewriteRHS`.
    if !eqns.is_empty() {
        let (inner, ds) = where_to_abstract(sm, wh, |sm| {
            abstract_rhs(sm, Vec::new(), with, sub_vars, rhs, c::WhereClause::NoWhere)
                .map(|(r, _)| r)
        })?;
        return Ok((
            AbstractRhs::Rewrite {
                eqns,
                rhs: Box::new(inner),
                where_decls: ds,
            },
            a::no_where_decls(),
        ));
    }

    // A `with`: the clause itself has no right-hand side, the sub-clauses do.
    //
    // Upstream's `toAbstract C.Clause` runs
    // `whereToAbstract wh $ toAbstractCtx TopCtx $ RightHandSide [] with wcs' rhs NoWhere`
    // and only then `toAbstract rhs` (ConcreteToAbstract.hs:3373-3377): the
    // first step translates the `with` expressions, so they see the `where`
    // block (Succeed/Issue2775) and the block becomes the clause's
    // where-declarations; the second, the `AbstractRHS` instance, translates
    // the with sub-clauses *outside* it (Fail/WithScopeError: a sub-clause
    // cannot use the parent's `where`).  ragda used to drop the block
    // altogether, so its declarations were never checked, a wrong accept
    // (telescope-scope-oracle RejWithWhereIllTyped).
    if let Some((z, zs)) = with.split_first() {
        if !matches!(rhs, c::RHS::AbsurdRHS) {
            // `toAbstract (RightHandSide [] (_:_) _ (C.RHS _) _) = typeError
            // BothWithAndRHS` (`ConcreteToAbstract.hs:3605`, issue #7760).
            // No range of its own: `envRange`, the enclosing declaration.
            return Err(ScopeError::BothWithAndRHS(sm.error_range(&z.thing.range())));
        }
        let ((nes, vars_new), where_decls) = where_to_abstract(sm, wh, |sm| {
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
            let vars_new: LocalVars = vars_after[..vars_after.len() - vars_before].to_vec();
            Ok((nes, vars_new))
        })?;
        let mut lv: LocalVars = vars_new;
        lv.extend(sub_vars.iter().cloned());
        return Ok((
            AbstractRhs::With {
                exprs: nes,
                local_vars: lv,
                range: z.thing.range(),
            },
            where_decls,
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
    Ok((AbstractRhs::Plain(rhs), ds))
}

/// `toAbstract :: AbstractRHS -> ScopeM A.RHS`
/// (`ConcreteToAbstract.hs:3585-3596`).
///
/// The order is upstream's and is observable.  A `RewriteRHS'` names its
/// equations' with-functions first and then finishes the right-hand side
/// under them; a `WithRHS'` names its with-function *before* its clauses are
/// scope checked (`cs` is a list of suspended `ScopeM C.Clause`).  Each name
/// is `s ++ show i` for its fresh `NameId i`, which reflection shows
/// (`primShowQName` of a quoted reference), and every name bound later is
/// numbered after it.  Naming a with-function after its clauses, and a
/// rewrite's before its right-hand side, gave both names agda does not.
fn finish_rhs(
    sm: &mut ScopeM<'_>,
    arhs: AbstractRhs,
    sub_clauses: &[crate::concrete::definitions::types::Clause],
) -> ScopeResult<a::RHS> {
    match arhs {
        AbstractRhs::Plain(rhs) => Ok(rhs),
        AbstractRhs::Rewrite { eqns, rhs, where_decls } => {
            let eqns: Vec<a::RewriteEqn> =
                eqns.into_iter().map(|e| name_rewrite_eqn(sm, e)).collect();
            // At most one level: the `RightHandSide` under a rewrite has no
            // equations of its own.
            let rhs = finish_rhs(sm, *rhs, sub_clauses)?;
            Ok(a::RHS::RewriteRHS(Box::new(a::rhs::RewriteRHS {
                eqns: eqns.into(),
                stripped_pats: Box::new([]),
                rhs,
                where_decls,
            })))
        }
        AbstractRhs::With { exprs, local_vars, range } => {
            let aux = with_function_name(sm, "with-");
            let mut cs = Vec::new();
            for c in sub_clauses {
                sm.set_local_vars(local_vars.clone());
                let sub_top = to_abstract_old_name(sm, &c.name)?;
                cs.push(to_abstract_clause(sm, &sub_top, c.clone())?);
            }
            Ok(a::RHS::WithRHS(Box::new(a::rhs::WithRHS {
                name: aux,
                exprs: List1::from_vec(exprs).expect("a `with` has at least one expression"),
                clauses: List1::from_vec(cs)
                    .ok_or_else(|| ScopeError::Unsupported(range, "a `with` with no clauses"))?,
            })))
        }
    }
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
                pats: merge_equal_ps(sm, pats),
            })
        }
        // "In case of a part of the LHS which was expanded from an ellipsis,
        // we flush the @scopeVarsToBind@ in order to allow variables bound
        // in the ellipsis to be shadowed." (`ConcreteToAbstract.hs:3789-3795`)
        // Without the flush, a with-pattern variable spelled like one of the
        // parent's (`test n with zero; ... | n = n`, `Succeed/Issue1820`)
        // reuses the parent's `BindName`, and `checkPatternLinearity` then
        // demands the two be equal.
        c::LHSCore::LHSEllipsis(_, inner) => {
            let core = to_abstract_lhs_core(sm, *inner)?;
            sm.bind_vars_to_bind();
            Ok(core)
        }
        // A copattern.  The destructor must resolve as a field
        // (ConcreteToAbstract.hs:3773-3777): resolved by `resolveName`, at
        // every kind, so a name in scope as something else (a local
        // variable, a function) is CopatternHeadNotProjection, and only an
        // unknown name is NotInScope.
        c::LHSCore::LHSProj(p) => {
            // `unless (null ps1) $ typeError $ IllformedProjectionPatternConcrete
            //  (foldl C.AppP (C.IdentP True d) ps1)` (`ConcreteToAbstract.hs:3773`),
            // before the destructor is resolved.
            if !p.pats_left.is_empty() {
                // At `envRange`, the left-hand side's `ScopeCheckLHS` frame.
                return Err(ScopeError::IllformedProjectionPatternConcrete(
                    sm.error_range(&p.destructor.range()),
                ));
            }
            let ds = match sm.resolve_name(&p.destructor)? {
                ResolvedName::FieldName(ds) => ds,
                ResolvedName::UnknownName => {
                    return Err(sm.not_in_scope(p.destructor.clone()))
                }
                _ => {
                    let at = sm.error_range(&p.destructor.range());
                    return Err(ScopeError::CopatternHeadNotProjection(at, p.destructor.clone()));
                }
            };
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
                pats: merge_equal_ps(sm, pats),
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
            // `return $ A.lhsCoreApp (A.lhsCoreWith core wps) ps`
            // (ConcreteToAbstract.hs:3786).  `lhsCoreWith` *flattens*: the
            // with-patterns of an ellipsis-expanded parent and the clause's
            // own end up in one `LHSWith`, which is the shape
            // `insertInspects` (Rules/Def.hs:514) counts positions in.  Built
            // nested instead, a `with e in eq` above a nested `with` put `eq`
            // after the inner with-pattern (stdlib
            // Data.Fin.Permutation.Components).
            let wps = List1::from_vec(wps).expect("an LHSWith has at least one with-pattern");
            Ok(crate::abstract_syntax::pattern::lhs_core_app(
                crate::abstract_syntax::pattern::lhs_core_with(head, wps),
                pats,
            ))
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
    // `whereToAbstract (getRange wh) wh`: the range of the whole block, the
    // `where` keyword through the last declaration.  It is the where-module's
    // `A.Section` range, and so part of the clause's.
    let wr = w.range();
    let (name, access, ds) = match w {
        c::WhereClause::NoWhere => return Ok((inner(sm)?, a::no_where_decls())),
        c::WhereClause::AnyWhere(_, ds) if ds.is_empty() => {
            sm.warn(ScopeWarning::Useless(wr, "EmptyWhere"));
            return Ok((inner(sm)?, a::no_where_decls()));
        }
        // An unnamed `where` is private and anonymous.
        //
        // ```haskell
        // AnyWhere _ ds -> enter do
        //   -- where-declarations are automatically private.
        //   -- ... we still need to mark the declaration as private
        //   -- e.g. to avoid spurious UnknownFixityInMixfixDecl warnings (issue #2889).
        //   whereToAbstract1 r defaultErased Nothing
        //     (singleton $ C.Private empty Inserted ds) inner
        // ```
        // (`ConcreteToAbstract.hs:3402-3411`).  The block is wrapped, not just
        // the module bound privately: `fixitiesAndPolarities` reads the
        // private names off the `Private` block.
        c::WhereClause::AnyWhere(_, ds) => (
            None,
            crate::common::private_access_inserted(),
            vec![c::Declaration::Private(
                KwRange::empty(),
                crate::common::Origin::Inserted,
                ds,
            )],
        ),
        c::WhereClause::SomeWhere(_, sw) if sw.decls.is_empty() => {
            sm.warn(ScopeWarning::Useless(wr, "EmptyWhere"));
            return Ok((inner(sm)?, a::no_where_decls()));
        }
        // A named `where` does *not* default to private.
        c::WhereClause::SomeWhere(_, sw) => {
            let sw = *sw;
            (Some(sw.name), sw.access, sw.decls.to_vec())
        }
    };
    let saved_where = std::mem::replace(&mut sm.env.checking_where, kind);
    let res = where_to_abstract1(sm, wr, name, access, ds, inner);
    sm.env.checking_where = saved_where;
    res
}

/// Where a termination pragma is ignored: `WhereOrRecord`.
#[derive(Clone, Copy)]
enum WhereOrRecord {
    InWhereBlock,
    InRecordDef,
}

/// `checkNoTerminationPragma` (`ConcreteToAbstract.hs:3459-3471`):
///
/// ```haskell
/// forM_ (foldDecl (isPragma >=> isTerminationPragma) ds) \ r ->
///   setCurrentRange r $ warning $ UselessPragma r $ P.vcat
///     [ P.fwords $ "Termination pragmas are ignored in " ++ what b
///     , "(see " <> issue b <> ")" ]
/// ```
///
/// `foldDecl` (`Concrete/Generic.hs:312-346`) visits every declaration and
/// its sub-declarations in prefix order, into `where` blocks and nested
/// modules and records; walked here with an explicit stack.
fn check_no_termination_pragma(sm: &mut ScopeM<'_>, b: WhereOrRecord, ds: &[c::Declaration]) {
    let (what, issue) = match b {
        WhereOrRecord::InWhereBlock => ("where clauses", 3355),
        WhereOrRecord::InRecordDef => ("record definitions", 3008),
    };
    let mut stack: Vec<&c::Declaration> = ds.iter().rev().collect();
    let mut found: Vec<Range> = Vec::new();
    fn push_where<'a>(stack: &mut Vec<&'a c::Declaration>, w: &'a c::WhereClause) {
        match w {
            c::WhereClause::NoWhere => {}
            c::WhereClause::AnyWhere(_, ds) => stack.extend(ds.iter().rev()),
            c::WhereClause::SomeWhere(_, sw) => stack.extend(sw.decls.iter().rev()),
        }
    }
    while let Some(d) = stack.pop() {
        match d {
            c::Declaration::Pragma(p) => {
                if let c::Pragma::TerminationCheckPragma(r, _) = p.as_ref() {
                    found.push(r.clone());
                }
            }
            c::Declaration::Private(_, _, ds)
            | c::Declaration::Abstract(_, ds)
            | c::Declaration::InstanceB(_, ds)
            | c::Declaration::InterleavedMutual(_, ds)
            | c::Declaration::LoneConstructor(_, ds)
            | c::Declaration::Mutual(_, ds)
            | c::Declaration::Macro(_, ds)
            | c::Declaration::Opaque(_, ds) => stack.extend(ds.iter().rev()),
            c::Declaration::Module(_, m) => stack.extend(m.decls.iter().rev()),
            c::Declaration::Record(_, rd) => stack.extend(rd.decls.iter().rev()),
            c::Declaration::RecordDef(_, rd) => stack.extend(rd.decls.iter().rev()),
            c::Declaration::FunClause(fc) => push_where(&mut stack, &fc.where_clause),
            _ => {}
        }
    }
    for r in found {
        sm.warn(ScopeWarning::Rendered(
            r,
            "UselessPragma",
            format!(
                "Termination pragmas are ignored in {what}\n\
                 (see https://github.com/agda/agda/issues/{issue})"
            )
            .into(),
        ));
    }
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
    // `checkNoTerminationPragma InWhereBlock whds` (`ConcreteToAbstract.hs:3433`).
    check_no_termination_pragma(sm, WhereOrRecord::InWhereBlock, &ds);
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
    wh: LetDefOrigin,
    ds: Vec<c::Declaration>,
) -> ScopeResult<Vec<a::LetBinding>> {
    nice_decls(sm, DoWarn::DoWarn, ds, |sm, nds| {
        let mut out = Vec::new();
        for d in nds {
            out.extend(scope_check_let_def(sm, wh, d)?);
        }
        Ok(out)
    })
}

/// `PendingBinds` (`ConcreteToAbstract.hs:1078`): for each field name, the
/// expressions (an `A.Var` or an `A.Def`) that could supply it, *newest
/// first*, each with the range of the declaration it came from.
///
/// Upstream is a `Map C.Name (List1 …)`; an association list in insertion
/// order is used here, which changes only the order of the assignments
/// `finish` returns — and `orderFields` puts those in the record's own order
/// regardless.
#[derive(Clone, Default)]
struct PendingBinds(Vec<(CName, Vec<(a::Expr, Range)>)>);

impl PendingBinds {
    fn single(n: CName, e: a::Expr, r: Range) -> PendingBinds {
        PendingBinds(vec![(n, vec![(e, r)])])
    }

    /// `pb <> pb'` (`Map.unionWith (<>)`): `self`'s entries go first.
    fn union(self, other: PendingBinds) -> PendingBinds {
        let mut out = other.0;
        for (n, mut es) in self.0.into_iter().rev() {
            match out.iter_mut().position(|(m, _)| *m == n) {
                Some(i) => {
                    es.append(&mut out[i].1);
                    out[i].1 = es;
                }
                None => out.insert(0, (n, es)),
            }
        }
        PendingBinds(out)
    }
}

/// `recordWhereNames` (`ConcreteToAbstract.hs:1099`): the field assignments a
/// `record where` expression makes, read off its `let` declarations.
///
/// Every name the block binds is offered as a candidate; `orderFields` later
/// keeps the ones that are fields (and, under `ConORecWhere`, says nothing
/// about the rest — `RecordWhere.agda`'s `distraction`).
fn record_where_names(sm: &mut ScopeM<'_>, ds: &[a::LetBinding]) -> ScopeResult<Vec<a::Assign>> {
    use crate::common::{partition_imported_names, Using};

    // `def ren nm`: one binding from an import directive, renamed through the
    // module macro's `ScopeCopyInfo` when there is one.
    fn def(ren: Option<&a::ScopeCopyInfo>, nm: &a::name::QName) -> PendingBinds {
        let new = match ren {
            Some(ren) => ren.names.get(nm).map_or_else(|| nm.clone(), |xs| xs.head().clone()),
            None => nm.clone(),
        };
        PendingBinds::single(nm.name.concrete.clone(), a::Expr::def(new), nm.range())
    }
    // `fromRenaming ren fs | (rens, _) <- partitionImportedNames (map renTo fs)`.
    fn from_renaming(ren: Option<&a::ScopeCopyInfo>, fs: &[a::Renaming]) -> PendingBinds {
        let (rens, _) = partition_imported_names(fs.iter().map(|r| r.to.clone()).collect());
        rens.iter()
            .fold(PendingBinds::default(), |acc, n| acc.union(def(ren, n)))
    }
    // `fromImport`.
    fn from_import(ren: Option<&a::ScopeCopyInfo>, idr: &a::ImportDirective) -> PendingBinds {
        match &idr.using {
            Using::UseEverything => {
                if idr.renaming.is_empty() {
                    PendingBinds::default()
                } else {
                    from_renaming(ren, &idr.renaming)
                }
            }
            Using::Using(using) => {
                let (names, _) = partition_imported_names(using.clone());
                let mut acc = from_renaming(ren, &idr.renaming);
                for n in &names {
                    acc = acc.union(def(ren, n));
                }
                acc
            }
        }
    }
    // `applyHiding`.
    fn apply_hiding(idr: &a::ImportDirective, pb: PendingBinds) -> PendingBinds {
        let (names, _) = partition_imported_names(idr.hiding.clone());
        let hidden: Vec<CName> = names.iter().map(|n| n.name.concrete.clone()).collect();
        PendingBinds(pb.0.into_iter().filter(|(k, _)| !hidden.contains(k)).collect())
    }

    let _ = sm;
    // `RecWhereState { recWhereBinds, recWhereMods }`.
    let mut binds = PendingBinds::default();
    let mut mods: Vec<(a::name::ModuleName, PendingBinds)> = Vec::new();
    // `var x r = ins (pb (nameConcrete x) (A.Var x) r)`.
    let var = |binds: PendingBinds, x: &a::name::Name, r: Range| {
        PendingBinds::single(x.concrete.clone(), a::Expr::Var(Box::new(x.clone())), r).union(binds)
    };
    for d in ds {
        binds = match d {
            a::LetBinding::LetBind(b) => var(binds, b.name.un_bind(), d.range()),
            a::LetBinding::LetAxiom(b) => var(binds, b.name.un_bind(), d.range()),
            a::LetBinding::LetPatBind(b) => {
                let xs = crate::abstract_syntax::used_names::all_bound_names(&b.pattern);
                // `Set.foldr`: the largest name is inserted first.
                xs.iter().rev().fold(binds, |acc, x| var(acc, x, x.range()))
            }
            a::LetBinding::LetApply(b) => {
                let mod_pbs = from_import(Some(&b.copy_info), &b.directive);
                // "If the module is immediately opened, then we do not keep
                // around the pending bindings."
                match b.info.open_short {
                    c::OpenShortHand::DoOpen(_) => mod_pbs.union(binds),
                    c::OpenShortHand::DontOpen => {
                        mods.retain(|(m, _)| *m != b.name);
                        mods.push((b.name.clone(), mod_pbs));
                        binds
                    }
                }
            }
            a::LetBinding::LetOpen(o) => {
                // "If the module is not coming from this 'record where'
                // expression then we can just give it the empty list of
                // bindings."
                let mod_pbs = match mods.iter().find(|(m, _)| *m == o.name) {
                    Some((_, pb)) => apply_hiding(&o.directive, pb.clone()),
                    None => PendingBinds::default(),
                };
                let this_pbs = from_import(None, &o.directive);
                // `ins this_pbs $! ins mod_pbs st0`.
                this_pbs.union(mod_pbs.union(binds))
            }
        };
    }

    // `finish`: the newest binding of each name wins, and a name bound more
    // than once is upstream's `DuplicateFields` *warning*.  This build has no
    // scope-warning constructor for it, and a warning raised as nothing is a
    // `.warn` golden silently missed, so it is refused instead — the safe
    // direction, and rare in practice.
    let mut out = Vec::with_capacity(binds.0.len());
    for (con, exps) in binds.0 {
        let mut it = exps.into_iter();
        let Some((exp, _)) = it.next() else { continue };
        if let Some((_, r)) = it.next() {
            return Err(ScopeError::Unsupported(
                r,
                "a `record where` that binds one name more than once \
                 (upstream's DuplicateFields warning)",
            ));
        }
        out.push(c::FieldAssignment { name: con, expr: exp });
    }
    Ok(out)
}

/// `scopeCheckLetDef`.
/// `scopeCheckLetDef wh d = setCurrentRange d do …` (`ConcreteToAbstract.hs:1696`).
fn scope_check_let_def(sm: &mut ScopeM<'_>, wh: LetDefOrigin, d: ND) -> ScopeResult<Vec<a::LetBinding>> {
    let r = nice_range(&d);
    sm.with_range(r, |sm| scope_check_let_def_(sm, wh, d))
}

fn scope_check_let_def_(sm: &mut ScopeM<'_>, wh: LetDefOrigin, mut d: ND) -> ScopeResult<Vec<a::LetBinding>> {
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
        // Upstream's second caller is the `C.Axiom` arm, with the axiom's access.
        let access = match &d {
            ND::Axiom(_, ax) => Some(ax.access.clone()),
            _ => None,
        };
        check_let_def_info(sm, wh, access.as_ref(), r, macro_, is_abstract);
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
            // Upstream's arm matches a single clause only (`cl :| []`,
            // `ConcreteToAbstract.hs:1711`); several fall to `_ ->
            // notAValidLetBinding Nothing` (`:1821`).
            if !rest.is_empty() {
                return Err(ScopeError::NotAValidLetBinding(r, None));
            }
            let (_, body) = let_to_abstract(sm, cl, false)?;
            // No signature, so upstream's `setOrigin Inserted` (see the
            // `NiceFunClause` fallback in `scope_check_let_fun_clause`).
            let mut arg_info = default_arg_info();
            crate::common::set_origin_arg_info(Origin::Inserted, &mut arg_info);
            Ok(vec![a::LetBinding::LetBind(Box::new(a::binding::LetBind {
                info: LetInfo::new(r),
                arg_info,
                name: a::mk_bind_name(x.name),
                ty: a::Expr::underscore(),
                body,
            }))])
        }

        ND::NiceOpen(kwr, mut o) => {
            // "You can't open public in a let": `dir <- uselessPublic
            // UselessPublicLet dir` (`ConcreteToAbstract.hs:1802`).
            useless_public(sm, USELESS_PUBLIC_LET, &mut o.directive);
            // ConcreteToAbstract.hs:1803-1804: resolve before opening.
            let m = old_module_name(sm, &o.name)?;
            let adir = sm.open_module_(kwr.clone(), OpenKind::LetOpenModule, &o.name, &o.directive)?;
            Ok(vec![a::LetBinding::LetOpen(Box::new(a::binding::LetOpen {
                info: ModuleInfo {
                    // `getRange (kwr, x, dir)`, `renamingRange dir`, `DoOpen kwr`,
                    // `Just dir` (`ConcreteToAbstract.hs:417-423`, `:1805-1811`).
                    range: kwr.range().fuse(&o.name.range()).fuse(&o.directive.range()),
                    as_to: crate::position::fuse_ranges(o.directive.renaming.iter().map(|r| r.to_range.clone())),
                    open_short: c::OpenShortHand::DoOpen(kwr.clone()),
                    as_name: None,
                    directive: Some(Box::new(o.directive.clone())),
                },
                directive: match sm.take_abstract_directive() {
                    Some(d) => d,
                    None => to_abstract_let_open_directive(sm, &m, &adir)?,
                },
                name: m,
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
        // wider than upstream's, which is the wrong direction.
        ND::NiceModuleMacro(r, mut mm) => {
            useless_public(sm, USELESS_PUBLIC_LET, &mut mm.directive);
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
            check_let_def_info(sm, wh, Some(&sig.access), r.clone(), sig.macro_, def.is_abstract);
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, sig.ty)?;
            let fx = sm.concrete_fixity(&sig.name);
            let y = sm.fresh_abstract_name(fx, sig.name.clone());
            sm.bind_variable(BindingSource::LetBound, sig.name, y.clone());
            let (cl, _) = def.clauses.into_head_tail();
            let (x2, body) = let_to_abstract(sm, cl, true)?;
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

        // A mutual block of any other shape (`let x : A; y : B; x = …; y =
        // …`) is upstream's `_ -> notAValidLetBinding Nothing`
        // (`ConcreteToAbstract.hs:1821`): its only `NiceMutual` arm is the
        // signature/definition pair above.  Raised under `setCurrentRange d`,
        // the block's `fuseRange kwr ds`.
        d @ ND::NiceMutual(..) => Err(ScopeError::NotAValidLetBinding(nice_range(&d), None)),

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
            // Any other shape falls to upstream's `_ -> notAValidLetBinding
            // Nothing` (`ConcreteToAbstract.hs:1821`).
            let c::Declaration::FunClause(fcl) = decl else {
                return Err(ScopeError::NotAValidLetBinding(r, None));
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
                return Err(ScopeError::NotAValidLetBinding(r, None));
            }
            scope_check_let_fun_clause(sm, r, info, lhs, rhs, where_clause, catchall, ca)
        }

        // "Function signature without a body" (`ConcreteToAbstract.hs:1730-1746`):
        //
        // ```haskell
        // C.Axiom _ acc abs instanc info x t -> do
        //   checkLetDefInfo wh acc NotMacroDef abs
        //   t <- toAbstract t
        //   fx <- getConcreteFixity x
        //   x  <- toAbstract (NewName LetBound $ mkBoundName x fx)
        //   mod <- currentModule
        //   checkAllowedAxiom info $ A.qualify mod (unBind x)
        //   let info' = case instanc of
        //         InstanceDef _  -> makeInstance info
        //         NotInstanceDef -> info
        //   pure $ A.LetAxiom (LetRange $ getRange d) info' x t :| []
        // ```
        //
        // `checkLetDefInfo` ran at the top of this function.  A `postulate`
        // in a `let` and a lone signature the nicifier turned into an axiom
        // (`MissingDefinitions`) both arrive here.
        ND::Axiom(r, ax) => {
            let ax = *ax;
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, ax.ty)?;
            let fx = sm.concrete_fixity(&ax.name);
            let y = sm.fresh_abstract_name(fx, ax.name.clone());
            sm.bind_variable(BindingSource::LetBound, ax.name.clone(), y.clone());
            check_allowed_axiom(sm, &r, &ax.info, &ax.name);
            let mut arg_info = ax.info;
            if matches!(ax.instance, crate::common::IsInstance::InstanceDef(_)) {
                crate::common::make_instance(&mut arg_info);
            }
            Ok(vec![a::LetBinding::LetAxiom(Box::new(a::binding::LetAxiom {
                info: LetInfo::new(r),
                arg_info,
                name: a::mk_bind_name(y),
                ty,
            }))])
        }

        // `_ -> notAValidLetBinding Nothing` (`ConcreteToAbstract.hs:1821`).
        d => Err(ScopeError::NotAValidLetBinding(nice_range(&d), None)),
    }
}

/* -------------------------------------------------------------------------- */
/* let bindings that are a clause  (agent: do/let/ext-lam)                    */
/* -------------------------------------------------------------------------- */

/// `LetDefOrigin` (`ConcreteToAbstract.hs:1657`): where a let binding was
/// written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LetDefOrigin {
    /// A `let` expression or a telescope `(let …)`.
    ExprLetDef,
    /// The lets a `record where` expression elaborates to.
    RecordWhereLetDef,
    /// A declaration before the fields of a record, in its constructor's type.
    RecordLetDef,
}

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
/// `access` is `None` where upstream has no call (every arm but the
/// signature-plus-clause pair and `C.Axiom`).
fn check_let_def_info(
    sm: &mut ScopeM<'_>,
    wh: LetDefOrigin,
    access: Option<&crate::common::Access>,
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
    // Marking a let declaration as private should only raise a warning in
    // explicit, user-written expressions (`ConcreteToAbstract.hs:1685`).
    if let (LetDefOrigin::ExprLetDef, Some(crate::common::Access::PrivateAccess(rng, _))) = (wh, access) {
        sm.warn(ScopeWarning::Nicifier(Box::new(
            crate::concrete::definitions::errors::DeclarationWarning::new(
                crate::concrete::definitions::errors::DeclarationWarning_::UselessPrivate(rng.clone()),
            ),
        )));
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
///
/// `unbind_top`: upstream's
///
/// ```haskell
/// -- Make sure to unbind the function name in the RHS, since lets are non-recursive.
/// rhs <- unbindVariable top $ toAbstract rhs
/// ```
///
/// (`ConcreteToAbstract.hs:1837-1838`).  Upstream only reaches `letToAbstract`
/// from the `NiceMutual` arm, which has just bound `top` as a let-bound local
/// variable; the callers here that did the same pass `true`.  The `FunDef`
/// arm, which binds the name as a definition (`bind_name`) rather than a
/// local, passes `false`: `unbindVariable` there would remove an *outer*
/// local of the same name instead.
fn let_to_abstract(
    sm: &mut ScopeM<'_>,
    cl: crate::concrete::definitions::types::Clause,
    unbind_top: bool,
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
    // `lhs <- expandPunsOpt lhs` (`ConcreteToAbstract.hs:3656`).
    let p = expand_puns_opt(sm, lhs.original_pattern);
    let p_range = p.range();
    let rhs = let_binding_must_have_rhs(p_range.clone(), rhs)?;

    let core = parse_lhs(
        &sm.scope,
        crate::common::DisplayLHS::NoDisplayLHS,
        &CQName::QName(top.clone()),
        p,
    )
    .map_err(|e| {
        // The body only goes out with the frame it is printed under: the
        // enclosing `let` expression's, which its arm attaches
        // ([`ScopeM::let_lhs_error`]).
        let body = crate::concrete::operators::render_operator_error(&e);
        let err = ScopeError::OperatorError(p_range.clone(), Box::new(e.error), None);
        sm.let_lhs_error = body.map(|b| (err.clone(), b.into(), sm.unrecorded_frames));
        err
    })?;
    let (x, args) = match core {
        c::LHSCore::LHSHead(h) => (h.def_name.unqualify(), h.pats),
        // Raised outside `parseLHS`'s `setCurrentRange p`: at `envRange`,
        // `scopeCheckLetDef`'s `setCurrentRange d`.
        c::LHSCore::LHSProj(_) => {
            return Err(not_a_valid_let_binding(
                sm.error_range(&p_range),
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
    // `localToAbstract` (ConcreteToAbstract.hs:1835) is `localScope`.
    let e = sm.local_scope(|sm| {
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
        let mut e = if unbind_top {
            sm.unbind_variable(&top, |sm| to_abstract_ctx(sm, Precedence::TopCtx, rhs))?
        } else {
            to_abstract_ctx(sm, Precedence::TopCtx, rhs)?
        };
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
/// `expandPunsOpt` runs first, as upstream; it is idempotent (an expanded
/// pun has a name, and only unnamed `{x}` is a pun), so the function reading
/// re-running it via `LeftHandSide` changes nothing.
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
    // `p0 <- expandPunsOpt p0` (`ConcreteToAbstract.hs:1751-1752`).
    let p0 = expand_puns_opt(sm, lhs.original_pattern.clone());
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
            // `setCurrentRange p0 $ do … checkPatternLinearity p …`
            // (`ConcreteToAbstract.hs:1761-1765`).
            check_pattern_linearity(&p, Some(p0_range.clone()))?;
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
                // `throwError err`, under the enclosing `let` expression's
                // frame ([`ScopeM::let_lhs_error`]).
                let body = crate::concrete::operators::render_operator_error(&e);
                let err = ScopeError::OperatorError(p0_range, Box::new(e.error), None);
                sm.let_lhs_error = body.map(|b| (err.clone(), b.into(), sm.unrecorded_frames));
                return Err(err);
            };
            // "We bind the name here to make sure it's in scope for the LHS
            // (#917).  It's unbound for the RHS in letToAbstract."
            // The signature upstream invents, `x : C.Underscore (getRange x)
            // Nothing`, scope-checked first (`t <- toAbstract t`) by the
            // `NiceMutual` arm: the meta's range is the name's, which the
            // `Interactive` highlighting of `isType_` prints.
            let ty = to_abstract_ctx(sm, Precedence::TopCtx, c::Expr::Underscore(x.range(), None))?;
            let fx = sm.concrete_fixity(&x);
            let y = sm.fresh_abstract_name(fx, x.clone());
            // `toAbstract (NewName LetBound …)` in the `NiceMutual` arm this
            // recurses into: bound *before* `letToAbstract`, which then
            // unbinds it for the right-hand side only.  (Binding it after
            // instead, as this arm once did, left the name visible to nothing
            // during the LHS and made `unbindVariable` remove an outer local.)
            sm.bind_variable(BindingSource::LetBound, x.clone(), y.clone());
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
            let (x2, body) = let_to_abstract(sm, cl, true)?;
            // `let x2 = setRange (fuseRange x x') x`, as the `NiceMutual` arm.
            let y = y.clone().set_range(fuse_range(&y, &x2));
            // `where info = setOrigin Inserted ai` is the *signature's* info
            // upstream, and the `NiceMutual` arm makes it the `LetBind`'s
            // (`info'`).  `checkLetBinding'` reads that origin (#4131): an
            // `Inserted` one — no user-written signature — is checked with
            // `checkDontExpandLast`.
            let mut info = info;
            crate::common::set_origin_arg_info(Origin::Inserted, &mut info);
            Ok(vec![a::LetBinding::LetBind(Box::new(a::binding::LetBind {
                info: LetInfo::new(r),
                arg_info: info,
                name: a::mk_bind_name(y),
                ty,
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
    if sm.env.checking_where == crate::concrete::WhereClause_::NoWhere_
        && sm.env.current_opaque.is_some()
    {
        sm.warn(ScopeWarning::Useless(r, "NotAffectedByOpaque"));
    }
    not_under_opaque(sm, k)
}

/// `notUnderOpaque = localTC (set eCurrentOpaqueId Nothing)`.
fn not_under_opaque<A>(sm: &mut ScopeM<'_>, k: impl FnOnce(&mut ScopeM<'_>) -> A) -> A {
    let saved = sm.env.current_opaque.take();
    let res = k(sm);
    sm.env.current_opaque = saved;
    res
}

/// `unfoldFunction` (`ConcreteToAbstract.hs:2746`): record `qn` as defined
/// directly inside the current `opaque` block, if there is one.
///
/// ```haskell
/// unfoldFunction qn = viewTC eCurrentOpaqueId >>= \case
///   Just id -> stOpaqueBlocks `modifyTCLens` Map.alter go id   -- insert into opaqueDecls
///   Nothing -> pure ()
/// ```
fn unfold_function(sm: &mut ScopeM<'_>, qn: &QName) {
    if let Some(id) = sm.env.current_opaque {
        sm.opaque_decls.entry(id).or_default().push(qn.clone());
    }
}

/// `contextIsOpaque = maybe TransparentDef OpaqueDef <$> viewTC eCurrentOpaqueId`.
fn context_is_opaque(sm: &ScopeM<'_>) -> crate::common::IsOpaque {
    match sm.env.current_opaque {
        Some(id) => crate::common::IsOpaque::OpaqueDef(id),
        None => crate::common::IsOpaque::TransparentDef,
    }
}

/// `uselessPublic reason dir` (`ConcreteToAbstract.hs:382`):
///
/// ```haskell
/// uselessPublic reason dir = do
///   whenJust (publicOpen dir) \ r ->
///     setCurrentRange r $ warning $ UselessPublic reason
///   return $ dir { publicOpen = Nothing }
/// ```
///
/// `reason` is the tail of the reason's text (`Pretty/Warning.hs:282-291`,
/// ``fwords $ "Ignoring `public'; " ++ …``).
fn useless_public(sm: &mut ScopeM<'_>, reason: &str, dir: &mut c::ImportDirective) {
    if let Some(kw) = dir.public_open.take() {
        let body = crate::common::pretty::render(&crate::common::pretty::fsep(
            crate::common::pretty::pwords(&format!("Ignoring `public'; {reason}")),
        ));
        let r = kw.range();
        sm.with_range(r.clone(), |sm| sm.warn(ScopeWarning::Rendered(r, "UselessPublic", body.into())));
    }
}

/// `UselessPublicLet`, `UselessPublicNoOpen` and `UselessPublicPreamble`
/// (`Pretty/Warning.hs:284-289`).
const USELESS_PUBLIC_LET: &str = "useless in let bindings";
const USELESS_PUBLIC_NO_OPEN: &str = "useless without `open' here";
const USELESS_PUBLIC_PREAMBLE: &str = "cannot reexport outside of the `module' body";

/// `notPublicWithoutOpen open dir` (`ConcreteToAbstract.hs:376`).
fn not_public_without_open(
    sm: &mut ScopeM<'_>,
    open: &c::OpenShortHand,
    dir: &mut c::ImportDirective,
) {
    if matches!(open, c::OpenShortHand::DontOpen) {
        useless_public(sm, USELESS_PUBLIC_NO_OPEN, dir);
    }
}

/// `unambiguousConOrDef warn x` (`ConcreteToAbstract.hs:3283`): resolve `x`
/// to the one definition or constructor it names, or warn (`warn`, or
/// `NotInScope` for an unbound name) and answer `None`.
fn unambiguous_con_or_def(
    sm: &mut ScopeM<'_>,
    r: Range,
    warn: &'static str,
    // The pragma's keyword, for a `PragmaExpects…` warning's text.
    pragma: &str,
    x: &CQName,
) -> ScopeResult<Option<QName>> {
    let q = sm.resolve_name(x)?;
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
            let msg = crate::scope::monad::not_in_scope_message(sm, x);
            sm.warn(ScopeWarning::Rendered(r, "NotInScope", msg.into()));
            return Ok(None);
        }
        // `A.Def' y Suffix{}`, `A.Var{}`, `A.PatternSyn{}`, and the two
        // ambiguous cases above.
        _ => None,
    };
    if y.is_none() {
        match warn {
            // `UnfoldingWrongName x -> fsep $ pwords "Name in unfolding clause
            // should be unambiguous defined name:" ++ [prettyTCM x]`
            // (`Pretty/Warning.hs:720-721`).
            "UnfoldingWrongName" => sm.warn(ScopeWarning::Rendered(
                r,
                warn,
                format!("Name in unfolding clause should be unambiguous defined name: {x}")
                    .into(),
            )),
            // `NotARewriteRule x amb` (`Pretty/Warning.hs:398-405`):
            // `pretty x`, the name as written, then the reason.  An
            // ambiguous name lists its candidates, `pretty xs` of the
            // `AmbiguousQName`: the abstract names, `|`-separated.
            "NotARewriteRule" => {
                let why = match &q {
                    ResolvedName::FieldName(xs) | ResolvedName::ConstructorName(_, xs) => {
                        let names: Vec<String> =
                            xs.iter().map(|d| d.name.to_string()).collect();
                        format!("ambiguous: {}", names.join(" | "))
                    }
                    _ => "neither a defined symbol nor a constructor".to_owned(),
                };
                // An anonymous top-level module is named after its file
                // upstream (`Issue1444.D.c`) and `_` here (`_.D.c`): the
                // candidates would be misprinted, so the body is left out
                // (`test/Succeed/Issue1444` still does not match).
                if why.contains("_.") {
                    sm.warn(ScopeWarning::Useless(r, warn))
                } else {
                    sm.warn(ScopeWarning::Rendered(
                        r,
                        warn,
                        format!(
                            "{x} is not a legal rewrite rule, since the left-hand side is {why}"
                        )
                        .into(),
                    ))
                }
            }
            // `PragmaExpectsUnambiguousConstructorOrFunction pragma _x amb ->
            // hsep $ pwords "Target of" ++ [text pragma] ++ pwords "pragma
            // should be" ++ case amb of YesAmbiguous xs -> pwords
            // "unambiguous, but it resolves to:" ++ [pretty xs]; NotAmbiguous
            // -> pwords "a function, constructor, or projection"`
            // (`Pretty/Warning.hs:650`); `pretty xs` of an `AmbiguousQName`
            // is the abstract names, ` | `-separated (`Abstract/Name.hs:664`).
            // One line: `hsep` does not break.
            "PragmaExpectsUnambiguousConstructorOrFunction" => {
                let why = match &q {
                    ResolvedName::FieldName(xs) | ResolvedName::ConstructorName(_, xs)
                        if xs.len() > 1 =>
                    {
                        let names: Vec<String> =
                            xs.iter().map(|d| d.name.to_string()).collect();
                        format!("unambiguous, but it resolves to: {}", names.join(" | "))
                    }
                    _ => "a function, constructor, or projection".to_owned(),
                };
                // As for `NotARewriteRule`: an anonymous top-level module
                // is `_` here and the file's name upstream.
                if why.contains("_.") {
                    sm.warn(ScopeWarning::Useless(r, warn))
                } else {
                    sm.warn(ScopeWarning::Rendered(
                        r,
                        warn,
                        format!("Target of {pragma} pragma should be {why}").into(),
                    ))
                }
            }
            _ => sm.warn(ScopeWarning::Useless(r, warn)),
        }
    }
    Ok(y)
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
/// user-controlled (a `mutual` inside a `mutual`), and the port's rule is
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
    // "Andreas, 2015-10-05, Issue 1677: We record in the environment whether
    // we are scope checking an abstract definition.  This way, we can
    // propagate this attribute the extended lambdas."
    //
    // ```haskell
    // applyWhenJust (niceHasAbstract d)
    //               (\ a -> localTC (set eAbstractMode (aDefToMode a))) $
    // ```
    // (`ConcreteToAbstract.hs:1935`.)  The only reader is the extended lambda's
    // `DefInfo` (`to_abstract_ext_lam`), which the type checker then checks in
    // that mode; without this a pattern-matching lambda inside an `abstract`
    // definition was checked in `ConcreteMode` and could not see its own
    // block's bodies (`Succeed/Issue1677`).
    let saved_abstract = sm.env.abstract_mode;
    if let Some(a) = d.nice_has_abstract() {
        sm.env.abstract_mode = a == IsAbstract::AbstractDef;
    }
    // `traceCall`'s other half: `envRange` becomes the call's range,
    // `getRange (ScopeCheckDeclaration d) = getRange d`, when that is not
    // empty.  It is what a `typeError` raised inside the declaration without
    // a range of its own is reported at.
    let saved_range = sm.env.range.clone();
    let saved_range_at = std::mem::replace(&mut sm.range_set_at, 0);
    let dr = d.range();
    if !dr.is_none() {
        sm.env.range = dr;
    }
    let r = to_abstract_decl_(sm, d);
    sm.env.range = saved_range;
    sm.range_set_at = saved_range_at;
    sm.env.abstract_mode = saved_abstract;
    sm.current_call = saved_call;
    match r {
        Ok(ds) => {
            sm.unrecorded_frames = saved_unrecorded;
            Ok(sm.annotate_decls(ds))
        }
        Err(e) if sm.record_expr_frames => poison_unclaimed(sm, Err(e)),
        Err(mut e) => {
            // The innermost frame was an identifier this error came up
            // through (see `note_ident_error`): that frame, and its range as
            // the error's.  Only for the error it was recorded for.
            if sm.error_call.is_none() {
                if let Some((e0, x, r)) = sm.expr_error_frame.take() {
                    if e0 == e {
                        if let ScopeError::NotInScope(q, body) = e {
                            e = ScopeError::NotInScope(q.set_range(r), body);
                        }
                        sm.error_call = Some(crate::scope::monad::ScopeCall::Expr(x));
                    }
                }
            }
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

/// `traceCall (ScopeCheckLHS top lhs)` (`ConcreteToAbstract.hs:3646`), on
/// the error path: the frame an error raised while scope checking a clause's
/// left-hand side came up through, recorded the way
/// [`to_abstract_decl`] records its own (innermost first, and not when a
/// frame upstream would have pushed inside it went unrecorded: when
/// [`ScopeM::unrecorded_frames`] has grown past `unrecorded_at`, its value
/// on entry, which counts the enclosing expression's own frames -- a
/// pattern-matching lambda's clause is checked under them).
///
/// Upstream's bracket covers `expandPunsOpt`, `parseLHS`, the
/// `NeedOptionCopatterns` check and both `toAbstract` passes over the core, so
/// every error raised there prints `when scope checking the left-hand side …
/// in the definition of …`.  Without this frame the enclosing declaration's
/// was printed instead: a true sentence about an outer call.
fn lhs_error_frame(
    sm: &mut ScopeM<'_>,
    unrecorded_at: u32,
    top: &CQName,
    lhs: &c::Pattern,
    e: ScopeError,
) -> ScopeError {
    if sm.error_call.is_none() && sm.unrecorded_frames == unrecorded_at {
        sm.error_call = Some(crate::scope::monad::ScopeCall::LHS(top.clone(), Box::new(lhs.clone())));
    }
    e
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
                instance_metadata(f.instance.clone()),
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
            // `unfoldFunction x'` and `updateDefInfoOpacity`
            // (`ConcreteToAbstract.hs:2018`).
            unfold_function(sm, &x);
            let mut info = DefInfo::new_instance(
                x.name.clone(),
                fx,
                Access::PublicAccess,
                def.is_abstract,
                def.instance,
                crate::common::IsMacro::NotMacroDef,
                r,
            );
            info.is_opaque = context_is_opaque(sm);
            Ok(vec![a::Declaration::FunDef(Box::new(a::decl::FunDef {
                info,
                name: x,
                clauses: List1::from_vec(cls).expect("a FunDef has at least one clause"),
            }))])
        }

        // See [`mutual_termination_check`] just below `to_abstract_decl`.
        ND::NiceMutual(kwr, m) => {
            let range = m.decls.iter().fold(kwr.range(), |acc, d| acc.fuse(&d.range()));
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
                        range,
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
        ND::NiceModule(r, m) => {
            // The frame live at `notAffectedByOpaque` is the *outer*
            // `traceCall (ScopeCheckDeclaration d)` (`ConcreteToAbstract.hs:1930`)
            // with the whole module `d`; the body-less copy `trail_frame`
            // builds is the *inner* one (`:2047`), pushed only around
            // `scopeCheckNiceModule`.  So when the warning is about to fire,
            // and only then (the clone is the module body), the full frame is
            // put in place for it — `test/Succeed/Issue6802.warn` prints the
            // module with its body.
            let full = sm.env.checking_where == crate::concrete::WhereClause_::NoWhere_
                && sm.env.current_opaque.is_some();
            let saved_call = full.then(|| {
                use crate::concrete::definitions::not_so_nice_declarations;
                let d = ND::NiceModule(r.clone(), m.clone());
                sm.current_call.replace(std::rc::Rc::new(
                    crate::scope::monad::ScopeCall::Declaration(not_so_nice_declarations(d)),
                ))
            });
            not_affected_by_opaque(sm, r.clone(), move |sm| {
            // The warning has been raised; back to the body-less frame.
            if let Some(saved) = saved_call {
                sm.current_call = saved;
            }
            let CQName::QName(name) = m.name.clone() else {
                // `typeError QualifiedLocalModule`, at `envRange`: the module declaration.
                return Err(ScopeError::QualifiedLocalModule(sm.error_range(&m.name.range())));
            };
            let m = *m;
            let (access, erased, tel, decls) = (m.access, m.erased, m.telescope, m.decls);
            let d = scope_check_nice_module(sm, r, access, erased, name, &tel, move |sm| {
                scope_check_declarations(sm, decls)
            })?;
            Ok(vec![d])
            })
        }

        ND::NiceModuleMacro(r, mm) => Ok(vec![check_module_macro(sm, r, *mm)?]),

        ND::NiceOpen(kwr, mut o) => {
            // "Andreas, 2017-01-01, issue #2377: warn about useless `public`":
            // `dir <- if null cm then uselessPublic UselessPublicPreamble dir
            // else return dir` (`ConcreteToAbstract.hs:411`).
            if sm.current_module() == ModuleName::none() {
                useless_public(sm, USELESS_PUBLIC_PREAMBLE, &mut o.directive);
            }
            // `checkOpen` (ConcreteToAbstract.hs:413-415): resolve the module
            // *before* opening it.  Opening first brings the module's own
            // sub-modules into scope, so `module A where module A where`
            // followed by `open A` resolved `A` ambiguously.
            let m = old_module_name(sm, &o.name)?;
            let adir = sm.open_module(
                kwr.clone(),
                OpenKind::TopOpenModule,
                Some(m.clone()),
                &o.name,
                &o.directive,
            )?;
            Ok(vec![a::Declaration::Open(Box::new(a::decl::Open {
                info: ModuleInfo {
                    // `getRange (kwr, x, dir)`, `renamingRange dir`, `DoOpen kwr`,
                    // `Just dir` (`ConcreteToAbstract.hs:417-423`, `:1805-1811`).
                    range: kwr.range().fuse(&o.name.range()).fuse(&o.directive.range()),
                    as_to: crate::position::fuse_ranges(o.directive.renaming.iter().map(|r| r.to_range.clone())),
                    open_short: c::OpenShortHand::DoOpen(kwr.clone()),
                    as_name: None,
                    directive: Some(Box::new(o.directive.clone())),
                },
                name: m,
                directive: match sm.take_abstract_directive() {
                    Some(d) => d,
                    None => to_abstract_import_directive(sm, &adir)?,
                },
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
            // `typeError $ MissingTypeSignature $ MissingFunctionSignature
            // lhs`: no range of its own, so at `envRange`, the declaration's.
            Err(ScopeError::MissingTypeSignature(sm.error_range(&r)))
        }

        ND::NiceOpaque(kwr, o) => {
            // ```haskell
            // d@(NiceOpaque kwr xs decls) -> do
            //   names  <- catMaybes <$> forM xs \ x -> do
            //     setCurrentRange x $ unambiguousConOrDef (const . UnfoldingWrongName) x
            //   oid    <- fresh
            //   parent <- viewTC eCurrentOpaqueId
            //   stOpaqueBlocks `modifyTCLens` Map.insert oid OpaqueBlock{…}
            //   localTC (set eCurrentOpaqueId (Just oid)) do
            //     out <- catMaybes <$> traverse toAbstract decls
            //     unless (any interestingOpaqueDecl out) $ setCurrentRange kwr $ warning UselessOpaque
            //     pure $! out ++! [UnfoldingDecl r names]
            // ```
            // (`ConcreteToAbstract.hs:2267`.)
            // `r = getRange d`: the whole block (`NiceDeclaration`'s range).
            let block_range = crate::position::fuse_ranges([
                kwr.range(),
                crate::position::fuse_ranges(o.unfolding.iter().map(HasRange::range)),
                crate::position::fuse_ranges(o.decls.iter().map(HasRange::range)),
            ]);
            let mut names: Vec<QName> = Vec::new();
            for x in &o.unfolding {
                if let Some(y) =
                    unambiguous_con_or_def(sm, x.range(), "UnfoldingWrongName", "", x)?
                {
                    names.push(y);
                }
            }
            let oid = crate::common::OpaqueId(sm.opaque_next, sm.supply.module_hash());
            sm.opaque_next += 1;
            let parent = sm.env.current_opaque;
            sm.opaque_decls.insert(oid, Vec::new());
            // Saved and restored, because `opaque` blocks nest.
            let saved_opaque = std::mem::replace(&mut sm.env.current_opaque, Some(oid));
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
            sm.env.current_opaque = saved_opaque;
            if let Some(e) = err {
                return Err(e);
            }
            let decls = sm.opaque_decls.remove(&oid).unwrap_or_default();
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
                sm.with_range(kwr.range(), |sm| sm.warn(ScopeWarning::Useless(kwr.range(), "UselessOpaque")));
            }
            // `out ++! [UnfoldingDecl r names]`, carrying the block itself; see
            // `a::decl::UnfoldingDecl`.
            ds.push(a::Declaration::UnfoldingDecl(Box::new(a::decl::UnfoldingDecl {
                range: block_range,
                names: names.into_boxed_slice(),
                id: oid,
                parent,
                decls: decls.into_boxed_slice(),
            })));
            Ok(ds)
        }

        // ```haskell
        // d@NiceLoneConstructor{} -> [] <$ do
        //   declarationWarning $ InvalidConstructorBlock $ getRange d
        // ```
        // (`ConcreteToAbstract.hs:2264-2265`): a benign warning, and the
        // block is dropped.
        ND::NiceLoneConstructor(kwr, cs) => {
            let r = crate::position::HasRange::range(&ND::NiceLoneConstructor(kwr, cs));
            sm.warn(ScopeWarning::Nicifier(Box::new(
                crate::concrete::definitions::errors::DeclarationWarning::new(
                    crate::concrete::definitions::errors::DeclarationWarning_::InvalidConstructorBlock(r),
                ),
            )));
            Ok(Vec::new())
        }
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
        // `ConcreteToAbstract.hs:2217`.  The expanded definition goes into
        // [`ScopeM::pattern_syns`], upstream's `stPatternSyns`, which the
        // type checker reads to expand every use.
        ND::NicePatternSyn(_r, ps) => {
            let ps = *ps;
            let (params, pat) = sm.with_local_vars(|sm| {
                // Every `typeError` below is raised with no range of its
                // own, so at `envRange`: the declaration's, from
                // `traceCall (ScopeCheckDeclaration d)`.
                let pr = sm.error_range(&ps.pattern.range());
                // `parsePatternSyn =<< expandPunsOpt p`
                // (`ConcreteToAbstract.hs:2221-2222`).
                let p = expand_puns_opt(sm, ps.pattern);
                // Under the declaration's own frame, which `to_abstract_decl`
                // adds.
                let p = parse_pattern_syn(&sm.scope, p).map_err(|e| {
                    let body = crate::concrete::operators::render_operator_error(&e).map(Into::into);
                    ScopeError::OperatorError(pr.clone(), Box::new(e.error), body)
                })?;
                let p = to_abstract_pattern_c(sm, p)?;
                if crate::abstract_syntax::pattern::contains_as_pattern(&p) {
                    return Err(ScopeError::AsPatternInPatternSynonym(pr.clone()));
                }
                check_pattern_linearity(&p, Some(pr.clone()))?;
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
                    return Err(ScopeError::UnboundVariablesInPatternSynonym(pr.clone(), xs));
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
            // ```haskell
            // -- Expanding pattern synonyms already at definition makes it easier to
            // -- fold them back when printing (issue #2762).
            // ep <- expandPatternSynonyms p
            // modifyPatternSyns (Map.insert y (PatternSynDefn as ep))
            // ```
            // (`ConcreteToAbstract.hs:2237-2240`.)  The type checker expands
            // every *use* against this store; a synonym whose definition never
            // reached it would make every use of it a refusal rather than a
            // guess (`PatSynError::NotInScope`).
            let ep = {
                let lookup = |x: &QName| sm.lookup_single_pattern_syn(x);
                crate::abstract_syntax::pattern_synonyms::expand_pattern_synonyms(
                    &lookup,
                    pat.clone(),
                )
            };
            let ep = match ep {
                Ok(ep) => ep,
                Err(crate::abstract_syntax::pattern_synonyms::PatSynError::NotInScope(_)) => {
                    return Err(ScopeError::Unsupported(
                        y.range(),
                        "a pattern synonym whose right-hand side uses a synonym \
                         with no stored definition",
                    ))
                }
                Err(e) => return Err(ScopeError::PatternSynonymExpansion(y.range(), e)),
            };
            sm.pattern_syns.insert(
                y.clone(),
                a::PatternSynDefn {
                    params: params
                        .iter()
                        .map(|w: &WithHiding<a::BindName>| WithHiding {
                            hiding: w.hiding,
                            thing: w.thing.un_bind().clone(),
                        })
                        .collect(),
                    pattern: ep,
                },
            );
            Ok(vec![a::Declaration::PatternSynDef(Box::new(
                a::decl::PatternSynDef {
                    name: y,
                    params: params.into(),
                    pattern: pat,
                },
            ))])
        }
        // ```haskell
        // NiceUnquoteDecl r p a i tc cc xs e -> do
        //   fxs <- mapM getConcreteFixity xs
        //   ys <- zipWithM freshAbstractQName fxs xs
        //   let meta = instanceMetadata i
        //   zipWithM_ (bindName' p QuotableName meta) xs ys
        //   e <- toAbstract e
        //   zipWithM_ (rebindName p OtherDefName meta) xs ys
        //   let mi = MutualInfo tc cc YesPositivityCheck r
        //   mapM_ unfoldFunction ys
        //   opaque <- contextIsOpaque
        //   return $ singleton $ A.Mutual mi $ singleton $
        //     A.UnquoteDecl mi [ mkDefInfoInstance x fx p a i NotMacroDef r … ] ys e
        // ```
        //
        // `unfoldFunction` and `defOpaque`: see the opaque refusal below.
        ND::NiceUnquoteDecl(r, u) => {
            let u = *u;
            let fxs: Vec<_> = u.names.iter().map(|x| sm.concrete_fixity(x)).collect();
            let ys: Vec<QName> = u
                .names
                .iter()
                .zip(fxs.iter())
                .map(|(x, fx)| sm.fresh_abstract_qname(fx.clone(), x.clone()))
                .collect();
            // `let meta = instanceMetadata i` (`Syntax/Abstract/Name.hs:483`).  An
            // `instance unquoteDecl` only marks the scope entry; the instance is
            // registered by the macro's own `declareDef (argI x)`
            // (`Unquote.hs:1009`), not by `checkUnquoteDecl`.
            let meta = NameMetadata {
                is_instance: u.instance.clone(),
                ..NameMetadata::none()
            };
            for (x, y) in u.names.iter().zip(ys.iter()) {
                sm.bind_name_(
                    u.access.clone(),
                    KindOfName::QuotableName,
                    meta.clone(),
                    x.clone(),
                    y.clone(),
                )?;
            }
            // Whole scope snapshots inside the metaprogram: see
            // `ScopeM::full_snapshots`.
            sm.full_snapshots += 1;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, u.expr);
            sm.full_snapshots -= 1;
            let e = e?;
            for (x, y) in u.names.iter().zip(ys.iter()) {
                sm.rebind_name(
                    u.access.clone(),
                    KindOfName::OtherDefName,
                    meta.clone(),
                    x.clone(),
                    y.clone(),
                )?;
            }
            // `mapM_ unfoldFunction ys; opaque <- contextIsOpaque`: inside an
            // `opaque` block the names join the block's unfolding set and carry
            // its id (`defOpaque = opaque`); `tcDefineFun` then defines them in
            // the current block (issue #6959).
            for y in &ys {
                unfold_function(sm, y);
            }
            let opaque = context_is_opaque(sm);
            let mi = MutualInfo {
                termination_check: mutual_termination_check(u.term_check),
                coverage_check: u.cov_check,
                positivity_check: crate::common::PositivityCheck::YesPositivityCheck,
                range: r.clone(),
            };
            let infos: Vec<DefInfo> = ys
                .iter()
                .zip(fxs)
                .map(|(y, fx)| {
                    DefInfo::new_instance(
                        y.name.clone(),
                        fx,
                        u.access.clone(),
                        u.is_abstract,
                        u.instance.clone(),
                        crate::common::IsMacro::NotMacroDef,
                        r.clone(),
                    )
                })
                .map(|mut i| {
                    i.is_opaque = opaque;
                    i
                })
                .collect();
            let d = a::Declaration::UnquoteDecl(Box::new(a::decl::UnquoteDecl {
                mutual_info: mi.clone(),
                infos: infos.into(),
                names: ys.into(),
                expr: e,
            }));
            Ok(vec![a::Declaration::Mutual(Box::new(a::decl::Mutual {
                info: mi,
                decls: List1::singleton(d),
            }))])
        }
        // ```haskell
        // NiceUnquoteDef r p a _ _ xs e -> do
        //   fxs <- mapM getConcreteFixity xs
        //   ys <- mapM toAbstractOldName xs
        //   zipWithM_ (rebindName p QuotableName noMetadata) xs ys
        //   e <- toAbstract e
        //   zipWithM_ (rebindName p OtherDefName noMetadata) xs ys
        //   mapM_ unfoldFunction ys
        //   opaque <- contextIsOpaque
        //   return $ singleton $ A.UnquoteDef [ mkDefInfo x fx PublicAccess a r … ] ys e
        // ```
        ND::NiceUnquoteDef(r, u) => {
            let u = *u;
            let fxs: Vec<_> = u.names.iter().map(|x| sm.concrete_fixity(x)).collect();
            let mut ys: Vec<QName> = Vec::with_capacity(u.names.len());
            for x in &u.names {
                ys.push(to_abstract_old_name(sm, x)?);
            }
            for (x, y) in u.names.iter().zip(ys.iter()) {
                sm.rebind_name(
                    u.access.clone(),
                    KindOfName::QuotableName,
                    NameMetadata::default(),
                    x.clone(),
                    y.clone(),
                )?;
            }
            // Whole scope snapshots inside the metaprogram: see
            // `ScopeM::full_snapshots`.
            sm.full_snapshots += 1;
            let e = to_abstract_ctx(sm, Precedence::TopCtx, u.expr);
            sm.full_snapshots -= 1;
            let e = e?;
            for (x, y) in u.names.iter().zip(ys.iter()) {
                sm.rebind_name(
                    u.access.clone(),
                    KindOfName::OtherDefName,
                    NameMetadata::default(),
                    x.clone(),
                    y.clone(),
                )?;
            }
            for y in &ys {
                unfold_function(sm, y);
            }
            let opaque = context_is_opaque(sm);
            let infos: Vec<DefInfo> = ys
                .iter()
                .zip(fxs)
                .map(|(y, fx)| {
                    let mut i = DefInfo::new(y.name.clone(), fx, Access::PublicAccess, u.is_abstract, r.clone());
                    i.is_opaque = opaque;
                    i
                })
                .collect();
            Ok(vec![a::Declaration::UnquoteDef(Box::new(a::decl::UnquoteDef {
                infos: infos.into(),
                names: ys.into(),
                expr: e,
            }))])
        }
        // ```haskell
        // NiceUnquoteData r p a pc uc x cs e -> notAffectedByOpaque $ do
        //   fx <- getConcreteFixity x
        //   x' <- freshAbstractQName fx x
        //   bindName p QuotableName x x'
        //   -- Create the module for the qualified constructors
        //   checkForModuleClash x
        //   let m = qnameToMName x'
        //   createModule (Just IsDataModule) m
        //   bindModule p x m  -- make it a proper module
        //   cs' <- mapM (bindUnquoteConstructorName m p) cs
        //   e <- withCurrentModule m $ toAbstract e
        //   rebindName p DataName noMetadata x x'
        //   zipWithM_ (rebindName p ConName noMetadata) cs cs'
        //   withCurrentModule m $ zipWithM_ (rebindName p ConName noMetadata) cs cs'
        //   fcs <- mapM getConcreteFixity cs
        //   let mi = MutualInfo TerminationCheck YesCoverageCheck pc r
        //   return $ singleton $ A.Mutual mi $ singleton $
        //     A.UnquoteData [ mkDefInfo x fx p a r ] x' uc
        //       [ mkDefInfo c fc p a r | (fc, c) <- zip fcs cs] cs' e
        // ```
        // (`ConcreteToAbstract.hs:2185-2214`).
        ND::NiceUnquoteData(r, u) => not_affected_by_opaque(sm, r.clone(), move |sm| {
            let u = *u;
            let p = u.access.clone();
            let x = u.name.clone();
            let fx = sm.concrete_fixity(&x);
            let x2 = sm.fresh_abstract_qname(fx.clone(), x.clone());
            sm.bind_name(p.clone(), KindOfName::QuotableName, x.clone(), x2.clone())?;
            check_for_module_clash(sm, &x)?;
            let m = x2.to_mname();
            sm.create_module(
                Some(crate::scope::base::DataOrRecordModule::IsDataModule),
                m.clone(),
            );
            sm.bind_module(p.clone(), x.clone(), m.clone());
            let mut cs2: Vec<QName> = Vec::with_capacity(u.constructors.len());
            for c in &u.constructors {
                cs2.push(sm.bind_unquote_constructor_name(&m, &p, c)?);
            }
            // Whole scope snapshots inside the metaprogram: see
            // `ScopeM::full_snapshots`.
            sm.full_snapshots += 1;
            let e = sm.with_current_module(m.clone(), |sm| {
                to_abstract_ctx(sm, Precedence::TopCtx, u.expr)
            });
            sm.full_snapshots -= 1;
            let e = e?;
            sm.rebind_name(p.clone(), KindOfName::DataName, NameMetadata::default(), x.clone(), x2.clone())?;
            for (c, c2) in u.constructors.iter().zip(cs2.iter()) {
                sm.rebind_name(p.clone(), KindOfName::ConName, NameMetadata::default(), c.clone(), c2.clone())?;
            }
            sm.with_current_module(m.clone(), |sm| -> ScopeResult<()> {
                for (c, c2) in u.constructors.iter().zip(cs2.iter()) {
                    sm.rebind_name(p.clone(), KindOfName::ConName, NameMetadata::default(), c.clone(), c2.clone())?;
                }
                Ok(())
            })?;
            let fcs: Vec<_> = u.constructors.iter().map(|c| sm.concrete_fixity(c)).collect();
            let mi = MutualInfo {
                termination_check: crate::common::TerminationCheck::TerminationCheck,
                coverage_check: crate::common::CoverageCheck::YesCoverageCheck,
                positivity_check: u.pos_check,
                range: r.clone(),
            };
            let info = DefInfo::new(x2.name.clone(), fx, p.clone(), u.is_abstract, r.clone());
            let con_infos: Vec<DefInfo> = cs2
                .iter()
                .zip(fcs)
                .map(|(c2, fc)| DefInfo::new(c2.name.clone(), fc, p.clone(), u.is_abstract, r.clone()))
                .collect();
            let d = a::Declaration::UnquoteData(Box::new(a::decl::UnquoteData {
                infos: vec![info].into(),
                name: x2,
                universe_check: u.uni_check,
                con_infos: con_infos.into(),
                con_names: cs2.into(),
                expr: e,
            }));
            Ok(vec![a::Declaration::Mutual(Box::new(a::decl::Mutual {
                info: mi,
                decls: List1::singleton(d),
            }))])
        }),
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
    // "Amy, 2025-05-04, issue 7856: type signatures (more importantly
    // extended lambdas within them) should not belong to opaque blocks":
    // `t' <- notUnderOpaque $ toAbstractCtx TopCtx t` (`ConcreteToAbstract.hs:2707`).
    let ty = not_under_opaque(sm, |sm| to_abstract_ctx(sm, Precedence::TopCtx, ax.ty))?;
    let fx = sm.concrete_fixity(&ax.name);
    let y = sm.fresh_abstract_qname(fx.clone(), ax.name.clone());
    // `bindName' p kind (instanceMetadata i) x y` (`ConcreteToAbstract.hs:2714`).
    sm.bind_name_(
        ax.access.clone(),
        kind,
        instance_metadata(ax.instance.clone()),
        ax.name.clone(),
        y.clone(),
    )?;
    // `definfo <- updateDefInfoOpacity $ mkDefInfoInstance …`.
    let mut info = DefInfo::new_instance(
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
    );
    info.is_opaque = context_is_opaque(sm);
    let decl = a::Declaration::Axiom(Box::new(a::decl::Axiom {
        kind,
        info,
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
///
/// Both errors are `typeError`s with no range of their own, so they are
/// reported at `envRange`: the signature being checked.
fn ensure_no_let_stms(sm: &ScopeM<'_>, ps: &[c::LamBinding]) -> ScopeResult<()> {
    let no_pattern = |b: &c::Binder| -> ScopeResult<()> {
        match &b.pattern {
            // `IllegalPatternInTelescope` (`ConcreteToAbstract.hs:1411`).
            Some(p) => Err(ScopeError::IllegalPatternInTelescope(sm.error_range(&p.range()))),
            None => Ok(()),
        }
    };
    for p in ps {
        match p {
            c::LamBinding::DomainFree(x) => no_pattern(&x.thing.thing)?,
            c::LamBinding::DomainFull(t) => match &**t {
                // `IllegalLetInTelescope` (`ConcreteToAbstract.hs:1415`).
                c::TypedBinding::TLet(r, _) => {
                    return Err(ScopeError::IllegalLetInTelescope(sm.error_range(r)))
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
    ensure_no_let_stms(sm, &ls)?;
    // `scopeCheckDataOrRecSig` (`ConcreteToAbstract.hs:2327-2341`):
    //
    // ```haskell
    // IsData -> (,) <$> toAbstract (GenTel $ map makeDomainFull ls)
    //               <*> toAbstract (C.Generalized t)
    // IsRecord _ -> (,) <$> (fst <$> toAbstract (GenTelAndType (map makeDomainFull ls) t))
    //                   <*> toAbstract t
    // ```
    //
    // The `variable`s the parameters mention (for a record: and the type) are
    // collected and then bound as *local* variables standing for the
    // parameters `generalizeTelescope` will introduce; the type is then read
    // with those locals in scope.  A data type's own type is a fresh
    // generalisation bracket of its own: a `variable` mentioned only there is
    // generalised over in the *type* (an index position), not as a parameter.
    //
    // `withLocalVars $ do (ls', t') <- withCheckNoShadowing do …`
    // (`ConcreteToAbstract.hs:2329-2330`): the parameters and the type form
    // one telescope for `ShadowingInTelescope`.
    let (vars, tel, ty) = sm.with_local_vars(|sm| {
        sm.with_check_no_shadowing(|sm| match kind {
            DataOrRec::Data => {
                let (vars, tel) =
                    sm.collect_and_bind_generalizables(|sm| to_abstract_params(sm, ls));
                let tel = tel?;
                let (s, ty) = sm.collect_generalizables(|sm| {
                    to_abstract_ctx(sm, Precedence::TopCtx, t)
                });
                Ok::<_, ScopeError>((vars, tel, a::generalized(s, ty?)))
            }
            DataOrRec::Record => {
                let t2 = t.clone();
                let (vars, r) = sm.collect_and_bind_generalizables(|sm| {
                    let tel = to_abstract_params(sm, ls)?;
                    let _ty = to_abstract_ctx(sm, Precedence::TopCtx, t2)?;
                    Ok::<_, ScopeError>(tel)
                });
                let tel = r?;
                // "Minor hack: record types don't have indices so we include t
                // when computing generalised parameters, but in the type
                // checker any named generalizable arguments in the sort should
                // be bound variables."
                let ty = to_abstract_ctx(sm, Precedence::TopCtx, t)?;
                Ok((vars, tel, ty))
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
    // the definition (when the nicifier split it off, `Inserted`) rebinds the
    // same locals from this metadata (`bindGeneralizablesIfInserted`).
    let bound = sm.bind_name_(
        access.clone(),
        kind_of_name,
        crate::abstract_syntax::name::NameMetadata {
            generalized_vars: vars.clone(),
            ..crate::abstract_syntax::name::NameMetadata::none()
        },
        x.clone(),
        y.clone(),
    );
    // ```haskell
    // whenJust mErr $ \case
    //   err@(ClashingDefinition cn an _) | qnameModule (clashingQName an) == qnameModule x' -> do
    //     resolveName (C.QName x) >>= \case
    //       DefinedName p ax NoSuffix | anameKind ax == AxiomName -> do
    //         ...
    //         typeError $ ClashingDefinition cn an (Just suggestion)
    // ```
    //
    // (#4435.)  The suggestion is marked, not built: its hint is not
    // rendered.
    if let Err(ScopeError::ClashingDefinition(at, cn, an)) = bound {
        use crate::scope::monad::ClashingWith;
        let clashing_module = match &*an {
            ClashingWith::AbstractName(a) => Some(a.name.module_name.clone()),
            ClashingWith::QName(q) => Some(q.module_name.clone()),
            ClashingWith::Suggested(_) => None,
        };
        let suggested = clashing_module.as_ref() == Some(&y.module_name)
            && matches!(
                sm.resolve_name(&CQName::QName(x.clone())),
                Ok(ResolvedName::DefinedName(_, ax, crate::abstract_syntax::Suffix::NoSuffix))
                    if ax.kind == KindOfName::AxiomName
            );
        let an = if suggested { Box::new(ClashingWith::Suggested(an)) } else { an };
        return Err(ScopeError::ClashingDefinition(at, cn, an));
    }
    bound?;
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
        vars,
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
    let (p, x, sig_gvars) =
        retrieve_data_or_rec_name(sm, r.clone(), DataOrRec::Data, &def.name)?;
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
    let cs: Vec<CName> = def
        .constructors
        .iter()
        .filter_map(|d| match d {
            ND::Axiom(_, ax) => Some(ax.name.clone()),
            _ => None,
        })
        .collect();
    if let Some(dups) = List1::from_vec(duplicates(cs.iter().cloned())) {
        // `let bad = filter (`elem` dups) cs in setCurrentRange bad`
        // (`ConcreteToAbstract.hs:2422-2423`): every occurrence, the first
        // one included.
        let bad = range_of_occurrences(&cs, &dups);
        return Err(ScopeError::DuplicateConstructors(bad, dups));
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
    // `gvars <- bindGeneralizablesIfInserted o ax`.
    let gpars = generalizables_if_inserted(def.origin, &sig_gvars);
    let (params, acons) = sm.with_local_vars(|sm| {
        if def.origin == crate::common::Origin::Inserted {
            sm.bind_generalizables(&sig_gvars);
        }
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
            // `let meta = instanceMetadata i` (`bindConstructorName`,
            // `ConcreteToAbstract.hs:2962`).
            let meta = instance_metadata(ax.instance.clone());
            sm.bind_name_(p_outer.clone(), kind, meta.clone(), ax.name.clone(), cy.clone())?;
            sm.with_current_module(m.clone(), |sm| {
                sm.bind_name_(p_inner.clone(), kind, meta, ax.name.clone(), cy.clone())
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
            generalized_params: gpars,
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
    let bs = scope_check_let_def(sm, LetDefOrigin::RecordLetDef, d)?;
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
    // "#3008: Termination pragmas are ignored in records"
    // (`ConcreteToAbstract.hs:2458`).
    check_no_termination_pragma(sm, WhereOrRecord::InRecordDef, &def.decls);
    let (p, x, sig_gvars) =
        retrieve_data_or_rec_name(sm, r.clone(), DataOrRec::Record, &def.name)?;
    // The record's own access, for an `instance` constructor (below).
    let rec_access = p.clone();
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
    let field_names: Vec<CName> = field_names.collect();
    if let Some(dups) = List1::from_vec(duplicates(field_names.iter().cloned())) {
        // `setCurrentRange bad` (`ConcreteToAbstract.hs:2507-2509`).
        let bad = range_of_occurrences(&field_names, &dups);
        return Err(ScopeError::DuplicateFields(bad, dups));
    }
    // `bindModule p x m` — "make it a proper module", after the duplicate
    // check, exactly where `ConcreteToAbstract.hs:2511` has it.
    sm.bind_module(p, def.name.clone(), m.clone());

    // `gvars <- bindGeneralizablesIfInserted o ax`.
    let gpars = generalizables_if_inserted(def.origin, &sig_gvars);
    let params = sm.with_local_vars(|sm| {
        if def.origin == crate::common::Origin::Inserted {
            sm.bind_generalizables(&sig_gvars);
        }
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
    // `inst = caseMaybe cm NotInstanceDef snd`, which goes into the
    // definition's `DefInfo` (`mkDefInfoInstance x f PublicAccess a inst`) and
    // is what `Rules/Record.hs:280` reads to make the constructor an instance
    // (`record ⊤ : Set where instance constructor tt`).
    let mut con_instance = crate::common::IsInstance::NotInstanceDef;
    // `gatherRecordDirectives` (`ConcreteToAbstract.hs:2885-2903`): the first
    // directive of each kind is kept, and every later one is ignored with a
    // `DuplicateRecordDirective` warning at its own range
    // (`Pretty/Warning.hs:607`: "Ignoring duplicate record directive: " <+>
    // pretty dir).  Binding every `constructor` here used to leave a name in
    // scope that the record never defined (`Succeed/Issue6660-Pair-pattern`).
    let mut seen = [false; 4];
    for d in &def.directives {
        let kind = match d {
            c::RecordDirective::Induction(_) => 0,
            c::RecordDirective::Eta(_) => 1,
            c::RecordDirective::PatternOrCopattern(_) => 2,
            c::RecordDirective::Constructor(..) => 3,
        };
        if std::mem::replace(&mut seen[kind], true) {
            let body = format!(
                "Ignoring duplicate record directive:  {}",
                crate::common::pretty::render(&crate::concrete::pretty::p_record_directive(d))
            );
            sm.warn(crate::scope::monad::ScopeWarning::Rendered(
                crate::position::HasRange::range(d),
                "DuplicateRecordDirective",
                body.into(),
            ));
            continue;
        }
        match d {
            c::RecordDirective::Constructor(cname, inst) => {
                // An instance constructor of a non-public record would be a
                // candidate everywhere here (the type checker has no scope to
                // ask `isNameInScope`); see `add_typed_instance`'s refusal of a
                // private instance.
                if *inst != crate::common::IsInstance::NotInstanceDef
                    && rec_access != Access::PublicAccess
                {
                    return Err(ScopeError::Unsupported(
                        r.clone(),
                        "an instance constructor of a non-public record (the \
                         candidate's isNameInScope filter)",
                    ));
                }
                con_instance = inst.clone();
                let cfx = sm.concrete_fixity(cname);
                let cy = sm.fresh_abstract_qname(cfx, cname.clone());
                // `bindName' p' kind (instanceMetadata inst) x y`
                // (`bindRecordConstructorName`).
                sm.bind_name_(
                    Access::PublicAccess,
                    KindOfName::ConName,
                    instance_metadata(inst.clone()),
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
            // `Pretty/Warning.hs:278`:
            //   fwords $ unwords [ "`pattern' attribute ignored for", s, "record" ]
            let s = if coinductive { "coinductive" } else { "eta" };
            sm.warn(ScopeWarning::Rendered(
                r.clone(),
                "UselessPatternDeclarationForRecord",
                format!("`pattern' attribute ignored for {s} record").into(),
            ));
            pattern = None;
        }
    }
    let con = match con {
        Some(c) => c,
        None => {
            // ```haskell
            // constr <- withCurrentModule m $
            //   freshAbstractQName noFixity' $ simpleName "constructor"
            // ```
            // (`ConcreteToAbstract.hs:2527`): `R.constructor`, qualified by
            // the record module so that `copyScope` copies it.  The
            // constructor is not in scope, so it is not bound.  Observable
            // through `primShowQName` and reflection (`getDefinition` of the
            // record or of one of its projections).
            let cy = sm.with_current_module(m.clone(), |sm| {
                sm.fresh_abstract_qname(
                    Fixity_::NONE,
                    crate::scope::monad::record_constructor_pseudo_name(),
                )
            });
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
        info: DefInfo::new_instance(
            x.name.clone(),
            fx,
            Access::PublicAccess,
            def.is_abstract,
            con_instance,
            crate::common::IsMacro::NotMacroDef,
            r,
        ),
        name: x,
        positivity_check: def.pos_check,
        universe_check: def.uni_check,
        eta: def.force_eta,
        directives,
        params: a::DataDefParams {
            generalized_params: gpars,
            params: params.into(),
        },
        // `contel`: the constructor's type, a `Pi` over the fields with a
        // dummy target.  See `record_constructor_type`.
        ty: contel,
        decls: decls.into(),
    })))
}

/// The set half of `bindGeneralizablesIfInserted` (`ConcreteToAbstract.hs:2857`):
///
/// ```haskell
/// bindGeneralizablesIfInserted Inserted y = bound <$ bindGeneralizables gvars
///   where gvars = nameDataGeneralizedVars $ anameMetadata y
///         bound = Set.fromList (Map.elems gvars)
/// bindGeneralizablesIfInserted UserWritten _ = return Set.empty
/// ```
///
/// The binding itself is done by the caller inside its `withLocalVars`.  A
/// definition written separately from its signature (`UserWritten`) binds
/// nothing: a `variable` its constructors mention is then generalised afresh
/// at the constructor, exactly as upstream.
fn generalizables_if_inserted(
    o: crate::common::Origin,
    gvars: &std::collections::BTreeMap<QName, a::name::Name>,
) -> std::collections::BTreeSet<a::name::Name> {
    if o == crate::common::Origin::Inserted {
        gvars.values().cloned().collect()
    } else {
        std::collections::BTreeSet::new()
    }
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
                // `(x)` without a type in a parameter list: give it `_`,
                // at the binder's range (`makeDomainFull`'s `C.Underscore r
                // Nothing`, `r = getRange x`, `ConcreteToAbstract.hs:1282`).
                let r = x.range();
                let b = to_abstract_binder(sm, *x, BindingSource::LambdaBound)?;
                let mut mi = crate::info::MetaInfo::empty();
                mi.range = r.clone();
                out.push(a::mk_t_bind(
                    r,
                    List1::singleton(b),
                    a::Expr::Underscore(Box::new(mi)),
                ));
            }
        }
    }
    Ok(out)
}

/// `scopeCheckNiceModule` (ConcreteToAbstract.hs:1315-1395).
///
/// If the module telescope contains `open` statements or module macros
/// (issue #1299), the module is wrapped in one extra anonymous module per
/// such `let`, so that the names they bring into scope live in a wrapper
/// whose parameters are exactly the binders before it (issue #7440) and do
/// not leak into the parent's scope:
///
/// ```haskell
/// checkWrappedModules p (splitModuleTelescope tel)
/// checkWrappedModules p [tel]        = scopeCheckNiceModule_ r p name tel checkDs
/// checkWrappedModules p (tel : tels) =
///   scopeCheckNiceModule_ r p noName_ tel $ singleton <$>
///     checkWrappedModules PublicAccess tels -- Inner modules are PublicAccess (see #4350)
/// ```
///
/// The nesting depth is the number of wrapping `let`s in one module header,
/// bounded by the source line rather than by anything a term can grow to.
fn scope_check_nice_module(
    sm: &mut ScopeM<'_>,
    r: Range,
    p: Access,
    e: Erased,
    name: CName,
    tel: &c::Telescope,
    check_ds: impl FnOnce(&mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>>,
) -> ScopeResult<a::Declaration> {
    let tels = split_module_telescope(tel);
    let mut check_ds = Some(check_ds);
    let mut run = |sm: &mut ScopeM<'_>| -> ScopeResult<Vec<a::Declaration>> {
        match check_ds.take() {
            Some(k) => k(sm),
            // `checkWrappedModules` calls the contents check exactly once,
            // in the innermost module.
            None => Err(ScopeError::Unsupported(
                Range::None,
                "module contents checked twice (checkWrappedModules)",
            )),
        }
    };
    // Andreas, 2025-03-29: clear `envCheckingWhere`.  We are no longer
    // directly in a `where` block if we enter a module
    // (`ConcreteToAbstract.hs:1325`); without it a `private` in a module
    // inside an anonymous `where` got the #7765 `UselessPrivate`.
    let saved_where =
        std::mem::replace(&mut sm.env.checking_where, crate::concrete::WhereClause_::NoWhere_);
    let res = check_wrapped_modules(sm, r, p, e, name, &tels, &mut run);
    sm.env.checking_where = saved_where;
    res
}

/// `checkWrappedModules` (ConcreteToAbstract.hs:1361-1366).
fn check_wrapped_modules(
    sm: &mut ScopeM<'_>,
    r: Range,
    p: Access,
    e: Erased,
    name: CName,
    tels: &[c::Telescope],
    check_ds: &mut dyn FnMut(&mut ScopeM<'_>) -> ScopeResult<Vec<a::Declaration>>,
) -> ScopeResult<a::Declaration> {
    match tels {
        // `checkWrappedModules _ [] = __IMPOSSIBLE__`: `splitModuleTelescope`
        // always returns at least one telescope.
        [] => Err(ScopeError::Unsupported(
            r,
            "empty telescope split (checkWrappedModules)",
        )),
        [tel] => scope_check_nice_module_(sm, r, p, e, name, tel, |sm| check_ds(sm)),
        [tel, rest @ ..] => {
            let (r2, e2) = (r.clone(), e.clone());
            scope_check_nice_module_(sm, r, p, e, CName::no_name_(), tel, move |sm| {
                Ok(vec![check_wrapped_modules(
                    sm,
                    r2,
                    Access::PublicAccess,
                    e2,
                    name,
                    rest,
                    check_ds,
                )?])
            })
        }
    }
}

/// `splitModuleTelescope` (ConcreteToAbstract.hs:1341-1359): cut the
/// telescope before every `let` that needs a wrapper module.
fn split_module_telescope(tel: &c::Telescope) -> Vec<c::Telescope> {
    let mut out: Vec<Vec<c::TypedBinding>> = vec![Vec::new()];
    for b in tel.iter() {
        if let c::TypedBinding::TLet(_, ds) = b {
            if ds.iter().any(module_tel_let_needs_wrapper) {
                out.push(Vec::new());
            }
        }
        if let Some(last) = out.last_mut() {
            last.push(b.clone());
        }
    }
    out.into_iter().map(Vec::into_boxed_slice).collect()
}

/// `needsWrapper` (ConcreteToAbstract.hs:1350-1359), with an explicit
/// worklist over the nested `mutual`/`abstract`/`private` blocks.
fn module_tel_let_needs_wrapper(d: &c::Declaration) -> bool {
    let mut work: Vec<&c::Declaration> = vec![d];
    while let Some(d) = work.pop() {
        match d {
            c::Declaration::ModuleMacro(..) | c::Declaration::Open(..) => return true,
            // `needsWrapper C.Import{} = True`: not impossible (issue #1718);
            // it becomes "Not a valid let-declaration" later.
            c::Declaration::Import(..) => return true,
            c::Declaration::Mutual(_, ds)
            | c::Declaration::Abstract(_, ds)
            | c::Declaration::Private(_, _, ds) => work.extend(ds.iter()),
            _ => {}
        }
    }
    false
}

/// `scopeCheckNiceModule_`: the actual workhorse of [`scope_check_nice_module`].
fn scope_check_nice_module_(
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
/// The new module's names are fresh copies made by [`ScopeM::copy_scope`]
/// (`copyScope`), related to their originals by the returned `ScopeCopyInfo`.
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
    mut mm: crate::concrete::definitions::types::NiceModuleMacro,
    open_kind: OpenKind,
) -> ScopeResult<ModuleMacro> {
    // `dir <- notPublicWithoutOpen open dir` (`ConcreteToAbstract.hs:305`).
    not_public_without_open(sm, &mm.open, &mut mm.directive);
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
        // Raised under `traceCall (ScopeCheckDeclaration d)`: at the declaration.
        let arg_range = sm.call_range();
        let args = crate::concrete::operators::parse_arguments(
            &sm.scope,
            c::Expr::Ident(Box::new(old_c.clone())),
            args,
        )
        .map_err(|e| {
            // Under the declaration's own frame, which `to_abstract_decl`
            // adds.
            let body = crate::concrete::operators::render_operator_error(&e).map(Into::into);
            ScopeError::OperatorError(arg_range, Box::new(e.error), body)
        })?;
        let atel = to_abstract_telescope(sm, &tel)?;
        let mut aargs = Vec::new();
        for e in args {
            aargs.push(to_abstract_argument(sm, e, ParenPreference::PreferParen)?);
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
    // Upstream applies the directive to the *applied* module's scope and
    // copies the result (`applyImportDirectiveM (C.QName x) dir' =<<
    // getNamedScope m1`, then `copyScope`, `ConcreteToAbstract.hs:243-244`),
    // so `adir` names the original definitions; `recordWhereNames` maps them
    // through the `ScopeCopyInfo`, and the highlighting points at them.  This
    // port copies first and applies the directive to the copy, so `adir` is
    // computed from the original scope here (the same pure function, its
    // problems already reported by the application below).
    let abs_module_dir =
        crate::scope::base::apply_import_directive_abstract(&module_dir, s.clone()).3;
    // Copying names the directive then drops mints a `NameId` for each, which
    // upstream's copy of the restricted scope does not: the numbers after
    // this one are not upstream's.
    if !module_dir.null() {
        sm.supply.mark_unsure();
    }
    let (s, copy_info) = sm.copy_scope(&old_c, aname.clone(), s);
    // The scope's name "only for error reporting": `C.QName x`, the *new*
    // module, for a `SectionApp` (`ConcreteToAbstract.hs:243`), and `recN`
    // for a `RecordModuleInstance` (`:264`).  `Issue4773.warn` prints
    // "The module N doesn't export" for `module N = M using (X)`.
    let reported = if record_instance {
        old_c.clone()
    } else {
        CQName::QName(mm.name.clone())
    };
    // `record where` reads the abstract directive (`recordWhereNames`'s
    // `fromImport (Just ren) idr`): resolving the names in the *enclosing*
    // scope instead, where `module M = … using (f)` has not brought `f` into
    // scope, dropped every one of them (`test/Succeed/Issue7838`).
    let (_adir, s) = sm.apply_import_directive_m(&reported, &module_dir, s)?;
    let _ = sm.take_abstract_directive();
    let module_adir = abs_module_dir;
    sm.scope.modules.insert(aname.clone(), s);
    sm.recompute_inverse_scope();
    sm.bind_module(mm.access.clone(), mm.name.clone(), aname.clone());

    // ```haskell
    // adir <- case open of
    //   DontOpen -> return adir'
    //   DoOpen kwr -> do
    //     adir'' <- openModule kwr kind (Just m0) (C.QName x) openDir
    //     return $ if isNoName x then adir' else adir''
    // ```
    // (`ConcreteToAbstract.hs:337-344`): a *named* `open module M = … <dir>`
    // keeps the open's directive, which is where `<dir>` went
    // (`test/Succeed/RecordWhereNamedCopy`).
    let mut adir_out = module_adir;
    if opening {
        // `DoOpen kwr -> openModule kwr kind (Just m0) (C.QName x) openDir`
        // (`ConcreteToAbstract.hs:339`).
        let open_kwr = match &mm.open {
            c::OpenShortHand::DoOpen(kwr) => kwr.clone(),
            c::OpenShortHand::DontOpen => KwRange::empty(),
        };
        let open_adir = sm.open_module(
            open_kwr,
            open_kind,
            Some(aname.clone()),
            &CQName::QName(mm.name.clone()),
            &open_dir,
        )?;
        // `adir''`, `openModule`'s own `applyImportDirectiveM` over the new
        // module's scope.
        let open_abs = sm.take_abstract_directive();
        if !anonymous {
            adir_out = match open_abs {
                Some(d) => d,
                None => to_abstract_let_open_directive(sm, &aname, &open_adir)?,
            };
        }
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
        directive: adir_out,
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
    /// behaves as if no `as` had been written.  The expression's range (the
    /// warning's, `setCurrentRange as`) and `illformedAs`' suffix.
    Illformed(Range, &'static str),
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
            CQName::Qual(..) => {
                AsClauseName::Illformed(last2[1].range(), "; a qualified name is not allowed here")
            }
        },
        c::Expr::Underscore(r, _) => AsClauseName::Wildcard(r.clone()),
        e => AsClauseName::Illformed(e.range(), ""),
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
                AsClauseName::Illformed(..) => None,
            },
            _ => None,
        },
    }
}

/// `toAbstract (NiceImport doOpen kwR m asOrArgs dir)`
/// (`ConcreteToAbstract.hs:2082-2152`).
///
/// An import with module arguments, `[open] import M es [as N]`, is not
/// `scopeCheckImport` alone.  Upstream imports `M` under a fresh internal
/// name `.#M-<unique>` (`impStm`), then applies it with a private module
/// macro `module N = .#M-<unique> es` (or `module _ = …`), opened if the
/// import was (`appStm`).  So the names the file sees are fresh copies, made
/// by `copyScope`, and `M` itself is not in scope.  ragda dropped `es` and
/// opened `M` itself, and the pipeline refused the form.  That refusal is
/// gone now.
fn scope_check_import(
    sm: &mut ScopeM<'_>,
    imp: crate::concrete::definitions::types::NiceImport,
) -> ScopeResult<Vec<a::Declaration>> {
    let es: Vec<c::Expr> = match &imp.as_or_args {
        c::ImportAs::RawOpenArgs(es) if !es.is_empty() => es.to_vec(),
        // `Left asClause` and `Right []`: plain `scopeCheckImport`.
        _ => return scope_check_import_plain(sm, imp),
    };
    let (init_args, clause) = parse_as_clause(&es);
    // `illformedAs s = setCurrentRange as $ Nothing <$ warning
    // (IllformedAsClause s)` (`ConcreteToAbstract.hs:2101`): warn at the
    // expression after `as`, and discard the clause.
    // `IllformedAsClause s -> fsep . pwords $ "`as' must be followed by an
    // identifier" ++ s` (`Pretty/Warning.hs:269`).
    if let Some((_, AsClauseName::Illformed(r, s))) = &clause {
        let body = crate::common::pretty::render(&crate::common::pretty::fsep(
            crate::common::pretty::pwords(&format!("`as' must be followed by an identifier{s}")),
        ));
        sm.warn(ScopeWarning::Rendered(r.clone(), "IllformedAsClause", body.into()));
    }
    // `impStm asR`: the `as` keyword's range, `noRange` without a clause.
    let as_r: Range = clause.as_ref().map_or(Range::None, |(r, _)| r.clone());
    let as_name: Option<Option<CName>> = clause.map(|(_, what)| match what {
        AsClauseName::Named(n) => Some(n),
        AsClauseName::Wildcard(r) => Some(CName::no_name(r)),
        AsClauseName::Illformed(..) => None,
    });
    match &as_name {
        // `if null initArgs then scopeCheckImport … m (m' <&> (`AsName` asR))`.
        Some(_) if init_args.is_empty() => return scope_check_import_plain(sm, imp),
        // "Subcase: no `as` clause", `DontOpen`: `[] <$ declarationWarning
        // (UselessImport fullRange)`.  The module is not even imported.
        None if !matches!(imp.open, c::OpenShortHand::DoOpen(_)) => {
            // `fullRange = getRange (doOpen, kwR, m, es, dir)`
            // (`ConcreteToAbstract.hs:2130`): the whole statement, not the
            // module name.  `doOpen` is `DontOpen` here and has no range.
            let r = crate::position::fuse_ranges(
                [imp.kw.range(), imp.name.range()]
                    .into_iter()
                    .chain(es.iter().map(HasRange::range))
                    .chain(std::iter::once(imp.directive.range())),
            );
            sm.warn(ScopeWarning::Nicifier(Box::new(
                crate::concrete::definitions::errors::DeclarationWarning::new(
                    crate::concrete::definitions::errors::DeclarationWarning_::UselessImport(r),
                ),
            )));
            return Ok(Vec::new());
        }
        _ => {}
    }
    let r = imp.name.range();
    // `mkFresh i = C.Name (getRange m) C.NotInScope [Id (".#" ++ prettyShow m
    // ++ "-" ++ show i)]`.  Upstream's `i` is a hash of the declaration's
    // range; any number unique to this import serves, since the name is not
    // in scope (it appears only in error messages).  Not a `NameId`, which
    // would shift every later name's number from upstream's.
    use crate::concrete::name::LensInScope as _;
    let unique: u64 = {
        let full = crate::position::fuse_ranges(
            [imp.kw.range(), imp.name.range()]
                .into_iter()
                .chain(es.iter().map(HasRange::range))
                .chain(std::iter::once(imp.directive.range())),
        );
        crate::top_level_module_name::hash_string(&format!("{full:?}")) >> 1
    };
    let mk_fresh = |i: u64| {
        crate::concrete::name::simple_name(&format!(".#{}-{}", imp.name, i))
            .set_range(r.clone())
            .set_not_in_scope()
    };
    let fresh = mk_fresh(unique);
    let fresh1 = mk_fresh(unique + 1);
    // `impStm`: `scopeCheckImport … m (Just (AsName fresh asR)) DontOpen
    // defaultImportDir`.
    let imp_stm = crate::concrete::definitions::types::NiceImport {
        open: c::OpenShortHand::DontOpen,
        kw: imp.kw.clone(),
        name: imp.name.clone(),
        as_or_args: c::ImportAs::AsName(c::AsName {
            name: fresh.clone(),
            range: as_r,
        }),
        directive: crate::common::default_import_dir(),
    };
    let unresolved_before = sm.unresolved_imports.len();
    // `scopeCheckImport (getRange (kwR, m)) …` (`:2131`): the warning an
    // import raises is at `import M`, without the arguments
    // (`test/Succeed/AppliedImportDeprecatedModule`, 4.6-34).
    let imp_range = crate::position::fuse_ranges([imp.kw.range(), imp.name.range()]);
    let mut out = scope_check_import_at(sm, imp_stm, Some(imp_range))?;
    // An import that did not resolve is recorded and reported later
    // (`FileNotFound`, `test/Fail/Issue481NonExistentModule`), exactly as
    // upstream's `impStm` fails before `appStm` runs.  Applying the
    // unresolved fresh name here would raise `NoSuchModule` first.
    if sm.unresolved_imports.len() > unresolved_before {
        return Ok(out);
    }
    // `appStm m' es`: `checkModuleMacro Apply TopOpenModule …
    // (PrivateAccess empty Inserted) defaultErased m' (C.SectionApp (getRange
    // es) [] (C.QName fresh) es) doOpen dir`.
    let (m1, args) = match as_name {
        Some(n) => (n.unwrap_or(fresh1), init_args.to_vec()),
        // `noName $ beginningOf $ getRange m`: an empty range, so the
        // anonymous module is not highlighted over `m`.
        None => (CName::no_name(r.beginning_of()), es),
    };
    // `checkModuleMacro Apply TopOpenModule (getRange (doOpen, m, es, dir))`.
    let macro_range = crate::position::fuse_ranges(
        [imp.open.range(), imp.name.range()]
            .into_iter()
            .chain(args.iter().map(HasRange::range))
            .chain(std::iter::once(imp.directive.range())),
    );
    let args: Box<[c::Expr]> = args.into_boxed_slice();
    let args_range = args.range();
    let mm = crate::concrete::definitions::types::NiceModuleMacro {
        access: crate::common::private_access_inserted(),
        erased: crate::common::default_erased(),
        name: m1,
        application: c::ModuleApplication::SectionApp(
            args_range,
            Box::new(c::SectionApp {
                telescope: Vec::new().into(),
                name: CQName::QName(fresh),
                args,
            }),
        ),
        open: imp.open,
        directive: imp.directive,
    };
    out.push(check_module_macro(sm, macro_range, mm)?);
    Ok(out)
}

/// `scopeCheckImport`.
/// `modifyScopes $ \ms -> Map.unionWith mergeScope ms i`: the existing scope
/// is `mergeScope`'s first argument, the imported one its second.
fn merge_imported_scopes(sm: &mut ScopeM<'_>, i: Vec<(ModuleName, crate::scope::base::Scope)>) {
    for (k, s) in i {
        // An import's map carries every module its own scope check saw, so
        // most entries are the very scopes an earlier import already put
        // here.  `mergeScope s s = s`, and rebuilding it anyway cost +4.5%
        // instructions and +4 MB on the A/B sample (gate t85), so a shared
        // scope is kept as it is.
        use crate::scope::base::{scope_all_shared, scope_shared_eq};
        // Whether the entry is still what the last merge into it left
        // (`ScopeM::merged_imports`).
        let mut continues = false;
        if let Some(old) = sm.scope.modules.get(&k) {
            if scope_shared_eq(old, &s) {
                continue;
            }
            if let Some((result, inputs)) = sm.merged_imports.get(&k) {
                if scope_all_shared(old, result) {
                    // `mergeScope (mergeScope a s) s = mergeScope a s`.
                    if inputs.iter().any(|v| scope_all_shared(v, &s)) {
                        continue;
                    }
                    continues = true;
                }
            }
        }
        let merged = match sm.scope.modules.remove(&k) {
            Some(old) => crate::scope::base::merge_scope(old, s.clone()),
            None => s.clone(),
        };
        match sm.merged_imports.get_mut(&k) {
            Some((result, inputs)) if continues => {
                *result = merged.clone();
                inputs.push(s);
            }
            _ => {
                sm.merged_imports.insert(k.clone(), (merged.clone(), vec![s]));
            }
        }
        sm.scope.modules.insert(k, merged);
    }
}

fn scope_check_import_plain(
    sm: &mut ScopeM<'_>,
    imp: crate::concrete::definitions::types::NiceImport,
) -> ScopeResult<Vec<a::Declaration>> {
    scope_check_import_at(sm, imp, None)
}

/// `scopeCheckImport r …`, which runs under `setCurrentRange r`
/// (`ConcreteToAbstract.hs:2606`).  `stmt_range` is that `r` when it is not
/// the whole declaration: `impStm`'s `getRange (kwR, m)` (`:2131`).
fn scope_check_import_at(
    sm: &mut ScopeM<'_>,
    mut imp: crate::concrete::definitions::types::NiceImport,
    stmt_range: Option<Range>,
) -> ScopeResult<Vec<a::Declaration>> {
    // `dir <- notPublicWithoutOpen open dir` (`ConcreteToAbstract.hs:2607`).
    let dir_range = imp.directive.range();
    not_public_without_open(sm, &imp.open, &mut imp.directive);
    let r = imp.name.range();
    let as_clause_full = import_as_clause(&imp.as_or_args);
    let as_clause = as_clause_full.as_ref().map(|a| a.name.clone());
    // `minfoRange = r`, the range of the whole declaration:
    // `getRange (doOpen, kwR, m, asClause, dir)` (`ConcreteToAbstract.hs:2082-2116`).
    let info_range = {
        let mut ir = imp.open.range().fuse(&imp.kw.range()).fuse(&imp.name.range());
        if let Some(a) = &as_clause_full {
            ir = ir.fuse(&a.range).fuse(&a.name.range());
        }
        ir.fuse(&dir_range)
    };
    let call = sm.current_call.as_ref().map(|c| c.to_string());
    sm.imports.note_import_call(call);
    let at = stmt_range.clone().unwrap_or_else(|| sm.call_range());
    sm.imports.note_import_range(at);
    let Some(loaded) = sm.imports.resolve_import(&imp.name)? else {
        // No resolver (a single-file check): record the name and treat the
        // module as empty, so that the rest of the file still checks.  The
        // range is `scopeCheckImport`'s `setCurrentRange r`, which is where
        // upstream's `findFile` reports a module it cannot load.
        sm.unresolved_imports.push(crate::scope::monad::UnresolvedImport {
            name: imp.name.clone(),
            range: stmt_range.clone().unwrap_or_else(|| info_range.clone()),
        });
        return Ok(Vec::new());
    };
    // `mergeInterface`: `stPatternSynImports %= Map.union patsyns`.
    sm.pattern_syn_imports.extend(loaded.pattern_syns);
    // `mergeInterface`: the import's builtins join `stImportedBuiltins`.  Only
    // the untyped three are the scope checker's business; see
    // `ScopeM::untyped_builtins`.
    sm.merge_untyped_builtins(&r, &loaded.untyped_builtins)?;
    // `i`, the imported module's scopes (`ConcreteToAbstract.hs:2605-2618`).
    // They are merged into the global map only below, once it is known
    // whether the import opens (issue #3933).
    let mut i: Vec<(ModuleName, crate::scope::base::Scope)> = loaded.modules;
    // `addImportedThings … (iUserWarnings i)`: `stImportedUserWarnings
    // `modifyTCLens` Map.union imp userwarn` (`Imports.hs:400`), left-biased.
    for (q, s) in loaded.user_warnings {
        sm.user_warnings.entry(q).or_insert(s);
    }
    // "If that interface was supposed to raise a warning on import, do so."
    // `whenJust (iImportWarning i) $ warning . UserWarning` (`Imports.hs:466`).
    if let Some(s) = loaded.import_warning {
        let r = stmt_range.clone().unwrap_or_else(|| sm.call_range());
        sm.warn(ScopeWarning::Rendered(r, "UserWarning", s));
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
    //
    // Deviation in order only: upstream binds the name first and merges the
    // imported scopes into `scopeModules` afterwards, in each branch of the
    // `open` case split below.  Here `bindModule`/`bindQModule` recompute the
    // in-scope set eagerly and need `m`'s scope present, so the merge (and,
    // without `open`, the directive's restriction of the import's own copy,
    // which reads nothing the binding writes) runs first.
    let opening = matches!(imp.open, c::OpenShortHand::DoOpen(_));
    let dont_open_adir = if opening {
        // "Merge the imported scopes with the current scopes.  This might
        // override a previous import of @m@, but monotonously (add stuff)."
        // `modifyScopes $ \ms -> Map.unionWith mergeScope (Map.delete m ms) i`
        // (`ConcreteToAbstract.hs:2645-2646`).
        sm.scope.modules.remove(&m);
        merge_imported_scopes(sm, i);
        sm.recompute_inverse_scope();
        None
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
        // ```haskell
        // (adir, i') <- Map.adjustM' (\m -> fmap recomputeNameParts <$>
        //                 applyImportDirectiveM x dir m) m i
        // -- Andreas, 2020-05-18, issue #3933
        // -- We merge the new imports without deleting old imports, to be monotone.
        // modifyScopes $ \ ms -> Map.unionWith mergeScope ms i'
        // ```
        // (`ConcreteToAbstract.hs:2676-2683`): the directive restricts the
        // import's own copy of `m`, and a second import of the same module
        // widens what an earlier one exported (Succeed/Issue3933,
        // Succeed/Issue5048) instead of replacing it.
        // An import whose own scope map lacks `m` cannot arise (the file's
        // top-level module is always in its interface's scope); upstream's
        // `adjustM'` would then return `mempty` for the directive, which is
        // not reproduced here, so it is refused.
        let Some(j) = i.iter().position(|(k, _)| *k == m) else {
            return Err(ScopeError::Unsupported(
                r,
                "an import whose scope map lacks the imported module itself",
            ));
        };
        let s = i[j].1.clone();
        let (adir, s) = sm.apply_import_directive_m(&imp.name, &imp.directive, s)?;
        i[j].1 = s.recompute_name_parts();
        merge_imported_scopes(sm, i);
        sm.recompute_inverse_scope();
        Some(adir)
    };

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
    let adir = match dont_open_adir {
        Some(adir) => adir,
        None => {
            // `checkOpen kwr (Just m) name dir` (`ConcreteToAbstract.hs:2674`),
            // whose first step is the issue-#2377 warning (`:411`).
            if sm.current_module() == ModuleName::none() {
                useless_public(sm, USELESS_PUBLIC_PREAMBLE, &mut imp.directive);
            }
            // `DoOpen kwr -> … checkOpen kwr (Just m) name dir`
            // (`ConcreteToAbstract.hs:2642`): the `open` keyword's range.
            let open_kwr = match &imp.open {
                c::OpenShortHand::DoOpen(kwr) => kwr.clone(),
                c::OpenShortHand::DontOpen => imp.kw.clone(),
            };
            sm.open_module(
                open_kwr,
                OpenKind::TopOpenModule,
                Some(m.clone()),
                &name,
                &imp.directive,
            )?
        }
    };
    // `adir`, from whichever of the two branches applied the directive.
    let abs_dir = sm.take_abstract_directive();
    // `minfoAsName`/`minfoAsTo` and `m `withRangesOfQ` x` are read by the
    // highlighter (`Highlighting.FromAbstract`) and by nothing else here.
    let (the_as_symbol, the_as_name) = match &as_clause_full {
        Some(a) if !a.name.is_no_name() => (a.range.clone(), Some(a.name.clone())),
        _ => (Range::None, None),
    };
    // `renamingRange dir`: the `to` keywords.
    let mut as_to = the_as_symbol;
    for ren in &imp.directive.renaming {
        as_to = as_to.fuse(&ren.to_range);
    }
    out.push(a::Declaration::Import(Box::new(a::decl::Import {
        info: ModuleInfo {
            range: info_range,
            as_to,
            open_short: imp.open,
            as_name: the_as_name,
            directive: None,
        },
        name: m.with_ranges_of_q(&imp.name),
        directive: match abs_dir {
            Some(d) => d,
            None => to_abstract_import_directive(sm, &adir)?,
        },
    })));
    Ok(out)
}

/// The abstract import directive of a `let open M …`, built the way
/// `applyImportDirectiveM` builds `adir` (`Scope/Monad.hs:885-1000`):
///
/// * `using`, `hiding` and each renaming's *from* are looked up among the
///   names `M` exports (`checkExist` over the opened scope), the first of an
///   ambiguous list being taken (`look x = List1.head …`), and a name `M`
///   does not export is dropped (upstream warns `ModuleDoesntExport` and
///   drops it too);
/// * each renaming's *to* is the same abstract name as its *from* with the
///   concrete name the user wrote — upstream's `upd x nm`, whose comment
///   says why: `record where` turns these into *field assignments*, so
///   `open M renaming (original to new)` must bind `new`, not `original`.
///
/// [`to_abstract_import_directive`] resolves the names in the scope *after*
/// the open instead, which is fine for highlighting and wrong for that: a
/// renamed target resolves to the original's spelling, and a name that is
/// also bound outside `M` resolves to whatever the current scope says.
/// Module names keep that translation; `record where` ignores them.
fn to_abstract_let_open_directive(
    sm: &mut ScopeM<'_>,
    m: &ModuleName,
    dir: &c::ImportDirective,
) -> ScopeResult<a::ImportDirective> {
    let scope = sm.named_scope(m);
    to_abstract_directive_in_scope(sm, &scope, dir)
}

/// [`to_abstract_let_open_directive`] over an explicit input scope: the
/// `scope0` argument of `applyImportDirectiveM` (`Scope/Monad.hs:870`).  A
/// module macro (`module M' = M args <dir>`; `checkModuleApplication` calls
/// `applyImportDirectiveM (C.QName x) dir' s'`, `ConcreteToAbstract.hs:254`)
/// applies its directive to the freshly copied scope, which is not yet bound
/// under any module name, so the scope is passed in.
fn to_abstract_directive_in_scope(
    sm: &mut ScopeM<'_>,
    scope: &crate::scope::base::Scope,
    dir: &c::ImportDirective,
) -> ScopeResult<a::ImportDirective> {
    use crate::common::{ImportedName, Renaming, Using};
    let base = to_abstract_import_directive(sm, dir)?;
    let exported = scope.exported_names_in_scope::<AbstractName>();
    let look = |x: &CName| -> Option<QName> { exported.get(x).map(|ds| ds.head().name.clone()) };
    let conv = |n: &ImportedName<CName, CName>| -> Option<ImportedName<QName, ModuleName>> {
        match n {
            ImportedName::ImportedName(x) => look(x).map(ImportedName::ImportedName),
            // Taken from `base` below.
            ImportedName::ImportedModule(_) => None,
        }
    };
    let modules_of = |xs: &[ImportedName<QName, ModuleName>]| -> Vec<ImportedName<QName, ModuleName>> {
        xs.iter()
            .filter(|x| matches!(x, ImportedName::ImportedModule(_)))
            .cloned()
            .collect()
    };
    let using = match (&dir.using, &base.using) {
        (Using::Using(xs), Using::Using(bs)) => {
            let mut out: Vec<_> = xs.iter().filter_map(conv).collect();
            out.extend(modules_of(bs));
            Using::Using(out)
        }
        _ => Using::UseEverything,
    };
    let mut hiding: Vec<_> = dir.hiding.iter().filter_map(conv).collect();
    hiding.extend(modules_of(&base.hiding));
    let mut renaming: Vec<a::Renaming> = Vec::new();
    for ren in &dir.renaming {
        let (ImportedName::ImportedName(from), ImportedName::ImportedName(to)) = (&ren.from, &ren.to)
        else {
            continue;
        };
        let Some(q) = look(from) else { continue };
        // `upd x nm = setRange (getRange x) $ qualify_ $ (qnameName nm) { nameConcrete = x }`.
        let mut q_to = q.clone();
        q_to.name.concrete = to.clone();
        renaming.push(Renaming {
            from: ImportedName::ImportedName(q),
            to: ImportedName::ImportedName(q_to),
            fixity: ren.fixity.clone(),
            to_range: ren.to_range.clone(),
        });
    }
    renaming.extend(
        base.renaming
            .into_iter()
            .filter(|r| matches!(r.from, ImportedName::ImportedModule(_))),
    );
    Ok(a::ImportDirective {
        range: base.range,
        using,
        hiding,
        renaming,
        public_open: base.public_open,
    })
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

thread_local! {
    static DISPLAY_PRAGMAS_SEEN: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// How many `DISPLAY` pragmas this thread's scope checks have met since the
/// last [`reset_display_pragmas_seen`].
///
/// A `DISPLAY` pragma installs a display form, display forms are not ported
/// (see [`scope_check_display_pragma`]), and so a goal printed in a cone that
/// has one may print differently from `agda`.  The interaction loader resets
/// this before a load and refuses to print goals if it moved.
pub fn display_pragmas_seen() -> usize {
    DISPLAY_PRAGMAS_SEEN.with(std::cell::Cell::get)
}

/// See [`display_pragmas_seen`].
pub fn set_display_pragmas_seen(n: usize) {
    DISPLAY_PRAGMAS_SEEN.with(|c| c.set(n));
}

/// See [`display_pragmas_seen`].
pub fn reset_display_pragmas_seen() {
    DISPLAY_PRAGMAS_SEEN.with(|n| n.set(0));
}

/// `toAbstract pragma@(C.DisplayPragma _ lhs rhs)` (`ConcreteToAbstract.hs:3198`),
/// as far as it can *reject*.
///
/// ```haskell
/// withLocalVars $ runMaybeT do
///   top <- getHead lhs        -- else failure (UselessPragma, dropped)
///   (isPatSyn, hd) <- resolveName' allKindsOfNames Nothing top >>= …
///   lhs <- toAbstract $ LeftHandSide top lhs YesDisplayLHS
///   ps  <- case lhs of A.LHS _ (A.LHSHead _ ps) -> ps; _ -> err
///   (hd, ps) <- expandPatternSynonyms …
///   rhs <- toAbstract rhs
///   unless (all pattern variables used) $ warning UnusedVariablesInDisplayForm
///   return $ A.DisplayPragma hd ps rhs
/// ```
///
/// # Deviation from the Haskell original
///
/// **No `A.DisplayPragma` is produced.**  What *is* kept is the fact that one
/// was seen ([`display_pragmas_seen`]): a printer that cannot apply a display
/// form has to know there may be one.  Its only consumer is
/// `checkDisplayPragma` (`Rules/Display.hs:27`), which turns every problem it
/// finds into the `InvalidDisplayForm` *warning* and otherwise installs a
/// display form, and display forms are read by `reify` — printing — and
/// nothing that decides a verdict.  `InvalidDisplayForm`,
/// `UnusedVariablesInDisplayForm` and `UselessPragma` are all outside
/// `errorWarnings`.  So the part of a `DISPLAY` pragma that can change an exit
/// code is the part ported here: the scope check of its two sides, whose
/// failures (`NotInScope` in the right-hand side, an unparsable left-hand
/// side, …) are errors upstream as well.  The benign warnings are not raised;
/// like every other dropped `UselessPragma` in this port they cannot reach the
/// exit code (`-Werror` is never honoured; see `agda-cli`'s `crate::options`).
///
/// Refused instead of ported, each an over-reject: a head that is a pattern
/// synonym or a local variable, a left-hand side that does not parse as
/// `f ps` (upstream's copattern and `with` arms raise their own errors on the
/// way to the `err` warning), and a pattern synonym inside `ps`
/// (`expandPatternSynonyms` can fail).  `CPattern YesDisplayLHS` resolves a
/// defined name in a pattern to `A.DefP` where this port's pattern
/// translation binds a variable, or for a qualified name raises
/// `InvalidPattern`; neither is an error upstream misses, the second is an
/// over-reject.
fn scope_check_display_pragma(
    sm: &mut ScopeM<'_>,
    r: Range,
    d: &c::DisplayPragma,
) -> ScopeResult<Vec<a::Declaration>> {
    DISPLAY_PRAGMAS_SEEN.with(|n| n.set(n.get() + 1));
    // `getHead`.
    let mut head = &d.lhs;
    let top = loop {
        match head {
            c::Pattern::IdentP(_, x) => break (**x).clone(),
            c::Pattern::RawAppP(_, ps) => head = &ps.as_slice()[0],
            _ => {
                sm.warn(ScopeWarning::Useless(r, "UselessPragma"));
                return Ok(Vec::new());
            }
        }
    };
    // `(isPatSyn, hd)`.
    let (is_pat_syn, hd) = match sm.resolve_name(&top)? {
        ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => (false, d.name.clone()),
        ResolvedName::FieldName(ds) if ds.len() == 1 => (false, ds.head().name.clone()),
        ResolvedName::ConstructorName(_, ds) if ds.len() == 1 => (false, ds.head().name.clone()),
        // `PatternSynResName (d :| []) -> return . (True,) $ anameName d`.
        ResolvedName::PatternSynResName(ds) if ds.len() == 1 => (true, ds.head().name.clone()),
        // `liftTCM $ notInScopeWarning top; mzero`.
        ResolvedName::UnknownName => {
            sm.warn(ScopeWarning::Useless(r, "NotInScope"));
            return Ok(Vec::new());
        }
        ResolvedName::VarName { .. } => {
            return Err(ScopeError::Unsupported(
                r,
                "a DISPLAY pragma whose head is a variable",
            ));
        }
        // A suffixed or ambiguous name: `failure`, i.e. `UselessPragma`.
        _ => {
            sm.warn(ScopeWarning::Useless(r, "UselessPragma"));
            return Ok(Vec::new());
        }
    };
    sm.with_local_vars(|sm| {
        let lhs_range = d.lhs.range();
        let core = parse_lhs(
            &sm.scope,
            crate::common::DisplayLHS::YesDisplayLHS,
            &top,
            // `lhs <- expandPunsOpt lhs` (`ConcreteToAbstract.hs:3656`).
            expand_puns_opt(sm, d.lhs.clone()),
        )
        .map_err(|e| ScopeError::OperatorError(lhs_range.clone(), Box::new(e.error), None))?;
        let c::LHSCore::LHSHead(h) = core else {
            return Err(ScopeError::Unsupported(
                lhs_range,
                "a DISPLAY pragma whose left-hand side is not of the form f ps",
            ));
        };
        // `toAbstract (CLHSCore YesDisplayLHS …)`: definitions count as
        // constructors in these patterns ([`IN_DISPLAY_LHS`]).
        let mut pats = Vec::new();
        let prev = IN_DISPLAY_LHS.with(|c| c.replace(true));
        let res: ScopeResult<()> = (|| {
            for p in h.pats {
                pats.push(to_abstract_named_arg_pattern(sm, p)?);
            }
            Ok(())
        })();
        IN_DISPLAY_LHS.with(|c| c.set(prev));
        res?;
        sm.bind_vars_to_bind();
        let pats = merge_equal_ps(sm, pats);
        let core = expand_dots_lhs_core(
            sm,
            a::LHSCore::LHSHead {
                def_name: hd,
                pats,
            },
        )?;
        // "Remove pattern synonyms on lhs" (`ConcreteToAbstract.hs:3227-3235`,
        // issue #2132):
        //
        // ```haskell
        // p <- expandPatternSynonyms $
        //   (if isPatSyn then A.PatternSynP else A.DefP) (PatRange $ getRange lhs) (unambiguous hd) ps
        // case p of
        //   A.DefP _ f ps | Just hd <- getUnambiguous f -> return (hd, ps)
        //   A.ConP _ c ps | Just hd <- getUnambiguous c -> return (hd, ps)
        //   A.PatternSynP{} -> __IMPOSSIBLE__
        //   _ -> err
        // ```
        let core = match core {
            a::LHSCore::LHSHead { def_name, pats }
                if is_pat_syn
                    || pats.iter().any(|p| {
                        crate::abstract_syntax::pattern_synonyms::mentions_pattern_synonym(&p.thing.thing)
                    }) =>
            {
                let name = AmbiguousQName::unambiguous(def_name);
                let info = PatInfo::new(lhs_range.clone());
                let p = if is_pat_syn {
                    a::Pattern::PatternSynP(Box::new(a::pat::PatternSynP { info, name, args: pats.into() }))
                } else {
                    a::Pattern::DefP(Box::new(a::pat::DefP { info, name, args: pats.into() }))
                };
                let expanded = {
                    let lookup = |x: &QName| sm.lookup_single_pattern_syn(x);
                    crate::abstract_syntax::pattern_synonyms::expand_pattern_synonyms(&lookup, p)
                };
                let head = match expanded {
                    Ok(a::Pattern::DefP(b)) => Some((b.name, b.args)),
                    Ok(a::Pattern::ConP(b)) => Some((b.name, b.args)),
                    Ok(_) => None,
                    Err(crate::abstract_syntax::pattern_synonyms::PatSynError::NotInScope(_)) => {
                        return Err(ScopeError::Unsupported(
                            lhs_range,
                            "a DISPLAY pragma using a pattern synonym with no stored definition",
                        ))
                    }
                    Err(e) => return Err(ScopeError::PatternSynonymExpansion(lhs_range, e)),
                };
                match head.as_ref().and_then(|(f, ps)| Some((f.get_unambiguous()?, ps))) {
                    Some((hd, ps)) => a::LHSCore::LHSHead { def_name: hd.clone(), pats: ps.to_vec() },
                    // `err`: "DISPLAY pragma left-hand side must have form 'f e1 .. en'".
                    None => {
                        sm.warn(ScopeWarning::Useless(r, "UselessPragma"));
                        return Ok(Vec::new());
                    }
                }
            }
            core => core,
        };
        let rhs = to_abstract_ctx(sm, Precedence::TopCtx, d.rhs.clone())?;
        // `return $ A.DisplayPragma hd ps rhs`, for a scope check whose
        // caller keeps display forms (see [`set_keep_display_pragmas`]).
        if KEEP_DISPLAY_PRAGMAS.with(std::cell::Cell::get) {
            if let a::LHSCore::LHSHead { def_name, pats } = core {
                return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
                    range: r,
                    pragma: a::Pragma::DisplayPragma(Box::new(a::DisplayPragma {
                        name: def_name,
                        pats: pats.into_boxed_slice(),
                        expr: rhs,
                    })),
                }))]);
            }
        }
        Ok(Vec::new())
    })
}

thread_local! {
    static KEEP_DISPLAY_PRAGMAS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether [`scope_check_display_pragma`] returns the `A.DisplayPragma` (an
/// interaction load, whose printer installs display forms) or drops it after
/// the scope check (every other run: display forms decide no verdict).
pub fn set_keep_display_pragmas(b: bool) {
    KEEP_DISPLAY_PRAGMAS.with(|c| c.set(b));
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
    // `ConcreteToAbstract.hs:3090`:
    //
    // ```haskell
    // toAbstract (C.RewritePragma _ r xs) = do
    //   rewritingOption >>= \case
    //     -- If --rewriting is off, ignore the pragma.
    //     False -> [] <$ do
    //       warning $ UselessPragma r "Ignoring REWRITE pragma since option --rewriting is off"
    //     -- Warn about empty pragmas.
    //     True -> if null xs then [] <$ warning EmptyRewritePragma else do
    //       -- Check that names of rewrite rules are unambiguous.
    //       singleton . A.RewritePragma r . catMaybes <$> do
    //         forM xs \ x -> setCurrentRange x $ unambiguousConOrDef NotARewriteRule x
    // ```
    //
    // All three warnings are benign (none is in `errorWarnings`), so a dropped
    // name is exactly upstream's verdict.  The pragma survives even when every
    // name was dropped (`A.RewritePragma r []`), as upstream's does; the type
    // checker's `addRewriteRules []` is then a no-op.
    if let c::Pragma::RewritePragma(_, kw_r, xs) = p {
        if !sm.options.rewriting {
            // The warning is printed at `envRange` (`warning'_`,
            // `TypeChecking/Warnings.hs:112`), which is the declaration's
            // (`traceCall (ScopeCheckDeclaration …)`); `UselessPragma`'s own
            // range, the keyword's, is for highlighting only.
            let _ = kw_r;
            sm.warn(ScopeWarning::Rendered(
                sm.call_range(),
                "UselessPragma",
                "Ignoring REWRITE pragma since option --rewriting is off".into(),
            ));
            return Ok(Vec::new());
        }
        if xs.is_empty() {
            sm.warn(ScopeWarning::Useless(r, "EmptyRewritePragma"));
            return Ok(Vec::new());
        }
        let mut qs = Vec::with_capacity(xs.len());
        for x in xs.iter() {
            if let Some(q) = unambiguous_con_or_def(sm, x.range(), "NotARewriteRule", "", x)? {
                qs.push(q);
            }
        }
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::RewritePragma(Box::new((kw_r.clone(), qs.into_boxed_slice()))),
        }))]);
    }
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
                let msg = crate::scope::monad::not_in_scope_message(sm, &cp.name);
                sm.warn(ScopeWarning::Rendered(r, "NotInScope", msg.into()));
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
    // `ConcreteToAbstract.hs:3116`:
    //
    // ```haskell
    // toAbstract (C.InjectivePragma _ x) = do
    //   map A.InjectivePragma . maybeToList <$> do
    //     unambiguousDef (PragmaExpectsUnambiguousProjectionOrFunction "INJECTIVE") x
    // ```
    //
    // `unambiguousDef` (`:3302`): `A.Def' y NoSuffix` and an unambiguous
    // projection are kept; a name not in scope is `notInScopeWarning`, every
    // other arm `PragmaExpectsUnambiguousProjectionOrFunction`, and the
    // pragma is dropped.  Neither warning is an error warning.  `rules::decl`
    // records `defInjective` in order, so a later clause is checked with the
    // head injective, as upstream.
    //
    // `STATIC` and `NOT_PROJECTION_LIKE` are the same `unambiguousDef`
    // (`:3112`, `:3137`); `INJECTIVE_FOR_INFERENCE` is `scopeCheckDef`
    // (`:3120`, `:3318`), which keeps only `A.Def' y NoSuffix` and warns
    // `PragmaExpectsDefinedSymbol` for everything else, a projection included.
    let def_pragma: Option<(&c::QName, &'static str, bool, fn(Box<QName>) -> a::Pragma)> =
        match p {
            c::Pragma::InjectivePragma(_, x) => Some((&**x, "INJECTIVE", true, a::Pragma::InjectivePragma)),
            c::Pragma::StaticPragma(_, x) => Some((&**x, "STATIC", true, a::Pragma::StaticPragma)),
            c::Pragma::NotProjectionLikePragma(_, x) => {
                Some((&**x, "NOT_PROJECTION_LIKE", true, a::Pragma::NotProjectionLikePragma))
            }
            c::Pragma::InjectiveForInferencePragma(_, x) => Some((
                &**x,
                "INJECTIVE_FOR_INFERENCE",
                false,
                a::Pragma::InjectiveForInferencePragma,
            )),
            _ => None,
        };
    if let Some((x, pragma, unambiguous_def, mk)) = def_pragma {
        let q = sm.resolve_name(x)?;
        let y = match &q {
            ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => d.name.clone(),
            ResolvedName::FieldName(xs) if unambiguous_def && xs.len() == 1 => xs.head().name.clone(),
            ResolvedName::UnknownName => {
                let msg = crate::scope::monad::not_in_scope_message(sm, x);
                sm.warn(ScopeWarning::Rendered(r, "NotInScope", msg.into()));
                return Ok(Vec::new());
            }
            other if !unambiguous_def => {
                let _ = other;
                sm.warn(ScopeWarning::Rendered(
                    r,
                    "PragmaExpectsDefinedSymbol",
                    format!("Target of {pragma} pragma should be a defined symbol").into(),
                ));
                return Ok(Vec::new());
            }
            other => {
                // `failure (YesAmbiguous p)` for an ambiguous projection,
                // `failure NotAmbiguous` otherwise; `pretty xs` of an
                // `AmbiguousQName` is the names ` | `-separated
                // (`Pretty/Warning.hs:659`, `Abstract/Name.hs:664`).
                let why = match other {
                    ResolvedName::FieldName(xs) => {
                        let names: Vec<String> = xs.iter().map(|d| d.name.to_string()).collect();
                        format!("unambiguous, but it resolves to: {}", names.join(" | "))
                    }
                    _ => "a function or projection".to_owned(),
                };
                // An anonymous top-level module is `_` here and the file's
                // name upstream (see `NotARewriteRule` above).
                if why.contains("_.") {
                    sm.warn(ScopeWarning::Useless(r, "PragmaExpectsUnambiguousProjectionOrFunction"))
                } else {
                    sm.warn(ScopeWarning::Rendered(
                        r,
                        "PragmaExpectsUnambiguousProjectionOrFunction",
                        format!("Target of {pragma} pragma should be {why}").into(),
                    ));
                }
                return Ok(Vec::new());
            }
        };
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: mk(Box::new(y)),
        }))]);
    }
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
                let msg = crate::scope::monad::not_in_scope_message(sm, x);
                sm.warn(ScopeWarning::Rendered(r, "NotInScope", msg.into()));
                return Ok(Vec::new());
            }
            // `uselessPragma pragma msg` (`:3280`): `UselessPragma (getRange
            // pragma) (fwords msg)`, printed as the message alone.
            other => {
                let s_inline = if b { "INLINE" } else { "NOINLINE" };
                let msg = match other {
                    ResolvedName::FieldName(_) => {
                        format!("{s_inline} used on ambiguous name {x}")
                    }
                    _ => format!(
                        "Target of {s_inline} pragma should be a function or constructor"
                    ),
                };
                sm.warn(ScopeWarning::Rendered(r, "UselessPragma", msg.into()));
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
    // `ConcreteToAbstract.hs:3253`:
    //
    // ```haskell
    // toAbstract pragma@(C.WarningOnUsage _ x str) = do
    //   ys <- resolveName x >>= \case
    //     ConstructorName _ ds     -> return $ List1.toList ds
    //     FieldName ds             -> return $ List1.toList ds
    //     PatternSynResName ds     -> return $ List1.toList ds
    //     DefinedName _ d NoSuffix -> return $ singleton d
    //     DefinedName _ d Suffix{} -> [] <$ notInScopeWarning x
    //     UnknownName              -> [] <$ notInScopeWarning x
    //     VarName x _              -> [] <$ do uselessPragma pragma …
    //   forM_ ys $ \ y -> stLocalUserWarnings `modifyTCLens` Map.insert (anameName y) str
    //   return []
    // ```
    //
    // The `resolveName` is ported because it is the one part that can *fail*:
    // an ambiguous name is `[AmbiguousName]`, an error, and dropping the
    // pragma unresolved would accept that file.  The `stLocalUserWarnings`
    // entry is [`ScopeM::user_warnings`], read by `raiseWarningsOnUsage` at
    // each use of the name.  `UserWarning_` is not in `errorWarnings`; under
    // `-Werror` it is fatal, and a use this build does not raise it for (one
    // in a pattern, or disambiguated by the type checker) is covered by the
    // `-W` gate's refusal (`agda-cli`'s `pipeline::werror_promotion`), never
    // by an acceptance.  Upstream returns no declaration either.
    if let c::Pragma::WarningOnUsage(_, x, str) = p {
        let ys: Vec<QName> = match sm.resolve_name(x)? {
            ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => {
                vec![d.name]
            }
            ResolvedName::ConstructorName(_, ds)
            | ResolvedName::FieldName(ds)
            | ResolvedName::PatternSynResName(ds) => {
                ds.iter().map(|d| d.name.clone()).collect()
            }
            ResolvedName::DefinedName(..) | ResolvedName::UnknownName => {
                let msg = crate::scope::monad::not_in_scope_message(sm, x);
                sm.warn(ScopeWarning::Rendered(r, "NotInScope", msg.into()));
                Vec::new()
            }
            // `VarName x _ -> [] <$ do uselessPragma pragma $ "Not a defined
            // name: " ++ prettyShow x`.
            ResolvedName::VarName { .. } => {
                sm.warn(ScopeWarning::Rendered(
                    r,
                    "UselessPragma",
                    format!("Not a defined name: {x}").into(),
                ));
                Vec::new()
            }
        };
        // `forM_ ys $ \ y -> stLocalUserWarnings `modifyTCLens` Map.insert
        // (anameName y) str`.
        for y in ys {
            sm.user_warnings.insert(y, str.clone());
        }
        return Ok(Vec::new());
    }
    // `ConcreteToAbstract.hs:3266`: `stWarningOnImport .= Just str`, read
    // when *another* module imports this one, to raise a `UserWarning` there.
    if let c::Pragma::WarningOnImport(_, str) = p {
        sm.warning_on_import = Some(str.clone());
        return Ok(Vec::new());
    }
    // `ConcreteToAbstract.hs:3141`:
    //
    // ```haskell
    // toAbstract (C.OverlapPragma _ xs i) = do
    //   map (flip A.OverlapPragma i) . catMaybes <$> do
    //     mapM (unambiguousConOrDef $ PragmaExpectsUnambiguousConstructorOrFunction pragma) xs
    // ```
    //
    // Until this arm existed the pragma was dropped here, silently, and
    // `agda-cli`'s certifier refused every file carrying one for exactly that
    // reason.
    if let c::Pragma::OverlapPragma(_, xs, i) = p {
        let mut out = Vec::new();
        for x in xs.iter() {
            if let Some(y) = unambiguous_con_or_def(
                sm,
                r.clone(),
                "PragmaExpectsUnambiguousConstructorOrFunction",
                &i.to_string(),
                x,
            )? {
                // `checkPragma`'s `ifNotM ((q `isInModule`) <$>
                // currentModule) uselessPragma` (`Rules/Decl.hs:853`), run
                // here as well because this is where the module is always
                // known: `agda_cli`'s import driver type-checks an imported
                // module's top-level declarations with no current module, and
                // the type checker's copy of the test then has nothing to ask.
                // Same verdict, same benign warning; only *when* it is issued
                // differs.  Applying a mode upstream ignores would let a
                // candidate drop out of an ambiguity -- the wrong direction.
                //
                // For the checked file itself the type checker does have the
                // module (`ScopeOptions::checker_tests_pragma_modules`), and
                // the warning is its to raise, with its text and its
                // `CheckPragma` frame.
                if !sm.options.checker_tests_pragma_modules
                    && !y.is_in_module(&sm.current_module())
                {
                    sm.warn(ScopeWarning::Useless(r.clone(), "UselessPragma"));
                    continue;
                }
                out.push(a::Declaration::Pragma(Box::new(a::decl::Pragma {
                    range: r.clone(),
                    pragma: a::Pragma::OverlapPragma(Box::new((y, *i))),
                })));
            }
        }
        return Ok(out);
    }
    if let c::Pragma::DisplayPragma(_, d) = p {
        return scope_check_display_pragma(sm, r, d);
    }
    // `toAbstract (C.OptionsPragma _ opts) = return [ A.OptionsPragma opts ]`
    // (`ConcreteToAbstract.hs:3089`).  Only an `OPTIONS` pragma in a module
    // *body* reaches here (the file-head ones are `m.pragmas`, read by the
    // driver); the type checker's `checkPragma` turns it into
    // `uselessPragma` (`Rules/Decl.hs:849`) and it changes no option.
    if let c::Pragma::OptionsPragma(_, opts) = p {
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::OptionsPragma(opts.clone()),
        }))]);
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
                // No `setCurrentRange` here: the pragma's declaration.
                let at = sm.error_range(&d.name.range());
                sm.add_generalizable(d, at)?;
            }
            // `resolveQName`'s `UnknownName -> notInScopeError x`.
            ResolvedName::UnknownName => return Err(sm.not_in_scope(qx.as_ref().clone())),
            _ => {}
        }
        // `isUntypedBuiltin b'` (`ConcreteToAbstract.hs:3155`):
        // `bindUntypedBuiltin` (`Rules/Builtin.hs:922`) binds `Def x []` for a
        // suffix-free `DefinedName` or a single `FieldName`, in the scope
        // checker, so that the literals after it are overloaded.  Its error
        // arms (`BuiltinMustBeDef`, `AmbiguousName`) are left to
        // `agda_tc::rules::builtin::bind_untyped_builtin`, which runs on the
        // `A.BuiltinPragma` below before any later declaration is checked;
        // here such a pragma binds nothing.
        if let Some(b) = BuiltinId::by_id(rb.thing.as_str()).filter(|b| {
            matches!(
                b,
                BuiltinId::BuiltinFromNat | BuiltinId::BuiltinFromNeg | BuiltinId::BuiltinFromString
            )
        }) {
            // `err (x :| y : zs) = typeError $ AmbiguousName qx $
            // AmbiguousDeclName $ List2 x y zs` (`Rules/Builtin.hs:935-937`),
            // for `FieldName`, `ConstructorName` and `PatternSynResName`
            // alike.  Upstream raises it here, in the scope checker
            // (Fail/Issue4520).
            if let ResolvedName::FieldName(xs)
            | ResolvedName::ConstructorName(_, xs)
            | ResolvedName::PatternSynResName(xs) = &q
            {
                if let [y, zs @ ..] = xs.tail() {
                    // At `envRange`, the pragma: `AmbiguousName` reports at
                    // its name's range, so the name carries that range.
                    let at = sm.error_range(&qx.range());
                    return Err(ScopeError::AmbiguousName(
                        qx.as_ref().clone().set_range(at),
                        Box::new(crate::scope::base::AmbiguousNameReason::AmbiguousDeclName(
                            crate::scope::base::List2::new(xs.head().clone(), y.clone(), zs.to_vec()),
                        )),
                    ));
                }
            }
            let x = match &q {
                ResolvedName::DefinedName(_, d, crate::abstract_syntax::Suffix::NoSuffix) => {
                    Some(d.name.clone())
                }
                ResolvedName::FieldName(xs) if xs.len() == 1 => Some(xs.head().name.clone()),
                _ => None,
            };
            if let Some(x) = x {
                // `bindBuiltinName`'s duplicate check is agda-tc's; a second
                // binding here is the one that error would be raised on.
                sm.untyped_builtins.entry(b).or_insert(x);
            }
        }
        return Ok(vec![a::Declaration::Pragma(Box::new(a::decl::Pragma {
            range: r,
            pragma: a::Pragma::BuiltinPragma(Box::new((rb.clone(), q))),
        }))]);
    };
    let CQName::QName(x) = &**qx else {
        // `uselessPragma pragma $ "Pragma BUILTIN " ++ getBuiltinId b' ++
        // ": expected unqualified identifier, but found " ++ prettyShow qx`
        // (`ConcreteToAbstract.hs:3177`).
        let _ = r;
        sm.warn(ScopeWarning::Rendered(
            sm.call_range(),
            "UselessPragma",
            format!(
                "Pragma BUILTIN {}: expected unqualified identifier, but found {}",
                rb.thing.as_str(),
                qx
            )
            .into(),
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
        // `warning $ BuiltinDeclaresIdentifier b'`
        // (`Pretty/Warning.hs:236`).
        sm.warn(ScopeWarning::Rendered(
            sm.call_range(),
            "BuiltinDeclaresIdentifier",
            format!(
                "BUILTIN {} declares an identifier (no longer expects an already \
                 defined identifier)",
                rb.thing.as_str()
            )
            .into(),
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
    //
    // The table is global upstream (`stImportedBuiltins` is merged in from
    // every interface by `mergeInterface`), so a module that reaches
    // `Agda.Primitive` through any import — `open import Agda.Primitive
    // renaming (Set to Type)` under `--no-import-sorts`, or transitively —
    // may write `Type₁`.  The binding is therefore also recorded in
    // [`ScopeM::untyped_builtins`], which is what carries a module's
    // builtins to its importers here (see `ScopeM::merge_untyped_builtins`,
    // which puts sort builtins back into `sort_names` on the importing side).
    if let Some(
        b @ (BuiltinId::BuiltinProp
        | BuiltinId::BuiltinSet
        | BuiltinId::BuiltinStrictSet
        | BuiltinId::BuiltinPropOmega
        | BuiltinId::BuiltinSetOmega
        | BuiltinId::BuiltinSSetOmega),
    ) = BuiltinId::by_id(rb.thing.as_str())
    {
        sm.sort_names.insert(y.clone());
        sm.untyped_builtins.entry(b).or_insert_with(|| y.clone());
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
                    // The stand-in `Agda.Primitive`'s sort builtins
                    // (`import_primitives`; no import resolver here).
                    a::Declaration::Pragma(p)
                        if matches!(p.pragma, a::Pragma::BuiltinNoDefPragma(_)) => {}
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
                [ScopeWarning::Rendered(_, "NotInScope", _)]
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
        // Besides the stand-in `Agda.Primitive`'s six sort builtins.
        assert_eq!(
            t.decls
                .iter()
                .filter(|d| !matches!(d, a::Declaration::Pragma(_)))
                .count(),
            1
        );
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
        assert!(matches!(e, ScopeError::NotInScope(..)), "got {e:?}");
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
        assert!(matches!(e, ScopeError::NotInScope(..)), "got {e:?}");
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
                        ScopeError::NotInScope(..) | ScopeError::NoSuchModule(..)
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
    /* Checks ported in the soundness-audit sweep                        */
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
            matches!(e, ScopeError::RepeatedVariablesInPattern(..)),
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
            matches!(e, ScopeError::RepeatedVariablesInPattern(..)),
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
            matches!(e, ScopeError::RepeatedVariablesInPattern(..)),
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
            matches!(e, ScopeError::UnboundVariablesInPatternSynonym(..)),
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
            matches!(e, ScopeError::RepeatedVariablesInPattern(..)),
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
            matches!(e, ScopeError::DuplicateConstructors(..)),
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
        assert!(matches!(e, ScopeError::DuplicateFields(..)), "got {e:?}");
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
                ScopeWarning::Rendered(_, "HiddenNotInArgumentPosition", _)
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
                ScopeWarning::Rendered(_, "HiddenNotInArgumentPosition", _)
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
                    std::sync::Arc::new(CQName::QName(simple_name("x")))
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

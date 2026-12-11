//! Resolving `import M`: the one service the scope checker cannot provide for
//! itself.
//!
//! `agda_syntax::scope::monad::ImportResolver` is the seam
//! (`agda-syntax` deliberately cannot read files); this is the driver's
//! implementation of it.  Upstream the same job is
//! `Agda.Interaction.Imports.scopeCheckImport` plus
//! `Agda.Interaction.FindFile.findFile`, reached through `TCM`.
//!
//! # What it does
//!
//! `import A.B.C` becomes a search for `A/B/C.agda` (or a literate extension)
//! under each *root*, in order; the first hit is read, parsed and
//! scope-checked with this same resolver, and the scopes it defines are handed
//! back to be merged into the importing file's scope.  Results are cached by
//! module name, so a diamond costs one load, and a cycle is broken rather than
//! recursing.
//!
//! # Roots, and where they come from
//!
//! In `getIncludeDirs` order, which is what decides ties:
//!
//! 1. every `-i`/`--include-path`, made absolute against the working
//!    directory, in the order given — or `.` if none were given, which is
//!    `defaultOptions`' behaviour;
//! 2. `<datadir>/lib/prim`, the primitive library ([`primitive_lib_dir`]).
//!    `setIncludeDirs` (`TypeChecking/Monad/Options.hs:299`) appends it to
//!    the include path unconditionally — `--no-libraries` does not remove it.
//!    `<datadir>` is `$Agda_datadir` when that is set (Cabal's `Paths_Agda`
//!    reads it), and otherwise the data directory this build ships, as an
//!    installed `agda` ships its own.
//! 3. the *root* of the file being checked: its directory with one component
//!    removed per qualifier in its own module name, which is
//!    `Agda.Interaction.FindFile`'s `rootNameModule`.  `test/Succeed/X.agda`
//!    declaring `module X` roots at `test/Succeed`, so a sibling
//!    `Imports/Y.agda` resolves even with no `-i` at all.
//!
//! # Deviations from the Haskell original, all of them visible in the result
//!
//! * **No interface files.**  Upstream reads a `.agdai` when it is newer than
//!   the source; we always re-scope-check the source.  With the cache that is
//!   linear in the transitive closure, but it is work upstream does not do.
//!   The same goes for the *signature*: we keep each load's abstract
//!   declarations (see [`FileImports::take_imported`]) and the caller
//!   re-elaborates them, where upstream would deserialise a `Signature` out of
//!   the `.agdai`.  `agda_driver::interaction::imports` has the reader and the
//!   writer; what it does not have is a way to certify that a module *passed*,
//!   and writing an interface for a module whose check did not complete would
//!   be a wrong accept manufactured on disk.  So the interface stays unused
//!   until `typecheck.rs` grows a success arm, and until then re-checking is
//!   the only honest option.
//! * **No libraries.**  `.agda-lib` files are not read, so a dependency that
//!   is only reachable through a library is not found.  Every upstream test
//!   suite passes `--no-libraries`, so this costs nothing there.
//! * **A failure is not fatal.**  If the file is missing, does not parse, or
//!   does not scope-check, we return `Ok(None)` and the scope checker records
//!   the name in `ScopeM::unresolved_imports` and carries on with an empty
//!   module.  Upstream would abort.  The pipeline turns a name that went
//!   missing *because* of that into an `unimplemented` marker rather than a
//!   diagnostic (see `crate::pipeline::Scoped`), which is what keeps the
//!   difference from being silently absorbed.
//! * **A separate `NameId` space per module.**  Each loaded module gets its
//!   own `ModuleNameHash`, so its names cannot collide with the importer's.
//!   As upstream, the hash is a pure function of the dotted module name
//!   (`hashRawTopLevelModuleName`, Murmur64, so the values are Agda's own:
//!   `primQNameToWord64s` exposes them).  It used to be a load-order counter, which had
//!   the distinctness but not the stability: see the note at its assignment in
//!   [`FileImports::load`] for what that cost.
//! * **Sorts are not shared when there is no `Agda.Primitive` to share.**  A
//!   module scope-checked here synthesises its own `Agda.Primitive` when the
//!   real one is not on the roots, so its `Set` is a different `QName` from
//!   the importer's.  Now that the caller type-checks these declarations
//!   (`crate::typecheck::check_cone`) this is no longer only a scope-level
//!   remark, and it survives for one reason: `agda_tc::rules::term`'s
//!   `is_name_of_univ` recognises a universe by the *shape* of its name — base
//!   name `Set`/`Prop`/`SSet` in a module whose last component is `Primitive`
//!   — rather than by `QName` identity, so every copy is recognised.  When
//!   `Agda.Primitive` *is* on the roots there is one copy, because the load
//!   goes through the same cache as any other import.

use agda_syntax::abstract_syntax as a;
use agda_syntax::abstract_syntax::name::NameIdSupply;
use agda_syntax::concrete::name::QName as CQName;
use agda_syntax::scope::monad::{
    ImportResolver, ImportedScope, ScopeError, ScopeM, ScopeResult,
};
use agda_syntax::top_level_module_name::hash_dotted_module_name;
use std::collections::HashMap;
use std::path::{Path, PathBuf};

/// How deep an import chain may go before we stop.
///
/// Not upstream: there is no such limit in Agda, whose stack grows on the
/// heap.  Ours is a recursion over the real stack, and a corpus sweep should
/// fail a pathological chain rather than the process.  No file in
/// `~/agda/test` comes close.
const MAX_DEPTH: usize = 64;

/// The two failure reasons `crate::pipeline::unloadable_imports` turns into a
/// **named Agda error** rather than into `unimplemented`.
///
/// Recorded verbatim in [`FileImports::failures`] — with no file name in front
/// of them, unlike every other reason — because the match there is on the
/// whole string.  Both are `Agda.Interaction.FindFile`'s, and both were
/// measured as exit-0 `test/Fail` cases the moment `certifiable_decl`'s
/// `D::Import` arm opened: `AmbiguousTopLevelModuleName` and `Issue6173` /
/// `Issue7208` respectively.
pub const AMBIGUOUS_MODULE: &str = "ambiguous top-level module name";
/// See [`AMBIGUOUS_MODULE`].  `checkModuleName`: the file found for a module
/// name does not declare that name.
pub const MODULE_NAME_UNEXPECTED: &str =
    "the top-level module it declares is not the one the import named";
/// See [`AMBIGUOUS_MODULE`].  `checkModuleName`: the name the file declares
/// lives in another file according to the include path.
pub const MODULE_DEFINED_IN_OTHER_FILE: &str =
    "the module it declares is defined in another file on the include path";
/// See [`AMBIGUOUS_MODULE`].  `checkModuleName`'s last test: the file is the
/// declared module's, but reached under another name.
pub const OVERLAPPING_PROJECTS: &str =
    "the file is reachable under two module names from different roots";

/// A [`ModuleNameMismatch`] for an import, as the verbatim reason
/// `crate::pipeline::unloadable_imports` matches on.  With an expected name
/// `NotFound` is `ModuleNameUnexpected`, never `ModuleNameDoesntMatchFileName`.
fn module_name_failure(e: &ModuleNameMismatch) -> String {
    match e {
        ModuleNameMismatch::DoesntMatchFileName(_) | ModuleNameMismatch::Unexpected => {
            MODULE_NAME_UNEXPECTED.to_owned()
        }
        ModuleNameMismatch::Ambiguous(_) => AMBIGUOUS_MODULE.to_owned(),
        ModuleNameMismatch::DefinedInOtherFile(_) => MODULE_DEFINED_IN_OTHER_FILE.to_owned(),
        ModuleNameMismatch::OverlappingProjects => OVERLAPPING_PROJECTS.to_owned(),
    }
}

/// One module this resolver loaded, with the abstract syntax the type checker
/// needs in order to give it a signature.
///
/// Upstream's counterpart is an `Interface`, and its `iSignature` is a
/// *checked* signature read off disk.  This is deliberately weaker: it is the
/// input to a check, not the output of one, and the caller is the one that
/// runs `checkDecls` over it.  The difference is the whole safety argument —
/// nothing here can assert that a module passed, so nothing here can be
/// mistaken for evidence that it did.
pub struct Imported {
    /// The module name as the `import` spelled it, for diagnostics.
    pub name: String,
    /// `TopLevelInfo::decls` from this module's own scope check.
    pub decls: Vec<a::Declaration>,
    /// Why this module cannot be certified by this build, if it cannot.
    ///
    /// `None` is not "certified" — nothing here can certify anything — it is
    /// "the *front end* left nothing outstanding about this module": its own
    /// `{-# OPTIONS #-}` were read and obeyed, they are compatible with the
    /// importing module's, its name matches its file, nothing precedes its
    /// header, every declaration form in it is one
    /// `crate::pipeline::certifiable_decl` handles, and the scope check it
    /// went through raised no fatal warning.  The type-checking half is
    /// [`crate::typecheck::check_cone`]'s, and the two are combined in
    /// `verdict_in_cone`, which is the only reader that can revoke a
    /// certificate.
    ///
    /// One reader, and deliberately one: `crate::typecheck::verdict_in_cone`,
    /// which is the only thing that can revoke a `Verdict::Checked`.  A second
    /// test in `crate::pipeline::certifiable` was written and taken out — it
    /// could not fire, because a cone with a refusal in it never produces the
    /// `Verdict::Checked` whose arm calls that function.
    pub refusal: Option<String>,
    /// `checkOptionsCompatible`'s answer for the edge that first loaded this
    /// module (`Imports.hs:914`), whatever [`Imported::refusal`] says first:
    /// the importing module (`None` for the file on the command line) and
    /// why the options clash.  Upstream raises `InfectiveImport` /
    /// `CoInfectiveImport` at that `import` once the module itself has been
    /// checked; `crate::typecheck::verdict_in_cone` is the reader.
    pub incompatibility: Option<(Option<String>, String)>,
    /// The options **this** module's declarations must be checked under.
    ///
    /// Upstream every module carries its own `PragmaOptions` and
    /// `createInterface` runs `setOptionsFromSourcePragmas` over the module it
    /// is about to check.  `crate::typecheck::check_cone_keeping_state` reads
    /// this and sets it on the `TCState` for the span of this module's
    /// `seed_decls`, which is the only thing that stops an imported
    /// `{-# OPTIONS --safe #-}` module being checked without `--safe` — and
    /// stops an importing file's `--type-in-type` leaking into an import that
    /// never asked for it.
    pub options: crate::pipeline::TcOptions,
    /// This module's staleness hash: `hashText` of its own source, exactly as
    /// read, combined with [`crate::libraries::library_flags_digest`] of the
    /// `flags:` its project `.agda-lib` contributed.
    ///
    /// The second half is not decoration.  `crate::iface::cone_is_current`
    /// decides an interface is fresh by re-hashing each recorded cone module;
    /// a module's own `{-# OPTIONS #-}` lives in its source and so is covered
    /// by the first half, but its library's `flags:` lives in a file the cone
    /// record never reads.  Without it, editing a *dependency* project's
    /// `.agda-lib` left a stale interface looking fresh.  See
    /// [`crate::libraries::library_flags_digest`].
    ///
    /// Recorded here rather than recomputed later because this is the only
    /// place that knows *which file* the name resolved to: re-deriving it
    /// would mean re-running [`FileImports::find`] against an include path
    /// that may since have changed, which is the mistake this field exists to
    /// make impossible.  `crate::iface` folds these into the image's
    /// `iFullHash`.
    pub source_hash: u64,
    /// The file this module was read from, for the highlighting of an
    /// interaction load (`stModuleToSource`).
    pub path: Option<agda_utils::AbsolutePath>,
    /// `hashText` of this module's own source, exactly as read: the
    /// `iSourceHash` of an interface written for it.  Unlike
    /// [`Imported::source_hash`] it carries no library flags, because an
    /// interface's own option fingerprint already covers them.
    pub text_hash: u64,
    /// The modules this one imported **directly**, as dotted names, in the
    /// order its scope check resolved them: the names of `iImportedModules`.
    ///
    /// An interface written for this module records, beside each, the
    /// identity of the very image of it this run used; see
    /// `agda_tc::serialise::Provenance::deps`.
    pub deps: Vec<String>,
    /// The encoded `SCOPE` section (`agda_tc::serialise::scope`) for an
    /// interface of this module, when this run writes interfaces and the
    /// module's import surface could be written exactly; `None` otherwise,
    /// and then no importable interface is written for it.
    pub scope_payload: Option<Vec<u8>>,
    /// `Some` when this module was **loaded from its interface** rather than
    /// scope-checked from source: `getInterface` answering out of the
    /// `.agdai`.  [`Imported::decls`] is then empty, and
    /// `crate::typecheck::check_cone_keeping_state` installs the image's
    /// signature instead of elaborating anything.
    pub iface: Option<Box<FromInterface>>,
    /// [`FromInterface::image_id`] of [`Imported::iface`], kept when the cone
    /// check takes the image to install it (which may be before the scope
    /// check of the file on the command line is over): whether, and from
    /// which image, this module was loaded.
    pub from_image: Option<u64>,
    /// The abstract name of the module (`scopeCurrent` of its own scope
    /// check): what the `HEADER` of an interface for it names.
    pub module_name: a::name::ModuleName,
    /// Whether this module's parse or scope check raised any warning.
    ///
    /// `getAllWarnings AllWarnings` (`Imports.hs:1372`), which
    /// `Cmd_metas`'s `getWarningsAndNonFatalErrors` reads, lists an imported
    /// module's warnings beside the loaded file's (`test/interaction/
    /// Issue2592`: a `REWRITE` pragma in an import).  This port does not carry
    /// them across the import, so an interaction load whose cone warned
    /// refuses (`crate::pipeline`) rather than print a list without them.
    /// Always `false` for a module read from an interface, which an
    /// interaction load never does.
    /// This module's own `-W` words, for deciding whether a type-checker
    /// warning the cone raised could have been enabled (see
    /// `crate::warnings::enabled_in_any`).
    pub warning_options: crate::options::PragmaOptions,
    #[allow(dead_code)]
    pub warned: bool,
    /// This module's own parse and scope warnings (`warned` is whether one is
    /// enabled); empty for a module read from an interface.
    pub scope_warnings: Vec<agda_syntax::scope::monad::ScopeWarning>,
    /// The `when scope checking the declaration …` frame of the import
    /// statement whose scope check loaded this module.  `createInterface`
    /// runs inside it, so a warning raised with no frame of its own (the
    /// parser's and the nicifier's) carries it when `reportWarningsForModule`
    /// prints it (`Imports.hs:1374`).  `None` for a root or an interface.
    pub imported_from: Option<String>,
    /// The range of that import statement (`scopeCheckImport r`'s `r`),
    /// where an error the import raises at its importer is reported;
    /// `Range::None` for a root or an interface.
    pub import_range: agda_syntax::position::Range,
    /// The warning report recorded in the image this module was loaded from
    /// (`iWarnings`, `reportWarningsForModule` of `loadInterfaceFile`);
    /// empty for a module checked from source.
    pub image_report: Vec<crate::warnings::ReportEntry>,
    /// The whole scope behind each of this module's (slim) scope annotations,
    /// by `ScopeInfo::serial - 1`, got by scope checking the module again
    /// ([`whole_scopes_of_import`]): what `PrintSites::whole_scopes` is while
    /// this module's declarations are checked, so that printing in a scope
    /// (`formatErrorParts`) does in the import role what it does for the
    /// module named on the command line.  `None` for a module answered out of
    /// its interface, which has no declarations to check.
    pub whole: Option<WholeScopesFn>,
}

/// `agda_tc::monad::state::WholeScopesFn`, spelled here because this module
/// is built without the type checker too.
pub type WholeScopesFn =
    std::rc::Rc<dyn Fn() -> Option<Vec<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>>>>;

thread_local! {
    /// What the run's resolver answered each `import`, by the printed module
    /// name, moved out of [`FileImports::cache`] when the scope check of the
    /// file on the command line is done ([`FileImports::stash_scopes`]), for
    /// [`whole_scopes_of_import`]; cleared when the cone has been type
    /// checked ([`clear_stashed_scopes`]).
    static STASHED_SCOPES: std::cell::RefCell<HashMap<String, Option<ImportedScope>>> =
        std::cell::RefCell::new(HashMap::new());
}

/// Add one answer to [`STASHED_SCOPES`].
pub fn stash_scope(key: &str, scope: &ImportedScope) {
    STASHED_SCOPES.with(|s| {
        s.borrow_mut().entry(key.to_owned()).or_insert_with(|| Some(scope.clone()));
    });
}

/// Keep only the answers of [`STASHED_SCOPES`] whose key `needed` accepts:
/// the ones a module still to be checked imports.
pub fn retain_stashed_scopes(needed: impl Fn(&str) -> bool) {
    STASHED_SCOPES.with(|s| s.borrow_mut().retain(|k, _| needed(k)));
}

/// Drop one answer of [`STASHED_SCOPES`]: its last importer has been checked.
pub fn drop_stashed_scope(key: &str) {
    STASHED_SCOPES.with(|s| {
        s.borrow_mut().remove(key);
    });
}

/// `(entries, scope modules, pattern synonyms)` of [`STASHED_SCOPES`]
/// (diagnostics).
pub fn stashed_scope_stats() -> (usize, usize, usize) {
    STASHED_SCOPES.with(|s| {
        let s = s.borrow();
        let it = s.values().flatten();
        (s.len(), it.clone().map(|x| x.modules.len()).sum(), it.map(|x| x.pattern_syns.len()).sum())
    })
}

/// Drop [`STASHED_SCOPES`]: no imported module is checked after this.
pub fn clear_stashed_scopes() {
    STASHED_SCOPES.with(|s| s.borrow_mut().clear());
}

/// The resolver of [`whole_scopes_of_import`]: every `import` is answered
/// what the run's resolver answered it, and loads nothing.
struct Stashed {
    /// An `import` the first scope check cannot have asked.
    diverged: bool,
}

impl ImportResolver for Stashed {
    fn resolve_import(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        let key = x.to_string();
        let hit = STASHED_SCOPES.with(|s| s.borrow().get(&key).cloned());
        Ok(match hit {
            Some(a) => a,
            None => {
                self.diverged = true;
                None
            }
        })
    }
}

/// The whole scope behind every scope annotation of an imported module, by
/// `ScopeInfo::serial - 1`: the module's file is read, parsed and scope
/// checked again, collecting them (`ScopeM::collect_snapshots`), exactly as
/// `crate::pipeline::whole_scopes` does for the file on the command line.
///
/// The second scope check is the first one again: the same text (or `None`:
/// `text_hash`), the same name supply, the same options, and its imports
/// answered what they were answered ([`STASHED_SCOPES`]).  The checker still
/// compares each scope it takes from here with the annotation it stands for
/// (`TCState::whole_scope_of`).  Nothing is type checked, loaded or written.
fn whole_scopes_of_import(
    path: &Path,
    x: &CQName,
    md_only: bool,
    text_hash: u64,
    hash: agda_syntax::top_level_module_name::ModuleNameHash,
    options: &agda_syntax::scope::monad::ScopeOptions,
) -> Option<Vec<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>>> {
    use agda_syntax::parser::grammar::module_parser_with_attributes_and_warnings;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;
    use agda_syntax::position::{RangeFile, SrcFile};
    use agda_syntax::translation::concrete_to_abstract as c2a;
    use agda_utils::AbsolutePath;

    let abs = AbsolutePath::new(path).ok()?;
    let bytes = std::fs::read(abs.as_path()).ok()?;
    let text = agda_utils::utf8::decode_text(&bytes)?;
    // The file as it was when it was checked (the raw text's hash, as
    // `FileImports::load_go` takes it).
    if agda_utils::hash::hash_text(&text) != text_hash {
        return None;
    }
    let text = match crate::pipeline::classify(abs.as_str()) {
        Ok(Some(ext)) => crate::pipeline::literate_layers(&text, ext, md_only).ok()?.0,
        Ok(None) | Err(()) => text,
    };
    let src = SrcFile::register(RangeFile { path: abs, name: None });
    let (m, _) =
        module_parser_with_attributes_and_warnings(Lexer::new(src, &text, ParseFlags::DEFAULT));
    let (m, _) = m.ok()?;
    // As `crate::pipeline::whole_scopes`: this check is not one of the run's
    // (its `DISPLAY` pragmas are not counted, its `-v` trace is not shown),
    // and a panic in it leaves the scope unanswered.
    let seen = c2a::display_pragmas_seen();
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let whole = crate::without_trace(|| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut stashed = Stashed { diverged: false };
            let whole = {
                let mut sm = ScopeM::new(&mut stashed);
                sm.supply = NameIdSupply::new(hash);
                sm.options = options.clone();
                sm.expected_module_name =
                    Some(x.qname_parts().iter().map(|n| n.to_raw_name()).collect());
                sm.collect_snapshots();
                let r = c2a::scope_check_module(&mut sm, &m);
                let whole = sm.take_collected_snapshots();
                if r.is_ok() { whole } else { None }
            };
            if stashed.diverged { None } else { whole }
        }))
        .ok()
        .flatten()
    });
    std::panic::set_hook(hook);
    c2a::set_display_pragmas_seen(seen);
    whole
}

/// An imported module answered out of its interface.  See
/// [`Imported::iface`].
pub struct FromInterface {
    /// The verified image: every section checksum has been checked and it
    /// records a certificate (`crate::iface::load_import`).
    pub image: agda_tc::serialise::LazyModule,
    /// `agda_tc::serialise::image_id` of it, which an importer that is itself
    /// written to an interface records.
    pub image_id: u64,
}

/// One module whose [`FileImports::load`] is in progress (or the file on the
/// command line, at the bottom): what its own scope check imported.
#[derive(Default)]
struct Frame {
    /// Dotted names of the imports that loaded, in resolution order, without
    /// repeats.
    deps: Vec<String>,
    /// Whether any import of this module failed to load.  Such a module may
    /// not be written as an importable interface: what it was checked against
    /// is not a set of images.
    failed: bool,
    /// The `when scope checking the declaration open import M` frame the
    /// importer's scope check was in when it asked for this module
    /// (`ImportResolver::note_import_call`).
    call: Option<String>,
    /// The range of that import statement (`ImportResolver::note_import_range`).
    range: agda_syntax::position::Range,
    /// Whether this module's own front end refused it before its scope check
    /// (`FrontEnd::refusal`): upstream may have stopped at this module with
    /// an error of its own before reaching any of its imports.
    refused: bool,
}

/// An import whose own scope check raised an Agda error: what
/// `crate::pipeline` reports when it is the first thing upstream's import
/// chase would have stopped at.
///
/// Recorded only when nothing this build did could have caused the error:
/// the module's front end and those of every module above it in the chase
/// cleared it, and every import it asked for before the error loaded.  A
/// [`ScopeError::Unsupported`] is never recorded; it is this port's refusal.
#[derive(Clone, Debug)]
pub struct ImportScopeError {
    /// The error, as the module's scope check raised it.
    pub error: ScopeError,
    /// `ScopeM::error_call` at the raise point: the `when scope checking …`
    /// trail.
    pub call: Option<agda_syntax::scope::monad::ScopeCall>,
    /// Whether every import the module names (`foldDecl` over its
    /// declarations, as `chaseModule` collects them) loaded before the
    /// error.  Under `-j` upstream waits for all of them before the module's
    /// own scope check starts, so one the error came before may be what it
    /// reports instead.
    pub imports_all_loaded: bool,
}

/// `findFile` raising `FileNotFound` at an import (`FindFile.hs:136`), which
/// ends upstream's run there: what [`FileImports::stop_at_file_not_found`]
/// stopped the chase with.
#[derive(Clone, Debug)]
pub struct NotFoundStop {
    /// [`ScopeError::FileNotFound`], at `scopeCheckImport`'s range.
    pub error: ScopeError,
    /// The importing module's `when scope checking the declaration …`.
    pub call: Option<String>,
}

/// `mkAbsolute`'s `normalise` plus `dropTrailingPathSeparator`
/// (`Utils/FileName.hs`), for a path that is already absolute: repeated
/// separators and `.` components go, `..` stays.  `agda -i ./imp/` prints
/// `…/imp/Does/Not/Exist.AGDA`.
pub fn normalise_dir(p: &Path) -> PathBuf {
    p.components()
        .filter(|c| !matches!(c, std::path::Component::CurDir))
        .collect()
}

/// `prettyTCM (FileNotFound m dirs)` (`TypeChecking/Errors.hs:755`), with
/// `prettyPossibleFilesForModule` (`:1803`).
pub fn file_not_found_body(module: &str, dirs: &[PathBuf]) -> String {
    use agda_syntax::common::pretty::{fsep, pwords, render_noted, text, vcat};
    let head = fsep(
        pwords("Failed to find source of module")
            .into_iter()
            .chain([text(module)])
            .chain(pwords("in any of the following locations:")),
    );
    render_noted(&vcat([head, possible_files_for_module(module, dirs)]))
}

/// `prettyPossibleFilesForModule m dirs` (`TypeChecking/Errors.hs:1803`).
pub fn possible_files_for_module(module: &str, dirs: &[PathBuf]) -> agda_syntax::common::pretty::Doc {
    use agda_syntax::common::pretty::{fsep, nest, parens, pwords, text, vcat};
    // `moduleNameToFileName m ".AGDA"`.
    let file = format!("{}.AGDA", module.split('.').collect::<Vec<_>>().join("/"));
    vcat([
        nest(2, vcat(dirs.iter().map(|d| text(d.join(&file).display().to_string())))),
        text("where .AGDA denotes a legal extension for an Agda file"),
        parens(fsep(pwords("i.e., one of").into_iter().chain(
            [".agda", ".lagda", ".lagda.rst", ".lagda.tex", ".lagda.md", ".lagda.org", ".lagda.tree", ".lagda.typ"]
                .into_iter()
                .map(text),
        ))),
    ])
}

/// A resolver that looks modules up on a fixed list of directories.
pub struct FileImports {
    /// Where to look, in `getIncludeDirs` order.  Absolute.
    roots: Vec<PathBuf>,
    /// `getIncludeDirs`: the include paths (or the working directory if
    /// none), then the primitive library.  What [`check_module_name`]
    /// searches; see [`FileImports::new`] for why it is not `roots`.
    include_dirs: Vec<PathBuf>,
    /// The modules whose load has been started and not finished: the cycle
    /// guard.  Short, so a `Vec` beats a set.
    loading: Vec<String>,
    /// The module of the file this loader was made for, which is on
    /// upstream's import path (`addImportCycleCheck`) below every import
    /// it makes, though it is not loaded through [`Self::load`].  Empty
    /// for a `--build-library` session ([`Self::root_at_library`]).
    root_module: String,
    /// Every answer so far, `None` for "could not be loaded".  Keyed by the
    /// printed module name, which is what an `import` names it by.
    cache: HashMap<String, Option<ImportedScope>>,
    /// Answers rebuilt from a just-written image for modules whose own load
    /// has not returned yet ([`Self::answer_from_written_images`]).
    image_scopes: HashMap<String, ImportedScope>,
    /// Names an `import` asked for that could not be loaded, with the reason.
    /// Reported by `--dump-ast`; `ScopeM` keeps its own list of the names.
    pub failures: Vec<(String, String)>,
    /// For each of [`Self::failures`], how many modules had loaded when it
    /// was recorded: `imported[..n]` is what upstream's chase, which stops at
    /// the first error, had checked in full before it reached this one.
    pub failure_at: Vec<usize>,
    /// For each of [`Self::failures`], the range of the import statement it
    /// was raised at, when that is where upstream raises it (the cycle
    /// `getInterface` detects); `Range::None` otherwise.
    pub failure_ranges: Vec<agda_syntax::position::Range>,
    /// The failures of [`Self::failures`] that are a module's own Agda scope
    /// error, by module name; see [`ImportScopeError`].
    pub scope_errors: HashMap<String, ImportScopeError>,
    /// The `FileNotFound` the chase stopped at, with the `when scope
    /// checking …` trail of the import that raised it; see
    /// [`FileImports::stop_at_file_not_found`].
    pub not_found: Option<NotFoundStop>,
    /// The file on the command line, absolute: `projectRoot`'s argument for
    /// an editor load's include directories.
    input: PathBuf,
    /// The error the chase stopped at ([`Self::chase_stops`]): from then on
    /// every import is answered with it, so that the scope checks in
    /// progress unwind as upstream's `getInterface` raising does, and
    /// nothing after it is loaded or checked.
    chase_stopped: Option<ScopeError>,
    /// Every module that loaded, **in dependency order**: a module is pushed
    /// when its own `load` finishes, and `load` only finishes after the scope
    /// check that triggered its nested loads has returned.  So the list is a
    /// post-order of the import graph, which is the order
    /// `Imports.typeCheckMain` visits the cone in and the order a caller has
    /// to elaborate them in for each module's names to exist before the module
    /// that mentions them.
    ///
    /// One entry per module, not one per `import`: `load` runs once per module
    /// because `resolve_import` consults `cache` first, so a diamond
    /// contributes its shared vertex exactly once and nothing is checked
    /// twice.
    imported: Vec<Imported>,
    /// What [`FileImports::certifying`] was given, or `None` when the resolver
    /// was built by [`FileImports::new`] as a plain locator.
    ///
    /// `None` is **fail-closed**: every module a `None` resolver loads is
    /// refused, with the reason below.  `crate::iface::cone_is_current` builds
    /// one that way on purpose — it only ever calls
    /// [`locate_dotted`](Self::locate_dotted) — and a future caller that
    /// forgets the context gets a refusal rather than a silent accept.
    ///
    /// Boxed because it is one allocation per run and the `Invocation` inside
    /// it is much bigger than the rest of this struct put together.
    certify: Option<Box<Certifying>>,
    /// One [`Frame`] per module being loaded, plus one at the bottom for the
    /// file on the command line.  Pushed and popped with [`Self::loading`].
    frames: Vec<Frame>,
    /// The frame the next `resolve_import` is asked under (set by
    /// `ImportResolver::note_import_call`), and the one the load in progress
    /// is asked under (moved into its [`Frame`]).
    asked_under: Option<String>,
    loading_call: Option<String>,
    /// [`Self::asked_under`] and [`Self::loading_call`]'s ranges
    /// (`ImportResolver::note_import_range`).
    asked_range: agda_syntax::position::Range,
    loading_range: agda_syntax::position::Range,
    /// The import statements of the module whose interface is being tried
    /// (taken by `from_interface`, which resolves its imports before its
    /// scope check would).
    attempt_imports: Vec<(String, agda_syntax::concrete::Declaration)>,
    /// `stDecodedModules`, as far as an importer needs it: every module this
    /// run answered out of an interface, with that image's identity.
    iface_ids: HashMap<String, u64>,
    /// `eImplPrimitiveImporting` (`Imports.hs:745`): set only while
    /// [`FileImports::import_primitive_modules`] runs.  It turns off
    /// `getOptionsCompatibilityWarnings` for the implicit load
    /// (`Imports.hs:941`, first arm), and nothing else.
    implicit_primitive_importing: bool,
    /// Set by [`FileImports::root_at_library`]: a module loaded by
    /// [`FileImports::load_root`] is one of `--build-library`'s files, whose
    /// `InfectiveImport` warnings upstream drops (`postCheckModule`,
    /// `BuildLibrary.hs:107`: "we don't have an actual parent module that
    /// can be infected").
    library_root: bool,
    /// Whether [`FileImports::import_primitive_modules`] loaded both of
    /// `primitiveModules` ahead of everything else.  Interfaces are read and
    /// written only in a run where it did; see that function.
    primitives_preloaded: bool,
    /// The main file's `optLoadPrimitives`, as
    /// [`FileImports::import_primitive_modules`] was called with it.  A run
    /// under `--no-load-primitives` preloads nothing *by design*; its images
    /// are kept apart from a preloading run's by
    /// [`FileImports::image_mode_matches`].
    run_loads_primitives: bool,
    /// Each loaded module's file and own options, keyed by dotted name: the
    /// `iOptionsUsed` side of `checkOptionsCompatible` for every import edge
    /// after the first (see [`FileImports::import_edge_compatible`]).
    edge_options: HashMap<String, (PathBuf, crate::pipeline::ImporterOptions)>,
    /// Set by [`FileImports::probe_image`]: a module that is not answered
    /// out of its interface is not loaded at all, and nothing is announced.
    probe_only: bool,
    /// The cone's type check, run as each module's scope check finishes
    /// ([`crate::typecheck::ConeCheck`]), once
    /// [`FileImports::start_cone`] has been called.
    cone: EarlyCone,
    /// Set by [`FileImports::chase_library`]: see there.
    #[cfg(feature = "typecheck")]
    library_chase: Option<CheckedHook>,
    /// An editor load's cone check, not started (see
    /// [`FileImports::defer_cone`]).
    #[cfg(feature = "typecheck")]
    deferred_cone: Option<Box<dyn FnOnce() -> crate::typecheck::ConeCheck>>,
}

/// What [`FileImports::chase_library`] calls as the cone check finishes each
/// module (checked from source or installed from its image), with the cone
/// check that holds it; `false` stops the chase there.
#[cfg(feature = "typecheck")]
pub type CheckedHook = Box<dyn FnMut(&Imported, &crate::typecheck::ConeCheck) -> bool>;

/// [`FileImports::cone`]: a type alias rather than a `#[cfg]` on the field,
/// as [`crate::pipeline::ImporterOptions`].
#[cfg(feature = "typecheck")]
pub type EarlyCone = Option<crate::typecheck::ConeCheck>;
/// See the other arm.
#[cfg(not(feature = "typecheck"))]
pub type EarlyCone = ();

/// The importing module's side of the question "may this import be certified".
///
/// Both halves are the *importer's*, which is what makes the checks in
/// [`FileImports::front_end`] the right ones: a module's own options are read
/// from its own source, and the only thing that has to come from outside is
/// what to compare them against.
struct Certifying {
    /// The **command line's** invocation, before
    /// `crate::pipeline::file_options` folded the file-on-the-command-line's
    /// own `{-# OPTIONS #-}` into it.
    ///
    /// That distinction is the whole point.  Upstream, `createInterface` runs
    /// `setOptionsFromSourcePragmas` on top of `optPragmaOptions`, which is
    /// the command line — an importing file's pragma does **not** apply to its
    /// imports.  Seeding from the folded invocation instead would check an
    /// import under options it never asked for, and `--safe` is the flag that
    /// makes that observable.
    inv: crate::options::Invocation,
    /// The `current` argument of `Imports.hs`'s `checkOptionsCompatible`, as a
    /// **stack**: the options of the module whose imports are being resolved
    /// right now, on top of those of the module that imported *it*, down to
    /// the file on the command line at the bottom.  Never empty.
    ///
    /// A stack and not one record, because upstream asks the question once per
    /// *edge* of the import graph and this resolver walks the graph depth
    /// first.  Comparing everything against the root instead gets the two
    /// standard kinds right by transitivity — if `A` is `--safe` then so must
    /// `B` be, and then so must `C` — but it misses the mixed case: `A` with
    /// `--rewriting`, `B` without, `C` with.  Upstream errors at the `B`/`C`
    /// edge; against the root, `A` vs `C` passes (infective, and `A` has it)
    /// and `A` vs `B` passes (`B` has nothing), so nothing objects.
    ///
    /// Bounded by [`MAX_DEPTH`] entries, because it is pushed and popped
    /// exactly where [`FileImports::loading`] is — so its peak is 64
    /// `PragmaOptions` records, not a function of the program's size.
    ///
    /// A type alias rather than a `#[cfg]` on this field, since a feature may
    /// never gate a struct field; see [`crate::pipeline::ImporterOptions`].
    importers: Vec<crate::pipeline::ImporterOptions>,
}

/// `getPrimitiveLibDir` (`Interaction/Library.hs:112`): `<datadir>/lib/prim`.
///
/// `getDataFileName "lib"` is Cabal's: the `Agda_datadir` environment
/// variable if it is set, and otherwise the data directory compiled into the
/// binary.  An installed `agda` always has one, so `import Agda.Builtin.Nat`
/// resolves with no `-i` at all — and every `test/interaction` script relies
/// on that, since it runs with `-i . -i ..` only.  This build's compiled-in
/// data directory is `crates/agda-cli/data`, which holds an exact copy of
/// the `lib/prim` that Agda 2.9.0 installs (`LICENSE-Agda` beside it is
/// 2.9.0's `LICENSE`).  The test suite's goldens were recorded against the
/// development branch's `src/data/lib/prim`, whose headers differ (it adds
/// `--safe`, `--no-sized-types`, `--no-guardedness`, `--no-irrelevance`
/// and holds `Agda.Builtin.Erased`), so every harness that runs that suite
/// passes that copy explicitly, by `-i` or by `Agda_datadir`.
///
/// As upstream, a set `Agda_datadir` wins even if nothing is there: the
/// primitive library is then simply not found.
pub fn primitive_lib_dir() -> PathBuf {
    data_dir().join("lib").join("prim")
}

/// `getDataDir`, as Cabal's `getDataFileName` reads it: the `Agda_datadir`
/// environment variable if it is set, and otherwise the data directory
/// compiled into the binary, `crates/agda-cli/data`.  Besides `lib/prim` it
/// holds `html/` (`Agda.css`, `highlight-hover.js`), byte copies of the ones
/// Agda 2.9.0 installs, for the HTML backend (`crate::html`).
pub fn data_dir() -> PathBuf {
    match std::env::var_os("Agda_datadir") {
        Some(d) => PathBuf::from(d),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("data"),
    }
}

/// [`primitive_lib_dir`], unless an include directory the user gave already
/// *is* a primitive library (it holds `Agda/Primitive.agda`).
///
/// # Deviation from the Haskell original
///
/// `setIncludeDirs` appends `primdir` unconditionally and `nubOn id` removes
/// only an exact duplicate, so `agda -i <another copy of lib/prim>` reports
/// every `Agda.Builtin.*` as an `AmbiguousTopLevelModuleName`.  That is why
/// the reference binary is never given one.  This project's own convention is
/// the opposite — every sweep and the scorecard pass `-i
/// ~/agda/src/data/lib/prim` to `ragda`, because for most of its life it had
/// no data directory — so an explicit primitive library on the include path
/// is taken to *be* the data directory's, and the shipped one is not added
/// beside it.  The only programs this changes are ones that put a primitive
/// library on the include path by hand, which upstream rejects outright; for
/// them it chooses the user's copy, exactly as this build did before it had a
/// data directory at all.
pub fn default_primitive_lib_dir(include_dirs: &[PathBuf]) -> Option<PathBuf> {
    if include_dirs
        .iter()
        .any(|d| d.join("Agda").join("Primitive.agda").is_file())
    {
        return None;
    }
    Some(primitive_lib_dir())
}

impl FileImports {
    /// The roots for this invocation.  See the module documentation for the
    /// order and where each entry comes from.
    pub fn new(include_paths: &[PathBuf], input: &Path, module_name: &CQName) -> FileImports {
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let absolutise = |p: &Path| -> PathBuf {
            if p.is_absolute() {
                p.to_path_buf()
            } else {
                cwd.join(p)
            }
        };

        let mut roots: Vec<PathBuf> = Vec::new();
        if include_paths.is_empty() {
            roots.push(cwd.clone());
        } else {
            roots.extend(include_paths.iter().map(|p| absolutise(p)));
        }
        if let Some(prim) = default_primitive_lib_dir(&roots) {
            roots.push(absolutise(&prim));
        }
        // `getIncludeDirs`, exactly: what `checkModuleName` searches.  The
        // file's own root below is this port's addition for *resolving*
        // imports and is not an include directory upstream, so it must not
        // take part in the name check — that would accept `X/Foo.agda`
        // declaring `module A.Foo` under `-i X`, which `agda` rejects.
        let include_dirs = roots.clone();
        if let Some(root) = module_root(input, module_name) {
            roots.push(root);
        }
        roots.dedup();

        FileImports {
            include_dirs,
            roots,
            loading: Vec::new(),
            root_module: module_name.to_string(),
            cache: HashMap::new(),
            image_scopes: HashMap::new(),
            failures: Vec::new(),
            failure_at: Vec::new(),
            failure_ranges: Vec::new(),
            scope_errors: HashMap::new(),
            not_found: None,
            input: absolutise(input),
            chase_stopped: None,
            imported: Vec::new(),
            certify: None,
            frames: vec![Frame::default()],
            asked_under: None,
            loading_call: None,
            asked_range: agda_syntax::position::Range::None,
            loading_range: agda_syntax::position::Range::None,
            attempt_imports: Vec::new(),
            iface_ids: HashMap::new(),
            implicit_primitive_importing: false,
            library_root: false,
            primitives_preloaded: false,
            run_loads_primitives: true,
            edge_options: HashMap::new(),
            probe_only: false,
            cone: Default::default(),
            #[cfg(feature = "typecheck")]
            library_chase: None,
            #[cfg(feature = "typecheck")]
            deferred_cone: None,
        }
    }

    /// [`FileImports::new`], plus what it takes to decide whether a module it
    /// loads could be certified.
    ///
    /// See [`Certifying`] for why `inv` must be the **command line's**
    /// invocation and not the one `crate::pipeline::file_options` produced.
    #[must_use]
    pub fn certifying(
        include_paths: &[PathBuf],
        input: &Path,
        module_name: &CQName,
        inv: &crate::options::Invocation,
        importer: crate::pipeline::ImporterOptions,
    ) -> FileImports {
        let mut f = FileImports::new(include_paths, input, module_name);
        f.certify = Some(Box::new(Certifying {
            inv: inv.clone(),
            importers: vec![importer],
        }));
        f
    }

    /// `Agda.Interaction.Imports.importPrimitiveModules` (`Imports.hs:729`):
    ///
    /// ```haskell
    /// importPrimitiveModules = whenM (optLoadPrimitives <$> pragmaOptions) $ do
    ///   ...
    ///       locallyTC eImplPrimitiveImporting (\_ -> True) $ do
    ///         forM_ (map (filePath libdirPrim </>) $ Set.toList primitiveModules) \ f -> do
    ///           ...
    ///           void $ getNonMainInterface (srcModuleName primSource) (Just primSource)
    /// ```
    ///
    /// with `primitiveModules = {Agda/Primitive.agda, Agda/Primitive/Cubical.agda}`
    /// (`Interaction/Library.hs:170`), in that (`Set`) order, **whatever the
    /// main file's options** — `--cubical` or not.  `typeCheckMain` runs it
    /// before anything else (`Imports.hs:707`), after the main file's own
    /// pragmas are set, so `load_primitives` is the main file's
    /// `optLoadPrimitives`.
    ///
    /// # Why it matters: builtins are session-wide
    ///
    /// `mergeInterface` adds every loaded module's builtins to
    /// `stImportedBuiltins`, and `createInterfaceIsolated` (`Imports.hs:1203`,
    /// `:1232`) hands that whole table to every module it checks afterwards.
    /// So the interval builtins of `Agda.Primitive.Cubical` are bound while
    /// *every* module is checked, and `defineCompData` (`Rules/Data.hs:323`),
    /// which is `whenDefined` on exactly those, generates `hcomp-D` for every
    /// `--cubical-compatible` data type — `Agda.Builtin.Nat`'s included, which
    /// never imports the cubical primitives.  Without the preload a `Nat`
    /// checked before `Agda.Primitive.Cubical` had no kit, and `hcomp` at
    /// `Nat` with `suc` sides stayed stuck (`Succeed/Issue2845`, a wrong
    /// reject).  The cone shares one `TCState` in load order
    /// (`crate::typecheck::check_cone_writing`), so loading these two first is
    /// the whole of the port.
    ///
    /// # Where this differs from upstream, and why each is safe
    ///
    /// * The loads are not edges of the main file's import graph: the root
    ///   [`Frame`] is restored afterwards, as upstream's `iImportedModules`
    ///   comes from the scope checker alone.
    /// * A primitive module that cannot be found is not an error here (upstream
    ///   it is a `FileNotFound`): the failure is forgotten, its cache entry
    ///   dropped so that an explicit `import` retries and reports it, and the
    ///   run is marked as not preloaded.
    /// * When the main file *is* one of the two, the preload of it (and, for
    ///   `Agda.Primitive`, of the cubical module that imports it) is skipped:
    ///   this port checks the main file through its own path, not through the
    ///   interface store, and loading it as an import too would define it
    ///   twice.  Neither module declares a data type, so nothing is lost.
    ///
    /// # Interfaces
    ///
    /// An image records the definitions its module's check produced, which
    /// now include the generated `hcomp-D` helpers exactly when the cubical
    /// builtins were bound.  [`Self::reads_interfaces`] and
    /// [`Self::writes_interfaces`] therefore require
    /// [`Self::primitives_preloaded`]: every image is written by a run in
    /// which the kit was generated, and none is believed by a run in which it
    /// was not.  A `--no-load-primitives` run is the exception that is not a
    /// failure: it has images of its own, never shared with a preloading run
    /// (`Self::image_mode_matches`).
    pub fn import_primitive_modules(
        &mut self,
        load_primitives: bool,
        main: Option<crate::pipeline::PrimitiveModule>,
    ) {
        use crate::pipeline::PrimitiveModule as PM;
        self.run_loads_primitives = load_primitives;
        if !load_primitives {
            return;
        }
        let root = std::mem::take(&mut self.frames[0]);
        let failures_before = self.failures.len();
        self.implicit_primitive_importing = true;
        let mut all = true;
        for (dotted, kind) in [
            ("Agda.Primitive", PM::IsAgdaPrimitive),
            ("Agda.Primitive.Cubical", PM::IsAgdaPrimitiveCubical),
        ] {
            let skip = match main {
                Some(PM::IsAgdaPrimitive) => true,
                Some(PM::IsAgdaPrimitiveCubical) => kind == PM::IsAgdaPrimitiveCubical,
                None => false,
            };
            if skip {
                continue;
            }
            // The file the name resolves to must *be* the primitive module
            // (`filePath libdirPrim </> f`): a user's own
            // `Agda/Primitive/Cubical.agda` earlier on the include path is
            // not one, and loading it here would hand its builtins to every
            // module of the run.
            let is_prim = self
                .locate_dotted(dotted)
                .and_then(|p| crate::pipeline::primitive_module_kind(&p))
                == Some(kind);
            let loaded = is_prim
                && cqname_from_dotted(dotted)
                    .is_some_and(|q| matches!(self.resolve_import_go(&q), Ok(Some(_))));
            if !loaded {
                all = false;
                if matches!(self.cache.get(dotted), Some(None)) {
                    self.cache.remove(dotted);
                }
            }
        }
        self.implicit_primitive_importing = false;
        self.failures.truncate(failures_before);
        self.failure_at.truncate(failures_before);
        self.failure_ranges.truncate(failures_before);
        self.frames[0] = root;
        self.primitives_preloaded = all;
    }

    /// Take the loaded modules' declarations, in dependency order.
    ///
    /// `&mut self` and a move rather than a borrow, because the caller feeds
    /// them to the type checker after the [`ScopeM`] that borrowed this
    /// resolver has been dropped, and the declarations are large enough that
    /// cloning them would be a measurable waste.
    ///
    /// [`ScopeM`]: agda_syntax::scope::monad::ScopeM
    pub fn take_imported(&mut self) -> Vec<Imported> {
        std::mem::take(&mut self.imported)
    }

    /// A module has just been loaded (pushed onto [`Self::imported`]), with
    /// `pattern_syns` the synonyms it sees: type check what can be checked
    /// now ([`crate::typecheck::ConeCheck::advance`]).
    #[cfg(feature = "typecheck")]
    fn after_load(&mut self, pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns) {
        if let Some(cc) = self.cone.as_mut() {
            cc.add_pattern_syns(pattern_syns);
        }
        self.advance_cone();
    }

    /// See the other arm.
    #[cfg(not(feature = "typecheck"))]
    fn after_load(&mut self, _pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns) {}

    /// Type check the cone as its modules are loaded, from now on: what is
    /// loaded already (the primitive modules) is checked first.
    #[cfg(feature = "typecheck")]
    pub fn start_cone(&mut self, cc: crate::typecheck::ConeCheck) {
        self.cone = Some(cc);
        self.advance_cone();
    }

    /// The cone check an editor load would run, for when it has to be run
    /// before the scope check is done: an editor load checks its cone after
    /// the scope check (`crate::pipeline::scope_check`), but a `FileNotFound`
    /// is upstream's answer only if everything loaded before it checks
    /// ([`Self::stop_at_file_not_found`]).
    #[cfg(feature = "typecheck")]
    pub fn defer_cone(&mut self, f: Box<dyn FnOnce() -> crate::typecheck::ConeCheck>) {
        self.deferred_cone = Some(f);
    }

    /// The cone check [`Self::start_cone`] began, for
    /// `crate::typecheck::check_cone_continuing` to finish.
    pub fn take_cone(&mut self) -> EarlyCone {
        std::mem::take(&mut self.cone)
    }

    #[cfg(feature = "typecheck")]
    fn advance_cone(&mut self) {
        // A stopped library chase checks nothing more: upstream never got
        // past the module it stopped at.
        if self.library_chase.is_some() && self.chase_stopped.is_some() {
            return;
        }
        let Some(cc) = self.cone.as_mut() else {
            return;
        };
        let from = cc.next();
        // A module's second scope check ([`whole_scopes_of_import`]) is
        // answered what its first was, out of [`STASHED_SCOPES`]; the answers
        // are put there before the module is checked, since the resolver is
        // not done yet ([`Self::stash_scopes`]).
        for m in &self.imported[cc.next()..] {
            if m.whole.is_none() {
                continue;
            }
            for d in &m.deps {
                if let Some(Some(s)) = self.cache.get(d) {
                    stash_scope(d, s);
                }
            }
        }
        cc.advance(&mut self.imported);
        self.answer_from_written_images();
        let Some(hook) = self.library_chase.as_mut() else { return };
        let Some(cc) = self.cone.as_ref() else { return };
        let to = cc.next();
        let mut go_on = to == self.imported.len();
        for m in &self.imported[from..to] {
            if !hook(m, cc) {
                go_on = false;
                break;
            }
        }
        if !go_on {
            self.halt_library_chase();
        }
    }

    /// The scopes this resolver answered for the modules named `keys` (the
    /// printed names an `import` asked by), moved out of its cache: what a
    /// second scope check of the importing file is answered
    /// (`crate::pipeline::ImportAnswers`).  For when the resolver is done.
    pub fn take_scopes<'k>(
        &mut self,
        keys: impl Iterator<Item = &'k str>,
    ) -> HashMap<String, ImportedScope> {
        let mut out = HashMap::new();
        for k in keys {
            if let Some((k, Some(s))) = self.cache.remove_entry(k) {
                out.insert(k, s);
            }
        }
        out
    }

    /// Every answer still in this resolver's cache, moved to
    /// [`STASHED_SCOPES`]: what a second scope check of an *imported* module
    /// is answered ([`whole_scopes_of_import`]).  For when the resolver is
    /// done; the answers [`take_scopes`](Self::take_scopes) moved out first
    /// are added by [`stash_scope`].
    pub fn stash_scopes(&mut self) {
        let cache = std::mem::take(&mut self.cache);
        STASHED_SCOPES.with(|s| {
            let mut s = s.borrow_mut();
            s.clear();
            s.extend(cache);
        });
    }

    /// The file a dotted module name would live in, if any root has it.
    ///
    /// The name-based entry point to [`locate_all`](Self::locate_all), for
    /// `crate::iface`: deciding whether a cached interface is still current
    /// means re-resolving every module in the recorded cone **by name**, on
    /// the include path in force *now*.  Resolving by the recorded *path*
    /// instead would be the one wrong answer here — a changed `-i` order can
    /// make the same name resolve to a different file, and a path-keyed check
    /// would hash the old file, find it unchanged, and accept.
    ///
    /// Module name components cannot contain `.`, so splitting the dotted name
    /// is the inverse of the `to_string` that produced it.
    pub fn locate_dotted(&self, dotted: &str) -> Option<PathBuf> {
        let parts: Vec<String> = dotted.split('.').map(ToOwned::to_owned).collect();
        self.locate_parts(&parts)
    }

    /// `getStoredInterface` for the module `dotted` in `file`, asked the
    /// way an importer of it asks (`Self::from_interface`, with every import
    /// of it loaded the same way): the identity of its import image when that
    /// is current, or `None`, having checked nothing.  A `-j` worker's first
    /// question (`crate::chase`).
    pub fn probe_image(&mut self, dotted: &str, file: &Path) -> Option<u64> {
        self.probe_image_go(dotted, file)
    }

    /// [`Self::probe_image`] for the module this resolver was made for: its
    /// own interface, as `getInterface` looks it up for the main module
    /// (`getStoredInterface`, `Imports.hs:851`), which is not an import of
    /// itself.
    pub fn probe_own_image(&mut self, dotted: &str, file: &Path) -> Option<u64> {
        let root = std::mem::take(&mut self.root_module);
        let r = self.probe_image_go(dotted, file);
        self.root_module = root;
        r
    }

    /// Load the module `dotted` as an import of nothing: what a `-j`
    /// worker's session (`crate::chase`) asks for each module it is given,
    /// the way this resolver's run asks for every module of its cone.  Its
    /// imports are loaded as its own scope check asks for them, each edge
    /// checked by [`Self::import_edge_compatible`]; there is no importing
    /// edge to check for the module itself.  With a cone check started
    /// ([`Self::start_cone`]) every module loaded is type checked as it
    /// loads.  `None` when it did not load.
    pub fn load_root(&mut self, dotted: &str) -> Option<ImportedScope> {
        let q = cqname_from_dotted(dotted)?;
        self.resolve_import_go(&q).ok().flatten()
    }

    /// The modules [`Self::load_root`] loads are `--build-library`'s files,
    /// checked under the library's options: see [`FileImports::library_root`].
    pub fn root_at_library(&mut self) {
        self.library_root = true;
        // `buildLibrary` checks each file as a module of its own, with
        // nothing on the import path below it: the file this loader was
        // made for is not an importer of the others.
        self.root_module.clear();
    }

    /// `buildLibrary`'s sequential loop (`checkModule Nothing`,
    /// `BuildLibrary.hs:85`) through this resolver: each of the library's
    /// files is one [`Self::load_root`], which chases its whole import cone
    /// in this one state as `getNonMainModuleInfo` does, and as a run of a
    /// file importing every module checks its cone.  Three things differ
    /// from that run, all upstream's: a file loaded at the root is at depth
    /// 0 of the import stack (`Checking` is not indented), `hook` sees each
    /// module as the cone check finishes it (`reportWarningsForModule`
    /// there), and the chase stops at the first module that does not load or
    /// that `hook` refuses (an error ends `buildLibrary`), as it does when
    /// the cone check falls behind the loads ([`crate::typecheck::ConeCheck`]
    /// held): nothing is loaded or announced after it, every import still
    /// in progress is answered with an error, and the caller learns what
    /// stopped it from the module's own run.
    #[cfg(feature = "typecheck")]
    pub fn chase_library(&mut self, hook: CheckedHook) {
        self.library_chase = Some(hook);
    }

    /// Whether [`Self::chase_library`] was called.
    #[cfg(feature = "typecheck")]
    fn chasing_library(&self) -> bool {
        self.library_chase.is_some()
    }

    /// Without the type checker there is no library chase.
    #[cfg(not(feature = "typecheck"))]
    fn chasing_library(&self) -> bool {
        false
    }

    /// Whether [`Self::chase_library`]'s chase has stopped.
    #[must_use]
    pub fn chase_halted(&self) -> bool {
        self.chase_stopped.is_some()
    }

    /// Stop [`Self::chase_library`]'s chase.
    #[cfg(feature = "typecheck")]
    fn halt_library_chase(&mut self) {
        if self.library_chase.is_some() && self.chase_stopped.is_none() {
            self.chase_stopped = Some(ScopeError::Unsupported(
                agda_syntax::position::Range::None,
                "the --build-library chase stopped at an earlier module",
            ));
        }
    }

    /// `(entries, scope modules, pattern synonyms, image scopes)` of the
    /// answer cache (diagnostics).
    #[must_use]
    pub fn cache_stats(&self) -> (usize, usize, usize, usize) {
        let it = self.cache.values().flatten();
        (
            self.cache.len(),
            it.clone().map(|x| x.modules.len()).sum(),
            it.map(|x| x.pattern_syns.len()).sum(),
            self.image_scopes.len(),
        )
    }

    /// The modules loaded so far, in load order.
    #[must_use]
    pub fn loaded(&self) -> &[Imported] {
        &self.imported
    }

    /// The cone check [`Self::start_cone`] began.
    #[must_use]
    pub fn cone(&self) -> Option<&crate::typecheck::ConeCheck> {
        self.cone.as_ref()
    }

    /// `stDecodedModules` for a module this resolver's session checked from
    /// source and wrote the import image `image_id` of
    /// (`crate::iface::write_import`): an image that records this module
    /// with that identity is now believed on top of it, as on top of the
    /// image itself (`Self::from_interface`, condition 5).  Upstream an
    /// importer always merges the `Interface` its import's check produced;
    /// the image here is that interface, byte for byte.
    pub fn record_written(&mut self, dotted: &str, image_id: u64) {
        self.iface_ids.insert(dotted.to_owned(), image_id);
    }

    /// Answer `dotted` from here on with the `ImportedScope` its image at
    /// `ifile` rebuilds, exactly as [`Self::from_interface`] builds it: what
    /// a `-j` worker's session (`crate::chase`) does for each module it
    /// checked from source and wrote the image `image_id` of.  The session's
    /// other modules then see the module's scope as every other worker sees
    /// it, rebuilt from the image, and not as its own scope check left it,
    /// which prints differently (ranges, lineage): an importer merging the
    /// two would hold a third value, which its own image then carries
    /// (`Self::import_surface`).  The image must be that very image.
    /// `false` when it is not (or does not decode): the caller then may not
    /// load the module again, since its definitions are in the state.
    pub fn rebuild_from_image(&mut self, dotted: &str, ifile: &Path, image_id: u64) -> bool {
        let rebuilt = std::fs::read(ifile)
            .ok()
            .and_then(|bytes| self.scope_from_image_bytes(dotted, bytes, image_id));
        match rebuilt {
            Some(scope) => {
                self.cache.insert(dotted.to_owned(), Some(scope));
                true
            }
            None => false,
        }
    }

    /// The `ImportedScope` the image `bytes` (whose identity must be
    /// `image_id`) rebuilds for `dotted`, exactly as [`Self::from_interface`]
    /// builds it; see [`Self::rebuild_from_image`].
    fn scope_from_image_bytes(&self, dotted: &str, bytes: Vec<u8>, image_id: u64) -> Option<ImportedScope> {
        use agda_tc::serialise as ser;
        (|| {
            if ser::image_id(&bytes).ok()? != image_id {
                return None;
            }
            let image = ser::decode_module_lazy(bytes).ok()?;
            let deps = image.deps.clone()?;
            let payload = ser::scope::decode(image.scope_section().ok()??).ok()?;
            if payload.name.to_string() != dotted {
                return None;
            }
            // From here as in `from_interface`.
            let mut modules: std::collections::BTreeMap<a::name::ModuleName, agda_syntax::scope::base::Scope> =
                std::collections::BTreeMap::new();
            let mut pattern_syns = agda_syntax::abstract_syntax::PatternSynDefns::new();
            for (d, _) in &deps {
                let s = self.cache.get(d)?.as_ref()?;
                for (m, sc) in &s.modules {
                    modules.insert(m.clone(), sc.clone());
                }
                pattern_syns.extend(s.pattern_syns.iter().map(|(k, v)| (k.clone(), v.clone())));
            }
            for (m, sc) in payload.modules {
                modules.insert(m, sc);
            }
            pattern_syns.extend(payload.pattern_syns);
            let modules = agda_syntax::scope::base::public_module_entries_of(&payload.name, |m| modules.get(m));
            Some(ImportedScope {
                name: payload.name,
                modules,
                user_warnings: payload.user_warnings,
                import_warning: payload.import_warning,
                pattern_syns,
                untyped_builtins: payload.untyped_builtins,
            })
        })()
    }

    /// The modules the cone check just took out of its state and installed
    /// from the images it wrote (`ConeCheck::check_module`): from here on
    /// their importers are answered the scope those images rebuild, as the
    /// definitions they see are the images', and as a run that found the
    /// images on disk is answered (upstream's importer only ever sees the
    /// interface).  A module whose answer is not cached yet (its own load is
    /// still returning) gets it at the end of [`Self::load_go`].
    #[cfg(feature = "typecheck")]
    fn answer_from_written_images(&mut self) {
        let Some(cc) = self.cone.as_mut() else { return };
        let written = cc.take_written_images();
        for (name, id, bytes) in written {
            if let Some(scope) = self.scope_from_image_bytes(&name, bytes, id) {
                if self.cache.contains_key(&name) {
                    self.cache.insert(name, Some(scope));
                } else {
                    self.image_scopes.insert(name, scope);
                }
            }
        }
    }

    fn probe_image_go(&mut self, dotted: &str, file: &Path) -> Option<u64> {
        let q = cqname_from_dotted(dotted)?;
        if !self.locate_dotted(dotted).is_some_and(|p| same_file(&p, file)) {
            return None;
        }
        self.probe_only = true;
        let r = self.resolve_import_go(&q);
        self.probe_only = false;
        match r {
            Ok(Some(_)) => self.iface_ids.get(dotted).copied(),
            _ => None,
        }
    }

    // There is no `fn find(&self, x: &CQName)`.  There was, and only the two
    // assertions in `a_module_name_becomes_a_path` still called it, so the
    // release build saw a dead method: the real import path resolves through
    // [`locate_all`](Self::locate_all) (at `import_scope`), which keeps every
    // candidate so that `AmbiguousTopLevelModuleName` can be raised, and
    // `crate::iface` goes through [`locate_dotted`](Self::locate_dotted).  A
    // third spelling that silently takes the first match is exactly what that
    // ambiguity fix removed, so it is gone rather than kept for the tests.

    fn locate_parts(&self, parts: &[String]) -> Option<PathBuf> {
        self.locate_all(parts).into_iter().next()
    }

    /// Every file `parts` could name **in the first root that has one**, in
    /// [`crate::pipeline::SUPPORTED_EXTENSIONS`] order.
    ///
    /// `Agda.Interaction.FindFile.findFile'` collects the matches and
    /// `AmbiguousTopLevelModuleName` is what it raises for more than one;
    /// `~/agda/test/Fail/AmbiguousTopLevelModuleName` is `Imports/Ambiguous`
    /// existing as both `.agda` and `.lagda`, and taking the first match made
    /// it **exit 0** the moment the `D::Import` arm opened.
    ///
    /// Restricted to one root, where upstream searches the whole include path
    /// at once.  That is the conservative half of the rule and it is the half
    /// that is safe to have: a name that resolves in two *different* roots is
    /// ambiguous upstream too, but reporting that here would turn every
    /// corpus run with `-i lib/prim -i test -i test/Fail` into a hunt for
    /// coincidences, and the direction of the mistake would be a wrong
    /// *rejection* rather than a wrong accept.  Upstream's own tie-break
    /// (`getIncludeDirs` order) is what the first-root rule preserves.
    fn locate_all(&self, parts: &[String]) -> Vec<PathBuf> {
        for root in &self.roots {
            let mut stem = root.clone();
            for p in parts {
                stem.push(p);
            }
            let here: Vec<PathBuf> = crate::pipeline::SUPPORTED_EXTENSIONS
                .iter()
                // `SUPPORTED_EXTENSIONS` carries the leading dot, and
                // `set_extension` does not want one.
                .map(|ext| PathBuf::from(format!("{}{ext}", stem.display())))
                .filter(|c| c.is_file())
                .collect();
            if !here.is_empty() {
                return here;
            }
        }
        Vec::new()
    }

    /// Load `path` as module `x`, with `self` as the resolver for *its*
    /// imports.
    fn load(&mut self, x: &CQName, path: &Path) -> Result<ImportedScope, String> {
        let census = std::env::var_os("RAGDA_MEM_CENSUS").is_some();
        let rss0 = if census { agda_tc::promote_state::rss_kb() } else { 0 };
        if census { LOAD_STACK.with(|s| s.borrow_mut().push(0)); }
        let r = self.load_go(x, path, rss0, census);
        // `createInterface`'s report, for a module checked rather than
        // answered from its interface: printed once everything its imports
        // printed is out.
        if r.is_ok()
            && !self.probe_only
            && self.certify.as_deref().is_some_and(|c| c.inv.ragda.interaction_load)
            && self.imported.iter().rev().find(|i| i.name == x.to_string()).is_some_and(|i| i.from_image.is_none())
        {
            note_report_event(ReportEvent::Checked { name: x.to_string() });
        }
        if census {
            let rss2 = agda_tc::promote_state::rss_kb();
            let total = rss2.saturating_sub(rss0);
            let children = LOAD_STACK.with(|s| s.borrow_mut().pop()).unwrap_or(0);
            LOAD_STACK.with(|s| { if let Some(t) = s.borrow_mut().last_mut() { *t += total; } });
            eprintln!("[load] {} own_kb={} total_kb={} rss_kb={} ok={} mods={} psyn={}", x, total.saturating_sub(children), total, rss2, r.is_ok(), r.as_ref().map(|s| s.modules.len()).unwrap_or(0), r.as_ref().map(|s| s.pattern_syns.len()).unwrap_or(0));
        }
        r
    }

    /// `createInterface`'s `chaseMsg "Checking" mname (Just fp)`
    /// (Interaction/Imports.hs:1371), for an import: reported once this
    /// module is known not to be answered from its interface, and before it
    /// is parsed upstream (`parseSource` runs inside `withMsgs`), so every
    /// failure of its front end reports it too.  The main module is depth 0
    /// and `loading` holds the imports above this one.
    ///
    /// Not for a builtin module: upstream answers those from their
    /// interfaces even under `--ignore-interfaces`.
    fn chase_checking(&self, x: &CQName, abs: &agda_utils::AbsolutePath, path: &Path, depth: usize) {
        if self.probe_only {
            return;
        }
        if crate::pipeline::is_builtin_module_path(path) {
            return;
        }
        if let Some(c) = self.certify.as_deref() {
            crate::chase_msg(&c.inv, "Checking", &x.to_string(), Some(abs.as_str()), depth);
        }
    }

    fn load_go(&mut self, x: &CQName, path: &Path, rss0: u64, census: bool) -> Result<ImportedScope, String> {
        use agda_syntax::parser::grammar::module_parser_with_attributes_and_warnings;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::parser::monad::ParseFlags;
        use agda_syntax::position::{RangeFile, SrcFile};
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;
        use agda_utils::AbsolutePath;

        let abs = AbsolutePath::new(path).map_err(|e| e.to_string())?;
        let bytes = std::fs::read(abs.as_path()).map_err(|e| e.to_string())?;
        let text = agda_utils::utf8::decode_text(&bytes)
            .ok_or_else(|| "not valid UTF-8".to_owned())?;
        // `hashText` of the file **as read**, before illiteration: upstream's
        // `srcText` is the raw file (`Agda.Interaction.Imports.parseSource`)
        // and `iSourceHash` is its hash, and the top-level run hashes the raw
        // `contents` too (`crate::pipeline`, `cached_interface` and
        // `write_interface`), as does `crate::iface::cone_is_current`.
        // Hashing the illiterated text here made every literate module's
        // image, written by its own top-level run, "changed" to its first
        // importer, which re-checked it from source in its cone (1lab's
        // `index` and `Borceux` re-checked 13-16 imports each and ran out of
        // memory).
        let raw_text_hash = agda_utils::hash::hash_text(&text);
        // A literate import is illiterated exactly as the top-level file is
        // (`Agda.Syntax.Parser.parseFile` -> `parseLiterateFile`: the
        // processor picked by extension, prose blanked so positions stay
        // put).  Before this, every `.lagda*` import was lexed as plain
        // Agda and failed with a ParseError on its first line of prose, which
        // took down every importer of a literate library (TypeTopology).
        // `--literate-markdown-only-agda-blocks` is a command-line option, so
        // the importer's invocation supplies it.
        let text = match crate::pipeline::classify(abs.as_str()) {
            Ok(Some(ext)) => {
                let md_only = self.certify.as_ref().is_some_and(|c| c.inv.agda.md_only_agda_blocks);
                crate::pipeline::literate_layers(&text, ext, md_only)
                    .map_err(|e| e.to_owned())?
                    .0
            }
            Ok(None) | Err(()) => text,
        };
        let src = SrcFile::register(RangeFile {
            path: abs,
            name: None,
        });
        let (m, parse_warnings) = module_parser_with_attributes_and_warnings(Lexer::new(
            src,
            &text,
            ParseFlags::DEFAULT,
        ));
        // A library chase's roots are files of `buildLibrary`, at depth 0
        // ([`Self::chase_library`]); otherwise depth 0 is the main module.
        let depth = self.loading.len() + usize::from(!self.chasing_library());
        let (m, attrs) = match m {
            Ok(m) => m,
            Err(e) => {
                self.chase_checking(x, &abs, path, depth);
                return Err(e.to_string());
            }
        };
        if census {
            eprintln!("[parse] {} kb={}", x, agda_tc::promote_state::rss_kb().saturating_sub(rss0));
        }

        // `Agda.Interaction.FindFile.checkModuleName`, for an import.
        //
        // Upstream the expected name comes from `findFile`, which is exactly
        // what `x` is here, and a file that declares something else is
        // `ModuleNameUnexpected`.  A file with **no header at all** declares
        // `_` — `figure_out_top_level_module` invents an anonymous module —
        // and that is a mismatch too, which is the whole of
        // `~/agda/test/Fail/Issue6173` and `Fail/Issue7208`: an empty
        // hierarchical module imported by name, `agda` says
        // `[ModuleNameUnexpected] … the unnamed module … should probably be
        // named Issue7208.A`, and this build exited **0** on both the moment
        // the `D::Import` arm opened.
        //
        // A hard failure rather than a refusal, because there is a golden
        // error name for it and `crate::pipeline::unloadable_imports` can
        // render it: exit 42 with `ModuleNameUnexpected`, which is what the
        // goldens record.
        //
        // # What a headerless file is called, and why it is not simply wrong
        //
        // The first draft refused every headerless import, and that rejected
        // five `test/Succeed` cases `agda` accepts — `Issue2229Reexport1` and
        // `-2`, `ImportWarnings`, `ImportWarningsB` and `IgnoreWarnings`,
        // whose helpers (`Issue2229Base.agda` and friends) are headerless on
        // purpose.  Upstream derives the name from the *file path relative to
        // the project root*, and the root is found by stripping one directory
        // per qualifier of the **declared** name — so a file that declares
        // nothing has zero qualifiers, roots at its own directory, and is
        // called by its stem alone.  `Issue2229Base.agda` imported as
        // `Issue2229Base` matches; `Issue7208/A.agda` imported as
        // `Issue7208.A` does not, because its derived name is `A`.
        //
        // # Now the whole of `checkModuleName`
        //
        // The test above used to be `declared == expected` and nothing else.
        // `toAbstract (TopLevel …)` (`ConcreteToAbstract.hs:1542`, `:1560`)
        // runs the full `checkModuleName top src (Just expectedMName)`, whose
        // `findFile'` searches **every** include directory for the declared
        // name: a module that also exists under a second include directory
        // is `AmbiguousTopLevelModuleName` even when the first-root search
        // that found this file saw only one, and a wrong header is
        // `ModuleDefinedInOtherFile` when the name it claims lives elsewhere
        // (`Fail/ModuleDefinedInOtherFile`, `Fail/Issue1078`), not
        // `ModuleNameUnexpected`.
        let name: Vec<String> = {
            use agda_syntax::concrete::name::IsNoName;
            if m.name.is_no_name() {
                vec![crate::pipeline::root_name_module(path)]
            } else {
                m.name.qname_parts().iter().map(|n| n.to_raw_name()).collect()
            }
        };
        let expected: Vec<String> = x.qname_parts().iter().map(|n| n.to_raw_name()).collect();
        if let Err(e) = check_module_name(&self.include_dirs, &name, path, Some(&expected)) {
            self.chase_checking(x, &abs, path, depth);
            return Err(module_name_failure(&e));
        }

        // `parseSource` → `getAgdaLibFiles f parsedModName`: the project
        // `.agda-lib` governing **this imported module**, which need not be
        // the one governing the file on the command line.  Measured against
        // `agda` 2.9.0: with library `dep` carrying `flags: --safe` and
        // library `user` (which `depend:`s on it) carrying none, `dep`'s own
        // module is checked under `--safe` and `user`'s is not, in one run.
        // So this is per-module and not per-invocation.
        //
        // Read here, where `self` is `&mut`, rather than inside `front_end`,
        // which takes `&self` because the scope check borrows it.
        let lib_pragmas = match crate::libraries::with_lib_cache(|lib_cache| crate::libraries::library_options(
            // A locator-only resolver refuses every module it loads, so
            // reading a library for one could not change an answer; skipping
            // it keeps `crate::iface::cone_is_current` off the file system.
            self.certify.as_deref().is_some_and(|c| c.inv.agda.use_libs),
            &std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            path,
            lib_cache,
        )) {
            Ok(p) => p,
            // Upstream this is `LibraryError`, which aborts the whole run.
            // Here it revokes this module's certificate, which still rejects
            // the importer (exit 86, not exit 0) without claiming an error
            // rendering this port does not have.
            Err(why) => {
                self.chase_checking(x, &abs, path, depth);
                return Err(format!("its project library could not be read: {why}"));
            }
        };
        // `getAgdaLibFiles f m`'s `checkLibraryFileNotTooFarDown`
        // (`TypeChecking/Monad/Options.hs:180`), run by upstream's
        // `parseSource` for every module it loads.  Upstream it is
        // `LibTooFarDown`, a `TypeError` that ends the run.  Here it revokes
        // this module's certificate, so the importer is rejected (86) and
        // never accepted.
        let too_far = crate::libraries::with_lib_cache(|lib_cache| {
            crate::libraries::library_too_far_down(
                self.certify.as_deref().is_some_and(|c| c.inv.agda.use_libs),
                &std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
                path,
                name.len(),
                lib_cache,
            )
        });
        match too_far {
            Ok(None) => {}
            Ok(Some(dir)) => {
                self.chase_checking(x, &abs, path, depth);
                return Err(format!(
                    "upstream rejects it with [LibTooFarDown]: an .agda-lib file for {} \
                     must not be located in the directory {}",
                    name.join("."),
                    dir.display()
                ));
            }
            Err(why) => {
                self.chase_checking(x, &abs, path, depth);
                return Err(format!("its project library could not be read: {why}"));
            }
        }

        // `setOptionsFromSourcePragmas`, and the rest of what `certifiable`
        // asks of a file.  Run **before** the scope check, because the scope
        // check branches on the options it produces.
        let mut front = self.front_end(path, &lib_pragmas, &m, &attrs);

        // `hashRawTopLevelModuleName`: a module's identity is a pure function
        // of its dotted name, not of when this run happened to reach it.
        //
        // This used to be a load-order counter (`ModuleNameHash(next_hash)`,
        // `next_hash += 1`), which gave two loaded modules distinct hashes and
        // so satisfied the only property stated for it -- but made every
        // `NameId` a function of the *command line*.  `Name`'s `PartialEq` is
        // `self.id == other.id`, and `QName`'s is its last `Name`'s, so under
        // the counter "the name `A.zero`" meant one thing when `A` was the file
        // being checked (the top-level supply is `ModuleNameHash::NONE`) and
        // another when `A` was reached through an `import` (1, or 2, or 7,
        // depending on the shape of the graph). Two consequences, and the
        // second is the one that bites:
        //
        //  * an interface written for `A` records its definitions under the
        //    first identity and an importing run looks them up under the
        //    second, so `A.agdai` can never be believed by anything but a run
        //    that checks `A` itself. That is why `Decoded::install_into` has
        //    no cross-module caller, and it is not a missing call site.
        //  * worse, the *importing* file's own names are minted from
        //    `ModuleNameHash::NONE` too, so `A`'s counter-0 name and the
        //    importer's counter-0 name are equal. `Signature::by_name` is a
        //    map keyed on exactly that, so installing `A` into a run checking
        //    `B` would silently overwrite one of `B`'s definitions.
        //
        // `agda_syntax::top_level_module_name::hash_raw_top_level_module_name`
        // has existed, documented and unit-tested, with no caller in the
        // workspace; this is its caller. `hash_dotted_module_name` is the same
        // function taking the dotted string, which is what is in hand here.
        //
        // Collisions are upstream's risk too (`unsafeTopLevelModuleName` is
        // "unsafe" for this reason) and are 64-bit; the counter traded a
        // 2^-64 collision for a certainty of divergence.
        let hash = hash_dotted_module_name(&x.to_string());
        // What every later import *edge* to this module is checked against
        // (`import_edge_compatible`).  Only for a module whose front end
        // accepted it: a refused module already revokes the cone.
        if front.refusal.is_none() {
            self.edge_options
                .insert(x.to_string(), (path.to_path_buf(), front.driver_options.clone()));
        }
        self.loading.push(x.to_string());
        // This module is the `current` side of `checkOptionsCompatible` for
        // every import *it* makes, and those are resolved inside the scope
        // check below.  Pushed and popped with `loading`, which is what bounds
        // the stack; see `Certifying::importers`.
        if let Some(ctx) = self.certify.as_deref_mut() {
            ctx.importers.push(front.driver_options.clone());
        }
        self.frames.push(Frame {
            call: self.loading_call.take(),
            range: std::mem::take(&mut self.loading_range),
            refused: front.refusal.is_some(),
            ..Frame::default()
        });
        let text_hash = raw_text_hash;
        let source_hash = agda_utils::hash::combine_word(
            text_hash,
            crate::libraries::library_flags_digest(&lib_pragmas),
        );

        // `getInterface`'s `getStoredInterface`: answer out of this module's
        // interface when it is current, certified, and was checked against
        // exactly the images this run has of its imports.  Inside this
        // module's frame, so that its imports are resolved with this module as
        // their importer (`checkOptionsCompatible` runs per edge, as it does
        // for a scope check) and recorded as its `deps`.
        // The statements an interface attempt's imports are asked under (see
        // [`Self::from_interface`]).
        self.attempt_imports = crate::chase::import_stmts(&m.decls);
        if front.refusal.is_none() {
            if let Some(scope) =
                self.from_interface(x, path, &abs, text_hash, source_hash, &front)
            {
                self.frames.pop();
                self.loading.pop();
                if let Some(ctx) = self.certify.as_deref_mut() {
                    ctx.importers.pop();
                }
                return Ok(scope);
            }
            // Whatever the attempt resolved stays loaded and cached; the scope
            // check below asks for it again and records its own order.
            if let Some(f) = self.frames.last_mut() {
                *f = Frame { call: f.call.take(), range: std::mem::take(&mut f.range), ..Frame::default() };
            }
        }
        if self.probe_only {
            self.frames.pop();
            self.loading.pop();
            if let Some(ctx) = self.certify.as_deref_mut() {
                ctx.importers.pop();
            }
            return Err("its interface is not current".to_owned());
        }

        self.chase_checking(x, &abs, path, depth);

        // `self` is the resolver for the nested check too, so `A` importing
        // `B` importing `C` works and shares one cache.  The borrow ends with
        // `sm`, before `loading` is popped.
        let (checked, warnings, holes, untyped_builtins, user_warnings, import_warning, own_pattern_syns, scope_options) = {
            let mut sm = ScopeM::new(self);
            sm.supply = NameIdSupply::new(hash);
            // The same five `ScopeOptions` `crate::pipeline::scope_check` sets
            // for the file on the command line, from **this** module's own
            // options rather than from the default record.  Leaving them at
            // the default was a real hole and not a tidiness one: with
            // `safe_mode` false the nicifier's `unsafeDeclarationWarning`
            // never fires, so an imported `{-# OPTIONS --safe #-}` module
            // carrying a `{-# TERMINATING #-}` scope-checked clean here while
            // `agda` rejects it.
            sm.options.safe_mode = front.safe;
            sm.options.builtin_module_with_safe_postulates =
                crate::pipeline::builtin_module_with_safe_postulates(path);
            sm.options.prop = front.prop;
            sm.options.two_level = front.two_level;
            sm.options.rewriting = front.rewriting;
            sm.options.hidden_argument_puns = front.hidden_argument_puns;
            sm.options.copatterns = front.copatterns;
            sm.options.import_sorts = front.import_sorts;
            // Slim, except under `--no-qualified-instances`: `filterQualified`
            // (`InstanceArguments.hs:365`) reads the inverse name map of the
            // scope a `ScopedDecl` recorded, which a slim snapshot drops
            // (`agda_tc::monad::state::TCState::scope_qualified`).
            sm.options.slim_snapshots = front.options.qualified_instances;
            // `expectedMName` of `toAbstract (TopLevel …)`: for an import,
            // the name the import spelled (`x`, which is what `findFile` was
            // asked for).  Read by the issue-#1077 check.
            sm.expected_module_name =
                Some(x.qname_parts().iter().map(|n| n.to_raw_name()).collect());

            // What a second scope check of this module runs under
            // ([`whole_scopes_of_import`]).
            let scope_options = sm.options.clone();
            // With the frame the error was raised under, for
            // [`ImportScopeError::call`].
            let r = scope_check_module(&mut sm, &m).map_err(|e| (e, sm.error_call.take()));
            let w = std::mem::take(&mut sm.warnings);
            let uw: Vec<_> = std::mem::take(&mut sm.user_warnings).into_iter().collect();
            (
                r,
                w,
                sm.interaction_points.len(),
                // `iBuiltin`, as far as the literal overloading reads it:
                // this module's own `FROMNAT`/`FROMNEG`/`FROMSTRING` and every
                // one its imports brought in (`ScopeM::untyped_builtins`).
                std::mem::take(&mut sm.untyped_builtins).into_iter().collect::<Vec<_>>(),
                uw,
                sm.warning_on_import.take(),
                sm.pattern_syns.len(),
                scope_options,
            )
        };
        let frame = self.frames.pop().unwrap_or_default();
        self.loading.pop();
        if let Some(ctx) = self.certify.as_deref_mut() {
            ctx.importers.pop();
        }

        // `getAllWarnings' ErrorWarnings` for an imported module.  Upstream
        // this aborts the whole run; here it only revokes the certificate,
        // which is the conservative direction and still rejects the importer
        // (an uncertified cone is exit 86, not exit 0).  Without it, setting
        // `safe_mode` above would have produced warnings that went nowhere:
        // `load` used to drop `sm.warnings` on the floor.
        // `getAllWarnings` keeps what this module's own warning mode enables.
        let warned = parse_warnings
            .iter()
            .map(|w| agda_syntax::scope::monad::ScopeWarning::Parse(Box::new(w.clone())))
            .chain(warnings.iter().cloned())
            .any(|w| {
                crate::warnings::enabled_in_any(crate::warnings::named(&w).name, &[&front.warning_options])
            });
        // This module's own parse and scope warnings, kept for the batch report
        // (`reportWarningsForModule` prints them as the module finishes).
        let scope_warnings: Vec<agda_syntax::scope::monad::ScopeWarning> = parse_warnings
            .iter()
            .map(|w| agda_syntax::scope::monad::ScopeWarning::Parse(Box::new(w.clone())))
            .chain(warnings.iter().cloned())
            .collect();
        if front.refusal.is_none() {
            // The parser's warnings first, as `parseFile` raises them before
            // scope checking starts: `MismatchedBrackets_` is in
            // `errorWarnings` too.
            let warnings: Vec<_> = parse_warnings
                .into_iter()
                .map(|w| agda_syntax::scope::monad::ScopeWarning::Parse(Box::new(w)))
                .chain(warnings.iter().cloned())
                .collect();
            let fatal = crate::warnings::fatal(&warnings, &front.warning_options);
            if let Some(w) = fatal.first() {
                front.refusal = Some(format!(
                    "its own scope check raised {}, which is in errorWarnings \
                     ({} warning(s) in all)",
                    w.name,
                    fatal.len()
                ));
            }
        }
        // `tcWarningsToError` (`Pretty/Warning.hs:932`):
        //
        // ```haskell
        // case (unsolvedHoles, otherWarnings) of
        //   (_unsolvedHoles@(_:_), []) -> typeError $ SolvedButOpenHoles x
        // ```
        //
        // with upstream's own comment on the partition: "filter out unsolved
        // interaction points for imported module so that we get the right
        // error message (see test case Fail/Issue1296)".
        //
        // A `?` or `{! !}` in a module is an *interaction point*, and an
        // imported module may not have one: `agda` 2.9.0 rejects
        // `test/Fail/Issue1296` with `[SolvedButOpenHoles]` even though the
        // hole's metavariable is solved by the `refl` beside it — which is
        // exactly what the error name says.
        //
        // The count comes from the scope checker, so it is the number of holes
        // *written*, not the number the elaborator reached; that is the same
        // source `typecheck::audit`'s `checkSolvedMetas` row uses for the file
        // being checked, and for the same reason (a `?` in a declaration this
        // build skipped still makes the answer a lie).
        //
        // **This is a wrong accept that was masked until this commit.**
        // `Fail/Issue1296` imports `Issue1296.SolvedMeta`, which imports
        // `Agda.Builtin.Nat`; while the `COMPILE` pragma was refused the
        // importer never got far enough for the hole to matter, and the case
        // exited 86 for the wrong reason.  Measured after opening that arm and
        // before this check: exit 0.
        //
        // `--allow-unsolved-metas` in the *imported* module's own options
        // removes `UnsolvedInteractionMetas_` from its warning set
        // (`conformWarningsToOption unsolvedWarnings`), so there is no warning
        // for `tcWarningsToError` to turn into this error.  That is the same
        // conjunct `typecheck::audit` applies to this file's own holes.
        if front.refusal.is_none() && holes > 0 && !front.options.allow_unsolved {
            front.refusal = Some(format!(
                "it has {holes} interaction point(s) — holes — of its own and \
                 does not use --allow-unsolved-metas; `agda` reports \
                 [SolvedButOpenHoles] for an import in that state"
            ));
        }

        let info = match checked {
            Ok(info) => info,
            Err((e, call)) => {
                // `getInterface` raising from inside the importer's
                // `scopeCheckImport`: upstream's run ends here, with this
                // module's error.  Kept for `crate::pipeline` when nothing
                // this build did can have caused it: not a refusal of the
                // port's, no front end on the chase refused, and no import
                // this module asked for failed (a name it would have brought
                // into scope would be missing for a reason of ours).
                if self.chase_stopped.is_none()
                    && !matches!(e, ScopeError::Unsupported(..))
                    && !frame.failed
                    && !frame.refused
                    && !self.frames.iter().any(|f| f.refused)
                {
                    let imports_all_loaded = crate::chase::import_stmts(&m.decls)
                        .iter()
                        .all(|(d, _)| frame.deps.contains(d));
                    self.scope_errors.insert(
                        x.to_string(),
                        ImportScopeError { error: e.clone(), call, imports_all_loaded },
                    );
                }
                return Err(e.to_string());
            }
        };
        let scope = info.scope;
        let pattern_syns = info.pattern_syns;
        let name = scope.current.clone();
        // Everything the load defined *except* the anonymous root module.
        //
        // Both halves of that matter.  The root has to go: `scope_check_import`
        // merges what we return straight into `ScopeInfo::modules`, so handing
        // back a scope keyed by `ModuleName::none()` would replace the
        // importer's own root scope with this file's and every top-level name
        // the importer had bound would vanish.
        //
        // But the rest has to *stay*, including modules that are not under
        // `name`.  A module we loaded transitively -- `Agda.Builtin.Nat`
        // reaching `Agda.Builtin.Bool` -- is referred to by the scopes we do
        // return, and `ScopeInfo::module_scope` is a `fromMaybe
        // __IMPOSSIBLE__`: dropping it turns the first `recompute_inverse_scope`
        // in the importer into a panic.  (Measured: filtering to `name`'s
        // subtree crashed 225 of the 1993 `Succeed` files.)  Nothing collides,
        // because every load mints its names under its own `ModuleNameHash`
        // and `Name`'s equality is its `NameId`.
        //
        // Each scope is `restrictPrivate`d: the importer reads `iScope`, which
        // is `publicModules $ iInsideScope i` (`Interaction/Imports.hs:1620`),
        // and `publicModules` maps `restrictPrivate` over every module
        // (`Syntax/Scope/Base.hs:1213`).  The private name space of a module
        // holds everything it `open import`s, so keeping it made every
        // imported scope (and every interface's `SCOPE` section, 91% of the
        // bytes) carry its whole import cone's names, and a warm load of 100
        // cubical modules decoded ~700 MB of them.  Lookups already ignored
        // them (`restrict_private` at each `module_scope` read).
        //
        // And only the modules `publicModules` reaches from this module's
        // root through non-private names (`Scope/Base.hs:1209`): that closure
        // is closed under what its scopes refer to, so the panic above (a
        // filter to `name`'s *subtree*) cannot recur.  Handing over every
        // module the scope check saw made each answer carry its whole import
        // cone (900-2400 modules per TypeTopology module), cloned per import
        // edge and merged entry by entry into every importer: a quarter of
        // a library build's time and most of its front-end memory.  The
        // interface path ([`Self::from_interface`]) applies the same filter
        // to the same rebuilt inside scope.
        let modules = scope.public_module_entries();
        // Post-order: every module this one imported was pushed by its own
        // `load`, which ran and returned inside the `scope_check_module` above.
        // `iScope` for an interface of this module, if one will be written.
        let scope_payload = if front.refusal.is_none()
            && !frame.failed
            && self.writes_interface_of(abs.as_path(), &front.options)
        {
            self.import_surface(
                &scope,
                &frame.deps,
                own_pattern_syns,
                &pattern_syns,
                &user_warnings,
                &import_warning,
                &untyped_builtins,
            )
        } else {
            None
        };
        // The whole scopes of this module, on demand: see
        // [`whole_scopes_of_import`].
        let whole: WholeScopesFn = {
            let (file, x) = (path.to_path_buf(), x.clone());
            let md_only = self.certify.as_ref().is_some_and(|c| c.inv.agda.md_only_agda_blocks);
            std::rc::Rc::new(move || {
                whole_scopes_of_import(&file, &x, md_only, text_hash, hash, &scope_options)
            })
        };
        self.imported.push(Imported {
            name: x.to_string(),
            decls: info.decls,
            source_hash,
            refusal: front.refusal,
            incompatibility: front.incompatibility,
            options: front.options,
            path: Some(abs),
            text_hash,
            deps: frame.deps,
            scope_payload,
            iface: None,
            from_image: None,
            module_name: name.clone(),
            warned,
            scope_warnings,
            imported_from: frame.call,
            import_range: frame.range,
            image_report: Vec::new(),
            warning_options: front.warning_options.clone(),
            whole: Some(whole),
        });
        self.after_load(&pattern_syns);
        // Checked and written as it loaded: answered as its image rebuilds
        // it ([`Self::answer_from_written_images`]).
        if let Some(scope) = self.image_scopes.remove(&x.to_string()) {
            return Ok(scope);
        }
        Ok(ImportedScope {
            name,
            modules,
            user_warnings,
            import_warning,
            pattern_syns,
            untyped_builtins,
        })
    }
}

/// Everything reading one module's own `{-# OPTIONS #-}` decided about it.
///
/// Built by [`FileImports::front_end`] before the scope check, because four of
/// the six fields are inputs to it.
struct FrontEnd {
    /// Why the module cannot be certified; see [`Imported::refusal`].
    refusal: Option<String>,
    /// [`Imported::incompatibility`].
    incompatibility: Option<(Option<String>, String)>,
    /// Its own options, for [`Imported::options`].
    options: crate::pipeline::TcOptions,
    /// The same options in `agda-driver`'s spelling, to be pushed onto
    /// [`Certifying::importers`] for the span of *this* module's own imports:
    /// it is the `current` side of `checkOptionsCompatible` for every edge
    /// leaving it.
    driver_options: crate::pipeline::ImporterOptions,
    /// `ScopeOptions::safe_mode`.
    safe: bool,
    /// `ScopeOptions::prop`.
    prop: bool,
    /// `ScopeOptions::two_level`.
    two_level: bool,
    /// `ScopeOptions::rewriting`.
    rewriting: bool,
    /// `ScopeOptions::hidden_argument_puns`.
    hidden_argument_puns: bool,
    /// `ScopeOptions::copatterns`.
    copatterns: bool,
    /// `ScopeOptions::import_sorts`, already carrying the `optImportSorts`
    /// *accessor*'s `&& optLoadPrimitives` (`Base.hs:432`) — see the
    /// construction below, which reads `opt_import_sorts()` and not the field.
    /// `ScopeOptions::load_primitives` therefore stays at its `true` default
    /// for a module loaded here, and `ScopeOptions::opt_import_sorts()` gives
    /// this value back unchanged.  An imported module's *own*
    /// `{-# OPTIONS --no-load-primitives #-}` is read a second time by
    /// `read_options_pragmas`, which sets the field directly.
    import_sorts: bool,
    /// What `crate::warnings::fatal` needs in order to say whether a warning
    /// this module's scope check raised is in `errorWarnings`: its own
    /// `--safe`, its own `-Werror` and its own `-W`s.
    warning_options: crate::options::PragmaOptions,
}

impl FrontEnd {
    /// A module nothing could be established about, with the reason.
    ///
    /// The options are the defaults, which is the only thing they can be when
    /// reading them is what failed — and it does not matter, because a module
    /// with a refusal cannot certify its importer whatever it is checked
    /// under.
    fn refused(why: String) -> FrontEnd {
        FrontEnd {
            refusal: Some(why),
            incompatibility: None,
            options: Default::default(),
            driver_options: Default::default(),
            safe: false,
            prop: false,
            two_level: false,
            rewriting: false,
            hidden_argument_puns: false,
            copatterns: true,
            import_sorts: true,
            warning_options: crate::options::PragmaOptions::default(),
        }
    }
}

#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
impl FileImports {
    /// `setOptionsFromSourcePragmas` plus `crate::pipeline::certifiable`, for
    /// one module this resolver is about to load.
    ///
    /// The three things it establishes, in the order a refusal is reported:
    ///
    /// 1. the module's own `{-# OPTIONS #-}` parse, are recognised, and are
    ///    every one of them obeyed by this build — the same two tests
    ///    `certifiable` makes of the file on the command line, against this
    ///    module's own pragma rather than that one's;
    /// 2. they are compatible with the importing module's, which is
    ///    `Imports.hs`'s `checkOptionsCompatible`;
    /// 3. the module passes [`crate::pipeline::front_end_certifiable`]: its
    ///    name matches its file, nothing precedes its header, and every
    ///    declaration form in it is one this build handles completely.  This
    ///    is the test that catches a `{-# REWRITE #-}` inside an import, which
    ///    `concrete_to_abstract::scope_check_pragma` otherwise drops in
    ///    silence.
    fn front_end(
        &self,
        path: &Path,
        library: &[agda_driver::interaction::library::base::OptionsPragma],
        m: &agda_syntax::concrete::Module,
        attrs: &[agda_syntax::concrete::attribute::Attr],
    ) -> FrontEnd {
        let Some(ctx) = self.certify.as_deref() else {
            return FrontEnd::refused(
                "this resolver was built as a locator only, so nothing read \
                 that module's OPTIONS pragma (crate::imports::FileImports::new)"
                    .to_owned(),
            );
        };
        // A builtin module is checked under its own options; see
        // [`crate::pragma::read_imported_builtin`].
        let read = if crate::pipeline::is_builtin_module_path(path) {
            crate::pragma::read_imported_builtin(&ctx.inv, library, m)
        } else {
            crate::pragma::read(&ctx.inv, library, m)
        };
        let fo = match read {
            Ok(fo) => fo,
            // A pragma `agda` itself rejects.  Upstream this is exit 42 for
            // the whole run; here it is a refusal, which still rejects the
            // importer and does not risk claiming an error this build has not
            // rendered in the imported module's range.
            Err(d) => {
                return FrontEnd::refused(format!(
                    "its OPTIONS pragma is not one agda accepts: {d}"
                ))
            }
        };
        // `checkAttributes (srcAttributes src)` (`Imports.hs:1401`), with this
        // module's own options; see [`crate::pragma::check_attributes`].  A
        // refusal for the same reason as the arm above.
        if let Err(d) = crate::pragma::check_attributes(attrs, &fo.pragma_options) {
            return FrontEnd::refused(format!(
                "it uses an attribute its options do not enable: {d}"
            ));
        }
        // `checkOptionsCompatible` (`Imports.hs:914-929`) against the module
        // that imported this one: the top of the stack.  It is never empty
        // — `certifying` seeds it with the command-line file's options — but
        // a `last()` that returned `None` would have to mean "compare against
        // nothing", and refusing is the only safe reading of that, so it is
        // spelled as a refusal rather than as a default.
        let compat = {
            let current = match ctx.importers.last() {
                Some(o) => o,
                None => {
                    return FrontEnd::refused(
                        "the importer stack was empty, so there was nothing to \
                         run checkOptionsCompatible against \
                         (crate::imports::Certifying)"
                            .to_owned(),
                    )
                }
            };
            // `eImplPrimitiveImporting`: the implicit load is not checked
            // (`Imports.hs:941`, first arm).  An explicit import of the same
            // module still is, per edge, in `import_edge_compatible`.
            if self.implicit_primitive_importing {
                Ok(())
            } else {
                // The edge from the root of a `--build-library` session to
                // one of the library's files (nothing else is loading):
                // `postCheckModule` drops its `InfectiveImport` warnings, and
                // the `CoInfectiveImport` ones stay errors.
                let infective = !(self.library_root && self.loading.is_empty());
                options_compatible_or_primitive(path, current, &fo.pragma_options, infective)
            }
        };
        let mut out = FrontEnd {
            refusal: None,
            options: {
                let mut t = crate::typecheck::tc_pragma_options(&fo.pragma_options);
                [t.crash_proj_like, t.crash_iapply_confluence] = fo.crash_when;
                t
            },
            // Upstream asks it whatever else this build objects to in the
            // module, once the module itself is checked
            // (`addOptionsCompatibilityWarnings`, `Imports.hs:866`), and
            // raises at the importer's `import` (`getNonMainInterface`,
            // `Imports.hs:769`).  Kept apart from `refusal`, which names
            // only the *first* objection; `crate::typecheck::verdict_in_cone`
            // reads it.
            incompatibility: compat
                .as_ref()
                .err()
                .map(|why| (self.loading.last().cloned(), why.clone())),
            driver_options: fo.pragma_options.clone(),
            safe: fo.safe,
            prop: fo.pragma_options.opt_prop(),
            // `isTwoLevelEnabled = optTwoLevel || isJust optCubical`
            // (`TypeChecking/Monad/Options.hs:423`), which is what
            // `importPrimitives` reads.
            two_level: fo.pragma_options.opt_two_level()
                || fo.pragma_options.opt_cubical().is_some(),
            import_sorts: fo.pragma_options.opt_import_sorts(),
            rewriting: fo.pragma_options.opt_rewriting(),
            hidden_argument_puns: fo.pragma_options.opt_hidden_argument_puns(),
            copatterns: fo.pragma_options.opt_copatterns(),
            warning_options: crate::options::PragmaOptions {
                verbose: Default::default(),
                safe: fo.safe,
                warn_to_error: fo.warn_to_error,
                warning_words: fo.warning_words.clone(),
            },
        };
        out.refusal = if !fo.dropped.is_empty() {
            Some(format!(
                "{} word(s) of its OPTIONS pragma(s) reached neither the option \
                 record nor the unhonoured list: {}",
                fo.dropped.len(),
                fo.dropped.join(" ")
            ))
        // An unhonoured flag in an imported module refuses the importer, with
        // no exceptions and no theorems.  See the note above `FileImports` for
        // the theorem that used to live here and what replaced it.
        } else if let Some(u) = fo.unhonoured.first() {
            Some(format!(
                "its OPTIONS pragma asks for {}, which is recorded as \
                 unhonoured at the {} stage",
                u.flag,
                u.stage.name()
            ))
        } else if let Err(why) = compat {
            Some(why)
        } else {
            crate::pipeline::front_end_certifiable(&path.display().to_string(), m).err()
        };
        out
    }
}

#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
impl FileImports {
    /// `getOptionsCompatibilityWarnings` (`Imports.hs:941`) for one explicit
    /// `import` edge: upstream asks it in `getInterface` for **every** edge,
    /// also when the imported module is already decoded, so it is asked here
    /// for every edge too, against the imported module's own options as its
    /// first load read them ([`Self::edge_options`]).
    ///
    /// The front-end check in `load_go` used to be the only one, and it runs
    /// once per *module*, at its first load.  A module first imported by a
    /// compatible importer was then never checked against a later,
    /// incompatible one: `Main --rewriting` importing `M --rewriting` and
    /// then `P` (no `--rewriting`) importing `M` was accepted, where agda
    /// reports `InfectiveImport` at `P`; likewise `--safe` and
    /// `--without-K` in `P` over an `M` without them (`CoInfectiveImport`).
    /// Three wrong accepts on main, closed here.  And since
    /// `importPrimitiveModules` the first load of `Agda.Primitive.Cubical` is
    /// the implicit, unchecked one, so its #8587 arm is asked here too.
    fn import_edge_compatible(&self, x: &CQName) -> Result<(), String> {
        if self.implicit_primitive_importing {
            return Ok(());
        }
        // A locator-only resolver refuses every module it loads already.
        let Some(ctx) = self.certify.as_deref() else {
            return Ok(());
        };
        // No entry: the module's front end refused it, which revokes the
        // cone on its own.
        let Some((path, imported)) = self.edge_options.get(&x.to_string()) else {
            return Ok(());
        };
        match ctx.importers.last() {
            Some(current) => options_compatible_or_primitive(path, current, imported, true),
            None => Err("the importer stack was empty, so there was nothing to run \
                         checkOptionsCompatible against (crate::imports::Certifying)"
                .to_owned()),
        }
    }
}

#[cfg(not(all(feature = "pragma-options", feature = "typecheck")))]
impl FileImports {
    /// Without `pragma-options` every import is refused already.
    fn import_edge_compatible(&self, _x: &CQName) -> Result<(), String> {
        Ok(())
    }
}

#[cfg(not(all(feature = "pragma-options", feature = "typecheck")))]
impl FileImports {
    /// Without `pragma-options` there is nothing that could read a module's
    /// `{-# OPTIONS #-}`, and without `typecheck` there is no certificate to
    /// revoke.  Either way every import is refused, which is the same answer
    /// this build gave before any of this existed.
    fn front_end(
        &self,
        _path: &Path,
        _library: &[agda_driver::interaction::library::base::OptionsPragma],
        _m: &agda_syntax::concrete::Module,
        _attrs: &[agda_syntax::concrete::attribute::Attr],
    ) -> FrontEnd {
        FrontEnd::refused(
            "this build has no pragma-options/typecheck feature, so nothing \
             could read the imported module's OPTIONS pragma"
                .to_owned(),
        )
    }
}

// # The vacuity theorem that used to live here, and what replaced it
//
// Until 2026-09-12 this module carried `unhonoured_is_vacuous`: a per-flag,
// per-module *proof of emptiness*, which let an imported module through when
// the flag it asked for had nothing in that module to act on.  It had exactly
// one theorem, for `--cubical-compatible`, and the theorem was that
// `cubicalCompatibleOption`'s eight readers in `agda` 2.9.0 all sit inside
// `checkDataDef`, `checkRecDef`, `checkLeftHandSide` or `checkCoverage`, so a
// module with no `data`, no `record` and no left-hand side reaches none of
// them.  `Agda.Primitive` -- `infixl`, seven `BUILTIN`s and four `postulate`s
// -- is exactly such a module, and since `importPrimitives` probes for it on
// every file, without the theorem the whole corpus refused.
//
// It is gone because the flag is gone from the gate: `crate::options` records
// `--cubical-compatible` as `Effect::Honoured`, with a reader or a named
// refusal for each of the eight sites (see the entry there, which lists them
// and the direction of each).  A theorem of emptiness is only worth having
// while the obligation is unmet; once it is met, `Agda.Primitive` gets through
// for the same reason `Agda.Builtin.Bool` does, and one rule covers both.
//
// What did **not** change is the shape of the default.  An unhonoured flag in
// an imported module is a refusal, full stop -- `FileImports::front_end` takes
// `fo.unhonoured.first()` with no predicate, so there is no per-flag escape
// hatch left for a future flag to be waved through by.  The deleted walk is in
// this file's history if a second such theorem is ever wanted; it should not be
// resurrected without a measurement of what it buys.

/// `Agda.Interaction.Imports.getOptionsCompatibilityWarnings` (`:941`), the
/// **dispatch** that decides whether [`options_compatible`] runs at all.
///
/// ```haskell
/// viewTC eImplPrimitiveImporting >>= \case
///   True  -> pure Nothing                       -- implicit primitive import
///   False -> case isBuiltin of
///     Just IsAgdaPrimitive        -> pure Nothing
///     Just IsAgdaPrimitiveCubical -> case _optCubical currentOptions of
///       Nothing -> warning $ CoInfectiveImport …"imports the cubical
///                  primitive module but does not enable --cubical"…
///       Just _  -> pure Nothing
///     _ -> ifM (checkOptionsCompatible currentOptions iOptionsUsed m') …
/// ```
///
/// Upstream's own comment on the call site is "Check that imported options are
/// compatible with current ones (issue #2487), **but give primitive modules a
/// pass**".
///
/// # Why this is not a leniency of the port's own
///
/// Skipping a coinfectivity check is by construction an *acceptance*, so it is
/// the shape this project refuses to invent.  It is not invented: it is one
/// `case` in `getOptionsCompatibilityWarnings` and the reason it has to exist
/// is structural.  `Agda.Primitive` is the module that *defines* `Level`,
/// `lzero` and `lsuc`, it carries no `{-# OPTIONS #-}` header of its own, and
/// `importPrimitives` loads it into **every** file — so without the pass, any
/// file with a coinfective flag would be incompatible with the one import it
/// cannot avoid.  `Agda.Builtin.Bool`, whose header is
/// `--cubical-compatible --safe --no-universe-polymorphism --no-sized-types
/// --no-guardedness --no-irrelevance --level-universe`, is exactly that file:
/// four of those seven are coinfective, and `agda` 2.9.0 accepts it.
///
/// # The `eImplPrimitiveImporting` arm
///
/// The first arm skips the check for the *implicit* load,
/// `importPrimitiveModules`, which loads both `primitiveModules` in **every**
/// run, `--cubical` or not.  It is `FileImports::implicit_primitive_importing`,
/// read by the caller in `front_end`; and because that implicit load is now
/// always the *first* load of `Agda.Primitive.Cubical`, the third arm is
/// re-asked per explicit edge by `FileImports::import_edge_compatible`.
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
fn options_compatible_or_primitive(
    path: &Path,
    current: &agda_driver::interaction::options::PragmaOptions,
    imported: &agda_driver::interaction::options::PragmaOptions,
    infective: bool,
) -> Result<(), String> {
    use crate::pipeline::PrimitiveModule as PM;

    match crate::pipeline::primitive_module_kind(path) {
        Some(PM::IsAgdaPrimitive) => Ok(()),
        Some(PM::IsAgdaPrimitiveCubical) => {
            if current.opt_cubical().is_some() {
                Ok(())
            } else {
                Err("it is the cubical primitive module and this module does \
                     not enable a --cubical[={full,erased,no-glue}] option"
                    .to_owned())
            }
        }
        None => options_compatible(current, imported, infective),
    }
}

/// `Agda.Interaction.Imports.checkOptionsCompatible`, over
/// `Agda.Interaction.Options.Base.infectiveCoinfectiveOptions`.
///
/// Upstream this raises `InfectiveImport` / `CoInfectiveImport`, both of which
/// are in `errorWarnings`, so an incompatible import is a hard rejection
/// there.  Here it is a refusal — exit 86 rather than exit 42 — for the reason
/// every other refusal in this module is one: the message is not rendered
/// against a golden, and a refusal rejects the importer just the same.
///
/// # What each kind means
///
/// * **coinfective**: if the *importing* module has it, every imported module
///   must.  `--safe` is the archetype: a safe module may not be built out of
///   unsafe ones.
/// * **infective**: if an *imported* module has it, the importing module must.
///   `--rewriting` is the archetype: a rewrite rule from an import is live in
///   the importer whether it asked for one or not.
///
/// Both reduce to `Bool`'s own order, exactly as upstream writes them:
/// coinfective is `current <= imported`, infective is `imported <= current`.
///
/// # Two rows that are not either
///
/// `--cubical=compatible` and `--cubical=no-glue` carry their own `icOptionOK`
/// upstream, and both are transcribed rather than approximated.
///
/// `infective_rows: false` asks only the rows whose `icOptionKind` is
/// `Coinfective`, for an edge whose `InfectiveImport` warnings upstream
/// drops (`BuildLibrary.hs:postCheckModule`).
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
pub(crate) fn options_compatible(
    current: &agda_driver::interaction::options::PragmaOptions,
    imported: &agda_driver::interaction::options::PragmaOptions,
    infective_rows: bool,
) -> Result<(), String> {
    use agda_driver::interaction::options::{Cubical, PragmaOptions as P};

    /// `icOptionOK` for a plain coinfective option.
    fn coinfective(f: fn(&P) -> bool) -> impl Fn(&P, &P) -> bool {
        move |current, imported| !f(current) || f(imported)
    }
    /// `icOptionOK` for a plain infective option.
    fn infective(f: fn(&P) -> bool) -> impl Fn(&P, &P) -> bool {
        move |current, imported| !f(imported) || f(current)
    }

    // One closure per row rather than a table of function pointers: the two
    // special rows do not fit the shape, and a `Vec<Box<dyn Fn>>` to hold them
    // all would allocate 24 times per import for a fold that is 24 `&&`s.
    macro_rules! row {
        ($ok:expr, $what:expr) => {
            if !$ok(current, imported) {
                return Err(format!(
                    "its options are incompatible with this module's: {}",
                    $what
                ));
            }
        };
    }

    // `coinfectiveOption`: the imported module must have it if we do.
    row!(coinfective(P::opt_safe), "--safe is not used by the import");
    row!(
        coinfective(P::opt_without_k),
        "--without-K is not used by the import"
    );
    // `cubicalCompatible`, verbatim: one must use `--cubical=compatible` in
    // the imported module if it is used in the current one, except if the
    // current module also uses `--with-K` and not `--safe`, and the imported
    // module uses `--with-K`.
    row!(
        |c: &P, i: &P| {
            !c.opt_cubical_compatible()
                || i.opt_cubical_compatible()
                || (!i.opt_without_k() && !c.opt_without_k() && !c.opt_safe())
        },
        "--cubical=compatible is not used by the import"
    );
    row!(
        coinfective(|o: &P| !o.opt_universe_polymorphism()),
        "--no-universe-polymorphism is not used by the import"
    );
    row!(
        coinfective(|o: &P| !o.opt_cumulativity()),
        "--no-cumulativity is not used by the import"
    );
    row!(
        coinfective(P::opt_level_universe),
        "--level-universe is not used by the import"
    );
    // Every row below is `Infective` upstream (`cubicalWithoutGlue` too),
    // except the `CubicalNotErasure` one, which is this port's own and is
    // kept: it is stricter than upstream.
    if !infective_rows {
        row!(
            |c: &P, i: &P| !matches!(
                (c.opt_cubical(), i.opt_cubical()),
                (Some(Cubical::CErased), Some(Cubical::CFull))
            ),
            "this module is --erased-cubical and the import is --cubical \
             (Monad/Signature.hs checkErasureFixQuantity / CubicalNotErasure)"
        );
        return Ok(());
    }
    // `infectiveOption`: we must have it if the imported module does.
    row!(
        infective(|o: &P| o.opt_cubical().is_some()),
        "the import uses --cubical and this module does not"
    );
    // `cubicalWithoutGlue`: if this module uses cubical without glue, the
    // imported modules cannot use glue.
    row!(
        |c: &P, i: &P| !matches!(
            (c.opt_cubical(), i.opt_cubical()),
            (Some(Cubical::CWithoutGlue), Some(Cubical::CFull))
                | (Some(Cubical::CWithoutGlue), Some(Cubical::CErased))
        ),
        "this module is --cubical=no-glue and the import might contain glue"
    );
    // Not an `icOptionOK` row: `defaultGetConstInfo`'s
    // `checkErasureFixQuantity` (`Monad/Signature.hs:1188`).  A name whose
    // `defLanguage` is `Cubical CFull` used from a `Cubical CErased` module is
    // `CubicalNotErasure` unless `--erasure` is on, and then it is used at
    // quantity 0.  This port has no `defLanguage`, so it refuses the *import*
    // -- stricter than upstream, which only objects to a use -- whatever
    // `--erasure` says.  `test/Fail/Erased-cubical-Import-without---erasure`
    // is the program this keeps out: it reached exit 0 once higher inductive
    // types could be defined in the imported `--cubical` module.
    row!(
        |c: &P, i: &P| !matches!(
            (c.opt_cubical(), i.opt_cubical()),
            (Some(Cubical::CErased), Some(Cubical::CFull))
        ),
        "this module is --erased-cubical and the import is --cubical \
         (Monad/Signature.hs checkErasureFixQuantity / CubicalNotErasure)"
    );
    row!(infective(P::opt_guarded), "the import uses --guarded");
    row!(infective(P::opt_irrelevance), "the import uses --irrelevance");
    row!(infective(P::opt_prop), "the import uses --prop");
    row!(infective(P::opt_two_level), "the import uses --two-level");
    row!(infective(P::opt_rewriting), "the import uses --rewriting");
    row!(
        infective(P::opt_local_rewriting),
        "the import uses --local-rewriting"
    );
    row!(
        infective(P::opt_sized_types),
        "the import uses --sized-types"
    );
    row!(
        infective(P::opt_guardedness),
        "the import uses --guardedness"
    );
    row!(infective(P::opt_flat_split), "the import uses --flat-split");
    row!(infective(P::opt_polarity), "the import uses --polarity");
    row!(infective(P::opt_cohesion), "the import uses --cohesion");
    row!(infective(P::opt_erasure), "the import uses --erasure");
    row!(
        infective(P::opt_erased_matches),
        "the import uses --erased-matches"
    );
    row!(infective(P::opt_funext), "the import uses --erased-funext");
    row!(infective(P::opt_propext), "the import uses --erased-propext");
    row!(infective(P::opt_quotients), "the import uses --erased-quotients");
    Ok(())
}

impl ImportResolver for FileImports {
    fn note_import_call(&mut self, call: Option<String>) {
        self.asked_under = call;
    }

    fn note_import_range(&mut self, r: agda_syntax::position::Range) {
        self.asked_range = r;
    }

    /// [`FileImports::resolve_import_go`], recording the edge in the
    /// importing module's [`Frame`]: `iImportedModules` is exactly the list of
    /// modules a module's scope check asked for.
    fn resolve_import(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        let r = self.resolve_import_go(x)?;
        // `getOptionsCompatibilityWarnings` runs once per *edge* upstream,
        // also when the imported interface is already decoded.  The
        // front-end check in `load_go` runs once per *module*, at its first
        // load.  So it is re-asked here for every edge; see
        // `import_edge_compatible`.
        let r = match r {
            Some(s) => match self.import_edge_compatible(x) {
                Ok(()) => Some(s),
                Err(why) => {
                    self.fail(x.to_string(), why);
                    None
                }
            },
            None => None,
        };
        if let Some(f) = self.frames.last_mut() {
            let key = x.to_string();
            if r.is_some() {
                if !f.deps.contains(&key) {
                    f.deps.push(key);
                }
            } else {
                f.failed = true;
            }
        }
        Ok(r)
    }
}

impl FileImports {
    /// Record that `key` could not be loaded, and why, with
    /// [`Self::failure_at`].
    fn fail(&mut self, key: String, why: String) {
        self.failures.push((key, why));
        self.failure_at.push(self.imported.len());
        self.failure_ranges.push(agda_syntax::position::Range::None);
        #[cfg(feature = "typecheck")]
        self.halt_library_chase();
    }

    fn resolve_import_go(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        let key = x.to_string();
        let call = self.asked_under.take();
        let range = std::mem::take(&mut self.asked_range);
        if let Some(e) = &self.chase_stopped {
            return Err(e.clone());
        }
        if let Some(hit) = self.cache.get(&key) {
            return Ok(hit.clone());
        }
        // A cycle: upstream this is a `CyclicModuleDependency` error.  We
        // break it by reporting the module as unfound, which makes the
        // *importer* fail with a name that is missing for a stated reason,
        // rather than recursing until the stack runs out.
        if self.loading.contains(&key) || key == self.root_module {
            self.fail(key.clone(), "cyclic import".to_owned());
            // `getInterface`'s cycle check raises at the importing statement.
            if let Some(r) = self.failure_ranges.last_mut() {
                *r = range;
            }
            return Ok(None);
        }
        if self.loading.len() >= MAX_DEPTH {
            self.fail(key.clone(), format!("import chain deeper than {MAX_DEPTH}"));
            return Ok(None);
        }

        let parts: Vec<String> = x.qname_parts().iter().map(ToString::to_string).collect();
        let candidates = self.locate_all(&parts);
        let found = match candidates.len() {
            0 => {
                self.fail(key.clone(), "no such file on the include path".to_owned());
                self.cache.insert(key.clone(), None);
                if let Some(e) = self.stop_at_file_not_found(&key, &parts, &range, call) {
                    return Err(e);
                }
                return Ok(None);
            }
            1 => candidates[0].clone(),
            // `findFile'`: more than one file for one module name is
            // `AmbiguousTopLevelModuleName`, not a tie to be broken.
            _ => {
                self.fail(key.clone(), AMBIGUOUS_MODULE.to_owned());
                self.cache.insert(key, None);
                return Ok(None);
            }
        };
        // Saved and restored: a load may resolve imports of its own (the
        // primitive modules) before it takes its call.
        let outer_call = std::mem::replace(&mut self.loading_call, call);
        let outer_range = std::mem::replace(&mut self.loading_range, range);
        let loaded = match self.load(x, &found) {
            Ok(s) => Some(s),
            // A reason `crate::pipeline::unloadable_imports` has an Agda error
            // name for is recorded **verbatim**, because that is what it
            // matches on; anything else keeps the file name in front of it,
            // which is what a reader of a parse or scope failure needs.
            Err(why)
                if why == MODULE_NAME_UNEXPECTED
                    || why == AMBIGUOUS_MODULE
                    || why == MODULE_DEFINED_IN_OTHER_FILE
                    || why == OVERLAPPING_PROJECTS =>
            {
                self.fail(key.clone(), why);
                None
            }
            Err(why) => {
                self.fail(key.clone(), format!("{}: {why}", found.display()));
                None
            }
        };
        self.loading_call = outer_call;
        self.loading_range = outer_range;
        if loaded.is_none() {
            if let Some(e) = self.chase_stops(&key) {
                self.cache.insert(key, None);
                return Err(e);
            }
        }
        self.cache.insert(key, loaded.clone());
        Ok(loaded)
    }

    /// Whether the load of `key` that just failed is where upstream's chase
    /// stops, with that module's own scope error: the first failure of the
    /// run, an [`ImportScopeError`], and every module loaded before it
    /// checked and certified ([`crate::typecheck::ConePrefix::Clean`]).
    /// `crate::pipeline::first_import_error` decides the same question
    /// again for the verdict, from the same records.
    ///
    /// Not for `--build-library` (each of its roots is a chase of its own)
    /// nor for a resolver that only probes or locates.
    #[cfg(feature = "typecheck")]
    fn chase_stops(&mut self, key: &str) -> Option<ScopeError> {
        if self.chase_stopped.is_some() {
            return self.chase_stopped.clone();
        }
        if self.library_root
            || self.probe_only
            || self.implicit_primitive_importing
            || self.failures.len() != 1
            || self.failures[0].0 != key
            || key == "Agda.Primitive"
        {
            return None;
        }
        let e = self.scope_errors.get(key)?;
        let inv = &self.certify.as_deref()?.inv;
        if !(e.imports_all_loaded
            || matches!(inv.agda.parallel_checking, crate::options::Parallelism::Sequential))
        {
            return None;
        }
        let k = *self.failure_at.first()?;
        if !matches!(self.cone.as_ref()?.prefix(k), crate::typecheck::ConePrefix::Clean) {
            return None;
        }
        self.chase_stopped = Some(e.error.clone());
        self.chase_stopped.clone()
    }

    /// Without the type checker nothing is checked in full, so the chase
    /// never knows it has met upstream's error.
    #[cfg(not(feature = "typecheck"))]
    fn chase_stops(&mut self, _key: &str) -> Option<ScopeError> {
        None
    }

    /// Whether the import of `key` that no root holds is where upstream's
    /// chase stops, with `FileNotFound`: `findFile` raises it from inside
    /// the importer's `scopeCheckImport`, so nothing after the import (a name
    /// it would have brought into scope, a later import) is reached.  When
    /// it is, the chase is stopped with [`ScopeError::FileNotFound`] and the
    /// error recorded in [`Self::not_found`].
    ///
    /// Only when upstream is known to raise exactly that, first:
    ///
    /// * it is the first failure of the run, every module loaded before it
    ///   checked and certified ([`crate::typecheck::ConePrefix::Clean`]), and
    ///   no front end on the chase refused (upstream may have stopped at a
    ///   module's own pragma first);
    /// * the chase is sequential: under `-j` `chaseModule` resolves a
    ///   module's imports before it scope-checks the module, so the error it
    ///   raises first is not decided by statement order (measured: a
    ///   `NotInScope` above a missing import is reported as `FileNotFound`
    ///   under `-j`, and as `NotInScope` without);
    /// * upstream's include directories ([`Self::upstream_include_dirs`])
    ///   hold no file for it either, and can be printed.
    ///
    /// Not for `--build-library`, a probe, the implicit primitive imports,
    /// or `Agda.Primitive`, whose absence the scope checker compensates.
    #[cfg(feature = "typecheck")]
    fn stop_at_file_not_found(
        &mut self,
        key: &str,
        parts: &[String],
        range: &agda_syntax::position::Range,
        call: Option<String>,
    ) -> Option<ScopeError> {
        if self.chase_stopped.is_some()
            || self.library_root
            || self.probe_only
            || self.implicit_primitive_importing
            || self.failures.len() != 1
            || self.failures[0].0 != key
            || key == "Agda.Primitive"
            || self.frames.iter().any(|f| f.refused)
            || matches!(range, agda_syntax::position::Range::None)
        {
            return None;
        }
        let inv = &self.certify.as_deref()?.inv;
        if !matches!(inv.agda.parallel_checking, crate::options::Parallelism::Sequential) {
            return None;
        }
        let dirs = self.upstream_include_dirs(inv)?;
        if !find_file_all(&dirs, parts).is_empty() {
            return None;
        }
        // An editor load checks its cone only after the scope check (see
        // `crate::pipeline::scope_check`), so nothing loaded so far has been
        // checked.  Upstream's chase checked each in full before it reached
        // this import: check them now, as a batch run would have.
        //
        // Only a clean prefix is used from such a check.  It ran over scopes
        // the editor load computed for its own later check, not over the
        // ones a batch chase answers from each import's image as it goes, so
        // an error it meets is not trusted to be upstream's: the check is
        // dropped and the load refuses as it did before.  (Measured: a cold
        // load of `~/gsa-ccl/test/Test/AxiomSets.agda` gets an unclean
        // prefix here, where the batch run and a warm editor load both find
        // it clean and report the `FileNotFound`.)
        let mut deferred = false;
        if self.cone.is_none() {
            if let Some(f) = self.deferred_cone.take() {
                self.cone = Some(f());
                self.advance_cone();
                deferred = true;
            }
        }
        let k = *self.failure_at.first()?;
        if !matches!(self.cone.as_ref()?.prefix(k), crate::typecheck::ConePrefix::Clean) {
            if deferred {
                self.cone = None;
            }
            return None;
        }
        let e = ScopeError::FileNotFound(range.clone(), file_not_found_body(key, &dirs).into());
        self.not_found = Some(NotFoundStop { error: e.clone(), call });
        self.chase_stopped = Some(e.clone());
        Some(e)
    }

    /// Without the type checker nothing is checked in full, so no failure
    /// is known to be the first error upstream meets.
    #[cfg(not(feature = "typecheck"))]
    fn stop_at_file_not_found(
        &mut self,
        _key: &str,
        _parts: &[String],
        _range: &agda_syntax::position::Range,
        _call: Option<String>,
    ) -> Option<ScopeError> {
        None
    }

    /// `getIncludeDirs` as upstream sets it (`setIncludeDirs incs root`,
    /// `TypeChecking/Monad/Options.hs:289`): the include paths, or `.`,
    /// each `mkAbsolute (root </> inc)`, then the primitive library, with
    /// exact duplicates removed (`nubOn id`).  `root` is the working
    /// directory for a batch run and `projectRoot file m` for an editor load
    /// (`cmd_load'`).
    ///
    /// `None` when the list this build would print is not upstream's: an
    /// include directory that is itself a primitive library, which upstream
    /// pairs with its own and then finds every `Agda.*` module twice, where
    /// this build takes it in place of the shipped one
    /// ([`default_primitive_lib_dir`]).
    #[cfg(feature = "typecheck")]
    fn upstream_include_dirs(&self, inv: &crate::options::Invocation) -> Option<Vec<PathBuf>> {
        let cwd = std::env::current_dir().ok()?;
        let root = if inv.ragda.interaction_load {
            let mut r = self.input.clone();
            for _ in 0..self.root_module.split('.').count() {
                if !r.pop() {
                    return None;
                }
            }
            r
        } else {
            cwd.clone()
        };
        let incs: Vec<PathBuf> = if inv.agda.include_paths.is_empty() {
            vec![PathBuf::from(".")]
        } else {
            inv.agda.include_paths.clone()
        };
        let mut dirs: Vec<PathBuf> = incs.iter().map(|p| normalise_dir(&root.join(p))).collect();
        let prim = default_primitive_lib_dir(&dirs)?;
        dirs.push(normalise_dir(&cwd.join(prim)));
        let mut seen = std::collections::HashSet::new();
        dirs.retain(|d| seen.insert(d.clone()));
        Some(dirs)
    }
}

/// What `Agda.Interaction.FindFile.checkModuleName` (`FindFile.hs:227`) can
/// raise, one variant per `TypeError` constructor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ModuleNameMismatch {
    /// `NotFound` with no expected name: `ModuleNameDoesntMatchFileName`.
    /// Carries upstream's `dirs`, for the message.
    DoesntMatchFileName(Vec<PathBuf>),
    /// `NotFound` with an expected name (an import): `ModuleNameUnexpected`.
    Unexpected,
    /// `Ambiguous files`: `AmbiguousTopLevelModuleName`.
    Ambiguous(Vec<PathBuf>),
    /// Found, but not this file: `ModuleDefinedInOtherFile`, with the file
    /// the include path says the module lives in.
    DefinedInOtherFile(PathBuf),
    /// Found, and this file, but not under the expected name:
    /// `OverlappingProjects` (`FindFile.hs:249`).
    OverlappingProjects,
}

/// `findFile''`'s search (`FindFile.hs:181`), without the cache: every
/// existing `dir/A/B.ext` for every include directory and every Agda
/// extension, in that order, with duplicates removed.
///
/// **Every** directory, unlike [`FileImports::locate_all`]: a name that
/// exists under two include directories is `AmbiguousTopLevelModuleName`
/// upstream, and a search that stopped at the first would accept it.
///
/// Duplicates are judged as upstream's `absolute` normalises — the
/// directory canonicalised, the file name kept — so `-i a -i a/` or a
/// symlinked include directory does not manufacture an ambiguity.
#[must_use]
pub fn find_file_all(dirs: &[PathBuf], parts: &[String]) -> Vec<PathBuf> {
    let mut found: Vec<PathBuf> = Vec::new();
    let mut keys: Vec<PathBuf> = Vec::new();
    for dir in dirs {
        let mut stem = dir.clone();
        for p in parts {
            stem.push(p);
        }
        for ext in crate::pipeline::SUPPORTED_EXTENSIONS {
            let f = PathBuf::from(format!("{}{ext}", stem.display()));
            if !f.is_file() {
                continue;
            }
            let key = match (f.parent().and_then(|d| d.canonicalize().ok()), f.file_name()) {
                (Some(d), Some(n)) => d.join(n),
                _ => f.clone(),
            };
            if !keys.contains(&key) {
                keys.push(key);
                found.push(f);
            }
        }
    }
    found
}

/// `checkModuleName name src mexpected` (`FindFile.hs:227-251`):
///
/// ```haskell
/// checkModuleName name src0 mexpected = do
///   file <- srcFilePath src0
///   findFile' name >>= \case
///     Left (NotFound dirs) -> typeError $ case mexpected of
///         Nothing -> ModuleNameDoesntMatchFileName name dirs
///         Just expected -> ModuleNameUnexpected (…) expected
///     Left (Ambiguous files) -> typeError $ AmbiguousTopLevelModuleName name files
///     Right src -> do
///       file' <- srcFilePath src
///       unlessM (liftIO $ sameFile file file') $
///         typeError $ ModuleDefinedInOtherFile name file file'
///   forM_ mexpected \ expected ->
///     unless (name == expected) $ typeError $ OverlappingProjects file name expected
/// ```
///
/// `name` is the module's name parts — the declared header, or for a
/// headerless file `rootNameModule file` alone — and `dirs` is
/// `getIncludeDirs`.  `expected` is `Just` the import's name for an import
/// and `Nothing` for the file on the command line.
pub fn check_module_name(
    dirs: &[PathBuf],
    name: &[String],
    file: &Path,
    expected: Option<&[String]>,
) -> Result<(), ModuleNameMismatch> {
    let mut found = find_file_all(dirs, name);
    // Upstream's `getIncludeDirs` always ends in the primitive library
    // (`setIncludeDirs`, `Options.hs:303`).  When an include directory holds
    // `Agda/Primitive.agda` it *is* that library here and the search above
    // already covered it.  Otherwise its contents are still known — they are
    // `builtinModules` (`Library.hs`), every file under `lib/prim` (a
    // superset of the installed 2.9.0 tree, so the error is in the safe
    // direction) — so a name among them has one more candidate than the
    // search saw: this file, if it is itself a `lib/prim` copy (the same path
    // rule as `crate::pipeline::builtin_module_with_safe_postulates`), and
    // otherwise a file elsewhere, which makes the answer `Ambiguous` or
    // `ModuleDefinedInOtherFile` exactly as it is upstream.
    if name.first().is_some_and(|h| h == "Agda")
        && !dirs.iter().any(|d| d.join("Agda").join("Primitive.agda").is_file())
    {
        let mut rel = PathBuf::new();
        for p in name {
            rel.push(p);
        }
        let rel = PathBuf::from(format!("{}.agda", rel.display()));
        if agda_driver::interaction::library::builtin_modules().contains(&rel) {
            let suffix = format!("lib/prim/{}", rel.display());
            if file.to_string_lossy().ends_with(&suffix) {
                if !found.iter().any(|f| same_file(f, file)) {
                    found.push(file.to_path_buf());
                }
            } else {
                found.push(PathBuf::from("<the primitive library>").join(&rel));
            }
        }
    }
    let found = found;
    match found.as_slice() {
        [] => {
            return Err(match expected {
                None => ModuleNameMismatch::DoesntMatchFileName(dirs.to_vec()),
                Some(_) => ModuleNameMismatch::Unexpected,
            })
        }
        [one] => {
            if !same_file(one, file) {
                return Err(ModuleNameMismatch::DefinedInOtherFile(one.clone()));
            }
        }
        many => return Err(ModuleNameMismatch::Ambiguous(many.to_vec())),
    }
    match expected {
        Some(e) if e != name => Err(ModuleNameMismatch::OverlappingProjects),
        _ => Ok(()),
    }
}

/// `sameFile`: both sides canonicalised; a path that cannot be is not the
/// same file as anything.
fn same_file(a: &Path, b: &Path) -> bool {
    match (a.canonicalize(), b.canonicalize()) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    }
}

impl FileImports {
    /// `getIncludeDirs`, for [`check_module_name`].
    #[must_use]
    pub fn include_dirs(&self) -> &[PathBuf] {
        &self.include_dirs
    }
}

/* -------------------------------------------------------------------------- */
/* Interfaces of imported modules                                             */
/* -------------------------------------------------------------------------- */

/// A dotted module name as the concrete name an `import` would spell, or
/// `None` if it does not print back to itself.
pub(crate) fn cqname_from_dotted(dotted: &str) -> Option<CQName> {
    use agda_syntax::concrete::name::simple_name;
    let mut parts = dotted.split('.').rev();
    let mut q = CQName::QName(simple_name(parts.next()?));
    for p in parts {
        q = CQName::Qual(simple_name(p), std::sync::Arc::new(q));
    }
    (q.to_string() == dotted).then_some(q)
}

/// Whether two scopes are the same value, not merely equal under
/// `AbstractName`'s name-only `PartialEq`.
///
/// Pointer equality of the persistent maps first: a module's `Scope` reaches
/// an importer by clone, and an `im` clone shares its root, so an untouched
/// one is found equal in a few comparisons.  Anything else is compared on its
/// whole `Debug` rendering, which sees every field.
fn same_scope(a: &agda_syntax::scope::base::Scope, b: &agda_syntax::scope::base::Scope) -> bool {
    let shallow = a.name == b.name
        && a.parents == b.parents
        && a.datatype_module == b.datatype_module
        && (a.imports.ptr_eq(&b.imports) || a.imports.is_empty() && b.imports.is_empty())
        && a.name_spaces.iter().zip(b.name_spaces.iter()).all(|(x, y)| {
            // `restrictPrivate` makes a fresh empty private name space, so
            // two empty maps count as shared.
            (x.names.ptr_eq(&y.names) || x.names.is_empty() && y.names.is_empty())
                && (x.name_parts.ptr_eq(&y.name_parts) || x.name_parts.is_empty() && y.name_parts.is_empty())
                && (x.modules.ptr_eq(&y.modules) || x.modules.is_empty() && y.modules.is_empty())
                && (x.in_scope.ptr_eq(&y.in_scope) || x.in_scope.is_empty() && y.in_scope.is_empty())
        });
    shallow || format!("{a:?}") == format!("{b:?}")
}

#[cfg(all(feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
impl FileImports {
    /// Whether this run may *read* an imported module's interface.
    ///
    /// Stricter than upstream's `loadInterfaceFile` in one place, on purpose:
    /// `loadInterfaceFile` (`Imports.hs:1030-1035`, 2.9.0):
    ///
    /// ```haskell
    /// whenM ignoreAllInterfaces $
    ///   throwError "we're ignoring all interface files"
    /// whenM ignoreInterfaces $
    ///   whenNothingM (isBuiltinModule fi) $
    ///     throwError "we're ignoring non-builtin interface files"
    /// ```
    ///
    /// so under `--ignore-interfaces` a module of the primitive library
    /// (`isBuiltinModule`, `crate::pipeline::is_builtin_module_path`) is
    /// still answered out of its image, and only `--ignore-all-interfaces`
    /// re-checks it.  [`crate::iface::Policy::reads_module`] is that rule.
    ///
    /// This used to refuse every import's interface under
    /// `--ignore-interfaces`, on the grounds that a sweep's answer must not
    /// depend on a cache.  It still does not, in the way that mattered: an
    /// image is believed only after every staleness check (source hash, the
    /// option fingerprint, which covers the binary itself, the deps' image
    /// ids, the certificate and every section checksum), so a primitive
    /// module read from one is the module a re-check would produce.  The
    /// warm/cold parity suites are what keep that true.
    ///
    /// An interaction load reads them as a batch run does (it used to read
    /// none), and on top of this answers a module its session has already
    /// decoded whatever the flags say: see [`Self::from_interface`].
    ///
    /// Neither reads nor writes in a run that did not preload
    /// `primitiveModules` ([`Self::import_primitive_modules`]): what a module's
    /// check defines depends on whether the cubical builtins were bound.
    /// A `--no-load-primitives` run preloads nothing on purpose and does use
    /// images, but only of modules that are themselves `--no-load-primitives`
    /// ([`Self::image_mode_matches`]).
    fn reads_interface_of(&self, path: &Path, own: &crate::pipeline::TcOptions) -> bool {
        self.image_mode_matches(own)
            && self.certify.as_deref().is_some_and(|c| {
                crate::iface::Policy::read(&c.inv).reads_module(path)
            })
    }

    /// Whether an image of a module whose own options are `own` belongs to
    /// this run's mode.
    ///
    /// What a module's check defines depends on the builtins bound in the
    /// session when it is checked (`stImportedBuiltins`, see
    /// [`Self::import_primitive_modules`]), and that differs between a run
    /// that preloaded `primitiveModules` and one under `--no-load-primitives`
    /// (1lab binds its own interval, sorts and `Level`).  So the two modes
    /// never share an image: a preloading run uses only images of modules
    /// whose own `optLoadPrimitives` is on, a `--no-load-primitives` run only
    /// those of modules where it is off.  A module's own options are in the
    /// image's fingerprint, so this is what puts the run's mode there too.
    fn image_mode_matches(&self, own: &crate::pipeline::TcOptions) -> bool {
        let own_loads = own.load_primitives;
        if self.run_loads_primitives {
            (self.primitives_preloaded || self.implicit_primitive_importing) && own_loads
        } else {
            !own_loads
        }
    }

    /// Whether this run may write the image of the imported module at
    /// `path`: [`Self::writes_interfaces`], or — for a module of the
    /// primitive library — [`crate::iface::Policy::writes_builtin`], which
    /// stands in for the images an `agda` installation ships pre-built.
    fn writes_interface_of(&self, path: &Path, own: &crate::pipeline::TcOptions) -> bool {
        self.image_mode_matches(own)
            && (self.writes_interfaces()
                || ((self.primitives_preloaded || self.implicit_primitive_importing)
                    && crate::pipeline::is_builtin_module_path(path)
                    && self.certify.as_deref().is_some_and(|c| {
                        crate::iface::Policy::read(&c.inv).writes_builtin()
                    })))
    }

    /// Whether this run may write *some* image of the cone: the pipeline
    /// passes the writer only then.
    pub fn may_write_any_interface(&self) -> bool {
        self.writes_interfaces()
            || (self.primitives_preloaded
                && self.certify.as_deref().is_some_and(|c| {
                    crate::iface::Policy::read(&c.inv).writes_builtin()
                }))
    }

    /// Whether this run may *write* an imported module's interface.
    pub fn writes_interfaces(&self) -> bool {
        (self.primitives_preloaded
            || self.implicit_primitive_importing
            || !self.run_loads_primitives)
            && self.certify.as_deref().is_some_and(|c| {
                let policy = crate::iface::Policy::read(&c.inv);
                policy.writes() || policy.writes_decoded(&c.inv)
            })
    }

    /// The file on the command line's own [`Frame`]: its direct imports, and
    /// whether all of them loaded.
    pub fn root_frame(&self) -> (Vec<String>, bool) {
        self.frames
            .first()
            .map_or((Vec::new(), false), |f| (f.deps.clone(), !f.failed))
    }

    /// `iScope` for an interface of a module whose scope check produced
    /// `scope`, as `agda_tc::serialise::scope` encodes it, or `None` when this
    /// build cannot write it *exactly*.
    ///
    /// Exactly means: an importing run that rebuilds the module's
    /// `ImportedScope` from this payload and from its direct imports'
    /// `ImportedScope`s must get the record a scope check would have produced.
    /// The rebuild is "the imports' modules, in import order, then the
    /// payload's on top", so the payload holds every module of the final map
    /// that the imports' union does not already hold **as the same value**.
    /// That is more than the module's own: an `import M as N` or an
    /// `open … public` leaves the importer's copy of `M`'s scope with its
    /// private half dropped (`restrictPrivate`, as `scopeCheckImport` hands it
    /// over), and that copy, not `M`'s own, is what this module passes on.
    /// Every module the imports brought in must still be present.  Pattern
    /// synonyms are split the same way: the payload holds the module's own
    /// (`iPatternSyns`), and every synonym the imports' union holds must be
    /// in the final map unchanged.
    #[allow(clippy::too_many_arguments)]
    pub fn import_surface(
        &self,
        scope: &agda_syntax::scope::base::ScopeInfo,
        deps: &[String],
        own_pattern_syns: usize,
        pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns,
        user_warnings: &[(agda_syntax::abstract_syntax::name::QName, Box<str>)],
        import_warning: &Option<Box<str>>,
        untyped_builtins: &[(agda_syntax::builtin::BuiltinId, agda_syntax::abstract_syntax::name::QName)],
    ) -> Option<Vec<u8>> {
        use std::collections::BTreeMap;
        let mut inherited: BTreeMap<&a::name::ModuleName, &agda_syntax::scope::base::Scope> =
            BTreeMap::new();
        let mut inherited_syns: BTreeMap<
            &a::name::QName,
            &agda_syntax::abstract_syntax::PatternSynDefn,
        > = BTreeMap::new();
        for d in deps {
            let s = self.cache.get(d)?.as_ref()?;
            for (m, sc) in &s.modules {
                inherited.insert(m, sc);
            }
            inherited_syns.extend(s.pattern_syns.iter());
        }
        // `iPatternSyns`: this module's own synonyms, the ones the imports'
        // union does not already hold (`getPatternSyns` rather than
        // `getAllPatternSyns`, `Imports.hs:1659`).  The reader rebuilds the
        // whole map as "the imports' union, then these", so that union must
        // be a sub-map of the final one, value for value, and the remainder
        // must be exactly what this module's own scope check defined.
        if inherited_syns
            .iter()
            .any(|(q, d)| pattern_syns.get(*q) != Some(*d))
        {
            return None;
        }
        let own_syns: Vec<_> = pattern_syns
            .iter()
            .filter(|(q, _)| !inherited_syns.contains_key(q))
            .map(|(q, d)| (q.clone(), d.clone()))
            .collect();
        if own_syns.len() != own_pattern_syns {
            return None;
        }
        let mut own = Vec::new();
        for (m, s) in scope.modules.iter().filter(|(m, _)| !m.is_null()) {
            // What an importer receives is `restrictPrivate`d, as the cold
            // path above hands it over; see there.
            let s = s.clone().restrict_private();
            match inherited.get(m) {
                Some(i) if same_scope(&s, i) => {}
                _ => own.push((m.clone(), s)),
            }
        }
        if inherited.keys().any(|m| !scope.modules.contains_key(*m)) {
            return None;
        }
        agda_tc::serialise::scope::encode(&agda_tc::serialise::scope::ScopePayload {
            name: scope.current.clone(),
            modules: own,
            user_warnings: user_warnings.to_vec(),
            import_warning: import_warning.clone(),
            untyped_builtins: untyped_builtins.to_vec(),
            pattern_syns: own_syns,
        })
        .ok()
    }

    /// `getStoredInterface` + `loadDecodedModule` for an imported module: the
    /// `ImportedScope` its interface describes, or `None` to scope-check it.
    ///
    /// Every condition, in the order they are tried; each can only say "no":
    ///
    /// 1. this run reads interfaces ([`Self::reads_interfaces`]);
    /// 2. the image's source hash is the text just read (`checkSourceHashET`,
    ///    first off the 16-byte probe, then off the unverified header);
    /// 3. its option fingerprint is `crate::iface::fingerprint` of the command
    ///    line and **this module's own** options, as the front end just read
    ///    them (`recheckBecausePragmaOptionsChanged`);
    /// 4. it is importable (`Provenance::deps` is `Some`);
    /// 5. every direct import it records loads in this run **from the very
    ///    image recorded for it** -- loaded right here, as this module's own
    ///    imports, so the check is transitive by induction (`moduleHash impName`
    ///    against `iImportedModules`);
    /// 6. every section checksum, and a **certificate** in the verified
    ///    `OPTIONS` section: an image written for a module whose own cone held
    ///    a refusal has none, because nothing certified it (see
    ///    `crate::typecheck::check_cone_keeping_state`);
    /// 7. the verified header agrees with the probe on all of the above, and
    ///    the `SCOPE` section decodes and names this module.
    #[allow(clippy::too_many_arguments)]
    fn from_interface(
        &mut self,
        x: &CQName,
        path: &Path,
        abs: &agda_utils::AbsolutePath,
        text_hash: u64,
        source_hash: u64,
        front: &FrontEnd,
    ) -> Option<ImportedScope> {
        let stmts = std::mem::take(&mut self.attempt_imports);
        use agda_tc::serialise as ser;
        // `getStoredInterface` (Imports.hs:1069): "If it's cached
        // ignoreInterfaces has no effect; to avoid typechecking a file more
        // than once."  A module this session already checked or loaded
        // (`store_decoded_module`) is answered from its image whatever the
        // interface flags say, after every staleness check below.  Upstream
        // keeps the decoded interface in memory (`stDecodedModules`) and
        // compares its `iFullHash` with the interface file's hash.  Here the
        // image is either one the session keeps in memory, encoded
        // (`crate::iface::session_image`: the flags forbade writing it), or
        // the file the session wrote or read, and then the file must still
        // be that image.
        let decoded_only = !self.reads_interface_of(abs.as_path(), &front.options);
        if decoded_only
            && !(self.image_mode_matches(&front.options)
                && self.certify.as_deref().is_some_and(|c| c.inv.ragda.interaction_load))
        {
            return None;
        }
        let ctx = self.certify.as_deref()?;
        let want_fp = crate::iface::fingerprint(&ctx.inv, &front.options);
        // Keyed by the same `AbsolutePath` the writer keys it by
        // (`Imported::path`), not by the root-relative `path` the search
        // found, which may spell the same file differently.
        let ifile = crate::iface::import_path_for(abs.as_path(), want_fp);
        let _ = path;
        let say = |inv: &crate::options::Invocation, why: &str| {
            crate::trace(inv, &format!("import.iface: {x}: {why}"));
        };
        let decoded = decoded_module(&ifile);
        // A kept image answers whatever this load's flags are: an earlier
        // load of the session ran under the ignore flags and kept it, and
        // upstream's `getDecodedModule` comes before any look at the disk
        // (Imports.hs:1066; `test/interaction/Issue2447`, a load with
        // `["--ignore-interfaces"]` then one with `[]`).
        // One whose source has changed since is passed over, for the disk.
        let kept = crate::iface::session_image(&ifile).filter(|k| {
            ser::prefix::probe_hashes(k).is_some_and(|(sh, _)| sh == text_hash)
        });
        if decoded_only && decoded.is_none() && kept.is_none() {
            return None;
        }
        let bytes = if let Some(kept) = kept {
            // 2, of the image the session holds.
            match ser::prefix::probe_hashes(&kept) {
                Some((sh, _)) if sh == text_hash => {}
                _ => {
                    say(&ctx.inv, "the source has changed");
                    return None;
                }
            }
            kept.as_ref().clone()
        } else {
            // 2, cheaply.
            match agda_driver::interaction::imports::probe(&ifile) {
                Ok(Some((sh, _))) if sh == text_hash => {}
                Ok(Some(_)) => {
                    say(&ctx.inv, "the source has changed");
                    return None;
                }
                _ => {
                    say(&ctx.inv, &format!("no interface at {}", ifile.display()));
                    return None;
                }
            }
            let bytes = std::fs::read(&ifile).ok()?;
            if decoded_only && ser::image_id(&bytes).ok() != decoded {
                say(&ctx.inv, "the interface on disk is not the one this session decoded");
                return None;
            }
            bytes
        };
        // `loadInterfaceFile`: the interface is read and its source hash
        // matches, so its warnings are reported now, before anything else
        // about it is checked -- unless the session holds the module decoded
        // (`getDecodedModule`), which reports nothing.  An interface whose
        // report does not read is `readInterface`'s failure, which reports
        // nothing either, and is not used below.
        // Nor for an image a `-j` worker of this load wrote and reported
        // (`crate::chase::report_of`): upstream the main module finds that
        // module in the workers' `DecodedModules` (`loadDecodedModule`).
        #[cfg(all(feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
        let reported_by_worker = ser::image_id(&bytes).ok().is_some_and(|id| crate::chase::report_of(id).is_some());
        #[cfg(not(all(feature = "typecheck", feature = "warnings", feature = "pragma-options")))]
        let reported_by_worker = false;
        if ctx.inv.ragda.interaction_load
            && !self.probe_only
            && !reported_by_worker
            && !decoded_source(abs.as_path(), text_hash)
        {
            let report = match ser::verified_report_section(&bytes) {
                Ok(None) => Some(Vec::new()),
                Ok(Some(body)) => crate::warnings::decode_report(body),
                Err(_) => None,
            };
            if let Some(report) = report {
                note_report_event(ReportEvent::Read { name: x.to_string(), report });
            }
        }
        let probe = ser::read_probe(&bytes).ok()?;
        if probe.header.source_hash != text_hash {
            return None;
        }
        // 3.
        if probe.options_hash != want_fp {
            say(&ctx.inv, "the options, the dialect or the binary have changed");
            return None;
        }
        // 4.
        let Some(deps) = probe.deps.clone() else {
            say(&ctx.inv, "the interface is not importable");
            return None;
        };
        let inv_for_trace = ctx.inv.clone();
        // 5.  Each import is loaded *as this module's import*, exactly as its
        // scope check would have asked for it.
        for (d, _) in &deps {
            let q = cqname_from_dotted(d)?;
            // Asked under the importing statement, as its scope check would.
            let stmt = stmts.iter().find(|(n, _)| n == d).map(|(_, s)| s);
            let call = stmt.map(crate::chase::call_text);
            self.note_import_call(call);
            self.note_import_range(stmt.map_or(agda_syntax::position::Range::None, |s| {
                agda_syntax::position::HasRange::range(s)
            }));
            if !matches!(self.resolve_import(&q), Ok(Some(_))) {
                say(&inv_for_trace, &format!("its import {d} did not load"));
                return None;
            }
        }
        for (d, id) in &deps {
            if self.iface_ids.get(d) != Some(id) {
                say(
                    &inv_for_trace,
                    &format!("its import {d} was not loaded from the image it was checked against"),
                );
                return None;
            }
        }
        // 6.
        let image_id = ser::image_id(&bytes).ok()?;
        let image = ser::decode_module_lazy(bytes).ok()?;
        if image.certificate.is_none() {
            say(&inv_for_trace, "the interface records no certificate");
            return None;
        }
        // 7.
        if image.header.source_hash != text_hash
            || image.options_hash != want_fp
            || image.deps.as_ref() != Some(&deps)
            || image.module.to_string() != x.to_string()
        {
            say(&inv_for_trace, "the verified header disagrees with the probe");
            return None;
        }
        let payload = ser::scope::decode(image.scope_section().ok()??).ok()?;
        if payload.name.to_string() != x.to_string() {
            return None;
        }
        // `iWarnings`: what this module reported when it was checked.  An
        // image whose report does not read is not used, as for any section.
        let image_report = match image.report_section().ok()? {
            None => Vec::new(),
            Some(body) => crate::warnings::decode_report(body)?,
        };

        // `ImportedScope`, rebuilt: the imports' modules and pattern synonyms
        // as each import's scope check (or interface) delivered them, then this
        // module's own.  The same map a scope check of this module ends with;
        // see [`Self::import_surface`] for why that is exact.
        let mut modules: std::collections::BTreeMap<a::name::ModuleName, agda_syntax::scope::base::Scope> =
            std::collections::BTreeMap::new();
        let mut pattern_syns = agda_syntax::abstract_syntax::PatternSynDefns::new();
        for (d, _) in &deps {
            let s = self.cache.get(d)?.as_ref()?;
            for (m, sc) in &s.modules {
                modules.insert(m.clone(), sc.clone());
            }
            pattern_syns.extend(s.pattern_syns.iter().map(|(k, v)| (k.clone(), v.clone())));
        }
        for (m, sc) in payload.modules {
            modules.insert(m, sc);
        }
        // `addImportedThings … (iPatternSyns i)` (`Imports.hs:342`): this
        // module's own synonyms on top of its imports'.
        pattern_syns.extend(payload.pattern_syns);
        say(
            &inv_for_trace,
            &format!("loaded from {}", crate::iface::show(&ifile)),
        );
        self.iface_ids.insert(x.to_string(), image_id);
        // `storeDecodedModule mi`, for a module answered from its interface.
        if inv_for_trace.ragda.interaction_load {
            store_decoded_module(ifile.clone(), image_id);
            store_decoded_source(abs.as_path(), text_hash);
        }
        self.imported.push(Imported {
            name: x.to_string(),
            decls: Vec::new(),
            refusal: None,
            incompatibility: front.incompatibility.clone(),
            options: front.options.clone(),
            source_hash,
            path: Some(abs.clone()),
            text_hash,
            deps: deps.into_iter().map(|(d, _)| d).collect(),
            scope_payload: None,
            iface: Some(Box::new(FromInterface { image, image_id })),
            from_image: Some(image_id),
            module_name: payload.name.clone(),
            warned: false,
            scope_warnings: Vec::new(),
            imported_from: None,
            import_range: agda_syntax::position::Range::None,
            image_report,
            warning_options: front.warning_options.clone(),
            whole: None,
        });
        self.after_load(&pattern_syns);
        // `constructIScope`: `iScope = publicModules $ iInsideScope i`
        // (`Interaction/Imports.hs:1620`), over the inside scope just
        // rebuilt, as the cold path does over the scope check's.
        let modules = agda_syntax::scope::base::public_module_entries_of(&payload.name, |m| modules.get(m));
        Some(ImportedScope {
            name: payload.name,
            modules,
            user_warnings: payload.user_warnings,
            import_warning: payload.import_warning,
            pattern_syns,
            untyped_builtins: payload.untyped_builtins,
        })
    }
}

#[cfg(not(all(feature = "typecheck", feature = "warnings", feature = "pragma-options")))]
impl FileImports {
    pub fn writes_interfaces(&self) -> bool {
        false
    }
    fn writes_interface_of(&self, _path: &Path, _own: &crate::pipeline::TcOptions) -> bool {
        false
    }
    pub fn may_write_any_interface(&self) -> bool {
        false
    }
    pub fn root_frame(&self) -> (Vec<String>, bool) {
        (Vec::new(), false)
    }
    #[allow(clippy::too_many_arguments, clippy::unused_self)]
    pub fn import_surface(
        &self,
        _scope: &agda_syntax::scope::base::ScopeInfo,
        _deps: &[String],
        _own_pattern_syns: usize,
        _pattern_syns: &agda_syntax::abstract_syntax::PatternSynDefns,
        _user_warnings: &[(agda_syntax::abstract_syntax::name::QName, Box<str>)],
        _import_warning: &Option<Box<str>>,
        _untyped_builtins: &[(agda_syntax::builtin::BuiltinId, agda_syntax::abstract_syntax::name::QName)],
    ) -> Option<Vec<u8>> {
        None
    }
    #[allow(clippy::unused_self)]
    fn from_interface(
        &mut self,
        _x: &CQName,
        _path: &Path,
        _abs: &agda_utils::AbsolutePath,
        _text_hash: u64,
        _source_hash: u64,
        _front: &FrontEnd,
    ) -> Option<ImportedScope> {
        None
    }
}

/// `rootNameModule`: the directory `input` is rooted at, given that it
/// declares module `name`.
///
/// `test/Succeed/A/B.agda` declaring `module A.B` roots at `test/Succeed`;
/// declaring `module B` it roots at `test/Succeed/A`.  Returns `None` if the
/// path is too shallow for the name, which upstream treats as
/// `ModuleNameDoesntMatchFileName`.
fn module_root(input: &Path, name: &CQName) -> Option<PathBuf> {
    let qualifiers = name.qname_parts().len().checked_sub(1)?;
    let mut dir = input.parent()?.to_path_buf();
    for _ in 0..qualifiers {
        if !dir.pop() {
            return None;
        }
    }
    dir.canonicalize().ok().or(Some(dir))
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::concrete::name::simple_name;

    /// `mkAbsolute (root </> inc)`: measured, `agda -i ./imp/` and
    /// `-i $PWD//imp/./` print `…/imp`, and `-i imp/../imp` keeps the `..`.
    #[test]
    fn include_directories_are_normalised_as_upstream_prints_them() {
        assert_eq!(normalise_dir(Path::new("/w/./imp/")), PathBuf::from("/w/imp"));
        assert_eq!(normalise_dir(Path::new("/w//imp/.")), PathBuf::from("/w/imp"));
        assert_eq!(normalise_dir(Path::new("/w/imp/../imp")), PathBuf::from("/w/imp/../imp"));
        assert_eq!(normalise_dir(Path::new("/w/.")), PathBuf::from("/w"));
    }

    /// `FileNotFound`'s body, laid out as agda 2.9.0 lays it out (`fsep`
    /// wraps the first sentence at the ribbon).
    #[test]
    fn file_not_found_body_is_agdas() {
        let dirs = [PathBuf::from("/w/imp"), PathBuf::from("/p/lib/prim")];
        assert_eq!(
            file_not_found_body("Does.Not.Exist", &dirs),
            "Failed to find source of module Does.Not.Exist in any of the\n\
             following locations:\n  /w/imp/Does/Not/Exist.AGDA\n  \
             /p/lib/prim/Does/Not/Exist.AGDA\n\
             where .AGDA denotes a legal extension for an Agda file\n\
             (i.e., one of .agda .lagda .lagda.rst .lagda.tex .lagda.md\n \
             .lagda.org .lagda.tree .lagda.typ)"
        );
    }

    fn qname(parts: &[&str]) -> CQName {
        let mut it = parts.iter().rev();
        let mut q = CQName::QName(simple_name(it.next().expect("non-empty")));
        for p in it {
            q = CQName::Qual(simple_name(p), std::sync::Arc::new(q));
        }
        q
    }

    /// A resolver that can decide whether what it loads is certifiable, which
    /// is what the pipeline builds and therefore what these fixtures have to
    /// exercise: a [`FileImports::new`] one refuses every module it loads, so
    /// a test built on one would assert the pre-`certifying` behaviour for
    /// ever.
    ///
    /// `Main` is the importing module in every fixture below, and `-i <dir>`
    /// is its whole include path.
    #[cfg(all(feature = "pragma-options", feature = "typecheck"))]
    fn certifying_resolver(dir: &Path, input: &Path) -> FileImports {
        let inv = crate::options::parse(
            "ragda",
            &[
                format!("-i{}", dir.display()),
                input.display().to_string(),
            ],
        )
        .expect("the fixture's command line parses");
        FileImports::certifying(
            std::slice::from_ref(&dir.to_path_buf()),
            input,
            &qname(&["Main"]),
            &inv,
            Default::default(),
        )
    }

    #[test]
    fn a_qualified_name_strips_one_directory_per_qualifier() {
        let f = Path::new("/t/Succeed/A/B.agda");
        assert_eq!(
            module_root(f, &qname(&["A", "B"])),
            Some(PathBuf::from("/t/Succeed"))
        );
        assert_eq!(
            module_root(f, &qname(&["B"])),
            Some(PathBuf::from("/t/Succeed/A"))
        );
        // Too shallow for the name: no root.
        assert_eq!(module_root(Path::new("/B.agda"), &qname(&["A", "B"])), None);
    }

    /// The search path is what makes the resolver predictable, so its order is
    /// asserted rather than assumed: `-i` first, in the order given, then the
    /// file's own root.
    #[test]
    fn roots_are_the_include_paths_then_the_files_own_root() {
        let r = FileImports::new(
            &[PathBuf::from("/a"), PathBuf::from("/b")],
            Path::new("/t/Succeed/X.agda"),
            &qname(&["X"]),
        );
        assert_eq!(r.roots[0], PathBuf::from("/a"));
        assert_eq!(r.roots[1], PathBuf::from("/b"));
        assert_eq!(r.roots.last(), Some(&PathBuf::from("/t/Succeed")));
    }

    /// `A/B/C.agda`, not `A.B.C.agda`: the search builds a path, not a name.
    #[test]
    fn a_module_name_becomes_a_path() {
        let dir = tempdir();
        let nested = dir.join("A").join("B");
        std::fs::create_dir_all(&nested).expect("mkdir");
        std::fs::write(nested.join("C.agda"), "module A.B.C where\n").expect("write");
        let r = FileImports::new(std::slice::from_ref(&dir), &dir.join("Main.agda"), &qname(&["Main"]));
        assert_eq!(r.locate_dotted("A.B.C"), Some(nested.join("C.agda")));
        assert_eq!(r.locate_dotted("A.B.D"), None);
    }

    /// The end-to-end property: a name defined in an imported module resolves
    /// in the importing one.
    #[test]
    fn an_imported_name_comes_into_scope() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("Lib.agda"), "module Lib where\npostulate A : Set\n")
            .expect("write");
        let main = "module Main where\nopen import Lib\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports =
            FileImports::new(std::slice::from_ref(&dir), &dir.join("Main.agda"), &qname(&["Main"]));
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let mut sm = ScopeM::new(&mut imports);
        let info = scope_check_module(&mut sm, &m).expect("checks");
        assert!(
            sm.unresolved_imports.is_empty(),
            "{:?}",
            sm.unresolved_imports
        );
        assert!(info
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "A"));
        // The importer's own top-level bindings survived the merge: this is
        // the `ModuleName::none()` hazard `load` filters for.
        assert!(info
            .scope
            .concrete_names_in_scope()
            .iter()
            .any(|q| q.to_string() == "b"));
    }

    /// The other half of the end-to-end property, and the one that was
    /// missing: a name defined in an imported module reaches the importing
    /// module's **signature**, not just its scope.
    ///
    /// Asserted through `typecheck::check_cone` rather than by counting
    /// definitions, because what the bug did was raise `NoSuchName`, and the
    /// only thing that proves it does not any more is that it does not.
    #[cfg(all(feature = "pragma-options", feature = "typecheck"))]
    #[test]
    fn an_imported_name_reaches_the_signature() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        // No `Agda.Primitive` on the roots, so `import_primitives` synthesises
        // the sorts and this exercises the import path and nothing else.
        std::fs::write(
            dir.join("Lib.agda"),
            "module Lib where\npostulate A : Set\npostulate a : A\n",
        )
        .expect("write");
        let main = "module Main where\nopen import Lib\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports = certifying_resolver(&dir, &dir.join("Main.agda"));
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let info = {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks")
        };
        let mut imported = imports.take_imported();
        // `Agda.Primitive` is probed on every file and is always on the include
        // path (`primitive_lib_dir`), so it loads first, then `Lib`.
        assert_eq!(
            imported.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
            vec!["Agda.Primitive", "Lib"]
        );
        assert!(!imported[1].decls.is_empty());

        // This fixture's cone checks completely, so since the success arm
        // landed it *certifies* — which is a stronger demonstration of the
        // property under test than the `Unsupported` line this originally
        // asserted. Either outcome proves the import reached the signature;
        // only a rejection, or a complaint about a missing definition, would
        // falsify it.
        let why = match crate::typecheck::check_cone(&mut imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
            crate::typecheck::Verdict::Goals(_) => panic!("a batch check produced an interaction verdict"),
            crate::typecheck::Verdict::Error { name, .. } => {
                panic!("rejected as [{name}]")
            }
            // Certified. `Lib.A` and `Lib.a` must have been in the signature
            // for this module to have checked at all, which is the whole point.
            crate::typecheck::Verdict::Checked(_) => return,
        };
        // The whole point.  Before this change the line said
        // "…has no definition in the signature: Lib.A".
        assert!(
            !why.contains("has no definition in the signature"),
            "{why}"
        );
        // And the cone really did contribute: `A` and `a`.
        assert!(why.contains("contributed 2 definition(s)"), "{why}");
    }

    /// A definition inside a nested `module` of an import reaches the
    /// signature too, and a declaration this build cannot check costs only
    /// itself.
    ///
    /// This is what `typecheck::seed_decls` descending into a `Section` buys:
    /// the whole file arrives as one `Section`, so a driver that treated a
    /// top-level declaration as the retry boundary would have exactly one
    /// boundary per module and the first construct this build cannot check
    /// would cost every definition in the file.
    #[cfg(all(feature = "pragma-options", feature = "typecheck"))]
    #[test]
    fn a_nested_definition_survives_a_sibling_this_build_cannot_check() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(
            dir.join("Lib.agda"),
            // `Inner.A` is nested one module deep; `Param` is parameterised,
            // which `rules::decl::check_section` refuses, and it sits between
            // two declarations that check.
            "module Lib where\n\
             module Inner where\n\
             \x20 postulate A : Set\n\
             module Param (X : Set) where\n\
             \x20 postulate P : Set\n\
             postulate C : Set\n",
        )
        .expect("write");
        let main = "module Main where\nopen import Lib\nopen Inner\npostulate b : A\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports = certifying_resolver(&dir, &dir.join("Main.agda"));
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let info = {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks")
        };
        let mut imported = imports.take_imported();
        let why = match crate::typecheck::check_cone(&mut imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
            crate::typecheck::Verdict::Goals(_) => panic!("a batch check produced an interaction verdict"),
            crate::typecheck::Verdict::Error { name, .. } => panic!("rejected as [{name}]"),
            // The "sibling this build cannot check" was a parameterised module,
            // and `checkSection` has since landed, so the cone now checks
            // completely and certifies. That demonstrates the property under
            // test more strongly than the Unsupported line did: `Inner.A` is
            // two `Section`s deep, the walker had to descend to reach it, and
            // `Main`s `postulate b : A` could not have checked otherwise.
            crate::typecheck::Verdict::Checked(_) => return,
        };
        // `Inner.A` and `C`: the parameterised module cost itself and nothing
        // else.  `Inner.A` is the one that matters — it is two `Section`s deep
        // and the walker had to descend to reach it.
        assert!(why.contains("contributed"), "{why}");
        assert!(
            !why.contains("has no definition in the signature"),
            "{why}"
        );
    }

    /// Dependency order, which is what makes the cone elaborable at all: `C`
    /// has to have a signature before `B` mentions it, and `B` before `A`.
    #[test]
    fn loaded_modules_come_back_in_dependency_order() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("C.agda"), "module C where\npostulate C : Set\n")
            .expect("write");
        std::fs::write(
            dir.join("B.agda"),
            "module B where\nopen import C\npostulate B : Set\n",
        )
        .expect("write");
        // `A` imports both, so `B`'s load pulls `C` in first and `A`'s own
        // `import C` is served from the cache rather than loaded twice.
        let a = "module A where\nopen import B\nopen import C\n";
        std::fs::write(dir.join("A.agda"), a).expect("write");

        let mut imports = FileImports::new(
            std::slice::from_ref(&dir),
            &dir.join("A.agda"),
            &qname(&["A"]),
        );
        let text = agda_utils::utf8::decode_text(a.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks");
        }
        assert_eq!(
            imports
                .take_imported()
                .iter()
                .map(|i| i.name.as_str())
                .collect::<Vec<_>>(),
            vec!["Agda.Primitive", "C", "B"],
            "post-order, and the diamond's shared vertex exactly once"
        );
    }

    /// A cycle is broken, not recursed.  Both files fail to supply the other's
    /// names, and neither hangs.
    #[test]
    fn a_cyclic_import_terminates() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(dir.join("P.agda"), "module P where\nopen import Q\n").expect("write");
        let q = "module Q where\nopen import P\n";
        std::fs::write(dir.join("Q.agda"), q).expect("write");

        let mut imports = FileImports::new(std::slice::from_ref(&dir), &dir.join("Q.agda"), &qname(&["Q"]));
        let text = agda_utils::utf8::decode_text(q.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let mut sm = ScopeM::new(&mut imports);
        let _ = scope_check_module(&mut sm, &m);
        assert!(imports.failures.iter().any(|(_, why)| why == "cyclic import"));
    }

    /// A pragma `concrete_to_abstract::scope_check_pragma` drops in silence,
    /// one import away, is a refusal on the module that carries it.
    ///
    /// This is the shape `scripts/cert-oracle.sh`'s `RejConePragma` pins from
    /// the outside, kept here as well because the outside version needs a real
    /// `agda` on the path and this one does not. The importer is clean: what
    /// must stop it is the *import*.
    #[cfg(all(feature = "pragma-options", feature = "typecheck"))]
    #[test]
    fn a_dropped_pragma_one_import_away_refuses_the_module_that_carries_it() {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;

        let dir = tempdir();
        std::fs::write(
            dir.join("Lib.agda"),
            "module Lib where\n\
             postulate A : Set\n\
             record R : Set where\n\
             \x20 coinductive\n\
             \x20 field f : A\n\
             {-# ETA R #-}\n",
        )
        .expect("write");
        let main = "module Main where\nopen import Lib\n";
        std::fs::write(dir.join("Main.agda"), main).expect("write");

        let mut imports = certifying_resolver(&dir, &dir.join("Main.agda"));
        let text = agda_utils::utf8::decode_text(main.as_bytes()).expect("utf8");
        let m = module_parser(Lexer::for_source(&text)).expect("parses");
        let _info = {
            let mut sm = ScopeM::new(&mut imports);
            scope_check_module(&mut sm, &m).expect("checks")
        };
        let imported = imports.take_imported();
        let lib = imported
            .iter()
            .find(|i| i.name == "Lib")
            .expect("Lib loaded");
        assert!(
            lib.refusal
                .as_deref()
                .is_some_and(|r| r.contains("pragma other than BUILTIN")),
            "{:?}",
            lib.refusal
        );
    }

    /// `checkOptionsCompatible`, both directions, on the two rows that carry
    /// the argument: `--safe` is coinfective and `--rewriting` is infective.
    #[cfg(all(feature = "pragma-options", feature = "typecheck"))]
    #[test]
    fn coinfective_and_infective_options_point_opposite_ways() {
        use agda_driver::interaction::options::with_default::WithDefault;
        use agda_driver::interaction::options::PragmaOptions as P;

        let plain = P::default();
        let safe = P {
            safe: WithDefault::Value(true),
            ..P::default()
        };
        let rewriting = P {
            rewriting: WithDefault::Value(true),
            ..P::default()
        };

        // Coinfective: a `--safe` module may not import a module that is not.
        assert!(options_compatible(&safe, &safe, true).is_ok());
        assert!(options_compatible(&plain, &safe, true).is_ok());
        assert!(options_compatible(&safe, &plain, true).is_err());
        // Infective: a module that is not `--rewriting` may not import one
        // that is, and the implication runs the other way round.
        assert!(options_compatible(&rewriting, &rewriting, true).is_ok());
        assert!(options_compatible(&rewriting, &plain, true).is_ok());
        assert!(options_compatible(&plain, &rewriting, true).is_err());
        // `--build-library`'s root edge asks the coinfective rows only.
        assert!(options_compatible(&plain, &rewriting, false).is_ok());
        assert!(options_compatible(&safe, &plain, false).is_err());
    }

    /// A scratch directory that does not collide between tests.  No
    /// `tempfile` dependency: the workspace has none and one test module is
    /// not a reason to add one.
    /// Removed when dropped: these used to stay in `/tmp` for ever.
    struct TempDir(PathBuf);
    impl std::ops::Deref for TempDir {
        type Target = PathBuf;
        fn deref(&self) -> &PathBuf {
            &self.0
        }
    }
    impl Drop for TempDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    fn tempdir() -> TempDir {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let d = std::env::temp_dir().join(format!(
            "ragda-imports-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("mkdir");
        TempDir(d)
    }
}

thread_local! {
    /// `stDecodedModules`, as far as this port keeps it: for each imported
    /// module an interaction session has checked (and written an image of)
    /// or answered from its interface, the image's file and its
    /// `agda_tc::serialise::image_id`.  Upstream keeps the decoded interface
    /// itself and compares its `iFullHash` with the file's; here the image
    /// is read again, after the same comparison and every staleness check
    /// a batch run makes.  Only ever filled by an interaction load.
    static DECODED_MODULES: std::cell::RefCell<std::collections::HashMap<PathBuf, u64>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// `storeDecodedModule`: this session has `image_id` at `ifile`.
pub fn store_decoded_module(ifile: PathBuf, image_id: u64) {
    DECODED_MODULES.with(|d| d.borrow_mut().insert(ifile, image_id));
}

/// `getDecodedModule`: the image this session has at `ifile`, if any.
fn decoded_module(ifile: &Path) -> Option<u64> {
    DECODED_MODULES.with(|d| d.borrow().get(ifile).copied())
}

thread_local! {
    /// `stDecodedModules` by source: the file and `hashText` of each module
    /// an interaction session has checked, or loaded from its interface,
    /// main modules answered from theirs included.  Upstream keeps every
    /// module it checked without error warnings or loaded
    /// (`storeDecodedModule`, `Imports.hs:874`, `miWarnings` being
    /// `getAllWarnings' isMain ErrorWarnings`), and a module answered from
    /// there reports nothing (`loadDecodedModule` without
    /// `loadInterfaceFile`).  What decides whether an imported module's
    /// recorded warnings are reported again ([`ReportEvent::Read`]).
    static DECODED_SOURCES: std::cell::RefCell<std::collections::HashSet<(PathBuf, u64)>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
}

fn source_key(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf())
}

/// This thread's [`DECODED_SOURCES`], for the `-j` workers of an interaction
/// load, which run on other threads ([`decoded_in`]).
pub fn decoded_sources() -> std::collections::HashSet<(PathBuf, u64)> {
    DECODED_SOURCES.with(|d| d.borrow().clone())
}

/// Whether `set` ([`decoded_sources`]) holds the module at `path`, read
/// with `hashText` `text_hash`, decoded.
pub fn decoded_in(set: &std::collections::HashSet<(PathBuf, u64)>, path: &Path, text_hash: u64) -> bool {
    !set.is_empty() && set.contains(&(source_key(path), text_hash))
}

/// What the session holds decoded ([`DECODED_MODULES`],
/// [`DECODED_SOURCES`]), for [`restore_decoded`].
pub struct DecodedSnapshot {
    modules: std::collections::HashMap<PathBuf, u64>,
    sources: std::collections::HashSet<(PathBuf, u64)>,
}

/// The session's decoded modules now.
pub fn decoded_snapshot() -> DecodedSnapshot {
    DecodedSnapshot {
        modules: DECODED_MODULES.with(|d| d.borrow().clone()),
        sources: DECODED_SOURCES.with(|d| d.borrow().clone()),
    }
}

/// Put back what [`decoded_snapshot`] took: a probe or check this port runs
/// where upstream runs none decoded nothing.
pub fn restore_decoded(s: DecodedSnapshot) {
    DECODED_MODULES.with(|d| *d.borrow_mut() = s.modules);
    DECODED_SOURCES.with(|d| *d.borrow_mut() = s.sources);
}

/// `storeDecodedModule`, as [`DECODED_SOURCES`] records it.
pub fn store_decoded_source(path: &Path, text_hash: u64) {
    DECODED_SOURCES.with(|d| d.borrow_mut().insert((source_key(path), text_hash)));
}

/// Whether this session holds the module at `path`, read with `hashText`
/// `text_hash`, decoded ([`DECODED_SOURCES`]).
pub fn decoded_source(path: &Path, text_hash: u64) -> bool {
    DECODED_SOURCES.with(|d| d.borrow().contains(&(source_key(path), text_hash)))
}

/// Where an imported module's warning report goes among an interaction
/// load's running info: `reportWarningsForModule` prints it with
/// `alwaysReportSDoc "warning" 1` (`Imports.hs:1104`) at one of two points.
#[derive(Clone, Debug)]
pub enum ReportEvent {
    /// `loadInterfaceFile`'s `reportWarningsForModule x $ iWarnings i`
    /// (`Imports.hs:1059`): the module's interface was read, its source hash
    /// matching, before its imports are looked at.  Printed whether the
    /// interface is then used or turns out stale (an import is out of date,
    /// the options changed) and the module is checked after all.
    Read {
        name: String,
        report: Vec<crate::warnings::ReportEntry>,
    },
    /// `createInterface`'s `withMsgs` finaliser (`Imports.hs:1371-1375`):
    /// the module was checked, after everything its imports printed.  Its
    /// report is the one its check computes.
    Checked { name: String },
}

thread_local! {
    /// The [`ReportEvent`]s of the interaction load in progress, each with
    /// the running-info position ([`crate::running_info_len`]) it happened
    /// at, in the order they happened.
    static REPORT_EVENTS: std::cell::RefCell<Vec<(usize, ReportEvent)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

fn note_report_event(ev: ReportEvent) {
    let pos = crate::running_info_len();
    REPORT_EVENTS.with(|e| {
        let mut e = e.borrow_mut();
        // A module is visited once per load; a second scope check of the
        // same cone (`crate::pipeline::whole_scopes`) is not a second visit.
        let dup = e.iter().any(|(_, x)| match (x, &ev) {
            (ReportEvent::Read { name: a, .. }, ReportEvent::Read { name: b, .. })
            | (ReportEvent::Checked { name: a }, ReportEvent::Checked { name: b }) => a == b,
            _ => false,
        });
        if dup {
            return;
        }
        // Until it is known to insert no report, the event holds back the
        // load's running info from `pos` on (`crate::InfoStream`).  A read
        // interface's report is known now; a checked module's once its
        // check is done ([`crate::typecheck`]'s cone check), or at the end.
        match &ev {
            ReportEvent::Read { name, report } => {
                let key = agda_syntax::top_level_module_name::hash_dotted_module_name(name).0;
                if !matches!(crate::warnings::report_message(report, key), Ok(None)) {
                    crate::stream_block(pos, None);
                }
            }
            ReportEvent::Checked { name } => crate::stream_block(pos, Some(name)),
        }
        e.push((pos, ev));
    });
}

/// Take (and clear) the [`ReportEvent`]s noted since the last call.
pub fn take_report_events() -> Vec<(usize, ReportEvent)> {
    REPORT_EVENTS.with(|e| std::mem::take(&mut *e.borrow_mut()))
}

thread_local! {
    /// `RAGDA_MEM_CENSUS`: RSS growth of the nested loads under each load.
    static LOAD_STACK: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

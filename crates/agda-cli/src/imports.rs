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
//! 2. `$Agda_datadir/lib/prim`, the primitive library, when `Agda_datadir` is
//!    set.  That environment variable is Agda's own (Cabal's `Paths_Agda`
//!    reads it), and `libToTCM` puts `<datadir>/lib/prim` on the include path
//!    unconditionally — `--no-libraries` does not remove it.  We have no data
//!    directory of our own, so honouring the variable is the whole of our
//!    support for `Agda.Builtin.*`: without it every `Agda.Builtin` import is
//!    unresolved, which is honest but unhelpful.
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
//!   (`hashRawTopLevelModuleName`); only the hash *function* differs — FNV-1a
//!   rather than Murmur64 — so the values are not Agda's while every property
//!   that depends on them is.  It used to be a load-order counter, which had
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
}

/// A resolver that looks modules up on a fixed list of directories.
pub struct FileImports {
    /// Where to look, in `getIncludeDirs` order.  Absolute.
    roots: Vec<PathBuf>,
    /// The modules whose load has been started and not finished: the cycle
    /// guard.  Short, so a `Vec` beats a set.
    loading: Vec<String>,
    /// Every answer so far, `None` for "could not be loaded".  Keyed by the
    /// printed module name, which is what an `import` names it by.
    cache: HashMap<String, Option<ImportedScope>>,
    /// Names an `import` asked for that could not be loaded, with the reason.
    /// Reported by `--dump-ast`; `ScopeM` keeps its own list of the names.
    pub failures: Vec<(String, String)>,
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
    /// `stLibCache`: the `.agda-lib` files read so far, shared across every
    /// module this resolver loads.
    ///
    /// One per resolver rather than one per module because
    /// `getAgdaLibFilesWithoutTopLevelModuleName` is called **once per file**
    /// in the cone (upstream calls it from `parseSource`, which runs per
    /// file), and without the cache a 1192-module library would walk the
    /// directory tree to its root 1192 times.  Upstream keeps the same cache
    /// in the same shape, in `TCState`.
    ///
    /// It is keyed by directory, so two modules in one directory cost one
    /// read; `find_project_config` also memoises each *ancestor* directory it
    /// passes through, so the second module of a deep tree costs one lookup.
    lib_cache: agda_driver::interaction::library::base::LibCache,
}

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
    /// A type alias rather than a `#[cfg]` on this field, which PORTING.md
    /// forbids; see [`crate::pipeline::ImporterOptions`].
    importers: Vec<crate::pipeline::ImporterOptions>,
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
        if let Some(datadir) = std::env::var_os("Agda_datadir") {
            roots.push(absolutise(&PathBuf::from(datadir).join("lib").join("prim")));
        }
        if let Some(root) = module_root(input, module_name) {
            roots.push(root);
        }
        roots.dedup();

        FileImports {
            roots,
            loading: Vec::new(),
            cache: HashMap::new(),
            failures: Vec::new(),
            imported: Vec::new(),
            certify: None,
            lib_cache: agda_driver::interaction::library::base::LibCache::new(),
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
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        use agda_syntax::parser::monad::ParseFlags;
        use agda_syntax::position::{RangeFile, SrcFile};
        use agda_syntax::translation::concrete_to_abstract::scope_check_module;
        use agda_utils::AbsolutePath;

        let abs = AbsolutePath::new(path).map_err(|e| e.to_string())?;
        let bytes = std::fs::read(abs.as_path()).map_err(|e| e.to_string())?;
        let text = agda_utils::utf8::decode_text(&bytes)
            .ok_or_else(|| "not valid UTF-8".to_owned())?;
        // Literate modules are not illiterated here; `.agda` is checked first
        // by `find`, so this only bites on a module that exists *only* as
        // `.lagda*`.
        let src = SrcFile::register(RangeFile {
            path: abs,
            name: None,
        });
        let m = module_parser(Lexer::new(src, &text, ParseFlags::DEFAULT))
            .map_err(|e| e.to_string())?;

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
        let declared = m.name.to_string();
        let expected = x.to_string();
        let matches = if declared == "_" {
            // `rootNameModule` with no qualifiers: the stem of the file.
            path.file_name()
                .and_then(|s| s.to_str())
                .and_then(|s| s.split('.').next())
                .is_some_and(|stem| stem == expected)
        } else {
            declared == expected
        };
        if !matches {
            return Err(MODULE_NAME_UNEXPECTED.to_owned());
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
        let lib_pragmas = match crate::libraries::library_options(
            // A locator-only resolver refuses every module it loads, so
            // reading a library for one could not change an answer; skipping
            // it keeps `crate::iface::cone_is_current` off the file system.
            self.certify.as_deref().is_some_and(|c| c.inv.agda.use_libs),
            &std::env::current_dir().unwrap_or_else(|_| PathBuf::from(".")),
            path,
            &mut self.lib_cache,
        ) {
            Ok(p) => p,
            // Upstream this is `LibraryError`, which aborts the whole run.
            // Here it revokes this module's certificate, which still rejects
            // the importer (exit 86, not exit 0) without claiming an error
            // rendering this port does not have.
            Err(why) => {
                return Err(format!("its project library could not be read: {why}"));
            }
        };

        // `setOptionsFromSourcePragmas`, and the rest of what `certifiable`
        // asks of a file.  Run **before** the scope check, because the scope
        // check branches on the options it produces.
        let mut front = self.front_end(path, &lib_pragmas, &m);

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
        self.loading.push(x.to_string());
        // This module is the `current` side of `checkOptionsCompatible` for
        // every import *it* makes, and those are resolved inside the scope
        // check below.  Pushed and popped with `loading`, which is what bounds
        // the stack; see `Certifying::importers`.
        if let Some(ctx) = self.certify.as_deref_mut() {
            ctx.importers.push(front.driver_options.clone());
        }
        // `self` is the resolver for the nested check too, so `A` importing
        // `B` importing `C` works and shares one cache.  The borrow ends with
        // `sm`, before `loading` is popped.
        let (checked, warnings, holes) = {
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
            sm.options.import_sorts = front.import_sorts;
            let r = scope_check_module(&mut sm, &m);
            let w = std::mem::take(&mut sm.warnings);
            (r, w, sm.interaction_points.len())
        };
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
        if front.refusal.is_none() {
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

        let info = checked.map_err(|e: ScopeError| e.to_string())?;
        let scope = info.scope;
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
        let modules = scope
            .modules
            .iter()
            .filter(|(m, _)| !m.is_null())
            .map(|(m, s)| (m.clone(), s.clone()))
            .collect();
        // Post-order: every module this one imported was pushed by its own
        // `load`, which ran and returned inside the `scope_check_module` above.
        self.imported.push(Imported {
            name: x.to_string(),
            decls: info.decls,
            source_hash: agda_utils::hash::combine_word(
                agda_utils::hash::hash_text(&text),
                crate::libraries::library_flags_digest(&lib_pragmas),
            ),
            refusal: front.refusal,
            options: front.options,
        });
        Ok(ImportedScope { name, modules })
    }
}

/// Everything reading one module's own `{-# OPTIONS #-}` decided about it.
///
/// Built by [`FileImports::front_end`] before the scope check, because four of
/// the six fields are inputs to it.
struct FrontEnd {
    /// Why the module cannot be certified; see [`Imported::refusal`].
    refusal: Option<String>,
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
            options: Default::default(),
            driver_options: Default::default(),
            safe: false,
            prop: false,
            two_level: false,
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
    ) -> FrontEnd {
        let Some(ctx) = self.certify.as_deref() else {
            return FrontEnd::refused(
                "this resolver was built as a locator only, so nothing read \
                 that module's OPTIONS pragma (crate::imports::FileImports::new)"
                    .to_owned(),
            );
        };
        let fo = match crate::pragma::read(&ctx.inv, library, m) {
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
        let mut out = FrontEnd {
            refusal: None,
            options: crate::typecheck::tc_pragma_options(&fo.pragma_options),
            driver_options: fo.pragma_options.clone(),
            safe: fo.safe,
            prop: fo.pragma_options.opt_prop(),
            two_level: fo.pragma_options.opt_two_level(),
            import_sorts: fo.pragma_options.opt_import_sorts(),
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
        } else if let Err(why) = {
            // The module that imported this one: the top of the stack.  It is
            // never empty — `certifying` seeds it with the command-line file's
            // options — but a `last()` that returned `None` would have to mean
            // "compare against nothing", and refusing is the only safe reading
            // of that, so it is spelled as a refusal rather than as a default.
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
            options_compatible_or_primitive(path, current, &fo.pragma_options)
        } {
            Some(why)
        } else {
            crate::pipeline::front_end_certifiable(&path.display().to_string(), m).err()
        };
        out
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
/// # The `eImplPrimitiveImporting` arm is subsumed, not dropped
///
/// The first arm skips the check for the *implicit* load, and
/// `importPrimitives` loads `primitiveModules` — which is
/// `{Agda/Primitive.agda, Agda/Primitive/Cubical.agda}` and nothing else. So
/// every module that arm can apply to is one of the two the next two arms
/// already answer, and the answers agree: `IsAgdaPrimitive` passes either way,
/// and `Agda.Primitive.Cubical` is only implicitly imported under `--cubical`,
/// which is precisely when the third arm's `_optCubical` test passes. There is
/// therefore no environment flag to carry here.
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
fn options_compatible_or_primitive(
    path: &Path,
    current: &agda_driver::interaction::options::PragmaOptions,
    imported: &agda_driver::interaction::options::PragmaOptions,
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
        None => options_compatible(current, imported),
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
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
fn options_compatible(
    current: &agda_driver::interaction::options::PragmaOptions,
    imported: &agda_driver::interaction::options::PragmaOptions,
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
    // `optQuotients` has no accessor in `agda-driver`; the field is the whole
    // of it (`WithDefault<bool, false>`), which is what an accessor would
    // collapse.
    row!(
        infective(|o: &P| o.quotients.collapse()),
        "the import uses --erased-quotients"
    );
    Ok(())
}

impl ImportResolver for FileImports {
    fn resolve_import(&mut self, x: &CQName) -> ScopeResult<Option<ImportedScope>> {
        let key = x.to_string();
        if let Some(hit) = self.cache.get(&key) {
            return Ok(hit.clone());
        }
        // A cycle: upstream this is a `CyclicModuleDependency` error.  We
        // break it by reporting the module as unfound, which makes the
        // *importer* fail with a name that is missing for a stated reason,
        // rather than recursing until the stack runs out.
        if self.loading.contains(&key) {
            self.failures
                .push((key.clone(), "cyclic import".to_owned()));
            return Ok(None);
        }
        if self.loading.len() >= MAX_DEPTH {
            self.failures
                .push((key.clone(), format!("import chain deeper than {MAX_DEPTH}")));
            return Ok(None);
        }

        let parts: Vec<String> = x.qname_parts().iter().map(ToString::to_string).collect();
        let candidates = self.locate_all(&parts);
        let found = match candidates.len() {
            0 => {
                self.failures
                    .push((key.clone(), "no such file on the include path".to_owned()));
                self.cache.insert(key, None);
                return Ok(None);
            }
            1 => candidates[0].clone(),
            // `findFile'`: more than one file for one module name is
            // `AmbiguousTopLevelModuleName`, not a tie to be broken.
            _ => {
                self.failures.push((key.clone(), AMBIGUOUS_MODULE.to_owned()));
                self.cache.insert(key, None);
                return Ok(None);
            }
        };
        let loaded = match self.load(x, &found) {
            Ok(s) => Some(s),
            // A reason `crate::pipeline::unloadable_imports` has an Agda error
            // name for is recorded **verbatim**, because that is what it
            // matches on; anything else keeps the file name in front of it,
            // which is what a reader of a parse or scope failure needs.
            Err(why) if why == MODULE_NAME_UNEXPECTED => {
                self.failures.push((key.clone(), why));
                None
            }
            Err(why) => {
                self.failures
                    .push((key.clone(), format!("{}: {why}", found.display())));
                None
            }
        };
        self.cache.insert(key, loaded.clone());
        Ok(loaded)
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

    fn qname(parts: &[&str]) -> CQName {
        let mut it = parts.iter().rev();
        let mut q = CQName::QName(simple_name(it.next().expect("non-empty")));
        for p in it {
            q = CQName::Qual(simple_name(p), Box::new(q));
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
        let imported = imports.take_imported();
        // `Agda.Primitive` is probed on every file and is not on the roots
        // here, so `Lib` is the only load that succeeded.
        assert_eq!(
            imported.iter().map(|i| i.name.as_str()).collect::<Vec<_>>(),
            vec!["Lib"]
        );
        assert!(!imported[0].decls.is_empty());

        // This fixture's cone checks completely, so since the success arm
        // landed it *certifies* — which is a stronger demonstration of the
        // property under test than the `Unsupported` line this originally
        // asserted. Either outcome proves the import reached the signature;
        // only a rejection, or a complaint about a missing definition, would
        // falsify it.
        let why = match crate::typecheck::check_cone(&imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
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
        let imported = imports.take_imported();
        let why = match crate::typecheck::check_cone(&imported, &info.decls, Default::default()) {
            crate::typecheck::Verdict::Unsupported(why) => why,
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
            vec!["C", "B"],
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
             postulate a : A\n\
             {-# REWRITE a #-}\n",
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
        assert!(options_compatible(&safe, &safe).is_ok());
        assert!(options_compatible(&plain, &safe).is_ok());
        assert!(options_compatible(&safe, &plain).is_err());
        // Infective: a module that is not `--rewriting` may not import one
        // that is, and the implication runs the other way round.
        assert!(options_compatible(&rewriting, &rewriting).is_ok());
        assert!(options_compatible(&rewriting, &plain).is_ok());
        assert!(options_compatible(&plain, &rewriting).is_err());
    }

    /// A scratch directory that does not collide between tests.  No
    /// `tempfile` dependency: the workspace has none and one test module is
    /// not a reason to add one.
    fn tempdir() -> PathBuf {
        use std::sync::atomic::{AtomicU32, Ordering};
        static N: AtomicU32 = AtomicU32::new(0);
        let d = std::env::temp_dir().join(format!(
            "ragda-imports-{}-{}",
            std::process::id(),
            N.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = std::fs::remove_dir_all(&d);
        std::fs::create_dir_all(&d).expect("mkdir");
        d
    }
}

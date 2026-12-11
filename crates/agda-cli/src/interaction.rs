//! The editor protocol, wired to the front end.
//!
//! `Agda.Main`'s `getInteractor` picks an *interactor* — the Emacs protocol
//! (`--interaction`), the JSON protocol (`--interaction-json`) or the GHCi-like
//! REPL (`-I`) — and runs it instead of type checking a file named on the
//! command line.  The first two are `agda_driver::interaction::agda_top`'s
//! `mimicGHCi` and `jsonREPL`; this module is the glue that hands them the one
//! thing that crate deliberately does not have, namely a way to *load a file*.
//!
//! # What `Cmd_load` can and cannot say
//!
//! [`PipelineLoader`] runs [`crate::pipeline::run`], the same staged front end
//! `ragda File.agda` runs, and translates its verdict into an
//! [`interaction_top::LoadResult`]:
//!
//! | `pipeline::Outcome` | `LoadResult` | What the editor sees |
//! |---|---|---|
//! | `Failed { text }` | `Rejected` | Agda's own diagnostic in `*Error*` |
//! | `Unsupported { stage, detail }` | `Undecided` | "not implemented in this port", naming the stage |
//! | `Ok { .. }` and the file has no hole | `Checked` | `(agda2-status-action "Checked")`, `*All Done*`, `'()` |
//! | the file has a hole | `Undecided` | a hole makes the verdict `Unsupported` (`checkSolvedMetas`), so this is the row above |
//!
//! The last two rows are one decision, and the decision is about **two
//! different claims**.
//!
//! `(agda2-status-action "Checked")` is a claim about the *module*.
//! [`crate::typecheck::Verdict::Checked`] carries a certificate that all six
//! post-passes `errorWarnings` covers are discharged, and
//! [`crate::pipeline::run`] only reports `Outcome::Ok` after `certifiable` has
//! agreed as well, so that claim has exactly the evidence the command-line
//! front end has.  `ragda File.agda` exiting 0 and `Cmd_load File.agda`
//! saying `Checked` are now, deliberately, the same statement — an
//! interaction command cannot certify a module the checker would not, and
//! cannot refuse one it would.
//!
//! `((last . 1) . (agda2-goals-action '()))` is a claim about the *file's
//! holes*, and the certificate is now evidence for one half of it.
//!
//! Interaction points **are** registered: the scope checker allocates an
//! `InteractionId` per `?` (`ScopeM::register_interaction_point`), the driver
//! replays them into the type checker before it checks the module
//! (`agda_tc::meta_vars::register_interaction_points`),
//! `rules::term::check_question_mark` connects each one to its metavariable,
//! and the certificate's `checkSolvedMetas` row refuses the module if any
//! point is left unsolved — which, in a batch run, is every point, because
//! that is exactly what `getUnsolvedInteractionMetas` reports and why `agda`
//! 2.9.0 exits 42 on a file with a hole in it.  So a `Checked` verdict now
//! *implies* the file has no holes, and the empty goal list follows from it.
//!
//! [`no_interaction_points`] is nevertheless still consulted, and still
//! refuses unless the file contains neither `?` nor `{!`, the only two
//! spellings of a hole in `Agda.Syntax.Parser.Lexer`.  It is kept because it
//! is a proof about the *file* rather than about the checker: it is
//! independent of every line above, it over-refuses on a `?` in a comment, and
//! it can never under-refuse.  Two independent reasons to say `'()` are worth
//! more than one, and this one costs a `String::find`.
//!
//! # Why this does not use `typecheck::check_keeping_state`
//!
//! [`crate::typecheck::check_keeping_state`] hands back the `TCState` the
//! elaborator built, so the interaction points *are* reachable from here: one
//! could pull the open metas out of it and answer `Cmd_load` with a goal list.
//! That is precisely the wrong-accept this project forbids, and its own doc
//! comment says so — "the state is the evidence, not a licence".  The state
//! after an `Unsupported` verdict is the state of a check that stopped early:
//! its meta store is missing every goal in every declaration the elaborator
//! never reached, and termination, coverage and confluence never ran over the
//! ones it did.  A goal list drawn from it would be *short*, not empty, which
//! is worse still — an editor would show the user three holes when their file
//! has nine, and they would believe the other six were solved.  So `Cmd_load`
//! goes through `pipeline::run`, which returns an `Outcome` and no state.
//! That stays true now that the success arm exists: a `Checked` verdict says
//! the *module* is sound, not that this file's interaction points have been
//! enumerated, and the two are different claims.

mod loaded;

use agda_driver::interaction::agda_top;
use agda_driver::interaction::interaction_top::{
    FileLoader, LoadResult, LoadedHandle, ModuleReport, Replayed, Session, StoredHighlighting,
};
use crate::options::Invocation;
use crate::pipeline::Outcome;

/// A [`FileLoader`] backed by this binary's front-end pipeline.
pub struct PipelineLoader {
    /// `optionsOnReload`: the command line the session was started with, kept
    /// unparsed so that a `Cmd_load`'s own `argv` can be layered on top of it
    /// by the *same* option parser rather than a second, subtly different one.
    program_name: String,
    base_args: Vec<String>,
    /// The parsed form of `base_args`, for the common case of an `argv`-free
    /// load.
    base: Invocation,
    /// [`FileLoader::set_highlighting`]: log the next load's highlighting.
    highlighting: bool,
    /// [`FileLoader::set_interactive_highlighting`].
    interactive: bool,
    /// `stVisitedModules` after the last load, by file.
    visited: Visited,
    /// The `argv` of the last load, for checking one of its imports again
    /// ([`PipelineLoader::import_highlighting`]).
    last_argv: Vec<String>,
    /// `iHighlighting` of the imports of the last load asked for so far, by
    /// file.
    import_info: std::collections::BTreeMap<std::path::PathBuf, Replayed>,
    /// The main module's own warning report of the last load
    /// ([`FileLoader::take_module_report`]).
    module_report: Option<ModuleReport>,
    /// [`FileLoader::take_rejected_module_paths`].
    rejected_module_paths: Vec<(agda_syntax::top_level_module_name::boot::TopLevelModuleName<()>, agda_utils::AbsolutePath)>,
    /// The highlighting log of the last load, when it was undecided
    /// ([`FileLoader::take_partial_highlighting`]).
    partial_log: Option<agda_tc::interaction::highlighting::HighlightLog>,
    /// The last load, undecided, stopped before the loaded module's type
    /// checking could start ([`FileLoader::stopped_before_checking`]).
    stopped_before_checking: bool,
    /// `optAbsoluteIncludePaths` of the persistent state: the include
    /// directories the last load that got to `setIncludeDirs` set (the
    /// session's start's, before any), normalised ([`absolute_includes`]).
    includes: Vec<std::path::PathBuf>,
    /// The last load changed them ([`FileLoader::cache_reset`]).
    includes_changed: bool,
    /// `stDecodedModules`, as far as this session's loads put main modules
    /// in it: the file and `iSourceHash` of each main module a load checked
    /// or read without warnings that make it unusable (`getInterface`'s
    /// `storeDecodedModule`, `Imports.hs:881`).  Such a module is answered
    /// out of the session by the next load (`loadDecodedModule`), which
    /// prints no report; one read from its interface file reports it
    /// (`loadInterfaceFile`).
    decoded: std::collections::BTreeSet<(std::path::PathBuf, u64)>,
    /// Where the next load streams its running info
    /// ([`FileLoader::set_running_info_sink`]).
    sink: Option<agda_driver::interaction::interaction_top::RunningInfoSink>,
    /// Where the next load's highlighting log goes after each event
    /// ([`FileLoader::set_highlight_sink`]).
    hl_sink: Option<agda_tc::interaction::highlighting::HighlightSink>,
}

/// The modules the last load visited, as far as this loader knows them.
///
/// Upstream's `cmd_load'` starts with `resetState`, and `getInterface`
/// visits each module (`visitModule`) once it has its interface, imports
/// first and the main module last.  A load that fails leaves the set as it
/// was before the load: `handleCommand` restores the state from before a
/// failed command, all but its persistent part.
enum Visited {
    /// No load yet: `stVisitedModules` is empty.
    NoLoad,
    /// The visited files, each import with `hashText` of its text as the
    /// load read it (`None` when that was not recorded).  The main module is
    /// `main`.
    Files {
        files: std::collections::BTreeMap<std::path::PathBuf, Option<u64>>,
        main: Option<MainVisited>,
    },
    /// The load stopped before the files it visited were recorded.
    Unknown(String),
}

/// The main module of a load that visited it.
struct MainVisited {
    path: std::path::PathBuf,
    /// `iSourceHash`.
    text_hash: u64,
    /// `iHighlighting`, when the load computed it, with the file of every
    /// module of the load.
    info: Option<Replayed>,
}

/// `AbsolutePath`s compare as written; the same file named through a symbolic
/// link is still the same module.
fn same_file_key(p: &std::path::Path) -> std::path::PathBuf {
    std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
}

impl Visited {
    /// The files of a load that type checked its cone
    /// ([`crate::pipeline::take_load_files`]).  `visit` is what
    /// [`crate::pipeline::take_main_visit`] recorded for its main module,
    /// `file`.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    fn of_load(
        file: &str,
        files: Option<&crate::pipeline::LoadFiles>,
        visit: Option<crate::pipeline::MainVisit>,
        why: &str,
    ) -> Visited {
        let Some((_, file_modules)) = files else {
            return Visited::Unknown(why.to_owned());
        };
        let mut set: std::collections::BTreeMap<_, _> =
            file_modules.iter().map(|(p, _)| (same_file_key(p.as_path()), None)).collect();
        let path = same_file_key(std::path::Path::new(file));
        set.remove(&path);
        let main = visit.map(|v| {
            for (p, h) in &v.imports {
                set.insert(same_file_key(p.as_path()), Some(*h));
            }
            set.insert(path.clone(), None);
            MainVisited {
                path,
                text_hash: v.text_hash,
                info: v.info.map(|info| Replayed { info, module_paths: module_paths_of(file_modules) }),
            }
        });
        Visited::Files { files: set, main }
    }
}

/// `rangeFileName` of each module of a load.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn module_paths_of(
    file_modules: &[(agda_utils::AbsolutePath, agda_syntax::top_level_module_name::TopLevelModuleName<()>)],
) -> Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, agda_utils::AbsolutePath)> {
    file_modules.iter().map(|(p, m)| (m.clone(), *p)).collect()
}

/// `setIncludeDirs`' include directories, as `sort` compares them: an
/// empty list is `["."]`, each made absolute against the base directory
/// (here the working directory, as [`crate::libraries::set_library_paths`]
/// resolves them) by `mkAbsolute`, whose `normalise` drops `.` components
/// and trailing separators but keeps `..`; `nubOn id`.  The primitive
/// library directory every list ends with is left out.
fn absolute_includes(inv: &Invocation) -> Vec<std::path::PathBuf> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("/"));
    let dot = [std::path::PathBuf::from(".")];
    let incs: &[std::path::PathBuf] = if inv.agda.include_paths.is_empty() { &dot } else { &inv.agda.include_paths };
    let mut out: Vec<std::path::PathBuf> = incs.iter().map(|p| cwd.join(p).components().collect()).collect();
    out.sort();
    out.dedup();
    out
}

/// `hashText` of a file's text as read now; `None` when it no longer reads
/// as text.
fn text_hash_now(p: &std::path::Path) -> Option<u64> {
    std::fs::read(p)
        .ok()
        .and_then(|b| agda_utils::utf8::decode_text(&b).map(|t| agda_utils::hash::hash_text(&t)))
}

impl PipelineLoader {
    pub fn new(program_name: String, base_args: Vec<String>, base: Invocation) -> PipelineLoader {
        let includes = absolute_includes(&base);
        PipelineLoader {
            program_name,
            base_args,
            base,
            highlighting: false,
            interactive: false,
            visited: Visited::NoLoad,
            last_argv: Vec::new(),
            import_info: std::collections::BTreeMap::new(),
            module_report: None,
            rejected_module_paths: Vec::new(),
            partial_log: None,
            stopped_before_checking: false,
            includes,
            includes_changed: false,
            decoded: std::collections::BTreeSet::new(),
            sink: None,
            hl_sink: None,
        }
    }

    /// `cmd_load'`'s options: `parseBackendOptions backends argv opts0`,
    /// where `opts0 = optionsOnReload` — the options the session started
    /// with — followed by `setCommandLineOptions'`.  `Err` is why they are
    /// not accepted.
    ///
    /// `optionsOnReload` is the command line's options with
    /// `optAbsoluteIncludePaths = []` (`AgdaTop.repl`), and what
    /// `setCommandLineOptions` stores keeps the command line's
    /// `optIncludePaths` and `optLibraries`, not `setLibraryPaths`'s: so
    /// every load, `argv` or not, resolves its library paths afresh
    /// (`setCommandLineOptions'`'s `setLibraryPaths`), from library files
    /// read in this load (`resetState` empties `stLibCache`).  An
    /// `.agda-lib` created, edited or deleted since the session started, or
    /// since the last load, is what this load sees.
    fn invocation(&self, argv: &[String]) -> Result<Invocation, String> {
        // Appending `argv` to the original command line and re-running the
        // parser is the same thing for this option table, where every flag
        // is a fold over the defaults in argument order.  `test/interaction`
        // uses this: 25 of the 465 scripts load with `["-i.","-i.."]` or
        // `["--ignore-interfaces"]`.
        #[cfg(not(feature = "libraries"))]
        if argv.is_empty() {
            return Ok(self.base.clone());
        }
        let mut args = self.base_args.clone();
        args.extend(argv.iter().cloned());
        match crate::options::parse(&self.program_name, &args) {
            // `cmd_load'` follows `parseBackendOptions backends argv opts0`
            // with `TCM.setCommandLineOptions' root`, which is where
            // `setLibraryPaths` runs.  The re-parse starts from the raw
            // command line, so the library include paths `main::run`
            // resolved for `self.base` are *not* in this value and have to
            // be resolved again — otherwise a load that carries its own
            // `argv` (25 of the 465 `test/interaction` scripts do) would
            // silently lose the project's `.agda-lib`.
            #[cfg(feature = "libraries")]
            Ok(mut i) => {
                crate::libraries::set_library_paths(&mut i)?;
                Ok(i)
            }
            #[cfg(not(feature = "libraries"))]
            Ok(i) => Ok(i),
            // Upstream is `typeError $ OptionError err`, a real Agda
            // error.  We do not have its `TypeError` rendering, so this is
            // the refusing arm rather than a diagnostic we made up.
            Err(e) => Err(format!(
                "the options this load carries ({}) are not accepted: {}",
                argv.join(" "),
                e.0
            )),
        }
    }

    /// `iHighlighting` of `file`, which the last load visited as an import
    /// whose text then hashed to `text_hash`.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream every interface records `iHighlighting`, so the visited
    /// import's is at hand.  Here only an interaction load that logs its
    /// highlighting computes it for its main module, so the module is loaded
    /// again as the main module of a load with the last load's options,
    /// highlighting on: answered from its interface when that recorded it
    /// (`crate::pipeline::replayed_interface`), and otherwise checked, once,
    /// which also writes an interface that records it.  Nothing that load
    /// leaves for the session is kept.
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
    fn import_highlighting(&mut self, file: &str, text_hash: u64) -> StoredHighlighting {
        let key = same_file_key(std::path::Path::new(file));
        // `parseSource` and `hashText (srcText src) == iSourceHash`.
        if text_hash_now(&key) != Some(text_hash) {
            return StoredHighlighting::NotVisited;
        }
        if let Some(r) = self.import_info.get(&key) {
            return StoredHighlighting::Visited(r.clone());
        }
        let mut inv = match self.invocation(&self.last_argv) {
            Ok(i) => i,
            Err(why) => return StoredHighlighting::Unknown(why),
        };
        inv.agda.input_file = Some(std::path::PathBuf::from(file));
        inv.ragda.interaction_load = true;
        inv.ragda.interaction_highlighting = true;
        // Not a load of the session's: no `-j` workers.
        inv.agda.parallel_checking = crate::options::Parallelism::Sequential;
        let drain = || {
            let _ = crate::take_running_info();
            let _ = crate::typecheck::take_highlighting();
            let _ = crate::warnings::take_interaction_warnings();
            let _ = crate::warnings::take_module_report();
        };
        drain();
        let out = crate::pipeline::run(&inv);
        drain();
        let replayed = crate::pipeline::take_replayed();
        let files = crate::pipeline::take_load_files();
        let visit = crate::pipeline::take_main_visit();
        let _ = crate::pipeline::take_loaded_on_success();
        let (hash, r) = match (out, replayed, files, visit) {
            (Outcome::Ok { .. }, Some(r), _, _) => {
                (r.text_hash, Replayed { info: r.info, module_paths: r.module_paths })
            }
            (Outcome::Ok { .. }, None, Some((_, fm)), Some(v)) => match v.info {
                Some(info) => (v.text_hash, Replayed { info, module_paths: module_paths_of(&fm) }),
                None => {
                    return StoredHighlighting::Unknown(
                        "loading this import again did not compute its iHighlighting".to_owned(),
                    )
                }
            },
            (Outcome::Ok { .. }, ..) => {
                return StoredHighlighting::Unknown(
                    "loading this import again recorded neither its interface nor its files".to_owned(),
                )
            }
            (Outcome::Goals(_), ..) => {
                return StoredHighlighting::Unknown(
                    "loading this import again left goals open, which the last load did not".to_owned(),
                )
            }
            (Outcome::Failed { .. }, ..) => {
                return StoredHighlighting::Unknown(
                    "loading this import again failed, which the last load did not".to_owned(),
                )
            }
            (Outcome::Unsupported { stage, detail }, ..) => {
                return StoredHighlighting::Unknown(format!(
                    "loading this import again: {}: {detail}",
                    stage.name()
                ))
            }
        };
        // Changed while it was read.
        if hash != text_hash {
            return StoredHighlighting::NotVisited;
        }
        self.import_info.insert(key, r.clone());
        StoredHighlighting::Visited(r)
    }

    /// `getInterface`'s `getStoredInterface` for the main module
    /// (`Imports.hs:851`): the module's interface is current, so the load is
    /// `loadDecodedModule` (reporting `iWarnings` when the interface is read
    /// from its file) and `highlightFromInterface i sf` (`Imports.hs:1170`),
    /// not a check.  Reached when the module's import image is current and
    /// no answer of an interaction load records its `iHighlighting`
    /// ([`crate::pipeline::take_needs_answer`]): typically a module the
    /// session checked as an import, then loaded itself.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream every interface records `iHighlighting` and `iWarnings`, an
    /// import's as the main module's.  Here only the answer an interaction
    /// load writes for its main module records them, so the module is
    /// checked once, as the main module of a load with these options and
    /// highlighting on, and nothing it prints or leaves is kept: that check
    /// writes the answer, and the load is then answered from it as upstream
    /// answers it from the interface (`crate::pipeline::replayed_interface`),
    /// the loaded-file cache untouched (upstream never reaches
    /// `createInterface`).  What the session held decoded before the check
    /// is put back, for the reports the answer prints.  The answer is kept
    /// for the load whatever the interface flags say (upstream's decoded
    /// interface answers under `--ignore-interfaces` too), and written when
    /// they allow it.  A load whose answer cannot be had that way (the check
    /// did not certify, or its answer records no `iHighlighting`) refuses.
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
    fn answer_from_import_image(&mut self, inv: &Invocation, reset_libraries: &dyn Fn()) -> Outcome {
        let refuse = |why: &str| Outcome::Unsupported {
            stage: crate::pipeline::Stage::TypeCheck,
            detail: format!(
                "the module's interface answers this load (getStoredInterface, highlightFromInterface), \
                 and this port's import image records no iHighlighting: {why}"
            ),
        };
        // The run stopped before it reported anything; a message it did
        // report may have gone out already.
        if crate::running_info_len() != 0 {
            return refuse("the load reported running info before its interface was found current");
        }
        let decoded = crate::imports::decoded_snapshot();
        crate::iface::clear_prepared_answer();
        let mut check = inv.clone();
        check.ragda.interaction_no_replay = true;
        check.ragda.interaction_prepare_answer = true;
        check.ragda.interaction_highlighting = true;
        check.ragda.interaction_interactive = false;
        // Not a load of the session's: no `-j` workers.
        check.agda.parallel_checking = crate::options::Parallelism::Sequential;
        crate::pipeline::set_highlight_sink(None);
        reset_libraries();
        // Not this load's check: nothing of it is traced either.
        let out = crate::without_trace(|| crate::pipeline::run(&check));
        let _ = crate::take_running_info();
        let _ = crate::typecheck::take_highlighting();
        let _ = crate::warnings::take_interaction_warnings();
        let _ = crate::warnings::take_module_report();
        let _ = crate::imports::take_report_events();
        let _ = crate::pipeline::take_scope_error_range();
        let _ = crate::pipeline::take_scope_failure_highlighting();
        let _ = crate::pipeline::take_interaction_error_warnings();
        let _ = crate::pipeline::take_load_pragma_status();
        let _ = crate::pipeline::take_load_files();
        let _ = crate::pipeline::take_main_visit();
        let _ = crate::pipeline::take_loaded_on_success();
        let _ = crate::pipeline::take_replayed();
        let _ = crate::pipeline::take_needs_answer();
        #[cfg(feature = "pragma-options")]
        crate::chase::reset_for_load();
        crate::imports::restore_decoded(decoded);
        // Upstream checked nothing: no import's `createInterfaceIsolated`
        // emptied the loaded-file cache's log.
        let _ = crate::take_import_checked();
        match out {
            Outcome::Ok { .. } => {
                reset_libraries();
                let mut again = inv.clone();
                again.ragda.interaction_require_replay = true;
                let out = crate::pipeline::run(&again);
                crate::iface::clear_prepared_answer();
                out
            }
            Outcome::Goals(_) => refuse("checking the module left goals open"),
            Outcome::Failed { .. } => refuse("checking the module failed"),
            Outcome::Unsupported { stage, detail } => {
                refuse(&format!("checking the module: {}: {detail}", stage.name()))
            }
        }
    }

    #[cfg(not(all(feature = "scope", feature = "typecheck", feature = "warnings")))]
    fn import_highlighting(&mut self, _file: &str, _text_hash: u64) -> StoredHighlighting {
        StoredHighlighting::Unknown("this build cannot load an import again".to_owned())
    }
}

impl FileLoader for PipelineLoader {
    fn set_highlighting(&mut self, on: bool) {
        self.highlighting = on;
    }

    fn set_interactive_highlighting(&mut self, on: bool) {
        self.interactive = on;
    }

    fn take_partial_highlighting(&mut self) -> Option<agda_tc::interaction::highlighting::HighlightLog> {
        self.partial_log.take()
    }

    fn imports_checked(&mut self) -> bool {
        crate::take_import_checked()
    }

    fn stopped_before_checking(&mut self) -> bool {
        self.stopped_before_checking
    }

    fn cache_reset(&mut self) -> bool {
        self.includes_changed
    }

    /// `callBackend "HTML"` (`crate::html::compile`) after the load of
    /// `file`, under the load's options.  The backend's own flags are the
    /// session's: `cmd_load'` parses `argv` with `parseBackendOptions` but
    /// keeps only the `CommandLineOptions` half (`(_, opts)`), so an
    /// `--html-dir` in `argv` changes nothing.
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
    fn compile(
        &mut self,
        backend: agda_driver::interaction::base::CompilerBackend,
        file: &str,
        argv: &[String],
    ) -> Result<Vec<(i32, String)>, String> {
        if backend.backend_name().as_str() != "HTML" {
            return Err(format!("the {backend} backend is not ported"));
        }
        let mut inv = self.invocation(argv)?;
        inv.html = self.base.html.clone();
        let logs = crate::html::compile(&inv, std::path::Path::new(file))?;
        // `reportS "html" 1`: `displayDebugMessage`'s `Resp_RunningInfo 1`.
        Ok(logs.into_iter().map(|l| (1, l)).collect())
    }

    fn take_running_info(&mut self) -> Vec<(i32, String)> {
        crate::take_running_info()
            .into_iter()
            .map(|(level, msg)| (level as i32, msg))
            .collect()
    }

    fn take_running_info_reports(&mut self) -> Vec<(i32, String, bool)> {
        crate::take_running_info_kinds()
            .into_iter()
            .map(|(level, msg, kind)| (level as i32, msg, kind == crate::InfoKind::Report))
            .collect()
    }

    fn take_module_report(&mut self) -> Option<ModuleReport> {
        self.module_report.take()
    }

    fn take_rejected_module_paths(
        &mut self,
    ) -> Vec<(agda_syntax::top_level_module_name::boot::TopLevelModuleName<()>, agda_utils::AbsolutePath)> {
        std::mem::take(&mut self.rejected_module_paths)
    }

    fn set_running_info_sink(&mut self, sink: Option<agda_driver::interaction::interaction_top::RunningInfoSink>) {
        self.sink = sink;
    }

    fn set_highlight_sink(&mut self, sink: Option<agda_tc::interaction::highlighting::HighlightSink>) {
        self.hl_sink = sink;
    }

    fn stored_highlighting(&mut self, file: &str) -> StoredHighlighting {
        let key = same_file_key(std::path::Path::new(file));
        let import_hash = match &self.visited {
            Visited::NoLoad => return StoredHighlighting::NotVisited,
            Visited::Unknown(why) => return StoredHighlighting::Unknown(why.clone()),
            Visited::Files { files, .. } if !files.contains_key(&key) => return StoredHighlighting::NotVisited,
            Visited::Files { main: Some(m), .. } if m.path == key => {
                // `parseSource` and `hashText (srcText src) == iSourceHash`.
                // A file that no longer reads as text has changed.
                if text_hash_now(&key) != Some(m.text_hash) {
                    return StoredHighlighting::NotVisited;
                }
                return match &m.info {
                    Some(r) => StoredHighlighting::Visited(r.clone()),
                    None => StoredHighlighting::Unknown(
                        "the last load visited this module but did not compute its iHighlighting".to_owned(),
                    ),
                };
            }
            Visited::Files { files, .. } => files.get(&key).copied().flatten(),
        };
        match import_hash {
            Some(h) => self.import_highlighting(file, h),
            None => StoredHighlighting::Unknown(
                "the last load did not record the text it read this import with".to_owned(),
            ),
        }
    }

    fn load(&mut self, file: &str, argv: &[String]) -> LoadResult {
        // `cmd_load'`'s `resetState`: whatever this load does not get to
        // record, nothing earlier survives it.
        // A load that fails restores what this replaces.
        let previous = (
            std::mem::replace(
                &mut self.visited,
                Visited::Unknown("the last load stopped before it recorded the modules it visited".to_owned()),
            ),
            std::mem::replace(&mut self.last_argv, argv.to_vec()),
            std::mem::take(&mut self.import_info),
        );
        // Nothing of what the last load left for the loaded-file cache
        // ([`FileLoader::imports_checked`] and the rest), including when this
        // one stops at its options.
        self.stopped_before_checking = false;
        self.includes_changed = false;
        let _ = crate::take_import_checked();
        // `resetState` empties `stLibCache` before `setCommandLineOptions'`
        // reads a library file: nothing an earlier load read of one is used.
        #[cfg(feature = "libraries")]
        {
            let _ = crate::libraries::take_library_warnings();
            crate::libraries::clear_lib_cache();
        }
        // `cmd_load'`'s options ([`PipelineLoader::invocation`]).
        let mut inv = match self.invocation(argv) {
            Ok(i) => i,
            Err(detail) => {
                // `setCommandLineOptions'` failed: `typeCheckMain` never ran.
                self.stopped_before_checking = true;
                return LoadResult::Undecided { detail };
            }
        };
        inv.agda.input_file = Some(std::path::PathBuf::from(file));
        inv.ragda.interaction_load = true;
        inv.ragda.interaction_highlighting = self.highlighting;
        inv.ragda.interaction_interactive = self.highlighting && self.interactive;
        inv.ragda.interaction_probe_import_image = true;
        // `-j`: the load's options say whether (`wantsParallelChecking`),
        // the process's how many at once.
        inv.ragda.process_parallelism = Some(self.base.agda.parallel_checking);
        // Nothing of an earlier load's `-j` workers.
        #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
        crate::chase::reset_for_load();
        // `resetState` starts the load with an empty `stLibCache`, so the
        // main file's `parseSource` reads its project's library file, and
        // raises its warnings, first; `setCommandLineOptions'` reads the
        // library files after it ([`PipelineLoader::invocation`] read them
        // before).  `crate::pipeline::library_warnings` sorts them out.
        #[cfg(feature = "libraries")]
        let library_warnings = {
            let set = crate::libraries::take_library_warnings();
            crate::libraries::clear_lib_cache();
            crate::libraries::restore_library_warnings(set.clone());
            set
        };
        // Nothing an earlier load left unreported belongs to this one, nor
        // any highlighting an earlier load logged and left untaken.
        let _ = crate::take_running_info();
        let _ = crate::typecheck::take_highlighting();
        self.partial_log = None;
        let _ = crate::warnings::take_interaction_warnings();
        let _ = crate::warnings::take_module_report();
        #[cfg(feature = "scope")]
        let _ = crate::imports::take_report_events();
        self.module_report = None;
        #[cfg(all(feature = "scope", feature = "typecheck"))]
        let _ = crate::pipeline::take_scope_error_range();
        let _ = crate::pipeline::take_scope_failure_highlighting();
        #[cfg(all(feature = "scope", feature = "typecheck"))]
        let _ = crate::pipeline::take_interaction_error_warnings();
        #[cfg(all(feature = "scope", feature = "typecheck"))]
        let _ = crate::pipeline::take_load_pragma_status();

        // Its running info goes to the editor as it becomes final, and so
        // does its highlighting, behind it.
        #[cfg(all(feature = "scope", feature = "typecheck"))]
        crate::pipeline::set_highlight_sink(self.hl_sink.take());
        // `setIncludeDirs`: `when (sort oldIncs /= sort incs) resetAllState`.
        let includes = absolute_includes(&inv);
        let includes_changed = includes != self.includes;
        crate::pipeline::set_includes_changed(includes_changed);
        let outcome = match self.sink.take() {
            Some(mut sink) => crate::with_running_info_sink(
                Box::new(move |level, msg, kind| sink(level as i32, msg, kind == crate::InfoKind::Report)),
                || crate::pipeline::run(&inv),
            ),
            None => crate::pipeline::run(&inv),
        };
        #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
        let outcome = if let Some(loaded) = crate::pipeline::take_needs_answer() {
            // Each run starts from the library state this load started from.
            let reset_libraries = move || {
                #[cfg(feature = "libraries")]
                {
                    let _ = crate::libraries::take_library_warnings();
                    crate::libraries::clear_lib_cache();
                    crate::libraries::restore_library_warnings(library_warnings.clone());
                }
            };
            let out = self.answer_from_import_image(&inv, &reset_libraries);
            // A refusal: upstream's load never reached `createInterface`, so
            // the loaded-file cache stays as it was, and it left the module
            // and its cone decoded (`storeDecodedModule`): a later load
            // reports none of them again.
            if matches!(out, Outcome::Unsupported { .. }) {
                self.stopped_before_checking = true;
                crate::imports::restore_decoded(loaded);
            }
            out
        } else {
            outcome
        };
        // The persistent state keeps them, whether the load succeeds or not.
        if crate::pipeline::includes_set() {
            self.includes = includes;
            self.includes_changed = includes_changed;
        }
        // A library file the load read raised a warning (`libToTCM`) that the
        // load did not raise as one (it stopped before its type checking
        // took them up), which the load's report and buffers list.
        #[cfg(all(feature = "libraries", feature = "warnings"))]
        {
            use agda_driver::interaction::options::warnings::WarningName;
            let lib: Vec<String> =
                crate::libraries::take_library_warnings().iter().map(ToString::to_string).collect();
            if !lib.is_empty()
                && crate::warnings::warning_mode(&inv.agda.pragma_options).contains(WarningName::LibUnknownField)
            {
                let _ = crate::warnings::take_module_report();
                return LoadResult::Undecided {
                    detail: format!(
                        "a library file raised a warning, which the load reports and this port does \
                         not raise as a warning: {}",
                        lib.join("; ")
                    ),
                };
            }
        }
        match outcome {
            Outcome::Failed { text, .. } => {
                if let Some(why) = load_error_not_rendered(&text) {
                    // An error, only not rendered: one raised before the
                    // loaded module's type checking requested no highlighting
                    // log (`crate::pipeline` requests it once scope checking
                    // is done, with highlighting on).
                    self.partial_log = crate::typecheck::take_highlighting();
                    self.stopped_before_checking = self.highlighting && self.partial_log.is_none();
                    return LoadResult::Undecided { detail: why };
                }
                let jump_to = jump_target(&text);
                // `handleCommand` answers a failed command with the state
                // from before it (`putTC oldState`), keeping only the
                // persistent state: `stVisitedModules` is the earlier load's.
                #[cfg(all(feature = "scope", feature = "typecheck"))]
                {
                    if let Some((_, files)) = crate::pipeline::take_load_files() {
                        self.rejected_module_paths = files.into_iter().map(|(p, m)| (m, p)).collect();
                    }
                    let _ = crate::pipeline::take_main_visit();
                }
                (self.visited, self.last_argv, self.import_info) = previous;
                #[cfg(all(feature = "scope", feature = "typecheck"))]
                let (error_range, warnings, pragma_status) = (
                    crate::pipeline::take_scope_error_range(),
                    crate::pipeline::take_interaction_error_warnings().into_iter().collect(),
                    crate::pipeline::take_load_pragma_status(),
                );
                #[cfg(not(all(feature = "scope", feature = "typecheck")))]
                let (error_range, warnings, pragma_status) = (None, Vec::new(), None);
                // `-Werror`'s `NonFatalErrors`: `getRange e` is where the
                // warning was raised, not what its header prints.
                let jump_to = if agda_driver::interaction::interaction_top::werror_rejection(&text) {
                    error_range.as_ref().and_then(|r| {
                        Some((r.file().path()?.as_str().to_owned(), r.start()?.pos))
                    })
                } else {
                    jump_to
                };
                LoadResult::Rejected {
                    message: text,
                    jump_to,
                    highlighting: crate::typecheck::take_highlighting(),
                    warnings,
                    error_range,
                    warning_highlighting: crate::pipeline::take_scope_failure_highlighting(),
                    pragma_status,
                }
            }
            Outcome::Unsupported { stage, detail } => {
                self.partial_log = crate::typecheck::take_highlighting();
                LoadResult::Undecided { detail: format!("{}: {detail}", stage.name()) }
            }
            // `Verdict::Goals`, rendered by `pipeline::render_goals`.  The
            // warnings of such a load are printed inside the goal buffer
            // under `———— Warnings ———` (`formatWarningsAndErrors`), from the
            // rendering the batch success report prints
            // ([`interaction_warnings`]).
            Outcome::Goals(mut g) => {
                self.module_report = crate::warnings::take_module_report().map(ModuleReport::Checked);
                // `prettyTCWarnings` joins them with one newline
                // (`crate::warnings::interaction_rendering`), as the
                // run rendered them.
                let warnings = match crate::warnings::take_interaction_warnings() {
                    Some(s) if !s.trim().is_empty() => vec![s.trim().to_owned()],
                    _ => interaction_warnings(&g.warnings),
                };
                // Both blocks are kept for the listings that follow
                // (`loaded::LoadWarnings`).
                let error_blocks = std::mem::take(&mut g.error_blocks);
                let rerender = g.rerender_warnings.take().map(|r| r.0);
                // A module left with unsolved constraints keeps its state as
                // well: the goal listings that follow re-print the
                // `———— Error ———` block from the live constraints
                // (`Loaded::metas`), and a goal's context, whose
                // `———— Constraints ———` section is not rendered, refuses
                // while any is live (`check_goal_sections`).
                let highlighting = crate::typecheck::take_highlighting();
                let files = crate::pipeline::take_load_files();
                let visit = crate::pipeline::take_main_visit();
                self.visited = Visited::of_load(file, files.as_ref(), visit, "the last load recorded no files");
                let give_hl = loaded::GiveHlContext::of_load(files);
                let loaded = g.state.take().map(|state| {
                    LoadedHandle(Box::new(loaded::Loaded::new(state, warnings.clone(), error_blocks, rerender, give_hl)))
                });
                let mut goals = g.visible;
                goals.extend(g.hidden);
                LoadResult::Goals {
                    goals,
                    interaction_points: g
                        .interaction_points
                        .into_iter()
                        .map(|i| agda_syntax::common::InteractionId(i as _))
                        .collect(),
                    warnings,
                    errors: g.errors,
                    module: None,
                    loaded,
                    highlighting,
                }
            }
            // The success arm.  `pipeline::run` reaches it only through
            // `Verdict::Checked` *and* `certifiable`, so the module half of the
            // answer is already evidenced; `no_interaction_points` supplies
            // the other half.  See the module docs.
            Outcome::Ok { stdout } => match no_interaction_points(file) {
                Err(why) => LoadResult::Undecided { detail: why },
                // Answered from the module's interface: its highlighting and
                // warnings as recorded, and the state the commands that
                // follow need checked for when one of them asks.
                #[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
                Ok(()) if crate::pipeline::replayed_pending() => {
                    let r = crate::pipeline::take_replayed().expect("replayed_pending");
                    let mut files: std::collections::BTreeMap<_, _> = r
                        .module_paths
                        .iter()
                        .map(|(_, p)| (same_file_key(p.as_path()), None))
                        .collect();
                    for (p, h) in &r.import_hashes {
                        files.insert(same_file_key(p), Some(*h));
                    }
                    let main_key = same_file_key(std::path::Path::new(file));
                    // Read from its interface file, unless the session holds
                    // it decoded already.
                    let report = crate::warnings::take_module_report();
                    // Decoded already: a main module of an earlier load, or
                    // an import the session checked or loaded
                    // (`getDecodedModule`, `Imports.hs:1066`).
                    let held = crate::imports::decoded_source(&main_key, r.text_hash);
                    let first = self.decoded.insert((main_key.clone(), r.text_hash));
                    if first && !held {
                        // `loadDecodedModule` then reaches each import,
                        // which reports as it is read unless the session
                        // holds it decoded: after this module's report.
                        let imports: Vec<String> =
                            r.import_reports.iter().filter_map(|(_, _, m)| m.clone()).collect();
                        if imports.is_empty() {
                            self.module_report = report.map(ModuleReport::Loaded);
                        } else {
                            for m in report.into_iter().chain(imports) {
                                crate::push_running_report(m);
                            }
                        }
                    }
                    // `storeDecodedModule`: the whole cone is now decoded.
                    crate::imports::store_decoded_source(&main_key, r.text_hash);
                    for (p, h, _) in &r.import_reports {
                        crate::imports::store_decoded_source(p, *h);
                    }
                    for (p, h) in &r.import_hashes {
                        crate::imports::store_decoded_source(p, *h);
                    }
                    files.insert(main_key, None);
                    self.visited = Visited::Files {
                        files,
                        main: Some(MainVisited {
                            path: same_file_key(std::path::Path::new(file)),
                            text_hash: r.text_hash,
                            info: Some(Replayed {
                                info: r.info.clone(),
                                module_paths: r.module_paths.clone(),
                            }),
                        }),
                    };
                    let warnings = match crate::warnings::take_interaction_warnings() {
                        Some(s) if !s.trim().is_empty() => vec![s.trim().to_owned()],
                        _ => Vec::new(),
                    };
                    let mut again = inv.clone();
                    again.ragda.interaction_no_replay = true;
                    // The cone's images are current: no `-j` workers.
                    again.agda.parallel_checking = crate::options::Parallelism::Sequential;
                    again.ragda.interaction_highlighting = false;
                    // Nothing on disk changes: the interfaces this answer
                    // was read from stay as they are.
                    again.ragda.option_words.push("--no-write-interfaces".to_owned());
                    let kept = warnings.clone();
                    let kept_for_errors = warnings.clone();
                    let build = Box::new(move || -> Option<loaded::Loaded> {
                        let out = crate::pipeline::run(&again);
                        let _ = crate::take_running_info();
                        let _ = crate::typecheck::take_highlighting();
                        let _ = crate::warnings::take_interaction_warnings();
                        let _ = crate::warnings::take_module_report();
                        let state = match out {
                            Outcome::Ok { .. } => crate::pipeline::take_loaded_on_success(),
                            _ => None,
                        };
                        let give_hl = loaded::GiveHlContext::of_load(crate::pipeline::take_load_files());
                        state.map(|s| loaded::Loaded::new(s, kept, Vec::new(), None, give_hl))
                    });
                    LoadResult::Checked {
                        warnings,
                        module: None,
                        loaded: Some(LoadedHandle(Box::new(loaded::Deferred::new(
                            build,
                            r.show,
                            r.module_paths.clone(),
                            kept_for_errors,
                        )))),
                        highlighting: None,
                        replayed: Some(agda_driver::interaction::interaction_top::Replayed {
                            info: r.info,
                            module_paths: r.module_paths,
                        }),
                    }
                }
                Ok(()) => {
                    // The same set, joined as the buffer joins it
                    // (`prettyTCWarnings`), when the run rendered one.
                    let warnings = match crate::warnings::take_interaction_warnings() {
                        Some(s) if !s.trim().is_empty() => vec![s.trim().to_owned()],
                        _ => interaction_warnings(&stdout),
                    };
                    self.module_report = crate::warnings::take_module_report().map(ModuleReport::Checked);
                    let highlighting = crate::typecheck::take_highlighting();
                    let files = crate::pipeline::take_load_files();
                    let visit = crate::pipeline::take_main_visit();
                    self.visited = Visited::of_load(file, files.as_ref(), visit, "the last load recorded no files");
                    if let Visited::Files { main: Some(m), .. } = &self.visited {
                        self.decoded.insert((m.path.clone(), m.text_hash));
                        // A later load that imports it finds it decoded.
                        crate::imports::store_decoded_source(&m.path, m.text_hash);
                    }
                    let give_hl = loaded::GiveHlContext::of_load(files);
                    let kept = warnings.clone();
                    LoadResult::Checked {
                        warnings,
                        module: None,
                        loaded: crate::pipeline::take_loaded_on_success().map(|state| {
                            LoadedHandle(Box::new(loaded::Loaded::new(state, kept, Vec::new(), None, give_hl)))
                        }),
                        highlighting,
                        replayed: None,
                    }
                }
            },
        }
    }
}

/// The warnings of a successful load, for `Info_AllGoalsWarnings`.
///
/// The batch success report (`crate::warnings::on_success`) prints the
/// benign warnings twice — once as the module finishes
/// (`reportWarningsForModule`) and once more after
/// `delimiter "All done; warnings encountered"` (`printAccumulatedWarnings`,
/// `Agda.Main`).  An interaction load sends the first as running info
/// (`crate::warnings::settle_module_report`, [`ModuleReport`]) and has no
/// second: `Cmd_metas` shows the warnings once, in the `*All Warnings*`
/// buffer.  So the block after the delimiter is the list.
fn interaction_warnings(stdout: &str) -> Vec<String> {
    const DELIM: &str = "———— All done; warnings encountered";
    let body = match stdout.find(DELIM) {
        Some(i) => match stdout[i..].find('\n') {
            Some(j) => &stdout[i + j..],
            None => "",
        },
        None => stdout,
    };
    let body = body.trim();
    if body.is_empty() {
        vec![]
    } else {
        vec![body.to_owned()]
    }
}

/// Proof obligation for [`LoadResult::Checked`]: the file has no interaction
/// points.
///
/// # Why this is a text scan and not a parse
///
/// `Agda.Syntax.Parser.Lexer` has exactly two rules that make an interaction
/// point:
///
/// ```text
/// <0,code> "{!"           { hole }
/// <0,code> "?"            { symbol SymQuestionMark }
/// ```
///
/// so every interaction point in a source file *contains* one of the two
/// substrings `{!` and `?`.  The converse does not hold — a `?` in a name
/// (`is-decidable?`), a comment, a string literal or literate prose is not a
/// hole — and in library code it often fails: 180 of 1420 library modules
/// sampled (2026-11-28) were refused on it, none with a hole.  So a text
/// that contains either spelling is then lexed ([`lexes_a_hole`]), and only
/// a `SymQuestionMark` token refuses; anything the lexer does not take, or a
/// literate file under either Markdown reading, still refuses.
///
/// # What it does not cover, and why that is sound
///
/// Holes in an *imported* module are not visible here, and this scan does not
/// walk the loaded cone.
///
/// The argument that used to stand here was that they cannot arise, because
/// `certifiable`'s `D::Import` arm refused a module with any import at all,
/// so the file *was* the whole load.  **That is no longer true**: the import
/// cone has been discharged and `ragda File.agda` exits 0 on a module with
/// imports (`test/interaction/BeforeSpaces` is the measured instance).  The
/// conclusion survives, but for a different reason, and the different reason
/// is the one to rely on:
///
/// * This function is never reached for a load whose cone has a hole in it.
///   It is called only on `Outcome::Ok`, which needs a
///   `Verdict::Checked` certificate, whose `checkSolvedMetas` row counts
///   unsolved interaction *points* over everything the load checked — and a
///   `?` anywhere in the cone leaves one, because the scope checker registers
///   a point per `?` and `getInteractionMetas` never looks at the
///   instantiation.  So the case this scan would have to catch cannot occur:
///   the load has already been refused.
///   `scripts/interaction-oracle.sh`'s `RejHoleInImportedModule` is the
///   must-fail that holds this, and it is checked against `agda` 2.9.0, which
///   refuses that load too.
/// * What the scan therefore adds is a second, independent reason for the
///   *file* half of the answer, one that does not depend on any of the
///   above — a `String::find` over the text the user is looking at.  Two
///   independent reasons to say `'()` are worth more than one.
///
/// Asserted by `interaction_load_does_not_certify_a_file_with_a_hole` in
/// `tests` for the single-file half, and by the oracle for the cone.
fn no_interaction_points(file: &str) -> Result<(), String> {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        // A file the front end just read and we cannot: report "cannot say"
        // rather than assume the good case.
        Err(e) => {
            return Err(format!(
                "the loaded file could not be re-read to check it for holes: {e}"
            ))
        }
    };
    if let Some(what) = hole_marker(&text).filter(|_| lexes_a_hole(file, &text)) {
        return Err(format!(
            "the module type checked, but the file contains `{what}` and this \
             port registers and counts interaction points without enumerating \
             them, so it cannot say what the goal list is"
        ));
    }
    Ok(())
}

/// Does the lexer make an interaction point of anything in this file?  Asked
/// only when [`hole_marker`] found one of the two spellings somewhere in the
/// text, which in a library module is mostly a `?` inside a name
/// (`is-decidable?`), a comment, a string or the prose of a literate file —
/// none of them a hole.
///
/// Both lexer rules make `TokSymbol SymQuestionMark` (`hole` returns it for
/// `{! … !}` too), so the question is whether that token occurs in the code.
/// The code is what `parseFile` hands the lexer: the file itself, or for a
/// literate file its `illiterate` code layers.  A Markdown file is lexed
/// under both readings of `--md-only-agda-blocks`, so that the answer does
/// not depend on which one this load used; and anything that does not lex,
/// or a file of no known extension, counts as having a hole.  Every failure
/// is the "cannot say" answer.
///
/// That this is the same lexer the scope checker's interaction points come
/// from does not cost the second reason its independence from the
/// certificate: what the certificate counts is the scope checker's and type
/// checker's interaction metas, and what this reads is the token stream
/// alone.
fn lexes_a_hole(file: &str, text: &str) -> bool {
    #[cfg(feature = "scope")]
    {
        use agda_syntax::parser::literate;
        use agda_syntax::parser::tokens::{Symbol, Token};
        let codes: Vec<String> = if file.ends_with(".agda") {
            vec![text.to_owned()]
        } else {
            let mut v = Vec::new();
            for md_only in [false, true] {
                let ps = literate::literate_processors(md_only);
                let Some((_, (p, _))) = ps.iter().find(|(e, _)| file.ends_with(e.as_str())) else {
                    return true;
                };
                v.push(literate::illiterate(&p(agda_syntax::position::Position::START, text)));
            }
            v
        };
        for code in &codes {
            let lexer = agda_syntax::parser::lexer::Lexer::new(
                agda_syntax::position::SrcFile::NONE,
                code,
                agda_syntax::parser::monad::ParseFlags { keep_comments: false },
            );
            let Ok(tokens) = agda_syntax::parser::grammar::tokens_parser(lexer) else {
                return true;
            };
            if tokens.iter().any(|t| matches!(t, Token::TokSymbol(Symbol::SymQuestionMark, _))) {
                return true;
            }
        }
        false
    }
    #[cfg(not(feature = "scope"))]
    {
        let _ = (file, text);
        true
    }
}

/// The first of the two hole spellings that occurs in `text`, if either does.
fn hole_marker(text: &str) -> Option<&'static str> {
    let q = text.find('?');
    let h = text.find("{!");
    match (q, h) {
        (None, None) => None,
        (Some(_), None) => Some("?"),
        (None, Some(_)) => Some("{!"),
        (Some(a), Some(b)) => Some(if a <= b { "?" } else { "{!" }),
    }
}

/// `tellEmacsToJumpToError`'s argument, recovered from the rendered message.
///
/// # Deviation from the Haskell original
///
/// Upstream takes `getRange e` off the `TCErr` itself and reads `posPos` out
/// of its start position.  [`Outcome::Failed`] carries only the rendered text,
/// so we read the location back out of the `PATH:LINE.COL...:` prefix that
/// [`crate::report::Diagnostic`] wrote there, and convert line/column into the
/// character offset Agda counts (from 1).  The round trip is exact whenever
/// the prefix is exact, and yields `None` — upstream's answer for a rangeless
/// error — whenever it is not.
///
pub(crate) fn jump_target(rendered: &str) -> Option<(String, u32)> {
    jump_target_(rendered)
}

/// Is a batch rejection one whose interaction answer is *not* the batch
/// error in an `*Error*` buffer?  `Some(why)` refuses the load.
///
/// * An **error warning** (`errorWarnings`, `Interaction/Options/
///   Warnings.hs:166`) does not abort an interaction load: upstream finishes
///   the load and lists it under `*All Errors*` / `*All Goals, Errors*`
///   (`test/interaction/Issue639`, `Issue1169`, `Issue8139`), where the
///   batch run (`--interaction` aside) exits with it as an error.  And this
///   port's `[TerminationIssue]` is a bare tag, with the first real error
///   of the module possibly elsewhere (`Issue3416`).
/// * A `[ClashingDefinition]` printed without its body: the one upstream
///   raises with a "Perhaps you meant to write" hint (#4435), which is not
///   rendered, or one whose previous definition is not located by path.
fn load_error_not_rendered(rendered: &str) -> Option<String> {
    const NOT_RENDERED: &[&str] = &[
        // `errorWarnings`.
        "CoverageIssue",
        "InvalidCharacterLiteral",
        "MissingDefinitions",
        "MissingDataDeclaration",
        "NotAllowedInMutual",
        "NotStrictlyPositive",
        "ConstructorDoesNotFitInData",
        "OverlappingTokensWarning",
        "PragmaCompiled",
        "RecursiveRecordNeedsInductivity",
        "SafeFlagPostulate",
        "SafeFlagPragma",
        "SafeFlagNonTerminating",
        "SafeFlagTerminating",
        "SafeFlagWithoutKFlagPrimEraseEquality",
        "SafeFlagNoPositivityCheck",
        "SafeFlagPolarity",
        "SafeFlagNoUniverseCheck",
        "SafeFlagInjective",
        "SafeFlagNoCoverageCheck",
        "TerminationIssue",
        "TooManyArgumentsToSort",
        "UnsolvedMetaVariables",
        "UnsolvedInteractionMetas",
        "UnsolvedConstraints",
        "InfectiveImport",
        "CoInfectiveImport",
        "RewriteNonConfluent",
        "RewriteMaybeNonConfluent",
        "RewriteAmbiguousRules",
        "RewriteMissingRule",
        "LocalRewriteOutsideTelescope",
        "InferredLocalRewrite",
        "TopLevelPolarity",
        "MismatchedBrackets",
        "HiddenNotInArgumentPosition",
        "InstanceNotInArgumentPosition",
        "MacroInLetBindings",
        "AbstractInLetBindings",
        "IllegalDeclarationInDataDefinition",
        "UnknownNamesInFixityDecl",
        "UnknownNamesInPolarityPragmas",
    ];
    let lines: Vec<&str> = rendered.lines().collect();
    for (i, l) in lines.iter().enumerate() {
        if l.ends_with("error: [ClashingDefinition]")
            && !lines.get(i + 1).is_some_and(|n| n.starts_with("Multiple definitions of"))
        {
            return Some(
                "the load fails with error: [ClashingDefinition], whose body (a hint, or a \
                 previous definition not located by path) is not rendered"
                    .to_owned(),
            );
        }
    }
    // The nicifier's `unsafeDeclarationWarning`s (`Concrete/Definitions/
    // Errors.hs:282-296`) are *not* deferred under `--safe`: `niceDecls`
    // partitions them out and raises them as an error on the spot, so the
    // interaction load answers `*Error*` exactly as the batch run does
    // (`scripts/load-warnings-oracle.sh`'s `PassSafeNonTerminating`).  Only a
    // lone one: upstream raises the ones of a single `niceDecls` call, where
    // this port reports every one of the module (`test/Fail/Issue2250-2`).
    const RAISED_BY_NICE_DECLS: &[&str] = &[
        "SafeFlagInjective",
        "SafeFlagNoCoverageCheck",
        "SafeFlagNoPositivityCheck",
        "SafeFlagNoUniverseCheck",
        "SafeFlagNonTerminating",
        "SafeFlagPolarity",
        "SafeFlagTerminating",
    ];
    let errors = rendered.lines().filter(|l| l.contains("error: [")).count();
    for line in rendered.lines() {
        let Some((_, rest)) = line.split_once("error: [") else {
            continue;
        };
        let Some((tag, _)) = rest.split_once(']') else {
            continue;
        };
        if errors == 1 && RAISED_BY_NICE_DECLS.contains(&tag) {
            continue;
        }
        if NOT_RENDERED.contains(&tag) {
            return Some(format!(
                "the load fails with error: [{tag}], which an interaction load does not \
                 report as this error (an error warning is listed under *All Errors* \
                 after the load completes, or the rendering differs from agda's)"
            ));
        }
    }
    None
}

fn jump_target_(rendered: &str) -> Option<(String, u32)> {
    let first = rendered.lines().next()?;
    // `instance HasRange ParseError`'s `ReadFileError{}` arm is
    // `posToRange p p where p = startPos (Just errPath)`, i.e. the very start
    // of the file that could not be read — which has no `LINE.COL` prefix to
    // parse, because `pretty ReadFileError` prints the path as prose.  See
    // `crate::report::cannot_read_file` for the exact shape, and
    // `test/interaction/FileNotFound` for the golden.
    if let Some(path) = first.strip_prefix("Cannot read file ") {
        return Some((path.to_owned(), 1));
    }
    // `PATH:LINE.COL`, then optionally `-...`, then `: error: [Name]`.  The
    // path may contain colons on some systems, so split at the *last* colon
    // that is followed by a digit-dot-digit.
    let head = first.split(": error:").next()?;
    let (path, pos) = head.rsplit_once(':')?;
    let (line, col) = pos.split_once('.')?;
    // A multi-line range prints `LINE.COL-LINE.COL`; a same-line one prints
    // `LINE.COL-COL`.  Either way the start is what we want.
    let col = col.split('-').next()?;
    let line: u32 = line.parse().ok()?;
    let col: u32 = col.parse().ok()?;
    // Read as upstream's `readTextFile` reads it (`Utils/IO/UTF8.hs:70`): BOM
    // stripped, every line separator normalised to `\n`, so a CRLF file
    // counts each line break once (`test/interaction/Issue6398`).
    let text = agda_utils::utf8::decode_text(&std::fs::read(path).ok()?)?;
    Some((path.to_owned(), char_offset(&text, line, col)))
}

/// The 1-based character offset of `line`/`col` (both 1-based) in `text`.
///
/// `Agda.Syntax.Position`'s `posPos` counts characters, not bytes, and starts
/// at 1; `startPos` is `Pn _ 1 1 1`.
fn char_offset(text: &str, line: u32, col: u32) -> u32 {
    let mut pos: u32 = 1;
    let mut l: u32 = 1;
    for c in text.chars() {
        if l == line {
            return pos + (col - 1);
        }
        if c == '\n' {
            l += 1;
        }
        pos += 1;
    }
    pos
}

/// Run the interactor the command line asked for.  Returns the process's exit
/// code.
///
/// `mimicGHCi`/`jsonREPL` read commands until end of input, so this returns
/// when stdin closes or a `Cmd_exit` arrives.
pub fn run(
    program_name: &str,
    args: &[String],
    inv: &Invocation,
    json: bool,
) -> i32 {
    // `Cmd_show_version` reports the Agda version the protocol implements, not
    // this port's own version: the Emacs mode compares it against what it
    // expects to talk to, and `crate::AGDA_VERSION` is the release this port
    // tracks.  `ragda --version` still says `Ragda version 0.1.0` on the first
    // line, so nothing here hides which binary is running.
    let mut session = Session::new(crate::AGDA_VERSION);
    // `optMdOnlyAgdaBlocks`, which `generateTokenInfoFromSource` reads.
    session.md_only_agda_blocks = inv.agda.md_only_agda_blocks;
    // `wantBufferHighlighting`.
    session.buffer_highlighting =
        !matches!(inv.agda.diagnostics_colour, crate::options::DiagnosticsColours::NeverColour);
    let mut loader =
        PipelineLoader::new(program_name.to_owned(), args.to_vec(), inv.clone());
    // `optExitOnError`, which `interact'` and `handleErr` read.
    let exit_on_error = inv.agda.exit_on_error;

    let outcome = if json {
        agda_top::json_repl(&mut session, &mut loader, exit_on_error)
    } else {
        agda_top::mimic_ghci(&mut session, &mut loader, exit_on_error)
    };

    match outcome {
        Ok(agda_top::Outcome::Done) => crate::exit_code::SUCCESS,
        // `interact'`: a line `parseIOTCM` rejects.
        Ok(agda_top::Outcome::CommandError) => {
            crate::exit_code::AgdaError::CommandError.to_int()
        }
        // `handleErr`.
        Ok(agda_top::Outcome::TCMError) => crate::exit_code::AgdaError::TCMError.to_int(),
        // The transcript already carries the refusal; the exit code must not
        // claim the verdict `handleErr` would have exited with.
        Ok(agda_top::Outcome::Unimplemented) => {
            eprintln!(
                "{}",
                crate::pipeline::unimplemented_line(
                    crate::pipeline::Stage::TypeCheck,
                    "an interaction command this port cannot answer, under --interaction-exit-on-error",
                )
            );
            crate::exit_code::RagdaError::Unimplemented.to_int()
        }
        // A broken pipe is how an editor that went away looks; upstream's
        // `mimicGHCi` dies the same way.
        Err(e) => {
            eprintln!("{}: {e}", crate::PROGRAM_NAME);
            crate::exit_code::AgdaError::UnknownError.to_int()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// [`lexes_a_hole`]: a `?` or `{! !}` the lexer makes a point of
    /// refuses; a `?` in a name, a comment, a string or literate prose does
    /// not.
    #[test]
    #[cfg(feature = "scope")]
    fn a_hole_is_a_token_not_a_character() {
        let holes = [
            ("A.agda", "module A where\nx : Set₁\nx = ?\n"),
            ("A.agda", "module A where\nx : Set₁\nx = {! Set !}\n"),
            ("A.lagda.md", "# t ?\n```agda\nmodule A where\nx : Set₁\nx = ?\n```\n"),
            ("A.lagda", "prose ?\n\\begin{code}\nmodule A where\nx = {! !}\n\\end{code}\n"),
        ];
        for (f, t) in holes {
            assert!(hole_marker(t).is_some(), "{f}: {t}");
            assert!(lexes_a_hole(f, t), "a hole not found in {f}: {t}");
        }
        let none = [
            ("A.agda", "module A where\nis-x? : Set₁\nis-x? = Set\n"),
            ("A.agda", "module A where\n-- why?\n{- {! not a hole !} -}\nx = \"?\"\n"),
            ("A.lagda.md", "# what?\n```agda\nmodule A where\n```\nand {! this !}\n"),
            ("A.lagda", "is it?\n\\begin{code}\nmodule A where\n\\end{code}\n"),
        ];
        for (f, t) in none {
            assert!(hole_marker(t).is_some(), "{f}: {t}");
            assert!(!lexes_a_hole(f, t), "a hole found in {f}: {t}");
        }
        // Unknown extension: cannot say.
        assert!(lexes_a_hole("A.txt", "?"));
    }

    #[test]
    fn char_offset_counts_characters_from_one() {
        assert_eq!(char_offset("abc\ndef\n", 1, 1), 1);
        assert_eq!(char_offset("abc\ndef\n", 1, 3), 3);
        assert_eq!(char_offset("abc\ndef\n", 2, 1), 5);
        assert_eq!(char_offset("abc\ndef\n", 2, 3), 7);
        // Not bytes: a three-byte character still advances the count by one.
        assert_eq!(char_offset("λ→\nx", 2, 1), 4);
    }

    #[test]
    fn jump_target_reads_back_a_rendered_range() {
        let dir = std::env::temp_dir().join(format!("ragda-jump-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let f = dir.join("F.agda");
        std::fs::write(&f, "-- x\nfoo : Set\nfoo = b\n").unwrap();
        let p = f.to_string_lossy().into_owned();

        // Same-line range, `LINE.COL-COL`.
        let msg = format!("{p}:3.7-8: error: [NotInScope]\nNot in scope: b");
        assert_eq!(jump_target(&msg), Some((p.clone(), 22)));

        // A point range, and a multi-line one, parse the same start.
        assert_eq!(
            jump_target(&format!("{p}:1.1: error: [X]\nm")),
            Some((p.clone(), 1))
        );
        assert_eq!(
            jump_target(&format!("{p}:2.1-3.4: error: [X]\nm")),
            Some((p.clone(), 6))
        );

        // No range: upstream sends no jump either.
        assert_eq!(jump_target("error: [X]\nm"), None);

        // `ReadFileError`: the start of the file that could not be read.
        assert_eq!(
            jump_target("Cannot read file NoSuch.agda\nError: ..."),
            Some(("NoSuch.agda".to_owned(), 1))
        );

        std::fs::remove_dir_all(&dir).ok();
    }
}

//! Mirrors `Agda.Interaction.InteractionTop`.
//!
//! The command interpreter: one [`IOTCM`] in, a list of [`Response`]s out.
//!
//! # What is implemented, and what is not
//!
//! Most of `interpret` is a thin shell around the type checker
//! (`Agda.Interaction.BasicOps`, `Agda.TypeChecking.*`, `Mimer`), none of
//! which exists in this port yet.  Rather than return something
//! plausible-looking, every such command returns an [`Unimplemented`], which
//! says which command it was and what it would need.  An editor that receives
//! it gets an explicit error; it never gets a *wrong* goal list, a *wrong*
//! normal form or a *wrong* case split, which would be far worse than none.
//!
//! Implemented, because they need nothing the port does not have:
//!
//! | Command | Needs |
//! |---|---|
//! | `Cmd_show_version` | nothing |
//! | `ShowImplicitArgs`, `ToggleImplicitArgs` | the flag in [`CommandState`] |
//! | `ShowIrrelevantArgs`, `ToggleIrrelevantArgs` | ditto |
//! | `Cmd_tokenHighlighting` | the lexer and the literate processors, both at parity |
//! | `Cmd_abort`, `Cmd_exit` | nothing |
//! | `Cmd_load`, `Cmd_load_no_metas` | a [`FileLoader`] — see below |
//!
//! `Cmd_load` is the one command that reaches outside this crate.  It runs
//! [`Session::cmd_load`], which is upstream's `cmd_load'` with
//! `Imp.typeCheckMain` replaced by a call through the [`FileLoader`] trait the
//! caller supplies.  [`LoadResult`] has three arms — Agda's own diagnostic, an
//! explicit "cannot decide", and a success the *loader* must evidence — so the
//! continuation `cmd_load'` runs on success is reachable.  It is written, in
//! the one shape that needs no reified syntax: `Info_AllGoalsWarnings` with an
//! empty goal list, which [`LoadResult::Checked`] licenses and nothing else
//! does.  Read that type's docs before touching the arm; the two claims it
//! makes have separate evidence and only one of them is the certificate's.
//!
//! Not implemented, with the reason recorded in [`Requires`]:
//!
//! * `Cmd_metas`, `Cmd_constraints`,
//!   `Cmd_give`, `Cmd_refine`, `Cmd_intro`, `Cmd_refine_or_intro`,
//!   `Cmd_context`, `Cmd_helper_function`, `Cmd_infer`, `Cmd_infer_toplevel`,
//!   `Cmd_goal_type*`, `Cmd_elaborate_give`, `Cmd_make_case`, `Cmd_compute`,
//!   `Cmd_compute_toplevel`, `Cmd_solveAll`, `Cmd_solveOne` — the type
//!   checker.
//! * `Cmd_show_module_contents*`, `Cmd_search_about_toplevel`,
//!   `Cmd_why_in_scope*`, `Cmd_highlight` — the scope checker plus the
//!   reifier (`Cmd_why_in_scope` is the closest of these to reachable: it
//!   needs only `ScopeInfo`, but its rendering, `explainWhyInScope`, is a
//!   `prettyTCM` traversal).
//! * `Cmd_autoOne`, `Cmd_autoAll` without a loaded module — Mimer
//!   (`agda_tc::interaction::mimer`) runs against one, and refuses what it
//!   cannot reproduce.
//! * `Cmd_compile`, `Cmd_backend_top`, `Cmd_backend_hole` — the backends,
//!   all but `Cmd_compile HTML`, which runs through
//!   [`FileLoader::compile`] after the load.
//! * `Cmd_load_highlighting_info` when the loader cannot tell what upstream's
//!   `stVisitedModules` holds for the file, or cannot get a visited module's
//!   `iHighlighting` ([`FileLoader::stored_highlighting`],
//!   [`StoredHighlighting::Unknown`]).
//!
//! # Deviation from the Haskell original
//!
//! * `CommandM` is `StateT CommandState TCM`.  Here the state is a
//!   [`Session`] and there is no `TCM`, so `interpret` is a plain method.
//! * `handleCommand`'s error handling (`catchErr`, `handleNastyErrors`, the
//!   `TCState` rollback) has nothing to catch yet — there is no `TCErr`.  The
//!   I/O that *can* fail ([`Session::generate_token_info`]) returns a
//!   `Result` instead.
//! * The command queue and `maybeAbort` are not ported: the port drives
//!   commands synchronously, so there is no computation to interrupt.  See
//!   [`crate::interaction::agda_top`].

use crate::interaction::base::{
    CommandState, CompilerBackend, CurrentFile, HighlightingLevel, HighlightingMethod, Interaction,
    ModuleToSource, Remove, IOTCM,
};
use crate::interaction::highlighting::generate::token_highlighting;
use crate::interaction::highlighting::precise::{HighlightingInfo, TokenBased};
use crate::interaction::response::{
    AllGoalsWarnings, DisplayInfo, GiveResult, GoalDisplayInfo, InfoError,
    RemoveTokenBasedHighlighting, Response, Status,
};
use crate::interaction::loaded_file_cache::{CacheRun, FileCache, SynNode};
use agda_syntax::position::Range;
use agda_tc::interaction::highlighting::CacheMark;
use agda_utils::AbsolutePath;
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* Loading a file                                                             */
/* -------------------------------------------------------------------------- */

/// What loading a file produced.
///
/// # The success arm, and the two things it is not allowed to mean
///
/// Upstream `cmd_load'` ends in `Imp.typeCheckMain`, which either throws or
/// returns a `CheckResult`.  For most of this port's life there was no third
/// arm here at all, because `agda-cli`'s `typecheck.rs` mapped a clean
/// `Ok(())` onto "unsupported": with termination and coverage checking
/// missing, "no error" did not mean "correct".
///
/// Those passes have callers now, and `typecheck.rs` has a
/// `Verdict::Checked(audit::Certificate)` that records which of them ran.  So
/// [`LoadResult::Checked`] exists.  It carries **no goal list**, and that is
/// not an omission:
///
/// * Answering `(agda2-status-action "Checked")` is a claim about the
///   *module*, and the certificate is exactly the evidence for it.  The
///   loader may only build this arm when the front end produced one.
/// * Answering `(agda2-goals-action '())` is a claim about the *file's
///   holes*, and it needs its own evidence.  The danger it guards against is
///   a goal list drawn from a checker that never looked: an editor showing a
///   user "no holes" for a file full of holes is the worst answer this
///   protocol can give.
///
/// Interaction points **are** registered now — the scope checker allocates an
/// `InteractionId` per `?`, the driver replays them into the type checker, and
/// the certificate's `checkSolvedMetas` row counts unsolved *points* — so a
/// certificate is in fact evidence that the load had no live hole in it.  But
/// that is a fact about the *checker*, and this arm is still not allowed to
/// infer the goal list from it: `agda-cli`'s `interaction::PipelineLoader`
/// additionally refuses to build [`LoadResult::Checked`] unless the file it
/// loaded contains neither `?` nor `{!`, the only two spellings of an
/// interaction point in `Agda.Syntax.Parser.Lexer`.  So the empty goal list
/// this arm licenses was *read off the file*, independently of every line
/// above, and the arm is simply unavailable for a file with a hole in it.
/// Two independent reasons, one of which cannot be undone by a checker bug.
#[derive(Debug)]
pub enum LoadResult {
    /// The module was type checked, and the loader has proved that it has no
    /// interaction points.  See the type docs for what each half means.
    Checked {
        /// `prettyTCWarnings' (tcWarnings ws)`: the warnings the load
        /// produced, already rendered.  Upstream's `status` reports
        /// `sChecked` as `null . miWarnings` of the visited module, so a
        /// non-empty list here is a `""` status, not a `"Checked"` one.
        warnings: Vec<String>,
        /// `Imp.srcModuleName src`, when the loader knows it.
        module: Option<agda_syntax::top_level_module_name::boot::TopLevelModuleName<()>>,
        /// The checked module, for the top-level commands that follow
        /// (`Cmd_infer_toplevel`, `Cmd_compute_toplevel`).  `None` when the
        /// loader keeps none; those commands then refuse.
        loaded: Option<LoadedHandle>,
        /// The highlighting events the check logged, when
        /// [`FileLoader::set_highlighting`] asked for them.
        highlighting: Option<agda_tc::interaction::highlighting::HighlightLog>,
        /// `Some` when the module was not checked but answered from its
        /// interface (`getStoredInterface`): what `highlightFromInterface`
        /// prints in place of the check's highlighting.
        replayed: Option<Replayed>,
    },
    /// The file was rejected.  `message` is the diagnostic, already rendered
    /// exactly as `agda` renders it on the command line — upstream's
    /// `prettyError e`, which is what `Info_GenericError` carries.
    Rejected {
        message: String,
        /// `tellEmacsToJumpToError`'s argument: the path the error's range
        /// starts in, and the character position (counting from 1) of that
        /// start within the file.  `None` when the error has no range, which
        /// is `rStart r == Nothing` upstream.
        jump_to: Option<(String, u32)>,
        /// As for [`LoadResult::Checked`]: the highlighting the declarations
        /// checked before the error logged, the unsolved state at the error
        /// and the error's range.
        highlighting: Option<agda_tc::interaction::highlighting::HighlightLog>,
        /// `getAllWarningsOfTCErr`: the load's warnings but the unsolved
        /// ones, rendered, which `*Error*` lists under the error.
        warnings: Vec<String>,
        /// The error's range as the checker raised it, when it was raised
        /// before type checking (a scope error): the header prints only its
        /// outer bounds, and `errorHighlighting` paints each interval.
        error_range: Option<Range>,
        /// For a load that stopped before type checking: `highlightWarning`
        /// of each warning raised before the error, one builder each, printed
        /// as raised; `Err` when one's highlighting is not ported.  `None`
        /// when the loader does not say.
        warning_highlighting: Option<
            Result<Vec<Vec<(Range, agda_syntax::common::aspect::Aspects)>>, String>,
        >,
        /// `optShowImplicit`/`optShowIrrelevant` of the file's own pragma
        /// options, when the load got as far as reading them: `handleErr`'s
        /// status reads `stPragmaOptions` of the failed state.
        pragma_status: Option<(bool, bool)>,
    },
    /// The front end could not decide whether the file is correct.  `detail`
    /// says which stage ran out of road; it is reported to the editor as an
    /// error, never as an empty success.
    Undecided { detail: String },
    /// The module was checked to the end, and it has goals: upstream's
    /// `typeCheckMain` returning for a file whose unsolved metas are
    /// warnings rather than errors.  **Not** a `Checked` — the status line
    /// is never `"Checked"` for it (`sChecked` is `null . miWarnings`, and
    /// an unsolved meta is a warning) — and the loader must have reified the
    /// goals from a check that reached every declaration; see
    /// [`crate::interaction::response::AllGoalsWarnings::reified`].
    Goals {
        /// `prettyGoals (ims, hms)`, one entry per goal, visible first.
        goals: Vec<agda_syntax::common::pretty::AnnText>,
        /// `theInteractionPoints`: every unsolved point, sorted by range.
        interaction_points: Vec<agda_syntax::common::InteractionId>,
        /// The rendered warnings, as for [`LoadResult::Checked`].
        warnings: Vec<String>,
        /// The rendered non-fatal errors (`nonFatalErrors`): the
        /// `[UnsolvedConstraints]` the load left, for the `———— Error ———`
        /// block.
        errors: Vec<String>,
        module: Option<agda_syntax::top_level_module_name::boot::TopLevelModuleName<()>>,
        /// The checked module, for the goal commands that follow.
        loaded: Option<LoadedHandle>,
        /// As for [`LoadResult::Checked`].
        highlighting: Option<agda_tc::interaction::highlighting::HighlightLog>,
    },
}

/// `iHighlighting` of a module answered from its interface, with the file of
/// every module a definition site in it names (`stModuleToSource` after
/// the load).
#[derive(Debug, Clone)]
pub struct Replayed {
    pub info: HighlightingInfo,
    pub module_paths: Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, AbsolutePath)>,
}

/// `cmd_load'`'s continuation, as far as a successful load can act on it.
///
/// Upstream `cmd_load'` takes a `CheckResult -> CommandM ()`.  Its three
/// callers pass three different things, and the difference is visible in the
/// transcript:
///
/// | caller | continuation | what a clean load prints |
/// |---|---|---|
/// | `Cmd_load` | `interpret $ Cmd_metas AsIs` | `*All Goals*` (or `*All Done*`) |
/// | `Cmd_load_no_metas` | `raiseNonFatalErrors` + an assertion | nothing |
/// | `Cmd_compile` | `callBackend`, then `Info_CompilationOk` | `*Compilation result*` |
///
/// This is an enum rather than a closure because those are the only three
/// shapes this crate can produce, and the third runs its backend through
/// [`FileLoader::compile`], which only the HTML backend's loader answers.
/// The variants are consumed in [`Session::cmd_load`]'s `LoadResult::Checked`
/// arm and nowhere else — a failing load runs no continuation upstream
/// either.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AfterLoad {
    /// `Cmd_load`: `interpret $ Cmd_metas AsIs`.
    ShowGoals,
    /// `Cmd_load_no_metas`: nothing an unsupported-free path can observe.
    Nothing,
    /// `Cmd_compile backend file argv`'s continuation.
    Compile(CompilerBackend),
}

/// How a [`Interaction::Cmd_load`] reaches the front end.
///
/// # Deviation from the Haskell original
///
/// Upstream `cmd_load'` calls `Agda.Interaction.Imports.typeCheckMain`
/// directly, because everything is in one package.  Here the front-end
/// pipeline lives above this crate (it is `agda-cli`'s `pipeline::run`), so
/// the dependency is inverted into this trait: the interaction layer says
/// *what* it needs and the driver supplies it.  The upshot is that this crate
/// still cannot fabricate a load result, which is the property the module doc
/// promises.
pub trait FileLoader {
    /// `Imp.typeCheckMain mode src`, wrapped in `cmd_load'`'s option handling.
    ///
    /// `argv` is `currentFileArgs`: the extra command-line options the editor
    /// attached to this particular load.
    fn load(&mut self, file: &str, argv: &[String]) -> LoadResult;

    /// Whether the next [`FileLoader::load`] should log the type checker's
    /// highlighting events (`generateAndPrintSyntaxInfo`), for an `IOTCM`
    /// whose highlighting level asks for them.  A loader that cannot log them
    /// ignores this, and the load then refuses rather than print less.
    fn set_highlighting(&mut self, _on: bool) {}

    /// The next load's highlighting level is `Interactive`: also log
    /// `traceCall`'s `highlightAsTypeChecked` prints
    /// ([`agda_tc::interaction::highlighting::TypeChecks`]).  A loader that
    /// cannot ignores this; the log then says it is not interactive, and the
    /// load refuses.
    fn set_interactive_highlighting(&mut self, _on: bool) {}

    /// The highlighting log of the last [`FileLoader::load`], when it was
    /// [`LoadResult::Undecided`]: what the type checker logged before this
    /// port stopped, for the loaded-file cache
    /// ([`crate::interaction::loaded_file_cache`]).
    fn take_partial_highlighting(&mut self) -> Option<agda_tc::interaction::highlighting::HighlightLog> {
        None
    }

    /// Whether the last [`FileLoader::load`] type-checked a module other
    /// than the loaded one: `createInterfaceIsolated`, whose `cleanCachedLog`
    /// empties the loaded-file cache even when the load stops before the
    /// loaded module is checked.  A loader that cannot tell says it did.
    fn imports_checked(&mut self) -> bool {
        true
    }

    /// Whether the last load, undecided, is known to have stopped before
    /// the loaded module's type checking started (an option or library
    /// error, a parse or scope error): the loaded-file cache is then as
    /// before it, but for [`FileLoader::imports_checked`].
    fn stopped_before_checking(&mut self) -> bool {
        false
    }

    /// Whether the last load changed the include directories
    /// (`setIncludeDirs`' `resetAllState`), which empties the loaded-file
    /// cache.
    fn cache_reset(&mut self) -> bool {
        false
    }

    /// The `Resp_RunningInfo debugLevel message`s the last
    /// [`FileLoader::load`] reported (`displayDebugMessage`,
    /// TypeChecking/Monad/Debug.hs:174), in order: `chaseMsg`'s
    /// `Checking M (f).` above all.  Upstream sends each as it happens; here
    /// they are handed over with the answer and sent ahead of everything
    /// else the load prints, and those a loader streamed
    /// ([`FileLoader::set_running_info_sink`]) went out ahead of it already.
    fn take_running_info(&mut self) -> Vec<(i32, String)> {
        Vec::new()
    }

    /// [`FileLoader::take_running_info`], each message with whether it is a
    /// module's warning report (`reportWarningsForModule`'s
    /// `alwaysReportSDoc`, a document whose warning headers the info buffer
    /// annotates, as [`ModuleReport`]'s are) rather than a plain string.
    fn take_running_info_reports(&mut self) -> Vec<(i32, String, bool)> {
        self.take_running_info().into_iter().map(|(l, m)| (l, m, false)).collect()
    }

    /// The main module's own `reportWarningsForModule` message of the last
    /// [`FileLoader::load`] (`Imports.hs:1104`), if it printed one: `vcat`
    /// of an empty line and the warning before each of its benign warnings.
    /// A loader that prints none answers `None`.
    fn take_module_report(&mut self) -> Option<ModuleReport> {
        None
    }

    /// The modules the last [`FileLoader::load`] found the sources of, when
    /// it was rejected: `findFile`'s `modifySession lensModuleToSource`
    /// (`FindFile.hs:146`) is session state, which a failed command keeps, so
    /// the definition sites of the names its error prints are linked.
    fn take_rejected_module_paths(
        &mut self,
    ) -> Vec<(agda_syntax::top_level_module_name::boot::TopLevelModuleName<()>, agda_utils::AbsolutePath)> {
        Vec::new()
    }

    /// Where the next [`FileLoader::load`] sends each of its running-info
    /// messages (as [`FileLoader::take_running_info_reports`] has them) as
    /// soon as its place among them is final, ahead of the answer; `None`
    /// for none.  [`FileLoader::take_running_info_reports`] still hands
    /// over every message.  A loader that cannot stream ignores this.
    fn set_running_info_sink(&mut self, _sink: Option<RunningInfoSink>) {}

    /// Where the next [`FileLoader::load`]'s highlighting log goes after
    /// each event, for the events whose place is final to be printed as they
    /// happen ([`agda_tc::interaction::highlighting::HighlightSink`]), once
    /// every running-info message reported so far has gone out.  `None` for
    /// none; a loader that cannot ignores this.
    fn set_highlight_sink(&mut self, _sink: Option<agda_tc::interaction::highlighting::HighlightSink>) {}

    /// `Cmd_load_highlighting_info`'s lookup for `file`, a file that exists:
    /// `getVisitedModule` of the module the file holds, then the
    /// `iSourceHash` comparison against the file as it is now.
    ///
    /// The visited modules are those of the last [`FileLoader::load`]
    /// (`cmd_load'` begins with `resetState`), and none before the first.  A
    /// loader that does not track them answers [`StoredHighlighting::Unknown`].
    fn stored_highlighting(&mut self, _file: &str) -> StoredHighlighting {
        StoredHighlighting::Unknown("this loader does not record the modules a load visits".to_owned())
    }

    /// `callBackend (getBackendName backend) isMain checkResult` for the
    /// module the last [`FileLoader::load`] of `file` (with `argv`) checked.
    /// `Ok` is the `Resp_RunningInfo debugLevel message`s the backend
    /// logged, in order; `Err` is why it could not run, in which case it
    /// wrote nothing.
    fn compile(
        &mut self,
        backend: CompilerBackend,
        _file: &str,
        _argv: &[String],
    ) -> Result<Vec<(i32, String)>, String> {
        Err(format!("this loader runs no {backend} backend"))
    }
}

/// [`FileLoader::take_module_report`]'s answer: where upstream prints the
/// main module's report, which decides where it goes among the load's
/// responses.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ModuleReport {
    /// `createInterface`'s `withMsgs` finaliser (`Imports.hs:1371-1375`):
    /// the module was checked to the end, and its report follows everything
    /// the check printed, `printUnsolvedInfo` included.  (The finaliser is
    /// `Agda.Utils.Monad.bracket_`, which does not run when the check
    /// throws: a load that stopped on an error prints none.)
    Checked(String),
    /// `loadInterfaceFile`'s `reportWarningsForModule x $ iWarnings i`
    /// (`Imports.hs:1057`): the module was read from its interface, and the
    /// report precedes `highlightFromInterface`.
    Loaded(String),
}

/// A report's `Resp_RunningInfo 1`: its warning headers carry the regions
/// the info buffers give them ([`super::emacs_top::annotate_diagnostic_headers`]),
/// its bodies none, as for `*All Warnings*`.
fn module_report_info(msg: String) -> Response {
    let ann = super::emacs_top::annotate_diagnostic_headers(&msg)
        .unwrap_or_else(|| agda_syntax::common::pretty::AnnText::plain(msg));
    Response::Resp_RunningInfo(1, ann)
}

/// [`FileLoader::stored_highlighting`]'s answer.
#[derive(Debug)]
pub enum StoredHighlighting {
    /// Upstream's `return Nothing`: the file's module was not visited by the
    /// last load, or its source has changed since.  Nothing is printed.
    NotVisited,
    /// The module was visited and its source is unchanged: its
    /// `iHighlighting`, with the file of every module of the load.
    Visited(Replayed),
    /// The loader cannot tell which of the two upstream would answer.
    Unknown(String),
}

/// Why a goal command could not answer.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CommandFailure {
    /// The command reached something this port cannot do; reported as an
    /// [`Unimplemented`], never as an answer.
    Unimplemented(String),
    /// The command failed the way `agda` would: `handleErr`'s transcript.
    Error {
        message: String,
        jump_to: Option<(String, u32)>,
        /// `errorHighlighting e <> unsolved`, in the state the command
        /// failed in, when the command computed it; `None`: the response
        /// carries no highlighting.
        highlighting: Option<Vec<(Range, agda_syntax::common::aspect::Aspects)>>,
    },
}

/// What a successful `Cmd_give` produced.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GiveOutcome {
    /// `mkNewTxt literally ce`.
    pub result: GiveResult,
    /// The interaction points the given expression introduced, sorted by
    /// range (`sortInteractionPoints iis`); they replace the solved one.
    pub new_points: Vec<agda_syntax::common::InteractionId>,
    /// `when literally $ when (l /= None) $ …` (`InteractionTop.hs:1069`):
    /// the highlighting `give_gen` prints before `Resp_GiveAction`, present
    /// exactly when the give was literal and
    /// [`LoadedModule::set_give_highlighting`] asked for it.
    pub highlighting: Option<GiveHighlighting>,
}

/// `give_gen`'s two `printHighlightingInfo KeepHighlighting` calls.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct GiveHighlighting {
    /// `generateTokenInfoFromString rng s`, printed with the command's own
    /// highlighting method.
    pub tokens: HighlightingInfo,
    /// `highlightExpr ae`: `generateAndPrintSyntaxInfo` of a dummy axiom
    /// whose type is the given expression, at `Full`, as the
    /// `constructorInfo <> nameInfo` builder (`curTokens` is empty: a
    /// finished load leaves `stTokens` empty, and a give that would put a
    /// parse warning's tokens there refuses).  Printed with
    /// `eHighlightingMethod` set to `Direct`.
    pub syntax: Vec<(Range, agda_syntax::common::aspect::Aspects)>,
    /// `stModuleToSource` for the definition sites `syntax` mentions.
    pub module_paths: Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, AbsolutePath)>,
}

/// A module the session has loaded, kept alive so that goal commands can be
/// answered against it — upstream's `TCState` after `cmd_load'`, which this
/// crate does not own (the type checker's state lives with the front end;
/// see [`FileLoader`]).
///
/// Every method answers exactly what upstream's command would, or refuses
/// with [`CommandFailure::Unimplemented`]; none may answer approximately.
pub trait LoadedModule {
    /// `(optShowImplicit, optShowIrrelevant)` of the module's pragma options
    /// (command line folded with its `{-# OPTIONS #-}`), which `status`
    /// reports after the load.  `None`: unknown, and the session's own flags
    /// stand.
    fn pragma_status(&self) -> Option<(bool, bool)> {
        None
    }

    /// `setCommandLineOpts` after `ShowImplicitArgs`/`ShowIrrelevantArgs` and
    /// their toggles (`InteractionTop.hs:555-574`): the `optShowImplicit` and
    /// `optShowIrrelevant` the following commands print with.
    fn set_print_flags(&mut self, _show_implicit: bool, _show_irrelevant: bool) {}

    /// Whether the gives that follow run at a highlighting level other than
    /// `None` (`viewTC eHighlightingLevel /= None` in `give_gen`), so that a
    /// literal give must produce [`GiveOutcome::highlighting`].  Answers
    /// whether this module can: `false` makes the session refuse the
    /// command before anything is given.
    fn set_give_highlighting(&mut self, on: bool) -> bool {
        !on
    }

    /// `stModuleToSource` of the load: every module of it, with its file.
    /// Empty when unknown (then the annotated info buffer has no
    /// definition sites to point at, and is not annotated).
    fn module_files(
        &self,
    ) -> Vec<(agda_syntax::top_level_module_name::TopLevelModuleName<()>, AbsolutePath)> {
        Vec::new()
    }

    /// `give_gen force ii rng s Give`, up to the `Resp_GiveAction`: check `s`
    /// in the hole `ii` and make it the hole's solution.
    ///
    /// On failure the module must be exactly as it was before the call
    /// (`handleCommand` restores the `TCState`).
    fn give(
        &mut self,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
        force: bool,
    ) -> Result<GiveOutcome, CommandFailure>;

    /// `give_gen WithoutForce ii rng s (ElaborateGive norm)`: as
    /// [`LoadedModule::give`], answering with the elaborated term.
    fn elaborate_give(
        &mut self,
        norm: crate::interaction::base::Rewrite,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure> {
        let _ = (norm, ii, rng, s);
        Err(CommandFailure::Unimplemented("elaborating a give".to_owned()))
    }

    /// `give_gen WithoutForce ii rng s Refine`: as [`LoadedModule::give`],
    /// retrying with up to ten `?` arguments appended (`BasicOps.refine`).
    fn refine(
        &mut self,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure>;

    /// `B.introTactic pmLambda ii`: the candidate texts.
    fn intro_tactic(
        &mut self,
        ii: agda_syntax::common::InteractionId,
        pm_lambda: bool,
    ) -> Result<Vec<String>, CommandFailure>;

    /// `give_gen WithoutForce ii rng s Intro`: a refine whose answer is
    /// always the printed result (`literally` is false for `Intro`).
    fn intro_give(
        &mut self,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<GiveOutcome, CommandFailure>;

    /// `Cmd_metas norm`: `prettyGoals` of the current goals, one entry per
    /// goal, visible first, then the warnings and the errors of
    /// `getWarningsAndNonFatalErrors` (`Info_AllGoalsWarnings`'s
    /// `———— Warnings ———` and `———— Error ———` blocks).
    #[allow(clippy::type_complexity)]
    fn metas(
        &mut self,
        norm: crate::interaction::base::Rewrite,
    ) -> Result<(Vec<agda_syntax::common::pretty::AnnText>, Vec<String>, Vec<String>), CommandFailure>;

    /// `getAllWarningsOfTCErr` of a `TypeError` a command raised now: every
    /// warning of the state but the unsolved ones, rendered for the error
    /// buffer's `———— Warnings ———` block (empty when there are none), or
    /// why they cannot be given.
    fn error_warnings(&mut self) -> Result<Vec<String>, String> {
        Ok(Vec::new())
    }

    /// The current goals as the JSON encoder needs them: each visible
    /// goal's interaction id and type (`OfType i a`), or why they cannot be
    /// given (a hidden goal or a `JustSort`, not encoded here).
    fn json_goals(&mut self) -> Result<Vec<(agda_syntax::common::InteractionId, String)>, String> {
        Err("this loader keeps no goals for JSON".into())
    }

    /// `getInteractionRange ii`, for the JSON encoding of an interaction
    /// point (`EncodeTCM InteractionId`, `JSONTop.hs:133`).
    fn interaction_point_range(&self, _ii: agda_syntax::common::InteractionId) -> Option<agda_syntax::position::Range> {
        None
    }

    /// A goal-specific display (`Cmd_context`, `Cmd_goal_type`,
    /// `Cmd_goal_type_context*`, `Cmd_infer`): the rendered body of the
    /// info buffer.  The module must be left as it was (every one of these is
    /// `liftLocalState` or `localTCState` upstream, but for the concrete
    /// names `getResponseContext` picks, which the module may keep).
    fn goal_display(&mut self, q: &GoalQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure>;

    /// A top-level command (`parseAndDoAtToplevel`): the rendered body of
    /// the info buffer.  The module must be left as it was
    /// (`localStateCommandM`).
    fn toplevel(&mut self, q: &TopQuery<'_>) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure>;

    /// `solveInstantiatedGoals norm mii`: the instantiated interaction points
    /// and their printed solutions (`Resp_SolveAll`).  The module must be
    /// left as it was.
    fn solve(
        &mut self,
        norm: crate::interaction::base::Rewrite,
        only: Option<agda_syntax::common::InteractionId>,
    ) -> Result<Vec<(agda_syntax::common::InteractionId, agda_syntax::concrete::Expr)>, CommandFailure> {
        let _ = (norm, only);
        Err(CommandFailure::Unimplemented("solving goals".to_owned()))
    }

    /// `Cmd_constraints norm`: `B.getConstraints norm`, rendered
    /// (`Info_Constraints`).  The module must be left as it was.
    fn constraints(&mut self, norm: crate::interaction::base::Rewrite) -> Result<agda_syntax::common::pretty::AnnText, CommandFailure> {
        let _ = norm;
        Err(CommandFailure::Unimplemented("listing the constraints".to_owned()))
    }

    /// `Cmd_autoOne norm ii rng s` up to its responses: run Mimer on `ii`
    /// with the options `s`, and give a single solution (`B.give WithForce`,
    /// which type-checks it like any give).  On failure the module must be
    /// exactly as it was.
    fn auto_one(
        &mut self,
        norm: crate::interaction::base::Rewrite,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<AutoOutcome, CommandFailure> {
        let _ = (norm, ii, rng, s);
        Err(CommandFailure::Unimplemented("Mimer proof search".to_owned()))
    }

    /// `Cmd_autoAll norm` over `getInteractionPoints`, in order: each one's Mimer
    /// solution under `-t (1000 / length iis)ms`, given (`B.give
    /// WithoutForce`).  Answers the points solved, with their strings.  All
    /// or nothing: on failure the module must be exactly as it was.
    fn auto_all(
        &mut self,
        norm: crate::interaction::base::Rewrite,
    ) -> Result<Vec<(agda_syntax::common::InteractionId, String)>, CommandFailure> {
        let _ = norm;
        Err(CommandFailure::Unimplemented("Mimer proof search".to_owned()))
    }

    /// `Cmd_make_case ii rng s`: the variant and clauses of `Resp_MakeCase ii`,
    /// printed.  The module must be left as it was.
    fn make_case(
        &mut self,
        ii: agda_syntax::common::InteractionId,
        rng: &Range,
        s: &str,
    ) -> Result<(crate::interaction::response::MakeCaseVariant, Vec<String>), CommandFailure>;
}

/// What `Cmd_autoOne` found (`MimerResult`, after the give).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum AutoOutcome {
    /// `MimerNoResult`.
    NoResult,
    /// `MimerExpr str`, given: `Resp_GiveAction ii (Give_String str)`.
    Given(String),
    /// `MimerList sols`.
    List(Vec<(i64, String)>),
}

/// What [`LoadedModule::toplevel`] is asked for.
#[derive(Clone, Copy, Debug)]
pub enum TopQuery<'a> {
    /// `Cmd_infer_toplevel norm s`: `B.typeInCurrent norm`.
    Infer {
        norm: crate::interaction::base::Rewrite,
        s: &'a str,
    },
    /// `Cmd_compute_toplevel cmode s`: `B.computeInCurrent cmode`, shown by
    /// `showComputed`.
    Compute {
        cmode: crate::interaction::base::ComputeMode,
        s: &'a str,
    },
    /// `Cmd_show_module_contents_toplevel norm s`: `atTopLevel $
    /// showModuleContents norm noRange s`.
    ModuleContents {
        norm: crate::interaction::base::Rewrite,
        s: &'a str,
    },
    /// `Cmd_why_in_scope_toplevel s`: `atTopLevel $ whyInScope s`,
    /// answered as `thing\0explanation`.
    WhyInScope { s: &'a str },
}

/// What [`LoadedModule::goal_display`] is asked for.
#[derive(Clone, Copy, Debug)]
pub enum GoalQuery<'a> {
    /// `Cmd_context norm ii`: `contextOfMeta`, `prettyResponseContext ii
    /// False`.
    Context {
        ii: agda_syntax::common::InteractionId,
        norm: crate::interaction::base::Rewrite,
    },
    /// `Cmd_goal_type norm ii`: `prettyTypeOfMeta norm ii`.
    GoalType {
        ii: agda_syntax::common::InteractionId,
        norm: crate::interaction::base::Rewrite,
    },
    /// `cmd_goal_type_context_and aux norm ii`.
    GoalTypeContext {
        ii: agda_syntax::common::InteractionId,
        rng: &'a Range,
        norm: crate::interaction::base::Rewrite,
        aux: GoalTypeAux<'a>,
    },
    /// `Cmd_infer norm ii rng s`: `typeInMeta ii norm =<< parseExprIn ii rng
    /// s`.
    Infer {
        ii: agda_syntax::common::InteractionId,
        rng: &'a Range,
        norm: crate::interaction::base::Rewrite,
        s: &'a str,
    },
    /// `Cmd_show_module_contents norm ii rng s`: `withInteractionId ii $
    /// showModuleContents norm rng s` (`InteractionTop.hs:767`).
    ModuleContents {
        ii: agda_syntax::common::InteractionId,
        rng: &'a Range,
        norm: crate::interaction::base::Rewrite,
        s: &'a str,
    },
    /// `Cmd_why_in_scope ii rng s`: `withInteractionId ii $ whyInScope s`,
    /// answered as `thing\0explanation`.
    WhyInScope {
        ii: agda_syntax::common::InteractionId,
        s: &'a str,
    },
    /// `Cmd_helper_function norm ii rng s`: `metaHelperType norm ii rng s`.
    HelperFunction {
        ii: agda_syntax::common::InteractionId,
        rng: &'a Range,
        norm: crate::interaction::base::Rewrite,
        s: &'a str,
    },
    /// `Cmd_compute cmode ii rng s`: `computeInCurrent cmode` on
    /// `parseExprIn ii rng (computeWrapInput cmode s)`, in the hole.
    Compute {
        ii: agda_syntax::common::InteractionId,
        rng: &'a Range,
        cmode: crate::interaction::base::ComputeMode,
        s: &'a str,
    },
}

/// `GoalTypeAux`, with the expression still unparsed.
#[derive(Clone, Copy, Debug)]
pub enum GoalTypeAux<'a> {
    GoalOnly,
    /// `GoalAndHave`: `Cmd_goal_type_context_infer` with a non-blank
    /// expression.
    GoalAndHave(&'a str),
    /// `GoalAndElaboration`: `Cmd_goal_type_context_check`.
    GoalAndElaboration(&'a str),
}

/// A [`LoadedModule`] in a [`LoadResult`] or a [`Session`].
pub struct LoadedHandle(pub Box<dyn LoadedModule>);

impl std::fmt::Debug for LoadedHandle {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<loaded module>")
    }
}

/// The loader for a session with no front end behind it.
///
/// Used by this crate's own tests and by any caller that wants the protocol
/// without the compiler.  It always says "cannot say", which is true.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct NoLoader;

impl FileLoader for NoLoader {
    fn load(&mut self, _file: &str, _argv: &[String]) -> LoadResult {
        LoadResult::Undecided {
            detail: "this session has no front end wired into it".to_owned(),
        }
    }
}

/// What an unimplemented command would have needed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Requires {
    /// `Agda.TypeChecking.*` — checking, reduction, metas, constraints.
    TypeChecker,
    /// `Agda.Syntax.Scope.*` plus reification of the result.
    ScopeChecker,
    /// `Agda.Mimer` proof search.
    Mimer,
    /// A compiler backend.
    Backend,
    /// Interface files (`Agda.TypeChecking.Serialise`).
    Interfaces,
}

impl Requires {
    pub fn as_str(self) -> &'static str {
        match self {
            Requires::TypeChecker => "the type checker",
            Requires::ScopeChecker => "the scope checker and reifier",
            Requires::Mimer => "Mimer proof search",
            Requires::Backend => "a compiler backend",
            Requires::Interfaces => "interface files",
        }
    }
}

/// How a command raised: through `handleErr` with an Agda error, or with a
/// report that this port cannot answer it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Raised {
    /// `handleErr`'s transcript of an error `agda` would also raise.
    Error,
    /// An [`Unimplemented`] refusal, whatever transcript carried it.
    Unimplemented,
}

/// A command this port cannot answer.
///
/// This is deliberately *not* a [`Response`]: nothing in the encoding layer
/// can turn it into something that looks like a real answer.  Use
/// [`Unimplemented::into_responses`] to hand it to an editor, which renders
/// it as an error in the `*Error*` buffer.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unimplemented {
    /// The Haskell constructor name of the command.
    pub command: &'static str,
    pub requires: Requires,
    /// Where exactly the attempt stopped, when the caller knows.  For a
    /// `Cmd_load` this is the front end's own "unimplemented" detail, so that
    /// the editor sees which stage ran out of road rather than a flat "the
    /// type checker".
    pub detail: Option<String>,
}

impl Unimplemented {
    /// The common case: no finer detail than the subsystem.
    pub fn new(command: &'static str, requires: Requires) -> Unimplemented {
        Unimplemented {
            command,
            requires,
            detail: None,
        }
    }

    /// The user-visible message.  Phrased so that it cannot be mistaken for
    /// an answer, or for an Agda error about the user's code.
    ///
    /// It always begins `<command> is not implemented in this port of
    /// Agda: ` and ends `No result is reported rather than a possibly
    /// incorrect one.`; tooling (`scripts/interaction-*`) keys on both.  A
    /// `detail` says where exactly the attempt stopped, so it is the whole
    /// reason; without one the subsystem is named.  Neither claims that the
    /// subsystem is unported: most of it is ported, just not for every
    /// command or every input.
    pub fn message(&self) -> String {
        let reason = match &self.detail {
            Some(d) => d.trim_end_matches('.').to_owned(),
            None => format!(
                "it needs {}, which this port does not yet run for this command",
                self.requires.as_str()
            ),
        };
        format!(
            "{} is not implemented in this port of Agda: {}. No result is \
             reported rather than a possibly incorrect one.",
            self.command, reason
        )
    }

    /// The responses an editor should be sent instead of an answer.
    pub fn into_responses(self, status: Status) -> Vec<Response> {
        vec![
            Response::Resp_Status(status),
            Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
                InfoError::Info_GenericError {
                    error: self.message(),
                    warnings: vec![],
                },
            )),
        ]
    }
}

/// `prettyError` of `interactionError $ NoSuchInteractionPoint ii`.
///
/// Three upstream pieces, spelled out because this is the one Agda error this
/// crate raises itself:
///
/// * `Agda.TypeChecking.Errors` renders a `TCErr` as
///   `<range>: error: [<name>]\n<message>`, and drops the `<range>: ` when the
///   error has none.  `NoSuchInteractionPoint` is raised by
///   `Monad/MetaVars.hs`'s `lookupInteractionId` with no range.
/// * `Agda.Interaction.Options.Errors`' `errorNameString` prefixes every
///   `InteractionError_` with `Interaction.`, giving
///   `Interaction.NoSuchInteractionPoint`.
/// * the message is `fsep [ "Unknown", "interaction", "point", prettyTCM ii ]`,
///   and `prettyTCM @InteractionId` is `?` followed by the number.
fn no_such_interaction_point(ii: agda_syntax::common::InteractionId) -> String {
    format!(
        "error: [Interaction.NoSuchInteractionPoint]\nUnknown interaction point ?{}",
        ii.0
    )
}

/// `independent`: can the command run even if the relevant file has not been
/// loaded into the state?
pub fn independent(i: &Interaction<Range>) -> bool {
    use Interaction::*;
    matches!(
        i,
        Cmd_load(..)
            | Cmd_load_no_metas(..)
            | Cmd_compile(..)
            | Cmd_load_highlighting_info(..)
            | Cmd_tokenHighlighting(..)
            | Cmd_show_version
    )
}

/// `updateInteractionPointsAfter`: should `Resp_InteractionPoints` be issued
/// after the command has run?
pub fn update_interaction_points_after(i: &Interaction<Range>) -> bool {
    use Interaction::*;
    matches!(
        i,
        Cmd_load(..)
            | Cmd_compile(..)
            | Cmd_backend_top(..)
            | Cmd_backend_hole(..)
            | Cmd_solveAll(..)
            | Cmd_solveOne(..)
            | Cmd_highlight(..)
            | Cmd_give(..)
            | Cmd_refine(..)
            | Cmd_intro(..)
            | Cmd_refine_or_intro(..)
            | Cmd_autoOne(..)
            | Cmd_autoAll(..)
            | Cmd_elaborate_give(..)
            | Cmd_make_case(..)
    )
}

/// The interactive session: `CommandM`'s state, plus the one global
/// (`versionWithCommitInfo`) that `interpret` reads.
#[derive(Debug)]
pub struct Session {
    pub state: CommandState,
    /// The version `Cmd_show_version` reports.
    pub version: String,
    /// The highlighting level and method of the command being run, i.e.
    /// `eHighlightingLevel`/`eHighlightingMethod` of upstream's `TCEnv`.
    pub highlighting_level: HighlightingLevel,
    pub highlighting_method: HighlightingMethod,
    /// `lensModuleToSource`.  Only ever non-empty once modules are loaded,
    /// which needs the type checker; kept so the highlighting encoders have
    /// something to consult.
    pub module_to_source: ModuleToSource,
    /// `optMdOnlyAgdaBlocks`, which `generateTokenInfoFromSource` reads out of
    /// the command-line options before it picks a literate processor.  There
    /// is no option record in this crate, so the caller sets it; `false` is
    /// upstream's default.
    pub md_only_agda_blocks: bool,
    /// `wantBufferHighlighting`: `optDiagnosticsColour` is not
    /// `NeverColour`, so the info buffer carries its text properties.  The
    /// caller sets it from the command line; `false` here.
    pub buffer_highlighting: bool,
    /// The type checker's state for the current file, when the load left one
    /// that goal commands can be answered against.  Cleared by every load.
    pub loaded: Option<LoadedHandle>,
    /// `optShowImplicit` / `optShowIrrelevant` of the loaded module's
    /// pragma options, when a load left them in the state: `status` reads
    /// `showImplicitArguments <- pragmaOptions` (`InteractionTop.hs:1161`), and
    /// after a load those include the file's `{-# OPTIONS --show-implicit #-}`.
    /// Replaced by every load that leaves a module, and cleared by the four
    /// `Show`/`Toggle` commands, whose `setCommandLineOpts` replaces the
    /// pragma options with the command line's (`InteractionTop.hs:555-575`).
    pragma_status: Option<(bool, bool)>,
    /// Set by [`Session::handle_err`]: the command raised, so `runInteraction`
    /// stops before its trailing `Resp_InteractionPoints`.
    command_failed: std::cell::Cell<bool>,
    /// How the last [`Session::run_interaction`] raised, if it did: what
    /// `--interaction-exit-on-error` exits with.
    raised: std::cell::Cell<Option<Raised>>,
    /// The JSON frontend is answering: goal listings also carry
    /// [`AllGoalsWarnings::json`], and interaction points are encoded with
    /// their ranges ([`Session::interaction_range`]).
    pub json: bool,
    /// Where a load's responses go as they happen ([`Session::set_stream`]).
    stream: Option<std::rc::Rc<std::cell::RefCell<ResponseStream>>>,
    /// How many of the current command's responses, from the first, went
    /// out through [`Session::stream`] already.
    streamed: std::rc::Rc<std::cell::Cell<usize>>,
    /// The responses of the current load that went out through
    /// [`Session::stream`], in order ([`Session::reconcile_streamed`]).
    sent: std::rc::Rc<std::cell::RefCell<Vec<(Sent, Response)>>>,
    /// How many highlighting responses [`Session::load_highlighting`] gave
    /// the current load's answer, if it answered with its highlighting.
    hl_answered: std::cell::Cell<Option<usize>>,
    /// `stLoadedFileCache` (`stPersistLoadedFileCache`): what the last load
    /// that type-checked left for the next one
    /// ([`crate::interaction::loaded_file_cache`]).
    file_cache: FileCache,
    /// The cache the current load leaves, once it has answered.
    pending_cache: Option<FileCache>,
}

/// What a response that went out ahead of a load's answer is
/// ([`Session::reconcile_streamed`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sent {
    /// The load's prologue.
    Prologue,
    /// A `Resp_RunningInfo`.
    Running,
    /// One of the load's highlighting chunks ([`HighlightStreamer`]).
    Chunk,
}

/// [`FileLoader::set_running_info_sink`]'s sink: `(level, message, report)`.
pub type RunningInfoSink = Box<dyn FnMut(i32, &str, bool)>;

/// Writes one response to the editor at once, rendered as the frontend
/// renders it, given `wantBufferHighlighting`'s map.
pub struct ResponseStream(pub Box<dyn FnMut(&Response, Option<&ModuleToSource>)>);

impl std::fmt::Debug for ResponseStream {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("ResponseStream")
    }
}

/// `Resp_RunningInfo level msg`; a module's warning report with its warning
/// headers annotated.
fn running_info_response(level: i32, msg: String, report: bool) -> Response {
    if report {
        let ann = super::emacs_top::annotate_diagnostic_headers(&msg)
            .unwrap_or_else(|| agda_syntax::common::pretty::AnnText::plain(msg));
        Response::Resp_RunningInfo(level, ann)
    } else {
        Response::Resp_RunningInfo(level, msg.into())
    }
}

impl Session {
    pub fn new(version: impl Into<String>) -> Session {
        Session {
            state: CommandState::new(),
            version: version.into(),
            highlighting_level: HighlightingLevel::default(),
            highlighting_method: HighlightingMethod::default(),
            module_to_source: ModuleToSource::new(),
            md_only_agda_blocks: false,
            buffer_highlighting: false,
            loaded: None,
            pragma_status: None,
            command_failed: std::cell::Cell::new(false),
            raised: std::cell::Cell::new(None),
            json: false,
            stream: None,
            streamed: std::rc::Rc::new(std::cell::Cell::new(0)),
            sent: Default::default(),
            hl_answered: std::cell::Cell::new(None),
            file_cache: FileCache::Nothing,
            pending_cache: None,
        }
    }

    /// Send a load's responses to the editor as they happen, through
    /// `stream`: upstream's interaction output callback writes each
    /// `Resp_RunningInfo` the moment it is reported (`displayDebugMessage`),
    /// so the editor shows which module is being checked.  What went out
    /// this way is the start of the command's answer
    /// ([`Session::take_streamed`]), so the transcript is the same.
    pub fn set_stream(&mut self, stream: Box<dyn FnMut(&Response, Option<&ModuleToSource>)>) {
        self.stream = Some(std::rc::Rc::new(std::cell::RefCell::new(ResponseStream(stream))));
    }

    /// How many of the last command's responses, from the first, went out
    /// already ([`Session::set_stream`]); the count starts again at zero.
    pub fn take_streamed(&self) -> usize {
        self.streamed.replace(0)
    }

    /// Send `r` now ([`Session::set_stream`]).
    fn stream_now(&self, r: &Response) {
        if let Some(s) = &self.stream {
            (s.borrow_mut().0)(r, self.buffer_highlighting_map().as_ref());
            self.streamed.set(self.streamed.get() + 1);
            self.sent.borrow_mut().push((Sent::Prologue, r.clone()));
        }
    }

    /// After a command panicked: forget everything a command records about
    /// the loaded file, which the panic may have left half-updated, and keep
    /// only what the command line set.  The next command starts as in a
    /// fresh session, with no file loaded.
    pub fn forget_after_internal_error(&mut self) {
        let fresh = Session::new(std::mem::take(&mut self.version));
        let old = std::mem::replace(self, fresh);
        self.md_only_agda_blocks = old.md_only_agda_blocks;
        self.buffer_highlighting = old.buffer_highlighting;
        self.json = old.json;
        self.stream = old.stream;
        self.streamed = old.streamed;
        self.sent = old.sent;
        self.raised.set(Some(Raised::Unimplemented));
    }

    /// The answer to a command that panicked, after
    /// [`Session::forget_after_internal_error`].  Upstream's counterpart is
    /// an `__IMPOSSIBLE__` caught by `handleErr`; the message says it is a
    /// fault in this port, not in the user's code.
    pub fn internal_error_responses(&self, command: &str, panic: &str) -> Vec<Response> {
        let error = format!(
            "Internal error: {command} crashed in this port of Agda. This is a bug in ragda, \
             not an error in your code. No result is reported, and the session has been \
             reset: load the file again (C-c C-l).\n\n{panic}"
        );
        vec![
            Response::Resp_Status(self.status()),
            Response::Resp_DisplayInfo(DisplayInfo::Info_Error(InfoError::Info_GenericError {
                error,
                warnings: vec![],
            })),
        ]
    }

    /// `getInteractionRange ii` of the loaded module, if it has one.
    pub fn interaction_range(
        &self,
        ii: agda_syntax::common::InteractionId,
    ) -> Option<agda_syntax::position::Range> {
        self.loaded.as_ref().and_then(|h| h.0.interaction_point_range(ii))
    }

    /// `wantBufferHighlighting`: `Just <$> useSession lensModuleToSource`
    /// unless `--color=never`.  The map is the loaded module's files (every
    /// module a printed name can be defined in).  With no loaded module
    /// (a load that failed) it is the session's own map: upstream annotates
    /// an error's info buffer all the same, and what this port annotates
    /// there (diagnostic headers) links to no definition site.
    pub fn buffer_highlighting_map(&self) -> Option<ModuleToSource> {
        if !self.buffer_highlighting {
            return None;
        }
        let Some(loaded) = self.loaded.as_ref() else {
            return Some(self.module_to_source.clone());
        };
        let files = loaded.0.module_files();
        let mut m = self.module_to_source.clone();
        for (module, path) in files {
            m.insert(module, path);
        }
        Some(m)
    }

    /// `a` with [`AllGoalsWarnings::json`] filled in, when the JSON
    /// frontend is answering.
    fn with_json_goals(&mut self, mut a: AllGoalsWarnings) -> AllGoalsWarnings {
        if self.json {
            a.json = Some(match self.loaded.as_mut() {
                Some(h) => h.0.json_goals(),
                None => Err("there is no loaded module to list the goals of".into()),
            });
        }
        a
    }

    /// `status`.  Does not change the state.
    ///
    /// `sChecked` can only become `true` once a module has been successfully
    /// type checked, so in this port it is always `false`.  That is the
    /// truth, not a placeholder.
    pub fn status(&self) -> Status {
        let (imp, irr) = self.pragma_status.unwrap_or((
            self.state.show_implicit_arguments,
            self.state.show_irrelevant_arguments,
        ));
        // `currentFileStamp f == t`: a file changed since it was loaded is not
        // `Checked`, whatever the load said.
        let unchanged = self.state.current_file.as_ref().is_some_and(|f| {
            f.stamp.is_some()
                && std::fs::metadata(f.path.as_path()).and_then(|m| m.modified()).ok() == f.stamp
        });
        Status {
            show_implicit_arguments: imp,
            show_irrelevant_arguments: irr,
            checked: self.state.checked && unchanged,
        }
    }

    /// The session's printing flags, handed to the loaded module: upstream
    /// keeps them in the `TCState`'s options, which the module's commands
    /// print with.
    fn push_print_flags(&mut self) {
        let (imp, irr) = (self.state.show_implicit_arguments, self.state.show_irrelevant_arguments);
        if let Some(l) = self.loaded.as_mut() {
            l.0.set_print_flags(imp, irr);
        }
    }

    /// `displayStatus`.
    fn display_status(&self) -> Response {
        Response::Resp_Status(self.status())
    }

    /// `display_info`: the status line, then the information itself.
    fn display_info(&self, info: DisplayInfo) -> Vec<Response> {
        vec![self.display_status(), Response::Resp_DisplayInfo(info)]
    }

    /// `generateTokenInfo`: lex a file and highlight its tokens.
    ///
    /// Upstream notes that the file need not even parse — token-based
    /// highlighting is exactly the fallback for that case — so a lexing
    /// failure is *not* an error here either; it yields no information, as
    /// upstream's `catchError \_ -> return Nothing` does.
    pub fn generate_token_info(
        &self,
        path: &std::path::Path,
    ) -> std::io::Result<Option<HighlightingInfo>> {
        // `Pa.readFilePM` is `readTextFile`: a BOM is stripped and line
        // endings are converted, so token ranges match the parsed text's.
        let source = agda_utils::utf8::decode_text(&std::fs::read(path)?).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, "not UTF-8")
        })?;
        Ok(self.generate_token_info_from_source(&path.to_string_lossy(), &source))
    }

    /// `generateTokenInfoFromSource`.
    ///
    /// `tokenHighlighting . fst . fst <$> parseFile mdOnly tokensParser file
    /// input` — so the *literate* half of `parseFile` is part of this, not an
    /// extra the caller adds.  For a `.lagda*` file the prose layers come back
    /// as `TokTeX`/`TokMarkup` tokens woven in among the code tokens, and
    /// `token_highlighting` turns them into the `background` and `markup`
    /// aspects that `test/interaction/Token-highlighting-literate` expects.
    pub fn generate_token_info_from_source(
        &self,
        path: &str,
        source: &str,
    ) -> Option<HighlightingInfo> {
        generate_token_info_from_source(self.md_only_agda_blocks, path, source)
    }
}

/// [`Session::generate_token_info_from_source`], for a front end that has no
/// session: `md_only_agda_blocks` is `optMdOnlyAgdaBlocks`.
pub fn generate_token_info_from_source(
    md_only_agda_blocks: bool,
    path: &str,
    source: &str,
) -> Option<HighlightingInfo> {
    {
        use agda_syntax::parser::literate;

        // `parseFile`: a `.agda` file runs no processor; anything else is
        // matched against `literateProcessors` by extension, and a file that
        // matches none is `InvalidExtensionError` — which
        // `generateTokenInfo`'s caller catches into "no highlighting".
        let (code, layers) = if path.ends_with(".agda") {
            (source.to_owned(), None)
        } else {
            let processors = literate::literate_processors(md_only_agda_blocks);
            let (_, (processor, _)) = processors.iter().find(|(e, _)| path.ends_with(e))?;
            let ls = processor(agda_syntax::position::Position::START, source);
            (literate::illiterate(&ls), Some(ls))
        };

        let flags = agda_syntax::parser::monad::ParseFlags {
            keep_comments: true,
        };
        // `mkRangeFile file Nothing`: the module name is deliberately unknown
        // (the file may not even parse).
        let lexer = agda_syntax::parser::lexer::Lexer::new(
            agda_syntax::position::SrcFile::NONE,
            &code,
            flags,
        );
        let tokens = agda_syntax::parser::grammar::tokens_parser(lexer).ok()?;

        // `parseLiterateWithComments`.  The `OverlappingTokensWarning`s it
        // raises are dropped here exactly as upstream drops them on this path:
        // `generateTokenInfo` runs in `runPM`, whose warnings go to the parse
        // state, and the caller takes only the tokens.
        let tokens = match &layers {
            None => tokens,
            Some(ls) => literate::interleave_literate_tokens(tokens, ls).0,
        };
        Some(token_highlighting(&tokens))
    }
}

/// The highlighting a load prints for `log`'s scope warnings and events
/// over the file's tokens, in upstream's order, and `stSyntaxInfo` at the
/// end of the check (`iHighlighting`).
///
/// The chunks: each `highlightWarning` of the scope checker; the file's
/// tokens; per event, a warning's own highlighting, or the declaration's
/// names with the tokens inside its range (`generateAndPrintSyntaxInfo`,
/// where `Full` consumes those tokens); and, when `leftover`, the tokens no
/// `Full` event consumed.  An empty chunk is not printed
/// (`printHighlightingInfo`).
///
/// `stSyntaxInfo`: `highlightWarning` and a `Full`
/// `generateAndPrintSyntaxInfo` each put their chunk in front of it
/// (`h <>`, `Generate.hs:111, 183`; a `Partial` one does not touch it), and
/// `createInterface` appends the left-over tokens and then `warningInfo`
/// (`Imports.hs:1496`).  `warningInfo` is not part of this: the caller
/// answers for it.
/// What one `highlightAsTypeChecked rPre r m` print is
/// (`TypeChecking/Monad/Trace.hs:267-285`):
///
/// ```haskell
/// highlightAsTypeChecked rPre r m
///   | r /= noRange && delta == rPre' = wrap r'    highlight clear
///   | otherwise                      = wrap delta clear     highlight
///   where
///   rPre'     = rToR (P.continuousPerLine rPre)
///   r'        = rToR (P.continuousPerLine r)
///   delta     = rPre' `minus` r'
///   clear     = mempty
///   highlight = parserBased { otherAspects = Set.singleton TypeChecks }
/// ```
///
/// `wrap rs x y` prints `singleton rs x` before `m` and `singleton rs y`
/// after it.  Not stored in `stSyntaxInfo`.
pub fn type_checks_chunk(t: &agda_tc::interaction::highlighting::TypeChecks) -> HighlightingInfo {
    use crate::interaction::highlighting::range::r_to_r;
    use agda_syntax::common::aspect::{Aspects, OtherAspect, TokenBased};
    let pre = r_to_r(&t.pre.continuous_per_line());
    let r = r_to_r(&t.r.continuous_per_line());
    let delta = pre.minus(&r);
    let clear = Aspects::default();
    let highlight = Aspects {
        other_aspects: [OtherAspect::TypeChecks].into_iter().collect(),
        token_based: TokenBased::NotOnlyTokenBased,
        ..Aspects::default()
    };
    let (rs, before, after) = if !matches!(t.r, agda_syntax::position::Range::None) && delta == pre {
        (r, highlight, clear)
    } else {
        (delta, clear, highlight)
    };
    HighlightingInfo::singleton(&rs, if t.after { after } else { before })
}

pub fn replay_highlight_log(
    scope_warnings: &[Vec<(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)>],
    events: &[agda_tc::interaction::highlighting::HlEvent],
    file_tokens: HighlightingInfo,
    leftover: bool,
    cache: CacheRun,
) -> (Vec<HighlightingInfo>, HighlightingInfo, CacheRun) {
    let (mut replay, mut out) = Replay::start(scope_warnings, file_tokens, cache);
    for ev in events {
        out.push(replay.step(ev));
    }
    let (toks, syntax, cache) = replay.finish();
    if leftover {
        out.push(toks);
    }
    (out, syntax, cache)
}

/// [`replay_highlight_log`] one event at a time: what each event prints
/// depends only on the events before it, so a prefix of the log can be
/// printed before the rest exists ([`HighlightStreamer`]).
pub struct Replay {
    /// `stSyntaxInfo`, when [`Replay::known`].
    syntax: HighlightingInfo,
    /// ... as the merges that built it ([`SynNode`]): what the loaded-file
    /// cache logs and restores.
    node: Rc<SynNode>,
    /// `syntax` is `node`'s: not after the cache gave a state this port does
    /// not know.
    known: bool,
    tokens: crate::interaction::highlighting::precise::TokenMap,
    /// The loaded-file cache, replayed against the previous load's log
    /// ([`crate::interaction::loaded_file_cache`]).
    cache: CacheRun,
}

impl Replay {
    /// The scope checker's warnings' highlighting (`highlightWarning`, as
    /// each was raised, before `createInterface` prints the tokens), then
    /// the file's tokens.
    pub fn start(
        scope_warnings: &[Vec<(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)>],
        file_tokens: HighlightingInfo,
        cache: CacheRun,
    ) -> (Replay, Vec<HighlightingInfo>) {
        use crate::interaction::highlighting::range::r_to_r;
        let mut out = Vec::new();
        let mut syntax = HighlightingInfo::new();
        for w in scope_warnings {
            let info = HighlightingInfo::mconcat_singletons(w.iter().map(|(r, m)| (r_to_r(r), m)));
            syntax = info.merge(&syntax);
            out.push(info);
        }
        out.push(file_tokens.clone());
        let tokens = file_tokens.into_token_map();
        let node = Rc::new(SynNode::Base(syntax.clone()));
        (Replay { syntax, node, known: true, tokens, cache }, out)
    }

    /// The state is one this port does not know from here on.
    fn poison(&mut self) {
        self.node = Rc::new(SynNode::Unknown);
        self.known = false;
    }

    /// `stSyntaxInfo` after `chunk <> stSyntaxInfo`.
    fn merge_into_syntax(&mut self, chunk: &HighlightingInfo) {
        self.syntax = chunk.merge(&self.syntax);
        self.node = Rc::new(SynNode::Merge(self.node.clone(), chunk.clone()));
    }

    /// The `stSyntaxInfo` of `target`, a state logged by this or an earlier
    /// load: replayed from the nearest state known, which is the current one
    /// when the cache restores the states of consecutive declarations.
    fn materialize(&self, target: &Rc<SynNode>) -> Option<HighlightingInfo> {
        let mut steps: Vec<Rc<SynNode>> = Vec::new();
        let mut n = target.clone();
        let mut base = loop {
            if self.known && Rc::ptr_eq(&n, &self.node) {
                break self.syntax.clone();
            }
            let p = match &*n {
                SynNode::Base(h) => break h.clone(),
                SynNode::Unknown => return None,
                SynNode::Merge(p, _) => p.clone(),
            };
            steps.push(n);
            n = p;
        };
        for s in steps.iter().rev() {
            if let SynNode::Merge(_, c) = &**s {
                base = c.merge(&base);
            }
        }
        Some(base)
    }

    /// A step of the cache's log ([`CacheMark`]).  What it prints: for the
    /// end of a declaration taken from the cache, `restorePostScopeState s`
    /// and `printSyntaxInfo (getRange d)`, the restored `stSyntaxInfo`
    /// restricted to the declaration's range (`restrictTo`).
    fn cache_step(&mut self, m: &CacheMark) -> HighlightingInfo {
        use crate::interaction::highlighting::range::range_to_range;
        let mut node = self.node.clone();
        let out = match m {
            CacheMark::Pragmas { module, opts, caching, imports_checked, cache_reset } => {
                self.cache.pragmas(module, opts, *caching, *imports_checked, *cache_reset, &mut node);
                HighlightingInfo::new()
            }
            CacheMark::DeclStart(d) => {
                self.cache.decl_start(d, &mut node);
                HighlightingInfo::new()
            }
            CacheMark::SectionEnter { erased, name, tel } => {
                self.cache.section_enter(erased, name, tel, &mut node);
                HighlightingInfo::new()
            }
            CacheMark::SectionLeave(name) => {
                self.cache.section_leave(name, &mut node);
                HighlightingInfo::new()
            }
            CacheMark::DeclEnd => match self.cache.decl_end(&self.node) {
                None => HighlightingInfo::new(),
                Some((state, r)) => match state.as_ref().and_then(|s| self.materialize(s)) {
                    Some(syntax) => {
                        self.syntax = syntax;
                        self.node = state.expect("materialized");
                        self.known = true;
                        node = self.node.clone();
                        self.syntax.inside_and_outside(range_to_range(&r)).0
                    }
                    None => {
                        self.cache.refused.get_or_insert_with(|| {
                            "a reload that takes from the loaded-file cache a declaration whose highlighting an earlier load did not compute".to_owned()
                        });
                        node = Rc::new(SynNode::Unknown);
                        HighlightingInfo::new()
                    }
                },
            },
        };
        if !Rc::ptr_eq(&node, &self.node) {
            self.poison();
        }
        out
    }

    /// Why the loaded-file cache keeps this load's highlighting from being
    /// printed faithfully, if it does.
    pub fn cache_refused(&self) -> Option<&str> {
        self.cache.refused.as_deref()
    }

    /// What the event prints.
    pub fn step(&mut self, ev: &agda_tc::interaction::highlighting::HlEvent) -> HighlightingInfo {
        use crate::interaction::highlighting::range::{r_to_r, range_to_range};
        use agda_tc::interaction::highlighting::HlLevel;
        if let Some(m) = &ev.cache {
            return self.cache_step(m);
        }
        // Inside a declaration taken from the cache: upstream did not check
        // it, and printed nothing of it.
        if self.cache.dropping() {
            return HighlightingInfo::new();
        }
        if let Some(t) = &ev.typechecks {
            return type_checks_chunk(t);
        }
        // `convert (constructorInfo <> nameInfo)`: `mconcat` of the
        // singletons, i.e. a right fold.
        let info = HighlightingInfo::mconcat_singletons(ev.builder.iter().map(|(r, m)| (r_to_r(r), m)));
        // `highlightWarning`: the warning's own highlighting, printed
        // as raised; `stTokens` is not touched (only a parse warning's
        // goes there, and those are not logged here).
        if ev.warning.is_some() {
            self.merge_into_syntax(&info);
            return info;
        }
        let r = range_to_range(&ev.range);
        let chunk = info.merge(&self.tokens.inside(r));
        if ev.level == HlLevel::Full {
            self.tokens.remove_inside(r);
            self.merge_into_syntax(&chunk);
        }
        chunk
    }

    /// `toks <- useTC stTokens; printHighlightingInfo KeepHighlighting
    /// toks`, after the last declaration (a rejected load never gets
    /// there), and the whole syntax highlighting.
    pub fn finish(self) -> (HighlightingInfo, HighlightingInfo, CacheRun) {
        let toks = self.tokens.into_info();
        let syntax = self.syntax.merge(&toks);
        (toks, syntax, self.cache)
    }
}

/// Prints a load's highlighting while the load runs: given the log after
/// each event, it replays the events whose place is final
/// ([`agda_tc::interaction::highlighting::HighlightLog::final_prefix`]) as
/// [`Session::load_highlighting`] will ([`Replay`]) and sends each chunk
/// through the session's stream.  What it sent is the start of the load's
/// highlighting in the answer ([`Session::reconcile_streamed`]).
///
/// It stops at what refuses the load's highlighting when the load ends, as
/// [`Session::load_highlighting`] checks it: the log refused, a call's range
/// in a second file, a definition site with no source file; and it waits
/// while a postponed problem is open.
struct HighlightStreamer {
    file: String,
    md_only_agda_blocks: bool,
    method: HighlightingMethod,
    module_to_source: ModuleToSource,
    stream: std::rc::Rc<std::cell::RefCell<ResponseStream>>,
    streamed: std::rc::Rc<std::cell::Cell<usize>>,
    sent: std::rc::Rc<std::cell::RefCell<Vec<(Sent, Response)>>>,
    state: std::cell::RefCell<StreamerState>,
    /// The load is running: the log outlives it (later commands log into
    /// it), and nothing goes out after the load's answer.
    live: std::rc::Rc<std::cell::Cell<bool>>,
    /// The loaded-file cache the load starts from.
    cache: std::cell::RefCell<Option<CacheRun>>,
}

#[derive(Default)]
struct StreamerState {
    replay: Option<Replay>,
    /// The next event of the log to replay.
    next: usize,
    stopped: bool,
    /// The file of the first `typechecks` range.
    file: Option<agda_utils::AbsolutePath>,
}

impl HighlightStreamer {
    fn notify(&self, log: &agda_tc::interaction::highlighting::HighlightLog) {
        if !self.live.get() {
            return;
        }
        let mut st = self.state.borrow_mut();
        if st.stopped {
            return;
        }
        if log.refused.is_some() {
            st.stopped = true;
            return;
        }
        if !log.interactive || !log.pending_problems.is_empty() {
            return;
        }
        let limit = log.final_prefix();
        if limit <= st.next {
            return;
        }
        if st.replay.is_none() {
            let Ok(source) = std::fs::read_to_string(&self.file) else {
                st.stopped = true;
                return;
            };
            let Some(tokens) = generate_token_info_from_source(self.md_only_agda_blocks, &self.file, &source)
            else {
                st.stopped = true;
                return;
            };
            let cache = self.cache.borrow_mut().take().expect("the streamer starts once");
            let (replay, first) = Replay::start(&log.scope_warnings, tokens, cache);
            st.replay = Some(replay);
            for info in first {
                self.send(info, log);
            }
        }
        while st.next < limit {
            let ev = &log.events[st.next];
            if let Some(t) = ev.typechecks.as_deref() {
                for f in [t.pre.file(), t.r.file()].into_iter().filter_map(|f| f.path()) {
                    match &st.file {
                        None => st.file = Some(f),
                        Some(f0) if *f0 == f => {}
                        Some(_) => {
                            st.stopped = true;
                            return;
                        }
                    }
                }
            }
            let mut mod_src = self.module_to_source.clone();
            for (m, p) in &log.module_paths {
                mod_src.insert(m.clone(), *p);
            }
            let known = ev.builder.iter().all(|(_, m)| {
                m.definition_site
                    .iter()
                    .all(|d| mod_src.top_level_module_file_path(&d.module).is_some())
            });
            if !known {
                st.stopped = true;
                return;
            }
            let replay = st.replay.as_mut().expect("started");
            let info = replay.step(ev);
            if replay.cache_refused().is_some() {
                st.stopped = true;
                return;
            }
            st.next += 1;
            self.send(info, log);
        }
    }

    fn send(&self, info: HighlightingInfo, log: &agda_tc::interaction::highlighting::HighlightLog) {
        if info.is_empty() {
            return;
        }
        let mut mod_src = self.module_to_source.clone();
        for (m, p) in &log.module_paths {
            mod_src.insert(m.clone(), *p);
        }
        let r = Response::Resp_HighlightingInfo(
            info,
            RemoveTokenBasedHighlighting::KeepHighlighting,
            self.method,
            mod_src,
        );
        (self.stream.borrow_mut().0)(&r, None);
        self.streamed.set(self.streamed.get() + 1);
        self.sent.borrow_mut().push((Sent::Chunk, r));
    }
}

impl Session {
    /// The highlighting a successful `NonInteractive` load prints, as

    /// `Resp_HighlightingInfo` responses in upstream's order, or why it
    /// cannot be produced faithfully (then the whole load is refused).
    ///
    /// `Interaction/Imports.hs:1389-1517`:
    ///
    /// 1. `printHighlightingInfo KeepHighlighting fileTokenInfo`;
    /// 2. `generateAndPrintSyntaxInfo d Partial False` per top-level
    ///    declaration, and
    /// 3. `generateAndPrintSyntaxInfo d Full True` per `highlight_` — both
    ///    logged by the type checker as events, replayed here against
    ///    `stTokens` (`Generate.hs:170-184`: `insideAndOutside` of the
    ///    declaration's range; only `Full` consumes the tokens);
    /// 4. the left-over `stTokens`;
    /// 5. `printUnsolvedInfo` ([`Session::unsolved_highlighting`] of the
    ///    returned builder), and the warnings' highlighting
    ///    (`highlightWarning`), refused here.
    ///
    /// `leftover` is false for a rejected load, which stops before step 4.
    /// Also returned: the log's unsolved-state builder and error range.
    ///
    /// `printHighlightingInfo` sends nothing for an empty map.
    #[allow(clippy::type_complexity)]
    fn load_highlighting(
        &self,
        file: &str,
        warnings: &[String],
        log: Option<agda_tc::interaction::highlighting::HighlightLog>,
        leftover: bool,
    ) -> Result<
        (
            Vec<Response>,
            Vec<(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)>,
            Option<agda_syntax::position::Range>,
        ),
        String,
    > {
        // Every warning a `Checked` load reports was either highlighted
        // below (the parser's and scope checker's, `scope_warnings`) or
        // refused the log (the type checker's).
        let _ = warnings;
        let Some(log) = log else {
            return Err("this loader logs no highlighting".into());
        };
        if let Some(why) = log.refused {
            return Err(why);
        }
        // At `Interactive`, `traceCall`'s `highlightAsTypeChecked` adds
        // `typechecks` chunks while checking, which the loader logs among the
        // events when it can (`set_interactive_highlighting`); a loader that
        // did not is answered only for a load that makes no highlighted call.
        if self.highlighting_level == HighlightingLevel::Interactive && !log.interactive && !log.interactive_trivial {
            return Err(
                "highlighting at the Interactive level (highlightAsTypeChecked) is not ported".into(),
            );
        }
        // `highlightAsTypeChecked` prints positions only, whatever file a
        // call's range is in; this port has calls whose range is the
        // definition site of an imported name where upstream's has none
        // (the head of an overloaded literal, `test/interaction/Issue2565`).
        if self.highlighting_level == HighlightingLevel::Interactive {
            let mut files = log
                .events
                .iter()
                .filter_map(|e| e.typechecks.as_deref())
                .flat_map(|t| [t.pre.file(), t.r.file()])
                .filter_map(|f| f.path());
            if let Some(f0) = files.next() {
                if files.any(|f| f != f0) {
                    return Err(
                        "highlighting at the Interactive level of a call whose range is in \
                         another file"
                            .into(),
                    );
                }
            }
        }
        if self.highlighting_level == HighlightingLevel::Interactive && !log.pending_problems.is_empty() {
            return Err(
                "highlighting at the Interactive level of a load that leaves a postponed \
                 type-checking problem unsolved (when agda tries it again is not matched)"
                    .into(),
            );
        }
        let unsolved = log.unsolved.clone();
        let error_range = log.error_range.clone();
        let path = std::path::PathBuf::from(file);
        // Read as `readTextFile` reads it (BOM stripped, line endings
        // converted), as the parser did.
        let source = agda_utils::utf8::decode_text(&std::fs::read(&path).map_err(|e| e.to_string())?)
            .ok_or_else(|| format!("{} is not UTF-8", path.display()))?;
        // `generateTokenInfoFromSource`.  A file that does not lex cannot
        // have been loaded, so `None` here is not a case to answer.
        let Some(file_tokens) = self.generate_token_info_from_source(&path.to_string_lossy(), &source)
        else {
            return Err("the loaded file's tokens could not be highlighted".into());
        };
        let mut mod_src = self.module_to_source.clone();
        for (m, p) in &log.module_paths {
            mod_src.insert(m.clone(), *p);
        }
        for ev in &log.events {
            for (_, m) in &ev.builder {
                for d in m.definition_site.iter() {
                    if mod_src.top_level_module_file_path(&d.module).is_none() {
                        return Err(format!("no source file for module {}", d.module));
                    }
                }
            }
        }
        let (chunks, _, cache) =
            replay_highlight_log(&log.scope_warnings, &log.events, file_tokens, leftover, self.cache_run());
        if let Some(why) = cache.refused {
            return Err(why);
        }
        let out = chunks
            .into_iter()
            .filter(|info| !info.is_empty())
            .map(|info| {
                Response::Resp_HighlightingInfo(
                    info,
                    RemoveTokenBasedHighlighting::KeepHighlighting,
                    self.highlighting_method,
                    mod_src.clone(),
                )
            })
            .collect::<Vec<_>>();
        self.hl_answered.set(Some(out.len()));
        Ok((out, unsolved, error_range))
    }

    /// `convert` of a `HighlightingInfoBuilder` the type checker computed:
    /// `mconcat` of the singletons, a right fold.
    fn convert_builder(items: &[(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)]) -> HighlightingInfo {
        use crate::interaction::highlighting::range::r_to_r;
        HighlightingInfo::mconcat_singletons(items.iter().map(|(r, m)| (r_to_r(r), m)))
    }

    /// `printUnsolvedInfo` (`Imports.hs:1515`): the unsolved metas' and
    /// constraints' highlighting the loader computed, as a response unless
    /// it is empty.
    fn unsolved_highlighting(
        &self,
        unsolved: &[(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)],
    ) -> Vec<Response> {
        let info = Self::convert_builder(unsolved);
        if info.is_empty() {
            return vec![];
        }
        vec![Response::Resp_HighlightingInfo(
            info,
            RemoveTokenBasedHighlighting::KeepHighlighting,
            self.highlighting_method,
            self.module_to_source.clone(),
        )]
    }

    /// `cmd_load'`: load a file into the session.
    ///
    /// The prologue is upstream's, verbatim in effect: forget the previous
    /// current file and interaction points, say so (`displayStatus`, which
    /// cannot print `"Checked"` because there is no current file), clear the
    /// info buffer (`Resp_ClearRunningInfo`) and clear the old highlighting.
    /// Then the front end runs.
    ///
    /// A rejection produces exactly the responses `handleCommand`'s
    /// `handleErr` produces: the error, the jump-to-error, the (empty)
    /// highlighting for it, and a final status line.  "Cannot say" produces an
    /// [`Unimplemented`], which the frontends render as an error in the
    /// `*Error*` buffer — never a `"Checked"` status and never an empty goal
    /// list.
    ///
    /// `after` is `cmd_load'`'s continuation argument, the one thing that
    /// differs between its two callers here.  It matters: the continuation is
    /// the *only* place a successful load emits anything beyond the status
    /// line, and giving `Cmd_load_no_metas` `Cmd_load`'s continuation would
    /// make a clean load answer with an `*All Goals*` buffer upstream never
    /// sends.  See [`AfterLoad`].
    fn cmd_load(
        &mut self,
        file: &str,
        argv: &[String],
        after: AfterLoad,
        loader: &mut dyn FileLoader,
        stream: bool,
    ) -> Vec<Response> {
        self.sent.borrow_mut().clear();
        self.hl_answered.set(None);
        self.pending_cache = None;
        let out = self.cmd_load_(file, argv, after, loader, stream);
        if let Some(c) = self.pending_cache.take() {
            self.file_cache = c;
        }
        self.reconcile_streamed(out)
    }

    /// The loaded-file cache as this load starts from it: under
    /// `--interaction` only (`activateLoadedFileCache`'s
    /// `optGHCiInteraction`).
    fn cache_run(&self) -> CacheRun {
        CacheRun::new(!self.json, &self.file_cache)
    }

    /// The loaded-file cache once a load is past `setIncludeDirs` (whose
    /// `resetAllState` empties it when the include directories changed)
    /// and its imports (each type-checked one's `createInterfaceIsolated`
    /// runs `cleanCachedLog`), before the loaded module's check.
    fn cache_before_checking(cache: &FileCache, imports_checked: bool, reset: bool) -> FileCache {
        if reset {
            FileCache::Nothing
        } else if imports_checked {
            cache.cleaned()
        } else {
            cache.clone()
        }
    }

    /// The loaded-file cache a load leaves (`cacheCurrentLog`), from its
    /// highlighting log: the previous one when the load did not reach type
    /// checking.  `undecided`: this port stopped where upstream went on.
    ///
    /// The log is replayed here as [`Session::load_highlighting`] replays
    /// it, for the states the cache keeps; a load whose highlighting this
    /// port could not compute leaves states it does not know.
    fn cache_after_load(
        &self,
        file: &str,
        log: Option<&agda_tc::interaction::highlighting::HighlightLog>,
        highlighting_on: bool,
        undecided: bool,
        imports_checked: bool,
        reset: bool,
    ) -> FileCache {
        if self.json {
            return self.file_cache.clone();
        }
        // For a load that stopped before the loaded module was checked.
        let unchanged = || Self::cache_before_checking(&self.file_cache, imports_checked, reset);
        let Some(log) = log else {
            // Not logged: a load that stopped before type checking (a parse
            // or scope error), or one this port did not follow.
            return if highlighting_on && !undecided { unchanged() } else { FileCache::unknown() };
        };
        if log.scope_stage {
            return unchanged();
        }
        let tokens = if log.refused.is_none() {
            std::fs::read(file)
                .ok()
                .and_then(|b| agda_utils::utf8::decode_text(&b))
                .and_then(|src| self.generate_token_info_from_source(file, &src))
        } else {
            None
        };
        let known = tokens.is_some();
        let (mut replay, _) = Replay::start(&log.scope_warnings, tokens.unwrap_or_default(), self.cache_run());
        if !known {
            replay.poison();
        }
        for ev in &log.events {
            if known || ev.cache.is_some() {
                replay.step(ev);
            }
        }
        let (_, _, cache) = replay.finish();
        cache.finish(&unchanged(), undecided)
    }

    /// The answer to a load some of whose highlighting chunks went out while
    /// it ran ([`HighlightStreamer`]): what went out, in the order it went
    /// out, then the rest of `out`, the answer as computed afterwards.
    ///
    /// When the answer carries the load's highlighting, the chunks that went
    /// out are its first ones and the running info that went out is all of
    /// the answer's that comes before them, so this is `out` itself.  When
    /// it does not (the load's highlighting was refused when it ended), the
    /// chunks that went out are cleared (`Resp_ClearHighlighting
    /// NotOnlyTokenBased`) before the rest of the answer: nothing of a
    /// refused load's highlighting stays in the buffer.
    fn reconcile_streamed(&self, out: Vec<Response>) -> Vec<Response> {
        let sent = std::mem::take(&mut *self.sent.borrow_mut());
        let chunks: Vec<&HighlightingInfo> = sent
            .iter()
            .filter(|(k, _)| *k == Sent::Chunk)
            .filter_map(|(_, r)| match r {
                Response::Resp_HighlightingInfo(info, ..) => Some(info),
                _ => None,
            })
            .collect();
        if chunks.is_empty() {
            return out;
        }
        let n_prologue = sent.iter().filter(|(k, _)| *k == Sent::Prologue).count();
        let mut n_running = sent.iter().filter(|(k, _)| *k == Sent::Running).count();
        // The answer's highlighting responses, after its prologue: the load's
        // own come first (a load that streams has no parser-warning chunks).
        let answered: Vec<&HighlightingInfo> = out
            .iter()
            .skip(n_prologue)
            .filter_map(|r| match r {
                Response::Resp_HighlightingInfo(info, ..) => Some(info),
                _ => None,
            })
            .collect();
        let matches = self.hl_answered.get().is_some_and(|n| n >= chunks.len())
            && answered.len() >= chunks.len()
            && answered.iter().zip(&chunks).all(|(a, b)| a == b);
        if !matches && std::env::var_os("RAGDA_STREAM_DEBUG").is_some() {
            eprintln!(
                "ragda: streamed highlighting not answered ({} chunks streamed, {:?} answered)",
                chunks.len(),
                self.hl_answered.get()
            );
        }
        let mut n_chunks = if matches { chunks.len() } else { 0 };
        let mut result: Vec<Response> = sent.into_iter().map(|(_, r)| r).collect();
        if !matches {
            result.push(Response::Resp_ClearHighlighting(TokenBased::NotOnlyTokenBased));
        }
        for r in out.into_iter().skip(n_prologue) {
            match &r {
                Response::Resp_RunningInfo(..) if n_running > 0 => n_running -= 1,
                Response::Resp_HighlightingInfo(..) if n_chunks > 0 => n_chunks -= 1,
                _ => result.push(r),
            }
        }
        result
    }

    fn cmd_load_(
        &mut self,
        file: &str,
        argv: &[String],
        after: AfterLoad,
        loader: &mut dyn FileLoader,
        stream: bool,
    ) -> Vec<Response> {
        self.state.interaction_points.clear();
        self.state.interaction_points_are_complete = false;
        self.state.current_file = None;
        self.state.checked = false;
        self.loaded = None;
        // `pragma_status` survives into the new load's first status line:
        // upstream's pragma options are those of the previous check until
        // this one replaces them (`test/interaction/PragmasRespected`: the
        // reload starts with `"ShowImplicit"`).

        let mut out = vec![
            self.display_status(),
            Response::Resp_ClearRunningInfo,
            Response::Resp_ClearHighlighting(TokenBased::NotOnlyTokenBased),
        ];

        // The two failing arms end in `handleErr`'s response sequence.  A load
        // that cannot be decided is reported as an error too — the *only*
        // other thing it could be reported as is a success, and it is not one.
        // Upstream prints the load's highlighting at `NonInteractive` and
        // above; `Interactive` adds the type checker's `highlightAsTypeChecked`
        // chunks, which are not logged, and is refused before this.
        let highlighting_on = self.highlighting_level != HighlightingLevel::None;
        loader.set_highlighting(highlighting_on);
        loader.set_interactive_highlighting(self.highlighting_level == HighlightingLevel::Interactive);
        // `stream`: the prologue, and then each running-info message as the
        // loader finds its place final, go out now ([`Session::set_stream`]);
        // all of them stay in `out`, in the same places.
        let streaming = stream && self.stream.is_some();
        let hl_live = std::rc::Rc::new(std::cell::Cell::new(false));
        if streaming {
            for r in &out {
                self.stream_now(r);
            }
            if let Some(s) = self.stream.clone() {
                let streamed = self.streamed.clone();
                let sent = self.sent.clone();
                let hl = self.buffer_highlighting_map();
                let s2 = s.clone();
                loader.set_running_info_sink(Some(Box::new(move |level, msg: &str, report| {
                    let s = &s2;
                    let r = running_info_response(level, msg.to_owned(), report);
                    (s.borrow_mut().0)(&r, hl.as_ref());
                    streamed.set(streamed.get() + 1);
                    sent.borrow_mut().push((Sent::Running, r));
                })));
                // At `Interactive`, the highlighting too, as the type checker
                // computes it: upstream's `highlightAsTypeChecked` prints
                // each chunk at once, so the editor colours the file while it
                // is checked.
                if self.highlighting_level == HighlightingLevel::Interactive {
                    hl_live.set(true);
                    let streamer = HighlightStreamer {
                        live: hl_live.clone(),
                        file: file.to_owned(),
                        md_only_agda_blocks: self.md_only_agda_blocks,
                        method: self.highlighting_method,
                        module_to_source: self.module_to_source.clone(),
                        stream: s.clone(),
                        streamed: self.streamed.clone(),
                        sent: self.sent.clone(),
                        state: std::cell::RefCell::new(StreamerState::default()),
                        cache: std::cell::RefCell::new(Some(self.cache_run())),
                    };
                    loader.set_highlight_sink(Some(agda_tc::interaction::highlighting::HighlightSink(
                        std::rc::Rc::new(move |log| streamer.notify(log)),
                    )));
                }
            }
        }
        // The diagnostics' regions are noted afresh by each load
        // (`agda_syntax::common::pretty::annotate_noted`).
        agda_syntax::common::pretty::clear_noted();
        agda_syntax::scope::monad::clear_local_binding_sites();
        let mut result = loader.load(file, argv);
        hl_live.set(false);
        // The loaded-file cache this load leaves for the next (committed once
        // it has answered, [`Session::cmd_load`]).  A main module answered
        // from its interface never reached `createInterface`.
        self.pending_cache = Some(match &result {
            LoadResult::Checked { replayed: Some(_), .. } => self.file_cache.clone(),
            LoadResult::Checked { highlighting, .. }
            | LoadResult::Goals { highlighting, .. }
            | LoadResult::Rejected { highlighting, .. } => {
                let cleaned = loader.imports_checked();
                let reset = loader.cache_reset();
                self.cache_after_load(file, highlighting.as_ref(), highlighting_on, false, cleaned, reset)
            }
            LoadResult::Undecided { .. } => {
                let partial = loader.take_partial_highlighting();
                let cleaned = loader.imports_checked();
                let reset = loader.cache_reset();
                if self.json {
                    self.file_cache.clone()
                } else if loader.stopped_before_checking() {
                    Self::cache_before_checking(&self.file_cache, cleaned, reset)
                } else {
                    self.cache_after_load(file, partial.as_ref(), highlighting_on, true, cleaned, reset)
                }
            }
        });
        if streaming {
            loader.set_running_info_sink(None);
            loader.set_highlight_sink(None);
        }
        for (m, p) in loader.take_rejected_module_paths() {
            self.module_to_source.insert(m, p);
        }
        // A load that stopped on a parse or scope error: `highlightWarning`
        // printed the parser's warnings as `parseSource` raised them, before
        // anything of the module was checked (its running info included).
        if let LoadResult::Rejected { highlighting: Some(log), .. } = &mut result {
            if highlighting_on && log.scope_stage && log.refused.is_none() {
                for w in std::mem::take(&mut log.parse_warnings) {
                    let chunk = self.unsolved_highlighting(&w);
                    // The loader held back all of the running info of a
                    // load with parser warnings, which these go before:
                    // only the prologue went out.
                    debug_assert!(chunk.is_empty() || self.streamed.get() <= 3);
                    out.extend(chunk);
                }
            }
        }
        out.extend(
            loader
                .take_running_info_reports()
                .into_iter()
                .map(|(level, msg, report)| running_info_response(level, msg, report)),
        );
        // The main module's own report ([`ModuleReport`]): one read from its
        // interface reports before its highlighting, as one whose load prints
        // no highlighting does; one checked, after the highlighting the
        // check printed (below).  A rejected load printed none.
        let mut report = match loader.take_module_report() {
            Some(_) if matches!(result, LoadResult::Rejected { .. } | LoadResult::Undecided { .. }) => None,
            Some(ModuleReport::Checked(m)) if highlighting_on => Some(m),
            Some(ModuleReport::Checked(m) | ModuleReport::Loaded(m)) => {
                out.push(module_report_info(m));
                None
            }
            None => None,
        };
        // A load with goals, unsolved metas or constraints, or error warnings
        // only (`test/interaction/HighlightSafePostulate`,
        // `HighlightMissingDefinition`: the scope checker's warnings, already
        // in the log): the `Checked` load's highlighting, then
        // `printUnsolvedInfo` (`Imports.hs:1515`), before the goals.
        let mut goals_highlighted = false;
        let result = match result {
            LoadResult::Goals {
                goals,
                interaction_points,
                warnings,
                errors,
                module,
                loaded,
                highlighting,
            } if highlighting_on => {
                match self.load_highlighting(file, &warnings, highlighting, true) {
                    Ok((chunks, unsolved, _)) => {
                        out.extend(chunks);
                        out.extend(self.unsolved_highlighting(&unsolved));
                        out.extend(report.take().map(module_report_info));
                        goals_highlighted = true;
                    }
                    Err(detail) => {
                        out.extend(self.refuse_load(detail));
                        return out;
                    }
                }
                LoadResult::Goals {
                    goals,
                    interaction_points,
                    warnings,
                    errors,
                    module,
                    loaded,
                    highlighting: None,
                }
            }
            r => r,
        };
        let result: Result<(String, Vec<String>, Option<(String, u32)>, Option<(bool, bool)>), String> = match result {
            LoadResult::Checked {
                warnings,
                module,
                loaded,
                highlighting,
                replayed,
            } => {
                // The highlighting `cmdLoad'` prints between the prologue and
                // the status line, or a refusal of the whole load.
                let chunks = if let Some(r) = replayed {
                    // `ifTopLevelAndHighlightingLevelIs NonInteractive $
                    // highlightFromInterface i sf` (`Imports.hs:1170`):
                    // `printHighlightingInfo KeepHighlighting
                    // (iHighlighting i)`, nothing for an empty map.
                    if highlighting_on && !r.info.is_empty() {
                        let mut mod_src = self.module_to_source.clone();
                        for (m, p) in &r.module_paths {
                            mod_src.insert(m.clone(), *p);
                        }
                        let unknown = r.info.to_list().iter().find_map(|(_, a)| {
                            a.definition_site
                                .as_ref()
                                .filter(|d| mod_src.top_level_module_file_path(&d.module).is_none())
                        });
                        if let Some(d) = unknown {
                            out.extend(self.handle_err(
                                Unimplemented {
                                    command: "Cmd_load",
                                    requires: Requires::TypeChecker,
                                    detail: Some(format!("no source file for module {}", d.module)),
                                }
                                .message(),
                                None,
                            ));
                            return out;
                        }
                        vec![Response::Resp_HighlightingInfo(
                            r.info,
                            RemoveTokenBasedHighlighting::KeepHighlighting,
                            self.highlighting_method,
                            mod_src,
                        )]
                    } else {
                        Vec::new()
                    }
                } else if highlighting_on {
                    // `printUnsolvedInfo` is empty: a `Checked` load has no
                    // unsolved meta or constraint.
                    match self.load_highlighting(file, &warnings, highlighting, true) {
                        Ok((chunks, _, _)) => chunks,
                        Err(detail) => {
                            out.extend(self.refuse_load(detail));
                            return out;
                        }
                    }
                } else {
                    Vec::new()
                };
                out.extend(chunks);
                out.extend(report.take().map(module_report_info));
                // `when (t == t') $ modify $ \st -> st { theInteractionPoints
                // = is, theCurrentFile = Just (CurrentFile ...) }`.  `is` is
                // empty by the loader's promise; see [`LoadResult`].
                let stamp = std::fs::metadata(file).and_then(|m| m.modified()).ok();
                // `fp <- liftIO $ absolute file`.  A path that cannot be made
                // absolute is one the loader cannot have read, so the arm is
                // unreachable; refusing rather than guessing keeps
                // `theCurrentFile` meaning "this exact file is loaded".
                match AbsolutePath::new(file) {
                    Ok(path) => {
                        self.state.current_file = Some(CurrentFile {
                            path,
                            module,
                            args: argv.to_vec(),
                            stamp,
                        });
                        self.state.interaction_points_are_complete = true;
                    }
                    Err(e) => {
                        return {
                            out.extend(self.handle_err(
                                format!("Cannot read file {file}\nError: {e}"),
                                None,
                            ));
                            out
                        }
                    }
                }
                // `status`: `sChecked` is `null . miWarnings` of the visited
                // module, and `miWarnings` is `getAllWarnings' isMain
                // ErrorWarnings` (`Imports.hs:1556`): the *error* warnings
                // only (unsolved metas and constraints, and the warnings that
                // `errorWarnings` makes fatal).  A `Checked` load has none of
                // those — any of them fails the verdict — so it is `"Checked"`
                // whatever benign warnings it printed (`test/interaction/empty`,
                // `noinfixdecl`, `Issue3989`).  `Issue1036`'s "There should not
                // be a (Checked) status" is a load with a goal: the `Goals` arm.
                // An error warning that did not fail the load (an unsolved meta
                // under `--allow-unsolved-metas`) renders as `error: [...]`.
                self.state.checked = warnings.iter().all(|w| !w.contains("error: ["));
                self.loaded = loaded;
                self.pragma_status = self.loaded.as_ref().and_then(|l| l.0.pragma_status());
                match after {
                    // `cmd_load' ... $ \_ -> interpret $ Cmd_metas AsIs`,
                    // whose body is `display_info . Info_AllGoalsWarnings ms
                    // =<< getWarningsAndNonFatalErrors`.
                    AfterLoad::ShowGoals => {
                        out.extend(self.display_info(DisplayInfo::Info_AllGoalsWarnings(
                            AllGoalsWarnings::no_goals(warnings, Vec::new()),
                        )));
                    }
                    // `\ result -> Imp.raiseNonFatalErrors result;
                    // unlessM (null <$> getOpenMetas) __IMPOSSIBLE__` — a
                    // raise that cannot fire on this path and an assertion.
                    // No `display_info` at all: `Cmd_load_no_metas` answers a
                    // clean load with the status line and nothing else.
                    AfterLoad::Nothing => {}
                    // `interpret (Cmd_compile backend file argv)`'s
                    // continuation (`InteractionTop.hs:498-504`): with no
                    // error warning (`crWarnings`), `callBackend`, whose
                    // `reportS` lines are running info, then
                    // `display_info . Info_CompilationOk backend =<<
                    // getWarningsAndNonFatalErrors`.  An error warning would
                    // be `Info_CompilationError`, which is not rendered here.
                    AfterLoad::Compile(backend) => {
                        if !self.state.checked {
                            out.extend(self.refuse_compile(
                                "the load left an error warning, which Cmd_compile reports as \
                                 Info_CompilationError; that is not rendered here"
                                    .to_owned(),
                            ));
                            return out;
                        }
                        match loader.compile(backend, file, argv) {
                            Ok(logs) => {
                                out.extend(
                                    logs.into_iter().map(|(level, msg)| Response::Resp_RunningInfo(level, msg.into())),
                                );
                                out.extend(self.display_info(DisplayInfo::Info_CompilationOk(
                                    backend,
                                    warnings,
                                    Vec::new(),
                                )));
                            }
                            Err(detail) => out.extend(self.refuse_compile(detail)),
                        }
                    }
                }
                return out;
            }
            // Highlighting on and not highlighted: unreachable (the arm above
            // returns when it cannot highlight); refused all the same.
            LoadResult::Goals { .. } if highlighting_on && !goals_highlighted => {
                Err("highlighting this load with goals is not ported".to_owned())
            }
            LoadResult::Goals {
                goals,
                interaction_points,
                warnings,
                errors,
                module,
                loaded,
                highlighting: _,
            } => {
                // `Cmd_load_no_metas`'s continuation is
                // `raiseNonFatalErrors`, which raises the unsolved metas as
                // an error this port does not render; refuse rather than
                // print a different one.
                if after == AfterLoad::ShowGoals {
                    self.loaded = loaded;
                    self.pragma_status = self.loaded.as_ref().and_then(|l| l.0.pragma_status());
                }
                // `Cmd_compile` loads with `allowUnsolved = False` (but for
                // the LaTeX backends), so upstream's load fails on the
                // unsolved metas with an error that is not rendered here.
                if let AfterLoad::Compile(_) = after {
                    out.extend(self.refuse_compile(
                        "the module has unsolved goals, which Cmd_compile's load raises as an \
                         error that is not rendered here"
                            .to_owned(),
                    ));
                    return out;
                }
                if after == AfterLoad::Nothing {
                    Err(
                        "the module has unsolved goals, which this command raises as an \
                         error that is not rendered here"
                            .to_owned(),
                    )
                } else {
                    let stamp = std::fs::metadata(file).and_then(|m| m.modified()).ok();
                    match AbsolutePath::new(file) {
                        Ok(path) => {
                            self.state.current_file = Some(CurrentFile {
                                path,
                                module,
                                args: argv.to_vec(),
                                stamp,
                            });
                            self.state.interaction_points = interaction_points;
                            self.state.interaction_points_are_complete = true;
                        }
                        Err(e) => {
                            out.extend(self.handle_err(
                                format!("Cannot read file {file}\nError: {e}"),
                                None,
                            ));
                            return out;
                        }
                    }
                    // An unsolved meta is a warning in `miWarnings`, so
                    // `sChecked` is `False`.
                    self.state.checked = false;
                    let a = self.with_json_goals(AllGoalsWarnings::reified(goals, warnings, errors));
                    out.extend(self.display_info(DisplayInfo::Info_AllGoalsWarnings(a)));
                    return out;
                }
            }
            // A rejected load prints the highlighting the declarations before
            // the error logged (no left-over tokens: `createInterface` never
            // gets there), then `handleErr`'s `convert $ errorHighlighting e
            // <> computeUnsolvedInfo` (`InteractionTop.hs:218-245`) in place
            // of its empty highlighting.
            LoadResult::Rejected {
                message,
                jump_to,
                highlighting,
                warnings,
                error_range,
                warning_highlighting,
                pragma_status,
            } if highlighting_on =>
            {
                // `typeCheckMain` starts from the command line's options
                // and sets the file's from its pragmas.
                let flags = pragma_status
                    .unwrap_or((self.state.show_implicit_arguments, self.state.show_irrelevant_arguments));
                match self.rejected_highlighting(file, &message, highlighting, error_range, warning_highlighting) {
                    Ok((chunks, info)) => {
                        out.extend(chunks);
                        out.extend(self.handle_err_with(message, warnings, jump_to, info, Some(flags)));
                        return out;
                    }
                    Err(detail) => Err(detail),
                }
            }
            LoadResult::Rejected { message, jump_to, warnings, pragma_status, .. } => {
                let flags = pragma_status
                    .unwrap_or((self.state.show_implicit_arguments, self.state.show_irrelevant_arguments));
                Ok((message, warnings, jump_to, Some(flags)))
            }
            LoadResult::Undecided { detail } => Err(detail),
        };

        match result {
            Ok((message, warnings, jump_to, flags)) => {
                out.extend(self.handle_err_with(message, warnings, jump_to, HighlightingInfo::new(), flags))
            }
            Err(detail) => out.extend(self.refuse_load(detail)),
        }
        out
    }

    /// `give_gen`'s command half: run the loaded module's `give_ref`, then
    /// `modifyTheInteractionPoints $ replace ii iis'`, `Resp_GiveAction`, and
    /// `interpret $ Cmd_metas AsIs`.
    fn give_gen(
        &mut self,
        command: &'static str,
        ii: agda_syntax::common::InteractionId,
        s: &str,
        run: impl FnOnce(&mut dyn LoadedModule) -> Result<GiveOutcome, CommandFailure>,
    ) -> Result<Vec<Response>, Unimplemented> {
        // `unless (null s)`: an empty give does nothing at all.
        if s.trim().is_empty() {
            return Ok(vec![]);
        }
        let highlighting_on = self.highlighting_level != HighlightingLevel::None;
        if let Some(h) = self.loaded.as_mut() {
            if !h.0.set_give_highlighting(highlighting_on) {
                return Err(Unimplemented {
                    command,
                    requires: Requires::TypeChecker,
                    detail: Some(
                        "highlighting a give against a load that logged no highlighting".to_owned(),
                    ),
                });
            }
        }
        let r = match self.loaded.as_mut() {
            Some(h) => run(&mut *h.0),
            None => Err(CommandFailure::Unimplemented(
                "there is no loaded module to give in".to_owned(),
            )),
        };
        match r {
            Ok(g) => {
                let mut points = Vec::with_capacity(self.state.interaction_points.len());
                for y in &self.state.interaction_points {
                    if *y == ii {
                        points.extend(g.new_points.iter().copied());
                    } else {
                        points.push(*y);
                    }
                }
                self.state.interaction_points = points;
                let mut out = Vec::new();
                // `printHighlightingInfo KeepHighlighting =<<
                // generateTokenInfoFromString rng s; highlightExpr ae`, each
                // sent only when non-empty; `highlightExpr` runs under
                // `eHighlightingMethod = Direct`.
                if let Some(hl) = g.highlighting {
                    let mut mod_src = self.module_to_source.clone();
                    for (m, p) in &hl.module_paths {
                        mod_src.insert(m.clone(), *p);
                    }
                    if !hl.tokens.is_empty() {
                        out.push(Response::Resp_HighlightingInfo(
                            hl.tokens,
                            RemoveTokenBasedHighlighting::KeepHighlighting,
                            self.highlighting_method,
                            mod_src.clone(),
                        ));
                    }
                    let info = Self::convert_builder(&hl.syntax);
                    if !info.is_empty() {
                        out.push(Response::Resp_HighlightingInfo(
                            info,
                            RemoveTokenBasedHighlighting::KeepHighlighting,
                            HighlightingMethod::Direct,
                            mod_src,
                        ));
                    }
                }
                out.push(Response::Resp_GiveAction(ii, g.result));
                match self.cmd_metas(crate::interaction::base::Rewrite::AsIs) {
                    Ok(rs) => out.extend(rs),
                    Err(u) => out.extend(u.into_responses(self.status())),
                }
                Ok(out)
            }
            Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                command,
                requires: Requires::TypeChecker,
                detail: Some(d),
            }),
            Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
        }
    }

    /// `interpret (Cmd_metas AsIs)` against the loaded module.
    /// A goal-specific display: ask the loaded module, wrap the body.
    fn goal_display(
        &mut self,
        command: &'static str,
        q: GoalQuery<'_>,
        wrap: impl FnOnce(agda_syntax::common::pretty::AnnText) -> DisplayInfo,
    ) -> Result<Vec<Response>, Unimplemented> {
        let r = match self.loaded.as_mut() {
            Some(h) => h.0.goal_display(&q),
            None => Err(CommandFailure::Unimplemented(
                "there is no loaded module to answer in".to_owned(),
            )),
        };
        match r {
            Ok(s) => Ok(self.display_info(wrap(s))),
            Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                command,
                requires: Requires::TypeChecker,
                detail: Some(d),
            }),
            Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
        }
    }

    /// A top-level command: ask the loaded module, wrap the body.
    fn toplevel(
        &mut self,
        command: &'static str,
        q: TopQuery<'_>,
        wrap: impl FnOnce(agda_syntax::common::pretty::AnnText) -> DisplayInfo,
    ) -> Result<Vec<Response>, Unimplemented> {
        let r = match self.loaded.as_mut() {
            Some(h) => h.0.toplevel(&q),
            None => Err(CommandFailure::Unimplemented(
                "there is no loaded module to answer in".to_owned(),
            )),
        };
        match r {
            Ok(s) => Ok(self.display_info(wrap(s))),
            Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                command,
                requires: Requires::TypeChecker,
                detail: Some(d),
            }),
            Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
        }
    }

    fn cmd_metas(&mut self, norm: crate::interaction::base::Rewrite) -> Result<Vec<Response>, Unimplemented> {
        let goals = match self.loaded.as_mut() {
            Some(h) => h.0.metas(norm),
            None => Err(CommandFailure::Unimplemented(
                "there is no loaded module to list the goals of".to_owned(),
            )),
        };
        match goals {
            Ok((goals, warnings, errors)) => {
                let a = self.with_json_goals(AllGoalsWarnings::reified(goals, warnings, errors));
                Ok(self.display_info(DisplayInfo::Info_AllGoalsWarnings(a)))
            }
            Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                command: "Cmd_metas",
                requires: Requires::TypeChecker,
                detail: Some(d),
            }),
            Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
        }
    }

    /// `handleErr`: the responses upstream sends when a command raises.
    ///
    /// The error, then `tellEmacsToJumpToError (getRange e)`, then the
    /// highlighting for it, then a status line whose `sChecked` is *hard-coded
    /// to `False`* upstream — it is a literal in `handleErr`, not a call to
    /// `status`, so a failed goal command in a loaded file still prints
    /// `(agda2-status-action "")` without unloading the file.
    fn handle_err(
        &self,
        message: String,
        jump_to: Option<(String, u32)>,
    ) -> Vec<Response> {
        self.handle_err_with(message, Vec::new(), jump_to, HighlightingInfo::new(), None)
    }

    /// [`Session::handle_err`] for a failed command, with the highlighting
    /// the command computed for `handleErr`, if any.
    fn handle_cmd_err(
        &self,
        message: String,
        jump_to: Option<(String, u32)>,
        highlighting: Option<Vec<(Range, agda_syntax::common::aspect::Aspects)>>,
    ) -> Vec<Response> {
        let info = highlighting.map_or_else(HighlightingInfo::new, |items| Self::convert_builder(&items));
        self.handle_err_with(message, Vec::new(), jump_to, info, None)
    }

    /// [`Session::handle_err`] for a load this port cannot decide: the
    /// transcript of an error carrying the [`Unimplemented`] message, recorded
    /// as [`Raised::Unimplemented`] so that it is never taken for a verdict.
    /// [`Session::refuse_load`] for `Cmd_compile`'s backend half.
    fn refuse_compile(&self, detail: String) -> Vec<Response> {
        let out = self.handle_err(
            Unimplemented { command: "Cmd_compile", requires: Requires::Backend, detail: Some(detail) }.message(),
            None,
        );
        self.raised.set(Some(Raised::Unimplemented));
        out
    }

    fn refuse_load(&self, detail: String) -> Vec<Response> {
        let out = self.handle_err(
            Unimplemented {
                command: "Cmd_load",
                requires: Requires::TypeChecker,
                detail: Some(detail),
            }
            .message(),
            None,
        );
        self.raised.set(Some(Raised::Unimplemented));
        out
    }

    /// How the last [`Session::run_interaction`] raised, if it did.
    ///
    /// `handleErr` ends with `whenM (optExitOnError <$> commandLineOptions) $
    /// liftIO $ exitAgdaWith TCMError` (`InteractionTop.hs:245`); the caller
    /// reads this to do the same.
    pub fn raised(&self) -> Option<Raised> {
        self.raised.get()
    }

    /// What `handleErr`'s own `exitAgdaWith TCMError` prints before the
    /// process ends.
    ///
    /// The exit is an `ExitFailure 42` exception thrown inside
    /// `handleCommand`, whose `generalHandler` catches every
    /// `SomeException` and runs `handleErr (Just Direct) $ GenericException $
    /// showIOException e` on it: a second error transcript, carrying the
    /// text `ExitFailure 42`, highlighted `Direct`.  That `handleErr` exits
    /// again, outside any handler, and the process ends with code 42.
    pub fn exit_failure_transcript(&mut self, code: i32) -> Vec<Response> {
        let method = self.highlighting_method;
        self.highlighting_method = HighlightingMethod::Direct;
        let out = self.handle_err(format!("ExitFailure {code}"), None);
        self.highlighting_method = method;
        out
    }

    /// The highlighting of a rejected load, up to `handleErr`: the chunks
    /// the declarations checked before the error printed, and `convert $
    /// err <> unsolved` for `handleErr`'s own response.  `Err` when it cannot
    /// be produced faithfully.
    fn rejected_highlighting(
        &self,
        file: &str,
        message: &str,
        log: Option<agda_tc::interaction::highlighting::HighlightLog>,
        raised_at: Option<Range>,
        warning_highlighting: Option<
            Result<Vec<Vec<(Range, agda_syntax::common::aspect::Aspects)>>, String>,
        >,
    ) -> Result<(Vec<Response>, HighlightingInfo), String> {
        // Nothing logged: the load stopped before type checking began, on a
        // parse or scope error.  Upstream scope-checks the whole module
        // before checking any of it, so `handleErr` has no declaration
        // chunks to print and no unsolved metas: its highlighting is
        // `errorHighlighting e` alone, at the error's range.
        //
        // A load that logged at that stage (`HighlightLog::scope_stage`)
        // printed the scope checker's warnings' `highlightWarning` as they
        // were raised, before the error (the parser's were printed before the
        // running info, in `cmd_load`).
        let scope_stage = match &log {
            None => Some((Vec::new(), Vec::new())),
            Some(l) if l.scope_stage => {
                if let Some(why) = &l.refused {
                    return Err(why.clone());
                }
                Some((
                    l.scope_warnings
                        .iter()
                        .flat_map(|w| self.unsolved_highlighting(w))
                        .collect::<Vec<Response>>(),
                    l.extra_error.clone(),
                ))
            }
            Some(_) => None,
        };
        if let Some((chunks, extra)) = scope_stage {
            // `extraErrorHighlighting e`, which the scope stage's log
            // carries for the two errors that have any.
            if (message.contains("[ClashingDefinition]") || message.contains("[ShadowedModule]"))
                && extra.is_empty()
            {
                return Err("highlighting the extra ranges of this error is not ported".into());
            }
            let mut items = extra;
            // `-Werror`'s `NonFatalErrors`: its range is `envRange` where
            // the warning was raised, which the header does not print; the
            // pipeline hands it over when it knows it.
            let werror = werror_rejection(message);
            if werror && raised_at.is_none() {
                return Err("a load rejected for a warning, raised as an error where its range \
                            (envRange where it was raised) or the highlighting printed before it is \
                            not known, is not reported here"
                    .into());
            }
            let header = if werror { Ok(raised_at.clone()) } else { rendered_error_range(file, message) };
            items.extend(match header? {
                // The range as raised, when it is the one the header prints
                // (same outer bounds): its gaps are not painted.
                Some(r) => {
                    let ends = |x: &Range| {
                        let ivs = x.intervals();
                        Some((ivs.first()?.start.pos, ivs.last()?.end.pos))
                    };
                    let r = match raised_at {
                        Some(x) if ends(&x).is_some() && ends(&x) == ends(&r) => x,
                        _ => r,
                    };
                    agda_tc::interaction::highlighting::error_highlighting(&r, message)
                }
                // `errorHighlighting'` of `noRange` is empty.
                None => Vec::new(),
            });
            // `highlightWarning` printed each warning's highlighting as the
            // scope checker raised it: from the scope stage's log when there
            // is one (above), else as the pipeline collected it.
            let mut chunks = chunks;
            if log.is_none() {
                match warning_highlighting {
                    Some(Err(why)) => return Err(why),
                    Some(Ok(ws)) => chunks.extend(
                        ws.iter()
                            .map(|w| Self::convert_builder(w))
                            .filter(|info| !info.is_empty())
                            .map(|info| {
                                Response::Resp_HighlightingInfo(
                                    info,
                                    RemoveTokenBasedHighlighting::KeepHighlighting,
                                    self.highlighting_method,
                                    self.module_to_source.clone(),
                                )
                            }),
                    ),
                    None => {}
                }
            }
            return Ok((chunks, Self::convert_builder(&items)));
        }
        // The type checker stopped on the error: an error raised outside the
        // declarations is not this path.
        if log.as_ref().is_none_or(|l| !l.active || l.error_range.is_none()) {
            return Err(
                "highlighting a load rejected outside its declarations' type checking is not ported"
                    .into(),
            );
        }
        // `extraErrorHighlighting`'s two errors.
        if message.contains("[ClashingDefinition]") || message.contains("[ShadowedModule]") {
            return Err("highlighting the extra ranges of this error is not ported".into());
        }
        let (chunks, unsolved, error_range) = self.load_highlighting(file, &[], log, false)?;
        let Some(r) = error_range else {
            return Err("the rejected load's error has no range".into());
        };
        // `TCM.renderError e`: the message `Info_GenericError` carries.
        let mut items = agda_tc::interaction::highlighting::error_highlighting(&r, message);
        items.extend(unsolved);
        Ok((chunks, Self::convert_builder(&items)))
    }

    /// [`Session::handle_err`] with `handleErr`'s highlighting response
    /// carrying `info`.
    fn handle_err_with(
        &self,
        message: String,
        warnings: Vec<String>,
        jump_to: Option<(String, u32)>,
        info: HighlightingInfo,
        flags: Option<(bool, bool)>,
    ) -> Vec<Response> {
        self.command_failed.set(true);
        self.raised.set(Some(Raised::Error));
        let mut out = vec![Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
            InfoError::Info_GenericError {
                error: message,
                warnings,
            },
        ))];
        if let Some((f, p)) = jump_to {
            out.push(Response::Resp_JumpToError(f, p));
        }
        // `errorHighlighting e <> unsolved`, converted: empty unless the
        // caller computed it (a rejected load at a highlighting level,
        // [`Session::rejected_highlighting`]).  The response itself is not
        // optional, because the Emacs mode uses it to take down the previous
        // file's annotations.
        out.push(Response::Resp_HighlightingInfo(
            info,
            RemoveTokenBasedHighlighting::KeepHighlighting,
            self.highlighting_method,
            self.module_to_source.clone(),
        ));
        // `optShowImplicit <$> useTC stPragmaOptions`: the failed load's
        // (`flags`), else the loaded module's, else the command line's.
        let (imp, irr) = flags.or(self.pragma_status).unwrap_or((
            self.state.show_implicit_arguments,
            self.state.show_irrelevant_arguments,
        ));
        out.push(Response::Resp_Status(Status {
            show_implicit_arguments: imp,
            show_irrelevant_arguments: irr,
            checked: false,
        }));
        out
    }

    /// `interpret`: run one command.
    pub fn interpret(
        &mut self,
        i: &Interaction<Range>,
        loader: &mut dyn FileLoader,
    ) -> Result<Vec<Response>, Unimplemented> {
        use Interaction::*;
        let mut out = self.interpret_command(i, loader)?;
        // A load lists its own warnings with its error.
        if !matches!(i, Cmd_load(..) | Cmd_load_no_metas(..) | Cmd_compile(..)) {
            self.attach_error_warnings(i, &mut out)?;
        }
        // An info buffer with a defined name whose definition site this port
        // does not know (`AbsToCon`'s `UNKNOWN_DEF_SITE_NOTE`): upstream's
        // region carries the site, so the buffer is not upstream's.  A
        // command is refused; a load keeps its goals and highlighting, and
        // that buffer alone is replaced by the refusal, so that the commands
        // after it still answer.
        let detail = "an info buffer naming a definition or variable whose definition site \
                      (the click target upstream gives it) is not known here: a renamed or \
                      out-of-scope name read from an interface"
            .to_owned();
        if matches!(i, Cmd_load(..) | Cmd_load_no_metas(..)) {
            let marked: Vec<bool> = out.iter().map(|r| self.unknown_def_site_in(std::slice::from_ref(r))).collect();
            if marked.iter().any(|b| *b) {
                let u = Unimplemented {
                    command: i.constructor_name(),
                    requires: Requires::TypeChecker,
                    detail: Some(detail),
                };
                for (r, m) in out.iter_mut().zip(marked) {
                    if m {
                        *r = Response::Resp_DisplayInfo(DisplayInfo::Info_Error(InfoError::Info_GenericError {
                            error: u.message(),
                            warnings: Vec::new(),
                        }));
                    }
                }
            }
        } else if self.unknown_def_site_in(&out) {
            return Err(Unimplemented {
                command: i.constructor_name(),
                requires: Requires::TypeChecker,
                detail: Some(detail),
            });
        }
        Ok(out)
    }

    /// Does an info buffer of `out` carry a region marked
    /// [`agda_tc::interaction::abs_to_con::UNKNOWN_DEF_SITE_NOTE`]?
    ///
    /// Only where the info buffer carries its regions at all
    /// (`wantBufferHighlighting`, not under `--color=never`).
    fn unknown_def_site_in(&self, out: &[Response]) -> bool {
        let Some(m) = self.buffer_highlighting_map() else {
            return false;
        };
        out.iter().any(|r| match r {
            Response::Resp_DisplayInfo(info) => agda_syntax::common::pretty::pretty_show(
                &crate::interaction::emacs_top::lispify_display_info_with(info, Some(&m)),
            )
            .contains(agda_tc::interaction::abs_to_con::UNKNOWN_DEF_SITE_NOTE),
            _ => false,
        })
    }

    /// `prettyInfoError`'s `getAllWarningsOfTCErr err` (`EmacsTop.hs:384`,
    /// `Pretty/Warning.hs:1019`) for an error a command raised against the
    /// loaded module: a `TypeError`'s state holds the warnings of the last
    /// load (`stTCWarnings`) and the live unsolved ones, of which every one
    /// but the three unsolved warnings is listed under the error.  The
    /// other errors (`ParserError`, `GenericException`, `IOException`) list
    /// none.  What the loaded module cannot give refuses the command.
    fn attach_error_warnings(
        &mut self,
        i: &Interaction<Range>,
        out: &mut [Response],
    ) -> Result<(), Unimplemented> {
        let Some(h) = self.loaded.as_mut() else {
            return Ok(());
        };
        for r in out.iter_mut() {
            let Response::Resp_DisplayInfo(DisplayInfo::Info_Error(InfoError::Info_GenericError {
                error,
                warnings,
            })) = r
            else {
                continue;
            };
            if !warnings.is_empty() || !is_type_error(error) {
                continue;
            }
            match h.0.error_warnings() {
                Ok(ws) => *warnings = ws,
                Err(why) => {
                    return Err(Unimplemented {
                        command: i.constructor_name(),
                        requires: Requires::TypeChecker,
                        detail: Some(why),
                    })
                }
            }
        }
        Ok(())
    }

    fn interpret_command(
        &mut self,
        i: &Interaction<Range>,
        loader: &mut dyn FileLoader,
    ) -> Result<Vec<Response>, Unimplemented> {
        use Interaction::*;
        let unimplemented = |r: Requires| Err(Unimplemented::new(i.constructor_name(), r));
        match i {
            Cmd_show_version => {
                Ok(self.display_info(DisplayInfo::Info_Version(self.version.clone())))
            }

            ShowImplicitArgs(b) => {
                self.pragma_status = None;
                self.state.show_implicit_arguments = *b;
                self.push_print_flags();
                Ok(vec![self.display_status()])
            }
            ToggleImplicitArgs => {
                self.pragma_status = None;
                self.state.show_implicit_arguments = !self.state.show_implicit_arguments;
                self.push_print_flags();
                Ok(vec![self.display_status()])
            }
            ShowIrrelevantArgs(b) => {
                self.pragma_status = None;
                self.state.show_irrelevant_arguments = *b;
                self.push_print_flags();
                Ok(vec![self.display_status()])
            }
            ToggleIrrelevantArgs => {
                self.pragma_status = None;
                self.state.show_irrelevant_arguments =
                    !self.state.show_irrelevant_arguments;
                self.push_print_flags();
                Ok(vec![self.display_status()])
            }

            Cmd_tokenHighlighting(source, remove) => {
                let path = std::path::PathBuf::from(source);
                let info = if self.highlighting_level == HighlightingLevel::None {
                    None
                } else {
                    // As upstream: an unreadable file yields no highlighting
                    // rather than an error.
                    self.generate_token_info(&path).ok().flatten()
                };
                // The `finally` of upstream: the file goes away either way.
                if *remove == Remove::Remove {
                    let _ = std::fs::remove_file(&path);
                }
                Ok(match info {
                    // `Nothing -> return ()`.
                    None => vec![],
                    // `Just info' -> printHighlightingInfo RemoveHighlighting
                    // info'`, whose body (`Agda.TypeChecking.Monad.Trace`) is
                    //
                    //     unless (null info) $ appInteractionOutputCallback $
                    //       Resp_HighlightingInfo info remove method modToSrc
                    //
                    // The `unless` is the whole of the difference between "no
                    // highlighting" and "highlighting that happens to be
                    // empty", and it is observable: `agda` prints *nothing*
                    // for a file whose tokens carry no aspect at all (a file
                    // that is one bare identifier, say), where an unguarded
                    // port prints `(agda2-highlight-add-annotations 'remove)`
                    // — a well-formed response with no annotations in it.
                    // Checked against `agda` 2.9.0; see
                    // `empty_token_highlighting_sends_no_response` below and
                    // the `AccBareName` / `AccBareNames` / `AccOperatorName`
                    // rows of `scripts/token-highlighting-oracle.sh`.
                    //
                    // `handle_err`'s `Resp_HighlightingInfo` is deliberately
                    // *not* guarded this way: upstream's `handleErr` builds it
                    // with `putResponse`, not `printHighlightingInfo`, so an
                    // error with no highlighting still sends the response.
                    Some(info) if info.is_empty() => vec![],
                    Some(info) => vec![Response::Resp_HighlightingInfo(
                        info,
                        RemoveTokenBasedHighlighting::RemoveHighlighting,
                        self.highlighting_method,
                        self.module_to_source.clone(),
                    )],
                })
            }

            // `interpret Cmd_abort = return ()`; there is no concurrent
            // computation to interrupt, so there is nothing to abort and no
            // `Resp_DoneAborting` to send.  `Cmd_exit` likewise; the repl
            // sends `Resp_DoneExiting` when it stops.
            Cmd_abort | Cmd_exit => Ok(vec![]),

            // `interpret (Cmd_load m argv)` is
            // `cmd_load' m argv True TypeCheck $ \_ -> interpret (Cmd_metas AsIs)`.
            // The continuation only runs on success, which cannot happen
            // here, so it is not reachable and not written.
            // With highlighting on, the token, `Partial`, `Full` and left-over
            // chunks are produced by `Session::load_highlighting`, which
            // refuses the load itself when they cannot be (and at
            // `Interactive` unless no `highlightAsTypeChecked` chunk can arise).
            // `give_gen` prints the given expression's token and name
            // highlighting when `literally` (see [`Session::give_gen`]); at
            // `Interactive` the checker's `traceCall` also wraps the give's
            // `CheckExprCall`s in `highlightAsTypeChecked`, which is not
            // produced.
            Cmd_give(..)
            | Cmd_refine(..)
            | Cmd_intro(..)
            | Cmd_refine_or_intro(..)
            | Cmd_elaborate_give(..)
                if self.highlighting_level == HighlightingLevel::Interactive =>
            {
                Err(Unimplemented {
                    command: i.constructor_name(),
                    requires: Requires::TypeChecker,
                    detail: Some(
                        "highlighting a give at the Interactive level (highlightAsTypeChecked) is not ported"
                            .to_owned(),
                    ),
                })
            }
            Cmd_load(m, argv) => Ok(self.cmd_load(m, argv, AfterLoad::ShowGoals, loader, true)),
            // `cmd_load' m [] allowMetas TypeCheck $ \ result ->
            //    Imp.raiseNonFatalErrors result
            //    unlessM (null <$> getOpenMetas) __IMPOSSIBLE__`
            // with `allowMetas = False`.
            //
            // Two differences from `Cmd_load`, and both are real:
            //
            // * the continuation displays *nothing*, so a clean load ends at
            //   the status line.  Sending `Cmd_load`'s `*All Goals*` here
            //   would be a response upstream does not send.
            // * `allowMetas = False` clears `optAllowUnsolved` for the load.
            //   This port has no `--allow-unsolved-metas`: a load whose
            //   certificate has an unsolved interaction point is refused
            //   either way, which is at least as strict as the flag makes
            //   `agda`, so the stricter setting needs nothing here.  It would
            //   need something the day `--allow-unsolved-metas` is honoured.
            Cmd_load_no_metas(m) => Ok(self.cmd_load(m, &[], AfterLoad::Nothing, loader, true)),

            // `interpret (Cmd_give force ii rng s) = do rng <-
            // syncInteractionRange ii rng; give_gen force ii rng s Give`.
            // The range sync and the parse are the loaded module's (it owns
            // the interaction points' ranges).
            Cmd_give(force, ii, rng, s) if self.loaded.is_some() => {
                let force = *force == crate::interaction::base::UseForce::WithForce;
                self.give_gen("Cmd_give", *ii, s, |h| h.give(*ii, rng, s, force))
            }
            // `interpret (Cmd_elaborate_give norm ii rng s) = do rng <-
            // syncInteractionRange ii rng; give_gen WithoutForce ii rng s $
            // ElaborateGive norm`.
            Cmd_elaborate_give(norm, ii, rng, s) if self.loaded.is_some() => {
                let norm = *norm;
                self.give_gen("Cmd_elaborate_give", *ii, s, |h| h.elaborate_give(norm, *ii, rng, s))
            }
            // `interpret (Cmd_refine ii rng s) = do rng <- syncInteractionRange
            // ii rng; give_gen WithoutForce ii rng s Refine`.
            Cmd_refine(ii, rng, s) if self.loaded.is_some() => {
                self.give_gen("Cmd_refine", *ii, s, |h| h.refine(*ii, rng, s))
            }
            // `interpret (Cmd_refine_or_intro pmLambda ii r s) = interpret $
            // let s' = trim s in (if null s' then Cmd_intro pmLambda else
            // Cmd_refine) ii r s'`; the intro half is not ported.
            Cmd_refine_or_intro(_, ii, rng, s)
                if self.loaded.is_some() && !s.trim().is_empty() =>
            {
                let s = s.trim().to_owned();
                self.give_gen("Cmd_refine", *ii, &s, |h| h.refine(*ii, rng, &s))
            }
            // `interpret (Cmd_intro pmLambda ii rng _)`: `ss <- B.introTactic
            // pmLambda ii`, then `[] -> Info_Intro_NotFound`, `[s] -> give_gen
            // WithoutForce ii rng s Intro`, `_ -> Info_Intro_ConstructorUnknown
            // ss`.
            Cmd_intro(pm, ii, rng, _) | Cmd_refine_or_intro(pm, ii, rng, _)
                if self.loaded.is_some() =>
            {
                let ss = match self.loaded.as_mut() {
                    Some(h) => h.0.intro_tactic(*ii, *pm),
                    None => unreachable!("guarded by the match arm"),
                };
                match ss {
                    Ok(ss) => match ss.as_slice() {
                        [] => Ok(self.display_info(DisplayInfo::Info_Intro_NotFound)),
                        [s] => {
                            let s = s.clone();
                            self.give_gen("Cmd_intro", *ii, &s, |h| h.intro_give(*ii, rng, &s))
                        }
                        _ => Ok(self.display_info(DisplayInfo::Info_Intro_ConstructorUnknown(ss))),
                    },
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command: "Cmd_intro",
                        requires: Requires::TypeChecker,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => {
                        Ok(self.handle_cmd_err(message, jump_to, highlighting))
                    }
                }
            }
            // `interpret (Cmd_metas norm) = do ms <- lift $ B.getGoals' norm
            // (max Simplified norm); display_info . Info_AllGoalsWarnings ms
            // =<< lift B.getWarningsAndNonFatalErrors`.
            Cmd_metas(norm) if self.loaded.is_some() => self.cmd_metas(*norm),

            // `interpret (Cmd_context norm ii _ _) = display_info .
            // Info_Context ii =<< liftLocalState (B.getResponseContext norm
            // ii)`.
            Cmd_context(norm, ii, _, _) if self.loaded.is_some() => self.goal_display(
                "Cmd_context",
                GoalQuery::Context { ii: *ii, norm: *norm },
                |s| DisplayInfo::Info_Context(*ii, s),
            ),
            // `interpret (Cmd_goal_type norm ii _ _) = display_info $
            // Info_GoalSpecific ii (Goal_CurrentGoal norm)`.
            Cmd_goal_type(norm, ii, _, _) if self.loaded.is_some() => self.goal_display(
                "Cmd_goal_type",
                GoalQuery::GoalType { ii: *ii, norm: *norm },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_CurrentGoal(s)),
            ),
            // `interpret (Cmd_goal_type_context norm ii rng s) = do rng <-
            // syncInteractionRange ii rng; cmd_goal_type_context_and GoalOnly
            // norm ii rng s`.
            Cmd_goal_type_context(norm, ii, rng, _) if self.loaded.is_some() => self.goal_display(
                "Cmd_goal_type_context",
                GoalQuery::GoalTypeContext {
                    ii: *ii,
                    rng,
                    norm: *norm,
                    aux: GoalTypeAux::GoalOnly,
                },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_GoalType(s)),
            ),
            // `Cmd_goal_type_context_infer`: `if all Char.isSpace s then
            // return GoalOnly else … GoalAndHave typ faces`.
            Cmd_goal_type_context_infer(norm, ii, rng, s) if self.loaded.is_some() => {
                let aux = if s.chars().all(char::is_whitespace) {
                    GoalTypeAux::GoalOnly
                } else {
                    GoalTypeAux::GoalAndHave(s)
                };
                self.goal_display(
                    "Cmd_goal_type_context_infer",
                    GoalQuery::GoalTypeContext { ii: *ii, rng, norm: *norm, aux },
                    |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_GoalType(s)),
                )
            }
            // `Cmd_goal_type_context_check`: `GoalAndElaboration expr`.
            Cmd_goal_type_context_check(norm, ii, rng, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_goal_type_context_check",
                GoalQuery::GoalTypeContext {
                    ii: *ii,
                    rng,
                    norm: *norm,
                    aux: GoalTypeAux::GoalAndElaboration(s),
                },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_GoalType(s)),
            ),
            // `interpret (Cmd_infer norm ii rng s) = … display_info $
            // Info_GoalSpecific ii (Goal_InferredType expr)`.
            // `interpret (Cmd_helper_function norm ii rng s)`: `helperType <-
            // liftLocalState $ B.metaHelperType norm ii rng s`, then
            // `Info_GoalSpecific ii (Goal_HelperFunction helperType)`.
            Cmd_helper_function(norm, ii, rng, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_helper_function",
                GoalQuery::HelperFunction { ii: *ii, rng, norm: *norm, s },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_HelperFunction(s.text)),
            ),
            Cmd_infer(norm, ii, rng, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_infer",
                GoalQuery::Infer { ii: *ii, rng, norm: *norm, s },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_InferredType(s)),
            ),
            // `interpret (Cmd_show_module_contents norm ii rng s) =
            // liftCommandMT (withInteractionId ii) $ showModuleContents norm
            // rng s`: `display_info $ Info_ModuleContents modules tel types`.
            // `interpret (Cmd_why_in_scope ii _range s) = liftCommandMT
            // (withInteractionId ii) $ whyInScope s`, shown as
            // `Info_WhyInScope`.
            Cmd_why_in_scope(ii, _, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_why_in_scope",
                GoalQuery::WhyInScope { ii: *ii, s },
                |r| {
                    let (y, doc) = split_why_in_scope(r);
                    DisplayInfo::Info_WhyInScope(y, doc)
                },
            ),
            Cmd_show_module_contents(norm, ii, rng, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_show_module_contents",
                GoalQuery::ModuleContents { ii: *ii, rng, norm: *norm, s },
                |s| DisplayInfo::Info_ModuleContents(s.text),
            ),
            // `interpret (Cmd_compute cmode ii rng s) = … display_info $
            // Info_GoalSpecific ii (Goal_NormalForm cmode expr)`.
            Cmd_compute(cmode, ii, rng, s) if self.loaded.is_some() => self.goal_display(
                "Cmd_compute",
                GoalQuery::Compute { ii: *ii, rng, cmode: *cmode, s },
                |s| DisplayInfo::Info_GoalSpecific(*ii, GoalDisplayInfo::Goal_NormalForm(s)),
            ),
            // `interpret (Cmd_make_case ii rng s)`: `(f, casectxt, cs) <- lift
            // $ makeCase ii rng s`, then `putResponse $ Resp_MakeCase ii
            // (makeCaseVariant casectxt) pcs'`.
            Cmd_make_case(ii, rng, s) if self.loaded.is_some() => {
                let r = match self.loaded.as_mut() {
                    Some(h) => h.0.make_case(*ii, rng, s),
                    None => unreachable!("guarded by the match arm"),
                };
                match r {
                    Ok((variant, pcs)) => Ok(vec![Response::Resp_MakeCase(*ii, variant, pcs)]),
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command: "Cmd_make_case",
                        requires: Requires::TypeChecker,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => {
                        Ok(self.handle_cmd_err(message, jump_to, highlighting))
                    }
                }
            }
            // `interpret (Cmd_solveAll norm) = solveInstantiatedGoals norm
            // Nothing`; `Cmd_solveOne norm ii _ _` with `norm'` (Simplified
            // → AsIs, Instantiated → Simplified).
            Cmd_solveAll(..) | Cmd_solveOne(..) if self.loaded.is_some() => {
                use crate::interaction::base::Rewrite as R;
                let (command, norm, only) = match i {
                    Cmd_solveAll(norm) => ("Cmd_solveAll", *norm, None),
                    Cmd_solveOne(norm, ii, ..) => {
                        let norm = match norm {
                            R::Simplified => R::AsIs,
                            R::Instantiated => R::Simplified,
                            n => *n,
                        };
                        ("Cmd_solveOne", norm, Some(*ii))
                    }
                    _ => unreachable!("guarded by the match arm"),
                };
                let r = match self.loaded.as_mut() {
                    Some(h) => h.0.solve(norm, only),
                    None => unreachable!("guarded by the match arm"),
                };
                match r {
                    Ok(out) => Ok(vec![Response::Resp_SolveAll(out)]),
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command,
                        requires: Requires::TypeChecker,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => {
                        Ok(self.handle_cmd_err(message, jump_to, highlighting))
                    }
                }
            }
            // `interpret (Cmd_infer_toplevel norm s) = do (time, expr) <-
            // parseAndDoAtToplevel (B.typeInCurrent norm) s; …
            // Info_InferredType state time expr`.  No `--profile`, so no time.
            Cmd_infer_toplevel(norm, s) if self.loaded.is_some() => self.toplevel(
                "Cmd_infer_toplevel",
                TopQuery::Infer { norm: *norm, s },
                DisplayInfo::Info_InferredType,
            ),
            // `interpret (Cmd_constraints norm) = display_info .
            // Info_Constraints =<< lift (B.getConstraints norm)`.
            Cmd_constraints(norm) if self.loaded.is_some() => {
                let r = match self.loaded.as_mut() {
                    Some(h) => h.0.constraints(*norm),
                    None => unreachable!("guarded by the match arm"),
                };
                match r {
                    Ok(s) => Ok(self.display_info(DisplayInfo::Info_Constraints(s))),
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command: "Cmd_constraints",
                        requires: Requires::TypeChecker,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => {
                        Ok(self.handle_cmd_err(message, jump_to, highlighting))
                    }
                }
            }
            // `interpret (Cmd_show_module_contents_toplevel norm s) =
            // atTopLevel $ showModuleContents norm noRange s`.
            // `interpret (Cmd_why_in_scope_toplevel s) = atTopLevel $
            // whyInScope s`.
            Cmd_why_in_scope_toplevel(s) if self.loaded.is_some() => self.toplevel(
                "Cmd_why_in_scope_toplevel",
                TopQuery::WhyInScope { s },
                |r| {
                    let (y, doc) = split_why_in_scope(r);
                    DisplayInfo::Info_WhyInScope(y, doc)
                },
            ),
            Cmd_show_module_contents_toplevel(norm, s) if self.loaded.is_some() => self.toplevel(
                "Cmd_show_module_contents_toplevel",
                TopQuery::ModuleContents { norm: *norm, s },
                |s| DisplayInfo::Info_ModuleContents(s.text),
            ),
            // `interpret (Cmd_compute_toplevel cmode s)`: `Info_NormalForm
            // state cmode time expr`.
            Cmd_compute_toplevel(cmode, s) if self.loaded.is_some() => {
                let cmode = *cmode;
                self.toplevel(
                    "Cmd_compute_toplevel",
                    TopQuery::Compute { cmode, s },
                    |s| DisplayInfo::Info_NormalForm(cmode, s),
                )
            }

            Cmd_metas(..)
            | Cmd_constraints(..)
            | Cmd_solveAll(..)
            | Cmd_solveOne(..)
            | Cmd_infer_toplevel(..)
            | Cmd_compute_toplevel(..)
            | Cmd_give(..)
            | Cmd_refine(..)
            | Cmd_intro(..)
            | Cmd_refine_or_intro(..)
            | Cmd_context(..)
            | Cmd_helper_function(..)
            | Cmd_infer(..)
            | Cmd_goal_type(..)
            | Cmd_elaborate_give(..)
            | Cmd_goal_type_context(..)
            | Cmd_goal_type_context_infer(..)
            | Cmd_goal_type_context_check(..)
            | Cmd_make_case(..)
            | Cmd_compute(..) => unimplemented(Requires::TypeChecker),

            Cmd_show_module_contents_toplevel(..)
            | Cmd_show_module_contents(..)
            | Cmd_search_about_toplevel(..)
            | Cmd_why_in_scope(..)
            | Cmd_why_in_scope_toplevel(..)
            | Cmd_highlight(..) => unimplemented(Requires::ScopeChecker),

            // `interpret (Cmd_autoOne norm ii rng str)` (`InteractionTop.hs:671`).
            Cmd_autoOne(norm, ii, rng, s) if self.loaded.is_some() => {
                let r = match self.loaded.as_mut() {
                    Some(h) => h.0.auto_one(*norm, *ii, rng, s),
                    None => unreachable!("guarded by the match arm"),
                };
                match r {
                    // `MimerNoResult -> display_info $ Info_Auto "No solution found"`.
                    Ok(AutoOutcome::NoResult) => {
                        Ok(self.display_info(DisplayInfo::Info_Auto("No solution found".to_owned())))
                    }
                    // `B.give WithForce ii e`, `Resp_GiveAction ii $ Give_String
                    // str`, `modifyTheInteractionPoints (List.delete ii)`.
                    Ok(AutoOutcome::Given(s)) => {
                        if let Some(p) = self.state.interaction_points.iter().position(|y| y == ii) {
                            self.state.interaction_points.remove(p);
                        }
                        Ok(vec![Response::Resp_GiveAction(*ii, GiveResult::Give_String(s))])
                    }
                    // `Info_Auto $ unlines $ [ "Solutions:" ] ++ [ "  " ++ show i
                    // ++ ". " ++ s | (i, s) <- sols ]`.
                    Ok(AutoOutcome::List(sols)) => {
                        let mut t = String::from("Solutions:\n");
                        for (i, s) in sols {
                            t.push_str(&format!("  {i}. {s}\n"));
                        }
                        Ok(self.display_info(DisplayInfo::Info_Auto(t)))
                    }
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command: "Cmd_autoOne",
                        requires: Requires::Mimer,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
                }
            }
            // `interpret (Cmd_autoAll norm)` (`InteractionTop.hs:692`).
            Cmd_autoAll(norm) if self.loaded.is_some() => {
                let r = match self.loaded.as_mut() {
                    Some(h) => h.0.auto_all(*norm),
                    None => unreachable!("guarded by the match arm"),
                };
                match r {
                    Ok(solved) => {
                        let mut out = Vec::with_capacity(solved.len());
                        for (ii, s) in &solved {
                            out.push(Response::Resp_GiveAction(*ii, GiveResult::Give_String(s.clone())));
                        }
                        // `modifyTheInteractionPoints (List.\\ solved)`.
                        for (ii, _) in &solved {
                            if let Some(p) = self.state.interaction_points.iter().position(|y| y == ii) {
                                self.state.interaction_points.remove(p);
                            }
                        }
                        Ok(out)
                    }
                    Err(CommandFailure::Unimplemented(d)) => Err(Unimplemented {
                        command: "Cmd_autoAll",
                        requires: Requires::Mimer,
                        detail: Some(d),
                    }),
                    Err(CommandFailure::Error { message, jump_to, highlighting }) => Ok(self.handle_cmd_err(message, jump_to, highlighting)),
                }
            }
            Cmd_autoOne(..) | Cmd_autoAll(..) => unimplemented(Requires::Mimer),

            // `Cmd_compile HTML file argv`: the one backend this port runs
            // (through [`FileLoader::compile`]).  Every other backend is
            // refused before anything is loaded.
            Cmd_compile(b, file, argv) if b.backend_name().as_str() == "HTML" => {
                Ok(self.cmd_load(file, argv, AfterLoad::Compile(*b), loader, true))
            }
            Cmd_compile(..) | Cmd_backend_top(..) | Cmd_backend_hole(..) => {
                unimplemented(Requires::Backend)
            }

            Cmd_load_highlighting_info(source) => {
                // `when (l /= None)`.
                if self.highlighting_level == HighlightingLevel::None {
                    return Ok(Vec::new());
                }
                // `setCommandLineOpts =<< lift commandLineOptions`: the
                // command line's options replace the pragma options, as for
                // `ShowImplicitArgs`, and `displayStatus`.
                self.pragma_status = None;
                self.push_print_flags();
                let mut out = vec![self.display_status()];
                // `doesFileExist source`: `False` for a directory.
                if !std::path::Path::new(source).is_file() {
                    return Ok(out);
                }
                match loader.stored_highlighting(source) {
                    // `tellToUpdateHighlighting Nothing = return []`.
                    StoredHighlighting::NotVisited => Ok(out),
                    StoredHighlighting::Visited(r) => {
                        // `useSession lensModuleToSource`, which the load
                        // that visited the module filled in.
                        let mut mod_src = self.module_to_source.clone();
                        for (m, p) in &r.module_paths {
                            mod_src.insert(m.clone(), *p);
                        }
                        if let Some(d) = r.info.to_list().iter().find_map(|(_, a)| {
                            a.definition_site
                                .as_ref()
                                .filter(|d| mod_src.top_level_module_file_path(&d.module).is_none())
                        }) {
                            return Err(Unimplemented {
                                command: "Cmd_load_highlighting_info",
                                requires: Requires::Interfaces,
                                detail: Some(format!("no source file for module {}", d.module)),
                            });
                        }
                        // `Resp_HighlightingInfo info KeepHighlighting method
                        // modFile`, empty or not.
                        out.push(Response::Resp_HighlightingInfo(
                            r.info,
                            RemoveTokenBasedHighlighting::KeepHighlighting,
                            self.highlighting_method,
                            mod_src,
                        ));
                        Ok(out)
                    }
                    StoredHighlighting::Unknown(d) => Err(Unimplemented {
                        command: "Cmd_load_highlighting_info",
                        requires: Requires::Interfaces,
                        detail: Some(d),
                    }),
                }
            }
        }
    }

    /// `runInteraction`: the envelope around [`Session::interpret`].
    ///
    /// Sets the highlighting level and method from the `IOTCM`, loads the
    /// file first if the command is not [`independent`] and the file is not
    /// the current one, and issues `Resp_InteractionPoints` afterwards if
    /// [`update_interaction_points_after`] says so.
    ///
    /// The implicit load is itself `Cmd_load`, so for a non-independent
    /// command in an unloaded file the result is the *load*'s
    /// [`Unimplemented`], not the command's — which is the honest answer:
    /// nothing could have run.
    pub fn run_interaction(
        &mut self,
        iotcm: &IOTCM<Range>,
        loader: &mut dyn FileLoader,
    ) -> Result<Vec<Response>, Unimplemented> {
        self.highlighting_level = iotcm.highlighting_level;
        self.highlighting_method = iotcm.highlighting_method;
        self.raised.set(None);

        let cmd = &iotcm.interaction;
        let mut out = Vec::new();
        if !independent(cmd) && !self.is_current_file(&iotcm.current_file) {
            // `when (Just currentAbs /= (currentFilePath <$> cf)) $
            //    cmd_load' current [] True mode $ \_ -> return ()`.
            //
            // The continuation is `return ()`, not `Cmd_metas`: an implicit
            // load is the *prologue* to some other command, and upstream does
            // not interleave a goal list into that command's transcript.
            out = self.cmd_load(&iotcm.current_file, &[], AfterLoad::Nothing, loader, false);
            // `cf <- fromMaybe __IMPOSSIBLE__ <$> gets theCurrentFile`: the
            // load either set the current file or threw, and a throw means
            // `handleCommand` never reaches `interpret cmd`.  So a load that
            // did not set the current file stops the whole `IOTCM` here, with
            // the load's own transcript.
            if !self.is_current_file(&iotcm.current_file) {
                return Ok(out);
            }
        }

        // `lookupInteractionId`, hoisted.  Every goal-directed command
        // upstream begins by resolving its `InteractionId` — `cmd_goal_type_context`
        // through `B.withInteractionId`, `give_gen` through
        // `getInteractionScope`, and so on — and none of them emits anything
        // before doing so, so failing here is the same transcript as failing
        // inside each of them: `interactionError $ NoSuchInteractionPoint ii`.
        //
        // The check runs only when the list is known complete; see
        // [`CommandState::interaction_points_are_complete`].  Without that
        // guard an empty list would make this answer "no such hole" to a file
        // full of holes.
        if let Some(ii) = cmd.interaction_id() {
            if self.state.interaction_points_are_complete
                && !self.state.interaction_points.contains(&ii)
            {
                let mut err = self.handle_err(no_such_interaction_point(ii), None);
                self.attach_error_warnings(cmd, &mut err)?;
                out.extend(err);
                return Ok(out);
            }
        }

        self.command_failed.set(false);
        out.extend(self.interpret(cmd, loader)?);
        // An exception from `interpret cmd` escapes `runInteraction` before
        // the interaction points are sent.
        if self.command_failed.get() {
            return Ok(out);
        }

        if update_interaction_points_after(cmd) && self.is_current_file(&iotcm.current_file)
        {
            out.push(Response::Resp_InteractionPoints(
                self.state.interaction_points.clone(),
            ));
        }
        Ok(out)
    }

    /// `Just currentAbs == (currentFilePath <$> cf)`.
    ///
    /// Upstream runs `absolute` on both sides, so two spellings of the same
    /// file are the same file.  A path that cannot be made absolute cannot be
    /// the loaded one either, so it falls back to comparing the text.
    fn is_current_file(&self, file: &str) -> bool {
        let Some(cf) = self.state.current_file.as_ref() else {
            return false;
        };
        match AbsolutePath::new(file) {
            Ok(p) => cf.path == p,
            Err(_) => cf.path.as_str() == file,
        }
    }
}


/// Is a rejected load's rendering the `NonFatalErrors` that `warnings'`
/// raises on the spot under `-Werror` (`TypeChecking/Warnings.hs:140-159`:
/// `if wError && enabled then pure (Just tcwarn)`, then `typeError' loc $
/// NonFatalErrors`), of benign warnings only?  Every item is then printed
/// under its own `PATH:RANGE: warning: -W[no]Name` header and none under
/// `error:`, and upstream's `handleErr` answers it like any other error:
/// `*Error*`, the jump to `getRange e`, and its `errorHighlighting`.
/// (A warning listed *before* an error, as a batch run prints them, is not
/// this: the error's header is among the lines.)
pub fn werror_rejection(message: &str) -> bool {
    let mut lines = message.lines();
    lines.next().is_some_and(|l| l.contains(": warning: -W[no]"))
        && !message.lines().any(|l| l.contains("error: ["))
}

/// `getRange e` of a rejected load's error, read back from the
/// `PATH:LINE.COL[-[LINE.]COL]: error:` prefix of its rendering (the loader
/// hands over only the rendered text).  `Ok(None)` for an error printed with
/// no range.  `Err` when the range is in a file other than the one loaded,
/// whose highlighting is not ported, or when the prefix does not read back.
fn rendered_error_range(file: &str, message: &str) -> Result<Option<Range>, String> {
    use agda_syntax::position::{Position, SrcFile};
    let unreadable = || "the rejected load's error range could not be read back".to_owned();
    let first = message.lines().next().unwrap_or("");
    if first.starts_with("error: [") {
        return Ok(None);
    }
    let Some((head, _)) = first.split_once(": error:") else {
        if first.contains(": warning: ") {
            // A warning raised as an error (`-Werror`, or one of
            // `errorWarnings`): upstream finishes the load and lists it under
            // `*All Errors*` instead of in `*Error*`.
            return Err("a load rejected for a warning, which upstream lists under *All Errors* \
                        after the load, is not reported here"
                .into());
        }
        return Err(unreadable());
    };
    // A range with no file prints as `L.C…` alone; `convert` places it in
    // the loaded buffer all the same.
    let (path, pos) = match head.rsplit_once(':') {
        Some((path, pos)) => (Some(path), pos),
        None => (None, head),
    };
    let same = |a: &str, b: &str| match (std::fs::canonicalize(a), std::fs::canonicalize(b)) {
        (Ok(a), Ok(b)) => a == b,
        _ => false,
    };
    if path.is_some_and(|p| !same(p, file)) {
        return Err("highlighting an error located in another file is not ported".into());
    }
    // `L.C`, `L.C-C` or `L.C-L.C`.
    let num = |s: &str| s.parse::<u32>().map_err(|_| unreadable());
    let (start, end) = match pos.split_once('-') {
        Some((a, b)) => (a, Some(b)),
        None => (pos, None),
    };
    let (l1, c1) = start.split_once('.').ok_or_else(unreadable)?;
    let (l1, c1) = (num(l1)?, num(c1)?);
    let (l2, c2) = match end {
        None => (l1, c1),
        Some(b) => match b.split_once('.') {
            Some((l, c)) => (num(l)?, num(c)?),
            None => (l1, num(b)?),
        },
    };
    // Offsets as upstream's `readTextFile` counts them: BOM stripped and
    // line separators normalised, characters from 1.
    let bytes = std::fs::read(file).map_err(|e| e.to_string())?;
    let text = agda_utils::utf8::decode_text(&bytes).ok_or_else(unreadable)?;
    let offset = |line: u32, col: u32| -> u32 {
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
    };
    let path = AbsolutePath::new(file).map_err(|e| e.to_string())?;
    Ok(Some(Range::from_positions(
        SrcFile::from_path(path),
        Position::new(offset(l1, c1), l1, c1),
        Position::new(offset(l2, c2), l2, c2),
    )))
}

/// The `y\0doc` a why-in-scope query answers, split: the name asked about,
/// and the explanation with its regions.
fn split_why_in_scope(
    r: agda_syntax::common::pretty::AnnText,
) -> (String, agda_syntax::common::pretty::AnnText) {
    match r.text.split_once('\0') {
        None => (String::new(), r),
        Some((y, doc)) => {
            let off = y.chars().count() + 1;
            let ann = r
                .ann
                .iter()
                .filter(|(a, _, _)| *a >= off)
                .map(|(a, b, x)| (a - off, b - off, x.clone()))
                .collect();
            (y.to_owned(), agda_syntax::common::pretty::AnnText { text: doc.to_owned(), ann })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::base::{parse_iotcm, Rewrite, UseForce};
    use agda_syntax::common::InteractionId;

    fn session() -> Session {
        Session::new("2.9.0")
    }

    fn iotcm(s: &str) -> IOTCM<Range> {
        parse_iotcm(s).unwrap().into_inner()
    }

    #[test]
    fn the_version_command_answers_with_a_status_line_and_the_version() {
        let mut s = session();
        let rs = s
            .run_interaction(&iotcm(
                r#"IOTCM "F.agda" None Indirect Cmd_show_version"#,
            ), &mut NoLoader)
            .unwrap();
        assert_eq!(rs.len(), 2);
        assert!(matches!(rs[0], Response::Resp_Status(_)));
        assert!(matches!(
            rs[1],
            Response::Resp_DisplayInfo(DisplayInfo::Info_Version(_))
        ));
    }

    #[test]
    fn the_display_flags_are_settable_and_toggleable() {
        let mut s = session();
        assert!(!s.status().show_implicit_arguments);
        s.interpret(&Interaction::ToggleImplicitArgs, &mut NoLoader).unwrap();
        assert!(s.status().show_implicit_arguments);
        s.interpret(&Interaction::ShowImplicitArgs(false), &mut NoLoader).unwrap();
        assert!(!s.status().show_implicit_arguments);
        s.interpret(&Interaction::ToggleIrrelevantArgs, &mut NoLoader).unwrap();
        assert!(s.status().show_irrelevant_arguments);
        s.interpret(&Interaction::ShowIrrelevantArgs(false), &mut NoLoader)
            .unwrap();
        assert!(!s.status().show_irrelevant_arguments);
    }

    #[test]
    fn checked_is_false_because_nothing_can_be_checked_yet() {
        assert!(!session().status().checked);
    }

    #[test]
    fn a_type_checker_command_is_reported_as_unimplemented_not_answered() {
        let mut s = session();
        let e = s
            .interpret(&Interaction::Cmd_metas(Rewrite::AsIs), &mut NoLoader)
            .unwrap_err();
        assert_eq!(e.command, "Cmd_metas");
        assert_eq!(e.requires, Requires::TypeChecker);
        assert!(e.message().contains("not implemented"));
        assert!(e.message().contains("the type checker"));
    }

    #[test]
    fn every_command_family_is_classified() {
        let mut s = session();
        // `Cmd_load` is not in this table: it is the one command that runs
        // even without a front end, because it has a loader to ask.  See
        // `a_load_without_a_front_end_reports_an_error_not_a_checked_file`.
        let cases: Vec<(Interaction<Range>, Requires)> = vec![
            (
                Interaction::Cmd_give(
                    UseForce::WithoutForce,
                    InteractionId(0),
                    Range::None,
                    "x".into(),
                ),
                Requires::TypeChecker,
            ),
            (
                Interaction::Cmd_make_case(InteractionId(0), Range::None, "n".into()),
                Requires::TypeChecker,
            ),
            (
                Interaction::Cmd_autoOne(
                    Rewrite::AsIs,
                    InteractionId(0),
                    Range::None,
                    String::new(),
                ),
                Requires::Mimer,
            ),
            (
                Interaction::Cmd_why_in_scope_toplevel("x".into()),
                Requires::ScopeChecker,
            ),
        ];
        for (cmd, requires) in cases {
            let e = s.interpret(&cmd, &mut NoLoader).unwrap_err();
            assert_eq!(e.requires, requires, "for {}", cmd.constructor_name());
        }
    }

    /// A loader that answers `Cmd_load_highlighting_info` with a fixed lookup.
    struct Stored(fn() -> StoredHighlighting);

    impl FileLoader for Stored {
        fn load(&mut self, f: &str, a: &[String]) -> LoadResult {
            NoLoader.load(f, a)
        }
        fn stored_highlighting(&mut self, _file: &str) -> StoredHighlighting {
            (self.0)()
        }
    }

    fn load_highlighting_info(level: HighlightingLevel, file: &str, loader: &mut dyn FileLoader)
        -> Result<Vec<Response>, Unimplemented> {
        let mut s = Session::new("test");
        s.highlighting_level = level;
        s.interpret(&Interaction::Cmd_load_highlighting_info(file.into()), loader)
    }

    #[test]
    fn load_highlighting_info_prints_nothing_when_upstream_would_not() {
        let here = file!();
        let here = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join(here);
        let here = here.to_str().unwrap();
        // `when (l /= None)`: not even the loader is asked.
        let r = load_highlighting_info(HighlightingLevel::None, here, &mut NoLoader);
        assert!(r.unwrap().is_empty());
        // `doesFileExist`.
        let r = load_highlighting_info(HighlightingLevel::NonInteractive, "/no/such/F.agda", &mut NoLoader);
        assert!(matches!(&r.unwrap()[..], [Response::Resp_Status(_)]));
        // `getVisitedModule m == Nothing`, or a changed source.
        let mut l = Stored(|| StoredHighlighting::NotVisited);
        let r = load_highlighting_info(HighlightingLevel::NonInteractive, here, &mut l);
        assert!(matches!(&r.unwrap()[..], [Response::Resp_Status(_)]));
    }

    #[test]
    fn load_highlighting_info_refuses_what_the_loader_cannot_tell() {
        let here = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join(file!());
        let e = load_highlighting_info(HighlightingLevel::NonInteractive, here.to_str().unwrap(), &mut NoLoader)
            .unwrap_err();
        assert_eq!(e.requires, Requires::Interfaces);
    }

    #[test]
    fn load_highlighting_info_prints_a_visited_modules_highlighting() {
        let here = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..").join(file!());
        let mut l = Stored(|| {
            StoredHighlighting::Visited(Replayed {
                info: HighlightingInfo::new(),
                module_paths: Vec::new(),
            })
        });
        let rs = load_highlighting_info(HighlightingLevel::Interactive, here.to_str().unwrap(), &mut l).unwrap();
        assert_eq!(rs.len(), 2);
        assert!(matches!(rs[0], Response::Resp_Status(_)));
        assert!(matches!(
            rs[1],
            Response::Resp_HighlightingInfo(_, RemoveTokenBasedHighlighting::KeepHighlighting, ..)
        ));
    }

    #[test]
    fn an_unimplemented_command_becomes_an_explicit_error_response() {
        let u = Unimplemented::new("Cmd_metas", Requires::TypeChecker);
        let rs = u.into_responses(Status::default());
        assert_eq!(rs.len(), 2);
        let Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
            InfoError::Info_GenericError { error, warnings },
        )) = &rs[1]
        else {
            panic!("expected a generic error")
        };
        assert!(error.starts_with("Cmd_metas is not implemented"));
        assert!(warnings.is_empty());
    }

    #[test]
    fn a_goal_command_in_an_unloaded_file_fails_at_the_load() {
        let mut s = session();
        let rs = s
            .run_interaction(&iotcm(
                r#"IOTCM "F.agda" None Indirect (Cmd_goal_type AsIs 0 noRange "")"#,
            ), &mut NoLoader)
            .unwrap();
        // Upstream loads the file first; the load is what this port cannot
        // do, so that is what is reported — and the goal command never runs,
        // so there is no `Resp_DisplayInfo` about a goal and no interaction
        // point list.
        assert!(load_error_message(&rs).unwrap().contains("Cmd_load"));
        assert!(!rs
            .iter()
            .any(|r| matches!(r, Response::Resp_InteractionPoints(..))));
    }

    /// The `*Error*` message of a `cmd_load` transcript, if it has one.
    fn load_error_message(rs: &[Response]) -> Option<&str> {
        rs.iter().find_map(|r| match r {
            Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
                InfoError::Info_GenericError { error, .. },
            )) => Some(error.as_str()),
            _ => None,
        })
    }

    #[test]
    fn a_load_without_a_front_end_reports_an_error_not_a_checked_file() {
        let mut s = session();
        let rs = s
            .interpret(
                &Interaction::Cmd_load("F.agda".into(), vec![]),
                &mut NoLoader,
            )
            .unwrap();
        // `cmd_load'`'s prologue, then `handleErr`'s transcript.
        assert!(matches!(rs[0], Response::Resp_Status(_)));
        assert!(matches!(rs[1], Response::Resp_ClearRunningInfo));
        assert!(matches!(rs[2], Response::Resp_ClearHighlighting(_)));
        assert!(load_error_message(&rs)
            .unwrap()
            .contains("Cmd_load is not implemented"));
        // The two things that must never happen: a "Checked" status and a
        // goal list.  An empty goal list here would mean "we did not look".
        assert!(!s.status().checked);
        assert!(rs.iter().all(|r| match r {
            Response::Resp_Status(st) => !st.checked,
            Response::Resp_InteractionPoints(..) => false,
            _ => true,
        }));
    }

    /// A loader that rejects everything, so that the *other* arm of
    /// [`Session::cmd_load`] is exercised too.
    struct RejectAll;

    impl FileLoader for RejectAll {
        fn load(&mut self, file: &str, _argv: &[String]) -> LoadResult {
            LoadResult::Rejected {
                message: format!("{file}:1.1-2: error: [NotInScope]\nNot in scope: b"),
                jump_to: Some((file.to_owned(), 1)),
                highlighting: None,
                warnings: Vec::new(),
                error_range: None,
                warning_highlighting: None,
                pragma_status: None,
            }
        }
    }

    #[test]
    fn a_rejected_load_produces_agdas_own_error_transcript() {
        let mut s = session();
        let rs = s
            .interpret(
                &Interaction::Cmd_load("F.agda".into(), vec![]),
                &mut RejectAll,
            )
            .unwrap();
        assert!(load_error_message(&rs).unwrap().contains("[NotInScope]"));
        // `tellEmacsToJumpToError`, then the error highlighting, then status.
        assert!(matches!(rs[4], Response::Resp_JumpToError(..)));
        assert!(matches!(rs[5], Response::Resp_HighlightingInfo(..)));
        assert!(matches!(rs[6], Response::Resp_Status(_)));
        assert_eq!(rs.len(), 7);
        assert!(!s.status().checked);
    }

    /// A loader that accepts everything, so that the success arm of
    /// [`Session::cmd_load`] is exercised.  It is *not* a licence to say a
    /// module is correct: nothing outside `#[cfg(test)]` can construct it,
    /// and the real loader (`agda-cli`'s `PipelineLoader`) can only build
    /// `LoadResult::Checked` from a `Verdict::Checked` certificate.
    struct AcceptAll;

    impl FileLoader for AcceptAll {
        fn load(&mut self, _file: &str, _argv: &[String]) -> LoadResult {
            LoadResult::Checked {
                warnings: Vec::new(),
                module: None,
                loaded: None,
                highlighting: None,
                replayed: None,
            }
        }
    }

    /// A clean load whose main module reported a warning as it finished.
    struct Reporting(Option<ModuleReport>);

    impl FileLoader for Reporting {
        fn load(&mut self, _file: &str, _argv: &[String]) -> LoadResult {
            AcceptAll.load(_file, _argv)
        }
        fn take_running_info(&mut self) -> Vec<(i32, String)> {
            vec![(1, "Checking F (F.agda).".to_owned())]
        }
        fn take_module_report(&mut self) -> Option<ModuleReport> {
            self.0.take()
        }
    }

    /// `reportWarningsForModule`'s message is running info after the
    /// module's `Checking`, before the status line, its header annotated as
    /// the info buffers annotate it.
    #[test]
    fn the_main_modules_report_is_running_info_before_the_status() {
        let msg = "\nF.agda:1.1-2: warning: -W[no]UserWarning\nold".to_owned();
        let mut s = session();
        let rs = s
            .interpret(
                &Interaction::Cmd_load("F.agda".into(), vec![]),
                &mut Reporting(Some(ModuleReport::Checked(msg.clone()))),
            )
            .unwrap();
        let running: Vec<(usize, &agda_syntax::common::pretty::AnnText)> = rs
            .iter()
            .enumerate()
            .filter_map(|(k, r)| match r {
                Response::Resp_RunningInfo(1, m) => Some((k, m)),
                _ => None,
            })
            .collect();
        assert_eq!(running.len(), 2, "{rs:?}");
        assert_eq!(running[0].1.text, "Checking F (F.agda).");
        assert_eq!(running[1].1.text, msg);
        assert!(!running[1].1.ann.is_empty(), "the header is annotated");
        let status = rs.iter().position(|r| matches!(r, Response::Resp_Status(_))).unwrap_or(usize::MAX);
        let last_status = rs.iter().rposition(|r| matches!(r, Response::Resp_Status(_))).unwrap();
        assert!(status < running[1].0 && running[1].0 < last_status, "{rs:?}");
    }

    /// A loader that streams its first running-info message from inside
    /// the load, and hands both over afterwards.
    struct Streaming(Option<RunningInfoSink>);
    impl FileLoader for Streaming {
        fn load(&mut self, file: &str, argv: &[String]) -> LoadResult {
            if let Some(sink) = self.0.as_mut() {
                sink(1, "Checking F (F.agda).", false);
            }
            AcceptAll.load(file, argv)
        }
        fn set_running_info_sink(&mut self, sink: Option<RunningInfoSink>) {
            self.0 = sink;
        }
        fn take_running_info(&mut self) -> Vec<(i32, String)> {
            vec![(1, "Checking F (F.agda).".to_owned()), (1, " Checking G (G.agda).".to_owned())]
        }
    }

    /// What a load streams is the start of its answer, in the answer's
    /// order: the prologue, then the running info as the loader gives it.
    /// Nothing streams without a stream, or for an implicit load.
    #[test]
    fn a_loads_streamed_responses_are_the_start_of_its_answer() {
        let seen: std::rc::Rc<std::cell::RefCell<Vec<String>>> = Default::default();
        let mut s = session();
        let log = seen.clone();
        s.set_stream(Box::new(move |r, _| log.borrow_mut().push(format!("{r:?}"))));
        let rs = s
            .run_interaction(&iotcm(r#"IOTCM "F.agda" None Direct (Cmd_load "F.agda" [])"#), &mut Streaming(None))
            .unwrap();
        let streamed = s.take_streamed();
        assert_eq!(streamed, 4, "{:?}", seen.borrow());
        let answer: Vec<String> = rs.iter().map(|r| format!("{r:?}")).collect();
        assert_eq!(&answer[..streamed], &seen.borrow()[..]);
        assert!(matches!(&rs[3], Response::Resp_RunningInfo(1, m) if m.text == "Checking F (F.agda)."));
        assert!(matches!(&rs[4], Response::Resp_RunningInfo(1, m) if m.text == " Checking G (G.agda)."));
        assert_eq!(s.take_streamed(), 0);

        // An implicit load (a non-independent command in an unloaded file)
        // answers whole: the command after it may replace the answer.
        seen.borrow_mut().clear();
        let mut s2 = session();
        let log = seen.clone();
        s2.set_stream(Box::new(move |r, _| log.borrow_mut().push(format!("{r:?}"))));
        let _ = s2.run_interaction(
            &iotcm(r#"IOTCM "F.agda" None Direct (Cmd_compute_toplevel DefaultCompute "x")"#),
            &mut Streaming(None),
        );
        assert_eq!(s2.take_streamed(), 0);
        assert!(seen.borrow().is_empty());

        let mut s3 = session();
        s3.run_interaction(&iotcm(r#"IOTCM "F.agda" None Direct (Cmd_load "F.agda" [])"#), &mut Streaming(None))
            .unwrap();
        assert_eq!(s3.take_streamed(), 0);
    }

    /// A load's answer after highlighting chunks went out while it ran
    /// ([`Session::reconcile_streamed`]): the answer itself when it carries
    /// them first, and otherwise what went out, a `Resp_ClearHighlighting
    /// NotOnlyTokenBased`, and the rest of the answer.
    #[test]
    fn streamed_highlighting_is_the_answer_or_is_cleared() {
        use agda_utils::range::{Range as R, Ranges};
        let chunk = |f: i64| {
            Response::Resp_HighlightingInfo(
                HighlightingInfo::singleton(
                    &Ranges::from_vec(vec![R { from: f, to: f + 1 }]).unwrap(),
                    agda_syntax::common::aspect::Aspects::default(),
                ),
                RemoveTokenBasedHighlighting::KeepHighlighting,
                HighlightingMethod::Direct,
                ModuleToSource::default(),
            )
        };
        let status = Response::Resp_ClearRunningInfo;
        let ri = running_info_response(1, "Checking F (F.agda).".to_owned(), false);
        let show = |rs: &[Response]| rs.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>();

        // Answered: the streamed chunks are the answer's first ones.
        let s = session();
        let answer = vec![status.clone(), ri.clone(), chunk(1), chunk(2), chunk(3), Response::Resp_ClearRunningInfo];
        *s.sent.borrow_mut() =
            vec![(Sent::Prologue, status.clone()), (Sent::Running, ri.clone()), (Sent::Chunk, chunk(1)), (Sent::Chunk, chunk(2))];
        s.hl_answered.set(Some(3));
        assert_eq!(show(&s.reconcile_streamed(answer.clone())), show(&answer));

        // Refused when the load ended: what went out is cleared first.
        let s = session();
        let err = Response::Resp_ClearRunningInfo;
        *s.sent.borrow_mut() =
            vec![(Sent::Prologue, status.clone()), (Sent::Running, ri.clone()), (Sent::Chunk, chunk(1))];
        s.hl_answered.set(None);
        let got = s.reconcile_streamed(vec![status.clone(), ri.clone(), err.clone()]);
        let want = vec![
            status.clone(),
            ri.clone(),
            chunk(1),
            Response::Resp_ClearHighlighting(TokenBased::NotOnlyTokenBased),
            err,
        ];
        assert_eq!(show(&got), show(&want));
    }

    /// The `DisplayInfo`s of a transcript, in order.
    fn infos(rs: &[Response]) -> Vec<&DisplayInfo> {
        rs.iter()
            .filter_map(|r| match r {
                Response::Resp_DisplayInfo(i) => Some(i),
                _ => None,
            })
            .collect()
    }

    /// `cmd_load'`'s continuation is the *only* thing that differs between
    /// `Cmd_load` and `Cmd_load_no_metas`, and it is visible in the
    /// transcript: `Cmd_load` runs `interpret $ Cmd_metas AsIs` and prints an
    /// `Info_AllGoalsWarnings`; `Cmd_load_no_metas` runs
    /// `raiseNonFatalErrors` plus an assertion and prints nothing.
    #[test]
    fn cmd_load_no_metas_does_not_answer_with_a_goal_list() {
        let mut s = session();
        let with_goals = s
            .interpret(
                &Interaction::Cmd_load("F.agda".into(), vec![]),
                &mut AcceptAll,
            )
            .unwrap();
        assert!(
            infos(&with_goals)
                .iter()
                .any(|i| matches!(i, DisplayInfo::Info_AllGoalsWarnings(..))),
            "Cmd_load runs `interpret $ Cmd_metas AsIs`"
        );

        let mut s = session();
        let quiet = s
            .interpret(&Interaction::Cmd_load_no_metas("F.agda".into()), &mut AcceptAll)
            .unwrap();
        assert!(
            infos(&quiet).is_empty(),
            "Cmd_load_no_metas displays nothing on a clean load, got {:?}",
            infos(&quiet)
        );
        // It is still a load: the state says the module checked, and the
        // file is now the current one.  (`status` also compares the file's
        // modification time, and `F.agda` is not on disk.)
        assert!(s.state.checked);
        assert!(s.state.current_file.is_some());
    }

    /// The implicit load `runInteraction` does for a non-independent command
    /// in an unloaded file is `cmd_load' ... $ \_ -> return ()`, so it does
    /// not splice a goal list into the other command's transcript either.
    #[test]
    fn an_implicit_load_does_not_splice_in_a_goal_list() {
        let mut s = session();
        let rs = s
            .run_interaction(
                &iotcm(r#"IOTCM "F.agda" None Indirect (Cmd_goal_type AsIs 0 noRange "")"#),
                &mut AcceptAll,
            )
            .unwrap_or_else(|e| e.into_responses(Status::default()));
        assert!(
            !infos(&rs)
                .iter()
                .any(|i| matches!(i, DisplayInfo::Info_AllGoalsWarnings(..))),
            "the implicit load's continuation is `return ()`"
        );
    }

    #[test]
    fn independent_commands_do_not_need_a_loaded_file() {
        use Interaction::*;
        assert!(independent(&Cmd_show_version));
        assert!(independent(&Cmd_load("F.agda".into(), vec![])));
        assert!(independent(&Cmd_tokenHighlighting(
            "F.agda".into(),
            Remove::Keep
        )));
        assert!(!independent(&Cmd_metas(Rewrite::AsIs)));
        assert!(!independent(&Cmd_abort));
    }

    #[test]
    fn interaction_points_are_only_reissued_for_the_commands_that_change_them() {
        use Interaction::*;
        assert!(update_interaction_points_after(&Cmd_load(
            "F.agda".into(),
            vec![]
        )));
        assert!(update_interaction_points_after(&Cmd_make_case(
            InteractionId(0),
            Range::None,
            String::new()
        )));
        assert!(!update_interaction_points_after(&Cmd_metas(Rewrite::AsIs)));
        assert!(!update_interaction_points_after(&Cmd_show_version));
        assert!(!update_interaction_points_after(&Cmd_goal_type(
            Rewrite::AsIs,
            InteractionId(0),
            Range::None,
            String::new()
        )));
    }

    #[test]
    fn token_highlighting_is_produced_from_source_when_the_level_allows_it() {
        let mut s = session();
        s.highlighting_level = HighlightingLevel::NonInteractive;
        let info = s
            .generate_token_info_from_source("M.agda", "module M where\nf = ?")
            .unwrap();
        assert!(!info.is_empty());
        assert!(info.invariant());
    }

    #[test]
    fn token_highlighting_is_skipped_entirely_at_level_none() {
        let mut s = session();
        s.highlighting_level = HighlightingLevel::None;
        let rs = s
            .interpret(&Interaction::Cmd_tokenHighlighting(
                "/nonexistent".into(),
                Remove::Keep,
            ), &mut NoLoader)
            .unwrap();
        assert!(rs.is_empty());
    }

    #[test]
    fn a_missing_file_yields_no_highlighting_rather_than_an_error() {
        let mut s = session();
        s.highlighting_level = HighlightingLevel::NonInteractive;
        let rs = s
            .interpret(&Interaction::Cmd_tokenHighlighting(
                "/nonexistent/F.agda".into(),
                Remove::Keep,
            ), &mut NoLoader)
            .unwrap();
        assert!(rs.is_empty());
    }

    #[test]
    fn token_highlighting_of_a_real_file_answers_with_highlighting_info() {
        let dir = std::env::temp_dir().join(format!(
            "ragda-ix-{}-{}",
            std::process::id(),
            "tokhl"
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("F.agda");
        std::fs::write(&file, "module F where\nf = ?\n").unwrap();

        let mut s = session();
        s.highlighting_level = HighlightingLevel::NonInteractive;
        let rs = s
            .interpret(&Interaction::Cmd_tokenHighlighting(
                file.to_string_lossy().into_owned(),
                Remove::Remove,
            ), &mut NoLoader)
            .unwrap();
        assert_eq!(rs.len(), 1);
        let Response::Resp_HighlightingInfo(info, remove, ..) = &rs[0] else {
            panic!("expected highlighting info")
        };
        assert!(!info.is_empty());
        assert_eq!(*remove, RemoveTokenBasedHighlighting::RemoveHighlighting);
        // `Remove` means the (temporary) file is gone afterwards.
        assert!(!file.exists());
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// `printHighlightingInfo`'s `unless (null info)`.
    ///
    /// A file whose tokens carry no aspect at all — one bare identifier — has
    /// highlighting information, and it is empty.  Upstream sends *no*
    /// response for it; an unguarded port sends
    /// `(agda2-highlight-add-annotations 'remove)`, a response with nothing
    /// in it.  Measured against `agda` 2.9.0 on a file containing just `x`:
    /// `agda` prints nothing, this port printed the empty annotation.
    ///
    /// The companion assertion is the test above: a file that *does* have
    /// aspects still answers with one response, so the guard cannot be
    /// satisfied by refusing to highlight anything.
    #[test]
    fn empty_token_highlighting_sends_no_response() {
        let dir = std::env::temp_dir().join(format!(
            "ragda-ix-{}-{}",
            std::process::id(),
            "tokhl-empty"
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("G.agda");
        // One identifier: a `TokId`, which `token_highlighting` gives no
        // aspect, so the info is well-formed and empty.
        std::fs::write(&file, "x").unwrap();

        let mut s = session();
        s.highlighting_level = HighlightingLevel::NonInteractive;
        // The info really is empty, i.e. the test is not passing because the
        // token info could not be generated at all.
        let info = s.generate_token_info(&file).unwrap();
        assert!(info.is_some(), "token info should be generated");
        assert!(info.unwrap().is_empty(), "and it should be empty");

        let rs = s
            .interpret(
                &Interaction::Cmd_tokenHighlighting(
                    file.to_string_lossy().into_owned(),
                    Remove::Keep,
                ),
                &mut NoLoader,
            )
            .unwrap();
        assert!(
            rs.is_empty(),
            "empty highlighting must send no response, got {rs:?}"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn abort_and_exit_produce_nothing_by_themselves() {
        let mut s = session();
        assert!(s.interpret(&Interaction::Cmd_abort, &mut NoLoader).unwrap().is_empty());
        assert!(s.interpret(&Interaction::Cmd_exit, &mut NoLoader).unwrap().is_empty());
    }
}

/// Is `message` (a rendered `TCErr`) a `TypeError`, whose state's warnings
/// `getAllWarningsOfTCErr` lists?  A type error is headed `… error: [Name]`;
/// a `ParserError` (`ParseError`, `OverlappingTokensError`,
/// `InvalidExtensionError`, `Syntax/Parser/Monad.hs:336-348`, or a
/// `ReadFileError`, which has no tag), a `GenericException` or an
/// `IOException` is not.
fn is_type_error(message: &str) -> bool {
    let first = message.lines().next().unwrap_or("");
    let Some(i) = first.find("error: [") else {
        return false;
    };
    let tag = &first[i + "error: [".len()..];
    let tag = tag.split(']').next().unwrap_or("");
    !matches!(tag, "ParseError" | "OverlappingTokensError" | "InvalidExtensionError")
}

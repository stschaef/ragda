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
//! * `Cmd_autoOne`, `Cmd_autoAll` — Mimer.
//! * `Cmd_compile`, `Cmd_backend_top`, `Cmd_backend_hole` — the backends.
//! * `Cmd_load_highlighting_info` — the interface files, i.e. serialisation
//!   (`iHighlighting` is read back out of a `.agdai`).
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
    CommandState, CurrentFile, HighlightingLevel, HighlightingMethod, Interaction,
    ModuleToSource, Remove, IOTCM,
};
use crate::interaction::highlighting::generate::token_highlighting;
use crate::interaction::highlighting::precise::{HighlightingInfo, TokenBased};
use crate::interaction::response::{
    AllGoalsWarnings, DisplayInfo, InfoError, RemoveTokenBasedHighlighting, Response,
    Status,
};
use agda_syntax::position::Range;
use agda_utils::AbsolutePath;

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
#[derive(Clone, PartialEq, Eq, Debug)]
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
    },
    /// The front end could not decide whether the file is correct.  `detail`
    /// says which stage ran out of road; it is reported to the editor as an
    /// error, never as an empty success.
    Undecided { detail: String },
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
/// | `Cmd_compile` | the backend | not ported |
///
/// This is an enum rather than a closure because those are the only two
/// shapes this crate can produce: the third needs a backend, and a closure
/// parameter would suggest there is a fourth.  The variants are consumed in
/// [`Session::cmd_load`]'s `LoadResult::Checked` arm and nowhere else — a
/// failing load runs no continuation upstream either.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum AfterLoad {
    /// `Cmd_load`: `interpret $ Cmd_metas AsIs`.
    ShowGoals,
    /// `Cmd_load_no_metas`: nothing an unsupported-free path can observe.
    Nothing,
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
    pub fn message(&self) -> String {
        let mut m = format!(
            "{} is not implemented in this port of Agda: it requires {}, \
             which has not been ported yet. No result is reported rather \
             than a possibly incorrect one.",
            self.command,
            self.requires.as_str()
        );
        if let Some(d) = &self.detail {
            m.push_str(" (");
            m.push_str(d);
            m.push(')');
        }
        m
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
#[derive(Clone, Debug)]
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
        }
    }

    /// `status`.  Does not change the state.
    ///
    /// `sChecked` can only become `true` once a module has been successfully
    /// type checked, so in this port it is always `false`.  That is the
    /// truth, not a placeholder.
    pub fn status(&self) -> Status {
        Status {
            show_implicit_arguments: self.state.show_implicit_arguments,
            show_irrelevant_arguments: self.state.show_irrelevant_arguments,
            checked: self.state.checked,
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
        let source = std::fs::read_to_string(path)?;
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
        use agda_syntax::parser::literate;

        // `parseFile`: a `.agda` file runs no processor; anything else is
        // matched against `literateProcessors` by extension, and a file that
        // matches none is `InvalidExtensionError` — which
        // `generateTokenInfo`'s caller catches into "no highlighting".
        let (code, layers) = if path.ends_with(".agda") {
            (source.to_owned(), None)
        } else {
            let processors = literate::literate_processors(self.md_only_agda_blocks);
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
    ) -> Vec<Response> {
        self.state.interaction_points.clear();
        self.state.interaction_points_are_complete = false;
        self.state.current_file = None;
        self.state.checked = false;

        let mut out = vec![
            self.display_status(),
            Response::Resp_ClearRunningInfo,
            Response::Resp_ClearHighlighting(TokenBased::NotOnlyTokenBased),
        ];

        // The two failing arms end in `handleErr`'s response sequence.  A load
        // that cannot be decided is reported as an error too — the *only*
        // other thing it could be reported as is a success, and it is not one.
        let (message, jump_to) = match loader.load(file, argv) {
            LoadResult::Checked { warnings, module } => {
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
                // module, *not* "the check finished".  A load that produced a
                // warning reports `""`, which is what
                // `test/interaction/Issue1036`'s comment ("There should not be
                // a (Checked) status for this module!") is about.
                self.state.checked = warnings.is_empty();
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
                }
                return out;
            }
            LoadResult::Rejected { message, jump_to } => (message, jump_to),
            LoadResult::Undecided { detail } => (
                Unimplemented {
                    command: "Cmd_load",
                    requires: Requires::TypeChecker,
                    detail: Some(detail),
                }
                .message(),
                None,
            ),
        };

        out.extend(self.handle_err(message, jump_to));
        out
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
        let mut out = vec![Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
            InfoError::Info_GenericError {
                error: message,
                warnings: vec![],
            },
        ))];
        if let Some((f, p)) = jump_to {
            out.push(Response::Resp_JumpToError(f, p));
        }
        // `errorHighlighting e <> unsolved`, converted.  Both halves need the
        // type checker's ranges, so the payload is empty; the response itself
        // is not optional, because the Emacs mode uses it to take down the
        // previous file's annotations.
        out.push(Response::Resp_HighlightingInfo(
            HighlightingInfo::new(),
            RemoveTokenBasedHighlighting::KeepHighlighting,
            self.highlighting_method,
            self.module_to_source.clone(),
        ));
        out.push(Response::Resp_Status(Status {
            show_implicit_arguments: self.state.show_implicit_arguments,
            show_irrelevant_arguments: self.state.show_irrelevant_arguments,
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
        let unimplemented = |r: Requires| Err(Unimplemented::new(i.constructor_name(), r));
        match i {
            Cmd_show_version => {
                Ok(self.display_info(DisplayInfo::Info_Version(self.version.clone())))
            }

            ShowImplicitArgs(b) => {
                self.state.show_implicit_arguments = *b;
                Ok(vec![self.display_status()])
            }
            ToggleImplicitArgs => {
                self.state.show_implicit_arguments = !self.state.show_implicit_arguments;
                Ok(vec![self.display_status()])
            }
            ShowIrrelevantArgs(b) => {
                self.state.show_irrelevant_arguments = *b;
                Ok(vec![self.display_status()])
            }
            ToggleIrrelevantArgs => {
                self.state.show_irrelevant_arguments =
                    !self.state.show_irrelevant_arguments;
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
            Cmd_load(m, argv) => Ok(self.cmd_load(m, argv, AfterLoad::ShowGoals, loader)),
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
            Cmd_load_no_metas(m) => Ok(self.cmd_load(m, &[], AfterLoad::Nothing, loader)),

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

            Cmd_autoOne(..) | Cmd_autoAll(..) => unimplemented(Requires::Mimer),

            Cmd_compile(..) | Cmd_backend_top(..) | Cmd_backend_hole(..) => {
                unimplemented(Requires::Backend)
            }

            Cmd_load_highlighting_info(..) => unimplemented(Requires::Interfaces),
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

        let cmd = &iotcm.interaction;
        let mut out = Vec::new();
        if !independent(cmd) && !self.is_current_file(&iotcm.current_file) {
            // `when (Just currentAbs /= (currentFilePath <$> cf)) $
            //    cmd_load' current [] True mode $ \_ -> return ()`.
            //
            // The continuation is `return ()`, not `Cmd_metas`: an implicit
            // load is the *prologue* to some other command, and upstream does
            // not interleave a goal list into that command's transcript.
            out = self.cmd_load(&iotcm.current_file, &[], AfterLoad::Nothing, loader);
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
                out.extend(self.handle_err(no_such_interaction_point(ii), None));
                return Ok(out);
            }
        }

        out.extend(self.interpret(cmd, loader)?);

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
            (
                Interaction::Cmd_load_highlighting_info("F.agda".into()),
                Requires::Interfaces,
            ),
        ];
        for (cmd, requires) in cases {
            let e = s.interpret(&cmd, &mut NoLoader).unwrap_err();
            assert_eq!(e.requires, requires, "for {}", cmd.constructor_name());
        }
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
            }
        }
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
        // It is still a load: the status line says so, and the file is now
        // the current one.
        assert!(s.status().checked);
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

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
//! caller supplies.  Because [`LoadResult`] has no success arm, the command
//! can produce Agda's own diagnostic or an explicit "cannot decide", and
//! nothing else: no `"Checked"` status, no goal list.  The continuation
//! `cmd_load'` runs on success (`interpret (Cmd_metas AsIs)`) is therefore
//! unreachable and is not written.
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
    CommandState, HighlightingLevel, HighlightingMethod, Interaction, ModuleToSource,
    Remove, IOTCM,
};
use crate::interaction::highlighting::generate::token_highlighting;
use crate::interaction::highlighting::precise::{HighlightingInfo, TokenBased};
use crate::interaction::response::{
    DisplayInfo, InfoError, RemoveTokenBasedHighlighting, Response, Status,
};
use agda_syntax::position::Range;

/* -------------------------------------------------------------------------- */
/* Loading a file                                                             */
/* -------------------------------------------------------------------------- */

/// What loading a file produced.
///
/// # There is no success arm, and that is the point
///
/// Upstream `cmd_load'` ends in `Imp.typeCheckMain`, which either throws or
/// returns a `CheckResult`.  This port has no third outcome to offer *yet*,
/// but it very deliberately does not have the second one either: `agda-cli`'s
/// `typecheck.rs` maps a clean `Ok(())` from the type checker onto
/// "unsupported", because termination and coverage checking do not run, so
/// "no error" does not mean "correct".
///
/// A `LoadResult::Checked` variant here would let `Cmd_load` answer an editor
/// with `(agda2-status-action "Checked")` and an empty goal list, and an empty
/// goal list that means *we did not look* is the worst answer this protocol
/// can give: the user sees a file with no holes and no errors.  So the type
/// has two arms, "rejected" and "cannot say", and a third one may only be
/// added on the day the front end can honestly produce it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LoadResult {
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
    fn cmd_load(
        &mut self,
        file: &str,
        argv: &[String],
        loader: &mut dyn FileLoader,
    ) -> Vec<Response> {
        self.state.interaction_points.clear();
        self.state.current_file = None;
        self.state.checked = false;

        let mut out = vec![
            self.display_status(),
            Response::Resp_ClearRunningInfo,
            Response::Resp_ClearHighlighting(TokenBased::NotOnlyTokenBased),
        ];

        // Both arms end in `handleErr`'s response sequence.  A load that
        // cannot be decided is reported as an error too — the *only* other
        // thing it could be reported as is a success, and it is not one.
        let (message, jump_to) = match loader.load(file, argv) {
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

        out.push(Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
            InfoError::Info_GenericError {
                error: message,
                warnings: vec![],
            },
        )));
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
        out.push(self.display_status());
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
                    None => vec![],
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
            Cmd_load(m, argv) => Ok(self.cmd_load(m, argv, loader)),
            // `cmd_load' m [] False TypeCheck`: same load, but unsolved metas
            // are an error.  Nothing downstream of the load can distinguish
            // the two yet, since neither reaches the meta store.
            Cmd_load_no_metas(m) => Ok(self.cmd_load(m, &[], loader)),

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
        if !independent(cmd) {
            let loaded = self
                .state
                .current_file
                .as_ref()
                .is_some_and(|cf| cf.path.as_str() == iotcm.current_file);
            if !loaded {
                // `cmd_load' current [] True mode $ \_ -> return ()`.  The
                // continuation is `return ()`, so on a *rejection* the whole
                // IOTCM stops at the load's error transcript — which is what
                // `handleCommand` does upstream, the error having propagated
                // out of `cmd_load'` before `interpret cmd` was reached.
                return Ok(self.cmd_load(&iotcm.current_file, &[], loader));
            }
        }

        let mut out = self.interpret(cmd, loader)?;

        if update_interaction_points_after(cmd)
            && self
                .state
                .current_file
                .as_ref()
                .is_some_and(|cf| cf.path.as_str() == iotcm.current_file)
        {
            out.push(Response::Resp_InteractionPoints(
                self.state.interaction_points.clone(),
            ));
        }
        Ok(out)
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

    #[test]
    fn abort_and_exit_produce_nothing_by_themselves() {
        let mut s = session();
        assert!(s.interpret(&Interaction::Cmd_abort, &mut NoLoader).unwrap().is_empty());
        assert!(s.interpret(&Interaction::Cmd_exit, &mut NoLoader).unwrap().is_empty());
    }
}

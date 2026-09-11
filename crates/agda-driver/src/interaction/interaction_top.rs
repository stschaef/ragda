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
//! | `Cmd_tokenHighlighting` | the lexer, which is at parity |
//! | `Cmd_abort`, `Cmd_exit` | nothing |
//!
//! Not implemented, with the reason recorded in [`Requires`]:
//!
//! * `Cmd_load`, `Cmd_load_no_metas`, `Cmd_metas`, `Cmd_constraints`,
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
use crate::interaction::highlighting::precise::HighlightingInfo;
use crate::interaction::response::{
    DisplayInfo, InfoError, RemoveTokenBasedHighlighting, Response, Status,
};
use agda_syntax::position::Range;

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
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Unimplemented {
    /// The Haskell constructor name of the command.
    pub command: &'static str,
    pub requires: Requires,
}

impl Unimplemented {
    /// The user-visible message.  Phrased so that it cannot be mistaken for
    /// an answer, or for an Agda error about the user's code.
    pub fn message(&self) -> String {
        format!(
            "{} is not implemented in this port of Agda: it requires {}, \
             which has not been ported yet. No result is reported rather \
             than a possibly incorrect one.",
            self.command,
            self.requires.as_str()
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
}

impl Session {
    pub fn new(version: impl Into<String>) -> Session {
        Session {
            state: CommandState::new(),
            version: version.into(),
            highlighting_level: HighlightingLevel::default(),
            highlighting_method: HighlightingMethod::default(),
            module_to_source: ModuleToSource::new(),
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
        Ok(self.generate_token_info_from_source(&source))
    }

    /// `generateTokenInfoFromSource`.
    pub fn generate_token_info_from_source(&self, source: &str) -> Option<HighlightingInfo> {
        let flags = agda_syntax::parser::monad::ParseFlags {
            keep_comments: true,
        };
        // `mkRangeFile file Nothing`: the module name is deliberately unknown
        // (the file may not even parse).
        let lexer = agda_syntax::parser::lexer::Lexer::new(
            agda_syntax::position::SrcFile::NONE,
            source,
            flags,
        );
        agda_syntax::parser::grammar::tokens_parser(lexer)
            .ok()
            .map(|ts| token_highlighting(&ts))
    }

    /// `interpret`: run one command.
    pub fn interpret(
        &mut self,
        i: &Interaction<Range>,
    ) -> Result<Vec<Response>, Unimplemented> {
        use Interaction::*;
        let unimplemented = |r: Requires| {
            Err(Unimplemented {
                command: i.constructor_name(),
                requires: r,
            })
        };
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

            Cmd_load(..)
            | Cmd_load_no_metas(..)
            | Cmd_metas(..)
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
                // `cmd_load' current [] True mode $ \_ -> return ()`.
                return Err(Unimplemented {
                    command: "Cmd_load",
                    requires: Requires::TypeChecker,
                });
            }
        }

        let mut out = self.interpret(cmd)?;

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
            ))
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
        s.interpret(&Interaction::ToggleImplicitArgs).unwrap();
        assert!(s.status().show_implicit_arguments);
        s.interpret(&Interaction::ShowImplicitArgs(false)).unwrap();
        assert!(!s.status().show_implicit_arguments);
        s.interpret(&Interaction::ToggleIrrelevantArgs).unwrap();
        assert!(s.status().show_irrelevant_arguments);
        s.interpret(&Interaction::ShowIrrelevantArgs(false))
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
            .interpret(&Interaction::Cmd_metas(Rewrite::AsIs))
            .unwrap_err();
        assert_eq!(e.command, "Cmd_metas");
        assert_eq!(e.requires, Requires::TypeChecker);
        assert!(e.message().contains("not implemented"));
        assert!(e.message().contains("the type checker"));
    }

    #[test]
    fn every_command_family_is_classified() {
        let mut s = session();
        let cases: Vec<(Interaction<Range>, Requires)> = vec![
            (Interaction::Cmd_load("F.agda".into(), vec![]), Requires::TypeChecker),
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
            let e = s.interpret(&cmd).unwrap_err();
            assert_eq!(e.requires, requires, "for {}", cmd.constructor_name());
        }
    }

    #[test]
    fn an_unimplemented_command_becomes_an_explicit_error_response() {
        let u = Unimplemented {
            command: "Cmd_metas",
            requires: Requires::TypeChecker,
        };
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
        let e = s
            .run_interaction(&iotcm(
                r#"IOTCM "F.agda" None Indirect (Cmd_goal_type AsIs 0 noRange "")"#,
            ))
            .unwrap_err();
        // Upstream loads the file first; the load is what this port cannot
        // do, so that is what is reported.
        assert_eq!(e.command, "Cmd_load");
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
            .generate_token_info_from_source("module M where\nf = ?")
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
            ))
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
            ))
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
            ))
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
        assert!(s.interpret(&Interaction::Cmd_abort).unwrap().is_empty());
        assert!(s.interpret(&Interaction::Cmd_exit).unwrap().is_empty());
    }
}

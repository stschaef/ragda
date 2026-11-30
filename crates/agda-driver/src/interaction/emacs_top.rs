//! Mirrors `Agda.Interaction.EmacsTop`.
//!
//! The Emacs frontend: one [`Response`] in, one elisp form out.  Every line
//! of every `test/interaction/*.out` golden file is produced here (or, for
//! the highlighting lines, by
//! [`crate::interaction::highlighting::emacs`]).
//!
//! # Deviation from the Haskell original
//!
//! * Upstream `lispifyResponse` runs in `TCM` because two of its cases need
//!   `IO` (writing the temporary file for indirect highlighting) and because
//!   the info-buffer cases render internal syntax through `prettyTCM`.  Here
//!   it is a pure function of the response, plus an explicit `write_temp`
//!   callback for the one case that writes a file.  The rendering that
//!   upstream does inside `TCM` has already happened by the time a
//!   [`Response`] exists — see the module docs of
//!   [`crate::interaction::response`].
//! * `prettyGoals`, `prettyResponseContext`, `prettyTypeOfMeta`,
//!   `prettyNormalForm`, `prettyInferredType` and `explainWhyInScope` are
//!   *not* ported: each is a `prettyTCM` traversal of reified internal
//!   syntax.  They are the bodies of the nine parked
//!   [`DisplayInfo`](crate::interaction::response::DisplayInfo) variants.

use crate::interaction::base::ModuleToSource;
use crate::interaction::emacs::lisp::{quote, Lisp};
use agda_syntax::common::pretty::AnnText;
use crate::interaction::emacs_command::{
    clear_running_info, display_info, display_info_ann, display_running_info, display_verbose_info,
};
use crate::interaction::highlighting::emacs::{
    highlight_load_and_delete_action, lispify_highlighting_info, lispify_token_based,
    LispifiedHighlighting,
};
use crate::interaction::highlighting::precise::TokenBased;
use crate::interaction::response::{
    DisplayInfo, GiveResult, GoalDisplayInfo, InfoError, MakeCaseVariant, Response, Status,
};
use agda_syntax::common::pretty::pretty_show;
use agda_syntax::common::InteractionId;

/// Writes a string to a fresh temporary file and returns its path.
///
/// `Agda.Utils.IO.TempFile.writeToTempFile`, as a callback: the pure encoder
/// should not choose a temp-file policy, and tests should not touch the disk.
pub type WriteTempFile<'a> = &'a mut dyn FnMut(&str) -> std::io::Result<String>;

/// `lispifyResponse`: convert a [`Response`] to an elisp value, with no
/// info-buffer highlighting (`--color=never`).
pub fn lispify_response(
    r: &Response,
    write_temp: WriteTempFile<'_>,
) -> std::io::Result<Lisp<String>> {
    lispify_response_with(r, write_temp, None)
}

/// `lispifyResponse`, with `wantBufferHighlighting`'s answer: `Some`
/// module-to-source map to annotate the info buffer with.
pub fn lispify_response_with(
    r: &Response,
    write_temp: WriteTempFile<'_>,
    buffer_hl: Option<&ModuleToSource>,
) -> std::io::Result<Lisp<String>> {
    Ok(match r {
        Response::Resp_HighlightingInfo(info, remove, method, mod_file) => {
            match lispify_highlighting_info(info, *remove, *method, mod_file) {
                LispifiedHighlighting::Direct(l) => l,
                LispifiedHighlighting::Indirect { payload } => {
                    highlight_load_and_delete_action(&write_temp(&payload)?)
                }
            }
        }

        Response::Resp_DisplayInfo(info) => lispify_display_info_with(info, buffer_hl),

        Response::Resp_ClearHighlighting(token_based) => Lisp::L(match token_based {
            TokenBased::TokenBased => vec![
                Lisp::atom("agda2-highlight-clear"),
                Lisp::quote(lispify_token_based(*token_based)),
            ],
            TokenBased::NotOnlyTokenBased => vec![Lisp::atom("agda2-highlight-clear")],
        }),

        Response::Resp_DoneAborting => Lisp::L(vec![Lisp::atom("agda2-abort-done")]),

        Response::Resp_DoneExiting => Lisp::L(vec![Lisp::atom("agda2-exit-done")]),

        Response::Resp_ClearRunningInfo => clear_running_info(),

        Response::Resp_RunningInfo(n, msg) => {
            if *n <= 1 {
                display_running_info(msg)
            } else {
                display_verbose_info(msg)
            }
        }

        Response::Resp_Status(s) => Lisp::L(vec![
            Lisp::atom("agda2-status-action"),
            Lisp::atom(quote(&status_string(s))),
        ]),

        Response::Resp_JumpToError(f, p) => last_tag(
            3,
            Lisp::L(vec![
                Lisp::atom("agda2-maybe-goto"),
                Lisp::quote(Lisp::L(vec![
                    Lisp::atom(quote(f)),
                    Lisp::atom("."),
                    Lisp::atom(p.to_string()),
                ])),
            ]),
        ),

        Response::Resp_InteractionPoints(is) => last_tag(
            1,
            Lisp::L(vec![
                Lisp::atom("agda2-goals-action"),
                Lisp::quote(Lisp::L(is.iter().copied().map(show_num_iid).collect())),
            ]),
        ),

        Response::Resp_GiveAction(ii, s) => Lisp::L(vec![
            Lisp::atom("agda2-give-action"),
            show_num_iid(*ii),
            Lisp::atom(match s {
                GiveResult::Give_String(str) => quote(str),
                GiveResult::Give_Paren => "'paren".to_string(),
                GiveResult::Give_NoParen => "'no-paren".to_string(),
            }),
        ]),

        Response::Resp_MakeCase(_ii, variant, pcs) => last_tag(
            2,
            Lisp::L(vec![
                Lisp::atom(match variant {
                    MakeCaseVariant::Function => "agda2-make-case-action",
                    MakeCaseVariant::ExtendedLambda => "agda2-make-case-action-extendlam",
                }),
                Lisp::quote(Lisp::L(
                    pcs.iter().map(|c| Lisp::atom(quote(c))).collect(),
                )),
            ]),
        ),

        Response::Resp_SolveAll(ps) => last_tag(
            2,
            Lisp::L(vec![
                Lisp::atom("agda2-solveAll-action"),
                Lisp::quote(Lisp::L(
                    ps.iter()
                        .flat_map(|(ii, e)| {
                            [show_num_iid(*ii), Lisp::atom(quote(&pretty_show(e)))]
                        })
                        .collect(),
                )),
            ]),
        ),

        Response::Resp_Mimer(ii, msol) => last_tag(
            1,
            Lisp::L(match msol {
                None => vec![
                    Lisp::atom("agda2-info-action"),
                    Lisp::atom(quote("*Mimer*")),
                    Lisp::atom(quote("No solution found")),
                ],
                Some(s) => vec![
                    Lisp::atom("agda2-solve-action"),
                    show_num_iid(*ii),
                    Lisp::atom(quote(s)),
                ],
            }),
        ),
    })
}

/// The comma-separated status string of `Resp_Status`.
fn status_string(s: &Status) -> String {
    let mut parts: Vec<&str> = Vec::new();
    if s.checked {
        parts.push("Checked");
    }
    if s.show_implicit_arguments {
        parts.push("ShowImplicit");
    }
    if s.show_irrelevant_arguments {
        parts.push("ShowIrrelevant");
    }
    parts.join(",")
}

/// `lispifyDisplayInfo`, for the variants that exist in this port, with no
/// info-buffer highlighting.
pub fn lispify_display_info(info: &DisplayInfo) -> Lisp<String> {
    lispify_display_info_with(info, None)
}

/// `lispifyDisplayInfo`; `m` is `wantBufferHighlighting`.
pub fn lispify_display_info_with(info: &DisplayInfo, m: Option<&ModuleToSource>) -> Lisp<String> {
    let fmt = |header: &str, doc: &AnnText| display_info_ann(header, doc, false, m);
    match info {
        DisplayInfo::Info_CompilationOk(backend, warnings, errors) => {
            let msg = format!(
                "The module was successfully compiled with backend {backend}.\n"
            );
            // `formatWarningsAndErrors` abuses the goals field here: the
            // title is ignored and the message takes its place.
            let (_title, body) = format_warnings_and_errors(&msg, warnings, errors);
            format_("*Compilation result*", &body)
        }
        // `Info_AllGoalsWarnings ms ws -> format ("*All" ++ title ++ "*") body`.
        // `prettyGoals ms` is `vcat` of the rendered goals, so the goal block
        // is the lines joined with a newline — and empty when there are none,
        // which is what makes `formatWarningsAndErrors` title it " Done".
        DisplayInfo::Info_AllGoalsWarnings(a) => {
            let goals = AnnText::join(a.goals(), "\n");
            let (title, body) = format_warnings_and_errors_ann(&goals, &a.warnings, &a.errors);
            fmt(&format!("*All{title}*"), &body)
        }
        DisplayInfo::Info_Auto(s) => format_("*Auto*", s),
        DisplayInfo::Info_Error(err) => format_("*Error*", &pretty_info_error(err)),
        DisplayInfo::Info_Time(ms) => format_("*Time*", &pretty_timed(*ms)),
        DisplayInfo::Info_Intro_NotFound => {
            format_("*Intro*", "No introduction forms found.")
        }
        DisplayInfo::Info_Intro_ConstructorUnknown(ss) => format_(
            "*Intro*",
            &format!(
                "Don't know which constructor to introduce of {}",
                or_list(ss)
            ),
        ),
        DisplayInfo::Info_Version(v) => {
            format_("*Agda Version*", &format!("Agda version {v}"))
        }
        DisplayInfo::Info_Context(_, doc) => fmt("*Context*", doc),
        // `lispifyGoalSpecificDisplayInfo`.
        DisplayInfo::Info_GoalSpecific(_, kind) => match kind {
            GoalDisplayInfo::Goal_GoalType(doc) => fmt("*Goal type etc.*", doc),
            GoalDisplayInfo::Goal_CurrentGoal(doc) => fmt("*Current Goal*", doc),
            GoalDisplayInfo::Goal_InferredType(doc) => fmt("*Inferred Type*", doc),
            GoalDisplayInfo::Goal_NormalForm(doc) => fmt("*Normal Form*", doc),
            // `L [A "agda2-info-action-and-copy", A $ quote "*Helper
            // function*", A $ quote (render doc ++ "\n"), A "nil"]`.
            GoalDisplayInfo::Goal_HelperFunction(doc) => Lisp::L(vec![
                Lisp::atom("agda2-info-action-and-copy"),
                Lisp::atom(quote("*Helper function*")),
                Lisp::atom(quote(&format!("{doc}\n"))),
                Lisp::atom("nil"),
            ]),
        },
        DisplayInfo::Info_InferredType(doc) => fmt("*Inferred Type*", doc),
        DisplayInfo::Info_ModuleContents(doc) => format_("*Module contents*", doc),
        // `Info_WhyInScope why -> do doc <- explainWhyInScope why; format
        // "*Scope Info*" doc`.
        DisplayInfo::Info_WhyInScope(_, doc) => format_("*Scope Info*", doc),
        DisplayInfo::Info_Constraints(doc) => format_("*Constraints*", doc),
        DisplayInfo::Info_NormalForm(cmode, doc) => fmt(
            if *cmode == crate::interaction::base::ComputeMode::HeadCompute {
                "*Head Normal Form*"
            } else {
                "*Normal Form*"
            },
            doc,
        ),
    }
}

/// `mkOr`: `a`, `a or b`, `a b or c`, ... — upstream punctuates with commas
/// and turns the *last two* items into an "or".
fn or_list(ss: &[String]) -> String {
    match ss {
        [] => String::new(),
        [x] => x.clone(),
        _ => {
            let (last_two, init) = (&ss[ss.len() - 2..], &ss[..ss.len() - 2]);
            let mut parts: Vec<String> = init.to_vec();
            parts.push(format!("{} or {}", last_two[0], last_two[1]));
            parts.join(", ")
        }
    }
}

/// `format'`: display `content` under `header`, replacing the buffer.
fn format_(header: &str, content: &str) -> Lisp<String> {
    display_info(header, content, false)
}

/// `Agda.Utils.String.delimiter`.
pub fn delimiter(s: &str) -> String {
    let pad = 54usize.saturating_sub(s.chars().count());
    format!("{} {} {}", "\u{2014}".repeat(4), s, "\u{2014}".repeat(pad))
}

/// `prettyTimed`.
fn pretty_timed(ms: i64) -> String {
    format!("Time: {ms}ms")
}

/// `formatWarningsAndErrors`: the title and body for the info buffer.
pub fn format_warnings_and_errors(
    goals: &str,
    warnings: &[String],
    errors: &[String],
) -> (String, String) {
    let is_g = !goals.is_empty();
    let is_w = !warnings.is_empty();
    let is_e = !errors.is_empty();
    let mut title: Vec<&str> = Vec::new();
    if is_g {
        title.push(" Goals");
    }
    if is_e {
        title.push(" Errors");
    }
    if is_w {
        title.push(" Warnings");
    }
    if !(is_g || is_w || is_e) {
        title.push(" Done");
    }

    let mut body: Vec<String> = vec![goals.to_string()];
    if is_e && (is_g || is_w) {
        body.push(delimiter("Error"));
    }
    body.extend(errors.iter().cloned());
    if is_w && (is_g || is_e) {
        body.push(delimiter("Warnings"));
    }
    body.extend(warnings.iter().cloned());
    // `vcat` of an empty leading document contributes nothing.
    body.retain(|d| !d.is_empty());
    (title.join(","), body.join("\n"))
}

/// [`format_warnings_and_errors`] with an annotated goal block: the title,
/// and the body with the goals' regions (the warnings and errors are plain
/// text here).
pub fn format_warnings_and_errors_ann(
    goals: &AnnText,
    warnings: &[String],
    errors: &[String],
) -> (String, AnnText) {
    let (title, plain) = format_warnings_and_errors(&goals.text, warnings, errors);
    // The goal block, when there is one, is the body's first part.
    let mut body = AnnText::default();
    if goals.is_empty() {
        body.push_str(&plain);
    } else {
        body.push(goals);
        body.push_str(&plain[goals.text.len()..]);
    }
    (title, body)
}

/// `prettyInfoError`.
pub fn pretty_info_error(e: &InfoError) -> String {
    match e {
        InfoError::Info_GenericError { error, warnings } => {
            let (_title, body) =
                format_warnings_and_errors("", warnings, std::slice::from_ref(error));
            body
        }
        InfoError::Info_CompilationError(warnings) => {
            let mut out = vec![
                "You need to fix the following errors before you can compile the module:"
                    .to_string(),
                String::new(),
            ];
            out.extend(warnings.iter().cloned());
            out.join("\n")
        }
        InfoError::Info_HighlightingParseError(ii) => {
            format!("Highlighting failed to parse expression in {}", pretty_show(ii))
        }
        InfoError::Info_HighlightingScopeCheckError(ii) => format!(
            "Highlighting failed to scope check expression in {}",
            pretty_show(ii)
        ),
    }
}

/// `showInfoError`.
pub fn show_info_error(e: &InfoError) -> String {
    pretty_info_error(e)
}

/// `lastTag`: add a "last" tag to a response, so that the Emacs mode runs it
/// after the untagged ones.
pub fn last_tag(n: i64, r: Lisp<String>) -> Lisp<String> {
    Lisp::cons(
        Lisp::cons(Lisp::atom("last"), Lisp::atom(n.to_string())),
        r,
    )
}

/// `showNumIId`: an interaction point identifier as an elisp expression.
pub fn show_num_iid(ii: InteractionId) -> Lisp<String> {
    Lisp::atom(ii.0.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::base::{CompilerBackend, HighlightingMethod, ModuleToSource};
    use crate::interaction::highlighting::precise::HighlightingInfo;
    use crate::interaction::response::RemoveTokenBasedHighlighting;
    use agda_syntax::common::aspect::{Aspect, Aspects};
    use agda_utils::interner::intern;
    use agda_utils::range::{Range, Ranges};

    fn show(r: &Response) -> String {
        let mut no_temp = |_: &str| -> std::io::Result<String> {
            panic!("this response should not write a temporary file")
        };
        pretty_show(&lispify_response(r, &mut no_temp).unwrap())
    }

    #[test]
    fn the_status_line_lists_the_flags_that_are_on() {
        // The line almost every `test/interaction/*.out` file starts with.
        assert_eq!(
            show(&Response::Resp_Status(Status::default())),
            r#"(agda2-status-action "")"#
        );
        assert_eq!(
            show(&Response::Resp_Status(Status {
                show_implicit_arguments: true,
                show_irrelevant_arguments: false,
                checked: true,
            })),
            r#"(agda2-status-action "Checked,ShowImplicit")"#
        );
        assert_eq!(
            show(&Response::Resp_Status(Status {
                show_implicit_arguments: true,
                show_irrelevant_arguments: true,
                checked: false,
            })),
            r#"(agda2-status-action "ShowImplicit,ShowIrrelevant")"#
        );
    }

    #[test]
    fn the_goals_action_is_tagged_last_1() {
        // From `test/interaction/Long.out`.
        assert_eq!(
            show(&Response::Resp_InteractionPoints(
                (0..7).map(InteractionId).collect()
            )),
            "((last . 1) . (agda2-goals-action '(0 1 2 3 4 5 6)))"
        );
        assert_eq!(
            show(&Response::Resp_InteractionPoints(vec![])),
            "((last . 1) . (agda2-goals-action '()))"
        );
    }

    #[test]
    fn jump_to_error_is_tagged_last_3() {
        // From `test/interaction/Issue1244a.out`.
        assert_eq!(
            show(&Response::Resp_JumpToError("Issue1244a.agda".into(), 82)),
            r#"((last . 3) . (agda2-maybe-goto '("Issue1244a.agda" . 82)))"#
        );
    }

    #[test]
    fn a_give_action_carries_the_replacement_or_a_paren_flag() {
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(3),
                GiveResult::Give_String("f x".into())
            )),
            r#"(agda2-give-action 3 "f x")"#
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(3),
                GiveResult::Give_Paren
            )),
            "(agda2-give-action 3 'paren)"
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(3),
                GiveResult::Give_NoParen
            )),
            "(agda2-give-action 3 'no-paren)"
        );
    }

    #[test]
    fn make_case_picks_a_different_command_for_extended_lambdas() {
        assert_eq!(
            show(&Response::Resp_MakeCase(
                InteractionId(0),
                MakeCaseVariant::Function,
                vec!["f zero = ?".into(), "f (suc n) = ?".into()]
            )),
            r#"((last . 2) . (agda2-make-case-action '("f zero = ?" "f (suc n) = ?")))"#
        );
        assert_eq!(
            show(&Response::Resp_MakeCase(
                InteractionId(0),
                MakeCaseVariant::ExtendedLambda,
                vec![]
            )),
            "((last . 2) . (agda2-make-case-action-extendlam '()))"
        );
    }

    #[test]
    fn mimer_reports_either_a_solution_or_a_failure() {
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(2), Some("zero".into()))),
            r#"((last . 1) . (agda2-solve-action 2 "zero"))"#
        );
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(2), None)),
            r#"((last . 1) . (agda2-info-action "*Mimer*" "No solution found"))"#
        );
    }

    #[test]
    fn clearing_highlighting_mentions_the_kind_only_when_token_based() {
        assert_eq!(
            show(&Response::Resp_ClearHighlighting(
                TokenBased::NotOnlyTokenBased
            )),
            "(agda2-highlight-clear)"
        );
        assert_eq!(
            show(&Response::Resp_ClearHighlighting(TokenBased::TokenBased)),
            "(agda2-highlight-clear 't)"
        );
    }

    #[test]
    fn the_done_responses_are_bare_commands() {
        assert_eq!(show(&Response::Resp_DoneAborting), "(agda2-abort-done)");
        assert_eq!(show(&Response::Resp_DoneExiting), "(agda2-exit-done)");
        assert_eq!(
            show(&Response::Resp_ClearRunningInfo),
            r#"(agda2-info-action "*Type-checking*" "" nil)"#
        );
    }

    #[test]
    fn running_info_above_debug_level_one_goes_to_the_verbose_command() {
        assert_eq!(
            show(&Response::Resp_RunningInfo(1, "Checking M".into())),
            r#"(agda2-info-action "*Type-checking*" "Checking M" t)"#
        );
        assert_eq!(
            show(&Response::Resp_RunningInfo(2, "noise".into())),
            r#"(agda2-verbose "noise")"#
        );
    }

    #[test]
    fn indirect_highlighting_goes_through_the_temp_file_callback() {
        let info = HighlightingInfo::singleton(
            &Ranges::from_vec(vec![Range { from: 1, to: 4 }]).unwrap(),
            Aspects::of_aspect(Aspect::Keyword),
        );
        let r = Response::Resp_HighlightingInfo(
            info,
            RemoveTokenBasedHighlighting::KeepHighlighting,
            HighlightingMethod::Indirect,
            ModuleToSource::new(),
        );
        let mut written = None;
        let mut w = |s: &str| -> std::io::Result<String> {
            written = Some(s.to_string());
            Ok("/tmp/agda-hl".to_string())
        };
        let l = lispify_response(&r, &mut w).unwrap();
        assert_eq!(
            pretty_show(&l),
            r#"(agda2-highlight-load-and-delete-action "/tmp/agda-hl")"#
        );
        assert_eq!(written.unwrap(), "(nil (1 4 (keyword) t))");
    }

    #[test]
    fn the_version_banner_matches_the_golden_files() {
        // `test/interaction/Issue1244b.out`, modulo the harness's
        // substitution of the version number.
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Version(
                "2.9.0".into()
            ))),
            r#"(agda2-info-action "*Agda Version*" "Agda version 2.9.0" nil)"#
        );
    }

    #[test]
    fn intro_reports_a_missing_or_ambiguous_constructor() {
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Intro_NotFound)),
            r#"(agda2-info-action "*Intro*" "No introduction forms found." nil)"#
        );
        assert_eq!(
            show(&Response::Resp_DisplayInfo(
                DisplayInfo::Info_Intro_ConstructorUnknown(vec![
                    "zero".into(),
                    "suc".into()
                ])
            )),
            r#"(agda2-info-action "*Intro*" "Don't know which constructor to introduce of zero or suc" nil)"#
        );
        assert_eq!(
            show(&Response::Resp_DisplayInfo(
                DisplayInfo::Info_Intro_ConstructorUnknown(vec![
                    "a".into(),
                    "b".into(),
                    "c".into()
                ])
            )),
            r#"(agda2-info-action "*Intro*" "Don't know which constructor to introduce of a, b or c" nil)"#
        );
    }

    #[test]
    fn a_generic_error_is_shown_in_the_error_buffer() {
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Error(
                InfoError::Info_GenericError {
                    error: "F.agda:1.1-2: error: [NotInScope] Not in scope: b".into(),
                    warnings: vec![],
                }
            ))),
            r#"(agda2-info-action "*Error*" "F.agda:1.1-2: error: [NotInScope] Not in scope: b" nil)"#
        );
    }

    #[test]
    fn an_error_with_warnings_gets_a_warnings_delimiter() {
        let body = pretty_info_error(&InfoError::Info_GenericError {
            error: "boom".into(),
            warnings: vec!["careful".into()],
        });
        // `formatWarningsAndErrors empty ws [e]`: with both an error and a
        // warning present, *both* delimiters are emitted.
        assert_eq!(
            body,
            format!(
                "{}\nboom\n{}\ncareful",
                delimiter("Error"),
                delimiter("Warnings")
            )
        );
    }

    #[test]
    fn a_highlighting_failure_names_its_interaction_point() {
        assert_eq!(
            pretty_info_error(&InfoError::Info_HighlightingParseError(InteractionId(4))),
            "Highlighting failed to parse expression in ?4"
        );
        assert_eq!(
            pretty_info_error(&InfoError::Info_HighlightingScopeCheckError(
                InteractionId(4)
            )),
            "Highlighting failed to scope check expression in ?4"
        );
    }

    #[test]
    fn a_compilation_error_lists_the_blocking_warnings() {
        assert_eq!(
            pretty_info_error(&InfoError::Info_CompilationError(vec![
                "unsolved metas".into()
            ])),
            "You need to fix the following errors before you can compile the module:\n\nunsolved metas"
        );
    }

    #[test]
    fn a_successful_compilation_names_its_backend() {
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_CompilationOk(
                CompilerBackend::OtherBackend(intern("GHC")),
                vec![],
                vec![],
            ))),
            // The literal `\n` survives into the wire format; the upstream
            // test harness is what collapses `\n` and runs of spaces into one
            // space before diffing against the golden `.out` files.
            r#"(agda2-info-action "*Compilation result*" "The module was successfully compiled with backend GHC.\n" nil)"#
        );
    }

    #[test]
    fn the_title_of_an_empty_report_is_done() {
        assert_eq!(format_warnings_and_errors("", &[], &[]).0, " Done");
        assert_eq!(format_warnings_and_errors("?0 : A", &[], &[]).0, " Goals");
        assert_eq!(
            format_warnings_and_errors("?0 : A", &["w".into()], &["e".into()]).0,
            " Goals, Errors, Warnings"
        );
    }

    #[test]
    fn the_delimiter_pads_to_a_fixed_width() {
        let d = delimiter("Error");
        assert!(d.starts_with("———— Error "));
        assert_eq!(d.chars().count(), 4 + 1 + 5 + 1 + (54 - 5));
    }

    #[test]
    fn timing_information_is_reported_in_milliseconds() {
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Time(12))),
            r#"(agda2-info-action "*Time*" "Time: 12ms" nil)"#
        );
    }
}

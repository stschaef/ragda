//! Mirrors `Agda.Interaction.JSONTop`.
//!
//! The JSON frontend: one [`Response`] in, one JSON value out.  Same
//! responsibility as [`crate::interaction::emacs_top`], different wire
//! format.
//!
//! # Deviation from the Haskell original
//!
//! * As in [`crate::interaction::emacs_top`], the encoder is a pure function
//!   of the response plus an explicit temp-file callback, rather than a `TCM`
//!   action.
//! * Upstream's `EncodeTCM` instances for `OutputConstraint`, `OutputForm`,
//!   `Blocker`, `GoalDisplayInfo`, `GoalTypeAux`, `ResponseContextEntry`,
//!   `A.Expr`, `TCErr` and `TCWarning` are *not* ported: they all render
//!   internal syntax through `prettyTCM`.  The
//!   [`DisplayInfo`](crate::interaction::response::DisplayInfo) variants that
//!   would carry them do not exist in this port either, so there is nothing
//!   here that could encode them wrongly.

use crate::interaction::highlighting::json::{
    indirect_highlighting_value, jsonify_highlighting_info, JsonifiedHighlighting,
};
use crate::interaction::json::{kind, object, ToJson, Value};
use crate::interaction::response::{
    DisplayInfo, GiveResult, InfoError, MakeCaseVariant, Response, Status,
};
use agda_syntax::common::pretty::pretty_show;
use agda_syntax::common::InteractionId;

impl ToJson for Status {
    fn to_json(&self) -> Value {
        object(vec![
            (
                "showImplicitArguments",
                Value::Bool(self.show_implicit_arguments),
            ),
            (
                "showIrrelevantArguments",
                Value::Bool(self.show_irrelevant_arguments),
            ),
            ("checked", Value::Bool(self.checked)),
        ])
    }
}

impl ToJson for InteractionId {
    fn to_json(&self) -> Value {
        Value::Number(i64::from(self.0))
    }
}

impl ToJson for GiveResult {
    fn to_json(&self) -> Value {
        match self {
            GiveResult::Give_String(s) => object(vec![("str", Value::String(s.clone()))]),
            GiveResult::Give_Paren => object(vec![("paren", Value::Bool(true))]),
            GiveResult::Give_NoParen => object(vec![("paren", Value::Bool(false))]),
        }
    }
}

impl ToJson for MakeCaseVariant {
    fn to_json(&self) -> Value {
        Value::String(
            match self {
                MakeCaseVariant::Function => "Function",
                MakeCaseVariant::ExtendedLambda => "ExtendedLambda",
            }
            .to_string(),
        )
    }
}

/// `encodeTCM @TCWarning` / `@TCErr`: `{"message": "..."}`.
fn message(m: &str) -> Value {
    object(vec![("message", Value::String(m.to_string()))])
}

fn messages(ms: &[String]) -> Value {
    Value::Array(ms.iter().map(|m| message(m)).collect())
}

/// `encodeTCM @Info_Error`.
pub fn encode_info_error(e: &InfoError) -> Value {
    match e {
        InfoError::Info_GenericError { error, warnings } => kind(
            "Error",
            vec![("warnings", messages(warnings)), ("error", message(error))],
        ),
        // Upstream's catch-all: no warnings, and the message is
        // `showInfoError`, i.e. the Emacs rendering of the same error.
        other => kind(
            "Error",
            vec![
                ("warnings", Value::Array(vec![])),
                (
                    "error",
                    message(&crate::interaction::emacs_top::show_info_error(other)),
                ),
            ],
        ),
    }
}

/// `encodeTCM @DisplayInfo`, for the variants that exist in this port.
pub fn encode_display_info(info: &DisplayInfo) -> Value {
    match info {
        DisplayInfo::Info_CompilationOk(backend, warnings, errors) => kind(
            "CompilationOk",
            vec![
                ("backend", Value::String(pretty_show(backend))),
                ("warnings", messages(warnings)),
                ("errors", messages(errors)),
            ],
        ),
        // `kind "AllGoalsWarnings" ["visibleGoals", "invisibleGoals",
        // "warnings", "errors"]`.  Upstream's two goal lists are reified
        // `OutputConstraint`s; this port can only ever produce the empty one
        // (see `response::AllGoalsWarnings`), and the *shape* of the object is
        // what an editor keys on, so both fields are emitted.
        DisplayInfo::Info_AllGoalsWarnings(a) => kind(
            "AllGoalsWarnings",
            vec![
                (
                    "visibleGoals",
                    Value::Array(
                        a.goals().iter().map(|g| Value::String(g.clone())).collect(),
                    ),
                ),
                ("invisibleGoals", Value::Array(Vec::new())),
                ("warnings", messages(&a.warnings)),
                ("errors", messages(&a.errors)),
            ],
        ),
        DisplayInfo::Info_Time(ms) => kind(
            "Time",
            // `toJSON @CPUTime = encodePretty`, i.e. the `Pretty` rendering.
            vec![("time", Value::String(format!("{ms}ms")))],
        ),
        DisplayInfo::Info_Error(err) => encode_info_error(err),
        DisplayInfo::Info_Intro_NotFound => kind("IntroNotFound", vec![]),
        DisplayInfo::Info_Intro_ConstructorUnknown(cs) => kind(
            "IntroConstructorUnknown",
            vec![(
                "constructors",
                Value::Array(cs.iter().map(|c| Value::String(c.clone())).collect()),
            )],
        ),
        DisplayInfo::Info_Auto(s) => {
            kind("Auto", vec![("info", Value::String(s.clone()))])
        }
        DisplayInfo::Info_Version(v) => {
            kind("Version", vec![("version", Value::String(v.clone()))])
        }
    }
}

/// `encodeTCM @Response`.
///
/// `write_temp` is `Agda.Utils.IO.TempFile.writeToTempFile`; see
/// [`crate::interaction::emacs_top::WriteTempFile`].
pub fn encode_response(
    r: &Response,
    write_temp: crate::interaction::emacs_top::WriteTempFile<'_>,
) -> std::io::Result<Value> {
    Ok(match r {
        Response::Resp_HighlightingInfo(info, remove, method, mod_file) => {
            match jsonify_highlighting_info(info, *remove, *method, mod_file) {
                JsonifiedHighlighting::Direct(v) => v,
                JsonifiedHighlighting::Indirect { payload } => {
                    indirect_highlighting_value(&write_temp(&payload)?)
                }
            }
        }
        Response::Resp_DisplayInfo(info) => {
            kind("DisplayInfo", vec![("info", encode_display_info(info))])
        }
        Response::Resp_ClearHighlighting(t) => {
            kind("ClearHighlighting", vec![("tokenBased", t.to_json())])
        }
        Response::Resp_DoneAborting => kind("DoneAborting", vec![]),
        Response::Resp_DoneExiting => kind("DoneExiting", vec![]),
        Response::Resp_ClearRunningInfo => kind("ClearRunningInfo", vec![]),
        Response::Resp_RunningInfo(level, msg) => kind(
            "RunningInfo",
            vec![
                ("debugLevel", Value::Number(i64::from(*level))),
                ("message", Value::String(msg.clone())),
            ],
        ),
        Response::Resp_Status(s) => kind("Status", vec![("status", s.to_json())]),
        Response::Resp_JumpToError(path, pos) => kind(
            "JumpToError",
            vec![
                ("filepath", Value::String(path.clone())),
                ("position", Value::Number(i64::from(*pos))),
            ],
        ),
        Response::Resp_InteractionPoints(is) => kind(
            "InteractionPoints",
            vec![(
                "interactionPoints",
                Value::Array(is.iter().map(ToJson::to_json).collect()),
            )],
        ),
        Response::Resp_GiveAction(ii, res) => kind(
            "GiveAction",
            vec![
                ("interactionPoint", ii.to_json()),
                ("giveResult", res.to_json()),
            ],
        ),
        Response::Resp_MakeCase(ii, variant, clauses) => kind(
            "MakeCase",
            vec![
                ("interactionPoint", ii.to_json()),
                ("variant", variant.to_json()),
                (
                    "clauses",
                    Value::Array(
                        clauses.iter().map(|c| Value::String(c.clone())).collect(),
                    ),
                ),
            ],
        ),
        Response::Resp_SolveAll(solutions) => kind(
            "SolveAll",
            vec![(
                "solutions",
                Value::Array(
                    solutions
                        .iter()
                        .map(|(ii, e)| {
                            object(vec![
                                ("interactionPoint", ii.to_json()),
                                ("expression", Value::String(pretty_show(e))),
                            ])
                        })
                        .collect(),
                ),
            )],
        ),
        Response::Resp_Mimer(ii, sol) => kind(
            "Mimer",
            vec![
                ("interactionPoint", ii.to_json()),
                ("solution", sol.clone().to_json()),
            ],
        ),
    })
}

/// `jsonifyResponse`: the line the JSON frontend writes to stdout.
pub fn jsonify_response(
    r: &Response,
    write_temp: crate::interaction::emacs_top::WriteTempFile<'_>,
) -> std::io::Result<String> {
    Ok(encode_response(r, write_temp)?.encode())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::base::{CompilerBackend, HighlightingMethod, ModuleToSource};
    use crate::interaction::highlighting::precise::{HighlightingInfo, TokenBased};
    use crate::interaction::response::RemoveTokenBasedHighlighting;
    use agda_syntax::common::aspect::{Aspect, Aspects};
    use agda_utils::interner::intern;
    use agda_utils::range::{Range, Ranges};

    fn show(r: &Response) -> String {
        let mut no_temp = |_: &str| -> std::io::Result<String> {
            panic!("this response should not write a temporary file")
        };
        jsonify_response(r, &mut no_temp).unwrap()
    }

    #[test]
    fn status_carries_the_three_flags() {
        assert_eq!(
            show(&Response::Resp_Status(Status {
                show_implicit_arguments: true,
                show_irrelevant_arguments: false,
                checked: true,
            })),
            r#"{"kind":"Status","status":{"showImplicitArguments":true,"showIrrelevantArguments":false,"checked":true}}"#
        );
    }

    #[test]
    fn interaction_points_are_bare_numbers() {
        assert_eq!(
            show(&Response::Resp_InteractionPoints(vec![
                InteractionId(0),
                InteractionId(2)
            ])),
            r#"{"kind":"InteractionPoints","interactionPoints":[0,2]}"#
        );
    }

    #[test]
    fn a_give_action_distinguishes_its_three_results() {
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_String("f x".into())
            )),
            r#"{"kind":"GiveAction","interactionPoint":1,"giveResult":{"str":"f x"}}"#
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_Paren
            )),
            r#"{"kind":"GiveAction","interactionPoint":1,"giveResult":{"paren":true}}"#
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_NoParen
            )),
            r#"{"kind":"GiveAction","interactionPoint":1,"giveResult":{"paren":false}}"#
        );
    }

    #[test]
    fn make_case_names_its_variant() {
        assert_eq!(
            show(&Response::Resp_MakeCase(
                InteractionId(0),
                MakeCaseVariant::ExtendedLambda,
                vec!["x -> ?".into()]
            )),
            r#"{"kind":"MakeCase","interactionPoint":0,"variant":"ExtendedLambda","clauses":["x -> ?"]}"#
        );
    }

    #[test]
    fn mimer_reports_a_null_solution_when_it_found_none() {
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(3), None)),
            r#"{"kind":"Mimer","interactionPoint":3,"solution":null}"#
        );
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(3), Some("zero".into()))),
            r#"{"kind":"Mimer","interactionPoint":3,"solution":"zero"}"#
        );
    }

    #[test]
    fn the_nullary_responses_are_bare_kinds() {
        assert_eq!(show(&Response::Resp_DoneAborting), r#"{"kind":"DoneAborting"}"#);
        assert_eq!(show(&Response::Resp_DoneExiting), r#"{"kind":"DoneExiting"}"#);
        assert_eq!(
            show(&Response::Resp_ClearRunningInfo),
            r#"{"kind":"ClearRunningInfo"}"#
        );
    }

    #[test]
    fn jump_to_error_carries_a_path_and_an_offset() {
        assert_eq!(
            show(&Response::Resp_JumpToError("/tmp/F.agda".into(), 82)),
            r#"{"kind":"JumpToError","filepath":"/tmp/F.agda","position":82}"#
        );
    }

    #[test]
    fn clear_highlighting_names_the_kind() {
        assert_eq!(
            show(&Response::Resp_ClearHighlighting(TokenBased::TokenBased)),
            r#"{"kind":"ClearHighlighting","tokenBased":"TokenBased"}"#
        );
    }

    #[test]
    fn running_info_keeps_its_debug_level() {
        assert_eq!(
            show(&Response::Resp_RunningInfo(2, "noise".into())),
            r#"{"kind":"RunningInfo","debugLevel":2,"message":"noise"}"#
        );
    }

    #[test]
    fn display_info_is_wrapped_in_its_own_kind() {
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Version(
                "2.9.0".into()
            ))),
            r#"{"kind":"DisplayInfo","info":{"kind":"Version","version":"2.9.0"}}"#
        );
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Intro_NotFound)),
            r#"{"kind":"DisplayInfo","info":{"kind":"IntroNotFound"}}"#
        );
        assert_eq!(
            show(&Response::Resp_DisplayInfo(DisplayInfo::Info_Time(12))),
            r#"{"kind":"DisplayInfo","info":{"kind":"Time","time":"12ms"}}"#
        );
    }

    #[test]
    fn a_generic_error_keeps_its_warnings_separate() {
        assert_eq!(
            encode_info_error(&InfoError::Info_GenericError {
                error: "boom".into(),
                warnings: vec!["careful".into()],
            })
            .encode(),
            r#"{"kind":"Error","warnings":[{"message":"careful"}],"error":{"message":"boom"}}"#
        );
    }

    #[test]
    fn the_other_errors_reuse_the_emacs_rendering() {
        assert_eq!(
            encode_info_error(&InfoError::Info_HighlightingParseError(InteractionId(4)))
                .encode(),
            r#"{"kind":"Error","warnings":[],"error":{"message":"Highlighting failed to parse expression in ?4"}}"#
        );
    }

    #[test]
    fn compilation_success_names_its_backend() {
        assert_eq!(
            encode_display_info(&DisplayInfo::Info_CompilationOk(
                CompilerBackend::OtherBackend(intern("GHC")),
                vec![],
                vec![],
            ))
            .encode(),
            r#"{"kind":"CompilationOk","backend":"GHC","warnings":[],"errors":[]}"#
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
        let mut w = |_: &str| -> std::io::Result<String> { Ok("/tmp/hl".to_string()) };
        assert_eq!(
            jsonify_response(&r, &mut w).unwrap(),
            r#"{"kind":"HighlightingInfo","direct":false,"filepath":"/tmp/hl"}"#
        );
    }
}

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
    DisplayInfo, GiveResult, GoalDisplayInfo, InfoError, MakeCaseVariant, Response, Status,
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

/// `getInteractionRange`, as the JSON frontend supplies it for the
/// responses it is about to encode: upstream's `EncodeTCM InteractionId`
/// runs in `TCM` and looks the range up; this encoder is pure, so the
/// frontend installs the ranges ([`with_interaction_ranges`]).
pub type IpRanges = std::collections::HashMap<InteractionId, agda_syntax::position::Range>;

thread_local! {
    static IP_RANGES: std::cell::RefCell<IpRanges> = std::cell::RefCell::new(IpRanges::new());
    /// The first thing an encoding could not produce faithfully.
    static GAP: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Run `k` with `ips` as the interaction points' ranges.
pub fn with_interaction_ranges<R>(ips: IpRanges, k: impl FnOnce() -> R) -> R {
    let old = IP_RANGES.with(|c| std::mem::replace(&mut *c.borrow_mut(), ips));
    let r = k();
    IP_RANGES.with(|c| *c.borrow_mut() = old);
    r
}

fn gap(why: String) {
    GAP.with(|g| {
        g.borrow_mut().get_or_insert(why);
    });
}

/// The prefix of the `io::Error` [`encode_response`] returns for a
/// response it cannot encode faithfully.
pub const ENCODING_GAP: &str = "JSON encoding gap: ";

/// `instance ToJSON Range` (`JSONTop.hs:115`): the intervals, each
/// `{"start": p, "end": q}` with `p`, `q` the positions without a file.
fn range_json(r: &agda_syntax::position::Range) -> Value {
    let pos = |p: &agda_syntax::position::Position| {
        object(vec![
            ("pos", Value::Number(i64::from(p.pos))),
            ("line", Value::Number(i64::from(p.line))),
            ("col", Value::Number(i64::from(p.col))),
        ])
    };
    Value::Array(
        r.intervals()
            .iter()
            .map(|i| object(vec![("start", pos(&i.start)), ("end", pos(&i.end))]))
            .collect(),
    )
}

/// `encodeTCM ii` (`JSONTop.hs:133-139`): `{"id": i, "range": r}`.
fn ii_tcm(ii: &InteractionId) -> Value {
    match IP_RANGES.with(|c| c.borrow().get(ii).cloned()) {
        Some(r) => object(vec![("id", ii.to_json()), ("range", range_json(&r))]),
        None => {
            gap(format!("the range of interaction point ?{} is not known", ii.0));
            ii.to_json()
        }
    }
}

/// The interaction points `r` mentions, for [`with_interaction_ranges`].
pub fn mentioned_interaction_points(r: &Response) -> Vec<InteractionId> {
    match r {
        Response::Resp_InteractionPoints(is) => is.clone(),
        Response::Resp_GiveAction(ii, _)
        | Response::Resp_MakeCase(ii, _, _)
        | Response::Resp_Mimer(ii, _) => vec![*ii],
        Response::Resp_DisplayInfo(DisplayInfo::Info_Context(ii, _))
        | Response::Resp_DisplayInfo(DisplayInfo::Info_GoalSpecific(ii, _)) => vec![*ii],
        Response::Resp_DisplayInfo(DisplayInfo::Info_AllGoalsWarnings(a)) => match &a.json {
            Some(Ok(gs)) => gs.iter().map(|(ii, _)| *ii).collect(),
            _ => vec![],
        },
        _ => vec![],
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
        // "warnings", "errors"]`, each goal a reified `OutputConstraint`:
        // `OfType i a -> kind "OfType" ["constraintObj" #= encodeTCM i,
        // "type" #= encodeTCM a]` (`JSONTop.hs:198`).  Only visible
        // `OfType` goals are encoded ([`AllGoalsWarnings::json`]); anything
        // else is a gap.
        DisplayInfo::Info_AllGoalsWarnings(a) => kind(
            "AllGoalsWarnings",
            vec![
                (
                    "visibleGoals",
                    Value::Array(match (&a.json, a.goals().is_empty()) {
                        (_, true) => Vec::new(),
                        (Some(Ok(gs)), false) => gs
                            .iter()
                            .map(|(ii, ty)| {
                                kind(
                                    "OfType",
                                    vec![
                                        ("constraintObj", ii_tcm(ii)),
                                        ("type", Value::String(ty.clone())),
                                    ],
                                )
                            })
                            .collect(),
                        (Some(Err(why)), false) => {
                            gap(why.clone());
                            Vec::new()
                        }
                        (None, false) => {
                            gap("the goals were not reified for JSON".into());
                            Vec::new()
                        }
                    }),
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
        // Upstream encodes the context entries and the goal's reified
        // type as structured objects; this port has only their rendering, so
        // the object keeps upstream's kind and interaction point and carries
        // the text (as `AllGoalsWarnings`' goals do).
        DisplayInfo::Info_Constraints(doc) => {
            kind("Constraints", vec![("text", Value::String(doc.text.clone()))])
        }
        DisplayInfo::Info_ModuleContents(doc) => {
            kind("ModuleContents", vec![("text", Value::String(doc.clone()))])
        }
        // `kind "WhyInScope" [ "thing" @= prettyShow y, "filepath" @= toJSON
        // path, "message" #= explainWhyInScope why ]`.  The path is the
        // working directory, which this frontend does not keep.
        DisplayInfo::Info_WhyInScope(y, doc) => {
            gap("Info_WhyInScope's filepath is not kept".into());
            kind(
                "WhyInScope",
                vec![("thing", Value::String(y.clone())), ("message", Value::String(doc.text.clone()))],
            )
        }
        DisplayInfo::Info_InferredType(doc) => {
            kind("InferredType", vec![("text", Value::String(doc.text.clone()))])
        }
        DisplayInfo::Info_NormalForm(cmode, doc) => kind(
            "NormalForm",
            vec![
                ("computeMode", Value::String(format!("{cmode:?}"))),
                ("text", Value::String(doc.text.clone())),
            ],
        ),
        DisplayInfo::Info_Context(ii, doc) => kind(
            "Context",
            vec![
                ("interactionPoint", ii_tcm(ii)),
                ("text", Value::String(doc.text.clone())),
            ],
        ),
        DisplayInfo::Info_GoalSpecific(ii, g) => {
            let (k, doc) = match g {
                GoalDisplayInfo::Goal_GoalType(d) => ("GoalType", d),
                GoalDisplayInfo::Goal_CurrentGoal(d) => ("CurrentGoal", d),
                GoalDisplayInfo::Goal_InferredType(d) => ("InferredType", d),
                GoalDisplayInfo::Goal_NormalForm(d) => ("NormalForm", d),
                GoalDisplayInfo::Goal_HelperFunction(d) => {
                    return kind(
                        "GoalSpecific",
                        vec![
                            ("interactionPoint", ii_tcm(ii)),
                            (
                                "goalInfo",
                                kind("HelperFunction", vec![("signature", Value::String(d.clone()))]),
                            ),
                        ],
                    )
                }
            };
            kind(
                "GoalSpecific",
                vec![
                    ("interactionPoint", ii_tcm(ii)),
                    ("goalInfo", kind(k, vec![("text", Value::String(doc.text.clone()))])),
                ],
            )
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
    GAP.with(|g| *g.borrow_mut() = None);
    let v = encode_response_(r, write_temp)?;
    match GAP.with(|g| g.borrow_mut().take()) {
        Some(why) => Err(std::io::Error::other(format!("{ENCODING_GAP}{why}"))),
        None => Ok(v),
    }
}

fn encode_response_(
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
                ("message", Value::String(msg.text.clone())),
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
                Value::Array(is.iter().map(ii_tcm).collect()),
            )],
        ),
        Response::Resp_GiveAction(ii, res) => kind(
            "GiveAction",
            vec![
                ("interactionPoint", ii_tcm(ii)),
                ("giveResult", res.to_json()),
            ],
        ),
        Response::Resp_MakeCase(ii, variant, clauses) => kind(
            "MakeCase",
            vec![
                ("interactionPoint", ii_tcm(ii)),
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
                ("interactionPoint", ii_tcm(ii)),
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
        // `EncodeTCM InteractionId` looks the range up: every test point has
        // the empty one.
        let ips: IpRanges = (0..10).map(|i| (InteractionId(i), agda_syntax::position::Range::None)).collect();
        with_interaction_ranges(ips, || jsonify_response(r, &mut no_temp).unwrap())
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
    fn interaction_points_carry_their_ranges() {
        assert_eq!(
            show(&Response::Resp_InteractionPoints(vec![
                InteractionId(0),
                InteractionId(2)
            ])),
            r#"{"kind":"InteractionPoints","interactionPoints":[{"id":0,"range":[]},{"id":2,"range":[]}]}"#
        );
    }

    #[test]
    fn a_give_action_distinguishes_its_three_results() {
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_String("f x".into())
            )),
            r#"{"kind":"GiveAction","interactionPoint":{"id":1,"range":[]},"giveResult":{"str":"f x"}}"#
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_Paren
            )),
            r#"{"kind":"GiveAction","interactionPoint":{"id":1,"range":[]},"giveResult":{"paren":true}}"#
        );
        assert_eq!(
            show(&Response::Resp_GiveAction(
                InteractionId(1),
                GiveResult::Give_NoParen
            )),
            r#"{"kind":"GiveAction","interactionPoint":{"id":1,"range":[]},"giveResult":{"paren":false}}"#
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
            r#"{"kind":"MakeCase","interactionPoint":{"id":0,"range":[]},"variant":"ExtendedLambda","clauses":["x -> ?"]}"#
        );
    }

    #[test]
    fn mimer_reports_a_null_solution_when_it_found_none() {
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(3), None)),
            r#"{"kind":"Mimer","interactionPoint":{"id":3,"range":[]},"solution":null}"#
        );
        assert_eq!(
            show(&Response::Resp_Mimer(InteractionId(3), Some("zero".into()))),
            r#"{"kind":"Mimer","interactionPoint":{"id":3,"range":[]},"solution":"zero"}"#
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

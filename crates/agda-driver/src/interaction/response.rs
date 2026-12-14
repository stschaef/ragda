//! Mirrors `Agda.Interaction.Response` and `Agda.Interaction.Response.Base`.
//!
//! One [`Response`] is one thing Agda tells the editor.  Upstream the type is
//! parameterised over `tcErr`/`tcWarning` so that `Response.Base` can be
//! compiled before the type checker; the TCM-aware aliases in
//! `Agda.Interaction.Response` then instantiate it.  Here there is no type
//! checker yet at all, so the parameters are instantiated with *rendered
//! text* — see below.
//!
//! # Deviation from the Haskell original
//!
//! Two kinds of payload cannot be carried faithfully today, and they are
//! treated differently on purpose.
//!
//! **Already-rendered text.**  Wherever upstream carries a `TCErr`,
//! `TCWarning` or `DocTree` that the frontends immediately turn into a string
//! (via `prettyError`, `prettyTCWarnings'`, `treeToTextNoAnn`), this port
//! carries the `String`.  The encoders do exactly what upstream's do; only
//! the *producer* of the text is missing, and it is missing in a way the
//! caller cannot get wrong — you have to hand over a real message.  The
//! goal-related displays (the goal listing, `Info_Context`, the
//! `GoalDisplayInfo`s but the helper function, `Info_InferredType`,
//! `Info_NormalForm`) carry an
//! [`AnnText`](agda_syntax::common::pretty::AnnText) instead: the text with
//! its annotations (`treeToTextWithAnn`), which the Emacs encoder turns into
//! the info buffer's text properties unless `--color=never`.  The other
//! payloads — errors, warnings, module contents, constraints — are plain,
//! so their buffers carry no text properties where upstream's do; a
//! cosmetic loss, never a wrong answer.
//!
//! **Structured internal syntax.**  Wherever upstream carries reified
//! internal syntax — `OutputForm`/`OutputConstraint` (constraints, goals),
//! `A.Expr` (normal forms, inferred types), `I.Telescope`/`I.Type` (module
//! contents, search-about hits), `WhyInScopeData`, `ResponseContextEntry` —
//! the variant is **not ported at all**.  A placeholder would let a caller
//! emit a syntactically valid but *wrong* goal list, and a wrong goal list is
//! worse for the user than no goal list.  The parked variants are:
//! `Info_Constraints`, `Info_ModuleContents`,
//! `Info_SearchAbout`, `Info_WhyInScope`, `Info_NormalForm`,
//! `Info_InferredType`, `Info_Context` and `Info_GoalSpecific` (with its
//! whole `GoalDisplayInfo`/`GoalTypeAux`/`ResponseContextEntry` subtree).
//! `Info_AllGoalsWarnings` *is* ported, but only in the shape that carries no
//! reified syntax: see [`AllGoalsWarnings`], whose goal list is private and
//! whose one constructor is called `no_goals`.
//! [`crate::interaction::interaction_top`] reports the commands that would
//! need them as [`crate::interaction::interaction_top::Unimplemented`].

use crate::interaction::base::{
    CompilerBackend, HighlightingMethod, ModuleToSource,
};
use crate::interaction::highlighting::precise::{HighlightingInfo, TokenBased};
use agda_syntax::common::InteractionId;
use agda_syntax::concrete::Expr;

/// `Response_boot`: one message to the editor.
#[derive(Clone, Debug)]
#[allow(non_camel_case_types)]
pub enum Response {
    /// New highlighting information for the current file.
    Resp_HighlightingInfo(
        HighlightingInfo,
        RemoveTokenBasedHighlighting,
        HighlightingMethod,
        ModuleToSource,
    ),
    Resp_Status(Status),
    /// `Resp_JumpToError file position`.
    Resp_JumpToError(String, u32),
    Resp_InteractionPoints(Vec<InteractionId>),
    Resp_GiveAction(InteractionId, GiveResult),
    /// The printed clauses of a case split.
    Resp_MakeCase(InteractionId, MakeCaseVariant, Vec<String>),
    /// Solutions for one or more meta-variables.
    Resp_SolveAll(Vec<(InteractionId, Expr)>),
    Resp_Mimer(InteractionId, Option<String>),
    Resp_DisplayInfo(DisplayInfo),
    /// `Resp_RunningInfo debugLevel message`.
    ///
    /// Upstream the message is a `DocTree`; here its text with the regions
    /// that are known (`reportWarningsForModule`'s warning headers), as for
    /// the info buffers.
    Resp_RunningInfo(i32, agda_syntax::common::pretty::AnnText),
    Resp_ClearRunningInfo,
    /// Clear highlighting of the given kind.
    Resp_ClearHighlighting(TokenBased),
    /// Sent when an abort command has completed successfully.
    Resp_DoneAborting,
    /// Sent when an exit command is about to be completed.
    Resp_DoneExiting,
}

/// Should token-based highlighting be removed in conjunction with the
/// application of new highlighting (to reduce the risk of flicker)?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RemoveTokenBasedHighlighting {
    /// Yes, remove all token-based highlighting from the file.
    RemoveHighlighting,
    /// No.
    KeepHighlighting,
}

/// There are two kinds of "make case" command.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MakeCaseVariant {
    Function,
    ExtendedLambda,
}

/// `DisplayInfo_boot`: info to display at the end of an interactive command.
///
/// See the module docs for the nine parked variants.
#[derive(Clone, Debug)]
#[allow(non_camel_case_types)]
pub enum DisplayInfo {
    /// `Info_CompilationOk backend warnings errors`.
    ///
    /// The two lists are the rendered `tcWarnings`/`nonFatalErrors` of
    /// upstream's `WarningsAndNonFatalErrors`.
    Info_CompilationOk(CompilerBackend, Vec<String>, Vec<String>),
    /// `Info_AllGoalsWarnings ms ws`, restricted to the goal lists this port
    /// can *prove*.  See [`AllGoalsWarnings`].
    Info_AllGoalsWarnings(AllGoalsWarnings),
    /// The elapsed CPU time of a command, in milliseconds.
    ///
    /// Upstream's `CPUTime` is a `newtype` over `Integer` picoseconds with a
    /// `Pretty` instance that renders milliseconds; `agda_utils::time` is not
    /// wired into this crate, so the response carries the milliseconds the
    /// instance would have printed.
    Info_Time(i64),
    Info_Error(InfoError),
    Info_Intro_NotFound,
    Info_Intro_ConstructorUnknown(Vec<String>),
    /// Either an error or a success, depending on whether a
    /// [`Response::Resp_GiveAction`] accompanies it.  (Upstream TODO: split.)
    Info_Auto(String),
    /// `Info_Version`, carrying the version string.
    ///
    /// Upstream reads the global `versionWithCommitInfo`; the port passes it
    /// in, because this crate deliberately has no opinion about what version
    /// it claims to be (see `agda-cli`'s `print_version`).
    Info_Version(String),
    /// `Info_Context ii ctx`, with the context already printed
    /// (`prettyResponseContext ii False ctx`).
    Info_Context(InteractionId, agda_syntax::common::pretty::AnnText),
    /// `Info_GoalSpecific ii kind`.
    Info_GoalSpecific(InteractionId, GoalDisplayInfo),
    /// `Info_InferredType state Nothing expr`, printed (`prettyInferredType`).
    Info_InferredType(agda_syntax::common::pretty::AnnText),
    /// `Info_NormalForm state cmode Nothing expr`, printed
    /// (`prettyNormalForm`).
    Info_NormalForm(crate::interaction::base::ComputeMode, agda_syntax::common::pretty::AnnText),
    /// `Info_ModuleContents modules tel types`, printed (`EmacsTop.hs:211`).
    Info_ModuleContents(String),
    /// `Info_WhyInScope why`, printed (`explainWhyInScope`): the name asked
    /// about and the explanation.
    Info_WhyInScope(String, agda_syntax::common::pretty::AnnText),
    /// `Info_Constraints s`, printed (`EmacsTop.hs:180`, `vcat $ map
    /// prettyTCM s`).
    Info_Constraints(agda_syntax::common::pretty::AnnText),
}

/// `GoalDisplayInfo`, each with its document already printed: the printer
/// is the type checker's, and this crate does not depend on it.
#[derive(Clone, Debug)]
#[allow(non_camel_case_types)]
pub enum GoalDisplayInfo {
    /// `Goal_GoalType norm aux ctx boundary constraints`, rendered.
    Goal_GoalType(agda_syntax::common::pretty::AnnText),
    /// `Goal_CurrentGoal norm`: `prettyTypeOfMeta norm ii`.
    Goal_CurrentGoal(agda_syntax::common::pretty::AnnText),
    /// `Goal_InferredType expr`: `prettyATop expr`.
    Goal_InferredType(agda_syntax::common::pretty::AnnText),
    /// `Goal_NormalForm cmode expr`: `showComputed cmode expr`.
    Goal_NormalForm(agda_syntax::common::pretty::AnnText),
    /// `Goal_HelperFunction helperType`: `prettyATop helperType`.
    Goal_HelperFunction(String),
}

/// The payload of [`DisplayInfo::Info_AllGoalsWarnings`].
///
/// Upstream's is `(ims, hms)` — reified `OutputConstraint`s for the
/// interaction points and for the unsolved metas — plus a
/// `WarningsAndNonFatalErrors`.  The module docs explain why the reified
/// halves are not ported: a plausible-but-wrong goal list is worse than none.
///
/// # Why this type exists rather than a `Vec<String>` of goals
///
/// The whole point of the parked variants is that **no code in this crate can
/// build a goal list**.  A public `Vec<String>` field would hand that ability
/// to every caller.  So the goals field is private and there is exactly one
/// constructor, [`AllGoalsWarnings::no_goals`], whose name states the claim it
/// makes.  The day goals can be reified, a second constructor takes the
/// reified list — and every existing call site keeps meaning what it said.
///
/// The claim `no_goals` makes is *"the file provably has no interaction
/// points and no unsolved metas"*, not *"we did not look"*.  Its caller is
/// responsible for the proof; `agda-cli`'s `interaction::PipelineLoader`
/// discharges it by refusing to build one unless the source text contains no
/// `?` and no `{!`, which are the only two spellings of a hole in
/// `Agda.Syntax.Parser.Lexer` (`<0,code> "{!" { hole }` and
/// `<0,code> "?" { symbol SymQuestionMark }`).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct AllGoalsWarnings {
    /// `prettyGoals ms`, already rendered, one entry per line of the goal
    /// block.  Private: see the type docs.
    goals: Vec<agda_syntax::common::pretty::AnnText>,
    /// `prettyTCWarnings' (tcWarnings ws)`.
    pub warnings: Vec<String>,
    /// `prettyTCWarnings' (nonFatalErrors ws)`.
    pub errors: Vec<String>,
    /// For the JSON encoder, which encodes each goal as an object: the
    /// visible goals' ids and types, or why they cannot be given.  `None`
    /// when nobody asked (the Emacs frontend).
    pub json: Option<Result<Vec<(InteractionId, String)>, String>>,
}

impl AllGoalsWarnings {
    /// The answer for a module with **no** interaction points and no unsolved
    /// metas: upstream's `Info_AllGoalsWarnings ([], []) ws`.
    ///
    /// The caller asserts, and must be able to prove, that the module it
    /// loaded has none.  See the type docs.
    pub fn no_goals(warnings: Vec<String>, errors: Vec<String>) -> AllGoalsWarnings {
        AllGoalsWarnings {
            goals: Vec::new(),
            warnings,
            errors,
            json: None,
        }
    }

    /// The answer for a module **with** goals: upstream's
    /// `Info_AllGoalsWarnings (ims, hms) ws`, with `prettyGoals (ims, hms)`
    /// already rendered, one entry per goal.
    ///
    /// The second constructor the type docs anticipate.  Its only caller is
    /// [`crate::interaction::interaction_top::Session`]'s
    /// `LoadResult::Goals` arm, and that variant can only be built by a
    /// loader that reified the goals with `agda_tc::interaction::goals` out
    /// of a check whose certificate says every declaration was reached — so
    /// the list is complete as well as correctly printed.
    pub fn reified(goals: Vec<agda_syntax::common::pretty::AnnText>, warnings: Vec<String>, errors: Vec<String>) -> AllGoalsWarnings {
        AllGoalsWarnings {
            goals,
            warnings,
            errors,
            json: None,
        }
    }

    /// `prettyGoals ms`, as the encoders need it.
    pub fn goals(&self) -> &[agda_syntax::common::pretty::AnnText] {
        &self.goals
    }
}

/// `Info_Error_boot`: errors that go into [`DisplayInfo::Info_Error`].
#[derive(Clone, Debug)]
#[allow(non_camel_case_types)]
pub enum InfoError {
    /// `Info_GenericError err`, pre-rendered: the error message, and the
    /// warnings `getAllWarningsOfTCErr` found attached to it.
    Info_GenericError { error: String, warnings: Vec<String> },
    /// `Info_CompilationError warnings`, pre-rendered.
    Info_CompilationError(Vec<String>),
    Info_HighlightingParseError(InteractionId),
    Info_HighlightingScopeCheckError(InteractionId),
}

/// Status information.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Status {
    /// Are implicit arguments displayed?
    pub show_implicit_arguments: bool,
    /// Are irrelevant arguments displayed?
    pub show_irrelevant_arguments: bool,
    /// Has the module been successfully type checked?
    pub checked: bool,
}

/// The result of a "give".
///
/// From `agda2-mode.el`: for `Give_String s` the goal is replaced by `s`;
/// otherwise the text inside the goal is retained, parenthesised iff the
/// result is `Give_Paren`.
#[derive(Clone, PartialEq, Eq, Debug)]
#[allow(non_camel_case_types)]
pub enum GiveResult {
    Give_String(String),
    Give_Paren,
    Give_NoParen,
}

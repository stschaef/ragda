//! Mirrors `Agda.Interaction.Base`.
//!
//! The vocabulary of the interactive protocol: the [`Interaction`] command
//! type (`Cmd_load`, `Cmd_give`, ...), its [`IOTCM`] envelope, the small
//! modifier enumerations ([`Rewrite`], [`ComputeMode`], [`UseForce`],
//! [`Remove`], [`CompilerBackend`]) and — the part that does real work —
//! [`parse_iotcm`], the reader for the wire format that `agda --interaction`
//! consumes on stdin.
//!
//! The wire format is Haskell's `Read` syntax.  Upstream gets it for free from
//! `deriving Read` plus a handful of hand-written `Read` instances at the
//! bottom of `Agda.Interaction.Base`; here it is a hand-written recursive
//! descent parser that reproduces the same grammar.  Every line of every
//! `test/interaction/*.in` script ends up going through it, so it is worth
//! being exact about:
//!
//! * a constructor *with* arguments must be parenthesised when it appears as
//!   an argument of another constructor (derived `Read` parses arguments at
//!   precedence 11), but extra parentheses are always allowed;
//! * `InteractionId`, `Range`, `Interval`, `Position`, `AbsolutePath` and
//!   `RangeFile` have hand-written instances upstream that *ignore* the
//!   precedence, so `Cmd_give WithoutForce 0 noRange "x"` is legal with the
//!   `0` and the `noRange` unparenthesised;
//! * `CompilerBackend` reads *any* single token, so `Cmd_compile NoSuchBackend
//!   f []` parses and fails later, in the backend lookup, with a real error.
//!
//! # Deviation from the Haskell original
//!
//! * [`HighlightingLevel`] and [`HighlightingMethod`] belong to
//!   `Agda.TypeChecking.Monad.Base.Types`, i.e. `agda_tc::monad::base`, which
//!   does not have them yet.  They are two closed enumerations with no
//!   dependencies, and the `IOTCM` grammar cannot be written without them, so
//!   they are defined here for now.  When `agda-tc` grows them, delete these
//!   and re-export instead.  (Reported to the coordinator.)
//! * `CommandState.commandQueue` (a `TChan`/`TVar` pair) is not ported: the
//!   port has no concurrent abort yet.  See [`crate::interaction::agda_top`].
//! * Upstream's `parseIOTCM` returns `Maybe TopLevelModuleName -> IOTCM' Range`
//!   — a *function*, because the module name of the file the ranges point into
//!   is only known once the file has been loaded.  Here the parser returns a
//!   [`ParsedIotcm`], and [`ParsedIotcm::with_top_level_module_name`] is that
//!   function.  Same information, no closure.
//! * `OutputForm`/`OutputConstraint` (the constraint-display types at the
//!   bottom of `Base.hs`) are *not* ported: every one of their payloads is
//!   internal syntax (`Agda.Syntax.Internal`) rendered through `prettyTCM`,
//!   which is the type checker's job.  See the module docs of
//!   [`crate::interaction::response::base`] for how the display layer copes.

use agda_syntax::common::BackendName;
use agda_syntax::common::InteractionId;
use agda_syntax::common::pretty::{text, Doc, Pretty};
use agda_syntax::position::{Interval, Position, Range, RangeFile, SrcFile};
use agda_syntax::top_level_module_name::boot::TopLevelModuleName;
use agda_utils::file_name::AbsolutePath;
use agda_utils::interner::intern;

/* -------------------------------------------------------------------------- */
/* Highlighting level and method                                              */
/* -------------------------------------------------------------------------- */

/// `HighlightingLevel`, from `Agda.TypeChecking.Monad.Base.Types`.
///
/// How much highlighting information a command should produce.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum HighlightingLevel {
    #[default]
    None,
    NonInteractive,
    /// Both non-interactive highlighting and interactive highlighting of the
    /// expression that is currently being type-checked.
    Interactive,
}

/// `HighlightingMethod`: how highlighting is sent to the user interface.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum HighlightingMethod {
    /// Via stdout.
    #[default]
    Direct,
    /// Both via files and via stdout.
    Indirect,
}

/// `ModuleToSource`, from `Agda.TypeChecking.Monad.Base.Types`: where on disk
/// each top-level module was found.
///
/// The highlighting encoders need it to turn a [`DefinitionSite`]'s module
/// into a file path.
///
/// [`DefinitionSite`]: agda_syntax::common::aspect::DefinitionSite
///
/// # Deviation from the Haskell original
///
/// Upstream this is a `FileDictWithBuiltins` plus a `Map TopLevelModuleName
/// SourceFile`, i.e. the module map is indirected through a file-id table.
/// The port has no file-id table (`agda_utils::file_name::AbsolutePath` *is*
/// an interned id, see the deferral note in `agda-utils/src/lib.rs`), so the
/// indirection collapses to a single map.  It lives here rather than in
/// `agda-tc` for the same reason [`HighlightingLevel`] does: the protocol
/// layer cannot be written without it and `agda-tc` does not have it yet.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModuleToSource {
    map: std::collections::BTreeMap<TopLevelModuleName<()>, AbsolutePath>,
}

impl ModuleToSource {
    pub fn new() -> ModuleToSource {
        ModuleToSource::default()
    }

    pub fn insert(&mut self, module: TopLevelModuleName<()>, path: AbsolutePath) {
        self.map.insert(module, path);
    }

    /// `topLevelModuleFilePath`.
    ///
    /// Upstream this is `__IMPOSSIBLE__` on a missing module — a partial
    /// function guarded by a `HasCallStack`.  Here it is total: a missing
    /// module yields `None`, and the two callers
    /// ([`crate::interaction::highlighting::emacs`] and
    /// [`crate::interaction::highlighting::json`]) omit the definition site
    /// rather than crash a running editor session.  Omitting a
    /// go-to-definition target is a loss of convenience, never of soundness.
    pub fn top_level_module_file_path(
        &self,
        module: &TopLevelModuleName<()>,
    ) -> Option<AbsolutePath> {
        self.map.get(module).copied()
    }
}

/* -------------------------------------------------------------------------- */
/* Modifier enumerations                                                      */
/* -------------------------------------------------------------------------- */

/// `Rewrite`.  Ordered ascendingly by degree of normalisation.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub enum Rewrite {
    #[default]
    AsIs,
    Instantiated,
    HeadNormal,
    Simplified,
    Normalised,
}

impl Rewrite {
    /// The `Show` spelling, which the JSON frontend emits verbatim.
    pub fn as_str(self) -> &'static str {
        match self {
            Rewrite::AsIs => "AsIs",
            Rewrite::Instantiated => "Instantiated",
            Rewrite::HeadNormal => "HeadNormal",
            Rewrite::Simplified => "Simplified",
            Rewrite::Normalised => "Normalised",
        }
    }

    fn from_str(s: &str) -> Option<Rewrite> {
        Some(match s {
            "AsIs" => Rewrite::AsIs,
            "Instantiated" => Rewrite::Instantiated,
            "HeadNormal" => Rewrite::HeadNormal,
            "Simplified" => Rewrite::Simplified,
            "Normalised" => Rewrite::Normalised,
            _ => return None,
        })
    }
}

/// `ComputeMode`: the mode of computation and result display for
/// `Cmd_compute`/`Cmd_compute_toplevel`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum ComputeMode {
    /// Fully `normalise`.
    #[default]
    DefaultCompute,
    /// `reduce` to weak head normal form.
    HeadCompute,
    /// `normalise`, unfolding even `abstract` and `NON_TERMINATING`
    /// definitions.
    IgnoreAbstract,
    /// `normalise` to a string literal and wrap it in a `show`.
    UseShowInstance,
}

impl ComputeMode {
    pub fn as_str(self) -> &'static str {
        match self {
            ComputeMode::DefaultCompute => "DefaultCompute",
            ComputeMode::HeadCompute => "HeadCompute",
            ComputeMode::IgnoreAbstract => "IgnoreAbstract",
            ComputeMode::UseShowInstance => "UseShowInstance",
        }
    }

    fn from_str(s: &str) -> Option<ComputeMode> {
        Some(match s {
            "DefaultCompute" => ComputeMode::DefaultCompute,
            "HeadCompute" => ComputeMode::HeadCompute,
            "IgnoreAbstract" => ComputeMode::IgnoreAbstract,
            "UseShowInstance" => ComputeMode::UseShowInstance,
            _ => return None,
        })
    }
}

/// `UseForce`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum UseForce {
    /// Ignore additional checks, like termination and positivity.
    WithForce,
    /// Do not ignore any checks.
    #[default]
    WithoutForce,
}

/// `Remove`: should the (presumably temporary) file be removed after reading?
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Remove {
    Remove,
    #[default]
    Keep,
}

/// `CompilerBackend`: which backend a `Cmd_compile` should run.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[allow(non_camel_case_types)]
pub enum CompilerBackend {
    LaTeX,
    QuickLaTeX,
    OtherBackend(BackendName),
}

impl std::fmt::Display for CompilerBackend {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CompilerBackend::LaTeX => f.write_str("LaTeX"),
            CompilerBackend::QuickLaTeX => f.write_str("QuickLaTeX"),
            CompilerBackend::OtherBackend(s) => f.write_str(s.as_str()),
        }
    }
}

impl Pretty for CompilerBackend {
    fn pretty(&self) -> Doc {
        text(self.to_string())
    }
}

impl CompilerBackend {
    /// `getBackendName` from `Agda.Interaction.InteractionTop`: the name the
    /// backend is actually registered under.
    pub fn backend_name(self) -> BackendName {
        match self {
            CompilerBackend::LaTeX | CompilerBackend::QuickLaTeX => intern("LaTeX"),
            CompilerBackend::OtherBackend(b) if b.as_str() == "GHCNoMain" => {
                intern("GHC")
            }
            CompilerBackend::OtherBackend(b) => b,
        }
    }

    /// `instance Read CompilerBackend`: *any* token is a backend name.
    fn from_token(t: &str) -> CompilerBackend {
        match t {
            "LaTeX" => CompilerBackend::LaTeX,
            "QuickLaTeX" => CompilerBackend::QuickLaTeX,
            _ => CompilerBackend::OtherBackend(intern(t)),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The command type                                                           */
/* -------------------------------------------------------------------------- */

/// `Interaction' range`: one interactive command.
///
/// The variant names are Haskell's verbatim, so that the two trees diff.
#[derive(Clone, PartialEq, Eq, Debug)]
#[allow(non_camel_case_types)]
pub enum Interaction<R = Range> {
    /// `Cmd_load m argv` loads the module in file `m`, using `argv` as the
    /// command-line options.
    Cmd_load(String, Vec<String>),
    /// Show constraints on goals.
    Cmd_constraints(Rewrite),
    /// Show unsolved metas; if there are none but there are unsolved
    /// constraints, show those instead.
    Cmd_metas(Rewrite),
    /// Load a file and fail if there are any unsolved meta-variables.
    Cmd_load_no_metas(String),
    /// All top-level names in the given module with their types, in the
    /// top-level scope.
    Cmd_show_module_contents_toplevel(Rewrite, String),
    /// All top-level names in scope mentioning all the given identifiers.
    Cmd_search_about_toplevel(Rewrite, String),
    /// Solve all goals whose values are determined by the constraints.
    Cmd_solveAll(Rewrite),
    /// Solve the goal at point, if its value is determined by the constraints.
    Cmd_solveOne(Rewrite, InteractionId, R, String),
    /// Solve the goal at point by Mimer proof search.
    Cmd_autoOne(Rewrite, InteractionId, R, String),
    /// Solve all goals by Mimer proof search.
    Cmd_autoAll(Rewrite),
    /// Parse the given expression at the top level of the current module and
    /// infer its type.
    Cmd_infer_toplevel(Rewrite, String),
    /// Parse, type check and normalise the given expression at the top level.
    Cmd_compute_toplevel(ComputeMode, String),

    /// `Cmd_compile b m argv` compiles the module in file `m` with backend `b`.
    Cmd_compile(CompilerBackend, String, Vec<String>),
    /// Custom top-level command for backends.
    Cmd_backend_top(CompilerBackend, String),
    /// Custom hole-level command for backends.
    Cmd_backend_hole(InteractionId, R, String, CompilerBackend, String),

    /// Load syntax highlighting information for the module in the given file
    /// and ask the frontend to apply it.
    Cmd_load_highlighting_info(String),
    /// Compute token-based highlighting information for the file.  Works even
    /// if the module name does not match its location, or the file is not
    /// scope-correct.
    Cmd_tokenHighlighting(String, Remove),
    /// Compute highlighting for the expression just spliced into a hole.
    Cmd_highlight(InteractionId, R, String),

    /// Tell Agda whether to show implicit arguments.
    ShowImplicitArgs(bool),
    /// Toggle display of implicit arguments.
    ToggleImplicitArgs,
    /// Tell Agda whether to show irrelevant arguments.
    ShowIrrelevantArgs(bool),
    /// Toggle display of irrelevant arguments.
    ToggleIrrelevantArgs,

    // Goal commands.  If the range is `noRange`, the string comes from the
    // minibuffer rather than from the goal.
    Cmd_give(UseForce, InteractionId, R, String),
    Cmd_refine(InteractionId, R, String),
    Cmd_intro(bool, InteractionId, R, String),
    Cmd_refine_or_intro(bool, InteractionId, R, String),
    Cmd_context(Rewrite, InteractionId, R, String),
    Cmd_helper_function(Rewrite, InteractionId, R, String),
    Cmd_infer(Rewrite, InteractionId, R, String),
    Cmd_goal_type(Rewrite, InteractionId, R, String),
    /// Grab the goal's type, check the expression in the hole against it and
    /// return the elaborated term.
    Cmd_elaborate_give(Rewrite, InteractionId, R, String),
    /// Display the current goal and context.
    Cmd_goal_type_context(Rewrite, InteractionId, R, String),
    /// Display the current goal and context *and* infer the type of an
    /// expression.
    Cmd_goal_type_context_infer(Rewrite, InteractionId, R, String),
    /// Display the current goal and context *and* check an expression against
    /// the goal type.
    Cmd_goal_type_context_check(Rewrite, InteractionId, R, String),
    /// All top-level names in the given module, in the scope of the given goal.
    Cmd_show_module_contents(Rewrite, InteractionId, R, String),
    Cmd_make_case(InteractionId, R, String),
    Cmd_compute(ComputeMode, InteractionId, R, String),
    Cmd_why_in_scope(InteractionId, R, String),
    Cmd_why_in_scope_toplevel(String),
    /// Display the version of the running Agda.
    Cmd_show_version,
    /// Abort the current computation; does nothing if none is in progress.
    Cmd_abort,
    /// Exit the program.
    Cmd_exit,
}

impl<R> Interaction<R> {
    /// The Haskell constructor name, for diagnostics and for the structured
    /// "unimplemented" reply.
    pub fn constructor_name(&self) -> &'static str {
        use Interaction::*;
        match self {
            Cmd_load(..) => "Cmd_load",
            Cmd_constraints(..) => "Cmd_constraints",
            Cmd_metas(..) => "Cmd_metas",
            Cmd_load_no_metas(..) => "Cmd_load_no_metas",
            Cmd_show_module_contents_toplevel(..) => "Cmd_show_module_contents_toplevel",
            Cmd_search_about_toplevel(..) => "Cmd_search_about_toplevel",
            Cmd_solveAll(..) => "Cmd_solveAll",
            Cmd_solveOne(..) => "Cmd_solveOne",
            Cmd_autoOne(..) => "Cmd_autoOne",
            Cmd_autoAll(..) => "Cmd_autoAll",
            Cmd_infer_toplevel(..) => "Cmd_infer_toplevel",
            Cmd_compute_toplevel(..) => "Cmd_compute_toplevel",
            Cmd_compile(..) => "Cmd_compile",
            Cmd_backend_top(..) => "Cmd_backend_top",
            Cmd_backend_hole(..) => "Cmd_backend_hole",
            Cmd_load_highlighting_info(..) => "Cmd_load_highlighting_info",
            Cmd_tokenHighlighting(..) => "Cmd_tokenHighlighting",
            Cmd_highlight(..) => "Cmd_highlight",
            ShowImplicitArgs(..) => "ShowImplicitArgs",
            ToggleImplicitArgs => "ToggleImplicitArgs",
            ShowIrrelevantArgs(..) => "ShowIrrelevantArgs",
            ToggleIrrelevantArgs => "ToggleIrrelevantArgs",
            Cmd_give(..) => "Cmd_give",
            Cmd_refine(..) => "Cmd_refine",
            Cmd_intro(..) => "Cmd_intro",
            Cmd_refine_or_intro(..) => "Cmd_refine_or_intro",
            Cmd_context(..) => "Cmd_context",
            Cmd_helper_function(..) => "Cmd_helper_function",
            Cmd_infer(..) => "Cmd_infer",
            Cmd_goal_type(..) => "Cmd_goal_type",
            Cmd_elaborate_give(..) => "Cmd_elaborate_give",
            Cmd_goal_type_context(..) => "Cmd_goal_type_context",
            Cmd_goal_type_context_infer(..) => "Cmd_goal_type_context_infer",
            Cmd_goal_type_context_check(..) => "Cmd_goal_type_context_check",
            Cmd_show_module_contents(..) => "Cmd_show_module_contents",
            Cmd_make_case(..) => "Cmd_make_case",
            Cmd_compute(..) => "Cmd_compute",
            Cmd_why_in_scope(..) => "Cmd_why_in_scope",
            Cmd_why_in_scope_toplevel(..) => "Cmd_why_in_scope_toplevel",
            Cmd_show_version => "Cmd_show_version",
            Cmd_abort => "Cmd_abort",
            Cmd_exit => "Cmd_exit",
        }
    }

    /// The interaction point this command acts on, if any.
    pub fn interaction_id(&self) -> Option<InteractionId> {
        use Interaction::*;
        match self {
            Cmd_solveOne(_, ii, ..)
            | Cmd_autoOne(_, ii, ..)
            | Cmd_backend_hole(ii, ..)
            | Cmd_highlight(ii, ..)
            | Cmd_give(_, ii, ..)
            | Cmd_refine(ii, ..)
            | Cmd_intro(_, ii, ..)
            | Cmd_refine_or_intro(_, ii, ..)
            | Cmd_context(_, ii, ..)
            | Cmd_helper_function(_, ii, ..)
            | Cmd_infer(_, ii, ..)
            | Cmd_goal_type(_, ii, ..)
            | Cmd_elaborate_give(_, ii, ..)
            | Cmd_goal_type_context(_, ii, ..)
            | Cmd_goal_type_context_infer(_, ii, ..)
            | Cmd_goal_type_context_check(_, ii, ..)
            | Cmd_show_module_contents(_, ii, ..)
            | Cmd_make_case(ii, ..)
            | Cmd_compute(_, ii, ..)
            | Cmd_why_in_scope(ii, ..) => Some(*ii),
            _ => None,
        }
    }
}

/// `IOTCM' range`: a command plus the envelope that says which file it is
/// about and how much highlighting to produce.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct IOTCM<R = Range> {
    /// The current file.  If this does not match `CommandState::current_file`
    /// and the interaction is not "independent", the file is loaded first.
    pub current_file: String,
    pub highlighting_level: HighlightingLevel,
    pub highlighting_method: HighlightingMethod,
    pub interaction: Interaction<R>,
}

/// `Command' a`: what the command reader produced.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Command<A> {
    /// A command.
    Command(A),
    /// Stop processing commands.
    Done,
    /// An error message for a command that could not be parsed.
    Error(String),
}

/* -------------------------------------------------------------------------- */
/* Command state                                                              */
/* -------------------------------------------------------------------------- */

/// `CurrentFile`: information about the current main module.
#[derive(Clone, Debug)]
pub struct CurrentFile {
    /// The file currently loaded into interaction.
    pub path: AbsolutePath,
    /// The top-level module name of the currently loaded file.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's field is not optional: `cmd_load'` has `Imp.srcModuleName
    /// src` to hand, because it parsed the file itself.  Here the parse
    /// happens behind
    /// [`crate::interaction::interaction_top::FileLoader`], in a crate this
    /// one does not depend on, and that trait hands back a verdict rather
    /// than a `Source`.  `None` means "the loader did not report one"; it is
    /// not a claim that the file has no module name.  Nothing reads the field
    /// yet — the only consumers upstream are `lensModuleToSource` and
    /// `Cmd_load_highlighting_info`, both of which need interface files — so
    /// making it optional costs nothing today and keeps the loader honest
    /// about what it actually knows.
    pub module: Option<TopLevelModuleName<()>>,
    /// The arguments to Agda used for loading the file.
    pub args: Vec<String>,
    /// The modification time stamp of the file when it was loaded.
    pub stamp: Option<std::time::SystemTime>,
}

/// `CommandState`: the auxiliary state of an interactive session.
///
/// # Deviation from the Haskell original
///
/// `optionsOnReload` and `oldInteractionScopes` are kept (the first as
/// `CommandLineOptions`, which *is* ported, the second as a plain map keyed by
/// interaction id).  `commandQueue` is dropped: it is an STM channel plus an
/// abort flag, and the port drives commands synchronously — see
/// [`crate::interaction::agda_top::Repl`].
#[derive(Clone, Debug, Default)]
pub struct CommandState {
    /// The interaction points of the buffer, in the order in which they appear
    /// in the buffer.
    ///
    /// They are also recorded in the type-checking state, but when `give` or
    /// `refine` add new interaction points Agda does not update the ranges of
    /// later ones, so `(Range, InteractionId)` stops ordering them correctly;
    /// this list is what remembers the real order.
    pub interaction_points: Vec<InteractionId>,
    /// Is [`CommandState::interaction_points`] the *whole* list?
    ///
    /// # Not in the Haskell original, and why it is here
    ///
    /// Upstream has no such field, because there `theInteractionPoints` is
    /// filled from `getInteractionPoints` and is complete by construction.
    /// This crate does not have a type checker to ask, so an empty
    /// `interaction_points` means one of two opposite things: "this file
    /// provably has no holes" or "nothing looked".  Only the first licenses
    /// [`crate::interaction::interaction_top::Session`] to answer a goal
    /// command with `NoSuchInteractionPoint`, and only
    /// `LoadResult::Checked` — whose contract makes the loader prove it —
    /// sets this.
    ///
    /// The interaction points themselves *are* registered now
    /// (`ScopeM::register_interaction_point` allocates,
    /// `agda_tc::meta_vars::register_interaction_points` replays), which is
    /// why a file with a hole never certifies.  The field stays because the
    /// route from that store to this list does not exist: the loader hands
    /// back a verdict and no state, on purpose, so "complete" still has to be
    /// asserted by whoever fills the list rather than read off it.
    ///
    /// Keep the invariant when interaction points do land: set this wherever
    /// the list is filled from a complete source, and nowhere else.
    pub interaction_points_are_complete: bool,
    /// The file the state applies to.  Only set if the module was successfully
    /// type checked (possibly with warnings).
    pub current_file: Option<CurrentFile>,
    /// Are implicit arguments displayed?  (Upstream this lives in the pragma
    /// options; the interactive `ShowImplicitArgs`/`ToggleImplicitArgs`
    /// commands are the only writers, and [`crate::interaction::response`]'s
    /// `Status` the only reader, so the port keeps it here while the pragma
    /// option table is owned by another module.)
    pub show_implicit_arguments: bool,
    /// Are irrelevant arguments displayed?
    pub show_irrelevant_arguments: bool,
    /// Has the current module been successfully type checked?
    pub checked: bool,
}

impl CommandState {
    /// `initCommandState`.
    pub fn new() -> CommandState {
        CommandState::default()
    }
}

/* -------------------------------------------------------------------------- */
/* Reading                                                                    */
/* -------------------------------------------------------------------------- */

/// The result of [`parse_iotcm`]: an `IOTCM` whose ranges do not yet know the
/// top-level module name of the file they point into.
///
/// This is upstream's `type IOTCM = Maybe TopLevelModuleName -> IOTCM' Range`
/// with the closure spelled out.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ParsedIotcm(IOTCM<Range>);

impl ParsedIotcm {
    /// Fill in the top-level module name of every range that has a file.
    ///
    /// `parseIOTCM`'s `(fmap . fmap . fmap) (\rf -> mkRangeFile (rangeFilePath rf) top)`.
    pub fn with_top_level_module_name(
        mut self,
        top: Option<TopLevelModuleName<()>>,
    ) -> IOTCM<Range> {
        let Some(top) = top else {
            // `mkRangeFile path Nothing` is what the parser already built.
            return self.0;
        };
        map_ranges(&mut self.0.interaction, &mut |r: &mut Range| {
            let file = r.file();
            if file.is_none() {
                return;
            }
            let Some(rf) = file.get() else { return };
            let new = SrcFile::register(RangeFile {
                path: rf.path,
                name: Some(top.clone()),
            });
            *r = Range::from_intervals(new, r.intervals().to_vec());
        });
        self.0
    }

    /// The command with its ranges left as parsed (no module name attached).
    pub fn into_inner(self) -> IOTCM<Range> {
        self.0
    }

    /// The command, without consuming the wrapper.
    pub fn get(&self) -> &IOTCM<Range> {
        &self.0
    }
}

/// `Functor`/`Traversable` over the range parameter, for the one use the
/// Haskell makes of it.
fn map_ranges(i: &mut Interaction<Range>, f: &mut dyn FnMut(&mut Range)) {
    use Interaction::*;
    match i {
        Cmd_solveOne(_, _, r, _)
        | Cmd_autoOne(_, _, r, _)
        | Cmd_backend_hole(_, r, _, _, _)
        | Cmd_highlight(_, r, _)
        | Cmd_give(_, _, r, _)
        | Cmd_refine(_, r, _)
        | Cmd_intro(_, _, r, _)
        | Cmd_refine_or_intro(_, _, r, _)
        | Cmd_context(_, _, r, _)
        | Cmd_helper_function(_, _, r, _)
        | Cmd_infer(_, _, r, _)
        | Cmd_goal_type(_, _, r, _)
        | Cmd_elaborate_give(_, _, r, _)
        | Cmd_goal_type_context(_, _, r, _)
        | Cmd_goal_type_context_infer(_, _, r, _)
        | Cmd_goal_type_context_check(_, _, r, _)
        | Cmd_show_module_contents(_, _, r, _)
        | Cmd_make_case(_, r, _)
        | Cmd_compute(_, _, r, _)
        | Cmd_why_in_scope(_, r, _) => f(r),
        _ => {}
    }
}

/// `parseIOTCM`: read one command from a line of input.
///
/// The error strings are upstream's verbatim, because `test/interaction`
/// compares them: `"cannot read: " ++ s` for a parse failure and
/// `"not consumed: " ++ rest` for trailing junk.
pub fn parse_iotcm(s: &str) -> Result<ParsedIotcm, String> {
    let tokens = match lex(s) {
        Ok(ts) => ts,
        Err(()) => return Err(format!("cannot read: {s}")),
    };
    let mut p = Parser {
        toks: &tokens,
        pos: 0,
        src: s,
    };
    match p.iotcm() {
        Err(()) => Err(format!("cannot read: {s}")),
        Ok(x) => {
            if p.pos == p.toks.len() {
                Ok(ParsedIotcm(x))
            } else {
                Err(format!("not consumed: {}", &s[p.toks[p.pos].start..]))
            }
        }
    }
}

/* -- Lexer ----------------------------------------------------------------- */

#[derive(Clone, PartialEq, Eq, Debug)]
enum Tok {
    /// A Haskell identifier (`varid` or `conid`): letters, digits, `_`, `'`.
    Ident(String),
    /// A non-negative decimal literal.
    Int(u64),
    /// A string literal, already unescaped.
    Str(String),
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
}

#[derive(Clone, Debug)]
struct Token {
    tok: Tok,
    /// Byte offset of the token in the source line, for `not consumed: `.
    start: usize,
}

fn lex(s: &str) -> Result<Vec<Token>, ()> {
    let b: Vec<char> = s.chars().collect();
    // Byte offset of each char index, plus the end.
    let mut offsets = Vec::with_capacity(b.len() + 1);
    {
        let mut o = 0usize;
        for c in &b {
            offsets.push(o);
            o += c.len_utf8();
        }
        offsets.push(o);
    }
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < b.len() {
        let c = b[i];
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        let start = offsets[i];
        let tok = match c {
            '(' => {
                i += 1;
                Tok::LParen
            }
            ')' => {
                i += 1;
                Tok::RParen
            }
            '[' => {
                i += 1;
                Tok::LBracket
            }
            ']' => {
                i += 1;
                Tok::RBracket
            }
            ',' => {
                i += 1;
                Tok::Comma
            }
            '"' => {
                i += 1;
                let mut buf = String::new();
                loop {
                    if i >= b.len() {
                        return Err(());
                    }
                    match b[i] {
                        '"' => {
                            i += 1;
                            break;
                        }
                        '\\' => {
                            i += 1;
                            i = lex_escape(&b, i, &mut buf)?;
                        }
                        ch => {
                            buf.push(ch);
                            i += 1;
                        }
                    }
                }
                Tok::Str(buf)
            }
            c if c.is_ascii_digit() => {
                let mut n: u64 = 0;
                while i < b.len() && b[i].is_ascii_digit() {
                    n = n
                        .checked_mul(10)
                        .and_then(|n| n.checked_add(b[i] as u64 - '0' as u64))
                        .ok_or(())?;
                    i += 1;
                }
                Tok::Int(n)
            }
            c if c.is_alphabetic() || c == '_' => {
                let mut buf = String::new();
                while i < b.len()
                    && (b[i].is_alphanumeric() || b[i] == '_' || b[i] == '\'' || b[i] == '.')
                {
                    buf.push(b[i]);
                    i += 1;
                }
                Tok::Ident(buf)
            }
            _ => return Err(()),
        };
        out.push(Token { tok, start });
    }
    Ok(out)
}

/// A Haskell string-literal escape, after the backslash.  Returns the new
/// index.  Supports the escapes that can actually occur in a command line:
/// the single-character ones, `\&`, string gaps, decimal/hex/octal numeric
/// escapes and the ASCII control-code names.
fn lex_escape(b: &[char], mut i: usize, out: &mut String) -> Result<usize, ()> {
    if i >= b.len() {
        return Err(());
    }
    let c = b[i];
    // String gap: a backslash, whitespace, and a closing backslash.
    if c.is_whitespace() {
        while i < b.len() && b[i].is_whitespace() {
            i += 1;
        }
        if i < b.len() && b[i] == '\\' {
            return Ok(i + 1);
        }
        return Err(());
    }
    match c {
        'n' => out.push('\n'),
        't' => out.push('\t'),
        'r' => out.push('\r'),
        'f' => out.push('\u{c}'),
        'v' => out.push('\u{b}'),
        'a' => out.push('\u{7}'),
        'b' => out.push('\u{8}'),
        '\\' => out.push('\\'),
        '"' => out.push('"'),
        '\'' => out.push('\''),
        // `\&` is the empty escape, used to separate a numeric escape from a
        // following digit.
        '&' => {}
        'x' | 'X' => {
            let radix = 16;
            let mut n: u32 = 0;
            let mut j = i + 1;
            if j >= b.len() || !b[j].is_digit(radix) {
                return Err(());
            }
            while j < b.len() && b[j].is_digit(radix) {
                n = n.checked_mul(radix).and_then(|n| {
                    n.checked_add(b[j].to_digit(radix).unwrap())
                })
                .ok_or(())?;
                j += 1;
            }
            out.push(char::from_u32(n).ok_or(())?);
            return Ok(j);
        }
        'o' | 'O' => {
            let radix = 8;
            let mut n: u32 = 0;
            let mut j = i + 1;
            if j >= b.len() || !b[j].is_digit(radix) {
                return Err(());
            }
            while j < b.len() && b[j].is_digit(radix) {
                n = n.checked_mul(radix).and_then(|n| {
                    n.checked_add(b[j].to_digit(radix).unwrap())
                })
                .ok_or(())?;
                j += 1;
            }
            out.push(char::from_u32(n).ok_or(())?);
            return Ok(j);
        }
        c if c.is_ascii_digit() => {
            let mut n: u32 = 0;
            let mut j = i;
            while j < b.len() && b[j].is_ascii_digit() {
                n = n
                    .checked_mul(10)
                    .and_then(|n| n.checked_add(b[j] as u32 - '0' as u32))
                    .ok_or(())?;
                j += 1;
            }
            out.push(char::from_u32(n).ok_or(())?);
            return Ok(j);
        }
        _ => {
            // ASCII control-code names, longest match first.
            for (name, code) in ASCII_ESCAPES {
                if b[i..].starts_with(&name.chars().collect::<Vec<_>>()[..]) {
                    out.push(char::from_u32(*code).ok_or(())?);
                    return Ok(i + name.chars().count());
                }
            }
            return Err(());
        }
    }
    Ok(i + 1)
}

/// Haskell's `asciiTab` names, ordered so that a prefix never shadows a longer
/// name (`SO` before `SOH`, so `SOH` must come first).
const ASCII_ESCAPES: &[(&str, u32)] = &[
    ("NUL", 0),
    ("SOH", 1),
    ("STX", 2),
    ("ETX", 3),
    ("EOT", 4),
    ("ENQ", 5),
    ("ACK", 6),
    ("BEL", 7),
    ("BS", 8),
    ("HT", 9),
    ("LF", 10),
    ("VT", 11),
    ("FF", 12),
    ("CR", 13),
    ("SOH", 1),
    ("SI", 15),
    ("SO", 14),
    ("DLE", 16),
    ("DC1", 17),
    ("DC2", 18),
    ("DC3", 19),
    ("DC4", 20),
    ("NAK", 21),
    ("SYN", 22),
    ("ETB", 23),
    ("CAN", 24),
    ("EM", 25),
    ("SUB", 26),
    ("ESC", 27),
    ("FS", 28),
    ("GS", 29),
    ("RS", 30),
    ("US", 31),
    ("SP", 32),
    ("DEL", 127),
];

/* -- Parser ---------------------------------------------------------------- */

struct Parser<'a> {
    toks: &'a [Token],
    pos: usize,
    #[allow(dead_code)]
    src: &'a str,
}

type Res<T> = Result<T, ()>;

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|t| &t.tok)
    }

    fn bump(&mut self) {
        self.pos += 1;
    }

    fn eat(&mut self, t: &Tok) -> bool {
        if self.peek() == Some(t) {
            self.bump();
            true
        } else {
            false
        }
    }

    fn expect(&mut self, t: &Tok) -> Res<()> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(())
        }
    }

    fn ident(&mut self) -> Res<String> {
        match self.peek() {
            Some(Tok::Ident(s)) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            _ => Err(()),
        }
    }

    fn eat_ident(&mut self, name: &str) -> bool {
        if let Some(Tok::Ident(s)) = self.peek() {
            if s == name {
                self.bump();
                return true;
            }
        }
        false
    }

    fn string(&mut self) -> Res<String> {
        match self.peek() {
            Some(Tok::Str(s)) => {
                let s = s.clone();
                self.bump();
                Ok(s)
            }
            _ => Err(()),
        }
    }

    fn int(&mut self) -> Res<u64> {
        match self.peek() {
            Some(Tok::Int(n)) => {
                let n = *n;
                self.bump();
                Ok(n)
            }
            _ => Err(()),
        }
    }

    /// Try `f`; on failure rewind.  `mplus` on the `Parse` monad.
    fn try_<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        let save = self.pos;
        match f(self) {
            Ok(x) => Ok(x),
            Err(()) => {
                self.pos = save;
                Err(())
            }
        }
    }

    /// `parens'`: one *optional* pair of parentheses, as in the hand-written
    /// `Parse` instances.  Not recursive, exactly like upstream.
    fn parens1<T>(&mut self, f: impl Fn(&mut Self) -> Res<T>) -> Res<T> {
        if let Ok(x) = self.try_(|p| {
            p.expect(&Tok::LParen)?;
            let x = f(p)?;
            p.expect(&Tok::RParen)?;
            Ok(x)
        }) {
            return Ok(x);
        }
        f(self)
    }

    /// `readPrec`'s `parens`: any number of optional parentheses, as in the
    /// `deriving Read` instances.
    fn parens_many<T>(&mut self, f: &dyn Fn(&mut Self) -> Res<T>) -> Res<T> {
        if let Ok(x) = self.try_(|p| {
            p.expect(&Tok::LParen)?;
            let x = p.parens_many(f)?;
            p.expect(&Tok::RParen)?;
            Ok(x)
        }) {
            return Ok(x);
        }
        f(self)
    }

    /* -- the grammar proper -- */

    fn iotcm(&mut self) -> Res<IOTCM<Range>> {
        self.parens_many(&|p| {
            if !p.eat_ident("IOTCM") {
                return Err(());
            }
            let current_file = p.string()?;
            let highlighting_level = p.highlighting_level()?;
            let highlighting_method = p.highlighting_method()?;
            let interaction = p.interaction(11)?;
            Ok(IOTCM {
                current_file,
                highlighting_level,
                highlighting_method,
                interaction,
            })
        })
    }

    fn highlighting_level(&mut self) -> Res<HighlightingLevel> {
        self.parens_many(&|p| match p.ident()?.as_str() {
            "None" => Ok(HighlightingLevel::None),
            "NonInteractive" => Ok(HighlightingLevel::NonInteractive),
            "Interactive" => Ok(HighlightingLevel::Interactive),
            _ => Err(()),
        })
    }

    fn highlighting_method(&mut self) -> Res<HighlightingMethod> {
        self.parens_many(&|p| match p.ident()?.as_str() {
            "Direct" => Ok(HighlightingMethod::Direct),
            "Indirect" => Ok(HighlightingMethod::Indirect),
            _ => Err(()),
        })
    }

    fn bool(&mut self) -> Res<bool> {
        self.parens_many(&|p| match p.ident()?.as_str() {
            "True" => Ok(true),
            "False" => Ok(false),
            _ => Err(()),
        })
    }

    fn rewrite(&mut self) -> Res<Rewrite> {
        self.parens_many(&|p| Rewrite::from_str(&p.ident()?).ok_or(()))
    }

    fn compute_mode(&mut self) -> Res<ComputeMode> {
        self.parens_many(&|p| ComputeMode::from_str(&p.ident()?).ok_or(()))
    }

    fn use_force(&mut self) -> Res<UseForce> {
        self.parens_many(&|p| match p.ident()?.as_str() {
            "WithForce" => Ok(UseForce::WithForce),
            "WithoutForce" => Ok(UseForce::WithoutForce),
            _ => Err(()),
        })
    }

    fn remove(&mut self) -> Res<Remove> {
        self.parens_many(&|p| match p.ident()?.as_str() {
            "Remove" => Ok(Remove::Remove),
            "Keep" => Ok(Remove::Keep),
            _ => Err(()),
        })
    }

    /// `instance Read CompilerBackend`: reads a single token, whatever it is.
    fn backend(&mut self) -> Res<CompilerBackend> {
        self.parens_many(&|p| Ok(CompilerBackend::from_token(&p.ident()?)))
    }

    fn string_list(&mut self) -> Res<Vec<String>> {
        self.parens_many(&|p| {
            p.expect(&Tok::LBracket)?;
            let mut out = Vec::new();
            if p.eat(&Tok::RBracket) {
                return Ok(out);
            }
            loop {
                out.push(p.parens_many(&|p| p.string())?);
                if p.eat(&Tok::Comma) {
                    continue;
                }
                p.expect(&Tok::RBracket)?;
                return Ok(out);
            }
        })
    }

    /// `instance Read InteractionId`.  The hand-written instance ignores the
    /// precedence and allows one optional pair of parentheses.
    fn interaction_id(&mut self) -> Res<InteractionId> {
        self.parens1(|p| Ok(InteractionId(i32::try_from(p.int()?).map_err(|_| ())?)))
    }

    /// `instance Read (Position' a)`: `Pn <file> <pos> <line> <col>`.
    fn position(&mut self) -> Res<Position> {
        self.parens1(|p| {
            if !p.eat_ident("Pn") {
                return Err(());
            }
            p.unit()?;
            let pos = p.int()? as u32;
            let line = p.int()? as u32;
            let col = p.int()? as u32;
            Ok(Position { pos, line, col })
        })
    }

    /// `Read ()`: the unit file component of an `IntervalWithoutFile`.
    fn unit(&mut self) -> Res<()> {
        // `()` lexes as `LParen RParen`.
        self.expect(&Tok::LParen)?;
        self.expect(&Tok::RParen)
    }

    /// `instance Read (Interval' a)`: `Interval <file> <from> <to>`.
    fn interval(&mut self) -> Res<Interval> {
        self.parens1(|p| {
            if !p.eat_ident("Interval") {
                return Err(());
            }
            p.unit()?;
            let start = p.position()?;
            let end = p.position()?;
            Ok(Interval { start, end })
        })
    }

    fn interval_list(&mut self) -> Res<Vec<Interval>> {
        self.expect(&Tok::LBracket)?;
        let mut out = Vec::new();
        if self.eat(&Tok::RBracket) {
            return Ok(out);
        }
        loop {
            out.push(self.interval()?);
            if self.eat(&Tok::Comma) {
                continue;
            }
            self.expect(&Tok::RBracket)?;
            return Ok(out);
        }
    }

    /// `instance Read AbsolutePath`: `mkAbsolute "<path>"`.
    fn absolute_path(&mut self) -> Res<AbsolutePath> {
        self.parens1(|p| {
            if !p.eat_ident("mkAbsolute") {
                return Err(());
            }
            Ok(AbsolutePath::from_absolute(p.string()?))
        })
    }

    /// `instance Read RangeFile`, which fills in the module name with
    /// `Nothing`; `ParsedIotcm::with_top_level_module_name` overwrites it.
    fn src_file(&mut self) -> Res<SrcFile> {
        self.parens1(|p| {
            if p.eat_ident("Nothing") {
                return Ok(SrcFile::NONE);
            }
            if !p.eat_ident("Just") {
                return Err(());
            }
            // `Just` reads its argument at precedence 11, so the `mkAbsolute`
            // application must be parenthesised.
            p.expect(&Tok::LParen)?;
            let path = p.absolute_path()?;
            p.expect(&Tok::RParen)?;
            Ok(SrcFile::register(RangeFile { path, name: None }))
        })
    }

    /// `instance Read (Range' a)`: `noRange` or
    /// `intervalsToRange <file> <intervals>`.
    fn range(&mut self) -> Res<Range> {
        self.parens1(|p| {
            if p.eat_ident("noRange") {
                return Ok(Range::None);
            }
            if !p.eat_ident("intervalsToRange") {
                return Err(());
            }
            let file = p.src_file()?;
            let intervals = p.interval_list()?;
            Ok(Range::from_intervals(file, intervals))
        })
    }

    /// The derived `Read` for `Interaction' range`.
    ///
    /// `prec` is the precedence the term is read at; a constructor *with*
    /// arguments needs parentheses at precedence 11 or above.
    fn interaction(&mut self, prec: u32) -> Res<Interaction<Range>> {
        if self.peek() == Some(&Tok::LParen) {
            return self.try_(|p| {
                p.expect(&Tok::LParen)?;
                let x = p.interaction(0)?;
                p.expect(&Tok::RParen)?;
                Ok(x)
            });
        }
        use Interaction::*;
        let name = self.ident()?;
        let applied = |p: &mut Self| -> Res<()> {
            if prec >= 11 {
                Err(())
            } else {
                let _ = p;
                Ok(())
            }
        };
        // Nullary constructors first; they are legal at any precedence.
        match name.as_str() {
            "ToggleImplicitArgs" => return Ok(ToggleImplicitArgs),
            "ToggleIrrelevantArgs" => return Ok(ToggleIrrelevantArgs),
            "Cmd_show_version" => return Ok(Cmd_show_version),
            "Cmd_abort" => return Ok(Cmd_abort),
            "Cmd_exit" => return Ok(Cmd_exit),
            _ => {}
        }
        applied(self)?;
        // The goal-command shape `<Rewrite> <ii> <range> <string>` occurs
        // twelve times, so it gets a helper.
        macro_rules! goal {
            ($ctor:expr) => {{
                let norm = self.rewrite()?;
                let ii = self.interaction_id()?;
                let r = self.range()?;
                let s = self.str_arg()?;
                Ok($ctor(norm, ii, r, s))
            }};
        }
        match name.as_str() {
            "Cmd_load" => Ok(Cmd_load(self.str_arg()?, self.string_list()?)),
            "Cmd_constraints" => Ok(Cmd_constraints(self.rewrite()?)),
            "Cmd_metas" => Ok(Cmd_metas(self.rewrite()?)),
            "Cmd_load_no_metas" => Ok(Cmd_load_no_metas(self.str_arg()?)),
            "Cmd_show_module_contents_toplevel" => Ok(Cmd_show_module_contents_toplevel(
                self.rewrite()?,
                self.str_arg()?,
            )),
            "Cmd_search_about_toplevel" => {
                Ok(Cmd_search_about_toplevel(self.rewrite()?, self.str_arg()?))
            }
            "Cmd_solveAll" => Ok(Cmd_solveAll(self.rewrite()?)),
            "Cmd_solveOne" => goal!(Cmd_solveOne),
            "Cmd_autoOne" => goal!(Cmd_autoOne),
            "Cmd_autoAll" => Ok(Cmd_autoAll(self.rewrite()?)),
            "Cmd_infer_toplevel" => Ok(Cmd_infer_toplevel(self.rewrite()?, self.str_arg()?)),
            "Cmd_compute_toplevel" => {
                Ok(Cmd_compute_toplevel(self.compute_mode()?, self.str_arg()?))
            }
            "Cmd_compile" => Ok(Cmd_compile(
                self.backend()?,
                self.str_arg()?,
                self.string_list()?,
            )),
            "Cmd_backend_top" => Ok(Cmd_backend_top(self.backend()?, self.str_arg()?)),
            "Cmd_backend_hole" => Ok(Cmd_backend_hole(
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
                self.backend()?,
                self.str_arg()?,
            )),
            "Cmd_load_highlighting_info" => Ok(Cmd_load_highlighting_info(self.str_arg()?)),
            "Cmd_tokenHighlighting" => {
                Ok(Cmd_tokenHighlighting(self.str_arg()?, self.remove()?))
            }
            "Cmd_highlight" => Ok(Cmd_highlight(
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "ShowImplicitArgs" => Ok(ShowImplicitArgs(self.bool()?)),
            "ShowIrrelevantArgs" => Ok(ShowIrrelevantArgs(self.bool()?)),
            "Cmd_give" => Ok(Cmd_give(
                self.use_force()?,
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_refine" => Ok(Cmd_refine(
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_intro" => Ok(Cmd_intro(
                self.bool()?,
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_refine_or_intro" => Ok(Cmd_refine_or_intro(
                self.bool()?,
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_context" => goal!(Cmd_context),
            "Cmd_helper_function" => goal!(Cmd_helper_function),
            "Cmd_infer" => goal!(Cmd_infer),
            "Cmd_goal_type" => goal!(Cmd_goal_type),
            "Cmd_elaborate_give" => goal!(Cmd_elaborate_give),
            "Cmd_goal_type_context" => goal!(Cmd_goal_type_context),
            "Cmd_goal_type_context_infer" => goal!(Cmd_goal_type_context_infer),
            "Cmd_goal_type_context_check" => goal!(Cmd_goal_type_context_check),
            "Cmd_show_module_contents" => goal!(Cmd_show_module_contents),
            "Cmd_make_case" => Ok(Cmd_make_case(
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_compute" => Ok(Cmd_compute(
                self.compute_mode()?,
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_why_in_scope" => Ok(Cmd_why_in_scope(
                self.interaction_id()?,
                self.range()?,
                self.str_arg()?,
            )),
            "Cmd_why_in_scope_toplevel" => Ok(Cmd_why_in_scope_toplevel(self.str_arg()?)),
            _ => Err(()),
        }
    }

    /// A `String`/`FilePath` argument, which derived `Read` allows to be
    /// wrapped in parentheses.
    fn str_arg(&mut self) -> Res<String> {
        self.parens_many(&|p| p.string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(s: &str) -> IOTCM<Range> {
        parse_iotcm(s)
            .unwrap_or_else(|e| panic!("{e}"))
            .into_inner()
    }

    #[test]
    fn the_commonest_command_in_the_corpus_is_cmd_load() {
        let c = parse(r#"IOTCM "/tmp/Test.agda" None Indirect (Cmd_load "/tmp/Test.agda" [])"#);
        assert_eq!(c.current_file, "/tmp/Test.agda");
        assert_eq!(c.highlighting_level, HighlightingLevel::None);
        assert_eq!(c.highlighting_method, HighlightingMethod::Indirect);
        assert_eq!(
            c.interaction,
            Interaction::Cmd_load("/tmp/Test.agda".into(), vec![])
        );
    }

    #[test]
    fn cmd_load_takes_a_list_of_command_line_options() {
        let c = parse(
            r#"IOTCM "F.agda" None Indirect (Cmd_load "F.agda" ["--no-termination-check", "-v0"])"#,
        );
        assert_eq!(
            c.interaction,
            Interaction::Cmd_load(
                "F.agda".into(),
                vec!["--no-termination-check".into(), "-v0".into()]
            )
        );
    }

    #[test]
    fn nullary_commands_need_no_parentheses() {
        assert_eq!(
            parse(r#"IOTCM "F.agda" None Indirect Cmd_show_version"#).interaction,
            Interaction::Cmd_show_version
        );
        assert_eq!(
            parse(r#"IOTCM "F.agda" None Indirect ToggleImplicitArgs"#).interaction,
            Interaction::ToggleImplicitArgs
        );
    }

    #[test]
    fn an_applied_command_without_parentheses_is_rejected() {
        // `deriving Read` parses constructor arguments at precedence 11.
        assert!(parse_iotcm(r#"IOTCM "F.agda" None Indirect Cmd_load "F.agda" []"#).is_err());
    }

    #[test]
    fn goal_commands_take_an_id_a_range_and_a_string() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_make_case 3 noRange "x")"#);
        assert_eq!(
            c.interaction,
            Interaction::Cmd_make_case(InteractionId(3), Range::None, "x".into())
        );
    }

    #[test]
    fn give_carries_a_use_force_flag() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_give WithoutForce 0 noRange "f x")"#);
        assert_eq!(
            c.interaction,
            Interaction::Cmd_give(
                UseForce::WithoutForce,
                InteractionId(0),
                Range::None,
                "f x".into()
            )
        );
    }

    #[test]
    fn a_literal_range_parses_into_intervals() {
        let c = parse(
            r#"IOTCM "F.agda" None Indirect (Cmd_give WithoutForce 0 (intervalsToRange Nothing [Interval () (Pn () 20 2 7) (Pn () 27 2 14)]) "x")"#,
        );
        let Interaction::Cmd_give(_, _, r, _) = c.interaction else {
            panic!("wrong command")
        };
        assert!(r.file().is_none());
        assert_eq!(
            r.intervals(),
            [Interval {
                start: Position::new(20, 2, 7),
                end: Position::new(27, 2, 14),
            }]
        );
    }

    #[test]
    fn a_range_can_name_its_file() {
        let c = parse(
            r#"IOTCM "F.agda" None Indirect (Cmd_give WithoutForce 1 (intervalsToRange (Just (mkAbsolute "/tmp/F.agda")) [Interval () (Pn () 346 15 17) (Pn () 351 15 22)]) "? -> ?")"#,
        );
        let Interaction::Cmd_give(_, _, r, _) = c.interaction else {
            panic!("wrong command")
        };
        assert!(r.file().is_some());
        assert_eq!(r.file().path().unwrap().as_str(), "/tmp/F.agda");
    }

    #[test]
    fn the_module_name_is_filled_in_afterwards() {
        let parsed = parse_iotcm(
            r#"IOTCM "F.agda" None Indirect (Cmd_give WithoutForce 1 (intervalsToRange (Just (mkAbsolute "/tmp/Fill.agda")) [Interval () (Pn () 1 1 1) (Pn () 2 1 2)]) "x")"#,
        )
        .unwrap();
        let top = TopLevelModuleName {
            range: (),
            id: agda_syntax::top_level_module_name::boot::ModuleNameHash(0),
            parts: agda_utils::list1::List1::singleton(intern("Fill")),
            inferred: false,
        };
        let c = parsed.with_top_level_module_name(Some(top.clone()));
        let Interaction::Cmd_give(_, _, r, _) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(r.file().module_name().unwrap().to_dotted_string(), "Fill");
    }

    #[test]
    fn any_token_is_a_backend_name() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_compile GHC "F.agda" [])"#);
        let Interaction::Cmd_compile(b, ..) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(b, CompilerBackend::OtherBackend(intern("GHC")));
        assert_eq!(b.backend_name().as_str(), "GHC");

        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_compile QuickLaTeX "F.agda" [])"#);
        let Interaction::Cmd_compile(b, ..) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(b, CompilerBackend::QuickLaTeX);
        assert_eq!(b.backend_name().as_str(), "LaTeX");
    }

    #[test]
    fn ghc_no_main_is_the_ghc_backend() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_compile GHCNoMain "F.agda" [])"#);
        let Interaction::Cmd_compile(b, ..) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(b.backend_name().as_str(), "GHC");
    }

    #[test]
    fn token_highlighting_takes_a_remove_flag() {
        let c =
            parse(r#"IOTCM "F.agda" NonInteractive Direct (Cmd_tokenHighlighting "F.agda" Keep)"#);
        assert_eq!(
            c.interaction,
            Interaction::Cmd_tokenHighlighting("F.agda".into(), Remove::Keep)
        );
        assert_eq!(c.highlighting_level, HighlightingLevel::NonInteractive);
        assert_eq!(c.highlighting_method, HighlightingMethod::Direct);
    }

    #[test]
    fn string_escapes_follow_haskell() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_give WithoutForce 0 noRange "\\ x -> ?")"#);
        let Interaction::Cmd_give(_, _, _, s) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(s, r"\ x -> ?");

        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_refine 0 noRange "a\"b")"#);
        let Interaction::Cmd_refine(_, _, s) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(s, "a\"b");
    }

    #[test]
    fn non_ascii_characters_pass_through_unescaped() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_refine 0 noRange "λ x → x")"#);
        let Interaction::Cmd_refine(_, _, s) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(s, "λ x → x");
    }

    #[test]
    fn numeric_and_named_escapes_are_understood() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_refine 0 noRange "\955\&1\n\SOH")"#);
        let Interaction::Cmd_refine(_, _, s) = c.interaction else {
            panic!("wrong command")
        };
        assert_eq!(s, "λ1\n\u{1}");
    }

    #[test]
    fn extra_parentheses_are_allowed_where_derived_read_allows_them() {
        assert_eq!(
            parse(r#"(IOTCM "F.agda" (None) Indirect ((Cmd_solveAll (AsIs))))"#).interaction,
            Interaction::Cmd_solveAll(Rewrite::AsIs)
        );
    }

    #[test]
    fn trailing_junk_is_reported_as_not_consumed() {
        let e = parse_iotcm(r#"IOTCM "F.agda" None Indirect Cmd_exit junk"#).unwrap_err();
        assert_eq!(e, "not consumed: junk");
    }

    #[test]
    fn an_unreadable_line_is_reported_verbatim() {
        let e = parse_iotcm("nonsense").unwrap_err();
        assert_eq!(e, "cannot read: nonsense");
    }

    #[test]
    fn the_interaction_id_of_a_goal_command_is_exposed() {
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_goal_type Normalised 7 noRange "")"#);
        assert_eq!(c.interaction.interaction_id(), Some(InteractionId(7)));
        assert_eq!(c.interaction.constructor_name(), "Cmd_goal_type");
        let c = parse(r#"IOTCM "F.agda" None Indirect (Cmd_solveAll AsIs)"#);
        assert_eq!(c.interaction.interaction_id(), None);
    }

    #[test]
    fn every_rewrite_and_compute_mode_round_trips_through_its_name() {
        for r in [
            Rewrite::AsIs,
            Rewrite::Instantiated,
            Rewrite::HeadNormal,
            Rewrite::Simplified,
            Rewrite::Normalised,
        ] {
            assert_eq!(Rewrite::from_str(r.as_str()), Some(r));
        }
        for m in [
            ComputeMode::DefaultCompute,
            ComputeMode::HeadCompute,
            ComputeMode::IgnoreAbstract,
            ComputeMode::UseShowInstance,
        ] {
            assert_eq!(ComputeMode::from_str(m.as_str()), Some(m));
        }
    }
}

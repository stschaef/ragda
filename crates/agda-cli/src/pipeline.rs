//! The staged front end: read -> literate -> lex -> parse -> scope-check ->
//! typecheck.
//!
//! There is no single Haskell module this corresponds to; it is the spine that
//! `Agda.Main` and `Agda.Interaction.Imports` share, made explicit so that the
//! port can be honest about how far it goes.  Each stage either succeeds,
//! produces a real Agda diagnostic, or reports itself
//! [`Outcome::Unsupported`].  As stages land they replace their own
//! `Unsupported` arm and nothing else moves.
//!
//! # The `Unsupported` contract
//!
//! This is the part the conformance harness depends on, so it is spelled out.
//! When a stage is not implemented, `ragda`:
//!
//! 1. writes exactly one line to **stderr**:
//!
//!    ```text
//!    ragda: unimplemented: <stage>: <detail>
//!    ```
//!
//!    The `ragda` prefix is the literal string, not `argv[0]`, so the marker
//!    survives renaming and symlinking.  `<stage>` is one of the fixed
//!    identifiers in [`Stage::name`] and contains no spaces or colons.
//!    `<detail>` is free-form English on one line.
//! 2. writes **nothing** to stdout on account of it;
//! 3. exits with **86** ([`crate::exit_code::RagdaError::Unimplemented`]).
//!
//! Stderr rather than stdout is a deliberate departure from the surrounding
//! design: Agda puts all its diagnostics on stdout (see [`crate::report`]), so
//! keeping the marker off stdout means a harness can compare our stdout with
//! Agda's byte for byte *and* detect "not ported yet" from the same run.
//!
//! A real error, by contrast, is not `Unsupported`: a lex error in a file we
//! did lex exits 42 with an Agda-shaped diagnostic, exactly as Agda would.
//! The two categories must never be confused, which is why they differ in exit
//! code, in stream, and in wording.

use crate::exit_code::AgdaError;
use crate::options::{Dump, Invocation};
use crate::report::{self, Diagnostic, Location};
use agda_utils::AbsolutePath;

/* -------------------------------------------------------------------------- */
/* Stages                                                                     */
/* -------------------------------------------------------------------------- */

/// The stages of the front end, in order.
///
/// `Interaction` is not part of the file pipeline; it is the editor protocol
/// (`--interaction`, `--interaction-json`), and it gets a stage name so that
/// it too can report itself unimplemented in the one machine-readable format.
// `Read`, `ScopeCheck` and `TypeCheck` have no constructor site yet: the read
// stage currently reports its failures as Agda's plain "Cannot read file", and
// the two back stages are behind the parser.  They stay because the enum is
// the list of stages, not the list of stages that happen to be reachable.
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Stage {
    Read,
    Literate,
    Lex,
    Parse,
    ScopeCheck,
    TypeCheck,
    Interaction,
}

impl Stage {
    /// The identifier used in the `unimplemented` line.  Stable: the harness
    /// buckets by it.  No spaces, no colons.
    pub fn name(self) -> &'static str {
        match self {
            Stage::Read => "read",
            Stage::Literate => "literate",
            Stage::Lex => "lex",
            Stage::Parse => "parse",
            Stage::ScopeCheck => "scope-check",
            Stage::TypeCheck => "typecheck",
            Stage::Interaction => "interaction",
        }
    }

    #[allow(dead_code)] // Used by the tests, and by the harness once it links this.
    /// Every stage, in pipeline order.  `Interaction` is excluded: it is not
    /// part of the file pipeline.
    pub fn pipeline() -> &'static [Stage] {
        &[
            Stage::Read,
            Stage::Literate,
            Stage::Lex,
            Stage::Parse,
            Stage::ScopeCheck,
            Stage::TypeCheck,
        ]
    }
}

/* -------------------------------------------------------------------------- */
/* Outcomes                                                                   */
/* -------------------------------------------------------------------------- */

/// What running the pipeline produced.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// Everything asked for was done.  `text` is what should go to stdout, if
    /// anything (a `--dump-...` payload, say); it is already newline-terminated
    /// or empty.
    Ok { stdout: String },
    /// A real error, in Agda's format, with the exit code Agda would use.
    Failed { text: String, error: AgdaError },
    /// A stage that does not exist yet.  See the module documentation.
    Unsupported { stage: Stage, detail: String },
    /// **Interaction loads only.**  The module was checked to the end and
    /// every post-pass other than `checkSolvedMetas` is discharged, but it has
    /// goals: `crate::typecheck::Verdict::Goals`, rendered.  This is never a
    /// success — `ragda File.agda` cannot produce it, and `crate::main` treats
    /// it as an internal error if it ever does.
    Goals(Box<LoadedGoals>),
}

/// What `Cmd_metas` shows after a load with goals, rendered while the
/// `TCState` that holds them was still alive.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LoadedGoals {
    /// `?n : A`, in interaction-point order.
    pub visible: Vec<agda_syntax::common::pretty::AnnText>,
    /// `_n : A [ at r ]`, in meta order.
    pub hidden: Vec<agda_syntax::common::pretty::AnnText>,
    /// `getInteractionPoints`, sorted by range (`sortInteractionPoints`):
    /// every unsolved point, with or without a meta.
    pub interaction_points: Vec<u32>,
    /// The warnings the load raised, rendered; empty if none.
    pub warnings: String,
    /// `nonFatalErrors`: the load's `[UnsolvedConstraints]`, rendered by
    /// `agda_tc::interaction::goals::render_unsolved_constraints`; empty if
    /// no constraint is left.
    pub errors: Vec<String>,
    /// The range of the `[UnsolvedConstraints]` block in `errors` (`getRange
    /// cs`), which orders it among the error warnings; `noRange` if none.
    pub constraints_range: agda_syntax::position::Range,
    /// `errors` holds an error warning besides the unsolved constraints
    /// (which `Loaded::metas` re-renders from the live state; an error
    /// warning it does not keep, so a later listing refuses).
    pub error_warnings: bool,
    /// The error warnings in `errors` other than the `[UnsolvedConstraints]`
    /// block, each with its range (`tcWarningRange`): `stTCWarnings`' share
    /// of the `———— Error ———` block, which `Loaded::metas` merges with the
    /// live unsolved constraints again.
    pub error_blocks: Vec<(agda_syntax::position::Range, String)>,
    /// `warnings` again, with the given `InteractionMetaBoundaries` warning
    /// in place of the load's (`crate::warnings::goals_warnings_rerender`),
    /// for the goal listings that follow; `None`: not available.
    pub rerender_warnings: Option<RerenderWarnings>,
    /// The checked module itself, for the goal commands that follow
    /// (`crate::interaction::loaded`).  Taken out exactly once, by the
    /// interaction loader.
    pub state: StateCell,
}

/// What a load with goals leaves behind for the goal commands: upstream's
/// `TCState` after `cmd_load'`, plus the scope checker's state, which this
/// port keeps apart from it.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub struct LoadedState {
    pub st: agda_tc::monad::state::TCState,
    pub scope: Option<Box<agda_syntax::scope::monad::ScopeResume>>,
    pub print: agda_tc::interaction::goals::PrintState,
    pub opts: agda_tc::interaction::reify::PrintOptions,
    /// `iInsideScope` of the loaded module: the scope `atTopLevel` checks
    /// top-level commands in.
    pub top_scope: std::rc::Rc<agda_syntax::scope::base::ScopeInfo>,
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// The checked module of an interaction load that succeeded with no
    /// goals, for the top-level commands that follow.  `run` clears it on
    /// entry; the interaction loader takes it on `Outcome::Ok`.
    static LOADED_ON_SUCCESS: std::cell::RefCell<Option<LoadedState>> =
        const { std::cell::RefCell::new(None) };
}

/// An interaction load's top-level module and the module each file of the
/// load holds.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub type LoadFiles = (
    agda_syntax::top_level_module_name::TopLevelModuleName<()>,
    Vec<(agda_utils::AbsolutePath, agda_syntax::top_level_module_name::TopLevelModuleName<()>)>,
);

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// [`LoadFiles`] of the last interaction load that got as far as type
    /// checking its cone.  `run` clears it on entry.
    static LOAD_FILES: std::cell::RefCell<Option<LoadFiles>> = const { std::cell::RefCell::new(None) };
}

/// Take what [`LOAD_FILES`] holds.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub fn take_load_files() -> Option<LoadFiles> {
    LOAD_FILES.with(|c| c.borrow_mut().take())
}

/// The modules of an interaction load's cone, each with its file and the
/// names of the modules it imports directly (`iImportedModules`): what
/// `Agda.Compiler.Common.doCompile` walks.  The main module comes first.
#[cfg(all(feature = "scope", feature = "typecheck"))]
#[derive(Clone, Debug)]
pub struct ConeGraph {
    /// `(dotted name, file, direct imports)`, the main module first.
    pub modules: Vec<(String, Option<agda_utils::AbsolutePath>, Vec<String>)>,
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// [`ConeGraph`] of the last interaction load that got as far as type
    /// checking its cone.  `run` clears it on entry.
    static CONE_GRAPH: std::cell::RefCell<Option<ConeGraph>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The main module's `optVerbose` after its library flags and its own
    /// pragmas, as `setInterface` would put it in force for the module
    /// (`None` inside: the command line's), once the last run read them.
    /// `run` clears it on entry.
    static MAIN_VERBOSE: std::cell::RefCell<Option<Option<crate::options::Verbosity>>> =
        const { std::cell::RefCell::new(None) };
}

/// Take what [`MAIN_VERBOSE`] holds.
pub fn take_main_verbose() -> Option<Option<crate::options::Verbosity>> {
    MAIN_VERBOSE.with(|c| c.borrow_mut().take())
}

/// Take what [`CONE_GRAPH`] holds.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub fn take_cone_graph() -> Option<ConeGraph> {
    CONE_GRAPH.with(|c| c.borrow_mut().take())
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// The main module of the last interaction load that set [`LOAD_FILES`]:
    /// `hashText` of its source as read (`iSourceHash`), and the
    /// `iHighlighting` [`load_syntax_info`] computed for its interface, when
    /// it did; and the file and `hashText` of each import of the load.  `run`
    /// clears it on entry.
    static MAIN_VISIT: std::cell::RefCell<Option<MainVisit>> = const { std::cell::RefCell::new(None) };
}

/// [`MAIN_VISIT`]'s contents.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub struct MainVisit {
    pub text_hash: u64,
    pub info: Option<agda_driver::interaction::highlighting::precise::HighlightingInfo>,
    pub imports: Vec<(agda_utils::AbsolutePath, u64)>,
}

/// Take what [`MAIN_VISIT`] holds.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub fn take_main_visit() -> Option<MainVisit> {
    MAIN_VISIT.with(|c| c.borrow_mut().take())
}

/// Take what [`LOADED_ON_SUCCESS`] holds.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub fn take_loaded_on_success() -> Option<LoadedState> {
    LOADED_ON_SUCCESS.with(|c| c.borrow_mut().take())
}

/// The printing options of this file's options record — the same fold
/// (library flags, command line, `{-# OPTIONS #-}`) every other option goes
/// through — as the printer takes them.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn print_flags_as_options(c: &Checked) -> agda_tc::interaction::reify::PrintOptions {
    let f = c.print_flags;
    agda_tc::interaction::reify::PrintOptions {
        show_implicit: f.show_implicit,
        show_irrelevant: f.show_irrelevant,
        postfix_projections: f.postfix_projections,
        show_generalized: f.show_generalized,
        show_identity_substitutions: f.show_identity_substitutions,
        print_pattern_synonyms: f.print_pattern_synonyms,
        unicode: f.unicode,
        keep_pattern_variables: f.keep_pattern_variables,
        hidden_argument_puns: f.hidden_argument_puns,
    }
}

/// The printing options of a load, or why the printer cannot honour them.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn print_options_of(c: &Checked, st: &agda_tc::monad::state::TCState) -> Result<agda_tc::interaction::reify::PrintOptions, &'static str> {
    let opts = print_flags_as_options(c);
    // `--no-unicode` also changes the concrete printer's glyphs (`->`, `\`):
    // upstream's `unicodeOrAsciiEffect` (`Options/Base.hs:1149`) sets the
    // process-global mode as the option is read, and every later print reads
    // it.  Set here, before the module's goals and the commands after the
    // load print, to the loaded module's option.
    agda_syntax::concrete::glyph::unsafe_set_unicode_or_ascii(if opts.unicode {
        agda_syntax::concrete::glyph::UnicodeOk
    } else {
        agda_syntax::concrete::glyph::AsciiOnly
    });
    // A `DISPLAY` pragma anywhere in the cone installs a display form that
    // `reify` applies.  Every pragma the scope checker met must have reached
    // `checkDisplayPragma`: there it either installed its form or recorded
    // its head, which the printer refuses to print
    // (`PragmaDisplayForms::failed`).
    if agda_syntax::translation::concrete_to_abstract::display_pragmas_seen()
        > st.pragma_display.installed + st.pragma_display.failed_log.len()
    {
        return Err("the load met a DISPLAY pragma, whose display form is not ported");
    }
    Ok(opts)
}

#[cfg(not(all(feature = "scope", feature = "typecheck")))]
pub struct LoadedState;

/// A [`LoadedState`] travelling inside an [`Outcome`], which is `Clone` and
/// `Eq`: shared, compared by identity, and printed opaquely.
#[derive(Clone, Default)]
pub struct StateCell(pub std::rc::Rc<std::cell::RefCell<Option<LoadedState>>>);

impl StateCell {
    /// Take the state out; `None` the second time.
    pub fn take(&self) -> Option<LoadedState> {
        self.0.borrow_mut().take()
    }
}

impl PartialEq for StateCell {
    fn eq(&self, other: &Self) -> bool {
        std::rc::Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for StateCell {}

impl std::fmt::Debug for StateCell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<loaded state>")
    }
}

/// [`LoadedGoals::rerender_warnings`]: compared by identity, printed
/// opaquely, as [`StateCell`].
#[derive(Clone)]
#[allow(clippy::type_complexity)]
pub struct RerenderWarnings(
    pub std::rc::Rc<dyn Fn(Option<(agda_syntax::position::Range, String)>) -> (Vec<String>, Option<Vec<String>>)>,
);

impl PartialEq for RerenderWarnings {
    fn eq(&self, other: &Self) -> bool {
        std::rc::Rc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for RerenderWarnings {}

impl std::fmt::Debug for RerenderWarnings {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("<rerender warnings>")
    }
}

impl Outcome {
    fn unsupported(stage: Stage, detail: impl Into<String>) -> Outcome {
        Outcome::Unsupported {
            stage,
            detail: detail.into(),
        }
    }

    fn failed(d: Diagnostic) -> Outcome {
        Outcome::Failed {
            text: d.to_string(),
            error: AgdaError::TCMError,
        }
    }
}

/// The one and only rendering of the `Unsupported` marker.
pub fn unimplemented_line(stage: Stage, detail: &str) -> String {
    format!(
        "{}: unimplemented: {}: {detail}",
        crate::PROGRAM_NAME,
        stage.name()
    )
}

/* -------------------------------------------------------------------------- */
/* Extensions                                                                 */
/* -------------------------------------------------------------------------- */

/// The extensions Agda accepts, in `literateProcessors`' order with `.agda`
/// first, exactly as `agda Bad.txt` lists them.
pub const SUPPORTED_EXTENSIONS: &[&str] = &[
    ".agda",
    ".lagda",
    ".lagda.rst",
    ".lagda.tex",
    ".lagda.md",
    ".lagda.org",
    ".lagda.tree",
    ".lagda.typ",
];

/// The literate extension a file name ends in, if any.  `.agda` is not
/// literate and yields `None`; an unsupported name yields `Err`.
///
/// The longest match wins, so `X.lagda.md` is Markdown and not plain LaTeX
/// literate Agda.
pub(crate) fn classify(file_name: &str) -> Result<Option<&'static str>, ()> {
    if file_name.ends_with(".agda") && !file_name.ends_with(".lagda") {
        return Ok(None);
    }
    let mut best: Option<&'static str> = None;
    for ext in SUPPORTED_EXTENSIONS {
        if *ext != ".agda" && file_name.ends_with(ext) && best.is_none_or(|b| ext.len() > b.len()) {
            best = Some(ext);
        }
    }
    match best {
        Some(e) => Ok(Some(e)),
        None => Err(()),
    }
}

/// The body of `[InvalidExtensionError]`, wrapped exactly as `agda` 2.9.0
/// wraps it.
fn unsupported_extension_message() -> String {
    "Unsupported extension.\n\
     Supported extensions are: .agda, .lagda, .lagda.rst, .lagda.tex,\n\
     \x20                         .lagda.md, .lagda.org, .lagda.tree, .lagda.typ"
        .to_owned()
}

/* -------------------------------------------------------------------------- */
/* Running                                                                    */
/* -------------------------------------------------------------------------- */

/// The deepest stage this invocation has to deliver.
///
/// A `--dump-...` stops at its own stage; without one, the request is to type
/// check, so everything is in scope.
///
/// [`run`] does not consult this: it reaches each stage's [`gate`] only by
/// having not returned at a shallower one, which is the same thing said
/// operationally.  It is here as the statement of the invariant the tests
/// check, and as the one place `Dump::stage` is interpreted.
#[allow(dead_code)]
fn target_stage(inv: &Invocation) -> Stage {
    inv.ragda.dump.map_or(Stage::TypeCheck, Dump::stage)
}

/// The options gate, checked immediately *before* each stage runs.
///
/// Was a flag given that we accepted but cannot obey, and that could change
/// what `stage` is about to produce?  Then say so instead of producing it:
/// printing an answer computed under the wrong options is the one thing a
/// conformance harness must never be handed, because it is a wrong result
/// dressed as a right one.  See `options`'s "Accepting is not honouring".
///
/// Checked at each boundary rather than once up front, and that placement is
/// load-bearing in both directions:
///
/// * **Before** the stage, because a flag that changes how a stage behaves
///   (`-Werror` and the lexer's parse warnings) has to stop it, not be noticed
///   afterwards.
/// * **Only** before a stage we are about to run, so that a real Agda
///   diagnostic from an *earlier* stage still gets out.  `Fail/Tabs.agda` is
///   run with `--vim` on the command line; its expected output is a lexical
///   error, which `--vim` cannot possibly affect, so we must report the error
///   and exit 42 rather than stopping on the flag.
/// Drop the `-W` rows from [`crate::options::RagdaOptions::unhonoured`] when
/// the run's *final* warning mode cannot make a warning change the verdict.
///
/// A `-W` is refused (exit 86) because under `-Werror` every enabled warning
/// is fatal (`warnings'`, `TypeChecking/Warnings.hs:152`: `if wError &&
/// enabled`), and a build that cannot raise every warning cannot certify that
/// none fired.  That argument needs **both** halves:
///
/// * `warnToError` off — whatever the set, a benign warning is printed and the
///   run goes on; the always-fatal `errorWarnings` are fatal regardless of the
///   mode, and `-Wno` cannot touch them (`warningModeUpdate` answers
///   `NoNoError`).  So `-WShadowingInTelescope`, `--warning=ignore`,
///   `-WnoX` change what is printed and nothing else.
/// * `warnToError` on, but the enabled set inside `errorWarnings` (`-Werror
///   -Wignore`, `test/Succeed/Issue3187`): every enabled warning is already
///   fatal without the flag, so it adds no rejection.
///
/// Only when `-Werror` meets an enabled benign warning does the refusal stand.
/// The mode is folded from the command line's words and then the pragmas',
/// exactly as `crate::warnings::warning_mode` folds it for the printer.
#[cfg(feature = "warnings")]
fn honour_benign_warning_flags(mut inv: Invocation) -> Invocation {
    use agda_driver::interaction::options::warnings::error_warnings;
    let mode = crate::warnings::warning_mode(&inv.agda.pragma_options);
    // `warnToError` is the *fold* of every `-W` word, command line first and
    // then the pragmas.  The field was last written by the pragma reader from
    // a record seeded without the command line's short `-W error`, so a
    // pragma with any `-W` of its own reset it: `-W error` on the command
    // line and `{-# OPTIONS -W Foo #-}` in the file (`Fail/UnknownWarning`)
    // promoted nothing.  The fold is what `crate::warnings` reads for the
    // enabled set, so the two now agree.
    //
    // Never *weakened* by this, though, short of an explicit `noerror` word:
    // a `-Werror` that reached the field by a spelling the words missed
    // stays on, because dropping it could only turn a rejection into an
    // acceptance.
    let explicit_noerror = inv
        .agda
        .pragma_options
        .warning_words
        .iter()
        .any(|w| w == "noerror");
    let w_error =
        mode.warn_to_error || (inv.agda.pragma_options.warn_to_error && !explicit_noerror);
    inv.agda.pragma_options.warn_to_error = w_error;
    let fatal_mode = w_error && !mode.warning_set.is_subset(&error_warnings());
    if !fatal_mode {
        inv.ragda
            .unhonoured
            .retain(|u| u.detail != crate::options::WARNING_FLAG_UNHONOURED);
    }
    inv
}

#[cfg(not(feature = "warnings"))]
fn honour_benign_warning_flags(inv: Invocation) -> Invocation {
    inv
}

/// `cmd_load'`'s `setCommandLineOptions' root` with
/// `root = projectRoot fp (Imp.srcModuleName src)` (`InteractionTop.hs:951`):
/// in an interaction load the relative include directories — and the
/// default `.` when there are none — are resolved against the loaded file's
/// project root (`setIncludeDirs incs root`, `Monad/Options.hs:289`), not
/// against the working directory as `Agda.Main`'s `setCommandLineOptions`
/// does (`Monad/Options.hs:94`).  `projectRoot` drops one directory per
/// component of the module name (`TopLevelModuleName.hs:202`).
///
/// `test/interaction/Issue2592` loads `Issue2592/B.agda`, whose inferred
/// name `B` roots it at `Issue2592/`, under `-i . -i ..`: its `import A`
/// is `Issue2592/A.agda`, which a working-directory `.` would call
/// `[ModuleNameUnexpected]`.
///
/// A batch run is returned unchanged.
#[cfg(feature = "scope")]
fn interaction_include_dirs(mut inv: Invocation, file: &std::path::Path, m: &ParsedModule) -> Invocation {
    use agda_syntax::concrete::name::IsNoName;
    if !inv.ragda.interaction_load {
        return inv;
    }
    let parts = if m.name.is_no_name() { 1 } else { m.name.qname_parts().len() };
    let mut root = file.to_path_buf();
    for _ in 0..parts {
        if !root.pop() {
            return inv;
        }
    }
    inv.agda.include_paths = if inv.agda.include_paths.is_empty() {
        vec![root]
    } else {
        inv.agda.include_paths.iter().map(|p| root.join(p)).collect()
    };
    inv
}

#[cfg(not(feature = "scope"))]
fn interaction_include_dirs(inv: Invocation, _file: &std::path::Path, _m: &ParsedModule) -> Invocation {
    inv
}

fn gate(inv: &Invocation, stage: Stage) -> Option<Outcome> {
    let u = inv.first_unhonoured_upto(stage)?;
    Some(Outcome::unsupported(
        u.stage,
        format!("{}: {}", u.flag, u.detail),
    ))
}

/// Run the pipeline on the invocation's input file.
///
/// The caller has already established that there is one.
pub fn run(inv: &Invocation) -> Outcome {
    // The library cache is per load; see `crate::libraries::LibCacheScope`.
    let _lib_cache = crate::libraries::LibCacheScope;
    let path = inv
        .agda
        .input_file
        .as_ref()
        .expect("pipeline::run called without an input file");
    // See `render_goals`: a load counts the `DISPLAY` pragmas it meets.
    #[cfg(feature = "scope")]
    agda_syntax::translation::concrete_to_abstract::reset_display_pragmas_seen();
    #[cfg(feature = "scope")]
    agda_syntax::translation::concrete_to_abstract::set_keep_display_pragmas(true);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    LOADED_ON_SUCCESS.with(|x| *x.borrow_mut() = None);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    LOAD_FILES.with(|x| *x.borrow_mut() = None);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    agda_tc::interaction::abs_to_con::set_message_def_site_files(None);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    CONE_GRAPH.with(|x| *x.borrow_mut() = None);
    MAIN_VERBOSE.with(|x| *x.borrow_mut() = None);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    MAIN_VISIT.with(|x| *x.borrow_mut() = None);
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    let _ = crate::typecheck::take_highlighting();
    #[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
    let _ = take_replayed();
    #[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
    let _ = take_needs_answer();

    // Nothing about reading a file depends on an option, but an alternate main
    // mode does; `main` catches those first, and this is the backstop.
    if let Some(o) = gate(inv, Stage::Read) {
        return o;
    }

    // ---- read -------------------------------------------------------------
    //
    // `Agda.Main` does `mapM absolute (optInputFile opts)` before anything
    // else, and every diagnostic afterwards names the absolute path.
    let abs = match AbsolutePath::new(path) {
        Ok(a) => a,
        Err(e) => {
            return Outcome::Failed {
                text: report::cannot_read_file(&path.display().to_string(), &e),
                error: AgdaError::TCMError,
            }
        }
    };
    let file = abs.as_str();

    let literate_ext = match classify(file) {
        Ok(l) => l,
        Err(()) => {
            return Outcome::failed(Diagnostic::new(
                Location::File(file.to_owned()),
                "InvalidExtensionError",
                unsupported_extension_message(),
            ))
        }
    };

    // `Agda.Utils.IO.UTF8.readTextFile`, not `fs::read_to_string`: it strips a
    // UTF-8 BOM and normalises every sequence that may be read as a line or
    // paragraph separator to `\n` *before* the lexer sees the text.
    //
    // That is not cosmetic.  The layout algorithm keys off `\n`, so
    // `test/Succeed/Mac.agda` -- three CRs and no LF at all -- would lex as a
    // single line, the offside rule would never fire, and the virtual `;`/`}`
    // tokens that close layout blocks would never be emitted: 10 tokens where
    // the reference implementation gives 12.  A differential run of the token
    // oracle against `agda` 2.9.0 over the whole corpus found it, along with
    // `Dos.agda` and `Issue6398.agda` (CRLF), `LexASCII.agda` (a stray CR)
    // and `Whitespace.agda` (a BOM).
    //
    // `None` is upstream's `DecodingError`, which is what
    // `test/Fail/Issue4506.agda` expects.
    let contents = match std::fs::read(abs.as_path()) {
        Ok(bytes) => match agda_utils::utf8::decode_text(&bytes) {
            Some(s) => s,
            None => {
                return Outcome::Failed {
                    text: report::cannot_read_file(
                        file,
                        &std::io::Error::new(
                            std::io::ErrorKind::InvalidData,
                            "stream did not contain valid UTF-8",
                        ),
                    ),
                    error: AgdaError::TCMError,
                }
            }
        },
        Err(e) => {
            return Outcome::Failed {
                text: report::cannot_read_file(file, &e),
                error: AgdaError::TCMError,
            }
        }
    };

    // ---- literate ---------------------------------------------------------
    //
    // For a plain `.agda` file this stage is the identity: Agda runs no
    // processor at all, since `literateProcessors` only matches `.lagda*`.
    // For a literate file it needs `agda_syntax::parser::literate`.
    if let Some(o) = gate(inv, Stage::Literate) {
        return o;
    }
    // `layers` is `None` for a plain `.agda` file, where upstream runs no
    // processor at all; for a `.lagda*` it is what
    // `parseLiterateWithComments` weaves back into the token stream below.
    let (code, layer_lines, layers): (String, Vec<crate::dump::Line>, Option<Layers>) =
        match literate_ext {
            None => (
                contents.clone(),
                crate::dump::whole_file_as_code_layer(&contents),
                None,
            ),
            Some(ext) => match literate_layers(&contents, ext, inv.agda.md_only_agda_blocks) {
                Ok((code, lines, ls)) => (code, lines, Some(ls)),
                Err(detail) => return Outcome::unsupported(Stage::Literate, detail),
            },
        };

    if inv.ragda.dump == Some(Dump::Literate) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Literate.flag(), file, &layer_lines),
        };
    }

    // ---- lex --------------------------------------------------------------
    if let Some(o) = gate(inv, Stage::Lex) {
        return o;
    }
    let tokens = match lex(&code, abs) {
        Ok(t) => t,
        Err(Lexed::Rendered(text)) => {
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Lexed::Missing) => return Outcome::unsupported(Stage::Lex, LEXER_MISSING),
    };

    // `parseLiterateWithComments` (`Agda.Syntax.Parser`): weave the prose
    // layers back into the token stream and `warning $ OverlappingTokensWarning`
    // for every comment token that swallowed one.  A `{- … -}` that opens in
    // one code block and closes in another is a single `TokComment` spanning
    // the prose in between, which is what `interleaveRanges` reports as an
    // overlap.  `OverlappingTokensWarning` is in `errorWarnings`, so these are
    // fatal; they are collected here and handed to `fatal_warnings` below
    // alongside the scope checker's, because upstream has one warning set and
    // one `getAllWarnings`.
    let mut parse_warnings = literate_overlaps(&tokens, layers.as_ref(), abs);

    if inv.ragda.dump == Some(Dump::Tokens) {
        return Outcome::Ok {
            stdout: crate::dump::render(
                Dump::Tokens.flag(),
                file,
                &token_lines(&tokens),
            ),
        };
    }

    // ---- parse ------------------------------------------------------------
    if let Some(o) = gate(inv, Stage::Parse) {
        return o;
    }
    let _ = &tokens;
    let (module, attributes) = match parse_module(&code, abs) {
        Ok((m, attrs, ws)) => {
            parse_warnings.extend(ws);
            (m, attrs)
        }
        Err(Parsed::Rendered(text)) => {
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Parsed::Missing) => return Outcome::unsupported(Stage::Parse, PARSER_MISSING),
    };
    // Shared with [`whole_scopes`], which may scope check it again.
    let module = std::rc::Rc::new(module);

    if inv.ragda.dump == Some(Dump::Cst) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Cst.flag(), file, &crate::dump::cst_lines(&module)),
        };
    }

    // ---- the library's flags, and then the file's own options -------------
    //
    // `parseSource` → `getAgdaLibFiles f parsedModName` → `srcProjectLibs`:
    // the project `.agda-lib` governing **this file**, read here because
    // upstream reads it here — after the parse, so that a file that does not
    // parse never produces a library error.  Its `flags:` is
    // `srcDefaultPragmas`, which `setOptionsFromSourcePragmas` applies
    // *before* the file's own `{-# OPTIONS #-}`; `crate::pragma::read` is
    // where the two meet.
    //
    // The cache is the load's (`crate::libraries::with_lib_cache`), shared
    // with `setLibraryPaths` before this and with the cone after it.
    let lib_pragmas = {
        let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
        match crate::libraries::with_lib_cache(|lib_cache| {
            crate::libraries::library_options(inv.agda.use_libs, &cwd, abs.as_path(), lib_cache)
        }) {
            Ok(p) => p,
            // `libToTCM` raises `LibraryError`, a `TypeError` this port has
            // no rendering for; `crate::libraries::set_library_paths` reports
            // the same class of failure the same way.
            Err(why) => return Outcome::unsupported(Stage::Read, why),
        }
    };
    // `getAgdaLibFiles f m`'s `mapM_ (checkLibraryFileNotTooFarDown m)`
    // (`TypeChecking/Monad/Options.hs:146-150`, `:180-181`), with `m` the
    // `parsedModName`: the declared header, or the file's root name for
    // `module _` (one component).  `LibTooFarDown` is raised in
    // `parseSource`, where the current range is the start of the file
    // (`1.1`, as in `test/BuildFail/LibTooFarDown.err`).
    #[cfg(feature = "scope")]
    {
        use agda_syntax::concrete::name::IsNoName;
        let (size, dotted) = if module.name.is_no_name() {
            (1, root_name_module(abs.as_path()))
        } else {
            let parts: Vec<String> = module.name.qname_parts().iter().map(|n| n.to_raw_name()).collect();
            (parts.len(), parts.join("."))
        };
        let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
        match crate::libraries::with_lib_cache(|lib_cache| {
            crate::libraries::library_too_far_down(inv.agda.use_libs, &cwd, abs.as_path(), size, lib_cache)
        }) {
            Ok(None) => {}
            Ok(Some(dir)) => {
                return Outcome::failed(Diagnostic::new(
                    Location::File(format!("{file}:1.1")),
                    "LibTooFarDown",
                    format!(
                        "An .agda-lib file for {dotted}\nmust not be located in the directory {}",
                        dir.display()
                    ),
                ))
            }
            Err(why) => return Outcome::unsupported(Stage::Read, why),
        }
    }
    if let Some(p) = lib_pragmas.first() {
        crate::trace(
            inv,
            &format!(
                "the project library sets `flags: {}`, applied before this \
                 file's own OPTIONS (getLibraryOptions)",
                p.strings.join(" ")
            ),
        );
    }

    // `cmd_load'`'s `setCommandLineOptions'` follows `parseSource`; its
    // `setIncludeDirs` records this load's include directories.
    INCLUDES_SET.with(|c| c.set(true));

    // `parseSource` → `setPragmaOptions`: `{-# OPTIONS ... #-}` is read here,
    // *after* the parse (it takes a parser to find it) and *before* anything
    // that could be affected by it.  See `crate::pragma` for why this had to
    // exist and what it is that the two option tables each decide.
    //
    // `cmdline` is what `inv` was *before* this file's own pragmas were folded
    // into it, and it is kept because an imported module's options are seeded
    // from the command line and not from the importing file — see
    // `crate::imports::Certifying`.  `importer_options` is the other side of
    // `checkOptionsCompatible`: this file's own record, which nothing else
    // keeps past this point.
    let cmdline: &Invocation = inv;
    let (inv, tc_options, importer_options) = match file_options(inv, &lib_pragmas, &module, &attributes) {
        Ok(i) => i,
        Err(o) => return o,
    };
    MAIN_VERBOSE.with(|v| *v.borrow_mut() = Some(inv.ragda.module_verbose.clone()));
    let inv = &interaction_include_dirs(honour_benign_warning_flags(inv), abs.as_path(), &module);
    // The pragmas' `OptionWarning`s join the one warning set (upstream has a
    // single `stTCWarnings`), so they are reported, ordered and — under
    // `-Werror` — promoted with everything else.
    #[cfg(all(feature = "scope", feature = "pragma-options"))]
    let parse_warnings = {
        let mut ws = parse_warnings;
        ws.extend(inv.ragda.option_warnings.iter().map(|(r, m)| {
            agda_syntax::scope::monad::ScopeWarning::Rendered(
                r.clone(),
                "WarningProblem",
                m.clone().into(),
            )
        }));
        ws
    };
    // A load that stops on a scope error prints the highlighting of these
    // ahead of all its running info (`Session::cmd_load`), so none of that
    // can go out before the load's answer.
    #[cfg(feature = "scope")]
    if inv.ragda.interaction_load && inv.ragda.interaction_highlighting && !parse_warnings.is_empty() {
        crate::stream_hold_all();
    }
    // What an import's report is rendered under, for telling early that it
    // is empty ([`crate::typecheck`]'s cone check).
    if inv.ragda.interaction_load {
        crate::set_stream_report_words(cmdline.agda.pragma_options.warning_words.clone());
    }

    // ---- the module name against the file's place on the include path ----
    //
    // `typeCheckMain`'s `checkModuleName' (srcModuleName src) (srcOrigin src)`
    // (`Imports.hs:710`), which runs before `getInterface` and therefore
    // before an interface could answer — so it goes above the cache.  Dumps
    // are this port's own and skip it.
    #[cfg(feature = "scope")]
    if inv.ragda.dump.is_none() {
        if let Some(o) = main_module_name_check(inv, abs.as_path(), &module) {
            return o;
        }
    }

    // ---- a cached interface -----------------------------------------------
    //
    // `getStoredInterface`.  The earliest point this can go: it needs the
    // module name, which takes a parse, and it needs the file's own
    // `{-# OPTIONS #-}`, which is the stage immediately above — issue #5250 is
    // exactly the bug of comparing against the options before the file's own
    // pragmas have been applied.  Everything below it — the scope check, the
    // whole import cone, the elaborator, the six post-passes — is what a hit
    // skips, which is the point.
    //
    // A dump is never answered from an interface: `--dump-ast` and friends
    // want *this run's* intermediate output, and an image holds none of it.
    if inv.ragda.dump.is_none() {
        // A `-j` worker (`crate::chase`) checks its module in the import
        // role: its question is the importer's, whether the module's import
        // image is current, and its answer is that image.  The answer file
        // of a run on the module is not consulted.
        #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
        let worker = crate::chase::is_worker();
        #[cfg(not(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options")))]
        let worker = false;
        #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
        if worker {
            if let Some(id) = own_import_image(inv, cmdline, abs.as_path(), &module, &importer_options) {
                crate::chase::set_worker_image(id);
                return Outcome::Ok { stdout: String::new() };
            }
            if crate::chase::probing() {
                return Outcome::Ok { stdout: String::new() };
            }
        }
        if !worker {
            // Not for an interaction load, which has its own answer below:
            // upstream answers the main module of `Cmd_load` from a valid
            // interface too, and the session is then shown `iHighlighting`
            // (`highlightFromInterface`, `Imports.hs:1170-1173`), which only
            // an answer an interaction load wrote records.
            //
            // Nor for a run that a flag it cannot honour stops at or before
            // the type checker.  Some such flags (`--trace-imports`, the
            // `--js-*` family, `--only-scope-checking`, ...) are not part of
            // what makes an interface current, so a cached answer would exit
            // 0 where the same run without the cache exits 86: the verdict
            // would depend on the cache.  Falling through sends the run to the
            // gates below, which give it exactly the cold answer, including
            // the `-Werror` gate's run-past (`werror_promotion`).
            if !inv.ragda.interaction_load && gate(inv, Stage::TypeCheck).is_none() {
                if let Some(o) = cached_interface(inv, abs.as_path(), &module, &contents, &tc_options) {
                    return o;
                }
            }
            // An interaction load whose answer records what the session is
            // shown (`iHighlighting`, `iWarnings`): `highlightFromInterface`
            // instead of a check.  The state the commands after the load
            // need is checked for when one asks
            // (`crate::interaction::PipelineLoader`).
            #[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
            if inv.ragda.interaction_load
                && !inv.ragda.interaction_no_replay
                && gate(inv, Stage::TypeCheck).is_none()
            {
                if let Some(o) =
                    replayed_interface(inv, abs.as_path(), &module, &contents, &tc_options, &importer_options)
                {
                    return o;
                }
                if inv.ragda.interaction_require_replay {
                    return Outcome::unsupported(
                        Stage::TypeCheck,
                        "the module's interface answers this load (getStoredInterface), and checking the \
                         module computed no answer that records what loading it from its interface prints \
                         (iHighlighting, iWarnings)",
                    );
                }
                // `getInterface`'s `getStoredInterface` (`Imports.hs:851`)
                // for the main module: a module the session checked as an
                // import, or whose interface an importer would load now, is
                // answered from its interface (`loadDecodedModule`,
                // `highlightFromInterface`), not checked.  This port's import
                // image records no `iHighlighting`; the loader computes it
                // ([`take_needs_answer`]).
                #[cfg(feature = "pragma-options")]
                if inv.ragda.interaction_probe_import_image {
                    let decoded = crate::imports::decoded_snapshot();
                    let mut c = cmdline.clone();
                    c.agda.include_paths = inv.agda.include_paths.clone();
                    // A probe: what it loads is not this load's to trace.
                    let current = crate::without_trace(|| {
                        main_import_image_current(inv, &c, abs.as_path(), &module, &importer_options)
                    });
                    // The probe loaded the cone as an importer would, and
                    // recorded it decoded; what the session held before it
                    // decides what the load reports.
                    let probed = crate::imports::decoded_snapshot();
                    crate::imports::restore_decoded(decoded);
                    if current {
                        crate::trace(inv, "import.iface: the import image of the module is current");
                        NEEDS_ANSWER.with(|n| *n.borrow_mut() = Some(probed));
                        return Outcome::Ok { stdout: String::new() };
                    }
                }
            }
            // `typeCheckMain`'s `chaseModule` (`Imports.hs:712`): under `-j`,
            // every import is checked by a worker before this module is.
            // After the answer file, not before: a run whose answer is
            // current checks no import at `-j1` either.
            // An interaction load's include directories are its project
            // root's (`cmd_load'`'s `setCommandLineOptions' root`), for the
            // workers as for this run.
            #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
            if cmdline.ragda.interaction_load {
                let mut c = cmdline.clone();
                c.agda.include_paths = inv.agda.include_paths.clone();
                crate::chase::chase_main(&c, abs.as_path(), &module);
            } else {
                crate::chase::chase_main(cmdline, abs.as_path(), &module);
            }
        }
        // `createInterface`'s `chaseMsg "Checking" mname (Just fp)`
        // (Interaction/Imports.hs:1371): the module is checked, not loaded.
        // It runs before `setOptionsFromSourcePragmas`, so the verbosity is
        // the command line's.
        #[cfg(feature = "scope")]
        {
            use agda_syntax::concrete::name::IsNoName;
            let name = if module.name.is_no_name() {
                root_name_module(abs.as_path())
            } else {
                module.name.to_string()
            };
            crate::chase_msg(cmdline, "Checking", &name, Some(file), 0);
        }
    }

    // ---- scope-check ------------------------------------------------------
    //
    // `--dump-ast` reports `Stage::ScopeCheck`, because abstract syntax is
    // what scope checking produces.
    if let Some(o) = gate(inv, Stage::ScopeCheck) {
        return o;
    }
    // Kept for [`whole_scopes`]' second scope check.
    let importer_options_again = importer_options.clone();
    let checked = match scope_check(inv, cmdline, importer_options, abs.as_path(), &module) {
        Ok(c) => c,
        Err(Scoped::Rendered(text)) => {
            // `runTCMPrettyErrors` (`Main.hs:461`) prints every warning
            // accumulated up to the error, and `parseFile` raised the
            // parser's before scope checking began: Fail/BracketsMismatch
            // prints four `[MismatchedBrackets]` and then the scope error.
            // [`scope_check`] has already put its own fatal warnings in
            // front of `text`; the parser's precede those.
            #[cfg(feature = "scope")]
            let text = match scope_failure_text(inv, &parse_warnings, text) {
                Ok(t) => t,
                Err(why) => return Outcome::unsupported(Stage::ScopeCheck, why),
            };
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Scoped::Incomplete(detail)) => {
            return Outcome::unsupported(Stage::ScopeCheck, detail)
        }
        Err(Scoped::Missing) => return Outcome::unsupported(Stage::ScopeCheck, SCOPE_CHECKER_MISSING),
    };

    if inv.ragda.dump == Some(Dump::Ast) {
        return Outcome::Ok {
            stdout: crate::dump::render_with_notes(
                Dump::Ast.flag(),
                file,
                &crate::dump::scope_notes(&checked),
                &crate::dump::ast_lines(&checked),
            ),
        };
    }

    // ---- imports that did not load ----------------------------------------
    //
    // `scope_check` uses these to *suppress* an error a missing module caused,
    // which is the sound direction.  The converse was not handled: a failed
    // import that produced no scope error at all was reported as nothing, and
    // the file — every name the missing module would have provided now merely
    // absent rather than wrong — was accepted.  `Fail/FileNotFound.agda`,
    // whose entire content is an import of a module that does not exist,
    // passed.  So did all four `CyclicModuleDependency*`.
    //
    // A soundness audit called this the most dangerous shape of bug it
    // found, because it is silent and it scales.
    if let Some(o) = unloadable_imports(inv, &checked) {
        return o;
    }

    // ---- warnings that are errors -----------------------------------------
    //
    // `Agda.Interaction.Imports`'s `getAllWarnings`/`NonFatalErrors` step.
    // Agda's data type calls `MissingDefinitions`, `NotAllowedInMutual` and
    // every `SafeFlag*` warnings; `errorWarnings` is what makes them fatal.
    // Until this was wired, `crate::dump` printed "N scope warning(s), not
    // rendered by this build" and the pipeline carried on.
    //
    // An interaction load does not stop here: `cmd_load'` runs
    // `typeCheckMain` to the end and `Cmd_metas` lists the error warnings
    // under `*All Errors*` (see [`interaction_error_warnings`]).
    let mut checked = checked;
    let mut parse_warnings = parse_warnings;
    let mut error_warnings: Vec<crate::warnings::Named> = Vec::new();
    #[cfg(feature = "scope")]
    REMOVED_ERROR_WARNING.with(|r| r.borrow_mut().clear());
    if let Some(o) = fatal_warnings(inv, &parse_warnings, &checked) {
        match interaction_error_warnings(inv, &mut parse_warnings, &mut checked) {
            Some(errs) => error_warnings = errs,
            None => return o,
        }
    }

    // ---- typecheck --------------------------------------------------------
    //
    // A `-Werror` whose enabled set holds a benign warning is the one gate
    // that may still be *run past*: everything it stands for is "a warning
    // this build did not raise might have been fatal", and a warning this
    // build *does* raise is fatal for certain.  So the checker runs, and the
    // run ends in exactly one of two ways — 42 with the promoted warnings, or
    // the gate's own 86.  Never 0; see [`werror_promotion`].
    let werror_gate = gate(inv, Stage::TypeCheck);
    let werror_only = werror_gate.is_some() && only_werror_unhonoured(inv);
    if let Some(o) = werror_gate.clone() {
        if !werror_only {
            return o;
        }
    }
    // The whole scopes of this file, should a warning of it have to be
    // printed in one ([`whole_scopes`]): what a scope check takes, kept for
    // the checker to ask with.  A batch run only; an interaction load keeps
    // whole scopes from the start.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    if !inv.ragda.interaction_load {
        let (inv, cmdline) = (inv.clone(), cmdline.clone());
        let (options, path, module) = (importer_options_again.clone(), abs.clone(), module.clone());
        let answers = checked.import_answers.clone();
        WHOLE_SCOPES.with(|w| {
            *w.borrow_mut() = Some(std::rc::Rc::new(move || {
                whole_scopes(&inv, &cmdline, options.clone(), path.as_path(), &module, &answers)
            }))
        });
    }
    // The file's pragma options, as `createInterface`'s `Pragmas opts`
    // compares them across loads (the loaded-file cache).
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    CACHE_PRAGMAS.with(|p| {
        *p.borrow_mut() = (format!("{importer_options_again:?}"), importer_options_again.caching.collapse())
    });
    let (out, tc_warnings) = typecheck(
        inv,
        file,
        &module,
        &mut checked,
        tc_options,
        abs.as_path(),
        &contents,
        &parse_warnings,
    );
    if let Some(gated) = werror_gate {
        return werror_promotion(inv, &tc_warnings).unwrap_or(gated);
    }
    // `Agda.Main.checkFile`'s closing `printAccumulatedWarnings`, plus the
    // per-module block `Imports.reportWarningsForModule` printed before it.
    // A run that succeeds still has to say what it warned about, and the 160
    // `test/Succeed/*.warn` goldens are that stdout; see
    // [`crate::warnings::on_success`], which is also where the reason this
    // cannot turn a pass into a failure is written down.
    // The scope checker's error warnings join the type checker's in
    // `stTCWarnings`: listed with them in the goal buffer's error block, or
    // under the error of a load that then failed.
    let mut tc_warnings = tc_warnings;
    // `nonFatalErrors` is a `Set TCWarning`: `instance Ord TCWarning`
    // (`compare `on` tcWarningRange &&& tcWarningString`), one of each.  All
    // are the loaded file's.
    let mut errs: Vec<(agda_syntax::position::Range, String)> =
        error_warnings.iter().map(|n| (n.range.clone(), crate::warnings::render(n))).collect();
    errs.sort_by(|a, b| a.0.intervals().cmp(b.0.intervals()).then_with(|| a.1.cmp(&b.1)));
    errs.dedup_by(|a, b| a.0.intervals() == b.0.intervals() && a.1 == b.1);
    tc_warnings.extend(error_warnings);
    let out = benign_warnings(inv, &parse_warnings, &checked, &tc_warnings, out);
    // The main module's own report, for an interaction load that checked it
    // to the end (`crate::warnings::settle_module_report`).
    #[cfg(feature = "warnings")]
    let out = match out {
        // `alwaysReportSDoc "warning" 1`: not printed below verbosity 1 at
        // `warning` (the test suites' `-v0`, or the module's own).
        out @ (Outcome::Ok { .. } | Outcome::Goals(_)) if inv.ragda.interaction_load && module_verbosity_at(inv, &["warning"]) < 1 => {
            let _ = crate::warnings::take_module_report();
            out
        }
        out @ (Outcome::Ok { .. } | Outcome::Goals(_)) if inv.ragda.interaction_load => {
            let main = agda_syntax::top_level_module_name::hash_dotted_module_name(&own_dotted(abs.as_path(), &module)).0;
            match crate::warnings::settle_module_report(main) {
                Ok(()) => out,
                Err(why) => Outcome::unsupported(Stage::TypeCheck, why),
            }
        }
        out => {
            let _ = crate::warnings::take_module_report();
            out
        }
    };
    with_error_warnings(out, errs.into_iter().map(|(_, t)| t).collect())
}

/// The error warnings of the scope check (`errorWarnings`,
/// `Interaction/Options/Warnings.hs:166`) in an **interaction** load, which
/// upstream does not abort on: `cmd_load'` runs `typeCheckMain` to the end
/// and `interpret (Cmd_metas norm)` (`InteractionTop.hs:522`) shows them as
/// the `nonFatalErrors` of `getWarningsAndNonFatalErrors`
/// (`BasicOps.hs:873`, `classifyWarnings`) under `*All Errors*`
/// (`test/interaction/Issue639`, `Issue639-2`).  A batch run raises them
/// (`tcWarningsToError`) and is never routed here.
///
/// `Some(rendered)` takes them out of `parse` and `c.warnings` — so that the
/// warnings block does not list them a second time — and lets the load go
/// on; `None` keeps the batch error, which the interaction loader refuses.
///
/// Only the warnings measured to leave the rest of the load as upstream's
/// are let through ([`CONTINUABLE_ERROR_WARNINGS`]); and only one, because
/// several would have to be ordered by `instance Ord TCWarning` among the
/// type checker's own errors.
#[cfg(feature = "scope")]
fn interaction_error_warnings(
    inv: &Invocation,
    parse: &mut Vec<agda_syntax::scope::monad::ScopeWarning>,
    c: &mut Checked,
) -> Option<Vec<crate::warnings::Named>> {
    REMOVED_ERROR_WARNING.with(|r| r.borrow_mut().clear());
    if !inv.ragda.interaction_load {
        return None;
    }
    // `-Werror`: `warnings'` raises an enabled warning on the spot
    // (`typeError' loc $ NonFatalErrors`), and the error warnings are
    // enabled; the load stops with `*Error*`, as the batch run does.
    if inv.agda.pragma_options.warn_to_error {
        return None;
    }
    let all: Vec<_> = parse.iter().chain(c.warnings.iter()).cloned().collect();
    let fatal = crate::warnings::fatal(&all, &inv.agda.pragma_options);
    if fatal.is_empty() || !fatal.iter().all(|w| CONTINUABLE_ERROR_WARNINGS.contains(&w.name)) {
        return None;
    }
    // Listed with their bodies; one this port does not render is not.
    if fatal.iter().any(|w| w.message.is_empty()) {
        return None;
    }
    // `niceDecls`' `partition unsafeDeclarationWarning` under `--safe`: the
    // nicifier's unsafe warnings (`PragmaCompiled`, …) are raised as an
    // error on the spot, and the load stops with `*Error*`.
    if inv.agda.pragma_options.safe
        && all.iter().any(|w| match w.inner() {
            agda_syntax::scope::monad::ScopeWarning::Nicifier(d) => d.is_unsafe(),
            _ => false,
        })
    {
        return None;
    }
    let is_one = |w: &agda_syntax::scope::monad::ScopeWarning| {
        let n = crate::warnings::named(w);
        fatal.iter().any(|f| n.name == f.name && n.range == f.range)
    };
    if parse.iter().any(is_one) {
        // Not a scope checker warning: its highlighting would be the
        // parser's, which refuses (`scope_warning_highlighting`).
        return None;
    }
    // `highlightWarning` still ran for each where it was raised: kept, at
    // its place among the scope checker's warnings, for the load's
    // highlighting.
    let removed: Vec<(usize, agda_syntax::scope::monad::ScopeWarning)> =
        c.warnings.iter().enumerate().filter(|(_, w)| is_one(w)).map(|(i, w)| (i, w.clone())).collect();
    REMOVED_ERROR_WARNING.with(|r| *r.borrow_mut() = removed);
    c.warnings.retain(|w| !is_one(w));
    Some(fatal)
}

#[cfg(feature = "scope")]
thread_local! {
    /// The error warning [`interaction_error_warnings`] took out of the scope
    /// checker's warnings, and its index there: its highlighting is part of
    /// the load's (`highlightWarning`, `test/interaction/HighlightSafePostulate`).
    static REMOVED_ERROR_WARNING: std::cell::RefCell<Vec<(usize, agda_syntax::scope::monad::ScopeWarning)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

#[cfg(not(feature = "scope"))]
fn interaction_error_warnings(
    _inv: &Invocation,
    _parse: &mut Vec<ParseWarn>,
    c: &mut NoChecked,
) -> Option<Vec<crate::warnings::Named>> {
    match *c {}
}

/// [`crate::verbosity_at`] under the main module's own pragmas
/// ([`crate::options::RagdaOptions::module_verbose`]).
#[cfg(feature = "warnings")]
fn module_verbosity_at(inv: &Invocation, key: &[&str]) -> u32 {
    match &inv.ragda.module_verbose {
        Some(v) => {
            let mut i = inv.clone();
            i.agda.pragma_options.verbose = v.clone();
            crate::verbosity_at(&i, key)
        }
        None => crate::verbosity_at(inv, key),
    }
}

/// The scope checker's error warnings after which an interaction load goes
/// on to type check (see [`interaction_error_warnings`]).
///
/// * `SafeFlagPostulate` (`checkAllowedAxiom`): the postulate is still
///   declared as an axiom upstream, as it is here.
/// * `MissingDefinitions`: `niceDeclarations`' `turnLoneSignaturesIntoAxioms`
///   (`Concrete/Definitions.hs:247`) postulates the lone signatures, as
///   `agda_syntax::concrete::definitions` does.
///
/// Not the nicifier's `unsafeDeclarationWarning`s (`SafeFlagNonTerminating`,
/// `SafeFlagTerminating`, …): `niceDecls` raises those as an error on the
/// spot under `--safe`, so the interaction load stops with `*Error*` too
/// (`scripts/load-warnings-oracle.sh`'s `PassSafeNonTerminating`).
#[cfg(feature = "scope")]
const CONTINUABLE_ERROR_WARNINGS: &[&str] = &[
    "SafeFlagPostulate",
    "MissingDefinitions",
    "MissingDataDeclaration",
    "NotAllowedInMutual",
    "PragmaCompiled",
    "UnknownNamesInFixityDecl",
    "UnknownNamesInPolarityPragmas",
    "HiddenNotInArgumentPosition",
    "InstanceNotInArgumentPosition",
    "MacroInLetBindings",
    "AbstractInLetBindings",
    "IllegalDeclarationInDataDefinition",
];

/// An interaction load's outcome with the scope check's error warnings
/// (`errs`, from [`interaction_error_warnings`]) added as `nonFatalErrors`.
///
/// * A clean load becomes `*All Errors*` with no goals.
/// * A load with goals gets them as its `———— Error ———` block, unless it
///   already has non-fatal errors of its own: their order is `instance Ord
///   TCWarning`'s (by range), which this does not reconstruct.
/// * A load that then failed shows the error with its warnings
///   (`prettyInfoError`'s `getAllWarningsOfTCErr`), which is not rendered:
///   refused.
fn with_error_warnings(out: Outcome, errs: Vec<String>) -> Outcome {
    if errs.is_empty() {
        return out;
    }
    match out {
        Outcome::Ok { stdout } => {
            // Nothing for the top-level commands: the loader keeps no state
            // for a load with errors.
            #[cfg(all(feature = "scope", feature = "typecheck"))]
            drop(take_loaded_on_success());
            Outcome::Goals(Box::new(LoadedGoals {
                visible: Vec::new(),
                hidden: Vec::new(),
                interaction_points: Vec::new(),
                warnings: stdout,
                errors: errs,
                constraints_range: agda_syntax::position::Range::None,
                error_warnings: true,
                error_blocks: Vec::new(),
                rerender_warnings: None,
                state: StateCell::default(),
            }))
        }
        // Already merged with the type checker's error warnings
        // ([`benign_warnings`]), or listed under the error of a load that
        // failed after them (`prettyInfoError`).
        o => o,
    }
}

/// Is every option refused at or before the type checker a `-W` row — i.e. is
/// `-Werror` over a benign warning the *only* thing standing between this run
/// and a type check?  See [`honour_benign_warning_flags`], which has already
/// removed the rows that cannot matter.
fn only_werror_unhonoured(inv: &Invocation) -> bool {
    inv.ragda
        .unhonoured
        .iter()
        .filter(|u| u.stage <= Stage::TypeCheck)
        .all(|u| u.detail == crate::options::WARNING_FLAG_UNHONOURED)
}

/// `warnings'` under `-Werror` (`TypeChecking/Warnings.hs:152-167`):
///
/// ```haskell
/// if wError && enabled then pure (Just tcwarn) else …
/// List1.unlessNull (List1.catMaybes merrs) \ errs ->
///   typeError' loc $ NonFatalErrors $ Set1.fromList errs
/// ```
///
/// The type checker's benign warnings that the final mode enables are the
/// rejection, printed under their own `warning: -W[no]Name` headers as
/// `NonFatalErrors` prints them.  `None` when there is none, which leaves the
/// run to the `-W` gate's refusal: a clean run under `-Werror` is not
/// certified, because a warning this build cannot raise may have been due.
///
/// Upstream raises at the *first* such warning and checks nothing after it;
/// this checks on and reports them all.  The verdict is the same rejection.
#[cfg(feature = "warnings")]
fn werror_promotion(inv: &Invocation, tc: &TcWarnings) -> Option<Outcome> {
    use agda_driver::interaction::options::warnings::WarningName;
    let mode = crate::warnings::warning_mode(&inv.agda.pragma_options);
    let promoted: Vec<String> = tc
        .iter()
        .filter(|n| crate::warnings::severity(n.name) == crate::warnings::Severity::Warning)
        // `getAllWarnings` drops `onlyShowIfUnsolved` warnings before
        // `classifyWarnings`; a promoted one would be a rejection upstream
        // does not make only when metas are also unsolved, which is itself a
        // rejection, so dropping it here can only leave the gate's 86.
        .filter(|n| !crate::warnings::only_show_if_unsolved(n.name))
        .filter(|n| WarningName::from_str(n.name).is_some_and(|w| mode.contains(w)))
        .map(crate::warnings::render)
        .collect();
    if promoted.is_empty() {
        return None;
    }
    Some(Outcome::Failed {
        text: promoted.join("\n\n"),
        error: AgdaError::TCMError,
    })
}

#[cfg(not(feature = "warnings"))]
fn werror_promotion(_inv: &Invocation, _tc: &TcWarnings) -> Option<Outcome> {
    None
}

/// The type checker's own warnings, once they have left the `TCState` that
/// recorded them.
///
/// A `Vec` of [`crate::warnings::Named`] where there is a front end to have
/// warnings, and a `Vec` of an uninhabited type where there is not — the
/// `warnings` module is itself `#![cfg(feature = "scope")]`, so its types
/// cannot be named in that build, and the one call site is shared.
#[cfg(feature = "scope")]
type TcWarnings = Vec<crate::warnings::Named>;
#[cfg(not(feature = "scope"))]
type TcWarnings = Vec<std::convert::Infallible>;

#[cfg(feature = "scope")]
thread_local! {
    /// The imports' warning reports of the load being finished, one per
    /// import in cone order (set by `typecheck`, taken by `benign_warnings`).
    static IMPORT_BLOCKS: std::cell::RefCell<Vec<Vec<crate::warnings::ReportEntry>>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// The reports `-j` workers kept for the imports this load answered out
    /// of the images they wrote (`crate::chase::report_of`): in the final
    /// block only.
    static REPORTED_BLOCKS: std::cell::RefCell<Vec<crate::warnings::ReportEntry>> =
        const { std::cell::RefCell::new(Vec::new()) };
    /// Each cone module's own report, by its index in the cone: what a run
    /// that loads the module from its interface prints for it.
    static CONE_REPORTS: std::cell::RefCell<Vec<Vec<crate::warnings::ReportEntry>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// What the interfaces of a module that certified record beside its
/// signature (`crate::iface::Records`): its own warning report, for its
/// import image; and, for the answer of an interaction load that logged its
/// highlighting, `iHighlighting` and every warning of the load.
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
fn interface_records(
    inv: &Invocation,
    input: &std::path::Path,
    parse: &[ParseWarn],
    c: &Checked,
    tc: &[crate::warnings::Named],
    acc: &crate::warnings::Accumulated,
) -> crate::iface::Records {
    // A `-j` worker's module is the import of the run that forked it: a
    // warning raised with no frame of its own carries the importing
    // statement's, as the report of the same module checked in that run's
    // cone does (`crate::chase::import_report`).
    #[cfg(feature = "pragma-options")]
    let own = if crate::chase::is_worker() {
        crate::warnings::module_report(
            &inv.agda.pragma_options,
            parse,
            &c.warnings,
            tc,
            crate::chase::report_call().as_deref(),
        )
    } else {
        acc.own.clone()
    };
    #[cfg(not(feature = "pragma-options"))]
    let own = acc.own.clone();
    let mut records = crate::iface::Records {
        import_report: crate::warnings::encode_report(&own),
        ..Default::default()
    };
    if inv.ragda.interaction_load && inv.ragda.interaction_highlighting {
        if let Some(info) = load_syntax_info(inv, input, c, tc, acc) {
            records.highlighting = info.encode();
            MAIN_VISIT.with(|x| {
                if let Some(v) = x.borrow_mut().as_mut() {
                    v.info = Some(info);
                }
            });
            // The order a load answered from this interface reaches the
            // cone in (`loadDecodedModule`: each import in
            // `iImportedModules` order), every module from its interface.
            let mut roots = c.own_deps.0.clone();
            roots.sort_by_key(|n| agda_syntax::top_level_module_name::hash_dotted_module_name(n).0);
            let order: Vec<crate::warnings::ConeModule> = chase_order(&roots, &c.imported, true)
                .into_iter()
                .filter_map(|k| {
                    let i = &c.imported[k];
                    let p = i.path?;
                    Some((
                        agda_syntax::top_level_module_name::hash_dotted_module_name(&i.name).0,
                        p.as_str().to_owned(),
                        i.text_hash,
                    ))
                })
                .collect();
            records.answer_report = crate::warnings::encode_answer_report(&acc.all, &order);
        }
    }
    records
}

/// `stSyntaxInfo` at the end of this interaction load's check, which
/// `buildInterface` stores as `iHighlighting`: the logged highlighting
/// replayed as the session prints it
/// (`agda_driver::interaction::interaction_top::replay_highlight_log`),
/// plus `warningInfo`, the highlighting of every warning of the load
/// (`Imports.hs:1490-1496`).  `None` when that cannot be had exactly: the
/// log refused, or a warning of the load is one whose highlighting is not
/// known to be empty (`crate::warnings::highlighting_is_empty`).
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
fn load_syntax_info(
    inv: &Invocation,
    input: &std::path::Path,
    c: &Checked,
    tc: &[crate::warnings::Named],
    acc: &crate::warnings::Accumulated,
) -> Option<agda_driver::interaction::highlighting::precise::HighlightingInfo> {
    use agda_driver::interaction::options::warnings::WarningName;
    // An imported module's warning highlights its own file, which is not
    // this one's `iHighlighting` (`printHighlightingInfo` keeps the ranges
    // of the file it is for).
    let imported: Vec<u64> = c
        .imported
        .iter()
        .map(|i| agda_syntax::top_level_module_name::hash_dotted_module_name(&i.name).0)
        .collect();
    if !acc
        .all
        .iter()
        .filter(|e| !e.key.is_some_and(|k| imported.contains(&k)))
        .all(|e| crate::warnings::highlighting_is_empty(&e.name))
    {
        return None;
    }
    // The type checker's, rendered or not: each enabled one is in the
    // state's warnings.
    let enabled = crate::warnings::warning_mode(&inv.agda.pragma_options);
    if tc.iter().any(|n| {
        WarningName::from_str(n.name).is_some_and(|w| enabled.contains(w))
            && !crate::warnings::highlighting_is_empty(n.name)
    }) {
        return None;
    }
    let mut logged = None;
    crate::typecheck::with_highlighting(|l| {
        logged = Some((l.refused.is_some(), l.scope_warnings.clone(), l.events.clone()));
    });
    let (refused, scope_warnings, events) = logged?;
    if refused {
        return None;
    }
    // Read as the session reads it for the token highlighting it prints:
    // `readTextFile`, so a BOM is stripped and line endings are converted.
    let text = agda_utils::utf8::decode_text(&std::fs::read(input).ok()?)?;
    let tokens = agda_driver::interaction::interaction_top::generate_token_info_from_source(
        inv.agda.md_only_agda_blocks,
        &input.to_string_lossy(),
        &text,
    )?;
    // As a first load computes it.  A reload that took declarations from
    // the loaded-file cache has their states' `stSyntaxInfo` in place of
    // theirs, and their tokens merged at the end rather than in their
    // chunks: the same ranges with the same aspects merged again, which
    // leaves the map as it was.
    let (_, info, _) = agda_driver::interaction::interaction_top::replay_highlight_log(
        &scope_warnings,
        &events,
        tokens,
        true,
        agda_driver::interaction::loaded_file_cache::CacheRun::new(
            false,
            &agda_driver::interaction::loaded_file_cache::FileCache::Nothing,
        ),
    );
    Some(info)
}

/// The order in which `getInterface` reaches the modules of `imported`
/// (indices into it), starting from `roots`, the importing module's direct
/// imports: which is the order their warning reports are printed in.
///
/// Each module once, at its first visit.  One loaded from its interface
/// (`loadInterfaceFile`, or every module when `all_loaded`) reports at once
/// and then reaches its own imports, in `iImportedModules` order, which is
/// `Ord TopLevelModuleName`'s: by the module name's hash
/// (`TopLevelModuleName/Boot.hs:54`).  One checked from source reaches its
/// imports in the order its scope check met them, and reports after them.
/// A module no root reaches comes last, in cone order.
#[cfg(feature = "scope")]
fn chase_order(roots: &[String], imported: &[crate::imports::Imported], all_loaded: bool) -> Vec<usize> {
    fn by_hash(names: &[String]) -> Vec<&String> {
        let mut v: Vec<&String> = names.iter().collect();
        v.sort_by_key(|n| agda_syntax::top_level_module_name::hash_dotted_module_name(n).0);
        v
    }
    fn visit(
        name: &str,
        imported: &[crate::imports::Imported],
        index: &std::collections::HashMap<&str, usize>,
        all_loaded: bool,
        seen: &mut Vec<bool>,
        out: &mut Vec<usize>,
    ) {
        let Some(&k) = index.get(name) else { return };
        if seen[k] {
            return;
        }
        seen[k] = true;
        let m = &imported[k];
        if all_loaded || m.from_image.is_some() {
            out.push(k);
            for d in by_hash(&m.deps) {
                visit(d, imported, index, all_loaded, seen, out);
            }
        } else {
            for d in &m.deps {
                visit(d, imported, index, all_loaded, seen, out);
            }
            out.push(k);
        }
    }
    let mut index = std::collections::HashMap::new();
    for (k, m) in imported.iter().enumerate() {
        index.entry(m.name.as_str()).or_insert(k);
    }
    let mut seen = vec![false; imported.len()];
    let mut out = Vec::with_capacity(imported.len());
    for r in roots {
        visit(r, imported, &index, all_loaded, &mut seen, &mut out);
    }
    for (k, s) in seen.iter().enumerate() {
        if !s {
            out.push(k);
        }
    }
    out
}

/// The `LibraryWarning`s of the load (`crate::libraries::LibWarned`), as the
/// main module's warnings.
///
/// A library file is read, and its warnings raised, once per load
/// (`stLibCache`; `parseLibFiles` raises nothing for a cached file):
///
/// * by `setLibraryPaths`, with no range: the batch run's
///   `setCommandLineOptions` reads the working directory's project file
///   (and the installed libraries) before anything is parsed, and an
///   interaction load's `cmd_load'` reads them after parsing the main file;
/// * by `parseSource`'s `getAgdaLibFiles` for a source file, under
///   `setCurrentRange (beginningOfFile rf)` (`Imports.hs:206-210`): the
///   warning is at the file's first character, and is that module's.
///
/// So a range-less warning about a library file a parse also read is the
/// cached second read's, which raises nothing.  One raised by an imported
/// module's parse belongs to that module's report and interface, which this
/// port does not carry: `Err`.  `LibraryWarning`'s highlighting is empty
/// (`Generate.hs:509`).
#[cfg(all(feature = "libraries", feature = "warnings", feature = "scope"))]
fn library_warnings(inv: &Invocation, input: &std::path::Path) -> Result<Vec<crate::warnings::Named>, String> {
    use agda_driver::interaction::options::warnings::WarningName;
    let ws = crate::libraries::take_library_warnings();
    if ws.is_empty() {
        return Ok(Vec::new());
    }
    let canon = |p: &std::path::Path| std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf());
    let main = canon(input);
    let parsed: Vec<Option<std::path::PathBuf>> =
        ws.iter().filter(|w| w.file.is_some()).map(|w| w.lib.clone()).collect();
    let main_range = || {
        use agda_syntax::position::{Range, RangeFile, SrcFile};
        agda_utils::AbsolutePath::new(&main).ok().map_or(Range::None, |path| {
            Range::beginning_of_file(SrcFile::register(RangeFile { path, name: None }))
        })
    };
    let enabled = crate::warnings::warning_mode(&inv.agda.pragma_options).contains(WarningName::LibUnknownField);
    let mut out: Vec<crate::warnings::Named> = Vec::new();
    let mut seen: Vec<(bool, String)> = Vec::new();
    for w in ws {
        let range = match &w.file {
            Some(f) if canon(f) == main => main_range(),
            Some(f) => {
                return Err(format!(
                    "the library file read for the imported module {} raised a warning ({}), which \
                     belongs to that module's report and interface, and is not carried here",
                    f.display(),
                    w.text
                ))
            }
            None if parsed.contains(&w.lib) => continue,
            None => agda_syntax::position::Range::None,
        };
        if !enabled || seen.contains(&(w.file.is_some(), w.text.clone())) {
            continue;
        }
        seen.push((w.file.is_some(), w.text.clone()));
        out.push(crate::warnings::Named { name: w.name, range, message: w.text, context: None, deferred: false });
    }
    Ok(out)
}

/// Put each imported module's warning report among an interaction load's
/// running info, where upstream prints it (`reportWarningsForModule`'s
/// `alwaysReportSDoc "warning" 1`, `Imports.hs:1104`): at the
/// [`crate::imports::ReportEvent`]s the load noted.  A module read from its
/// interface reports what the interface recorded (`Imports.hs:1059`); one
/// checked reports what its check raised ([`CONE_REPORTS`]).  Each report
/// keeps the warnings of its own file only.
///
/// `Err` when the reports cannot be placed faithfully:
///
/// * an enabled warning of the cone belongs to no import (`unowned`), so
///   no report or list would carry it;
/// * the load failed inside an import (`error_in_import`): upstream stops
///   there, and the modules this port went on to scope check, and their
///   reports, are not upstream's;
/// * the running info holds a message other than `chaseMsg`'s: this port
///   type checks the cone after scope checking all of it, so such a
///   message (a `-v` trace of an import's check) is not where upstream
///   prints it relative to the reports.
#[cfg(feature = "scope")]
fn place_import_reports(
    inv: &Invocation,
    c: &Checked,
    error_in_import: bool,
    unowned: &[&str],
) -> Result<(), String> {
    use crate::imports::ReportEvent;
    let events = crate::imports::take_report_events();
    let cone_reports = CONE_REPORTS.with(|b| b.borrow().clone());
    let mut placed: Vec<(usize, String)> = Vec::new();
    for (pos, ev) in events {
        let (name, entries) = match ev {
            ReportEvent::Read { name, report } => (name, report),
            ReportEvent::Checked { name } => {
                let Some(k) = c.imported.iter().position(|i| i.name == name && i.from_image.is_none()) else {
                    continue;
                };
                let entries = cone_reports.get(k).cloned().unwrap_or_default();
                (name, entries)
            }
        };
        let key = agda_syntax::top_level_module_name::hash_dotted_module_name(&name).0;
        if let Some(msg) = crate::warnings::report_message(&entries, key)? {
            placed.push((pos, msg));
        }
    }
    if !unowned.is_empty() {
        return Err(format!(
            "an imported module raised a warning ({unowned:?}) that no module's report \
             (reportWarningsForModule) is known to hold"
        ));
    }
    if module_verbosity_at(inv, &["warning"]) < 1 || placed.is_empty() {
        return Ok(());
    }
    if error_in_import {
        return Err("the load failed inside an imported module after an import warned; the \
                    imports upstream reaches before it stops, and their warning reports, are \
                    not reproduced"
            .to_owned());
    }
    if crate::running_info_kinds().iter().any(|k| *k != crate::InfoKind::Chase) {
        return Err("an imported module's warning report goes among running info other than \
                    the chase messages, which this port does not print where upstream does"
            .to_owned());
    }
    crate::insert_running_reports(placed);
    Ok(())
}

/// [`crate::warnings::on_success`], with the [`Checked`] unwrapped.
#[cfg(feature = "scope")]
fn benign_warnings(
    inv: &Invocation,
    parse: &[ParseWarn],
    c: &Checked,
    tc: &[crate::warnings::Named],
    out: Outcome,
) -> Outcome {
    // A load with goals still reports what it warned about, alongside them
    // (`Info_AllGoalsWarnings`); the same renderer computes the text.
    if let Outcome::Goals(mut g) = out {
        // `on_success` drops the `onlyShowIfUnsolved` warnings, as an
        // exit-0 run must; a load with goals has unsolved metas, so
        // `getAllWarnings` keeps them, and that list is not what
        // `on_success` computes.
        if tc.iter().any(|n| crate::warnings::only_show_if_unsolved(n.name)) {
            return Outcome::unsupported(
                Stage::TypeCheck,
                "the module has goals and raised a warning shown only while metas \
                 are unsolved (onlyShowIfUnsolved), which the warnings block omits"
                    .to_owned(),
            );
        }
        // An interaction load lists its imports' warnings too
        // (`getAllWarnings AllWarnings`, every module's).
        let (imports, reported) = if inv.ragda.interaction_load {
            (
                IMPORT_BLOCKS.with(|b| b.borrow().clone()),
                REPORTED_BLOCKS.with(|b| b.borrow().clone()),
            )
        } else {
            (Vec::new(), Vec::new())
        };
        if let Outcome::Ok { stdout } = crate::warnings::on_success_with_imports(
            &inv.agda.pragma_options,
            parse,
            &c.warnings,
            tc,
            &imports,
            &reported,
            Outcome::Ok {
                stdout: String::new(),
            },
        ) {
            g.warnings = stdout;
        }
        #[cfg(feature = "warnings")]
        if inv.ragda.interaction_load {
            g.rerender_warnings = Some(RerenderWarnings(crate::warnings::goals_warnings_rerender(
                &inv.agda.pragma_options,
                parse,
                &c.warnings,
                tc,
                &imports,
                &reported,
            )));
        }
        // The error warnings the load recorded and went on from
        // (`crate::typecheck`'s excused rows), in the same `———— Error ———`
        // block as the unsolved constraints: one `Set TCWarning`, in `Ord
        // TCWarning` order (by range, then by the rendered text), where the
        // range-less `[UnsolvedConstraints]` comes first.
        // The three unsolved warnings are not among them: the block's
        // `[UnsolvedConstraints]` is rendered from the live state above, and
        // `rules::decl::check_solved`'s per-declaration `UnsolvedMetaVariables`
        // is this port's own (the metas are the hidden goals).
        let errs: Vec<&crate::warnings::Named> = tc
            .iter()
            .filter(|n| crate::warnings::severity(n.name) == crate::warnings::Severity::Error)
            .filter(|n| {
                !matches!(
                    n.name,
                    "UnsolvedMetaVariables" | "UnsolvedInteractionMetas" | "UnsolvedConstraints"
                )
            })
            .collect();
        if let Some(n) = errs.iter().find(|n| n.message.is_empty()) {
            return Outcome::unsupported(
                Stage::TypeCheck,
                format!(
                    "the module has goals and recorded the error warning {}, whose body is \
                     not rendered",
                    n.name
                ),
            );
        }
        let mut blocks: Vec<(agda_syntax::position::Range, String)> = errs
            .into_iter()
            .map(|n| (n.range.clone(), crate::warnings::render(n)))
            .collect();
        if !blocks.is_empty() {
            g.error_blocks = blocks.clone();
            // The `[UnsolvedConstraints]` block takes its place by its range
            // (`getRange cs`) like the others.
            blocks.extend(g.errors.drain(..).map(|b| (g.constraints_range.clone(), b)));
            blocks.sort();
            blocks.dedup();
            g.errors.extend(blocks.into_iter().map(|(_, b)| b));
            g.error_warnings = true;
        }
        return Outcome::Goals(g);
    }
    let imports = IMPORT_BLOCKS.with(|b| std::mem::take(&mut *b.borrow_mut()));
    let reported = REPORTED_BLOCKS.with(|b| std::mem::take(&mut *b.borrow_mut()));
    // An interaction load that failed shows its warnings in the error
    // buffer, under the error (`prettyInfoError`), not before it on stdout.
    if inv.ragda.interaction_load {
        if let Outcome::Failed { text, error } = out {
            match crate::warnings::interaction_error_warnings(
                &inv.agda.pragma_options,
                parse,
                &c.warnings,
                tc,
                &imports,
                &reported,
            ) {
                Ok(ws) => INTERACTION_ERROR_WARNINGS.with(|w| *w.borrow_mut() = ws),
                Err(why) => return Outcome::unsupported(Stage::TypeCheck, why),
            }
            return Outcome::Failed { text, error };
        }
    }
    crate::warnings::on_success_with_imports(&inv.agda.pragma_options, parse, &c.warnings, tc, &imports, &reported, out)
}

thread_local! {
    /// The main file's `(optShowImplicit, optShowIrrelevant)`, once its
    /// pragma options are read.
    static LOAD_PRAGMA_STATUS: std::cell::Cell<Option<(bool, bool)>> = const { std::cell::Cell::new(None) };
}

/// Take (and clear) the main file's show flags (see [`LOAD_PRAGMA_STATUS`]),
/// as an error escaping a reflected `toAbstract_` left them
/// (`agda_tc::reflection::to_abstract::leaked_show_all`).
pub fn take_load_pragma_status() -> Option<(bool, bool)> {
    let s = LOAD_PRAGMA_STATUS.with(|p| p.take());
    #[cfg(feature = "typecheck")]
    let s = match agda_tc::reflection::to_abstract::take_leaked_show_all() {
        Some(b) => s.map(|_| (b, b)),
        None => s,
    };
    s
}

thread_local! {
    /// The scope checker's warnings when it stopped on an error, for
    /// [`scope_failure_text`].
    static SCOPE_FAILURE_WARNINGS: std::cell::RefCell<Option<Vec<agda_syntax::scope::monad::ScopeWarning>>> =
        const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// The range of the last error raised before type checking (a scope
    /// error, [`scope_diagnostic`], or an import or option error,
    /// [`note_raised_range`]), with its intervals, for the interaction
    /// load's error highlighting (`errorHighlighting'` paints `rToR r`).
    static SCOPE_ERROR_RANGE: std::cell::RefCell<Option<agda_syntax::position::Range>> = const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// [`agda_syntax::scope::monad::ScopeError::extra_error_ranges`] of the
    /// last scope error rendered.
    static SCOPE_ERROR_EXTRA: std::cell::RefCell<Vec<agda_syntax::position::Range>> =
        const { std::cell::RefCell::new(Vec::new()) };
}


/// Record `r` as the range the error being raised carries (`getRange e`),
/// with its intervals; the header prints only its outer bounds.
pub(crate) fn note_raised_range(r: &agda_syntax::position::Range) {
    SCOPE_ERROR_RANGE.with(|x| *x.borrow_mut() = Some(r.clone()));
}

thread_local! {
    /// `highlightWarning`'s highlighting of the warnings a load that stopped
    /// on a scope error raised before it, one builder per warning; `Err` when
    /// one's is not ported.
    static SCOPE_FAILURE_HIGHLIGHTING: std::cell::RefCell<Option<ScopeWarningHighlighting>> =
        const { std::cell::RefCell::new(None) };
}

/// One highlighting builder per warning, or why they cannot be given.
pub type ScopeWarningHighlighting =
    Result<Vec<Vec<(agda_syntax::position::Range, agda_syntax::common::aspect::Aspects)>>, String>;

/// Take (and clear) [`SCOPE_FAILURE_HIGHLIGHTING`].
pub fn take_scope_failure_highlighting() -> Option<ScopeWarningHighlighting> {
    SCOPE_FAILURE_HIGHLIGHTING.with(|h| h.borrow_mut().take())
}

/// Take (and clear) the range of the last error noted.
pub fn take_scope_error_range() -> Option<agda_syntax::position::Range> {
    SCOPE_ERROR_EXTRA.with(|r| r.borrow_mut().clear());
    SCOPE_ERROR_RANGE.with(|r| r.borrow_mut().take())
}

thread_local! {
    /// The warnings of the last interaction load that failed, for its error
    /// buffer: [`crate::warnings::interaction_error_warnings`].
    static INTERACTION_ERROR_WARNINGS: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Take (and clear) the warnings the last failed interaction load listed
/// with its error.
pub fn take_interaction_error_warnings() -> Option<String> {
    INTERACTION_ERROR_WARNINGS.with(|w| w.borrow_mut().take())
}

#[cfg(not(feature = "scope"))]
fn benign_warnings(
    _inv: &Invocation,
    _parse: &[ParseWarn],
    c: &NoChecked,
    _tc: &[std::convert::Infallible],
    _out: Outcome,
) -> Outcome {
    match *c {}
}

/// The importer options [`run`] computes for the file `input` declaring `m`
/// (its library's `flags:`, the command line, its own `OPTIONS`), or `None`
/// when they do not read: the root of a `-j` worker's session
/// (`crate::chase`), which is that file's resolver.
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
pub(crate) fn importer_options_of(
    cmdline: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
) -> Option<ImporterOptions> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
    let lib_pragmas = crate::libraries::with_lib_cache(|lib_cache| {
        crate::libraries::library_options(cmdline.agda.use_libs, &cwd, input, lib_cache)
    })
    .ok()?;
    let opts = crate::pragma::read(cmdline, &lib_pragmas, m).ok()?;
    Some(importer_options(&opts))
}

/// A `-j` worker's `getStoredInterface` for its own module: the identity of
/// the module's import image when an importer of it would load that image
/// now, as [`scope_check`]'s resolver would ask (the command line's
/// invocation, the primitive modules imported first).  `None` means check it.
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
fn own_import_image(
    inv: &Invocation,
    cmdline: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
    importer_options: &ImporterOptions,
) -> Option<u64> {
    use agda_syntax::concrete::name::IsNoName;
    let dotted = if m.name.is_no_name() { root_name_module(input) } else { m.name.to_string() };
    let mut imports = crate::imports::FileImports::certifying(
        &inv.agda.include_paths,
        input,
        &m.name,
        cmdline,
        importer_options.clone(),
    );
    imports.import_primitive_modules(importer_options.opt_load_primitives(), primitive_module_kind(input));
    imports.probe_image(&dotted, input)
}

/// `getStoredInterface` for the main module of an interaction load
/// (`Imports.hs:851`): whether the module's import image is one an importer
/// of it would load now, as [`own_import_image`] asks it.
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
fn main_import_image_current(
    inv: &Invocation,
    cmdline: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
    importer_options: &ImporterOptions,
) -> bool {
    use agda_syntax::concrete::name::IsNoName;
    let dotted = if m.name.is_no_name() { root_name_module(input) } else { m.name.to_string() };
    let mut imports = crate::imports::FileImports::certifying(
        &inv.agda.include_paths,
        input,
        &m.name,
        cmdline,
        importer_options.clone(),
    );
    imports.import_primitive_modules(importer_options.opt_load_primitives(), primitive_module_kind(input));
    imports.probe_own_image(&dotted, input).is_some()
}

/// What an interaction load answered from the module's interface leaves for
/// the interaction loader ([`take_replayed`]).
#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
pub struct ReplayedLoad {
    /// `iHighlighting`.
    pub info: agda_driver::interaction::highlighting::precise::HighlightingInfo,
    /// The file of the module and of each module of its cone.
    pub module_paths: Vec<(
        agda_syntax::top_level_module_name::TopLevelModuleName<()>,
        agda_utils::AbsolutePath,
    )>,
    /// `(optShowImplicit, optShowIrrelevant)` of the module's options.
    pub show: (bool, bool),
    /// `hashText` of the module's source as read (`iSourceHash`).
    pub text_hash: u64,
    /// The file of each module of its cone, with `hashText` of its text as
    /// read.
    pub import_hashes: Vec<(std::path::PathBuf, u64)>,
    /// Each module of the cone in the order loading the answer reaches it,
    /// with `hashText` of its text and its own warning report, if it
    /// prints one (`loadInterfaceFile`, `Imports.hs:1059`).
    pub import_reports: Vec<(std::path::PathBuf, u64, Option<String>)>,
}

#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
thread_local! {
    static REPLAYED: std::cell::RefCell<Option<ReplayedLoad>> = const { std::cell::RefCell::new(None) };
}

/// Whether the last [`run`] answered an interaction load from the module's
/// interface ([`take_replayed`] has it).
#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
pub fn replayed_pending() -> bool {
    REPLAYED.with(|r| r.borrow().is_some())
}

/// The interface the last [`run`] answered an interaction load from, if it
/// did.
#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
pub fn take_replayed() -> Option<ReplayedLoad> {
    REPLAYED.with(|r| r.borrow_mut().take())
}

#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
thread_local! {
    /// The last [`run`], an interaction load, stopped where upstream's
    /// `getStoredInterface` answers the main module from its interface: the
    /// module's import image is current, and no answer records its
    /// `iHighlighting`.  Nothing was checked or reported.  With what the
    /// session holds decoded once the interface is loaded (the module and
    /// its cone, `storeDecodedModule`).
    static NEEDS_ANSWER: std::cell::RefCell<Option<crate::imports::DecodedSnapshot>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether the last [`run`] stopped for want of an answer to replay
/// ([`NEEDS_ANSWER`]), with what loading the interface decodes; clears it.
#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
pub fn take_needs_answer() -> Option<crate::imports::DecodedSnapshot> {
    NEEDS_ANSWER.with(|n| n.borrow_mut().take())
}

/// `getStoredInterface` for the main module of an interaction load
/// (`Imports.hs:1157-1173`): when the module's interface is current,
/// `mergeInterface` and `highlightFromInterface` instead of a check.
///
/// Only an answer the writing interaction load completed is believed: the
/// one that records `iHighlighting` (`crate::iface::Records`), with every
/// warning of that load (`iWarnings`) beside it, and only when every
/// definition site in it names a module whose file is known now.  Anything
/// else is `None`, and the module is checked, as before.  The verdict is the
/// certificate's, exactly as for [`cached_interface`].
///
/// # Deviation from the Haskell original
///
/// Upstream's every interface holds `iHighlighting`, whoever wrote it.  Here
/// only an interaction load that logs its highlighting computes it, so the
/// answer a batch run wrote has none, and the first interaction load after
/// it checks the module (and writes an answer that has).  The cost is that
/// one check; a batch run does not pay for highlighting it never prints.
#[cfg(all(feature = "typecheck", feature = "warnings", feature = "scope"))]
fn replayed_interface(
    inv: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
    source: &str,
    opts: &TcOptions,
    importer_options: &ImporterOptions,
) -> Option<Outcome> {
    use crate::typecheck::Verdict;
    use agda_driver::interaction::highlighting::precise::HighlightingInfo;
    let loaded = match crate::iface::load(inv, input, &m.name, source, opts) {
        Err(stale) => {
            crate::trace(inv, &format!("import.iface: {}", stale.reason()));
            return None;
        }
        Ok(l) => l,
    };
    if !matches!(loaded.verdict, Verdict::Checked(_)) {
        return None;
    }
    let info = HighlightingInfo::decode(loaded.highlighting.as_deref()?)?;
    let (report, order) = match loaded.report.as_deref() {
        None => (Vec::new(), None),
        Some(b) => crate::warnings::decode_answer_report(b)?,
    };
    // The cone's own reports (`loadDecodedModule` reaching each import,
    // which `loadInterfaceFile` reports as it is read), in the order the
    // answer recorded; none for a module the session holds decoded.  An
    // answer that lists an import's warning and records no order cannot
    // say where they go.
    let main_key = agda_syntax::top_level_module_name::hash_dotted_module_name(&own_dotted(input, m)).0;
    let mut import_reports: Vec<(std::path::PathBuf, u64, Option<String>)> = Vec::new();
    match &order {
        Some(order) => {
            for (k, p, h) in order {
                let p = std::path::PathBuf::from(p);
                let msg = if crate::imports::decoded_source(&p, *h) || module_verbosity_at(inv, &["warning"]) < 1 {
                    None
                } else {
                    match crate::warnings::report_message(&report, *k) {
                        Ok(m) => m,
                        Err(why) => {
                            crate::trace(inv, &format!("import.iface: {why}"));
                            return None;
                        }
                    }
                };
                import_reports.push((p, *h, msg));
            }
        }
        None if report.iter().any(|e| e.key.is_some_and(|k| k != main_key)) => {
            crate::trace(inv, "import.iface: the answer lists an import's warning but records no cone order");
            return None;
        }
        None => {}
    }
    let tlm = |s: &str| agda_syntax::top_level_module_name::TopLevelModuleName {
        range: (),
        id: agda_syntax::top_level_module_name::hash_dotted_module_name(s),
        parts: agda_syntax::top_level_module_name::parts_from_dotted(s),
        inferred: false,
    };
    let mut module_paths = vec![(tlm(&own_dotted(input, m)), agda_utils::AbsolutePath::new(input).ok()?)];
    for (name, p, _) in &loaded.cone_paths {
        if let Ok(a) = agda_utils::AbsolutePath::new(p) {
            module_paths.push((tlm(name), a));
        }
    }
    if info.to_list().iter().any(|(_, a)| {
        a.definition_site.as_ref().is_some_and(|d| !module_paths.iter().any(|(n, _)| *n == d.module))
    }) {
        crate::trace(inv, "import.iface: a definition site of the interface names a module with no file");
        return None;
    }
    crate::trace(
        inv,
        &format!(
            "import.iface: loaded {} for the interaction load",
            crate::iface::show(&crate::iface::path_for(input))
        ),
    );
    // `loadInterfaceFile`'s `reportWarningsForModule x $ iWarnings i`
    // (`Imports.hs:1057`).  The recorded list is every warning of the
    // writing load, its imports' included; the report keeps those of its
    // file.
    // `alwaysReportSDoc "warning" 1`, as for a checked module.
    crate::warnings::set_module_own(if module_verbosity_at(inv, &["warning"]) < 1 { Vec::new() } else { report.clone() });
    if let Err(why) = crate::warnings::settle_module_report(
        agda_syntax::top_level_module_name::hash_dotted_module_name(&own_dotted(input, m)).0,
    ) {
        crate::trace(inv, &format!("import.iface: {why}"));
        return None;
    }
    // `parseSource` reads the project's library file afresh
    // (`resetState` emptied `stLibCache`), so `libToTCM` raises its
    // warnings again (`TypeChecking/Monad/Options.hs:131`).  They are
    // `iWarnings` too (`isSourceCodeWarning`), so `getAllWarnings`'s set
    // and the report hold each once when the answer recorded it; a warning
    // the answer did not record is checked for instead.
    #[cfg(feature = "libraries")]
    {
        let saved = crate::libraries::take_library_warnings();
        crate::libraries::restore_library_warnings(saved.clone());
        let recorded = |w: &crate::warnings::Named| {
            let at_main = !matches!(w.range, agda_syntax::position::Range::None);
            report.iter().any(|e| {
                e.name == w.name && e.text.ends_with(&w.message) && (e.key == Some(main_key)) == at_main
            })
        };
        match library_warnings(inv, input) {
            Ok(ws) if ws.iter().all(recorded) => {}
            Ok(_) => {
                crate::libraries::restore_library_warnings(saved);
                crate::trace(inv, "import.iface: a library file warning the answer did not record");
                return None;
            }
            Err(why) => {
                crate::libraries::restore_library_warnings(saved);
                crate::trace(inv, &format!("import.iface: {why}"));
                return None;
            }
        }
    }
    let f = print_flags_of(importer_options);
    crate::warnings::set_interaction_warnings(crate::warnings::interaction_rendering(&report));
    REPLAYED.with(|r| {
        *r.borrow_mut() = Some(ReplayedLoad {
            info,
            module_paths,
            show: (f.show_implicit, f.show_irrelevant),
            text_hash: agda_utils::hash::hash_text(source),
            import_hashes: loaded.cone_paths.iter().map(|(_, p, h)| (p.clone(), *h)).collect(),
            import_reports,
        })
    });
    Some(Outcome::Ok { stdout: String::new() })
}

/// `getStoredInterface`: answer for this file out of its `.agdai`, or not.
///
/// `Some` means the interface was believed and the run is over; the verdict it
/// carries is a `Verdict::Checked` built by `crate::typecheck::verdict_from_interface`
/// out of a certificate the *writing* run issued, never one manufactured here.
/// `None` means the module is checked, and `-v1` says why.
#[cfg(all(feature = "typecheck", feature = "warnings"))]
fn cached_interface(
    inv: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
    source: &str,
    opts: &TcOptions,
) -> Option<Outcome> {
    use crate::typecheck::Verdict;
    match crate::iface::load(inv, input, &m.name, source, opts) {
        Err(stale) => {
            crate::trace(inv, &format!("import.iface: {}", stale.reason()));
            None
        }
        Ok(loaded) => {
            // The certificate is still the reason for exit 0 and `-v1` still
            // prints it — but it prints the rows the *original* check recorded,
            // which is the only honest thing a warm run can show.
            match loaded.verdict {
                Verdict::Checked(cert) => {
                    crate::trace(
                        inv,
                        &format!(
                            "import.iface: loaded {} ({} definition(s), {} bytes)",
                            crate::iface::show(&crate::iface::path_for(input)),
                            loaded.definitions,
                            loaded.bytes
                        ),
                    );
                    for row in cert.rows() {
                        crate::trace(inv, &format!("post-pass {row} (from the interface)"));
                    }
                    // `reportWarningsForModule`, replayed.
                    //
                    // This used to be `String::new()` unconditionally, on the
                    // stated grounds that "both print nothing: this build
                    // renders no scope warning and an interface records none".
                    // The first half stopped being true when
                    // `crate::warnings::on_success` landed: of the 142
                    // `test/Succeed` modules that get an interface, 11 print a
                    // warning block cold and printed nothing warm.
                    //
                    // The bytes are the *cold run's own*, taken out of the
                    // `WARNINGS` section rather than re-rendered here, so warm
                    // and cold cannot disagree about rendering -- there is only
                    // one rendering. See `agda_tc::serialise::Provenance`.
                    Some(Outcome::Ok {
                        stdout: loaded.warnings,
                    })
                }
                // Unreachable by construction: `iface::load` returns `Stale`
                // for every path that does not end in a certificate. Written
                // as an exhaustive match rather than an `unreachable!` so that
                // a future variant of `Verdict` has to be decided here.
                Verdict::Error { .. } | Verdict::Unsupported(_) | Verdict::Goals(_) => None,
            }
        }
    }
}

#[cfg(not(all(feature = "typecheck", feature = "warnings")))]
fn cached_interface(
    _inv: &Invocation,
    _input: &std::path::Path,
    _m: &ParsedModule,
    _source: &str,
    _opts: &TcOptions,
) -> Option<Outcome> {
    None
}

/// The pragma options as `agda-tc` reads them, when there is an `agda-tc`.
///
/// A type alias rather than a `#[cfg]` on the parameter, so that the threading
/// through [`run`] is one shape in every build.
#[cfg(feature = "typecheck")]
pub type TcOptions = agda_tc::monad::PragmaOptions;
/// See the other arm; without the type checker there is nothing to configure.
#[cfg(not(feature = "typecheck"))]
pub type TcOptions = ();

/// `checkOptionsCompatible`'s `current`: the importing module's own
/// `PragmaOptions`, as `crate::imports` compares an imported module's against.
///
/// A type alias for the same reason [`TcOptions`] is one, and it lives here
/// rather than in `crate::imports` because [`file_options`] produces it and
/// `crate::imports` is behind the `scope` feature while this module is not.
/// Without `pragma-options` there is no `agda-driver` record to compare and
/// `crate::imports::options_compatible` is trivially true — which costs
/// nothing, because without it no module is certifiable at all.
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
pub type ImporterOptions = agda_driver::interaction::options::PragmaOptions;
/// See the other arm.
#[cfg(not(all(feature = "pragma-options", feature = "typecheck")))]
pub type ImporterOptions = ();

/// An `import` whose module could not be loaded, turned into the verdict it
/// deserves.
///
/// The reason [`crate::imports`] recorded decides which of the two it is, and
/// the distinction is the whole point:
///
/// * **the program's fault** — the imports form a cycle
///   (`CyclicModuleDependency`) or a name check fails.  Agda rejects these
///   too, so we exit 42 with its `ErrorName`.  A module that is not on the
///   include path (`FileNotFound`) is reported where the chase stops at it
///   (`crate::imports::FileImports::stop_at_file_not_found`); one that
///   reaches this function did not stop it, so is refused.
/// * **ours** — the module was found but we could not parse or scope-check it,
///   or the chain got too deep for the loader.  Saying `FileNotFound` there
///   would be a wrong answer dressed as a right one, so it is `Unsupported`.
///
/// Either way it is not `Ok`.
#[cfg(feature = "scope")]
fn unloadable_imports(inv: &Invocation, c: &Checked) -> Option<Outcome> {
    if let Some(d) = first_import_error(
        inv,
        &c.import_failures,
        &c.import_failure_at,
        &c.unresolved_imports,
        &c.import_scope_errors,
        &c.cone,
    ) {
        return Some(Outcome::failed(d));
    }
    unloadable_imports_(&c.import_failures, &c.import_failure_ranges, &c.unresolved_imports)
}

/// The error upstream's import chase stops at, when this build can tell
/// which it is and that it is an Agda error rather than a gap of the port's.
///
/// `getInterface` checks each import in full (scope, types, post-passes)
/// from inside the importer's `scopeCheckImport`, in the order the imports
/// are met, and the first error it raises ends the run
/// (`Agda.Interaction.Imports`).  This build's chase goes the same way and
/// in the same order but carries on past a module that fails to load, so of
/// all the failures it collects the one upstream reports is the **first**,
/// unless a module checked in full before it was rejected already.  So, with
/// `k` the number of modules loaded when the first failure was recorded:
///
/// * the first of `imported[..k]` that is not clean, if it is a type error
///   of its own, is the answer ([`crate::typecheck::ConePrefix::Error`]);
/// * if all of `imported[..k]` are clean and the failure is the module's own
///   scope error ([`crate::imports::ImportScopeError`]), that is the answer;
/// * anything else — a module of the prefix refused or not checked here, a
///   failure that is this port's (an unparsed or unsupported construct, a
///   refused front end) — is `None`, and the caller decides as before,
///   which for a failure of the port's is exit 86.
///
/// Under `-j` upstream's `chaseModule` waits for **all** of a module's
/// imports before it checks the module, and re-throws the first error in
/// that order, which is this order but for one case: a scope error raised
/// before some of the module's own imports were reached, one of which may
/// fail.  That case is `None`.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn first_import_error(
    inv: &Invocation,
    failures: &[(String, String)],
    failure_at: &[usize],
    unresolved: &[agda_syntax::scope::monad::UnresolvedImport],
    scope_errors: &std::collections::HashMap<String, crate::imports::ImportScopeError>,
    cone: &crate::imports::EarlyCone,
) -> Option<Diagnostic> {
    use crate::typecheck::ConePrefix;
    // The `Agda.Primitive` probe is compensated; see `unloadable_imports_`.
    let i = failures.iter().position(|(n, _)| {
        n != "Agda.Primitive" || unresolved.iter().any(|q| q.to_string() == *n)
    })?;
    let name = &failures[i].0;
    let k = *failure_at.get(i)?;
    match cone.as_ref()?.prefix(k) {
        ConePrefix::Error { name, message, range } => {
            let loc = report::src_range(&range).map_or(Location::NoRange, Location::Range);
            Some(Diagnostic::new(loc, name, message))
        }
        ConePrefix::Clean => {
            let e = scope_errors.get(name)?;
            let sequential =
                matches!(inv.agda.parallel_checking, crate::options::Parallelism::Sequential);
            (sequential || e.imports_all_loaded)
                .then(|| scope_diagnostic(&e.error, e.call.as_ref()))
        }
        ConePrefix::Unknown => None,
    }
}

/// Without the type checker no import is checked in full, so no failure is
/// known to be the first error upstream meets.
#[cfg(all(feature = "scope", not(feature = "typecheck")))]
fn first_import_error(
    _inv: &Invocation,
    _failures: &[(String, String)],
    _failure_at: &[usize],
    _unresolved: &[agda_syntax::scope::monad::UnresolvedImport],
    _scope_errors: &std::collections::HashMap<String, crate::imports::ImportScopeError>,
    _cone: &crate::imports::EarlyCone,
) -> Option<Diagnostic> {
    None
}

/// [`unloadable_imports`] on its two inputs, so that `scope_check` can ask it
/// too when the scope check *failed*: an import that `checkModuleName` or
/// `findFile` rejects is fatal upstream at the `import` itself, before any
/// name it would have brought into scope is looked up, so the resulting
/// `NotInScope` must not stand in for it.  Only the arms that name an Agda
/// error are of use there; see the call site.
#[cfg(feature = "scope")]
fn unloadable_imports_(
    import_failures: &[(String, String)],
    failure_ranges: &[agda_syntax::position::Range],
    unresolved_imports: &[agda_syntax::scope::monad::UnresolvedImport],
) -> Option<Outcome> {
    let own: Vec<String> = unresolved_imports.iter().map(|q| q.to_string()).collect();
    // `importPrimitives` probes for `Agda.Primitive` on every file and
    // synthesises the sorts when it is absent, so its failure is already
    // compensated — unless the file asked for it itself, which puts it in
    // `unresolved_imports`.  Same reasoning as `scope_check`'s `blameable`.
    let blamed: Vec<&(String, String)> = import_failures
        .iter()
        .filter(|(n, _)| n != "Agda.Primitive" || own.iter().any(|o| o == n))
        .collect();
    let (name, why) = blamed.first()?;
    // The range the loader recorded for it, where it knows upstream's
    // (`FileImports::failure_ranges`).
    let recorded_range = import_failures
        .iter()
        .position(|f| std::ptr::eq(f, blamed[0]))
        .and_then(|i| failure_ranges.get(i));
    let recorded = recorded_range.and_then(|r| report::src_range(r)).map(Location::Range);

    // Agda points at the `import` statement.  We can only do that for an
    // import this file made itself; a transitive one has no range here, and
    // `NoRange` is what Agda prints for a diagnostic that carries none.
    let at = {
        use agda_syntax::position::HasRange;
        let r = unresolved_imports
            .iter()
            .find(|q| q.to_string() == *name)
            .map(HasRange::range)
            .unwrap_or(agda_syntax::position::Range::None);
        note_raised_range(&r);
        report::src_range(&r).map_or(Location::NoRange, Location::Range)
    };

    let list = || {
        blamed
            .iter()
            .map(|(n, w)| format!("{n} ({w})"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match why.as_str() {
        // `FileNotFound` is reported where the chase stops at it
        // (`crate::imports::FileImports::stop_at_file_not_found`).  One that
        // did not stop it is not known to be the first error upstream
        // raises (`-j`, an earlier module not certified, a front end that
        // refused), or its location list is not known to be upstream's.
        "no such file on the include path" => Some(Outcome::unsupported(
            Stage::ScopeCheck,
            format!(
                "the import of {name} finds no file, but this build cannot tell \
                 that FileNotFound is the first error agda raises, or cannot \
                 print agda's include directories (crate::imports)"
            ),
        )),
        "cyclic import" => Some(Outcome::failed(Diagnostic::new(
            match recorded {
                Some(l) => {
                    note_raised_range(recorded_range.expect("recorded has a range"));
                    l
                }
                None => at,
            },
            "CyclicModuleDependency",
            // `CyclicModuleDependency` prints the import chain, one `(at …)`
            // per module (`Errors.hs`), which the loader does not keep: a
            // paraphrase would be text agda never prints, so tag-only.
            String::new(),
        ))),
        // The two `Agda.Interaction.FindFile` rules `crate::imports` records
        // verbatim so that they can be named here; see the constants there.
        crate::imports::AMBIGUOUS_MODULE => Some(Outcome::failed(Diagnostic::new(
            at,
            "AmbiguousTopLevelModuleName",
            // Upstream lists the candidate files, which `crate::imports` does
            // not record: tag-only rather than a paraphrase.
            String::new(),
        ))),
        crate::imports::MODULE_DEFINED_IN_OTHER_FILE => Some(Outcome::failed(Diagnostic::new(
            at,
            "ModuleDefinedInOtherFile",
            // Upstream names both files and the module (`You tried to load …
            // which defines the module …`), which are not recorded: tag-only.
            String::new(),
        ))),
        crate::imports::OVERLAPPING_PROJECTS => Some(Outcome::failed(Diagnostic::new(
            at,
            "OverlappingProjects",
            // Upstream names the file and the roots: tag-only, as above.
            String::new(),
        ))),
        crate::imports::MODULE_NAME_UNEXPECTED => Some(Outcome::failed(Diagnostic::new(
            at,
            "ModuleNameUnexpected",
            // Upstream names the module the file declares, where, and the
            // name it should have, which are not recorded: tag-only.
            String::new(),
        ))),
        _ => Some(Outcome::unsupported(
            Stage::ScopeCheck,
            format!(
                "{} import(s) could not be loaded, and the failure is this port's, \
                 not the program's: {} (crate::imports)",
                blamed.len(),
                list()
            ),
        )),
    }
}

#[cfg(not(feature = "scope"))]
fn unloadable_imports(_inv: &Invocation, c: &NoChecked) -> Option<Outcome> {
    match *c {}
}

/// The collected warnings that `errorWarnings` makes fatal, rendered as Agda
/// renders them: one `RANGE: error: [Name]` block each, blank line separated,
/// in the order they were raised.
///
/// The parse warnings come first, as they do upstream: `parseSource` runs
/// before `checkDecls`, and `getAllWarnings` reports what is in the state in
/// the order it went in.
#[cfg(feature = "scope")]
fn fatal_warnings(
    inv: &Invocation,
    parse: &[agda_syntax::scope::monad::ScopeWarning],
    c: &Checked,
) -> Option<Outcome> {
    let all: Vec<_> = parse.iter().chain(c.warnings.iter()).cloned().collect();
    let fatal = crate::warnings::fatal(&all, &inv.agda.pragma_options);
    if fatal.is_empty() {
        return None;
    }
    if let Some(o) = werror_scope_rejection(inv, parse, c) {
        return Some(o);
    }
    // `getRange` of the error a lone fatal warning is raised as: the
    // warning's own range.  Not under `-Werror`, whose error is at
    // `envRange` ([`werror_scope_rejection`]), and not for a benign warning
    // `--safe` raises (`niceDecls`' unsafe ones, `ConcreteToAbstract.hs:1643`),
    // whose load also printed the highlighting of the batch's other warnings,
    // which is not reconstructed: the interaction load refuses.
    if let ([w], false) = (&fatal[..], inv.agda.pragma_options.warn_to_error) {
        if crate::warnings::severity(w.name) == crate::warnings::Severity::Warning {
            return Some(Outcome::Failed { text: crate::warnings::render(w), error: AgdaError::TCMError });
        }
        note_raised_range(&w.range);
    }
    let text = fatal
        .iter()
        .map(crate::warnings::render)
        .collect::<Vec<_>>()
        .join("\n\n");
    Some(Outcome::Failed {
        text,
        error: AgdaError::TCMError,
    })
}

/// `warnings'` under `-Werror` (`TypeChecking/Warnings.hs:140-159`), for
/// the scope checker's warnings: the first enabled warning raised is thrown
/// on the spot as `NonFatalErrors`, so the scope check stops there and the
/// error is that one warning, at `envRange` as it was when the warning was
/// raised (`typeError'`'s closure; `niceDecls`' `setCurrentRange ds` for the
/// nicifier's, `ConcreteToAbstract.hs:1615`), not at the warning's own range.
///
/// `None` leaves the old rendering (every fatal warning, at the first
/// one's range), which the interaction loader refuses: for a parse warning
/// first; under `--safe` with an unsafe nicifier warning, which `niceDecls`
/// raises with its batch-mates (`:1637-1643`); or when the raise range is
/// not known for every warning.
#[cfg(feature = "scope")]
fn werror_scope_rejection(
    inv: &Invocation,
    parse: &[agda_syntax::scope::monad::ScopeWarning],
    c: &Checked,
) -> Option<Outcome> {
    let opts = &inv.agda.pragma_options;
    if !opts.warn_to_error || c.warning_ranges.len() != c.warnings.len() {
        return None;
    }
    let unsafe_nicifier = |w: &agda_syntax::scope::monad::ScopeWarning| match w.inner() {
        agda_syntax::scope::monad::ScopeWarning::Nicifier(d) => d.is_unsafe(),
        _ => false,
    };
    if opts.safe && parse.iter().chain(c.warnings.iter()).any(unsafe_nicifier) {
        return None;
    }
    let first = |ws: &[agda_syntax::scope::monad::ScopeWarning]| {
        ws.iter().position(|w| !crate::warnings::fatal(std::slice::from_ref(w), opts).is_empty())
    };
    let (w, range) = match first(parse) {
        // An `OPTIONS` pragma's `WarningProblem`, raised as the options are
        // set (`setOptionsFromPragma`, under the pragma's range).  A lexer
        // warning is not: its highlighting is not ported.
        Some(i) => {
            let w = crate::warnings::fatal(std::slice::from_ref(&parse[i]), opts).into_iter().next()?;
            if w.name != "WarningProblem" {
                return None;
            }
            let r = w.range.clone();
            (w, r)
        }
        None => {
            let i = first(&c.warnings)?;
            let range = c.warning_ranges[i].clone()?;
            (crate::warnings::fatal(std::slice::from_ref(&c.warnings[i]), opts).into_iter().next()?, range)
        }
    };
    note_raised_range(&range);
    Some(Outcome::Failed {
        text: crate::warnings::render(&w),
        error: AgdaError::TCMError,
    })
}

#[cfg(not(feature = "scope"))]
fn fatal_warnings(_inv: &Invocation, _parse: &[ParseWarn], c: &NoChecked) -> Option<Outcome> {
    match *c {}
}

/// What [`scope_check`] keeps of the scopes it annotates the checked file's
/// abstract syntax with (`ScopeM::snapshot`).
#[cfg(feature = "scope")]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Snapshots {
    /// What checking reads; an interaction load keeps whole ones regardless.
    Slim,
    /// Slim ones in the syntax, and each whole one aside, in [`COLLECTED`]:
    /// [`whole_scopes`].
    Collect,
}

#[cfg(feature = "scope")]
thread_local! {
    /// How the next [`scope_check`] keeps its snapshots.
    static SNAPSHOTS: std::cell::Cell<Snapshots> = const { std::cell::Cell::new(Snapshots::Slim) };
    /// The whole snapshots of the last [`scope_check`] under
    /// [`Snapshots::Collect`], by `ScopeInfo::serial - 1`.
    static COLLECTED: std::cell::RefCell<Option<WholeScopes>> = const { std::cell::RefCell::new(None) };
}

/// What the checked file's scope check asked its import resolver, in order,
/// and what it was answered: all a second scope check of the same file needs
/// to go the same way without loading anything ([`whole_scopes`]).
#[cfg(feature = "scope")]
pub struct ImportAnswers {
    /// Each `resolve_import`, by the printed module name, and whether it was
    /// answered a module.
    asked: Vec<(String, bool)>,
    /// The answers, moved out of the resolver's cache
    /// (`FileImports::take_scopes`).
    scopes: std::collections::HashMap<String, agda_syntax::scope::monad::ImportedScope>,
}

/// The resolver of the checked file's scope check, noting what it is asked
/// for [`ImportAnswers`].
#[cfg(feature = "scope")]
struct Asking<'r> {
    inner: &'r mut crate::imports::FileImports,
    asked: Vec<(String, bool)>,
}

#[cfg(feature = "scope")]
impl agda_syntax::scope::monad::ImportResolver for Asking<'_> {
    fn note_import_call(&mut self, call: Option<String>) {
        agda_syntax::scope::monad::ImportResolver::note_import_call(self.inner, call);
    }

    fn note_import_range(&mut self, r: agda_syntax::position::Range) {
        agda_syntax::scope::monad::ImportResolver::note_import_range(self.inner, r);
    }

    fn resolve_import(
        &mut self,
        x: &agda_syntax::concrete::name::QName,
    ) -> agda_syntax::scope::monad::ScopeResult<Option<agda_syntax::scope::monad::ImportedScope>> {
        let r = self.inner.resolve_import(x)?;
        self.asked.push((x.to_string(), r.is_some()));
        Ok(r)
    }
}

/// The resolver of [`whole_scopes`]' scope check: [`ImportAnswers`], again.
/// A question out of turn is answered "no such module" and noted
/// (`diverged`); the scope check is then not the one it repeats, and its
/// result is dropped.
#[cfg(feature = "scope")]
struct Replaying {
    answers: Option<std::rc::Rc<ImportAnswers>>,
    next: usize,
    diverged: bool,
}

#[cfg(feature = "scope")]
impl agda_syntax::scope::monad::ImportResolver for Replaying {
    fn resolve_import(
        &mut self,
        x: &agda_syntax::concrete::name::QName,
    ) -> agda_syntax::scope::monad::ScopeResult<Option<agda_syntax::scope::monad::ImportedScope>> {
        let key = x.to_string();
        let turn = self.next;
        self.next += 1;
        let Some(a) = self.answers.as_ref() else {
            self.diverged = true;
            return Ok(None);
        };
        match a.asked.get(turn) {
            Some((asked, false)) if *asked == key => Ok(None),
            Some((asked, true)) if *asked == key => match a.scopes.get(&key) {
                Some(s) => Ok(Some(s.clone())),
                None => {
                    self.diverged = true;
                    Ok(None)
                }
            },
            _ => {
                self.diverged = true;
                Ok(None)
            }
        }
    }
}

#[cfg(feature = "scope")]
thread_local! {
    /// Set by [`whole_scopes`]: the next [`scope_check`] is answered these
    /// instead of loading its imports, and returns nothing but its
    /// snapshots.  Taken on entry.
    static REPLAY: std::cell::RefCell<Option<std::rc::Rc<ImportAnswers>>> =
        const { std::cell::RefCell::new(None) };
}

/// Every scope the scope checker annotated a module with, whole, by
/// `ScopeInfo::serial - 1`.
#[cfg(feature = "scope")]
type WholeScopes = Vec<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>>;

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// [`whole_scopes`] of the file about to be type checked, for the next
    /// [`typecheck`] to hand to the checker (`PrintSites::whole_scopes`).
    #[allow(clippy::type_complexity)]
    static WHOLE_SCOPES: std::cell::RefCell<Option<std::rc::Rc<dyn Fn() -> Option<WholeScopes>>>> =
        const { std::cell::RefCell::new(None) };
}

/// The whole scope behind every scope annotation of the checked file, for
/// printing in one (`agda_tc::warning_pretty`): the file is scope checked
/// again, collecting them (`ScopeM::collect_snapshots`).
///
/// The first scope check kept slim annotations, because nearly no file ever
/// prints in one and whole ones cost every file (measured on
/// `test/Succeed`: up to +18% instructions and +52% peak memory).  This is
/// run on demand, by the first warning of the file that names something, and
/// once.  It is a scope check only: nothing is type checked again, and the
/// verdict and the warnings are the one run's.
///
/// `None` if the scope check does not succeed this time; the checker also
/// compares each scope it takes from here with the annotation it stands for
/// (`TCState::whole_scope`).
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn whole_scopes(
    inv: &Invocation,
    cmdline: &Invocation,
    importer_options: ImporterOptions,
    input: &std::path::Path,
    m: &ParsedModule,
    answers: &std::rc::Rc<ImportAnswers>,
) -> Option<WholeScopes> {
    use agda_syntax::translation::concrete_to_abstract as c2a;
    // `print_options_of` counts the `DISPLAY` pragmas scope checks have met
    // against those the run's state installed: this check is not one of the
    // run's.
    let seen = c2a::display_pragmas_seen();
    SNAPSHOTS.with(|s| s.set(Snapshots::Collect));
    COLLECTED.with(|c| c.borrow_mut().take());
    REPLAY.with(|r| *r.borrow_mut() = Some(answers.clone()));
    // Extra work on a run whose verdict does not depend on it: a panic in
    // it is caught and leaves the warning unrendered, and its `-v` trace is
    // not this run's.
    let debug = std::env::var_os("RAGDA_WARNING_DEBUG").is_some();
    let hook = std::panic::take_hook();
    if !debug {
        std::panic::set_hook(Box::new(|_| {}));
    }
    let ok = crate::without_trace(|| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            // Under `REPLAY` it answers nothing but `COLLECTED`.
            let _ = scope_check(inv, cmdline, importer_options, input, m);
        }))
        .is_ok()
    });
    std::panic::set_hook(hook);
    SNAPSHOTS.with(|s| s.set(Snapshots::Slim));
    REPLAY.with(|r| r.borrow_mut().take());
    c2a::set_display_pragmas_seen(seen);
    let whole = COLLECTED.with(|c| c.borrow_mut().take()).filter(|_| ok);
    if debug {
        eprintln!(
            "whole_scopes: scope checked again: {}",
            if whole.is_some() { "collected" } else { "the scope check did not go as the first" }
        );
    }
    whole
}

/// The tags whose body `agda_tc::error_pretty` renders.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub(crate) const RENDERED_ERRORS: &[&str] = &["UnequalTerms", "UnequalTypes", "MismatchedProjectionsError", "ShouldBeRecordType", "CannotApply", "SplitError.UnificationStuck", "InstanceNoCandidate", "VariableIsIrrelevant", "VariableIsErased", "DefinitionIsIrrelevant", "DefinitionIsErased", "NotLeqSort"];

/// Fill in the body of a type error, if `agda_tc::error_pretty` can render
/// it: `prettyError`'s `prettyTCM e` and `prettyTCM (envCall)` under the
/// header.
///
/// The printing material is not recorded while a declaration is checked (see
/// `agda_tc::error_pretty`); the declaration that failed was checked a second
/// time, in place, recording it, and `rendered` is what that check printed
/// (`crate::typecheck::ConeState::error_body`).  **The verdict is the first
/// check's, always**: the second only supplies words, and only if it stopped
/// on an error with the same tag at the same range.  Anything else, or a body
/// the renderer is not sure of, leaves the message empty, which is the
/// tag-only form.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn error_body(
    c: &Checked,
    st: &mut agda_tc::monad::state::TCState,
    verdict: crate::typecheck::Verdict,
    rendered: Option<(String, Option<agda_syntax::position::Range>)>,
) -> crate::typecheck::Verdict {
    use crate::typecheck::Verdict;
    let unsolved = crate::typecheck::take_unsolved_at_end();
    let Verdict::Error { name, message, range } = verdict else {
        return verdict;
    };
    let unchanged = |message| Verdict::Error { name, message, range: range.clone() };
    // A batch run rejected for its unsolved warnings alone: the
    // `NonFatalErrors` body, from the state the tag was named in.
    if let Some(u) = unsolved.filter(|u| message.is_empty() && u.name == name && u.range == range) {
        return match non_fatal_unsolved_body(c, st, &u) {
            Ok(body) => unchanged(body),
            Err(why) => {
                if std::env::var_os("RAGDA_ERROR_DEBUG").is_some() {
                    eprintln!("[error-debug] {name}: the unsolved warnings are not rendered: {why}");
                }
                unchanged(message)
            }
        };
    }
    if !message.is_empty() || !RENDERED_ERRORS.contains(&name) {
        return unchanged(message);
    }
    // A `DISPLAY` pragma whose form the printer cannot apply: no body.
    if print_options_of(c, st).is_err() {
        return unchanged(message);
    }
    match rendered {
        // The range: `envRange` of the error's closure, which this port
        // does not track on a batch run (the check has none); the call
        // stack the body was rendered from says what it is, when it can.
        Some((body, Some(r))) if range == agda_syntax::position::Range::None => {
            Verdict::Error { name, message: body, range: r }
        }
        // A conversion error always has a location upstream (`envRange` of
        // the call it was raised under).  With neither check knowing it, the
        // header would differ from agda's, so the tag-only form stays.
        Some((_, None)) if range == agda_syntax::position::Range::None => unchanged(message),
        Some((body, _)) => unchanged(body),
        None => unchanged(message),
    }
}

/// The body of a batch run's `NonFatalErrors` rejection when the error
/// warnings are the unsolved ones only: `prettyError`'s `vsep $ fmap
/// prettyTCM $ Set1.toAscList ws` (`Errors.hs:1472`) over
/// `getAllUnsolvedWarnings` (`Pretty/Warning.hs:983`), each warning
/// `prettyWarning`ed (`Pretty/Warning.hs:96-116`) under its header:
///
/// ```haskell
/// UnsolvedMetaVariables ms  ->
///   fsep ( pwords "Unsolved metas at the following locations:" )
///   $$ nest 2 (vcat $ fmap prettyTCM $ Set1.toAscList ms)
/// UnsolvedInteractionMetas is ->
///   fsep ( pwords "Unsolved interaction metas at the following locations:" )
///   $$ nest 2 (vcat $ fmap prettyTCM $ Set1.toAscList is)
/// ```
///
/// and `UnsolvedConstraints` as the goal buffer prints it
/// ([`agda_tc::interaction::goals::render_unsolved_constraints`]).  The
/// warnings are in `Ord TCWarning` order (range, then text), as
/// [`crate::typecheck`]'s `unsolved_tag` orders them; the first is the
/// verdict's header, so its body is what this returns, the others follow
/// whole after a blank line.  `Err`: a piece this port cannot print as
/// `agda` does, or an order that does not name the verdict's tag.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn non_fatal_unsolved_body(
    c: &Checked,
    st: &mut agda_tc::monad::state::TCState,
    u: &crate::typecheck::UnsolvedAtEnd,
) -> Result<String, String> {
    use agda_syntax::position::Range;
    let opts = print_options_of(c, st).map_err(str::to_owned)?;
    // `InteractionMetaBoundaries`, the fourth of `getAllUnsolvedWarnings`,
    // is not ported.
    let live: Vec<_> = st.sleeping_constraints().filter(|c| st.constraint_is_live(*c)).collect();
    for k in live {
        let mut tc = agda_tc::monad::base::Tc::new(st);
        match agda_tc::meta_vars::boundary::is_boundary_constraint(&mut tc, k) {
            Ok(Ok(None)) => {}
            _ => return Err("an unsolved constraint may be an interaction point's boundary".to_owned()),
        }
    }
    let header = |r: &Range, name: &str| match r {
        Range::None => format!("error: [{name}]"),
        r => format!("{r}: error: [{name}]"),
    };
    // (range, `Ord TCWarning`'s tie-break, name, text)
    let mut ws: Vec<(Range, u8, &'static str, String)> = Vec::new();
    // A batch run's `setScope` annotations are slim; the constraints' sites
    // name them, and print in the whole scopes an interaction load records
    // (`TCState::whole_scope_of`, which a slim one it cannot answer for
    // keeps: printing in it refuses or panics, below).
    let whole: Vec<std::rc::Rc<agda_syntax::scope::base::ScopeInfo>> = match st.display.as_deref() {
        Some(d) => d
            .scopes
            .iter()
            .map(|s| st.whole_scope_of(s.serial, &s.in_scope).unwrap_or_else(|| s.clone()))
            .collect(),
        None => return Err("the batch run kept no display table".to_owned()),
    };
    if let Some(d) = st.display.as_deref_mut() {
        d.scopes = whole;
    }
    let mut ps = agda_tc::interaction::goals::PrintState::default();
    // The printers are extra work on a verdict that is already final: a
    // panic in them leaves the tag-only form.
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    let rendered = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        agda_tc::interaction::goals::render_unsolved_constraints(st, opts, &mut ps)
    }));
    std::panic::set_hook(hook);
    match rendered {
        Ok(Ok(Some((r, text)))) => ws.push((r, 0, "UnsolvedConstraints", text)),
        Ok(Ok(None)) => {}
        Ok(Err(agda_tc::monad::base::TCErr::NotImplemented(why))) => return Err(why.to_string()),
        Ok(Err(e)) => return Err(format!("{e:?}")),
        Err(_) => return Err("printing the unsolved constraints panicked".to_owned()),
    }
    let ranges = |rs: &Option<Vec<Range>>, what: &str| -> Result<Vec<Range>, String> {
        let mut rs = rs.clone().ok_or_else(|| format!("an unsolved {what} has no position"))?;
        // `Set1.fromList`: ascending, one each.
        rs.sort();
        rs.dedup();
        Ok(rs)
    };
    for (rs, o, name, words) in [
        (ranges(&u.holes, "interaction point")?, 1u8, "UnsolvedInteractionMetas", "Unsolved interaction metas at the following locations:"),
        (ranges(&u.metas, "metavariable")?, 2, "UnsolvedMetaVariables", "Unsolved metas at the following locations:"),
    ] {
        if rs.is_empty() {
            continue;
        }
        let r = rs.iter().fold(Range::None, |acc, r| acc.fuse(r));
        let mut text = format!("{}\n{words}", header(&r, name));
        for x in &rs {
            text.push_str(&format!("\n  {x}"));
        }
        ws.push((r, o, name, text));
    }
    ws.sort_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
    let Some((r, _, name, first)) = ws.first() else {
        return Err("no unsolved warning is left to print".to_owned());
    };
    if *name != u.name || *r != u.range {
        return Err(format!("the first unsolved warning is [{name}] at {r:?}, not the verdict's"));
    }
    let mut out = first.split_once('\n').map_or(String::new(), |(_, b)| b.to_owned());
    for (_, _, _, text) in &ws[1..] {
        out.push_str("\n\n");
        out.push_str(text);
    }
    Ok(out)
}

/// The typecheck stage: [`crate::typecheck`] over the abstract declarations.
///
/// The imported modules go in first, in dependency order, which is what
/// `Imports.typeCheckMain` does and what this stage did not do: before this,
/// `open import Common.Level` put `Level` in *scope* and nothing in the
/// *signature*, so the first use of it raised `NoSuchName` and the file died
/// there.  See [`crate::typecheck::check_cone`].
///
/// Exit 0 needs **both** halves: `crate::typecheck`'s certificate, which says
/// every post-pass `errorWarnings` covers is discharged, and
/// [`certifiable`], which says the front end left nothing outstanding.  The
/// two cover disjoint ground and neither implies the other; see `certifiable`
/// for the sweep that measured what happens with only the first.
/// The writer of a cone checked while the file is scope checked
/// (`crate::typecheck::ConeCheck`): [`write_one_import`] under `inv`.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn import_writer(inv: Invocation, cmdline_words: Vec<String>) -> crate::typecheck::OwnedImportWriter {
    Box::new(move |w| write_one_import(&inv, &cmdline_words, w))
}

/// `createInterface`/`writeInterface` for one module of the cone that
/// certifies on its own; its image's identity when it went out importable.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn write_one_import(
    inv: &Invocation,
    cmdline_words: &[String],
    w: crate::typecheck::ImportWrite<'_>,
) -> Option<crate::typecheck::WrittenImage> {
    match crate::iface::write_import(inv, cmdline_words, &w) {
        Ok((written, bytes)) => {
            // `storeDecodedModule` (Imports.hs:874): a later load of
            // this session may answer the module from this image even
            // under `--ignore-interfaces`.
            if inv.ragda.interaction_load && written.importable {
                if let Some(p) = w.module.path.as_ref() {
                    crate::imports::store_decoded_source(p.as_path(), w.module.text_hash);
                    crate::imports::store_decoded_module(
                        crate::iface::import_path_for(
                            p.as_path(),
                            crate::iface::fingerprint(inv, &w.module.options),
                        ),
                        written.image_id,
                    );
                }
            }
            crate::trace(
                inv,
                &format!(
                    "import.iface: wrote {} for import {} ({} definition(s), {} bytes{})",
                    w.module
                        .path
                        .as_ref()
                        .map_or_else(String::new, |p| crate::iface::show(
                            &crate::iface::import_path_for(
                                p.as_path(),
                                crate::iface::fingerprint(inv, &w.module.options),
                            )
                        )),
                    w.module.name,
                    written.definitions,
                    written.bytes,
                    if written.importable { "" } else { ", not importable" }
                ),
            );
            written
                .importable
                .then(|| crate::typecheck::WrittenImage { id: written.image_id, bytes })
        }
        Err(why) => {
            crate::trace(
                inv,
                &format!("import.iface: not written for import {}: {why}", w.module.name),
            );
            None
        }
    }
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
thread_local! {
    /// The interaction load's [`agda_tc::interaction::highlighting::HighlightSink`],
    /// for its main module's log ([`set_highlight_sink`]).
    static HIGHLIGHT_SINK: std::cell::RefCell<Option<agda_tc::interaction::highlighting::HighlightSink>> =
        const { std::cell::RefCell::new(None) };
}

thread_local! {
    /// Whether this load's include directories differ from the last load's
    /// (set by `crate::interaction::PipelineLoader` before the run), for the
    /// highlighting log's
    /// [`agda_tc::interaction::highlighting::HighlightLog::cache_reset`].
    static INCLUDES_CHANGED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Whether this run got as far as `cmd_load'`'s
    /// `setCommandLineOptions'`, whose `setIncludeDirs` records the include
    /// directories (after `parseSource`, which reads the file's library).
    static INCLUDES_SET: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Say whether the next run's include directories differ from the last
/// load's ([`INCLUDES_CHANGED`]), and forget whether a run set them.
pub fn set_includes_changed(changed: bool) {
    INCLUDES_CHANGED.with(|c| c.set(changed));
    INCLUDES_SET.with(|c| c.set(false));
}

/// Whether a run since [`set_includes_changed`] set the include
/// directories ([`INCLUDES_SET`]).
pub fn includes_set() -> bool {
    INCLUDES_SET.with(std::cell::Cell::get)
}

thread_local! {
    /// The loaded file's pragma options, rendered, for the highlighting log's
    /// [`agda_tc::interaction::highlighting::HighlightLog::cache_pragmas`].
    static CACHE_PRAGMAS: std::cell::RefCell<(String, bool)> = const { std::cell::RefCell::new((String::new(), true)) };
}

/// Where the next interaction load's highlighting log goes after each event
/// (`FileLoader::set_highlight_sink`); taken by the load's main module.
pub fn set_highlight_sink(sink: Option<agda_tc::interaction::highlighting::HighlightSink>) {
    HIGHLIGHT_SINK.with(|s| *s.borrow_mut() = sink);
}

#[allow(clippy::too_many_arguments)]
fn typecheck(
    inv: &Invocation,
    file: &str,
    m: &ParsedModule,
    c: &mut Checked,
    opts: TcOptions,
    input: &std::path::Path,
    source: &str,
    parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    use crate::typecheck::Verdict;
    let mode = if inv.ragda.interaction_load {
        crate::typecheck::AuditMode::Interaction
    } else {
        crate::typecheck::AuditMode::Batch
    };
    // An interaction load that asked for highlighting: the loaded module's
    // name (`hleCurrentModuleName`) and every file of the load with the
    // module it holds (`rangeFileName`, which this port's file registry does
    // not record).
    // Every interaction load records them for the commands that follow
    // (a give's `highlightExpr` runs at the give's highlighting level,
    // whatever the load's was).
    if inv.ragda.interaction_load {
        let tlm = |s: &str| agda_syntax::top_level_module_name::TopLevelModuleName {
            range: (),
            id: agda_syntax::top_level_module_name::hash_dotted_module_name(s),
            parts: agda_syntax::top_level_module_name::parts_from_dotted(s),
            inferred: false,
        };
        let top = tlm(&own_dotted(input, m));
        let mut file_modules = Vec::new();
        if let Ok(p) = agda_utils::AbsolutePath::new(input) {
            file_modules.push((p, top.clone()));
        }
        for i in &c.imported {
            if let Some(p) = i.path {
                file_modules.push((p, tlm(&i.name)));
            }
        }
        LOAD_FILES.with(|x| *x.borrow_mut() = Some((top.clone(), file_modules.clone())));
        agda_tc::interaction::abs_to_con::set_message_def_site_files(Some(std::rc::Rc::new(file_modules.clone())));
        CONE_GRAPH.with(|x| {
            let mut modules = vec![(
                own_dotted(input, m),
                agda_utils::AbsolutePath::new(input).ok(),
                c.own_deps.0.clone(),
            )];
            modules.extend(c.imported.iter().map(|i| (i.name.clone(), i.path, i.deps.clone())));
            *x.borrow_mut() = Some(ConeGraph { modules });
        });
        MAIN_VISIT.with(|x| {
            *x.borrow_mut() = Some(MainVisit {
                text_hash: agda_utils::hash::hash_text(source),
                info: None,
                imports: c.imported.iter().filter_map(|i| Some((i.path?, i.text_hash))).collect(),
            })
        });
        if inv.ragda.interaction_highlighting {
            // The log goes to the editor as it fills
            // ([`set_highlight_sink`]), behind all the running info reported
            // before it ([`crate::running_info_all_streamed`]).  The parser's
            // and scope checker's warnings, whose highlighting comes first,
            // are all known now; when the load ends their highlighting is
            // computed again, and what went out is checked against the
            // answer then (`Session::reconcile_streamed`).
            #[cfg(feature = "warnings")]
            let scope_hl = {
                let mut ws = c.warnings.clone();
                for (i, w) in REMOVED_ERROR_WARNING.with(|r| r.borrow().clone()) {
                    ws.insert(i.min(ws.len()), w);
                }
                crate::warnings::scope_warning_highlighting(&inv.agda.pragma_options, parse_warnings, &ws).ok()
            };
            #[cfg(not(feature = "warnings"))]
            let scope_hl = (c.warnings.is_empty() && parse_warnings.is_empty()).then(Vec::new);
            let no_scope_warnings = scope_hl.is_some();
            let sink = HIGHLIGHT_SINK.with(|s| s.borrow_mut().take()).filter(|_| no_scope_warnings).map(|inner| {
                agda_tc::interaction::highlighting::HighlightSink(std::rc::Rc::new(move |log| {
                    if crate::running_info_all_streamed() {
                        (inner.0)(log)
                    }
                }))
            });
            let log = agda_tc::interaction::highlighting::HighlightLog {
                top: Some(top),
                file_modules,
                interactive: inv.ragda.interaction_interactive,
                scope_warnings: scope_hl.unwrap_or_default(),
                sink,
                cache_pragmas: CACHE_PRAGMAS.with(|p| p.borrow().clone()),
                imports_checked: crate::import_checked(),
                cache_reset: INCLUDES_CHANGED.with(std::cell::Cell::get),
                ..Default::default()
            };
            crate::typecheck::request_highlighting(log);
        }
    }
    // `createInterface`/`writeInterface` for every module of the cone that
    // certifies on its own, when this run writes interfaces at all.
    let cmdline_words = c.cmdline_warning_words.clone();
    let mut write_import = |w: crate::typecheck::ImportWrite<'_>| -> Option<crate::typecheck::WrittenImage> {
        write_one_import(inv, &cmdline_words, w)
    };
    // Not in a run that skipped `importPrimitiveModules`: see
    // `crate::imports::FileImports::import_primitive_modules`.  Which module
    // of the cone gets an image is decided per module (its `scope_payload`,
    // `FileImports::writes_interface_of`, and `iface::write_import`).
    let writes = c.may_write_imports;
    // The options this module's warnings print terms and clauses under
    // (`agda_tc::warning_pretty`).  `--no-unicode` also changes the concrete
    // printer's glyphs, which `check_cone_continuing` switches as it installs
    // these (as `scope_check` does for the scope check).  A batch run only;
    // an interaction load's warnings go to its buffers.
    let whole = WHOLE_SCOPES.with(|w| w.borrow_mut().take());
    {
        // An interaction load prints from the scopes it records (`whole` is
        // `None` there: `site_env` reads the site's own scope first).
        let popts = print_flags_as_options(c);
        #[cfg(feature = "warnings")]
        let enabled: Option<std::rc::Rc<dyn Fn(&str) -> bool>> = {
            use agda_driver::interaction::options::warnings::WarningName;
            let on = crate::warnings::warning_mode(&inv.agda.pragma_options);
            Some(std::rc::Rc::new(move |n: &str| WarningName::from_str(n).is_some_and(|w| on.contains(w))))
        };
        #[cfg(not(feature = "warnings"))]
        let enabled = None;
        crate::typecheck::request_warning_printing(
            c.info.module_name(),
            Some(popts),
            whole,
            enabled,
            Some(popts),
        );
    }
    // The images this load answered imports out of, before the cone check
    // installs (and so takes) them: whose `-j` worker reports go in the
    // final warning block (`REPORTED_BLOCKS`).
    #[allow(unused_variables)]
    let loaded_images: Vec<u64> =
        c.imported.iter().filter_map(|i| i.from_image).collect();
    let (verdict, mut cone_state) =
        crate::typecheck::check_cone_continuing(
            c.cone.take(),
            &mut c.imported,
            &c.info.decls,
            &c.interaction_points,
            &c.info.pattern_syns,
            opts,
            mode,
            &own_dotted(input, m),
            Some(&c.own_deps.0),
            if writes { Some(&mut write_import) } else { None },
        );
    // The batch run carries a declaration's leftover constraints on, as
    // upstream does (`TCState::defer_unsolved_batch`), so that a later
    // declaration's error or leftovers are reported as `agda` reports them.
    // A refusal met after carrying on is the module's verdict: there is no
    // second run stopping at the first declaration with leftovers.
    let rendered = cone_state.error_body.take();
    let verdict = error_body(c, &mut cone_state.state, verdict, rendered);
    // `reportWarningsForModule`'s input: the warnings *this* module raised,
    // never the cone's.  Taken here, before `verdict` is consumed, because
    // this is the one scope that holds the `TCState` that recorded them.
    //
    // Taken on **every** arm and used on one.  A rejected or unsupported run
    // prints its error and nothing else, exactly as `agda` does when
    // `typeError` wins; the vector is dropped. Computing it unconditionally
    // keeps the success arm from being the only place the slice boundary is
    // right.
    // `highlightWarning` for the parser's and scope checker's warnings
    // (printed before the token highlighting); a warning whose highlighting
    // is not ported refuses the load's highlighting.
    #[cfg(feature = "warnings")]
    if inv.ragda.interaction_load && inv.ragda.interaction_highlighting {
        let mut ws = c.warnings.clone();
        for (i, w) in REMOVED_ERROR_WARNING.with(|r| std::mem::take(&mut *r.borrow_mut())) {
            ws.insert(i.min(ws.len()), w);
        }
        let hl = crate::warnings::scope_warning_highlighting(
            &inv.agda.pragma_options,
            parse_warnings,
            &ws,
        );
        crate::typecheck::with_highlighting(|log| match hl {
            Ok(chunks) => log.scope_warnings = chunks,
            Err(why) => log.refuse(why),
        });
        // The type checker's `highlightWarning` events: `addWarning`
        // highlights only an enabled warning, or one of
        // `exactSplitWarnings` whatever the options (issue #6994,
        // `TypeChecking/Warnings.hs:146-152`).
        {
            use agda_driver::interaction::options::warnings::WarningName;
            let enabled = crate::warnings::warning_mode(&inv.agda.pragma_options);
            crate::typecheck::with_highlighting(|log| {
                let mut unknown = None;
                log.events.retain(|ev| match ev.warning {
                    None => true,
                    Some("CoverageNoExactSplit" | "InlineNoExactSplit") => true,
                    Some(n) => match WarningName::from_str(n) {
                        Some(w) => enabled.contains(w),
                        None => {
                            unknown.get_or_insert(n);
                            true
                        }
                    },
                });
                if let Some(n) = unknown {
                    log.refuse(format!("highlighting the warning {n} is not ported"));
                }
            });
        }
    }
    #[cfg(not(feature = "warnings"))]
    if inv.ragda.interaction_load && inv.ragda.interaction_highlighting {
        crate::typecheck::with_highlighting(|log| {
            if !c.warnings.is_empty() || !parse_warnings.is_empty() {
                log.refuse("warning highlighting needs the warnings feature")
            }
        });
    }
    // A warning was rendered where it was raised (`agda_tc::warning_pretty`).
    // What it printed through the term printer stands only if the printer
    // honours this load, which is known now (`print_options_of`: every
    // `DISPLAY` pragma the load met has its display form); otherwise that
    // part is taken back (`TCWarning::without_terms`).
    let terms_ok = print_options_of(c, &cone_state.state).is_ok();
    #[allow(unused_mut)]
    let mut tc_warnings: TcWarnings = cone_state
        .own_warnings()
        .iter()
        .map(|w| {
            if terms_ok || w.terms == agda_tc::monad::state::PrintedTerms::No {
                crate::warnings::named_tc(&cone_state.state.side, w)
            } else {
                crate::warnings::named_tc(&cone_state.state.side, &w.clone().without_terms())
            }
        })
        .collect();
    // `getAllUnsolvedWarnings`' `InteractionMetaBoundaries`
    // (`Pretty/Warning.hs:997`), computed from the state the load left, as
    // upstream computes it when the warnings are reported.
    if cone_state.state.live_constraints().next().is_some() {
        match agda_tc::interaction::goals::interaction_meta_boundaries(&mut cone_state.state) {
            Ok(Some((range, message))) => tc_warnings.push(crate::warnings::Named {
                name: "InteractionMetaBoundaries",
                range,
                message,
                context: None,
                deferred: false,
            }),
            Ok(None) => {}
            Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
                return (
                    Outcome::unsupported(
                        Stage::TypeCheck,
                        format!("the module has unsolved constraints and listing its interaction points' boundaries needs {why}, which is not implemented"),
                    ),
                    tc_warnings,
                )
            }
            Err(e) => {
                return (
                    Outcome::unsupported(
                        Stage::TypeCheck,
                        format!("the module has unsolved constraints and listing its interaction points' boundaries failed: {e:?}"),
                    ),
                    tc_warnings,
                )
            }
        }
    }
    // `libToTCM`'s `warnings $ fmap LibraryWarning warns`
    // (`TypeChecking/Monad/Options.hs:131`): a library file read for the
    // first time in this load raised them, at the range of the read.
    #[cfg(all(feature = "libraries", feature = "warnings", feature = "scope"))]
    {
        match library_warnings(inv, input) {
            Ok(ws) => tc_warnings.extend(ws),
            Err(why) => return (Outcome::unsupported(Stage::TypeCheck, why), tc_warnings),
        }
    }
    // `warnUnusedImports` (`Interaction/Imports.hs:1477`), when the checked
    // module's declarations are all in.
    #[cfg(feature = "warnings")]
    if !c.unused_imports.opened_modules.is_empty() {
        use agda_driver::interaction::options::warnings::WarningName;
        let warn_all = crate::warnings::warning_mode(&inv.agda.pragma_options).contains(WarningName::UnusedImportsAll);
        let qi = c.qualified_instances;
        tc_warnings.extend(crate::warnings::unused_imports_warnings(&c.unused_imports, &c.info.scope, &cone_state.state.disambiguated_names.iter().map(|(k, (_, q))| (*k, q.clone())).collect(), qi, warn_all));
    }
    // `Ord RangeFile` compares the module name's hash.
    #[cfg(feature = "scope")]
    {
        let h = |s: &str| agda_syntax::top_level_module_name::hash_dotted_module_name(s).0;
        let mut ids: Vec<(agda_utils::AbsolutePath, u64)> = Vec::new();
        if let Ok(p) = agda_utils::AbsolutePath::new(input) {
            ids.push((p, h(&own_dotted(input, m))));
        }
        for i in &c.imported {
            if let Some(p) = i.path {
                ids.push((p, h(&i.name)));
            }
        }
        crate::warnings::set_file_ids(ids);
    }
    // Each import's own report (`reportWarningsForModule`), in the order
    // upstream prints them; see `crate::warnings::on_success_with_imports`.
    #[cfg(feature = "scope")]
    {
        // The reports `-j` workers of this run printed already, by image.
        #[cfg(all(feature = "warnings", feature = "typecheck", feature = "pragma-options"))]
        let reported_by = |id: u64| crate::chase::report_of(id);
        #[cfg(not(all(feature = "warnings", feature = "typecheck", feature = "pragma-options")))]
        let reported_by = |_: u64| -> Option<Vec<(Option<u64>, agda_syntax::position::Range, String)>> { None };
        let all = cone_state.state.warnings();
        let by_index: Vec<Vec<crate::warnings::ReportEntry>> = c
            .imported
            .iter()
            .zip(cone_state.import_warning_ranges.iter())
            .map(|(i, r)| {
                // `loadInterfaceFile`'s `reportWarningsForModule x $
                // iWarnings i`: what the module reported when it was
                // checked, recorded in its image.
                if i.from_image.is_some() {
                    return i.image_report.clone();
                }
                let slice = &all[r.start.min(all.len())..r.end.min(all.len())];
                // Nothing raised: nothing to render, no warning mode to build.
                if slice.is_empty() && i.scope_warnings.is_empty() {
                    return Vec::new();
                }
                let named: Vec<crate::warnings::Named> = slice
                    .iter()
                    .map(|w| {
                        if terms_ok || w.terms == agda_tc::monad::state::PrintedTerms::No {
                            crate::warnings::named_tc(&cone_state.state.side, w)
                        } else {
                            crate::warnings::named_tc(&cone_state.state.side, &w.clone().without_terms())
                        }
                    })
                    .collect();
                let mut o = i.warning_options.clone();
                o.warning_words = c
                    .cmdline_warning_words
                    .iter()
                    .cloned()
                    .chain(o.warning_words.iter().cloned())
                    .collect();
                crate::warnings::module_report(&o, &[], &i.scope_warnings, &named, i.imported_from.as_deref())
            })
            .collect();
        // Not printed again for a module a worker of this run checked and
        // reported already.
        let blocks: Vec<Vec<crate::warnings::ReportEntry>> = c
            .imported
            .iter()
            .zip(by_index.iter())
            .map(|(i, b)| match i.from_image {
                Some(id) if reported_by(id).is_some() => Vec::new(),
                // A worker of an interaction load: nor one the session holds
                // decoded (`loadDecodedModule`).
                #[cfg(all(feature = "warnings", feature = "typecheck", feature = "pragma-options"))]
                Some(_) if crate::chase::is_worker() && crate::chase::session_decoded(i) => Vec::new(),
                _ => b.clone(),
            })
            .collect();
        CONE_REPORTS.with(|b| *b.borrow_mut() = by_index);
        // A module loaded from its image reports as it is loaded, before
        // its imports (`loadInterfaceFile`); one checked from source, once
        // its imports are in and it is checked.  The cone's order is the
        // second for both, so a load that met an image is put in the first.
        let blocks = if c.imported.iter().any(|i| i.from_image.is_some()) {
            let order = chase_order(&c.own_deps.0, &c.imported, false);
            let mut slots: Vec<Option<Vec<crate::warnings::ReportEntry>>> = blocks.into_iter().map(Some).collect();
            order.iter().filter_map(|&k| slots[k].take()).collect()
        } else {
            blocks
        };
        IMPORT_BLOCKS.with(|b| *b.borrow_mut() = blocks);
        let reported: Vec<crate::warnings::ReportEntry> = loaded_images
            .iter()
            .filter_map(|id| reported_by(*id))
            .flatten()
            .map(|(key, range, text)| crate::warnings::ReportEntry { key, range, text, name: String::new() })
            .collect();
        REPORTED_BLOCKS.with(|b| *b.borrow_mut() = reported);
    }

    // `getAllWarnings AllWarnings` (`Imports.hs:1372`, read by `Cmd_metas`'s
    // `getWarningsAndNonFatalErrors`, `BasicOps.hs:875`) holds the warnings
    // every module of the load raised, imports included: `test/interaction/
    // Issue2592` lists an imported module's `UselessPragma` under
    // `*All Warnings*`.  Neither the cone's scope warnings
    // ([`crate::imports::Imported::warned`]) nor its type-checker warnings
    // (the sink below [`crate::typecheck::ConeState::cone_warnings`]) reach
    // the interaction buffers, so such a load refuses rather than print a
    // list without them.  A batch run prints only its own module's, as
    // before; its exit code never depended on a benign warning.
    //
    // Only an *enabled* warning is recorded upstream (`warning'_`'s
    // `applyWarningMode`), under the raising module's own mode.  The shared
    // sink does not say which module raised a cone warning, so one counts if
    // any module of the load could have had it enabled.
    let cone_modes: Vec<&crate::options::PragmaOptions> = std::iter::once(&inv.agda.pragma_options)
        .chain(c.imported.iter().map(|i| &i.warning_options))
        .collect();
    // A warning inside an import's own slice of the sink
    // (`ConeState::import_warning_ranges`, aligned with `c.imported` as the
    // per-module reports below use it) was raised by that module, and counts
    // only under that module's mode (with the command line's `-W` words, as
    // its report is rendered).  `UnsupportedIndexedMatch` raised by a
    // `cubical` module under the library's `-WnoUnsupportedIndexedMatch` is
    // not recorded upstream, though the primitive modules of the same load
    // have it on.  Anything outside every slice keeps the "any module"
    // reading.
    let all_tc = cone_state.state.warnings();
    let cone_end = cone_state.cone_warnings.min(all_tc.len());
    let mut owner: Vec<Option<usize>> = vec![None; cone_end];
    for (k, r) in cone_state.import_warning_ranges.iter().enumerate().take(c.imported.len()) {
        for slot in owner.iter_mut().take(r.end.min(cone_end)).skip(r.start) {
            *slot = Some(k);
        }
    }
    let own_modes: Vec<crate::options::PragmaOptions> = c
        .imported
        .iter()
        .map(|i| {
            let mut o = i.warning_options.clone();
            o.warning_words =
                c.cmdline_warning_words.iter().cloned().chain(o.warning_words.iter().cloned()).collect();
            o
        })
        .collect();
    // The enabled cone warnings no import's slice holds: no module's report
    // or list has them.
    let unowned: Vec<&str> = all_tc[..cone_end]
        .iter()
        .zip(owner.iter())
        .filter(|(w, k)| k.is_none() && crate::warnings::enabled_in_any(w.name, &cone_modes))
        .map(|(w, _)| w.name)
        .collect();
    let _ = &own_modes;
    // Each import's own report goes among the load's running info where
    // upstream prints it (`reportWarningsForModule`): as its interface is
    // read, or once it is checked ([`crate::imports::ReportEvent`]).  The
    // lists (`*All Warnings*`, the goal and error buffers) carry the
    // imports' warnings through `IMPORT_BLOCKS`.
    if inv.ragda.interaction_load && !matches!(verdict, Verdict::Unsupported(_)) {
        let error_in_import = match &verdict {
            Verdict::Error { range, .. } => {
                let canon = |p: &std::path::Path| std::fs::canonicalize(p).ok();
                range.file().path().is_none_or(|p| canon(p.as_path()).is_none() || canon(p.as_path()) != canon(input))
            }
            _ => false,
        };
        if let Err(why) = place_import_reports(inv, c, error_in_import, &unowned) {
            return (Outcome::unsupported(Stage::TypeCheck, why), tc_warnings);
        }
    }
    let out = match verdict {
        Verdict::Error {
            name,
            message,
            range,
        } => {
            let loc = report::src_range(&range).map_or(Location::NoRange, Location::Range);
            Outcome::failed(Diagnostic::new(loc, name, message))
        }
        Verdict::Unsupported(detail) => Outcome::unsupported(Stage::TypeCheck, detail),
        // `Cmd_load` with goals.  `certifiable` is the same front-end half of
        // the evidence the success arm needs: a goal list is only complete
        // if the front end left nothing outstanding either.  **No interface
        // is written** — upstream writes none for a module with unsolved
        // metas (`createInterface`'s `getAllWarningsPreserving
        // unsolvedWarnings`).
        Verdict::Goals(_cert) => match certifiable(inv, file, m, c) {
            Ok(()) => render_goals(inv, std::mem::take(&mut cone_state.state), c),
            Err(why) => Outcome::unsupported(Stage::TypeCheck, why),
        },
        // The success arm.  `Verdict::Checked` carries an
        // `audit::Certificate`, which `crate::typecheck` itself cannot build —
        // only `audit::Ledger::certify` can, and only from six discharged
        // post-passes.  So this arm cannot be reached by a module for which a
        // pass did not run; see `crate::typecheck`'s module documentation and
        // the 64 `test/Fail` cases the previous, weaker arm accepted.
        //
        // Nothing goes to stdout: `agda` prints nothing on success either, and
        // the `Succeed` column of `scripts/score.sh` is exit code only.
        Verdict::Checked(cert) => match certifiable(inv, file, m, c) {
            Ok(()) => {
                // The certificate is the *reason* for exit 0, so `-v1` prints
                // it: six lines, one per post-pass, each saying whether the
                // pass ran or its obligation was proved empty.  Without this
                // the only observable difference between "checked" and "we
                // stopped looking" is an exit code.
                for row in cert.rows() {
                    crate::trace(inv, &format!("post-pass {row}"));
                }
                // `writeInterface`.  **Only here**: this is the one arm in the
                // program that holds a `Certificate` *and* has been through
                // `certifiable`, and an interface is an assertion that both
                // happened.  Writing it from `Verdict::Unsupported` — or from
                // `Verdict::Checked` before `certifiable` — would be the wrong
                // accept with a cache in front of it that
                // `crate::typecheck::check_cone` warns about, and it would be
                // read back next run as evidence.
                //
                // A failure to write is not a failure to check.  The module
                // checked; the cache is an optimisation.
                // `iWarnings`, and it has to be computed *here* rather than
                // taken from `benign_warnings` afterwards, because that runs
                // in `run` after this function has returned and the interface
                // has been written.
                //
                // Computed by the same function that renders it for the
                // terminal, over the same three lists, applied to the same
                // empty stdout this arm is about to return -- so what goes in
                // the image is byte-for-byte what `run` is about to print, and
                // the warm path can hand it back verbatim.  Anything less exact
                // than "the same function on the same inputs" would be a second
                // renderer.
                //
                // `tc_warnings` is the third list, and it has to be in here as
                // well as in `benign_warnings`: leaving it out would make a
                // module that raised a type-checker warning print it cold and
                // not warm, which is the exact discrepancy
                // `tests/interface_files.rs`'s
                // `a_module_with_warnings_says_the_same_thing_warm_as_cold`
                // exists to catch and used to pass vacuously on.
                //
                // What is recorded is what a run that answers from the
                // interface prints, which is upstream's, not this run's:
                // `loadInterfaceFile` reports this module first, then each
                // module of the cone as `getInterface` loads it (every one
                // from its interface), then `printAccumulatedWarnings`.
                #[cfg(feature = "warnings")]
                let (warnings, records) = {
                    let imports = IMPORT_BLOCKS.with(|b| b.borrow().clone());
                    let reported = REPORTED_BLOCKS.with(|b| b.borrow().clone());
                    let acc = crate::warnings::accumulate(
                        &inv.agda.pragma_options,
                        parse_warnings,
                        &c.warnings,
                        &tc_warnings,
                        &imports,
                        &reported,
                    );
                    let cone_reports = CONE_REPORTS.with(|b| b.borrow().clone());
                    let mut roots = c.own_deps.0.clone();
                    roots.sort_by_key(|n| agda_syntax::top_level_module_name::hash_dotted_module_name(n).0);
                    let own: Vec<crate::warnings::ReportEntry> =
                        acc.own.iter().filter(|e| !crate::warnings::is_rangeless(e)).cloned().collect();
                    let mut reports: Vec<&[crate::warnings::ReportEntry]> = vec![&own];
                    for k in chase_order(&roots, &c.imported, true) {
                        if let Some(r) = cone_reports.get(k) {
                            reports.push(r);
                        }
                    }
                    let warnings = crate::warnings::reports_stdout(&reports, &acc.all);
                    let records = interface_records(inv, input, parse_warnings, c, &tc_warnings, &acc);
                    (warnings, records)
                };
                write_interface(
                    inv,
                    input,
                    source,
                    m,
                    c,
                    &opts,
                    &mut cone_state,
                    cert.rows(),
                    &warnings,
                    &records,
                );
                // An interaction load keeps the checked module for the
                // top-level commands (`atTopLevel`).  A load whose printing
                // options the printer cannot honour keeps nothing, and those
                // commands refuse.
                if inv.ragda.interaction_load {
                    if let Ok(popts) = print_options_of(c, &cone_state.state) {
                        let ls = LoadedState {
                            st: std::mem::take(&mut cone_state.state),
                            scope: c.scope_resume.clone(),
                            print: agda_tc::interaction::goals::PrintState::default(),
                            opts: popts,
                            // The visited module's `iInsideScope` is the one
                            // `writeInterface` encoded and read back:
                            // `withoutPrivates`, and `atTopLevel`
                            // recomputes the inverse scope.  (A load with
                            // goals writes no interface, so it keeps the
                            // unfiltered scope.)
                            top_scope: std::rc::Rc::new(
                                c.info.scope.clone().without_privates().recompute_inverse_scope(),
                            ),
                        };
                        LOADED_ON_SUCCESS.with(|x| *x.borrow_mut() = Some(ls));
                    }
                }
                Outcome::Ok {
                    stdout: String::new(),
                }
            }
            Err(why) => Outcome::unsupported(Stage::TypeCheck, why),
        },
    };
    (out, tc_warnings)
}

/// `Cmd_metas` for a load that ended in `Verdict::Goals`: the goal list,
/// rendered while the `TCState` that holds the goals is alive.
///
/// A refusal anywhere in the printer is a refusal of the whole load — the
/// editor gets "cannot say", never a goal list with a goal missing or
/// printed differently from `agda`.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn render_goals(
    _inv: &Invocation,
    mut st: agda_tc::monad::state::TCState,
    c: &Checked,
) -> Outcome {
    let st = &mut st;
    let opts = match print_options_of(c, st) {
        Ok(o) => o,
        Err(why) => {
            return Outcome::unsupported(Stage::TypeCheck, format!("the module has goals and {why}"))
        }
    };
    let mut ps = agda_tc::interaction::goals::PrintState::default();
    // `nameAspects`' definition sites, for the info buffer.
    ps.def_site_files = LOAD_FILES.with(|x| x.borrow().as_ref().map(|(_, f)| std::rc::Rc::new(f.clone())));
    let goals = match agda_tc::interaction::goals::render_goals(st, opts, &mut ps) {
        Ok(g) => g,
        Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
            return Outcome::unsupported(
                Stage::TypeCheck,
                format!("the module has goals and printing them needs {why}, which is not implemented"),
            )
        }
        Err(e) => {
            return Outcome::unsupported(
                Stage::TypeCheck,
                format!("the module has goals and printing them failed: {e:?}"),
            )
        }
    };
    // `getAllUnsolvedWarnings`'s `UnsolvedConstraints`, for the goal
    // buffer's `———— Error ———` block.
    let errors = match agda_tc::interaction::goals::render_unsolved_constraints(st, opts, &mut ps) {
        Ok(e) => e.into_iter().collect::<Vec<(agda_syntax::position::Range, String)>>(),
        Err(agda_tc::monad::base::TCErr::NotImplemented(why)) => {
            return Outcome::unsupported(
                Stage::TypeCheck,
                format!("the module has unsolved constraints and printing them needs {why}, which is not implemented"),
            )
        }
        Err(e) => {
            return Outcome::unsupported(
                Stage::TypeCheck,
                format!("the module has unsolved constraints and printing them failed: {e:?}"),
            )
        }
    };
    // `sortInteractionPoints =<< getInteractionPoints`: every unsolved point,
    // by range.
    let mut points: Vec<(agda_syntax::position::Range, u32)> = st
        .interaction_points()
        .filter(|(_, ip)| !ip.solved)
        .map(|(ii, ip)| (st.side.range(ip.range).clone(), ii.0))
        .collect();
    points.sort_by(|a, b| a.0.cmp(&b.0));
    let state = StateCell::default();
    *state.0.borrow_mut() = Some(LoadedState {
        st: std::mem::take(st),
        scope: c.scope_resume.clone(),
        print: ps,
        opts,
        // No interface is written for a module with goals, so the visited
        // module's `iInsideScope` is the scope checker's, unfiltered.
        top_scope: std::rc::Rc::new(c.info.scope.clone().recompute_inverse_scope()),
    });
    Outcome::Goals(Box::new(LoadedGoals {
        visible: goals.visible,
        hidden: goals.hidden,
        interaction_points: points.into_iter().map(|(_, i)| i).collect(),
        warnings: String::new(),
        constraints_range: errors.first().map_or(agda_syntax::position::Range::None, |(r, _)| r.clone()),
        errors: errors.into_iter().map(|(_, s)| s).collect(),
        error_warnings: false,
        error_blocks: Vec::new(),
        rerender_warnings: None,
        state,
    }))
}

/// `writeInterface`, with the certificate that licenses it.
///
/// Split out only so that the arm above reads as one thought; it has no other
/// caller and must not acquire one. `certificate_rows` is borrowed out of a
/// live `Certificate`, which is the structural half of "an interface cannot be
/// written for a module that did not certify": there is no way to obtain those
/// rows without one.
#[cfg(all(feature = "typecheck", feature = "warnings"))]
#[allow(clippy::too_many_arguments)]
fn write_interface(
    inv: &Invocation,
    input: &std::path::Path,
    source: &str,
    m: &ParsedModule,
    c: &Checked,
    opts: &TcOptions,
    cone_state: &mut crate::typecheck::ConeState,
    certificate_rows: &[String],
    warnings: &str,
    records: &crate::iface::Records,
) {
    // `iWarnings` is recorded, and this is the parameter that carries it.
    //
    // The comment that used to stand here said the format records no warnings,
    // that this was harmless because "this build renders no scope warning at
    // all -- which is why `scripts/score.sh` matches 0 of the 160 `.warn`
    // goldens", and that the property was asserted by
    // `tests/interface_files.rs`'s
    // `a_module_with_warnings_says_the_same_thing_warm_as_cold`.
    //
    // All three had stopped being true. `crate::warnings::on_success` renders;
    // the score matches 7 of the 160; and the test's fixture warns about
    // nothing, so it passed vacuously. Measured over the 142 `test/Succeed`
    // modules that get an interface: 11 printed a warning block cold and
    // nothing warm. `emptyprimitive`, `Issue1346ModuleFixity`,
    // `Issue1886-relevance`, `Issue1886-type`, `Issue2177`, `Issue3361`,
    // `Issue8206`, `Issue947`, `ModuleDoesntExport`, `UselessHiding`, `Using`.
    //
    // The refusal that comment rejected -- write no interface for a module
    // that warned -- would also have been sound, and it was rejected on the
    // grounds that it "costs real cache coverage now to defend against a change
    // that has not happened". The change had happened, so the cost is no longer
    // hypothetical either way; recording the bytes keeps both the coverage and
    // the output.
    let module = &c.info.scope.current;
    let cone = crate::iface::cone_of(&c.imported);
    // Modules this build looked for and did not find. `unloadable_imports` has
    // already turned a *blameable* failure into a verdict, so what is left is
    // the excused one: `importPrimitives` probes for `Agda.Primitive` on every
    // file and synthesises the sorts when it is absent. A module checked
    // against a synthesised `Agda.Primitive` is not the module you get once the
    // real one is on the include path, and no hash can say so because the load
    // never happened — so the *names* are recorded and the reader checks that
    // each still fails to resolve.
    let unresolved: Vec<String> = c.import_failures.iter().map(|(n, _)| n.clone()).collect();
    // Importable only if every direct import has an image in this run (the
    // certificate chain) and the scope could be encoded exactly.
    let import: Option<(Vec<(String, u64)>, &[u8])> = match (&c.scope_payload, c.own_deps.1) {
        (Some(scope), true) => c
            .own_deps
            .0
            .iter()
            .map(|d| cone_state.image_ids.get(d).map(|id| (d.clone(), *id)))
            .collect::<Option<Vec<_>>>()
            .map(|deps| (deps, scope.as_slice())),
        _ => None,
    };
    match crate::iface::write(
        inv,
        input,
        source,
        module,
        &cone,
        &unresolved,
        opts,
        cone_state,
        certificate_rows,
        warnings,
        import,
        &own_dotted(input, m),
        records,
    ) {
        Ok(w) => crate::trace(
            inv,
            &format!(
                "import.iface: wrote {} ({} definition(s), {} bytes, {} cone module(s))",
                crate::iface::show(&crate::iface::path_for(input)),
                w.definitions,
                w.bytes,
                cone.len()
            ),
        ),
        Err(why) => crate::trace(inv, &format!("import.iface: not written: {why}")),
    }
    let _ = m;
}

#[cfg(not(all(feature = "typecheck", feature = "warnings")))]
#[allow(clippy::too_many_arguments)]
fn write_interface(
    _inv: &Invocation,
    _input: &std::path::Path,
    _source: &str,
    _m: &ParsedModule,
    _c: &Checked,
    _opts: &TcOptions,
    _cone_state: &mut crate::typecheck::ConeState,
    _certificate_rows: &[String],
) {
}

#[cfg(all(feature = "scope", not(feature = "typecheck")))]
fn typecheck(
    _inv: &Invocation,
    _file: &str,
    _m: &ParsedModule,
    _c: &mut Checked,
    _opts: TcOptions,
    _input: &std::path::Path,
    _source: &str,
    _parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    (
        Outcome::unsupported(Stage::TypeCheck, TYPECHECKER_MISSING),
        Vec::new(),
    )
}

#[cfg(not(feature = "scope"))]
fn typecheck(
    _inv: &Invocation,
    _file: &str,
    _m: &ParsedModule,
    c: &mut NoChecked,
    _opts: TcOptions,
    _input: &std::path::Path,
    _source: &str,
    _parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    match *c {}
}

/// Apply the project library's `flags:` and then the file's own
/// `{-# OPTIONS #-}` pragmas to the invocation.
///
/// `library` is `srcDefaultPragmas` for this file (see
/// [`crate::libraries::library_options`]); it is applied first, exactly as
/// `setOptionsFromSourcePragmas` applies it.
///
/// Returns the invocation the rest of the pipeline should use, or the outcome
/// the pragma itself forces.  See [`crate::pragma`].
#[cfg(all(feature = "parser", feature = "pragma-options"))]
fn file_options(
    inv: &Invocation,
    library: &[agda_driver::interaction::library::base::OptionsPragma],
    m: &ParsedModule,
    attrs: &ParsedAttrs,
) -> Result<(Invocation, TcOptions, ImporterOptions), Outcome> {
    // Agda ignores an `OPTIONS` pragma that is not before the top-level
    // module, with a benign `UselessPragma` warning
    // (`test/Succeed/Issue1076.agda`).  So do we — but a `--safe` that nothing
    // read is worth being able to see, so `-v1` says so.
    if let Some(r) = crate::pragma::misplaced(m) {
        crate::trace(
            inv,
            &format!(
                "an OPTIONS pragma at {} is not before the top-level module, so \
                 Agda ignores it and so do we (UselessPragma)",
                report::src_range(&r).map_or("?".to_owned(), |s| s.to_string())
            ),
        );
    }

    let opts = match crate::pragma::read(inv, library, m) {
        Ok(o) => o,
        Err(d) => return Err(Outcome::failed(d)),
    };
    // `setOptionsFromSourcePragmas checkConsistency src` and then
    // `checkAttributes (srcAttributes src)` (`Imports.hs:1400-1401`).
    if let Err(d) = crate::pragma::check_attributes(attrs, &opts.pragma_options) {
        return Err(Outcome::failed(d));
    }
    // The type checker's options are read out *unconditionally*, not only when
    // the file has an `OPTIONS` pragma: every `.flags` file in `~/agda/test` is
    // a command line with no pragma behind it, and `crate::pragma::read` folds
    // both into one record.
    let tc = tc_options(&opts);
    // `checkOptionsCompatible`'s `current`: the whole record, after the
    // command line and then this file's own pragmas, which is exactly what
    // upstream compares an imported interface's `iOptionsUsed` against.  Taken
    // even when the file has no pragma of its own, because the command line
    // alone can set an infective option.
    let importer = importer_options(&opts);
    if opts.count == 0 {
        return Ok((inv.clone(), tc, importer));
    }
    let mut inv = inv.clone();
    inv.agda.pragma_options.safe = opts.safe;
    inv.agda.pragma_options.warn_to_error = opts.warn_to_error;
    // Appended, not assigned: `warningModeUpdate` is a fold, and the command
    // line's `-W`s come before the file's.
    inv.agda
        .pragma_options
        .warning_words
        .extend(opts.warning_words);
    inv.ragda.unhonoured.extend(opts.unhonoured);
    inv.ragda.dropped_pragma_words.extend(opts.dropped);
    inv.ragda.option_warnings.extend(opts.option_warnings);
    inv.ragda.module_verbose = Some(crate::options::Verbosity(opts.verbose));
    Ok((inv, tc, importer))
}

#[cfg(all(feature = "parser", feature = "pragma-options", feature = "typecheck"))]
fn tc_options(o: &crate::pragma::FileOptions) -> TcOptions {
    let mut t = crate::typecheck::tc_pragma_options(&o.pragma_options);
    [t.crash_proj_like, t.crash_iapply_confluence] = o.crash_when;
    t
}

#[cfg(all(feature = "parser", feature = "pragma-options", not(feature = "typecheck")))]
fn tc_options(_o: &crate::pragma::FileOptions) -> TcOptions {}

/// This file's own `PragmaOptions`, for `crate::imports::options_compatible`.
///
/// Two bodies for the same reason `tc_options` has two: without `typecheck`
/// there is no certificate and `ImporterOptions` is `()`.
#[cfg(all(feature = "parser", feature = "pragma-options", feature = "typecheck"))]
fn importer_options(o: &crate::pragma::FileOptions) -> ImporterOptions {
    o.pragma_options.clone()
}

#[cfg(all(feature = "parser", feature = "pragma-options", not(feature = "typecheck")))]
fn importer_options(_o: &crate::pragma::FileOptions) -> ImporterOptions {}

#[cfg(not(all(feature = "parser", feature = "pragma-options")))]
fn file_options(
    inv: &Invocation,
    _library: &[agda_driver::interaction::library::base::OptionsPragma],
    _m: &ParsedModule,
    _attrs: &ParsedAttrs,
) -> Result<(Invocation, TcOptions, ImporterOptions), Outcome> {
    Ok((inv.clone(), TcOptions::default(), Default::default()))
}

// The details name the module a reader should go and look at, and how to get
// the stage switched on, rather than just saying "no".
const LITERATE_MISSING: &str = "literate Agda preprocessing is not in this build \
     (agda_syntax::parser::literate; rebuild with --features literate)";
const LEXER_MISSING: &str = "the lexer is not in this build \
     (agda_syntax::parser::lexer; rebuild with --features lexer)";
// The parse stage is wired (see `parse_module`) and verified working; this
// message only appears in a build with `--features parser` off, which on this
// branch is every build, because `agda-syntax` does not compile here: `cargo
// check -p agda-syntax` reports 64 name-resolution errors in
// `parser/grammar.rs` and `parser/helpers.rs` gating ~185 type errors behind
// them.  `port/parser-reconciliation` fixes all of them and adds the
// `impl TokenSource for Lexer` that `module_parser` needs; once it is merged,
// turning `parser` on in `Cargo.toml`'s `default` is the whole change.
const PARSER_MISSING: &str = "the parser is not in this build \
     (agda_syntax::parser::grammar::module_parser; rebuild with --features parser, \
     which needs agda-syntax to compile -- see port/parser-reconciliation)";
const SCOPE_CHECKER_MISSING: &str = "the scope checker is not in this build \
     (agda_syntax::translation::concrete_to_abstract; rebuild with --features scope)";
#[cfg(all(feature = "scope", not(feature = "typecheck")))]
const TYPECHECKER_MISSING: &str = "there is no type checker yet \
     (agda_tc)";

/// Why lexing did not produce tokens.
#[allow(dead_code)] // `Rendered` is constructed only under `--features lexer`.
enum Lexed {
    /// A real error, already rendered by `ParseError`'s own `Display`.
    Rendered(String),
    /// The lexer itself is not here yet.
    Missing,
}

/// Why parsing did not produce a module.  Same shape as [`Lexed`].
#[allow(dead_code)] // `Rendered` is constructed only under `--features parser`.
enum Parsed {
    /// A real parse error, already rendered by `ParseError`'s `Display`.
    Rendered(String),
    /// The parser is not linkable yet; see [`PARSER_MISSING`].
    Missing,
}

/// Why scope checking did not produce abstract syntax.
///
/// Three arms rather than [`Lexed`]'s two, and the extra one is the whole
/// point of this stage's error handling.  `ScopeError` mixes two things that
/// the exit-code contract must keep apart:
///
/// * **A real diagnostic.**  `NotInScope`, `ClashingDefinition`,
///   `AmbiguousName`, … — Agda would reject this program too, so we render an
///   Agda-shaped error and exit 42.  That is [`Scoped::Rendered`].
/// * **A gap in the port.**  `ScopeError::Unsupported` says in so many words
///   "this module has not been taught this construct", and the same is true
///   of a `NotInScope` raised only because an `import` could not be resolved
///   and the imported module was treated as empty.  Reporting either as a
///   diagnostic would be a wrong answer dressed as a right one, which is the
///   one thing the conformance harness must never be handed, so both become
///   [`Scoped::Incomplete`] and exit 86 with the `unimplemented` marker.
#[allow(dead_code)] // The first two arms need `--features scope`.
#[derive(Debug)]
enum Scoped {
    /// A real scope error, rendered as Agda renders it.
    Rendered(String),
    /// The scope checker ran and did not finish the job.  One line of
    /// English, for the `unimplemented` marker.
    Incomplete(String),
    /// The scope checker is not linked in; see [`SCOPE_CHECKER_MISSING`].
    Missing,
}

/// Everything one scope check produced, with the `ScopeM` itself dropped.
///
/// `ScopeM` borrows the [`ImportResolver`], so it cannot outlive
/// [`scope_check`]; the three fields a caller can still use are lifted out.
///
/// [`ImportResolver`]: agda_syntax::scope::monad::ImportResolver
#[cfg(feature = "scope")]
pub struct Checked {
    /// `TopLevelInfo`: the abstract declarations and the scope they were
    /// checked in.
    pub info: agda_syntax::translation::concrete_to_abstract::TopLevelInfo,
    /// `stTCWarnings`, filtered to the scope checker's own.
    ///
    /// Collected and **not printed**.  Agda prints its scope warnings on
    /// stdout, but rendering them needs the `Pretty` instances for the
    /// warning payloads, which are not ported; printing approximations would
    /// corrupt a stdout comparison.  A build that advertises a suite has to
    /// deal with this — see `crate::conformance`, which advertises none.
    pub warnings: Vec<agda_syntax::scope::monad::ScopeWarning>,
    /// `ScopeM::warning_ranges`: where each of `warnings` was raised, as
    /// the scope check left them (aligned only while `warnings` is).
    pub warning_ranges: Vec<Option<agda_syntax::position::Range>>,
    /// Modules an `import` named that the resolver could not find.  Non-empty
    /// means this scope check was done against an incomplete scope.
    pub unresolved_imports: Vec<agda_syntax::scope::monad::UnresolvedImport>,
    /// `stInteractionPoints`: the range of every `?` the scope checker met,
    /// indexed by `InteractionId`.
    ///
    /// Handed to the type checker before this module's own declarations are
    /// checked; see `crate::typecheck::check_cone_keeping_state` and
    /// `agda_tc::meta_vars::register_interaction_points`.  Non-empty is a
    /// statement about the **file** rather than about the checker — it is
    /// derived from the parse tree, so a hole in a declaration the elaborator
    /// never reaches is in here too.
    pub interaction_points: Vec<agda_syntax::position::Range>,
    /// `(module name, why)` for every load [`crate::imports`] gave up on,
    /// including ones a *transitively* imported module asked for.  A superset
    /// of `unresolved_imports`, which names only this file's own imports.
    pub import_failures: Vec<(String, String)>,
    /// [`crate::imports::FileImports::failure_at`], one per `import_failures`.
    pub import_failure_at: Vec<usize>,
    /// [`crate::imports::FileImports::failure_ranges`], one per `import_failures`.
    pub import_failure_ranges: Vec<agda_syntax::position::Range>,
    /// [`crate::imports::FileImports::scope_errors`].
    pub import_scope_errors: std::collections::HashMap<String, crate::imports::ImportScopeError>,
    /// Every module that *did* load, in dependency order, with its abstract
    /// declarations.
    ///
    /// This is what `Imports.typeCheckMain` gets out of `getInterface` — minus
    /// the one thing an `Interface` has and this does not, which is a checked
    /// signature.  See [`crate::typecheck::check_cone`] for what the type
    /// checker does with it and for why an import it could not certify cannot
    /// be laundered into an accept.
    pub imported: Vec<crate::imports::Imported>,
    /// The command line's `-W` words: every module starts from them
    /// (`warningModeUpdate` is a fold), an import's own pragmas coming after.
    pub cmdline_warning_words: Vec<String>,
    /// `stUnusedImportsState` at the end of the scope check (`warnUnusedImports`).
    pub unused_imports: agda_syntax::scope::base::UnusedImportsState,
    /// `optQualifiedInstances` of this module.
    pub qualified_instances: bool,
    /// This module's own direct imports, in resolution order, and whether
    /// every import it asked for loaded: the `iImportedModules` of its
    /// interface.
    pub own_deps: (Vec<String>, bool),
    /// The `SCOPE` section for this module's interface, when one will be
    /// written and the import surface could be encoded exactly; see
    /// `crate::imports::FileImports::import_surface`.
    pub scope_payload: Option<Vec<u8>>,
    /// **Interaction loads only**: the scope checker's state at the end of
    /// the load, so that a later `Cmd_give` can scope-check its expression
    /// where the hole is.  `None` for a batch run.
    pub scope_resume: Option<Box<agda_syntax::scope::monad::ScopeResume>>,
    /// The printing options of this file's options record (library flags,
    /// command line, `{-# OPTIONS #-}`, in `setOptionsFromSourcePragmas`'
    /// order), for a goal printer.
    pub print_flags: PrintFlags,
    /// `FileImports::may_write_any_interface`: whether any module of the
    /// cone may get an image (the primitive library's may, under
    /// `--ignore-interfaces` and `--no-write-interfaces` too).
    pub may_write_imports: bool,
    /// The cone's type check as far as it ran while this file was scope
    /// checked (`crate::typecheck::ConeCheck`); [`typecheck`] finishes it.
    pub cone: crate::imports::EarlyCone,
    /// What this scope check asked its import resolver and was answered,
    /// for [`whole_scopes`] to repeat it without loading anything.
    pub import_answers: std::rc::Rc<ImportAnswers>,
}

/// The pragma options `InternalToAbstract`/`AbstractToConcrete` read, as
/// plain booleans.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrintFlags {
    pub show_implicit: bool,
    pub show_irrelevant: bool,
    pub postfix_projections: bool,
    pub show_generalized: bool,
    pub show_identity_substitutions: bool,
    pub print_pattern_synonyms: bool,
    pub keep_pattern_variables: bool,
    pub hidden_argument_puns: bool,
    pub unicode: bool,
}

impl Default for PrintFlags {
    /// Upstream's defaults (`Options/Types.hs`).
    fn default() -> PrintFlags {
        PrintFlags {
            show_implicit: false,
            show_irrelevant: false,
            postfix_projections: true,
            show_generalized: true,
            show_identity_substitutions: false,
            print_pattern_synonyms: true,
            keep_pattern_variables: true,
            hidden_argument_puns: false,
            unicode: true,
        }
    }
}

#[cfg(feature = "typecheck")]
fn print_flags_of(o: &ImporterOptions) -> PrintFlags {
    use agda_driver::interaction::options::types::UnicodeOrAscii;
    PrintFlags {
        show_implicit: o.show_implicit.collapse(),
        show_irrelevant: o.show_irrelevant.collapse(),
        postfix_projections: o.postfix_projections.collapse(),
        show_generalized: o.show_generalized.collapse(),
        show_identity_substitutions: o.show_identity_substitutions.collapse(),
        print_pattern_synonyms: o.print_pattern_synonyms.collapse(),
        keep_pattern_variables: o.keep_pattern_variables.collapse(),
        hidden_argument_puns: o.opt_hidden_argument_puns(),
        unicode: o.use_unicode.collapse() == UnicodeOrAscii::UnicodeOk,
    }
}

#[cfg(not(feature = "typecheck"))]
fn print_flags_of(_o: &ImporterOptions) -> PrintFlags {
    PrintFlags::default()
}

/// The type the scope stage produces when it cannot run: uninhabited, as
/// [`NoModule`] is.
#[cfg(not(feature = "scope"))]
pub enum NoChecked {}

/// `scopeCheckModule`: resolve every name and produce abstract syntax.
///
/// Upstream this is `Agda.Interaction.Imports.createInterface`'s middle,
/// `toAbstract (TopLevel …)` run in `TCM`.  Here the state is a [`ScopeM`],
/// which needs one service this binary has to supply: an
/// [`ImportResolver`].  [`crate::imports::FileImports`] is it — see there for
/// where it looks and what it does not do — and [`Scoped::Incomplete`] for
/// what an import it cannot load costs and how that is kept honest.
///
/// [`ScopeM`]: agda_syntax::scope::monad::ScopeM
/// [`ImportResolver`]: agda_syntax::scope::monad::ImportResolver
/// `isBuiltinModuleWithSafePostulates` (`Monad/State.hs:419`), asked of a
/// path rather than of a `FileId`.
///
/// Upstream this is a lookup in `stBuiltinModuleIds`, which the driver fills
/// by running `Agda.Interaction.Library.classifyBuiltinModule_` over every
/// file it loads.  That function is
///
/// ```haskell
/// classifyBuiltinModule_ primLibDir fp = do
///   f <- relativizeAbsolutePath fp primLibDir
///   guard $ f `Set.member` builtinModules
///   ...
/// ```
///
/// so the whole question is "is this file `primLibDir/<one of these names>`".
///
/// # Deviation from the Haskell original: where `primLibDir` comes from
///
/// This build has no Agda data directory (`--print-agda-dir` is
/// `Effect::Unhonoured`), so it cannot ask `getPrimitiveLibDir`.  What it can
/// do is recognise the directory by its shape: `libToTCM` puts
/// `<datadir>/lib/prim` on the include path and `getPrimitiveLibDir` returns
/// that same path, so the primitive library is always the directory whose
/// last two components are `lib/prim`.  This looks for that pair and
/// relativises against it.
///
/// The approximation is **lenient in one direction and one only**: a user
/// file placed at `.../lib/prim/Agda/Builtin/Bool.agda` would be exempted
/// from `SafeFlagPostulate` — and, since `niceDecls`' `safeButNotBuiltin`
/// reads the same answer, from `PragmaCompiled` and the `SafeFlag*` pragma
/// warnings too — when upstream, whose `primLibDir` is its own
/// installation, would not exempt it.  That is a file deliberately
/// impersonating the primitive library, and the same file already shadows
/// the real `Agda.Builtin.Bool` for every other purpose.  Everything else
/// errs the other way: a builtin module reached by any other path is *not*
/// exempted, so it is over-rejected, which is the direction this port's rule
/// asks for.
///
/// `builtinModulesWithUnsafePostulates` (`Agda/Builtin/TrustMe.agda`,
/// `Agda/Builtin/Equality/Rewrite.agda`) is deliberately absent: those two
/// are builtin modules that are *not* exempted, which is exactly the answer
/// `false` gives.
#[cfg(feature = "scope")]
pub(crate) fn builtin_module_with_safe_postulates(input: &std::path::Path) -> bool {
    /// `primitiveModules ∪ (agdaBuiltin <$> ...)`, i.e.
    /// `builtinModulesWithSafePostulates` (`Interaction/Library.hs:174`),
    /// spelled with `/` because that is what the comparison below builds.
    const SAFE: &[&str] = &[
        "Agda/Primitive.agda",
        "Agda/Primitive/Cubical.agda",
        "Agda/Builtin/Bool.agda",
        "Agda/Builtin/Char.agda",
        "Agda/Builtin/Char/Properties.agda",
        "Agda/Builtin/Coinduction.agda",
        "Agda/Builtin/Cubical/Equiv.agda",
        "Agda/Builtin/Cubical/Glue.agda",
        "Agda/Builtin/Cubical/HCompU.agda",
        "Agda/Builtin/Cubical/Id.agda",
        "Agda/Builtin/Cubical/Path.agda",
        "Agda/Builtin/Cubical/Sub.agda",
        "Agda/Builtin/Equality/Erase.agda",
        "Agda/Builtin/Equality.agda",
        "Agda/Builtin/Erased/Funext.agda",
        "Agda/Builtin/Erased/Propext.agda",
        "Agda/Builtin/Erased/Quotient.agda",
        "Agda/Builtin/Float.agda",
        "Agda/Builtin/Float/Properties.agda",
        "Agda/Builtin/FromNat.agda",
        "Agda/Builtin/FromNeg.agda",
        "Agda/Builtin/FromString.agda",
        "Agda/Builtin/Int.agda",
        "Agda/Builtin/IO.agda",
        "Agda/Builtin/List.agda",
        "Agda/Builtin/Maybe.agda",
        "Agda/Builtin/Nat.agda",
        "Agda/Builtin/Reflection.agda",
        "Agda/Builtin/Reflection/Properties.agda",
        "Agda/Builtin/Reflection/External.agda",
        "Agda/Builtin/Sigma.agda",
        "Agda/Builtin/Size.agda",
        "Agda/Builtin/Strict.agda",
        "Agda/Builtin/String.agda",
        "Agda/Builtin/String/Properties.agda",
        "Agda/Builtin/Unit.agda",
        "Agda/Builtin/Word.agda",
        "Agda/Builtin/Word/Properties.agda",
    ];

    prim_relative(input).is_some_and(|rel| SAFE.contains(&rel.as_str()))
}

/// `relativizeAbsolutePath fp primLibDir`, as a `/`-joined string.
///
/// Extracted from [`builtin_module_with_safe_postulates`] when
/// [`primitive_module_kind`] needed the same answer; the deviation note on
/// that function — how `primLibDir` is recognised, and the one direction in
/// which the recognition is lenient — is the note for this one too, and both
/// callers inherit it rather than restating it.
#[cfg(feature = "scope")]

/// `isBuiltinModule` (`Monad/State.hs:412`), asked of a path.
///
/// Upstream looks a `FileId` up in `lensBuiltinModuleIds`, which is populated
/// from `builtinModules` -- every file of the prim library. A path-shaped
/// answer is therefore "does this live under `lib/prim`", which is exactly what
/// [`prim_relative`] decides, and which [`primitive_module_kind`] already uses
/// for its narrower two-constructor question.
///
/// The sole consumer is [`crate::iface::Policy::reads_module`], which needs the
/// *broad* predicate: `--ignore-interfaces` exempts the whole prim library, not
/// just `Agda.Primitive` and `Agda.Primitive.Cubical`.
#[must_use]
pub(crate) fn is_builtin_module_path(input: &std::path::Path) -> bool {
    prim_relative(input).is_some()
}
fn prim_relative(input: &std::path::Path) -> Option<String> {
    let comps: Vec<&str> = input
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => s.to_str(),
            _ => None,
        })
        .collect();
    // The *last* `lib/prim` pair, so a datadir that itself lives under one
    // still relativises against the innermost.
    let i = comps
        .windows(2)
        .rposition(|w| w == ["lib", "prim"])
        .map(|i| i + 2)?;
    Some(comps[i..].join("/"))
}

/// `classifyBuiltinModule_`'s two *primitive* answers
/// (`Interaction/Library.hs:240`), asked of a path.
///
/// ```haskell
/// else if f == agdaPrimitive        then pure IsAgdaPrimitive
/// else if f == agdaPrimitiveCubical then pure IsAgdaPrimitiveCubical
/// ```
///
/// with `agdaPrimitive = "Agda" </> "Primitive.agda"` and
/// `agdaPrimitiveCubical = "Agda" </> "Primitive" </> "Cubical.agda"`
/// (`Interaction/Library.hs:163`), and `primitiveModules` the set of the two.
///
/// The other two `IsBuiltinModule` constructors are not returned: the only
/// consumer, `crate::imports`' transcription of
/// `getOptionsCompatibilityWarnings`, branches on `isPrimitiveModule` and
/// treats `IsBuiltinModuleWithSafePostulates` and `IsBuiltinModule` exactly as
/// it treats a plain user module, so an `Option<bool>`-shaped answer would be
/// three ways of saying the same thing.
/// [`builtin_module_with_safe_postulates`] is the predicate for the other
/// distinction and stays separate.
#[cfg(feature = "scope")]
pub(crate) fn primitive_module_kind(input: &std::path::Path) -> Option<PrimitiveModule> {
    match prim_relative(input)?.as_str() {
        "Agda/Primitive.agda" => Some(PrimitiveModule::IsAgdaPrimitive),
        "Agda/Primitive/Cubical.agda" => Some(PrimitiveModule::IsAgdaPrimitiveCubical),
        _ => None,
    }
}

/// The two constructors of `IsBuiltinModule` that satisfy `isPrimitiveModule`
/// (`Monad/Base/Types.hs:176`).
///
/// Upstream's enum has four constructors and this has two, because the two
/// that are missing are the ones its only consumer does not distinguish; see
/// [`primitive_module_kind`].
#[cfg(feature = "scope")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PrimitiveModule {
    /// `Agda.Primitive`.
    IsAgdaPrimitive,
    /// `Agda.Primitive.Cubical`.
    IsAgdaPrimitiveCubical,
}

#[cfg(feature = "scope")]
fn scope_check(
    inv: &Invocation,
    cmdline: &Invocation,
    importer_options: ImporterOptions,
    input: &std::path::Path,
    m: &ParsedModule,
) -> Result<Checked, Scoped> {
    use agda_syntax::scope::monad::{ScopeError, ScopeM};
    use agda_syntax::translation::concrete_to_abstract::scope_check_module;
    // The file's own `--show-implicit`/`--show-irrelevant`, set before
    // anything is checked: a failed interaction load's status shows them.
    #[cfg(feature = "typecheck")]
    if inv.ragda.interaction_load && REPLAY.with(|r| r.borrow().is_none()) {
        let f = print_flags_of(&importer_options);
        LOAD_PRAGMA_STATUS.with(|p| p.set(Some((f.show_implicit, f.show_irrelevant))));
        let _ = agda_tc::reflection::to_abstract::take_leaked_show_all();
    }

    // `certifying`, not `new`: the resolver has to be able to read each module
    // it loads under that module's own `{-# OPTIONS #-}` and to compare them
    // with this file's.  `cmdline` rather than `inv` is load-bearing — see
    // `crate::imports::Certifying`.
    let mut imports = crate::imports::FileImports::certifying(
        &inv.agda.include_paths,
        input,
        &m.name,
        cmdline,
        importer_options.clone(),
    );
    // `typeCheckMain`'s `importPrimitiveModules` (`Imports.hs:707`), after
    // `setOptionsFromSourcePragmas` for this file and before anything else is
    // loaded: `optLoadPrimitives` is read off the merged record, as
    // `sm.options.load_primitives` is below.
    // A scope check for [`whole_scopes`] loads nothing: it is answered what
    // the first one was ([`ImportAnswers`]).
    let replay = REPLAY.with(|r| r.borrow_mut().take());
    if replay.is_none() {
        #[cfg(feature = "typecheck")]
        let load_primitives = importer_options.opt_load_primitives();
        #[cfg(not(feature = "typecheck"))]
        let load_primitives = !inv
            .ragda
            .option_words
            .iter()
            .rev()
            .find(|w| *w == "--load-primitives" || *w == "--no-load-primitives")
            .is_some_and(|w| w == "--no-load-primitives");
        imports.import_primitive_modules(load_primitives, primitive_module_kind(input));
    }
    let may_write_imports = imports.may_write_any_interface();
    let writes_ifaces = imports.writes_interfaces();
    // Each import is type checked as soon as its scope check is done, as
    // upstream's `getInterface` does from inside `scopeCheckImport`
    // (`crate::typecheck::ConeCheck`), in a batch run that goes on to type
    // check: not a second scope check ([`whole_scopes`]), not an interaction
    // load (which keeps the old order: its display state is set up for the
    // whole cone at once), and not a run that stops before type checking.
    #[cfg(feature = "typecheck")]
    if replay.is_none()
        && !inv.ragda.interaction_load
        && !inv.agda.only_scope_checking
        && inv.ragda.dump.is_none()
        && gate(inv, Stage::TypeCheck).is_none()
    {
        let writer = may_write_imports.then(|| import_writer(inv.clone(), cmdline.agda.pragma_options.warning_words.clone()));
        imports.start_cone(crate::typecheck::ConeCheck::new(
            crate::typecheck::AuditMode::Batch,
            writer,
        ));
    }
    // An interaction load's cone, the same way, for the one case that needs
    // it before the scope check is over: an import with no file, which is
    // upstream's error only if every module loaded before it checks
    // (`crate::imports::FileImports::stop_at_file_not_found`).
    #[cfg(feature = "typecheck")]
    if replay.is_none()
        && inv.ragda.interaction_load
        && !inv.agda.only_scope_checking
        && inv.ragda.dump.is_none()
        && gate(inv, Stage::TypeCheck).is_none()
    {
        let writer = may_write_imports.then(|| import_writer(inv.clone(), cmdline.agda.pragma_options.warning_words.clone()));
        imports.defer_cone(Box::new(move || {
            crate::typecheck::ConeCheck::new(crate::typecheck::AuditMode::Batch, writer)
        }));
    }
    let mut asking = Asking { inner: &mut imports, asked: Vec::new() };
    let mut replaying = Replaying { answers: replay.clone(), next: 0, diverged: false };
    let resolver: &mut dyn agda_syntax::scope::monad::ImportResolver =
        if replay.is_some() { &mut replaying } else { &mut asking };
    let mut sm = ScopeM::new(resolver);
    // The type checker reads only `in_scope` and `current` of a scope
    // annotation (`rules::term::set_scope`); see `ScopeM::snapshot`.
    //
    // An interaction load also *prints* in those scopes — a goal's names are
    // spelled by the inverse maps of the scope its `?` was checked in
    // (`agda_tc::interaction::abs_to_con`) — so this file, and only this
    // file, keeps whole snapshots then.  The import cone stays slim
    // (`crate::imports`), which is where the memory the slim snapshots save
    // actually lives.
    //
    // A batch run prints in them too, but rarely (a warning that names
    // something): it keeps slim snapshots, and gets the whole one of a
    // printing site from a scope check that collects them
    // ([`whole_scopes`]).
    let snapshots = SNAPSHOTS.with(std::cell::Cell::get);
    sm.options.slim_snapshots = !inv.ragda.interaction_load;
    if snapshots == Snapshots::Collect {
        sm.collect_snapshots();
    }
    // The checked file's declarations reach the type checker under their
    // module (`with_current_module`), unlike an import's, so a pragma's
    // module test and its warning are the type checker's there.
    sm.options.checker_tests_pragma_modules = true;
    // The file on the command line mints its names under **its own module's**
    // hash, exactly as `crate::imports::FileImports::load` does for a module
    // reached through an `import`.
    //
    // `ScopeM::new` defaults the supply to `ModuleNameHash::NONE`, which was
    // this build's only assignment for the top-level file, and that default is
    // what made a `NameId` depend on the command line: the same module got
    // `NONE` when it was checked and a different hash when it was imported, so
    // no interface written for it could ever be believed by an importing run —
    // and worse, `NONE` was shared with every *import's* names under the old
    // load-order counter, which starts its counters at 0 too.  See the note at
    // the hash's assignment in `crate::imports::FileImports::load`.
    //
    // `m.name` is the module name as the file declares it, which is the same
    // string an `import` of this module would spell and the same string
    // `FileImports::load` hashes.
    sm.supply = agda_syntax::abstract_syntax::name::NameIdSupply::new(
        agda_syntax::top_level_module_name::hash_dotted_module_name(&own_dotted(input, m)),
    );
    // `optSafe`, from the command line or from this file's own
    // `{-# OPTIONS --safe #-}`.  This is what makes the nicifier raise
    // `SafeFlagTerminating` and the rest of `unsafeDeclarationWarning`;
    // `crate::warnings` is what then makes them fatal.  Before both, an
    // in-file `--safe` had no effect whatsoever.
    sm.options.safe_mode = inv.agda.pragma_options.safe;
    // `checkNoShadowing`'s guard, `ShadowingInTelescope_ \`member\`
    // (optWarningMode opts ^. warningSet)` (`Scope/Monad.hs:185`).  Not in
    // `usualWarnings`, so it is on only under `-WShadowingInTelescope`.
    #[cfg(feature = "warnings")]
    {
        use agda_driver::interaction::options::warnings::WarningName;
        sm.options.warn_shadowing_in_telescope = crate::warnings::warning_mode(
            &inv.agda.pragma_options,
        )
        .contains(WarningName::ShadowingInTelescope);
    }
    // `isBuiltinModuleWithSafePostulates` for *this* file: the other half of
    // `checkAllowedAxiom`, and the other half of `niceDecls`'
    // `safeButNotBuiltin`, which is what lets the shipped
    // `Agda/Primitive/Cubical.agda` carry `COMPILE` pragmas under `--safe`.
    // See [`builtin_module_with_safe_postulates`].
    sm.options.builtin_module_with_safe_postulates = builtin_module_with_safe_postulates(input);
    // `importPrimitives` (`ConcreteToAbstract.hs:1594-1611`) builds its
    // using-list from `optImportSorts`, `isPropEnabled` and
    // `isTwoLevelEnabled`, all read off `pragmaOptions`: the record that
    // `setOptionsFromSourcePragmas` built from the library's `flags:`
    // (`srcDefaultPragmas`, `getLibraryOptions`), then the command line, then
    // this file's own `{-# OPTIONS #-}` (`Imports.hs` `setOptionsFromPragma`).
    // `importer_options` is that record (`crate::pragma::read` folds the
    // three in that order), so this reads it exactly as
    // `crate::imports::FileImports::front_end` does for an imported module.
    //
    // Before, this re-derived the flags from the command-line words alone,
    // and `read_options_pragmas` from the file's own pragma, so a library
    // `flags: --no-import-sorts` never reached the top-level file: `X : Set₁`
    // was accepted under it, where agda reports `NotInScope` (a wrong
    // accept; `scripts/lib-flags-oracle.sh`).  `read_options_pragmas` still
    // re-reads the file's own words afterwards, which is idempotent: they are
    // the last layer of the fold already.
    #[cfg(feature = "typecheck")]
    {
        let o = &importer_options;
        sm.options.prop = o.opt_prop();
        // `isTwoLevelEnabled = optTwoLevel || isJust optCubical`
        // (`TypeChecking/Monad/Options.hs:423`).
        sm.options.two_level = o.opt_two_level() || o.opt_cubical().is_some();
        // The raw field, not the `optImportSorts` accessor: `ScopeOptions`
        // keeps the `&& optLoadPrimitives` conjunct (`Base.hs:432`) in its own
        // `opt_import_sorts`, so a later `--import-sorts` in the file's own
        // pragma cannot undo a library `--no-load-primitives`.
        sm.options.import_sorts = o.import_sorts.collapse();
        sm.options.load_primitives = o.opt_load_primitives();
        sm.options.rewriting = o.opt_rewriting();
        sm.options.hidden_argument_puns = o.opt_hidden_argument_puns();
        sm.options.copatterns = o.opt_copatterns();
        // `filterQualified` (`InstanceArguments.hs:365`) reads the inverse
        // name map of a recorded scope, which a slim snapshot drops: keep
        // whole snapshots under `--no-qualified-instances`.
        if !o.opt_qualified_instances() {
            sm.options.slim_snapshots = false;
        }
    }
    // `registerModuleOpening` records only when an `UnusedImports` warning is
    // on (`UnusedImports.hs`, `stWarningSet`).
    #[cfg(feature = "warnings")]
    {
        use agda_driver::interaction::options::warnings::WarningName;
        let mode = crate::warnings::warning_mode(&inv.agda.pragma_options);
        sm.options.warn_unused_imports =
            mode.contains(WarningName::UnusedImports) || mode.contains(WarningName::UnusedImportsAll);
    }
    // Without the type checker there is no merged record (`ImporterOptions`
    // is `()`), and the command line's words are what there is.
    #[cfg(not(feature = "typecheck"))]
    for w in &inv.ragda.option_words {
        match w.as_str() {
            "--prop" => sm.options.prop = true,
            "--no-prop" => sm.options.prop = false,
            // `isTwoLevelEnabled` is `optTwoLevel || isJust optCubical`, and
            // `--cubical` is `Effect::Unhonoured(Stage::ScopeCheck)` in
            // `crate::options`, so a run that reaches here cannot have it.
            "--two-level" => sm.options.two_level = true,
            "--no-two-level" => sm.options.two_level = false,
            "--rewriting" => sm.options.rewriting = true,
            "--no-rewriting" => sm.options.rewriting = false,
            "--hidden-argument-puns" => sm.options.hidden_argument_puns = true,
            "--no-hidden-argument-puns" => sm.options.hidden_argument_puns = false,
            "--copatterns" => sm.options.copatterns = true,
            "--no-copatterns" => sm.options.copatterns = false,
            "--import-sorts" => sm.options.import_sorts = true,
            "--no-import-sorts" => sm.options.import_sorts = false,
            // The other conjunct of the `optImportSorts` accessor
            // (`Base.hs:432`), which `ScopeOptions::opt_import_sorts` applies.
            // Its twin over the file's own pragma is
            // `concrete_to_abstract::read_options_pragmas`.
            "--load-primitives" => sm.options.load_primitives = true,
            "--no-load-primitives" => sm.options.load_primitives = false,
            _ => {}
        }
    }
    // `expectedMName` of `toAbstract (TopLevel …)`, which for the file on the
    // command line is `Agda.Interaction.Imports.moduleName` (`Imports.hs:233`):
    // the declared header, or `rootNameModule file` when the header is `_`.
    // Read only by the issue-#1077 check, which needs the second case.
    sm.expected_module_name = Some({
        use agda_syntax::concrete::name::IsNoName;
        if m.name.is_no_name() {
            vec![root_name_module(input)]
        } else {
            m.name.qname_parts().iter().map(|n| n.to_raw_name()).collect()
        }
    });
    // `unicodeOrAsciiEffect` (`Options/Base.hs:1149`): upstream switches the
    // concrete printer's glyphs as this file's options are set, before its
    // declarations are scope checked, so a scope error's body (which prints
    // the declaration) is already printed with them.  Set again after, since
    // an import checked from source on the way set its own.
    let set_glyphs = || {
        use agda_driver::interaction::options::types::UnicodeOrAscii;
        agda_syntax::concrete::glyph::unsafe_set_unicode_or_ascii(
            if importer_options.use_unicode.collapse() == UnicodeOrAscii::UnicodeOk {
                agda_syntax::concrete::glyph::UnicodeOk
            } else {
                agda_syntax::concrete::glyph::AsciiOnly
            },
        )
    };
    set_glyphs();
    let result = scope_check_module(&mut sm, m);
    set_glyphs();
    if replay.is_some() {
        // [`whole_scopes`]' scope check: the snapshots are all it is for.
        let whole = sm.take_collected_snapshots();
        drop(sm);
        if result.is_ok() && !replaying.diverged {
            COLLECTED.with(|c| *c.borrow_mut() = whole);
        }
        return Err(Scoped::Missing);
    }
    let unresolved = std::mem::take(&mut sm.unresolved_imports);
    let warnings = std::mem::take(&mut sm.warnings);
    let warning_ranges = std::mem::take(&mut sm.warning_ranges);
    let unused_imports_state = std::mem::take(&mut sm.unused_imports);
    #[cfg(feature = "typecheck")]
    let qualified_instances = importer_options.opt_qualified_instances();
    #[cfg(not(feature = "typecheck"))]
    let qualified_instances = true;
    // `stInteractionPoints` after `toAbstract (TopLevel …)`.  Taken even when
    // the scope check *failed*: the points are only ever used to refuse, and a
    // failed scope check does not produce a `Checked` anyway.
    let interaction_points: Vec<agda_syntax::position::Range> = sm
        .interaction_points
        .iter()
        .map(|ip| ip.range.clone())
        .collect();
    // `clEnv e ^. eCall`: the frame the innermost failing scope check was
    // under.  Taken before `sm` goes, and meaningful only on the `Err` arm
    // below — a scope check that succeeded leaves it `None`.
    let error_call = sm.error_call.take();
    // What an interface of this module needs for its `SCOPE` section, taken
    // while `sm` still holds it; only when an interface will be written.
    let surface_inputs = writes_ifaces.then(|| {
        (
            sm.pattern_syns.len(),
            sm.user_warnings
                .iter()
                .map(|(q, s)| (q.clone(), s.clone()))
                .collect::<Vec<_>>(),
            sm.warning_on_import.clone(),
            sm.untyped_builtins
                .iter()
                .map(|(b, q)| (*b, q.clone()))
                .collect::<Vec<_>>(),
        )
    });
    let print_flags = print_flags_of(&importer_options);
    let scope_resume = inv
        .ragda
        .interaction_load
        .then(|| Box::new(sm.suspend()));
    drop(sm);
    let asked = std::mem::take(&mut asking.asked);
    let failures = std::mem::take(&mut imports.failures);
    let failure_at = std::mem::take(&mut imports.failure_at);
    let failure_ranges = std::mem::take(&mut imports.failure_ranges);
    let import_scope_errors = std::mem::take(&mut imports.scope_errors);
    let not_found = imports.not_found.take();
    let imported = imports.take_imported();

    // The one load the *scope checker* asks for rather than the program:
    // `importPrimitives` probes for `Agda.Primitive` on every file, and when
    // it is not there it synthesises the sorts instead (see
    // `concrete_to_abstract::import_primitives`).  So its failure is already
    // compensated and must not count as a reason a name went missing — if it
    // did, then with no `Agda.Primitive` on the include path *every* scope
    // error would be excused and exit 86, and the 42 arm would be dead.
    //
    // A file that writes `open import Agda.Primitive` itself is unaffected:
    // that import goes through `scopeCheckImport`, which records it in
    // `ScopeM::unresolved_imports`, which is consulted separately.
    let blameable: Vec<(String, String)> = failures
        .iter()
        .filter(|(n, _)| n != "Agda.Primitive")
        .cloned()
        .collect();

    let own_deps = imports.root_frame();
    // The scope check stops at its first error, so every import failure was
    // recorded before it.  A `FileNotFound` the chase stopped at
    // (`crate::imports::FileImports::stop_at_file_not_found`) is that error,
    // raised in whichever module made the import.
    // Under `-j` upstream's `chaseModule` resolves this file's imports before
    // it scope-checks the file, so a missing one can be raised ahead of an
    // error that comes before it in the text (measured: `z = w` above `open
    // import Missing` is `FileNotFound` under `-j`, `NotInScope` without).
    // Which of the two wins is not decided here, so such a run refuses.
    let parallel_missing = match (&result, &inv.agda.parallel_checking) {
        (Ok(_), _) | (Err(_), crate::options::Parallelism::Sequential) => None,
        (Err(_), _) => crate::chase::import_stmts(&m.decls)
            .into_iter()
            .map(|(d, _)| d)
            .find(|d| imports.locate_dotted(d).is_none()),
    };
    let import_error = if let (Err(_), Some(nf)) = (&result, not_found) {
        Some(scope_diagnostic(&nf.error, None).with_context(nf.call))
    } else if result.is_err() {
        first_import_error(
            inv,
            &failures,
            &failure_at,
            &unresolved,
            &import_scope_errors,
            &imports.take_cone(),
        )
    } else {
        None
    };
    match result {
        Ok(info) => Ok(Checked {
            cmdline_warning_words: cmdline.agda.pragma_options.warning_words.clone(),
            unused_imports: unused_imports_state,
            qualified_instances,
            scope_payload: match &surface_inputs {
                Some((own_syns, uw, iw, ub)) if own_deps.1 => imports.import_surface(
                    &info.scope,
                    &own_deps.0,
                    *own_syns,
                    &info.pattern_syns,
                    uw,
                    iw,
                    ub,
                ),
                _ => None,
            },
            own_deps,
            // After `import_surface`, the cache's last reader.
            import_answers: {
                let scopes =
                    imports.take_scopes(asked.iter().filter(|a| a.1).map(|a| a.0.as_str()));
                // Every answer, for an *imported* module's second scope
                // check (`crate::imports::whole_scopes_of_import`).
                imports.stash_scopes();
                for (k, s) in &scopes {
                    crate::imports::stash_scope(k, s);
                }
                std::rc::Rc::new(ImportAnswers { scopes, asked })
            },
            info,
            warnings,
            warning_ranges,
            unresolved_imports: unresolved,
            import_failures: failures,
            imported,
            interaction_points,
            scope_resume,
            print_flags,
            may_write_imports,
            import_failure_at: failure_at,
            import_failure_ranges: failure_ranges,
            import_scope_errors,
            cone: imports.take_cone(),
        }),
        Err(e) if parallel_missing.is_some() => Err(Scoped::Incomplete(format!(
            "{}, but under -j agda resolves this file's imports before scope \
             checking it, and {} finds no file: which error it raises first is \
             not decided (crate::imports)",
            e.summary(),
            parallel_missing.unwrap_or_default()
        ))),
        // An import that failed before this file's error was raised is where
        // upstream's chase stopped, when it is known to be an Agda error
        // (see [`first_import_error`]).
        Err(_) if import_error.is_some() => {
            Err(Scoped::Rendered(import_error.map(|d| d.to_string()).unwrap_or_default()))
        }
        // Not a gap in the port: this file really is ill-scoped.
        // The warnings raised before it are the caller's to print, with the
        // parser's ([`scope_failure_text`]).
        Err(e) if !blames_the_port(&e, &unresolved, &blameable) => {
            SCOPE_FAILURE_WARNINGS.with(|w| *w.borrow_mut() = Some(warnings.clone()));
            Err(Scoped::Rendered(scope_diagnostic(&e, error_call.as_ref()).to_string()))
        }
        Err(ScopeError::Unsupported(_, what)) => Err(Scoped::Incomplete(format!(
            "{what} (agda_syntax::translation::concrete_to_abstract)"
        ))),
        // An import that `checkModuleName` (or `findFile'`'s ambiguity test)
        // rejected is fatal upstream at the `import`, before the name this
        // error is about could be looked up.  So that is the verdict, not
        // "the port is incomplete".  Restricted to those four reasons, which
        // are decided against exactly upstream's include directories
        // (`crate::imports::check_module_name`).  `FileNotFound` is not
        // among them: where it is upstream's first error the chase already
        // stopped at it (`import_error` above, via
        // `crate::imports::FileImports::stop_at_file_not_found`, which
        // checks upstream's include directories, the primitive library
        // included); anywhere else it is not known to be, and stays a
        // refusal.
        Err(e) if blameable.first().is_some_and(|(_, why)| {
            [
                crate::imports::AMBIGUOUS_MODULE,
                crate::imports::MODULE_NAME_UNEXPECTED,
                crate::imports::MODULE_DEFINED_IN_OTHER_FILE,
                crate::imports::OVERLAPPING_PROJECTS,
            ]
            .contains(&why.as_str())
        }) => match unloadable_imports_(&blameable, &[], &unresolved) {
            Some(Outcome::Failed { text, .. }) => Err(Scoped::Rendered(text)),
            _ => Err(Scoped::Incomplete(format!(
                "{}, but only because {}: an import that could not be loaded is \
                 treated as an empty module (crate::imports)",
                e.summary(),
                why_unresolved(&unresolved, &blameable)
            ))),
        },
        Err(e) => Err(Scoped::Incomplete(format!(
            "{}, but only because {}: an import that could not be loaded is \
             treated as an empty module (crate::imports)",
            e.summary(),
            why_unresolved(&unresolved, &blameable)
        ))),
    }
}

/// `checkModuleName' (srcModuleName src) (srcOrigin src)` for the file on the
/// command line (`Imports.hs:710`, `:724`), i.e.
/// [`crate::imports::check_module_name`] with no expected name.
///
/// `srcModuleName` is `Imports.moduleName` (`Imports.hs:233`): the declared
/// header, or `rootNameModule file` when the parser invented `_`.  The
/// include directories are `getIncludeDirs` — the `-i`s (with the libraries'
/// in front, already folded in by `crate::libraries`), or `.` — and **not**
/// the file's own project root, which `crate::imports` adds for resolving
/// imports but upstream never searches.
///
/// # What this closes
///
/// `front_end_certifiable` compared only the header's *last* component with
/// the file's stem, so `X/Foo.agda` declaring `module A.Foo` was accepted
/// under `-i .` and under `-i X`, where `agda` says
/// `[ModuleNameDoesntMatchFileName]`; and `sub/Foo.agda` declaring
/// `module Foo` under `-i .` with a `./Foo.agda` beside it was accepted where
/// `agda` says `[ModuleDefinedInOtherFile]`.  `scripts/modname-oracle.sh`.
#[cfg(feature = "scope")]
fn main_module_name_check(
    inv: &Invocation,
    file: &std::path::Path,
    m: &ParsedModule,
) -> Option<Outcome> {
    use crate::imports::ModuleNameMismatch as E;
    use agda_syntax::concrete::name::IsNoName;
    use agda_syntax::position::HasRange;

    let inferred = m.name.is_no_name();
    // `moduleName` (`Interaction/Imports.hs:233-253`): a module with no name
    // of its own (`module _` or no header) is named after the file, which
    // has to parse as an unqualified module name.
    //
    // ```haskell
    // m <- runPM (fst <$> parse moduleNameParser defaultName)
    //        `catchError` \_ -> typeError $ InvalidFileName file DoesNotCorrespondToValidModuleName
    // case m of
    //   C.Qual{}  -> typeError $ InvalidFileName file $ RootNameModuleNotAQualifiedModuleName defaultName
    //   C.QName{} -> …
    // ```
    //
    // At `setCurrentRange (rangeFromAbsolutePath file)`, printed `1.1`.
    if inferred {
        let default_name = root_name_module(file);
        let lexer = agda_syntax::parser::lexer::Lexer::new_expression(
            agda_syntax::position::SrcFile::NONE,
            &default_name,
            agda_syntax::parser::monad::ParseFlags::DEFAULT,
        );
        let why = match agda_syntax::parser::grammar::module_name_parser(lexer) {
            Err(_) => Some("it does not correspond to a valid module name.".to_owned()),
            Ok(agda_syntax::concrete::name::QName::Qual(..)) => {
                Some(format!("{default_name} is not an unqualified module name."))
            }
            Ok(agda_syntax::concrete::name::QName::QName(_)) => None,
        };
        if let Some(why) = why {
            // `fsep $ pwords "The file name" ++ [pretty file] ++ pwords "is
            // invalid because" ++ …` (`Errors.hs:822`), the reason's words
            // `pretty defaultName : pwords …` or `pwords …`.
            use agda_syntax::common::pretty::{fsep, pwords, render, text};
            let mut ds = pwords("The file name");
            ds.push(text(file.display().to_string()));
            ds.extend(pwords("is invalid because"));
            ds.extend(pwords(&why));
            return Some(Outcome::failed(Diagnostic::new(
                Location::File(format!("{}:1.1", file.display())),
                "InvalidFileName",
                render(&fsep(ds)),
            )));
        }
    }
    let name: Vec<String> = if inferred {
        vec![root_name_module(file)]
    } else {
        m.name.qname_parts().iter().map(|n| n.to_raw_name()).collect()
    };
    let dirs = if inv.ragda.interaction_load {
        // `cmd_load'`'s `setCommandLineOptions' (projectRoot fp m)`:
        // `projectRoot` takes the directory of `fp` once per name component
        // (`TopLevelModuleName.hs:202`), and `setIncludeDirs` resolves the
        // relative include paths — or `.` when there are none — against it.
        let mut root = file.to_path_buf();
        for _ in 0..name.len() {
            if !root.pop() {
                break;
            }
        }
        let mut dirs: Vec<std::path::PathBuf> = if inv.agda.include_paths.is_empty() {
            vec![root.clone()]
        } else {
            inv.agda.include_paths.iter().map(|p| root.join(p)).collect()
        };
        if let Some(prim) = crate::imports::default_primitive_lib_dir(&dirs) {
            dirs.push(root.join(prim));
        }
        dirs
    } else {
        crate::imports::FileImports::new(&inv.agda.include_paths, file, &m.name)
            .include_dirs()
            .to_vec()
    };
    let err = crate::imports::check_module_name(&dirs, &name, file, None).err()?;
    let dotted = name.join(".");
    // `setCurrentRange m`: the header's name, or for an inferred name the
    // range of the parsed root name, which carries no file — `agda` prints
    // `1.1-4: error:` for `Bar`.
    let at = if inferred {
        Location::File(format!("1.1-{}", dotted.chars().count() + 1))
    } else {
        report::src_range(&m.name.range()).map_or(Location::NoRange, Location::Range)
    };
    let (kind, msg) = match err {
        E::DoesntMatchFileName(dirs) => {
            // `vcat [ fsep (…), prettyPossibleFilesForModule given dirs, hint ]`
            // (`TypeChecking/Errors.hs:878`), over `getIncludeDirs`, whose
            // entries are `mkAbsolute`-normalised and `nubOn id`.
            use agda_syntax::common::pretty::{fsep, pwords, text, vcat};
            let mut seen = std::collections::HashSet::new();
            let dirs: Vec<std::path::PathBuf> = dirs
                .iter()
                .map(|d| crate::imports::normalise_dir(d))
                .filter(|d| seen.insert(d.clone()))
                .collect();
            let mut head = pwords("The");
            if inferred {
                head.push(text("inferred"));
            }
            head.push(text("name"));
            head.push(text(format!("`{dotted}`")));
            head.extend(pwords("of the top level module"));
            head.extend(pwords("does not match the file name."));
            head.extend(pwords(
                "A such named module should be defined in one of the following files:",
            ));
            let mut doc = vec![fsep(head), crate::imports::possible_files_for_module(&dotted, &dirs)];
            if inferred {
                doc.push(fsep(pwords(
                    "(Hint: no module header was found in this file; adding one might fix this error.)",
                )));
            }
            ("ModuleNameDoesntMatchFileName", agda_syntax::common::pretty::render_noted(&vcat(doc)))
        }
        E::Ambiguous(files) => (
            "AmbiguousTopLevelModuleName",
            format!(
                "Ambiguous module name. The module name {dotted} could refer to \
                 any of the following files:\n{}",
                files
                    .iter()
                    .map(|f| format!("  {}", f.display()))
                    .collect::<Vec<_>>()
                    .join("\n")
            ),
        ),
        E::DefinedInOtherFile(other) => (
            "ModuleDefinedInOtherFile",
            format!(
                "You tried to load {} which {} the module {dotted}. However, \
                 according to the include path this module should be defined in \
                 {}{}",
                file.display(),
                if inferred { "seems to define" } else { "defines" },
                other.display(),
                if inferred {
                    " (Hint: no module header was found in this file; adding one \
                     might fix this error.)"
                } else {
                    ""
                }
            ),
        ),
        // Need an expected name, which the main file does not have.
        E::Unexpected | E::OverlappingProjects => return None,
    };
    Some(Outcome::failed(Diagnostic::new(at, kind, msg)))
}

/// The dotted top-level module name of the file on the command line: what
/// it declares, or, for `module _` / no header, the file's root name
/// (`moduleName`, `Interaction/Imports.hs:233`).  The name its `NameId`s,
/// its type checker's name space and its interface are keyed by: the string
/// an `import` of it spells, so that a module gets the same names whether it
/// is checked as the main file or as an import (`crate::imports`'s load).
/// It was the parser's `_` for a headerless file, so two headerless files
/// minted their names in one space, and an image a run on one of them wrote
/// collided with the other's names when imported into it (`Succeed/
/// Issue2229-1` under `-j`: `B = A` became `B = B`).
#[cfg(feature = "scope")]
fn own_dotted(input: &std::path::Path, m: &ParsedModule) -> String {
    use agda_syntax::concrete::name::IsNoName;
    if m.name.is_no_name() {
        root_name_module(input)
    } else {
        m.name.to_string()
    }
}

/// `rootNameModule` (`FindFile.hs:269`): `dropAgdaExtension . snd .
/// splitFileName`, the file's base name with its Agda extension removed.
#[cfg(feature = "scope")]
pub(crate) fn root_name_module(input: &std::path::Path) -> String {
    const EXTS: [&str; 9] = [
        ".lagda.rst",
        ".lagda.tex",
        ".lagda.tree",
        ".lagda.typ",
        ".lagda.org",
        ".lagda.md",
        ".lagda",
        ".agda",
        "",
    ];
    let base = input
        .file_name()
        .map(|s| s.to_string_lossy().into_owned())
        .unwrap_or_default();
    EXTS.iter()
        .find_map(|e| base.strip_suffix(e))
        .unwrap_or(&base)
        .to_owned()
}

/// The warnings that are errors, printed *before* the error, as `agda` does.
///
/// `Agda.Main.runTCMPrettyErrors` (`src/full/Agda/Main.hs:461`):
///
/// ```haskell
/// `catchError` \err -> do
///   s2s <- prettyTCWarnings' =<< getAllWarningsOfTCErr err
///   s1  <- prettyError err
///   ANSI.putDocLn $ P.vsep $ s2s ++ [ s1 ]
/// ```
///
/// — every warning accumulated up to the error, then the error.  The port
/// returned from [`scope_check`] the moment the `ScopeError` was raised, so
/// the warnings the *nicifier* had already produced were dropped on the floor,
/// and [`fatal_warnings`] (which would have turned them into the exit-42
/// diagnostics `errorWarnings` says they are) never ran at all.
///
/// Measured on `~/agda/test/Fail`: five goldens — `Issue2862fun1`,
/// `Issue3448`, `Issue4435-1`, `Issue4435-record`, `Issue5592-safe` — print
/// `error: [MissingDefinitions]` and *then* `error: [ClashingDefinition]`,
/// and the port printed only the second.  A lone type signature really is a
/// `MissingDefinitions`, and the clash really is a clash; upstream reports
/// both, in that order, and now so does this.
///
/// Only the *scope* warnings are gathered here: the lexer's are still handled
/// by [`fatal_warnings`] on the success path, which is where they were being
/// handled before and where they can also see [`Checked`].
#[cfg(feature = "scope")]
/// The text a run that stopped on a scope error prints: `runTCMPrettyErrors`
/// (`Main.hs:461`) prints `getAllWarningsOfTCErr` before the error, every
/// warning accumulated up to it (benign ones too) in `Ord TCWarning` order;
/// an interaction load lists them under the error instead
/// ([`INTERACTION_ERROR_WARNINGS`]).  `parse` are the parser's, raised before
/// scope checking began; the scope checker's are the ones [`scope_check`]
/// left in [`SCOPE_FAILURE_WARNINGS`] with the error.
///
/// An import that warned contributes its warnings to the same set, and they
/// are not merged here: a batch run then prints the fatal ones alone, as
/// before, and an interaction load is not answered.
#[cfg(feature = "scope")]
fn scope_failure_text(
    inv: &Invocation,
    parse: &[agda_syntax::scope::monad::ScopeWarning],
    error: String,
) -> Result<String, String> {
    let scope = SCOPE_FAILURE_WARNINGS.with(|w| w.borrow_mut().take()).unwrap_or_default();
    // `highlightWarning` of each warning as the scope checker raised it,
    // printed before the error's highlighting.
    #[cfg(feature = "warnings")]
    if inv.ragda.interaction_load && inv.ragda.interaction_highlighting {
        let hl = crate::warnings::scope_warning_highlighting(&inv.agda.pragma_options, parse, &scope);
        SCOPE_FAILURE_HIGHLIGHTING.with(|h| *h.borrow_mut() = Some(hl));
    }
    let imports_warned = IMPORT_BLOCKS.with(|b| b.borrow().iter().any(|m| !m.is_empty()))
        || REPORTED_BLOCKS.with(|b| !b.borrow().is_empty());
    #[cfg(feature = "warnings")]
    if !imports_warned {
        let opts = &inv.agda.pragma_options;
        let mut ws = crate::warnings::module_report(opts, parse, &scope, &[], None);
        for n in crate::warnings::fatal(parse, opts).into_iter().chain(crate::warnings::fatal(&scope, opts)) {
            ws.push(crate::warnings::ReportEntry {
                key: crate::warnings::file_key(&n.range),
                range: n.range.clone(),
                text: crate::warnings::render(&n),
                name: n.name.to_owned(),
            });
        }
        ws.sort_by(|a, b| crate::warnings::cmp_keyed(&a.keyed(), &b.keyed()));
        ws.dedup_by(|a, b| crate::warnings::cmp_keyed(&a.keyed(), &b.keyed()) == std::cmp::Ordering::Equal);
        if inv.ragda.interaction_load {
            // A listed warning whose body this port does not render.
            if let Some(n) = parse.iter().chain(scope.iter()).map(crate::warnings::named).find(|n| {
                n.message.is_empty() && ws.iter().any(|e| e.name == n.name && e.range == n.range)
            }) {
                return Err(format!(
                    "the load stopped on a scope error after the warning {}, whose body, which \
                     the error buffer lists under the error, is not rendered",
                    n.name
                ));
            }
            let joined = (!ws.is_empty()).then(|| crate::warnings::interaction_rendering(&ws));
            INTERACTION_ERROR_WARNINGS.with(|w| *w.borrow_mut() = joined);
            // `highlightWarning` of each warning as it was raised: the
            // parser's before the module is checked, the scope checker's
            // after.  Nothing of the type checker's: it never ran.
            if inv.ragda.interaction_highlighting {
                let mut log = agda_tc::interaction::highlighting::HighlightLog {
                    scope_stage: true,
                    ..Default::default()
                };
                match crate::warnings::parse_warning_highlighting(opts, parse)
                    .and_then(|p| Ok((p, crate::warnings::scope_warning_highlighting(opts, &[], &scope)?)))
                {
                    Ok((p, sc)) => {
                        log.parse_warnings = p;
                        log.scope_warnings = sc;
                    }
                    Err(why) => log.refuse(why),
                }
                // `extraErrorHighlighting`: `deadcodeHighlighting` of each,
                // `continuous`.
                log.extra_error = SCOPE_ERROR_EXTRA
                    .with(|r| std::mem::take(&mut *r.borrow_mut()))
                    .into_iter()
                    .map(|r| {
                        use agda_syntax::common::aspect::{Aspects, OtherAspect, TokenBased};
                        let a = Aspects {
                            other_aspects: [OtherAspect::Deadcode].into_iter().collect(),
                            token_based: TokenBased::NotOnlyTokenBased,
                            ..Aspects::default()
                        };
                        (r.continuous(), a)
                    })
                    .collect();
                crate::typecheck::request_highlighting(log);
            }
            return Ok(error);
        }
        if ws.is_empty() {
            return Ok(error);
        }
        return Ok(format!("{}\n\n{error}", crate::warnings::join_blocks(&ws)));
    }
    let text = with_fatal_warnings(inv, &scope, error);
    let text = with_fatal_warnings(inv, parse, text);
    if inv.ragda.interaction_load && imports_warned {
        return Err("the load stopped on a scope error after an import warned; the error buffer lists \
                    the import's warnings with it, which are not gathered here"
            .to_owned());
    }
    Ok(text)
}

fn with_fatal_warnings(
    inv: &Invocation,
    warnings: &[agda_syntax::scope::monad::ScopeWarning],
    error: String,
) -> String {
    let fatal = crate::warnings::fatal(warnings, &inv.agda.pragma_options);
    if fatal.is_empty() {
        return error;
    }
    let mut out: Vec<String> = fatal.iter().map(crate::warnings::render).collect();
    out.push(error);
    out.join("\n\n")
}

/// One line naming each import that could not be loaded, and why.
///
/// The reason matters: "no such file on the include path" is a missing `-i`,
/// while "…: Not in scope: x" is a gap in *this* port that happened to show up
/// one module away.  Without it every blocked file looks the same.
///
/// Direct imports first, because they are the ones the file names; a purely
/// transitive failure falls back to the resolver's own list.
#[cfg(feature = "scope")]
fn why_unresolved(
    unresolved: &[agda_syntax::scope::monad::UnresolvedImport],
    failures: &[(String, String)],
) -> String {
    let named = |name: String| match failures.iter().find(|(n, _)| *n == name) {
        Some((_, why)) => format!("{name} ({why})"),
        None => name,
    };
    if unresolved.is_empty() {
        return failures
            .iter()
            .map(|(n, why)| format!("{n} ({why}), imported indirectly,"))
            .collect::<Vec<_>>()
            .join(" and ");
    }
    unresolved
        .iter()
        .map(|q| named(q.to_string()))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Is this error the port's fault rather than the program's?
///
/// Two cases, and no others: the scope checker said so itself
/// (`ScopeError::Unsupported`), or a name went missing because a module it
/// should have come from did.  Every other `ScopeError` is a genuine
/// rejection.
///
/// The second case looks at *both* lists, and the difference is load-bearing.
/// `unresolved` holds only this file's own `import`s; `failures` holds every
/// module anywhere in the transitive closure that [`crate::imports`] gave up
/// on.  A file that imports `B`, where `B` re-exports `C` and `C` is the one
/// that failed, is missing `C`'s names with an empty `unresolved` — and
/// calling that a diagnostic would be blaming the program for our gap one
/// module away.  Measured over `~/agda/test/Succeed`: 43 files.
///
/// It is still narrow in the other direction: only the errors an *absent*
/// module can cause.  A `ClashingDefinition` in a file that also imports
/// something is still a clash, so it still exits 42.
#[cfg(feature = "scope")]
fn blames_the_port(
    e: &agda_syntax::scope::monad::ScopeError,
    unresolved: &[agda_syntax::scope::monad::UnresolvedImport],
    failures: &[(String, String)],
) -> bool {
    use agda_syntax::scope::monad::ScopeError;
    match e {
        ScopeError::Unsupported(..) => true,
        ScopeError::NotInScope(..)
        | ScopeError::NoSuchModule(..)
        | ScopeError::AmbiguousName(..)
        | ScopeError::AmbiguousModule(..) => !unresolved.is_empty() || !failures.is_empty(),
        _ => false,
    }
}

/// A `ScopeError` as Agda prints it: `FILE:RANGE: error: [ErrorName]` and the
/// message.
///
/// The `ErrorName` is `ScopeError::name`, which is the upstream `TypeError`
/// constructor, so it matches the bracketed tag in `test/Fail/*.err`.  The
/// *body* is this port's own wording and is not expected to match upstream's
/// yet; that is a `Fail`-suite conformance job, not this one.
///
/// `call` is the `when scope checking …` trail — the frame
/// `ScopeM::error_call` recorded at the raise point, or `None`.  It is passed
/// through verbatim: nothing here reconstructs a frame the scope checker did
/// not record.
#[cfg(feature = "scope")]
fn scope_diagnostic(
    e: &agda_syntax::scope::monad::ScopeError,
    call: Option<&agda_syntax::scope::monad::ScopeCall>,
) -> Diagnostic {
    let location = report::src_range(&e.range()).map_or(Location::NoRange, Location::Range);
    SCOPE_ERROR_RANGE.with(|r| *r.borrow_mut() = Some(e.range()));
    SCOPE_ERROR_EXTRA.with(|r| *r.borrow_mut() = e.extra_error_ranges());
    let mut message = e.to_string();
    // `NoSuchModule` is raised under every kind of frame (a declaration's,
    // an expression's, which this port records only for some): with none
    // recorded, the body would go out without the trail upstream prints
    // under it, and is left out.
    if call.is_none() && matches!(e, agda_syntax::scope::monad::ScopeError::NoSuchModule(..)) {
        message.clear();
    }
    // An empty body is a message this port does not print (see
    // `ScopeError`'s `Display`): the diagnostic is tag-only, and a trail
    // under a missing body would not be agda's either.
    let call = if message.is_empty() { None } else { call };
    Diagnostic::new(location, scope_error_name(e), message)
        .with_context(call.map(ToString::to_string))
}

/// The `ErrorName` a `ScopeError` prints under, with the *wrapper* variants
/// resolved to the constructor upstream actually names.
///
/// # Why this is not just [`ScopeError::name`]
///
/// Several `ScopeError` variants are envelopes around a structured payload
/// that upstream does **not** have a `TypeError` constructor for, or are
/// *parametrized* upstream where the port's variant is not.  Upstream's
/// `Agda.TypeChecking.Errors.Names.typeErrorName` unwraps each of them:
///
/// ```haskell
/// OperatorInformation _ _  err -> typeErrorName err
/// NicifierError            err -> NicifierError_ $ declarationExceptionName err
/// ```
///
/// and the import-directive and fixity checks raise the leaf constructor
/// (`DuplicateImports`, `RepeatedNamesInImportDirective`,
/// `MultipleFixityDecls`, `MultiplePolarityPragmas`) directly rather than any
/// wrapper at all — see `Agda.Syntax.Scope.Monad.applyImportDirectiveM` and
/// `Agda.Syntax.Concrete.Fixity.computeFixitiesAndPolarities`.
///
/// [`ScopeError::name`] returns the *envelope*'s name for all three, so the
/// port printed `[OperatorError]`, `[BadImportDirective]` and
/// `[MultipleFixityDecls]` where the golden names the leaf.  **No `.err` file
/// in `test/Fail` contains `[OperatorError]` or `[BadImportDirective]`** —
/// they are not upstream constructors — so every one of those was a
/// guaranteed mismatch.  This is a naming fix only: the verdict, the range
/// and the body are unchanged, and each arm below reports the constructor for
/// the payload that is actually present, not a guess.
///
/// It lives here, in the renderer, rather than in `agda-syntax`, because
/// the `ErrorName`-keyed message catalogue is a rendering concern, and
/// because `ScopeError::name` is `agda-syntax`'s to change.
#[cfg(feature = "scope")]
pub(crate) fn scope_error_name(e: &agda_syntax::scope::monad::ScopeError) -> &'static str {
    use agda_syntax::concrete::fixity::FixityError;
    use agda_syntax::concrete::operators::OperatorError;
    use agda_syntax::scope::base::ImportDirectiveProblem as P;
    use agda_syntax::scope::monad::ScopeError;

    match e {
        // `OperatorInformation` is a wrapper upstream and `typeErrorName`
        // recurses through it; `LHSOrPatSyn` does *not* change the name
        // (`NoParseForLHS{} -> NoParseForLHS_`, unconditionally).
        ScopeError::OperatorError(_, err, _) => match **err {
            OperatorError::NoParseForApplication(..) => "NoParseForApplication",
            OperatorError::AmbiguousParseForApplication(..) => "AmbiguousParseForApplication",
            OperatorError::NoParseForLHS(..) => "NoParseForLHS",
            OperatorError::AmbiguousParseForLHS(..) => "AmbiguousParseForLHS",
        },
        // The two *error* members of `ImportDirectiveProblem`.  The rest are
        // warnings upstream and should never reach this arm; if one does,
        // naming the envelope is the honest answer rather than inventing a
        // constructor, and the case stays a mismatch rather than a false pass.
        ScopeError::BadImportDirective(_, p) => match **p {
            P::RepeatedNamesInImportDirective(..) => "RepeatedNamesInImportDirective",
            P::DuplicateImports(..) => "DuplicateImports",
            _ => "BadImportDirective",
        },
        ScopeError::FixityError(err) => match **err {
            FixityError::MultipleFixityDecls(..) => "MultipleFixityDecls",
            FixityError::MultiplePolarityPragmas(..) => "MultiplePolarityPragmas",
        },
        // `NicifierError` is the third envelope named in the doc comment
        // above, and the only one whose leaf name upstream *qualifies*:
        //
        //     errorNameString (NicifierError_ err) =
        //       "Syntax." ++ declarationExceptionNameString err
        //         -- Interaction/Options/Errors.hs:439
        //
        // So `[NicifierError]` is not a name Agda 2.9.0 can print, and the 30
        // `test/Fail` goldens for this group all read `[Syntax.<Leaf>]`.
        // `DeclarationException_::name` is already upstream's
        // `declarationExceptionNameString` (including its one special case,
        // `AmbiguousConstructorN_ -> "AmbiguousConstructor"`); the table below
        // is that function with the prefix applied, kept `&'static` so this
        // signature does not have to change.
        //
        // Every arm has a producer: each variant is raised by the nicifier
        // (`concrete/definitions/`), and each string is an `ErrorName` in
        // `agda-driver`'s transcription of upstream's `Errors.hs` table.
        ScopeError::NicifierError(err) => {
            use agda_syntax::concrete::definitions::errors::DeclarationException_ as D;
            match err.exception {
                D::MultipleEllipses(..) => "Syntax.MultipleEllipses",
                D::DuplicateDefinition(..) => "Syntax.DuplicateDefinition",
                D::DuplicateAnonDeclaration(..) => "Syntax.DuplicateAnonDeclaration",
                D::MissingWithClauses(..) => "Syntax.MissingWithClauses",
                D::WrongDefinition(..) => "Syntax.WrongDefinition",
                D::WrongContentBlock(..) => "Syntax.WrongContentBlock",
                D::AmbiguousFunClauses(..) => "Syntax.AmbiguousFunClauses",
                D::AmbiguousConstructor(..) => "Syntax.AmbiguousConstructor",
                D::InvalidMeasureMutual(..) => "Syntax.InvalidMeasureMutual",
                D::UnquoteDefRequiresSignature(..) => "Syntax.UnquoteDefRequiresSignature",
                D::BadMacroDef(..) => "Syntax.BadMacroDef",
                D::UnfoldingOutsideOpaque(..) => "Syntax.UnfoldingOutsideOpaque",
                D::OpaqueInMutual(..) => "Syntax.OpaqueInMutual",
                D::DisallowedInterleavedMutual(..) => "Syntax.DisallowedInterleavedMutual",
            }
        }
        // `MissingTypeSignature` is parametrized upstream, not generic:
        //
        //     MissingTypeSignature what -> MissingTypeSignature_ $
        //       missingTypeSignatureInfoName what      -- Errors/Names.hs
        //     MissingTypeSignature_ err -> "MissingTypeSignature." ++
        //       dataRecOrFunString err                 -- Errors.hs:445
        //
        // with `dataRecOrFunString` giving `Data`, `Record` or `Function`, so
        // bare `[MissingTypeSignature]` is again unprintable by Agda 2.9.0 and
        // all twelve goldens carry a suffix.
        //
        // The port has exactly **one** raise site, `to_abstract_decl`'s
        // `ND::NiceFunClause` arm, which is upstream's
        // `ConcreteToAbstract.hs:2024`, `MissingTypeSignature $
        // MissingFunctionSignature lhs`.  Upstream's other site (`:2561`,
        // `MissingDataSignature`/`MissingRecordSignature`) is *not* ported, so
        // `.Data` and `.Record` are deliberately absent here: a name with no
        // producer is the shape this project has been bitten by repeatedly.
        // The five goldens wanting them (`Issue4150b`, `Issue4150c`,
        // `Issue477`, `Issue477b`, `Issue2576MissingData`) stay misses, and
        // they reject under other names today anyway.
        ScopeError::MissingTypeSignature(_) => "MissingTypeSignature.Function",
        // `ConcreteToAbstract.hs:2561`, now ported (`retrieve_data_or_rec_name`).
        ScopeError::MissingDataOrRecSignature(_, false, _) => "MissingTypeSignature.Data",
        ScopeError::MissingDataOrRecSignature(_, true, _) => "MissingTypeSignature.Record",
        _ => e.name(),
    }
}

#[cfg(not(feature = "scope"))]
fn scope_check(
    _inv: &Invocation,
    _cmdline: &Invocation,
    _importer_options: ImporterOptions,
    _input: &std::path::Path,
    _m: &ParsedModule,
) -> Result<NoChecked, Scoped> {
    Err(Scoped::Missing)
}

/// Whatever the parse stage yields in this build: the real concrete `Module`,
/// or the uninhabited [`NoModule`].  Lets the scope stage have one signature.
#[cfg(feature = "parser")]
pub type ParsedModule = agda_syntax::concrete::Module;

#[cfg(not(feature = "parser"))]
pub type ParsedModule = NoModule;

/// The file's `srcAttributes`, for `checkAttributes`; nothing without a parser.
#[cfg(feature = "parser")]
pub type ParsedAttrs = Vec<agda_syntax::concrete::attribute::Attr>;

#[cfg(not(feature = "parser"))]
pub type ParsedAttrs = ();

/// Split a literate file into its layers and extract the Agda code.
///
/// Returns both the code (`illiterate`) and the layers rendered for
/// `--dump-literate`, because the caller may want either and running the
/// processor twice would be silly.
///
/// # Stub
///
/// Real when built with `--features literate`; otherwise reports that the
/// module is missing.  Nothing else in this file knows the difference.
#[cfg(feature = "literate")]
pub(crate) fn literate_layers(
    contents: &str,
    ext: &str,
    md_only_agda_blocks: bool,
) -> Result<(String, Vec<crate::dump::Line>, Layers), &'static str> {
    use agda_syntax::parser::literate;
    use agda_syntax::position::Position;

    // `--literate-markdown-only-agda-blocks` / `--no-...`, honoured: this is
    // the one Agda flag whose stage this binary actually has.
    let processors = literate::literate_processors(md_only_agda_blocks);
    let processor = processors
        .iter()
        .find(|(e, _)| e == ext)
        .map(|(_, (p, _))| *p)
        .ok_or(LITERATE_MISSING)?;
    let layers = processor(Position::START, contents);
    let lines = layers
        .iter()
        .enumerate()
        .map(|(i, l)| crate::dump::layer_line(i, l))
        .collect();
    // The layers themselves go back to the caller as well as their rendering:
    // `parseLiterateWithComments` needs them, not their dump lines.
    Ok((literate::illiterate(&layers), lines, layers))
}

#[cfg(not(feature = "literate"))]
pub(crate) fn literate_layers(
    _contents: &str,
    _ext: &str,
    _md_only_agda_blocks: bool,
) -> Result<(String, Vec<crate::dump::Line>, Layers), &'static str> {
    Err(LITERATE_MISSING)
}

/// The literate layers of the input, as `literateProcessors` produced them.
///
/// Uninhabited without the `literate` feature, where [`literate_layers`]
/// always fails, so the `Some` arm of the caller's `match` is statically dead.
#[cfg(feature = "literate")]
type Layers = Vec<agda_syntax::parser::literate::Layer>;

#[cfg(not(feature = "literate"))]
type Layers = NoLayers;

#[cfg(not(feature = "literate"))]
pub enum NoLayers {}

/// Register the input file with `agda_syntax::position`'s file registry, so
/// that every range printed afterwards names it.
///
/// `parseSource`'s `RangeFile` is built before the module header is parsed, so
/// the top-level module name is not known yet and is left `None`.
#[cfg(any(feature = "lexer", feature = "parser"))]
fn src_file(file: AbsolutePath) -> agda_syntax::position::SrcFile {
    use agda_syntax::position::{RangeFile, SrcFile};
    SrcFile::register(RangeFile {
        path: file,
        name: None,
    })
}

/// Tokenise, producing dump lines.
///
/// `parseFile tokensParser`, the one and only way Agda itself asks for a token
/// stream (`Agda.Interaction.Highlighting.Generate` does it to highlight a
/// file).  Two details of that call are easy to get wrong and both are visible
/// in the dump:
///
/// * **`layoutLexState`, not `normalLexState`.**  `parseFile` dispatches to
///   `parseFileFromString`, which passes `layoutLexState`, so the stream opens
///   with the virtual brace the `layout` start code emits and carries the
///   virtual semicolons and closing braces the offside rule inserts.  That is
///   `Lexer::new`; `Lexer::new_expression` is the `normalLexState` shape and
///   would silently drop every layout token.
/// * **`withComments`.**  `tokensParser`'s own `parseFlags` field is
///   `withComments`, i.e. `parseKeepComments = True`, unlike every other
///   parser in that module.  With `ParseFlags::DEFAULT` the comments vanish.
///
/// The error path goes through the ported `parser::monad::ParseError`, whose
/// `Display` is the port's single source of truth for how a parse error reads.
///
/// # Deviation from the Haskell original
///
/// For a *literate* file, upstream's `tokensParser` uses
/// `parseLiterateWithComments`, which interleaves the non-code layers back in
/// as `TokTeX`/`TokMarkup` tokens via `interleaveRanges`.  We lex the
/// illiterated code only, so a `.lagda*` dump has the code tokens with their
/// real positions but none of the surrounding prose.  `--dump-literate` shows
/// the layers.  Only the *warning* half of `parseLiterateWithComments` is
/// wired up, in [`literate_overlaps`]; the woven token stream it also returns
/// has no consumer, because nothing downstream reads `TokTeX`/`TokMarkup`.
#[cfg(feature = "lexer")]
fn lex(code: &str, file: AbsolutePath) -> Result<Tokens, Lexed> {
    use agda_syntax::parser::grammar::tokens_parser;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;

    let flags = ParseFlags {
        keep_comments: true,
    };
    tokens_parser(Lexer::new(src_file(file), code, flags))
        .map_err(|e| Lexed::Rendered(e.to_string()))
}

#[cfg(not(feature = "lexer"))]
fn lex(_code: &str, _file: AbsolutePath) -> Result<Tokens, Lexed> {
    Err(Lexed::Missing)
}

/// The token stream `tokensParser` produces.
///
/// Uninhabited without the `lexer` feature, where [`lex`] always fails.
#[cfg(feature = "lexer")]
type Tokens = Vec<agda_syntax::parser::tokens::Token>;

#[cfg(not(feature = "lexer"))]
type Tokens = NoTokens;

#[cfg(not(feature = "lexer"))]
pub enum NoTokens {}

/// `--dump-tokens`' rendering, split out of [`lex`] because the token stream
/// itself now has a second consumer.
#[cfg(feature = "lexer")]
fn token_lines(tokens: &Tokens) -> Vec<crate::dump::Line> {
    tokens
        .iter()
        .enumerate()
        .map(|(i, t)| crate::dump::token_line(i, t))
        .collect()
}

#[cfg(not(feature = "lexer"))]
fn token_lines(tokens: &Tokens) -> Vec<crate::dump::Line> {
    match *tokens {}
}

/// The `warning $ OverlappingTokensWarning` half of `parseLiterateWithComments`
/// (`Agda.Syntax.Parser`):
///
/// ```haskell
/// let (terms, overlaps) = interleaveRanges (map Left code) (map Right literate)
/// forM_ (map fst overlaps) $ \c ->
///   warning $ OverlappingTokensWarning { warnRange = f <$ getRangeWithoutFile c }
/// ```
///
/// `code` here is the already-lexed illiterated source, which [`lex`] produced
/// with `parseKeepComments = True` — `tokensParser`'s own `parseFlags`, and
/// the reason a `{- … -}` straddling two code blocks survives as one
/// `TokComment` whose interval covers the prose in between.  That is the
/// overlap; `OverlappingTokensWarning` is in `errorWarnings`
/// (`Agda.Interaction.Options.Warnings`), so it is fatal, and
/// `test/Fail/{Md,RsT,TeX}SpanningComment` are the three cases.
///
/// Empty for a non-literate file, where upstream runs no processor and
/// `parseLiterateWithComments` is never reached.
///
/// The woven token stream is dropped: nothing downstream of here reads
/// `TokTeX`/`TokMarkup`, and the parse stage re-lexes the illiterated code
/// with `moduleParser`'s own flags anyway.
#[cfg(all(feature = "lexer", feature = "literate", feature = "scope"))]
fn literate_overlaps(
    tokens: &Tokens,
    layers: Option<&Layers>,
    file: AbsolutePath,
) -> Vec<ParseWarn> {
    use agda_syntax::parser::literate::interleave_literate_tokens;
    use agda_syntax::parser::monad::ParseWarning;
    use agda_syntax::position::Range;
    use agda_syntax::scope::monad::ScopeWarning;

    let Some(layers) = layers else {
        return Vec::new();
    };
    let (_woven, overlaps) = interleave_literate_tokens(tokens.clone(), layers);
    if overlaps.is_empty() {
        return Vec::new();
    }
    // `warnRange = f <$ getRangeWithoutFile c`.  `interleaveRanges` compares
    // ranges without their file and this port's `Token`/`Layer` ranges carry
    // `SrcFile::NONE` accordingly, so the file has to be put back or the
    // warning prints with no `FILE:LINE.COL-LINE.COL:` header at all — which
    // is how `MdSpanningComment` first came out: right text, right exit code,
    // no location.
    let f = src_file(file);
    overlaps
        .into_iter()
        .map(|r| {
            let range = Range::from_intervals(f, r.intervals().to_vec());
            ScopeWarning::Parse(Box::new(ParseWarning::OverlappingTokensWarning { range }))
        })
        .collect()
}

#[cfg(not(all(feature = "lexer", feature = "literate", feature = "scope")))]
fn literate_overlaps(
    _tokens: &Tokens,
    _layers: Option<&Layers>,
    _file: AbsolutePath,
) -> Vec<ParseWarn> {
    Vec::new()
}

/// The warning type [`fatal_warnings`] consumes: upstream's `Warning`, of
/// which both `ParseWarning` and the scope checker's constructors are arms.
#[cfg(feature = "scope")]
type ParseWarn = agda_syntax::scope::monad::ScopeWarning;

/// Without the scope checker there is no warning sink at all, so the vector is
/// always empty and its element type uninhabited.
#[cfg(not(feature = "scope"))]
pub enum ParseWarn {}

/// Parse the whole file: `parseFile moduleParser`.
///
/// `parseFile` dispatches to `parseFileFromString`, so `layoutLexState` — the
/// top-level virtual brace that `File ::= vopen TopDeclarations maybe_vclose`
/// consumes — which is `Lexer::new` rather than `Lexer::new_expression`.
/// `moduleParser`'s own `parseFlags` is `withoutComments`, unlike
/// `tokensParser`'s, so [`ParseFlags::DEFAULT`] is right here and wrong in
/// [`lex`].
#[cfg(feature = "parser")]
fn parse_module(
    code: &str,
    file: AbsolutePath,
) -> Result<(agda_syntax::concrete::Module, ParsedAttrs, Vec<ParseWarn>), Parsed> {
    use agda_syntax::parser::grammar::module_parser_with_attributes_and_warnings;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;

    let (m, ws) = module_parser_with_attributes_and_warnings(Lexer::new(
        src_file(file),
        code,
        ParseFlags::DEFAULT,
    ));
    let (m, attrs) = m.map_err(|e| Parsed::Rendered(e.to_string()))?;
    // `parseFile`'s `mapM_ (warning . ParseWarning) ws`: the parser's warnings
    // join the file's one warning set, where `MismatchedBrackets_` — an
    // `errorWarnings` member — is fatal.  Dropped, `postulate f : {{ a : A ⦄
    // → A` was accepted here and rejected by `agda` with
    // `[MismatchedBrackets]`.
    #[cfg(feature = "scope")]
    let ws = ws
        .into_iter()
        .map(|w| agda_syntax::scope::monad::ScopeWarning::Parse(Box::new(w)))
        .collect();
    #[cfg(not(feature = "scope"))]
    let ws = {
        // No warning sink without the scope checker, whose stage is itself
        // unimplemented in such a build, so nothing is accepted.
        let _ = ws;
        Vec::new()
    };
    Ok((m, attrs, ws))
}

/// The type the parse stage produces when it cannot run: uninhabited, so the
/// `Ok` arm of the caller's `match` is statically dead and no placeholder
/// concrete syntax tree has to be invented.
#[cfg(not(feature = "parser"))]
pub enum NoModule {}

#[cfg(not(feature = "parser"))]
fn parse_module(
    _code: &str,
    _file: AbsolutePath,
) -> Result<(NoModule, ParsedAttrs, Vec<ParseWarn>), Parsed> {
    Err(Parsed::Missing)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `classifyBuiltinModule_`, reconstructed from the path.
    ///
    /// The exemption is what stops `--safe` from rejecting `Agda.Primitive`,
    /// whose whole body is postulates, so both directions are pinned: the
    /// membership test *and* the `lib/prim` anchor, without which any file
    /// called `Agda/Primitive.agda` would be exempted.
    ///
    /// `TrustMe` and `Equality/Rewrite` are `builtinModulesWithUnsafe\
    /// Postulates`, so they are builtin modules that are **not** exempt; they
    /// are here to pin that the two lists were not merged.
    #[cfg(feature = "scope")]
    #[test]
    fn only_the_primitive_library_may_postulate_under_safe() {
        use std::path::Path;
        for p in [
            "/nix/store/x/share/agda/lib/prim/Agda/Primitive.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Primitive.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Primitive/Cubical.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Nat.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Cubical/Path.agda",
        ] {
            assert!(
                builtin_module_with_safe_postulates(Path::new(p)),
                "{p} is builtinModulesWithSafePostulates"
            );
        }
        for p in [
            // Not under a `lib/prim`: an ordinary user module that happens to
            // be spelled like a builtin one.
            "/tmp/Agda/Primitive.agda",
            "/home/u/work/Agda/Builtin/Nat.agda",
            // Under `lib/prim`, but in `builtinModulesWithUnsafePostulates`.
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/TrustMe.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Equality/Rewrite.agda",
            // Under `lib/prim`, and in neither list.
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/NoSuchThing.agda",
            // The corpus itself: a `test/Fail` case is never exempt.
            "/home/u/agda/test/Fail/SafeFlagPostulate.agda",
        ] {
            assert!(
                !builtin_module_with_safe_postulates(Path::new(p)),
                "{p} must not be exempt from SafeFlagPostulate"
            );
        }
    }

    #[test]
    fn stage_names_are_harness_safe() {
        for s in Stage::pipeline()
            .iter()
            .copied()
            .chain([Stage::Interaction])
        {
            let n = s.name();
            assert!(!n.is_empty());
            assert!(!n.contains(' ') && !n.contains(':'));
        }
    }

    #[test]
    fn the_marker_has_the_documented_shape() {
        let l = unimplemented_line(Stage::Lex, "no lexer");
        assert_eq!(l, "ragda: unimplemented: lex: no lexer");
        assert_eq!(l.lines().count(), 1);
        // Three colons: the prefix, the word, the stage.
        assert_eq!(l.matches(": ").count(), 3);
    }

    #[test]
    fn extensions_classify_by_longest_match() {
        assert_eq!(classify("X.agda"), Ok(None));
        assert_eq!(classify("X.lagda"), Ok(Some(".lagda")));
        assert_eq!(classify("X.lagda.md"), Ok(Some(".lagda.md")));
        assert_eq!(classify("X.lagda.tree"), Ok(Some(".lagda.tree")));
        assert_eq!(classify("X.txt"), Err(()));
        assert_eq!(classify("agda"), Err(()));
    }

    fn inv(args: &[&str]) -> Invocation {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        crate::options::parse("ragda", &owned).expect("should parse")
    }

    #[test]
    fn a_dump_only_needs_its_own_stage() {
        assert_eq!(target_stage(&inv(&["--dump-literate"])), Stage::Literate);
        assert_eq!(target_stage(&inv(&["--dump-tokens"])), Stage::Lex);
        assert_eq!(target_stage(&inv(&["--dump-cst"])), Stage::Parse);
        assert_eq!(target_stage(&inv(&["--dump-ast"])), Stage::ScopeCheck);
        // No dump: the request is to type check.
        assert_eq!(target_stage(&inv(&["F.agda"])), Stage::TypeCheck);
    }

    /// The real `Succeed` command line carries `--double-check`, `--vim` and
    /// `--ghc-flag`, none of which can change a token stream, so the options
    /// gate lets a token dump through -- while the same command line without a
    /// dump is stopped at the earliest flag it cannot honour.
    #[test]
    fn the_options_gate_lets_a_token_dump_through() {
        let args = [
            "-v0",
            "-itest/Succeed",
            "--double-check",
            "--ghc-flag=-outputdir=/tmp/x",
            "--no-libraries",
            "--ignore-interfaces",
            "--vim",
        ];
        let mut with_dump = args.to_vec();
        with_dump.push("--dump-tokens");
        let i = inv(&with_dump);
        assert!(i.first_unhonoured_upto(target_stage(&i)).is_none());

        let i = inv(&args);
        let u = i
            .first_unhonoured_upto(target_stage(&i))
            .expect("--vim cannot be honoured");
        assert_eq!(u.stage, Stage::ScopeCheck);
        assert_eq!(u.flag, "--vim");
    }

    /// `-W` no longer stops the lexer, and the gate it does meet is the one
    /// that runs *after* `fatal_warnings`.
    ///
    /// That ordering is the whole of `-W`'s soundness: a warning this build
    /// raises rejects the file at `fatal_warnings` and exits 42, and a warning
    /// it does not raise meets `gate(Stage::TypeCheck)` and exits 86.  Neither
    /// road reaches exit 0.  Checked on `agda/test/Succeed/Issue3187.flags`,
    /// which is `-Werror -Wignore`.
    #[test]
    fn the_options_gate_for_dash_w_is_the_type_check_one() {
        let i = inv(&["-Werror", "-Wignore", "--dump-tokens"]);
        let u = i
            .first_unhonoured_upto(Stage::TypeCheck)
            .expect("-W is recorded");
        assert_eq!(u.stage, Stage::TypeCheck);
        for early in [Stage::Read, Stage::Literate, Stage::Lex, Stage::Parse, Stage::ScopeCheck] {
            assert!(gate(&i, early).is_none(), "-W should not stop {early:?}");
        }
        assert!(gate(&i, Stage::TypeCheck).is_some());
    }

    /// The placement of the gate, tested directly: a scope-checker flag lets
    /// the read, literate and lex stages run, so a lexical error in a file
    /// given with `--vim` on the command line still reaches the user.  This is
    /// `agda/test/Fail/Tabs.agda`, whose golden output is a lexical error and
    /// which is run with `--vim`.
    #[test]
    fn the_gate_lets_the_earlier_stages_run() {
        let i = inv(&["--vim", "F.agda"]);
        for early in [Stage::Read, Stage::Literate, Stage::Lex, Stage::Parse] {
            assert!(
                gate(&i, early).is_none(),
                "--vim should not stop {early:?}"
            );
        }
        let o = gate(&i, Stage::ScopeCheck).expect("--vim stops scope checking");
        match o {
            Outcome::Unsupported { stage, detail } => {
                assert_eq!(stage, Stage::ScopeCheck);
                assert!(detail.starts_with("--vim: "), "{detail}");
            }
            o => panic!("expected Unsupported, got {o:?}"),
        }
    }

    /* ---------------------------------------------------------------- */
    /* The scope stage                                                   */
    /* ---------------------------------------------------------------- */

    /// Scope-check a fixture the way [`run`] does.
    ///
    /// The input path is in a directory that does not exist, so the resolver
    /// has nothing to find and every `import` is unresolved — which is the
    /// case these tests are about.
    #[cfg(feature = "scope")]
    fn check(src: &str) -> Result<Checked, Scoped> {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        let i = inv(&["-i/nonexistent-ragda-scope-fixture"]);
        scope_check(
            &i,
            &i,
            Default::default(),
            std::path::Path::new("/nonexistent-ragda-scope-fixture/F.agda"),
            &m,
        )
    }

    #[cfg(feature = "scope")]
    #[test]
    fn a_well_scoped_file_produces_abstract_syntax() {
        let c = check("module M where\npostulate A : Set\n").expect("checks");
        assert!(!c.info.decls.is_empty());
        assert!(c.unresolved_imports.is_empty());
        let lines = crate::dump::ast_lines(&c);
        assert_eq!(lines[0].kind, "Module");
        assert!(
            lines.iter().any(|l| l.detail.contains("M.A")),
            "the resolved name should be in the dump: {lines:?}"
        );
    }

    /// The exit-code contract's sharp edge: a name that is really out of scope
    /// is a *diagnostic* (42), not an unimplemented stage (86).
    ///
    /// Also the regression test for the `Agda.Primitive` exemption in
    /// [`scope_check`]: `check` runs with no include path, so
    /// `importPrimitives`' probe fails on every fixture here.  Were that
    /// counted as a reason a name went missing, this test would see 86 and
    /// the 42 arm would be unreachable for anyone without the primitive
    /// library on disk.
    #[cfg(feature = "scope")]
    #[test]
    fn an_out_of_scope_name_is_a_diagnostic_and_not_an_unimplemented_stage() {
        match check("module M where\nf : Nope\nf = f\n") {
            Err(Scoped::Rendered(text)) => {
                assert!(text.contains("error: [NotInScope]"), "{text}");
                // One diagnostic.  The in-memory source has no file, so the
                // error has no range and is tag-only (`report::Diagnostic`).
                assert!(text.lines().count() >= 1, "{text}");
            }
            other => panic!(
                "expected a rendered diagnostic, got {}",
                match other {
                    Ok(_) => "a successful check".to_owned(),
                    Err(Scoped::Incomplete(d)) => format!("unimplemented: {d}"),
                    Err(Scoped::Missing) => "Missing".to_owned(),
                    Err(Scoped::Rendered(_)) => unreachable!(),
                }
            ),
        }
    }

    /// The other side of the same edge: a name that is missing only because an
    /// `import` could not be resolved must *not* be reported as `NotInScope`.
    /// Upstream's `findFile` raises `FileNotFound` at the import, before the
    /// name is looked up, so that is the diagnostic, with the include
    /// directories it searched.
    #[cfg(feature = "scope")]
    #[test]
    fn a_name_lost_to_an_unresolvable_import_is_reported_as_the_import() {
        // Not `Agda.Builtin.Nat`: the primitive library is always on the
        // include path now (`crate::imports::primitive_lib_dir`), as it is
        // for `agda`.
        match check("module M where\nopen import No.Such.Builtin.Nat\nx : Nat\nx = x\n") {
            Err(Scoped::Rendered(d)) => {
                // The fixture's ranges carry no file, so the diagnostic is
                // tag-only (`report::Diagnostic`); the body is pinned by
                // `tests/exit_codes.rs`'s
                // `a_missing_import_is_reported_before_the_names_it_would_bring`.
                assert!(d.contains("error: [FileNotFound]"), "{d}");
                assert!(!d.contains("NotInScope"), "{d}");
            }
            other => panic!(
                "expected a diagnostic, got {}",
                match other {
                    Ok(_) => "a successful check".to_owned(),
                    Err(Scoped::Incomplete(d)) => format!("unimplemented: {d}"),
                    Err(Scoped::Missing) => "Missing".to_owned(),
                    Err(Scoped::Rendered(_)) => unreachable!(),
                }
            ),
        }
    }

    /// A clash is a clash even in a file that also imports something: the
    /// import escape hatch is narrow on purpose.
    #[cfg(feature = "scope")]
    #[test]
    fn an_unresolved_import_does_not_excuse_an_unrelated_error() {
        use agda_syntax::concrete::name::{simple_name, QName as CQName};
        use agda_syntax::scope::monad::ScopeError;
        let unresolved = vec![agda_syntax::scope::monad::UnresolvedImport {
            name: CQName::QName(simple_name("Whatever")),
            range: agda_syntax::position::Range::None,
        }];
        let clash = ScopeError::ClashingModule(
            agda_syntax::position::Range::None,
            agda_syntax::abstract_syntax::name::ModuleName::none(),
            agda_syntax::abstract_syntax::name::ModuleName::none(),
        );
        assert!(!blames_the_port(&clash, &unresolved, &[]));
        assert!(!blames_the_port(&clash, &[], &[]));
        let missing = ScopeError::NotInScope(CQName::QName(simple_name("x")), None);
        assert!(blames_the_port(&missing, &unresolved, &[]));
        assert!(!blames_the_port(&missing, &[], &[]));
        assert!(blames_the_port(
            &ScopeError::Unsupported(agda_syntax::position::Range::None, "nope"),
            &[],
            &[]
        ));
        // A failure one module away, with nothing wrong with this file's own
        // imports, still blames the port.
        let indirect = [("C".to_owned(), "no such file".to_owned())];
        assert!(blames_the_port(&missing, &[], &indirect));
        assert!(!blames_the_port(&clash, &[], &indirect));
    }

    /// Byte-for-byte against `agda Bad.txt` (2.9.0).
    #[test]
    fn invalid_extension_message() {
        let d = Diagnostic::new(
            Location::File("/abs/Bad.txt".into()),
            "InvalidExtensionError",
            unsupported_extension_message(),
        );
        assert_eq!(
            d.to_string(),
            "/abs/Bad.txt: error: [InvalidExtensionError]\n\
             Unsupported extension.\n\
             Supported extensions are: .agda, .lagda, .lagda.rst, .lagda.tex,\n\
             \x20                         .lagda.md, .lagda.org, .lagda.tree, .lagda.typ"
        );
    }

    /* ---------------------------------------------------------------- */
    /* spanAllowedBeforeModule                                          */
    /* ---------------------------------------------------------------- */

    /// Parse a fixture and ask [`declaration_precedes_top_level_module`]
    /// about it.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    fn precedes_as(root: &str, src: &str) -> bool {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        declaration_precedes_top_level_module(m.decls.as_ref(), root)
    }

    /// [`precedes_as`] for a file called `F.agda`.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    fn precedes(src: &str) -> bool {
        precedes_as("F", src)
    }

    /// The accept half.  A *named* top-level module is a singleton
    /// `[Module(_)]` just like the anonymous one the parser invents, so
    /// unwrapping unconditionally looked inside it, found `module Inner` with
    /// `postulate A` in front of it, and refused an ordinary file.  `agda`
    /// 2.9.0 exits 0 on all four of these.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    #[test]
    fn an_ordinary_nested_module_does_not_precede_the_header() {
        // The minimal probe: one declaration, then a nested module.
        assert!(!precedes(
            "module F where\n\
             postulate A : Set\n\
             module Inner where\n\
            \u{20}\u{20}postulate B : Set\n"
        ));
        // Nothing but the header.
        assert!(!precedes("module F where\npostulate A : Set\n"));
        // A form `spanAllowedBeforeModule` *does* allow, really before the
        // header.
        assert!(!precedes(
            "open import X\nmodule F where\npostulate A : Set\n"
        ));
        // A qualified header, i.e. `figure_out_top_level_module`'s case 1.
        assert!(!precedes(
            "module F.G where\n\
             postulate A : Set\n\
             module Inner where\n\
            \u{20}\u{20}postulate B : Set\n"
        ));
    }

    /// The reject half, and the one that must not be loosened:
    /// `~/agda/test/Fail/Issue1077`, whose golden is
    /// `[IllegalDeclarationBeforeTopLevelModule]`.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    #[test]
    fn a_declaration_really_before_the_header_still_precedes_it() {
        // `Fail/Issue1077` itself.
        assert!(precedes_as(
            "Issue1077",
            "foo = Set\n\
             module Issue1077 where\n\
            \u{20}\u{20}bar = Set\n"
        ));
        // The same with a postulate, and with the stray declaration after an
        // allowed one.
        assert!(precedes("postulate A : Set\nmodule F where\n"));
        assert!(precedes(
            "open import X\npostulate A : Set\nmodule F where\n"
        ));
    }

    /// Upstream's rule for a headerless file is narrower than
    /// `spanAllowedBeforeModule` (`ConcreteToAbstract.hs:1501-1528`): the
    /// stray declarations are an error only when the first module after them
    /// has the file's own name, and only when the `_` around them was
    /// invented by the parser.  `agda` 2.9.0 exits 0 on all of these
    /// (`Succeed/lonesig`, `Succeed/Issue1187` and `Succeed/Issue1077` are
    /// the corpus instances).
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    #[test]
    fn a_headerless_file_may_put_declarations_before_a_differently_named_module() {
        assert!(!precedes("postulate A : Set\nmodule G where\n"));
        assert!(!precedes("f : Set → Set\nmodule _ (A : Set) where\n  x = A\n"));
        // The file's own name, but *after* a differently-named module: the
        // test looks at the first module only.
        assert!(!precedes("postulate A : Set\nmodule G where\nmodule F where\n"));
        // A user-written top-level `module _ where`: its range is not the
        // beginning of the file, so it is not the module the parser invents.
        assert!(!precedes_as(
            "Issue1077",
            "module _ where\n\nfoo = Set\n\nmodule Issue1077 where\n\n  bar = Set\n"
        ));
    }
}

/* -------------------------------------------------------------------------- */
/* What a certificate does *not* cover                                        */
/* -------------------------------------------------------------------------- */

/// The preconditions a `Verdict::Checked` is not on its own enough to
/// establish, because they are about the *file* and the type checker never
/// sees them.
///
/// # Why this exists, measured
///
/// `crate::typecheck`'s audit certifies the six post-passes `errorWarnings`
/// covers.  It says nothing about the front end, and it cannot: it is handed
/// `[A.Declaration]` and a `TCState`, and every obligation below has already
/// been discarded by the time either exists.  The first sweep with the success
/// arm wired put **49 of the 1849 `~/agda/test/Fail` cases at exit 0**, and
/// running the reference `agda` 2.9.0 over those same 49 with the same command
/// line separated them into two groups:
///
/// * **35 genuine wrong accepts** — `agda` exits 42 (or 120) on the same
///   invocation.  Every one is a front-end obligation this file now gates:
///   20 are modules whose *imports* were scope-checked and never type-checked,
///   8 turn on a pragma that is parsed and dropped, 5 on a module name that
///   does not match the file, and 4 on an `@flat`/`@tick`/`@lock` attribute
///   the parser accepts and the scope checker forgets.
/// * **14 harness artefacts** — `agda` 2.9.0 also exits 0 on them, because the
///   case's error only appears with the `.flags` file next to it and *neither*
///   `scripts/score.sh` nor `scripts/sweep-corpora.sh` applies one.
///   `Fail/Installed.flags` is `--library=standard-library`,
///   `Fail/Interaction-and-input-file.flags` is `--interaction`, and the
///   `.agda` beside each is nothing but `module X where`.  Those are not wrong
///   accepts by this binary and no gate here could catch them; they are a gap
///   in the *metric*, and both suites' `Fail` denominators are wrong by that
///   amount in the reference binary's favour too.
///
/// # The shape: a whitelist, not a blacklist
///
/// [`certifiable_decl`] names the declaration forms whose handling is
/// *complete*, and everything else is refused.  A blacklist would have to be
/// updated every time `agda_syntax::concrete::Declaration` gains a variant, and
/// would silently certify the new one until someone remembered; the `match`
/// below has no wildcard arm, so the same event is a compile error.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable(inv: &Invocation, file: &str, m: &ParsedModule, _c: &Checked) -> Result<(), String> {
    // ---- flags nothing acted on --------------------------------------------
    //
    // `gate` already stops a flag recorded as unhonoured at or before
    // `Stage::TypeCheck`.  That is the right test for "may this stage run"; it
    // is the wrong test for "is this answer the whole answer", because a flag
    // whose stage is *later* — a backend, `--interaction` — is still a flag
    // nothing acted on.  `Stage::Interaction` is the last stage, so this asks
    // the question for every flag the invocation carries, wherever it came
    // from: the command line or the file's own `OPTIONS` pragma, which
    // `file_options` has already folded in by the time this runs.
    if let Some(u) = inv.first_unhonoured_upto(Stage::Interaction) {
        return Err(format!(
            "{} is recorded as unhonoured at the {} stage, so this run did not \
             do everything it was asked to",
            u.flag,
            u.stage.name()
        ));
    }
    // ---- pragmas -----------------------------------------------------------
    //
    // `m.pragmas` is the `OPTIONS` pragmas *before* the header.
    //
    // This used to refuse **every** file with an `OPTIONS` pragma, on the
    // stated grounds that "only the flags in `crate::pragma`'s table are acted
    // on and the rest are dropped".  That was the right guard when nothing
    // downstream could read an option; it is now too wide, and its reason is
    // no longer true.  `crate::pragma::read` runs the whole pragma through
    // `agda-driver`'s `parsePragmaOptions` and `checkPragmaOptions`, and the
    // resulting record reaches `TCState::set_pragma_options`, so a flag in the
    // table is genuinely acted on.  A flag that is *not* obeyed is recorded in
    // `unhonoured` and caught by the check immediately above — which is a
    // strictly sharper test than "has a pragma", because it catches the same
    // flag on the command line too.
    //
    // What is left is the case that guard was really covering: a word that
    // reached neither the record nor `unhonoured`, so nothing can tell it was
    // asked for.  `crate::pragma::FileOptions::dropped` enumerates the three
    // ways in, and `Fail/UnknownWarning.agda` — which is
    // `{-# OPTIONS -W ThisWarningIsYetUnknown #-}` and nothing else — is one
    // of them: `-W` is not a `--long` option, so `pragma::unhonoured` cannot
    // see it, and that word is the whole distance between exit 42 and exit 0
    // for that file.
    if !inv.ragda.dropped_pragma_words.is_empty() {
        return Err(format!(
            "{} word(s) of this file's OPTIONS pragma(s) reached neither the \
             option record nor the unhonoured list, so nothing acted on them \
             and nothing can report them: {}",
            inv.ragda.dropped_pragma_words.len(),
            inv.ragda.dropped_pragma_words.join(" ")
        ));
    }

    // ---- imports -----------------------------------------------------------
    //
    // **Not here.**  `crate::imports::load` runs [`front_end_certifiable`]
    // over every module it loads, under that module's own `{-# OPTIONS #-}`,
    // and records the refusal on `crate::imports::Imported::refusal` — and
    // `crate::typecheck::verdict_in_cone` revokes the certificate for it,
    // *before* this function is ever called.  A second test on `c.imported`
    // here was written and taken out: it could not fire, because a cone with a
    // refusal in it never produces the `Verdict::Checked` whose arm calls
    // this, and a gate that cannot fire is a gate nobody maintains.
    //
    // The `D::Import` arm of [`certifiable_decl`] is what used to refuse an
    // import outright; see there for what discharged it and for the three
    // forms it still refuses.

    front_end_certifiable(file, m)
}

/// The half of [`certifiable`] that is a function of one parsed file alone:
/// its name, its header and its declarations.
///
/// Split out because it has a second caller. `crate::imports::load` runs it
/// over **every module it loads**, which is what makes an `import` certifiable
/// at all: `certifiable` itself is about an [`Invocation`], and an imported
/// module has none of its own — what it has is its own `{-# OPTIONS #-}`,
/// which `crate::imports` reads and turns into the same two checks
/// `certifiable` makes above (`dropped`, `unhonoured`) before calling this.
///
/// Nothing here reads the command line, and that is the property that makes
/// the split correct rather than convenient.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub(crate) fn front_end_certifiable(file: &str, m: &ParsedModule) -> Result<(), String> {
    // ---- the module name ---------------------------------------------------
    //
    // `Agda.Interaction.FindFile.checkModuleName`, which is not ported.  A
    // file whose name is not a legal module name, or whose module header names
    // something else, is `[ModuleNameDoesntMatchFileName]` or
    // `[ModuleNameUnexpected]` upstream -- and when the header is missing
    // altogether the parser *invents* `_`, so there is nothing downstream that
    // could notice.  `Fail/_.agda`, `Fail/_ __ _.agda`, `Fail/Issue.1947.agda`,
    // `Fail/Issue3257.tex.agda` and `Fail/ModuleNameDoesntMatchFileName.agda`
    // are the five cases, and they are exactly the two halves of the rule.
    let stem = file
        .rsplit('/')
        .next()
        .unwrap_or(file)
        .split('.')
        .next()
        .unwrap_or("");
    let base = file.rsplit('/').next().unwrap_or(file);
    // Everything after the first dot has to be an extension, or the *file
    // name* is not a module name however the header reads.
    let all_ext_dots = base
        .strip_prefix(stem)
        .is_some_and(|rest| matches!(rest, ".agda" | ".lagda") || rest.starts_with(".lagda."));
    // Upstream validates the *file* name only for a headerless file
    // (`Interaction/Imports.hs` `moduleName`: `parse moduleNameParser
    // (rootNameModule file)`, `InvalidFileName` on failure).  With a header,
    // the declared name has already been lexed as a module name by the
    // parser, and `checkModuleName` asks only that `findFile'` of that name
    // lead back to this file -- of which this build checks the last
    // component against the stem just below.  So the conservative
    // `is_module_component` test (ASCII, no leading digit) is applied to the
    // headerless case alone; it refused cubical's
    // `Cubical.HITs.2GroupoidTruncation`, which agda accepts, and the 105
    // modules behind it.
    let headerless = m.name.to_string() == "_";
    if !all_ext_dots || (headerless && !is_module_component(stem)) {
        return Err(format!(
            "the file name {base} is not a module name, which \
             Agda.Interaction.FindFile.checkModuleName rejects and this build \
             does not check"
        ));
    }
    // `Module::name` is the *declared* name, and `_` exactly when the parser
    // inserted a top-level module because the file had no header.  In that
    // case `agda` derives the name from the file, which the test above has
    // just validated, and there is nothing left to compare — which is why
    // this is `!= "_"` and not an unconditional check.  Reading `m.name`
    // unconditionally was a real bug in the first draft: it refused 28 of the
    // 41 `Succeed` cases the arm had just started passing, every one of them
    // a perfectly ordinary headerless file.
    let declared = m.name.to_string();
    if declared != "_" {
        let last = declared.rsplit('.').next().unwrap_or(&declared);
        if last != stem {
            return Err(format!(
                "the top-level module is {declared} but the file is {base}; \
                 Agda.Interaction.FindFile.checkModuleName is not ported"
            ));
        }
    }

    // ---- declarations before the top-level module ---------------------------
    if declaration_precedes_top_level_module(m.decls.as_ref(), stem) {
        return Err(
            "a declaration precedes the top-level module, which \
             spanAllowedBeforeModule does not allow and this build does \
             not report"
                .to_owned(),
        );
    }

    // ---- the declarations --------------------------------------------------
    for d in m.decls.iter() {
        certifiable_decl(d)?;
    }
    Ok(())
}

/// The two ways `toAbstract (TopLevel …)` (`ConcreteToAbstract.hs:1488-1584`)
/// raises `[IllegalDeclarationBeforeTopLevelModule]`, asked of a whole parsed
/// file whose `rootNameModule` is `root`.
///
/// The scope checker raises both itself now
/// (`agda_syntax::translation::concrete_to_abstract::scope_check_module`), so
/// a file this returns `true` for has normally failed before it gets here.
/// It is kept as a backstop because the issue-#1077 arm only runs when the
/// caller filled in `ScopeM::expected_module_name`, and a caller that forgot
/// would otherwise accept the file with its stray declarations re-parented
/// into an invented module — the very confusion `~/agda/test/Fail/Issue1077`
/// was written about.
///
/// # The two arms
///
/// * **A named top-level module** reaches `ds` as `ds0 ++ [Module] ++ ds2`
///   (`figureOutTopLevelModule`'s cases 1 and 2), and upstream's
///   `spanAllowedBeforeModule ds` landing on anything other than that
///   `Module` is the final `(_, d : _)` arm (`:1584`).
/// * **A headerless file** reaches `ds` as the singleton `[Module(_)]` the
///   parser invented (case 3).  Upstream does *not* hold its body to
///   `spanAllowedBeforeModule`: the body is an ordinary module body, and a
///   nested `module M` after a `postulate` is just a submodule.  The error is
///   raised only when that first nested module carries the *file's own name*
///   and the `_` really was invented (`:1501-1528`, issues #1077 and #2808);
///   see `illegal_declarations_before_top_level_module`.  The previous
///   version of this function applied `spanAllowedBeforeModule` to the body
///   instead, which refused every headerless file with a declaration before
///   its first nested module: 28 `Succeed` cases `agda` 2.9.0 accepts.
///
/// An ordinary `module A where` with anything inside it is *also* a singleton
/// `[Module(_)]`-shaped list, so the first arm is gated on the name being `_`
/// (refusing eight clean `Succeed` files when it was not: Issue1245, Issue165,
/// Issue168b, Issue318, Issue353, Issue553b, Issue892, OpenModuleShortHand);
/// and a user-written top-level `module _ where` is told from an invented one
/// by its range, exactly as upstream tells them apart.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn declaration_precedes_top_level_module(
    ds: &[agda_syntax::concrete::Declaration],
    root: &str,
) -> bool {
    use agda_syntax::concrete::name::IsNoName;
    use agda_syntax::concrete::Declaration as D;
    use agda_syntax::translation::concrete_to_abstract::illegal_declarations_before_top_level_module;
    if let [D::Module(r, md)] = ds {
        if md.name.is_no_name() {
            return illegal_declarations_before_top_level_module(
                r,
                &md.name,
                &md.decls,
                &[root.to_owned()],
            )
            .is_some();
        }
    }
    ds.iter()
        .find(|d| !agda_syntax::concrete::is_allowed_before_module(d))
        .is_some_and(|d| !matches!(d, D::Module(..)))
}

/// Is `s` a single legal Agda module-name component?
///
/// Deliberately strict: ASCII letters, digits, `-` and `_`, not starting with
/// a digit, and not the anonymous-module marker `_`.  `Agda.Syntax.Concrete
/// .Name`'s real rule is wider (it is the lexer's `NameId`), so this
/// under-approximates, which is the direction a precondition on a success arm
/// has to err in.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn is_module_component(s: &str) -> bool {
    !s.is_empty()
        && s != "_"
        && !s.starts_with(|c: char| c.is_ascii_digit())
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

/// One concrete declaration, and whether this build handles it completely
/// enough for a module containing it to be certified.
///
/// The `match` has **no wildcard arm**: a new
/// `agda_syntax::concrete::Declaration` variant breaks this build rather than
/// being certified by default.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable_decl(d: &agda_syntax::concrete::Declaration) -> Result<(), String> {
    certifiable_decl_(d)
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable_decl_(d: &agda_syntax::concrete::Declaration) -> Result<(), String> {
    use agda_syntax::concrete::Declaration as D;

    /// The attributes the parser accepts and the scope checker drops.
    ///
    /// `@flat` lands in the modality's cohesion, `@tick` and `@lock` in the
    /// annotation, and `Agda.Syntax.Translation.ConcreteToAbstract` should be
    /// reporting `[AttributeKindNotEnabled]` for all three without the flag
    /// that enables them.  It does not, so `Fail/Issue4927-1` and
    /// `Fail/Issue5034-1` … `-4` checked clean.  Hiding is *not* part of the
    /// test: `{x : A}` is ordinary and fully handled.
    fn plain(info: &agda_syntax::common::ArgInfo) -> bool {
        info.modality == agda_syntax::common::default_modality()
            && info.annotation == agda_syntax::common::default_annotation()
    }
    fn each_at(ds: &[agda_syntax::concrete::Declaration]) -> Result<(), String> {
        for d in ds {
            certifiable_decl_(d)?;
        }
        Ok(())
    }
    let no = |what: &str| Err(format!("{what} is not fully handled by this build"));

    match d {
        D::TypeSig(t) => {
            // An irrelevant signature `.f : A` is ported: `checkAxiom` makes
            // the definition irrelevant (`Rules/Decl.hs:606`), every use goes
            // through `checkModality`'s `DefinitionIsIrrelevant`, and a
            // function body is checked under `applyModalityToContextFunBody`
            // (`rules::modality::apply_modality_to_context_fun_body`).
            // `scripts/irrelevance-oracle.sh` holds the Rej twins.  Any other
            // modality (`..`, `@0`, `@♭`, polarity) or annotation still
            // refuses.
            let irrelevant_only = {
                let mut i = t.info.clone();
                if matches!(i.modality.relevance, agda_syntax::common::Relevance::Irrelevant(_)) {
                    i.modality.relevance = agda_syntax::common::default_modality().relevance;
                }
                plain(&i)
            };
            if !irrelevant_only {
                return no("a modality or lock attribute on a type signature");
            }
            // A tactic on an ordinary signature (`@(tactic t) f : A`) is
            // dropped by the nicifier with `InvalidTacticAttribute`
            // (`Definitions.hs:314`/`768`'s `dropTactic`, ported as
            // `drop_tactic`), so nothing downstream sees it.  The one place a
            // signature's tactic survives, a `variable`, refuses in the
            // `Generalize` arm.
            Ok(())
        }
        D::FieldSig(f) => {
            // An irrelevant field `.x : A` is ported: its projection is an
            // irrelevant definition (`Rules/Record.hs:607-615`), so every use
            // reports `ProjectionIsIrrelevant` (`Modalities.hs`
            // checkRelevance', no `--irrelevant-projections`), and the record
            // variable takes `recordRelevance` (`:185-193`, `:331`).
            // `scripts/irrelevant-field-oracle.sh` holds the Rej twins.  Any
            // other modality (`..`, `@0`, `@♭`, polarity) or annotation still
            // refuses.
            let irrelevant_only = {
                let mut i = f.ty.info.clone();
                if matches!(i.modality.relevance, agda_syntax::common::Relevance::Irrelevant(_)) {
                    i.modality.relevance = agda_syntax::common::default_modality().relevance;
                }
                plain(&i)
            };
            if !irrelevant_only {
                return no("a modality or lock attribute on a field");
            }
            // A field's `@tactic` is ported: `checkRecDef` checks it on the
            // constructor-telescope binder and keeps it on `ftel`/`recTel`/
            // `recFields` (`Rules/Record.hs:169`, `rules::record`), where the
            // implicit-insertion path runs it; the coverage paths that need
            // `inferMissingClause` refuse.  `scripts/tactic-oracle.sh`'s
            // `*TacticField*` rows hold the Rej twins.
            Ok(())
        }
        D::FunClause(f) => {
            if !plain(&f.info) {
                return no("a modality or lock attribute on a clause");
            }
            Ok(())
        }
        D::Field(_, ds) => each_at(ds),
        D::Postulate(_, ds) => each_at(ds),
        D::Mutual(_, ds)
        | D::InterleavedMutual(_, ds)
        | D::InstanceB(_, ds)
        | D::LoneConstructor(_, ds) => each_at(ds),
        // `abstract`: ported.  The nicifier stamps `AbstractDef` on every
        // declaration inside the block and the scope checker makes its
        // constructors private; `agda_tc::rules::decl::check_maybe_abstractly`
        // checks each definition in `AbstractMode` (its type signature in
        // `ConcreteMode`, with `whenAbstractFreezeMetasAfter`), and every
        // later reader goes through `agda_tc::opacity::get_const_info`, which
        // hides the definition outside its module (`isAccessibleDef`,
        // `alwaysMakeAbstract`).
        //
        // This arm used to refuse, on the evidence of five `~/agda/test/Fail`
        // cases that reached exit 0 while `abstract` was parsed and ignored:
        // `Abstract` and `Issue546` (`[UnequalTypes]`, `Answer` unfolding to
        // `Bool` outside its block), `Issue2253` (`[SplitOnAbstract]`),
        // `Issue3744` and `AnonymousRecConstrAbstract`
        // (`[AbstractConstructorNotInScope]`).  They are the standing
        // regression evidence now, with `scripts/abstract-block-oracle.sh`'s
        // ≡-by-`refl` rows.
        D::Abstract(_, ds) => each_at(ds),
        D::Private(_, _, ds) => each_at(ds),
        D::Data(_, x) => each_at(&x.constructors),
        D::DataDef(_, x) => each_at(&x.constructors),
        D::Record(_, x) => each_at(&x.decls),
        D::RecordDef(_, x) => each_at(&x.decls),
        D::Module(_, x) => each_at(&x.decls),
        // A forward declaration: `data D : Set` with the `data D where`
        // somewhere after it, or with no definition at all.
        //
        // This used to refuse outright, on the grounds that `agda` reports
        // `MissingDefinitions` for the lone case and this build does not.
        // **It does now, and in two places, neither of them here.**
        //
        // 1. The nicifier raises `DeclarationWarning_::MissingDefinitions`,
        //    which `crate::warnings` promotes: the name is in upstream's
        //    `errorWarnings`, so `fatal_warnings` turns it into exit 42.
        //    Measured on `module LoneSig where / data D : Set`, which this
        //    build rejects with `[MissingDefinitions]` — the same tag and the
        //    same text `agda` 2.9.0 prints.  `record R : Set` likewise.
        // 2. And on the signature, as a second guard: `checkAxiom` installs a
        //    `Defn::DataOrRecSig` and `check_data_def` / `check_rec_def`
        //    *re-register* the name when the definition arrives, so a
        //    `DataOrRecSig` still `live` at the end of the module is exactly a
        //    signature that never got its definition —
        //    `crate::typecheck::audit`'s coverage row refuses it by name
        //    ("was declared and never defined").
        //
        // Both of them see what the syntactic walk here cannot: this arm could
        // only ever ask "is there a `DataSig`", never "is there a `DataSig`
        // with no matching `DataDef`".
        //
        // Refusing here as well would not be a second guard for one hole, it
        // would be a refusal of the *discharged* case: `data D : Set` followed
        // by `data D where …` is the ordinary shape of a mutually recursive
        // datatype and there is nothing outstanding about it.
        D::DataSig(..) | D::RecordSig(..) => Ok(()),
        // Fixity is resolved by the parser and carries no obligation.
        D::Infix(_) => Ok(()),
        // `open M` for an `M` already in scope.  An `open import` is an
        // `Import`, which is refused below, so this can only name a module in
        // *this* file.
        //
        // # Re-checked, and still necessary
        //
        // The *type checker* has no stake in an `open`: upstream's
        // `Rules/Decl.hs` is `A.Open _ _ dir -> none $ checkImportDirective
        // dir` and `agda_tc::rules::decl`'s `A.Open` arm is the same `Ok(())`,
        // so an `open` puts nothing in the signature and leaves no post-pass
        // obligation for `crate::typecheck::audit` to miss.  Everything an
        // `open` can get wrong is in the scope checker, and most of it is
        // ported: `scope::monad::open_module` raises through `resolve_module`
        // (`NoSuchModule`, `AmbiguousModule`), through
        // `apply_import_directive_m` (`BadImportDirective`) and, for `open
        // public`, through `check_for_clashes`.
        //
        // One thing it got wrong, and it is the case this arm was written
        // for.  `~/agda/test/Fail/Issue8144Data` is
        //
        //     mutual
        //       data D : Set where
        //         c : D
        //       open D
        //
        // which the nicifier splits into `data D : Set` / `open D` / `data D
        // where c : D`, so the `open` runs while `D`'s *module* does not yet
        // exist; `agda` 2.9.0 reports `[NoSuchModule]` ("no module D in scope
        // ---but a data type of that name is in scope whose data module is
        // either not defined yet or hidden").  Measured with this arm loosened
        // and nothing else changed: **exit 0**.
        //
        // # What discharged it
        //
        // The deviation itself, which was in `concrete_to_abstract` and not
        // here.  Upstream's `scopeCheckDataOrRecSig`
        // (`ConcreteToAbstract.hs:2327`) binds only the *name*; it is
        // `scopeCheckDataDef` (`:2403`) and `scopeCheckRecDef` (`:2489`,
        // `:2511`) that `createModule`/`bindModule` the data module.  This
        // port did both at the signature, so `resolve_module` found a module
        // upstream would not have created yet.  The pair now lives at the two
        // definition sites, `Fail/Issue8144Data` is `[NoSuchModule]` again,
        // and `scripts/cert-oracle.sh` pins both directions: `RejOpenMutual`
        // is the file above, `AccOpenAfter` is the same `open D` *after* the
        // definition, and `AccOpenSigThenDef` is the forward-declared
        // `data D : Set` / `data D where` / `open D`, which is what breaks if
        // the module ends up in the wrong place.
        D::Open(..) => Ok(()),
        // `import M`, and `open import M`.  **No longer refused**, and what
        // discharged it is three separate pieces of evidence, none of which is
        // this arm.
        //
        //  1. **The cone is type-checked.**  `crate::typecheck::check_cone`'s
        //     `seed_decls` elaborates every imported module's declarations into
        //     the same `TCState`, and `audit`'s `live(st)` walks the *whole*
        //     signature, so positivity, coverage, termination, confluence,
        //     `fitsIn` and `checkSolvedMetas` cover an imported definition
        //     exactly as they cover a local one.  `RejConeTerm` is the pin.
        //  2. **Every imported module is checked under its own
        //     `{-# OPTIONS #-}`.**  `crate::imports::load` runs
        //     `crate::pragma::read` over the module it is about to scope-check,
        //     seeded from the *command line* and not from the importing file's
        //     pragma, and `check_cone_keeping_state` sets those options on the
        //     `TCState` for the span of that module's `seed_decls`.  Without
        //     this the whole cone was checked under the importing file's
        //     options, which is a wrong accept in both directions: an imported
        //     `--safe` module would have been checked without `--safe`, and an
        //     importer's `--type-in-type` would have leaked into an import that
        //     never asked for it.  `checkOptionsCompatible`
        //     (`Imports.hs:914`, `infectiveCoinfectiveOptions`) is ported in
        //     `crate::imports::options_compatible` and refuses the combinations
        //     upstream errors on.
        //  3. **`front_end_certifiable` runs over every loaded module.**  That
        //     is this whole `match`, the file-name check and
        //     `spanAllowedBeforeModule`, applied to the import's own concrete
        //     syntax — which is what catches a `{-# REWRITE #-}` or a
        //     `{-# TERMINATING #-}` inside an import, since
        //     `concrete_to_abstract::scope_check_pragma` silently drops every
        //     non-`BUILTIN` pragma and nothing downstream could tell.
        //     `RejConePragma` is the pin.
        //
        // The refusal itself has moved to `crate::typecheck::verdict_in_cone`,
        // which revokes the certificate when any module in the cone is
        // incomplete *or* carries a front-end refusal, and to the cone check in
        // `certifiable` above, which reports which module and why.  That is the
        // right home for it: it is a property of the cone, not of a
        // declaration, and a `D::Import` test could only ever see the imports
        // this file spells out — not the ones a *transitively* imported module
        // spells out, which are in the cone all the same.
        //
        // # Two premises of the old refusal, corrected by measurement
        //
        // It used to say honouring this took the `Succeed` exit-0 row from 144
        // to 0, on the grounds that `Agda.Primitive`'s header
        //
        //     {-# OPTIONS --cubical-compatible --safe --no-import-sorts
        //                 --no-sized-types --no-guardedness --no-irrelevance
        //                 --level-universe #-}
        //
        // is refused by this build and `importPrimitives` puts that module in
        // every file's cone.  **Both halves were false at this tip**: there is
        // no `importPrimitiveModules` here, so an import-free file never loads
        // `Agda.Primitive` at all and its exit code cannot move; and of the
        // seven flags on that line, `--safe`, `--no-import-sorts`,
        // `--no-irrelevance` and `--level-universe` have all since landed, so
        // the header is no longer refused wholesale.  A file with no imports
        // has an empty cone and is unaffected by any of this, which is why
        // opening the arm is monotone on `Succeed`.
        //
        // # The forms still refused, each pinned to the case that measured it
        //
        // Opening this arm exposes every gap in the scope checker that only
        // bites a file with an import, because the refusal was masking all of
        // them.  Eight `test/Fail` cases went to exit 0 in the first sweep
        // after it opened; `crate::imports` catches three of them
        // (`AmbiguousTopLevelModuleName`, `Issue6173`, `Issue7208` — see the
        // constants there) and these are the others.
        //
        //  * **`import M as N` — NO LONGER REFUSED.**  The line that stood
        //    here said `~/agda/test/Fail/Issue481` was two `as` clauses
        //    binding the same name with `[ShadowedModule]` unreported.  Both
        //    halves were wrong.  `Issue481` is `open import M as as as`,
        //    which has a module *argument* left over after the as-clause and
        //    so is refused by the `init_args` test below, not by any
        //    as-clause test; and nothing in `scopeCheckImport`'s as-branch
        //    checks for a clash in the first place — `bindModule` is
        //    `Map.insertWith (flip List1.union)`, which appends.
        //    `Issue481`'s `[ShadowedModule]` comes from `checkModuleMacro`
        //    on the *application*.  A plain `import M as N` is now scope
        //    checked (`concrete_to_abstract.rs`, the `HUNK import-as` block),
        //    and `scripts/import-as-oracle.sh` pins what it binds.
        //  * **`open import M args`.**  The shorthand that imports *and*
        //    applies a parameterised module.  `Fail/Issue481a` is the
        //    application followed by `module PM = Common.Issue481ParametrizedModule`,
        //    which is `[NoSuchModule]` upstream because applying the module
        //    takes its *name* out of scope; this build leaves it there.
        //  * **`import Agda.Primitive.Cubical`, written out by the file.**
        //    See the refusal itself for the three measured reasons.
        //
        //  HUNK prim-import: `import Agda.Primitive` — the *fibrant* one — is
        //  **no longer refused**.  The line that stood here named three
        //  unported errors, and on measurement the account was two-thirds
        //  wrong:
        //
        //    * `NeedOptionProp` and `NeedOptionTwoLevel` were real, and are
        //      now ported (`agda_tc::rules::term::univ_checks`, transcribing
        //      `univChecks` at all three of upstream's call sites).  Both
        //      goldens, `Fail/NeedOptionProp` and `Fail/NeedOptionTwoLevel`,
        //      now reach exit 42 with the golden's own tag.
        //    * `AmbiguousName` was **not** unported: `scope::monad`'s
        //      `try_resolve_name_` raises `IllegalAmbiguity` for the suffixed
        //      reading as well as the plain one.  What is incomplete is
        //      `ScopeM::sort_names`, the port's stand-in for
        //      `canHaveSuffixTest`, which `import_primitives` fills from the
        //      *implicit* using-list only.  The direction of that gap is
        //      over-rejection — a suffixed sort name that is not in the set
        //      is `NotInScope`, not silently resolved — except under
        //      `--no-import-sorts`, where the set is empty; that is what
        //      `Fail/AmbiguousSet1` and `Fail/AmbiguousSet1b` exercise, and
        //      both still *reject*, with a different tag, so neither is a
        //      wrong accept.
        //
        //  What the refusal was really masking, and what the message never
        //  named, is `checkSortOfSplitVar`'s **fibrant** arm: `Fail/Issue4951a`
        //  and `Fail/Issue4951b` went to exit 0 the moment it was lifted.
        //  That hole is not about this import at all — four lines with
        //  `--two-level` and no `Agda.Primitive` in them reproduce it — and it
        //  is now closed at `agda_tc::rules::lhs::check_fibrant_split`.
        //
        //  Note what this arm has never refused: the `importPrimitives` probe
        //  itself, which every file gets and which is where `Agda.Primitive`
        //  is in most cones.
        D::Import(i) => {
            use agda_syntax::concrete::ImportAs;
            use agda_syntax::translation::concrete_to_abstract::{parse_as_clause, AsClauseName};
            // HUNK import-as: what used to be one refusal for "anything after
            // the module name" is now split by `parseAsClause`.  A well-formed
            // `as` clause with **no** module arguments before it is ported
            // (`concrete_to_abstract.rs`, the `HUNK import-as` block); the two
            // other shapes are not.
            match &i.as_or_args {
                // Never built by the parser; a well-formed clause either way.
                ImportAs::AsName(_) => {}
                ImportAs::RawOpenArgs(args) => {
                    // An ill-formed clause (`as A.B`) is the benign
                    // `IllformedAsClause` warning, raised by
                    // `scope_check_import`, and the clause is discarded.
                    let (init_args, _clause) = parse_as_clause(args);
                    // `import M args [as N]` is ported: `scope_check_import`
                    // imports `M` under a fresh name and applies it with a
                    // private module macro (`impStm`/`appStm`,
                    // `ConcreteToAbstract.hs:2118-2140`), so `M` itself is not
                    // in scope.
                    let _ = init_args;
                }
            }

            // HUNK import-as: the three import shapes that leave a definition
            // in the signature with **no concrete spelling at all**.
            //
            // `InstanceArguments.hs`'s `candidate` opens with
            // `ifNotM (isNameInScope q <$> getScope) (return Nothing)`: an
            // instance the current scope cannot name is not a candidate.  This
            // port has no scope in the type-checking environment, so it cannot
            // run that filter -- `instance_arguments::add_typed_instance`
            // says so, and already refuses a `private instance` for the same
            // reason.  What it could not see until `as` clauses worked is that
            // an *import* narrows the scope the same way, and then an instance
            // that upstream cannot see is a candidate here.
            //
            // Both cases are measured, and both went to **exit 0** at the tip
            // where `as` clauses first bound their alias:
            //
            //  * `~/agda/test/Fail/Issue4373` --
            //    `import Issue4373.A as A hiding (t)` with `t` the only
            //    instance of `A.T`.  `agda` 2.9.0: `[InstanceNoCandidate]`.
            //  * `~/agda/test/Fail/Issue1913b` -- `import ... as I` inside a
            //    nested `module _ where`, whose instance is then used after
            //    that module closes.  `agda` 2.9.0: `[InstanceNoCandidate]`.
            //
            // Three shapes, and the reasoning for each is about *reachability*,
            // not about the directive as such:
            //
            //  1. **A nested import.**  Whatever it binds -- the alias, or the
            //     qualified name via `bindQModule` -- is bound in the enclosing
            //     module's scope and gone when that module closes, while the
            //     definitions stay in the signature for the rest of the file.
            //  2. **`as _` without `open`.**  `whenNothing as` guards the
            //     `bindQModule` and the as-clause is present, so *nothing* is
            //     bound; with `open` the opened names are reachable, unless a
            //     directive removes them, which is case 3.
            //  3. **`using`/`hiding` on an import that does not `open`.**
            //     There the directive is applied to the module's **own scope**
            //     (`ConcreteToAbstract.hs:2676-2683`), so a name it removes has
            //     no spelling left -- not even `M.x`.  With `open` it is
            //     applied to the *opening* instead and the module keeps its
            //     full scope, which is why `open import M hiding (t)` is fine
            //     and `agda` accepts it: `M.t` still resolves.
            //
            // `renaming` alone is deliberately **not** here: every name it
            // touches keeps a spelling, the new one.
            {
                use agda_syntax::common::Using;
                let has_open =
                    matches!(i.open, agda_syntax::concrete::OpenShortHand::DoOpen(_));
                let restricts = matches!(i.directive.using, Using::Using(_))
                    || !i.directive.hiding.is_empty();
                let binds_a_module = match &i.as_or_args {
                    ImportAs::AsName(a) => {
                        !agda_syntax::concrete::name::IsNoName::is_no_name(&a.name)
                    }
                    ImportAs::RawOpenArgs(args) => !matches!(
                        parse_as_clause(args),
                        (_, Some((_, AsClauseName::Wildcard(_))))
                    ),
                };
                // Shape 1, a nested import, is no longer refused.  The scope
                // checker binds what it brings in the nested module's scope
                // (`scope_check_import_plain`, `ConcreteToAbstract.hs`'s
                // `NiceImport` under `withCurrentModule`), so it is gone when
                // that module closes, and instance search now runs
                // `candidate`'s `isNameInScope` against the scope `setScope`
                // installs (`instance_arguments`, `TCState::scope_in_scope`),
                // so a definition left in the signature is no candidate
                // outside it.  `scripts/nested-import-oracle.sh` pins both
                // (`[NotInScope]` and test/Fail/Issue1913b's
                // `[InstanceNoCandidate]`, also through an import cone).
                if !binds_a_module && (!has_open || restricts) {
                    return no(
                        "`import M as _`, which binds no name for the module at \
                         all (its definitions are in the signature under no \
                         spelling, and InstanceArguments.hs candidate's \
                         isNameInScope filter has no scope to consult here)",
                    );
                }
                // Shape 3, `using`/`hiding` on an import that does not `open`,
                // is no longer refused either (2026-10-30), for the same
                // reason as shape 1: the directive narrows the module's own
                // scope in the scope checker, and `instance_arguments`'s
                // `candidate` now runs the `isNameInScope` filter against the
                // installed scope, so an instance the directive removed is no
                // candidate.  `scripts/import-as-oracle.sh` pins it
                // (`RejImportHidingInstance` is test/Fail/Issue4373's shape,
                // `RejImportUsingInstanceDropped`, `RejImportAsHidingInstance`,
                // and the Acc twins that keep the instance).  This refusal
                // was the root of 1105 of agda-stdlib master's 1111 misses.
            }
            Ok(())
        }
        // `module M′ = M args`, and its `open M args` shorthand.
        //
        // Grouping this with `D::Import` was never the right *reason* — a
        // `ModuleMacro` applies a module that is already in scope, and how it
        // got there is a separate question that the cone check now answers on
        // its own — but the refusal itself has to stay, and the reason it has
        // to stay was measured here rather than inherited.
        //
        // What is now in place: `agda_tc::rules::decl::check_section_application`
        // is a transcription of `checkSectionApplication'` (telescope,
        // `checkModuleArity`, `checkArguments_`, `addSection'`,
        // `applySection`), `rules::record::record_module_telescope` stores a
        // record module's section at upstream's length so a record module
        // applies like any other, and `monad::signature`'s `copy_def` refuses
        // to copy a definition this build never made.
        //
        // What was not, until this tip: **a copy is a definition the
        // termination checker does not see through.**
        // `~/agda/test/Fail/Issue7751` is
        //
        //     module M (X : Set) where
        //       data X' : Set where
        //     Bad : Set
        //     open M Bad
        //     Bad = X'
        //
        // — `Bad` is defined as a copy of `M.X'` applied to `Bad`, which
        // `agda` 2.9.0 rejects as `[TerminationIssue]` naming the call `Bad`
        // at the module application itself.  Measured with this arm loosened
        // and nothing else changed: **exit 0**, and `-v1` showed the
        // termination row reading `ran`.
        //
        // # What discharged it
        //
        // Not a port of `TermCheck.hs` — the audit was reading manufactured
        // evidence and now does not.  `monad::signature::copy_def_` writes
        // `recursive: ClauseRecursive::NotRecursive` and `terminates:
        // Some(true)` into a copy as *literals*, and those are exactly the
        // fields `crate::typecheck::audit`'s `Ran` route reads; over a
        // signature containing a copy it was reading the copier's footprint
        // and calling it the termination checker's.  `termination_ran` now
        // returns `None` the moment it sees a `Definition::copy`, so
        // `audit::acyclic` gets its say — and `acyclic`'s `call_graph_roots`
        // *does* follow a `Datatype`'s `dataClause`, which is where this
        // cycle lives.  `Fail/Issue7751` is exit 42 again with the arm open,
        // and `scripts/cert-oracle.sh`'s `RejCopyTerm` (the same shape) and
        // `RejCopyTermFun` (the cycle through a copied *function*, so that a
        // `Defn::Datatype` special case would not pass) pin it.
        //
        // The cost is over-rejection, in the permitted direction: a module
        // containing a copy is now held to `acyclic`, which refuses *any*
        // cycle in the call graph rather than the ones the size-change
        // analysis would have refused.
        //
        // # `RecordModuleInstance` is no longer refused
        //
        // This row used to refuse `module M = R {{…}}` (and the `open R {{…}}`
        // the parser desugars into one) on the grounds that it "needs instance
        // search to find the record value".  Both halves of that reason are
        // now false.  Upstream's `checkSectionApplication'` equation for
        // `A.RecordModuleInstance` (`Rules/Decl.hs:1119`) calls no instance
        // machinery at all: it turns the record module's *last* section entry
        // into an instance binder and copies the definitions over that
        // telescope, leaving each later **use** of a copied name to create an
        // ordinary instance metavariable — which
        // `agda_tc::instance_arguments::find_instance`, a module that did not
        // exist when this row was written, then solves.
        //
        // `agda_tc::rules::decl::check_record_module_instance` is that
        // equation, transcribed, and it is the only thing standing here now.
        // It is not a loosening in the dangerous direction: it either does
        // upstream's work, raises `[ModuleArityMismatch]` where upstream does,
        // or stops at `refuse_short_record_section` — which is the guard that
        // the last section entry really is the record value, i.e. that the
        // binder being made an instance is the right one.
        D::ModuleMacro(..) => Ok(()),
        // A pragma.  `{-# BUILTIN #-}` is checked; nothing else is.
        //
        // This used to refuse every pragma, and for `{-# BUILTIN #-}` that is
        // out of date.  `agda_tc::rules::builtin` is a port of
        // `Rules/Builtin.hs`: `scope_check_pragma` emits an `A.Pragma` for a
        // `BUILTIN` (and is documented on why it must), `check_pragma` sends
        // it to `bind_builtin` / `bind_builtin_no_def`, and those **check the
        // named term against the builtin's own type** with `checkExpr` before
        // binding it, run upstream's `verify*` hooks equation for equation,
        // and raise `NotImplemented` for any builtin not in the table.  So a
        // `BUILTIN` pragma either did upstream's work or stopped the run at
        // exit 86; there is no third outcome and nothing is left outstanding.
        //
        // That claim was measured rather than assumed, and it cost one fix to
        // make true.  With this arm loosened,
        // `~/agda/test/Fail/Issue2386MonomorphicEquality` — a `{-# BUILTIN
        // EQUALITY #-}` for a *monomorphic* `_≡_`, which `agda` 2.9.0 rejects
        // with `[InvalidBuiltin]` — reached exit 0, because
        // `rules::builtin::bind_builtin_equality` had transcribed
        // `bindBuiltinEquality`'s `REFL` half and skipped its "polymorphic
        // relation" half (`Builtin.hs:726–739`). That block is ported now and
        // the case is exit 42 again. It is the shape of hazard this arm exists
        // to police: the pragma's *check* has to be complete, not merely
        // present.
        //
        // Everything else stays refused, in three families, because in all
        // three the pragma is *dropped* and nothing records that it was:
        //
        // * `scope_check_pragma` returns no `A.Declaration` for `REWRITE`,
        //   `STATIC`, `INJECTIVE`, `INLINE`, `NOT_PROJECTION_LIKE`, `OVERLAP`
        //   or `DISPLAY`, so `check_pragma`'s refusals for those are
        //   unreachable from source. A dropped `{-# REWRITE #-}` is unsound in
        //   the accepting direction the moment a proof leans on the equation,
        //   and the audit's confluence row cannot see it either: it reads
        //   `sigRewriteRules`, which the dropped pragma never wrote.
        //
        //   **`COMPILE` and `FOREIGN` are no longer in that list.** They were,
        //   with the note "discharging it means porting (1) resolve the name
        //   and (2) `isInModule currentModule` as warnings, and leaving (3)
        //   `addPragma` out with a note; it does **not** mean deleting the
        //   arm". That is what was done:
        //
        //     1. `scope_check_pragma` now runs upstream's
        //        `unambiguousConOrDef` and emits an `A.CompilePragma` /
        //        `A.ForeignPragma`, warning `NotInScope` or
        //        `PragmaCompileWrongName` and dropping the pragma exactly
        //        where upstream does. Both are benign, so `agda` exits 0 and
        //        so does this; both are promoted by name under `-Werror`, so a
        //        `-Werror` run rejects what `agda` rejects.
        //     2. `agda_tc::rules::decl::check_pragma` runs `isInModule
        //        currentModule` on the canonical name. Upstream's `else` is
        //        `uselessPragma`, a benign warning; `agda-tc` has no warning
        //        channel that reaches the driver, so that arm **refuses**
        //        (exit 86) rather than exiting 0 in silence. Over-rejection,
        //        which is the direction this build is allowed to be wrong in.
        //     3. `addPragma` / `addForeignCode` are left out: their only
        //        readers are `getUniqueCompilerPragma` and `getForeignCode`,
        //        both backend-only, and this build has no backend. A recorded
        //        pragma would be a field with no reader.
        //
        //   Measured against `agda` 2.9.0 before any of it was written, since
        //   that settles the design: with no backend loaded, `COMPILE JS`,
        //   `COMPILE GHC`, `COMPILE NoSuchBackend` and `FOREIGN NoSuchBackend`
        //   all exit 0 in silence. An unknown *backend* is neither an error
        //   nor a warning; only an unresolvable *name* warns, and still exits
        //   0. So this is not a loosening that could turn a rejection into an
        //   acceptance in the first place — `addPragma` has no validation at
        //   all — and what it buys is the prelude plus `Agda.Builtin.Bool`,
        //   `.Char`, `.Nat`, `.List`, `.String` and `.Unit`, which between
        //   them are upstream of every real Agda file.
        //
        //   **That last sentence stopped being true when the import cone
        //   landed, and the correction is the whole reason to read this
        //   paragraph.** Re-measured 2026-09-16, on the tip that has
        //   `check_cone_keeping_state` and `PrimitiveData::covered`, with this
        //   arm loosened to `CompilePragma(..) => Ok(())` and nothing else
        //   changed:
        //
        //     * `~/agda/test/Succeed` exit-0 goes **310 → 345**, gaining 35 and
        //       losing none. `Agda/Builtin/{Bool,Unit,Nat,List,IO}.agda` each
        //       carry a `{-# COMPILE JS #-}` or `{-# COMPILE GHC #-}`, so this
        //       arm refuses them, and `verdict_in_cone` revokes the certificate
        //       of *every module that transitively imports one* — which is
        //       essentially every corpus file. It is the largest single blocker
        //       on the `Succeed` corpus.
        //     * `~/agda/test/Fail` exit-0 goes **1 → 5**. That is four wrong
        //       accepts, and they are why the arm must stay shut:
        //       `Issue2580` (`[UnequalTerms]`, implicit absurd match),
        //       `Issue4631AsPatternShadowsConstructor` (`Bool !=< Set`),
        //       `LiteralTooBig` (`[LiteralTooBig]`) and
        //       `Issue1296` (`[SolvedButOpenHoles]`). Each imports
        //       `Agda.Builtin.Bool` or `Agda.Builtin.Nat` and is **today
        //       rejected for nothing but the `COMPILE` pragma in that import**
        //       — verified by hand: with the prim library on the include path
        //       `Issue2580`'s only complaint is this arm, one import away.
        //
        //   So the four are real holes in this build, masked by a guard that
        //   was never aimed at them. Opening the arm means closing them first;
        //   the order is not negotiable, because a wrong accept is the one
        //   unacceptable outcome.
        //
        //   **All four are closed, and the arm is open.** Each was a distinct
        //   pre-existing defect, and each reproduces on the unmodified
        //   baseline binary in a file that mentions no builtin at all:
        //
        //     * `Issue4631…` — `concrete_to_abstract`'s `C.AsP` arm bound the
        //       `@`-variable unconditionally, i.e. the pre-#4631 behaviour.
        //       Now `unambiguousConOrDef`'d, warning
        //       `AsPatternShadowsConstructorOrPatternSynonym` and dropping the
        //       binding, so the right-hand side is the *constructor*.
        //     * `Issue2580` — two bugs at once. `conversion::atom::both_absurd`
        //       had dropped upstream's `isAbsurdLambdaName` guard, so every
        //       user-written absurd match was "an absurd lambda" and two
        //       applications of one compared equal without their spines being
        //       looked at; and `positivity`'s `add_clause_arg_matches` saw no
        //       match in an absurd clause (this port's `rules::lhs` leaves a
        //       `VarP` where upstream splits), so the argument read `Unused`,
        //       hence `Nonvariant`, hence skipped by `compare_elims`. A/B
        //       tested: fixing either alone still accepts the repro.
        //     * `LiteralTooBig` — `expandLitPattern`'s `n > 20` and `n < 0`
        //       guards had nowhere to fire, because `rules::lhs` splits on the
        //       literal instead of expanding it. Ported in `split_arg`'s
        //       `LitP` arm.
        //     * `Issue1296` — an imported module with an interaction point is
        //       `[SolvedButOpenHoles]` upstream (`tcWarningsToError`), and
        //       nothing here asked. `imports::load` now refuses one.
        //
        //   Measured after all four, on the same tip: `Succeed` exit-0
        //   **323 → 363** and `Fail` exit-0 **2 → 2**, i.e. the 40 cases are
        //   collected and no wrong accept is.
        //
        // * `definitions::nice_pragma` drops `{-# POLARITY #-}` outright
        //   (`P::PolarityPragma(..) => Ok(Vec::new())`).
        // * the *attached* pragmas — `TERMINATING`, `NON_TERMINATING`,
        //   `NO_TERMINATION_CHECK`, `CATCHALL`, `NO_POSITIVITY_CHECK`,
        //   `NO_COVERAGE_CHECK`, `NO_UNIVERSE_CHECK`, `ETA`/`ETA_EQUALITY` —
        //   are consumed by the nicifier and folded into the following
        //   declaration. Each of them *switches off* one of the six post-passes
        //   the certificate is about, so certifying a module that carries one
        //   would be certifying the pass that the pragma just cancelled.
        //   **All are now open**, each
        //   with a per-definition footprint that turns its ledger row into
        //   `Cancelled` (or, for `CATCHALL` and `ETA_EQUALITY`, with the
        //   argument that it cancels no row); see the arms below and
        //   `scripts/opt-out-oracle.sh`.
        // * an `{-# OPTIONS #-}` inside the module body is `uselessPragma`
        //   upstream — a warning naming the pragma. (`m.pragmas`, the pragmas
        //   *before* the header, are the ones `crate::pragma` acts on, and
        //   `certifiable` checks those above.) **Now open**: the scope checker
        //   emits `A.OptionsPragma` and `rules::decl::check_pragma` raises that
        //   warning.
        // * `{-# IMPOSSIBLE #-}` is an internal error upstream and silence
        //   here.
        D::Pragma(p) => match &**p {
            agda_syntax::concrete::Pragma::BuiltinPragma(..)
            | agda_syntax::concrete::Pragma::CompilePragma(..)
            | agda_syntax::concrete::Pragma::ForeignPragma(..) => Ok(()),
            // `{-# NO_POSITIVITY_CHECK #-}`, and only it of the attached
            // pragmas.
            //
            // The nicifier folds this one into the following `data`/`record`
            // and `check_positivity` honours it per definition, so the
            // typechecker already does the right thing; the certificate was the
            // only thing missing, and `Discharge::Cancelled` is now that
            // missing thing. The positivity row reports
            // `positivity_checked == false` as **cancelled by pragma** rather
            // than as `Ran`, so certifying such a module no longer claims a
            // check that did not happen.
            //
            // Measured 2026-09-26: `agda` exits **0** on
            // `{-# NO_POSITIVITY_CHECK #-}` over a genuinely non-positive
            // datatype, exits **42** on the same file under `--safe`
            // (`SafeFlagNoPositivityCheck`), and exits **42** without the
            // pragma.  ragda already matched the second and third; this arm is
            // the first.
            //
            // The other attached pragmas stay refused, and the reason is the
            // same one that used to apply here: each cancels a pass whose
            // ledger row cannot yet say so.  `NO_TERMINATION_CHECK` and
            // `TERMINATING` want a `Cancelled` on the termination row,
            // `NO_COVERAGE_CHECK` one on coverage, and neither has the
            // per-definition footprint `positivity_checked` provides.  Opening
            // them without that is the `terminates: Some(true)` shape again.
            agda_syntax::concrete::Pragma::NoPositivityCheckPragma(..) => Ok(()),
            // `{-# TERMINATING #-}` and `{-# NON_TERMINATING #-}`: the same
            // construction for the termination row.  The nicifier folds them
            // into the mutual block's `TerminationCheck`, `term_mutual`'s two
            // skip arms honour them exactly as `termMutual` does
            // (`TermCheck.hs:180-188`), and those arms now also stamp
            // `FunctionFlags::TERMINATION_CANCELLED`, so the termination row
            // reports **cancelled by pragma** rather than `Ran`.  Under
            // `--safe` both are `SafeFlagTerminating`/`SafeFlagNonTerminating`
            // from the nicifier, which this build raises.
            //
            // `NO_TERMINATION_CHECK` is `NON_TERMINATING` plus a warning:
            // `nicePragma` (`Definitions.hs:572-575`) raises
            // `PragmaNoTerminationCheck` and recurses on
            // `TerminationCheckPragma r NonTerminating`, and
            // `concrete::definitions::nice_pragma` does exactly that.  The
            // warning is a nicifier warning, so `crate::warnings` prints it
            // and promotes it under `--safe` (`unsafeDeclarationWarning`,
            // `Fail/Issue586`), and the declaration after it reaches
            // `term_mutual`'s `NON_TERMINATING` arm — cancelled on the
            // ledger, and *not* unfolded by the reducer
            // (`scripts/opt-out-oracle.sh`'s `RejNoTermCheckNoReduce`).
            //
            // `{-# MEASURE x #-}` (`TerminationMeasure`) cancels nothing:
            // the nicifier attaches it (`canHaveTerminationMeasure`) and
            // `termMutual`'s `elem`/`==` tests both miss it, so the block
            // takes the third arm and is checked as if it had no pragma
            // (`TermCheck.hs:180-188`; upstream reads the measure nowhere
            // else).  `term_check::TerminationCheckMode::Check` is that arm
            // here (`RejMeasureLoop`).
            agda_syntax::concrete::Pragma::TerminationCheckPragma(..) => Ok(()),
            // `{-# ETA_EQUALITY #-}`: `withEtaEqualityPragma
            // YesForceRecordEta` on the following record
            // (`Definitions.hs:620`), which `rules::record::record_eta` reads
            // as upstream's `haveEta` table does (`Rules/Record.hs:200-204`),
            // including `EtaPragmaVsNoEtaEquality`.  It cancels no post-pass:
            // it *switches eta on*, which is felt in conversion (more
            // equations hold) and in `unguardedRecord`, whose `EtaFromPragma`
            // arm (`Records.hs:524`) is the one place the pragma suppresses a
            // check — ported as `TCState::eta_from_pragma`.  Not unsafe:
            // `unsafePragma`'s `EtaEqualityPragma{} -> empty`.
            agda_syntax::concrete::Pragma::EtaEqualityPragma(..) => Ok(()),
            // `{-# NO_UNIVERSE_CHECK #-}`: `withUniverseCheckPragma
            // NoUniverseCheck` on the following data or record type
            // (`Definitions.hs:613`), sig and def alike.  `rules::data`
            // honours it at upstream's two sites (`fitsIn`'s `fitSort`,
            // `Rules/Data.hs:1813`, and `checkIndexSorts`, `:178`), and
            // `check_data_def`/`check_rec_def` record it in
            // `DatatypeData::universe_check_off`, which the audit's universe row
            // reports as cancelled.  `SafeFlagNoUniverseCheck` under `--safe`
            // is the nicifier's.
            agda_syntax::concrete::Pragma::NoUniverseCheckPragma(..) => Ok(()),
            // `{-# CATCHALL #-}`: `withCatchallPragma (YesCatchall r)` on the
            // following clause (`Definitions.hs:598`), else
            // `InvalidCatchallPragma`.  Its one reader in the checker is
            // `coverageCheck`'s exact-split report (`Coverage.hs:237-246`):
            // a catch-all clause is exempt from `CoverageNoExactSplit`, and an
            // exact one gets `UselessPragma "Superfluous CATCHALL pragma"`.
            // Both are benign warnings, and both are ported in
            // `compiled_clause::warn_exact_split`.  It cancels no post-pass:
            // coverage still runs in full (a missing case is still
            // `CoverageIssue`), so no ledger row can lie.
            agda_syntax::concrete::Pragma::CatchallPragma(..) => Ok(()),
            // `{-# NON_COVERING #-}` (`NO_COVERAGE_CHECK`): the nicifier
            // folds it into the following function's mutual info
            // (`Definitions.hs:593`), `rules::decl::check_mutual` sets
            // `eCoverageCheck` from it (`Rules/Decl.hs:881`), and
            // `compiled_clause::coverage_verdict` then keeps a partial
            // definition without raising `CoverageIssue` (`Coverage.hs:
            // 207-212`).  The coverage row reports such a definition as
            // **cancelled by pragma** (`TCState::partial_defs`), not `Ran`.
            // `SafeFlagNoCoverageCheck` under `--safe` is the nicifier's;
            // in front of anything but a function it is
            // `InvalidCoverageCheckPragma` and covers nothing.
            // `scripts/opt-out-oracle.sh`'s `*NonCov*` rows.
            agda_syntax::concrete::Pragma::NoCoverageCheckPragma(..) => Ok(()),
            // `{-# OPTIONS … #-}` in a module body.  `A.OptionsPragma` reaches
            // `rules::decl::check_pragma`, which raises upstream's
            // `UselessPragma` warning (`Rules/Decl.hs:849`) and applies
            // nothing; the file-head pragmas (`m.pragmas`) are the only ones
            // `crate::pragma` reads.
            agda_syntax::concrete::Pragma::OptionsPragma(..) => Ok(()),
            // `{-# INLINE f #-}` / `NOINLINE`. Unlike the attached pragmas above it
            // cancels no post-pass: termination and coverage still run, on the
            // inlined shape, exactly as upstream's do. So there is no ledger row
            // it could make lie, and certifying a module carrying one is sound.
            // `checkPragma`'s arm is `rules::decl`'s `InlinePragma`.
            agda_syntax::concrete::Pragma::InlinePragma(..) => Ok(()),
            // `{-# INJECTIVE f #-}`.  `scope_check_pragma` ports
            // `unambiguousDef` (its failures are benign warnings) and
            // `rules::decl::check_pragma` its `markInjective`, which only the
            // unifier's `injectivePragmaStrategy` reads.  It cancels no
            // post-pass.
            agda_syntax::concrete::Pragma::InjectivePragma(..) => Ok(()),
            // `{-# STATIC f #-}`, `{-# INJECTIVE_FOR_INFERENCE f #-}` and
            // `{-# NOT_PROJECTION_LIKE f #-}`: `scope_check_pragma` ports
            // `unambiguousDef` / `scopeCheckDef` (benign warnings), and
            // `rules::decl::check_pragma` writes `funStatic` (read only by the
            // treeless compiler), `funFirstOrder` (read only under
            // `--no-require-unique-meta-solutions`, which the option table
            // refuses) and `funProjection = Left NeverProjection` (read by
            // `makeProjection`).  None cancels a post-pass.
            agda_syntax::concrete::Pragma::StaticPragma(..)
            | agda_syntax::concrete::Pragma::InjectiveForInferencePragma(..)
            | agda_syntax::concrete::Pragma::NotProjectionLikePragma(..) => Ok(()),
            // `{-# REWRITE q₁ … #-}`.  No longer dropped: `scope_check_pragma`
            // ports `ConcreteToAbstract.hs:3090` (a `UselessPragma` with
            // `--rewriting` off, `EmptyRewritePragma`, `NotARewriteRule`, all
            // benign), and the resulting `A.RewritePragma` reaches
            // `rules::decl::check_pragma`, which refuses (exit 86) every one
            // that still names a rule.  So no rule can enter
            // `sigRewriteRules` unchecked, and the confluence row's `Vacuous`
            // stays true.
            agda_syntax::concrete::Pragma::RewritePragma(..) => Ok(()),
            // `{-# DISPLAY f ps = e #-}`.  It cancels no post-pass and adds
            // nothing the checker reads: `checkDisplayPragma` only installs a
            // display form, which `reify` alone consumes, and reports every
            // problem as the benign `InvalidDisplayForm` warning.  What can
            // reject is the scope check of its two sides, and
            // `concrete_to_abstract::scope_check_display_pragma` runs that
            // (refusing what it does not port).  `Agda.Builtin.FromNat`,
            // `FromNeg` and `FromString` each carry one, so this arm gated
            // every literal-overloading import.
            agda_syntax::concrete::Pragma::DisplayPragma(..) => Ok(()),
            // `{-# WARNING_ON_USAGE x "…" #-}` / `{-# WARNING_ON_IMPORT "…" #-}`.
            // Upstream's whole effect is a `UserWarning` raised later — at each
            // use of `x`, or in each importer — and `UserWarning_` is not in
            // `errorWarnings`, so it is fatal only under `-Werror`, which this
            // build never honours (`crate::options`' `warning` row,
            // `crate::pragma::read`'s `-W` decision).  The one part that can
            // *fail*, `WARNING_ON_USAGE`'s `resolveName` (`[AmbiguousName]`),
            // is ported in `concrete_to_abstract::scope_check_pragma`.  So
            // what is not done here changes what `agda` prints, never whether
            // it exits 0.  `Agda.Builtin.Float` carries fourteen of these and
            // is imported by most of the corpus.
            agda_syntax::concrete::Pragma::WarningOnUsage(..)
            | agda_syntax::concrete::Pragma::WarningOnImport(..) => Ok(()),
            // `{-# POLARITY F occs #-}`.  Upstream (`Rules/Decl.hs:673-721`)
            // it becomes the postulate's `defArgOccurrences` and, through
            // `polFromOcc`, its `defPolarity`.  The scope checker attaches it
            // to the `A.Axiom` (`getConcretePolarity`) and
            // `rules::decl::check_axiom_` installs it, so the pragma
            // declaration itself has nothing left to do here.
            //
            // Its ways to *fail* are all ported ahead of here:
            // `MultiplePolarityPragmas` in the nicifier's
            // `fixitiesAndPolarities`, `SafeFlagPolarity` in `unsafe_pragma`;
            // the rest — `TooManyPolarities`, `PolarityPragmasButNotPostulates`,
            // an empty or unknown-name pragma — are benign warnings.
            // `ExplicitPolarityVsPragma` and `DatatypeIndexPolarity` need
            // `--polarity`, which this build does not honour.
            // `scripts/pragma-kinds-oracle.sh` pins the defaults.
            agda_syntax::concrete::Pragma::PolarityPragma(..) => Ok(()),
            // `{-# OVERLAPPABLE / OVERLAPPING / OVERLAPS / INCOHERENT x #-}`.
            // No longer dropped: `scope_check_pragma` turns it into
            // `A.OverlapPragma` (`ConcreteToAbstract.hs:3141`) and
            // `rules::decl::check_pragma` sets the instance's overlap mode or
            // raises `DuplicateOverlapPragma` (`Rules/Decl.hs:852`), which
            // `instance_arguments::candidate` reads and
            // `resolve_instance_overlap` acts on.  It cancels no post-pass, so
            // there is no ledger row it could make lie.  Its benign
            // `UselessPragma` cases go through the warning channel.
            agda_syntax::concrete::Pragma::OverlapPragma(..) => Ok(()),
            _ => no("a pragma other than BUILTIN, COMPILE or FOREIGN (the scope \
                     checker and the nicifier drop it, so nothing acts on it \
                     and nothing reports that nothing did)"),
        },
        // `syntax f x = …`.  The sibling of `D::Infix` above, and it goes the
        // same way for the same reason.
        //
        // A `syntax` declaration produces **no nice declaration** at all:
        // `concrete::definitions`' `D::Syntax(_) => Ok(Vec::new())` is
        // upstream's `niceDeclarations`, which likewise emits nothing for it.
        // So nothing of it reaches the scope checker, nothing reaches
        // `agda_tc`, there is no signature entry and there is no post-pass
        // obligation for `crate::typecheck::audit` to be unable to see.  Its
        // whole effect is on *parsing*: `concrete::fixity`'s
        // `fixities_and_polarities` folds it into the same `Fixities` map an
        // `infix` goes into (`Fixity_::new(Fixity::NONE, s.notation, …)`) and
        // the mixfix parser reads it from there.  If that were a certification
        // hazard, `D::Infix` would be one too.
        //
        // Everything a `syntax` declaration can get *wrong* is raised by that
        // machinery and is exit 42 today: `notation::mk_notation`'s errors,
        // `plus_fixities`' `MultipleFixityDecls` (`Fail/MultipleNotations`),
        // `UnknownNamesInFixityDecl` (`Fail/Issue1204`,
        // `Fail/UnknownNameInFixityDecl`) and the operator parser's
        // `ParseError` / `NoParseForApplication` / `AmbiguousParseForApplication`
        // (`Fail/SyntaxForOperators`, `Fail/NotationDoesNotUseAllBinders`,
        // `Fail/Issue308b`, `Fail/Issue309a`, `Fail/Issue394-1` … `-4`,
        // `Fail/Issue1129`, the fifteen `Fail/Issue1436-*`, …).
        //
        // Measured rather than argued, because that is what the other arms of
        // this match are held to: of the **46** `~/agda/test/Fail` cases that
        // contain a `syntax` declaration, 39 exit 42 and the other 7 exit 86
        // for an unrelated reason (an `abstract` block, idiom brackets, a
        // `quote` pattern, a tactic attribute, `--rewriting`, an unblocked
        // constraint).  **Not one of them is refused by this arm**, and this
        // arm can only change a file whose reported refusal it is — so
        // loosening it cannot move a `Fail` case.
        //
        // What is *not* claimed: that the notation this build installs parses
        // to the same term upstream's does.  A wrong notation is a
        // "checked a different program" hazard rather than an undischarged
        // obligation, it is the hazard `D::Infix` already carries, and the
        // only handle on it is the corpus — where the eight `Succeed` files
        // this frees all check here and are all accepted by real `agda` 2.9.0.
        D::Syntax(_) => Ok(()),
        // `pattern p xs = q`.  The scope checker stores the expanded
        // definition (`ConcreteToAbstract.hs:2239-2240`) and the type checker
        // expands every use at upstream's sites: `checkClauseLHS`
        // (`Rules/Def.hs:701`), `stripWithClausePatterns` (`With.hs:372`),
        // the let-pattern arm (`Rules/Term.hs:2018`) and `checkApplication`
        // (`Rules/Application.hs:161`).  A use the type checker meets
        // unexpanded anywhere else is still a `NotImplemented` (`rules::lhs`'s
        // and `rules::with`'s `PatternSynP` arms), so opening this arm cannot
        // let a synonym be silently mis-read.
        D::PatternSyn(..) => Ok(()),
        // `macro`: the definitions inside are ordinary functions, checked by
        // `checkFunDef` with `checkMacroType` on top (`agda_tc::rules::def`),
        // and every *use* is desugared to `unquote` and run by
        // `agda_tc::reflection`, whose primitives go through the ordinary
        // checker.  Nothing a macro block adds cancels a post-pass, so the
        // body is held to the same per-declaration test as any other block.
        D::Macro(_, ds) => each_at(ds),
        // `variable x : A`.
        //
        // `agda_tc::rules::decl::check_generalize` is a transcription of
        // `Rules/Decl.hs`'s `checkGeneralize`, and `agda_tc::generalize` is
        // `TypeChecking/Generalize.hs`'s `generalizeType`.  A `variable`
        // reaches the signature as a real `Defn::GeneralizableVar`, which the
        // positivity and termination passes treat exactly as upstream does
        // (`DefPlan::Nothing`, and skipped by `TermCheck`) — an axiom with no
        // clauses has no call graph and no occurrences.
        //
        // What the generalisation *machinery* adds to the signature is the
        // `GeneralizeTel` record, its constructor and its field projections.
        // Those are marked exactly as upstream marks them — `recTerminates =
        // Just True`, `recMutual = Just []`, `_funTerminates = Just True`,
        // `_funMutual = Just []` — so no post-pass has an obligation left open
        // on them, which is the property this gate is about.
        //
        // Still refused elsewhere, not here: a generalisable variable in a
        // *module* telescope or a `data`/`record` signature
        // (`generalizeTelescope`, unported), a generalisation that would need
        // `pruneUnsolvedMetas`, and one with a pending constraint.  All three
        // are `NotImplemented` in `agda_tc::generalize`, i.e. exit 86 with a
        // named reason, which is what this arm would otherwise be duplicating.
        //
        // `each` rather than `Ok(())`: a `variable` block's body is a list of
        // `D::TypeSig`, so the `plain` test above applies to it unchanged.  It
        // has to: `~/agda/test/Fail/Issue4927-6` is nothing but
        //
        //     variable
        //       @♭ A : Set
        //
        // and `agda` 2.9.0 rejects it with `[AttributeKindNotEnabled]` because
        // `--cohesion` is off.  This build does not report that, so without
        // `each` the file reached **exit 0** the moment this arm was loosened —
        // measured, not argued.
        D::Generalize(_, ds) => {
            // `NiceGeneralize … tac …` keeps a `variable`'s tactic
            // (`Definitions.hs:339`), and generalisation's use of it is not
            // ported, so here — unlike an ordinary signature, whose tactic
            // the nicifier drops — it still refuses.
            if ds.iter().any(|d| matches!(d, D::TypeSig(t) if t.tactic.0.is_some())) {
                return no("a tactic attribute on a generalizable variable");
            }
            each_at(ds)
        }
        // `primitive` blocks are certifiable since `Rules/Decl.hs`'s
        // `checkPrimitive` landed, and the reason is that every way for one to
        // be *not* fully handled already refuses somewhere else:
        //
        //  * a name that is not a `PrimitiveId` at all, or is one of the ten
        //    `builtinPrimitives` that must be spelled with a `BUILTIN` pragma:
        //    `NoSuchPrimitiveFunction`, exit 42, which is upstream's answer.
        //  * a `PrimitiveId` upstream has and `crate::primitive`'s table does
        //    not: `unimplemented`, exit 86, at the declaration.
        //  * a `PrimitiveId` this port declares but does not *compute*
        //    (`primTransp`, `primHComp`, `primComp`, the Glue family):
        //    `unimplemented`, exit 86, from `reduce.rs` the moment a reduction
        //    needs it.
        //
        // So there is no path on which a `primitive` block is accepted with
        // its meaning unimplemented — which is the only thing this gate is
        // for.  The per-signature checks below still apply: a primitive with
        // a modality or a tactic attribute is refused like any other type
        // signature, and `checkPrimitive` itself rejects a non-default
        // `ArgInfo` with `WrongArgInfoForPrimitive`.
        D::Primitive(_, ds) => each_at(ds),
        // `unquoteDecl` / `unquoteDef`: run by `agda_tc::reflection::decls`,
        // whose `defineFun` is `checkFunDef` on the reflected clauses — so
        // coverage runs as for a written definition — inside the mutual block
        // the scope checker wraps it in, so termination and positivity run
        // too.  The audit reads the same evidence off the signature as for
        // source definitions.  `unquoteDecl data`: `declareData` is `checkSig`
        // (a signature only), and `defineData` refuses in the type checker
        // where it would define the type, so nothing is accepted unchecked.
        D::UnquoteDecl(..) | D::UnquoteDef(..) | D::UnquoteData(..) => Ok(()),
        // `opaque` / `unfolding`: ported.  The scope checker builds each block
        // (`ConcreteToAbstract.hs:2267`) and hands it over in its
        // `A.UnfoldingDecl`; `agda_tc::opacity::register_opaque_blocks`
        // saturates the table (`saturateOpaqueBlocks`) before the module is
        // checked; `check_maybe_abstractly` enters a definition's block, and
        // `isAccessibleDef`'s `clarify` hides an opaque function everywhere
        // its name is not in the current block's unfolding set.
        // `scripts/opaque-oracle.sh` is the differential evidence.
        D::Opaque(_, ds) => each_at(ds),
        // An `unfolding` clause outside an `opaque` block is the nicifier's
        // `UnfoldingOutsideOpaque` error; inside one it has been folded into
        // the block.  Nothing to certify either way.
        D::Unfolding(..) => Ok(()),
    }
}

//! Command-line option types, the full `agda` option table, and the argv
//! parser.
//!
//! The Agda-facing option *types* belong to `Agda.Interaction.Options`, which
//! this port places at `agda_driver::interaction::options`.  That module is
//! written (≈6.3k lines: `getopt.rs`, `types.rs`, `base/flags.rs`, …) but
//! `agda-syntax`, which `agda-driver` depends on, does not compile yet, so
//! `agda-driver` cannot be linked.  Until it can, the [`compat`] submodule
//! below supplies the subset `ragda` actually reads, with the field names that
//! PORTING.md's naming rules predict (`optInputFile` of `CommandLineOptions`
//! becomes `input_file`, and so on).  Build with `--features driver-options`
//! to switch over; nothing outside this file needs to change.
//!
//! # The table
//!
//! [`SPECS`] plus [`PRAGMA_PAIRS`] plus [`DEAD`] is `standardOptions ++
//! deadStandardOptions ++ backend options`, i.e. every option name `agda`
//! 2.9.0 accepts.  It was not transcribed by eye: the name set is
//! `agda --print-options` (172 long names) plus the backend sections of
//! `agda --help` (26 more), and each one's `NoArg`/`ReqArg`/`OptArg` kind and
//! argument placeholder were recovered by *probing the reference binary*
//! (`agda --flag` reports `requires an argument DIR`; `agda --flag=` reports
//! `doesn't allow an argument`).  `crates/agda-driver`'s ported
//! `base/flags.rs` was used to cross-check.  See [`tests`] for the
//! consistency checks that keep the table honest.
//!
//! # Accepting is not honouring
//!
//! `ragda`'s pipeline stops well short of type checking, so most of these
//! flags cannot be obeyed.  The table therefore records, per option, *what
//! accepting it costs* ([`Effect`]):
//!
//! * [`Effect::Honoured`] — the flag does what the real one does.
//! * [`Effect::Vacuous`] — accepting and ignoring it is *exactly* faithful,
//!   because the thing it switches does not exist in this binary at all
//!   (`--ignore-interfaces` when no interface is ever read or written), or
//!   because the flag asks for the value that is already in force.  The
//!   second reason covers a large fraction of the pragma pairs and is worked
//!   out in [`PRAGMA_DEFAULT_ON`] and [`PRINTING_PRAGMAS`]; the rule that
//!   decides which reason applies to which half of a `--x`/`--no-x` pair is
//!   [`pragma_effect`].  Note that `Vacuous` is *not* a licence to be
//!   lenient: nothing in `unsafePragmaOptions` is ever resolved to it, and
//!   `no_unsafe_pragma_option_is_excused` in this module's tests is what
//!   keeps that true.
//! * [`Effect::Unhonoured`] — parsed, recorded, **not** obeyed.  Each one
//!   carries the earliest [`Stage`] at which it could change what we print.
//!   If the pipeline is asked to deliver that stage or a later one, it reports
//!   `unimplemented` (exit 86) and names the flag, rather than quietly
//!   producing an answer computed under the wrong options.
//! * [`Effect::Removed`] / [`Effect::Renamed`] — Agda's own dead options,
//!   with Agda's own messages.
//!
//! The stage attribution is what makes `--dump-tokens` usable on the real test
//! suite.  It is safe to be coarse *later* in the pipeline and must be exact
//! *early*, so the rule is: an option is attributed to `Lex` or earlier only
//! if it genuinely reaches that far.  Exactly one does — `-W`/`--warning`,
//! because the lexer emits parse warnings and `-Werror` would turn them into
//! errors.  Nothing in `ParseFlags` (which has one field, `keep_comments`) is
//! set by any flag, so no other option can alter a token stream; the earliest
//! any *pragma* option bites is scope checking.
//!
//! # The parser
//!
//! Agda uses its own `Agda.Utils.GetOpt`, so what is ported here is that
//! module's behaviour rather than Agda code.  The behaviours that matter, all
//! checked against `agda` 2.9.0:
//!
//! * long options take their argument attached (`--include-path=DIR`) or
//!   separate (`--include-path DIR`);
//! * short options take theirs attached (`-iDIR`) or separate (`-i DIR`), and
//!   argument-less short options cluster (`-VI`);
//! * `--help[=TOPIC]`, `-?[TOPIC]`, `-j[N]`, `--colour[=…]` and friends take
//!   an *optional* argument, which must therefore be attached;
//! * long option names are matched **exactly** — there is no unique-prefix
//!   abbreviation (`agda --no-lib` is an *unrecognized option*, not
//!   `--no-libraries`);
//! * a bare `--` ends option processing;
//! * `+RTS … -RTS` groups are dropped and `--RTS` ends the dropping
//!   (`stripRTS`).  GHC's runtime removes these before Agda's `main` sees
//!   them; `ragda` is not a GHC program, so it has to do it itself, and it
//!   must, because 8 cases in `agda/test` pass `+RTS -M10M -A1M -RTS`;
//! * unrecognised options and argument errors are *collected* and reported
//!   together, with `did you mean` suggestions drawn from the whole table by
//!   restricted Damerau-Levenshtein distance ≤ 3;
//! * an error raised by a flag's own action (a second input file, a removed
//!   option) aborts at the first one and is reported alone, because upstream
//!   applies the flags in a `foldl (>>=)` only after `getOpt'` has succeeded.

use std::path::PathBuf;

use crate::pipeline::Stage;

/* -------------------------------------------------------------------------- */
/* Option types                                                               */
/* -------------------------------------------------------------------------- */

// `PragmaOptions` and `Verbosity` are part of this module's surface even
// though `main` currently reaches them only through `CommandLineOptions`.
#[allow(unused_imports)]
#[cfg(feature = "driver-options")]
pub use agda_driver::interaction::options::{
    CommandLineOptions, Help, HelpTopic, PragmaOptions, PrintAgdaVersion, Verbosity,
};

#[allow(unused_imports)]
#[cfg(not(feature = "driver-options"))]
pub use compat::{CommandLineOptions, Help, HelpTopic, PragmaOptions, PrintAgdaVersion, Verbosity};

/// Temporary stand-in for `agda_driver::interaction::options`.
///
/// **Delete this module when that one lands.**  It holds only the fields the
/// driver reads, spelled as the real ones will be, so that switching over is a
/// matter of flipping the `driver-options` feature.
#[cfg(not(feature = "driver-options"))]
pub mod compat {
    use std::path::PathBuf;

    /// `PrintAgdaVersion`.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum PrintAgdaVersion {
        PrintAgdaVersion,
        PrintAgdaNumericVersion,
    }

    /// `HelpTopic`.  Agda has `warning`, `error` and `emacs-mode`; we have
    /// none of those subsystems yet, so the list is empty and every topic is
    /// rejected with Agda's wording.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum HelpTopic {}

    impl HelpTopic {
        /// `string2HelpTopic`.
        pub fn from_str(_s: &str) -> Option<HelpTopic> {
            None
        }

        /// The topics offered by `--help=...`, in Agda's order.
        pub fn all_names() -> &'static [&'static str] {
            &[]
        }
    }

    /// `Help`.
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum Help {
        GeneralHelp,
        HelpFor(HelpTopic),
    }

    /// `EmacsModeCommand`.
    // The repeated prefix is Haskell's spelling, kept so the two trees diff
    // (PORTING.md, "Naming"), as in `exit_code::AgdaError`.
    #[allow(clippy::enum_variant_names)]
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum EmacsModeCommand {
        EmacsModeSetup,
        EmacsModeCompile,
        EmacsModeLocate,
    }

    impl EmacsModeCommand {
        /// The `EMACS_MODE_COMMAND`s, in `agda --help`'s order.
        pub const ALL: &'static [(&'static str, EmacsModeCommand)] = &[
            ("setup", EmacsModeCommand::EmacsModeSetup),
            ("compile", EmacsModeCommand::EmacsModeCompile),
            ("locate", EmacsModeCommand::EmacsModeLocate),
        ];
    }

    /// `DiagnosticsColours`.
    // Haskell's spelling; see the note on `EmacsModeCommand`.
    #[allow(clippy::enum_variant_names)]
    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    pub enum DiagnosticsColours {
        AlwaysColour,
        AutoColour,
        NeverColour,
    }

    /// `Verbosity`, in Haskell a `Strict.Maybe (Trie VerboseKeyItem
    /// VerboseLevel)`.  A `Vec` of key paths is enough for a driver that only
    /// has to record what `-v` was given; the trie belongs with the code that
    /// queries it.
    #[derive(Clone, Default, PartialEq, Eq, Debug)]
    pub struct Verbosity(pub Vec<(Vec<String>, u32)>);

    /// `PragmaOptions`, cut down to what the driver reads.
    #[derive(Clone, Default, PartialEq, Eq, Debug)]
    pub struct PragmaOptions {
        /// `_optVerbose`.
        pub verbose: Verbosity,
        /// `_optSafe`.  Recorded because the scope checker branches on it:
        /// `agda_syntax::scope::monad::ScopeOptions::safe_mode` is what makes
        /// the nicifier raise `SafeFlagTerminating` and friends, which
        /// `crate::warnings` then promotes to errors.  The rest of what
        /// `--safe` forbids bites at type checking and is still recorded as
        /// unhonoured; see the `safe` entry in [`super::SPECS`].
        pub safe: bool,
        /// `_optWarningMode.warnToError`: `-Werror` / `--warning=error`.
        /// Every warning, not just `errorWarnings`, is fatal under it.
        pub warn_to_error: bool,
        /// The arguments of every `-W`/`--warning` given, in the order they
        /// were given.
        ///
        /// # Deviation from the Haskell original
        ///
        /// Upstream keeps the *result*: `_optWarningMode :: WarningMode`,
        /// folded up by `warningModeUpdate` as the options are parsed.  This
        /// struct is `compat`, the stand-in that exists so that the CLI can be
        /// built without `agda-driver` (`--no-default-features`), and
        /// `WarningName` lives in `agda-driver` — so the *arguments* are kept
        /// here and the fold is done by [`crate::warnings::warning_mode`],
        /// which is behind the `warnings` feature and so may name the type.
        /// Applying `warningModeUpdate` in order to `defaultWarningMode` is
        /// upstream's own definition, so the two agree by construction.
        pub warning_words: Vec<String>,
    }

    /// `CommandLineOptions`, cut down to what the driver reads.
    #[derive(Clone, Debug)]
    pub struct CommandLineOptions {
        /// `optProgramName`.
        pub program_name: String,
        /// `optInputFile`.
        pub input_file: Option<PathBuf>,
        /// `optIncludePaths`.
        pub include_paths: Vec<PathBuf>,
        /// `optLibraries`.
        pub libraries: Vec<String>,
        /// `optOverrideLibrariesFile`.
        pub override_libraries_file: Option<PathBuf>,
        /// `optUseLibs`.  `--no-libraries` clears it.
        pub use_libs: bool,
        /// `optDefaultLibs`.  `--no-default-libraries` clears it.
        pub default_libs: bool,
        /// `optPrintVersion`.
        pub print_version: Option<PrintAgdaVersion>,
        /// `optPrintHelp`.
        pub print_help: Option<Help>,
        /// `optPrintOptions`.
        pub print_options: bool,
        /// `optPrintAgdaAppDir`.
        pub print_agda_app_dir: bool,
        /// `optPrintAgdaDataDir`.
        pub print_agda_data_dir: bool,
        /// `optSetup`.
        pub setup: bool,
        /// `optEmacsMode`.
        pub emacs_mode: Option<EmacsModeCommand>,
        /// `optBuildLibrary`.
        pub build_library: bool,
        /// `optInteractive` (`-I`, the Agda REPL).
        pub interactive: bool,
        /// `optGHCiInteraction` (`--interaction`).
        pub ghci_interaction: bool,
        /// `optJSONInteraction` (`--interaction-json`).
        pub json_interaction: bool,
        /// `optOnlyScopeChecking`.
        ///
        /// Recorded even though the flag is `Unhonoured`: `checkOpts` and
        /// `Agda.Main`'s `getInteractor` both refuse *combinations* that
        /// include it, and those refusals happen before anything is checked,
        /// so they are faithful whether or not the flag itself is obeyed.
        pub only_scope_checking: bool,
        /// `optGenerateVimFile` (`--vim`).  Recorded for the same reason.
        pub generate_vim_file: bool,
        /// `optMdOnlyAgdaBlocks`.
        pub md_only_agda_blocks: bool,
        /// `optDiagnosticsColour`.
        pub diagnostics_colour: DiagnosticsColours,
        /// `optPragmaOptions`.
        pub pragma_options: PragmaOptions,
    }

    impl Default for CommandLineOptions {
        /// `defaultOptions`.
        fn default() -> Self {
            CommandLineOptions {
                program_name: crate::PROGRAM_NAME.to_owned(),
                input_file: None,
                include_paths: Vec::new(),
                libraries: Vec::new(),
                override_libraries_file: None,
                use_libs: true,
                default_libs: true,
                print_version: None,
                print_help: None,
                print_options: false,
                print_agda_app_dir: false,
                print_agda_data_dir: false,
                setup: false,
                emacs_mode: None,
                build_library: false,
                interactive: false,
                ghci_interaction: false,
                json_interaction: false,
                only_scope_checking: false,
                generate_vim_file: false,
                md_only_agda_blocks: false,
                diagnostics_colour: DiagnosticsColours::AutoColour,
                pragma_options: PragmaOptions::default(),
            }
        }
    }
}

#[cfg(not(feature = "driver-options"))]
pub use compat::{DiagnosticsColours, EmacsModeCommand};

#[cfg(feature = "driver-options")]
pub use agda_driver::interaction::options::{DiagnosticsColours, EmacsModeCommand};

/* -------------------------------------------------------------------------- */
/* Options with no Agda counterpart                                           */
/* -------------------------------------------------------------------------- */

/// Which stage of the pipeline `--dump-...` should print, if any.
///
/// **Not an Agda flag.**  These exist so that each ported stage can be diffed
/// against the reference implementation in isolation, and so that a stage that
/// is not yet ported says so instead of silently producing nothing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dump {
    /// `--dump-literate`: the literate layers, before Agda code is extracted.
    Literate,
    /// `--dump-tokens`: the token stream with ranges.
    Tokens,
    /// `--dump-cst`: the concrete syntax tree.
    Cst,
    /// `--dump-ast`: the abstract syntax tree.
    Ast,
}

impl Dump {
    pub fn flag(self) -> &'static str {
        match self {
            Dump::Literate => "--dump-literate",
            Dump::Tokens => "--dump-tokens",
            Dump::Cst => "--dump-cst",
            Dump::Ast => "--dump-ast",
        }
    }

    /// The last pipeline stage this dump needs to have run.
    ///
    /// A flag we cannot honour only matters if it could have changed the
    /// answer at or before this stage; see the module documentation.
    pub fn stage(self) -> Stage {
        match self {
            Dump::Literate => Stage::Literate,
            Dump::Tokens => Stage::Lex,
            Dump::Cst => Stage::Parse,
            Dump::Ast => Stage::ScopeCheck,
        }
    }
}

/// A flag that was accepted but is not obeyed.  See [`Effect::Unhonoured`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unhonoured {
    /// The flag as the user wrote it, e.g. `--double-check` or `-W`.
    pub flag: String,
    /// The earliest stage whose output it could have changed.
    pub stage: Stage,
    /// One line of English, for the `unimplemented` marker.
    pub detail: &'static str,
}

/// Options this port adds.  Kept apart from [`CommandLineOptions`] so that the
/// port's own knobs never get mistaken for Agda's.
#[derive(Clone, Default, Debug)]
pub struct RagdaOptions {
    /// `--dump-...`: stop after a stage and print its output.
    pub dump: Option<Dump>,
    /// `--max-heap-mb=N`: resident-set budget in MiB.
    pub max_heap_mb: Option<u64>,
    /// `--errors-to-stderr`: send diagnostics to stderr instead of stdout.
    ///
    /// Agda prints *all* diagnostics, errors included, to stdout (verified
    /// against `agda` 2.9.0: `agda Broken.agda 2>/dev/null` still shows the
    /// error).  We match that by default so a harness can compare our stdout
    /// with Agda's byte for byte, and offer this flag for harnesses that would
    /// rather split the streams.
    pub errors_to_stderr: bool,
    /// `--conformance-capabilities`: answer the conformance harness's
    /// handshake and exit.  See `crates/conformance/src/main.rs`.
    pub conformance_capabilities: bool,
    /// Flags accepted but not obeyed, in the order they were given.
    pub unhonoured: Vec<Unhonoured>,
    /// Every **long-form** option word of the command line, verbatim and in
    /// order, normalised so that a separately-given argument is attached
    /// (`--termination-depth 3` is recorded as `--termination-depth=3`).
    ///
    /// This is the command line's half of `setPragmaOptions`.  Upstream,
    /// `optPragmaOptions` is part of `CommandLineOptions` and a file's
    /// `{-# OPTIONS #-}` is applied *on top of* it (`Imports.parseSource` →
    /// `setPragmaOptions`); here the command line is parsed by
    /// [`crate::options`]' own table, which does not build a `PragmaOptions`
    /// record, so the words are kept and replayed through `agda-driver`'s
    /// parser in [`crate::pragma::read`] instead.
    ///
    /// Not filtered to the pragma options here on purpose: this module has no
    /// opinion on which names `agda-driver`'s `pragmaOptions()` table holds,
    /// and the filtering belongs where that table is visible.  A word the
    /// driver does not recognise is dropped there, not here.
    pub option_words: Vec<String>,
    /// Words of a `{-# OPTIONS #-}` pragma that reached neither the option
    /// record nor [`RagdaOptions::unhonoured`]; see `crate::pragma`'s
    /// `FileOptions::dropped` for the three ways that happens.
    ///
    /// Read only by `crate::pipeline::certifiable`, and deliberately not by
    /// `gate`: a dropped word means this run cannot claim to have done what it
    /// was asked, not that it must stop.
    pub dropped_pragma_words: Vec<String>,
}

/// Everything a command line parses to.
#[derive(Clone, Debug)]
pub struct Invocation {
    pub agda: CommandLineOptions,
    pub ragda: RagdaOptions,
    /// Which of `builtinBackends` the command line switched on.
    pub backends: EnabledBackends,
}

/// `filter isBackendEnabled builtinBackends`, as a record.
///
/// # Deviation from the Haskell original
///
/// Upstream each backend owns a flags record (`HtmlFlags`, `GHCFlags`, ...)
/// and a `Backend'` whose `isEnabled` field projects one field out of it;
/// `Agda.Main.getInteractor` then filters `builtinBackends`, which is
/// `[ghcBackend, jsBackend, dotBackend, htmlBackend, latexBackend]` in that
/// order.  This port has no backend modules at all, so there is no flags
/// record to project from — but the *names* still have to be reported, in
/// that order, by `Cannot mix --interaction with backends (...)`.  One
/// boolean per backend is the whole of `isEnabled` for a port that will never
/// run one.
///
/// `GHCNoMain` and `QuickLaTeX` are deliberately absent: upstream's
/// `otherBackends` says they are "not included in the state", so they are
/// never in `builtinBackends` and never in this message.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct EnabledBackends {
    /// `flagGhcCompile` — `--compile`, `-c`, `--ghc`.
    pub ghc: bool,
    /// `optJSCompile` — `--js`.
    pub js: bool,
    /// `isJust . dotFlagDestination` — `--dependency-graph=FILE`.
    pub dot: bool,
    /// `htmlFlagEnabled` — `--html`.
    pub html: bool,
    /// `latexFlagGenerateLaTeX` — `--latex`.
    pub latex: bool,
}

impl EnabledBackends {
    /// The enabled backends' names, in `builtinBackends` order.
    pub fn names(self) -> Vec<&'static str> {
        let mut v = Vec::new();
        if self.ghc {
            v.push("GHC");
        }
        if self.js {
            v.push("JS");
        }
        if self.dot {
            v.push("Dot");
        }
        if self.html {
            v.push("HTML");
        }
        if self.latex {
            v.push("LaTeX");
        }
        v
    }
}

impl Invocation {
    /// The first flag we could not honour that could have changed the answer
    /// at or before `target`.
    ///
    /// This is the whole point of recording them: it lets `--dump-tokens` work
    /// under a real test-suite command line (nothing on it reaches the lexer)
    /// while still refusing to pretend that, say, `--safe` was obeyed once the
    /// pipeline goes deep enough for it to matter.
    pub fn first_unhonoured_upto(&self, target: Stage) -> Option<&Unhonoured> {
        self.ragda
            .unhonoured
            .iter()
            .filter(|u| u.stage <= target)
            .min_by_key(|u| u.stage)
    }
}

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// An option error, already formatted as the body of Agda's
/// `Error: <body>\nRun '<prog> --help' for help on command line options.`
///
/// Corresponds to Haskell's `OptionError`, which is likewise just a `String`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OptionError(pub String);

impl OptionError {
    fn message(msg: impl Into<String>) -> OptionError {
        OptionError(msg.into())
    }
}

/// `String.pluralS`: `"Option error"` becomes `"Option errors"` for more than
/// one.
fn plural_s(n: usize, word: &str) -> String {
    if n == 1 {
        word.to_owned()
    } else {
        format!("{word}s")
    }
}

/// `getOptSimple`'s error report: the unrecognised options with their
/// suggestions, then the argument errors, each block introduced by a
/// correctly pluralised caption.
///
/// Byte-for-byte against `agda --nonsense --other` and `agda --safe=1
/// --vim=2` (2.9.0), blank lines included: the individual GetOpt errors
/// already end in a newline and `unlines` adds another.
fn report(unrecognized: &[String], errs: &[String]) -> OptionError {
    let mut s = String::new();
    if !unrecognized.is_empty() {
        s.push_str(&plural_s(unrecognized.len(), "Unrecognized option"));
        s.push_str(":\n");
        for u in unrecognized {
            s.push_str(&suggest(u));
            s.push('\n');
        }
    }
    if !errs.is_empty() {
        s.push_str(&plural_s(errs.len(), "Option error"));
        s.push_str(":\n");
        for e in errs {
            s.push_str(e);
            s.push('\n');
        }
    }
    OptionError(s)
}

/// [`report`]'s unrecognised-option block, for one option.
///
/// `crate::pragma` needs it on its own: an `{-# OPTIONS #-}` pragma reports
/// the first bad option it meets rather than collecting them, because the
/// pragma's range is the diagnostic's range and there is only one of those.
#[cfg(feature = "pragma-options")]
pub fn unrecognized_message(opt: &str) -> String {
    format!("Unrecognized option:\n{}", suggest(opt))
}

/// GetOpt's rendering of a required argument that was not supplied.
fn missing_argument(opt: &str, arg_name: &str) -> String {
    format!("option `{opt}' requires an argument {arg_name}\n")
}

/// GetOpt's rendering of `--flag=value` where `--flag` takes no value.
fn unexpected_argument(opt: &str) -> String {
    format!("option `{opt}' doesn't allow an argument\n")
}

/* -------------------------------------------------------------------------- */
/* did you mean                                                               */
/* -------------------------------------------------------------------------- */

/// The restricted (optimal string alignment) Damerau-Levenshtein distance.
///
/// `restrictedDamerauLevenshteinDistance defaultEditCosts` from the
/// `edit-distance` package, which upstream's `getOptSimple` uses for its
/// suggestions.  Duplicated from the port's own
/// `agda_driver::interaction::options::edit_distance`, which cannot be linked
/// while `agda-syntax` does not compile; **delete this when
/// `driver-options` becomes the default.**
fn edit_distance(a: &str, b: &str) -> usize {
    let a: Vec<char> = a.chars().collect();
    let b: Vec<char> = b.chars().collect();
    let (n, m) = (a.len(), b.len());
    let mut d = vec![vec![0usize; m + 1]; n + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in d[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=n {
        for j in 1..=m {
            let cost = usize::from(a[i - 1] != b[j - 1]);
            let mut best = (d[i - 1][j] + 1)
                .min(d[i][j - 1] + 1)
                .min(d[i - 1][j - 1] + cost);
            if i > 1 && j > 1 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(d[i - 2][j - 2] + 1);
            }
            d[i][j] = best;
        }
    }
    d[n][m]
}

/// `suggest`: append `(did you mean X ?)` — or `(did you mean any of X Y ?)`
/// — naming the closest long options within distance 3.
fn suggest(s: &str) -> String {
    let mut close: Vec<(usize, String)> = Vec::new();
    for name in all_long_names() {
        let candidate = format!("--{name}");
        let d = edit_distance(s, &candidate);
        if d <= 3 {
            close.push((d, candidate));
        }
    }
    if close.is_empty() {
        return s.to_owned();
    }
    let best = close.iter().map(|(d, _)| *d).min().unwrap();
    // `List1.groupOn fst` keeps the table's order within a distance class.
    let alts: Vec<&str> = close
        .iter()
        .filter(|(d, _)| *d == best)
        .map(|(_, n)| n.as_str())
        .collect();
    let sugs = if alts.len() == 1 {
        alts[0].to_owned()
    } else {
        format!("any of {}", alts.join(" "))
    };
    format!("{s} (did you mean {sugs} ?)")
}

/* -------------------------------------------------------------------------- */
/* The table                                                                  */
/* -------------------------------------------------------------------------- */

/// `ArgDescr`, restricted to what the table needs: the action is looked up by
/// name in [`apply`] rather than stored as a closure, because a `const` table
/// cannot hold one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Arg {
    /// `NoArg`.
    No,
    /// `ReqArg _ NAME`.
    Req(&'static str),
    /// `OptArg _ NAME`.
    Opt(&'static str),
}

/// What accepting an option actually buys.  See the module documentation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    /// `ragda` does what `agda` does.
    Honoured,
    /// Ignoring it is faithful, because what it switches does not exist here.
    /// The string says why, and is what `-v1` prints if asked.
    Vacuous(&'static str),
    /// Parsed and recorded; the pipeline refuses to deliver `Stage` or later.
    Unhonoured(Stage, &'static str),
    /// Removed upstream.  The string is `removedOption`'s remark.
    Removed(&'static str),
    /// Renamed upstream; behaves as the named replacement.
    Renamed(&'static str),
}

/// One entry of the option table.  `long` is a slice because two entries have
/// two spellings (`--colour`/`--color`, `--compile`/`--ghc`), exactly as
/// `OptDescr`'s `[String]` does.
pub struct Spec {
    pub short: Option<char>,
    pub long: &'static [&'static str],
    pub arg: Arg,
    pub effect: Effect,
}

/// Type checking is where all but a handful of pragma options first bite.
///
/// The wording used to be "there is no type checker to obey it", which stopped
/// being true some waves ago and was actively misleading: a first-blocker
/// census of `~/agda/test/Succeed` put 263 files behind an option gate and
/// every one of them reported a type checker that does not exist.  There *is*
/// one, `TCState` carries the pragma options
/// (`agda_tc::monad::options::PragmaOptions`), and every branch in
/// `conversion::opts` and `TerminationPolicy` reads them.  What a flag in this
/// bucket has is no *implementation* of the thing it switches — so that is
/// what it now says, and the flags whose missing machinery has actually been
/// identified say which machinery, through [`PRAGMA_REFUSED_BECAUSE`].
const TC: Effect = Effect::Unhonoured(
    Stage::TypeCheck,
    "the option is accepted and recorded in TCState's PragmaOptions, but this \
     build does not implement what it switches on",
);

/// Scope checking, for the options that change what a name means rather than
/// what a term reduces to.
const SC: Effect = Effect::Unhonoured(
    Stage::ScopeCheck,
    "the option is accepted and recorded but the scope checker is not wired up yet",
);

/// `informationOptions`, `mainModeOptions`, `projectOptions`,
/// `essentialConfigurationOptions`, `literateOptions`, `diagnosticsOptions`,
/// `compilationOptions`, the non-paired pragma options, and the backends'
/// own tables.  The `--x`/`--no-x` pragma pairs are in [`PRAGMA_PAIRS`].
pub const SPECS: &[Spec] = &[
    /* --- Setup and basic information ------------------------------------- */
    Spec { short: Some('V'), long: &["version"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["numeric-version"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: Some('?'), long: &["help"], arg: Arg::Opt("HELP_TOPIC"), effect: Effect::Honoured },
    Spec {
        short: None,
        long: &["emacs-mode"],
        arg: Arg::Req("EMACS_MODE_COMMAND"),
        effect: Effect::Unhonoured(
            Stage::Interaction,
            "administering the Emacs mode needs the data directory and the interaction layer",
        ),
    },
    Spec {
        short: None,
        long: &["print-agda-dir", "print-agda-data-dir"],
        arg: Arg::No,
        effect: Effect::Unhonoured(Stage::Read, "this build has no Agda data directory"),
    },
    Spec {
        short: None,
        long: &["print-agda-app-dir"],
        arg: Arg::No,
        effect: Effect::Unhonoured(Stage::Read, "this build has no Agda application directory"),
    },
    Spec { short: None, long: &["print-options"], arg: Arg::No, effect: Effect::Honoured },
    Spec {
        short: None,
        long: &["setup"],
        arg: Arg::No,
        effect: Effect::Unhonoured(Stage::Read, "there is no Agda data directory to set up"),
    },
    /* --- Main modes of operation ----------------------------------------- */
    Spec {
        short: None,
        long: &["build-library"],
        arg: Arg::No,
        effect: Effect::Unhonoured(Stage::Read, "building a library needs the .agda-lib reader"),
    },
    Spec {
        short: Some('I'),
        long: &["interactive"],
        arg: Arg::No,
        effect: Effect::Unhonoured(Stage::Interaction, "the Agda REPL is not ported"),
    },
    // Honoured since `src/interaction.rs`: the protocol, the command grammar
    // and both response encodings are `agda_driver::interaction`'s, and
    // `Cmd_load` runs this binary's own pipeline.  What the pipeline cannot
    // decide the protocol reports as an error, never as a checked file — so
    // "honoured" here means the flag does what it says, not that every command
    // behind it is implemented.
    Spec {
        short: None,
        long: &["interaction"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    Spec {
        short: None,
        long: &["interaction-json"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    /* --- Project configuration ------------------------------------------- */
    Spec { short: Some('i'), long: &["include-path"], arg: Arg::Req("DIR"), effect: Effect::Honoured },
    Spec { short: Some('l'), long: &["library"], arg: Arg::Req("LIB"), effect: SC },
    Spec { short: None, long: &["library-file"], arg: Arg::Req("FILE"), effect: SC },
    Spec {
        short: None,
        long: &["no-libraries"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    Spec {
        short: None,
        long: &["no-default-libraries"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    /* --- Essential type checker configuration ---------------------------- */
    Spec {
        short: None,
        long: &["ignore-interfaces"],
        arg: Arg::No,
        effect: Effect::Vacuous("no interface file is ever read, so ignoring them is the default"),
    },
    Spec {
        short: None,
        long: &["no-write-interfaces"],
        arg: Arg::No,
        effect: Effect::Vacuous("no interface file is ever written"),
    },
    Spec {
        short: None,
        long: &["only-scope-checking"],
        arg: Arg::No,
        effect: SC,
    },
    Spec {
        short: None,
        long: &["interaction-exit-on-error"],
        arg: Arg::No,
        effect: Effect::Vacuous("only has an effect under --interaction, which is not ported"),
    },
    Spec { short: None, long: &["vim"], arg: Arg::No, effect: SC },
    Spec { short: Some('j'), long: &["parallel"], arg: Arg::Opt("N"), effect: TC },
    /* --- Literate Agda ---------------------------------------------------
     *
     * Honoured for real: this is the one group of flags whose stage exists.
     */
    Spec {
        short: None,
        long: &["literate-markdown-only-agda-blocks"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    Spec {
        short: None,
        long: &["no-literate-markdown-only-agda-blocks"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    /* --- Diagnostics and output ------------------------------------------ */
    // `--colour=always` would change every byte we print, so it is recorded;
    // `auto` and `never` are what we already do.  `apply` decides which.
    Spec {
        short: None,
        long: &["colour", "color"],
        arg: Arg::Opt("always|auto|never"),
        effect: Effect::Honoured,
    },
    Spec { short: None, long: &["trace-imports"], arg: Arg::Opt("IMPORT_TRACING_LEVEL"), effect: TC },
    Spec {
        short: None,
        long: &["transliterate"],
        arg: Arg::No,
        effect: Effect::Vacuous("output is always UTF-8, so nothing needs transliterating"),
    },
    /* --- Warnings --------------------------------------------------------
     *
     * `-W` used to be the only option in the whole table that stopped the run
     * at the *lexer*, on the grounds that the lexer emits parse warnings and
     * `-Werror` would change how one is reported.  It is now recorded against
     * `TypeCheck`, and the move is what makes `-Werror` mean anything at all.
     *
     * The placement is exactly as load-bearing as the old one, in the other
     * direction.  `crate::pipeline::run` runs `fatal_warnings` — the port of
     * `getAllWarnings`/`NonFatalErrors` — *before* `gate(Stage::TypeCheck)`,
     * so with the gate here:
     *
     *   * a file whose warnings this build does raise is rejected for the
     *     golden's own reason, with the golden's own
     *     `warning: -W[no]Name` header, and exits 42;
     *   * a file whose warnings it does *not* raise still meets the gate and
     *     exits 86.
     *
     * So the promotion can only ever turn an 86 into a 42, never into a 0.
     * That is what makes honouring a *partial* warning subsystem sound: every
     * warning this build has not learned to raise degrades to a refusal, and
     * "ragda exits 0 where agda rejects" — the one unacceptable outcome —
     * stays unreachable while the gate is here.  Do not promote this entry to
     * `Effect::Honoured` without first establishing that every warning in
     * `Agda.Interaction.Options.Warnings.allWarnings` has a raise site.
     */
    Spec {
        short: Some('W'),
        long: &["warning"],
        arg: Arg::Req("WARNING"),
        effect: Effect::Unhonoured(
            Stage::TypeCheck,
            "-W's warning set is read and the warnings this build does raise \
             are promoted (crate::warnings), but this build cannot raise every \
             warning Agda can, so it cannot certify that a file is free of them",
        ),
    },
    /* --- Consistency checking (non-paired) ------------------------------- */
    Spec { short: None, long: &["termination-depth"], arg: Arg::Req("N"), effect: TC },
    // `--safe` is the one option whose *scope-stage* half this build now
    // obeys: `optSafe` makes the nicifier raise `SafeFlagTerminating` and the
    // rest of `unsafeDeclarationWarning`, and `crate::warnings` promotes
    // them, so `{-# OPTIONS --safe #-}` over a `TERMINATING` pragma is
    // rejected with the golden's own `[SafeFlagTerminating]`.  What is left
    // unobeyed — no unsolved metas, no `primEraseEquality` without `--with-K`,
    // the infective/coinfective option checks — all bites at type checking,
    // so that is the stage recorded.  Demoting it from `SC` is not a
    // weakening: `SC` stopped the run *before* the scope checker could raise
    // the warning that makes `--safe` mean anything.
    Spec {
        short: None,
        long: &["safe"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    /* --- Language variant ------------------------------------------------ */
    // Not a `pragmaFlag` pair (`--with-K` is its own entry below, with its own
    // semantics), so its reason lives here rather than in
    // [`PRAGMA_REFUSED_BECAUSE`].
    //
    // **2026-09-12: `--without-K` leaves the gate.**  This was never a
    // refusal about the option being *unread*: the index unification and the
    // `fitsIn` / `checkIndexSorts` behaviour a `--without-K` file asks for are
    // unconditionally on here.  `rules::lhs::unify` reads the option
    // (`unify::KRule`) and `rules::data::WITHOUT_K` is still an always-on
    // constant; both over-reject a with-K file and neither over-accepts.  The
    // one thing that was missing was in the *termination* checker, and it has
    // landed: `termination::term_check::masks` is `setResultMask` and
    // `argumentMasksForPath` (`TermCheck.hs:514, 582, 1046`, issue #1023),
    // `TerminationPolicy::without_k` is its writer and `build_node_map` /
    // `term_def` are its readers, and `TerminationPolicy::unreadable` no
    // longer names `--without-K`.
    //
    // The remaining `withoutKOption` consumers upstream, and why none of them
    // is a wrong-accept here:
    //
    //   * `Coverage.hs:1376` (#4172) refuses an *erased* match on an indexed
    //     type without `--erased-matches`.  `coverage::split` refuses to split
    //     an erased variable **at all** ("splitting an erased variable (needs
    //     upstream's ErasedDatatype rules)"), so this port is strictly more
    //     restrictive there whatever the flag says.
    //   * `Primitive.hs:548` warns (fatally, under `--safe`) about
    //     `primEraseEquality`.  This port binds no `primEraseEquality`, so a
    //     file that uses one is refused before the warning would fire;
    //     `scripts/safe-oracle.sh` is the standing check.
    //   * `Monad/Options.hs:486` / `Signature.hs:710` compute the module's
    //     `Language` for the co-infective import check, which this port does
    //     not raise at all — permissive for files that do *not* pass a flag,
    //     which were never gated by this entry.
    //   * `Pretty/Call.hs:138` and `BasicOps.hs:1312` are printing and
    //     interaction.
    //
    // The check that settled it is `scripts/term-mask-oracle.sh`'s
    // `RejNooNoK`/`AccNooWithK` pair: the same file, the flag flipped, and
    // upstream rejects one and accepts the other.  Honouring the flag without
    // the masks would have made `RejNooNoK` — whose last line is
    // `absurd : Zero` — exit 0.
    //
    // This comment used to say the same thing about `unify::WITHOUT_K`, a
    // `const true`, and it was wrong.  Upstream gates *two* `unifyStep` arms
    // on `withoutKOption`, `Deletion` and `Injectivity`, and only `Deletion`
    // was enforced; `test/Fail/WithoutK5.agda`'s `weak-K` checked clean here.
    // The lesson worth keeping is that a constant asserting a restriction is
    // not evidence the restriction is applied everywhere it is named — an
    // option *read* is greppable from the field, an assumption is not.
    // `scripts/lhs-unify-oracle.sh`'s `RejWeakK` is the standing check.
    Spec {
        short: None,
        long: &["without-K"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
    // `withKFlag` (`Base.hs:1175`) is not a `pragmaFlag`: it writes
    // `Value False` into `_optWithoutK` through `lensCollapseDefault`, and
    // *restores* `_optErasedMatches` to its default rather than setting it.
    // From `defaultPragmaOptions` both fields already collapse to exactly
    // that, so `--with-K` alone is a no-op — the same argument as
    // [`PRAGMA_DEFAULT_ON`], reached by reading the flag rather than the
    // field's kind.
    //
    // It stops being a no-op only if something earlier turned `--without-K`
    // on or `--erased-matches` off, and every flag that can do so —
    // `--without-K`, `--cubical`, `--cubical-compatible`, `--erased-cubical`,
    // `--no-erased-matches` — is itself `Unhonoured` in this table.
    // `first_unhonoured_upto` minimises over the whole recorded list rather
    // than stopping at the first entry, so the presence of any of them still
    // refuses, whichever order they were written in and whether they came
    // from the command line or from a pragma.
    Spec {
        short: None,
        long: &["with-K"],
        arg: Arg::No,
        effect: Effect::Vacuous(
            "--with-K asks for the default (`optWithoutK` off, `optErasedMatches` \
             on); every flag that could have changed either is gated itself",
        ),
    },
    // These three stay at `SC`, and the reason is now measured rather than
    // assumed.  It is worth writing down, because the *reading* of upstream
    // says they should be `TC` and the reading is not what settled it.
    //
    // `grep -rn 'optCubical\|cubicalOption\|cubicalCompatibleOption'
    // src/full/Agda/` has no hit at all in `Syntax/Translation/` or
    // `Syntax/Scope/`: every consumer is in `TypeChecking/`, `Compiler/` or
    // `Interaction/`.  `importPrimitiveModules` (`Imports.hs:729`) loads
    // `Agda.Primitive` *and* `Agda.Primitive.Cubical` whatever `--cubical`
    // says — only `--no-load-primitives` stops it — so the option changes
    // nothing about what is in scope, and cubical adds no syntax, so it does
    // not reach the parser either.  The single option-sensitive step during
    // loading is `Imports.hs:965`, where importing `Agda.Primitive.Cubical`
    // *without* a `--cubical` variant is a `CoInfectiveImport` (an
    // `errorWarnings` member, hence fatal) — and this port raises no
    // `CoInfectiveImport` anywhere, so it is already permissive there for
    // files that do *not* pass the flag, which were never gated.
    //
    // So `TC` is the defensible attribution, and it was tried: `SC` → `TC`
    // for these three, full sweep of `~/agda/test`.  The result was
    //
    //   * `test/Fail`:    432 → 452 rejected, **258 → 258** with the golden's
    //     tag.  All 20 extra rejections were `[NotInScope]`, `[NoSuchModule]`
    //     or `[GeneralizeNotSupportedHere]`; not one matched its golden.
    //   * `test/Succeed`: 58 → 81 exit-42, i.e. **23 correct programs newly
    //     reported as wrong**, 21 of them `[NotInScope]`.
    //
    // The 23 are one scope-checker gap, not a cubical one: `HITs.agda` fails
    // at `push : ∀ c → inl (f c) ≡ inr (g c)` with "Not in scope: inl",
    // because a data type's own constructors are not in scope inside its
    // own declaration.  Higher inductive types are simply where that gap is
    // dense.  So moving the gate buys nothing and pays for it in confident
    // wrong answers, which is the trade this port exists to refuse.  Restore
    // it when the scope checker stops needing the cover — the measurement to
    // repeat is above.
    //
    // **2026-09-12: `--cubical` and `--erased-cubical` leave the gate.**  The
    // argument above was always "moving the gate buys nothing", and it was
    // right *while the option was unread*.  It is now read:
    // `agda_tc::primitive::cubical::base::require_cubical` is
    // `Primitive/Cubical/Base.hs`'s `requireCubical'` transcribed, it reads
    // `PragmaOptions::cubical` (which `typecheck.rs`'s `tc_pragma_options`
    // has always populated), and it gates every cubical `BUILTIN` row and
    // every cubical primitive's type.  So the flag now *does* something, and
    // `Unhonoured` is no longer a true statement about it.
    //
    // What is still missing is named at the point of use rather than at the
    // flag: `primTransp`, `primHComp`, `primComp`, `primGlue`, `prim^glue`,
    // `prim^unglue` all declare and none of them compute, and `reduce.rs`
    // raises `unimplemented` the moment a reduction needs one.  A file that
    // only builds paths gets checked; a file that needs a Kan operation gets
    // exit 86 naming the operation.  That is strictly more information than
    // exit 86 naming the flag.
    //
    // **2026-09-12, later the same day: `--cubical-compatible` leaves the gate
    // too.**  It is still not the same flag as `--cubical`; what changed is
    // that every one of its eight `cubicalCompatibleOption` readers in `agda`
    // 2.9.0 now has a named answer here, and the answers are not all the same
    // shape.  The table, with the *direction* of each:
    //
    // | reader | here |
    // |---|---|
    // | `Rules/Data.hs:192` `checkNoLocalRewrites` | **vacuous**: `theRewVars` is non-empty only under `--local-rewriting`, which this table gates at `SC`, so no module reaching `checkDataDef` has one |
    // | `Rules/Data.hs:192` `defineTranspIx`/`defineTranspFun` | **not generated**; see below |
    // | `Rules/Data.hs:323` `defineCompData` | **not generated**; see below |
    // | `Rules/Record.hs:387` `addCompositionForRecord` | **not generated**, and it can reject nothing: no path through `Rules/Record/Cubical.hs` raises, and `defineCompKitR` returns `emptyCompKit` when the interval builtins are unbound. `scripts/cubical-oracle.sh`'s `AccRecordCC` is the case that says this port discharged it by not building rather than by refusing |
    // | `Rules/LHS.hs:1601` | **the implication is honoured, the check is not.** `cubical_compatible_flag` sets `without_k`, so the *guard* is read; `conSplitModalityCheck` itself is unported (`rules::lhs`'s `LHSState` note drops `_lhsIndexedSplit`, which feeds it). It fires only when the clause telescope has a non-`defaultModality` binder, and all six upstream goldens that reach it (`Issue5448-1`…`-4`, `Issue5468`, `Issue6298`) carry `--erasure`, which this table gates — but that is evidence, not a proof of emptiness, and if it is reachable without `--erasure` the direction is a **wrong accept**. See the report note on this row. |
    // | `Rules/LHS/Unify.hs:252` | already read: `rules::lhs::unify::KRule`, and the left-inverse machinery refuses |
    // | `Coverage.hs:906` `computeHCompSplit` | **refused at the point of use**: `coverage::split::compute_neighbourhoods` |
    // | `Coverage.hs:1082` | a benign `UnsupportedIndexedMatch` warning (*not* in `errorWarnings`), and unreachable behind the row above |
    // | `Errors.hs:1701` | the wording of `UnusableAtModality`, which `rules::data` raises under its upstream name |
    //
    // **The eight readers are not the whole obligation, and the inherited
    // analysis stopped at them.**  `cubicalCompatibleFlag` (`Base.hs:1204`)
    // sets three fields besides its own:
    //
    //     _optWithoutK      = setDefault True
    //     _optFlatSplit     = setDefault False
    //     _optErasedMatches = setDefault False
    //
    // `--without-K` is ported.  The other two are *restrictions the flag
    // imposes that no `cubicalCompatibleOption` reader mentions*, and neither
    // is read here:
    //
    //  * `optErasedMatches` is read at `Coverage.hs:1377`, in a guard that
    //    also requires `not (usableQuantity t)` — an **erased** split
    //    variable, which needs `--erasure`, which this table gates at `TC`.
    //  * `optFlatSplit` is read at `Monad/Modality.hs:149`, and only for
    //    cohesion `Flat`, which needs `--cohesion`/`--flat-split`; both are
    //    `PRAGMA_PAIRS` members with no `PRAGMA_HONOURED` row, so writing
    //    either is a refusal.
    //
    // So both are vacuous *here*, for reasons that live in this table rather
    // than in the type checker — which means closing `--erasure` or
    // `--flat-split` re-opens them, and closing either without reading this
    // paragraph would be a wrong accept.
    //
    // The three "not generated" rows are the ones worth reading twice, because
    // *not generating* is only safe if nothing looks.  They fill **four**
    // signature fields — `conComp`, `recComp`, `dataTransp`, `dataTranspIx`
    // (the inherited note said three and omitted `recComp`) — whose
    // complete reader set upstream is `Primitive/Cubical.hs:556,574,671,700`
    // (inside `primTransp`/`primHComp`/`primComp`, ported in
    // `reduce/kan.rs`, which reads an absent kit as upstream's `Nothing` --
    // the operation goes stuck -- so an absent kit only loses equations),
    // `Coverage/Cubical.hs:69` (behind the `Coverage.hs:906` row above) and
    // `Positivity/OccurrenceAnalysis.hs:734`.
    //
    // That last one is **not** discharged by refusing, because refusing it
    // would refuse `Agda.Builtin.Equality`.  It is *ported*:
    // `positivity::check::plan_transp_ix` rebuilds the occurrences the
    // generated `transpX-D` carries.  It had to be, and the reason is
    // measured rather than argued — `scripts/cubical-oracle.sh`'s
    // `RejTranspIxPos` / `AccWithKPos` pair is one file with one flag flipped
    // on which `agda` 2.9.0 answers `[NotStrictlyPositive]` and exit 0, and
    // without `plan_transp_ix` this port exits 0 on both.  A missing
    // occurrence edge is a wrong *accept*, which is the one outcome this port
    // does not trade for coverage.
    //
    // What this buys: the `{-# OPTIONS --cubical-compatible ... #-}` header on
    // `Agda.Builtin.Bool`, `Equality`, `List`, `Sigma`, `Unit` and
    // `test/Common/Level` stops refusing the whole import cone.  `Agda.Primitive`
    // used to get through on a vacuity theorem in `crate::imports`
    // (`unhonoured_is_vacuous`, deleted with this change): it declares no data,
    // no record and no left-hand side, so it reached none of the eight readers.
    // Those six modules *do* declare data and records, so the theorem could not
    // cover them and the checks had to be real.
    Spec { short: None, long: &["cubical"], arg: Arg::Opt("VARIANT"), effect: Effect::Honoured },
    Spec { short: None, long: &["cubical-compatible"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["erased-cubical"], arg: Arg::No, effect: Effect::Honoured },
    /* --- Instances, rewriting, equality (non-paired) --------------------- */
    Spec { short: None, long: &["instance-search-depth"], arg: Arg::Req("N"), effect: TC },
    Spec { short: None, long: &["inversion-max-depth"], arg: Arg::Req("N"), effect: TC },
    Spec { short: None, long: &["local-confluence-check"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["no-syntactic-equality"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["syntactic-equality"], arg: Arg::Opt("FUEL"), effect: TC },
    /* --- Debugging and profiling ----------------------------------------- */
    Spec { short: Some('v'), long: &["verbose"], arg: Arg::Req("N"), effect: Effect::Honoured },
    Spec { short: None, long: &["profile"], arg: Arg::Req("TO_PROFILE"), effect: TC },
    /* --- Compilation ----------------------------------------------------- */
    Spec { short: None, long: &["compile-dir"], arg: Arg::Req("DIR"), effect: TC },
    /* --- Backends --------------------------------------------------------
     *
     * `Agda.Compiler.Backend`'s `parseBackendOptions`: not part of
     * `standardOptions`, but `agda` accepts them and `agda/test` uses them
     * (27 cases pass `--ghc`, 4 pass `--ghc-flag=...`).
     */
    Spec { short: Some('c'), long: &["compile", "ghc"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["ghc-dont-call-ghc"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["ghc-flag"], arg: Arg::Req("GHC-FLAG"), effect: TC },
    Spec { short: None, long: &["with-compiler"], arg: Arg::Req("PATH"), effect: TC },
    Spec { short: None, long: &["ghc-strict-data"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["ghc-strict"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["ghc-trace"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-optimize"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-minify"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-verify"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-es6"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-cjs"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["js-amd"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["dependency-graph"], arg: Arg::Req("FILE"), effect: TC },
    Spec { short: None, long: &["dependency-graph-include"], arg: Arg::Req("LIBRARY"), effect: TC },
    Spec { short: None, long: &["html"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["html-dir"], arg: Arg::Req("DIR"), effect: TC },
    Spec { short: None, long: &["highlight-occurrences"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["css"], arg: Arg::Req("URL"), effect: TC },
    Spec { short: None, long: &["html-highlight"], arg: Arg::Req("[code,all,auto]"), effect: TC },
    Spec { short: None, long: &["latex"], arg: Arg::No, effect: TC },
    Spec { short: None, long: &["latex-dir"], arg: Arg::Req("DIR"), effect: TC },
    /* --- ragda-only, below ----------------------------------------------- */
    Spec { short: None, long: &["dump-literate"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["dump-tokens"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["dump-cst"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["dump-ast"], arg: Arg::No, effect: Effect::Honoured },
    Spec { short: None, long: &["max-heap-mb"], arg: Arg::Req("N"), effect: Effect::Honoured },
    Spec { short: None, long: &["errors-to-stderr"], arg: Arg::No, effect: Effect::Honoured },
    Spec {
        short: None,
        long: &["conformance-capabilities"],
        arg: Arg::No,
        effect: Effect::Honoured,
    },
];

/// The pragma options that come as a `--x` / `--no-x` pair, every one of them
/// `NoArg`.
///
/// `pragmaFlag` upstream builds both entries from one name; so does
/// [`lookup_long`].  66 names, 132 options.  Grouped as in
/// `Agda.Interaction.Options.Base`'s `pragmaOptions`.
pub const PRAGMA_PAIRS: &[&str] = &[
    // Consistency checking
    "allow-unsolved-metas",
    "allow-incomplete-matches",
    "positivity-check",
    "termination-check",
    "allow-exec",
    // Universes
    "type-in-type",
    "omega-in-omega",
    "cumulativity",
    "prop",
    "level-universe",
    "two-level",
    "universe-polymorphism",
    "large-indices",
    "import-sorts",
    "load-primitives",
    // Modalities
    "erasure",
    "erased-matches",
    // `--erased-funext`, `--erased-propext`, `--erased-quotients`: the
    // irregular members of `pragmaOptions`, whose *positive* name already
    // reads as a negation (`lensOptQuotients` is switched *off* by
    // `--erased-quotients`), so the `--no-x` twin `lookup_long` derives is
    // the double negative and not a name upstream prints.  They were missing
    // from this table, which put `test/Succeed/Quotient.agda` --- whose
    // header is `{-# OPTIONS --safe --erased-quotients
    // --hidden-argument-puns #-}` --- at `error: [OptionError] Unrecognized
    // option` the moment `crate::pragma` started reading pragmas.  Found by
    // diffing this list against `pragmaFlag "..."` in
    // `Agda/Interaction/Options/Base.hs`; those three were the whole
    // difference.
    "erased-funext",
    "erased-propext",
    "erased-quotients",
    "erase-record-parameters",
    "cohesion",
    "flat-split",
    "guarded",
    "polarity",
    "occurrence-analysis",
    "irrelevance",
    "irrelevant-projections",
    "experimental-irrelevance",
    // Termination
    "sized-types",
    "guardedness",
    "forced-argument-recursion",
    // Pattern matching
    "pattern-matching",
    "copatterns",
    "exact-split",
    "hidden-argument-puns",
    "injective-type-constructors",
    // Instances
    "backtracking-instance-search",
    "qualified-instances",
    "experimental-lazy-instances",
    // Rewriting
    "rewriting",
    "confluence-check",
    "local-rewriting",
    // Equality checking
    "eta-equality",
    "lossy-unification",
    "require-unique-meta-solutions",
    // Optimisation
    "auto-inline",
    "fast-reduce",
    "call-by-name",
    "caching",
    "double-check",
    "forcing",
    "projection-like",
    "infer-absurd-clauses",
    "save-metas",
    // Printing
    "show-implicit",
    "show-irrelevant",
    "show-identity-substitutions",
    "print-pattern-synonyms",
    "postfix-projections",
    "keep-pattern-variables",
    "keep-covering-clauses",
    // Unicode
    "unicode",
    // LaTeX
    "count-clusters",
    // Backend
    "main",
    // Reflection
    "quote-metas",
];

/// The pragma pairs whose **positive** spelling is the built-in default, so
/// that writing `--x` changes nothing and writing `--no-x` does.
///
/// # Where this comes from, and why it is worth having
///
/// Every field of `PragmaOptions` is an `Agda.Utils.WithDefault.WithDefault' a
/// (b :: Bool)`, and the kind `b` *is* the default: every accessor in
/// `Agda/Interaction/Options/Base.hs` is `collapseDefault . _optX`, and
/// `Agda/Interaction/Options/Default.hs` sets all 69 of those fields to
/// `Default` (checked: `grep -c 'Value' Default.hs` is 0).  `pragmaFlag`
/// (`Base.hs:1841`) is `pragmaFlagBool' long (field . lensCollapseDefault)
/// (const return)` — it writes `Value b` into the field and does nothing else.
///
/// So for a flag built by `pragmaFlag`, the polarity that agrees with the
/// kind writes the value the field already collapses to.  Upstream is then in
/// the same state it started in, modulo `Default` vs `Value`, a distinction
/// **no consumer in `src/full/Agda/` reads** except interface-cache
/// bookkeeping (`recheckBecausePragmaOptionsChanged`,
/// `infectiveCoinfectiveOptions`, `impliedPragmaOptions`), none of which this
/// build performs — and the first two of which are about *comparing two
/// modules' options*, not about checking one.
///
/// That makes such a flag a genuine no-op, and a no-op is [`Effect::Vacuous`]:
/// ignoring it is not an approximation, it is what `agda` does too.  Before
/// this, `{-# OPTIONS --copatterns #-}` — copatterns have been on by default
/// since 2.4.2 — stopped 25 `test/Succeed` and 11 `test/Fail` files at the
/// typecheck gate for asking for the status quo.
///
/// Note carefully which way this cuts.  The *leniency* options are all
/// default-**off** (`allow-unsolved-metas`, `allow-incomplete-matches`,
/// `type-in-type`, `omega-in-omega`, `sized-types`, `rewriting`,
/// `irrelevant-projections`, `experimental-irrelevance`, `cumulativity`,
/// `injective-type-constructors`, `large-indices`) or default-**on**
/// (`positivity-check`, `termination-check`), so the polarity this table
/// excuses is in every case the *strict* one.  `--allow-unsolved-metas`,
/// `--type-in-type`, `--no-positivity-check` and `--no-termination-check`
/// remain [`Effect::Unhonoured`], which is the only correct answer while
/// nothing downstream can obey them: cf. `unsafePragmaOptions`
/// (`Base.hs:848`), every member of which is still gated.
///
/// Transcribed from `Agda/Interaction/Options/Types.hs` by joining the
/// `pragmaFlag "name" lensOptX` call sites in `Base.hs` to the `WithDefault
/// 'b` kind of the `_optX` the lens names, flipping for the one negated lens
/// (`lensOptNoUniverseCheck`, which is why `type-in-type` is absent here
/// although `_optUniverseCheck` defaults to `True`).
const PRAGMA_DEFAULT_ON: &[&str] = &[
    // Consistency checking
    "positivity-check",
    "termination-check",
    // Universes
    "irrelevance",
    "universe-polymorphism",
    "import-sorts",
    "load-primitives",
    // Modalities
    "erased-matches",
    "occurrence-analysis",
    // Termination
    "forced-argument-recursion",
    // Pattern matching
    "pattern-matching",
    "copatterns",
    // Instances
    "qualified-instances",
    // Equality checking
    "eta-equality",
    "require-unique-meta-solutions",
    // Optimisation
    "fast-reduce",
    "forcing",
    "projection-like",
    "infer-absurd-clauses",
    "caching",
    // Printing
    "print-pattern-synonyms",
    "postfix-projections",
    "keep-pattern-variables",
    // Backend
    "main",
];

/// The pragma pairs that cannot change whether a file is accepted, in either
/// polarity, because all they change is how a term is *printed*.
///
/// This is not our judgement: it is `blankOut`, the local definition inside
/// `recheckBecausePragmaOptionsChanged` (`Base.hs:875`), which is Agda's own
/// answer to "did the options change in a way that requires rechecking the
/// file?" and which nulls exactly these fields before comparing.  Ported at
/// `agda_driver::interaction::options::recheck_because_pragma_options_changed`.
/// `_optVerbose` and `_optProfiling` are in `blankOut` too; `-v` is already
/// [`Effect::Honoured`] and `--profile` takes an argument, so neither is here.
///
/// Verified against the consumers as well as the list: `optShowImplicit`,
/// `optShowIrrelevant`, `optShowIdentitySubstitutions`,
/// `optPrintPatternSynonyms`, `optKeepPatternVariables` and
/// `optPostfixProjections` are read only from
/// `Syntax/Translation/InternalToAbstract.hs`,
/// `Syntax/Translation/AbstractToConcrete.hs`, `Interaction/*` and
/// `Coverage.hs`'s choice of `ProjOrigin` — reification and the editor
/// protocol.  `optCompileMain` is read only by the backends and
/// `optCountClusters` only by the LaTeX backend.  This build reifies nothing
/// (`crate::typecheck::type_error_message` returns the empty string by
/// construction), runs no backend, and has no interaction layer.
///
/// Three of these are also in [`PRAGMA_DEFAULT_ON`]; the overlap is harmless
/// and both reasons are true, so both lists keep them.
const PRINTING_PRAGMAS: &[&str] = &[
    "show-implicit",
    "show-irrelevant",
    "show-identity-substitutions",
    "print-pattern-synonyms",
    "postfix-projections",
    "keep-pattern-variables",
    "caching",
    "count-clusters",
    "main",
];

/// The pragma flags the type checker reads **and obeys**, by polarity.
///
/// Every entry is a flag whose whole effect upstream is a branch on the option,
/// where this port has the branch. The third column is the upstream citation,
/// and it is not decoration: adding a row here is adopting a behaviour, and
/// `every_honoured_pragma_cites_upstream` refuses a row without one.
///
/// # Four of these are leniencies, and that is the exception the rule allows
///
/// `--allow-unsolved-metas`, `--type-in-type` and `--omega-in-omega` are in
/// `unsafePragmaOptions` (`Options/Base.hs:848`); `--guardedness` is not
/// unsafe upstream, but it is the one input to the termination criterion that
/// licenses *acceptance*, so it belongs in the same paragraph. They make
/// `agda` accept
/// programs it otherwise rejects, so obeying one means this build accepts
/// programs it used to reject. That is correct *only* where it matches
/// upstream exactly, so:
///
/// * neither changes any check when the flag is **absent** — the branch is
///   inside the option read, never around it, which is what stops a targeted
///   leniency from becoming a global hole;
/// * `--allow-unsolved-metas` does **not** mean "ignore metas". The metas are
///   still found and still counted; what upstream changes is the *warning
///   set*, and the arithmetic is transcribed in
///   `crate::typecheck::audit::solved_metas`' doc comment, in three numbered
///   steps with the line numbers;
/// * `--safe` still refuses both, and that is a separate mechanism
///   (`crate::pragma`'s step 3, `unsafe_pragma_options`), unaffected by this
///   table;
/// * `--guardedness` changes nothing when the flag is absent either —
///   `TerminationPolicy::use_guardedness` is `false` by default and
///   `terminates_filter` then refuses to read the (0,0) corner at all — and
///   what it switches on is checked case by case against the reference binary
///   by `scripts/guardedness-oracle.sh`, six of whose nine rows are
///   non-productive corecursive definitions that must stay rejected.
///
/// The four leniencies that are **not** here are `--no-positivity-check`,
/// `--no-termination-check`, `--allow-incomplete-matches` and
/// `--cumulativity`; see [`PRAGMA_REFUSED_BECAUSE`] for the first two.
const PRAGMA_HONOURED: &[(&str, bool, &str)] = &[
    // **2026-09-12: `--guardedness` leaves the gate.**
    //
    // This is the fourth leniency in this table and the one that needs the
    // most care, because unlike the three above it is read by the
    // *termination* checker: with it on, a decrease in the (0,0) corner of an
    // idempotent call matrix is evidence of termination all by itself, where
    // otherwise `terminationCounterexample` splits that corner off the
    // diagonal and ignores it.  Granting it where upstream does not accepts a
    // non-productive corecursive definition.
    //
    // The reason it was refused was never that the flag was unread: it
    // reaches `TerminationPolicy::use_guardedness` through
    // `rules::decl`'s `TerminationPolicy::from_options(policy, pragma_options)`
    // and thence `terminates_filter`'s `use_guardedness` argument.  What was
    // missing was `terSetTarget`, which three sites in `TermCheck.hs` read
    // when they compute that corner.  All three now agree with upstream:
    // `termination::term_check::term_function` is `termFunction`
    // (`TermCheck.hs:391-400`) and `term_mutual` is `termMutual`'s
    // `existsM allNames (usesCopatterns q or2M isRecord q)` dispatch
    // (`TermCheck.hs:233`).  Its doc comment states the direction of every
    // remaining gap, and they all *withhold* guardedness rather than grant it.
    //
    // `scripts/guardedness-oracle.sh` is the standing check, and it is built
    // the opposite way round from `scripts/term-mask-oracle.sh` for exactly
    // this reason: six of its nine cases are non-productive corecursive
    // definitions that must stay rejected with the flag ON, and one of them
    // (`RejBottomFromInductiveGuard`) ends in a closed term of every type if
    // the grant is made wrongly.
    (
        "guardedness",
        true,
        "optGuardedness is read by Termination/TermCheck.hs:255 and :1181 \
         only: terminatesFilter takes it as its first argument, and with it \
         set a decrease in the guardedness column alone proves termination. \
         termination::term_check::run_termination_check passes \
         TerminationPolicy::use_guardedness to terminates_filter for the same \
         effect. The column itself is computed relative to terSetTarget \
         (TermCheck.hs:391-400), and term_check::term_function ports that \
         together with termMutual's dispatch (TermCheck.hs:233), so all three \
         target-reading sites -- the record-call arm (:956), the coinductive \
         constructor's targetElem (:1181) and termRecTel's extraction (:491) \
         -- now agree with upstream. Everything still missing withholds \
         guardedness rather than granting it: terGetSharp is always None \
         (Rules/Builtin/Coinduction.hs is refused outright), etaExpandClause \
         is not ported, and type_ends_in_def answers TargetOther on every \
         shape it cannot reduce. scripts/guardedness-oracle.sh is the check",
    ),
    (
        "allow-unsolved-metas",
        true,
        "checkPragmaOptions removes unsolvedWarnings from the warning set \
         (Options/Base.hs:816); the metas are still collected \
         (getAllUnsolvedWarnings) and still kept in miWarnings \
         (Imports.hs:1609), so no interface is written -- what changes is that \
         raiseNonFatalErrors (Main.hs:349) has nothing left to raise",
    ),
    (
        "type-in-type",
        true,
        "typeInType = not . optUniverseCheck (Monad/Options.hs:468), read at \
         Conversion.hs:1458/1556/1714/1811/1887 and MetaVars.hs:749; \
         conversion/sorts.rs branches on all of them through \
         conversion::Options::type_in_type",
    ),
    (
        "omega-in-omega",
        true,
        "optOmegaInOmega is read at Conversion.hs:1459 and 1888 only, as \
         `infInInf = typeInTypeEnabled || omegaInOmegaEnabled`; \
         conversion/sorts.rs computes the same disjunction",
    ),
    (
        "prop",
        true,
        "optProp is isPropEnabled (Monad/Options.hs:417): it adds Prop to \
         importPrimitives' using-list (ConcreteToAbstract.hs:1597, ported at \
         translation::concrete_to_abstract::import_primitives) and is read at \
         Conversion.hs:284/1457/1886, which conversion/sorts.rs branches on",
    ),
    (
        "level-universe",
        true,
        "optLevelUniverse has five readers upstream and all five are here. \
         Substitute.hs:1839's funSort' takes it as its first argument and \
         applies normLU (without the option, LevelUniv behaves as Set 0): \
         conversion/sorts.rs's fun_sort_of has the same norm closure. \
         Conversion.hs:1987 (univSortEquals) and :2072 (funSortEquals) branch \
         on it as part of `not (propEnabled || guardedEnabled || \
         levelUnivEnabled)`; sorts.rs:618 and :793 compute the same \
         disjunctions off conversion::Options::level_universe. Reduce.hs:500 \
         leaves LevelUniv alone when the option is on, which is what \
         sorts.rs's reduce_sort_at already does unconditionally. Sort.hs:116's \
         hasPTSRule is the fifth, and it is the one that had to be ported \
         (conversion/sorts.rs::has_pts_rule, called from rules/term.rs's A.Fun \
         arm and from mk_pi, which is checkTelePiSort's per-entry step): with \
         the option on it *rejects* a Pi type whose sort does not compute, so \
         honouring the flag without it would have been a wrong accept",
    ),
    // **2026-09-16: `--no-universe-polymorphism` leaves the gate.**
    //
    // This one is not a leniency at all, which makes it the odd row here: it
    // *forbids* giving a sort a level argument, so every one of its three
    // type-checking readers can only reject.  The risk it carries is the
    // mirror image of `--guardedness`'s -- not that honouring it accepts too
    // much, but that honouring it *wrongly-leniently* (transcribing two of
    // the three readers, or putting the guard after `checkLevel` instead of
    // before it) accepts a definition `agda` rejects, on the six modules of
    // `~/agda/src/data/lib/prim` that carry the flag in their own headers and
    // that every other module imports.
    //
    // What it unblocks: `Agda.Builtin.Bool`, `Char`, `Nat`, `Unit`, `Word`
    // and `Size` stop refusing at the option gate, and with them their whole
    // import cone.
    //
    // `scripts/universe-polymorphism-oracle.sh` is the standing check.  Four
    // of its seven cases are on the *accepting* side, because for this flag
    // the cheap wrong answer is a refusal: `AccInferSet` is `RejInferSetLevel`
    // one argument short, and `AccSuffixUniverses` pins `Set₁`/`Setω`, whose
    // arms upstream does not guard.
    (
        "universe-polymorphism",
        false,
        "hasUniversePolymorphism (Monad/Options.hs:427) has four readers. \
         Rules/Term.hs:161 (isType_'s `Set ℓ` arm) and Rules/Application.hs:1637 \
         (inferLeveledSort's `arg : args` branch) are `unlessM \
         hasUniversePolymorphism $ typeError NeedOptionUniversePolymorphism`, \
         both placed before checkLevel; rules::term::is_type's A.App arm and \
         rules::application::univ_sort's one-visible-argument branch are those \
         two, in that order. MetaVars.hs:199 is newSortMeta, which without the \
         option builds the meta with `idP 0` and returns `MetaS x []` -- an \
         empty-context sort meta, so occurs::abort_var refuses a solution \
         naming a context variable; meta_vars::new_sort_meta takes the empty \
         telescope on that branch, and the judgement's telescope and the \
         returned spine come from the one binding so they cannot drift. The \
         fourth, Errors.hs:614, only chooses the wording of MetaCannotDependOn, \
         and type_error_message returns the empty string by construction. The \
         coinfectivity rule (Options/Base.hs:973) was already ported, in \
         agda-cli's imports.rs. All three type-checking readers only ever \
         *reject*: with the option on -- the default -- each is the identity, \
         so honouring the flag cannot make this build accept anything it used \
         to refuse",
    ),
    (
        "irrelevance",
        false,
        "optIrrelevance is isIrrelevanceEnabled (Monad/Options.hs:412), whose \
         only readers are Irrelevance.hs:96's checkIrrelevanceAllowed and \
         :100's checkAllIrrelevanceAllowed -- one `when (isIrrelevant x) $ \
         typeError NeedOptionIrrelevance` each. rules/modality.rs ports both \
         as check_irrelevance_allowed and calls it at five of upstream's six \
         sites (Rules/Decl.hs:608, Rules/Term.hs:328/545/1996/2007); the \
         sixth, Rules/Term.hs:2020's LetPatBind, is TCErr::NotImplemented \
         here, so the arm cannot be reached. The option only ever *rejects*: \
         with it off the check is a no-op, so honouring it cannot make this \
         build accept anything it used to refuse",
    ),
    (
        "import-sorts",
        false,
        "optImportSorts is read in exactly one place, importPrimitives \
         (ConcreteToAbstract.hs:1596): `ifNotM (optImportSorts <$> \
         pragmaOptions) (return [])` decides whether the implicit `open \
         import Agda.Primitive using (Set; ...)` is prepended to the file at \
         all. translation::concrete_to_abstract::import_primitives is that \
         function and opens with the same early return on \
         ScopeM::options::import_sorts, which read_options_pragmas sets from \
         the file's own pragma and pipeline::scope_check from the command \
         line. Nothing else upstream reads it: grep optImportSorts over \
         src/full/Agda/ hits only Interaction/Options/, Serialise, and that \
         one call site. The accessor is `collapseDefault . _optImportSorts && \
         optLoadPrimitives` (Base.hs:432), and --no-load-primitives is in \
         unsafePragmaOptions and still Unhonoured, so the conjunct cannot be \
         false here",
    ),
    (
        "two-level",
        true,
        "optTwoLevel is isTwoLevelEnabled (Monad/Options.hs:423): it adds SSet \
         to importPrimitives' using-list (ConcreteToAbstract.hs:1598). \
         Rules/LHS.hs:2092's checkFibrantSplit is the only other reader and \
         runs a check this build does not, which is the rejecting direction",
    ),
    // **2026-09-15: `--lossy-unification` leaves the gate.**
    //
    // 192 of the 472 files in ~/cubical-categorical-logic carry this flag, so
    // it gated 40% of the real target library while being nearly invisible in
    // the 4375-case corpus. It is the fifth leniency in this table and it is
    // the one that most obviously *can* produce a wrong accept, because what
    // it switches on is a heuristic that solves metas: upstream's own manual
    // says it "may solve metas in a way that is not unique", and
    // `optRequireUniqueMetaSolutions` is defined to be false whenever it is
    // on (Options/Base.hs, and this build agrees --- see
    // `interaction::options::base::accessors`'
    // `require_unique_meta_solutions_is_negated_by_lossy_unification`).
    //
    // What makes it safe to honour is not that the approximation is careful,
    // it is that a failed approximation is *undone*.
    // `conversion::lossy::try_first_order` runs `compareElims` under
    // `monad::base::try_speculative`, which is upstream's `catchError` and
    // replays the undo journal --- `Undo::MetaInstantiation` and
    // `Undo::MetaOpen` among it --- so a meta the attempt solved is open
    // again before the full comparison runs. That claim is tested twice,
    // once as a unit test on the state
    // (`a_failed_first_order_attempt_leaves_no_meta_solved`) and once on a
    // whole file (`scripts/lossy-oracle.sh`'s `RejLossyPick`, which typechecks
    // only if the approximation wrongly commits to `?b := true`).
    (
        "lossy-unification",
        true,
        "optFirstOrder has exactly one reader in the type checker, \
         Conversion.hs:202's `shortcut`, and it is ported in full: \
         conversion::lossy::try_first_order is compareElims on the spine of a \
         shared Def head, guarded by notFirstOrder (isRelevantProjection_, \
         prim^unglue, prim^unglueU) and unlessSubtyping, under \
         try_speculative == catchError so a failed attempt unsolves its metas. \
         Its other reader, optRequireUniqueMetaSolutions (Base.hs:432), is the \
         second `shortcut` disjunct, which is vacuous here because nothing sets \
         funFirstOrder: the INJECTIVE_FOR_INFERENCE pragma markFirstOrder reacts \
         to is still refused in Rules/Decl.hs's checkPragma",
    ),
];

/// The members of `unsafePragmaOptions` that are [`Effect::Honoured`] and are
/// **not pragma pairs**, so cannot be cited in [`PRAGMA_HONOURED`].
///
/// Same contract as that table — a flag may only leave the `Unhonoured` bucket
/// by being listed somewhere with its upstream citation, and
/// `no_unsafe_pragma_option_is_excused` checks both lists — but keyed by the
/// flag's own long name, because there is no `--no-…` twin to give a polarity
/// to.
///
/// It has one member, and it is here for a reason that is the *opposite* of
/// every `PRAGMA_HONOURED` row's.  Those are leniencies: upstream accepts more
/// with the flag than without, so granting one without the implementation is a
/// wrong accept.  `--cubical-compatible` implies `--without-K` and *adds*
/// obligations to data, record and coverage checking, so a build that ignored
/// it could only over-reject.  It is in `unsafePragmaOptions` for a
/// *combination*, not for itself — `Base.hs:863` is
///
/// ```haskell
/// [ "--cubical=compatible and --with-K"
/// | optCubicalCompatible opts, not (optWithoutK opts) ]
/// ```
///
/// and `cubicalCompatibleFlag` sets `optWithoutK` by default, so the row fires
/// only when the user writes `--with-K` afterwards and so asks for the
/// generated Kan machinery without the restriction that makes it sound.  That
/// combination is refused here identically to upstream: `agda` 2.9.0 and this
/// build print the same `[SafeFlagPragma]` body, `--cubical=compatible and
/// --with-K`, verified by running both.
///
/// # Why `#[cfg(test)]`
///
/// [`PRAGMA_HONOURED`] has a *runtime* reader — [`pragma_effect`] consults it
/// to decide the effect of one half of a pragma pair. This table cannot: a
/// flag that is not a pragma pair gets its [`Effect`] from its [`SPECS`] row
/// directly and never reaches `pragma_effect`. So its only consumer is
/// `no_unsafe_pragma_option_is_excused`, and leaving it ungated would be a
/// producer with no consumer in the shipped binary — the exact shape
/// `PORTING.md` forbids, and `rustc` says so as a `dead_code` warning. It is
/// gated rather than deleted because the test is the thing that makes an
/// `Effect::Honoured` on an `unsafePragmaOptions` member cost a citation, and
/// deleting the table would delete that obligation.
#[cfg(test)]
const UNSAFE_HONOURED_NOT_A_PAIR: &[(&str, &str)] = &[(
    "cubical-compatible",
    "optCubicalCompatible has eight readers outside Interaction/Options. \
     Rules/LHS.hs:1601 and Rules/LHS/Unify.hs:252 are already honoured through \
     --without-K, which this flag implies. Rules/Data.hs:194's \
     checkNoLocalRewrites is vacuous: theRewVars is non-empty only under \
     --local-rewriting, which this table gates. Coverage.hs:906's \
     computeHCompSplit is refused at the point of use by \
     agda_tc::coverage::split::compute_neighbourhoods, and Coverage.hs:1082 is \
     a benign UnsupportedIndexedMatch warning behind it (not an errorWarning). \
     Errors.hs:1701 is the wording of UnusableAtModality. The three generators \
     -- defineTranspIx/defineTranspFun (Data.hs:192), defineCompData \
     (Data.hs:323) and addCompositionForRecord (Record.hs:387) -- are not \
     built, and none of them can reject anything: defineCompKitR returns \
     emptyCompKit outright when the interval builtins are unbound. The fields \
     they fill are FOUR, not three -- conComp, recComp, dataTransp, \
     dataTranspIx (the inherited version of this citation omitted recComp, \
     which Record/Cubical.hs:62 and :74 fill) -- with six readers upstream: \
     Primitive/Cubical.hs:556/574/671/700, all inside \
     primTransp/primHComp/primComp, which reduce.rs refuses outright; \
     Coverage/Cubical.hs:69, behind the Coverage.hs:906 refusal; and \
     Positivity/OccurrenceAnalysis.hs:734, which is *ported* -- \
     agda_tc::positivity::check::plan_transp_ix rebuilds the occurrences the \
     generated transpX-D carries, because dropping them drops edges and a \
     dropped edge is a wrong accept. Measured, both binaries: \
     scripts/cubical-oracle.sh's cc/RejTranspIxPos (agda 42, ragda 42) and \
     cc/AccWithKPos (agda 0, ragda 0), one file with one flag changed, plus \
     cc/AccTranspIxPosOk for the direction an over-approximation would get \
     wrong. Beyond the eight readers, cubicalCompatibleFlag also sets \
     optFlatSplit and optErasedMatches to default-False; neither is read here, \
     and both are vacuous only because --erasure and --flat-split are \
     themselves gated in this table. Closing either re-opens them",
)];

/// The pragma flags this build refuses **and can now say why**.
///
/// The generic [`TC`] message says "this build does not implement what it
/// switches on", which is true but unhelpful. These are the ones whose missing
/// machinery has been identified against `~/agda/src/full/Agda/`, so the
/// `unimplemented` line names the upstream function a reader should go and
/// port. That is the whole of the improvement for these: they are refused
/// before and refused after, at the same stage, with the same exit code.
const PRAGMA_REFUSED_BECAUSE: &[(&str, bool, &str)] = &[
    (
        "sized-types",
        true,
        "--sized-types needs TypeChecking/Monad/SizedTypes.hs \
         (sizeType, isSizeType, boundedSize, sizeViewComparable), which is not \
         ported: nothing binds SIZEUNIV, so SizeUniv is uninhabited, \
         Polarity.hs:286's size-index inference does not run, and the SIZELT \
         bounds Termination/TermCheck.hs's compareVarVar reads do not exist",
    ),
    (
        "cumulativity",
        true,
        "--cumulativity needs MetaVars.hs's checkSubtypeIsEqual, which is not \
         ported (meta_vars.rs says so at its call site), and \
         Positivity's sortOccurrence would have to become JustPos; \
         conversion::Options::cumulativity reaches compareElims and nothing else",
    ),
    (
        "positivity-check",
        false,
        "--no-positivity-check would make Rules/Decl.hs skip checkPositivity_, \
         and the post-pass audit in crate::typecheck requires positive \
         evidence that it ran (dataMutual/recMutual from setMutual), so \
         skipping it cannot produce an accept here -- only an unexplained \
         refusal. Honouring it needs the audit to carry the option too",
    ),
    (
        "termination-check",
        false,
        "--no-termination-check would make Rules/Decl.hs skip the termination \
         check, and the post-pass audit in crate::typecheck requires positive \
         evidence that it ran (Clause::recursive from the size-change \
         analysis), so skipping it cannot produce an accept here -- only an \
         unexplained refusal. Honouring it needs the audit to carry the \
         option too",
    ),
];

/// The pragma pairs whose effect is felt at scope checking rather than type
/// checking.  Everything else in [`PRAGMA_PAIRS`] gets [`TC`].
const SCOPE_STAGE_PRAGMAS: &[&str] = &[
    // `{x}` in a pattern becomes a pun rather than a binder.
    "hidden-argument-puns",
    // Which primitives and sorts are brought into scope at all.
    "load-primitives",
    // Unreachable in both polarities today — `--import-sorts` is the default
    // (`PRAGMA_DEFAULT_ON`) and `--no-import-sorts` is in `PRAGMA_HONOURED`,
    // and both arms run before this list.  Kept so that dropping either of
    // those rows falls back to `SC`, the *shallower* gate, rather than to
    // `TC`: a scope-stage option that stops being obeyed must stop the run
    // before the scope checker, not after it.
    "import-sorts",
    // Whether `{-# REWRITE #-}` pragmas are legal.
    "rewriting",
    "local-rewriting",
];

/// `deadStandardOptions ++ deadPragmaOptions`: names `agda` still recognises
/// in order to give a good message, and which therefore must not be reported
/// as unrecognised.
///
/// # Deviation from the Haskell original
///
/// `no-flat-split` is in upstream's `deadPragmaOptions` *and*, as the negative
/// half of `flat-split`, in `pragmaOptions`, so real `agda` reports it as
/// `ambiguous; could be one of:` and lists both.  We take the live one.
/// Reproducing the ambiguity would mean carrying both entries' help text
/// purely to reprint it; no test case passes the flag.
pub const DEAD: &[(&str, Effect)] = &[
    ("sharing", Effect::Removed("(in favor of the Agda abstract machine)")),
    ("no-sharing", Effect::Removed("(in favor of the Agda abstract machine)")),
    ("local-interfaces", Effect::Removed("(in 2.8.0)")),
    // Not deprecated, just hidden: `agda --ignore-all-interfaces` works.
    (
        "ignore-all-interfaces",
        Effect::Vacuous("no interface file is ever read, built-in or not"),
    ),
    ("guardedness-preserving-type-constructors", Effect::Removed("")),
    ("no-coverage-check", Effect::Removed("in version 2.5.1")),
    ("no-sort-comparison", Effect::Removed("")),
    ("subtyping", Effect::Removed("in version 2.6.3")),
    ("no-subtyping", Effect::Removed("in version 2.6.3")),
    ("experimental-lossy-unification", Effect::Renamed("lossy-unification")),
    ("overlapping-instances", Effect::Renamed("backtracking-instance-search")),
];

/// A resolved table entry: what [`lookup_long`] and [`lookup_short`] return.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Found {
    /// The canonical long name, for messages and for [`apply`]'s dispatch.
    pub long: &'static str,
    pub arg: Arg,
    pub effect: Effect,
}

/// What one half of a `--x`/`--no-x` pragma pair costs.
///
/// `positive` is `true` for `--x` and `false` for `--no-x`.  The answers, in
/// the order they are tried:
///
/// 1. **Printing.** Neither polarity can change a verdict; see
///    [`PRINTING_PRAGMAS`], which is upstream's own `blankOut` list.
/// 2. **The status quo.** The requested value is already the value every
///    accessor collapses to, so obeying the flag and ignoring it are the same
///    computation; see [`PRAGMA_DEFAULT_ON`].
/// 3. **Obeyed.** The type checker reads this option and does what upstream
///    does with it; see [`PRAGMA_HONOURED`], which carries the citation.
/// 4. **Refused, with the reason.** See [`PRAGMA_REFUSED_BECAUSE`].
/// 5. Otherwise it is a real change, gated at the stage it first bites with
///    the generic [`TC`] or [`SC`] message.
///
/// The two `Vacuous` arms are the only ones that let a flag through *without*
/// obeying it, and neither of them can make this build accept a program it
/// would otherwise reject: a flag that changes nothing changes nothing about
/// the verdict either.  What they buy is that the run gets to its *next*
/// blocker, which for a `test/Fail` case is often the real error.  Arm 3 is
/// different in kind — it can change a verdict, which is why the table it
/// reads carries an upstream citation per row and why two of its five entries
/// have a paragraph of their own there.
fn pragma_effect(base: &str, positive: bool) -> Effect {
    if PRINTING_PRAGMAS.contains(&base) {
        return Effect::Vacuous(
            "a printing option: `blankOut` in recheckBecausePragmaOptionsChanged \
             lists it as one that cannot require a recheck, and this build \
             reifies no terms",
        );
    }
    if positive == PRAGMA_DEFAULT_ON.contains(&base) {
        return Effect::Vacuous(
            "this is the built-in default (the WithDefault kind of the field in \
             Options/Types.hs), so the flag asks for the value that is already \
             in force",
        );
    }
    if PRAGMA_HONOURED
        .iter()
        .any(|(n, p, _)| *n == base && *p == positive)
    {
        return Effect::Honoured;
    }
    if let Some((_, _, why)) = PRAGMA_REFUSED_BECAUSE
        .iter()
        .find(|(n, p, _)| *n == base && *p == positive)
    {
        return Effect::Unhonoured(Stage::TypeCheck, why);
    }
    if base == "exact-split" && positive {
        // Not covered by the rule above, because `--exact-split` is not a
        // plain `pragmaFlag`: `exactSplitFlag` (`Base.hs:1308`) also does
        // `conformWarningsToOption exactSplitWarnings (const b)`.  What that
        // switches on is exactly
        // `{CoverageNoExactSplit_, InlineNoExactSplit_,
        //   ShouldBeEtaRecordPattern_}` (`Options/Warnings.hs:233`), and
        // **none of the three is in `errorWarnings`** (`Warnings.hs:166`), so
        // under the default warning mode none of them can change an exit
        // code.  The one mode in which a benign warning could —
        // `--warning=error` — is `Effect::Unhonoured(Stage::Lex)` in this
        // table, the shallowest gate there is, so an invocation that combines
        // the two still refuses.  Their producers (`Coverage.hs:239` and
        // `Rules/Def.hs:372`) are not ported either.
        //
        // Checked against the corpus rather than only against the source.
        // Seven `test/Fail` goldens mention an `exactSplitWarnings` member.
        // Five (`ExactSplitBerry`, `ExactSplitMin`, `ExactSplitParity`,
        // `InlineNoExactSplit`, `Issue7495`) pass `-Werror` in the same
        // pragma and so are still refused here, at exit 86.  The other two
        // (`LetPatternEta`, `TelescopePatternEta`) do not — and their goldens
        // show why that is consistent: the warning is printed as a *warning*
        // and `agda`'s exit 42 comes from an `[UnequalTerms]` further down.
        // Nothing rests on the warning being fatal.
        return Effect::Vacuous(
            "it enables three warnings, none of them in errorWarnings, raised \
             by two passes this build does not run",
        );
    }
    if SCOPE_STAGE_PRAGMAS.contains(&base) {
        SC
    } else {
        TC
    }
}

/// Resolve a long option name.  Exact match only; see the module docs.
pub fn lookup_long(name: &str) -> Option<Found> {
    for s in SPECS {
        if s.long.contains(&name) {
            return Some(Found { long: s.long[0], arg: s.arg, effect: s.effect });
        }
    }
    for base in PRAGMA_PAIRS {
        let positive = name == *base;
        let negative = name.strip_prefix("no-") == Some(base);
        if positive || negative {
            return Some(Found { long: base, arg: Arg::No, effect: pragma_effect(base, positive) });
        }
    }
    for (n, e) in DEAD {
        if *n == name {
            return Some(Found { long: n, arg: Arg::No, effect: *e });
        }
    }
    None
}

/// Resolve a short option.
pub fn lookup_short(c: char) -> Option<Found> {
    SPECS
        .iter()
        .find(|s| s.short == Some(c))
        .map(|s| Found { long: s.long[0], arg: s.arg, effect: s.effect })
}

/// Every long option name, in table order: `printedOptions`, minus the
/// enumerated-argument variants upstream also prints.
///
/// This is what `--print-options` prints and what `did you mean` searches.
pub fn all_long_names() -> Vec<String> {
    let mut out = Vec::new();
    for s in SPECS {
        for l in s.long {
            out.push((*l).to_owned());
        }
    }
    for base in PRAGMA_PAIRS {
        out.push((*base).to_owned());
        out.push(format!("no-{base}"));
    }
    for (n, _) in DEAD {
        out.push((*n).to_owned());
    }
    out
}

/* -------------------------------------------------------------------------- */
/* The parser                                                                 */
/* -------------------------------------------------------------------------- */

/// One option occurrence, resolved but not yet applied.
struct Action {
    /// The flag as written, for messages.
    written: String,
    found: Found,
    value: Option<String>,
}

/// `stripRTS`: drop `+RTS … -RTS` groups; `--RTS` ends the stripping and is
/// itself dropped.
fn strip_rts(args: &[String]) -> Vec<String> {
    // `is x arg = [x] == take 1 (words arg)`: the marker is the first word,
    // so `"+RTS -M10M"` as a single argv entry counts too.
    let is = |x: &str, arg: &str| arg.split_whitespace().next() == Some(x);
    let mut out = Vec::with_capacity(args.len());
    let mut i = 0;
    while i < args.len() {
        if args[i] == "--RTS" {
            out.extend_from_slice(&args[i + 1..]);
            return out;
        }
        if is("+RTS", &args[i]) {
            i += 1;
            while i < args.len() && !is("-RTS", &args[i]) {
                i += 1;
            }
            // Drop the `-RTS` too, if it is there.
            i += 1;
            continue;
        }
        out.push(args[i].clone());
        i += 1;
    }
    out
}

/// Parse a command line, excluding argv[0].
///
/// `program_name` is argv[0]'s file name, used only in messages, exactly as
/// Agda uses `getProgName`.
pub fn parse(program_name: &str, args: &[String]) -> Result<Invocation, OptionError> {
    let args = strip_rts(args);
    let mut actions: Vec<Action> = Vec::new();
    let mut files: Vec<String> = Vec::new();
    let mut unrecognized: Vec<String> = Vec::new();
    let mut errs: Vec<String> = Vec::new();
    let mut only_positionals = false;
    let mut i = 0;

    while i < args.len() {
        let arg = args[i].clone();
        i += 1;

        if only_positionals || arg == "-" || !arg.starts_with('-') {
            files.push(arg);
            continue;
        }
        if arg == "--" {
            only_positionals = true;
            continue;
        }

        if let Some(body) = arg.strip_prefix("--") {
            let (name, attached) = match body.split_once('=') {
                Some((n, v)) => (n, Some(v.to_owned())),
                None => (body, None),
            };
            let Some(found) = lookup_long(name) else {
                unrecognized.push(arg);
                continue;
            };
            let value = match found.arg {
                Arg::No => {
                    if attached.is_some() {
                        errs.push(unexpected_argument(&format!("--{name}")));
                        continue;
                    }
                    None
                }
                Arg::Opt(_) => attached,
                Arg::Req(arg_name) => match attached {
                    Some(v) => Some(v),
                    None => match args.get(i) {
                        Some(next) => {
                            i += 1;
                            Some(next.clone())
                        }
                        None => {
                            errs.push(missing_argument(&format!("--{name}"), arg_name));
                            continue;
                        }
                    },
                },
            };
            actions.push(Action { written: arg, found, value });
            continue;
        }

        // A cluster of short options: `-VI`, `-iDIR`, `-i DIR`, `-?TOPIC`.
        let chars: Vec<char> = arg[1..].chars().collect();
        let mut k = 0;
        while k < chars.len() {
            let c = chars[k];
            k += 1;
            let tail: String = chars[k..].iter().collect();
            let Some(found) = lookup_short(c) else {
                unrecognized.push(format!("-{c}"));
                continue;
            };
            let written = format!("-{c}");
            let value = match found.arg {
                Arg::No => None,
                Arg::Opt(_) => {
                    let v = if tail.is_empty() { None } else { Some(tail) };
                    k = chars.len();
                    v
                }
                Arg::Req(arg_name) => {
                    let v = if tail.is_empty() {
                        match args.get(i) {
                            Some(next) => {
                                i += 1;
                                next.clone()
                            }
                            None => {
                                errs.push(missing_argument(&written, arg_name));
                                k = chars.len();
                                continue;
                            }
                        }
                    } else {
                        tail
                    };
                    k = chars.len();
                    Some(v)
                }
            };
            actions.push(Action { written, found, value });
        }
    }

    if !unrecognized.is_empty() || !errs.is_empty() {
        return Err(report(&unrecognized, &errs));
    }

    // `foldl (>>=) (return defaults)`: only now are the flags applied, and the
    // first one that objects aborts alone.
    let mut inv = Invocation {
        agda: CommandLineOptions {
            program_name: program_name.to_owned(),
            ..CommandLineOptions::default()
        },
        ragda: RagdaOptions::default(),
        backends: EnabledBackends::default(),
    };
    for f in &files {
        set_input_file(&mut inv, f)?;
    }
    for a in &actions {
        apply(&mut inv, a)?;
    }
    check_opts(&inv)?;
    Ok(inv)
}

/// `checkOpts`: the consistency checks the option parser itself makes.
///
/// Upstream has exactly one, and its comment says why it is there rather than
/// in `Agda.Main` — `--vim` is "a temporary hold-out until it can be converted
/// into a backend", and a backend's incompatibilities are checked in
/// `getInteractor` instead.  The mode-selection checks live in `main`'s
/// `get_interactor`; this is the one that does not.
///
/// `checkPragmaOptions`, which `checkOpts` also calls, is a separate body of
/// rules and is not ported here.
///
/// The trailing full stop is upstream's, and
/// `agda/test/Fail/OnlyScopeCheckingVim.err` records it.
fn check_opts(inv: &Invocation) -> Result<(), OptionError> {
    if inv.agda.generate_vim_file && inv.agda.only_scope_checking {
        return Err(OptionError::message(
            "The --only-scope-checking flag cannot be combined with --vim.".to_owned(),
        ));
    }
    Ok(())
}

/// `inputFlag`.
fn set_input_file(inv: &mut Invocation, f: &str) -> Result<(), OptionError> {
    match inv.agda.input_file {
        None => {
            inv.agda.input_file = Some(PathBuf::from(f));
            Ok(())
        }
        Some(_) => Err(OptionError::message("only one input file allowed")),
    }
}

/// `helpFlag`.
fn apply_help(inv: &mut Invocation, topic: Option<&str>) -> Result<(), OptionError> {
    match topic {
        None => {
            inv.agda.print_help = Some(Help::GeneralHelp);
            Ok(())
        }
        Some(t) => match HelpTopic::from_str(t) {
            Some(h) => {
                inv.agda.print_help = Some(Help::HelpFor(h));
                Ok(())
            }
            None => {
                let topics = HelpTopic::all_names();
                Err(OptionError::message(if topics.is_empty() {
                    format!("unknown help topic {t} (this build offers no help topics)")
                } else {
                    format!(
                        "unknown help topic {t} (available topics: {})",
                        topics.join(", ")
                    )
                }))
            }
        },
    }
}

/// `removedOption`'s message: `unwords ["Option", "--name", "has been
/// removed", remark]`, trailing space and all when the remark is empty.
pub fn removed_message(name: &str, remark: &str) -> String {
    ["Option", &format!("--{name}"), "has been removed", remark].join(" ")
}

fn apply(inv: &mut Invocation, a: &Action) -> Result<(), OptionError> {
    // Record the word before anything else can return: a dead or unhonoured
    // option is still an option the file was compiled under, and
    // `crate::pragma` needs the whole sequence to replay it.  Short options are
    // not recorded — none of them is a pragma option — and a value given
    // separately is attached, because `parsePragmaOptions` is handed one word
    // per option.
    if a.written.starts_with("--") {
        inv.ragda.option_words.push(match &a.value {
            Some(v) if !a.written.contains('=') => format!("{}={}", a.written, v),
            _ => a.written.clone(),
        });
    }

    // Dead options first: they are about the *name*, not the effect.
    match a.found.effect {
        Effect::Removed(remark) => {
            return Err(OptionError::message(removed_message(a.found.long, remark)));
        }
        Effect::Renamed(new) => {
            // Upstream emits an `OptionRenamed` warning and then runs the new
            // flag.  We have no warning subsystem, so record the new flag's
            // cost; the name it resolves to is the honest thing to report.
            inv.ragda.unhonoured.push(Unhonoured {
                flag: format!("--{} (renamed to --{new})", a.found.long),
                stage: Stage::TypeCheck,
                detail: "the option is accepted and recorded in TCState's \
                         PragmaOptions, but this build does not implement what \
                         it switches on",
            });
            return Ok(());
        }
        Effect::Unhonoured(stage, detail) => {
            inv.ragda.unhonoured.push(Unhonoured {
                flag: a.written.clone(),
                stage,
                detail,
            });
            // Fall through: a few unhonoured flags still need their value
            // validated and their field set, so that `main` can special-case
            // them (the interaction modes, `--emacs-mode`).
        }
        Effect::Vacuous(_) | Effect::Honoured => {}
    }

    let v = a.value.as_deref();
    let mut set_dump = |d: Dump| -> Result<(), OptionError> {
        match inv.ragda.dump {
            Some(prev) if prev != d => Err(OptionError::message(format!(
                "only one of {} and {} allowed",
                prev.flag(),
                d.flag()
            ))),
            _ => {
                inv.ragda.dump = Some(d);
                Ok(())
            }
        }
    };
    match a.found.long {
        "version" => inv.agda.print_version = Some(PrintAgdaVersion::PrintAgdaVersion),
        "numeric-version" => {
            inv.agda.print_version = Some(PrintAgdaVersion::PrintAgdaNumericVersion)
        }
        "help" => apply_help(inv, v)?,
        "print-options" => inv.agda.print_options = true,
        "print-agda-dir" => inv.agda.print_agda_data_dir = true,
        "print-agda-app-dir" => inv.agda.print_agda_app_dir = true,
        "setup" => inv.agda.setup = true,
        "emacs-mode" => {
            let s = v.unwrap_or("");
            match EmacsModeCommand::ALL.iter().find(|(n, _)| *n == s) {
                Some((_, c)) => inv.agda.emacs_mode = Some(*c),
                None => {
                    return Err(OptionError::message(format!(
                        "Unknown emacs-mode command {s}. Valid commands are: {}.",
                        EmacsModeCommand::ALL
                            .iter()
                            .map(|(n, _)| *n)
                            .collect::<Vec<_>>()
                            .join(", ")
                    )))
                }
            }
        }
        "build-library" => inv.agda.build_library = true,
        "interactive" => inv.agda.interactive = true,
        "interaction" => inv.agda.ghci_interaction = true,
        "interaction-json" => inv.agda.json_interaction = true,
        // Recorded although `Unhonoured`: `Agda.Main`'s `getInteractor` and
        // `checkOpts` refuse *combinations* containing these before any file
        // is read, so those refusals are faithful even in a build that does
        // not obey the flag on its own.  See `main::get_interactor`.
        "only-scope-checking" => inv.agda.only_scope_checking = true,
        "vim" => inv.agda.generate_vim_file = true,
        // `isBackendEnabled`, one arm per member of `builtinBackends`.
        "compile" | "ghc" => inv.backends.ghc = true,
        "js" => inv.backends.js = true,
        "dependency-graph" => inv.backends.dot = true,
        "html" => inv.backends.html = true,
        "latex" => inv.backends.latex = true,
        "include-path" => inv
            .agda
            .include_paths
            .push(PathBuf::from(v.unwrap_or(""))),
        "library" => inv.agda.libraries.push(v.unwrap_or("").to_owned()),
        "library-file" => {
            inv.agda.override_libraries_file = Some(PathBuf::from(v.unwrap_or("")));
            inv.agda.use_libs = true;
        }
        "no-libraries" => inv.agda.use_libs = false,
        // Recorded as well as reported unhonoured: the scope-stage half of
        // `--safe` is obeyed, and `crate::pipeline` needs to know.
        "safe" => inv.agda.pragma_options.safe = true,
        // Likewise `-Werror`: the flag is still unhonoured (the lexer's own
        // parse warnings are not collected), but if the run does reach the
        // scope checker's warnings they are all fatal under it.
        "warning" => {
            if v == Some("error") {
                inv.agda.pragma_options.warn_to_error = true;
            } else if v == Some("noerror") {
                inv.agda.pragma_options.warn_to_error = false;
            }
            // Kept whole, not just the two `error` spellings: `-WnoX` is what
            // decides whether `X` is *enabled*, and an enabled warning is the
            // only kind `-Werror` promotes (`Warnings.hs:148`).  See
            // `PragmaOptions::warning_words`.
            if let Some(v) = v {
                inv.agda.pragma_options.warning_words.push(v.to_owned());
            }
        }
        "no-default-libraries" => inv.agda.default_libs = false,
        "literate-markdown-only-agda-blocks" => inv.agda.md_only_agda_blocks = true,
        "no-literate-markdown-only-agda-blocks" => inv.agda.md_only_agda_blocks = false,
        "colour" => {
            // `diagnosticsColour`.  `always` is the only value that would
            // change a byte we print, so it is the only one we cannot honour.
            inv.agda.diagnostics_colour = match v {
                None | Some("auto") => DiagnosticsColours::AutoColour,
                Some("never") => DiagnosticsColours::NeverColour,
                Some("always") => {
                    inv.ragda.unhonoured.push(Unhonoured {
                        flag: "--colour=always".to_owned(),
                        stage: Stage::Lex,
                        detail: "diagnostics are never coloured by this build",
                    });
                    DiagnosticsColours::AlwaysColour
                }
                Some(other) => {
                    return Err(OptionError::message(format!(
                        "unknown colour setting {other}, should be one of always, auto, never"
                    )))
                }
            }
        }
        "verbose" => {
            let (key, level) = parse_verbose(v.unwrap_or(""))?;
            inv.agda.pragma_options.verbose.0.push((key, level));
        }
        // Numeric arguments are validated even when the flag is not honoured:
        // `agda --termination-depth=x` is an option error, and a harness that
        // sees us accept it would be told the wrong thing.
        "termination-depth" | "instance-search-depth" | "inversion-max-depth" => {
            integer_argument(a.found.long, v.unwrap_or(""))?;
        }
        "parallel" => {
            if let Some(s) = v {
                s.parse::<u32>().map_err(|_| {
                    OptionError::message(format!(
                        "the parallelism should be a number, and {s:?} isn't."
                    ))
                })?;
            }
        }
        "syntactic-equality" => {
            if let Some(s) = v {
                integer_argument("syntactic-equality", s)?;
            }
        }
        "trace-imports" => {
            if let Some(s) = v {
                if !matches!(s, "0" | "1" | "2" | "3") {
                    return Err(OptionError::message(format!(
                        "unknown printing option {s}. Please specify a number."
                    )));
                }
            }
        }
        "cubical" => {
            if let Some(s) = v {
                if !matches!(s, "full" | "erased" | "no-glue" | "compatible") {
                    return Err(OptionError::message(
                        "Cubical variant can be omitted or one of {compatible, no-glue, erased, full}.",
                    ));
                }
            }
        }
        "dump-literate" => set_dump(Dump::Literate)?,
        "dump-tokens" => set_dump(Dump::Tokens)?,
        "dump-cst" => set_dump(Dump::Cst)?,
        "dump-ast" => set_dump(Dump::Ast)?,
        "max-heap-mb" => {
            let s = v.unwrap_or("");
            let n: u64 = s.parse().map_err(|_| {
                OptionError::message("argument to --max-heap-mb should be a number of MiB")
            })?;
            if n == 0 {
                return Err(OptionError::message(
                    "argument to --max-heap-mb should be positive",
                ));
            }
            inv.ragda.max_heap_mb = Some(n);
        }
        "errors-to-stderr" => inv.ragda.errors_to_stderr = true,
        "conformance-capabilities" => inv.ragda.conformance_capabilities = true,
        // Everything else is either vacuous or recorded above and has no field
        // of its own in the cut-down `CommandLineOptions`.
        _ => {}
    }
    Ok(())
}

/// `integerArgument`.
fn integer_argument(flag: &str, s: &str) -> Result<i64, OptionError> {
    s.parse::<i64>().map_err(|_| {
        OptionError::message(format!(
            "option '--{flag}' requires an integer argument, but received {s}"
        ))
    })
}

/// `parseVerbose`: the argument is `x.y.z:N` or plain `N`; the key is split on
/// `.` and `:` and its last component must be the number.
fn parse_verbose(s: &str) -> Result<(Vec<String>, u32), OptionError> {
    let usage = || OptionError::message("argument to verbose should be on the form x.y.z:N or N");
    let parts: Vec<&str> = s.split(['.', ':']).filter(|p| !p.is_empty()).collect();
    let (&last, init) = parts.split_last().ok_or_else(usage)?;
    let level: u32 = last.parse().map_err(|_| usage())?;
    Ok((init.iter().map(|s| (*s).to_owned()).collect(), level))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn p(args: &[&str]) -> Result<Invocation, OptionError> {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        parse("ragda", &owned)
    }

    fn ok(args: &[&str]) -> Invocation {
        p(args).unwrap_or_else(|e| panic!("{args:?} should parse, got {:?}", e.0))
    }

    /* --- GetOpt behaviour -------------------------------------------------- */

    #[test]
    fn long_argument_attached_or_separate() {
        for args in [
            vec!["--include-path=/a", "--include-path", "/b"],
            vec!["--include-path", "/a", "--include-path=/b"],
        ] {
            let inv = ok(&args);
            assert_eq!(
                inv.agda.include_paths,
                vec![PathBuf::from("/a"), PathBuf::from("/b")]
            );
        }
    }

    #[test]
    fn short_argument_attached_or_separate() {
        let inv = ok(&["-i/a", "-i", "/b"]);
        assert_eq!(
            inv.agda.include_paths,
            vec![PathBuf::from("/a"), PathBuf::from("/b")]
        );
    }

    #[test]
    fn argumentless_shorts_cluster() {
        let inv = ok(&["-VI"]);
        assert_eq!(
            inv.agda.print_version,
            Some(PrintAgdaVersion::PrintAgdaVersion)
        );
        assert!(inv.agda.interactive);
    }

    #[test]
    fn double_dash_ends_options() {
        let inv = ok(&["--", "--version"]);
        assert_eq!(inv.agda.print_version, None);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("--version")));
    }

    /// Byte-for-byte against `agda --nonsense --other` (2.9.0).  Neither has a
    /// real flag within distance 3, so neither gets a suggestion.
    #[test]
    fn unrecognized_options_are_reported_together() {
        let e = p(&["--nonsense", "--other"]).unwrap_err();
        assert_eq!(e.0, "Unrecognized options:\n--nonsense\n--other\n");
        let e = p(&["--nonsense"]).unwrap_err();
        assert_eq!(e.0, "Unrecognized option:\n--nonsense\n");
    }

    /// Byte-for-byte against `agda -i` and `agda --include-path` (2.9.0),
    /// trailing blank line included.
    #[test]
    fn missing_argument_matches_getopt() {
        assert_eq!(
            p(&["-i"]).unwrap_err().0,
            "Option error:\noption `-i' requires an argument DIR\n\n"
        );
        assert_eq!(
            p(&["--include-path"]).unwrap_err().0,
            "Option error:\noption `--include-path' requires an argument DIR\n\n"
        );
    }

    /// Byte-for-byte against `agda --safe=1 --vim=2` (2.9.0).
    #[test]
    fn unexpected_argument_matches_getopt() {
        assert_eq!(
            p(&["--safe=1", "--vim=2"]).unwrap_err().0,
            "Option errors:\n\
             option `--safe' doesn't allow an argument\n\n\
             option `--vim' doesn't allow an argument\n\n"
        );
    }

    /// Byte-for-byte against `agda a.agda b.agda` (2.9.0).
    #[test]
    fn only_one_input_file() {
        assert_eq!(
            p(&["a.agda", "b.agda"]).unwrap_err().0,
            "only one input file allowed"
        );
    }

    #[test]
    fn verbose_accepts_both_forms() {
        let inv = ok(&["-v", "10", "-v", "tc.meta:20"]);
        assert_eq!(
            inv.agda.pragma_options.verbose.0,
            vec![(vec![], 10), (vec!["tc".to_owned(), "meta".to_owned()], 20)]
        );
        assert!(p(&["-v", "x"]).is_err());
    }

    /// `-vimpossible:10` and `-vwarning:1` appear verbatim on every `Succeed`
    /// command line, attached because the comment there says "BEWARE: no
    /// spaces allowed here".
    #[test]
    fn attached_verbose_keys_parse() {
        let inv = ok(&["-vimpossible:10", "-vwarning:1", "-v0"]);
        assert_eq!(
            inv.agda.pragma_options.verbose.0,
            vec![
                (vec!["impossible".to_owned()], 10),
                (vec!["warning".to_owned()], 1),
                (vec![], 0)
            ]
        );
    }

    #[test]
    fn help_argument_must_be_attached() {
        // `--help` with a following word: the word is the input file, as with
        // GetOpt's OptArg.
        let inv = ok(&["--help", "File.agda"]);
        assert_eq!(inv.agda.print_help, Some(Help::GeneralHelp));
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("File.agda")));
    }

    /// Checked against `agda --no-lib` (2.9.0): Agda's GetOpt does *not*
    /// abbreviate long names, it suggests.
    #[test]
    fn long_names_are_not_abbreviated() {
        let e = p(&["--no-lib"]).unwrap_err();
        assert_eq!(e.0, "Unrecognized option:\n--no-lib (did you mean --no-main ?)\n");
    }

    #[test]
    fn a_typo_is_suggested() {
        let e = p(&["--cubial"]).unwrap_err();
        assert!(e.0.contains("did you mean --cubical ?"), "{}", e.0);
    }

    /* --- stripRTS --------------------------------------------------------- */

    /// 8 cases in `agda/test` pass `+RTS … -RTS`; GHC eats them before Agda's
    /// `main`, so `ragda` must.
    #[test]
    fn rts_groups_are_stripped() {
        let inv = ok(&["+RTS", "-M10M", "-A1M", "-RTS", "--safe", "F.agda"]);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("F.agda")));
        let inv = ok(&["--safe", "+RTS", "-K200000", "-RTS", "F.agda"]);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("F.agda")));
    }

    #[test]
    fn double_dash_rts_ends_stripping() {
        let inv = ok(&["--RTS", "--vim", "F.agda"]);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("F.agda")));
    }

    /* --- the table -------------------------------------------------------- */

    /// Every long name `agda --print-options` and the backend sections of
    /// `agda --help` list must resolve.  These are the ones the test suite
    /// actually uses, plus a sample across every option group.
    #[test]
    fn the_real_flags_resolve() {
        for f in [
            "no-libraries",
            "no-default-libraries",
            "ignore-interfaces",
            "ignore-all-interfaces",
            "no-write-interfaces",
            "double-check",
            "no-double-check",
            "vim",
            "safe",
            "only-scope-checking",
            "without-K",
            "no-prop",
            "no-forcing",
            "no-main",
            "allow-unsolved-metas",
            "literate-markdown-only-agda-blocks",
            "library",
            "library-file",
            "build-library",
            "warning",
            "ghc",
            "compile",
            "ghc-flag",
            "ghc-dont-call-ghc",
            "js",
            "js-es6",
            "html",
            "latex",
            "dependency-graph",
            "dependency-graph-include",
            "count-clusters",
            "no-count-clusters",
            "cubical",
            "erased-cubical",
            "profile",
            "trace-imports",
            "colour",
            "color",
            "parallel",
            "syntactic-equality",
            "no-syntactic-equality",
            "termination-depth",
            "instance-search-depth",
            "inversion-max-depth",
            "print-options",
            "print-agda-dir",
            "transliterate",
            "unicode",
            "no-unicode",
        ] {
            assert!(lookup_long(f).is_some(), "--{f} is not in the table");
        }
    }

    /// Nothing before the parser may be attributed a flag we cannot honour,
    /// except `-W`, which really does reach the lexer.  This is the invariant
    /// that makes `--dump-tokens` usable on the test suite; see the module
    /// docs.
    #[test]
    fn only_the_warning_flag_reaches_the_lexer() {
        for name in all_long_names() {
            let Some(found) = lookup_long(&name) else {
                panic!("{name} is listed but does not resolve")
            };
            if let Effect::Unhonoured(stage, _) = found.effect {
                if stage <= Stage::Lex && stage != Stage::Read {
                    assert_eq!(
                        found.long, "warning",
                        "--{name} claims to affect {:?}, which would break --dump-tokens",
                        stage
                    );
                }
            }
        }
    }

    /// The table is the size the reference binary says it is.
    ///
    /// `agda --print-options | grep '^--' | sed 's/=.*//' | sort -u` is 172
    /// names; the backend sections of `agda --help` add 24 more that
    /// `--print-options` omits (`standardOptions` does not include backends);
    /// `deadStandardOptions ++ deadPragmaOptions` add 11; and 7 are ours.
    /// `--print-options` on *this* binary prints exactly the union, and
    /// `comm` against the reference binary's list is empty in the
    /// agda-has-it-we-do-not direction.
    #[test]
    fn the_table_has_every_name_exactly_once() {
        let names = all_long_names();
        let mut sorted = names.clone();
        sorted.sort();
        sorted.dedup();
        assert_eq!(sorted.len(), names.len(), "a long name appears twice");
        // 66 pairs, 132 names.  Was 63: `--erased-funext`,
        // `--erased-propext` and `--erased-quotients` were missing, which
        // `crate::pragma` turned into a false `[OptionError]` on
        // `test/Succeed/Quotient.agda`.  The six extra names are the three
        // plus the three `--no-` twins `lookup_long` derives, and only the
        // three positive ones are in `agda --print-options`; hence the
        // `+ 3` rather than `+ 6` below.
        assert_eq!(PRAGMA_PAIRS.len(), 66);
        assert_eq!(DEAD.len(), 11);
        assert_eq!(names.len(), 172 + 24 + 11 + 7 + 6, "the table changed size");
    }

    /// [`PRAGMA_DEFAULT_ON`] and [`PRINTING_PRAGMAS`] may only name pragma
    /// pairs.  A typo in either would silently stop excusing a flag — or,
    /// far worse, silently start excusing one — so the names are pinned to
    /// the table they annotate.
    #[test]
    fn the_pragma_annotations_name_real_pairs() {
        for n in PRAGMA_DEFAULT_ON {
            assert!(PRAGMA_PAIRS.contains(n), "--{n} is not a pragma pair");
        }
        for n in PRINTING_PRAGMAS {
            assert!(PRAGMA_PAIRS.contains(n), "--{n} is not a pragma pair");
        }
        let mut d = PRAGMA_DEFAULT_ON.to_vec();
        d.sort_unstable();
        d.dedup();
        assert_eq!(d.len(), PRAGMA_DEFAULT_ON.len());
        let mut p = PRINTING_PRAGMAS.to_vec();
        p.sort_unstable();
        p.dedup();
        assert_eq!(p.len(), PRINTING_PRAGMAS.len());
    }

    /// `unsafePragmaOptions`, transcribed from `Base.hs:848`.
    ///
    /// Spelled as the *flag*, so `--no-positivity-check` and
    /// `--no-termination-check` appear in the polarity that is unsafe and
    /// `--positivity-check` in the polarity that is not.
    const UNSAFE_FLAGS: &[&str] = &[
        "allow-unsolved-metas",
        "allow-incomplete-matches",
        "no-positivity-check",
        "no-termination-check",
        "type-in-type",
        "omega-in-omega",
        "sized-types",
        "injective-type-constructors",
        "irrelevant-projections",
        "experimental-irrelevance",
        "rewriting",
        "local-rewriting",
        "cumulativity",
        "allow-exec",
        "no-load-primitives",
        "large-indices",
        "flat-split",
        "cubical-compatible",
    ];

    /// **Not one member of `unsafePragmaOptions` may be excused.**
    ///
    /// `Base.hs:848` is the list of flags that make `agda` accept programs it
    /// would otherwise reject, and it is the list `--safe` refuses.  Excusing
    /// one — resolving it to [`Effect::Vacuous`] — would be this crate quietly
    /// adopting a leniency it has not implemented, which is the single failure
    /// mode the `Effect` table exists to prevent.
    ///
    /// # Why this is no longer "must be `Unhonoured`"
    ///
    /// It used to be, and `--allow-unsolved-metas` and `--type-in-type` now
    /// resolve to [`Effect::Honoured`] instead.  That is a weaker assertion
    /// and it is deliberate, because the two cases are not the same thing:
    ///
    /// * `Vacuous` says "obeying this and ignoring it are the same
    ///   computation".  For a member of `unsafePragmaOptions` that statement
    ///   is *false by definition* — the list is exactly the flags that change
    ///   what is accepted — so it is always a bug and stays banned.
    /// * `Honoured` says "this build does what `agda` does with it".  That is
    ///   a claim about an implementation, not an excuse, and it is what
    ///   porting the option means.
    ///
    /// So the ban stands and the exceptions are enumerated: a flag may only
    /// leave the `Unhonoured` bucket by being listed in [`PRAGMA_HONOURED`]
    /// with its upstream citation, which
    /// `every_honoured_pragma_cites_upstream` then checks.  A third one
    /// appearing here without a row there does not compile past this test.
    #[test]
    fn no_unsafe_pragma_option_is_excused() {
        for n in UNSAFE_FLAGS {
            let f = lookup_long(n).unwrap_or_else(|| panic!("--{n} must resolve"));
            assert!(
                !matches!(f.effect, Effect::Vacuous(_)),
                "--{n} is in unsafePragmaOptions and may never be excused as \
                 Vacuous; it resolved to {:?}",
                f.effect
            );
            if matches!(f.effect, Effect::Honoured) {
                let as_pair = PRAGMA_HONOURED.iter().any(|(b, p, _)| {
                    let flag = if *p { (*b).to_owned() } else { format!("no-{b}") };
                    flag == *n
                });
                let as_single = UNSAFE_HONOURED_NOT_A_PAIR.iter().any(|(b, _)| b == n);
                assert!(
                    as_pair || as_single,
                    "--{n} is in unsafePragmaOptions and is Honoured, but has no \
                     row in PRAGMA_HONOURED or UNSAFE_HONOURED_NOT_A_PAIR saying \
                     on what authority"
                );
            }
        }
    }

    /// The members of `unsafePragmaOptions` that are honoured, pinned by name.
    ///
    /// Separate from the test above so that the list of flags this build has
    /// adopted a leniency for is one grep away and changing it is a visible
    /// diff, not a side effect of editing a table.
    ///
    /// Three of the four are leniencies — upstream accepts more with them on.
    /// `--cubical-compatible` is **not**: it implies `--without-K` and adds
    /// obligations, so ignoring it could only over-reject.  It is a member of
    /// `unsafePragmaOptions` for the *combination* `--cubical=compatible and
    /// --with-K` (`Base.hs:863`), which this build refuses with the same
    /// `[SafeFlagPragma]` body `agda` 2.9.0 prints.  See its row in
    /// [`PRAGMA_HONOURED`].
    #[test]
    fn only_the_named_unsafe_flags_are_honoured() {
        let honoured: Vec<&str> = UNSAFE_FLAGS
            .iter()
            .copied()
            .filter(|n| matches!(lookup_long(n).unwrap().effect, Effect::Honoured))
            .collect();
        assert_eq!(
            honoured,
            [
                "allow-unsolved-metas",
                "type-in-type",
                "omega-in-omega",
                "cubical-compatible"
            ]
        );
    }

    /// Every row of [`PRAGMA_HONOURED`] and [`PRAGMA_REFUSED_BECAUSE`] names a
    /// real pragma pair and carries a non-empty justification.
    ///
    /// The justification is the point of both tables: a row of the first is a
    /// behaviour this build has adopted and a row of the second is a claim
    /// about which upstream function is missing.  Neither is worth having
    /// without a citation, and a typo in the name would silently do nothing.
    #[test]
    fn every_honoured_pragma_cites_upstream() {
        for (n, _, why) in PRAGMA_HONOURED {
            assert!(PRAGMA_PAIRS.contains(n), "--{n} is not a pragma pair");
            assert!(why.len() > 40, "--{n} needs a real citation, not {why:?}");
        }
        for (n, _, why) in PRAGMA_REFUSED_BECAUSE {
            assert!(PRAGMA_PAIRS.contains(n), "--{n} is not a pragma pair");
            assert!(why.len() > 40, "--{n} needs a real reason, not {why:?}");
        }
        // The non-pair table carries the same obligation: a real flag and a
        // real citation.  It may *not* name a pragma pair — one of those
        // belongs in `PRAGMA_HONOURED`, where the polarity is recorded.
        for (n, why) in UNSAFE_HONOURED_NOT_A_PAIR {
            assert!(lookup_long(n).is_some(), "--{n} must resolve");
            assert!(
                !PRAGMA_PAIRS.contains(n),
                "--{n} is a pragma pair and belongs in PRAGMA_HONOURED"
            );
            assert!(why.len() > 40, "--{n} needs a real citation, not {why:?}");
        }
        // No flag may be in both, in the same polarity.
        for (n, p, _) in PRAGMA_HONOURED {
            assert!(
                !PRAGMA_REFUSED_BECAUSE.iter().any(|(m, q, _)| m == n && q == p),
                "--{n} is both honoured and refused"
            );
        }
    }

    /// The gate message no longer claims there is no type checker.
    ///
    /// That claim was false and it was the single most common line in a
    /// `Succeed` census: 263 of 1994 files reported it.  This pins the
    /// correction so that reintroducing the wording is a test failure.
    #[test]
    fn no_gate_message_says_there_is_no_type_checker() {
        let bad = "no type checker";
        for n in all_long_names() {
            if let Some(Effect::Unhonoured(_, detail)) = lookup_long(&n).map(|f| f.effect) {
                assert!(
                    !detail.contains(bad),
                    "--{n} still says {bad:?}: {detail}"
                );
            }
        }
    }

    /// The excused flags are excused, and their opposites are not.
    ///
    /// One case from each arm of [`pragma_effect`], plus the pair that shows
    /// the rule is about the *polarity* and not the name.
    #[test]
    fn the_status_quo_is_free_and_the_change_is_not() {
        let vacuous = |n: &str| matches!(lookup_long(n).unwrap().effect, Effect::Vacuous(_));
        let gated = |n: &str| matches!(lookup_long(n).unwrap().effect, Effect::Unhonoured(..));
        // Default on: asking for it is free, turning it off is not.
        assert!(vacuous("copatterns"));
        assert!(gated("no-copatterns"));
        assert!(vacuous("termination-check"));
        assert!(gated("no-termination-check"));
        assert!(vacuous("universe-polymorphism"));
        // `--no-universe-polymorphism` used to be `gated` here.  It is now
        // [`Effect::Honoured`]: all three of `hasUniversePolymorphism`'s
        // type-checking readers are ported (see its `PRAGMA_HONOURED` row),
        // and the flag's whole effect is to *reject*, so the pairing that
        // keeps the two honest is no longer a `gated` assertion but
        // `scripts/universe-polymorphism-oracle.sh`'s
        // `RejInferSetLevel`/`AccInferSet` pair: one body, one argument
        // apart, `[NeedOptionUniversePolymorphism]` and exit 0, matching
        // `agda` 2.9.0 both ways.  Asserting `Honoured` rather than deleting
        // the line, so that a revert has to come here and say so.
        assert!(matches!(
            lookup_long("no-universe-polymorphism").unwrap().effect,
            Effect::Honoured
        ));
        // Default off: the same, the other way round.
        assert!(vacuous("no-rewriting"));
        assert!(gated("rewriting"));
        assert!(vacuous("no-erasure"));
        assert!(gated("erasure"));
        // Printing: free either way.
        assert!(vacuous("show-implicit"));
        assert!(vacuous("no-show-implicit"));
        assert!(vacuous("show-irrelevant"));
        // The two hand-argued entries.
        assert!(vacuous("exact-split"));
        assert!(vacuous("no-exact-split"));
        assert!(vacuous("with-K"));
        // `--without-K` used to be `gated` here, and the pairing with
        // `vacuous("with-K")` is *why* it can stop being: `--with-K` asks for
        // the default, and the entry that could take the default away is this
        // one.  It is now [`Effect::Honoured`] — the termination masks it
        // named are ported (`termination::term_check::masks`) — so the row
        // that keeps the two honest is no longer a `gated` assertion but
        // `scripts/term-mask-oracle.sh`'s `RejVarArgNoK`/`AccVarArgWithK`
        // pair: one file, one flag, exit 42 and exit 0, matching `agda`
        // 2.9.0 both ways.  Asserting `Honoured` rather than deleting the
        // line, so that a revert has to come here and say so.
        assert!(matches!(
            lookup_long("without-K").unwrap().effect,
            Effect::Honoured
        ));
    }

    /// The premise that makes `--no-erased-matches` and `--no-flat-split`
    /// safe to leave unread, asserted rather than commented.
    ///
    /// `cubicalCompatibleFlag`, `cubicalFlag` and `withoutKFlag`
    /// (`Base.hs:1184`, `:1204`, `:1216`) each set `_optFlatSplit` and
    /// `_optErasedMatches` to `setDefault False` alongside their own field.
    /// `crate::options` transcribes all three faithfully
    /// (`agda_driver::interaction::options::base::flags`), and the two
    /// accessors exist and are read — but only by the *infective-option*
    /// bookkeeping in [`crate::imports`], never by the type checker.  Their
    /// upstream type-checker readers are:
    ///
    ///   * `optErasedMatches` at `Coverage.hs:1377`, in a guard that also
    ///     requires `not (usableQuantity t)` — an **erased** split variable,
    ///     which needs `--erasure`;
    ///   * `optFlatSplit` at `Monad/Modality.hs:149` (`splittableCohesion`,
    ///     called from `Rules/LHS.hs:1317` and `:1370`), and only for
    ///     cohesion `Flat`, which needs `--cohesion` or `--flat-split`.
    ///
    /// Neither is ported, and neither has to be **while all three of those
    /// options are refused**.  That is the whole of the argument, and it is a
    /// statement about *this table*, not about the type checker: the day
    /// `--erasure`, `--cohesion` or `--flat-split` becomes
    /// [`Effect::Honoured`], a file that passes one of them reaches
    /// `coverage::split` / `rules::lhs::split_con` with no reader for the
    /// restriction `--cubical-compatible` just imposed, and that is a wrong
    /// accept.  So the gate is asserted here: closing one of these three
    /// fails this test, and the failure names the reader to port.
    ///
    /// See the long comment above [`PRAGMA_HONOURED`]'s
    /// `cubical-compatible` row, which this test is the executable half of.
    #[test]
    fn the_flags_that_make_the_unread_restrictions_vacuous_are_still_gated() {
        for n in ["erasure", "cohesion", "flat-split"] {
            assert!(
                matches!(lookup_long(n).unwrap().effect, Effect::Unhonoured(..)),
                "--{n} is no longer gated.  `--cubical-compatible`, `--cubical` and \
                 `--without-K` all set --no-flat-split and --no-erased-matches, and \
                 nothing in this port reads either.  Port the reader \
                 (Coverage.hs:1377 for erased matches; Monad/Modality.hs:149's \
                 splittableCohesion, called at Rules/LHS.hs:1317 and :1370, for \
                 flat split) before opening this flag."
            );
        }
        // And the two restrictions themselves stay free to *ask* for, because
        // asking for them is asking for what this build already does.
        // The two restrictions themselves, written explicitly, land on
        // opposite sides of [`pragma_effect`] — and both answers are right:
        //
        //   * `_optErasedMatches` defaults to `Value True`, so
        //     `--no-erased-matches` *changes* the collapsed value and is
        //     gated.  It has to be: it is the flag that can take `--with-K`'s
        //     vacuity away (see the `with-K` row).
        //   * `_optFlatSplit` defaults to `Value False`, so `--no-flat-split`
        //     asks for the value every accessor already collapses to and is
        //     free.
        //
        // What neither of these covers is the *implied* setting — the
        // `setDefault False` inside `cubicalCompatibleFlag` and friends, which
        // writes no option word and so passes no gate.  That is the residual
        // hole the loop above closes.
        assert!(
            matches!(
                lookup_long("no-erased-matches").unwrap().effect,
                Effect::Unhonoured(..)
            ),
            "--no-erased-matches is no longer gated, and nothing reads it"
        );
        assert!(
            matches!(
                lookup_long("no-flat-split").unwrap().effect,
                Effect::Vacuous(_)
            ),
            "--no-flat-split should be free: --flat-split is off by default here"
        );
    }

    /// Every `pragmaFlag` name in `Agda/Interaction/Options/Base.hs` is in
    /// [`PRAGMA_PAIRS`].  The three that were not are named in the comment
    /// there; this pins the ones whose spelling is irregular, because those
    /// are the ones a transcription drops.
    #[test]
    fn the_irregular_pragma_flags_are_present() {
        for n in ["erased-funext", "erased-propext", "erased-quotients"] {
            assert!(
                lookup_long(n).is_some(),
                "--{n} is a pragmaFlag upstream and must resolve"
            );
        }
    }

    #[test]
    fn removed_options_use_agdas_message() {
        assert_eq!(
            p(&["--sharing"]).unwrap_err().0,
            "Option --sharing has been removed (in favor of the Agda abstract machine)"
        );
        // `unwords` with an empty remark leaves a trailing space, and upstream
        // does not trim it.
        assert_eq!(
            p(&["--no-sort-comparison"]).unwrap_err().0,
            "Option --no-sort-comparison has been removed "
        );
    }

    #[test]
    fn renamed_options_are_accepted_and_recorded() {
        let inv = ok(&["--overlapping-instances"]);
        assert_eq!(inv.ragda.unhonoured.len(), 1);
        assert!(inv.ragda.unhonoured[0]
            .flag
            .contains("backtracking-instance-search"));
    }

    /* --- accepting is not honouring --------------------------------------- */

    /// The real `Succeed` command line, verbatim from
    /// `agda/test/Succeed/Tests.hs` plus `Utils.hs`.  It must parse, and none
    /// of it may stop a token dump.
    #[test]
    fn the_real_succeed_command_line_parses() {
        let inv = ok(&[
            "-v0",
            "-itest/Succeed",
            "-itest/",
            "test/Succeed/Nat.agda",
            "-vimpossible:10",
            "-vwarning:1",
            "--double-check",
            "--ghc-flag=-outputdir=/tmp/x",
            "--no-libraries",
            "--ignore-interfaces",
            "--vim",
        ]);
        assert_eq!(
            inv.agda.input_file,
            Some(PathBuf::from("test/Succeed/Nat.agda"))
        );
        assert_eq!(inv.agda.include_paths.len(), 2);
        assert!(!inv.agda.use_libs);
        // `--double-check` and `--ghc-flag` are type-checker and backend
        // options; `--vim` is a scope-checker one.  None of them can change a
        // token stream.
        assert!(inv.first_unhonoured_upto(Stage::Lex).is_none());
        assert!(inv.first_unhonoured_upto(Stage::Parse).is_none());
        assert!(inv.first_unhonoured_upto(Stage::ScopeCheck).is_some());
    }

    /// `-W` is recorded against `TypeCheck`, not `Lex`.
    ///
    /// It used to stop the lexer, on the grounds that `-Werror` changes how a
    /// parse warning is reported.  What that actually bought was fifteen
    /// `test/Fail` goldens dying before anything could raise a warning at all;
    /// see the `-W` entry in [`SPECS`] for why `TypeCheck` is both later *and*
    /// still sound.  A `--dump-tokens` under `-Werror` now produces the tokens.
    #[test]
    fn dash_w_is_recorded_against_type_checking_and_lets_a_token_dump_out() {
        let inv = ok(&["-Werror", "--dump-tokens", "F.agda"]);
        assert!(inv.first_unhonoured_upto(Stage::Lex).is_none());
        assert!(inv.first_unhonoured_upto(Stage::ScopeCheck).is_none());
        let u = inv
            .first_unhonoured_upto(Stage::TypeCheck)
            .expect("-W is recorded");
        assert_eq!(u.flag, "-W");
        assert_eq!(u.stage, Stage::TypeCheck);
        // And the argument is kept, because `-WnoX` decides what `-Werror`
        // may promote.  See `PragmaOptions::warning_words`.
        assert_eq!(inv.agda.pragma_options.warning_words, ["error"]);
        assert!(inv.agda.pragma_options.warn_to_error);
    }

    #[test]
    fn the_earliest_unhonoured_flag_is_the_one_reported() {
        let inv = ok(&["--double-check", "--vim", "--safe"]);
        let u = inv.first_unhonoured_upto(Stage::TypeCheck).unwrap();
        assert_eq!(u.stage, Stage::ScopeCheck);
    }

    #[test]
    fn vacuous_flags_are_not_recorded() {
        let inv = ok(&["--ignore-interfaces", "--no-write-interfaces", "--transliterate"]);
        assert!(inv.ragda.unhonoured.is_empty());
    }

    #[test]
    fn honoured_flags_are_not_recorded() {
        let inv = ok(&["--no-libraries", "-i.", "-v0", "--dump-tokens"]);
        assert!(inv.ragda.unhonoured.is_empty());
    }

    /* --- argument validation ---------------------------------------------- */

    #[test]
    fn numeric_arguments_are_validated_even_when_not_honoured() {
        assert!(p(&["--termination-depth=3"]).is_ok());
        assert!(p(&["--termination-depth=x"]).is_err());
        assert!(p(&["--instance-search-depth=x"]).is_err());
        assert!(p(&["--parallel=2"]).is_ok());
        assert!(p(&["--parallel"]).is_ok());
        assert!(p(&["--parallel=x"]).is_err());
    }

    /// Byte-for-byte against `agda --cubical=` and `agda --trace-imports=`
    /// (2.9.0).
    #[test]
    fn enumerated_arguments_are_validated() {
        assert!(p(&["--cubical"]).is_ok());
        assert!(p(&["--cubical=erased"]).is_ok());
        assert_eq!(
            p(&["--cubical="]).unwrap_err().0,
            "Cubical variant can be omitted or one of {compatible, no-glue, erased, full}."
        );
        assert_eq!(
            p(&["--trace-imports="]).unwrap_err().0,
            "unknown printing option . Please specify a number."
        );
        assert!(p(&["--trace-imports=2"]).is_ok());
    }

    #[test]
    fn colour_always_is_recorded_but_auto_is_not() {
        let inv = ok(&["--colour=auto"]);
        assert!(inv.ragda.unhonoured.is_empty());
        let inv = ok(&["--color=never"]);
        assert_eq!(inv.agda.diagnostics_colour, DiagnosticsColours::NeverColour);
        let inv = ok(&["--colour=always"]);
        assert_eq!(inv.ragda.unhonoured.len(), 1);
        assert!(p(&["--colour=sometimes"]).is_err());
    }

    #[test]
    fn emacs_mode_validates_its_command() {
        assert!(p(&["--emacs-mode=setup"]).is_ok());
        assert!(p(&["--emacs-mode=nonsense"]).is_err());
    }

    /* --- ragda-only ------------------------------------------------------- */

    #[test]
    fn dumps_are_exclusive() {
        assert!(p(&["--dump-tokens", "--dump-tokens"]).is_ok());
        assert!(p(&["--dump-tokens", "--dump-cst"]).is_err());
    }

    #[test]
    fn max_heap_must_be_a_positive_number() {
        assert_eq!(
            p(&["--max-heap-mb=512"]).unwrap().ragda.max_heap_mb,
            Some(512)
        );
        assert!(p(&["--max-heap-mb=0"]).is_err());
        assert!(p(&["--max-heap-mb=lots"]).is_err());
    }

    /// The harness spells the flag exactly once, in `crate::conformance::FLAG`;
    /// the option table has to agree with it or the handshake is unreachable.
    #[test]
    fn conformance_capabilities_is_spelled_as_the_harness_calls_it() {
        let flag = crate::conformance::FLAG;
        let name = flag.trim_start_matches('-');
        assert_eq!(lookup_long(name).map(|f| f.long), Some(name));
        assert!(ok(&[flag]).ragda.conformance_capabilities);
        // It takes no argument and does not swallow the next word.
        let inv = ok(&[flag, "File.agda"]);
        assert!(inv.ragda.conformance_capabilities);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("File.agda")));
        // Absent by default.
        assert!(!ok(&["File.agda"]).ragda.conformance_capabilities);
    }

    /* --- the distance metric ---------------------------------------------- */

    #[test]
    fn edit_distance_is_the_restricted_variant() {
        assert_eq!(edit_distance("safe", "safe"), 0);
        assert_eq!(edit_distance("safe", "cafe"), 1);
        assert_eq!(edit_distance("ab", "ba"), 1);
        // True Damerau-Levenshtein would say 2.
        assert_eq!(edit_distance("ca", "abc"), 3);
    }
}

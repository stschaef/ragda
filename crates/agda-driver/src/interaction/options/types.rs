//! Mirrors `Agda.Interaction.Options.Types`: the two option records,
//! [`CommandLineOptions`] and [`PragmaOptions`], and the small enumerations
//! they are built from.
//!
//! This is a "boot" module upstream (to avoid a cyclic module dependency
//! between `Options` and the type checker); here it just holds the plain
//! data, with the collapsed/implied-default accessor logic living in
//! [`super::base`], matching where `Agda.Interaction.Options.Base` defines
//! it.
//!
//! # Deviation from the Haskell original
//!
//! * Record fields drop the `opt`/`_opt` prefix (the "type prefix" rule in
//!   `PORTING.md`'s naming table): `optProgramName` becomes `program_name`,
//!   `_optShowImplicit` becomes `show_implicit`. Both records' fields are
//!   `pub`: Haskell hides the `PragmaOptions` fields behind lenses
//!   (`lensOptShowImplicit` etc.) purely so a functional update can go
//!   through one `Lens'`; Rust's `..Default::default()` struct-update syntax
//!   and `&mut` fields give the same ergonomics without the indirection, so
//!   the ~70 `lensOptXxx` pass-through lenses are not ported as separate
//!   functions. The lenses that carry real *logic* beyond plain field access
//!   (the `optXxx` collapsed/implied accessors, e.g. `optErasure` also being
//!   true when `optEraseRecordParameters` is) are ported as methods in
//!   `super::base`, because that is where the logic — not just the storage
//!   — genuinely lives.
//! * `Cubical`, `UnicodeOrAscii` (`Agda.Syntax.Common`/
//!   `Agda.Syntax.Concrete.Glyph`) and `CutOff` (`Agda.Termination.CutOff`)
//!   canonically belong to `agda-syntax`/`agda-tc`, neither of which this
//!   crate owns and neither of which currently wires up the files that
//!   already define matching types. They are redefined here, byte-for-byte
//!   compatible with their upstream Rust counterparts, so this crate can
//!   compile and be tested independently; when the real ones are wired in,
//!   delete these three and repoint the `use`s.
//! * `FilePath` (`= String` in Haskell) becomes [`std::path::PathBuf`].
//! * `LibName`/`ExeName` (`Agda.Interaction.Library`, not ported) become
//!   plain `String`; `optLibraries`/`optTrustedExecutables` are therefore
//!   `Vec<String>`/`BTreeMap<String, PathBuf>` rather than using the parsed
//!   library-name types upstream.
//! * `TopLevelModuleName` (used only in the *type* of `optPrintHelp`'s
//!   sibling machinery upstream, not here) does not appear; nothing in this
//!   module needs it.
//! * Haskell's arbitrary-precision `Integer` (`optTraceImports`) and boxed
//!   `Int` (`_optInstanceSearchDepth`, `_optInversionMaxDepth`,
//!   `_optSyntacticEquality`) become `i64`: every value these fields can
//!   actually hold (a trace-import verbosity level, a search depth, a fuel
//!   count) fits comfortably, and `i64` halves the field's size versus a
//!   boxed bignum with no behavioural change for any input a human would
//!   pass on a command line.

use std::collections::BTreeMap;
use std::path::PathBuf;

use agda_utils::AbsolutePath;
use agda_utils::Trie;

use super::help::Help;
use super::profile_options::ProfileOptions;
use super::warnings::WarningMode;
use super::with_default::{Boolean, IsBool, WithDefault};

/* -------------------------------------------------------------------------- */
/* Deviation stand-ins: Cubical, UnicodeOrAscii, CutOff                       */
/* -------------------------------------------------------------------------- */

/// Which variant of Cubical Agda is enabled. `Agda.Syntax.Common.Cubical`.
///
/// See the module deviation note: this mirrors `agda_syntax::common::basics::Cubical`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cubical {
    CWithoutGlue,
    CErased,
    CFull,
}

impl Cubical {
    /// The flag spelling used in error/warning messages. `cubicalOptionString`.
    pub fn option_string(self) -> &'static str {
        match self {
            Cubical::CWithoutGlue => "--cubical=no-glue",
            Cubical::CErased => "--cubical=erased",
            Cubical::CFull => "--cubical[=full]",
        }
    }
}

/// Whether the pretty-printer may emit Unicode glyphs.
/// `Agda.Syntax.Concrete.Glyph.UnicodeOrAscii`.
///
/// See the module deviation note: this mirrors `agda_syntax::concrete::glyph::UnicodeOrAscii`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnicodeOrAscii {
    /// Unicode characters are allowed. Corresponds to `true`.
    UnicodeOk,
    /// Stick to ASCII. Corresponds to `false`.
    AsciiOnly,
}

impl Boolean for UnicodeOrAscii {
    fn from_bool(b: bool) -> Self {
        if b { UnicodeOrAscii::UnicodeOk } else { UnicodeOrAscii::AsciiOnly }
    }
}

impl IsBool for UnicodeOrAscii {
    fn to_bool(&self) -> bool {
        matches!(self, UnicodeOrAscii::UnicodeOk)
    }
}

/// Cut off structural order comparison at some depth in the termination
/// checker. `Agda.Termination.CutOff.CutOff`.
///
/// **This is `agda_tc::termination::CutOff`, not a copy of it.**  It used to
/// be a stand-in — see the module deviation note, which said "when the real
/// ones are wired in, delete these and repoint the `use`s" — and the cost of
/// leaving it a stand-in was exact: `--termination-depth` was parsed into a
/// `CutOff` that no termination checker could read, because the two types were
/// unrelated and `CutOff` appeared nowhere in `agda-tc` outside
/// `src/termination/`.  `agda-driver` already depends on `agda-tc`, so the
/// re-export costs nothing and makes `opt_termination_depth` a value
/// `TerminationPolicy::cut_off` can take directly.
///
/// The payload is a `u32` rather than an `Int`; see that type's own deviation
/// note (upstream rejects a negative depth dynamically, in `fromInteger`).
pub use agda_tc::termination::{CutOff, DEFAULT_CUT_OFF};

/* -------------------------------------------------------------------------- */
/* Verbosity                                                                  */
/* -------------------------------------------------------------------------- */

pub type VerboseKey = String;
/// A single dot/colon-separated component of a [`VerboseKey`], e.g. `"tc"` in
/// `"tc.conv.term:20"`. `VerboseKeyItem = String1` upstream (non-empty);
/// non-emptiness is not enforced here (deviation — see module docs on
/// dropping `agda_utils::List1::String1`, which does not exist yet either).
pub type VerboseKeyItem = String;
pub type VerboseLevel = i32;

/// A trie from dotted verbosity keys to levels, wrapping [`Trie`] with an
/// *extensional* [`PartialEq`] (comparing [`Trie::to_list`] output).
///
/// `agda_utils::trie`'s own docs explain why `Trie` deliberately has no
/// derived `PartialEq`: `delete`/`adjust` can leave behind a structurally
/// different but extensionally identical trie (an empty child node where
/// there used to be a value), so a derived, structural `Eq` would call two
/// tries unequal even though every [`Trie::lookup`] agrees. `PragmaOptions`
/// needs `Eq` (for [`super::base::recheck_because_pragma_options_changed`]
/// and general testing) at the *value* level Agda's own `deriving (Eq)` on
/// `PragmaOptions` gets from `Data.Map`'s properly extensional `Eq`
/// instance — this wrapper is how that is recovered without weakening
/// `Trie` itself.
#[derive(Clone, Debug, Default)]
pub struct VerbosityTrie(pub Trie<VerboseKeyItem, VerboseLevel>);

impl PartialEq for VerbosityTrie {
    fn eq(&self, other: &Self) -> bool {
        self.0.to_list() == other.0.to_list()
    }
}

/// A verbosity setting: `None` when no `-v`/`--verbose` flag has been given
/// at all (the fast, common case upstream optimises for); otherwise a trie
/// from dotted verbosity keys to levels. `Verbosity = Strict.Maybe (Trie
/// VerboseKeyItem VerboseLevel)`.
pub type Verbosity = Option<VerbosityTrie>;

/* -------------------------------------------------------------------------- */
/* Small enumerations                                                        */
/* -------------------------------------------------------------------------- */

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConfluenceCheck {
    LocalConfluenceCheck,
    GlobalConfluenceCheck,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DiagnosticsColours {
    AlwaysColour,
    NeverColour,
    AutoColour,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Parallelism {
    Sequential,
    /// `Parallel Nothing` means "auto" (as many cores as available).
    Parallel(Option<usize>),
}

/// If several `--emacs-mode` commands are given, they run in this order
/// (`Agda.Interaction.Options.Types.EmacsModeCommand`'s `Ord` instance, which
/// is declaration order).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum EmacsModeCommand {
    EmacsModeCompile,
    EmacsModeSetup,
    EmacsModeLocate,
}

/// Is an option infective (must propagate from an import to the importer) or
/// coinfective (must propagate from the importer to its imports)?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InfectiveCoinfective {
    Infective,
    Coinfective,
}

/// `--version` vs `--numeric-version` (last one given wins).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PrintAgdaVersion {
    PrintAgdaVersion,
    PrintAgdaNumericVersion,
}

/* -------------------------------------------------------------------------- */
/* CommandLineOptions                                                         */
/* -------------------------------------------------------------------------- */

/// Every option settable from the command line (a superset of
/// [`PragmaOptions`], which nests inside as `pragma_options`).
/// `CommandLineOptions` (constructor `Options`).
#[derive(Clone, Debug)]
pub struct CommandLineOptions {
    pub program_name: String,
    pub input_file: Option<PathBuf>,
    pub include_paths: Vec<PathBuf>,
    /// The list should not contain duplicates.
    pub absolute_include_paths: Vec<AbsolutePath>,
    pub libraries: Vec<String>,
    /// Use this instead of `~/.agda/libraries`, if given.
    pub override_libraries_file: Option<PathBuf>,
    /// Use `~/.agda/defaults`.
    pub default_libs: bool,
    /// Look for `.agda-lib` files.
    pub use_libs: bool,
    /// Configure notifications about imported modules.
    pub trace_imports: i64,
    /// Names of trusted executables mapped to absolute paths.
    pub trusted_executables: BTreeMap<String, PathBuf>,

    // Setup and printing.
    pub print_agda_data_dir: bool,
    pub print_agda_app_dir: bool,
    /// Print all options as a simple list (for bash completion).
    pub print_options: bool,
    pub print_version: Option<PrintAgdaVersion>,
    pub print_help: Option<Help>,
    /// `--build-library`: build all modules included by the `.agda-lib` file.
    pub build_library: bool,
    /// Force Agda to self-setup at startup.
    pub setup: bool,
    /// Emacs mode administration subcommands; can be given several times, so
    /// they accumulate in a set.
    pub emacs_mode: std::collections::BTreeSet<EmacsModeCommand>,

    /// Agda REPL (`-I`).
    pub interactive: bool,
    /// `--interaction` mode (for the Emacs mode).
    pub ghci_interaction: bool,
    /// `--interaction-json` mode.
    pub json_interaction: bool,
    /// Exit if an interactive command fails.
    pub exit_on_error: bool,
    /// In the absence of a path the project root is used.
    pub compile_dir: Option<PathBuf>,
    pub generate_vim_file: bool,
    pub ignore_interfaces: bool,
    pub ignore_all_interfaces: bool,
    pub write_interfaces: bool,
    pub pragma_options: PragmaOptions,
    /// Should the top-level module only be scope-checked, not type-checked?
    pub only_scope_checking: bool,
    /// Should unsupported code points be transliterated on stdout/stderr?
    pub transliterate: bool,
    pub diagnostics_colour: DiagnosticsColours,
    /// In literate Markdown/Typst, only treat ` ```agda ` blocks as code.
    pub md_only_agda_blocks: bool,
    /// Should imports be type-checked in parallel?
    pub parallel_checking: Parallelism,
}

/* -------------------------------------------------------------------------- */
/* PragmaOptions                                                              */
/* -------------------------------------------------------------------------- */

/// Options that can additionally be set from an `{-# OPTIONS ... #-}` pragma.
/// `PragmaOptions`.
///
/// Boolean-ish fields use [`WithDefault<T, D>`] so that "the user left this
/// at its default" and "the user explicitly chose the default value" remain
/// distinguishable — see `super::with_default` — which matters for options
/// implied by other options (e.g. `--cubical` implies `--without-K`, but
/// must not override an explicit `--with-K`).
#[derive(Clone, PartialEq, Debug)]
pub struct PragmaOptions {
    pub show_implicit: WithDefault<bool, false>,
    /// Show generalized parameters in Pi types.
    pub show_generalized: WithDefault<bool, true>,
    pub show_irrelevant: WithDefault<bool, false>,
    pub use_unicode: WithDefault<UnicodeOrAscii, true>,
    pub verbose: Verbosity,
    pub profiling: ProfileOptions,
    pub irrelevance: WithDefault<bool, true>,
    pub prop: WithDefault<bool, false>,
    pub level_universe: WithDefault<bool, false>,
    pub two_level: WithDefault<bool, false>,
    pub allow_unsolved: WithDefault<bool, false>,
    pub allow_incomplete_match: WithDefault<bool, false>,
    pub positivity_check: WithDefault<bool, true>,
    pub termination_check: WithDefault<bool, true>,
    /// Cut off structural order comparison at some depth in the termination
    /// checker.
    pub termination_depth: CutOff,
    pub universe_check: WithDefault<bool, true>,
    pub omega_in_omega: WithDefault<bool, false>,
    pub cumulativity: WithDefault<bool, false>,
    pub sized_types: WithDefault<bool, false>,
    pub guardedness: WithDefault<bool, false>,
    pub injective_type_constructors: WithDefault<bool, false>,
    pub universe_polymorphism: WithDefault<bool, true>,
    /// Off by default since 2.5.4 (issue #2170).
    pub irrelevant_projections: WithDefault<bool, false>,
    /// Irrelevant levels, irrelevant data matching.
    pub experimental_irrelevance: WithDefault<bool, false>,
    pub without_k: WithDefault<bool, false>,
    pub cubical_compatible: WithDefault<bool, false>,
    /// Allow definitions by copattern matching?
    pub copatterns: WithDefault<bool, true>,
    /// Is pattern matching allowed in the current file?
    pub pattern_matching: WithDefault<bool, true>,
    pub exact_split: WithDefault<bool, false>,
    /// Should `{x}`/`⦃ x ⦄` patterns be interpreted as puns?
    pub hidden_argument_puns: WithDefault<bool, false>,
    pub eta: WithDefault<bool, true>,
    /// Perform the forcing analysis on data constructors?
    pub forcing: WithDefault<bool, true>,
    /// Perform the projection-likeness analysis on functions?
    pub projection_like: WithDefault<bool, true>,
    pub erasure: WithDefault<bool, false>,
    /// Allow matching in erased positions for single-constructor, non-indexed
    /// data/record types (always allowed for eta records).
    pub erased_matches: WithDefault<bool, true>,
    /// Mark parameters of record modules as erased?
    pub erase_record_parameters: WithDefault<bool, false>,
    /// Can rewrite rules be added and used?
    pub rewriting: WithDefault<bool, false>,
    /// Can local rewrite rules be added and used?
    pub local_rewriting: WithDefault<bool, false>,
    pub cubical: Option<Cubical>,
    pub guarded: WithDefault<bool, false>,
    /// Speculatively unify function applications as if they were injective?
    /// Implies `require_unique_meta_solutions = false`.
    pub first_order: WithDefault<bool, false>,
    /// Forbid non-unique meta solutions, e.g. from `INJECTIVE_FOR_INFERENCE`.
    pub require_unique_meta_solutions: WithDefault<bool, true>,
    /// Print system-generated projections postfix (true) or prefix (false)?
    pub postfix_projections: WithDefault<bool, true>,
    /// Replace variables with dot patterns during case splitting (false) or
    /// keep them as variables (true)?
    pub keep_pattern_variables: WithDefault<bool, true>,
    /// Should case splitting/coverage checking try to discharge absurd
    /// clauses?
    pub infer_absurd_clauses: WithDefault<bool, true>,
    pub instance_search_depth: i64,
    pub backtracking_instances: WithDefault<bool, false>,
    /// Should instance search consider instances with qualified names?
    pub qualified_instances: WithDefault<bool, true>,
    pub inversion_max_depth: i64,
    pub safe: WithDefault<bool, false>,
    pub double_check: WithDefault<bool, false>,
    /// `None` means the syntactic equality shortcut is unlimited; `Some(n)`
    /// gives it `n` units of fuel, spent as it fails.
    pub syntactic_equality: Option<i64>,
    pub warning_mode: WarningMode,
    /// Treat the requested module as the main module when compiling?
    pub compile_main: WithDefault<bool, true>,
    pub caching: WithDefault<bool, true>,
    /// Count extended grapheme clusters rather than code points for LaTeX.
    pub count_clusters: WithDefault<bool, false>,
    /// Automatic compile-time inlining for simple definitions (unless
    /// marked `NOINLINE`)?
    pub auto_inline: WithDefault<bool, false>,
    pub print_pattern_synonyms: WithDefault<bool, true>,
    /// Use the Agda Abstract Machine (`fastReduce`)?
    pub fast_reduce: WithDefault<bool, true>,
    /// Use call-by-name instead of call-by-need?
    pub call_by_name: WithDefault<bool, false>,
    /// Check confluence of rewrite rules?
    pub confluence_check: Option<ConfluenceCheck>,
    /// Are the cohesion modalities available?
    pub cohesion: WithDefault<bool, false>,
    /// Can we split on a `(@flat x : A)` argument?
    pub flat_split: WithDefault<bool, false>,
    /// Can we use modal polarities (`@++`, `@mixed`, etc.)?
    pub polarity: WithDefault<bool, false>,
    /// Perform automated occurrence analysis for functions?
    pub occurrence: WithDefault<bool, true>,
    /// Can `Agda.Builtin.Erased.Funext` be used?
    pub funext: WithDefault<bool, false>,
    /// Can `Agda.Builtin.Erased.Propext` be used?
    pub propext: WithDefault<bool, false>,
    /// Can `Agda.Builtin.Erased.Quotient` be used?
    pub quotients: WithDefault<bool, false>,
    /// Should every top-level module start with an implicit
    /// `open import Agda.Primitive using (Set; Prop)`?
    pub import_sorts: WithDefault<bool, true>,
    /// Should we load the primitive modules at all? A stronger form of
    /// `import_sorts`.
    pub load_primitives: WithDefault<bool, true>,
    /// Allow running external executables from meta programs.
    pub allow_exec: WithDefault<bool, false>,
    /// Save meta-variables to interface files.
    pub save_metas: WithDefault<bool, false>,
    /// Show identity substitutions when pretty-printing terms?
    pub show_identity_substitutions: WithDefault<bool, false>,
    /// Do not discard clauses constructed by the coverage checker (needed
    /// for some external backends).
    pub keep_covering_clauses: WithDefault<bool, false>,
    /// Allow large indices, and large forced arguments in constructors.
    pub large_indices: WithDefault<bool, false>,
    /// Allow recursion on forced constructor arguments.
    pub forced_argument_recursion: WithDefault<bool, true>,
    /// Defer instance search based on discrimination tree results.
    pub experimental_lazy_instances: WithDefault<bool, false>,
    pub quote_metas: WithDefault<bool, false>,
}

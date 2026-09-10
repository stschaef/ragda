//! Mirrors `Agda.Interaction.Options.Base` (2005 lines upstream — split into
//! a directory per `PORTING.md`'s >1500-line rule, so the *public* path
//! stays `agda_driver::interaction::options::base`).
//!
//! This file holds the parsing "engine" — the `Flag`/warning-accumulating
//! machinery `getOptSimple` and friends run on — and the option-coherence
//! checks (`checkOpts`, `unsafePragmaOptions`, the infective/coinfective and
//! implied-option tables). [`accessors`] carries the ~60 `optXxx`
//! collapsed/implied-default accessor methods, and [`flags`] the full
//! `OptDescr` table (every `--flag`, its help text, and the individual
//! `xFlag` builder functions), both re-exported here so the split is
//! invisible from outside this crate.
//!
//! # Deviation from the Haskell original
//!
//! `OptM a = ExceptT OptionError (Writer OptionWarnings) a` becomes a plain
//! `Result<T, OptionError>` plus an explicit `warnings: &mut Warnings`
//! accumulator threaded through every [`Flag`]. The two are equivalent:
//! Haskell's `ExceptT` over `Writer` already short-circuits on the first
//! `throwError` while keeping whatever the `Writer` log accumulated *before*
//! that point (later actions, including their `tell`s, never run) — which is
//! exactly what an early return past a shared `&mut Vec` accumulator does in
//! Rust, without needing a monad transformer stack to say so.

mod accessors;
mod flags;

pub use flags::{
    dead_pragma_options, dead_standard_options, option_groups, pragma_options, standard_options,
};

use std::collections::BTreeSet;
use std::rc::Rc;

use super::edit_distance::restricted_damerau_levenshtein_distance;
use super::getopt::{get_opt_prime, ArgOrder, OptDescr};
use super::profile_options::ProfileOptions;
use super::warnings::{incomplete_match_warnings, unsolved_warnings, WarningModeError, WarningName};
use super::with_default::WithDefault;

// Re-export the option records at this path too, matching upstream's
// `Agda.Interaction.Options.Base` re-exporting `Agda.Interaction.Options.Types`.
pub use super::types::*;

/* -------------------------------------------------------------------------- */
/* The option-parsing monad                                                  */
/* -------------------------------------------------------------------------- */

/// `OptionError`: a fatal message that aborts option parsing.
pub type OptionError = String;

/// Non-fatal problems noticed while parsing options: a renamed flag was
/// used, or a `-W`/`--warning` argument could not be fully honoured.
/// `OptionWarning`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OptionWarning {
    /// An option's name changed in a newer version of Agda.
    OptionRenamed { old_option_name: String, new_option_name: String },
    /// A problem with setting or unsetting a warning; see `--help=warning`.
    WarningProblem(WarningModeError),
}

impl OptionWarning {
    /// `optionWarningName`.
    pub fn warning_name(&self) -> WarningName {
        match self {
            OptionWarning::OptionRenamed { .. } => WarningName::OptionRenamed,
            OptionWarning::WarningProblem(_) => WarningName::WarningProblem,
        }
    }

    /// `Pretty OptionWarning`.
    pub fn pretty(&self) -> String {
        match self {
            OptionWarning::OptionRenamed { old_option_name, new_option_name } => format!(
                "Option --{old_option_name} is deprecated, please use --{new_option_name} instead"
            ),
            OptionWarning::WarningProblem(err) => format!("{} See --help=warning.", err.pretty()),
        }
    }
}

pub type Warnings = Vec<OptionWarning>;

/// `Flag opts = opts -> OptM opts`: an action on the option record that
/// results from parsing one option. `Rc`, not `Box`, because the same flag
/// value may be matched — and so cloned — more than once in one parse (`-v
/// -v`); see `super::getopt`'s module docs.
pub type Flag<Opts> = Rc<dyn Fn(Opts, &mut Warnings) -> Result<Opts, OptionError>>;

/// Run a sequence of already-parsed [`Flag`]s against a starting value,
/// left to right, stopping at the first error. `foldl (>>=) (return
/// defaults)` under `runOptM`.
pub fn run_flags<Opts>(defaults: Opts, parsed: &[Flag<Opts>]) -> (Result<Opts, OptionError>, Warnings) {
    let mut warnings = Vec::new();
    let mut opts = defaults;
    for f in parsed {
        match f(opts, &mut warnings) {
            Ok(o) => opts = o,
            Err(e) => return (Err(e), warnings),
        }
    }
    (Ok(opts), warnings)
}

/* -------------------------------------------------------------------------- */
/* Parsing entry points                                                      */
/* -------------------------------------------------------------------------- */

/// Simple interface to [`super::getopt`]: parse `argv` against a table of
/// options plus a handler for bare (non-option) arguments, and fold the
/// resulting [`Flag`]s over `defaults`. `getOptSimple`.
///
/// Unrecognised options get an edit-distance-based "did you mean" suggestion
/// (within a restricted Damerau-Levenshtein distance of 3, matching
/// upstream's `close`); option-parsing errors (missing/superfluous
/// arguments, ambiguous matches) are reported as-is.
pub fn get_opt_simple<Opts: 'static>(
    argv: &[String],
    opts_table: &[OptDescr<Flag<Opts>>],
    file_arg: impl Fn(&str) -> Flag<Opts> + 'static,
    defaults: Opts,
) -> (Result<Opts, OptionError>, Warnings) {
    let ordering = ArgOrder::ReturnInOrder(Box::new(file_arg));
    let (os, _non_options, unrecognized, errs) = get_opt_prime(&ordering, opts_table, argv);
    if unrecognized.is_empty() && errs.is_empty() {
        return run_flags(defaults, &os);
    }

    let long_opts: Vec<String> =
        opts_table.iter().flat_map(|o| o.long.iter().map(|l| format!("--{l}"))).collect();

    let mut msg = String::new();
    if !unrecognized.is_empty() {
        msg.push_str(&format!("Unrecognized {}:\n", plural_s(unrecognized.len(), "option")));
        for u in &unrecognized {
            msg.push_str(&suggest(u, &long_opts));
            msg.push('\n');
        }
    }
    if !errs.is_empty() {
        msg.push_str(&format!("{}:\n", plural_s(errs.len(), "Option error")));
        for e in &errs {
            msg.push_str(e);
            msg.push('\n');
        }
    }
    (Err(msg), Vec::new())
}

fn plural_s(n: usize, word: &str) -> String {
    if n == 1 { word.to_string() } else { format!("{word}s") }
}

/// Append a "did you mean ...?" suggestion to an unrecognised option,
/// mirroring `getOptSimple`'s `suggest`/`alts`/`closeopts`: candidates
/// within edit distance 3 are grouped by *consecutive* equal distance in
/// `long_opts`' original order (not globally sorted by distance — this is a
/// quirk of the upstream implementation, reproduced faithfully), and only
/// the first such group is offered.
fn suggest(s: &str, long_opts: &[String]) -> String {
    let mut groups: Vec<(usize, Vec<&str>)> = Vec::new();
    for t in long_opts {
        let d = restricted_damerau_levenshtein_distance(s, t);
        if d > 3 {
            continue;
        }
        match groups.last_mut() {
            Some((ld, names)) if *ld == d => names.push(t.as_str()),
            _ => groups.push((d, vec![t.as_str()])),
        }
    }
    match groups.first() {
        None => s.to_string(),
        Some((_, names)) => {
            let sug = if names.len() == 1 {
                names[0].to_string()
            } else {
                format!("any of {}", names.join(" "))
            };
            format!("{s} (did you mean {sug} ?)")
        }
    }
}

/// Parse an `{-# OPTIONS ... #-}` pragma's words against the pragma-eligible
/// options, updating `base_options`' pragma options. `parsePragmaOptions`.
///
/// # Deviation from the Haskell original
/// Takes the already-split pragma words directly rather than an
/// `OptionsPragma` (`Agda.Interaction.Library`, not part of this crate).
pub fn parse_pragma_options(
    pragma_words: &[String],
    base_options: &CommandLineOptions,
) -> (Result<PragmaOptions, OptionError>, Warnings) {
    let table = flags::dead_pragma_options_and_pragma_options();
    let (result, warnings) = get_opt_simple(
        pragma_words,
        &table,
        |s: &str| -> Flag<PragmaOptions> {
            let s = s.to_string();
            Rc::new(move |_o, _w| Err(format!("Bad option in pragma: {s}")))
        },
        base_options.pragma_options.clone(),
    );
    match result {
        Err(e) => (Err(e), warnings),
        Ok(opts) => match check_pragma_options(opts) {
            Ok(opts) => (Ok(opts), warnings),
            Err(e) => (Err(e), warnings),
        },
    }
}

/// Parse a plugin/backend's own options. `parsePluginOptions`.
pub fn parse_plugin_options<Opts: 'static>(
    argv: &[String],
    opts_table: &[OptDescr<Flag<Opts>>],
    defaults: Opts,
) -> (Result<Opts, OptionError>, Warnings) {
    get_opt_simple(
        argv,
        opts_table,
        |s: &str| -> Flag<Opts> {
            let s = s.to_string();
            Rc::new(move |_o, _w| Err(format!("Internal error: Flag {s} passed to a plugin")))
        },
        defaults,
    )
}

/// Remove GHC RTS options (`+RTS ... -RTS`, or an explicit `--RTS`
/// terminator) from a list of arguments. `stripRTS`.
pub fn strip_rts(args: &[String]) -> Vec<String> {
    fn first_word_is(prefix: &str, arg: &str) -> bool {
        arg.split_whitespace().next() == Some(prefix)
    }
    match args.split_first() {
        None => Vec::new(),
        Some((arg, rest)) if arg == "--RTS" => rest.to_vec(),
        Some((arg, rest)) if first_word_is("+RTS", arg) => {
            let mut idx = 0;
            while idx < rest.len() && !first_word_is("-RTS", &rest[idx]) {
                idx += 1;
            }
            let after = if idx < rest.len() { &rest[idx + 1..] } else { &rest[idx..] };
            strip_rts(after)
        }
        Some((arg, rest)) => {
            let mut out = vec![arg.clone()];
            out.extend(strip_rts(rest));
            out
        }
    }
}

/// Map a function over an option's long names (dropping any short option).
/// Used to prefix plugin/backend option names with the plugin's name.
/// `mapFlag`.
///
/// # Deviation from the Haskell original
/// Producing `'static` strings from an arbitrary renaming needs a one-time
/// leak (bounded by the number of plugin options, decided once at backend
/// registration) — the same trade-off `agda_utils::intern` already makes
/// deliberately elsewhere in this port.
pub fn map_flag<Opts>(f: impl Fn(&str) -> String, o: OptDescr<Flag<Opts>>) -> OptDescr<Flag<Opts>> {
    let long = o.long.into_iter().map(|l| -> &'static str { Box::leak(f(l).into_boxed_str()) }).collect();
    OptDescr { short: Vec::new(), long, arg: o.arg, help: o.help }
}

/// Split a `-v`/`--verbose` key like `"tc.conv.term"` on `.`/`:`, dropping
/// empty components. `parseVerboseKey`.
pub fn parse_verbose_key(s: &str) -> Vec<VerboseKeyItem> {
    s.split(['.', ':']).filter(|k| !k.is_empty()).map(|k| k.to_string()).collect()
}

/* -------------------------------------------------------------------------- */
/* Option coherence checks                                                   */
/* -------------------------------------------------------------------------- */

/// Check that the given options are consistent, and make adjustments where
/// one option implies another. `checkOpts`.
pub fn check_opts(mut opts: CommandLineOptions) -> Result<CommandLineOptions, OptionError> {
    // NOTE, as upstream: `--vim`'s own compatibility with other flags, and
    // the top-level frontend/backend selection, are checked elsewhere (in
    // `Agda.Main`, not part of the option system) because they only affect
    // which mode Agda starts in, not anything checked per-module.
    if opts.generate_vim_file && opts.only_scope_checking {
        return Err("The --only-scope-checking flag cannot be combined with --vim.".to_string());
    }
    opts.pragma_options = check_pragma_options(opts.pragma_options)?;
    Ok(opts)
}

/// Check pragma options for consistency, and make adjustments (conforming
/// warnings to the options that imply them). `checkPragmaOptions`.
///
/// # Deviation from the Haskell original
/// Upstream guards `--count-clusters` behind `#ifndef COUNT_CLUSTERS`,
/// erroring out when cluster counting was not compiled in. The reference
/// binary this port is checked against (`agda --version`, 2.9.0) *was*
/// built with `enable-cluster-counting`, so that branch never fires for it;
/// this port matches that configuration and does not include the check.
pub fn check_pragma_options(opts: PragmaOptions) -> Result<PragmaOptions, OptionError> {
    if opts.opt_erase_record_parameters() && !opts.opt_erasure() {
        return Err("The option --erase-record-parameters requires the use of --erasure".to_string());
    }

    let opts = conform_warning_to_option(WarningName::TerminationIssue, PragmaOptions::opt_termination_check, opts);
    let opts = conform_warning_to_option(WarningName::NotStrictlyPositive, PragmaOptions::opt_positivity_check, opts);
    let opts = conform_warnings_to_option(&unsolved_warnings(), |o| !o.opt_allow_unsolved(), opts);
    let opts = conform_warnings_to_option(&incomplete_match_warnings(), |o| !o.opt_allow_incomplete_match(), opts);
    Ok(opts)
}

/// Activate a warning exactly when a flag is on. `conformWarningToOption`.
fn conform_warning_to_option(w: WarningName, f: impl Fn(&PragmaOptions) -> bool, opts: PragmaOptions) -> PragmaOptions {
    let mut ws = BTreeSet::new();
    ws.insert(w);
    conform_warnings_to_option(&ws, f, opts)
}

/// Activate a set of warnings exactly when a flag is on, deactivating them
/// otherwise. `conformWarningsToOption`.
fn conform_warnings_to_option(
    ws: &BTreeSet<WarningName>,
    f: impl Fn(&PragmaOptions) -> bool,
    mut opts: PragmaOptions,
) -> PragmaOptions {
    if f(&opts) {
        opts.warning_mode.warning_set.extend(ws.iter().copied());
    } else {
        for w in ws {
            opts.warning_mode.warning_set.remove(w);
        }
    }
    opts
}

/// The `--flag`-spelled list of every unsafe pragma option currently active.
/// `unsafePragmaOptions`. Used (by the type checker, not this crate) to
/// raise `SafeFlagPragma` when `--safe` is combined with any of these.
pub fn unsafe_pragma_options(opts: &PragmaOptions) -> Vec<&'static str> {
    let mut v = Vec::new();
    if opts.opt_allow_unsolved() {
        v.push("--allow-unsolved-metas");
    }
    if opts.opt_allow_incomplete_match() {
        v.push("--allow-incomplete-matches");
    }
    if !opts.opt_positivity_check() {
        v.push("--no-positivity-check");
    }
    if !opts.opt_termination_check() {
        v.push("--no-termination-check");
    }
    if !opts.opt_universe_check() {
        v.push("--type-in-type");
    }
    if opts.opt_omega_in_omega() {
        v.push("--omega-in-omega");
    }
    if opts.opt_sized_types() {
        v.push("--sized-types");
    }
    if opts.opt_injective_type_constructors() {
        v.push("--injective-type-constructors");
    }
    if opts.opt_irrelevant_projections() {
        v.push("--irrelevant-projections");
    }
    if opts.opt_experimental_irrelevance() {
        v.push("--experimental-irrelevance");
    }
    if opts.opt_rewriting() {
        v.push("--rewriting");
    }
    if opts.opt_cubical_compatible() && !opts.opt_without_k() {
        v.push("--cubical=compatible and --with-K");
    }
    if opts.opt_without_k() && opts.opt_flat_split() {
        v.push("--without-K and --flat-split");
    }
    if opts.opt_cumulativity() {
        v.push("--cumulativity");
    }
    if opts.opt_allow_exec() {
        v.push("--allow-exec");
    }
    if !opts.opt_load_primitives() {
        v.push("--no-load-primitives");
    }
    if opts.opt_without_k() && opts.opt_large_indices() {
        v.push("--without-K and --large-indices");
    }
    if opts.opt_large_indices() && opts.opt_forced_argument_recursion() {
        v.push("--large-indices and --forced-argument-recursion");
    }
    v
}

/// Should the file be rechecked because the pragma options in effect changed
/// (ignoring options irrelevant to type checking, e.g. printer settings)?
/// `recheckBecausePragmaOptionsChanged`.
pub fn recheck_because_pragma_options_changed(used: &PragmaOptions, current: &PragmaOptions) -> bool {
    blank_out(used) != blank_out(current)
}

fn blank_out(opts: &PragmaOptions) -> PragmaOptions {
    let mut o = opts.clone();
    o.show_implicit = WithDefault::Default;
    o.show_irrelevant = WithDefault::Default;
    o.verbose = None;
    o.profiling = ProfileOptions::none();
    o.postfix_projections = WithDefault::Default;
    o.compile_main = WithDefault::Default;
    o.caching = WithDefault::Default;
    o.count_clusters = WithDefault::Default;
    o.print_pattern_synonyms = WithDefault::Default;
    o.show_identity_substitutions = WithDefault::Default;
    o.keep_pattern_variables = WithDefault::Default;
    o
}

/* -------------------------------------------------------------------------- */
/* Implied pragma options                                                    */
/* -------------------------------------------------------------------------- */

/// "The first option having the given value implies the second option
/// having its given value" — but only checked, never silently applied (that
/// is what `set_default`/implied-default flag logic in [`flags`] is for);
/// this table is for *detecting conflicts* between two option sets that
/// were each set explicitly. `ImpliedPragmaOption`.
pub struct ImpliedPragmaOption {
    pub name_a: &'static str,
    pub val_a: bool,
    pub field_a: fn(&PragmaOptions) -> Option<bool>,
    pub name_b: &'static str,
    pub val_b: bool,
    pub field_b: fn(&PragmaOptions) -> Option<bool>,
}

fn explicit<const D: bool>(w: &WithDefault<bool, D>) -> Option<bool> {
    w.explicit().copied()
}

/// `impliedPragmaOptions`.
pub fn implied_pragma_options() -> Vec<ImpliedPragmaOption> {
    vec![
        ImpliedPragmaOption {
            name_a: "erase-record-parameters",
            val_a: true,
            field_a: |o| explicit(&o.erase_record_parameters),
            name_b: "erasure",
            val_b: true,
            field_b: |o| explicit(&o.erasure),
        },
        ImpliedPragmaOption {
            name_a: "erased-matches",
            val_a: true,
            field_a: |o| explicit(&o.erased_matches),
            name_b: "erasure",
            val_b: true,
            field_b: |o| explicit(&o.erasure),
        },
        ImpliedPragmaOption {
            name_a: "flat-split",
            val_a: true,
            field_a: |o| explicit(&o.flat_split),
            name_b: "cohesion",
            val_b: true,
            field_b: |o| explicit(&o.cohesion),
        },
        ImpliedPragmaOption {
            name_a: "load-primitives",
            val_a: false,
            field_a: |o| explicit(&o.load_primitives),
            name_b: "import-sorts",
            val_b: false,
            field_b: |o| explicit(&o.import_sorts),
        },
        ImpliedPragmaOption {
            name_a: "lossy-unification",
            val_a: true,
            field_a: |o| explicit(&o.first_order),
            name_b: "require-unique-meta-solutions",
            val_b: false,
            field_b: |o| explicit(&o.require_unique_meta_solutions),
        },
    ]
}

/// The flag spelling for a name at a given polarity: `name` if `val`,
/// `"no-" ++ name` otherwise. `name .= val`, inlined from
/// `Agda.TypeChecking.Monad.Options.checkPragmaOptionConsistency`.
fn flag_spelling(name: &str, val: bool) -> String {
    if val { name.to_string() } else { format!("no-{name}") }
}

/// The `ConflictingPragmaOptions` pairs between two option sets — one flag
/// having changed to conflict with another that stayed put, or vice versa.
/// Ported from (but not otherwise duplicating) `Agda.TypeChecking.Monad.
/// Options.checkPragmaOptionConsistency`'s pure decision logic: that
/// function lives in the type checking monad (`agda-tc`, not yet written),
/// which is expected to call this and raise `ConflictingPragmaOptions` for
/// each pair returned.
pub fn implied_pragma_option_conflicts(old: &PragmaOptions, new: &PragmaOptions) -> Vec<(String, String)> {
    implied_pragma_options()
        .into_iter()
        .filter_map(|i| {
            if (i.field_a)(new) == (i.field_a)(old) && (i.field_b)(new) == (i.field_b)(old) {
                return None; // Nothing changed, don't check again.
            }
            match ((i.field_a)(new), (i.field_b)(new)) {
                (Some(va), Some(vb)) if va == i.val_a && vb != i.val_b => {
                    Some((flag_spelling(i.name_a, i.val_a), flag_spelling(i.name_b, i.val_b)))
                }
                _ => None,
            }
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Infective and coinfective options                                         */
/* -------------------------------------------------------------------------- */

/// An infective or coinfective option: `InfectiveCoinfectiveOption`.
///
/// # Deviation from the Haskell original
/// `icOptionWarning`'s upstream type is `TopLevelModuleName -> Doc`; neither
/// the pretty-printing `Doc` type nor the module-name display logic used to
/// build the warning sentence is part of the option system, so `warning`
/// here just takes the module's already-rendered display string.
pub struct InfectiveCoinfectiveOption {
    pub active: fn(&PragmaOptions) -> bool,
    pub description: &'static str,
    pub kind: InfectiveCoinfective,
    /// Is `current` compatible with an imported module's options,
    /// specifically for this option?
    pub ok: Box<dyn Fn(&PragmaOptions, &PragmaOptions) -> bool>,
    pub warning: Box<dyn Fn(&str) -> String>,
}

fn infective_option(
    active: fn(&PragmaOptions) -> bool,
    description: &'static str,
) -> InfectiveCoinfectiveOption {
    InfectiveCoinfectiveOption {
        active,
        description,
        kind: InfectiveCoinfective::Infective,
        ok: Box::new(move |current, imported| !active(imported) || active(current)),
        warning: Box::new(move |m| {
            format!("Importing module {m} using the {description} flag from a module which does not.")
        }),
    }
}

fn coinfective_option(
    active: fn(&PragmaOptions) -> bool,
    description: &'static str,
) -> InfectiveCoinfectiveOption {
    InfectiveCoinfectiveOption {
        active,
        description,
        kind: InfectiveCoinfective::Coinfective,
        ok: Box::new(move |current, imported| !active(current) || active(imported)),
        warning: Box::new(move |m| {
            format!("Importing module {m} not using the {description} flag from a module which does.")
        }),
    }
}

/// `infectiveCoinfectiveOptions`.
///
/// `--cubical[=full]`/`--cubical=erased` are "jointly infective": if one is
/// used in a module, one or the other must be used in every module that
/// depends on it, which is exactly what treating `optCubical`'s
/// `isJust`-ness as the infective predicate below captures.
pub fn infective_coinfective_options() -> Vec<InfectiveCoinfectiveOption> {
    let mut v = vec![
        coinfective_option(PragmaOptions::opt_safe, "--safe"),
        coinfective_option(PragmaOptions::opt_without_k, "--without-K"),
    ];
    v.push(InfectiveCoinfectiveOption {
        active: PragmaOptions::opt_cubical_compatible,
        description: "--cubical=compatible",
        kind: InfectiveCoinfective::Coinfective,
        // One must use --cubical=compatible in the imported module if it is
        // used in the current module, except if the current module also
        // uses --with-K and not --safe, and the imported module uses --with-K.
        ok: Box::new(|current, imported| {
            if current.opt_cubical_compatible() {
                imported.opt_cubical_compatible()
                    || (!imported.opt_without_k() && !current.opt_without_k() && !current.opt_safe())
            } else {
                true
            }
        }),
        warning: Box::new(|m| {
            format!("Importing module {m} not using the --cubical=compatible flag from a module which does.")
        }),
    });
    v.push(coinfective_option(|o| !o.opt_universe_polymorphism(), "--no-universe-polymorphism"));
    v.push(coinfective_option(|o| !o.opt_cumulativity(), "--no-cumulativity"));
    v.push(coinfective_option(PragmaOptions::opt_level_universe, "--level-universe"));
    v.push(infective_option(|o| o.cubical.is_some(), "--cubical[={full,erased,no-glue}]"));
    v.push(InfectiveCoinfectiveOption {
        active: |o| matches!(o.cubical, Some(Cubical::CWithoutGlue)),
        description: "--cubical=no-glue",
        kind: InfectiveCoinfective::Infective,
        // If the current module uses Cubical without glue, imported modules
        // cannot use glue.
        ok: Box::new(|current, imported| {
            !matches!(
                (current.cubical, imported.cubical),
                (Some(Cubical::CWithoutGlue), Some(Cubical::CFull) | Some(Cubical::CErased))
            )
        }),
        warning: Box::new(|m| {
            format!("Importing module {m} which might contain glue to a module with the option --cubical=no-glue.")
        }),
    });
    v.push(infective_option(PragmaOptions::opt_guarded, "--guarded"));
    v.push(infective_option(PragmaOptions::opt_prop, "--prop"));
    v.push(infective_option(PragmaOptions::opt_two_level, "--two-level"));
    v.push(infective_option(PragmaOptions::opt_rewriting, "--rewriting"));
    v.push(infective_option(PragmaOptions::opt_sized_types, "--sized-types"));
    v.push(infective_option(PragmaOptions::opt_guardedness, "--guardedness"));
    v.push(infective_option(PragmaOptions::opt_flat_split, "--flat-split"));
    v.push(infective_option(PragmaOptions::opt_polarity, "--polarity"));
    v.push(infective_option(PragmaOptions::opt_cohesion, "--cohesion"));
    v.push(infective_option(PragmaOptions::opt_erasure, "--erasure"));
    v.push(infective_option(PragmaOptions::opt_erased_matches, "--erased-matches"));
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::default::{default_options, default_pragma_options};

    #[test]
    fn strip_rts_drops_plus_rts_blocks_and_the_rts_terminator() {
        let a = |ss: &[&str]| ss.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        assert_eq!(strip_rts(&a(&["foo", "+RTS", "-A10m", "-RTS", "bar"])), a(&["foo", "bar"]));
        // `--RTS` only terminates parsing from the point it is reached, not
        // retroactively: tokens seen before it are kept.
        assert_eq!(strip_rts(&a(&["foo", "--RTS", "+RTS", "-RTS"])), a(&["foo", "+RTS", "-RTS"]));
        assert_eq!(strip_rts(&a(&["--RTS", "+RTS", "-RTS"])), a(&["+RTS", "-RTS"]));
        assert_eq!(strip_rts(&a(&["foo", "+RTS", "-A10m"])), a(&["foo"]));
    }

    #[test]
    fn parse_verbose_key_splits_on_dot_and_colon() {
        assert_eq!(parse_verbose_key("tc.conv.term"), vec!["tc", "conv", "term"]);
        assert_eq!(parse_verbose_key("a:b.c"), vec!["a", "b", "c"]);
    }

    #[test]
    fn check_opts_rejects_vim_with_only_scope_checking() {
        let mut o = default_options();
        o.generate_vim_file = true;
        o.only_scope_checking = true;
        let err = check_opts(o).unwrap_err();
        assert_eq!(err, "The --only-scope-checking flag cannot be combined with --vim.");
    }

    /// Upstream's `checkPragmaOptions` guards this with
    /// `optEraseRecordParameters `butNot` optErasure`, but `optErasure`
    /// (see `base::accessors::opt_erasure`) is itself defined to collapse to
    /// `true` whenever `optEraseRecordParameters` does — so the guard's
    /// `not . optErasure` half can never be true when its `optEraseRecordParameters`
    /// half is, and the check can never fire. Confirmed against the
    /// reference binary: `agda --erase-record-parameters` alone (no
    /// `--erasure`) succeeds. This test pins that faithfully-reproduced
    /// quirk rather than a bug.
    #[test]
    fn erase_record_parameters_alone_is_accepted_erasure_is_implied() {
        let mut o = default_pragma_options();
        o.erase_record_parameters = WithDefault::Value(true);
        let o = check_pragma_options(o).unwrap();
        assert!(o.opt_erasure());
    }

    #[test]
    fn check_pragma_options_conforms_termination_and_positivity_warnings() {
        let mut o = default_pragma_options();
        o.termination_check = WithDefault::Value(false);
        o.positivity_check = WithDefault::Value(false);
        let o = check_pragma_options(o).unwrap();
        assert!(!o.warning_mode.contains(WarningName::TerminationIssue));
        assert!(!o.warning_mode.contains(WarningName::NotStrictlyPositive));
    }

    #[test]
    fn check_pragma_options_conforms_unsolved_and_incomplete_match_warnings() {
        let mut o = default_pragma_options();
        o.allow_unsolved = WithDefault::Value(true);
        o.allow_incomplete_match = WithDefault::Value(true);
        let o = check_pragma_options(o).unwrap();
        assert!(!o.warning_mode.contains(WarningName::UnsolvedMetaVariables));
        assert!(!o.warning_mode.contains(WarningName::CoverageIssue));
    }

    #[test]
    fn unsafe_pragma_options_lists_every_active_unsafe_flag() {
        let mut o = default_pragma_options();
        o.allow_unsolved = WithDefault::Value(true);
        o.sized_types = WithDefault::Value(true);
        let unsafe_flags = unsafe_pragma_options(&o);
        assert!(unsafe_flags.contains(&"--allow-unsolved-metas"));
        assert!(unsafe_flags.contains(&"--sized-types"));
        assert_eq!(unsafe_flags.len(), 2);
    }

    #[test]
    fn unsafe_pragma_options_is_empty_by_default() {
        assert!(unsafe_pragma_options(&default_pragma_options()).is_empty());
    }

    #[test]
    fn cubical_with_k_is_flagged_unsafe() {
        let mut o = default_pragma_options();
        o.cubical_compatible = WithDefault::Value(true);
        o.without_k = WithDefault::Value(false);
        assert!(unsafe_pragma_options(&o).contains(&"--cubical=compatible and --with-K"));
    }

    #[test]
    fn recheck_is_false_for_options_differing_only_in_printer_settings() {
        let mut used = default_pragma_options();
        let mut current = default_pragma_options();
        used.show_implicit = WithDefault::Value(true);
        current.caching = WithDefault::Value(false);
        assert!(!recheck_because_pragma_options_changed(&used, &current));
    }

    #[test]
    fn recheck_is_true_for_options_differing_in_type_checking_behaviour() {
        let used = default_pragma_options();
        let mut current = default_pragma_options();
        current.without_k = WithDefault::Value(true);
        assert!(recheck_because_pragma_options_changed(&used, &current));
    }

    #[test]
    fn implied_pragma_option_conflicts_flags_explicit_contradictions() {
        let old = default_pragma_options();
        let mut new = default_pragma_options();
        new.erase_record_parameters = WithDefault::Value(true);
        new.erasure = WithDefault::Value(false);
        let conflicts = implied_pragma_option_conflicts(&old, &new);
        // The pair names the *implied* flag spelling ("erasure", since
        // `--erase-record-parameters` implies `--erasure` = true), not the
        // contradictory value the user actually gave.
        assert_eq!(conflicts, vec![("erase-record-parameters".to_string(), "erasure".to_string())]);
    }

    #[test]
    fn implied_pragma_option_conflicts_ignores_unchanged_pairs() {
        let old = default_pragma_options();
        let new = default_pragma_options();
        assert!(implied_pragma_option_conflicts(&old, &new).is_empty());
    }

    #[test]
    fn safe_is_coinfective_current_must_propagate_to_imports() {
        let opts = infective_coinfective_options();
        let safe = opts.iter().find(|o| o.description == "--safe").unwrap();
        let mut current = default_pragma_options();
        current.safe = WithDefault::Value(true);
        let imported = default_pragma_options(); // not safe
        assert!(!(safe.ok)(&current, &imported));
        assert!((safe.ok)(&imported, &current)); // the reverse direction is fine
    }

    #[test]
    fn cubical_isjust_is_infective_import_must_propagate_to_current() {
        let opts = infective_coinfective_options();
        let cubical = opts.iter().find(|o| o.description == "--cubical[={full,erased,no-glue}]").unwrap();
        let mut imported = default_pragma_options();
        imported.cubical = Some(Cubical::CFull);
        let current = default_pragma_options(); // no --cubical
        assert!(!(cubical.ok)(&current, &imported));
    }

    #[test]
    fn get_opt_simple_reports_unrecognized_with_a_suggestion() {
        use super::super::getopt::{ArgDescr, OptDescr as OD};
        let table: Vec<OD<Flag<PragmaOptions>>> = vec![OD {
            short: vec![],
            long: vec!["safe"],
            arg: ArgDescr::NoArg(Rc::new(|o: PragmaOptions, _: &mut Warnings| Ok(o)) as Flag<PragmaOptions>),
            help: String::new(),
        }];
        let argv = vec!["--saef".to_string()];
        let (result, _w) = get_opt_simple(
            &argv,
            &table,
            |_s: &str| -> Flag<PragmaOptions> { Rc::new(|o, _| Ok(o)) },
            default_pragma_options(),
        );
        let err = result.unwrap_err();
        assert!(err.contains("did you mean --safe"), "{err}");
    }
}

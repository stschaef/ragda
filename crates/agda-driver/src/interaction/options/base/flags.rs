//! The `OptDescr` flag table from `Agda.Interaction.Options.Base`: every
//! `--flag`, its argument parsing, its help text (transcribed verbatim from
//! `agda --help`, 2.9.0, the reference binary), and the individual `xFlag` builder functions.
//!
//! # Deviation from the Haskell original
//!
//! * [`OptDescr::long`] is `Vec<&'static str>`; the handful of table
//!   entries whose long name is computed (`no-` + another flag's name) get
//!   it via a one-time [`Box::leak`], the same bounded, deliberate trade-off
//!   `agda_utils::intern` already makes.
//! * `unicodeOrAsciiEffect`'s `unsafeSetUnicodeOrAscii` side effect (which
//!   flips a process-global glyph table in `Agda.Syntax.Concrete.Glyph`) is
//!   not performed: that module is not wired into `agda-syntax` yet (see
//!   `super::super::types`'s deviation note on `UnicodeOrAscii`), so
//!   `--unicode`/`--no-unicode` here only update the `PragmaOptions` field.
//!   When the real glyph module is reachable, its effect should be added
//!   back into `unicode_or_ascii_effect`.

use std::rc::Rc;

use super::super::arguments::{EMACS_MODE_ARG, HELP_ARG, PROFILE_ARG, TRACE_IMPORTS_ARG, WARNING_ARG};
use super::super::getopt::{ArgDescr, OptDescr};
use super::super::help::{string_to_help_topic, Help};
use super::super::types::{
    Cubical, DiagnosticsColours, EmacsModeCommand, Parallelism, PragmaOptions, PrintAgdaVersion,
};
use super::super::warnings::warning_mode_update;
use super::super::with_default::{Boolean, WithDefault};
use super::{parse_verbose_key, CommandLineOptions, ConfluenceCheck, Flag, OptionError, OptionWarning, Warnings};

type CmdDescr = OptDescr<Flag<CommandLineOptions>>;
type PragmaDescr = OptDescr<Flag<PragmaOptions>>;
type CmdGroup = (&'static str, Vec<CmdDescr>);
type PragmaGroup = (&'static str, Vec<PragmaDescr>);

fn no_arg(long: &'static str, help: &'static str, f: Flag<CommandLineOptions>) -> CmdDescr {
    OptDescr { short: vec![], long: vec![long], arg: ArgDescr::NoArg(f), help: help.to_string() }
}

fn no_arg_short(short: char, long: &'static str, help: &'static str, f: Flag<CommandLineOptions>) -> CmdDescr {
    OptDescr { short: vec![short], long: vec![long], arg: ArgDescr::NoArg(f), help: help.to_string() }
}

fn req_arg(
    long: &'static str,
    arg_name: &'static str,
    help: &'static str,
    f: impl Fn(&str) -> Flag<CommandLineOptions> + 'static,
) -> CmdDescr {
    OptDescr { short: vec![], long: vec![long], arg: ArgDescr::ReqArg(Box::new(f), arg_name), help: help.to_string() }
}

fn opt_arg(
    long: &'static str,
    arg_name: &'static str,
    help: &'static str,
    f: impl Fn(Option<&str>) -> Flag<CommandLineOptions> + 'static,
) -> CmdDescr {
    OptDescr { short: vec![], long: vec![long], arg: ArgDescr::OptArg(Box::new(f), arg_name), help: help.to_string() }
}

fn req_arg_short(
    short: char,
    long: &'static str,
    arg_name: &'static str,
    help: &'static str,
    f: impl Fn(&str) -> Flag<CommandLineOptions> + 'static,
) -> CmdDescr {
    OptDescr { short: vec![short], long: vec![long], arg: ArgDescr::ReqArg(Box::new(f), arg_name), help: help.to_string() }
}

fn opt_arg_short(
    short: char,
    long: &'static str,
    arg_name: &'static str,
    help: &'static str,
    f: impl Fn(Option<&str>) -> Flag<CommandLineOptions> + 'static,
) -> CmdDescr {
    OptDescr { short: vec![short], long: vec![long], arg: ArgDescr::OptArg(Box::new(f), arg_name), help: help.to_string() }
}

fn flag_ok(f: impl Fn(&mut CommandLineOptions) + 'static) -> Flag<CommandLineOptions> {
    Rc::new(move |mut o, _w| {
        f(&mut o);
        Ok(o)
    })
}

/* -------------------------------------------------------------------------- */
/* Command-line-only flag builders                                          */
/* -------------------------------------------------------------------------- */

fn version_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.print_version = Some(PrintAgdaVersion::PrintAgdaVersion))
}
fn numeric_version_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.print_version = Some(PrintAgdaVersion::PrintAgdaNumericVersion))
}
fn help_flag(s: Option<&str>) -> Flag<CommandLineOptions> {
    match s {
        None => flag_ok(|o| o.print_help = Some(Help::GeneralHelp)),
        Some(topic) => match string_to_help_topic(topic) {
            Some(t) => flag_ok(move |o| o.print_help = Some(Help::HelpFor(t))),
            None => {
                let msg = format!(
                    "unknown help topic {topic} (available HELP_TOPICs: warning, error, emacs-mode)"
                );
                Rc::new(move |_o, _w| Err(msg.clone()))
            }
        },
    }
}
fn emacs_mode_flag(s: &str) -> Flag<CommandLineOptions> {
    let cmd = match s {
        "setup" => Some(EmacsModeCommand::EmacsModeSetup),
        "compile" => Some(EmacsModeCommand::EmacsModeCompile),
        "locate" => Some(EmacsModeCommand::EmacsModeLocate),
        _ => None,
    };
    match cmd {
        Some(cmd) => flag_ok(move |o| {
            o.emacs_mode.insert(cmd);
        }),
        None => {
            let msg = format!("unknown emacs-mode command {s} (available commands: setup, compile, locate)");
            Rc::new(move |_o, _w| Err(msg.clone()))
        }
    }
}
fn print_agda_data_dir_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.print_agda_data_dir = true)
}
fn print_agda_app_dir_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.print_agda_app_dir = true)
}
fn print_options_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.print_options = true)
}
fn setup_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.setup = true)
}
fn interactive_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.interactive = true)
}
fn ghci_interaction_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.ghci_interaction = true)
}
fn json_interaction_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.json_interaction = true)
}
/// `inputFlag`.
#[cfg(test)]
pub fn input_flag(f: &str) -> Flag<CommandLineOptions> {
    let f = f.to_string();
    Rc::new(move |mut o, _w| match o.input_file {
        Some(_) => Err("only one input file allowed".to_string()),
        None => {
            o.input_file = Some(std::path::PathBuf::from(&f));
            Ok(o)
        }
    })
}
fn include_flag(d: &str) -> Flag<CommandLineOptions> {
    let d = std::path::PathBuf::from(d);
    Rc::new(move |mut o, _w| {
        o.include_paths.insert(0, d.clone());
        Ok(o)
    })
}
fn library_flag(s: &str) -> Flag<CommandLineOptions> {
    let s = s.to_string();
    flag_ok(move |o| o.libraries.push(s.clone()))
}
fn override_libraries_file_flag(s: &str) -> Flag<CommandLineOptions> {
    let s = std::path::PathBuf::from(s);
    flag_ok(move |o| {
        o.override_libraries_file = Some(s.clone());
        o.use_libs = true;
    })
}
fn no_default_libs_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.default_libs = false)
}
fn no_libs_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.use_libs = false)
}
fn ignore_interfaces_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.ignore_interfaces = true)
}
fn ignore_all_interfaces_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.ignore_all_interfaces = true)
}
fn no_write_interfaces_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.write_interfaces = false)
}
fn only_scope_checking_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.only_scope_checking = true)
}
fn interaction_exit_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.exit_on_error = true)
}
fn vim_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.generate_vim_file = true)
}
fn parallelism_flag(n: Option<&str>) -> Flag<CommandLineOptions> {
    match n {
        None => flag_ok(|o| o.parallel_checking = Parallelism::Parallel(None)),
        Some(n) => match n.parse::<i64>() {
            Ok(0) => flag_ok(|o| o.parallel_checking = Parallelism::Parallel(None)),
            Ok(1) => flag_ok(|o| o.parallel_checking = Parallelism::Sequential),
            Ok(i) if i > 0 => flag_ok(move |o| o.parallel_checking = Parallelism::Parallel(Some(i as usize))),
            _ => {
                let msg = format!("the parallelism should be a number, and \"{n}\" isn't.");
                Rc::new(move |_o, _w| Err(msg.clone()))
            }
        },
    }
}
fn md_only_agda_blocks_flag(b: bool) -> Flag<CommandLineOptions> {
    flag_ok(move |o| o.md_only_agda_blocks = b)
}
fn transliterate_flag() -> Flag<CommandLineOptions> {
    flag_ok(|o| o.transliterate = true)
}
fn diagnostics_colour(s: Option<&str>) -> Flag<CommandLineOptions> {
    let colour = match s {
        None | Some("auto") => Ok(DiagnosticsColours::AutoColour),
        Some("always") => Ok(DiagnosticsColours::AlwaysColour),
        Some("never") => Ok(DiagnosticsColours::NeverColour),
        Some(other) => Err(format!(
            "unknown colour option {other}. Please specify one of auto, always, or never."
        )),
    };
    match colour {
        Ok(c) => flag_ok(move |o| o.diagnostics_colour = c),
        Err(e) => Rc::new(move |_o, _w| Err(e.clone())),
    }
}
fn trace_imports_flag(s: Option<&str>) -> Flag<CommandLineOptions> {
    match s {
        None => flag_ok(|o| o.trace_imports = 2),
        Some(s) => match s.parse::<i64>() {
            Ok(n) => flag_ok(move |o| o.trace_imports = n),
            Err(_) => {
                let msg = format!("unknown printing option {s}. Please specify a number.");
                Rc::new(move |_o, _w| Err(msg.clone()))
            }
        },
    }
}
fn compile_dir_flag(f: &str) -> Flag<CommandLineOptions> {
    let f = std::path::PathBuf::from(f);
    flag_ok(move |o| o.compile_dir = Some(f.clone()))
}

fn integer_argument(flag: &str, s: &str) -> Result<i64, OptionError> {
    s.parse::<i64>().map_err(|_| format!("option '{flag}' requires an integer argument"))
}

/* -------------------------------------------------------------------------- */
/* Pragma-only flag builders                                                 */
/* -------------------------------------------------------------------------- */

fn pragma_ok(f: impl Fn(&mut PragmaOptions) + 'static) -> Flag<PragmaOptions> {
    Rc::new(move |mut o, _w| {
        f(&mut o);
        Ok(o)
    })
}

pub fn safe_flag() -> Flag<PragmaOptions> {
    pragma_ok(|o| {
        o.safe = WithDefault::Value(true);
        o.sized_types = o.sized_types.set_default(false);
    })
}
fn syntactic_equality_flag(s: Option<&str>) -> Flag<PragmaOptions> {
    match s {
        None => pragma_ok(|o| o.syntactic_equality = None),
        Some(s) => match s.parse::<i64>() {
            Ok(n) if n >= 0 => pragma_ok(move |o| o.syntactic_equality = Some(n)),
            _ => {
                let msg = format!("Not a natural number: {s}");
                Rc::new(move |_o, _w| Err(msg.clone()))
            }
        },
    }
}
fn with_k_flag() -> Flag<PragmaOptions> {
    // with-K is the opposite of --without-K: collapse the default when
    // disabling --without-K, but keep --erased-matches's default untouched
    // (with-K only restores any *unsetting* of it).
    pragma_ok(|o| {
        o.without_k = WithDefault::Value(false);
        if o.erased_matches == WithDefault::Value(false) {
            o.erased_matches = WithDefault::Default;
        }
    })
}
fn without_k_flag() -> Flag<PragmaOptions> {
    pragma_ok(|o| {
        o.without_k = WithDefault::Value(true);
        o.flat_split = o.flat_split.set_default(false);
        o.erased_matches = o.erased_matches.set_default(false);
    })
}
fn cubical_flag(variant: Cubical) -> Flag<PragmaOptions> {
    pragma_ok(move |o| {
        o.cubical = Some(variant);
        o.cubical_compatible = o.cubical_compatible.set_default(true);
        o.without_k = o.without_k.set_default(true);
        o.flat_split = o.flat_split.set_default(false);
        o.erased_matches = o.erased_matches.set_default(false);
    })
}
fn cubical_compatible_flag() -> Flag<PragmaOptions> {
    pragma_ok(|o| {
        o.cubical_compatible = WithDefault::Value(true);
        o.without_k = o.without_k.set_default(true);
        o.flat_split = o.flat_split.set_default(false);
        o.erased_matches = o.erased_matches.set_default(false);
    })
}
fn cubical_flag_opt_arg(s: Option<&str>) -> Flag<PragmaOptions> {
    match s {
        None | Some("full") => cubical_flag(Cubical::CFull),
        Some("erased") => cubical_flag(Cubical::CErased),
        Some("no-glue") => cubical_flag(Cubical::CWithoutGlue),
        Some("compatible") => cubical_compatible_flag(),
        _ => Rc::new(|_o, _w| {
            Err("Cubical variant can be omitted or one of {compatible, no-glue, erased, full}.".to_string())
        }),
    }
}
fn instance_depth_flag(s: &str) -> Flag<PragmaOptions> {
    match integer_argument("--instance-search-depth", s) {
        Ok(d) => pragma_ok(move |o| o.instance_search_depth = d),
        Err(e) => Rc::new(move |_o, _w| Err(e.clone())),
    }
}
fn inversion_max_depth_flag(s: &str) -> Flag<PragmaOptions> {
    match integer_argument("--inversion-max-depth", s) {
        Ok(d) => pragma_ok(move |o| o.inversion_max_depth = d),
        Err(e) => Rc::new(move |_o, _w| Err(e.clone())),
    }
}
fn verbose_flag(s: &str) -> Flag<PragmaOptions> {
    match parse_verbose(s) {
        Ok((path, n)) => pragma_ok(move |o| {
            let trie = o.verbose.take().map(|v| v.0).unwrap_or_else(|| agda_utils::Trie::singleton(&[], 1));
            o.verbose = Some(super::super::types::VerbosityTrie(trie.insert(&path, n)));
        }),
        Err(e) => Rc::new(move |_o, _w| Err(e.clone())),
    }
}
fn parse_verbose(s: &str) -> Result<(Vec<String>, i32), OptionError> {
    let items = parse_verbose_key(s);
    let (path, last) = match items.split_last() {
        None => return Err(usage_verbose()),
        Some((last, init)) => (init.to_vec(), last.clone()),
    };
    let n: i32 = last.parse().map_err(|_| usage_verbose())?;
    Ok((path, n))
}
fn usage_verbose() -> OptionError {
    "argument to verbose should be on the form x.y.z:N or N".to_string()
}
fn profile_flag(s: &str) -> Flag<PragmaOptions> {
    let s = s.to_string();
    Rc::new(move |o: PragmaOptions, _w: &mut Warnings| {
        let opts = o.profiling.clone().add(&s)?;
        Ok(PragmaOptions { profiling: opts, ..o })
    })
}
fn warning_mode_flag(s: &str) -> Flag<PragmaOptions> {
    let s = s.to_string();
    Rc::new(move |o: PragmaOptions, w: &mut Warnings| match warning_mode_update(&s) {
        Ok(update) => {
            let mut o = o;
            o.warning_mode = update(o.warning_mode);
            Ok(o)
        }
        Err(err) => {
            w.push(OptionWarning::WarningProblem(err));
            Ok(o)
        }
    })
}
fn termination_depth_flag(s: &str) -> Flag<PragmaOptions> {
    match s.parse::<i64>() {
        // `terminationDepthFlag`: `--termination-depth=N` is `CutOff (N - 1)`,
        // and `N >= 1` is exactly what makes the payload non-negative, which is
        // the invariant `CutOff::new` encodes.
        Ok(k) if k >= 1 => match super::CutOff::new(k - 1) {
            Some(c) => pragma_ok(move |o| o.termination_depth = c),
            None => Rc::new(|_o, _w| Err("argument to termination-depth should be >= 1".to_string())),
        },
        _ => Rc::new(|_o, _w| Err("argument to termination-depth should be >= 1".to_string())),
    }
}
fn confluence_check_flag(f: ConfluenceCheck) -> Flag<PragmaOptions> {
    pragma_ok(move |o| o.confluence_check = Some(f))
}
fn no_confluence_check_flag() -> Flag<PragmaOptions> {
    pragma_ok(|o| o.confluence_check = None)
}
fn exact_split_flag(b: bool) -> Flag<PragmaOptions> {
    pragma_ok(move |o| {
        o.exact_split = WithDefault::Value(b);
        let ws = super::super::warnings::exact_split_warnings();
        if b {
            o.warning_mode.warning_set.extend(ws);
        } else {
            for w in ws {
                o.warning_mode.warning_set.remove(&w);
            }
        }
    })
}
/* -------------------------------------------------------------------------- */
/* Generic pragma boolean-flag pair                                          */
/* -------------------------------------------------------------------------- */

fn unwords1(parts: &[&str]) -> String {
    parts.iter().filter(|s| !s.is_empty()).copied().collect::<Vec<_>>().join(" ")
}

/// `pragmaFlagBool'`/`pragmaFlag'`/`pragmaFlag`, specialised to
/// `WithDefault<bool, D>` fields (every use except `--unicode`, handled
/// separately).
fn pragma_flag<const D: bool>(
    long: &'static str,
    get: fn(&PragmaOptions) -> WithDefault<bool, D>,
    set: fn(&mut PragmaOptions, WithDefault<bool, D>),
    pos: &'static str,
    info: &'static str,
    neg: Option<&'static str>,
) -> Vec<PragmaDescr> {
    pragma_flag_with_effect(long, get, set, |_b, o| Ok(o), pos, info, neg)
}

fn pragma_flag_with_effect<const D: bool>(
    long: &'static str,
    _get: fn(&PragmaOptions) -> WithDefault<bool, D>,
    set: fn(&mut PragmaOptions, WithDefault<bool, D>),
    effect: fn(bool, PragmaOptions) -> Result<PragmaOptions, OptionError>,
    pos: &'static str,
    info: &'static str,
    neg: Option<&'static str>,
) -> Vec<PragmaDescr> {
    [true, false]
        .into_iter()
        .map(|b| {
            let name: &'static str =
                if b { long } else { Box::leak(format!("no-{long}").into_boxed_str()) };
            let mut desc = if b {
                unwords1(&[pos, info])
            } else {
                neg.map(|s| s.to_string()).unwrap_or_else(|| format!("do not {pos}"))
            };
            if b == D {
                desc.push_str(" (default)");
            }
            let flag: Flag<PragmaOptions> = Rc::new(move |o: PragmaOptions, _w: &mut Warnings| {
                let mut o = o;
                set(&mut o, WithDefault::Value(b));
                effect(b, o)
            });
            OptDescr { short: vec![], long: vec![name], arg: ArgDescr::NoArg(flag), help: desc }
        })
        .collect()
}

/* -------------------------------------------------------------------------- */
/* Command-line option groups                                                */
/* -------------------------------------------------------------------------- */

fn information_options() -> CmdGroup {
    (
        "Setup and basic information",
        vec![
            no_arg_short('V', "version", "print version information", version_flag()),
            no_arg("numeric-version", "print version number", numeric_version_flag()),
            opt_arg_short(
                '?',
                "help",
                HELP_ARG,
                "print help; available HELP_TOPICs: warning, error, emacs-mode",
                |s| help_flag(s),
            ),
            req_arg(
                "emacs-mode",
                EMACS_MODE_ARG,
                "administer the Emacs Agda mode; available EMACS_MODE_COMMANDs: setup, compile, locate; confer --help=emacs-mode",
                |s| emacs_mode_flag(s),
            ),
            no_arg("print-agda-dir", "print the Agda data directory", print_agda_data_dir_flag()),
            no_arg("print-agda-app-dir", "print $AGDA_DIR", print_agda_app_dir_flag()),
            no_arg("print-agda-data-dir", "print the Agda data directory", print_agda_data_dir_flag()),
            no_arg("print-options", "print the full list of Agda's options", print_options_flag()),
            no_arg("setup", "setup the Agda data directory", setup_flag()),
        ],
    )
}

fn main_mode_options() -> CmdGroup {
    (
        "Main modes of operation",
        vec![
            no_arg(
                "build-library",
                "build all modules included by the @.agda-lib@ file in the current directory",
                flag_ok(|o| o.build_library = true),
            ),
            no_arg_short('I', "interactive", "start in interactive mode", interactive_flag()),
            no_arg("interaction", "for use with the Emacs mode", ghci_interaction_flag()),
            no_arg("interaction-json", "for use with other editors such as Atom", json_interaction_flag()),
        ],
    )
}

fn project_options() -> CmdGroup {
    (
        "Project configuration",
        vec![
            req_arg_short('i', "include-path", "DIR", "look for imports in DIR", |s| include_flag(s)),
            req_arg_short('l', "library", "LIB", "use library LIB", |s| library_flag(s)),
            req_arg("library-file", "FILE", "use FILE instead of the standard libraries file", |s| {
                override_libraries_file_flag(s)
            }),
            no_arg("no-libraries", "don't use any library files", no_libs_flag()),
            no_arg("no-default-libraries", "don't use default libraries", no_default_libs_flag()),
        ],
    )
}

fn essential_configuration_options() -> CmdGroup {
    (
        "Essential type checker configuration",
        vec![
            no_arg(
                "ignore-interfaces",
                "ignore interface files (re-type check everything)",
                ignore_interfaces_flag(),
            ),
            no_arg(
                "no-write-interfaces",
                "don't write interface files to the filesystem",
                no_write_interfaces_flag(),
            ),
            no_arg(
                "only-scope-checking",
                "only scope-check the top-level module, do not type-check it",
                only_scope_checking_flag(),
            ),
            no_arg("interaction-exit-on-error", "exit if a type error is encountered", interaction_exit_flag()),
            no_arg("vim", "generate Vim highlighting files", vim_flag()),
            opt_arg_short(
                'j',
                "parallel",
                "N",
                "use N cores for parallel type-checking. The default is 1, 0 (or no argument) means auto.",
                |s| parallelism_flag(s),
            ),
        ],
    )
}

fn literate_options() -> CmdGroup {
    (
        "Literate Agda",
        vec![
            no_arg(
                "literate-markdown-only-agda-blocks",
                "in literate Markdown/Typst, only treat code blocks marked ```agda as Agda code",
                md_only_agda_blocks_flag(true),
            ),
            no_arg(
                "no-literate-markdown-only-agda-blocks",
                "treat all code blocks as Agda code (default)",
                md_only_agda_blocks_flag(false),
            ),
        ],
    )
}

fn diagnostics_options() -> CmdGroup {
    let mut opts = vec![
        OptDescr {
            short: vec![],
            long: vec!["colour", "color"],
            // Upstream uses the joined value list itself as the argument
            // placeholder here (`intercalate "|" colorValues`), not a
            // separate name like `COLOR_ARG` — matching `--colour[=always|auto|never]`.
            arg: ArgDescr::OptArg(Box::new(|s| diagnostics_colour(s)), "always|auto|never"),
            help: "whether or not to colour diagnostics output. The default is auto.".to_string(),
        },
        opt_arg(
            "trace-imports",
            TRACE_IMPORTS_ARG,
            "print information about accessed modules during type-checking (where IMPORT_TRACING_LEVEL=0|1|2|3, default: 2)",
            |s| trace_imports_flag(s),
        ),
        no_arg(
            "transliterate",
            "transliterate unsupported code points when printing to stdout/stderr",
            transliterate_flag(),
        ),
    ];
    opts.extend(unicode_pragma_options().1.into_iter().map(|od| od.map(lift_flag)));
    ("Diagnostics and output", opts)
}

fn compilation_options() -> CmdGroup {
    let mut opts = vec![req_arg(
        "compile-dir",
        "DIR",
        "directory for compiler output (default: the project root)",
        |s| compile_dir_flag(s),
    )];
    opts.extend(compilation_pragma_options().1.into_iter().map(|od| od.map(lift_flag)));
    ("Compilation options", opts)
}

/* -------------------------------------------------------------------------- */
/* Pragma option groups                                                      */
/* -------------------------------------------------------------------------- */

fn warning_pragma_options() -> PragmaGroup {
    (
        "Warnings",
        vec![OptDescr {
            short: vec!['W'],
            long: vec!["warning"],
            arg: ArgDescr::ReqArg(Box::new(|s| warning_mode_flag(s)), WARNING_ARG),
            help: "set warning flags. See --help=warning.".to_string(),
        }],
    )
}

fn checker_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "allow-unsolved-metas",
        |o| o.allow_unsolved,
        |o, v| o.allow_unsolved = v,
        "succeed and create interface file regardless of unsolved meta variables",
        "",
        None,
    );
    opts.extend(pragma_flag(
        "allow-incomplete-matches",
        |o| o.allow_incomplete_match,
        |o, v| o.allow_incomplete_match = v,
        "succeed and create interface file regardless of incomplete pattern matches",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "positivity-check",
        |o| o.positivity_check,
        |o, v| o.positivity_check = v,
        "warn about not strictly positive data types",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "termination-check",
        |o| o.termination_check,
        |o, v| o.termination_check = v,
        "warn about possibly nonterminating code",
        "",
        None,
    ));
    opts.push(req_arg_pragma(
        "termination-depth",
        "N",
        "allow termination checker to count decrease/increase upto N (default N=3)",
        |s| termination_depth_flag(s),
    ));
    opts.push(PragmaDescr {
        short: vec![],
        long: vec!["safe"],
        arg: ArgDescr::NoArg(safe_flag()),
        help: "disable postulates, unsafe OPTION pragmas and primEraseEquality, implies --no-sized-types"
            .to_string(),
    });
    opts.extend(pragma_flag(
        "allow-exec",
        |o| o.allow_exec,
        |o, v| o.allow_exec = v,
        "allow system calls to trusted executables with primExec",
        "",
        None,
    ));
    ("Consistency checking", opts)
}

fn req_arg_pragma(
    long: &'static str,
    arg_name: &'static str,
    help: &'static str,
    f: impl Fn(&str) -> Flag<PragmaOptions> + 'static,
) -> PragmaDescr {
    OptDescr { short: vec![], long: vec![long], arg: ArgDescr::ReqArg(Box::new(f), arg_name), help: help.to_string() }
}

fn no_arg_pragma(long: &'static str, help: &'static str, flag: Flag<PragmaOptions>) -> PragmaDescr {
    OptDescr { short: vec![], long: vec![long], arg: ArgDescr::NoArg(flag), help: help.to_string() }
}

fn language_pragma_options() -> PragmaGroup {
    (
        "Language variant",
        vec![
            no_arg_pragma(
                "without-K",
                "turn on checks to make code compatible with HoTT (e.g. disabling the K rule). Implies --no-flat-split.",
                without_k_flag(),
            ),
            OptDescr {
                short: vec![],
                long: vec!["cubical"],
                arg: ArgDescr::OptArg(Box::new(|s| cubical_flag_opt_arg(s)), "VARIANT"),
                help: "enable cubical features (e.g. overloads lambdas for paths).Accepted variants: full, erased, no-glue, compatible (default: full)."
                    .to_string(),
            },
            no_arg_pragma(
                "cubical-compatible",
                "turn on generation of auxiliary code required for --cubical, implies --without-K",
                cubical_compatible_flag(),
            ),
            no_arg_pragma(
                "erased-cubical",
                "enable cubical features (some only in erased settings), implies --cubical=compatible",
                cubical_flag(Cubical::CErased),
            ),
            no_arg_pragma("with-K", "enable the K rule in pattern matching (default)", with_k_flag()),
        ],
    )
}

fn universe_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag::<false>(
        "type-in-type",
        |o: &PragmaOptions| o.universe_check.negated::<false>(),
        |o: &mut PragmaOptions, v: WithDefault<bool, false>| o.universe_check = v.negated::<true>(),
        "ignore universe levels",
        "(this makes Agda inconsistent)",
        None,
    );
    opts.extend(pragma_flag(
        "omega-in-omega",
        |o| o.omega_in_omega,
        |o, v| o.omega_in_omega = v,
        "enable typing rule Set\u{03c9} : Set\u{03c9}",
        "(this makes Agda inconsistent)",
        None,
    ));
    opts.extend(pragma_flag(
        "cumulativity",
        |o| o.cumulativity,
        |o, v| o.cumulativity = v,
        "enable subtyping of universes",
        "(e.g. Set =< Set\u{2081})",
        Some("disable subtyping of universes"),
    ));
    // `pragmaFlag "irrelevance" lensOptIrrelevance` (`Base.hs:1568`), which
    // upstream lists here, between `--cumulativity` and `--prop`.
    //
    // It was missing, and the field was not merely unwritten but unwritable:
    // `PragmaOptions::irrelevance` (`types.rs:304`), its `Default`
    // (`default.rs:65`) and `opt_irrelevance` (`accessors.rs:27`) all already
    // existed, so `--no-irrelevance` parsed as `Unrecognized option` and the
    // accessor could only ever answer `true`.  `crate::pragma::read` replays
    // the command line and the file's `OPTIONS` pragma through this table, so
    // until now the flag reached neither `TCState`'s `PragmaOptions` nor
    // anything else.
    opts.extend(pragma_flag(
        "irrelevance",
        |o| o.irrelevance,
        |o, v| o.irrelevance = v,
        "enable the use of the irrelevance modality",
        "",
        Some("disable the use of the irrelevance modality"),
    ));
    opts.extend(pragma_flag(
        "prop",
        |o| o.prop,
        |o, v| o.prop = v,
        "enable the use of the Prop universe",
        "",
        Some("disable the use of the Prop universe"),
    ));
    opts.extend(pragma_flag(
        "level-universe",
        |o| o.level_universe,
        |o, v| o.level_universe = v,
        "place type Level in a dedicated LevelUniv universe",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "two-level",
        |o| o.two_level,
        |o, v| o.two_level = v,
        "enable the use of SSet* universes",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "universe-polymorphism",
        |o| o.universe_polymorphism,
        |o, v| o.universe_polymorphism = v,
        "enable universe polymorphism",
        "",
        Some("disable universe polymorphism"),
    ));
    opts.extend(pragma_flag(
        "large-indices",
        |o| o.large_indices,
        |o, v| o.large_indices = v,
        "allow constructors with large indices",
        "",
        Some("always check that constructor arguments live in universes compatible with that of the datatype"),
    ));
    opts.extend(pragma_flag(
        "import-sorts",
        |o| o.import_sorts,
        |o, v| o.import_sorts = v,
        "implicitly import Agda.Primitive using (Set; Prop) at the start of each top-level module",
        "",
        Some("disable the implicit import of Agda.Primitive using (Set; Prop) at the start of each top-level module"),
    ));
    opts.extend(pragma_flag(
        "load-primitives",
        |o| o.load_primitives,
        |o, v| o.load_primitives = v,
        "load primitives modules",
        "",
        Some("disable loading of primitive modules completely (implies --no-import-sorts)"),
    ));
    ("Universes", opts)
}

fn modality_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "erasure",
        |o| o.erasure,
        |o, v| o.erasure = v,
        "enable erasure",
        "",
        None,
    );
    opts.extend(pragma_flag(
        "erased-matches",
        |o| o.erased_matches,
        |o, v| o.erased_matches = v,
        "allow matching in erased positions for single-constructor types",
        "(implies --erasure if supplied explicitly)",
        None,
    ));
    opts.extend(pragma_flag(
        "erase-record-parameters",
        |o| o.erase_record_parameters,
        |o, v| o.erase_record_parameters = v,
        "mark all parameters of record modules as erased",
        "(implies --erasure)",
        None,
    ));
    opts.extend(pragma_flag(
        "cohesion",
        |o| o.cohesion,
        |o, v| o.cohesion = v,
        "enable the cohesion modalities",
        "(in particular @flat)",
        None,
    ));
    opts.extend(pragma_flag(
        "flat-split",
        |o| o.flat_split,
        |o, v| o.flat_split = v,
        "allow splitting on `(@flat x : A)' arguments",
        "(implies --cohesion)",
        None,
    ));
    opts.extend(pragma_flag(
        "guarded",
        |o| o.guarded,
        |o, v| o.guarded = v,
        "enable @lock/@tick attributes",
        "",
        Some("disable @lock/@tick attributes"),
    ));
    opts.extend(pragma_flag(
        "polarity",
        |o| o.polarity,
        |o, v| o.polarity = v,
        "enable the polarity modalities (@++, @mixed, etc.) and their integration in the positivity checker",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "occurrence-analysis",
        |o| o.occurrence,
        |o, v| o.occurrence = v,
        "enable automated occurrence analysis for functions",
        "(can be slow)",
        None,
    ));
    // `pragmaFlag "erased-funext" lensOptFunext`, `"erased-propext"
    // lensOptPropext`, `"erased-quotients" lensOptQuotients`
    // (`Base.hs:1622-1630`).  Missing, so the fields kept their defaults
    // and `opt_erasure`'s implication by `optFunext`/`optPropext`
    // (`Base.hs:394-398`) never fired: `Agda.Builtin.Erased.Funext`'s own
    // `@0 funext` was refused as `AttributeKindNotEnabled`.
    opts.extend(pragma_flag(
        "erased-funext",
        |o| o.funext,
        |o, v| o.funext = v,
        "allow the use of Agda.Builtin.Erased.Funext",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "erased-propext",
        |o| o.propext,
        |o, v| o.propext = v,
        "allow the use of Agda.Builtin.Erased.Propext",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "erased-quotients",
        |o| o.quotients,
        |o, v| o.quotients = v,
        "allow the use of Agda.Builtin.Erased.Quotient",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "irrelevant-projections",
        |o| o.irrelevant_projections,
        |o, v| o.irrelevant_projections = v,
        "enable projection of irrelevant record fields and similar irrelevant definitions",
        "(inconsistent)",
        Some("disable projection of irrelevant record fields and similar irrelevant definitions"),
    ));
    opts.extend(pragma_flag(
        "experimental-irrelevance",
        |o| o.experimental_irrelevance,
        |o, v| o.experimental_irrelevance = v,
        "enable potentially unsound irrelevance features",
        "(irrelevant levels, irrelevant data matching)",
        None,
    ));
    ("Modalities", opts)
}

fn termination_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "sized-types",
        |o| o.sized_types,
        |o, v| o.sized_types = v,
        "enable sized types",
        "(inconsistent with --guardedness)",
        Some("disable sized types"),
    );
    opts.extend(pragma_flag(
        "guardedness",
        |o| o.guardedness,
        |o, v| o.guardedness = v,
        "enable constructor-based guarded corecursion",
        "(inconsistent with --sized-types)",
        Some("disable constructor-based guarded corecursion"),
    ));
    opts.extend(pragma_flag(
        "forced-argument-recursion",
        |o| o.forced_argument_recursion,
        |o, v| o.forced_argument_recursion = v,
        "allow recursion on forced constructor arguments",
        "",
        None,
    ));
    ("Termination and productivity checking", opts)
}

fn pattern_matching_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "pattern-matching",
        |o| o.pattern_matching,
        |o, v| o.pattern_matching = v,
        "enable pattern matching",
        "",
        Some("disable pattern matching completely"),
    );
    opts.extend(pragma_flag(
        "copatterns",
        |o| o.copatterns,
        |o, v| o.copatterns = v,
        "enable definitions by copattern matching",
        "",
        Some("disable definitions by copattern matching"),
    ));
    opts.push(no_arg_pragma(
        "exact-split",
        "require all clauses in a definition to hold as definitional equalities (unless marked CATCHALL)",
        exact_split_flag(true),
    ));
    opts.push(no_arg_pragma(
        "no-exact-split",
        "do not require all clauses in a definition to hold as definitional equalities (default)",
        exact_split_flag(false),
    ));
    opts.extend(pragma_flag(
        "hidden-argument-puns",
        |o| o.hidden_argument_puns,
        |o, v| o.hidden_argument_puns = v,
        "interpret the patterns {x} and {{x}} as puns",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "injective-type-constructors",
        |o| o.injective_type_constructors,
        |o, v| o.injective_type_constructors = v,
        "enable injective type constructors",
        "(makes Agda anti-classical and possibly inconsistent)",
        Some("disable injective type constructors"),
    ));
    opts.push(req_arg_pragma(
        "inversion-max-depth",
        "N",
        "set maximum depth for pattern match inversion to N (default: 50)",
        |s| inversion_max_depth_flag(s),
    ));
    ("Pattern matching", opts)
}

fn instance_pragma_options() -> PragmaGroup {
    let mut opts = vec![req_arg_pragma(
        "instance-search-depth",
        "N",
        "set instance search depth to N (default: 500)",
        |s| instance_depth_flag(s),
    )];
    opts.extend(pragma_flag(
        "backtracking-instance-search",
        |o| o.backtracking_instances,
        |o, v| o.backtracking_instances = v,
        "allow backtracking during instance search",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "qualified-instances",
        |o| o.qualified_instances,
        |o, v| o.qualified_instances = v,
        "use instances with qualified names",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "experimental-lazy-instances",
        |o| o.experimental_lazy_instances,
        |o, v| o.experimental_lazy_instances = v,
        "enable experimental, faster implementation of instance search",
        "",
        None,
    ));
    ("Instance search", opts)
}

fn rewriting_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "rewriting",
        |o| o.rewriting,
        |o, v| o.rewriting = v,
        "enable declaration and use of REWRITE rules",
        "",
        Some("disable declaration and use of REWRITE rules"),
    );
    opts.push(no_arg_pragma(
        "local-confluence-check",
        "enable checking of local confluence of REWRITE rules",
        confluence_check_flag(ConfluenceCheck::LocalConfluenceCheck),
    ));
    opts.push(no_arg_pragma(
        "confluence-check",
        "enable global confluence checking of REWRITE rules (more restrictive than --local-confluence-check)",
        confluence_check_flag(ConfluenceCheck::GlobalConfluenceCheck),
    ));
    opts.push(no_arg_pragma(
        "no-confluence-check",
        "disable confluence checking of REWRITE rules (default)",
        no_confluence_check_flag(),
    ));
    // ```haskell
    // , pragmaFlag      "local-rewriting" lensOptLocalRewriting
    //                   "enable declaring local rewrite rules with the @rewrite annotation" ""
    //                   $ Just "disable local rewrite rules"
    // ```
    // (`Interaction/Options/Base.hs:1702-1704`).  Missing from this table,
    // the word was an unrecognised option to this parser, `optLocalRewriting`
    // stayed off, and `checkAttributes` then rejected every `@rewrite` binder
    // of a file headed `{-# OPTIONS --local-rewriting #-}` with
    // `[AttributeKindNotEnabled]` — a reason that is false for that file.
    // Whether the option is *obeyed* is `agda_cli::options`' business (it
    // refuses it), not the parser's.
    opts.extend(pragma_flag(
        "local-rewriting",
        |o| o.local_rewriting,
        |o, v| o.local_rewriting = v,
        "enable declaring local rewrite rules with the @rewrite annotation",
        "",
        Some("disable local rewrite rules"),
    ));
    ("Rewriting and confluence", opts)
}

fn equality_checking_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "eta-equality",
        |o| o.eta,
        |o, v| o.eta = v,
        "default records to eta-equality",
        "",
        Some("default records to no-eta-equality"),
    );
    opts.extend(pragma_flag(
        "lossy-unification",
        |o| o.first_order,
        |o, v| o.first_order = v,
        "enable heuristically unifying `f es = f es'` by unifying `es = es'`",
        "even when it could lose solutions",
        None,
    ));
    opts.extend(pragma_flag(
        "require-unique-meta-solutions",
        |o| o.require_unique_meta_solutions,
        |o, v| o.require_unique_meta_solutions = v,
        "require unique solutions to meta variables",
        "even when it could lose solutions",
        None,
    ));
    opts.push(no_arg_pragma(
        "no-syntactic-equality",
        "disable the syntactic equality shortcut in the conversion checker",
        syntactic_equality_flag(Some("0")),
    ));
    opts.push(OptDescr {
        short: vec![],
        long: vec!["syntactic-equality"],
        arg: ArgDescr::OptArg(Box::new(|s| syntactic_equality_flag(s)), "FUEL"),
        help: "give the syntactic equality shortcut FUEL units of fuel (default: unlimited)".to_string(),
    });
    opts.extend(pragma_flag(
        "auto-inline",
        |o| o.auto_inline,
        |o, v| o.auto_inline = v,
        "enable automatic compile-time inlining",
        "",
        Some("disable automatic compile-time inlining, only definitions marked INLINE will be inlined"),
    ));
    opts.extend(pragma_flag(
        "fast-reduce",
        |o| o.fast_reduce,
        |o, v| o.fast_reduce = v,
        "enable reduction using the Agda Abstract Machine",
        "",
        Some("disable reduction using the Agda Abstract Machine"),
    ));
    opts.extend(pragma_flag(
        "call-by-name",
        |o| o.call_by_name,
        |o, v| o.call_by_name = v,
        "use call-by-name evaluation instead of call-by-need",
        "",
        Some("use call-by-need evaluation"),
    ));
    ("Definitional equality", opts)
}

fn optimization_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "caching",
        |o| o.caching,
        |o, v| o.caching = v,
        "enable caching of typechecking",
        "",
        Some("disable caching of typechecking"),
    );
    opts.extend(pragma_flag(
        "double-check",
        |o| o.double_check,
        |o, v| o.double_check = v,
        "enable double-checking of all terms using the internal typechecker",
        "",
        Some("disable double-checking of terms"),
    ));
    opts.extend(pragma_flag(
        "forcing",
        |o| o.forcing,
        |o, v| o.forcing = v,
        "enable the forcing analysis for data constructors",
        "(optimisation)",
        Some("disable the forcing analysis"),
    ));
    opts.extend(pragma_flag(
        "projection-like",
        |o| o.projection_like,
        |o, v| o.projection_like = v,
        "enable the analysis whether function signatures liken those of projections",
        "(optimisation)",
        Some("disable the projection-like analysis"),
    ));
    opts.extend(pragma_flag(
        "infer-absurd-clauses",
        |o| o.infer_absurd_clauses,
        |o, v| o.infer_absurd_clauses = v,
        "eliminate absurd clauses in case splitting and coverage checking",
        "",
        Some("do not automatically eliminate absurd clauses in case splitting and coverage checking (can speed up type-checking)"),
    ));
    opts.extend(pragma_flag(
        "save-metas",
        |o| o.save_metas,
        |o, v| o.save_metas = v,
        "save meta-variables",
        "",
        None,
    ));
    ("Type checker optimizations", opts)
}

/// `unicodePragmaOptions`.
///
/// # Deviation from the Haskell original
/// `_optUseUnicode` is `WithDefault' UnicodeOrAscii 'True`, not
/// `WithDefault' Bool 'True` like every other pragma flag, so it cannot go
/// through [`pragma_flag`]'s `WithDefault<bool, D>`-specialised machinery;
/// this reimplements the same two-entries-with-a-"(default)"-marker shape
/// directly for `UnicodeOrAscii`. See the module deviation note on
/// `unicodeOrAsciiEffect`'s dropped side effect.
fn unicode_pragma_options() -> PragmaGroup {
    use super::super::types::UnicodeOrAscii;
    let make = |b: bool| {
        let name: &'static str = if b { "unicode" } else { "no-unicode" };
        let mut desc = if b {
            "use unicode characters when printing terms".to_string()
        } else {
            "do not use unicode characters when printing terms".to_string()
        };
        if b {
            // The default is `UnicodeOk`, i.e. `true`.
            desc.push_str(" (default)");
        }
        let flag: Flag<PragmaOptions> = Rc::new(move |mut o: PragmaOptions, _w: &mut Warnings| {
            o.use_unicode = WithDefault::Value(UnicodeOrAscii::from_bool(b));
            Ok(o)
        });
        OptDescr { short: vec![], long: vec![name], arg: ArgDescr::NoArg(flag), help: desc }
    };
    ("Unicode", vec![make(true), make(false)])
}

fn printer_pragma_options() -> PragmaGroup {
    let mut opts = pragma_flag(
        "show-implicit",
        |o| o.show_implicit,
        |o, v| o.show_implicit = v,
        "show implicit arguments when printing",
        "",
        None,
    );
    opts.extend(pragma_flag(
        "show-irrelevant",
        |o| o.show_irrelevant,
        |o, v| o.show_irrelevant = v,
        "show irrelevant arguments when printing",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "show-identity-substitutions",
        |o| o.show_identity_substitutions,
        |o, v| o.show_identity_substitutions = v,
        "show all arguments of metavariables when printing terms",
        "",
        None,
    ));
    opts.extend(pragma_flag(
        "print-pattern-synonyms",
        |o| o.print_pattern_synonyms,
        |o, v| o.print_pattern_synonyms = v,
        "keep pattern synonyms when printing terms",
        "",
        Some("expand pattern synonyms when printing terms"),
    ));
    opts.extend(pragma_flag(
        "postfix-projections",
        |o| o.postfix_projections,
        |o, v| o.postfix_projections = v,
        "prefer postfix projection notation",
        "",
        Some("prefer prefix projection notation"),
    ));
    opts.extend(pragma_flag(
        "keep-pattern-variables",
        |o| o.keep_pattern_variables,
        |o, v| o.keep_pattern_variables = v,
        "don't replace variables with dot patterns during case splitting",
        "",
        Some("replace variables with dot patterns during case splitting"),
    ));
    ("Checker output", opts)
}

fn latex_pragma_options() -> PragmaGroup {
    (
        "Latex options",
        pragma_flag(
            "count-clusters",
            |o| o.count_clusters,
            |o, v| o.count_clusters = v,
            "count extended grapheme clusters when generating LaTeX",
            "(note that this flag is not enabled in all builds of Agda)",
            None,
        ),
    )
}

fn backend_pragma_options() -> PragmaGroup {
    (
        "Backend options",
        pragma_flag(
            "keep-covering-clauses",
            |o| o.keep_covering_clauses,
            |o, v| o.keep_covering_clauses = v,
            "do not discard covering clauses",
            "(required for some external backends)",
            Some("discard covering clauses"),
        ),
    )
}

fn compilation_pragma_options() -> PragmaGroup {
    (
        "Compilation options",
        pragma_flag(
            "main",
            |o| o.compile_main,
            |o, v| o.compile_main = v,
            "treat the requested module as the main module of a program when compiling",
            "",
            None,
        ),
    )
}

fn debugging_pragma_options() -> PragmaGroup {
    (
        "Debugging and profiling Agda",
        vec![
            OptDescr {
                short: vec!['v'],
                long: vec!["verbose"],
                arg: ArgDescr::ReqArg(Box::new(|s| verbose_flag(s)), "N"),
                help: "set verbosity level to N. Only has an effect if Agda was built with the \"debug\" flag."
                    .to_string(),
            },
            req_arg_pragma(
                "profile",
                PROFILE_ARG,
                "turn on profiling for TO_PROFILE (where TO_PROFILE=all|internal|modules|definitions|sharing|serialize|constraints|metas|interactive|conversion|instances|sections)",
                |s| profile_flag(s),
            ),
        ],
    )
}

fn reflection_pragma_options() -> PragmaGroup {
    (
        "Reflection",
        pragma_flag(
            "quote-metas",
            |o| o.quote_metas,
            |o, v| o.quote_metas = v,
            "allow unquoting to not get blocked by metas",
            "",
            None,
        ),
    )
}

/* -------------------------------------------------------------------------- */
/* Assembling the tables                                                     */
/* -------------------------------------------------------------------------- */

fn lift_flag(f: Flag<PragmaOptions>) -> Flag<CommandLineOptions> {
    Rc::new(move |mut o: CommandLineOptions, w: &mut Warnings| {
        o.pragma_options = f(o.pragma_options, w)?;
        Ok(o)
    })
}

fn lift_group((header, opts): PragmaGroup) -> CmdGroup {
    (header, opts.into_iter().map(|od| od.map(lift_flag)).collect())
}

/// `optionGroups`: every option group, in the order `--help` prints them.
pub fn option_groups() -> Vec<CmdGroup> {
    vec![
        information_options(),
        main_mode_options(),
        project_options(),
        essential_configuration_options(),
        literate_options(),
        diagnostics_options(),
        lift_group(warning_pragma_options()),
        lift_group(checker_pragma_options()),
        lift_group(language_pragma_options()),
        lift_group(universe_pragma_options()),
        lift_group(modality_pragma_options()),
        lift_group(termination_pragma_options()),
        lift_group(pattern_matching_pragma_options()),
        lift_group(instance_pragma_options()),
        lift_group(rewriting_pragma_options()),
        lift_group(equality_checking_pragma_options()),
        lift_group(optimization_pragma_options()),
        lift_group(printer_pragma_options()),
        lift_group(backend_pragma_options()),
        compilation_options(),
        lift_group(debugging_pragma_options()),
        lift_group(reflection_pragma_options()),
    ]
}

/// `standardOptions`: every option group flattened to one table, for
/// `getOptSimple`.
pub fn standard_options() -> Vec<CmdDescr> {
    let mut all: Vec<CmdDescr> = latex_pragma_options().1.into_iter().map(|od| od.map(lift_flag)).collect();
    for (_, opts) in option_groups() {
        all.extend(opts);
    }
    all
}

/// `pragmaOptions`: every pragma option (not including LaTeX's, which is
/// command-line only upstream despite living in the pragma table — see
/// `latexPragmaOptions`' special-cased inclusion in `standardOptions`).
pub fn pragma_options() -> Vec<PragmaDescr> {
    let mut all = Vec::new();
    for (_, opts) in [
        unicode_pragma_options(),
        warning_pragma_options(),
        checker_pragma_options(),
        language_pragma_options(),
        universe_pragma_options(),
        modality_pragma_options(),
        termination_pragma_options(),
        pattern_matching_pragma_options(),
        instance_pragma_options(),
        rewriting_pragma_options(),
        equality_checking_pragma_options(),
        optimization_pragma_options(),
        printer_pragma_options(),
        latex_pragma_options(),
        backend_pragma_options(),
        compilation_pragma_options(),
        debugging_pragma_options(),
        reflection_pragma_options(),
    ] {
        all.extend(opts);
    }
    all
}

/// Removed option: always errors, explaining that it has been removed.
/// `removedOption`.
fn removed_option_message(name: &str, remark: &str) -> String {
    if remark.is_empty() {
        format!("Option --{name} has been removed")
    } else {
        format!("Option --{name} has been removed {remark}")
    }
}

fn removed_option(name: &'static str, remark: &'static str) -> CmdDescr {
    let msg = removed_option_message(name, remark);
    let err_msg = msg.clone();
    OptDescr {
        short: vec![],
        long: vec![name],
        arg: ArgDescr::NoArg(Rc::new(move |_o, _w| Err(err_msg.clone()))),
        help: msg,
    }
}

fn removed_pragma_option(name: &'static str, remark: &'static str) -> PragmaDescr {
    let msg = removed_option_message(name, remark);
    let err_msg = msg.clone();
    OptDescr {
        short: vec![],
        long: vec![name],
        arg: ArgDescr::NoArg(Rc::new(move |_o, _w| Err(err_msg.clone()))),
        help: msg,
    }
}

/// `deadStandardOptions`: options from previous Agda versions, kept so
/// `GetOpt` can give a good error message rather than "unrecognized option".
/// Not listed in `--help`.
pub fn dead_standard_options() -> Vec<CmdDescr> {
    let mut v = vec![
        removed_option("sharing", "(in favor of the Agda abstract machine)"),
        removed_option("no-sharing", "(in favor of the Agda abstract machine)"),
        removed_option("local-interfaces", "(in 2.8.0)"),
        no_arg(
            "ignore-all-interfaces",
            "ignore all interface files (re-type check everything, including builtin files)",
            ignore_all_interfaces_flag(),
        ),
    ];
    v.extend(dead_pragma_options().into_iter().map(|od| od.map(lift_flag)));
    v
}

/// `deadPragmaOptions`.
pub fn dead_pragma_options() -> Vec<PragmaDescr> {
    let mut v = vec![
        removed_pragma_option("guardedness-preserving-type-constructors", ""),
        removed_pragma_option("no-coverage-check", "in version 2.5.1"),
        removed_pragma_option("no-sort-comparison", ""),
        removed_pragma_option("subtyping", "in version 2.6.3"),
        removed_pragma_option("no-subtyping", "in version 2.6.3"),
        removed_pragma_option("no-flat-split", "in version 2.6.3"),
    ];
    v.push(renamed_no_arg_option(
        "experimental-lossy-unification",
        equality_checking_pragma_options().1.into_iter().find(|o| o.long == vec!["lossy-unification"]).unwrap(),
    ));
    v.push(renamed_no_arg_option(
        "overlapping-instances",
        instance_pragma_options().1.into_iter().find(|o| o.long == vec!["backtracking-instance-search"]).unwrap(),
    ));
    v
}

/// `renamedNoArgOption`: a deprecated option name that resolves to a
/// current one, emitting an [`OptionWarning::OptionRenamed`].
fn renamed_no_arg_option(old: &'static str, new: PragmaDescr) -> PragmaDescr {
    let new_name = new.long[0];
    let ArgDescr::NoArg(flag) = new.arg else {
        unreachable!("renamed options are always NoArg upstream");
    };
    let description = format!("{} (DEPRECATED, use --{new_name})", new.help);
    let flag: Flag<PragmaOptions> = Rc::new(move |o, w| {
        w.push(OptionWarning::OptionRenamed { old_option_name: old.to_string(), new_option_name: new_name.to_string() });
        flag(o, w)
    });
    OptDescr { short: vec![], long: vec![old], arg: ArgDescr::NoArg(flag), help: description }
}

/// Combined table `parsePragmaOptions` runs `getOptSimple` against:
/// `deadPragmaOptions ++ pragmaOptions`.
pub fn dead_pragma_options_and_pragma_options() -> Vec<PragmaDescr> {
    let mut v = dead_pragma_options();
    v.extend(pragma_options());
    v
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::base::run_flags;
    use crate::interaction::options::default::{default_options, default_pragma_options};
    use crate::interaction::options::getopt::{get_opt_prime, ArgOrder};

    fn parse_pragma(argv: &[&str]) -> PragmaOptions {
        let table = pragma_options();
        let argv: Vec<String> = argv.iter().map(|s| s.to_string()).collect();
        let (os, _xs, unrec, errs) = get_opt_prime(
            &ArgOrder::ReturnInOrder(Box::new(|_s: &str| -> Flag<PragmaOptions> { Rc::new(|o, _| Ok(o)) })),
            &table,
            &argv,
        );
        assert!(unrec.is_empty(), "unrecognized: {unrec:?}");
        assert!(errs.is_empty(), "errors: {errs:?}");
        run_flags(default_pragma_options(), &os).0.unwrap()
    }

    fn parse_cmd(argv: &[&str]) -> CommandLineOptions {
        let table = standard_options();
        let argv: Vec<String> = argv.iter().map(|s| s.to_string()).collect();
        let (os, _xs, unrec, errs) = get_opt_prime(
            &ArgOrder::ReturnInOrder(Box::new(|s: &str| input_flag(s))),
            &table,
            &argv,
        );
        assert!(unrec.is_empty(), "unrecognized: {unrec:?}");
        assert!(errs.is_empty(), "errors: {errs:?}");
        run_flags(default_options(), &os).0.unwrap()
    }

    #[test]
    fn safe_disables_sized_types() {
        let o = parse_pragma(&["--safe"]);
        assert!(o.opt_safe());
        assert!(!o.opt_sized_types());
    }

    #[test]
    fn safe_does_not_override_an_explicit_sized_types() {
        let o = parse_pragma(&["--sized-types", "--safe"]);
        assert!(o.opt_safe());
        assert!(o.opt_sized_types(), "explicit --sized-types must survive --safe");
    }

    #[test]
    fn cubical_implies_without_k_and_cubical_compatible() {
        let o = parse_pragma(&["--cubical"]);
        assert_eq!(o.cubical, Some(Cubical::CFull));
        assert!(o.opt_without_k());
        assert!(o.opt_cubical_compatible());
    }

    #[test]
    fn with_k_after_without_k_restores_the_k_rule() {
        let o = parse_pragma(&["--without-K", "--with-K"]);
        assert!(!o.opt_without_k());
    }

    #[test]
    fn boolean_pairs_toggle_correctly() {
        let o = parse_pragma(&["--no-positivity-check"]);
        assert!(!o.opt_positivity_check());
        let o = parse_pragma(&["--positivity-check"]);
        assert!(o.opt_positivity_check());
    }

    #[test]
    fn removed_option_reports_removal() {
        let table = dead_standard_options();
        let argv = vec!["--sharing".to_string()];
        let (os, _xs, unrec, errs) = get_opt_prime(
            &ArgOrder::ReturnInOrder(Box::new(|s: &str| input_flag(s))),
            &table,
            &argv,
        );
        assert!(unrec.is_empty());
        assert!(errs.is_empty());
        let (result, _w) = run_flags(default_options(), &os);
        let err = result.unwrap_err();
        assert!(err.contains("has been removed"), "{err}");
    }

    #[test]
    fn renamed_option_warns_and_still_applies() {
        let table = dead_pragma_options();
        let argv = vec!["--experimental-lossy-unification".to_string()];
        let (os, _xs, unrec, errs) = get_opt_prime(
            &ArgOrder::ReturnInOrder(Box::new(|_s: &str| -> Flag<PragmaOptions> { Rc::new(|o, _| Ok(o)) })),
            &table,
            &argv,
        );
        assert!(unrec.is_empty());
        assert!(errs.is_empty());
        let (result, warnings) = run_flags(default_pragma_options(), &os);
        let opts = result.unwrap();
        assert!(opts.opt_first_order());
        assert_eq!(
            warnings,
            vec![OptionWarning::OptionRenamed {
                old_option_name: "experimental-lossy-unification".to_string(),
                new_option_name: "lossy-unification".to_string()
            }]
        );
    }

    #[test]
    fn include_path_can_be_given_multiple_times() {
        let o = parse_cmd(&["-i", "a", "--include-path=b"]);
        assert_eq!(o.include_paths, vec![std::path::PathBuf::from("b"), std::path::PathBuf::from("a")]);
    }

    #[test]
    fn input_file_flag_rejects_a_second_file() {
        let f = input_flag("a.agda");
        let mut w = Vec::new();
        let o = f(default_options(), &mut w).unwrap();
        let err = (input_flag("b.agda"))(o, &mut w).unwrap_err();
        assert_eq!(err, "only one input file allowed");
    }
}

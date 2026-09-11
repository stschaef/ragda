//! Command-line option types and the argv parser.
//!
//! The Agda-facing option *types* belong to `Agda.Interaction.Options`, which
//! this port places at `agda_driver::interaction::options`.  That module is
//! being written in parallel; until it lands, the [`compat`] submodule below
//! supplies the subset `ragda` actually reads, with the field names that
//! PORTING.md's naming rules predict (`optInputFile` of `CommandLineOptions`
//! becomes `input_file`, and so on).  Build with `--features driver-options`
//! to switch over; nothing outside this file needs to change.
//!
//! The *parser* has no Haskell counterpart worth porting: Agda uses
//! `System.Console.GetOpt`, so what is ported here is GetOpt's behaviour, not
//! Agda code.  The behaviours that matter, all checked against `agda` 2.9.0:
//!
//! * long options take their argument attached (`--include-path=DIR`) or
//!   separate (`--include-path DIR`);
//! * short options take theirs attached (`-iDIR`) or separate (`-i DIR`), and
//!   argument-less short options cluster (`-VI`);
//! * `--help[=TOPIC]` and `-?[TOPIC]` take an *optional* argument, which must
//!   therefore be attached;
//! * a bare `--` ends option processing;
//! * unrecognised options are collected and reported together.
//!
//! # Deviation from the Haskell original
//!
//! Agda's GetOpt suggests a near-miss for an unrecognised short option
//! (``-x (did you mean --js ?)``).  We do not, because the suggestion is drawn
//! from Agda's full option table and we implement a fraction of it; a wrong
//! suggestion is worse than none.  The surrounding text is byte-identical.

use std::path::PathBuf;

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
        /// `optPrintVersion`.
        pub print_version: Option<PrintAgdaVersion>,
        /// `optPrintHelp`.
        pub print_help: Option<Help>,
        /// `optInteractive` (`-I`, the Agda REPL).
        pub interactive: bool,
        /// `optGHCiInteraction` (`--interaction`).
        pub ghci_interaction: bool,
        /// `optJSONInteraction` (`--interaction-json`).
        pub json_interaction: bool,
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
                print_version: None,
                print_help: None,
                interactive: false,
                ghci_interaction: false,
                json_interaction: false,
                pragma_options: PragmaOptions::default(),
            }
        }
    }
}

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
    /// `--conformance-capabilities`: print the conformance harness's handshake
    /// and stop, whatever else is on the command line.
    ///
    /// See [`crate::conformance`] for the wire format and for why the harness
    /// insists on it.
    pub conformance_capabilities: bool,
}

/// Everything a command line parses to.
#[derive(Clone, Debug)]
pub struct Invocation {
    pub agda: CommandLineOptions,
    pub ragda: RagdaOptions,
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

    /// GetOpt's rendering of a required argument that was not supplied.  The
    /// trailing blank line is GetOpt's, and is reproduced deliberately.
    fn missing_argument(opt: &str, arg_name: &str) -> OptionError {
        OptionError(format!(
            "Option error:\noption `{opt}' requires an argument {arg_name}\n\n"
        ))
    }

    fn unrecognized(opts: &[String]) -> OptionError {
        let head = if opts.len() == 1 {
            "Unrecognized option:"
        } else {
            "Unrecognized options:"
        };
        let mut s = String::from(head);
        for o in opts {
            s.push('\n');
            s.push_str(o);
        }
        s.push('\n');
        OptionError(s)
    }
}

/* -------------------------------------------------------------------------- */
/* The parser                                                                 */
/* -------------------------------------------------------------------------- */

/// One entry of the option table.  `arg` is `None` for a flag, `Some(name)`
/// for a flag with a required argument; optional-argument options
/// (`--help`, `-?`) are special-cased in the parser, as they are in GetOpt.
struct Spec {
    short: Option<char>,
    long: &'static str,
    arg: Option<&'static str>,
}

const SPECS: &[Spec] = &[
    Spec {
        short: Some('V'),
        long: "version",
        arg: None,
    },
    Spec {
        short: None,
        long: "numeric-version",
        arg: None,
    },
    Spec {
        short: Some('I'),
        long: "interactive",
        arg: None,
    },
    Spec {
        short: None,
        long: "interaction",
        arg: None,
    },
    Spec {
        short: None,
        long: "interaction-json",
        arg: None,
    },
    Spec {
        short: Some('i'),
        long: "include-path",
        arg: Some("DIR"),
    },
    Spec {
        short: Some('v'),
        long: "verbose",
        arg: Some("N"),
    },
    // ragda-only, below.
    Spec {
        short: None,
        long: "dump-literate",
        arg: None,
    },
    Spec {
        short: None,
        long: "dump-tokens",
        arg: None,
    },
    Spec {
        short: None,
        long: "dump-cst",
        arg: None,
    },
    Spec {
        short: None,
        long: "dump-ast",
        arg: None,
    },
    Spec {
        short: None,
        long: "max-heap-mb",
        arg: Some("N"),
    },
    Spec {
        short: None,
        long: "errors-to-stderr",
        arg: None,
    },
    Spec {
        short: None,
        long: "conformance-capabilities",
        arg: None,
    },
];

fn spec_for_long(name: &str) -> Option<&'static Spec> {
    SPECS.iter().find(|s| s.long == name)
}

fn spec_for_short(c: char) -> Option<&'static Spec> {
    SPECS.iter().find(|s| s.short == Some(c))
}

/// Parse a command line, excluding argv[0].
///
/// `program_name` is argv[0]'s file name, used only in messages, exactly as
/// Agda uses `getProgName`.
pub fn parse(program_name: &str, args: &[String]) -> Result<Invocation, OptionError> {
    let mut inv = Invocation {
        agda: CommandLineOptions {
            program_name: program_name.to_owned(),
            ..CommandLineOptions::default()
        },
        ragda: RagdaOptions::default(),
    };
    let mut unrecognized: Vec<String> = Vec::new();
    let mut only_positionals = false;
    let mut i = 0;

    while i < args.len() {
        let arg = args[i].as_str();
        i += 1;

        if only_positionals || arg == "-" || !arg.starts_with('-') {
            set_input_file(&mut inv, arg)?;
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
            if name == "help" {
                apply_help(&mut inv, attached.as_deref())?;
                continue;
            }
            match spec_for_long(name) {
                None => unrecognized.push(arg.to_owned()),
                Some(spec) => {
                    let value = match spec.arg {
                        None => None,
                        Some(arg_name) => Some(match attached {
                            Some(v) => v,
                            None => {
                                let next = args
                                    .get(i)
                                    .cloned()
                                    .ok_or_else(|| OptionError::missing_argument(arg, arg_name))?;
                                i += 1;
                                next
                            }
                        }),
                    };
                    apply(&mut inv, spec, value.as_deref())?;
                }
            }
            continue;
        }

        // A cluster of short options: `-VI`, `-iDIR`, `-i DIR`, `-?TOPIC`.
        let mut rest = arg[1..].chars();
        while let Some(c) = rest.next() {
            let tail: String = rest.clone().collect();
            if c == '?' {
                let topic = if tail.is_empty() {
                    None
                } else {
                    Some(tail.clone())
                };
                apply_help(&mut inv, topic.as_deref())?;
                rest = "".chars();
                continue;
            }
            match spec_for_short(c) {
                None => {
                    unrecognized.push(format!("-{c}"));
                }
                Some(spec) => match spec.arg {
                    None => apply(&mut inv, spec, None)?,
                    Some(arg_name) => {
                        let value = if tail.is_empty() {
                            let next = args.get(i).cloned().ok_or_else(|| {
                                OptionError::missing_argument(&format!("-{c}"), arg_name)
                            })?;
                            i += 1;
                            next
                        } else {
                            tail
                        };
                        apply(&mut inv, spec, Some(&value))?;
                        rest = "".chars();
                    }
                },
            }
        }
    }

    if !unrecognized.is_empty() {
        return Err(OptionError::unrecognized(&unrecognized));
    }
    Ok(inv)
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

fn apply(inv: &mut Invocation, spec: &Spec, value: Option<&str>) -> Result<(), OptionError> {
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
    match spec.long {
        "version" => inv.agda.print_version = Some(PrintAgdaVersion::PrintAgdaVersion),
        "numeric-version" => {
            inv.agda.print_version = Some(PrintAgdaVersion::PrintAgdaNumericVersion)
        }
        "interactive" => inv.agda.interactive = true,
        "interaction" => inv.agda.ghci_interaction = true,
        "interaction-json" => inv.agda.json_interaction = true,
        "include-path" => inv
            .agda
            .include_paths
            .push(PathBuf::from(value.unwrap_or(""))),
        "verbose" => {
            let (key, level) = parse_verbose(value.unwrap_or(""))?;
            inv.agda.pragma_options.verbose.0.push((key, level));
        }
        "dump-literate" => set_dump(Dump::Literate)?,
        "dump-tokens" => set_dump(Dump::Tokens)?,
        "dump-cst" => set_dump(Dump::Cst)?,
        "dump-ast" => set_dump(Dump::Ast)?,
        "max-heap-mb" => {
            let v = value.unwrap_or("");
            let n: u64 = v.parse().map_err(|_| {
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
        other => unreachable!("option table and applier disagree about {other}"),
    }
    Ok(())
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

    #[test]
    fn long_argument_attached_or_separate() {
        for args in [
            vec!["--include-path=/a", "--include-path", "/b"],
            vec!["--include-path", "/a", "--include-path=/b"],
        ] {
            let inv = p(&args).unwrap();
            assert_eq!(
                inv.agda.include_paths,
                vec![PathBuf::from("/a"), PathBuf::from("/b")]
            );
        }
    }

    #[test]
    fn short_argument_attached_or_separate() {
        let inv = p(&["-i/a", "-i", "/b"]).unwrap();
        assert_eq!(
            inv.agda.include_paths,
            vec![PathBuf::from("/a"), PathBuf::from("/b")]
        );
    }

    #[test]
    fn argumentless_shorts_cluster() {
        let inv = p(&["-VI"]).unwrap();
        assert_eq!(
            inv.agda.print_version,
            Some(PrintAgdaVersion::PrintAgdaVersion)
        );
        assert!(inv.agda.interactive);
    }

    #[test]
    fn double_dash_ends_options() {
        let inv = p(&["--", "--version"]).unwrap();
        assert_eq!(inv.agda.print_version, None);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("--version")));
    }

    /// Byte-for-byte against `agda --nonsense --other` (2.9.0).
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
        let inv = p(&["-v", "10", "-v", "tc.meta:20"]).unwrap();
        assert_eq!(
            inv.agda.pragma_options.verbose.0,
            vec![(vec![], 10), (vec!["tc".to_owned(), "meta".to_owned()], 20)]
        );
        assert!(p(&["-v", "x"]).is_err());
    }

    #[test]
    fn help_argument_must_be_attached() {
        // `--help` with a following word: the word is the input file, as with
        // GetOpt's OptArg.
        let inv = p(&["--help", "File.agda"]).unwrap();
        assert_eq!(inv.agda.print_help, Some(Help::GeneralHelp));
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("File.agda")));
    }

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
        assert_eq!(
            flag.strip_prefix("--")
                .and_then(spec_for_long)
                .map(|s| s.long),
            Some(flag.trim_start_matches('-'))
        );
        assert!(p(&[flag]).unwrap().ragda.conformance_capabilities);
        // It takes no argument and does not swallow the next word.
        let inv = p(&[flag, "File.agda"]).unwrap();
        assert!(inv.ragda.conformance_capabilities);
        assert_eq!(inv.agda.input_file, Some(PathBuf::from("File.agda")));
        // Absent by default.
        assert!(!p(&["File.agda"]).unwrap().ragda.conformance_capabilities);
    }
}

#![forbid(unsafe_code)]
//! `ragda`: the command-line driver.  Mirrors `Agda.Main`.
//!
//! This is the front door of the port and the program the conformance harness
//! runs.  It does three things: parse a command line the way `agda` parses
//! one, walk the front-end pipeline as far as the port currently goes, and
//! report the result in a form that is either byte-identical to Agda's or
//! unmistakably not Agda's.
//!
//! # What a harness needs to know
//!
//! **Exit codes.**  Agda's are ported verbatim in [`exit_code`]; two more are
//! ours:
//!
//! | Code | Meaning |
//! |------|---------|
//! | 0    | success |
//! | 1    | unknown error |
//! | 42   | type-checking error, parse errors included |
//! | 71   | command-line option error |
//! | 113  | interaction command error |
//! | 120  | internal error |
//! | **86**  | **a pipeline stage is not implemented yet** |
//! | **87**  | **the `--max-heap-mb` budget was exceeded** |
//!
//! 86 and 87 are chosen outside the set `agda` 2.9.0 ever returns, so
//! "we have not got there yet" and "we got there and were wrong" are
//! distinguishable from the exit status alone.
//!
//! **Streams.**  Agda prints *every* diagnostic to stdout, errors included
//! (checked: `agda Broken.agda 2>/dev/null` still shows the error, and
//! `2>&1 1>/dev/null` shows nothing).  We match that, so a harness can diff our
//! stdout against Agda's.  Stderr carries only things Agda has no counterpart
//! for: the `unimplemented` marker, the memory-budget message, and `-v`
//! tracing.  `--errors-to-stderr` moves diagnostics to stderr for harnesses
//! that would rather split the streams.
//!
//! **The unimplemented marker.**  One line on stderr,
//! `ragda: unimplemented: <stage>: <detail>`, and exit 86.  The contract is
//! spelled out in [`pipeline`].
//!
//! **The capability handshake.**  `ragda --conformance-capabilities` prints
//! which upstream test suites this build claims and exits 0; see
//! [`conformance`].  The harness credits a binary with nothing until it
//! answers, because upstream `Succeed` cases pass on silence.
//!
//! # Options
//!
//! Every option name `agda` 2.9.0 accepts is accepted here — the table is
//! [`options::SPECS`] plus [`options::PRAGMA_PAIRS`] plus [`options::DEAD`],
//! checked against `agda --print-options` — and `--print-options` prints the
//! list.  Most of them cannot be *obeyed* yet, and
//! [`options`]'s "Accepting is not honouring" says exactly what each one
//! costs: honoured, harmlessly ignored, or recorded so that the pipeline
//! reports `unimplemented` instead of answering under the wrong options.
//!
//! Everything under "ragda-only options" is an addition of this port and has
//! no counterpart in Agda; they are named `--dump-...`, `--max-heap-mb`,
//! `--errors-to-stderr` and `--conformance-capabilities` so that they cannot
//! be mistaken for Agda flags.

mod conformance;
mod dump;
mod exit_code;
#[cfg(all(feature = "typecheck", feature = "warnings"))]
mod iface;
#[cfg(feature = "scope")]
mod imports;
#[cfg(feature = "interaction")]
mod interaction;
#[cfg(feature = "libraries")]
mod libraries;
mod memory;
mod options;
mod pipeline;
#[cfg(feature = "pragma-options")]
mod pragma;
mod report;
mod typecheck;
mod warnings;

use exit_code::{AgdaError, RagdaError};
use options::{Help, Invocation, PrintAgdaVersion};
use pipeline::{Outcome, Stage};
use report::Stream;

/// The name this program calls itself in its own diagnostics.
///
/// A constant, not `argv[0]`: the `unimplemented` and memory-budget markers
/// are machine-read, and they must not change if the binary is renamed or
/// reached through a symlink.  Agda's *own* messages do use `getProgName`, and
/// [`Invocation::agda`]`.program_name` carries that for them.
pub const PROGRAM_NAME: &str = "ragda";

/// This port's version.
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// The Agda release this port tracks.  Bump it deliberately.
pub const AGDA_VERSION: &str = "2.9.0";

/// The stack the pipeline runs on.
///
/// The parser is recursive descent with no depth limit, mirroring `Parser.y`,
/// so nesting depth in the source costs stack.  Linux gives the main thread
/// 8 MB, which is not enough for the deepest cases upstream accepts:
/// `test/Succeed/Issue1108-2.agda` nests 2500 parenthesised applications and
/// is itself Agda's regression test for a stack overflow, and
/// `test/Succeed/Issue5801.agda` is comparable.  GHC grows the stack on
/// demand up to `-K`, so upstream passes both; we have to ask for the room.
///
/// A depth *limit* would be the wrong fix here: these are `Succeed` cases, so
/// rejecting them would be a conformance failure, not a safety net.
const PIPELINE_STACK_BYTES: usize = 256 * 1024 * 1024;

fn main() {
    // Run on a thread with a stack large enough for the deepest accepted
    // input, and propagate the child's exit code.
    let child = std::thread::Builder::new()
        .name("ragda-pipeline".to_owned())
        .stack_size(PIPELINE_STACK_BYTES)
        .spawn(run)
        .expect("spawning the pipeline thread");
    match child.join() {
        Ok(code) => std::process::exit(code),
        // The panic message has already gone out through the default hook.
        Err(_) => std::process::exit(AgdaError::UnknownError.to_int()),
    }
}

fn run() -> i32 {
    let argv: Vec<String> = std::env::args().collect();
    let program_name = argv
        .first()
        .map(|a| {
            std::path::Path::new(a)
                .file_name()
                .map_or(PROGRAM_NAME.to_owned(), |s| {
                    s.to_string_lossy().into_owned()
                })
        })
        .unwrap_or_else(|| PROGRAM_NAME.to_owned());
    let args = argv.get(1..).unwrap_or(&[]).to_vec();

    let inv = match options::parse(&program_name, &args) {
        Ok(inv) => inv,
        Err(e) => {
            // `optionError`.  Note this goes to stdout, as Agda's does.
            Stream::Stdout.print_line(&report::option_error(&program_name, &e.0));
            return AgdaError::OptionError.to_int();
        }
    };
    // From here on, messages that Agda would produce use the name Agda would
    // use (`getProgName`); the port's own markers use `PROGRAM_NAME`.
    let program_name = inv.agda.program_name.clone();
    let errors = Stream::for_options(inv.ragda.errors_to_stderr);

    // A budget is worth installing before anything allocates in earnest.
    if let Some(mb) = inv.ragda.max_heap_mb {
        if !memory::install(mb) {
            eprintln!("{}", memory::unsupported_message());
        }
    }

    // The conformance handshake answers and stops, before any other task and
    // whatever else is on the command line: it is a question about the binary,
    // not about a file.  It must exit 0 — the harness only believes an
    // advertisement from a process that did (`conformance::render`).
    if inv.ragda.conformance_capabilities {
        print!("{}", conformance::render());
        use std::io::Write as _;
        let _ = std::io::stdout().flush();
        return exit_code::SUCCESS;
    }

    // Printing tasks, in `Agda.Main`'s order.
    if let Some(v) = inv.agda.print_version {
        print_version(v);
    }
    if let Some(h) = inv.agda.print_help {
        print_usage(&program_name, h);
    }
    if inv.agda.print_options {
        print_options();
    }
    let printed_something = inv.agda.print_version.is_some()
        || inv.agda.print_help.is_some()
        || inv.agda.print_options;

    // `(runExceptT $ getInteractor bs inputFile opts) >>= \case Left err ->
    // optionError err`.  This is the *mode selection*, and it runs before any
    // mode does anything, so its refusals are faithful even though most of the
    // modes it selects between are unported.
    if let Err(e) = get_interactor(&inv) {
        Stream::Stdout.print_line(&report::option_error(&program_name, &e));
        return AgdaError::OptionError.to_int();
    }

    // Main modes that replace the file pipeline outright.  Agda runs these
    // instead of type checking, so there is nothing for us to fall back on;
    // each one reports itself unimplemented rather than being ignored, which
    // would look like a success that produced no output.
    if let Some(task) = alternate_main_mode(&inv) {
        return report_unsupported(Stage::Read, task);
    }

    // `initialSetup`'s `setCommandLineOptions opts`, which is where
    // `setLibraryPaths` turns the working directory's `.agda-lib` into include
    // paths.  Upstream runs it inside the interactor, i.e. after the printing
    // tasks and after `getInteractor` has chosen a mode, and only when there
    // is a mode to run — so this sits in exactly that place, and a run that
    // has no task ("No task given" below) never reaches it.
    //
    // A library this port cannot honour faithfully is refused, not guessed
    // at; see `crate::libraries`.
    #[cfg(feature = "libraries")]
    let inv = {
        let mut inv = inv;
        if inv.agda.ghci_interaction
            || inv.agda.json_interaction
            || inv.agda.input_file.is_some()
        {
            if let Err(why) = libraries::set_library_paths(&mut inv) {
                return report_unsupported(Stage::Read, &why);
            }
        }
        inv
    };

    // The editor protocols take over the process when asked for, whether or
    // not there is a file, exactly as `getInteractor` does.
    //
    // `--interaction` and `--interaction-json` are served by
    // `agda_driver::interaction` (see [`interaction`]); `-I` and
    // `--emacs-mode` are not, and say so.
    #[cfg(feature = "interaction")]
    if inv.agda.ghci_interaction || inv.agda.json_interaction {
        // `args` goes along as well as `inv`: it is `optionsOnReload`, the
        // baseline a `Cmd_load`'s own option list is layered on top of.
        return interaction::run(
            &program_name,
            &args,
            &inv,
            inv.agda.json_interaction,
        );
    }
    if inv.agda.ghci_interaction
        || inv.agda.json_interaction
        || inv.agda.interactive
        || inv.agda.emacs_mode.is_some()
    {
        let flag = if inv.agda.ghci_interaction {
            "--interaction"
        } else if inv.agda.json_interaction {
            "--interaction-json"
        } else if inv.agda.interactive {
            "-I/--interactive"
        } else {
            "--emacs-mode"
        };
        return report_unsupported(
            Stage::Interaction,
            &format!("{flag} needs the interaction layer (agda_driver::interaction), which is not ported yet"),
        );
    }

    if inv.agda.input_file.is_none() {
        if printed_something {
            return exit_code::SUCCESS;
        }
        Stream::Stdout.print_line(&report::option_error(&program_name, "No task given."));
        return AgdaError::OptionError.to_int();
    }

    trace(&inv, "running the front end");
    match pipeline::run(&inv) {
        Outcome::Ok { stdout } => {
            if !stdout.is_empty() {
                print!("{stdout}");
                use std::io::Write as _;
                let _ = std::io::stdout().flush();
            }
            exit_code::SUCCESS
        }
        Outcome::Failed { text, error } => {
            errors.print_line(&text);
            error.to_int()
        }
        Outcome::Unsupported { stage, detail } => report_unsupported(stage, &detail),
    }
}

/// `Agda.Main.getInteractor`, refusal half.
///
/// Upstream this picks the *interactor* — the function that will run instead
/// of "check the file named on the command line" — and throws an
/// `OptionError` for every combination that does not name exactly one mode.
/// Seven of the fifteen `test/Fail` goldens that record a whole process
/// transcript are those seven errors, and five of them were, until this
/// landed, the entire exit-0 list for `test/Fail`: with no mode selection at
/// all, `ragda --interaction File.agda` started a read-eval-print loop,
/// reached end of input, and exited 0 on a file Agda refuses to look at.
///
/// # Deviation from the Haskell original
///
/// Only the refusals are ported.  Upstream returns `Maybe (Interactor ())`,
/// and the `Just` arms name modes this port either serves elsewhere
/// (`--interaction`, `--interaction-json`, through [`interaction::run`]) or
/// does not serve at all (`-I`, `--build-library`, the backends), so there is
/// nothing to return: `Ok(())` means "no combination was refused, carry on
/// with `run`'s own dispatch".  One consequence is that the `[]` arm's
/// *success* rows are not here either — `--html File.agda` still type checks
/// the file rather than running the HTML backend, exactly as before — while
/// its one failing row, `(Nothing, _:_)`, is.
///
/// The `--only-scope-checking`/`--vim` pair is *not* here: upstream puts that
/// one in `Options.Base.checkOpts`, which runs inside the option parser, and
/// so does this port (see `options::parse`).
fn get_interactor(inv: &Invocation) -> Result<(), String> {
    // `pluralize`: "(no backend)", "backend ghc", "backends (ghc, ocaml)".
    fn pluralize(w: &str, xs: &[&str]) -> String {
        match xs {
            [] => format!("(no {w})"),
            [x] => format!("{w} {x}"),
            _ => format!("{w}s ({})", xs.join(", ")),
        }
    }

    // `enabledFrontends`, in upstream's order: repl, emacs, json, library.
    let mut frontends: Vec<&'static str> = Vec::new();
    if inv.agda.interactive {
        frontends.push("--interactive");
    }
    if inv.agda.ghci_interaction {
        frontends.push("--interaction");
    }
    if inv.agda.json_interaction {
        frontends.push("--interaction-json");
    }
    if inv.agda.build_library {
        frontends.push("--build-library");
    }

    let backends = inv.backends.names();
    let backend_names = pluralize("backend", &backends);

    match frontends.as_slice() {
        // `_:_:_ -> throwError $ "Must not specify multiple " ++ names`.
        [_, _, ..] => Err(format!(
            "Must not specify multiple {}",
            pluralize("frontend", &frontends)
        )),

        // The standard mode of operation.  Only the failing row is ported;
        // see the function docs.
        [] => {
            if inv.agda.input_file.is_none() && !backends.is_empty() {
                Err(format!("No input file specified for {backend_names}"))
            } else {
                Ok(())
            }
        }

        [fe] => {
            // `noBackends fe`, for every frontend.
            if !backends.is_empty() {
                return Err(format!("Cannot mix {fe} with {backend_names}"));
            }
            if *fe == "--build-library" {
                // Issue #8024's sibling check.
                if !inv.agda.use_libs {
                    return Err(
                        "--build-library cannot be combined with --no-libraries".to_owned()
                    );
                }
            } else {
                // `notJustScopeChecking fe`, for the three interactive
                // frontends only.
                if inv.agda.only_scope_checking {
                    return Err(format!(
                        "The --only-scope-checking flag cannot be combined with {fe}"
                    ));
                }
            }
            // `noInputFile fe`, for everything but the repl — `-I` takes an
            // optional file and loads it.
            if *fe != "--interactive" {
                if let Some(f) = &inv.agda.input_file {
                    // `filePath inputFile`: the *absolute* path, because
                    // `Agda.Main` runs `absolute` on it first.
                    let shown = agda_utils::AbsolutePath::new(f)
                        .map_or_else(|_| f.to_string_lossy().into_owned(), |p| {
                            p.as_str().to_owned()
                        });
                    return Err(format!("Must not specify an input file ({shown}) with {fe}"));
                }
            }
            Ok(())
        }
    }
}

/// Which alternate main mode was asked for, if any, and why we cannot run it.
///
/// `Agda.Main`'s `runAgdaWithOptions` picks a *frontend* — build a library,
/// set up the data directory, print where it is — before it ever looks at an
/// input file.  None of those exist here, and quietly skipping one would leave
/// a caller believing the task was done.
fn alternate_main_mode(inv: &Invocation) -> Option<&'static str> {
    if inv.agda.build_library {
        return Some(
            "--build-library needs the .agda-lib reader (agda_driver::interaction::library)",
        );
    }
    if inv.agda.setup {
        return Some("--setup needs an Agda data directory, which this build does not have");
    }
    if inv.agda.print_agda_data_dir {
        return Some(
            "--print-agda-dir/--print-agda-data-dir: this build has no Agda data directory",
        );
    }
    if inv.agda.print_agda_app_dir {
        return Some("--print-agda-app-dir: this build has no Agda application directory");
    }
    None
}

/// `printOptions` / `--print-options`: every option name this binary accepts,
/// one per line, in table order.
///
/// # Deviation from the Haskell original
///
/// Upstream's `printedOptions` also prints one `--flag=VALUE` line per
/// enumerable argument value (all 350-odd `-W...` warning names, say).  We
/// print the bare names only: the value lists live in the warning and profile
/// subsystems, which are not ported, and inventing them would make
/// `--print-options` lie about what we accept.
fn print_options() {
    for name in options::all_long_names() {
        println!("--{name}");
    }
}

/// The single place the `unimplemented` marker is emitted.  Stderr, one line,
/// exit 86.  See [`pipeline`] for the contract.
fn report_unsupported(stage: Stage, detail: &str) -> i32 {
    eprintln!("{}", pipeline::unimplemented_line(stage, detail));
    RagdaError::Unimplemented.to_int()
}

/// `-v` tracing.  Not Agda output: Agda's `-v` needs a debug build and prints
/// type-checker internals.  Ours notes progress through the pipeline on
/// stderr, so that it can never disturb a stdout comparison.
pub fn trace(inv: &Invocation, msg: &str) {
    if verbosity_level(inv) >= 1 {
        eprintln!("{PROGRAM_NAME}: -v: {msg}");
    }
}

fn verbosity_level(inv: &Invocation) -> u32 {
    inv.agda
        .pragma_options
        .verbose
        .0
        .iter()
        .map(|(_, n)| *n)
        .max()
        .unwrap_or(0)
}

/* -------------------------------------------------------------------------- */
/* Version and help                                                           */
/* -------------------------------------------------------------------------- */

/// The optional features this binary was built with, as `(name, description)`.
///
/// The analogue of Agda's cabal flags in `printVersion`, and printed the same
/// way.  While the port is in progress these say which stages actually exist
/// in *this* binary, which is exactly what someone reading a conformance
/// report needs to know.
fn build_flags() -> Vec<(&'static str, &'static str)> {
    let mut fs = Vec::new();
    if cfg!(feature = "literate") {
        fs.push((
            "literate",
            "literate Agda preprocessing via agda_syntax::parser::literate",
        ));
    }
    if cfg!(feature = "lexer") {
        fs.push(("lexer", "tokenisation via agda_syntax::parser::lexer"));
    }
    if cfg!(feature = "driver-options") {
        fs.push((
            "driver-options",
            "option types from agda_driver::interaction::options",
        ));
    }
    fs
}

/// `printVersion`.
///
/// Same shape as `agda --version`: a `NAME version V` line, then, only if
/// there are any, `Built with flags (...)` and one ` - name: description` per
/// flag.  The name says `Ragda`, and the second line names the Agda release
/// this port tracks, because a version string that claimed to be Agda's would
/// make every conformance report a lie.
fn print_version(which: PrintAgdaVersion) {
    match which {
        PrintAgdaVersion::PrintAgdaNumericVersion => println!("{VERSION}"),
        PrintAgdaVersion::PrintAgdaVersion => {
            println!("Ragda version {VERSION}");
            println!("A Rust port of Agda version {AGDA_VERSION}");
            let flags = build_flags();
            if !flags.is_empty() {
                println!("Built with flags (cargo --features)");
                for (n, d) in flags {
                    println!(" - {n}: {d}");
                }
            }
        }
    }
}

/// `printUsage`.
fn print_usage(program_name: &str, help: Help) {
    match help {
        Help::GeneralHelp => {}
        // `HelpTopic` is uninhabited until the warning and error subsystems are
        // ported; the option parser rejects every topic before we get here.
        Help::HelpFor(t) => match t {},
    }
    println!("Ragda version {VERSION}");
    println!();
    println!("Usage: {program_name} [OPTIONS...] [FILE]");
    print!("{}", USAGE_BODY);
}

const USAGE_BODY: &str = r#"
Every option `agda` 2.9.0 accepts is accepted here; `--print-options` lists
them all.  Most cannot yet be *obeyed*, and the difference is visible:

  * an option whose effect exists is honoured (see below);
  * an option whose effect does not exist but cannot change what we print is
    ignored, and that is exactly faithful (`--ignore-interfaces` in a binary
    that reads no interfaces);
  * an option that would change what we print is recorded, and the pipeline
    reports `unimplemented` (exit 86) naming the flag rather than answering
    under the wrong options.

Setup and basic information:

  -V              --version            print version information
                  --numeric-version    print version number
  -?[HELP_TOPIC]  --help[=HELP_TOPIC]  print help
                  --print-options      print every option name we accept

Main modes of operation:

  -I  --interactive       start in interactive mode          [not implemented]
      --interaction       for use with the Emacs mode        [not implemented]
      --interaction-json  for use with other editors         [not implemented]
      --build-library     build the .agda-lib in the cwd     [not implemented]

Project configuration:

  -i DIR  --include-path=DIR     look for imports in DIR
          --no-libraries         don't use any library files
          --no-default-libraries don't use default libraries

Literate Agda:

      --literate-markdown-only-agda-blocks     only ```agda blocks are code
      --no-literate-markdown-only-agda-blocks  all code blocks are code

Diagnostics and output:

  -v N  --verbose=N               set verbosity level to N (x.y.z:N selects a
                                  subsystem)
        --colour[=always|auto|never]  colour diagnostics (we never colour, so
                                  `always` is reported unimplemented)

ragda-only options (these are NOT Agda flags):

      --dump-literate     print the literate layers and stop
      --dump-tokens       print the token stream with ranges and stop
      --dump-cst          print the concrete syntax tree and stop
      --dump-ast          print the abstract syntax tree and stop
      --max-heap-mb=N     exit with an error past N MiB resident, rather than
                          waiting to be OOM-killed
      --errors-to-stderr  send diagnostics to stderr; by default they go to
                          stdout, which is where Agda puts them
      --conformance-capabilities
                          answer the conformance harness's handshake and stop

Exit codes:

    0  success
    1  unknown error
   42  type-checking error (parse errors included)
   71  command-line option error
  113  interaction command error
  120  internal error
   86  a pipeline stage is not implemented yet; stderr carries one line
       reading "ragda: unimplemented: <stage>: <detail>"
   87  the --max-heap-mb budget was exceeded

Codes 86 and 87 are additions of this port; the rest are Agda's own.
"#;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn help_lists_every_exit_code_we_can_return() {
        for code in [0, 1, 42, 71, 113, 120, 86, 87] {
            assert!(
                USAGE_BODY.contains(&format!("{code:>3}  ")),
                "exit code {code} is not documented in --help"
            );
        }
    }

    /// The ragda-only flags must be visibly separated from Agda's, so that
    /// nobody copies one into an Agda invocation and wonders why it fails.
    #[test]
    fn ragda_only_flags_are_marked_as_such() {
        assert!(USAGE_BODY.contains("these are NOT Agda flags"));
        for f in [
            "--dump-literate",
            "--dump-tokens",
            "--dump-cst",
            "--dump-ast",
            "--max-heap-mb",
            "--errors-to-stderr",
            conformance::FLAG,
        ] {
            let after = USAGE_BODY.split("ragda-only options").nth(1).unwrap();
            assert!(after.contains(f), "{f} is not in the ragda-only section");
        }
    }
}

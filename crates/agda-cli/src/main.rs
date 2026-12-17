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
//! list.  [`options`]'s "Accepting is not honouring" says what accepting
//! each one costs: honoured, harmlessly ignored, or recorded so that the
//! pipeline reports `unimplemented` instead of answering under the wrong
//! options.
//!
//! Everything under "ragda-only options" is an addition of this port and has
//! no counterpart in Agda; they are named `--dump-...`, `--max-heap-mb`,
//! `--errors-to-stderr` and `--conformance-capabilities` so that they cannot
//! be mistaken for Agda flags.

#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
mod chase;
mod conformance;
mod dump;
mod exit_code;
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
mod html;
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

/// The global allocator: mimalloc rather than glibc's malloc.  The checker
/// allocates and frees small blocks at a high rate (reduction-machine
/// spines and match states, interning tables), which is the workload
/// mimalloc's per-thread free lists are built for.
/// Declaring it needs no `unsafe` here: the crate
/// implements `GlobalAlloc` itself.
#[cfg(feature = "mimalloc")]
#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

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

/// `parsePosString exprWhereParser (startPos Nothing)`, with this crate's
/// instance of the grammar, for `checkFromStringTC`
/// (`agda_syntax::parser::grammar::parse_string_expr_where`).
fn parse_string_expr_where(s: &str) -> Option<agda_syntax::concrete::ExprWhere> {
    let lexer = agda_syntax::parser::lexer::Lexer::new_expression(
        agda_syntax::position::SrcFile::NONE,
        s,
        agda_syntax::parser::monad::ParseFlags::DEFAULT,
    );
    agda_syntax::parser::grammar::expr_where_parser(lexer).ok()
}

fn main() {
    agda_syntax::parser::grammar::install_string_expr_parser(parse_string_expr_where);
    // An `&Terms` read of an unforced lazily substituted term is a reader
    // this port has not made
    // lazy-aware yet: a refusal (exit 86), not a crash.  It is never a
    // misread, so nothing has been decided wrongly when it fires.
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if let Some(u) = info.payload().downcast_ref::<agda_tc::syntax_internal::UnforcedRead>() {
            let at = info.location().map(|l| format!(" at {l}")).unwrap_or_default();
            eprintln!("{PROGRAM_NAME}: unimplemented: lazy substitution: {u}{at}");
            // The reader to make lazy-aware is the frame above the read.
            if std::env::var_os("RUST_BACKTRACE").is_some() {
                eprintln!("{}", std::backtrace::Backtrace::force_capture());
            }
            std::process::exit(RagdaError::Unimplemented.to_int());
        }
        default_hook(info)
    }));
    // Run on a thread with a stack large enough for the deepest accepted
    // input, and propagate the child's exit code.
    let child = std::thread::Builder::new()
        .name("ragda-pipeline".to_owned())
        .stack_size(PIPELINE_STACK_BYTES)
        .spawn(run)
        .expect("spawning the pipeline thread");
    match child.join() {
        Ok(code) => {
            agda_tc::substitute::lazy::stats::print();
            std::process::exit(code)
        }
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
    // ragda's `--rich-messages`: read by every printer that departs from
    // upstream under it.
    agda_syntax::common::pretty::set_rich_messages(inv.ragda.rich_messages);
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
            || inv.agda.build_library
        {
            if let Err(why) = libraries::set_library_paths(&mut inv) {
                // `libToTCM` raises `typeError $ LibraryError errs`, printed
                // range-less with `formatLibErrors` as the body (every
                // `Err` here is that rendering).  A batch run prints it and
                // exits as for any type error (`test/interaction/Issue2122`,
                // `test/Fail/Installed`); an editor session gets it as an
                // `*Error*` response, which is not rendered here.
                if inv.agda.ghci_interaction || inv.agda.json_interaction {
                    return report_unsupported(Stage::Read, &why);
                }
                errors.print_line(
                    &report::Diagnostic::new(report::Location::NoRange, "LibraryError", why)
                        .to_string(),
                );
                return exit_code::AgdaError::TCMError.to_int();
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
        return report_unsupported(Stage::Interaction, &format!("{flag} is not ported"));
    }

    // `buildLibraryInteractor`: `--build-library` (`getInteractor` has made
    // sure there is no input file with it).
    #[cfg(all(feature = "libraries", feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
    if inv.agda.build_library {
        return build_library(&inv, errors);
    }

    if inv.agda.input_file.is_none() {
        if printed_something {
            return exit_code::SUCCESS;
        }
        Stream::Stdout.print_line(&report::option_error(&program_name, "No task given."));
        return AgdaError::OptionError.to_int();
    }

    // `backendInteraction`'s `sequence_ [ compilerMain backend ... ]`: the
    // HTML backend is the one this build runs (`crate::html`).  Any other
    // enabled backend is still an unhonoured flag, which `pipeline::run`
    // refuses before this.
    if inv.backends.html && inv.ragda.dump.is_some() {
        return report_unsupported(Stage::TypeCheck, "--html with a --dump-* option");
    }
    #[cfg(not(all(feature = "scope", feature = "typecheck", feature = "warnings")))]
    if inv.backends.html {
        return report_unsupported(Stage::TypeCheck, "--html: this build has no HTML backend");
    }

    trace(&inv, "running the front end");
    let out = pipeline::run(&inv);
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
    if inv.backends.html {
        if let Outcome::Ok { stdout } = out {
            use std::io::Write as _;
            print!("{stdout}");
            let _ = std::io::stdout().flush();
            return run_html(&inv);
        }
    }
    finish(out, errors)
}

/// `compilerMain htmlBackend'` after a successful batch check, and the
/// `reportS "html" 1` lines it logs (`displayDebugMessage`'s `putStrLn`).
#[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings"))]
fn run_html(inv: &Invocation) -> i32 {
    let Some(main) = inv.agda.input_file.as_deref() else {
        return report_unsupported(Stage::TypeCheck, "--html with no input file");
    };
    let mut anchored = inv.clone();
    html::anchor_batch_include_paths(&mut anchored);
    match html::compile(&anchored, main) {
        Ok(logs) => {
            use std::io::Write as _;
            for l in logs {
                println!("{l}");
            }
            let _ = std::io::stdout().flush();
            exit_code::SUCCESS
        }
        Err(why) => report_unsupported(Stage::TypeCheck, &format!("the HTML backend: {why}")),
    }
}

/// `Agda.Interaction.BuildLibrary.buildLibrary` (`BuildLibrary.hs:42`): find
/// the `.agda-lib` of the working directory, and check every module in its
/// `include:` directories, in sorted order, each as an import; then
/// `printAccumulatedWarnings`.
///
/// # Deviation from the Haskell original
///
/// `checkAndSetOptionsFromPragma libOpts` is not a separate step: each
/// module's run applies its own library's `flags:` before its own pragmas
/// (`crate::libraries::library_options`), which is what upstream's
/// `setOptionsFromSourcePragmas` does for every module it checks.  The
/// primitive modules are imported by each module's run, as at `-j1`.
#[cfg(all(feature = "libraries", feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
fn build_library(inv: &Invocation, errors: Stream) -> i32 {
    let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
    let includes = match libraries::project_library_includes(&cwd) {
        Ok(Some(i)) => i,
        // `throwError $ GenericException "No library found to build"`.
        Ok(None) => {
            errors.print_line("No library found to build");
            return AgdaError::TCMError.to_int();
        }
        Err(why) => {
            errors.print_line(
                &report::Diagnostic::new(report::Location::NoRange, "LibraryError", why).to_string(),
            );
            return AgdaError::TCMError.to_int();
        }
    };
    let files = chase::library_files(&includes);
    match chase::build_library(inv, &files) {
        chase::Built::Ok => {
            let w = chase::accumulated_warnings();
            if !w.is_empty() {
                print!("{w}");
                use std::io::Write as _;
                let _ = std::io::stdout().flush();
            }
            exit_code::SUCCESS
        }
        chase::Built::Failed(o) => finish(o, errors),
    }
}

/// Print a run's outcome and give its exit code.
fn finish(out: Outcome, errors: Stream) -> i32 {
    match out {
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
        // Only an interaction load audits in `AuditMode::Interaction`, so a
        // batch run cannot get here; if it ever did, a module with goals is
        // not a success, and the honest exit is "cannot say".
        Outcome::Goals(_) => report_unsupported(
            pipeline::Stage::TypeCheck,
            "the module has unsolved goals (an interaction-mode verdict reached the batch driver)",
        ),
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
/// *success* rows are not here either — `--html File.agda` type checks the
/// file and then runs the HTML backend, which `run` does after the check —
/// while its one failing row, `(Nothing, _:_)`, is.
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
    #[cfg(not(all(feature = "libraries", feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options")))]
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

thread_local! {
    /// Set while `crate::pipeline`'s `whole_scopes` scope checks the file a
    /// second time for the scopes a message is printed in: that check's
    /// import decisions are not this invocation's, and a `-v` trace must
    /// report the first one's alone.
    static TRACE_SUPPRESSED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Run `f` with [`trace`] silenced (see [`TRACE_SUPPRESSED`]).
pub fn without_trace<R>(f: impl FnOnce() -> R) -> R {
    let was = TRACE_SUPPRESSED.with(|c| c.replace(true));
    let r = f();
    TRACE_SUPPRESSED.with(|c| c.set(was));
    r
}

/// `-v` tracing.  Not Agda output: Agda's `-v` needs a debug build and prints
/// type-checker internals.  Ours notes progress through the pipeline on
/// stderr, so that it can never disturb a stdout comparison.
pub fn trace(inv: &Invocation, msg: &str) {
    if verbosity_level(inv) >= 1 && !TRACE_SUPPRESSED.with(std::cell::Cell::get) {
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

/// `getVerbosityLevel` (TypeChecking/Monad/Base.hs): no `-v` at all is
/// level 1 for every key; otherwise the value at the longest prefix of `key`
/// that has one, in the trie `verboseFlag` (Interaction/Options/Base.hs:1264)
/// builds -- whose root starts at 1 with the first `-v` and where a later
/// `-v` for the same key replaces an earlier one -- and 0 if none has.
pub fn verbosity_at(inv: &Invocation, key: &[&str]) -> u32 {
    let settings = &inv.agda.pragma_options.verbose.0;
    if settings.is_empty() {
        return 1;
    }
    // (prefix length, level): the root's seed, then the settings in order,
    // so that among equal prefixes the last one given wins.
    let mut best: (usize, u32) = (0, 1);
    for (k, n) in settings {
        let is_prefix = k.len() <= key.len() && k.iter().zip(key).all(|(a, b)| a == b);
        if is_prefix && k.len() >= best.0 {
            best = (k.len(), *n);
        }
    }
    best.1
}

thread_local! {
    /// The `Resp_RunningInfo`s of the interaction load in progress
    /// (`displayDebugMessage`'s `cb $ Resp_RunningInfo n msg`,
    /// TypeChecking/Monad/Debug.hs:174), in the order they were reported.
    /// The interaction loader takes them when the load returns.
    static RUNNING_INFO: std::cell::RefCell<Vec<(u32, String, InfoKind)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// What a [`RUNNING_INFO`] message is, for placing an imported module's
/// warning report among them ([`insert_running_reports`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InfoKind {
    /// Any other `alwaysReportSLn`.
    Plain,
    /// `chaseMsg`.
    Chase,
    /// `reportWarningsForModule`'s `alwaysReportSDoc "warning" 1`: a
    /// rendered report, whose warning headers the info buffer annotates.
    Report,
}

thread_local! {
    /// The `chaseMsg`s of the load in progress, by kind and module.  Upstream
    /// visits a module once per load; this port scope checks a file again to
    /// render an error or to take whole scopes, and that second pass is not
    /// a second visit.
    static CHASED: std::cell::RefCell<std::collections::HashSet<(String, String)>> =
        std::cell::RefCell::new(std::collections::HashSet::new());
    /// A module other than the loaded one was type-checked (`chaseMsg
    /// "Checking"` below the top of the import stack): upstream's
    /// `createInterfaceIsolated` ran, whose first act is `cleanCachedLog`
    /// (`Imports.hs:1193`).  Taken by [`take_import_checked`].
    static IMPORT_CHECKED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Whether a module other than the loaded one was type-checked since the
/// last call ([`IMPORT_CHECKED`]).
pub fn take_import_checked() -> bool {
    IMPORT_CHECKED.with(|c| c.replace(false))
}

/// [`take_import_checked`], without taking it.
pub fn import_checked() -> bool {
    IMPORT_CHECKED.with(std::cell::Cell::get)
}

/// The running info reported since the last call; the next load starts
/// with nothing reported.
pub fn take_running_info() -> Vec<(u32, String)> {
    take_running_info_kinds().into_iter().map(|(l, m, _)| (l, m)).collect()
}

/// [`take_running_info`], with each message's [`InfoKind`].  Every message,
/// the ones already streamed ([`RunningInfoSink`]) included: the caller
/// answers with all of them, and the editor protocol skips what it sent.
pub fn take_running_info_kinds() -> Vec<(u32, String, InfoKind)> {
    CHASED.with(|c| c.borrow_mut().clear());
    STREAM.with(|s| *s.borrow_mut() = InfoStream::default());
    RUNNING_INFO.with(|r| std::mem::take(&mut *r.borrow_mut()))
}

/// Where an interaction load's running info goes as it happens: upstream's
/// `displayDebugMessage` hands each `Resp_RunningInfo` to the interaction
/// output callback at once, which writes it to the editor.  Called with
/// `(level, message, kind)`, in order, for each message whose place among
/// the load's running info is final ([`InfoStream`]).
pub type RunningInfoSink = Box<dyn FnMut(u32, &str, InfoKind)>;

/// A message on its way from a `-j` worker to the load's thread.
pub type Routed = (u32, String, InfoKind);

thread_local! {
    /// The sink of the interaction load in progress, installed for its
    /// main run only ([`with_running_info_sink`]).
    static SINK: std::cell::RefCell<Option<RunningInfoSink>> = const { std::cell::RefCell::new(None) };
    /// What [`SINK`] has been given of [`RUNNING_INFO`], and what holds the
    /// rest back.
    static STREAM: std::cell::RefCell<InfoStream> = std::cell::RefCell::new(InfoStream::default());
    /// Set on a `-j` worker of an interaction load: its running info goes to
    /// the load's thread, which reports it as its own
    /// (`crate::chase`'s `run_workers`).
    static ROUTE: std::cell::RefCell<Option<std::sync::mpsc::Sender<Routed>>> =
        const { std::cell::RefCell::new(None) };
}

/// The streaming state of [`RUNNING_INFO`].
///
/// A message is given to the sink once nothing can be put before it or take
/// it away.  During a load, messages are only appended (deduplicated as they
/// are reported, [`CHASED`]), never removed; what can still change is
///
/// * an import's warning report, inserted at the position its
///   `crate::imports::ReportEvent` was noted at once the cone is checked
///   ([`insert_running_reports`]): each event that may insert one holds back
///   every message from its position on ([`InfoStream::blockers`]) until it is
///   known to insert nothing ([`stream_unblock`]) or the load ends;
/// * the main file's parser warnings, whose highlighting a load that stops
///   on a scope error prints ahead of all its running info
///   (`Session::cmd_load`): a load with any holds everything back
///   ([`stream_hold_all`]).
///
/// What is held back goes out with the load's answer, in the answer's
/// order, so the transcript is the same either way.
#[derive(Default)]
struct InfoStream {
    /// How many [`RUNNING_INFO`] messages, from the start, the sink has
    /// been given.
    emitted: usize,
    /// The positions (as [`running_info_len`]) of the report events that may
    /// still insert a report there: with its module, a checked module's
    /// (which [`stream_unblock`] may settle early); without, one settled
    /// only at the end of the load.
    blockers: Vec<(usize, Option<String>)>,
    hold_all: bool,
    /// [`set_stream_report_words`].
    report_words: Option<Vec<String>>,
}

/// Give the sink every message whose place is final ([`InfoStream`]).
fn stream_running_info() {
    let Some(mut sink) = SINK.with(|s| s.borrow_mut().take()) else { return };
    loop {
        let next = STREAM.with(|s| {
            let s = s.borrow();
            if s.hold_all {
                return None;
            }
            let limit = s.blockers.iter().map(|(p, _)| *p).min().unwrap_or(usize::MAX);
            if s.emitted >= limit {
                return None;
            }
            RUNNING_INFO.with(|r| r.borrow().get(s.emitted).cloned())
        });
        let Some((level, msg, kind)) = next else { break };
        STREAM.with(|s| s.borrow_mut().emitted += 1);
        sink(level, &msg, kind);
    }
    SINK.with(|s| *s.borrow_mut() = Some(sink));
}

/// Run `f` (an interaction load's main run) with its running info streamed
/// to `sink` as it becomes final.  The sink is uninstalled afterwards, also
/// when `f` panics.
pub fn with_running_info_sink<R>(sink: RunningInfoSink, f: impl FnOnce() -> R) -> R {
    struct Uninstall;
    impl Drop for Uninstall {
        fn drop(&mut self) {
            SINK.with(|s| s.borrow_mut().take());
        }
    }
    let _guard = Uninstall;
    SINK.with(|s| *s.borrow_mut() = Some(sink));
    stream_running_info();
    f()
}

/// A report event at `pos` (the [`running_info_len`] when it was noted) may
/// insert a report there: hold back every message from `pos` on
/// ([`InfoStream`]).  `checked` is the module of a `ReportEvent::Checked`,
/// which [`stream_unblock`] may settle before the load ends.
pub fn stream_block(pos: usize, checked: Option<&str>) {
    STREAM.with(|s| s.borrow_mut().blockers.push((pos, checked.map(str::to_owned))));
}

/// The `-W` words of the load's command line, which an import's report is
/// rendered under ([`stream_report_words`]).
pub fn set_stream_report_words(words: Vec<String>) {
    STREAM.with(|s| s.borrow_mut().report_words = Some(words));
}

/// The command line's `-W` words, when the report event of the checked
/// module `module` holds running info back; `None` otherwise, and outside an
/// interaction load.
pub fn stream_report_words(module: &str) -> Option<Vec<String>> {
    STREAM.with(|s| {
        let s = s.borrow();
        s.blockers.iter().any(|(_, m)| m.as_deref() == Some(module)).then(|| s.report_words.clone()).flatten()
    })
}

/// The checked module `module` reports nothing: release what its report
/// event held back.
pub fn stream_unblock(module: &str) {
    let found = STREAM.with(|s| {
        let mut s = s.borrow_mut();
        let before = s.blockers.len();
        s.blockers.retain(|(_, m)| m.as_deref() != Some(module));
        before != s.blockers.len()
    });
    if found {
        stream_running_info();
    }
}

/// Whether every running-info message the load reported so far has gone to
/// the sink, and nothing is held back: what the load prints now goes after
/// all of it, as it does in the answer.  `false` outside a streaming load.
pub fn running_info_all_streamed() -> bool {
    if SINK.with(|s| s.borrow().is_none()) {
        return false;
    }
    let len = RUNNING_INFO.with(|r| r.borrow().len());
    STREAM.with(|s| {
        let s = s.borrow();
        !s.hold_all && s.blockers.is_empty() && s.emitted == len
    })
}

/// Hold back all of the load's running info ([`InfoStream::hold_all`]).
pub fn stream_hold_all() {
    STREAM.with(|s| s.borrow_mut().hold_all = true);
}

/// Send this thread's running info to `route` ([`ROUTE`]); `None` stops.
pub fn route_running_info(route: Option<std::sync::mpsc::Sender<Routed>>) {
    ROUTE.with(|r| *r.borrow_mut() = route);
}

/// Report `msg` through this thread's [`ROUTE`]; `false`, and nothing
/// done, when it has none.
pub fn route_report(level: u32, msg: &str, kind: InfoKind) -> bool {
    ROUTE.with(|r| match r.borrow().as_ref() {
        Some(tx) => {
            let _ = tx.send((level, msg.to_owned(), kind));
            true
        }
        None => false,
    })
}

/// Report a message a `-j` worker routed here, as this load's own.
pub fn push_running_info(level: u32, msg: String, kind: InfoKind) {
    RUNNING_INFO.with(|r| r.borrow_mut().push((level, msg, kind)));
    stream_running_info();
}

/// How many running-info messages the load in progress has reported so far:
/// the position of a message reported now.
pub fn running_info_len() -> usize {
    RUNNING_INFO.with(|r| r.borrow().len())
}

/// The kinds of the running-info messages reported so far.
pub fn running_info_kinds() -> Vec<InfoKind> {
    RUNNING_INFO.with(|r| r.borrow().iter().map(|(_, _, k)| *k).collect())
}

/// Insert level-1 [`InfoKind::Report`] messages, each at the position
/// ([`running_info_len`]) it had when upstream prints it.  `reports` is in
/// printing order, and positions never decrease along it.
pub fn insert_running_reports(reports: Vec<(usize, String)>) {
    // The messages from each inserting event's position on were held back
    // ([`InfoStream`]): none goes before one already streamed.
    debug_assert!(reports.iter().all(|(p, _)| *p >= STREAM.with(|s| s.borrow().emitted)));
    RUNNING_INFO.with(|r| {
        let old = std::mem::take(&mut *r.borrow_mut());
        let mut out = Vec::with_capacity(old.len() + reports.len());
        let mut reports = reports.into_iter().peekable();
        for (i, m) in old.into_iter().enumerate() {
            while let Some((_, msg)) = reports.next_if(|(p, _)| *p <= i) {
                out.push((1, msg, InfoKind::Report));
            }
            out.push(m);
        }
        out.extend(reports.map(|(_, msg)| (1, msg, InfoKind::Report)));
        *r.borrow_mut() = out;
    });
    // Every event is settled.
    STREAM.with(|s| s.borrow_mut().blockers.clear());
    stream_running_info();
}

/// Report `msg` now, as a level-1 [`InfoKind::Report`].
pub fn push_running_report(msg: String) {
    RUNNING_INFO.with(|r| r.borrow_mut().push((1, msg, InfoKind::Report)));
    stream_running_info();
}

/// `alwaysReportSLn key level msg` (TypeChecking/Monad/Debug.hs:253): the
/// message is handed to the interaction output callback as a
/// `Resp_RunningInfo` (`displayDebugMessage`, Debug.hs:174).  An interaction
/// load keeps it for the editor; a batch run has
/// `defaultInteractionOutputCallback` (Interaction/Response.hs), which
/// writes it to stdout at once.
///
/// Not under a `--dump-...`: that stdout is this port's own.
pub fn always_report_s_ln(inv: &Invocation, key: &[&str], level: u32, msg: String) {
    report_running(inv, key, level, msg, InfoKind::Plain);
}

fn report_running(inv: &Invocation, key: &[&str], level: u32, msg: String, kind: InfoKind) {
    if TRACE_SUPPRESSED.with(std::cell::Cell::get) || level > verbosity_at(inv, key) {
        return;
    }
    // A `-j` worker of an interaction load: the load's thread reports it.
    if route_report(level, &msg, kind) {
        return;
    }
    if inv.ragda.interaction_load {
        push_running_info(level, msg, kind);
    } else if inv.ragda.dump.is_none() {
        use std::io::Write;
        let out = std::io::stdout();
        let mut out = out.lock();
        let _ = writeln!(out, "{msg}");
        let _ = out.flush();
    }
}

/// `chaseMsg kind x file` (Interaction/Imports.hs:1261): `Checking M (f).`,
/// `Finished M.` or `Loading M (f).`, indented by the depth of the import
/// stack (`pred . length <$> viewTC eImportStack`; `depth` is that number).
/// `--trace-imports` decides which of them are level 1; the rest are level 2.
pub fn chase_msg(inv: &Invocation, kind: &str, module: &str, file: Option<&str>, depth: usize) {
    let trace_imports = inv.agda.trace_imports;
    if kind == "Checking" && depth > 0 {
        IMPORT_CHECKED.with(|c| c.set(true));
    }
    let level = if (kind == "Checking" && trace_imports > 0)
        || (kind == "Finished" && trace_imports > 1)
        || (kind.starts_with("Loading") && trace_imports > 2)
    {
        1
    } else {
        2
    };
    if TRACE_SUPPRESSED.with(std::cell::Cell::get)
        || !CHASED.with(|c| c.borrow_mut().insert((kind.to_owned(), module.to_owned())))
    {
        return;
    }
    // Under `-j`: a module a worker announced is not announced again by the
    // main run that meets it after its worker failed, and every message
    // carries the worker's `(k/n) ` instead of the import stack's indentation
    // (`indentation <- viewTC eChasePrefix`, Imports.hs:1267).
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options"))]
    let prefix = {
        let prefix = chase::chase_prefix();
        if kind == "Checking" && (chase::is_worker() || prefix.is_some()) {
            if chase::announced(module) {
                return;
            }
            chase::announce(module);
        }
        prefix
    };
    #[cfg(not(all(feature = "scope", feature = "typecheck", feature = "warnings", feature = "pragma-options")))]
    let prefix: Option<String> = None;
    let maybe_file = match file {
        None => ".".to_owned(),
        Some(f) => format!(" ({f})."),
    };
    report_running(
        inv,
        &["import", "chase"],
        level,
        format!("{}{kind} {module}{maybe_file}", prefix.unwrap_or_else(|| " ".repeat(depth))),
        InfoKind::Chase,
    );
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
ragda type checks Agda 2.9.0 code.  It accepts every option `agda` 2.9.0
accepts (`--print-options` lists them).  An option it does not implement is
never silently ignored when it could change the answer: the run stops with
exit code 86 and names the option.

Setup and basic information:

  -V      --version            print version information
          --numeric-version    print version number
  -?      --help               print this help
          --print-options      print every option name ragda accepts

Main modes of operation:

          --build-library      check every module of the .agda-lib file in
                               the current directory
  -j[N]   --parallel[=N]       check up to N modules in parallel; the default
                               is 1, and 0 or no N means one per core
          --interaction        the Emacs-mode protocol: load, give, refine,
                               case split, goal type and context, infer,
                               compute, auto and the other common commands;
                               a command ragda cannot answer replies with an
                               error saying so
          --interaction-json   the same protocol, JSON-encoded

Project configuration:

  -i DIR  --include-path=DIR      look for imports in DIR
  -l LIB  --library=LIB           use library LIB
          --library-file=FILE     use FILE instead of the standard libraries
                                  file
          --no-libraries          don't use any library files
          --no-default-libraries  don't use default libraries

Interface files:

  Checked modules are cached as .agdai files in ragda's own format (Agda's
  are not read), in _build/ in the project root (the directory of the
  .agda-lib), in _build/ beside the source for a file in no project, or
  under $RAGDA_IFACE_DIR if it is set.  The primitive library's go under
  $RAGDA_PRIM_IFACE_DIR, else $XDG_CACHE_HOME/ragda/prim or
  ~/.cache/ragda/prim.  --ignore-interfaces, --ignore-all-interfaces and
  --no-write-interfaces behave as in Agda.

Literate Agda:

      --literate-markdown-only-agda-blocks     only ```agda blocks are code
      --no-literate-markdown-only-agda-blocks  all code blocks are code

Diagnostics and output:

  -v N    --verbose=N          set verbosity level to N (x.y.z:N selects a
                               subsystem)
  -W FLAG --warning=FLAG       set warning flags; a setting that depends on a
                               warning ragda cannot raise exits 86
          --colour[=auto|never]  diagnostics are never coloured, so
                               --colour=always exits 86

Not supported (exit 86):

  -I/--interactive, --emacs-mode, --setup, --print-agda-dir,
  --print-agda-app-dir, --only-scope-checking, --vim, the compiler and
  documentation backends (--compile, --js, --html, --latex, --dependency-graph and their options),
  and some language options, among them --cumulativity, --erasure,
  --cohesion, --flat-split, --polarity and --experimental-irrelevance.

ragda-only options (these are NOT Agda flags):

      --dump-literate     print the literate layers and stop
      --dump-tokens       print the token stream with ranges and stop
      --dump-cst          print the concrete syntax tree and stop
      --dump-ast          print the abstract syntax tree and stop
      --max-heap-mb=N     exit with an error past N MiB resident, rather than
                          waiting to be OOM-killed
      --errors-to-stderr  send diagnostics to stderr; by default they go to
                          stdout, which is where Agda puts them
      --rich-messages     annotate every term in the info buffer, pinpoint
                          type mismatches and mark the sections of goal
                          listings (docs/rich-messages.md); off by default,
                          when every message is Agda's
      --conformance-capabilities
                          answer the conformance harness's handshake and stop

Exit codes:

    0  success
    1  unknown error
   42  type-checking error (parse errors included)
   71  command-line option error
  113  interaction command error
  120  internal error
   86  ragda cannot decide this input (an unsupported option, feature or
       stage); stderr carries one line reading
       "ragda: unimplemented: <stage>: <detail>"
   87  the --max-heap-mb budget was exceeded

Codes 86 and 87 are additions of this port; the rest are Agda's own.
"#;

#[cfg(test)]
mod tests {
    use super::*;

    fn inv(args: &[&str]) -> Invocation {
        let args: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        options::parse(PROGRAM_NAME, &args).expect("parses")
    }

    /// `getVerbosityLevel` over the trie `verboseFlag` builds.
    #[test]
    fn verbosity_is_the_longest_prefix_and_one_by_default() {
        let key = ["import", "chase"];
        assert_eq!(verbosity_at(&inv(&[]), &key), 1);
        assert_eq!(verbosity_at(&inv(&["-v0"]), &key), 0);
        // The first `-v` seeds the root with 1.
        assert_eq!(verbosity_at(&inv(&["-vtc.decl:5"]), &key), 1);
        assert_eq!(verbosity_at(&inv(&["-v0", "-vimport:7"]), &key), 7);
        assert_eq!(verbosity_at(&inv(&["-vimport.chase:3", "-vimport:7"]), &key), 3);
        assert_eq!(verbosity_at(&inv(&["-vimport.chase.x:9", "-v2"]), &key), 2);
        assert_eq!(verbosity_at(&inv(&["-v5", "-v0"]), &key), 0);
    }

    /// `chaseMsg`: reported in an interaction load only, once per module,
    /// and not at all under `-v0` or `--trace-imports=0`.
    #[test]
    fn chase_msg_reports_checking_at_level_one() {
        let _ = take_running_info();
        let mut i = inv(&[]);
        // A batch run writes the line to stdout and keeps nothing.
        chase_msg(&i, "Checking", "B", Some("/d/B.agda"), 0);
        assert!(take_running_info().is_empty());
        i.ragda.interaction_load = true;
        chase_msg(&i, "Checking", "M", Some("/d/M.agda"), 0);
        chase_msg(&i, "Checking", "M.N", Some("/d/M/N.agda"), 1);
        chase_msg(&i, "Checking", "M", Some("/d/M.agda"), 0);
        chase_msg(&i, "Finished", "M", None, 0);
        assert_eq!(
            take_running_info(),
            vec![
                (1, "Checking M (/d/M.agda).".to_owned()),
                (1, " Checking M.N (/d/M/N.agda).".to_owned()),
            ]
        );
        for quiet in [&["-v0"][..], &["--trace-imports=0"][..]] {
            let mut i = inv(quiet);
            i.ragda.interaction_load = true;
            chase_msg(&i, "Checking", "M", Some("/d/M.agda"), 0);
            assert!(take_running_info().is_empty());
        }
    }

    /// The sink gets each message once its place is final: up to a report
    /// event that may insert before it, until the event is settled; the
    /// inserted report in its place; nothing under `hold_all`; and the
    /// answer still holds every message.
    #[test]
    fn running_info_streams_what_is_final_in_order() {
        let _ = take_running_info();
        let got: std::rc::Rc<std::cell::RefCell<Vec<String>>> = Default::default();
        let log = got.clone();
        let mut i = inv(&[]);
        i.ragda.interaction_load = true;
        let all = with_running_info_sink(Box::new(move |_, m, _| log.borrow_mut().push(m.to_owned())), || {
            chase_msg(&i, "Checking", "M", Some("/d/M.agda"), 0);
            chase_msg(&i, "Checking", "A", Some("/d/A.agda"), 1);
            // A's report event, then B's, then one that settles only at the
            // end (a read interface's).
            stream_block(running_info_len(), Some("A"));
            chase_msg(&i, "Checking", "B", Some("/d/B.agda"), 1);
            stream_block(running_info_len(), Some("B"));
            chase_msg(&i, "Checking", "C", Some("/d/C.agda"), 1);
            stream_block(running_info_len(), None);
            chase_msg(&i, "Checking", "D", Some("/d/D.agda"), 1);
            assert_eq!(*got.borrow(), vec!["Checking M (/d/M.agda).", " Checking A (/d/A.agda)."]);
            stream_unblock("B");
            assert_eq!(got.borrow().len(), 2, "A's event still holds B back");
            stream_unblock("A");
            assert_eq!(got.borrow().len(), 4, "up to the unsettled event: {:?}", got.borrow());
            insert_running_reports(vec![(4, "\nreport".to_owned())]);
            assert_eq!(got.borrow().len(), 6, "{:?}", got.borrow());
            assert_eq!(got.borrow()[4], "\nreport");
            stream_hold_all();
            chase_msg(&i, "Checking", "E", Some("/d/E.agda"), 1);
            assert_eq!(got.borrow().len(), 6);
            take_running_info()
        });
        assert_eq!(all.len(), 7);
        assert_eq!(all.iter().take(6).map(|(_, m)| m.clone()).collect::<Vec<_>>(), *got.borrow());
        // Uninstalled: a later report goes nowhere but the buffer.
        chase_msg(&{ let mut j = inv(&[]); j.ragda.interaction_load = true; j }, "Checking", "Z", None, 0);
        assert_eq!(got.borrow().len(), 6);
        let _ = take_running_info();
    }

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
            "--rich-messages",
            conformance::FLAG,
        ] {
            let after = USAGE_BODY.split("ragda-only options").nth(1).unwrap();
            assert!(after.contains(f), "{f} is not in the ragda-only section");
        }
    }
}

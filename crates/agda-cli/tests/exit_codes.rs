#![forbid(unsafe_code)]
//! End-to-end checks on the *process*: exit status, which stream each kind of
//! message goes to, and the two things a conformance harness reads.
//!
//! The unit tests in `src/` check the functions; only running the binary
//! checks the contract, and the contract is what the harness depends on.  A
//! reported regression — `ragda` printing `ragda: unimplemented: lex: …` and
//! then exiting 0 — is exactly the kind of thing no unit test can catch,
//! because it lives in `fn run`'s return value.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

/// Exit codes, from `src/exit_code.rs`.
const SUCCESS: i32 = 0;
const TCM_ERROR: i32 = 42;
const OPTION_ERROR: i32 = 71;
const UNIMPLEMENTED: i32 = 86;

/// The literal prefix of the unimplemented marker.  `ragda`, not `argv[0]`.
const MARKER: &str = "ragda: unimplemented: ";

fn run(args: &[&str]) -> (i32, String, String) {
    run_env(args, &[])
}

/// [`run`], with extra environment variables (`Agda_datadir`, chiefly).
fn run_env(args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    let mut cmd = Command::new(RAGDA);
    cmd.args(args);
    // Never next to the shipped primitive library: interfaces go to a temp dir.
    cmd.env("RAGDA_IFACE_DIR", std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("ragda-test-iface"));
    // The interaction protocols write highlighting to temporary files that
    // their reader is meant to delete; keep those out of `/tmp` too.
    cmd.env("TMPDIR", child_tmp());
    for (k, v) in env {
        cmd.env(k, v);
    }
    // `checkModuleName` (`FindFile.hs:227`) is ported: a file must sit where
    // its module name says *relative to an include directory*, and with no
    // `-i` the include directory is `.`.  The scratch files below live in a
    // temporary directory of their own, so a run that names no include
    // directory is made from the file's directory — which is how `agda` has
    // to be run on them too (from anywhere else it says
    // `[ModuleNameDoesntMatchFileName]`).  Runs that pass `-i` choose their
    // own include directories and are left alone.
    let names_include = args
        .iter()
        .any(|a| *a == "-i" || a.starts_with("--include-path") || (a.starts_with("-i") && a.len() > 2));
    if !names_include {
        if let Some(f) = args.last().map(std::path::Path::new) {
            if f.is_absolute() && f.is_file() {
                if let Some(d) = f.parent() {
                    cmd.current_dir(d);
                }
            }
        }
    }
    let out: Output = cmd
        .output()
        .expect("the binary under test should be runnable");
    (
        out.status.code().expect("should not be killed by a signal"),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// [`run`], with something on standard input.  The interaction protocols read
/// commands from there.
fn run_with_stdin(args: &[&str], stdin: &str) -> String {
    use std::io::Write as _;
    let mut child = Command::new(RAGDA)
        .args(args)
        .env("RAGDA_IFACE_DIR", std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("ragda-test-iface"))
        .env("TMPDIR", child_tmp())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary under test should be runnable");
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(stdin.as_bytes())
        .expect("writing the command");
    let out = child.wait_with_output().expect("waiting for the child");
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// This test process's scratch directory, under Cargo's per-package test
/// directory rather than the system's: these tests used to leave ~45
/// directories per run in `/tmp` for ever, and every `ragda` run lists the
/// ancestors of its file looking for an `.agda-lib`.
///
/// A process cannot reliably clean up after itself on the way out (statics
/// are not dropped), so the first use sweeps instead: every sibling left by
/// a process that no longer exists is removed.  What stays behind is at
/// most one run's worth.
fn scratch_root() -> &'static std::path::Path {
    static ROOT: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    ROOT.get_or_init(|| {
        let base = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("exit-codes");
        std::fs::create_dir_all(&base).expect("temp dir");
        if let Ok(rd) = std::fs::read_dir(&base) {
            for e in rd.flatten() {
                let stale = e
                    .file_name()
                    .to_str()
                    .and_then(|n| n.parse::<u32>().ok())
                    .is_some_and(|pid| !std::path::Path::new(&format!("/proc/{pid}")).exists());
                if stale {
                    let _ = std::fs::remove_dir_all(e.path());
                }
            }
        }
        let root = base.join(std::process::id().to_string());
        std::fs::create_dir_all(&root).expect("temp dir");
        root
    })
}

/// `TMPDIR` for the processes under test: inside [`scratch_root`], so it is
/// swept with it.
fn child_tmp() -> PathBuf {
    let d = scratch_root().join("tmp");
    std::fs::create_dir_all(&d).expect("temp dir");
    d
}

/// An `.agda` file in a fresh temporary directory, so that nothing depends on
/// the working directory or on a reference checkout being present.
fn scratch_file(name: &str, contents: &str) -> PathBuf {
    let dir = scratch_root().join(name.replace(['/', '.'], "_"));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(name);
    std::fs::write(&path, contents).expect("temp file");
    path
}

fn agda_file() -> PathBuf {
    scratch_file("Scratch.agda", "module Scratch where\n\npostulate A : Set\n")
}

/* -------------------------------------------------------------------------- */
/* --interaction-exit-on-error                                                */
/* -------------------------------------------------------------------------- */

/// `ragda --interaction --interaction-exit-on-error`, fed `script`: the exit
/// code and the transcript.
fn run_interaction_exiting(dir: &Path, script: &str) -> (i32, String) {
    use std::io::Write as _;
    let mut child = Command::new(RAGDA)
        .args(["--interaction", "--interaction-exit-on-error"])
        .current_dir(dir)
        .env("RAGDA_IFACE_DIR", std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("ragda-test-iface"))
        .env("TMPDIR", child_tmp())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("the binary under test should be runnable");
    child
        .stdin
        .take()
        .expect("piped stdin")
        .write_all(script.as_bytes())
        .expect("writing the commands");
    let out = child.wait_with_output().expect("waiting for the child");
    (
        out.status.code().expect("should not be killed by a signal"),
        String::from_utf8_lossy(&out.stdout).into_owned(),
    )
}

/// `optExitOnError`: a command line `parseIOTCM` rejects ends the session
/// with `CommandError` (113), a command that raises ends it with `TCMError`
/// (42) once `handleErr` has printed, and a session with neither ends at end
/// of input with 0.  Exit codes are agda 2.9.0's.
#[test]
fn interaction_exit_on_error_exits_with_the_error_code() {
    let f = scratch_file("ExitOnErr.agda", "module ExitOnErr where\n\nx : Set\nx = y\n");
    let dir = f.parent().unwrap();
    let load = "IOTCM \"ExitOnErr.agda\" None Indirect (Cmd_load \"ExitOnErr.agda\" [])\n";
    let version = "IOTCM \"ExitOnErr.agda\" None Indirect Cmd_show_version\n";

    let (code, out) = run_interaction_exiting(dir, &format!("{version}bogus\n{version}"));
    assert_eq!(code, 113, "{out:?}");
    assert_eq!(out.matches("*Agda Version*").count(), 1, "{out:?}");

    let (code, out) = run_interaction_exiting(dir, &format!("{load}{version}"));
    assert_eq!(code, TCM_ERROR, "{out:?}");
    assert!(out.contains("error: [NotInScope]"), "{out:?}");
    assert!(out.contains(r#"(agda2-info-action "*Error*" "ExitFailure 42" nil)"#), "{out:?}");
    assert!(!out.contains("*Agda Version*"), "{out:?}");

    let (code, out) = run_interaction_exiting(dir, version);
    assert_eq!(code, SUCCESS, "{out:?}");
}

/* -------------------------------------------------------------------------- */
/* The unimplemented contract                                                 */
/* -------------------------------------------------------------------------- */

/// The one that regressed: the marker and the exit code must travel together.
/// Whatever stage this build stops at, if it says `unimplemented` it must exit
/// 86, print nothing to stdout on that account, and use exactly one line.
#[test]
fn the_unimplemented_marker_comes_with_exit_86() {
    let f = agda_file();
    let path = f.to_str().unwrap();
    // Every depth of the pipeline, so this test keeps holding as stages land:
    // whichever of these is not implemented yet must obey the contract.
    for args in [
        vec![path],
        vec!["--dump-literate", path],
        vec!["--dump-tokens", path],
        vec!["--dump-cst", path],
        vec!["--dump-ast", path],
    ] {
        let (code, stdout, stderr) = run(&args);
        if !stderr.contains(MARKER) {
            // The stage is implemented in this build; nothing to check.
            assert_ne!(
                code, UNIMPLEMENTED,
                "{args:?} exited 86 without the marker (stderr {stderr:?})"
            );
            continue;
        }
        assert_eq!(
            code, UNIMPLEMENTED,
            "{args:?} printed the unimplemented marker but exited {code}"
        );
        let marker_lines: Vec<&str> = stderr.lines().filter(|l| l.contains(MARKER)).collect();
        assert_eq!(marker_lines.len(), 1, "{args:?}: {stderr:?}");
        assert!(marker_lines[0].starts_with(MARKER), "{:?}", marker_lines[0]);
        // `<stage>` is a bare identifier: no spaces, no colons.
        let stage = marker_lines[0][MARKER.len()..]
            .split(':')
            .next()
            .expect("a stage name");
        assert!(
            !stage.is_empty() && !stage.contains(' '),
            "stage name {stage:?} is not harness-safe"
        );
        assert!(stdout.is_empty(), "{args:?} wrote to stdout: {stdout:?}");
    }
}

/// The editor protocols that are *not* served are a mode, not a stage, and
/// must report themselves the same way.
///
/// `--interaction` and `--interaction-json` used to be in this list; they are
/// served now (see `src/interaction.rs`), so their test is
/// [`the_emacs_protocol_runs_and_ends_at_end_of_input`] below.
#[test]
fn the_unserved_interaction_modes_exit_86() {
    for flag in ["-I", "--emacs-mode=setup"] {
        let (code, stdout, stderr) = run(&[flag]);
        assert_eq!(code, UNIMPLEMENTED, "{flag}: {stderr}");
        assert!(stderr.contains("ragda: unimplemented: interaction: "), "{stderr}");
        assert!(stdout.is_empty());
    }
}

/// `getInteractor`'s refusals, against the `test/Fail` goldens that record
/// them.
///
/// These were the whole of `test/Fail`'s exit-0 list: with no mode selection,
/// `ragda --interaction File.agda` started a read-eval-print loop, hit end of
/// input and exited 0 on a file `agda` refuses to open.  A `Fail` case
/// reaching exit 0 is the one unacceptable outcome in this project, so each
/// message is pinned to the golden that records it, byte for byte after the
/// harness's own `agda`-for-`ragda` rename.
#[test]
fn the_mode_selection_refuses_what_agda_refuses() {
    // `agda/test/Fail/<name>.err`, the `out >` lines, minus the trailing
    // "Run '<prog> --help' ..." that `option_error` appends.
    let cases: &[(&[&str], &str)] = &[
        (
            &["--interaction", "--interaction-json"],
            "Error: Must not specify multiple frontends (--interaction, --interaction-json)",
        ),
        (
            &["--only-scope-checking", "--interaction"],
            "Error: The --only-scope-checking flag cannot be combined with --interaction",
        ),
        (
            &["--only-scope-checking", "--interaction-json"],
            "Error: The --only-scope-checking flag cannot be combined with --interaction-json",
        ),
        (
            &["--only-scope-checking", "--interactive"],
            "Error: The --only-scope-checking flag cannot be combined with --interactive",
        ),
        (
            // `checkOpts`, not `getInteractor` — note the full stop.
            &["--only-scope-checking", "--vim"],
            "Error: The --only-scope-checking flag cannot be combined with --vim.",
        ),
        (
            &["--interaction", "--html"],
            "Error: Cannot mix --interaction with backend HTML",
        ),
        (
            &["--build-library", "--html"],
            "Error: Cannot mix --build-library with backend HTML",
        ),
    ];
    for (args, want) in cases {
        let (code, stdout, stderr) = run(args);
        assert_eq!(code, OPTION_ERROR, "{args:?}: {stderr}");
        assert_eq!(stdout.lines().next().unwrap_or(""), *want, "{args:?}");
        assert!(
            stdout.lines().nth(1).unwrap_or("").starts_with("Run '"),
            "{stdout:?}"
        );
    }

    // The eighth golden needs a file, and the message quotes its *absolute*
    // path because `Agda.Main` runs `absolute` before `getInteractor`.
    let dir = scratch_root().join("mode");
    std::fs::create_dir_all(&dir).unwrap();
    let f = dir.join("Interaction-and-input-file.agda");
    std::fs::write(&f, "module Interaction-and-input-file where\n").unwrap();
    let (code, stdout, _) = run(&["--interaction", f.to_str().unwrap()]);
    assert_eq!(code, OPTION_ERROR);
    assert_eq!(
        stdout.lines().next().unwrap_or(""),
        format!(
            "Error: Must not specify an input file ({}) with --interaction",
            f.canonicalize().unwrap().display()
        )
    );
    std::fs::remove_dir_all(&dir).ok();

    // And the combinations that are *not* refused stay unrefused: a backend
    // flag with a file is the ordinary mode of operation, and a lone frontend
    // is the mode this port serves.
    assert_ne!(run(&["--interaction"]).0, OPTION_ERROR);
    assert_ne!(run(&["--html", "F.agda"]).0, OPTION_ERROR);
}

/// `--interaction` with no input runs the read-eval-print loop, writes the
/// prompt and exits 0 at end of input, exactly as `agda --interaction` does.
#[test]
fn the_emacs_protocol_runs_and_ends_at_end_of_input() {
    let (code, stdout, stderr) = run(&["--interaction"]);
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(stdout, "Agda2> ");
    assert!(stderr.is_empty(), "{stderr}");

    let (code, stdout, stderr) = run(&["--interaction-json"]);
    assert_eq!(code, 0, "{stderr}");
    assert_eq!(stdout, "JSON> ");
}

/// `Cmd_load` says `"Checked"` exactly when the front end does, and answers an
/// empty goal list only for a file it can see has no holes.
///
/// Two properties, and the second is the one that can go wrong silently:
///
/// * a module the command line accepts is `Checked` here too — an interaction
///   command must not refuse what `ragda File.agda` accepts, nor accept what
///   it refuses;
/// * a module with a hole in it is **not** answered with `'()`, because this
///   port does not register interaction points and an empty goal list would
///   tell the user their file has no holes when nothing looked.
#[test]
fn a_load_reports_checked_only_with_an_empty_goal_list_it_can_prove() {
    let dir = scratch_root().join("load");
    std::fs::create_dir_all(&dir).unwrap();
    // A file that needs nothing at all: no imports, no definitions to check.
    let f = dir.join("Empty.agda");
    std::fs::write(&f, "module Empty where\n").unwrap();
    let cmd = format!(
        "IOTCM {0:?} None Indirect (Cmd_load {0:?} [])\n",
        f.to_string_lossy()
    );

    let out = run_with_stdin(&["--interaction", "--no-libraries"], &cmd);
    assert!(out.contains(r#"(agda2-status-action "Checked")"#), "{out}");
    assert!(out.contains(r#"(agda2-info-action "*All Done*" "" nil)"#), "{out}");
    assert!(out.contains("(agda2-goals-action '())"), "{out}");
    // And the command line agrees, which is the property that matters: the
    // protocol certifies no module the checker would not.
    assert_eq!(run(&["--no-libraries", f.to_str().unwrap()]).0, 0);

    // A goal command on a file with no holes is `NoSuchInteractionPoint`, not
    // a fabricated answer.
    let cmd = format!(
        "IOTCM {0:?} None Indirect (Cmd_load {0:?} [])\n\
         IOTCM {0:?} None Indirect (Cmd_goal_type_context Normalised 0 noRange \"\")\n",
        f.to_string_lossy()
    );
    let out = run_with_stdin(&["--interaction", "--no-libraries"], &cmd);
    assert!(out.contains("Interaction.NoSuchInteractionPoint"), "{out}");
    assert!(out.contains("Unknown interaction point ?0"), "{out}");

    // The gate, exercised on its own: a module the checker certifies exactly
    // as it certified `Empty.agda`, differing only by a `?` in a comment and
    // in a name.  Neither is a hole: the text scan finds the character and
    // the lexer then finds no `SymQuestionMark` token, so the answer is
    // `Checked` with no goals, as `agda` answers it.
    let g = dir.join("Question.agda");
    std::fs::write(&g, "module Question where\n-- ?\npostulate is-it? : Set\n").unwrap();
    assert_eq!(run(&["--no-libraries", g.to_str().unwrap()]).0, 0);
    let cmd = format!(
        "IOTCM {0:?} None Indirect (Cmd_load {0:?} [])\n",
        g.to_string_lossy()
    );
    let out = run_with_stdin(&["--interaction", "--no-libraries"], &cmd);
    assert!(out.contains(r#"(agda2-status-action "Checked")"#), "{out}");
    assert!(out.contains("(agda2-goals-action '())"), "{out}");

    // And a real hole: `Cmd_load` answers with the goal (upstream's
    // `Cmd_metas` continuation, `Verdict::Goals`), and never with `Checked`.
    // The batch run still rejects it, as `agda` does.
    let h = dir.join("Hole.agda");
    std::fs::write(&h, "module Hole where\npostulate A : Set\na : A\na = ?\n").unwrap();
    let cmd = format!(
        "IOTCM {0:?} None Indirect (Cmd_load {0:?} [])\n",
        h.to_string_lossy()
    );
    let out = run_with_stdin(&["--interaction", "--no-libraries"], &cmd);
    assert!(!out.contains(r#"(agda2-status-action "Checked")"#), "{out}");
    // The goal listing carries text properties after `nil` unless --color=never.
    assert!(out.contains(r#"(agda2-info-action "*All Goals*" "?0 : A" nil"#), "{out}");
    assert!(out.contains("(agda2-goals-action '(0))"), "{out}");
    assert_ne!(run(&["--no-libraries", h.to_str().unwrap()]).0, 0);

    // A load that carries its own options (25 of upstream's 465 interaction
    // scripts do) is run under them, not refused: the failure it reports must
    // be about the file, not about the option list.
    let cmd = format!(
        "IOTCM {0:?} None Indirect (Cmd_load {0:?} [\"--ignore-interfaces\"])\n",
        f.to_string_lossy()
    );
    let out = run_with_stdin(&["--interaction", "--no-libraries"], &cmd);
    assert!(!out.contains("the options this load carries"), "{out}");

    std::fs::remove_dir_all(&dir).ok();
}

/// An alternate main mode is not silently skipped: a caller that asked for
/// `--setup` must not be told it succeeded (`--build-library` is
/// served: `crate::chase`, `scripts/par-oracle.sh`).
#[test]
fn an_alternate_main_mode_exits_86() {
    let (code, _, stderr) = run(&["--setup"]);
    assert_eq!(code, UNIMPLEMENTED);
    assert!(stderr.contains("ragda: unimplemented: read: "), "{stderr}");
}

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

/// The blocker this work removed: the whole `agda/test` suite passes flags
/// like these, and every one of them used to exit 71 before a file was opened.
#[test]
fn a_real_test_suite_command_line_is_accepted() {
    let f = agda_file();
    let dir = f.parent().unwrap().to_str().unwrap().to_owned();
    let path = f.to_str().unwrap().to_owned();
    // `agda/test/Succeed/Tests.hs` plus `Utils.hs`, verbatim in spirit.
    let args = [
        "-v0",
        &format!("-i{dir}"),
        "-itest/",
        &path,
        "-vimpossible:10",
        "-vwarning:1",
        "--double-check",
        "--ghc-flag=-outputdir=/tmp/ragda-test",
        "--no-libraries",
        "--ignore-interfaces",
        "--vim",
        "--dump-tokens",
    ]
    .iter()
    .map(|s| s.to_string())
    .collect::<Vec<_>>();
    let borrowed: Vec<&str> = args.iter().map(String::as_str).collect();
    let (code, _, stderr) = run(&borrowed);
    assert_ne!(
        code, OPTION_ERROR,
        "a real Succeed command line was rejected: {stderr}"
    );
    // With `--features lexer` this is a successful token dump; without it the
    // lexer stage reports itself, which is still not an option error.
    assert!(
        code == SUCCESS || code == UNIMPLEMENTED,
        "unexpected exit {code}: {stderr}"
    );
}

/// `+RTS … -RTS` reaches us because we are not a GHC program; 8 cases in
/// `agda/test` pass it.
#[test]
fn rts_options_are_stripped() {
    let f = agda_file();
    let (code, _, stderr) = run(&[
        "+RTS",
        "-M10M",
        "-A1M",
        "-RTS",
        "--no-libraries",
        f.to_str().unwrap(),
        "--dump-tokens",
    ]);
    assert_ne!(code, OPTION_ERROR, "{stderr}");
}

/// An option error is still an option error, on stdout, exit 71 — that is
/// Agda's behaviour and a harness diffs against it.
#[test]
fn an_unrecognized_option_still_exits_71() {
    let (code, stdout, _) = run(&["--definitely-not-a-flag"]);
    assert_eq!(code, OPTION_ERROR);
    assert!(stdout.starts_with("Error: Unrecognized option:"), "{stdout:?}");
}

/// `--print-options` must list every name we accept, and must agree with the
/// table: that is what makes it usable to check our coverage against
/// `agda --print-options`.
#[test]
fn print_options_lists_the_table() {
    let (code, stdout, _) = run(&["--print-options"]);
    assert_eq!(code, SUCCESS);
    let names: Vec<&str> = stdout.lines().collect();
    // `+ 6`: `--erased-funext`, `--erased-propext`, `--erased-quotients` and
    // the `--no-` twins `lookup_long` derives for them.  See
    // `options::tests::the_irregular_pragma_flags_are_present`.
    // `+ 8`: ragda's own options, `--rich-messages` among them.
    assert_eq!(names.len(), 172 + 24 + 11 + 8 + 6);
    assert!(names.iter().all(|l| l.starts_with("--")));
    // A spot check across the groups the test suites actually use.
    for f in [
        "--no-libraries",
        "--ignore-interfaces",
        "--double-check",
        "--no-double-check",
        "--vim",
        "--safe",
        "--only-scope-checking",
        "--ghc-flag",
        "--warning",
        "--build-library",
        "--literate-markdown-only-agda-blocks",
    ] {
        assert!(names.contains(&f), "{f} is missing from --print-options");
    }
}

/* -------------------------------------------------------------------------- */
/* The capability handshake                                                   */
/* -------------------------------------------------------------------------- */

/// The harness reads stdout and stderr together, requires exit 0, and takes
/// the `suites:` line as the claim.  Reimplemented here against the real
/// process, because `src/conformance.rs`'s own test only checks the string.
#[test]
fn the_capability_handshake_exits_zero_and_parses() {
    let (code, stdout, stderr) = run(&["--conformance-capabilities"]);
    assert_eq!(code, SUCCESS, "the harness ignores a non-zero handshake");
    let text = format!("{stdout}{stderr}");
    assert!(
        text.lines()
            .any(|l| l.trim().starts_with("conformance-capabilities")),
        "{text:?}"
    );
    assert_eq!(
        text.lines()
            .filter(|l| l.trim().starts_with("suites:"))
            .count(),
        1,
        "{text:?}"
    );
}

/// The handshake is about the binary, so it answers whatever else is on the
/// command line — the harness passes `prefix_args` through.
#[test]
fn the_handshake_answers_alongside_other_flags() {
    let (code, stdout, _) = run(&["--no-libraries", "--conformance-capabilities"]);
    assert_eq!(code, SUCCESS);
    assert!(stdout.contains("conformance-capabilities"));
}

/* -------------------------------------------------------------------------- */
/* Real errors                                                                */
/* -------------------------------------------------------------------------- */

/// A real Agda diagnostic: exit 42, on **stdout**, as `agda` does.  This is
/// the case the harness must never confuse with `unimplemented`.
#[test]
fn a_real_error_exits_42_on_stdout() {
    let f = scratch_file("Bad.txt", "not agda\n");
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR);
    assert!(stdout.contains("[InvalidExtensionError]"), "{stdout:?}");
    assert!(!stderr.contains(MARKER), "{stderr:?}");
}

/// A scope error is a real diagnostic too: exit 42, on stdout, with the
/// upstream `ErrorName` in brackets, and *no* `unimplemented` marker.
///
/// This is the pair the exit-code contract turns on.  A build whose scope
/// checker cannot reach a verdict must say 86; one that reaches it and rejects
/// the program must say 42.  Letting the second masquerade as the first would
/// hide real progress, and letting the first masquerade as the second would
/// hand the harness a wrong answer dressed as a right one.
#[test]
fn a_scope_error_exits_42_and_is_not_an_unimplemented_stage() {
    let f = scratch_file("OutOfScope.agda", "module OutOfScope where\nf : Nope\nf = f\n");
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    if stderr.contains(MARKER) {
        // A build without `--features scope`.  Nothing to check.
        assert_eq!(code, UNIMPLEMENTED, "{stderr:?}");
        return;
    }
    assert_eq!(code, TCM_ERROR, "stdout {stdout:?} stderr {stderr:?}");
    assert!(stdout.contains("[NotInScope]"), "{stdout:?}");
    assert!(stdout.contains("OutOfScope.agda:2."), "{stdout:?}");
}

/// `--dump-ast` prints the scope-checked module: the dump header, then one
/// data line per top-level declaration with the *resolved* qualified name.
#[test]
fn dump_ast_prints_the_scope_checked_module() {
    let f = scratch_file("Dumped.agda", "module Dumped where\npostulate A : Set\n");
    let (code, stdout, stderr) = run(&["--dump-ast", f.to_str().unwrap()]);
    if stderr.contains(MARKER) {
        assert_eq!(code, UNIMPLEMENTED, "{stderr:?}");
        return;
    }
    assert_eq!(code, SUCCESS, "stdout {stdout:?} stderr {stderr:?}");
    assert!(stdout.starts_with("# ragda --dump-ast v1\n"), "{stdout:?}");
    // Comments strip cleanly, and what is left is TAB-separated data.
    let data: Vec<&str> = stdout.lines().filter(|l| !l.starts_with('#')).collect();
    assert!(!data.is_empty(), "{stdout:?}");
    for l in &data {
        assert_eq!(l.split('\t').count(), 4, "{l:?}");
    }
    assert!(data[0].contains("\tModule\t"), "{:?}", data[0]);
    assert!(
        data.iter().any(|l| l.contains("Dumped.A")),
        "the resolved name is missing: {stdout:?}"
    );
}

/// `--errors-to-stderr` moves it, and nothing else.
#[test]
fn errors_to_stderr_moves_the_diagnostic() {
    let f = scratch_file("Bad2.txt", "not agda\n");
    let (code, stdout, stderr) = run(&["--errors-to-stderr", f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR);
    assert!(stdout.is_empty(), "{stdout:?}");
    assert!(stderr.contains("[InvalidExtensionError]"), "{stderr:?}");
}

/// A missing file is Agda's own message, not ours.
#[test]
fn a_missing_file_is_an_agda_diagnostic() {
    let missing = Path::new("/nonexistent-ragda-test-dir/Nope.agda");
    let (code, stdout, _) = run(&[missing.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR);
    assert!(stdout.starts_with("Cannot read file "), "{stdout:?}");
}

/* -------------------------------------------------------------------------- */
/* The read stage                                                             */
/* -------------------------------------------------------------------------- */

/// The last field of a `--dump-literate` line is the end position of the
/// single `Code` layer, which counts `\n`s — so it observes the line-ending
/// normalisation without needing the lexer linked in.
fn literate_end_position(path: &Path) -> String {
    let (code, stdout, stderr) = run(&["--dump-literate", path.to_str().unwrap()]);
    assert_eq!(code, SUCCESS, "{stderr}");
    let data = stdout
        .lines()
        .find(|l| !l.starts_with('#'))
        .unwrap_or_else(|| panic!("no data line in {stdout:?}"));
    data.split('\t')
        .nth(1)
        .expect("the range field")
        .split('-')
        .nth(1)
        .expect("the end position")
        .to_owned()
}

/// `Agda.Utils.IO.UTF8.readTextFile` normalises CR, CRLF and the Unicode line
/// and paragraph separators to `\n` before the lexer runs.  Without it a
/// classic Mac file (`test/Succeed/Mac.agda`: three CRs, no LF at all) is one
/// line to the layout algorithm, which then never closes a block.
#[test]
fn line_endings_are_normalised_before_anything_sees_the_text() {
    // Three separators, so the text is four lines however they are spelled.
    for (name, sep) in [
        ("Lf.agda", "\n"),
        ("Cr.agda", "\r"),
        ("Crlf.agda", "\r\n"),
        ("Nel.agda", "\u{85}"),
        ("LineSep.agda", "\u{2028}"),
        ("ParaSep.agda", "\u{2029}"),
        ("FormFeed.agda", "\u{c}"),
    ] {
        let body = ["module M where", "a : Set", "b : Set", "c : Set"].join(sep);
        let f = scratch_file(name, &body);
        assert_eq!(
            literate_end_position(&f),
            "4.8",
            "{name}: {sep:?} was not normalised to a line break"
        );
    }
}

/// A UTF-8 BOM is stripped, so it neither lands in the text nor shifts the
/// first line's columns.  `test/Succeed/Whitespace.agda` has one.
#[test]
fn a_utf8_bom_is_stripped() {
    let f = scratch_file("Bom.agda", "\u{feff}module M where\n");
    assert_eq!(literate_end_position(&f), "2.1");
    let (_, stdout, _) = run(&["--dump-literate", f.to_str().unwrap()]);
    assert!(
        !stdout.contains('\u{feff}'),
        "the BOM survived into the text"
    );
}

/// Invalid UTF-8 is upstream's `DecodingError`: exit 42 with `Cannot read
/// file`, not a panic and not a success.  `test/Fail/Issue4506.agda`.
#[test]
fn invalid_utf8_is_a_decoding_error() {
    let dir = scratch_root().join("bad-utf8");
    std::fs::create_dir_all(&dir).expect("temp dir");
    let f = dir.join("Bad.agda");
    std::fs::write(&f, b"module M where\n\xff\xfe\n").expect("temp file");
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "{stdout}{stderr}");
    assert!(stdout.starts_with("Cannot read file "), "{stdout:?}");
}

/* -------------------------------------------------------------------------- */
/* Printing tasks                                                             */
/* -------------------------------------------------------------------------- */

#[test]
fn version_and_help_exit_zero_with_no_file() {
    for flag in ["-V", "--version", "--numeric-version", "--help", "-?"] {
        let (code, stdout, _) = run(&[flag]);
        assert_eq!(code, SUCCESS, "{flag}");
        assert!(!stdout.is_empty(), "{flag} printed nothing");
    }
}

/// Agda's wording, on stdout, exit 71.
#[test]
fn no_arguments_is_no_task_given() {
    let (code, stdout, _) = run(&[]);
    assert_eq!(code, OPTION_ERROR);
    assert!(stdout.starts_with("Error: No task given."), "{stdout:?}");
}

/* -------------------------------------------------------------------------- */
/* The soundness wiring: errorWarnings, OPTIONS pragmas, imports, typecheck    */
/*                                                                            */
/* Each of these was a silent accept before `agda-tc` and `agda-driver` were   */
/* linked in.  They are here rather than in `src/` because what regressed      */
/* last time lived in the exit code, not in a function.                        */
/* -------------------------------------------------------------------------- */

/// `errorWarnings`: a lone type signature is `MissingDefinitions`, which Agda
/// reports as a *warning* and which is fatal only because it is in that set.
/// This build used to collect it and print "N scope warning(s), not rendered
/// by this build".  `test/Fail/MissingDefinition.agda`.
#[test]
fn a_lone_type_signature_is_an_error_not_a_note() {
    let f = scratch_file(
        "LoneSig.agda",
        "module LoneSig where\n\npostulate A : Set\n\nf : A\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [MissingDefinitions]"), "{stdout:?}");
}

/// A warning that is *not* in `errorWarnings` must stay benign — but benign
/// is not silent.  An empty `where` is `EmptyWhere`; promoting it would reject
/// most of `test/Succeed`, and suppressing it fails
/// `test/Succeed/Issue947.warn`, whose whole content is three `EmptyWhere`
/// blocks printed twice around the "All done" banner.
///
/// So both halves are checked: the exit code is not a rejection, and the
/// header is `warning: -W[no]`, which is the one `errorWarnings` membership
/// decides (`Agda/TypeChecking/Warnings.hs:117`).
#[test]
fn a_benign_warning_is_printed_as_a_warning_and_does_not_become_an_error() {
    let f = scratch_file(
        "EmptyWhere.agda",
        "module EmptyWhere where\n\npostulate A : Set\n\nf : Set\nf = A where\n",
    );
    let (code, stdout, _) = run(&[f.to_str().unwrap()]);
    assert_ne!(code, TCM_ERROR, "{stdout:?}");
    assert!(!stdout.contains("error: [EmptyWhere]"), "{stdout:?}");
    if stdout.contains("EmptyWhere") {
        assert!(
            stdout.contains("warning: -W[no]EmptyWhere"),
            "{stdout:?}"
        );
        assert!(
            stdout.contains("———— All done; warnings encountered"),
            "printAccumulatedWarnings' banner: {stdout:?}"
        );
    }
}

/// `{-# OPTIONS #-}` is read.  In-file `--safe` over a `TERMINATING` pragma is
/// `SafeFlagTerminating`, another `errorWarnings` member.  Before this, the
/// pragma had no consumer anywhere in the crate and the file walked straight
/// through.  `test/Fail/Issue3983.agda`.
#[test]
fn an_in_file_safe_flag_is_obeyed() {
    let f = scratch_file(
        "InFileSafe.agda",
        "{-# OPTIONS --safe #-}\nmodule InFileSafe where\n\ndata Empty : Set where\n\n\
         {-# TERMINATING #-}\nloop : Empty\nloop = loop\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [SafeFlagTerminating]"), "{stdout:?}");
}

/// The same file without the pragma is not rejected for that reason: the
/// pragma has to be what did it, or the test above proves nothing.
#[test]
fn without_the_pragma_the_same_file_is_not_a_safe_flag_error() {
    let f = scratch_file(
        "NoInFileSafe.agda",
        "module NoInFileSafe where\n\ndata Empty : Set where\n\n\
         {-# TERMINATING #-}\nloop : Empty\nloop = loop\n",
    );
    let (_, stdout, _) = run(&[f.to_str().unwrap()]);
    assert!(!stdout.contains("SafeFlagTerminating"), "{stdout:?}");
}

/// The termination row of a `TERMINATING` / `NON_TERMINATING` file says
/// **cancelled by pragma**, and the same row of an ordinary recursive file
/// says **ran**.
///
/// No exit code can tell these apart — `certify` accepts `Ran` and
/// `Cancelled` alike, as `agda` accepts both files — so this is the only guard
/// on `FunctionFlags::TERMINATION_CANCELLED` being written by the pragma arms
/// and nowhere else.  Stamping it in `term_mutual`'s `Check` arm too makes the
/// second half fail; dropping it from the pragma arms makes the first half
/// exit 86.
#[test]
fn a_termination_pragma_certifies_as_cancelled_not_ran() {
    fn termination_row(name: &str, body: &str) -> (i32, String) {
        let f = scratch_file(name, body);
        let (code, stdout, stderr) = run(&["-v1", f.to_str().unwrap()]);
        let row = stdout
            .lines()
            .chain(stderr.lines())
            .find(|l| l.contains("post-pass Termination.TermCheck"))
            .unwrap_or("")
            .to_owned();
        (code, row)
    }
    for (name, pragma) in [
        ("TermPragmaT.agda", "TERMINATING"),
        ("TermPragmaN.agda", "NON_TERMINATING"),
    ] {
        let module = name.trim_end_matches(".agda");
        let (code, row) = termination_row(
            name,
            &format!(
                "module {module} where\n\npostulate A : Set\n\n\
                 {{-# {pragma} #-}}\nf : A → A\nf x = f x\n"
            ),
        );
        assert_eq!(code, 0, "{pragma}: {row:?}");
        assert!(row.contains("cancelled by pragma"), "{pragma}: {row:?}");
    }
    let (code, row) = termination_row(
        "TermPragmaNone.agda",
        "module TermPragmaNone where\n\ndata N : Set where\n  z : N\n  s : N → N\n\n\
         f : N → N\nf z = z\nf (s n) = f n\n",
    );
    assert_eq!(code, 0, "{row:?}");
    assert!(row.contains(": ran ("), "{row:?}");
}

/// An option that does not exist, in a pragma, is `[OptionError]` — not
/// silence.  `test/Fail/Issue424.agda`.
#[test]
fn an_unknown_option_in_a_pragma_is_an_option_error() {
    let f = scratch_file(
        "BadOpt.agda",
        "{-# OPTIONS --no-such-option-at-all #-}\nmodule BadOpt where\n",
    );
    let (code, stdout, _) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "{stdout:?}");
    assert!(stdout.contains("error: [OptionError]"), "{stdout:?}");
}

/// An option that exists and is a real `pragmaFlag` is *not* an option error,
/// however irregularly it is spelled.  `--erased-quotients` was missing from
/// the table and put `test/Succeed/Quotient.agda` at `[OptionError]`.
#[test]
fn an_irregularly_named_pragma_flag_is_not_an_option_error() {
    for opt in ["--erased-quotients", "--erased-propext", "--erased-funext"] {
        let f = scratch_file(
            "GoodOpt.agda",
            &format!("{{-# OPTIONS {opt} #-}}\nmodule GoodOpt where\n"),
        );
        let (_, stdout, _) = run(&[f.to_str().unwrap()]);
        assert!(!stdout.contains("OptionError"), "{opt}: {stdout:?}");
    }
}

/// `--safe` plus an option in `unsafePragmaOptions` is `[SafeFlagPragma]`.
/// `test/Fail/SafeFlagPragmas.agda`.
#[test]
fn safe_plus_an_unsafe_option_is_refused() {
    let f = scratch_file(
        "SafeUnsafe.agda",
        "{-# OPTIONS --safe --type-in-type #-}\nmodule SafeUnsafe where\n",
    );
    let (code, stdout, _) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "{stdout:?}");
    assert!(stdout.contains("error: [SafeFlagPragma]"), "{stdout:?}");
}

/// `checkAllowedAxiom` (`ConcreteToAbstract.hs:2723`): a `postulate` under
/// `--safe`, in a module that is not one of Agda's own builtins, is
/// `[SafeFlagPostulate]`.  `test/Fail/SafeFlagPostulate.agda`.
///
/// This was the *only* thing `--safe` still failed to enforce once the gate
/// was opened: with the flag honoured and this check absent,
/// `Fail/SafeFlagPostulate` was the one case in all 107 `--safe` cases of
/// `~/agda/test` that reached exit 0.
#[test]
fn safe_flag_postulate_is_fatal() {
    let f = scratch_file(
        "SafePostulate.agda",
        "{-# OPTIONS --safe #-}\nmodule SafePostulate where\n\n\
         data Empty : Set where\n\npostulate inhabitant : Empty\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [SafeFlagPostulate]"), "{stdout:?}");
    assert!(
        stdout.contains("Cannot postulate inhabitant with safe flag"),
        "{stdout:?}"
    );
}

/// And the same postulate *without* `--safe` is not rejected for that reason,
/// or the test above proves nothing about the flag.
#[test]
fn a_postulate_without_safe_is_not_a_safe_flag_error() {
    let f = scratch_file(
        "PlainPostulate.agda",
        "module PlainPostulate where\n\ndata Empty : Set where\n\n\
         postulate inhabitant : Empty\n",
    );
    let (_, stdout, _) = run(&[f.to_str().unwrap()]);
    assert!(!stdout.contains("SafeFlagPostulate"), "{stdout:?}");
}

/// An import that cannot be found is `[FileNotFound]`, not an empty module.
/// `test/Fail/FileNotFound.agda` used to pass: its whole content is an import
/// of a module that does not exist, so nothing went wrong *afterwards* and
/// nothing was reported.
#[test]
fn an_unloadable_import_is_not_an_empty_module() {
    let f = scratch_file(
        "MissingImport.agda",
        "module MissingImport where\n\nimport No.Such.Module.At.All\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [FileNotFound]"), "{stdout:?}");
}

/// `findFile` raises `FileNotFound` at the import, so the name the import
/// would have brought into scope is never looked up: agda 2.9.0 reports the
/// import, with its include directories, and not `NotInScope y`.
#[test]
fn a_missing_import_is_reported_before_the_names_it_would_bring() {
    let f = scratch_file(
        "MissingThenUse.agda",
        "module MissingThenUse where\nopen import Does.Not.Exist using (x)\ny = x\n",
    );
    let dir = f.parent().unwrap().display().to_string();
    let (code, stdout, stderr) = run(&["--no-libraries", f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    let expected = format!(
        "MissingThenUse.agda:2.1-37: error: [FileNotFound]\n\
         Failed to find source of module Does.Not.Exist in any of the\n\
         following locations:\n  {dir}/Does/Not/Exist.AGDA\n"
    );
    assert!(stdout.contains(&expected), "{stdout:?}");
    assert!(
        stdout.contains(
            "/lib/prim/Does/Not/Exist.AGDA\nwhere .AGDA denotes a legal extension for an Agda file\n\
             (i.e., one of .agda .lagda .lagda.rst .lagda.tex .lagda.md\n \
             .lagda.org .lagda.tree .lagda.typ)\nwhen scope checking the declaration\n  \
             open import Does.Not.Exist using (x)"
        ),
        "{stdout:?}"
    );
    assert!(!stdout.contains("NotInScope"), "{stdout:?}");
}

/// The other way round: a scope error *before* the missing import is what
/// agda reports, since its scope check never reaches the import.
#[test]
fn a_scope_error_before_a_missing_import_is_reported_first() {
    let f = scratch_file(
        "UseThenMissing.agda",
        "module UseThenMissing where\nz = w\nopen import Does.Not.Exist\n",
    );
    let (code, stdout, stderr) = run(&["--no-libraries", f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("UseThenMissing.agda:2.5-6: error: [NotInScope]"), "{stdout:?}");
    assert!(!stdout.contains("FileNotFound"), "{stdout:?}");
}

/// A directory of modules for the import-chase tests below: each
/// `(name, text)` is written as `name.agda`, and the directory is returned.
fn scratch_modules(files: &[(&str, &str)]) -> PathBuf {
    let (first, text) = files[0];
    let dir = scratch_file(&format!("{first}.agda"), text)
        .parent()
        .expect("scratch_file makes a directory")
        .to_owned();
    for (name, text) in &files[1..] {
        std::fs::write(dir.join(format!("{name}.agda")), text).expect("temp file");
    }
    dir
}

/// Two imports that fail, the first with an Agda error of its own: `agda`
/// stops at that one (`getInterface` raises from inside the importer's
/// scope check) and exits 42 with its `[NotInScope]`, whatever the second
/// would have done.  This build used to refuse the pair with exit 86,
/// listing both, because the second is one it cannot certify.  The chase
/// stops where `agda`'s does, so the second is never announced either; the
/// same under `-j`, where `chaseModule` re-throws the first error in import
/// order.
#[test]
fn the_first_import_that_fails_with_an_agda_error_is_the_error() {
    let dir = scratch_modules(&[
        ("ChaseA", "module ChaseA where\n\nimport ChaseAGood\nimport ChaseABadScope\nimport ChaseARefused\n"),
        ("ChaseAGood", "module ChaseAGood where\n\npostulate A : Set\n"),
        ("ChaseABadScope", "module ChaseABadScope where\n\nimport ChaseAGood\n\nx : Set\nx = Undefined\n"),
        ("ChaseARefused", "module ChaseARefused where\n\npostulate B : Set\n\n{-# IMPOSSIBLE #-}\n"),
    ]);
    let f = dir.join("ChaseA.agda");
    for j in [None, Some("-j2")] {
        let mut args = vec!["-i", dir.to_str().unwrap()];
        args.extend(j);
        args.push(f.to_str().unwrap());
        let (code, stdout, stderr) = run(&args);
        assert_eq!(code, TCM_ERROR, "{j:?}: stdout={stdout:?} stderr={stderr:?}");
        assert!(
            stdout.contains("ChaseABadScope.agda:6.5-14: error: [NotInScope]"),
            "{j:?}: {stdout:?}"
        );
        assert!(!stderr.contains(MARKER), "{j:?}: {stderr:?}");
        if j.is_none() {
            assert!(!stdout.contains("Checking ChaseARefused"), "{stdout:?}");
        }
    }
}

/// The same two imports the other way round: the module met first is one
/// this build refuses, so what `agda` stops at is not known here, and an
/// error found after it is never claimed as the verdict.
#[test]
fn an_import_this_build_refuses_met_first_keeps_exit_86() {
    let dir = scratch_modules(&[
        ("ChaseB", "module ChaseB where\n\nimport ChaseBRefused\nimport ChaseBBadScope\n"),
        ("ChaseBRefused", "module ChaseBRefused where\n\npostulate B : Set\n\n{-# IMPOSSIBLE #-}\n"),
        ("ChaseBBadScope", "module ChaseBBadScope where\n\nx : Set\nx = Undefined\n"),
    ]);
    let f = dir.join("ChaseB.agda");
    let (code, stdout, stderr) = run(&["-i", dir.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(code, UNIMPLEMENTED, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stderr.contains(MARKER), "{stderr:?}");
}

/// A module checked in full before the failing import, with a type error of
/// its own: that is where `agda` stops (`[UnequalTypes]` in the first
/// import), not at the scope error after it.
#[test]
fn an_import_type_error_met_before_a_failing_import_is_the_error() {
    let dir = scratch_modules(&[
        ("ChaseC", "module ChaseC where\n\nimport ChaseCBadType\nimport ChaseCBadScope\n"),
        ("ChaseCBadType", "module ChaseCBadType where\n\ndata N : Set where\n  z : N\n\nx : N\nx = Set\n"),
        ("ChaseCBadScope", "module ChaseCBadScope where\n\nx : Set\nx = Undefined\n"),
    ]);
    let f = dir.join("ChaseC.agda");
    let (code, stdout, stderr) = run(&["-i", dir.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [UnequalTypes]"), "{stdout:?}");
    assert!(!stdout.contains("[NotInScope]"), "{stdout:?}");
}

/// The typecheck stage now *does* have a success arm, and this test changed
/// with it.
///
/// It used to assert that a file the expression checker is perfectly happy
/// with still exits 86, because termination, coverage and `checkSolvedMetas`
/// were absent and each raises an `errorWarnings` member.  Two of the three
/// have since landed and the third is re-derived by `typecheck::audit`, so the
/// same fixture is now checked end to end and exits 0 — see
/// `a_fully_checked_module_exits_zero_and_is_silent`.
///
/// What replaces it is the half of the old contract that has *not* expired:
/// exit 0 is reserved for a module with a certificate, so anything the audit
/// cannot discharge must still exit 86 with the marker, never 0.  A recursive
/// function is the standing example — `Agda.Termination.TermCheck` is not
/// ported and the audit's acyclicity proof refuses the cycle.
#[test]
fn an_undischarged_post_pass_still_exits_86_with_the_marker() {
    let f = scratch_file(
        "Uncheckable.agda",
        // Two fixtures have expired here already, each because the port grew
         // the ability to check them: `loop x = loop x` went when
         // `Termination/TermCheck.hs` landed and made it a clean *rejection*,
         // and `variable x : A` went when `TypeChecking/Generalize.hs` landed
         // and made it a clean *accept*.  A third, `primitive primUncheckable`,
         // went when `NoSuchPrimitiveFunction` was vetted (it is agda's own
         // rejection).  A fourth, `Rules/Term.hs checkRecordUpdate`, went
         // when it was ported.  A fifth, the `INJECTIVE` pragma, went when
         // `injectivePragmaStrategy` was ported, a sixth, the deprecated
         // `BUILTIN ZERO`, when its `OldBuiltin` warning was, a seventh, the
         // `STATIC` pragma, was next in line.  What is here now is refused
         // by decision, not for want of a port: `--erasure` is outside
         // ragda's scope, so its OPTIONS pragma is recorded and never honoured.
         // agda accepts the module.
         "{-# OPTIONS --erasure #-}\nmodule Uncheckable where\n\n\
         postulate A : Set\n\n\
         f : A → A\nf x = x\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, UNIMPLEMENTED, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stderr.starts_with(MARKER), "{stderr:?}");
    assert!(stderr.contains("typecheck:"), "{stderr:?}");
    // `chaseMsg`'s progress line (Interaction/Imports.hs:1266), as `agda`
    // prints it at the default verbosity, and nothing else.
    assert_eq!(
        stdout,
        format!("Checking Uncheckable ({}).\n", f.to_str().unwrap()),
        "an unimplemented stage prints nothing of its own to stdout"
    );
    let (code, stdout, _) = run(&["-v0", f.to_str().unwrap()]);
    assert_eq!(code, UNIMPLEMENTED);
    assert_eq!(stdout, "", "-v0 silences the progress line");
}

/* -------------------------------------------------------------------------- */
/* parseLiterateWithComments                                                  */
/* -------------------------------------------------------------------------- */

/// `test/Fail/MdSpanningComment.lagda.md`, verbatim, and its `.err` file,
/// verbatim bar the path prefix the Agda test suite strips.
///
/// A `{- … -}` that opens in one code block and closes in another is one
/// `TokComment` spanning the prose in between; `interleaveRanges` reports the
/// overlap and `parseLiterateWithComments` turns it into
/// `OverlappingTokensWarning`, which is in `errorWarnings`
/// (`Agda.Interaction.Options.Warnings`) and therefore fatal.
///
/// The detection and the promotion were both ported and were never connected:
/// `ParseWarning` had no consumer outside `agda-syntax`, so all three
/// `*SpanningComment` cases exited 86.  This is the end-to-end check that they
/// stay connected -- the unit tests in `parser::literate` verify the ranges,
/// but only the process verifies that the ranges reach stdout.
#[test]
fn a_comment_spanning_a_literate_text_block_is_a_fatal_warning() {
    let f = scratch_file(
        "MdSpanningComment.lagda.md",
        "```\n   {- The only thing in between\n```\n\n```\n      is markup -}\n```\n\n\
         ```\n  {- a\n```\n\nThis is intermediate text.\n\n```\n  b -}\n```\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    let want = format!(
        "Checking MdSpanningComment ({p}).\n\
         {p}:2.4-6.19: error: [OverlappingTokensWarning]\n\
         Multi-line comment spans one or more literate text blocks.\n\n\
         {p}:10.3-16.7: error: [OverlappingTokensWarning]\n\
         Multi-line comment spans one or more literate text blocks.\n",
        p = f.to_str().unwrap()
    );
    assert_eq!(stdout, want);
}

/// The control: an ordinary comment that stays inside one code block is not an
/// overlap, so a literate file is not rejected merely for having comments.
#[test]
fn a_comment_inside_one_literate_code_block_is_not_a_warning() {
    let f = scratch_file(
        "Contained.lagda.md",
        "```\n{- just a comment -}\npostulate A : Set\n```\n\nprose\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    // This asserted exit 86 when `crate::typecheck` had no success arm.  The
    // file is a `postulate` in one code block, which the port now checks end
    // to end, so it exits 0 — and the *claim* the test makes is unchanged: a
    // contained comment must not be reported as an overlap, and must not turn
    // the file into a rejection.
    assert_ne!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(
        !stdout.contains("OverlappingTokensWarning"),
        "{stdout:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* The success arm                                                            */
/* -------------------------------------------------------------------------- */
//
// `crate::typecheck` grew a success arm: a module for which all six post-passes
// `errorWarnings` covers are discharged exits 0.  The tests below pin the two
// halves of that — the certificate and `pipeline::certifiable` — from the
// outside, because the contract that matters is the process's, and because the
// last success arm this binary had was deleted after a sweep found it accepting
// 64 `~/agda/test/Fail` cases.

/// The milestone, and the control for everything below it: a module the port
/// really does check, end to end, exits 0 and says nothing.
#[test]
fn a_fully_checked_module_exits_zero_and_is_silent() {
    let f = scratch_file(
        "Checks.agda",
        "module Checks where\n\
         \n\
         postulate A : Set\n\
         \n\
         data Bool : Set where\n\
        \x20 true  : Bool\n\
        \x20 false : Bool\n\
         \n\
         id : Bool -> Bool\n\
         id x = x\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, SUCCESS, "stdout={stdout:?} stderr={stderr:?}");
    assert_eq!(
        stdout,
        format!("Checking Checks ({}).\n", f.to_str().unwrap()),
        "success prints the progress line and nothing else, as `agda` does"
    );
    assert!(!stderr.contains(MARKER), "{stderr:?}");
    let (code, stdout, _) = run(&["-v0", f.to_str().unwrap()]);
    assert_eq!(code, SUCCESS);
    assert_eq!(stdout, "", "under -v0 success prints nothing, as `agda` does");
}

/// An `import` **is** certifiable when the whole cone is.
///
/// This test used to assert the opposite, and the refusal it pinned was real:
/// `crate::imports` scope-checked an imported module and never type-checked
/// it, so twenty `~/agda/test/Fail` cases exited 0 on exactly that —
/// `Issue1251` and `Issue623` import a non-terminating function, `Issue1296`
/// and `Issue2369` a module with open interaction points.  What discharged it
/// is three things, and the next two tests pin the two that are not this one:
/// the cone is type-checked and audited (`check_cone`), each of its modules is
/// checked under its own `{-# OPTIONS #-}`, and each goes through
/// `pipeline::front_end_certifiable`.
#[test]
fn a_module_with_a_clean_import_is_certified() {
    let dep = scratch_file("Dep.agda", "module Dep where\n\npostulate B : Set\n");
    let root = dep.parent().expect("scratch_file makes a directory").to_owned();
    let f = root.join("Importer.agda");
    std::fs::write(&f, "module Importer where\n\nimport Dep\n").expect("temp file");
    let (code, stdout, stderr) = run(&["-i", root.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(code, SUCCESS, "stdout={stdout:?} stderr={stderr:?}");
    // The import is one deeper in the import stack: one space of indentation.
    assert_eq!(
        stdout,
        format!(
            "Checking Importer ({}).\n Checking Dep ({}).\n",
            f.to_str().unwrap(),
            dep.to_str().unwrap()
        ),
        "success prints the progress lines and nothing else, as `agda` does"
    );
}

/// A declaration form this build does not fully handle, **one import away**,
/// revokes the importer's certificate.
///
/// `concrete_to_abstract::scope_check_pragma` drops every non-`BUILTIN`
/// pragma in silence, so nothing downstream of the scope check could notice
/// this one: it is caught because `crate::imports::load` runs
/// `pipeline::front_end_certifiable` over the module it loads.  The importer
/// here is as clean as the one above; the only difference is in `Dep`.
#[test]
fn a_dropped_pragma_one_import_away_revokes_the_certificate() {
    let dep = scratch_file(
        "PragDep.agda",
        "module PragDep where\n\npostulate B : Set\n\n{-# IMPOSSIBLE #-}\n",
    );
    let root = dep.parent().expect("scratch_file makes a directory").to_owned();
    let f = root.join("PragImporter.agda");
    std::fs::write(&f, "module PragImporter where\n\nimport PragDep\n").expect("temp file");
    let (code, stdout, stderr) = run(&["-i", root.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(code, UNIMPLEMENTED, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stderr.contains("PragDep"), "{stderr:?}");
}

/// An imported module is checked under **its own** options, not the
/// importer's.
///
/// `Lenient` is ill-typed without `--type-in-type` and the importer has the
/// flag.  Before each module of the cone carried its own `PragmaOptions`, the
/// whole cone was checked under the importing file's — so the importer's
/// leniency was applied to a module that never asked for it, which is a wrong
/// accept and not a deviation.
#[test]
fn an_import_does_not_inherit_the_importers_leniency() {
    let dep = scratch_file("Lenient.agda", "module Lenient where\n\nX : Set\nX = Set\n");
    let root = dep.parent().expect("scratch_file makes a directory").to_owned();
    let f = root.join("LenientImporter.agda");
    std::fs::write(
        &f,
        "{-# OPTIONS --type-in-type #-}\nmodule LenientImporter where\n\nimport Lenient\n",
    )
    .expect("temp file");
    let (code, stdout, stderr) = run(&["-i", root.to_str().unwrap(), f.to_str().unwrap()]);
    assert_ne!(code, SUCCESS, "stdout={stdout:?} stderr={stderr:?}");
    // The import's own type error is the run's verdict, as agda's is
    // (`getInterface` raises it before the importer is checked).
    assert!(stdout.contains("[UnequalTypes]"), "stdout={stdout:?} stderr={stderr:?}");
}

/// A pragma is parsed and then dropped, so a file containing one has an
/// obligation nothing in this build discharged.
///
/// `{-# IMPOSSIBLE #-}` is the sharpest case: `~/agda/test/Fail/Impossible.agda`
/// is that pragma and nothing else, `agda` exits 120 on it, and the abstract
/// syntax this port produces for the file is *empty*.
#[test]
fn a_module_with_a_pragma_is_not_certified() {
    let f = scratch_file(
        "Pragmatic.agda",
        "module Pragmatic where\n\npostulate A : Set\n\n{-# IMPOSSIBLE #-}\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, UNIMPLEMENTED, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stderr.contains("pragma"), "{stderr:?}");
}

/// `Agda.Interaction.FindFile.checkModuleName`, now ported: a header that
/// names something other than the file is `[ModuleNameDoesntMatchFileName]`,
/// exit 42, as `agda` 2.9.0 says.  (It used to be refused with 86 because the
/// check was not ported.)
#[test]
fn a_module_whose_name_does_not_match_the_file_is_not_certified() {
    let f = scratch_file(
        "Mismatch.agda",
        "module SomethingElse where\n\npostulate A : Set\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [ModuleNameDoesntMatchFileName]"), "{stdout:?}");
}

/// An attribute the parser accepts and the scope checker forgets.
///
/// `~/agda/test/Fail/Issue5034-1` is `postulate @lock _ : Set` and is
/// `[AttributeKindNotEnabled]` upstream; `Issue4927-1` is the `@flat` version.
/// Both checked clean here once; they were then refused (86), and since
/// `checkAttributes` runs over the parser's `srcAttributes`
/// (`crate::pragma::check_attributes`) they are upstream's exit 42.
#[test]
fn an_unhonoured_attribute_is_not_certified() {
    let f = scratch_file(
        "Locked.agda",
        "module Locked where\n\npostulate\n\x20 @lock A : Set\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [AttributeKindNotEnabled]"), "{stdout:?}");
    // `fsep` (Errors.hs:1560): the line breaks where the header width says.
    let words = stdout.split_whitespace().collect::<Vec<_>>().join(" ");
    assert!(words.contains("(use --guarded to enable them): lock"), "{stdout:?}");
}

/// The termination row.  `Agda.Termination.TermCheck` is not ported, and the
/// audit's `Vacuous` route is an acyclicity proof, so a self-call is refused —
/// *not* certified on the strength of `funTerminates`.
///
/// This test originally asserted exit 86: the success arm discharged the
/// termination row as `Vacuous` by proving the call graph acyclic, so a
/// recursive function simply could not be certified. `Termination/TermCheck.hs`
/// has since landed, the row flipped to `Ran` with no change to the arm, and
/// `loop x = loop x` is now *rejected* rather than deferred — which is what
/// `agda` does. The property under test is unchanged and strictly stronger:
/// a non-terminating function is never certified.
#[test]
fn a_recursive_function_is_not_certified() {
    let f = scratch_file(
        "Loops.agda",
        "module Loops where\n\n\
         postulate A : Set\n\n\
         loop : A -> A\n\
         loop x = loop x\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("[TerminationIssue]"), "stdout={stdout:?}");
}

/// The `checkSolvedMetas` row.  `rules::decl::check_solved` downgrades a plain
/// open meta to a *warning*, because the port leaks level metas the unported
/// level solver would have closed; `agda` 2.9.0 exits 42 with
/// `[UnsolvedMetaVariables]`.  The success arm must insist on what `agda`
/// insists on rather than inheriting that warning.
///
/// The `_` on the right of `x = _` is genuinely unsolvable — nothing
/// constrains it beyond its type — which is the case the row is about.  An
/// earlier draft of this test put the `_` in the *type* (`x : _`, `x = A`),
/// which solves immediately and proved nothing.
#[test]
fn an_unsolved_metavariable_is_not_certified() {
    let f = scratch_file(
        "Holey.agda",
        "module Holey where\n\npostulate A : Set\n\nx : A\nx = _\n",
    );
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_ne!(code, SUCCESS, "stdout={stdout:?} stderr={stderr:?}");
}

/* -------------------------------------------------------------------------- */
/* `niceDecls`' `safeButNotBuiltin`                                           */
/* -------------------------------------------------------------------------- */

/// A file at `<root>/<rel>`, with every parent directory created, so that a
/// test can control the *path* and not just the contents.
///
/// [`scratch_file`] cannot do this: it flattens `/` out of the name, and the
/// whole question here is whether the directories above the file say
/// `lib/prim`.
fn scratch_file_at(root: &str, rel: &str, contents: &str) -> PathBuf {
    let dir = scratch_root().join(root);
    let path = dir.join(rel);
    std::fs::create_dir_all(path.parent().expect("a relative path with a parent"))
        .expect("temp dir");
    std::fs::write(&path, contents).expect("temp file");
    path
}

/// A `--safe` module whose only unsafe feature is a `COMPILE` pragma.
/// `Agda.Builtin.Bool` is spelled out so the same text can be planted at a
/// builtin path and at a user path.
const COMPILE_UNDER_SAFE: &str = "\
{-# OPTIONS --safe #-}
module Agda.Builtin.Bool where

data Bool : Set where
  false true : Bool

{-# COMPILE GHC Bool = data Bool (False | True) #-}
";

/// `unsafePragma`'s `CompilePragma` arm (`Definitions/Errors.hs:314`): a
/// `COMPILE` pragma under `--safe` is `[PragmaCompiled]`, which is in
/// `errorWarnings` and so is fatal.  Verified against `agda` 2.9.0: exit 42,
/// same error name.
///
/// This is the case the builtin exemption below must **not** reach.
///
/// # Now that `checkModuleName` is ported
///
/// A user file *named* `Agda.Builtin.Bool` cannot reach the nicifier any
/// more, in `agda` or here: the primitive library is always on upstream's
/// include path and already holds that module, so the run stops at
/// `checkModuleName` — `[ModuleDefinedInOtherFile]` from the file's own
/// directory, `[AmbiguousTopLevelModuleName]` with its root on the include
/// path (both measured against `agda` 2.9.0).  That is what this asserts
/// now; the path rule the exemption rests on is unit-tested in
/// `pipeline::tests` (`builtin_module_with_safe_postulates`).
#[test]
fn a_compile_pragma_under_safe_is_fatal() {
    let f = scratch_file_at("compile-user", "Agda/Builtin/Bool.agda", COMPILE_UNDER_SAFE);
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [ModuleDefinedInOtherFile]"), "{stdout:?}");
    let root = f.parent().and_then(|p| p.parent()).and_then(|p| p.parent()).unwrap();
    let (code, stdout, stderr) = run(&["-i", root.to_str().unwrap(), f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [AmbiguousTopLevelModuleName]"), "{stdout:?}");
}

/// `niceDecls` (`ConcreteToAbstract.hs:1614`) turns that check off inside a
/// builtin module:
///
/// ```haskell
/// safeButNotBuiltin <- and2M
///   do pure isSafe
///   do not <$> do isBuiltinModuleWithSafePostulates =<< viewTC eCurrentPath
/// ```
///
/// so the *same bytes*, reached through a `lib/prim` prefix, must not raise
/// it.  Upstream depends on this: `Agda/Primitive/Cubical.agda`, the shipped
/// prelude, is headed `{-# OPTIONS --cubical=no-glue --safe … #-}` and
/// carries six `COMPILE` pragmas.  While this port read plain `optSafe`
/// there, that file exited 42 six times over and every cubical import cone
/// had a hole in it.
///
/// The assertion is deliberately on the *absence of this error name*, not on
/// exit 0: at this tip `certifiable_decl`'s `D::Pragma` arm still refuses any
/// pragma other than `BUILTIN`, so the file stops at exit 86 for an unrelated
/// reason.  Tightening this to `SUCCESS` is the right move the moment that
/// arm is discharged.
#[test]
fn a_builtin_module_may_carry_a_compile_pragma_under_safe() {
    let f = scratch_file_at(
        "compile-prim",
        "share/agda/lib/prim/Agda/Builtin/Bool.agda",
        COMPILE_UNDER_SAFE,
    );
    // Its `lib/prim` on the include path, as the primitive library always is
    // upstream, so that `checkModuleName` finds this very file and the run
    // reaches the nicifier.
    let prim = f.parent().and_then(|p| p.parent()).and_then(|p| p.parent()).unwrap();
    // `Agda_datadir` makes this the primitive library itself, as an installed
    // `agda`'s data directory would be; otherwise the shipped one is on the
    // include path too and the module name is ambiguous, as it is upstream.
    let datadir = prim.parent().and_then(|p| p.parent()).unwrap();
    let (_, stdout, stderr) = run_env(
        &["-i", prim.to_str().unwrap(), f.to_str().unwrap()],
        &[("Agda_datadir", datadir.to_str().unwrap())],
    );
    assert!(!stdout.contains("ModuleDefinedInOtherFile"), "{stdout:?}");
    assert!(!stdout.contains("AmbiguousTopLevelModuleName"), "{stdout:?}");
    assert!(
        !stdout.contains("PragmaCompiled"),
        "stdout={stdout:?} stderr={stderr:?}"
    );
}

/// And the exemption is anchored on the *path*, not on the module name, or
/// the two tests above would prove nothing about `--safe`: any user file
/// calling itself `Agda.Builtin.Bool` would be excused.
///
/// `builtin_module_with_safe_postulates` relativises against the last
/// `lib/prim` pair in the path and only then tests membership, so a builtin
/// *name* under a directory that is not the primitive library is not a
/// builtin module.  `lib/notprim` here is one component away from the file
/// above and must come back fatal.
#[test]
fn a_builtin_name_outside_lib_prim_is_not_exempt() {
    let f = scratch_file_at(
        "compile-notprim",
        "share/agda/lib/notprim/Agda/Builtin/Bool.agda",
        COMPILE_UNDER_SAFE,
    );
    // Not the primitive library's copy, so `checkModuleName` stops it before
    // the nicifier, as it does upstream (see `a_compile_pragma_under_safe_is_fatal`).
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [ModuleDefinedInOtherFile]"), "{stdout:?}");
}

/// The `Acc` half, and the reason the three above are not satisfied by
/// refusing every `COMPILE`: without `--safe` the pragma is not an error at
/// all, whatever directory the file is in.  `agda` 2.9.0 exits 0 on this
/// text; this port stops at 86 on `certifiable_decl`'s pragma arm, so the
/// assertion is again on the error name.
///
/// `AccPostulateUnsafe` in `scripts/safe-oracle.sh` is this test's sibling
/// for `SafeFlagPostulate`; `RejCompile` there is
/// `a_compile_pragma_under_safe_is_fatal`'s.
#[test]
fn a_compile_pragma_without_safe_is_not_a_pragma_compiled_error() {
    let f = scratch_file_at(
        "compile-nosafe",
        "Agda/Builtin/Bool.agda",
        &COMPILE_UNDER_SAFE.replace("{-# OPTIONS --safe #-}\n", ""),
    );
    // NB: since `checkModuleName` was ported this file stops there
    // (`[ModuleDefinedInOtherFile]`, as in `agda`), so the assertion holds
    // without the nicifier being reached.  It still pins that no
    // `PragmaCompiled` is invented on the way.
    let (_, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert!(
        !stdout.contains("PragmaCompiled"),
        "stdout={stdout:?} stderr={stderr:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* --unicode / --no-unicode                                                   */
/* -------------------------------------------------------------------------- */

/// A module whose verdict depends on `optUseUnicode`: `ReflectedToAbstract`'s
/// `withVar` renames the inner of two unquoted binders called `x` to `x₁`, or
/// to `x1` under `--no-unicode`, and the macro hands that name back.
fn unquoted_binder_name(module: &str, expected: &str) -> String {
    format!(
        "module {module} where\n\n\
         open import Agda.Builtin.Reflection\n\
         open import Agda.Builtin.Unit\n\
         open import Agda.Builtin.List\n\
         open import Agda.Builtin.String\n\
         open import Agda.Builtin.Equality\n\n\
         sett : Term\n\
         sett = agda-sort (lit 0)\n\n\
         arr : Term → Term → Term\n\
         arr a b = pi (arg (arg-info visible (modality relevant quantity-ω)) a) (abs \"_\" b)\n\n\
         term : Term\n\
         term = lam visible (abs \"x\" (lam visible (abs \"x\" (var 0 []))))\n\n\
         macro\n\
         \x20 innerName : Term → TC ⊤\n\
         \x20 innerName hole =\n\
         \x20   bindTC (checkType term (arr sett (arr sett sett))) λ where\n\
         \x20     (lam _ (abs _ (lam _ (abs s _)))) → unify hole (lit (string s))\n\
         \x20     _ → typeError []\n\n\
         test : innerName ≡ \"{expected}\"\n\
         test = refl\n"
    )
}

/// `--unicode` asks for the default (`_optUseUnicode :: WithDefault'
/// UnicodeOrAscii 'True`) and `--no-unicode` is obeyed where it decides a
/// verdict.  `agda` 2.9.0: `UnicodeBinder` exits 0, 0, 42, 0 under the four
/// command lines below; `AsciiBinder` 42, 42, 0, 42.
#[test]
fn unicode_flags_reach_the_unquoted_binder_names() {
    let uni = scratch_file("UnicodeBinder.agda", &unquoted_binder_name("UnicodeBinder", "x₁"));
    let ascii = scratch_file("AsciiBinder.agda", &unquoted_binder_name("AsciiBinder", "x1"));
    let cases: [(&[&str], i32, i32); 4] = [
        (&[], SUCCESS, TCM_ERROR),
        (&["--unicode"], SUCCESS, TCM_ERROR),
        (&["--no-unicode"], TCM_ERROR, SUCCESS),
        (&["--no-unicode", "--unicode"], SUCCESS, TCM_ERROR),
    ];
    for (flags, want_uni, want_ascii) in cases {
        for (f, want) in [(&uni, want_uni), (&ascii, want_ascii)] {
            let mut args = flags.to_vec();
            args.push(f.to_str().unwrap());
            let (code, stdout, stderr) = run(&args);
            assert_eq!(code, want, "{args:?}: stdout={stdout:?} stderr={stderr:?}");
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Command-line pragma options and the builtin modules                        */
/* -------------------------------------------------------------------------- */

/// A module with its own rewrite relation, so that it imports no builtin
/// module besides the primitive ones.
const REWRITE_PRELUDE: &str = "data _≡_ {A : Set} (x : A) : A → Set where\n\
                               \x20 refl : x ≡ x\n\
                               {-# BUILTIN REWRITE _≡_ #-}\n\
                               data N : Set where\n\
                               \x20 z : N\n\
                               \x20 s : N → N\n\
                               _+_ : N → N → N\n\
                               z + m = m\n\
                               s n + m = s (n + m)\n";

/// A command-line pragma option applies to the user's modules and not to the
/// primitive modules every file imports: `agda --rewriting` on a file is not
/// refused because the bundled `Agda.Primitive` says `--safe`.  The option
/// still does its work in the user's module, checks included.  Exit codes
/// are agda 2.9.0's.
#[test]
fn a_command_line_rewriting_flag_reaches_the_user_module_only() {
    let trivial = scratch_file("RwTrivial.agda", "module RwTrivial where\n\npostulate A : Set\n");
    let ok = scratch_file(
        "RwOk.agda",
        &format!(
            "module RwOk where\n{REWRITE_PRELUDE}\
             postulate +z : ∀ n → (n + z) ≡ n\n\
             {{-# REWRITE +z #-}}\n\
             t : ∀ n → (n + z) ≡ n\n\
             t n = refl\n"
        ),
    );
    let non_confluent = scratch_file(
        "RwConf.agda",
        &format!(
            "module RwConf where\n{REWRITE_PRELUDE}\
             postulate f : N → N\n\
             \x20         r1 : f z ≡ z\n\
             \x20         r2 : f z ≡ s z\n\
             {{-# REWRITE r1 r2 #-}}\n"
        ),
    );
    let cases: [(&[&str], &Path, i32, Option<&str>); 6] = [
        (&["--rewriting"], &trivial, SUCCESS, None),
        (&["--rewriting"], &ok, SUCCESS, None),
        // Without the flag the rule is not used, and `refl` does not check.
        (&[], &ok, TCM_ERROR, Some("error: [UnequalTerms]")),
        (&["--rewriting", "--confluence-check"], &ok, TCM_ERROR, Some("error: [RewriteAmbiguousRules]")),
        (&["--rewriting", "--local-confluence-check"], &non_confluent, TCM_ERROR, Some("error: [RewriteNonConfluent]")),
        // `--safe` still refuses the option on the command line.
        (&["--safe", "--rewriting"], &trivial, TCM_ERROR, Some("error: [SafeFlagPragma]")),
    ];
    for (flags, f, want, msg) in cases {
        let mut args = flags.to_vec();
        args.push(f.to_str().unwrap());
        let (code, stdout, stderr) = run(&args);
        assert_eq!(code, want, "{args:?}: stdout={stdout:?} stderr={stderr:?}");
        if let Some(m) = msg {
            assert!(stdout.contains(m), "{args:?}: stdout={stdout:?}");
        }
    }
}

/// A builtin module is checked under its own pragmas, not the command
/// line's, as its installed interface is upstream: `agda --safe` on a file
/// importing `Agda.Builtin.Equality.Rewrite`, whose pragma has no `--safe`,
/// is a `CoInfectiveImport` (agda 2.9.0: exit 42).  Seeding that module's
/// options with the command line's `--safe` made the import look compatible.
#[test]
fn a_command_line_safe_flag_does_not_make_a_builtin_module_safe() {
    let f = scratch_file(
        "SafeRewriteImport.agda",
        "module SafeRewriteImport where\n\n\
         open import Agda.Builtin.Equality\n\
         open import Agda.Builtin.Equality.Rewrite\n",
    );
    let (code, stdout, stderr) = run(&["--safe", f.to_str().unwrap()]);
    assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(stdout.contains("error: [CoInfectiveImport]"), "{stdout:?}");
    // Without the flag the same import is fine.
    let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
    assert_eq!(code, SUCCESS, "stdout={stdout:?} stderr={stderr:?}");
}

/// The command line is applied to the primitive modules' pragmas too
/// (`loadDecodedModule`, `Imports.hs:1146`), and `Agda.Primitive` says
/// `--cubical-compatible`: `agda --safe --with-K` on any file is a
/// `SafeFlagPragma` ("--cubical=compatible and --with-K", exit 42).  Here it
/// is a refusal of the import; it was exit 0.
#[test]
fn safe_with_k_on_the_command_line_rejects_through_the_primitive_module() {
    let f = scratch_file(
        "SafeWithKPlain.agda",
        "module SafeWithKPlain where\n\ndata T : Set where\n  tt : T\n",
    );
    for flags in [["--safe", "--with-K"], ["--with-K", "--safe"]] {
        let mut args = flags.to_vec();
        args.push(f.to_str().unwrap());
        let (code, stdout, stderr) = run(&args);
        assert_ne!(code, SUCCESS, "{args:?}: stdout={stdout:?} stderr={stderr:?}");
        assert!(
            format!("{stdout}{stderr}").contains("--cubical=compatible and --with-K"),
            "stdout={stdout:?} stderr={stderr:?}"
        );
    }
    for flag in ["--safe", "--with-K"] {
        let (code, stdout, stderr) = run(&[flag, f.to_str().unwrap()]);
        assert_eq!(code, SUCCESS, "{flag}: stdout={stdout:?} stderr={stderr:?}");
    }
}

/// An explicit `--erased-matches` implies `--erasure`
/// (`impliedPragmaOptions`, `Options/Base.hs:272`), so it costs what
/// `--erasure` costs, on the command line and in a pragma.
#[test]
fn erased_matches_costs_what_erasure_costs() {
    let f = scratch_file("ErasedMatchesPlain.agda", "module ErasedMatchesPlain where\n");
    let g = scratch_file(
        "ErasedMatchesPragma.agda",
        "{-# OPTIONS --erased-matches #-}\nmodule ErasedMatchesPragma where\n",
    );
    let (erasure, _, _) = run(&["--erasure", f.to_str().unwrap()]);
    let (code, stdout, stderr) = run(&["--erased-matches", f.to_str().unwrap()]);
    assert_eq!(code, erasure, "stdout={stdout:?} stderr={stderr:?}");
    let (code, stdout, stderr) = run(&[g.to_str().unwrap()]);
    assert_eq!(code, erasure, "stdout={stdout:?} stderr={stderr:?}");
}

/// `--no-flat-split` names both a removed option and the negative half of
/// `--flat-split`; agda's GetOpt reports it ambiguous on the command line
/// (exit 71).
#[test]
fn no_flat_split_is_ambiguous_on_the_command_line() {
    let f = scratch_file("NoFlatSplit.agda", "module NoFlatSplit where\n");
    let (code, stdout, stderr) = run(&["--no-flat-split", f.to_str().unwrap()]);
    assert_eq!(code, OPTION_ERROR, "stdout={stdout:?} stderr={stderr:?}");
    assert!(
        format!("{stdout}{stderr}").contains("option `--no-flat-split' is ambiguous"),
        "stdout={stdout:?} stderr={stderr:?}"
    );
}

/* -------------------------------------------------------------------------- */
/* Error locations                                                            */
/* -------------------------------------------------------------------------- */

/// An error raised with no range of its own is located by the call it was
/// raised under (`envRange`), as `agda` locates it: a metavariable solution
/// whose sort check fails (`CheckMetaSolution`) and one that cannot depend on
/// a variable.  Positions are agda 2.9.0's.
#[test]
fn an_error_with_no_range_of_its_own_is_located_by_its_call() {
    let cases = [
        (
            "MetaDep.agda",
            "module MetaDep where\npostulate A : Set\ndata _≡_ {X : Set} (x : X) : X → Set where refl : x ≡ x\n\
             test : A → _\ntest x = refl {x = x}\n",
            "MetaDep.agda:5.10-22: error: [MetaCannotDependOn]",
        ),
        (
            "MetaSort.agda",
            "module MetaSort where\npostulate A : Set\ndata _≡_ {X : Set} (x : X) : X → Set where refl : x ≡ x\n\
             test : (x : A) → x ≡ x\ntest = λ x → refl {X = _} {x = x}\npick : {B : Set} → (A → B) → Set\n\
             pick f = A\ntest2 : Set\ntest2 = pick (λ x → x ≡ x)\n",
            "MetaSort.agda:9.9-13: error: [UnequalTypes]",
        ),
    ];
    for (name, text, header) in cases {
        let f = scratch_file(name, text);
        let (code, stdout, stderr) = run(&[f.to_str().unwrap()]);
        assert_eq!(code, TCM_ERROR, "stdout={stdout:?} stderr={stderr:?}");
        let want = format!("{}/{header}", f.parent().unwrap().display());
        assert!(stdout.lines().any(|l| l == want), "want {want:?} in {stdout:?}");
    }
}

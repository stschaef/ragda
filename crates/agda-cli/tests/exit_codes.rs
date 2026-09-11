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
    let out: Output = Command::new(RAGDA)
        .args(args)
        .output()
        .expect("the binary under test should be runnable");
    (
        out.status.code().expect("should not be killed by a signal"),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        String::from_utf8_lossy(&out.stderr).into_owned(),
    )
}

/// An `.agda` file in a fresh temporary directory, so that nothing depends on
/// the working directory or on a reference checkout being present.
fn scratch_file(name: &str, contents: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "ragda-exit-codes-{}-{}",
        std::process::id(),
        name.replace(['/', '.'], "_")
    ));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(name);
    std::fs::write(&path, contents).expect("temp file");
    path
}

fn agda_file() -> PathBuf {
    scratch_file("Scratch.agda", "module Scratch where\n\npostulate A : Set\n")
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

/// `--interaction` and friends are a mode, not a stage, and must report
/// themselves the same way.
#[test]
fn the_interaction_modes_exit_86() {
    for flag in ["--interaction", "--interaction-json", "-I", "--emacs-mode=setup"] {
        let (code, stdout, stderr) = run(&[flag]);
        assert_eq!(code, UNIMPLEMENTED, "{flag}: {stderr}");
        assert!(stderr.contains("ragda: unimplemented: interaction: "), "{stderr}");
        assert!(stdout.is_empty());
    }
}

/// An alternate main mode is not silently skipped: a caller that asked for
/// `--build-library` must not be told it succeeded.
#[test]
fn an_alternate_main_mode_exits_86() {
    let (code, _, stderr) = run(&["--build-library"]);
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
    assert_eq!(names.len(), 172 + 24 + 11 + 7);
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
    let dir = std::env::temp_dir().join(format!("ragda-bad-utf8-{}", std::process::id()));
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

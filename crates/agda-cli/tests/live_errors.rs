#![forbid(unsafe_code)]
//! Errors as an editor sees them: `Cmd_load` over `ragda --interaction` for
//! the everyday failures (a misspelt name, a parse error, a termination
//! failure), and the batch rendering of the messages whose layout depends on
//! the length of the file's path.  The expected responses were taken from
//! agda 2.9.0 on the same files.

use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const RAGDA: &str = env!("CARGO_BIN_EXE_ragda");

const NAT: &str = "data Nat : Set where\n  zero : Nat\n  suc : Nat → Nat\n";

struct Dir(PathBuf);

impl Dir {
    fn new(tag: &str) -> Dir {
        // A long directory name, so that a message quoting the file's path
        // does not fit on one line (agda breaks it; see the batch test).
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!(
            "ragda-live-errors-with-a-path-long-enough-to-wrap-{}-{tag}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("temp dir");
        Dir(dir)
    }

    fn file(&self, name: &str, text: &str) -> String {
        let p = self.0.join(name);
        std::fs::write(&p, text).expect("temp file");
        p.to_string_lossy().into_owned()
    }

    /// One `Cmd_load` with `Direct` highlighting; the whole transcript.
    fn load(&self, file: &str) -> String {
        // `--colour=never`: `wantBufferHighlighting` off, so the info
        // buffer is the text alone (agda 2.9.0's, compared below); the
        // annotations themselves are `emacs_top`'s unit tests.
        let mut child = Command::new(RAGDA)
            .args(["--interaction", "--colour=never"])
            .current_dir(&self.0)
            .env("RAGDA_IFACE_DIR", self.0.join("_build"))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .expect("the binary under test should be runnable");
        let cmd = format!(
            "IOTCM \"{file}\" NonInteractive Direct (Cmd_load \"{file}\" [\"--no-libraries\"])\n"
        );
        child.stdin.take().expect("stdin").write_all(cmd.as_bytes()).expect("write");
        let out = child.wait_with_output().expect("the session should end");
        String::from_utf8(out.stdout).expect("utf-8")
    }

    fn batch(&self, file: &str) -> String {
        let out = Command::new(RAGDA)
            .args(["--no-libraries", file])
            .current_dir(&self.0)
            .env("RAGDA_IFACE_DIR", self.0.join("_build"))
            .output()
            .expect("the binary under test should be runnable");
        String::from_utf8(out.stdout).expect("utf-8")
    }
}

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn assert_contains(out: &str, want: &str) {
    assert!(out.contains(want), "expected\n{want}\nin\n{out}");
}

/// A scope error is reported in `*Error*`, with the jump and the error
/// highlighting `handleErr` sends, not refused for want of the highlighting
/// of declarations that were never type-checked.
#[test]
fn a_scope_error_is_reported_to_the_editor() {
    let d = Dir::new("scope");
    let f = d.file("NotInScopeT.agda", &format!("module NotInScopeT where\n{NAT}f : Nat → Nat\nf n = sucx n\n"));
    let out = d.load(&f);
    assert!(!out.contains("is not implemented"), "{out}");
    assert_contains(
        &out,
        &format!(
            "(agda2-info-action \"*Error*\" \"{f}:6.7-11: error: [NotInScope]\\nNot in scope:\\n  sucx\\n  at {f}:6.7-11\\n    (did you mean\\n       'Nat.suc' or\\n       'suc'?)\\nwhen scope checking sucx\" nil)"
        ),
    );
    assert_contains(&out, &format!("((last . 3) . (agda2-maybe-goto '(\"{f}\" . 98)))"));
    assert_contains(&out, "(agda2-highlight-add-annotations 'nil '(98 102 (error) nil ");
}

/// A parse error: the point it is at highlights nothing, and the message is
/// `sep [prevToken <> "<ERROR>", take 30 input <> "..."]`, one line here.
#[test]
fn a_parse_error_is_reported_to_the_editor() {
    let d = Dir::new("parse");
    let f = d.file("ParseErrT.agda", "module ParseErrT where\nf : Set → Set\nf n = (n\n");
    let out = d.load(&f);
    assert!(!out.contains("is not implemented"), "{out}");
    assert_contains(&out, &format!("(agda2-info-action \"*Error*\" \"{f}:3.8: error: [ParseError]\\n<EOF><ERROR> ...\" nil)"));
    assert_contains(&out, &format!("((last . 3) . (agda2-maybe-goto '(\"{f}\" . 45)))"));
    assert_contains(&out, "(agda2-highlight-add-annotations 'nil)");
}

/// A termination failure ends the load with `*All Errors*` and the
/// `terminationErrorHighlighting` of the function and its call, after the
/// declaration's own highlighting.
#[test]
fn a_termination_failure_is_listed_under_all_errors() {
    let d = Dir::new("term");
    let f = d.file("TermT.agda", &format!("module TermT where\n{NAT}f : Nat → Nat\nf n = f n\n"));
    let out = d.load(&f);
    assert!(!out.contains("is not implemented"), "{out}");
    assert_contains(
        &out,
        &format!(
            "(agda2-info-action \"*All Errors*\" \"{f}:5.1-6.10: error: [TerminationIssue]\\nTermination checking failed for the following function:\\n  f\\nProblematic call:\\n  f n\\n    (at {f}:6.7-8)\" nil)"
        ),
    );
    assert_contains(&out, "((last . 1) . (agda2-goals-action '()))");
    let term = out.find("'(72 73 (terminationproblem)) '(92 93 (terminationproblem))").expect("termination highlighting");
    let def = out.find("'(94 95 (bound)").expect("the clause's highlighting");
    assert!(def < term, "the declaration is highlighted before its final checks: {out}");
}

/// The not-in-scope message is a document, not a line: with a long path the
/// range and the suggestion go on lines of their own, as agda prints them.
#[test]
fn a_long_not_in_scope_message_is_laid_out_as_agda_lays_it_out() {
    let d = Dir::new("layout");
    let f = d.file("NotInScopeT.agda", &format!("module NotInScopeT where\n{NAT}f : Nat → Nat\nf n = sucx n\n"));
    let out = d.batch(&f);
    assert_contains(
        &out,
        &format!(
            "{f}:6.7-11: error: [NotInScope]\nNot in scope:\n  sucx\n  at {f}:6.7-11\n    (did you mean\n       'Nat.suc' or\n       'suc'?)\nwhen scope checking sucx\n"
        ),
    );
}

/// A load that warned and then failed lists the warning under the error
/// (`prettyInfoError`: `formatWarningsAndErrors empty ws [e]`), instead of
/// refusing.
#[test]
fn an_error_after_a_warning_lists_both() {
    let d = Dir::new("warn");
    let f = d.file("WarnErrT.agda", "module WarnErrT where\n\nA : Set\nA = A\n\nB : Set\nB = Set\n");
    let out = d.load(&f);
    assert!(!out.contains("is not implemented"), "{out}");
    let delim = |w: &str, n: usize| format!("———— {w} {}", "—".repeat(n));
    assert_contains(
        &out,
        &format!(
            "(agda2-info-action \"*Error*\" \"{}\\n{f}:7.5-8: error: [UnequalTypes]\\nThe types\\n  Set₁\\nand\\n  Set\\nare not equal\\nwhen checking that the expression Set has type Set\\n{}\\n{f}:3.1-4.6: error: [TerminationIssue]\\nTermination checking failed for the following function:\\n  A\\nProblematic call:\\n  A (at {f}:4.5-6)\" nil)",
            delim("Error", 49),
            delim("Warnings", 46),
        ),
    );
}

/// `handleErr`'s status reads the failed load's pragma options: a file's
/// `--show-implicit` shows in the mode line after its error too.
#[test]
fn a_failed_load_reports_the_files_show_implicit_in_its_status() {
    let d = Dir::new("impl");
    let f = d.file("ImpErrT.agda", "{-# OPTIONS --show-implicit #-}\nmodule ImpErrT where\n\nB : Set\nB = Set\n");
    let out = d.load(&f);
    assert!(out.contains("error: [UnequalTypes]"), "{out}");
    let last_status = out.lines().filter(|l| l.contains("agda2-status-action")).last().expect("a status line");
    assert!(last_status.ends_with("(agda2-status-action \"ShowImplicit\")"), "{out}");
}

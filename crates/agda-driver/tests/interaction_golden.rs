//! Drives the ported interaction protocol with the real upstream corpus.
//!
//! `test/interaction/*.in` is the script language of Agda's interaction test
//! suite.  `test/Interaction/Simple/Tests.hs` expands a `.in` file into raw
//! `IOTCM` lines with a fixed pipeline of `sed` substitutions, feeds them to
//! `agda --interaction`, normalises the output and diffs it against the
//! `.out` file.  [`expand_in_script`] and [`filter_output`] below are that
//! pipeline and that normalisation, reimplemented.
//!
//! Two things are checked:
//!
//! 1. **The command grammar, against every script in the corpus.** Every
//!    expanded line must parse with
//!    [`agda_driver::interaction::base::parse_iotcm`].  That is upwards of a
//!    thousand real command lines — by far the strongest available test of
//!    the `IOTCM`/`Cmd_*` reader.
//! 2. **Soundness of the replies.** For the handful of scripts whose commands
//!    are all implemented, the output must equal the golden `.out` byte for
//!    byte.  For *every other* script, the port must never emit a response
//!    that looks like an answer — no goal list, no case split, no give
//!    action, no solution — because it cannot compute one.  A wrong goal list
//!    is worse for the user than no goal list.
//!
//! The corpus is `$AGDA_TEST_DIR` (default `~/agda/test/interaction`).  If it
//! is absent the tests pass trivially, so the suite stays runnable off this
//! machine.

use agda_driver::interaction::agda_top::{delete_highlighting_temp_files, repl, Emacs};
use agda_driver::interaction::base::parse_iotcm;
use agda_driver::interaction::interaction_top::{NoLoader, Session};
use std::path::{Path, PathBuf};

/// The version the upstream filter rewrites to `«Agda-version»`.
const VERSION: &str = "2.9.0";

fn corpus() -> Option<PathBuf> {
    let dir = match std::env::var_os("AGDA_TEST_DIR") {
        Some(d) => PathBuf::from(d),
        None => PathBuf::from(std::env::var_os("HOME")?)
            .join("agda")
            .join("test")
            .join("interaction"),
    };
    dir.is_dir().then_some(dir)
}

/* -------------------------------------------------------------------------- */
/* The upstream script expansion                                              */
/* -------------------------------------------------------------------------- */

/// `expandInScript` from `test/Interaction/Simple/Tests.hs`.
///
/// The substitutions are applied in upstream's order, line by line, because
/// `sed` is line-oriented.
pub fn expand_in_script(agda_file: &str, script: &str) -> String {
    script
        .lines()
        .map(|l| expand_line(agda_file, l))
        .collect::<Vec<_>>()
        .join("\n")
}

fn expand_line(agda_file: &str, line: &str) -> String {
    let quoted = format!("\"{agda_file}\"");
    let mut s = line.replace("ioTCM", "IOTCM");
    s = s.replace("cmd_give", "(cmd_give WithoutForce)");
    s = s.replace("cmd_", "Cmd_");
    s = s.replace("showImplicitArgs", "ShowImplicitArgs");
    s = s.replace("toggleImplicitArgs", "ToggleImplicitArgs");
    s = s.replace("top_command", "IOTCM currentFile None Indirect");
    s = expand_goal_command(&s);
    s = s.replace("currentFile", &quoted);
    s.replace("currentFullPath", &quoted)
}

/// The two `goal_command` substitutions, hand-rolled.
///
/// * `goal_command <n> (<cmd>) "<s>"` and
/// * `goal_command <n> <cmd> "<s>"`
///
/// both become `IOTCM currentFile None Indirect (<cmd> <n> noRange "<s>")`.
fn expand_goal_command(s: &str) -> String {
    let Some(rest) = s.strip_prefix("goal_command ") else {
        return s.to_string();
    };
    let rest = rest.trim_start();
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    if digits.is_empty() {
        return s.to_string();
    }
    let rest = rest[digits.len()..].trim_start();
    let (cmd, rest) = if let Some(r) = rest.strip_prefix('(') {
        match r.find(')') {
            Some(i) => (&r[..i], r[i + 1..].trim_start()),
            None => return s.to_string(),
        }
    } else {
        match rest.find(' ') {
            Some(i) => (&rest[..i], rest[i + 1..].trim_start()),
            None => (rest, ""),
        }
    };
    // The trailing argument is a string literal; upstream's regex is
    // `"[^"]*"`, which does *not* understand escapes, so `"\"x\""` matches
    // only `"\"`.  Whatever follows the match is left alone by `sed`, so it
    // is appended here — `Issue7863.out` records the resulting unreadable
    // line verbatim, and `Issue1944-1-i.in` relies on a trailing `)` being
    // carried over to re-balance the parentheses.
    let arg = if rest.starts_with('"') {
        match rest[1..].find('"') {
            Some(i) => &rest[..i + 2],
            None => return s.to_string(),
        }
    } else {
        return s.to_string();
    };
    let tail = &rest[arg.len()..];
    format!("IOTCM currentFile None Indirect ({cmd} {digits} noRange {arg}){tail}")
}

/* -------------------------------------------------------------------------- */
/* The upstream output normalisation                                          */
/* -------------------------------------------------------------------------- */

/// `filterOutput` from `test/Interaction/Simple/Tests.hs`, applied in
/// upstream's order (bottom of the composition first).
pub fn filter_output(dir: &str, text: &str) -> String {
    let mut s = text.replace("\\n", " ");
    s = s.replace("Agda2> ", "");
    let parent = Path::new(dir)
        .parent()
        .map(|p| p.to_string_lossy().into_owned())
        .unwrap_or_default();
    s = s.replace(&format!("{dir}/"), "");
    s = s.replace(dir, "");
    if !parent.is_empty() {
        s = s.replace(&parent, "../");
    }
    s = replace_line_prefix_suffix(
        &s,
        "(agda2-highlight-load-and-delete-action ",
        "(agda2-highlight-load-and-delete-action)",
    );
    s = s.replace(
        &format!(r#"(agda2-info-action "*Agda Version*" "Agda version {VERSION}" nil)"#),
        r#"(agda2-info-action "*Agda Version*" "Agda version «Agda-version»" nil)"#,
    );
    collapse_spaces(&s)
}

/// `re "\\(agda2-highlight-load-and-delete-action .*\\)"`: the temporary file
/// name is not observable, so the whole form collapses.
fn replace_line_prefix_suffix(s: &str, prefix: &str, replacement: &str) -> String {
    s.lines()
        .map(|l| {
            if l.starts_with(prefix) && l.ends_with(')') {
                replacement.to_string()
            } else {
                l.to_string()
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// `re " +" " "`.
fn collapse_spaces(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_space = false;
    for c in s.chars() {
        if c == ' ' {
            if !prev_space {
                out.push(c);
            }
            prev_space = true;
        } else {
            prev_space = false;
            out.push(c);
        }
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Running a script                                                           */
/* -------------------------------------------------------------------------- */

fn run_script(expanded: &str) -> String {
    let mut session = Session::new(VERSION);
    let mut out: Vec<u8> = Vec::new();
    let mut input = std::io::Cursor::new(expanded.as_bytes().to_vec());
    repl(&mut session, &mut Emacs::default(), &mut NoLoader, &mut input, &mut out, false)
        .expect("the repl writes to a Vec, which cannot fail");
    let out = String::from_utf8(out).expect("the output is UTF-8");
    // This harness is the reader, so it deletes the highlighting files the
    // transcript names: each run of this suite used to leave ~1200 of them
    // in `/tmp`.
    delete_highlighting_temp_files(&out);
    out
}

fn scripts(dir: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = std::fs::read_dir(dir)
        .expect("the corpus directory is readable")
        .filter_map(|e| {
            let p = e.ok()?.path();
            (p.extension()? == "in").then_some(p)
        })
        .collect();
    out.sort();
    out
}

/// The source file a `.in` script is about: `.agda`, or `.lagda*` for the
/// literate tests.
fn agda_file_for(script: &Path) -> PathBuf {
    for ext in ["agda", "lagda", "lagda.md", "lagda.rst", "lagda.tex", "lagda.org"] {
        let p = script.with_extension(ext);
        if p.is_file() {
            return p;
        }
    }
    script.with_extension("agda")
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[test]
fn every_command_line_in_the_corpus_parses() {
    let Some(dir) = corpus() else { return };
    let mut total = 0usize;
    let mut failures: Vec<String> = Vec::new();
    for script in scripts(&dir) {
        let text = std::fs::read_to_string(&script).unwrap();
        let expanded =
            expand_in_script(&agda_file_for(&script).to_string_lossy(), &text);
        for line in expanded.lines() {
            let t = line.trim_start();
            if t.is_empty() || t.starts_with("--") {
                continue;
            }
            total += 1;
            if let Err(e) = parse_iotcm(line) {
                let name = script.file_name().unwrap().to_string_lossy().into_owned();
                // Upstream cannot read this line either: its `.out` file
                // records the identical `cannot read:` message, because the
                // harness's `"[^"]*"` regex mangles an escaped quote.  Agreeing
                // with upstream about what is unreadable is the correct
                // behaviour, so this is not a failure.
                if name == "Issue7863.in" && e.contains(r#"(Cmd_make_case 7 noRange "\")x\"""#)
                {
                    continue;
                }
                failures.push(format!("{name}: {e}"));
            }
        }
    }
    assert!(total > 1000, "expected the whole corpus, got {total} lines");
    assert!(
        failures.is_empty(),
        "{} of {total} command lines did not parse:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

#[test]
fn the_fully_implemented_scripts_match_their_golden_output() {
    let Some(dir) = corpus() else { return };
    // The scripts whose every command this port implements.  The list is
    // short on purpose: see `interaction_top`'s module docs for why.
    //
    // All four token-highlighting scripts are here now.  Two of them used to
    // be excluded and both notes have expired:
    //
    // * `Token-highlighting-literate` — the literate preprocessor
    //   (`parseLiterateWithComments` plus `interleaveRanges`) is ported.
    // * `Token-highlighting-with-parse-error` — its subject is the single
    //   line `#-}`.  Upstream's `tokensParser` is a grammar rule over an
    //   explicit token alphabet that does not include `SymEndComment`, so it
    //   fails and upstream emits nothing (the golden file is empty).  This
    //   port's `tokens_parser` was a plain "drain the lexer" loop with no
    //   such alphabet, so it succeeded and this layer dutifully highlighted a
    //   file upstream refuses to lex.  The note here used to blame the
    //   *lexer*; it was wrong — the lexer matches `Lexer.x`'s `@ident "-}"`
    //   rule and produces `SymEndComment` faithfully.  The alphabet is now in
    //   `tokens_parser`, which is where upstream keeps it.
    let covered = [
        "Issue1244b",
        "Token-highlighting",
        "Token-highlighting-literate",
        "Token-highlighting-with-parse-error",
    ];
    for name in covered {
        let script = dir.join(format!("{name}.in"));
        let golden = dir.join(format!("{name}.out"));
        if !script.is_file() || !golden.is_file() {
            continue;
        }
        let agda_file = agda_file_for(&script);
        let text = std::fs::read_to_string(&script).unwrap();
        let expanded = expand_in_script(&agda_file.to_string_lossy(), &text);
        let got = filter_output(&dir.to_string_lossy(), &run_script(&expanded));
        let want = std::fs::read_to_string(&golden).unwrap();
        assert_eq!(
            got.trim_end(),
            want.trim_end(),
            "{name}: output does not match the golden file"
        );
    }
}

#[test]
fn no_script_is_ever_answered_with_a_fabricated_result() {
    let Some(dir) = corpus() else { return };
    // Responses that assert something about the user's program.  The port
    // cannot compute any of them, so it must never emit one.
    const ANSWER_SHAPED: [&str; 6] = [
        "agda2-goals-action",
        "agda2-make-case-action",
        "agda2-give-action",
        "agda2-solveAll-action",
        "agda2-solve-action",
        "agda2-maybe-goto",
    ];
    let mut checked = 0usize;
    for script in scripts(&dir) {
        let text = std::fs::read_to_string(&script).unwrap();
        let expanded =
            expand_in_script(&agda_file_for(&script).to_string_lossy(), &text);
        let out = run_script(&expanded);
        for bad in ANSWER_SHAPED {
            assert!(
                !out.contains(bad),
                "{}: emitted {bad}, which this port cannot compute",
                script.file_name().unwrap().to_string_lossy()
            );
        }
        checked += 1;
    }
    assert!(checked > 400, "expected the whole corpus, got {checked}");
}

#[test]
fn the_script_expansion_matches_the_upstream_sed_pipeline() {
    // Fixtures taken verbatim from `test/interaction/Long.in`.
    let f = "/tmp/Long.agda";
    assert_eq!(
        expand_in_script(f, "top_command (cmd_load currentFile [])"),
        r#"IOTCM "/tmp/Long.agda" None Indirect (Cmd_load "/tmp/Long.agda" [])"#
    );
    assert_eq!(
        expand_in_script(f, r#"goal_command 0 cmd_make_case "n""#),
        r#"IOTCM "/tmp/Long.agda" None Indirect (Cmd_make_case 0 noRange "n")"#
    );
    assert_eq!(
        expand_in_script(f, r#"goal_command 8 cmd_give "d""#),
        r#"IOTCM "/tmp/Long.agda" None Indirect (Cmd_give WithoutForce 8 noRange "d")"#
    );
    assert_eq!(
        expand_in_script(f, r#"goal_command 7 (cmd_goal_type Normalised) """#),
        r#"IOTCM "/tmp/Long.agda" None Indirect (Cmd_goal_type Normalised 7 noRange "")"#
    );
    assert_eq!(
        expand_in_script(
            f,
            "IOTCM currentFile NonInteractive Indirect (cmd_tokenHighlighting currentFile Keep)"
        ),
        r#"IOTCM "/tmp/Long.agda" NonInteractive Indirect (Cmd_tokenHighlighting "/tmp/Long.agda" Keep)"#
    );
    assert_eq!(
        expand_in_script(f, "top_command Cmd_show_version"),
        r#"IOTCM "/tmp/Long.agda" None Indirect Cmd_show_version"#
    );
}

#[test]
fn the_output_filter_matches_the_upstream_normalisation() {
    assert_eq!(
        filter_output("/d", "Agda2> (agda2-status-action \"\")"),
        "(agda2-status-action \"\")"
    );
    assert_eq!(
        filter_output("/d", "(a \"x\\ny\")"),
        "(a \"x y\")"
    );
    assert_eq!(
        filter_output("/d", "(agda2-highlight-load-and-delete-action \"/tmp/x\")"),
        "(agda2-highlight-load-and-delete-action)"
    );
    assert_eq!(
        filter_output(
            "/d",
            r#"(agda2-info-action "*Agda Version*" "Agda version 2.9.0" nil)"#
        ),
        r#"(agda2-info-action "*Agda Version*" "Agda version «Agda-version»" nil)"#
    );
    assert_eq!(filter_output("/d", "a    b"), "a b");
}

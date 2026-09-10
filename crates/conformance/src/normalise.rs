//! Port of upstream's output normalisation and golden comparison.
//!
//! Everything here is specified in `docs/TEST-SUITES.md` §1.5-§1.7 and §5.9,
//! with `file:line` references into `$AGDA`/`$MIKAN`. The Haskell originals are
//! `cleanOutput'` (`test/Utils.hs:305-345`), `textDiff` (`test/Utils.hs:361-367`)
//! and tasty-silver's `printProcResult`
//! (`tasty-silver-3.3.2/Test/Tasty/Silver.hs:137-146`).
//!
//! # Deviation from the Haskell original
//!
//! Upstream compiles these patterns with `regex-tdfa`. We have no regex crate in
//! the workspace, and pulling one in for sixteen fixed patterns is not worth it,
//! so each rule is a hand-written scanner. The scanners reproduce POSIX
//! *leftmost-longest* semantics, which is what `regex-tdfa` gives and what these
//! patterns rely on (`[^ (]*` in front of a path, greedy `.+` in the NodeJS
//! rule). Every rule carries the original pattern in a doc comment, and
//! `mod tests` pins the behaviour on strings taken from real golden files.

use std::fmt::Write as _;

/// Which repository's rule list to use (§1.5 vs §6.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Dialect {
    Agda,
    Mikan,
}

/// Everything `cleanOutput` needs from the environment (`test/Utils.hs:347-355`).
#[derive(Clone, Debug)]
pub struct CleanConfig {
    pub dialect: Dialect,
    /// `takeFileName <$> getAgdaBin` — the basename of the binary under test.
    pub agda_bin_name: String,
    /// `getCurrentDirectory`, with backslashes already turned into slashes.
    pub pwd: String,
    /// `Agda.Version.package` / `Mikan.Version.package`: the cabal unit id.
    /// We cannot know it, so it is optional (§1.5, note on rule 13).
    pub package: Option<String>,
}

/// `cleanOutput'` (`test/Utils.hs:305-345`, `mikan:test/Utils.hs:295-333`).
///
/// Applied line by line. `mkRegex` (`test/Utils.hs:301-303`) compiles with
/// `defaultCompOpt`, and `regex-tdfa`'s `defaultCompOpt` sets `multiline = True`
/// (`regex-tdfa-1.3.2.2/lib/Text/Regex/TDFA/Common.hs:160-165`), which means
/// "inverted bracket expressions `[^` and `.` never match newline" (ibid.:94).
/// None of these patterns contains `^`, `$` or an explicit newline, so
/// per-line rewriting is exactly equivalent — and getting this wrong makes
/// `[^ (]*test.Fail.` swallow whole paragraphs between two absolute paths.
pub fn clean_output(input: &str, cfg: &CleanConfig) -> String {
    input
        .split('\n')
        .map(|line| clean_output_line(line, cfg))
        .collect::<Vec<_>>()
        .join("\n")
}

fn clean_output_line(input: &str, cfg: &CleanConfig) -> String {
    let mut t = input.to_owned();
    match cfg.dialect {
        Dialect::Agda => {
            // 1. binary basename -> "agda", when it is not already "agda".
            if cfg.agda_bin_name != "agda" && !cfg.agda_bin_name.is_empty() {
                t = t.replace(&cfg.agda_bin_name, "agda");
            }
            // 2-6. `[^ (]*test.<Dir>.` -> ""
            for dir in ["Fail", "Succeed", "Common", "Bugs", "LibSucceed"] {
                t = strip_path_run(&t, &["test", dir], true, " (");
            }
            // 7. `\\` -> `/`
            t = t.replace('\\', "/");
            // 8. `<pwd>.test` -> ".."
            t = replace_pwd_test(&t, &cfg.pwd);
            // 9. `/[^ ]*/MAlonzo/Code/`
            t = replace_malonzo(&t);
            // 10. `\.hs(:[[:digit:]]+){2}`
            t = replace_hs_line_col(&t);
            // 11. NodeJS stack frames, 12. NodeJS version.
            t = replace_node_internals(&t);
            t = replace_node_version(&t);
            // 13. the cabal unit id, 14. its generous approximation.
            if let Some(pkg) = &cfg.package {
                t = t.replace(pkg.as_str(), "«Agda-package»");
            }
            t = replace_agda_package(&t);
            // 15. `[^ (]*lib.prim`
            t = strip_lib_prim(&t, " (");
            // 16. fancy quotes.
            t = replace_quotes(&t);
        }
        Dialect::Mikan => {
            // `mikan:test/Utils.hs:300-333`: no LibSucceed, MAlonzo or NodeJS
            // rules, and the binary-name rule moves *after* the pwd rule.
            for dir in ["Fail", "Succeed", "Common", "Bugs"] {
                t = strip_path_run(&t, &["test", dir], true, " (");
            }
            t = t.replace('\\', "/");
            t = replace_pwd_test(&t, &cfg.pwd);
            if cfg.agda_bin_name != "mikan" && !cfg.agda_bin_name.is_empty() {
                t = t.replace(&cfg.agda_bin_name, "mikan");
            }
            t = replace_hs_line_col(&t);
            if let Some(pkg) = &cfg.package {
                t = t.replace(pkg.as_str(), "«Agda-package»");
            }
            t = replace_agda_package(&t);
            t = strip_lib_prim(&t, " (");
            t = replace_quotes(&t);
        }
    }
    t
}

/// `textDiff` (`test/Utils.hs:361-367`): golden and actual are equal iff their
/// whitespace-delimited token sequences are equal.
pub fn words_equal(a: &str, b: &str) -> bool {
    let mut xs = a.split_whitespace();
    let mut ys = b.split_whitespace();
    loop {
        match (xs.next(), ys.next()) {
            (None, None) => return true,
            (Some(x), Some(y)) if x == y => continue,
            _ => return false,
        }
    }
}

/// The first differing token pair, for reporting. `None` when equal.
pub fn first_word_difference(golden: &str, actual: &str) -> Option<(usize, String, String)> {
    let xs: Vec<&str> = golden.split_whitespace().collect();
    let ys: Vec<&str> = actual.split_whitespace().collect();
    for i in 0..xs.len().max(ys.len()) {
        let x = xs.get(i).copied().unwrap_or("<end of golden>");
        let y = ys.get(i).copied().unwrap_or("<end of actual>");
        if x != y {
            return Some((i, x.to_owned(), y.to_owned()));
        }
    }
    None
}

/// tasty-silver's `printProcResult` (`Test/Tasty/Silver.hs:137-146`), reachable
/// from the Agda test suite as `printProgramResult` (`test/Utils.hs:72-73`).
pub fn print_program_result(exit: ExitCodeRepr, stdout: &str, stderr: &str) -> String {
    let mut out = String::new();
    let _ = writeln!(out, "ret > {}", exit.show());
    for (pref, text) in [("out >", stdout), ("err >", stderr)] {
        if text.is_empty() {
            continue;
        }
        for line in text.split('\n') {
            if line.is_empty() {
                let _ = writeln!(out, "{pref}");
            } else {
                let _ = writeln!(out, "{pref} {line}");
            }
        }
    }
    out
}

/// Haskell's `ExitCode`, whose `show` is embedded in golden files (§1.7).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExitCodeRepr {
    Success,
    Failure(i32),
}

impl ExitCodeRepr {
    pub fn from_status(code: i32) -> Self {
        if code == 0 {
            ExitCodeRepr::Success
        } else {
            ExitCodeRepr::Failure(code)
        }
    }
    pub fn show(self) -> String {
        match self {
            ExitCodeRepr::Success => "ExitSuccess".to_owned(),
            ExitCodeRepr::Failure(n) => format!("ExitFailure {n}"),
        }
    }
}

/// `hasWarning` (`test/Utils.hs:186-187`).
pub fn has_warning(stdout: &str) -> bool {
    stdout.contains("warning: -W[no]")
}

// ---------------------------------------------------------------------------
// individual rules
// ---------------------------------------------------------------------------

/// `[^ (]*<a>.<b>.` (rules 2-6) and, with `trailing == false`, `[^ (]*<a>.<b>`
/// (rule 15). `excluded` lists the characters barred from the `[^…]*` run.
///
/// POSIX leftmost-longest: the match starts as early as possible, and among
/// matches with that start, extends as far as possible.
fn strip_path_run(s: &str, parts: &[&str; 2], trailing: bool, excluded: &str) -> String {
    replace_path_run(s, parts, trailing, excluded, "")
}

fn strip_lib_prim(s: &str, excluded: &str) -> String {
    replace_path_run(
        s,
        &["lib", "prim"],
        false,
        excluded,
        "agda-default-include-path",
    )
}

fn replace_path_run(
    s: &str,
    parts: &[&str; 2],
    trailing: bool,
    excluded: &str,
    replacement: &str,
) -> String {
    let bytes: Vec<char> = s.chars().collect();
    let excl: Vec<char> = excluded.chars().collect();
    let a: Vec<char> = parts[0].chars().collect();
    let b: Vec<char> = parts[1].chars().collect();
    // Length of `<a> . <b> [.]` measured in chars.
    let core_len = a.len() + 1 + b.len() + if trailing { 1 } else { 0 };

    // Positions where the literal core matches.
    let core_at = |k: usize| -> bool {
        if k + core_len > bytes.len() {
            return false;
        }
        bytes[k..k + a.len()] == a[..] && bytes[k + a.len() + 1..k + a.len() + 1 + b.len()] == b[..]
    };

    let mut out = String::new();
    let mut i = 0usize;
    // Input index just past the previous replacement: the leftmost search may
    // not reach back into text we have already rewritten (matches are
    // non-overlapping and ascending, `test/Utils.hs:285-299`).
    let mut guard = 0usize;
    while i < bytes.len() {
        if !core_at(i) {
            out.push(bytes[i]);
            i += 1;
            continue;
        }
        // Leftmost: walk back over the maximal run of allowed characters.
        let mut start = i;
        while start > guard && !excl.contains(&bytes[start - 1]) {
            start -= 1;
        }
        // Longest: among core positions k >= start reachable without crossing an
        // excluded character, take the last one.
        let mut best = i;
        let mut k = i + 1;
        while k < bytes.len() {
            if excl.contains(&bytes[k - 1]) {
                break;
            }
            if core_at(k) {
                best = k;
            }
            k += 1;
        }
        // `out` currently holds everything up to `i`; drop the run we consumed.
        let drop = i - start;
        for _ in 0..drop {
            out.pop();
        }
        out.push_str(replacement);
        i = best + core_len;
        guard = i;
    }
    out
}

/// Rule 8: `<pwd>.test` -> `..` (`test/Utils.hs:323`).
fn replace_pwd_test(s: &str, pwd: &str) -> String {
    if pwd.is_empty() {
        return s.to_owned();
    }
    let pat_len = pwd.chars().count() + 1 + 4; // pwd + any char + "test"
    let chars: Vec<char> = s.chars().collect();
    let pwd_chars: Vec<char> = pwd.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let matches = i + pat_len <= chars.len()
            && chars[i..i + pwd_chars.len()] == pwd_chars[..]
            && chars[i + pwd_chars.len() + 1..i + pat_len]
                .iter()
                .collect::<String>()
                == "test";
        if matches {
            out.push_str("..");
            i += pat_len;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

/// Rule 9: `/[^ ]*/MAlonzo/Code/` -> `«path»/MAlonzo/Code/`.
fn replace_malonzo(s: &str) -> String {
    const NEEDLE: &str = "/MAlonzo/Code/";
    let mut out = String::new();
    let mut rest = s;
    while let Some(p) = rest.find(NEEDLE) {
        // Walk back to the earliest '/' with no space in between.
        let head = &rest[..p];
        let mut start = None;
        for (idx, ch) in head.char_indices() {
            if ch == ' ' {
                start = None;
            } else if ch == '/' && start.is_none() {
                start = Some(idx);
            }
        }
        match start {
            Some(st) => {
                out.push_str(&head[..st]);
                out.push_str("«path»/MAlonzo/Code/");
            }
            None => {
                out.push_str(head);
                out.push_str(NEEDLE);
            }
        }
        rest = &rest[p + NEEDLE.len()..];
    }
    out.push_str(rest);
    out
}

/// Rule 10: `\.hs(:[[:digit:]]+){2}` -> `.hs:«line»:«col»`.
fn replace_hs_line_col(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '.' && chars[i..].starts_with(&['.', 'h', 's', ':']) {
            let mut j = i + 4;
            let d1 = j;
            while j < chars.len() && chars[j].is_ascii_digit() {
                j += 1;
            }
            if j > d1 && j < chars.len() && chars[j] == ':' {
                let d2 = j + 1;
                let mut k = d2;
                while k < chars.len() && chars[k].is_ascii_digit() {
                    k += 1;
                }
                if k > d2 {
                    out.push_str(".hs:«line»:«col»");
                    i = k;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// Rule 11: `at .+[(]node:internal[^)]+[)]` -> `at «NodeJS internals»`.
fn replace_node_internals(s: &str) -> String {
    const OPEN: &str = "(node:internal";
    let mut out = String::new();
    let mut rest = s;
    loop {
        let Some(at) = rest.find("at ") else { break };
        // Longest: the *last* "(node:internal" that still leaves `.+` non-empty.
        // `.+` must cover at least one character, which need not be ASCII.
        let after_at = at + 3;
        let Some(first) = rest[after_at..].chars().next() else {
            break;
        };
        let search_from = after_at + first.len_utf8();
        let Some(open_rel) = rest[search_from..].rfind(OPEN) else {
            out.push_str(&rest[..at + 3]);
            rest = &rest[at + 3..];
            continue;
        };
        let q = search_from + open_rel + OPEN.len();
        let Some(close_rel) = rest[q..].find(')') else {
            out.push_str(&rest[..at + 3]);
            rest = &rest[at + 3..];
            continue;
        };
        if close_rel == 0 {
            // `[^)]+` needs at least one character.
            out.push_str(&rest[..at + 3]);
            rest = &rest[at + 3..];
            continue;
        }
        out.push_str(&rest[..at]);
        out.push_str("at «NodeJS internals»");
        rest = &rest[q + close_rel + 1..];
    }
    out.push_str(rest);
    out
}

/// Rule 12: `Node[.]js v[0-9.]+` -> `Node.js «NodeJS version»`.
fn replace_node_version(s: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(p) = rest.find("Node.js v") {
        let after = p + "Node.js v".len();
        let mut end = after;
        for (idx, ch) in rest[after..].char_indices() {
            if ch.is_ascii_digit() || ch == '.' {
                end = after + idx + ch.len_utf8();
            } else {
                break;
            }
        }
        if end == after {
            out.push_str(&rest[..after]);
            rest = &rest[after..];
            continue;
        }
        out.push_str(&rest[..p]);
        out.push_str("Node.js «NodeJS version»");
        rest = &rest[end..];
    }
    out.push_str(rest);
    out
}

/// Rule 14: `Agda?-[.0-9]+(-[[:alnum:]]+)?` -> `«Agda-package»`.
fn replace_agda_package(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i..].starts_with(&['A', 'g', 'd']) {
            let mut j = i + 3;
            if j < chars.len() && chars[j] == 'a' {
                j += 1; // `a?`, greedy
            }
            if j < chars.len() && chars[j] == '-' {
                let ds = j + 1;
                let mut k = ds;
                while k < chars.len() && (chars[k].is_ascii_digit() || chars[k] == '.') {
                    k += 1;
                }
                if k > ds {
                    // optional `-[[:alnum:]]+`
                    if k < chars.len() && chars[k] == '-' {
                        let hs = k + 1;
                        let mut h = hs;
                        while h < chars.len() && chars[h].is_ascii_alphanumeric() {
                            h += 1;
                        }
                        if h > hs {
                            k = h;
                        }
                    }
                    out.push_str("«Agda-package»");
                    i = k;
                    continue;
                }
            }
        }
        out.push(chars[i]);
        i += 1;
    }
    out
}

/// Rule 16: `‛|’|‘|` + backtick -> `'`.
fn replace_quotes(s: &str) -> String {
    s.chars()
        .map(|c| match c {
            '\u{201b}' | '\u{2019}' | '\u{2018}' | '`' => '\'',
            c => c,
        })
        .collect()
}

// ---------------------------------------------------------------------------
// interaction suite (§5.9 and §6.3)
// ---------------------------------------------------------------------------

/// Normalisation for the `interaction` suite.
///
/// Agda: `test/interaction/Makefile:42-51` then `test/interaction/clean.sh:7-12`.
/// Mikan: `sanitizeInteraction`, `mikan:test/Interaction/Tests.hs:1493-1551`.
///
/// `sed` is line-oriented, so `^`/`$` anchors and the line-delete rule are
/// applied per line; the Mikan port is not (it runs the regexes over the whole
/// text), which we mirror.
pub fn clean_interaction(input: &str, cfg: &CleanConfig, tmpdir: &str) -> String {
    match cfg.dialect {
        Dialect::Agda => clean_interaction_agda(input, cfg, tmpdir),
        Dialect::Mikan => clean_interaction_mikan(input, cfg),
    }
}

fn clean_interaction_agda(input: &str, cfg: &CleanConfig, tmpdir: &str) -> String {
    let mut lines: Vec<String> = Vec::new();
    for line in input.split('\n') {
        // Makefile:42-43 -- strip the absolute cwd (with and without separator).
        let mut l = line.to_owned();
        if !cfg.pwd.is_empty() {
            l = l.replace(&format!("{}/", cfg.pwd), "");
            l = l.replace(&cfg.pwd, "");
        }
        // Makefile:44 -- ` "<TMPDIR>…"` (sed `.*` is greedy to the last quote).
        if !tmpdir.is_empty() {
            l = strip_tmpdir_argument(&l, tmpdir);
        }
        // Makefile:45
        l = strip_lib_prim(&l, " (\"");
        // Makefile:46 -- drop the version suffix of the *Agda Version* info action.
        l = strip_agda_version_suffix(&l);
        // Makefile:47 -- collapse runs of literal `\n` and spaces.
        l = collapse_backslash_n_and_spaces(&l);
        // Makefile:48
        while let Some(stripped) = l.strip_prefix(' ') {
            l = stripped.to_owned();
        }
        // Makefile:49 -- delete lines mentioning "Linking ".
        if l.contains("Linking ") {
            continue;
        }
        // Makefile:50
        l = l.replace("Agda2> ", "");
        // clean.sh:7-12
        l = strip_path_run(&l, &["test", "interaction"], true, " (");
        l = strip_lib_prim(&l, " (");
        l = strip_path_run(&l, &["test", "Common"], true, " (");
        l = strip_trailing_line_number(&l);
        l = replace_hs_line_col(&l);
        l = replace_in_agda_package(&l);
        lines.push(l);
    }
    lines.join("\n")
}

fn clean_interaction_mikan(input: &str, cfg: &CleanConfig) -> String {
    let mut t = input.to_owned();
    if !cfg.pwd.is_empty() {
        t = t.replace(&format!("{}/test/Interaction/", cfg.pwd), "");
        t = t.replace(&format!("{}/test/Common/", cfg.pwd), "");
    }
    t = strip_lib_prim(&t, " (\"");
    t = replace_highlight_action(&t);
    t = replace_version_action(&t);
    t = collapse_backslash_n_and_spaces(&t);
    if let Some(stripped) = t.strip_prefix(' ') {
        t = stripped.to_owned();
    }
    t = t.replace("Agda2> ", "");
    t = replace_mikan_package(&t);
    t
}

/// ` "<tmpdir>…"` -> `` (`Makefile:44`).
fn strip_tmpdir_argument(line: &str, tmpdir: &str) -> String {
    let needle = format!(" \"{tmpdir}");
    let Some(p) = line.find(&needle) else {
        return line.to_owned();
    };
    match line.rfind('"') {
        Some(q) if q > p => format!("{}{}", &line[..p], &line[q + 1..]),
        _ => line.to_owned(),
    }
}

/// `(agda2-info-action "*Agda Version*" "Agda version X.Y.Z"-suffix" nil)`:
/// drop the `-suffix` (`Makefile:46`).
fn strip_agda_version_suffix(line: &str) -> String {
    const PREFIX: &str = "(agda2-info-action \"*Agda Version*\" \"Agda version ";
    let Some(p) = line.find(PREFIX) else {
        return line.to_owned();
    };
    let after = p + PREFIX.len();
    let mut i = after;
    let bytes = line.as_bytes();
    while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
        i += 1;
    }
    let mut j = i;
    if j < bytes.len() && bytes[j] == b'-' {
        let mut k = j + 1;
        while k < bytes.len() && bytes[k].is_ascii_alphanumeric() {
            k += 1;
        }
        if line[k..].starts_with("-dirty") {
            k += "-dirty".len();
        }
        if k > j + 1 {
            j = k;
        }
    }
    format!("{}{}", &line[..i], &line[j..])
}

/// `s/\(\\n\| \)\+/ /g` (`Makefile:47`): a run of literal two-character `\n`
/// sequences and spaces collapses to a single space.
fn collapse_backslash_n_and_spaces(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let is_bsn = chars[i] == '\\' && i + 1 < chars.len() && chars[i + 1] == 'n';
        if chars[i] == ' ' || is_bsn {
            out.push(' ');
            while i < chars.len() {
                if chars[i] == ' ' {
                    i += 1;
                } else if chars[i] == '\\' && i + 1 < chars.len() && chars[i + 1] == 'n' {
                    i += 2;
                } else {
                    break;
                }
            }
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

/// `s/:[[:digit:]]\+:$//` (`clean.sh:10`).
fn strip_trailing_line_number(line: &str) -> String {
    let bytes = line.as_bytes();
    if bytes.last() != Some(&b':') {
        return line.to_owned();
    }
    let mut i = bytes.len() - 1;
    let mut digits = 0;
    while i > 0 && bytes[i - 1].is_ascii_digit() {
        i -= 1;
        digits += 1;
    }
    if digits > 0 && i > 0 && bytes[i - 1] == b':' {
        line[..i - 1].to_owned()
    } else {
        line.to_owned()
    }
}

/// `s/\(in Agda-[.0-9]\+\)\(-[a-zA-Z0-9]\+\)\?/«Agda-package»/g` (`clean.sh:12`).
fn replace_in_agda_package(line: &str) -> String {
    let mut out = String::new();
    let mut rest = line;
    while let Some(p) = rest.find("in Agda-") {
        let after = p + "in Agda-".len();
        let bytes = rest.as_bytes();
        let mut i = after;
        while i < bytes.len() && (bytes[i].is_ascii_digit() || bytes[i] == b'.') {
            i += 1;
        }
        if i == after {
            out.push_str(&rest[..after]);
            rest = &rest[after..];
            continue;
        }
        if i < bytes.len() && bytes[i] == b'-' {
            let mut k = i + 1;
            while k < bytes.len() && bytes[k].is_ascii_alphanumeric() {
                k += 1;
            }
            if k > i + 1 {
                i = k;
            }
        }
        out.push_str(&rest[..p]);
        out.push_str("«Agda-package»");
        rest = &rest[i..];
    }
    out.push_str(rest);
    out
}

/// `\(agda2-highlight-load-and-delete-action "…"\)` -> without the argument.
fn replace_highlight_action(s: &str) -> String {
    const OPEN: &str = "(agda2-highlight-load-and-delete-action \"";
    let mut out = String::new();
    let mut rest = s;
    while let Some(p) = rest.find(OPEN) {
        let q = p + OPEN.len();
        let Some(close) = rest[q..].find('"') else {
            break;
        };
        let end = q + close + 1;
        let Some(paren) = rest[end..].find(')') else {
            break;
        };
        out.push_str(&rest[..p]);
        out.push_str("(agda2-highlight-load-and-delete-action)");
        rest = &rest[end + paren + 1..];
    }
    out.push_str(rest);
    out
}

/// `\(agda2-info-action "\*Agda Version\*" "[^"]*"` -> `… "«Agda-version»"`.
fn replace_version_action(s: &str) -> String {
    const OPEN: &str = "(agda2-info-action \"*Agda Version*\" \"";
    let mut out = String::new();
    let mut rest = s;
    while let Some(p) = rest.find(OPEN) {
        let q = p + OPEN.len();
        let Some(close) = rest[q..].find('"') else {
            break;
        };
        out.push_str(&rest[..p]);
        out.push_str("(agda2-info-action \"*Agda Version*\" \"«Agda-version»\"");
        rest = &rest[q + close + 1..];
    }
    out.push_str(rest);
    out
}

/// `Mi?ka?n-[.0-9]+(-[[:alnum:]]+)?` -> `«Mikan-package»`.
fn replace_mikan_package(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut out = String::new();
    let mut i = 0;
    while i < chars.len() {
        let mut j = i;
        let ok = (|| {
            if chars.get(j) != Some(&'M') {
                return false;
            }
            j += 1;
            if chars.get(j) == Some(&'i') {
                j += 1;
            }
            if chars.get(j) != Some(&'k') {
                return false;
            }
            j += 1;
            if chars.get(j) == Some(&'a') {
                j += 1;
            }
            if chars.get(j) != Some(&'n') {
                return false;
            }
            j += 1;
            if chars.get(j) != Some(&'-') {
                return false;
            }
            j += 1;
            let ds = j;
            while j < chars.len() && (chars[j].is_ascii_digit() || chars[j] == '.') {
                j += 1;
            }
            if j == ds {
                return false;
            }
            if chars.get(j) == Some(&'-') {
                let hs = j + 1;
                let mut k = hs;
                while k < chars.len() && chars[k].is_ascii_alphanumeric() {
                    k += 1;
                }
                if k > hs {
                    j = k;
                }
            }
            true
        })();
        if ok {
            out.push_str("«Mikan-package»");
            i = j;
        } else {
            out.push(chars[i]);
            i += 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn agda_cfg() -> CleanConfig {
        CleanConfig {
            dialect: Dialect::Agda,
            agda_bin_name: "agda".to_owned(),
            pwd: "/home/me/agda".to_owned(),
            package: None,
        }
    }

    #[test]
    fn strips_absolute_test_fail_paths() {
        // Shape taken from a real error message before cleaning.
        let input = "/home/me/agda/test/Fail/Issue1146.agda:8,10-11: error: [UnequalTerms]";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(out, "Issue1146.agda:8,10-11: error: [UnequalTerms]");
    }


    #[test]
    fn strips_every_occurrence_across_lines() {
        let input = "/home/me/agda/test/Fail/A.agda:30.13-18: warning: -W[no]X\nbadRw x\n\n/home/me/agda/test/Fail/A.agda:33.9-13: error: [UnequalTerms]\n";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(
            out,
            "A.agda:30.13-18: warning: -W[no]X\nbadRw x\n\nA.agda:33.9-13: error: [UnequalTerms]\n"
        );
    }

    #[test]
    fn strips_only_up_to_a_space_or_paren() {
        let input = "checked (/home/me/agda/test/Succeed/A.agda) and /x/test/Succeed/B.agda";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(out, "checked (A.agda) and B.agda");
    }

    #[test]
    fn leftmost_longest_takes_the_last_core_in_a_run() {
        // `[^ (]*test.Fail.` must consume the whole path, not stop at the first
        // `test/Fail/`.
        let input = "/a/test/Fail/b/test/Fail/C.agda";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(out, "C.agda");
    }

    #[test]
    fn wildcard_matches_any_separator() {
        let input = r"C:\work\test\Fail\Foo.agda";
        let out = clean_output(input, &agda_cfg());
        // Backslashes become slashes only *after* rules 2-6, so the Windows path
        // is stripped by the wildcard, exactly as upstream.
        assert_eq!(out, "Foo.agda");
    }

    #[test]
    fn hs_line_col() {
        let input = "called at src/full/Agda/ImpossibleTest.hs:14:20 in Agda-2.9.0:Agda.ImpossibleTest";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(
            out,
            "called at src/full/Agda/ImpossibleTest.hs:«line»:«col» in «Agda-package»:Agda.ImpossibleTest"
        );
    }

    #[test]
    fn agda_package_variants() {
        assert_eq!(replace_agda_package("Agda-2.9.0"), "«Agda-package»");
        assert_eq!(replace_agda_package("Agd-2.6.2"), "«Agda-package»");
        assert_eq!(
            replace_agda_package("Agda-2.6.2-5ceeWeguf1QFMaHLput4zw."),
            "«Agda-package»."
        );
        assert_eq!(replace_agda_package("Agda.Syntax"), "Agda.Syntax");
    }

    #[test]
    fn lib_prim_becomes_include_path() {
        let input = "/nix/store/xyz/lib/prim/Agda/Primitive.agda:1,1-10: error";
        let out = clean_output(input, &agda_cfg());
        assert_eq!(
            out,
            "agda-default-include-path/Agda/Primitive.agda:1,1-10: error"
        );
    }

    #[test]
    fn pwd_test_becomes_dotdot() {
        let cfg = agda_cfg();
        let out = clean_output("see /home/me/agda/test/x", &cfg);
        assert_eq!(out, "see ../x");
    }

    #[test]
    fn malonzo_path() {
        let out = clean_output("at /tmp/build/MAlonzo/Code/Foo.hs", &agda_cfg());
        assert_eq!(out, "at «path»/MAlonzo/Code/Foo.hs");
    }

    #[test]
    fn node_rules() {
        assert_eq!(
            replace_node_internals("    at foo (node:internal/modules/run:23)"),
            "    at «NodeJS internals»"
        );
        assert_eq!(
            replace_node_version("Node.js v18.17.1"),
            "Node.js «NodeJS version»"
        );
    }

    #[test]
    fn quotes_are_normalised() {
        assert_eq!(clean_output("‘x’ and `y‛", &agda_cfg()), "'x' and 'y'");
    }

    #[test]
    fn binary_name_is_rewritten() {
        let mut cfg = agda_cfg();
        cfg.agda_bin_name = "agda-quicker".to_owned();
        assert_eq!(clean_output("agda-quicker: error", &cfg), "agda: error");
    }

    #[test]
    fn mikan_rule_order_puts_binary_name_after_pwd() {
        let cfg = CleanConfig {
            dialect: Dialect::Mikan,
            agda_bin_name: "mikan".to_owned(),
            pwd: "/home/me/mikan".to_owned(),
            package: None,
        };
        assert_eq!(clean_output("/home/me/mikan/test/x", &cfg), "../x");
    }

    #[test]
    fn word_diff_ignores_all_whitespace() {
        assert!(words_equal("a  b\n c", "a\nb c\n\n"));
        assert!(!words_equal("a b", "a  c"));
        assert!(!words_equal("a b", "a b c"));
    }

    #[test]
    fn program_result_format() {
        let got = print_program_result(ExitCodeRepr::Failure(120), "one\ntwo", "");
        assert_eq!(got, "ret > ExitFailure 120\nout > one\nout > two\n");
        let got = print_program_result(ExitCodeRepr::Success, "", "boom");
        assert_eq!(got, "ret > ExitSuccess\nerr > boom\n");
        // An empty line keeps no trailing whitespace.
        let got = print_program_result(ExitCodeRepr::Failure(1), "a\n\nb", "");
        assert_eq!(got, "ret > ExitFailure 1\nout > a\nout >\nout > b\n");
    }

    #[test]
    fn interaction_collapses_escaped_newlines() {
        assert_eq!(collapse_backslash_n_and_spaces(r"a\n  \nb"), "a b");
        assert_eq!(collapse_backslash_n_and_spaces("a  b"), "a b");
    }

    #[test]
    fn interaction_strips_prompt_and_trailing_line_number() {
        let cfg = agda_cfg();
        let out = clean_interaction("Agda2> (agda2-status-action \"\")", &cfg, "");
        assert_eq!(out, "(agda2-status-action \"\")");
        assert_eq!(strip_trailing_line_number("Foo.agda:12:"), "Foo.agda");
    }

    #[test]
    fn interaction_drops_linking_lines() {
        let cfg = agda_cfg();
        assert_eq!(clean_interaction("a\nLinking Foo\nb", &cfg, ""), "a\nb");
    }

    #[test]
    fn interaction_version_suffix() {
        let line =
            "(agda2-info-action \"*Agda Version*\" \"Agda version 2.9.0-abc123-dirty\" nil)";
        assert_eq!(
            strip_agda_version_suffix(line),
            "(agda2-info-action \"*Agda Version*\" \"Agda version 2.9.0\" nil)"
        );
    }

    #[test]
    fn mikan_interaction_rules() {
        let cfg = CleanConfig {
            dialect: Dialect::Mikan,
            agda_bin_name: "mikan".to_owned(),
            pwd: "/w".to_owned(),
            package: None,
        };
        let input = "(agda2-highlight-load-and-delete-action \"/tmp/x\") Mikan-2.9.0-abc";
        assert_eq!(
            clean_interaction(input, &cfg, ""),
            "(agda2-highlight-load-and-delete-action) «Mikan-package»"
        );
    }
}

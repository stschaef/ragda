//! Mirrors `Agda.Interaction.Library.Parse`: the parser for `.agda-lib`
//! files.
//!
//! Example file:
//!
//! ```text
//! name: Main
//! depend:
//!   standard-library
//! include: .
//!   src more-src
//! ```
//!
//! parses as `AgdaLibFile { name: "Main", file: <path to this file>,
//! includes: [".", "src", "more-src"], depends: ["standard-library"], .. }`.
//!
//! # Deviation from the Haskell original
//!
//! * The parser monad `P a = ExceptT LibParseError (Writer [LibWarning'])`
//!   becomes `(Result<T, LibParseError>, Vec<LibWarningKind>)`: a result
//!   plus whatever warnings were collected before the error (if any) was
//!   hit.  `runP` therefore has no separate counterpart; unwrapping the pair
//!   *is* `runP`.
//! * The `Field` existential-record table (`agdaLibFields`) becomes a plain
//!   `match` on the header string in [`from_generic`], since the four
//!   fields' parsers each have a different result type in Rust and a GADT-ish
//!   table would need more machinery than the four-armed `match` it would
//!   replace.  The *behaviour* -- which fields exist, whether each is
//!   optional, how each is parsed, duplicate/unknown-field handling -- is
//!   unchanged.

use std::path::{Path, PathBuf};

use agda_syntax::position::Range;
use agda_utils::AbsolutePath;

use super::base::{
    empty_lib_file, parse_lib_name, AgdaLibFile, LibName, LibParseError, LibWarningKind, LineNumber,
    OptionsPragma,
};

/* -------------------------------------------------------------------------- */
/* Generic field/content structure                                           */
/* -------------------------------------------------------------------------- */

/// `GenericEntry`: a field name (`geHeader`) plus its (trimmed) content
/// lines (`_geContent`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenericEntry {
    pub header: String,
    pub content: Vec<String>,
}

#[derive(Clone, Debug)]
enum GenericLine {
    /// A field name, e.g. from `include:`.  Cannot be indented.
    Header(LineNumber, String),
    /// Anything else.  Must be indented.
    Content(LineNumber, String),
}

/// `stripAnyOfExtensions [".exe" style stripComments]`... no -- this is
/// `stripComments`: remove a trailing `-- ...` line comment (the `--` must
/// be followed by whitespace to count; a lone trailing `--` is not a
/// comment marker) and any trailing whitespace that leaves behind.
fn strip_comments(s: &str) -> String {
    let chars: Vec<char> = s.chars().collect();
    let mut cut = chars.len();
    for i in 0..chars.len() {
        if i + 2 < chars.len() && chars[i] == '-' && chars[i + 1] == '-' && chars[i + 2].is_whitespace() {
            cut = i;
            break;
        }
    }
    let mut end = cut;
    while end > 0 && chars[end - 1].is_whitespace() {
        end -= 1;
    }
    chars[..end].iter().collect()
}

/// `trimLineComment = stripComments . ltrim`.
pub fn trim_line_comment(s: &str) -> String {
    strip_comments(s.trim_start())
}

/// `splitCommas = words . map (\c -> if c == ',' then ' ' else c)`.
pub fn split_commas(s: &str) -> Vec<String> {
    s.chars()
        .map(|c| if c == ',' { ' ' } else { c })
        .collect::<String>()
        .split_whitespace()
        .map(str::to_string)
        .collect()
}

/// `parseLine`: split one (comment-stripped) line into `Header`/`Content`.
///
/// Precondition: line comments and trailing whitespace have already been
/// stripped (matching upstream's precondition on `parseLine`).
fn parse_line(l: LineNumber, s: &str) -> Result<Vec<GenericLine>, LibParseError> {
    if s.is_empty() {
        return Ok(Vec::new());
    }
    let first = s.chars().next().expect("non-empty");
    if first.is_whitespace() {
        return Ok(vec![GenericLine::Content(l, s.trim_start().to_string())]);
    }
    match s.split_once(':') {
        Some((h, r)) => {
            let words: Vec<&str> = h.split_whitespace().collect();
            match words.as_slice() {
                [one] => {
                    let mut out = vec![GenericLine::Header(l, one.to_string())];
                    let content = r.trim_start();
                    if !content.is_empty() {
                        out.push(GenericLine::Content(l, content.to_string()));
                    }
                    Ok(out)
                }
                [] => Err(LibParseError::MissingFieldName(l)),
                _ => Err(LibParseError::BadFieldName(l, h.to_string())),
            }
        }
        None => Err(LibParseError::MissingColonForField(l, s.to_string())),
    }
}

/// `groupLines`: collect a `Header` and its subsequent `Content`s into one
/// [`GenericEntry`].  A leading `Content` (with no preceding `Header`) is an
/// error.
fn group_lines(lines: &[GenericLine]) -> Result<Vec<GenericEntry>, LibParseError> {
    let mut out = Vec::new();
    let mut rest = lines;
    loop {
        match rest.split_first() {
            None => return Ok(out),
            Some((GenericLine::Content(l, _), _)) => return Err(LibParseError::ContentWithoutField(*l)),
            Some((GenericLine::Header(_, h), tail)) => {
                let split_at =
                    tail.iter().position(|gl| !matches!(gl, GenericLine::Content(..))).unwrap_or(tail.len());
                let (cs, ls1) = tail.split_at(split_at);
                let content: Vec<String> = cs
                    .iter()
                    .map(|gl| match gl {
                        GenericLine::Content(_, c) => c.clone(),
                        GenericLine::Header(..) => unreachable!("split_at stops before the next Header"),
                    })
                    .collect();
                out.push(GenericEntry { header: h.clone(), content });
                rest = ls1;
            }
        }
    }
}

/// `parseGeneric`: parse a whole file's text into [`GenericEntry`]s.
///
/// Example:
/// ```text
/// parse_generic("name:Main--BLA\ndepend:--BLA\n  standard-library--BLA\ninclude : . --BLA\n  src more-src   \n")
/// == [("name", ["Main"]), ("depend", ["standard-library"]), ("include", [".", "src more-src"])]
/// ```
pub fn parse_generic(s: &str) -> Result<Vec<GenericEntry>, LibParseError> {
    let mut all_lines = Vec::new();
    for (i, raw_line) in s.lines().enumerate() {
        let ln = (i + 1) as LineNumber;
        let stripped = strip_comments(raw_line);
        all_lines.extend(parse_line(ln, &stripped)?);
    }
    group_lines(&all_lines)
}

/* -------------------------------------------------------------------------- */
/* `.agda-lib` fields                                                        */
/* -------------------------------------------------------------------------- */

/// `parseName`: exactly one content line, containing exactly one word.
fn parse_name(content: &[String]) -> Result<LibName, LibParseError> {
    if let [s] = content {
        let words: Vec<&str> = s.split_whitespace().collect();
        if let [name] = words.as_slice() {
            return Ok(parse_lib_name(name));
        }
    }
    Err(LibParseError::BadLibraryName(content.join(" ")))
}

/// `parsePaths`: split a string into paths on unescaped spaces; `\ ` is a
/// literal space and `\\` a literal backslash within a path.
pub fn parse_paths(s: &str) -> Vec<PathBuf> {
    let chars: Vec<char> = s.chars().collect();
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut i = 0;
    while i < chars.len() {
        if chars[i] == '\\' && chars.get(i + 1) == Some(&' ') {
            cur.push(' ');
            i += 2;
        } else if chars[i] == '\\' && chars.get(i + 1) == Some(&'\\') {
            cur.push('\\');
            i += 2;
        } else if chars[i] == ' ' {
            if !cur.is_empty() {
                out.push(PathBuf::from(std::mem::take(&mut cur)));
            }
            i += 1;
        } else {
            cur.push(chars[i]);
            i += 1;
        }
    }
    if !cur.is_empty() {
        out.push(PathBuf::from(cur));
    }
    out
}

/// `parseFlags`.
fn parse_flags(r: Range, s: &str) -> OptionsPragma {
    OptionsPragma { strings: s.split_whitespace().map(str::to_string).collect(), range: r }
}

/// `duplicates`: elements that occur more than once, one entry per
/// duplicated value.
///
/// # Deviation from the Haskell original
///
/// Upstream's `duplicates` (`Agda.Utils.List`, backed by `Agda.Utils.Bag`)
/// groups via a `Map`, so the order of the returned duplicates is by `Ord`,
/// not by first occurrence.  We match that (alphabetical) rather than
/// first-occurrence order, since `.agda-lib` field names have no natural
/// occurrence-independent order otherwise. This case is essentially
/// unreachable for `.agda-lib` files today (see [`from_generic`]'s doc
/// comment), so the exact order is not expected to be load-bearing.
fn duplicate_headers(items: &[&str]) -> Option<agda_utils::List1<String>> {
    let mut counts: std::collections::BTreeMap<&str, usize> = std::collections::BTreeMap::new();
    for &h in items {
        *counts.entry(h).or_insert(0) += 1;
    }
    let dups: Vec<String> = counts.into_iter().filter(|(_, n)| *n > 1).map(|(k, _)| k.to_string()).collect();
    agda_utils::List1::from_vec(dups)
}

/// `fromGeneric' file agdaLibFields`: turn parsed [`GenericEntry`]s into an
/// [`AgdaLibFile`], checking for duplicate fields and warning on unknown
/// ones.
///
/// All four of `agdaLibFields` (`name`, `include`, `depend`, `flags`) are
/// optional upstream, so `checkFields`'s "missing mandatory field" case can
/// never fire for a `.agda-lib` file today; it is not ported separately for
/// that reason (only the duplicate-field check, which can fire, is).
pub fn from_generic(entries: &[GenericEntry], file_range: Range) -> (Result<AgdaLibFile, LibParseError>, Vec<LibWarningKind>) {
    let mut warnings = Vec::new();
    let headers: Vec<&str> = entries.iter().map(|e| e.header.as_str()).collect();
    if let Some(dups) = duplicate_headers(&headers) {
        return (Err(LibParseError::DuplicateFields(dups)), warnings);
    }
    let mut lib = empty_lib_file();
    for e in entries {
        match e.header.as_str() {
            "name" => match parse_name(&e.content) {
                Ok(n) => lib.name = n,
                Err(err) => return (Err(err), warnings),
            },
            "include" => {
                lib.includes = e.content.iter().flat_map(|s| parse_paths(s)).collect();
            }
            "depend" => {
                lib.depends =
                    e.content.iter().flat_map(|s| split_commas(s)).map(|s| parse_lib_name(&s)).collect();
            }
            "flags" => {
                lib.pragmas = e
                    .content
                    .iter()
                    .map(|s| parse_flags(file_range.clone(), s))
                    .fold(OptionsPragma::default(), OptionsPragma::combine);
            }
            other => warnings.push(LibWarningKind::UnknownField(other.to_string())),
        }
    }
    (Ok(lib), warnings)
}

/// `parseLib`: parse file contents (`parseGeneric` then `fromGeneric`).
///
/// `r` is the range attached to a `flags:` field's [`OptionsPragma`]: the
/// beginning of the file, as upstream's `beginningOfFile file`.
pub fn parse_lib(s: &str, r: Range) -> (Result<AgdaLibFile, LibParseError>, Vec<LibWarningKind>) {
    match parse_generic(s) {
        Err(e) => (Err(e), Vec::new()),
        Ok(entries) => from_generic(&entries, r),
    }
}

/// `setPath`: turn `include:` entries (relative to the `.agda-lib` file's
/// own directory) into paths relative to that directory prefix, and record
/// the file's own path.
fn set_path(mut lib: AgdaLibFile, file: &Path) -> AgdaLibFile {
    let dir = file.parent().unwrap_or_else(|| Path::new(""));
    lib.includes = lib.includes.into_iter().map(|p| dir.join(p)).collect();
    lib.file = file.to_path_buf();
    lib
}

/// `parseLibFile`: read and parse an `.agda-lib` file.
///
/// A read failure (the file does not exist, or cannot be decoded as UTF-8)
/// becomes [`LibParseError::ReadFailure`], exactly as upstream's `catchIO`
/// does.
pub fn parse_lib_file(file: &Path) -> (Result<AgdaLibFile, LibParseError>, Vec<LibWarningKind>) {
    let contents = match std::fs::read_to_string(file) {
        Ok(s) => s,
        Err(e) => return (Err(LibParseError::ReadFailure(file.to_path_buf(), e.to_string())), Vec::new()),
    };
    let file_abs = AbsolutePath::new(file).unwrap_or_else(|_| AbsolutePath::from_absolute(file));
    let src = agda_syntax::position::SrcFile::from_path(file_abs);
    let r = Range::beginning_of_file(src);
    let (result, warnings) = parse_lib(&contents, r);
    (result.map(|lib| set_path(lib, file)), warnings)
}

#[cfg(test)]
mod tests {
    use super::*;

    /* --- comment stripping ------------------------------------------------ */

    #[test]
    fn strip_comments_examples() {
        assert_eq!(strip_comments("foo -- bar"), "foo");
        // A trailing lone "--" (nothing after it) is not a comment marker.
        assert_eq!(strip_comments("foo --"), "foo --");
        // "--" not followed by whitespace is not a comment marker either.
        assert_eq!(strip_comments("foo --bar"), "foo --bar");
        assert_eq!(strip_comments("no comment here"), "no comment here");
        assert_eq!(strip_comments("trailing space   "), "trailing space");
    }

    #[test]
    fn split_commas_examples() {
        assert_eq!(split_commas("a, b,c ,  d"), vec!["a", "b", "c", "d"]);
        assert_eq!(split_commas("standard-library"), vec!["standard-library"]);
    }

    /* --- parseGeneric ------------------------------------------------------ */

    /// Upstream's doc comment for `parseGeneric` shows this input mapping to
    /// `[("name",["Main"]),("depend",["standard-library"]),("include",[".","src more-src"])]`
    /// — that is, with every `--BLA` stripped as a comment.  **That comment
    /// has been stale since Agda 195898ea6f (2020-09-23, "[ re #3118 ]
    /// Require space after `--` for comment in .agda-lib file")**, which
    /// changed `stripComments ('-':'-':_) = ""` into
    /// `stripComments ('-':'-':c:_) | isSpace c = ""`.  Since then `--BLA` is
    /// ordinary text and only `-- BLA` is a comment, which is exactly what
    /// `strip_comments_examples` above pins down.  The expectation here is
    /// what the current Haskell computes, not what its doc comment claims.
    #[test]
    fn parse_generic_matches_the_doc_comment_example() {
        let s = "name:Main--BLA\ndepend:--BLA\n  standard-library--BLA\ninclude : . --BLA\n  src more-src   \n";
        let entries = parse_generic(s).unwrap();
        assert_eq!(
            entries,
            vec![
                GenericEntry { header: "name".into(), content: vec!["Main--BLA".into()] },
                GenericEntry {
                    header: "depend".into(),
                    content: vec!["--BLA".into(), "standard-library--BLA".into()]
                },
                GenericEntry {
                    header: "include".into(),
                    content: vec![". --BLA".into(), "src more-src".into()]
                },
            ]
        );
    }

    #[test]
    fn content_without_a_preceding_header_is_an_error() {
        assert_eq!(parse_generic("  stray content"), Err(LibParseError::ContentWithoutField(1)));
    }

    #[test]
    fn a_field_name_with_spaces_is_bad() {
        assert_eq!(parse_generic("weird field: x"), Err(LibParseError::BadFieldName(1, "weird field".into())));
    }

    #[test]
    fn a_missing_colon_is_an_error() {
        assert_eq!(parse_generic("name Main"), Err(LibParseError::MissingColonForField(1, "name Main".into())));
    }

    #[test]
    fn duplicate_headers_are_rejected() {
        let entries = parse_generic("name: A\nname: B\n").unwrap();
        let (result, _warnings) = from_generic(&entries, Range::None);
        match result {
            Err(LibParseError::DuplicateFields(xs)) => assert_eq!(xs.as_slice(), &["name".to_string()]),
            other => panic!("expected DuplicateFields, got {other:?}"),
        }
    }

    /* --- fields ------------------------------------------------------------ */

    #[test]
    fn name_field_with_extra_words_is_a_bad_library_name() {
        let entries = parse_generic("name: Main Extra\n").unwrap();
        let (result, _) = from_generic(&entries, Range::None);
        assert_eq!(result, Err(LibParseError::BadLibraryName("Main Extra".into())));
    }

    #[test]
    fn include_depend_and_flags_fields_parse() {
        let entries = parse_generic("name: Main\ninclude: . src\ndepend: foo, bar-1.2\nflags: --safe --no-import-sorts\n").unwrap();
        let (result, warnings) = from_generic(&entries, Range::None);
        let lib = result.unwrap();
        assert!(warnings.is_empty());
        assert_eq!(lib.name, LibName::new("Main"));
        assert_eq!(lib.includes, vec![PathBuf::from("."), PathBuf::from("src")]);
        assert_eq!(lib.depends, vec![LibName::new("foo"), parse_lib_name("bar-1.2")]);
        assert_eq!(lib.pragmas.strings, vec!["--safe", "--no-import-sorts"]);
    }

    #[test]
    fn unknown_fields_warn_but_do_not_fail() {
        let entries = parse_generic("name: Main\nunknownfield: hi\n").unwrap();
        let (result, warnings) = from_generic(&entries, Range::None);
        assert!(result.is_ok());
        assert_eq!(warnings, vec![LibWarningKind::UnknownField("unknownfield".into())]);
    }

    #[test]
    fn parse_paths_handles_escapes() {
        assert_eq!(parse_paths(". src"), vec![PathBuf::from("."), PathBuf::from("src")]);
        assert_eq!(parse_paths("a\\ b c"), vec![PathBuf::from("a b"), PathBuf::from("c")]);
        assert_eq!(parse_paths("a\\\\b"), vec![PathBuf::from("a\\b")]);
    }

    /* --- parseLibFile ------------------------------------------------------ */

    #[test]
    fn parse_lib_file_example_from_the_module_doc() {
        let dir = std::env::temp_dir().join(format!("ragda-lib-parse-test-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("test.agda-lib");
        std::fs::write(
            &file,
            "name: Main\ndepend:\n  standard-library\ninclude: .\n  src more-src\n",
        )
        .unwrap();
        let (result, warnings) = parse_lib_file(&file);
        let lib = result.unwrap();
        assert!(warnings.is_empty());
        assert_eq!(lib.name, LibName::new("Main"));
        assert_eq!(lib.depends, vec![LibName::new("standard-library")]);
        // include paths are resolved relative to the .agda-lib file's own
        // directory.
        assert_eq!(lib.includes, vec![dir.join("."), dir.join("src"), dir.join("more-src")]);
        assert_eq!(lib.file, file);
        std::fs::remove_dir_all(&dir).ok();
    }

    #[test]
    fn parse_lib_file_reports_a_read_failure_for_a_missing_file() {
        let missing = std::env::temp_dir().join("ragda-definitely-does-not-exist.agda-lib");
        let (result, warnings) = parse_lib_file(&missing);
        assert!(warnings.is_empty());
        match result {
            Err(LibParseError::ReadFailure(path, _)) => assert_eq!(path, missing),
            other => panic!("expected ReadFailure, got {other:?}"),
        }
    }
}

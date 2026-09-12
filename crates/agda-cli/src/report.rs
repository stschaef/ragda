//! Rendering diagnostics the way Agda renders them.
//!
//! This is the printing half of `Agda.Main`'s `runTCMPrettyErrors` together
//! with the `Pretty` instances for `Range'`/`Interval'` in
//! `Agda.Syntax.Common.Pretty`.  Everything here was checked against `agda`
//! 2.9.0 rather than inferred.
//!
//! # The shape of an Agda error
//!
//! ```text
//! /abs/path/File.agda:3.5: error: [ParseError]
//! Lexical error (unprintable character):
//! ```
//!
//! That is: `RANGE: error: [ERRORNAME]`, a newline, then the message body with
//! no indentation of its own.  A range is `LINE.COL` when it is a point,
//! `LINE.COL-COL` when start and end share a line, and `LINE.COL-LINE.COL`
//! otherwise (`prettyInterval`).  A `Range'` with several intervals prints as
//! the interval that spans them, because `Pretty (Range' a)` goes through
//! `rangeToIntervalWithFile`.
//!
//! # Which stream
//!
//! Agda writes diagnostics to **stdout**, not stderr: `agda Broken.agda
//! 2>/dev/null` still prints the error, and `2>&1 1>/dev/null` prints nothing.
//! That is true of type errors, parse errors, "Cannot read file" and option
//! errors alike.  We match it, so that a conformance run can compare our
//! stdout with Agda's directly, and offer `--errors-to-stderr` for harnesses
//! that prefer the streams split.  The one thing that is *never* on stdout is
//! the `unimplemented` marker, which is ours and not Agda's; see
//! [`crate::pipeline`].
//!
//! # Deviation from the Haskell original
//!
//! `agda_syntax::position::Range`'s own `Display` renders `line,col-col`,
//! Agda's pre-2.7 separator, and joins multiple intervals with spaces.  We do
//! not use it: [`SrcRange`] below is the printer's own view, built from a
//! `Range` at the boundary, and renders what 2.9.0 renders.  When
//! `position.rs` is updated the conversion stays and the duplication goes.

use std::fmt;
use std::io::Write;

/* -------------------------------------------------------------------------- */
/* Ranges, as the printer sees them                                           */
/* -------------------------------------------------------------------------- */

/// A line/column position, counting from 1.  `PositionWithoutFile`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LineCol {
    pub line: u32,
    pub col: u32,
}

impl LineCol {
    pub fn new(line: u32, col: u32) -> LineCol {
        LineCol { line, col }
    }
}

impl fmt::Display for LineCol {
    /// `prettyLineColumn`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}", self.line, self.col)
    }
}

/// A file plus the interval that spans a diagnostic's range.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SrcRange {
    /// Absolute path, as Agda always prints it.
    pub file: String,
    pub start: LineCol,
    pub end: LineCol,
}

impl fmt::Display for SrcRange {
    /// `Pretty (Interval' a)` composed with `prettyInterval`.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.file, self.start)?;
        if self.start != self.end {
            if self.start.line == self.end.line {
                write!(f, "-{}", self.end.col)?;
            } else {
                write!(f, "-{}", self.end)?;
            }
        }
        Ok(())
    }
}

/// Convert an `agda_syntax::position::Range` into the printer's view.
///
/// Returns `None` for `NoRange`, matching `Pretty (Range' a)`, which prints
/// nothing at all in that case.
// No caller yet: the lex and parse stages report through `ParseError`'s own
// `Display`, so nothing has needed to render a bare `Range` since.  It stays
// because the back stages will, and because deleting the one place that
// converts a `position::Range` into a printable one would be a step backwards.
#[allow(dead_code)]
#[cfg(any(feature = "lexer", feature = "literate"))]
pub fn src_range(r: &agda_syntax::position::Range) -> Option<SrcRange> {
    let ivs = r.intervals();
    let (first, last) = (ivs.first()?, ivs.last()?);
    let file = r.file().path()?;
    Some(SrcRange {
        file: file.as_str().to_owned(),
        start: LineCol::new(first.start.line, first.start.col),
        end: LineCol::new(last.end.line, last.end.col),
    })
}

/* -------------------------------------------------------------------------- */
/* Diagnostics                                                                */
/* -------------------------------------------------------------------------- */

/// A single Agda-shaped error.
///
/// `error_name` is the bracketed tag Agda prints after `error:`, the
/// constructor name of its `TypeError`/`ParseError` — `ParseError`,
/// `InvalidFileName`, and so on.  Keep the Haskell spelling: the golden files
/// in `test/Fail/*.err` contain it, and the conformance harness will match on
/// it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Diagnostic {
    pub location: Location,
    pub error_name: &'static str,
    pub message: String,
}

/// What Agda prints before `: error:`.
///
/// Three cases, all observed in 2.9.0:
///
/// * a range, `/abs/F.agda:3.5`, the usual case;
/// * a bare file, `/abs/Bad.txt`, used when the error is about the file rather
///   than a place in it (`[InvalidExtensionError]` is reported this way,
///   because it is raised before anything has a position);
/// * nothing at all, when the error carries `NoRange`.
// `NoRange` and `Range` are constructed only under `--features lexer` today;
// both are cases Agda really has, so both stay.
#[allow(dead_code)]
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Location {
    NoRange,
    File(String),
    Range(SrcRange),
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Location::NoRange => Ok(()),
            Location::File(p) => f.write_str(p),
            Location::Range(r) => write!(f, "{r}"),
        }
    }
}

impl Diagnostic {
    pub fn new(
        location: Location,
        error_name: &'static str,
        message: impl Into<String>,
    ) -> Diagnostic {
        Diagnostic {
            location,
            error_name,
            message: message.into(),
        }
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.location {
            // `Pretty (Range' a)` renders the empty document for `NoRange`,
            // and the header collapses to `error: [Name]`.
            Location::NoRange => write!(f, "error: [{}]", self.error_name)?,
            loc => write!(f, "{loc}: error: [{}]", self.error_name)?,
        }
        if !self.message.is_empty() {
            write!(f, "\n{}", self.message)?;
        }
        Ok(())
    }
}

/// `agda`'s reaction to an unreadable input file, which is *not* an
/// `error: [...]` diagnostic but two plain lines:
///
/// ```text
/// Cannot read file /abs/path/NoSuch.agda
/// Error: /abs/path/NoSuch.agda: openBinaryFile: does not exist (No such file or directory)
/// ```
///
/// # Deviation from the Haskell original
///
/// The second line is GHC's `IOException` rendering, which
/// `Agda.Utils.IO.showIOException` passes through `displayException`:
///
/// ```text
/// <filename>: <location>: <IOErrorType> (<strerror>)
/// ```
///
/// `IOErrorType`'s `Show` is a fixed English phrase — `NoSuchThing` prints
/// `does not exist` — and the parenthesised part is the C library's
/// `strerror`.  Rust's `Display for io::Error` prints the same `strerror`
/// followed by ` (os error N)`, and nothing at all in place of the phrase, so
/// the two renderings agree only once the phrase is put back.
/// [`ghc_io_error`] does that for the kinds that have one, and falls back to
/// Rust's own text otherwise — the fallback is still a true description of
/// what went wrong, just not GHC's words for it.
///
/// `test/interaction/FileNotFound`'s golden is the whole of this string, so it
/// is the thing that checks the transcription.
pub fn cannot_read_file(path: &str, err: &std::io::Error) -> String {
    format!(
        "Cannot read file {path}\nError: {path}: openBinaryFile: {}",
        ghc_io_error(err)
    )
}

/// `displayException` of a GHC `IOException`, minus the filename and location
/// that [`cannot_read_file`] supplies.
///
/// Only the kinds Agda's own goldens exercise are transcribed; every other
/// kind keeps Rust's wording, which is never wrong, only different.  Adding a
/// row means finding the `IOErrorType` constructor in `GHC.IO.Exception` and
/// copying its `Show` instance's string.
fn ghc_io_error(err: &std::io::Error) -> String {
    use std::io::ErrorKind::*;
    let phrase = match err.kind() {
        NotFound => "does not exist",
        PermissionDenied => "permission denied",
        AlreadyExists => "already exists",
        _ => return err.to_string(),
    };
    // Rust prints `<strerror> (os error N)`; GHC prints `<phrase> (<strerror>)`.
    let rendered = err.to_string();
    let strerror = match (rendered.rfind(" (os error "), rendered.ends_with(')')) {
        (Some(i), true) => &rendered[..i],
        _ => rendered.as_str(),
    };
    format!("{phrase} ({strerror})")
}

/// `optionError`: what to do for bad options.
///
/// Byte-identical to Agda's, including the fact that the body may itself end
/// in newlines (GetOpt's doing) and so produce blank lines before the last.
pub fn option_error(program_name: &str, body: &str) -> String {
    format!("Error: {body}\nRun '{program_name} --help' for help on command line options.")
}

/* -------------------------------------------------------------------------- */
/* Emitting                                                                   */
/* -------------------------------------------------------------------------- */

/// Where diagnostics go.  See the module documentation for why the default is
/// stdout.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stream {
    Stdout,
    Stderr,
}

impl Stream {
    pub fn for_options(errors_to_stderr: bool) -> Stream {
        if errors_to_stderr {
            Stream::Stderr
        } else {
            Stream::Stdout
        }
    }

    /// Print `text` followed by a newline, flushing.  Write failures are
    /// ignored: a driver that cannot report an error has nothing better to do
    /// than exit with the code it was going to exit with anyway.
    pub fn print_line(self, text: &str) {
        let _ = match self {
            Stream::Stdout => {
                let out = std::io::stdout();
                let mut h = out.lock();
                writeln!(h, "{text}").and_then(|()| h.flush())
            }
            Stream::Stderr => {
                let err = std::io::stderr();
                let mut h = err.lock();
                writeln!(h, "{text}").and_then(|()| h.flush())
            }
        };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Checked against `agda Lex.agda` (2.9.0):
    /// `/abs/Lex.agda:3.5: error: [ParseError]`.
    #[test]
    fn point_range() {
        let d = Diagnostic::new(
            Location::Range(SrcRange {
                file: "/abs/Lex.agda".into(),
                start: LineCol::new(3, 5),
                end: LineCol::new(3, 5),
            }),
            "ParseError",
            "Lexical error (unprintable character):",
        );
        assert_eq!(
            d.to_string(),
            "/abs/Lex.agda:3.5: error: [ParseError]\nLexical error (unprintable character):"
        );
    }

    /// Checked against `test/Fail/AbsentRHSRequiresAbsurdPattern.err`:
    /// `AbsentRHSRequiresAbsurdPattern.agda:11.1-6: error: [...]`.
    #[test]
    fn same_line_range_abbreviates_the_end() {
        let r = SrcRange {
            file: "F.agda".into(),
            start: LineCol::new(11, 1),
            end: LineCol::new(11, 6),
        };
        assert_eq!(r.to_string(), "F.agda:11.1-6");
    }

    /// Checked against `test/Fail/AbsToConDecl.err`:
    /// `AbsToConDecl.agda:3.1-5.14: error: [...]`.
    #[test]
    fn multi_line_range_prints_both_positions() {
        let r = SrcRange {
            file: "F.agda".into(),
            start: LineCol::new(3, 1),
            end: LineCol::new(5, 14),
        };
        assert_eq!(r.to_string(), "F.agda:3.1-5.14");
    }

    #[test]
    fn no_range_still_prints_the_error_tag() {
        let d = Diagnostic::new(Location::NoRange, "GenericError", "boom");
        assert_eq!(d.to_string(), "error: [GenericError]\nboom");
    }

    /// Checked against `agda Bad.txt` (2.9.0): the header carries the file and
    /// no position at all.
    #[test]
    fn file_only_location() {
        let d = Diagnostic::new(
            Location::File("/abs/Bad.txt".into()),
            "InvalidExtensionError",
            "Unsupported extension.",
        );
        assert_eq!(
            d.to_string(),
            "/abs/Bad.txt: error: [InvalidExtensionError]\nUnsupported extension."
        );
    }

    /// Checked against `agda --nonsense` (2.9.0), blank line included.
    #[test]
    fn option_error_layout() {
        assert_eq!(
            option_error("ragda", "Unrecognized option:\n--nonsense\n"),
            "Error: Unrecognized option:\n--nonsense\n\nRun 'ragda --help' for help on command line options."
        );
    }

    /// Checked against `agda NoSuch.agda` (2.9.0), first line.
    #[test]
    fn cannot_read_file_first_line() {
        let e = std::io::Error::new(std::io::ErrorKind::NotFound, "x");
        let s = cannot_read_file("/abs/NoSuch.agda", &e);
        assert_eq!(
            s.lines().next().unwrap(),
            "Cannot read file /abs/NoSuch.agda"
        );
    }

    /// Both lines, against `test/interaction/FileNotFound.out`, which records
    /// the whole transcript:
    ///
    /// ```text
    /// Cannot read file NonExistingFile.agda
    /// Error: NonExistingFile.agda: openBinaryFile: does not exist (No such file or directory)
    /// ```
    ///
    /// The error has to come from the operating system, not from
    /// `Error::new`: only an OS error carries the `strerror` text that GHC
    /// puts in the parentheses.
    #[test]
    fn cannot_read_file_renders_the_ghc_io_exception() {
        let e = std::fs::read_to_string("/nonexistent/ragda/NoSuch.agda").unwrap_err();
        assert_eq!(e.kind(), std::io::ErrorKind::NotFound);
        assert_eq!(
            cannot_read_file("NonExistingFile.agda", &e),
            "Cannot read file NonExistingFile.agda\n\
             Error: NonExistingFile.agda: openBinaryFile: does not exist \
             (No such file or directory)"
        );
    }

    /// A kind with no transcribed phrase keeps Rust's wording rather than
    /// inventing one.
    #[test]
    fn an_untranscribed_io_error_kind_keeps_its_own_words() {
        let e = std::io::Error::new(std::io::ErrorKind::InvalidData, "not utf-8");
        assert!(cannot_read_file("F.agda", &e).ends_with("openBinaryFile: not utf-8"));
    }
}

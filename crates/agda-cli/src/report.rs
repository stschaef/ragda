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
    /// The `when …` trail: *what the checker was doing* when the error was
    /// raised.
    ///
    /// # Exactly one frame, and only a recorded one
    ///
    /// `Agda.TypeChecking.Errors`' `PrettyTCM TCErr` is
    ///
    /// ```haskell
    /// vcat [ hsep [ range, "error:", brackets name ]
    ///      , prettyTCM e                     -- the body
    ///      , prettyTCM (clEnv e ^. eCall) ]  -- this
    /// ```
    ///
    /// and `envCall :: Maybe (Closure Call)` is a **single** `Maybe`, not a
    /// stack: `traceCall` *replaces* it, so what prints is the innermost call
    /// in scope at the raise point and nothing above it.  This field is that
    /// one frame, already rendered, or `None`.
    ///
    /// `None` is the honest answer whenever the frame was not recorded, and
    /// this port records far fewer frames than upstream pushes — see
    /// [`Diagnostic::with_context`] for the rule that keeps a missing frame
    /// from turning into a wrong one.
    pub context: Option<String>,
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
    /// No range because upstream raises the error outside any range at this
    /// site (e.g. an interaction command on a typed-in, range-less
    /// expression).  Prints like `NoRange`, but is a fact about upstream, not
    /// a range this port failed to track, so the body is kept.
    Absent,
    File(String),
    Range(SrcRange),
}

impl fmt::Display for Location {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Location::NoRange | Location::Absent => Ok(()),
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
            context: None,
        }
    }

    /// Attach the `when …` trail.
    ///
    /// # The rule this enforces, and why it is a rule
    ///
    /// The caller passes the frame **it recorded at the raise point**, already
    /// rendered in upstream's words.  It must not pass a frame it reconstructed
    /// afterwards, and it must not walk *up* a call stack looking for a frame
    /// it can render when the innermost one is unrenderable.
    ///
    /// The reason is that this port's `traceCall` coverage is a strict subset
    /// of upstream's.  Measured, on a three-line file:
    ///
    /// ```agda
    /// module T where
    /// data D : Set where
    ///   c : Set -> D
    /// ```
    ///
    /// `agda` 2.9.0 prints `when checking that the type Set of an argument to
    /// the constructor c fits in the sort Set of the datatype.` — its
    /// `CheckConArgFitsIn` frame.  `agda_tc` has no such frame; the innermost
    /// one it records there is `Call::CheckConstructor`.  Printing *that*
    /// would be a true sentence about an **outer** call presented where the
    /// reader expects the inner one, which is how a user is sent to debug the
    /// wrong line.  So the caller renders the innermost recorded frame or
    /// nothing, and `None` prints nothing at all.
    pub fn with_context(mut self, context: Option<String>) -> Diagnostic {
        self.context = context;
        self
    }
}

/// The errors `agda` raises outside any range, so whose header is `error:
/// [Name]` upstream too: the end-of-file `UnsolvedConstraints` report, and
/// the option, library and backend errors raised before or after checking
/// (every range-less header in `test/Fail`'s goldens is one of these).
const RANGELESS_ERRORS: &[&str] = &[
    "UnsolvedConstraints",
    "SafeFlagPragma",
    "LibraryError",
    "CompilationError",
    "GHCBackend.WrongTypeOfMain",
    "BackendDoesNotSupportOnlyScopeChecking",
];

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.location {
            // `Pretty (Range' a)` renders the empty document for `NoRange`,
            // and the header collapses to `error: [Name]`.
            Location::NoRange | Location::Absent => write!(f, "error: [{}]", self.error_name)?,
            loc => write!(f, "{loc}: error: [{}]", self.error_name)?,
        }
        // An error whose range this port did not track would print a header
        // that differs from agda's, whose error carries `envRange`; and the
        // bodies of such errors are the least ported (several were `Debug`
        // dumps).  So, unless upstream itself raises the error outside any
        // range, the diagnostic stays tag-only.
        if matches!(self.location, Location::NoRange) && !RANGELESS_ERRORS.contains(&self.error_name) {
            return Ok(());
        }
        // `vcat` drops empty documents (`$$` with `empty` is the identity), so
        // an error with no body puts the trail straight under the header.
        if !self.message.is_empty() {
            write!(f, "\n{}", self.message)?;
        }
        if let Some(c) = &self.context {
            write!(f, "\n{c}")?;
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

    /// Checked byte for byte against `~/agda/test/Fail/Issue580.err`, which
    /// `agda` 2.9.0 reproduces exactly:
    ///
    /// ```text
    /// Issue580.agda:5.17-24: error: [PrivateRecordField]
    /// Record fields cannot be private
    /// when scope checking the declaration
    ///   A : Set
    /// ```
    #[test]
    fn the_trail_goes_under_the_body() {
        let d = Diagnostic::new(
            Location::Range(SrcRange {
                file: "Issue580.agda".into(),
                start: LineCol::new(5, 17),
                end: LineCol::new(5, 24),
            }),
            "PrivateRecordField",
            "Record fields cannot be private",
        )
        .with_context(Some(
            "when scope checking the declaration\n  A : Set".to_owned(),
        ));
        assert_eq!(
            d.to_string(),
            "Issue580.agda:5.17-24: error: [PrivateRecordField]\n\
             Record fields cannot be private\n\
             when scope checking the declaration\n  A : Set"
        );
    }

    /// `vcat` skips the empty body: a `TypeError` whose printer is not ported
    /// yet still puts its trail directly under the header rather than leaving
    /// a blank line, which is what upstream's `$$` does with `empty`.
    #[test]
    fn an_empty_body_does_not_leave_a_blank_line_before_the_trail() {
        let d = Diagnostic::new(Location::NoRange, "UnsolvedConstraints", "")
            .with_context(Some("when checking the definition of f".to_owned()));
        assert_eq!(
            d.to_string(),
            "error: [UnsolvedConstraints]\nwhen checking the definition of f"
        );
    }

    /// No recorded frame prints no trail — not a guess at one.
    #[test]
    fn no_context_prints_nothing_extra() {
        let d = Diagnostic::new(Location::NoRange, "UnsolvedConstraints", "boom").with_context(None);
        assert_eq!(d.to_string(), "error: [UnsolvedConstraints]\nboom");
    }

    #[test]
    fn no_range_still_prints_the_error_tag() {
        let d = Diagnostic::new(Location::NoRange, "UnsolvedConstraints", "boom");
        assert_eq!(d.to_string(), "error: [UnsolvedConstraints]\nboom");
    }

    /// An error upstream always locates, printed without its range, is
    /// tag-only: its header already differs from agda's.
    #[test]
    fn an_unlocated_error_upstream_locates_is_tag_only() {
        let d = Diagnostic::new(Location::NoRange, "GenericError", "boom")
            .with_context(Some("when checking the definition of f".to_owned()));
        assert_eq!(d.to_string(), "error: [GenericError]");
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

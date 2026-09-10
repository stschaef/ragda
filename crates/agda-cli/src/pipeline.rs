//! The staged front end: read -> literate -> lex -> parse -> scope-check ->
//! typecheck.
//!
//! There is no single Haskell module this corresponds to; it is the spine that
//! `Agda.Main` and `Agda.Interaction.Imports` share, made explicit so that the
//! port can be honest about how far it goes.  Each stage either succeeds,
//! produces a real Agda diagnostic, or reports itself
//! [`Outcome::Unsupported`].  As stages land they replace their own
//! `Unsupported` arm and nothing else moves.
//!
//! # The `Unsupported` contract
//!
//! This is the part the conformance harness depends on, so it is spelled out.
//! When a stage is not implemented, `ragda`:
//!
//! 1. writes exactly one line to **stderr**:
//!
//!    ```text
//!    ragda: unimplemented: <stage>: <detail>
//!    ```
//!
//!    The `ragda` prefix is the literal string, not `argv[0]`, so the marker
//!    survives renaming and symlinking.  `<stage>` is one of the fixed
//!    identifiers in [`Stage::name`] and contains no spaces or colons.
//!    `<detail>` is free-form English on one line.
//! 2. writes **nothing** to stdout on account of it;
//! 3. exits with **86** ([`crate::exit_code::RagdaError::Unimplemented`]).
//!
//! Stderr rather than stdout is a deliberate departure from the surrounding
//! design: Agda puts all its diagnostics on stdout (see [`crate::report`]), so
//! keeping the marker off stdout means a harness can compare our stdout with
//! Agda's byte for byte *and* detect "not ported yet" from the same run.
//!
//! A real error, by contrast, is not `Unsupported`: a lex error in a file we
//! did lex exits 42 with an Agda-shaped diagnostic, exactly as Agda would.
//! The two categories must never be confused, which is why they differ in exit
//! code, in stream, and in wording.

use crate::exit_code::AgdaError;
use crate::options::{Dump, Invocation};
use crate::report::{self, Diagnostic, Location};
use agda_utils::AbsolutePath;

/* -------------------------------------------------------------------------- */
/* Stages                                                                     */
/* -------------------------------------------------------------------------- */

/// The stages of the front end, in order.
///
/// `Interaction` is not part of the file pipeline; it is the editor protocol
/// (`--interaction`, `--interaction-json`), and it gets a stage name so that
/// it too can report itself unimplemented in the one machine-readable format.
// `Read`, `ScopeCheck` and `TypeCheck` have no constructor site yet: the read
// stage currently reports its failures as Agda's plain "Cannot read file", and
// the two back stages are behind the parser.  They stay because the enum is
// the list of stages, not the list of stages that happen to be reachable.
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Stage {
    Read,
    Literate,
    Lex,
    Parse,
    ScopeCheck,
    TypeCheck,
    Interaction,
}

impl Stage {
    /// The identifier used in the `unimplemented` line.  Stable: the harness
    /// buckets by it.  No spaces, no colons.
    pub fn name(self) -> &'static str {
        match self {
            Stage::Read => "read",
            Stage::Literate => "literate",
            Stage::Lex => "lex",
            Stage::Parse => "parse",
            Stage::ScopeCheck => "scope-check",
            Stage::TypeCheck => "typecheck",
            Stage::Interaction => "interaction",
        }
    }

    #[allow(dead_code)] // Used by the tests, and by the harness once it links this.
    /// Every stage, in pipeline order.  `Interaction` is excluded: it is not
    /// part of the file pipeline.
    pub fn pipeline() -> &'static [Stage] {
        &[
            Stage::Read,
            Stage::Literate,
            Stage::Lex,
            Stage::Parse,
            Stage::ScopeCheck,
            Stage::TypeCheck,
        ]
    }
}

/* -------------------------------------------------------------------------- */
/* Outcomes                                                                   */
/* -------------------------------------------------------------------------- */

/// What running the pipeline produced.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Outcome {
    /// Everything asked for was done.  `text` is what should go to stdout, if
    /// anything (a `--dump-...` payload, say); it is already newline-terminated
    /// or empty.
    Ok { stdout: String },
    /// A real error, in Agda's format, with the exit code Agda would use.
    Failed { text: String, error: AgdaError },
    /// A stage that does not exist yet.  See the module documentation.
    Unsupported { stage: Stage, detail: String },
}

impl Outcome {
    fn unsupported(stage: Stage, detail: impl Into<String>) -> Outcome {
        Outcome::Unsupported {
            stage,
            detail: detail.into(),
        }
    }

    fn failed(d: Diagnostic) -> Outcome {
        Outcome::Failed {
            text: d.to_string(),
            error: AgdaError::TCMError,
        }
    }
}

/// The one and only rendering of the `Unsupported` marker.
pub fn unimplemented_line(stage: Stage, detail: &str) -> String {
    format!(
        "{}: unimplemented: {}: {detail}",
        crate::PROGRAM_NAME,
        stage.name()
    )
}

/* -------------------------------------------------------------------------- */
/* Extensions                                                                 */
/* -------------------------------------------------------------------------- */

/// The extensions Agda accepts, in `literateProcessors`' order with `.agda`
/// first, exactly as `agda Bad.txt` lists them.
pub const SUPPORTED_EXTENSIONS: &[&str] = &[
    ".agda",
    ".lagda",
    ".lagda.rst",
    ".lagda.tex",
    ".lagda.md",
    ".lagda.org",
    ".lagda.tree",
    ".lagda.typ",
];

/// The literate extension a file name ends in, if any.  `.agda` is not
/// literate and yields `None`; an unsupported name yields `Err`.
///
/// The longest match wins, so `X.lagda.md` is Markdown and not plain LaTeX
/// literate Agda.
fn classify(file_name: &str) -> Result<Option<&'static str>, ()> {
    if file_name.ends_with(".agda") && !file_name.ends_with(".lagda") {
        return Ok(None);
    }
    let mut best: Option<&'static str> = None;
    for ext in SUPPORTED_EXTENSIONS {
        if *ext != ".agda"
            && file_name.ends_with(ext)
            && best.is_none_or(|b| ext.len() > b.len())
        {
            best = Some(ext);
        }
    }
    match best {
        Some(e) => Ok(Some(e)),
        None => Err(()),
    }
}

/// The body of `[InvalidExtensionError]`, wrapped exactly as `agda` 2.9.0
/// wraps it.
fn unsupported_extension_message() -> String {
    "Unsupported extension.\n\
     Supported extensions are: .agda, .lagda, .lagda.rst, .lagda.tex,\n\
     \x20                         .lagda.md, .lagda.org, .lagda.tree, .lagda.typ"
        .to_owned()
}

/* -------------------------------------------------------------------------- */
/* Running                                                                    */
/* -------------------------------------------------------------------------- */

/// Run the pipeline on the invocation's input file.
///
/// The caller has already established that there is one.
pub fn run(inv: &Invocation) -> Outcome {
    let path = inv
        .agda
        .input_file
        .as_ref()
        .expect("pipeline::run called without an input file");

    // ---- read -------------------------------------------------------------
    //
    // `Agda.Main` does `mapM absolute (optInputFile opts)` before anything
    // else, and every diagnostic afterwards names the absolute path.
    let abs = match AbsolutePath::new(path) {
        Ok(a) => a,
        Err(e) => {
            return Outcome::Failed {
                text: report::cannot_read_file(&path.display().to_string(), &e),
                error: AgdaError::TCMError,
            }
        }
    };
    let file = abs.as_str();

    let literate_ext = match classify(file) {
        Ok(l) => l,
        Err(()) => {
            return Outcome::failed(Diagnostic::new(
                Location::File(file.to_owned()),
                "InvalidExtensionError",
                unsupported_extension_message(),
            ))
        }
    };

    let contents = match std::fs::read(abs.as_path()) {
        Ok(bytes) => match String::from_utf8(bytes) {
            Ok(s) => s,
            Err(e) => {
                return Outcome::Failed {
                    text: report::cannot_read_file(
                        file,
                        &std::io::Error::new(std::io::ErrorKind::InvalidData, e),
                    ),
                    error: AgdaError::TCMError,
                }
            }
        },
        Err(e) => {
            return Outcome::Failed {
                text: report::cannot_read_file(file, &e),
                error: AgdaError::TCMError,
            }
        }
    };

    // ---- literate ---------------------------------------------------------
    //
    // For a plain `.agda` file this stage is the identity: Agda runs no
    // processor at all, since `literateProcessors` only matches `.lagda*`.
    // For a literate file it needs `agda_syntax::parser::literate`.
    let code: String = match literate_ext {
        None => contents.clone(),
        Some(ext) => match literate_code(&contents, ext) {
            Ok(code) => code,
            Err(detail) => return Outcome::unsupported(Stage::Literate, detail),
        },
    };

    if inv.ragda.dump == Some(Dump::Literate) {
        return match literate_ext {
            None => Outcome::Ok {
                stdout: crate::dump::render(
                    Dump::Literate.flag(),
                    file,
                    &crate::dump::whole_file_as_code_layer(&contents),
                ),
            },
            Some(_) => Outcome::unsupported(
                Stage::Literate,
                LITERATE_MISSING,
            ),
        };
    }

    // ---- lex --------------------------------------------------------------
    let tokens = match lex(&code, abs) {
        Ok(t) => t,
        Err(Lexed::Diagnostic(d)) => return Outcome::failed(d),
        Err(Lexed::Missing) => return Outcome::unsupported(Stage::Lex, LEXER_MISSING),
    };

    if inv.ragda.dump == Some(Dump::Tokens) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Tokens.flag(), file, &tokens),
        };
    }

    // ---- parse ------------------------------------------------------------
    if inv.ragda.dump == Some(Dump::Cst) {
        return Outcome::unsupported(Stage::Parse, PARSER_MISSING);
    }
    let _ = &tokens;
    Outcome::unsupported(Stage::Parse, PARSER_MISSING)

    // ---- scope-check, typecheck -------------------------------------------
    //
    // Unreachable until the parser lands.  When it does, `--dump-ast` reports
    // `Stage::ScopeCheck` (abstract syntax is what scope checking produces)
    // and the tail of the pipeline reports `Stage::TypeCheck`.
}

const LITERATE_MISSING: &str =
    "literate Agda preprocessing is not ported yet (agda_syntax::parser::literate; \
     build with --features literate once it lands)";
const LEXER_MISSING: &str =
    "the lexer is not ported yet (agda_syntax::parser::lexer; build with --features lexer \
     once it lands)";
const PARSER_MISSING: &str = "the parser is not ported yet (agda_syntax::parser)";

/// Why lexing did not produce tokens.
#[allow(dead_code)] // `Diagnostic` is constructed only under `--features lexer`.
enum Lexed {
    /// A real lex error, to be reported as Agda reports it.
    Diagnostic(Diagnostic),
    /// The lexer itself is not here yet.
    Missing,
}

/// Extract the Agda code from a literate file.
///
/// # Stub
///
/// Real when built with `--features literate`; otherwise reports that the
/// module is missing.  Nothing else in this file knows the difference.
#[cfg(feature = "literate")]
fn literate_code(contents: &str, _ext: &str) -> Result<String, &'static str> {
    // `illiterate`: concatenate the `Code` layers.
    Ok(agda_syntax::parser::literate::illiterate(contents))
}

#[cfg(not(feature = "literate"))]
fn literate_code(_contents: &str, _ext: &str) -> Result<String, &'static str> {
    Err(LITERATE_MISSING)
}

/// Tokenise, producing dump lines.
///
/// # Stub
///
/// Real when built with `--features lexer`; otherwise reports [`Lexed::Missing`].
#[cfg(feature = "lexer")]
fn lex(code: &str, file: AbsolutePath) -> Result<Vec<crate::dump::Line>, Lexed> {
    match agda_syntax::parser::lexer::lex_file(file, code) {
        Ok(tokens) => Ok(tokens
            .iter()
            .enumerate()
            .map(|(i, t)| crate::dump::token_line(i, t))
            .collect()),
        Err(e) => Err(Lexed::Diagnostic(Diagnostic::new(
            report::src_range(&e.range).map_or(Location::NoRange, Location::Range),
            "ParseError",
            e.message,
        ))),
    }
}

#[cfg(not(feature = "lexer"))]
fn lex(_code: &str, _file: AbsolutePath) -> Result<Vec<crate::dump::Line>, Lexed> {
    Err(Lexed::Missing)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage_names_are_harness_safe() {
        for s in Stage::pipeline().iter().copied().chain([Stage::Interaction]) {
            let n = s.name();
            assert!(!n.is_empty());
            assert!(!n.contains(' ') && !n.contains(':'));
        }
    }

    #[test]
    fn the_marker_has_the_documented_shape() {
        let l = unimplemented_line(Stage::Lex, "no lexer");
        assert_eq!(l, "ragda: unimplemented: lex: no lexer");
        assert_eq!(l.lines().count(), 1);
        // Three colons: the prefix, the word, the stage.
        assert_eq!(l.matches(": ").count(), 3);
    }

    #[test]
    fn extensions_classify_by_longest_match() {
        assert_eq!(classify("X.agda"), Ok(None));
        assert_eq!(classify("X.lagda"), Ok(Some(".lagda")));
        assert_eq!(classify("X.lagda.md"), Ok(Some(".lagda.md")));
        assert_eq!(classify("X.lagda.tree"), Ok(Some(".lagda.tree")));
        assert_eq!(classify("X.txt"), Err(()));
        assert_eq!(classify("agda"), Err(()));
    }

    /// Byte-for-byte against `agda Bad.txt` (2.9.0).
    #[test]
    fn invalid_extension_message() {
        let d = Diagnostic::new(
            Location::File("/abs/Bad.txt".into()),
            "InvalidExtensionError",
            unsupported_extension_message(),
        );
        assert_eq!(
            d.to_string(),
            "/abs/Bad.txt: error: [InvalidExtensionError]\n\
             Unsupported extension.\n\
             Supported extensions are: .agda, .lagda, .lagda.rst, .lagda.tex,\n\
             \x20                         .lagda.md, .lagda.org, .lagda.tree, .lagda.typ"
        );
    }
}

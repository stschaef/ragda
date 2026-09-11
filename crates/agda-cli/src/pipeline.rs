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
        if *ext != ".agda" && file_name.ends_with(ext) && best.is_none_or(|b| ext.len() > b.len()) {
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

/// The deepest stage this invocation has to deliver.
///
/// A `--dump-...` stops at its own stage; without one, the request is to type
/// check, so everything is in scope.
///
/// [`run`] does not consult this: it reaches each stage's [`gate`] only by
/// having not returned at a shallower one, which is the same thing said
/// operationally.  It is here as the statement of the invariant the tests
/// check, and as the one place `Dump::stage` is interpreted.
#[allow(dead_code)]
fn target_stage(inv: &Invocation) -> Stage {
    inv.ragda.dump.map_or(Stage::TypeCheck, Dump::stage)
}

/// The options gate, checked immediately *before* each stage runs.
///
/// Was a flag given that we accepted but cannot obey, and that could change
/// what `stage` is about to produce?  Then say so instead of producing it:
/// printing an answer computed under the wrong options is the one thing a
/// conformance harness must never be handed, because it is a wrong result
/// dressed as a right one.  See `options`'s "Accepting is not honouring".
///
/// Checked at each boundary rather than once up front, and that placement is
/// load-bearing in both directions:
///
/// * **Before** the stage, because a flag that changes how a stage behaves
///   (`-Werror` and the lexer's parse warnings) has to stop it, not be noticed
///   afterwards.
/// * **Only** before a stage we are about to run, so that a real Agda
///   diagnostic from an *earlier* stage still gets out.  `Fail/Tabs.agda` is
///   run with `--vim` on the command line; its expected output is a lexical
///   error, which `--vim` cannot possibly affect, so we must report the error
///   and exit 42 rather than stopping on the flag.
fn gate(inv: &Invocation, stage: Stage) -> Option<Outcome> {
    let u = inv.first_unhonoured_upto(stage)?;
    Some(Outcome::unsupported(
        u.stage,
        format!("{}: {}", u.flag, u.detail),
    ))
}

/// Run the pipeline on the invocation's input file.
///
/// The caller has already established that there is one.
pub fn run(inv: &Invocation) -> Outcome {
    let path = inv
        .agda
        .input_file
        .as_ref()
        .expect("pipeline::run called without an input file");

    // Nothing about reading a file depends on an option, but an alternate main
    // mode does; `main` catches those first, and this is the backstop.
    if let Some(o) = gate(inv, Stage::Read) {
        return o;
    }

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

    // `Agda.Utils.IO.UTF8.readTextFile`, not `fs::read_to_string`: it strips a
    // UTF-8 BOM and normalises every sequence that may be read as a line or
    // paragraph separator to `\n` *before* the lexer sees the text.
    //
    // That is not cosmetic.  The layout algorithm keys off `\n`, so
    // `test/Succeed/Mac.agda` -- three CRs and no LF at all -- would lex as a
    // single line, the offside rule would never fire, and the virtual `;`/`}`
    // tokens that close layout blocks would never be emitted: 10 tokens where
    // the reference implementation gives 12.  A differential run of the token
    // oracle against `agda` 2.9.0 over the whole corpus found it, along with
    // `Dos.agda` and `Issue6398.agda` (CRLF), `LexASCII.agda` (a stray CR)
    // and `Whitespace.agda` (a BOM).
    //
    // `None` is upstream's `DecodingError`, which is what
    // `test/Fail/Issue4506.agda` expects.
    let contents = match std::fs::read(abs.as_path()) {
        Ok(bytes) => match agda_utils::utf8::decode_text(&bytes) {
            Some(s) => s,
            None => {
                return Outcome::Failed {
                    text: report::cannot_read_file(
                        file,
                        &std::io::Error::new(
                            std::io::ErrorKind::InvalidData,
                            "stream did not contain valid UTF-8",
                        ),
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
    if let Some(o) = gate(inv, Stage::Literate) {
        return o;
    }
    let (code, layer_lines): (String, Vec<crate::dump::Line>) = match literate_ext {
        None => (
            contents.clone(),
            crate::dump::whole_file_as_code_layer(&contents),
        ),
        Some(ext) => match literate_layers(&contents, ext, inv.agda.md_only_agda_blocks) {
            Ok(x) => x,
            Err(detail) => return Outcome::unsupported(Stage::Literate, detail),
        },
    };

    if inv.ragda.dump == Some(Dump::Literate) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Literate.flag(), file, &layer_lines),
        };
    }

    // ---- lex --------------------------------------------------------------
    if let Some(o) = gate(inv, Stage::Lex) {
        return o;
    }
    let tokens = match lex(&code, abs) {
        Ok(t) => t,
        Err(Lexed::Rendered(text)) => {
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Lexed::Missing) => return Outcome::unsupported(Stage::Lex, LEXER_MISSING),
    };

    if inv.ragda.dump == Some(Dump::Tokens) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Tokens.flag(), file, &tokens),
        };
    }

    // ---- parse ------------------------------------------------------------
    if let Some(o) = gate(inv, Stage::Parse) {
        return o;
    }
    let _ = &tokens;
    let module = match parse_module(&code, abs) {
        Ok(m) => m,
        Err(Parsed::Rendered(text)) => {
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Parsed::Missing) => return Outcome::unsupported(Stage::Parse, PARSER_MISSING),
    };

    if inv.ragda.dump == Some(Dump::Cst) {
        return Outcome::Ok {
            stdout: crate::dump::render(Dump::Cst.flag(), file, &crate::dump::cst_lines(&module)),
        };
    }

    // ---- scope-check ------------------------------------------------------
    //
    // `--dump-ast` reports `Stage::ScopeCheck`, because abstract syntax is
    // what scope checking produces.
    if let Some(o) = gate(inv, Stage::ScopeCheck) {
        return o;
    }
    let _ = &module;
    if inv.ragda.dump == Some(Dump::Ast) {
        return Outcome::unsupported(Stage::ScopeCheck, SCOPE_CHECKER_MISSING);
    }

    // ---- typecheck --------------------------------------------------------
    if let Some(o) = gate(inv, Stage::TypeCheck) {
        return o;
    }
    Outcome::unsupported(Stage::TypeCheck, TYPECHECKER_MISSING)
}

// The details name the module a reader should go and look at, and how to get
// the stage switched on, rather than just saying "no".
const LITERATE_MISSING: &str = "literate Agda preprocessing is not in this build \
     (agda_syntax::parser::literate; rebuild with --features literate)";
const LEXER_MISSING: &str = "the lexer is not in this build \
     (agda_syntax::parser::lexer; rebuild with --features lexer)";
// The parse stage is wired (see `parse_module`) and verified working; this
// message only appears in a build with `--features parser` off, which on this
// branch is every build, because `agda-syntax` does not compile here: `cargo
// check -p agda-syntax` reports 64 name-resolution errors in
// `parser/grammar.rs` and `parser/helpers.rs` gating ~185 type errors behind
// them.  `port/parser-reconciliation` fixes all of them and adds the
// `impl TokenSource for Lexer` that `module_parser` needs; once it is merged,
// turning `parser` on in `Cargo.toml`'s `default` is the whole change.
const PARSER_MISSING: &str = "the parser is not in this build \
     (agda_syntax::parser::grammar::module_parser; rebuild with --features parser, \
     which needs agda-syntax to compile -- see port/parser-reconciliation)";
const SCOPE_CHECKER_MISSING: &str = "the scope checker is not wired up \
     (agda_syntax::scope; rebuild with --features scope)";
const TYPECHECKER_MISSING: &str = "there is no type checker yet \
     (agda_tc; see docs/TYPECHECKER-DESIGN.md)";

/// Why lexing did not produce tokens.
#[allow(dead_code)] // `Rendered` is constructed only under `--features lexer`.
enum Lexed {
    /// A real error, already rendered by `ParseError`'s own `Display`.
    Rendered(String),
    /// The lexer itself is not here yet.
    Missing,
}

/// Why parsing did not produce a module.  Same shape as [`Lexed`].
#[allow(dead_code)] // `Rendered` is constructed only under `--features parser`.
enum Parsed {
    /// A real parse error, already rendered by `ParseError`'s `Display`.
    Rendered(String),
    /// The parser is not linkable yet; see [`PARSER_MISSING`].
    Missing,
}

/// Split a literate file into its layers and extract the Agda code.
///
/// Returns both the code (`illiterate`) and the layers rendered for
/// `--dump-literate`, because the caller may want either and running the
/// processor twice would be silly.
///
/// # Stub
///
/// Real when built with `--features literate`; otherwise reports that the
/// module is missing.  Nothing else in this file knows the difference.
#[cfg(feature = "literate")]
fn literate_layers(
    contents: &str,
    ext: &str,
    md_only_agda_blocks: bool,
) -> Result<(String, Vec<crate::dump::Line>), &'static str> {
    use agda_syntax::parser::literate;
    use agda_syntax::position::Position;

    // `--literate-markdown-only-agda-blocks` / `--no-...`, honoured: this is
    // the one Agda flag whose stage this binary actually has.
    let processors = literate::literate_processors(md_only_agda_blocks);
    let processor = processors
        .iter()
        .find(|(e, _)| e == ext)
        .map(|(_, (p, _))| *p)
        .ok_or(LITERATE_MISSING)?;
    let layers = processor(Position::START, contents);
    let lines = layers
        .iter()
        .enumerate()
        .map(|(i, l)| crate::dump::layer_line(i, l))
        .collect();
    Ok((literate::illiterate(&layers), lines))
}

#[cfg(not(feature = "literate"))]
fn literate_layers(
    _contents: &str,
    _ext: &str,
    _md_only_agda_blocks: bool,
) -> Result<(String, Vec<crate::dump::Line>), &'static str> {
    Err(LITERATE_MISSING)
}

/// Register the input file with `agda_syntax::position`'s file registry, so
/// that every range printed afterwards names it.
///
/// `parseSource`'s `RangeFile` is built before the module header is parsed, so
/// the top-level module name is not known yet and is left `None`.
#[cfg(any(feature = "lexer", feature = "parser"))]
fn src_file(file: AbsolutePath) -> agda_syntax::position::SrcFile {
    use agda_syntax::position::{RangeFile, SrcFile};
    SrcFile::register(RangeFile {
        path: file,
        name: None,
    })
}

/// Tokenise, producing dump lines.
///
/// `parseFile tokensParser`, the one and only way Agda itself asks for a token
/// stream (`Agda.Interaction.Highlighting.Generate` does it to highlight a
/// file).  Two details of that call are easy to get wrong and both are visible
/// in the dump:
///
/// * **`layoutLexState`, not `normalLexState`.**  `parseFile` dispatches to
///   `parseFileFromString`, which passes `layoutLexState`, so the stream opens
///   with the virtual brace the `layout` start code emits and carries the
///   virtual semicolons and closing braces the offside rule inserts.  That is
///   `Lexer::new`; `Lexer::new_expression` is the `normalLexState` shape and
///   would silently drop every layout token.
/// * **`withComments`.**  `tokensParser`'s own `parseFlags` field is
///   `withComments`, i.e. `parseKeepComments = True`, unlike every other
///   parser in that module.  With `ParseFlags::DEFAULT` the comments vanish.
///
/// The error path goes through the ported `parser::monad::ParseError`, whose
/// `Display` is the port's single source of truth for how a parse error reads.
///
/// # Deviation from the Haskell original
///
/// For a *literate* file, upstream's `tokensParser` uses
/// `parseLiterateWithComments`, which interleaves the non-code layers back in
/// as `TokTeX`/`TokMarkup` tokens via `interleaveRanges`.  We lex the
/// illiterated code only, so a `.lagda*` dump has the code tokens with their
/// real positions but none of the surrounding prose.  `--dump-literate` shows
/// the layers; joining the two needs `interleaveRanges`, which is not ported.
#[cfg(feature = "lexer")]
fn lex(code: &str, file: AbsolutePath) -> Result<Vec<crate::dump::Line>, Lexed> {
    use agda_syntax::parser::grammar::tokens_parser;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;

    let flags = ParseFlags {
        keep_comments: true,
    };
    match tokens_parser(Lexer::new(src_file(file), code, flags)) {
        Ok(tokens) => Ok(tokens
            .iter()
            .enumerate()
            .map(|(i, t)| crate::dump::token_line(i, t))
            .collect()),
        Err(e) => Err(Lexed::Rendered(e.to_string())),
    }
}

#[cfg(not(feature = "lexer"))]
fn lex(_code: &str, _file: AbsolutePath) -> Result<Vec<crate::dump::Line>, Lexed> {
    Err(Lexed::Missing)
}

/// Parse the whole file: `parseFile moduleParser`.
///
/// `parseFile` dispatches to `parseFileFromString`, so `layoutLexState` — the
/// top-level virtual brace that `File ::= vopen TopDeclarations maybe_vclose`
/// consumes — which is `Lexer::new` rather than `Lexer::new_expression`.
/// `moduleParser`'s own `parseFlags` is `withoutComments`, unlike
/// `tokensParser`'s, so [`ParseFlags::DEFAULT`] is right here and wrong in
/// [`lex`].
#[cfg(feature = "parser")]
fn parse_module(
    code: &str,
    file: AbsolutePath,
) -> Result<agda_syntax::concrete::Module, Parsed> {
    use agda_syntax::parser::grammar::module_parser;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;

    module_parser(Lexer::new(src_file(file), code, ParseFlags::DEFAULT))
        .map_err(|e| Parsed::Rendered(e.to_string()))
}

/// The type the parse stage produces when it cannot run: uninhabited, so the
/// `Ok` arm of the caller's `match` is statically dead and no placeholder
/// concrete syntax tree has to be invented.
#[cfg(not(feature = "parser"))]
pub enum NoModule {}

#[cfg(not(feature = "parser"))]
fn parse_module(_code: &str, _file: AbsolutePath) -> Result<NoModule, Parsed> {
    Err(Parsed::Missing)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn stage_names_are_harness_safe() {
        for s in Stage::pipeline()
            .iter()
            .copied()
            .chain([Stage::Interaction])
        {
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

    fn inv(args: &[&str]) -> Invocation {
        let owned: Vec<String> = args.iter().map(|s| (*s).to_owned()).collect();
        crate::options::parse("ragda", &owned).expect("should parse")
    }

    #[test]
    fn a_dump_only_needs_its_own_stage() {
        assert_eq!(target_stage(&inv(&["--dump-literate"])), Stage::Literate);
        assert_eq!(target_stage(&inv(&["--dump-tokens"])), Stage::Lex);
        assert_eq!(target_stage(&inv(&["--dump-cst"])), Stage::Parse);
        assert_eq!(target_stage(&inv(&["--dump-ast"])), Stage::ScopeCheck);
        // No dump: the request is to type check.
        assert_eq!(target_stage(&inv(&["F.agda"])), Stage::TypeCheck);
    }

    /// The real `Succeed` command line carries `--double-check`, `--vim` and
    /// `--ghc-flag`, none of which can change a token stream, so the options
    /// gate lets a token dump through -- while the same command line without a
    /// dump is stopped at the earliest flag it cannot honour.
    #[test]
    fn the_options_gate_lets_a_token_dump_through() {
        let args = [
            "-v0",
            "-itest/Succeed",
            "--double-check",
            "--ghc-flag=-outputdir=/tmp/x",
            "--no-libraries",
            "--ignore-interfaces",
            "--vim",
        ];
        let mut with_dump = args.to_vec();
        with_dump.push("--dump-tokens");
        let i = inv(&with_dump);
        assert!(i.first_unhonoured_upto(target_stage(&i)).is_none());

        let i = inv(&args);
        let u = i
            .first_unhonoured_upto(target_stage(&i))
            .expect("--vim cannot be honoured");
        assert_eq!(u.stage, Stage::ScopeCheck);
        assert_eq!(u.flag, "--vim");
    }

    /// `-W` is the one flag that reaches the lexer, so it must stop even a
    /// token dump.  Checked on `agda/test/Succeed/Issue3187.flags`, which is
    /// `-Werror -Wignore`.
    #[test]
    fn the_options_gate_stops_a_token_dump_for_dash_w() {
        let i = inv(&["-Werror", "-Wignore", "--dump-tokens"]);
        let u = i.first_unhonoured_upto(target_stage(&i)).expect("-W is recorded");
        assert_eq!(u.stage, Stage::Lex);
        assert!(gate(&i, Stage::Lex).is_some());
    }

    /// The placement of the gate, tested directly: a scope-checker flag lets
    /// the read, literate and lex stages run, so a lexical error in a file
    /// given with `--vim` on the command line still reaches the user.  This is
    /// `agda/test/Fail/Tabs.agda`, whose golden output is a lexical error and
    /// which is run with `--vim`.
    #[test]
    fn the_gate_lets_the_earlier_stages_run() {
        let i = inv(&["--vim", "F.agda"]);
        for early in [Stage::Read, Stage::Literate, Stage::Lex, Stage::Parse] {
            assert!(
                gate(&i, early).is_none(),
                "--vim should not stop {early:?}"
            );
        }
        let o = gate(&i, Stage::ScopeCheck).expect("--vim stops scope checking");
        match o {
            Outcome::Unsupported { stage, detail } => {
                assert_eq!(stage, Stage::ScopeCheck);
                assert!(detail.starts_with("--vim: "), "{detail}");
            }
            o => panic!("expected Unsupported, got {o:?}"),
        }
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

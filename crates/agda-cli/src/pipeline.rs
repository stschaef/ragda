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
    // `layers` is `None` for a plain `.agda` file, where upstream runs no
    // processor at all; for a `.lagda*` it is what
    // `parseLiterateWithComments` weaves back into the token stream below.
    let (code, layer_lines, layers): (String, Vec<crate::dump::Line>, Option<Layers>) =
        match literate_ext {
            None => (
                contents.clone(),
                crate::dump::whole_file_as_code_layer(&contents),
                None,
            ),
            Some(ext) => match literate_layers(&contents, ext, inv.agda.md_only_agda_blocks) {
                Ok((code, lines, ls)) => (code, lines, Some(ls)),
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

    // `parseLiterateWithComments` (`Agda.Syntax.Parser`): weave the prose
    // layers back into the token stream and `warning $ OverlappingTokensWarning`
    // for every comment token that swallowed one.  A `{- … -}` that opens in
    // one code block and closes in another is a single `TokComment` spanning
    // the prose in between, which is what `interleaveRanges` reports as an
    // overlap.  `OverlappingTokensWarning` is in `errorWarnings`, so these are
    // fatal; they are collected here and handed to `fatal_warnings` below
    // alongside the scope checker's, because upstream has one warning set and
    // one `getAllWarnings`.
    let parse_warnings = literate_overlaps(&tokens, layers.as_ref(), abs);

    if inv.ragda.dump == Some(Dump::Tokens) {
        return Outcome::Ok {
            stdout: crate::dump::render(
                Dump::Tokens.flag(),
                file,
                &token_lines(&tokens),
            ),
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

    // ---- the library's flags, and then the file's own options -------------
    //
    // `parseSource` → `getAgdaLibFiles f parsedModName` → `srcProjectLibs`:
    // the project `.agda-lib` governing **this file**, read here because
    // upstream reads it here — after the parse, so that a file that does not
    // parse never produces a library error.  Its `flags:` is
    // `srcDefaultPragmas`, which `setOptionsFromSourcePragmas` applies
    // *before* the file's own `{-# OPTIONS #-}`; `crate::pragma::read` is
    // where the two meet.
    //
    // The cache is this file's alone.  The cone gets its own inside
    // `crate::imports::FileImports`, because each module there reads the
    // library governing *its* directory, which need not be this one.
    let mut lib_cache = agda_driver::interaction::library::base::LibCache::new();
    let lib_pragmas = {
        let cwd = std::env::current_dir().unwrap_or_else(|_| std::path::PathBuf::from("."));
        match crate::libraries::library_options(
            inv.agda.use_libs,
            &cwd,
            abs.as_path(),
            &mut lib_cache,
        ) {
            Ok(p) => p,
            // `libToTCM` raises `LibraryError`, a `TypeError` this port has
            // no rendering for; `crate::libraries::set_library_paths` reports
            // the same class of failure the same way.
            Err(why) => return Outcome::unsupported(Stage::Read, why),
        }
    };
    if let Some(p) = lib_pragmas.first() {
        crate::trace(
            inv,
            &format!(
                "the project library sets `flags: {}`, applied before this \
                 file's own OPTIONS (getLibraryOptions)",
                p.strings.join(" ")
            ),
        );
    }

    // `parseSource` → `setPragmaOptions`: `{-# OPTIONS ... #-}` is read here,
    // *after* the parse (it takes a parser to find it) and *before* anything
    // that could be affected by it.  See `crate::pragma` for why this had to
    // exist and what it is that the two option tables each decide.
    //
    // `cmdline` is what `inv` was *before* this file's own pragmas were folded
    // into it, and it is kept because an imported module's options are seeded
    // from the command line and not from the importing file — see
    // `crate::imports::Certifying`.  `importer_options` is the other side of
    // `checkOptionsCompatible`: this file's own record, which nothing else
    // keeps past this point.
    let cmdline: &Invocation = inv;
    let (inv, tc_options, importer_options) = match file_options(inv, &lib_pragmas, &module) {
        Ok(i) => i,
        Err(o) => return o,
    };
    let inv = &inv;

    // ---- a cached interface -----------------------------------------------
    //
    // `getStoredInterface`.  The earliest point this can go: it needs the
    // module name, which takes a parse, and it needs the file's own
    // `{-# OPTIONS #-}`, which is the stage immediately above — issue #5250 is
    // exactly the bug of comparing against the options before the file's own
    // pragmas have been applied.  Everything below it — the scope check, the
    // whole import cone, the elaborator, the six post-passes — is what a hit
    // skips, which is the point.
    //
    // A dump is never answered from an interface: `--dump-ast` and friends
    // want *this run's* intermediate output, and an image holds none of it.
    if inv.ragda.dump.is_none() {
        if let Some(o) = cached_interface(inv, abs.as_path(), &module, &contents, &tc_options) {
            return o;
        }
    }

    // ---- scope-check ------------------------------------------------------
    //
    // `--dump-ast` reports `Stage::ScopeCheck`, because abstract syntax is
    // what scope checking produces.
    if let Some(o) = gate(inv, Stage::ScopeCheck) {
        return o;
    }
    let checked = match scope_check(inv, cmdline, importer_options, abs.as_path(), &module) {
        Ok(c) => c,
        Err(Scoped::Rendered(text)) => {
            return Outcome::Failed {
                text,
                error: AgdaError::TCMError,
            }
        }
        Err(Scoped::Incomplete(detail)) => {
            return Outcome::unsupported(Stage::ScopeCheck, detail)
        }
        Err(Scoped::Missing) => return Outcome::unsupported(Stage::ScopeCheck, SCOPE_CHECKER_MISSING),
    };

    if inv.ragda.dump == Some(Dump::Ast) {
        return Outcome::Ok {
            stdout: crate::dump::render_with_notes(
                Dump::Ast.flag(),
                file,
                &crate::dump::scope_notes(&checked),
                &crate::dump::ast_lines(&checked),
            ),
        };
    }

    // ---- imports that did not load ----------------------------------------
    //
    // `scope_check` uses these to *suppress* an error a missing module caused,
    // which is the sound direction.  The converse was not handled: a failed
    // import that produced no scope error at all was reported as nothing, and
    // the file — every name the missing module would have provided now merely
    // absent rather than wrong — was accepted.  `Fail/FileNotFound.agda`,
    // whose entire content is an import of a module that does not exist,
    // passed.  So did all four `CyclicModuleDependency*`.
    //
    // See `docs/SOUNDNESS-AUDIT.md` §6, which calls this the most dangerous
    // shape of bug in the report, because it is silent and it scales.
    if let Some(o) = unloadable_imports(&checked) {
        return o;
    }

    // ---- warnings that are errors -----------------------------------------
    //
    // `Agda.Interaction.Imports`'s `getAllWarnings`/`NonFatalErrors` step.
    // Agda's data type calls `MissingDefinitions`, `NotAllowedInMutual` and
    // every `SafeFlag*` warnings; `errorWarnings` is what makes them fatal.
    // Until this was wired, `crate::dump` printed "N scope warning(s), not
    // rendered by this build" and the pipeline carried on.
    if let Some(o) = fatal_warnings(inv, &parse_warnings, &checked) {
        return o;
    }

    // ---- typecheck --------------------------------------------------------
    if let Some(o) = gate(inv, Stage::TypeCheck) {
        return o;
    }
    let (out, tc_warnings) = typecheck(
        inv,
        file,
        &module,
        &checked,
        tc_options,
        abs.as_path(),
        &contents,
        &parse_warnings,
    );
    // `Agda.Main.checkFile`'s closing `printAccumulatedWarnings`, plus the
    // per-module block `Imports.reportWarningsForModule` printed before it.
    // A run that succeeds still has to say what it warned about, and the 160
    // `test/Succeed/*.warn` goldens are that stdout; see
    // [`crate::warnings::on_success`], which is also where the reason this
    // cannot turn a pass into a failure is written down.
    benign_warnings(&parse_warnings, &checked, &tc_warnings, out)
}

/// The type checker's own warnings, once they have left the `TCState` that
/// recorded them.
///
/// A `Vec` of [`crate::warnings::Named`] where there is a front end to have
/// warnings, and a `Vec` of an uninhabited type where there is not — the
/// `warnings` module is itself `#![cfg(feature = "scope")]`, so its types
/// cannot be named in that build, and the one call site is shared.
#[cfg(feature = "scope")]
type TcWarnings = Vec<crate::warnings::Named>;
#[cfg(not(feature = "scope"))]
type TcWarnings = Vec<std::convert::Infallible>;

/// [`crate::warnings::on_success`], with the [`Checked`] unwrapped.
#[cfg(feature = "scope")]
fn benign_warnings(
    parse: &[ParseWarn],
    c: &Checked,
    tc: &[crate::warnings::Named],
    out: Outcome,
) -> Outcome {
    crate::warnings::on_success(parse, &c.warnings, tc, out)
}

#[cfg(not(feature = "scope"))]
fn benign_warnings(
    _parse: &[ParseWarn],
    c: &NoChecked,
    _tc: &[std::convert::Infallible],
    _out: Outcome,
) -> Outcome {
    match *c {}
}

/// `getStoredInterface`: answer for this file out of its `.agdai`, or not.
///
/// `Some` means the interface was believed and the run is over; the verdict it
/// carries is a `Verdict::Checked` built by `crate::typecheck::verdict_from_interface`
/// out of a certificate the *writing* run issued, never one manufactured here.
/// `None` means the module is checked, and `-v1` says why.
#[cfg(all(feature = "typecheck", feature = "warnings"))]
fn cached_interface(
    inv: &Invocation,
    input: &std::path::Path,
    m: &ParsedModule,
    source: &str,
    opts: &TcOptions,
) -> Option<Outcome> {
    use crate::typecheck::Verdict;
    match crate::iface::load(inv, input, &m.name, source, opts) {
        Err(stale) => {
            crate::trace(inv, &format!("import.iface: {}", stale.reason()));
            None
        }
        Ok(loaded) => {
            // The certificate is still the reason for exit 0 and `-v1` still
            // prints it — but it prints the rows the *original* check recorded,
            // which is the only honest thing a warm run can show.
            match loaded.verdict {
                Verdict::Checked(cert) => {
                    crate::trace(
                        inv,
                        &format!(
                            "import.iface: loaded {} ({} definition(s), {} bytes)",
                            crate::iface::show(&crate::iface::path_for(input)),
                            loaded.definitions,
                            loaded.bytes
                        ),
                    );
                    for row in cert.rows() {
                        crate::trace(inv, &format!("post-pass {row} (from the interface)"));
                    }
                    // `reportWarningsForModule`, replayed.
                    //
                    // This used to be `String::new()` unconditionally, on the
                    // stated grounds that "both print nothing: this build
                    // renders no scope warning and an interface records none".
                    // The first half stopped being true when
                    // `crate::warnings::on_success` landed: of the 142
                    // `test/Succeed` modules that get an interface, 11 print a
                    // warning block cold and printed nothing warm.
                    //
                    // The bytes are the *cold run's own*, taken out of the
                    // `WARNINGS` section rather than re-rendered here, so warm
                    // and cold cannot disagree about rendering -- there is only
                    // one rendering. See `agda_tc::serialise::Provenance`.
                    Some(Outcome::Ok {
                        stdout: loaded.warnings,
                    })
                }
                // Unreachable by construction: `iface::load` returns `Stale`
                // for every path that does not end in a certificate. Written
                // as an exhaustive match rather than an `unreachable!` so that
                // a future variant of `Verdict` has to be decided here.
                Verdict::Error { .. } | Verdict::Unsupported(_) => None,
            }
        }
    }
}

#[cfg(not(all(feature = "typecheck", feature = "warnings")))]
fn cached_interface(
    _inv: &Invocation,
    _input: &std::path::Path,
    _m: &ParsedModule,
    _source: &str,
    _opts: &TcOptions,
) -> Option<Outcome> {
    None
}

/// The pragma options as `agda-tc` reads them, when there is an `agda-tc`.
///
/// A type alias rather than a `#[cfg]` on the parameter, so that the threading
/// through [`run`] is one shape in every build.
#[cfg(feature = "typecheck")]
pub type TcOptions = agda_tc::monad::PragmaOptions;
/// See the other arm; without the type checker there is nothing to configure.
#[cfg(not(feature = "typecheck"))]
pub type TcOptions = ();

/// `checkOptionsCompatible`'s `current`: the importing module's own
/// `PragmaOptions`, as `crate::imports` compares an imported module's against.
///
/// A type alias for the same reason [`TcOptions`] is one, and it lives here
/// rather than in `crate::imports` because [`file_options`] produces it and
/// `crate::imports` is behind the `scope` feature while this module is not.
/// Without `pragma-options` there is no `agda-driver` record to compare and
/// `crate::imports::options_compatible` is trivially true — which costs
/// nothing, because without it no module is certifiable at all.
#[cfg(all(feature = "pragma-options", feature = "typecheck"))]
pub type ImporterOptions = agda_driver::interaction::options::PragmaOptions;
/// See the other arm.
#[cfg(not(all(feature = "pragma-options", feature = "typecheck")))]
pub type ImporterOptions = ();

/// An `import` whose module could not be loaded, turned into the verdict it
/// deserves.
///
/// The reason [`crate::imports`] recorded decides which of the two it is, and
/// the distinction is the whole point:
///
/// * **the program's fault** — the module is not on the include path
///   (`FileNotFound`, `Agda.Interaction.FindFile`) or the imports form a cycle
///   (`CyclicModuleDependency`).  Agda rejects these too, so we exit 42 with
///   its `ErrorName`.
/// * **ours** — the module was found but we could not parse or scope-check it,
///   or the chain got too deep for the loader.  Saying `FileNotFound` there
///   would be a wrong answer dressed as a right one, so it is `Unsupported`.
///
/// Either way it is not `Ok`.
#[cfg(feature = "scope")]
fn unloadable_imports(c: &Checked) -> Option<Outcome> {
    let own: Vec<String> = c.unresolved_imports.iter().map(|q| q.to_string()).collect();
    // `importPrimitives` probes for `Agda.Primitive` on every file and
    // synthesises the sorts when it is absent, so its failure is already
    // compensated — unless the file asked for it itself, which puts it in
    // `unresolved_imports`.  Same reasoning as `scope_check`'s `blameable`.
    let blamed: Vec<&(String, String)> = c
        .import_failures
        .iter()
        .filter(|(n, _)| n != "Agda.Primitive" || own.iter().any(|o| o == n))
        .collect();
    let (name, why) = blamed.first()?;

    // Agda points at the `import` statement.  We can only do that for an
    // import this file made itself; a transitive one has no range here, and
    // `NoRange` is what Agda prints for a diagnostic that carries none.
    let at = {
        use agda_syntax::position::HasRange;
        let r = c
            .unresolved_imports
            .iter()
            .find(|q| q.to_string() == *name)
            .map(HasRange::range)
            .unwrap_or(agda_syntax::position::Range::None);
        report::src_range(&r).map_or(Location::NoRange, Location::Range)
    };

    let list = || {
        blamed
            .iter()
            .map(|(n, w)| format!("{n} ({w})"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match why.as_str() {
        "no such file on the include path" => Some(Outcome::failed(Diagnostic::new(
            at.clone(),
            "FileNotFound",
            format!(
                "Failed to find source of module {name} in any of the following \
                 locations: (the include path)"
            ),
        ))),
        "cyclic import" => Some(Outcome::failed(Diagnostic::new(
            at,
            "CyclicModuleDependency",
            format!("Cyclic module dependency: {name}"),
        ))),
        // The two `Agda.Interaction.FindFile` rules `crate::imports` records
        // verbatim so that they can be named here; see the constants there.
        crate::imports::AMBIGUOUS_MODULE => Some(Outcome::failed(Diagnostic::new(
            at,
            "AmbiguousTopLevelModuleName",
            format!(
                "Ambiguous module name. The module name {name} could refer to \
                 any of the following files: (more than one extension on the \
                 same include directory)"
            ),
        ))),
        crate::imports::MODULE_NAME_UNEXPECTED => Some(Outcome::failed(Diagnostic::new(
            at,
            "ModuleNameUnexpected",
            format!(
                "The name of the top level module does not match the file \
                 name. The module found for {name} declares a different name"
            ),
        ))),
        _ => Some(Outcome::unsupported(
            Stage::ScopeCheck,
            format!(
                "{} import(s) could not be loaded, and the failure is this port's, \
                 not the program's: {} (crate::imports)",
                blamed.len(),
                list()
            ),
        )),
    }
}

#[cfg(not(feature = "scope"))]
fn unloadable_imports(c: &NoChecked) -> Option<Outcome> {
    match *c {}
}

/// The collected warnings that `errorWarnings` makes fatal, rendered as Agda
/// renders them: one `RANGE: error: [Name]` block each, blank line separated,
/// in the order they were raised.
///
/// The parse warnings come first, as they do upstream: `parseSource` runs
/// before `checkDecls`, and `getAllWarnings` reports what is in the state in
/// the order it went in.
#[cfg(feature = "scope")]
fn fatal_warnings(
    inv: &Invocation,
    parse: &[agda_syntax::scope::monad::ScopeWarning],
    c: &Checked,
) -> Option<Outcome> {
    let all: Vec<_> = parse.iter().chain(c.warnings.iter()).cloned().collect();
    let fatal = crate::warnings::fatal(&all, &inv.agda.pragma_options);
    if fatal.is_empty() {
        return None;
    }
    let text = fatal
        .iter()
        .map(crate::warnings::render)
        .collect::<Vec<_>>()
        .join("\n\n");
    Some(Outcome::Failed {
        text,
        error: AgdaError::TCMError,
    })
}

#[cfg(not(feature = "scope"))]
fn fatal_warnings(_inv: &Invocation, _parse: &[ParseWarn], c: &NoChecked) -> Option<Outcome> {
    match *c {}
}

/// The typecheck stage: [`crate::typecheck`] over the abstract declarations.
///
/// The imported modules go in first, in dependency order, which is what
/// `Imports.typeCheckMain` does and what this stage did not do: before this,
/// `open import Common.Level` put `Level` in *scope* and nothing in the
/// *signature*, so the first use of it raised `NoSuchName` and the file died
/// there.  See [`crate::typecheck::check_cone`].
///
/// Exit 0 needs **both** halves: `crate::typecheck`'s certificate, which says
/// every post-pass `errorWarnings` covers is discharged, and
/// [`certifiable`], which says the front end left nothing outstanding.  The
/// two cover disjoint ground and neither implies the other; see `certifiable`
/// for the sweep that measured what happens with only the first.
#[cfg(all(feature = "scope", feature = "typecheck"))]
#[allow(clippy::too_many_arguments)]
fn typecheck(
    inv: &Invocation,
    file: &str,
    m: &ParsedModule,
    c: &Checked,
    opts: TcOptions,
    input: &std::path::Path,
    source: &str,
    parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    use crate::typecheck::Verdict;
    let (verdict, cone_state) =
        crate::typecheck::check_cone_keeping_state(
            &c.imported,
            &c.info.decls,
            &c.interaction_points,
            opts,
        );
    // `reportWarningsForModule`'s input: the warnings *this* module raised,
    // never the cone's.  Taken here, before `verdict` is consumed, because
    // this is the one scope that holds the `TCState` that recorded them.
    //
    // Taken on **every** arm and used on one.  A rejected or unsupported run
    // prints its error and nothing else, exactly as `agda` does when
    // `typeError` wins; the vector is dropped. Computing it unconditionally
    // keeps the success arm from being the only place the slice boundary is
    // right.
    let tc_warnings: TcWarnings = cone_state
        .own_warnings()
        .iter()
        .map(|w| crate::warnings::named_tc(&cone_state.state.side, w))
        .collect();
    let out = match verdict {
        Verdict::Error {
            name,
            message,
            range,
        } => {
            let loc = report::src_range(&range).map_or(Location::NoRange, Location::Range);
            Outcome::failed(Diagnostic::new(loc, name, message))
        }
        Verdict::Unsupported(detail) => Outcome::unsupported(Stage::TypeCheck, detail),
        // The success arm.  `Verdict::Checked` carries an
        // `audit::Certificate`, which `crate::typecheck` itself cannot build —
        // only `audit::Ledger::certify` can, and only from six discharged
        // post-passes.  So this arm cannot be reached by a module for which a
        // pass did not run; see `crate::typecheck`'s module documentation and
        // the 64 `test/Fail` cases the previous, weaker arm accepted.
        //
        // Nothing goes to stdout: `agda` prints nothing on success either, and
        // the `Succeed` column of `scripts/score.sh` is exit code only.
        Verdict::Checked(cert) => match certifiable(inv, file, m, c) {
            Ok(()) => {
                // The certificate is the *reason* for exit 0, so `-v1` prints
                // it: six lines, one per post-pass, each saying whether the
                // pass ran or its obligation was proved empty.  Without this
                // the only observable difference between "checked" and "we
                // stopped looking" is an exit code.
                for row in cert.rows() {
                    crate::trace(inv, &format!("post-pass {row}"));
                }
                // `writeInterface`.  **Only here**: this is the one arm in the
                // program that holds a `Certificate` *and* has been through
                // `certifiable`, and an interface is an assertion that both
                // happened.  Writing it from `Verdict::Unsupported` — or from
                // `Verdict::Checked` before `certifiable` — would be the wrong
                // accept with a cache in front of it that
                // `crate::typecheck::check_cone` warns about, and it would be
                // read back next run as evidence.
                //
                // A failure to write is not a failure to check.  The module
                // checked; the cache is an optimisation.
                // `iWarnings`, and it has to be computed *here* rather than
                // taken from `benign_warnings` afterwards, because that runs
                // in `run` after this function has returned and the interface
                // has been written.
                //
                // Computed by the same function that renders it for the
                // terminal, over the same three lists, applied to the same
                // empty stdout this arm is about to return -- so what goes in
                // the image is byte-for-byte what `run` is about to print, and
                // the warm path can hand it back verbatim.  Anything less exact
                // than "the same function on the same inputs" would be a second
                // renderer.
                //
                // `tc_warnings` is the third list, and it has to be in here as
                // well as in `benign_warnings`: leaving it out would make a
                // module that raised a type-checker warning print it cold and
                // not warm, which is the exact discrepancy
                // `tests/interface_files.rs`'s
                // `a_module_with_warnings_says_the_same_thing_warm_as_cold`
                // exists to catch and used to pass vacuously on.
                let warnings = match crate::warnings::on_success(
                    parse_warnings,
                    &c.warnings,
                    &tc_warnings,
                    Outcome::Ok {
                        stdout: String::new(),
                    },
                ) {
                    Outcome::Ok { stdout } => stdout,
                    // `on_success` returns its argument unchanged for anything
                    // that is not `Ok`, and the argument is `Ok`.
                    _ => String::new(),
                };
                write_interface(
                    inv,
                    input,
                    source,
                    m,
                    c,
                    &opts,
                    &cone_state,
                    cert.rows(),
                    &warnings,
                );
                Outcome::Ok {
                    stdout: String::new(),
                }
            }
            Err(why) => Outcome::unsupported(Stage::TypeCheck, why),
        },
    };
    (out, tc_warnings)
}

/// `writeInterface`, with the certificate that licenses it.
///
/// Split out only so that the arm above reads as one thought; it has no other
/// caller and must not acquire one. `certificate_rows` is borrowed out of a
/// live `Certificate`, which is the structural half of "an interface cannot be
/// written for a module that did not certify": there is no way to obtain those
/// rows without one.
#[cfg(all(feature = "typecheck", feature = "warnings"))]
#[allow(clippy::too_many_arguments)]
fn write_interface(
    inv: &Invocation,
    input: &std::path::Path,
    source: &str,
    m: &ParsedModule,
    c: &Checked,
    opts: &TcOptions,
    cone_state: &crate::typecheck::ConeState,
    certificate_rows: &[String],
    warnings: &str,
) {
    // `iWarnings` is recorded, and this is the parameter that carries it.
    //
    // The comment that used to stand here said the format records no warnings,
    // that this was harmless because "this build renders no scope warning at
    // all -- which is why `scripts/score.sh` matches 0 of the 160 `.warn`
    // goldens", and that the property was asserted by
    // `tests/interface_files.rs`'s
    // `a_module_with_warnings_says_the_same_thing_warm_as_cold`.
    //
    // All three had stopped being true. `crate::warnings::on_success` renders;
    // the score matches 7 of the 160; and the test's fixture warns about
    // nothing, so it passed vacuously. Measured over the 142 `test/Succeed`
    // modules that get an interface: 11 printed a warning block cold and
    // nothing warm. `emptyprimitive`, `Issue1346ModuleFixity`,
    // `Issue1886-relevance`, `Issue1886-type`, `Issue2177`, `Issue3361`,
    // `Issue8206`, `Issue947`, `ModuleDoesntExport`, `UselessHiding`, `Using`.
    //
    // The refusal that comment rejected -- write no interface for a module
    // that warned -- would also have been sound, and it was rejected on the
    // grounds that it "costs real cache coverage now to defend against a change
    // that has not happened". The change had happened, so the cost is no longer
    // hypothetical either way; recording the bytes keeps both the coverage and
    // the output.
    let module = &c.info.scope.current;
    let cone = crate::iface::cone_of(&c.imported);
    // Modules this build looked for and did not find. `unloadable_imports` has
    // already turned a *blameable* failure into a verdict, so what is left is
    // the excused one: `importPrimitives` probes for `Agda.Primitive` on every
    // file and synthesises the sorts when it is absent. A module checked
    // against a synthesised `Agda.Primitive` is not the module you get once the
    // real one is on the include path, and no hash can say so because the load
    // never happened — so the *names* are recorded and the reader checks that
    // each still fails to resolve.
    let unresolved: Vec<String> = c.import_failures.iter().map(|(n, _)| n.clone()).collect();
    match crate::iface::write(
        inv,
        input,
        source,
        module,
        &cone,
        &unresolved,
        opts,
        cone_state,
        certificate_rows,
        warnings,
    ) {
        Ok(w) => crate::trace(
            inv,
            &format!(
                "import.iface: wrote {} ({} definition(s), {} bytes, {} cone module(s))",
                crate::iface::show(&crate::iface::path_for(input)),
                w.definitions,
                w.bytes,
                cone.len()
            ),
        ),
        Err(why) => crate::trace(inv, &format!("import.iface: not written: {why}")),
    }
    let _ = m;
}

#[cfg(not(all(feature = "typecheck", feature = "warnings")))]
#[allow(clippy::too_many_arguments)]
fn write_interface(
    _inv: &Invocation,
    _input: &std::path::Path,
    _source: &str,
    _m: &ParsedModule,
    _c: &Checked,
    _opts: &TcOptions,
    _cone_state: &crate::typecheck::ConeState,
    _certificate_rows: &[String],
) {
}

#[cfg(all(feature = "scope", not(feature = "typecheck")))]
fn typecheck(
    _inv: &Invocation,
    _file: &str,
    _m: &ParsedModule,
    _c: &Checked,
    _opts: TcOptions,
    _input: &std::path::Path,
    _source: &str,
    _parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    (
        Outcome::unsupported(Stage::TypeCheck, TYPECHECKER_MISSING),
        Vec::new(),
    )
}

#[cfg(not(feature = "scope"))]
fn typecheck(
    _inv: &Invocation,
    _file: &str,
    _m: &ParsedModule,
    c: &NoChecked,
    _opts: TcOptions,
    _input: &std::path::Path,
    _source: &str,
    _parse_warnings: &[ParseWarn],
) -> (Outcome, TcWarnings) {
    match *c {}
}

/// Apply the project library's `flags:` and then the file's own
/// `{-# OPTIONS #-}` pragmas to the invocation.
///
/// `library` is `srcDefaultPragmas` for this file (see
/// [`crate::libraries::library_options`]); it is applied first, exactly as
/// `setOptionsFromSourcePragmas` applies it.
///
/// Returns the invocation the rest of the pipeline should use, or the outcome
/// the pragma itself forces.  See [`crate::pragma`].
#[cfg(all(feature = "parser", feature = "pragma-options"))]
fn file_options(
    inv: &Invocation,
    library: &[agda_driver::interaction::library::base::OptionsPragma],
    m: &ParsedModule,
) -> Result<(Invocation, TcOptions, ImporterOptions), Outcome> {
    // Agda ignores an `OPTIONS` pragma that is not before the top-level
    // module, with a benign `UselessPragma` warning
    // (`test/Succeed/Issue1076.agda`).  So do we — but a `--safe` that nothing
    // read is worth being able to see, so `-v1` says so.
    if let Some(r) = crate::pragma::misplaced(m) {
        crate::trace(
            inv,
            &format!(
                "an OPTIONS pragma at {} is not before the top-level module, so \
                 Agda ignores it and so do we (UselessPragma)",
                report::src_range(&r).map_or("?".to_owned(), |s| s.to_string())
            ),
        );
    }

    let opts = match crate::pragma::read(inv, library, m) {
        Ok(o) => o,
        Err(d) => return Err(Outcome::failed(d)),
    };
    // The type checker's options are read out *unconditionally*, not only when
    // the file has an `OPTIONS` pragma: every `.flags` file in `~/agda/test` is
    // a command line with no pragma behind it, and `crate::pragma::read` folds
    // both into one record.
    let tc = tc_options(&opts);
    // `checkOptionsCompatible`'s `current`: the whole record, after the
    // command line and then this file's own pragmas, which is exactly what
    // upstream compares an imported interface's `iOptionsUsed` against.  Taken
    // even when the file has no pragma of its own, because the command line
    // alone can set an infective option.
    let importer = importer_options(&opts);
    if opts.count == 0 {
        return Ok((inv.clone(), tc, importer));
    }
    let mut inv = inv.clone();
    inv.agda.pragma_options.safe = opts.safe;
    inv.agda.pragma_options.warn_to_error = opts.warn_to_error;
    // Appended, not assigned: `warningModeUpdate` is a fold, and the command
    // line's `-W`s come before the file's.
    inv.agda
        .pragma_options
        .warning_words
        .extend(opts.warning_words);
    inv.ragda.unhonoured.extend(opts.unhonoured);
    inv.ragda.dropped_pragma_words.extend(opts.dropped);
    Ok((inv, tc, importer))
}

#[cfg(all(feature = "parser", feature = "pragma-options", feature = "typecheck"))]
fn tc_options(o: &crate::pragma::FileOptions) -> TcOptions {
    crate::typecheck::tc_pragma_options(&o.pragma_options)
}

#[cfg(all(feature = "parser", feature = "pragma-options", not(feature = "typecheck")))]
fn tc_options(_o: &crate::pragma::FileOptions) -> TcOptions {}

/// This file's own `PragmaOptions`, for `crate::imports::options_compatible`.
///
/// Two bodies for the same reason `tc_options` has two: without `typecheck`
/// there is no certificate and `ImporterOptions` is `()`.
#[cfg(all(feature = "parser", feature = "pragma-options", feature = "typecheck"))]
fn importer_options(o: &crate::pragma::FileOptions) -> ImporterOptions {
    o.pragma_options.clone()
}

#[cfg(all(feature = "parser", feature = "pragma-options", not(feature = "typecheck")))]
fn importer_options(_o: &crate::pragma::FileOptions) -> ImporterOptions {}

#[cfg(not(all(feature = "parser", feature = "pragma-options")))]
fn file_options(
    inv: &Invocation,
    _library: &[agda_driver::interaction::library::base::OptionsPragma],
    _m: &ParsedModule,
) -> Result<(Invocation, TcOptions, ImporterOptions), Outcome> {
    Ok((inv.clone(), TcOptions::default(), Default::default()))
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
const SCOPE_CHECKER_MISSING: &str = "the scope checker is not in this build \
     (agda_syntax::translation::concrete_to_abstract; rebuild with --features scope)";
#[cfg(all(feature = "scope", not(feature = "typecheck")))]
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

/// Why scope checking did not produce abstract syntax.
///
/// Three arms rather than [`Lexed`]'s two, and the extra one is the whole
/// point of this stage's error handling.  `ScopeError` mixes two things that
/// the exit-code contract must keep apart:
///
/// * **A real diagnostic.**  `NotInScope`, `ClashingDefinition`,
///   `AmbiguousName`, … — Agda would reject this program too, so we render an
///   Agda-shaped error and exit 42.  That is [`Scoped::Rendered`].
/// * **A gap in the port.**  `ScopeError::Unsupported` says in so many words
///   "this module has not been taught this construct", and the same is true
///   of a `NotInScope` raised only because an `import` could not be resolved
///   and the imported module was treated as empty.  Reporting either as a
///   diagnostic would be a wrong answer dressed as a right one, which is the
///   one thing the conformance harness must never be handed, so both become
///   [`Scoped::Incomplete`] and exit 86 with the `unimplemented` marker.
#[allow(dead_code)] // The first two arms need `--features scope`.
#[derive(Debug)]
enum Scoped {
    /// A real scope error, rendered as Agda renders it.
    Rendered(String),
    /// The scope checker ran and did not finish the job.  One line of
    /// English, for the `unimplemented` marker.
    Incomplete(String),
    /// The scope checker is not linked in; see [`SCOPE_CHECKER_MISSING`].
    Missing,
}

/// Everything one scope check produced, with the `ScopeM` itself dropped.
///
/// `ScopeM` borrows the [`ImportResolver`], so it cannot outlive
/// [`scope_check`]; the three fields a caller can still use are lifted out.
///
/// [`ImportResolver`]: agda_syntax::scope::monad::ImportResolver
#[cfg(feature = "scope")]
pub struct Checked {
    /// `TopLevelInfo`: the abstract declarations and the scope they were
    /// checked in.
    pub info: agda_syntax::translation::concrete_to_abstract::TopLevelInfo,
    /// `stTCWarnings`, filtered to the scope checker's own.
    ///
    /// Collected and **not printed**.  Agda prints its scope warnings on
    /// stdout, but rendering them needs the `Pretty` instances for the
    /// warning payloads, which are not ported; printing approximations would
    /// corrupt a stdout comparison.  A build that advertises a suite has to
    /// deal with this — see `crate::conformance`, which advertises none.
    pub warnings: Vec<agda_syntax::scope::monad::ScopeWarning>,
    /// Modules an `import` named that the resolver could not find.  Non-empty
    /// means this scope check was done against an incomplete scope.
    pub unresolved_imports: Vec<agda_syntax::concrete::name::QName>,
    /// `stInteractionPoints`: the range of every `?` the scope checker met,
    /// indexed by `InteractionId`.
    ///
    /// Handed to the type checker before this module's own declarations are
    /// checked; see `crate::typecheck::check_cone_keeping_state` and
    /// `agda_tc::meta_vars::register_interaction_points`.  Non-empty is a
    /// statement about the **file** rather than about the checker — it is
    /// derived from the parse tree, so a hole in a declaration the elaborator
    /// never reaches is in here too.
    pub interaction_points: Vec<agda_syntax::position::Range>,
    /// `(module name, why)` for every load [`crate::imports`] gave up on,
    /// including ones a *transitively* imported module asked for.  A superset
    /// of `unresolved_imports`, which names only this file's own imports.
    pub import_failures: Vec<(String, String)>,
    /// Every module that *did* load, in dependency order, with its abstract
    /// declarations.
    ///
    /// This is what `Imports.typeCheckMain` gets out of `getInterface` — minus
    /// the one thing an `Interface` has and this does not, which is a checked
    /// signature.  See [`crate::typecheck::check_cone`] for what the type
    /// checker does with it and for why an import it could not certify cannot
    /// be laundered into an accept.
    pub imported: Vec<crate::imports::Imported>,
}

/// The type the scope stage produces when it cannot run: uninhabited, as
/// [`NoModule`] is.
#[cfg(not(feature = "scope"))]
pub enum NoChecked {}

/// `scopeCheckModule`: resolve every name and produce abstract syntax.
///
/// Upstream this is `Agda.Interaction.Imports.createInterface`'s middle,
/// `toAbstract (TopLevel …)` run in `TCM`.  Here the state is a [`ScopeM`],
/// which needs one service this binary has to supply: an
/// [`ImportResolver`].  [`crate::imports::FileImports`] is it — see there for
/// where it looks and what it does not do — and [`Scoped::Incomplete`] for
/// what an import it cannot load costs and how that is kept honest.
///
/// [`ScopeM`]: agda_syntax::scope::monad::ScopeM
/// [`ImportResolver`]: agda_syntax::scope::monad::ImportResolver
/// `isBuiltinModuleWithSafePostulates` (`Monad/State.hs:419`), asked of a
/// path rather than of a `FileId`.
///
/// Upstream this is a lookup in `stBuiltinModuleIds`, which the driver fills
/// by running `Agda.Interaction.Library.classifyBuiltinModule_` over every
/// file it loads.  That function is
///
/// ```haskell
/// classifyBuiltinModule_ primLibDir fp = do
///   f <- relativizeAbsolutePath fp primLibDir
///   guard $ f `Set.member` builtinModules
///   ...
/// ```
///
/// so the whole question is "is this file `primLibDir/<one of these names>`".
///
/// # Deviation from the Haskell original: where `primLibDir` comes from
///
/// This build has no Agda data directory (`--print-agda-dir` is
/// `Effect::Unhonoured`), so it cannot ask `getPrimitiveLibDir`.  What it can
/// do is recognise the directory by its shape: `libToTCM` puts
/// `<datadir>/lib/prim` on the include path and `getPrimitiveLibDir` returns
/// that same path, so the primitive library is always the directory whose
/// last two components are `lib/prim`.  This looks for that pair and
/// relativises against it.
///
/// The approximation is **lenient in one direction and one only**: a user
/// file placed at `.../lib/prim/Agda/Builtin/Bool.agda` would be exempted
/// from `SafeFlagPostulate` — and, since `niceDecls`' `safeButNotBuiltin`
/// reads the same answer, from `PragmaCompiled` and the `SafeFlag*` pragma
/// warnings too — when upstream, whose `primLibDir` is its own
/// installation, would not exempt it.  That is a file deliberately
/// impersonating the primitive library, and the same file already shadows
/// the real `Agda.Builtin.Bool` for every other purpose.  Everything else
/// errs the other way: a builtin module reached by any other path is *not*
/// exempted, so it is over-rejected, which is the direction this port's rule
/// asks for.
///
/// `builtinModulesWithUnsafePostulates` (`Agda/Builtin/TrustMe.agda`,
/// `Agda/Builtin/Equality/Rewrite.agda`) is deliberately absent: those two
/// are builtin modules that are *not* exempted, which is exactly the answer
/// `false` gives.
#[cfg(feature = "scope")]
pub(crate) fn builtin_module_with_safe_postulates(input: &std::path::Path) -> bool {
    /// `primitiveModules ∪ (agdaBuiltin <$> ...)`, i.e.
    /// `builtinModulesWithSafePostulates` (`Interaction/Library.hs:174`),
    /// spelled with `/` because that is what the comparison below builds.
    const SAFE: &[&str] = &[
        "Agda/Primitive.agda",
        "Agda/Primitive/Cubical.agda",
        "Agda/Builtin/Bool.agda",
        "Agda/Builtin/Char.agda",
        "Agda/Builtin/Char/Properties.agda",
        "Agda/Builtin/Coinduction.agda",
        "Agda/Builtin/Cubical/Equiv.agda",
        "Agda/Builtin/Cubical/Glue.agda",
        "Agda/Builtin/Cubical/HCompU.agda",
        "Agda/Builtin/Cubical/Id.agda",
        "Agda/Builtin/Cubical/Path.agda",
        "Agda/Builtin/Cubical/Sub.agda",
        "Agda/Builtin/Equality/Erase.agda",
        "Agda/Builtin/Equality.agda",
        "Agda/Builtin/Erased/Funext.agda",
        "Agda/Builtin/Erased/Propext.agda",
        "Agda/Builtin/Erased/Quotient.agda",
        "Agda/Builtin/Float.agda",
        "Agda/Builtin/Float/Properties.agda",
        "Agda/Builtin/FromNat.agda",
        "Agda/Builtin/FromNeg.agda",
        "Agda/Builtin/FromString.agda",
        "Agda/Builtin/Int.agda",
        "Agda/Builtin/IO.agda",
        "Agda/Builtin/List.agda",
        "Agda/Builtin/Maybe.agda",
        "Agda/Builtin/Nat.agda",
        "Agda/Builtin/Reflection.agda",
        "Agda/Builtin/Reflection/Properties.agda",
        "Agda/Builtin/Reflection/External.agda",
        "Agda/Builtin/Sigma.agda",
        "Agda/Builtin/Size.agda",
        "Agda/Builtin/Strict.agda",
        "Agda/Builtin/String.agda",
        "Agda/Builtin/String/Properties.agda",
        "Agda/Builtin/Unit.agda",
        "Agda/Builtin/Word.agda",
        "Agda/Builtin/Word/Properties.agda",
    ];

    prim_relative(input).is_some_and(|rel| SAFE.contains(&rel.as_str()))
}

/// `relativizeAbsolutePath fp primLibDir`, as a `/`-joined string.
///
/// Extracted from [`builtin_module_with_safe_postulates`] when
/// [`primitive_module_kind`] needed the same answer; the deviation note on
/// that function — how `primLibDir` is recognised, and the one direction in
/// which the recognition is lenient — is the note for this one too, and both
/// callers inherit it rather than restating it.
#[cfg(feature = "scope")]

/// `isBuiltinModule` (`Monad/State.hs:412`), asked of a path.
///
/// Upstream looks a `FileId` up in `lensBuiltinModuleIds`, which is populated
/// from `builtinModules` -- every file of the prim library. A path-shaped
/// answer is therefore "does this live under `lib/prim`", which is exactly what
/// [`prim_relative`] decides, and which [`primitive_module_kind`] already uses
/// for its narrower two-constructor question.
///
/// The sole consumer is [`crate::iface::Policy::reads_module`], which needs the
/// *broad* predicate: `--ignore-interfaces` exempts the whole prim library, not
/// just `Agda.Primitive` and `Agda.Primitive.Cubical`.
#[must_use]
pub(crate) fn is_builtin_module_path(input: &std::path::Path) -> bool {
    prim_relative(input).is_some()
}
fn prim_relative(input: &std::path::Path) -> Option<String> {
    let comps: Vec<&str> = input
        .components()
        .filter_map(|c| match c {
            std::path::Component::Normal(s) => s.to_str(),
            _ => None,
        })
        .collect();
    // The *last* `lib/prim` pair, so a datadir that itself lives under one
    // still relativises against the innermost.
    let i = comps
        .windows(2)
        .rposition(|w| w == ["lib", "prim"])
        .map(|i| i + 2)?;
    Some(comps[i..].join("/"))
}

/// `classifyBuiltinModule_`'s two *primitive* answers
/// (`Interaction/Library.hs:240`), asked of a path.
///
/// ```haskell
/// else if f == agdaPrimitive        then pure IsAgdaPrimitive
/// else if f == agdaPrimitiveCubical then pure IsAgdaPrimitiveCubical
/// ```
///
/// with `agdaPrimitive = "Agda" </> "Primitive.agda"` and
/// `agdaPrimitiveCubical = "Agda" </> "Primitive" </> "Cubical.agda"`
/// (`Interaction/Library.hs:163`), and `primitiveModules` the set of the two.
///
/// The other two `IsBuiltinModule` constructors are not returned: the only
/// consumer, `crate::imports`' transcription of
/// `getOptionsCompatibilityWarnings`, branches on `isPrimitiveModule` and
/// treats `IsBuiltinModuleWithSafePostulates` and `IsBuiltinModule` exactly as
/// it treats a plain user module, so an `Option<bool>`-shaped answer would be
/// three ways of saying the same thing.
/// [`builtin_module_with_safe_postulates`] is the predicate for the other
/// distinction and stays separate.
#[cfg(feature = "scope")]
pub(crate) fn primitive_module_kind(input: &std::path::Path) -> Option<PrimitiveModule> {
    match prim_relative(input)?.as_str() {
        "Agda/Primitive.agda" => Some(PrimitiveModule::IsAgdaPrimitive),
        "Agda/Primitive/Cubical.agda" => Some(PrimitiveModule::IsAgdaPrimitiveCubical),
        _ => None,
    }
}

/// The two constructors of `IsBuiltinModule` that satisfy `isPrimitiveModule`
/// (`Monad/Base/Types.hs:176`).
///
/// Upstream's enum has four constructors and this has two, because the two
/// that are missing are the ones its only consumer does not distinguish; see
/// [`primitive_module_kind`].
#[cfg(feature = "scope")]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum PrimitiveModule {
    /// `Agda.Primitive`.
    IsAgdaPrimitive,
    /// `Agda.Primitive.Cubical`.
    IsAgdaPrimitiveCubical,
}

#[cfg(feature = "scope")]
fn scope_check(
    inv: &Invocation,
    cmdline: &Invocation,
    importer_options: ImporterOptions,
    input: &std::path::Path,
    m: &ParsedModule,
) -> Result<Checked, Scoped> {
    use agda_syntax::scope::monad::{ScopeError, ScopeM};
    use agda_syntax::translation::concrete_to_abstract::scope_check_module;

    // `certifying`, not `new`: the resolver has to be able to read each module
    // it loads under that module's own `{-# OPTIONS #-}` and to compare them
    // with this file's.  `cmdline` rather than `inv` is load-bearing — see
    // `crate::imports::Certifying`.
    let mut imports = crate::imports::FileImports::certifying(
        &inv.agda.include_paths,
        input,
        &m.name,
        cmdline,
        importer_options,
    );
    let mut sm = ScopeM::new(&mut imports);
    // The file on the command line mints its names under **its own module's**
    // hash, exactly as `crate::imports::FileImports::load` does for a module
    // reached through an `import`.
    //
    // `ScopeM::new` defaults the supply to `ModuleNameHash::NONE`, which was
    // this build's only assignment for the top-level file, and that default is
    // what made a `NameId` depend on the command line: the same module got
    // `NONE` when it was checked and a different hash when it was imported, so
    // no interface written for it could ever be believed by an importing run —
    // and worse, `NONE` was shared with every *import's* names under the old
    // load-order counter, which starts its counters at 0 too.  See the note at
    // the hash's assignment in `crate::imports::FileImports::load`.
    //
    // `m.name` is the module name as the file declares it, which is the same
    // string an `import` of this module would spell and the same string
    // `FileImports::load` hashes.
    sm.supply = agda_syntax::abstract_syntax::name::NameIdSupply::new(
        agda_syntax::top_level_module_name::hash_dotted_module_name(&m.name.to_string()),
    );
    // `optSafe`, from the command line or from this file's own
    // `{-# OPTIONS --safe #-}`.  This is what makes the nicifier raise
    // `SafeFlagTerminating` and the rest of `unsafeDeclarationWarning`;
    // `crate::warnings` is what then makes them fatal.  Before both, an
    // in-file `--safe` had no effect whatsoever.
    sm.options.safe_mode = inv.agda.pragma_options.safe;
    // `isBuiltinModuleWithSafePostulates` for *this* file: the other half of
    // `checkAllowedAxiom`, and the other half of `niceDecls`'
    // `safeButNotBuiltin`, which is what lets the shipped
    // `Agda/Primitive/Cubical.agda` carry `COMPILE` pragmas under `--safe`.
    // See [`builtin_module_with_safe_postulates`].
    sm.options.builtin_module_with_safe_postulates = builtin_module_with_safe_postulates(input);
    // `importPrimitives` (`ConcreteToAbstract.hs:1593`) builds its using-list
    // from `optImportSorts`, `optProp` and `optTwoLevel`.
    // `concrete_to_abstract::read_options_pragmas` already reads all three off
    // the *file's* `{-# OPTIONS #-}` header; the *command line* had no path at
    // all, so `ragda --prop X.agda` did not bring `Prop` into scope while
    // `{-# OPTIONS --prop #-}` did.  The same three words, from
    // `RagdaOptions::option_words`, in the order they were given.
    for w in &inv.ragda.option_words {
        match w.as_str() {
            "--prop" => sm.options.prop = true,
            "--no-prop" => sm.options.prop = false,
            // `isTwoLevelEnabled` is `optTwoLevel || isJust optCubical`, and
            // `--cubical` is `Effect::Unhonoured(Stage::ScopeCheck)` in
            // `crate::options`, so a run that reaches here cannot have it.
            "--two-level" => sm.options.two_level = true,
            "--no-two-level" => sm.options.two_level = false,
            "--import-sorts" => sm.options.import_sorts = true,
            "--no-import-sorts" => sm.options.import_sorts = false,
            // The other conjunct of the `optImportSorts` accessor
            // (`Base.hs:432`), which `ScopeOptions::opt_import_sorts` applies.
            // Its twin over the file's own pragma is
            // `concrete_to_abstract::read_options_pragmas`.
            "--load-primitives" => sm.options.load_primitives = true,
            "--no-load-primitives" => sm.options.load_primitives = false,
            _ => {}
        }
    }
    let result = scope_check_module(&mut sm, m);
    let unresolved = std::mem::take(&mut sm.unresolved_imports);
    let warnings = std::mem::take(&mut sm.warnings);
    // `stInteractionPoints` after `toAbstract (TopLevel …)`.  Taken even when
    // the scope check *failed*: the points are only ever used to refuse, and a
    // failed scope check does not produce a `Checked` anyway.
    let interaction_points: Vec<agda_syntax::position::Range> = sm
        .interaction_points
        .iter()
        .map(|ip| ip.range.clone())
        .collect();
    // `clEnv e ^. eCall`: the frame the innermost failing scope check was
    // under.  Taken before `sm` goes, and meaningful only on the `Err` arm
    // below — a scope check that succeeded leaves it `None`.
    let error_call = sm.error_call.take();
    drop(sm);
    let failures = std::mem::take(&mut imports.failures);
    let imported = imports.take_imported();

    // The one load the *scope checker* asks for rather than the program:
    // `importPrimitives` probes for `Agda.Primitive` on every file, and when
    // it is not there it synthesises the sorts instead (see
    // `concrete_to_abstract::import_primitives`).  So its failure is already
    // compensated and must not count as a reason a name went missing — if it
    // did, then with no `Agda.Primitive` on the include path *every* scope
    // error would be excused and exit 86, and the 42 arm would be dead.
    //
    // A file that writes `open import Agda.Primitive` itself is unaffected:
    // that import goes through `scopeCheckImport`, which records it in
    // `ScopeM::unresolved_imports`, which is consulted separately.
    let blameable: Vec<(String, String)> = failures
        .iter()
        .filter(|(n, _)| n != "Agda.Primitive")
        .cloned()
        .collect();

    match result {
        Ok(info) => Ok(Checked {
            info,
            warnings,
            unresolved_imports: unresolved,
            import_failures: failures,
            imported,
            interaction_points,
        }),
        // Not a gap in the port: this file really is ill-scoped.
        Err(e) if !blames_the_port(&e, &unresolved, &blameable) => Err(Scoped::Rendered(
            with_fatal_warnings(
                inv,
                &warnings,
                scope_diagnostic(&e, error_call.as_ref()).to_string(),
            ),
        )),
        Err(ScopeError::Unsupported(_, what)) => Err(Scoped::Incomplete(format!(
            "{what} (agda_syntax::translation::concrete_to_abstract)"
        ))),
        Err(e) => Err(Scoped::Incomplete(format!(
            "{e}, but only because {}: an import that could not be loaded is \
             treated as an empty module (crate::imports)",
            why_unresolved(&unresolved, &blameable)
        ))),
    }
}

/// The warnings that are errors, printed *before* the error, as `agda` does.
///
/// `Agda.Main.runTCMPrettyErrors` (`src/full/Agda/Main.hs:461`):
///
/// ```haskell
/// `catchError` \err -> do
///   s2s <- prettyTCWarnings' =<< getAllWarningsOfTCErr err
///   s1  <- prettyError err
///   ANSI.putDocLn $ P.vsep $ s2s ++ [ s1 ]
/// ```
///
/// — every warning accumulated up to the error, then the error.  The port
/// returned from [`scope_check`] the moment the `ScopeError` was raised, so
/// the warnings the *nicifier* had already produced were dropped on the floor,
/// and [`fatal_warnings`] (which would have turned them into the exit-42
/// diagnostics `errorWarnings` says they are) never ran at all.
///
/// Measured on `~/agda/test/Fail`: five goldens — `Issue2862fun1`,
/// `Issue3448`, `Issue4435-1`, `Issue4435-record`, `Issue5592-safe` — print
/// `error: [MissingDefinitions]` and *then* `error: [ClashingDefinition]`,
/// and the port printed only the second.  A lone type signature really is a
/// `MissingDefinitions`, and the clash really is a clash; upstream reports
/// both, in that order, and now so does this.
///
/// Only the *scope* warnings are gathered here: the lexer's are still handled
/// by [`fatal_warnings`] on the success path, which is where they were being
/// handled before and where they can also see [`Checked`].
#[cfg(feature = "scope")]
fn with_fatal_warnings(
    inv: &Invocation,
    warnings: &[agda_syntax::scope::monad::ScopeWarning],
    error: String,
) -> String {
    let fatal = crate::warnings::fatal(warnings, &inv.agda.pragma_options);
    if fatal.is_empty() {
        return error;
    }
    let mut out: Vec<String> = fatal.iter().map(crate::warnings::render).collect();
    out.push(error);
    out.join("\n\n")
}

/// One line naming each import that could not be loaded, and why.
///
/// The reason matters: "no such file on the include path" is a missing `-i`,
/// while "…: Not in scope: x" is a gap in *this* port that happened to show up
/// one module away.  Without it every blocked file looks the same.
///
/// Direct imports first, because they are the ones the file names; a purely
/// transitive failure falls back to the resolver's own list.
#[cfg(feature = "scope")]
fn why_unresolved(
    unresolved: &[agda_syntax::concrete::name::QName],
    failures: &[(String, String)],
) -> String {
    let named = |name: String| match failures.iter().find(|(n, _)| *n == name) {
        Some((_, why)) => format!("{name} ({why})"),
        None => name,
    };
    if unresolved.is_empty() {
        return failures
            .iter()
            .map(|(n, why)| format!("{n} ({why}), imported indirectly,"))
            .collect::<Vec<_>>()
            .join(" and ");
    }
    unresolved
        .iter()
        .map(|q| named(q.to_string()))
        .collect::<Vec<_>>()
        .join(", ")
}

/// Is this error the port's fault rather than the program's?
///
/// Two cases, and no others: the scope checker said so itself
/// (`ScopeError::Unsupported`), or a name went missing because a module it
/// should have come from did.  Every other `ScopeError` is a genuine
/// rejection.
///
/// The second case looks at *both* lists, and the difference is load-bearing.
/// `unresolved` holds only this file's own `import`s; `failures` holds every
/// module anywhere in the transitive closure that [`crate::imports`] gave up
/// on.  A file that imports `B`, where `B` re-exports `C` and `C` is the one
/// that failed, is missing `C`'s names with an empty `unresolved` — and
/// calling that a diagnostic would be blaming the program for our gap one
/// module away.  Measured over `~/agda/test/Succeed`: 43 files.
///
/// It is still narrow in the other direction: only the errors an *absent*
/// module can cause.  A `ClashingDefinition` in a file that also imports
/// something is still a clash, so it still exits 42.
#[cfg(feature = "scope")]
fn blames_the_port(
    e: &agda_syntax::scope::monad::ScopeError,
    unresolved: &[agda_syntax::concrete::name::QName],
    failures: &[(String, String)],
) -> bool {
    use agda_syntax::scope::monad::ScopeError;
    match e {
        ScopeError::Unsupported(..) => true,
        ScopeError::NotInScope(_)
        | ScopeError::NoSuchModule(_)
        | ScopeError::AmbiguousName(..)
        | ScopeError::AmbiguousModule(..) => !unresolved.is_empty() || !failures.is_empty(),
        _ => false,
    }
}

/// A `ScopeError` as Agda prints it: `FILE:RANGE: error: [ErrorName]` and the
/// message.
///
/// The `ErrorName` is `ScopeError::name`, which is the upstream `TypeError`
/// constructor, so it matches the bracketed tag in `test/Fail/*.err`.  The
/// *body* is this port's own wording and is not expected to match upstream's
/// yet; that is a `Fail`-suite conformance job, not this one.
///
/// `call` is the `when scope checking …` trail — the frame
/// `ScopeM::error_call` recorded at the raise point, or `None`.  It is passed
/// through verbatim: nothing here reconstructs a frame the scope checker did
/// not record.
#[cfg(feature = "scope")]
fn scope_diagnostic(
    e: &agda_syntax::scope::monad::ScopeError,
    call: Option<&agda_syntax::scope::monad::ScopeCall>,
) -> Diagnostic {
    let location = report::src_range(&e.range()).map_or(Location::NoRange, Location::Range);
    Diagnostic::new(location, scope_error_name(e), e.to_string())
        .with_context(call.map(ToString::to_string))
}

/// The `ErrorName` a `ScopeError` prints under, with the *wrapper* variants
/// resolved to the constructor upstream actually names.
///
/// # Why this is not just [`ScopeError::name`]
///
/// Several `ScopeError` variants are envelopes around a structured payload
/// that upstream does **not** have a `TypeError` constructor for, or are
/// *parametrized* upstream where the port's variant is not.  Upstream's
/// `Agda.TypeChecking.Errors.Names.typeErrorName` unwraps each of them:
///
/// ```haskell
/// OperatorInformation _ _  err -> typeErrorName err
/// NicifierError            err -> NicifierError_ $ declarationExceptionName err
/// ```
///
/// and the import-directive and fixity checks raise the leaf constructor
/// (`DuplicateImports`, `RepeatedNamesInImportDirective`,
/// `MultipleFixityDecls`, `MultiplePolarityPragmas`) directly rather than any
/// wrapper at all — see `Agda.Syntax.Scope.Monad.applyImportDirectiveM` and
/// `Agda.Syntax.Concrete.Fixity.computeFixitiesAndPolarities`.
///
/// [`ScopeError::name`] returns the *envelope*'s name for all three, so the
/// port printed `[OperatorError]`, `[BadImportDirective]` and
/// `[MultipleFixityDecls]` where the golden names the leaf.  **No `.err` file
/// in `test/Fail` contains `[OperatorError]` or `[BadImportDirective]`** —
/// they are not upstream constructors — so every one of those was a
/// guaranteed mismatch.  This is a naming fix only: the verdict, the range
/// and the body are unchanged, and each arm below reports the constructor for
/// the payload that is actually present, not a guess.
///
/// It lives here, in the renderer, rather than in `agda-syntax`, because
/// PORTING.md rule 5 puts the `(ErrorName, Dialect)` catalogue in the
/// renderer, and because `ScopeError::name` is `agda-syntax`'s to change.
#[cfg(feature = "scope")]
fn scope_error_name(e: &agda_syntax::scope::monad::ScopeError) -> &'static str {
    use agda_syntax::concrete::fixity::FixityError;
    use agda_syntax::concrete::operators::OperatorError;
    use agda_syntax::scope::base::ImportDirectiveProblem as P;
    use agda_syntax::scope::monad::ScopeError;

    match e {
        // `OperatorInformation` is a wrapper upstream and `typeErrorName`
        // recurses through it; `LHSOrPatSyn` does *not* change the name
        // (`NoParseForLHS{} -> NoParseForLHS_`, unconditionally).
        ScopeError::OperatorError(_, err) => match **err {
            OperatorError::NoParseForApplication(..) => "NoParseForApplication",
            OperatorError::AmbiguousParseForApplication(..) => "AmbiguousParseForApplication",
            OperatorError::NoParseForLHS(..) => "NoParseForLHS",
            OperatorError::AmbiguousParseForLHS(..) => "AmbiguousParseForLHS",
        },
        // The two *error* members of `ImportDirectiveProblem`.  The rest are
        // warnings upstream and should never reach this arm; if one does,
        // naming the envelope is the honest answer rather than inventing a
        // constructor, and the case stays a mismatch rather than a false pass.
        ScopeError::BadImportDirective(_, p) => match **p {
            P::RepeatedNamesInImportDirective(..) => "RepeatedNamesInImportDirective",
            P::DuplicateImports(..) => "DuplicateImports",
            _ => "BadImportDirective",
        },
        ScopeError::FixityError(err) => match **err {
            FixityError::MultipleFixityDecls(..) => "MultipleFixityDecls",
            FixityError::MultiplePolarityPragmas(..) => "MultiplePolarityPragmas",
        },
        // `NicifierError` is the third envelope named in the doc comment
        // above, and the only one whose leaf name upstream *qualifies*:
        //
        //     errorNameString (NicifierError_ err) =
        //       "Syntax." ++ declarationExceptionNameString err
        //         -- Interaction/Options/Errors.hs:439
        //
        // So `[NicifierError]` is not a name Agda 2.9.0 can print, and the 30
        // `test/Fail` goldens for this group all read `[Syntax.<Leaf>]`.
        // `DeclarationException_::name` is already upstream's
        // `declarationExceptionNameString` (including its one special case,
        // `AmbiguousConstructorN_ -> "AmbiguousConstructor"`); the table below
        // is that function with the prefix applied, kept `&'static` so this
        // signature does not have to change.
        //
        // Every arm has a producer: each variant is raised by the nicifier
        // (`concrete/definitions/`), and each string is an `ErrorName` in
        // `agda-driver`'s transcription of upstream's `Errors.hs` table.
        ScopeError::NicifierError(err) => {
            use agda_syntax::concrete::definitions::errors::DeclarationException_ as D;
            match err.exception {
                D::MultipleEllipses(..) => "Syntax.MultipleEllipses",
                D::DuplicateDefinition(..) => "Syntax.DuplicateDefinition",
                D::DuplicateAnonDeclaration(..) => "Syntax.DuplicateAnonDeclaration",
                D::MissingWithClauses(..) => "Syntax.MissingWithClauses",
                D::WrongDefinition(..) => "Syntax.WrongDefinition",
                D::WrongContentBlock(..) => "Syntax.WrongContentBlock",
                D::AmbiguousFunClauses(..) => "Syntax.AmbiguousFunClauses",
                D::AmbiguousConstructor(..) => "Syntax.AmbiguousConstructor",
                D::InvalidMeasureMutual(..) => "Syntax.InvalidMeasureMutual",
                D::UnquoteDefRequiresSignature(..) => "Syntax.UnquoteDefRequiresSignature",
                D::BadMacroDef(..) => "Syntax.BadMacroDef",
                D::UnfoldingOutsideOpaque(..) => "Syntax.UnfoldingOutsideOpaque",
                D::OpaqueInMutual(..) => "Syntax.OpaqueInMutual",
                D::DisallowedInterleavedMutual(..) => "Syntax.DisallowedInterleavedMutual",
            }
        }
        // `MissingTypeSignature` is parametrized upstream, not generic:
        //
        //     MissingTypeSignature what -> MissingTypeSignature_ $
        //       missingTypeSignatureInfoName what      -- Errors/Names.hs
        //     MissingTypeSignature_ err -> "MissingTypeSignature." ++
        //       dataRecOrFunString err                 -- Errors.hs:445
        //
        // with `dataRecOrFunString` giving `Data`, `Record` or `Function`, so
        // bare `[MissingTypeSignature]` is again unprintable by Agda 2.9.0 and
        // all twelve goldens carry a suffix.
        //
        // The port has exactly **one** raise site, `to_abstract_decl`'s
        // `ND::NiceFunClause` arm, which is upstream's
        // `ConcreteToAbstract.hs:2024`, `MissingTypeSignature $
        // MissingFunctionSignature lhs`.  Upstream's other site (`:2561`,
        // `MissingDataSignature`/`MissingRecordSignature`) is *not* ported, so
        // `.Data` and `.Record` are deliberately absent here: a name with no
        // producer is the shape this project has been bitten by repeatedly.
        // The five goldens wanting them (`Issue4150b`, `Issue4150c`,
        // `Issue477`, `Issue477b`, `Issue2576MissingData`) stay misses, and
        // they reject under other names today anyway.
        ScopeError::MissingTypeSignature(_) => "MissingTypeSignature.Function",
        _ => e.name(),
    }
}

#[cfg(not(feature = "scope"))]
fn scope_check(
    _inv: &Invocation,
    _cmdline: &Invocation,
    _importer_options: ImporterOptions,
    _input: &std::path::Path,
    _m: &ParsedModule,
) -> Result<NoChecked, Scoped> {
    Err(Scoped::Missing)
}

/// Whatever the parse stage yields in this build: the real concrete `Module`,
/// or the uninhabited [`NoModule`].  Lets the scope stage have one signature.
#[cfg(feature = "parser")]
pub type ParsedModule = agda_syntax::concrete::Module;

#[cfg(not(feature = "parser"))]
pub type ParsedModule = NoModule;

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
) -> Result<(String, Vec<crate::dump::Line>, Layers), &'static str> {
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
    // The layers themselves go back to the caller as well as their rendering:
    // `parseLiterateWithComments` needs them, not their dump lines.
    Ok((literate::illiterate(&layers), lines, layers))
}

#[cfg(not(feature = "literate"))]
fn literate_layers(
    _contents: &str,
    _ext: &str,
    _md_only_agda_blocks: bool,
) -> Result<(String, Vec<crate::dump::Line>, Layers), &'static str> {
    Err(LITERATE_MISSING)
}

/// The literate layers of the input, as `literateProcessors` produced them.
///
/// Uninhabited without the `literate` feature, where [`literate_layers`]
/// always fails, so the `Some` arm of the caller's `match` is statically dead.
#[cfg(feature = "literate")]
type Layers = Vec<agda_syntax::parser::literate::Layer>;

#[cfg(not(feature = "literate"))]
type Layers = NoLayers;

#[cfg(not(feature = "literate"))]
pub enum NoLayers {}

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
/// the layers.  Only the *warning* half of `parseLiterateWithComments` is
/// wired up, in [`literate_overlaps`]; the woven token stream it also returns
/// has no consumer, because nothing downstream reads `TokTeX`/`TokMarkup`.
#[cfg(feature = "lexer")]
fn lex(code: &str, file: AbsolutePath) -> Result<Tokens, Lexed> {
    use agda_syntax::parser::grammar::tokens_parser;
    use agda_syntax::parser::lexer::Lexer;
    use agda_syntax::parser::monad::ParseFlags;

    let flags = ParseFlags {
        keep_comments: true,
    };
    tokens_parser(Lexer::new(src_file(file), code, flags))
        .map_err(|e| Lexed::Rendered(e.to_string()))
}

#[cfg(not(feature = "lexer"))]
fn lex(_code: &str, _file: AbsolutePath) -> Result<Tokens, Lexed> {
    Err(Lexed::Missing)
}

/// The token stream `tokensParser` produces.
///
/// Uninhabited without the `lexer` feature, where [`lex`] always fails.
#[cfg(feature = "lexer")]
type Tokens = Vec<agda_syntax::parser::tokens::Token>;

#[cfg(not(feature = "lexer"))]
type Tokens = NoTokens;

#[cfg(not(feature = "lexer"))]
pub enum NoTokens {}

/// `--dump-tokens`' rendering, split out of [`lex`] because the token stream
/// itself now has a second consumer.
#[cfg(feature = "lexer")]
fn token_lines(tokens: &Tokens) -> Vec<crate::dump::Line> {
    tokens
        .iter()
        .enumerate()
        .map(|(i, t)| crate::dump::token_line(i, t))
        .collect()
}

#[cfg(not(feature = "lexer"))]
fn token_lines(tokens: &Tokens) -> Vec<crate::dump::Line> {
    match *tokens {}
}

/// The `warning $ OverlappingTokensWarning` half of `parseLiterateWithComments`
/// (`Agda.Syntax.Parser`):
///
/// ```haskell
/// let (terms, overlaps) = interleaveRanges (map Left code) (map Right literate)
/// forM_ (map fst overlaps) $ \c ->
///   warning $ OverlappingTokensWarning { warnRange = f <$ getRangeWithoutFile c }
/// ```
///
/// `code` here is the already-lexed illiterated source, which [`lex`] produced
/// with `parseKeepComments = True` — `tokensParser`'s own `parseFlags`, and
/// the reason a `{- … -}` straddling two code blocks survives as one
/// `TokComment` whose interval covers the prose in between.  That is the
/// overlap; `OverlappingTokensWarning` is in `errorWarnings`
/// (`Agda.Interaction.Options.Warnings`), so it is fatal, and
/// `test/Fail/{Md,RsT,TeX}SpanningComment` are the three cases.
///
/// Empty for a non-literate file, where upstream runs no processor and
/// `parseLiterateWithComments` is never reached.
///
/// The woven token stream is dropped: nothing downstream of here reads
/// `TokTeX`/`TokMarkup`, and the parse stage re-lexes the illiterated code
/// with `moduleParser`'s own flags anyway.
#[cfg(all(feature = "lexer", feature = "literate", feature = "scope"))]
fn literate_overlaps(
    tokens: &Tokens,
    layers: Option<&Layers>,
    file: AbsolutePath,
) -> Vec<ParseWarn> {
    use agda_syntax::parser::literate::interleave_literate_tokens;
    use agda_syntax::parser::monad::ParseWarning;
    use agda_syntax::position::Range;
    use agda_syntax::scope::monad::ScopeWarning;

    let Some(layers) = layers else {
        return Vec::new();
    };
    let (_woven, overlaps) = interleave_literate_tokens(tokens.clone(), layers);
    if overlaps.is_empty() {
        return Vec::new();
    }
    // `warnRange = f <$ getRangeWithoutFile c`.  `interleaveRanges` compares
    // ranges without their file and this port's `Token`/`Layer` ranges carry
    // `SrcFile::NONE` accordingly, so the file has to be put back or the
    // warning prints with no `FILE:LINE.COL-LINE.COL:` header at all — which
    // is how `MdSpanningComment` first came out: right text, right exit code,
    // no location.
    let f = src_file(file);
    overlaps
        .into_iter()
        .map(|r| {
            let range = Range::from_intervals(f, r.intervals().to_vec());
            ScopeWarning::Parse(Box::new(ParseWarning::OverlappingTokensWarning { range }))
        })
        .collect()
}

#[cfg(not(all(feature = "lexer", feature = "literate", feature = "scope")))]
fn literate_overlaps(
    _tokens: &Tokens,
    _layers: Option<&Layers>,
    _file: AbsolutePath,
) -> Vec<ParseWarn> {
    Vec::new()
}

/// The warning type [`fatal_warnings`] consumes: upstream's `Warning`, of
/// which both `ParseWarning` and the scope checker's constructors are arms.
#[cfg(feature = "scope")]
type ParseWarn = agda_syntax::scope::monad::ScopeWarning;

/// Without the scope checker there is no warning sink at all, so the vector is
/// always empty and its element type uninhabited.
#[cfg(not(feature = "scope"))]
pub enum ParseWarn {}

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

    /// `classifyBuiltinModule_`, reconstructed from the path.
    ///
    /// The exemption is what stops `--safe` from rejecting `Agda.Primitive`,
    /// whose whole body is postulates, so both directions are pinned: the
    /// membership test *and* the `lib/prim` anchor, without which any file
    /// called `Agda/Primitive.agda` would be exempted.
    ///
    /// `TrustMe` and `Equality/Rewrite` are `builtinModulesWithUnsafe\
    /// Postulates`, so they are builtin modules that are **not** exempt; they
    /// are here to pin that the two lists were not merged.
    #[cfg(feature = "scope")]
    #[test]
    fn only_the_primitive_library_may_postulate_under_safe() {
        use std::path::Path;
        for p in [
            "/nix/store/x/share/agda/lib/prim/Agda/Primitive.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Primitive.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Primitive/Cubical.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Nat.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Cubical/Path.agda",
        ] {
            assert!(
                builtin_module_with_safe_postulates(Path::new(p)),
                "{p} is builtinModulesWithSafePostulates"
            );
        }
        for p in [
            // Not under a `lib/prim`: an ordinary user module that happens to
            // be spelled like a builtin one.
            "/tmp/Agda/Primitive.agda",
            "/home/u/work/Agda/Builtin/Nat.agda",
            // Under `lib/prim`, but in `builtinModulesWithUnsafePostulates`.
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/TrustMe.agda",
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/Equality/Rewrite.agda",
            // Under `lib/prim`, and in neither list.
            "/home/u/agda/src/data/lib/prim/Agda/Builtin/NoSuchThing.agda",
            // The corpus itself: a `test/Fail` case is never exempt.
            "/home/u/agda/test/Fail/SafeFlagPostulate.agda",
        ] {
            assert!(
                !builtin_module_with_safe_postulates(Path::new(p)),
                "{p} must not be exempt from SafeFlagPostulate"
            );
        }
    }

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

    /// `-W` no longer stops the lexer, and the gate it does meet is the one
    /// that runs *after* `fatal_warnings`.
    ///
    /// That ordering is the whole of `-W`'s soundness: a warning this build
    /// raises rejects the file at `fatal_warnings` and exits 42, and a warning
    /// it does not raise meets `gate(Stage::TypeCheck)` and exits 86.  Neither
    /// road reaches exit 0.  Checked on `agda/test/Succeed/Issue3187.flags`,
    /// which is `-Werror -Wignore`.
    #[test]
    fn the_options_gate_for_dash_w_is_the_type_check_one() {
        let i = inv(&["-Werror", "-Wignore", "--dump-tokens"]);
        let u = i
            .first_unhonoured_upto(Stage::TypeCheck)
            .expect("-W is recorded");
        assert_eq!(u.stage, Stage::TypeCheck);
        for early in [Stage::Read, Stage::Literate, Stage::Lex, Stage::Parse, Stage::ScopeCheck] {
            assert!(gate(&i, early).is_none(), "-W should not stop {early:?}");
        }
        assert!(gate(&i, Stage::TypeCheck).is_some());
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

    /* ---------------------------------------------------------------- */
    /* The scope stage                                                   */
    /* ---------------------------------------------------------------- */

    /// Scope-check a fixture the way [`run`] does.
    ///
    /// The input path is in a directory that does not exist, so the resolver
    /// has nothing to find and every `import` is unresolved — which is the
    /// case these tests are about.
    #[cfg(feature = "scope")]
    fn check(src: &str) -> Result<Checked, Scoped> {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        let i = inv(&["-i/nonexistent-ragda-scope-fixture"]);
        scope_check(
            &i,
            &i,
            Default::default(),
            std::path::Path::new("/nonexistent-ragda-scope-fixture/F.agda"),
            &m,
        )
    }

    #[cfg(feature = "scope")]
    #[test]
    fn a_well_scoped_file_produces_abstract_syntax() {
        let c = check("module M where\npostulate A : Set\n").expect("checks");
        assert!(!c.info.decls.is_empty());
        assert!(c.unresolved_imports.is_empty());
        let lines = crate::dump::ast_lines(&c);
        assert_eq!(lines[0].kind, "Module");
        assert!(
            lines.iter().any(|l| l.detail.contains("M.A")),
            "the resolved name should be in the dump: {lines:?}"
        );
    }

    /// The exit-code contract's sharp edge: a name that is really out of scope
    /// is a *diagnostic* (42), not an unimplemented stage (86).
    ///
    /// Also the regression test for the `Agda.Primitive` exemption in
    /// [`scope_check`]: `check` runs with no include path, so
    /// `importPrimitives`' probe fails on every fixture here.  Were that
    /// counted as a reason a name went missing, this test would see 86 and
    /// the 42 arm would be unreachable for anyone without the primitive
    /// library on disk.
    #[cfg(feature = "scope")]
    #[test]
    fn an_out_of_scope_name_is_a_diagnostic_and_not_an_unimplemented_stage() {
        match check("module M where\nf : Nope\nf = f\n") {
            Err(Scoped::Rendered(text)) => {
                assert!(text.contains("error: [NotInScope]"), "{text}");
                // One diagnostic, Agda-shaped: header line then the message.
                assert!(text.lines().count() >= 2, "{text}");
            }
            other => panic!(
                "expected a rendered diagnostic, got {}",
                match other {
                    Ok(_) => "a successful check".to_owned(),
                    Err(Scoped::Incomplete(d)) => format!("unimplemented: {d}"),
                    Err(Scoped::Missing) => "Missing".to_owned(),
                    Err(Scoped::Rendered(_)) => unreachable!(),
                }
            ),
        }
    }

    /// The other side of the same edge: a name that is missing only because an
    /// `import` could not be resolved must *not* be reported as a diagnostic,
    /// because Agda would have found it.  86, with the reason named.
    #[cfg(feature = "scope")]
    #[test]
    fn a_name_lost_to_an_unresolvable_import_is_not_a_diagnostic() {
        match check("module M where\nopen import Agda.Builtin.Nat\nx : Nat\nx = x\n") {
            Err(Scoped::Incomplete(detail)) => {
                assert!(detail.contains("Agda.Builtin.Nat"), "{detail}");
                // The marker is one line; see `unimplemented_line`.
                assert_eq!(detail.lines().count(), 1, "{detail}");
            }
            other => panic!(
                "expected Incomplete, got {}",
                match other {
                    Ok(_) => "a successful check",
                    Err(Scoped::Rendered(_)) => "a diagnostic",
                    Err(Scoped::Missing) => "Missing",
                    Err(Scoped::Incomplete(_)) => unreachable!(),
                }
            ),
        }
    }

    /// A clash is a clash even in a file that also imports something: the
    /// import escape hatch is narrow on purpose.
    #[cfg(feature = "scope")]
    #[test]
    fn an_unresolved_import_does_not_excuse_an_unrelated_error() {
        use agda_syntax::concrete::name::{simple_name, QName as CQName};
        use agda_syntax::scope::monad::ScopeError;
        let unresolved = vec![CQName::QName(simple_name("Whatever"))];
        let clash = ScopeError::ClashingModule(
            agda_syntax::abstract_syntax::name::ModuleName::none(),
            agda_syntax::abstract_syntax::name::ModuleName::none(),
        );
        assert!(!blames_the_port(&clash, &unresolved, &[]));
        assert!(!blames_the_port(&clash, &[], &[]));
        let missing = ScopeError::NotInScope(CQName::QName(simple_name("x")));
        assert!(blames_the_port(&missing, &unresolved, &[]));
        assert!(!blames_the_port(&missing, &[], &[]));
        assert!(blames_the_port(
            &ScopeError::Unsupported(agda_syntax::position::Range::None, "nope"),
            &[],
            &[]
        ));
        // A failure one module away, with nothing wrong with this file's own
        // imports, still blames the port.
        let indirect = [("C".to_owned(), "no such file".to_owned())];
        assert!(blames_the_port(&missing, &[], &indirect));
        assert!(!blames_the_port(&clash, &[], &indirect));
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

    /* ---------------------------------------------------------------- */
    /* spanAllowedBeforeModule                                          */
    /* ---------------------------------------------------------------- */

    /// Parse a fixture and ask [`declaration_precedes_top_level_module`]
    /// about it.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    fn precedes(src: &str) -> bool {
        use agda_syntax::parser::grammar::module_parser;
        use agda_syntax::parser::lexer::Lexer;
        let text = agda_utils::utf8::decode_text(src.as_bytes()).expect("valid UTF-8");
        let m = module_parser(Lexer::for_source(&text)).expect("the fixture parses");
        declaration_precedes_top_level_module(m.decls.as_ref())
    }

    /// The accept half.  A *named* top-level module is a singleton
    /// `[Module(_)]` just like the anonymous one the parser invents, so
    /// unwrapping unconditionally looked inside it, found `module Inner` with
    /// `postulate A` in front of it, and refused an ordinary file.  `agda`
    /// 2.9.0 exits 0 on all four of these.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    #[test]
    fn an_ordinary_nested_module_does_not_precede_the_header() {
        // The minimal probe: one declaration, then a nested module.
        assert!(!precedes(
            "module F where\n\
             postulate A : Set\n\
             module Inner where\n\
            \u{20}\u{20}postulate B : Set\n"
        ));
        // Nothing but the header.
        assert!(!precedes("module F where\npostulate A : Set\n"));
        // A form `spanAllowedBeforeModule` *does* allow, really before the
        // header.
        assert!(!precedes(
            "open import X\nmodule F where\npostulate A : Set\n"
        ));
        // A qualified header, i.e. `figure_out_top_level_module`'s case 1.
        assert!(!precedes(
            "module F.G where\n\
             postulate A : Set\n\
             module Inner where\n\
            \u{20}\u{20}postulate B : Set\n"
        ));
    }

    /// The reject half, and the one that must not be loosened:
    /// `~/agda/test/Fail/Issue1077`, whose golden is
    /// `[IllegalDeclarationBeforeTopLevelModule]`.
    #[cfg(all(feature = "scope", feature = "typecheck"))]
    #[test]
    fn a_declaration_really_before_the_header_still_precedes_it() {
        // `Fail/Issue1077` itself.
        assert!(precedes(
            "foo = Set\n\
             module Issue1077 where\n\
            \u{20}\u{20}bar = Set\n"
        ));
        // The same with a postulate, and with the stray declaration after an
        // allowed one.
        assert!(precedes("postulate A : Set\nmodule F where\n"));
        assert!(precedes(
            "open import X\npostulate A : Set\nmodule F where\n"
        ));
    }
}

/* -------------------------------------------------------------------------- */
/* What a certificate does *not* cover                                        */
/* -------------------------------------------------------------------------- */

/// The preconditions a `Verdict::Checked` is not on its own enough to
/// establish, because they are about the *file* and the type checker never
/// sees them.
///
/// # Why this exists, measured
///
/// `crate::typecheck`'s audit certifies the six post-passes `errorWarnings`
/// covers.  It says nothing about the front end, and it cannot: it is handed
/// `[A.Declaration]` and a `TCState`, and every obligation below has already
/// been discarded by the time either exists.  The first sweep with the success
/// arm wired put **49 of the 1849 `~/agda/test/Fail` cases at exit 0**, and
/// running the reference `agda` 2.9.0 over those same 49 with the same command
/// line separated them into two groups:
///
/// * **35 genuine wrong accepts** — `agda` exits 42 (or 120) on the same
///   invocation.  Every one is a front-end obligation this file now gates:
///   20 are modules whose *imports* were scope-checked and never type-checked,
///   8 turn on a pragma that is parsed and dropped, 5 on a module name that
///   does not match the file, and 4 on an `@flat`/`@tick`/`@lock` attribute
///   the parser accepts and the scope checker forgets.
/// * **14 harness artefacts** — `agda` 2.9.0 also exits 0 on them, because the
///   case's error only appears with the `.flags` file next to it and *neither*
///   `scripts/score.sh` nor `scripts/sweep-corpora.sh` applies one.
///   `Fail/Installed.flags` is `--library=standard-library`,
///   `Fail/Interaction-and-input-file.flags` is `--interaction`, and the
///   `.agda` beside each is nothing but `module X where`.  Those are not wrong
///   accepts by this binary and no gate here could catch them; they are a gap
///   in the *metric*, and both suites' `Fail` denominators are wrong by that
///   amount in the reference binary's favour too.
///
/// # The shape: a whitelist, not a blacklist
///
/// [`certifiable_decl`] names the declaration forms whose handling is
/// *complete*, and everything else is refused.  A blacklist would have to be
/// updated every time `agda_syntax::concrete::Declaration` gains a variant, and
/// would silently certify the new one until someone remembered; the `match`
/// below has no wildcard arm, so the same event is a compile error.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable(inv: &Invocation, file: &str, m: &ParsedModule, _c: &Checked) -> Result<(), String> {
    // ---- flags nothing acted on --------------------------------------------
    //
    // `gate` already stops a flag recorded as unhonoured at or before
    // `Stage::TypeCheck`.  That is the right test for "may this stage run"; it
    // is the wrong test for "is this answer the whole answer", because a flag
    // whose stage is *later* — a backend, `--interaction` — is still a flag
    // nothing acted on.  `Stage::Interaction` is the last stage, so this asks
    // the question for every flag the invocation carries, wherever it came
    // from: the command line or the file's own `OPTIONS` pragma, which
    // `file_options` has already folded in by the time this runs.
    if let Some(u) = inv.first_unhonoured_upto(Stage::Interaction) {
        return Err(format!(
            "{} is recorded as unhonoured at the {} stage, so this run did not \
             do everything it was asked to",
            u.flag,
            u.stage.name()
        ));
    }
    // ---- pragmas -----------------------------------------------------------
    //
    // `m.pragmas` is the `OPTIONS` pragmas *before* the header.
    //
    // This used to refuse **every** file with an `OPTIONS` pragma, on the
    // stated grounds that "only the flags in `crate::pragma`'s table are acted
    // on and the rest are dropped".  That was the right guard when nothing
    // downstream could read an option; it is now too wide, and its reason is
    // no longer true.  `crate::pragma::read` runs the whole pragma through
    // `agda-driver`'s `parsePragmaOptions` and `checkPragmaOptions`, and the
    // resulting record reaches `TCState::set_pragma_options`, so a flag in the
    // table is genuinely acted on.  A flag that is *not* obeyed is recorded in
    // `unhonoured` and caught by the check immediately above — which is a
    // strictly sharper test than "has a pragma", because it catches the same
    // flag on the command line too.
    //
    // What is left is the case that guard was really covering: a word that
    // reached neither the record nor `unhonoured`, so nothing can tell it was
    // asked for.  `crate::pragma::FileOptions::dropped` enumerates the three
    // ways in, and `Fail/UnknownWarning.agda` — which is
    // `{-# OPTIONS -W ThisWarningIsYetUnknown #-}` and nothing else — is one
    // of them: `-W` is not a `--long` option, so `pragma::unhonoured` cannot
    // see it, and that word is the whole distance between exit 42 and exit 0
    // for that file.
    if !inv.ragda.dropped_pragma_words.is_empty() {
        return Err(format!(
            "{} word(s) of this file's OPTIONS pragma(s) reached neither the \
             option record nor the unhonoured list, so nothing acted on them \
             and nothing can report them: {}",
            inv.ragda.dropped_pragma_words.len(),
            inv.ragda.dropped_pragma_words.join(" ")
        ));
    }

    // ---- imports -----------------------------------------------------------
    //
    // **Not here.**  `crate::imports::load` runs [`front_end_certifiable`]
    // over every module it loads, under that module's own `{-# OPTIONS #-}`,
    // and records the refusal on `crate::imports::Imported::refusal` — and
    // `crate::typecheck::verdict_in_cone` revokes the certificate for it,
    // *before* this function is ever called.  A second test on `c.imported`
    // here was written and taken out: it could not fire, because a cone with a
    // refusal in it never produces the `Verdict::Checked` whose arm calls
    // this, and a gate that cannot fire is a gate nobody maintains.
    //
    // The `D::Import` arm of [`certifiable_decl`] is what used to refuse an
    // import outright; see there for what discharged it and for the three
    // forms it still refuses.

    front_end_certifiable(file, m)
}

/// The half of [`certifiable`] that is a function of one parsed file alone:
/// its name, its header and its declarations.
///
/// Split out because it has a second caller. `crate::imports::load` runs it
/// over **every module it loads**, which is what makes an `import` certifiable
/// at all: `certifiable` itself is about an [`Invocation`], and an imported
/// module has none of its own — what it has is its own `{-# OPTIONS #-}`,
/// which `crate::imports` reads and turns into the same two checks
/// `certifiable` makes above (`dropped`, `unhonoured`) before calling this.
///
/// Nothing here reads the command line, and that is the property that makes
/// the split correct rather than convenient.
#[cfg(all(feature = "scope", feature = "typecheck"))]
pub(crate) fn front_end_certifiable(file: &str, m: &ParsedModule) -> Result<(), String> {
    // ---- the module name ---------------------------------------------------
    //
    // `Agda.Interaction.FindFile.checkModuleName`, which is not ported.  A
    // file whose name is not a legal module name, or whose module header names
    // something else, is `[ModuleNameDoesntMatchFileName]` or
    // `[ModuleNameUnexpected]` upstream -- and when the header is missing
    // altogether the parser *invents* `_`, so there is nothing downstream that
    // could notice.  `Fail/_.agda`, `Fail/_ __ _.agda`, `Fail/Issue.1947.agda`,
    // `Fail/Issue3257.tex.agda` and `Fail/ModuleNameDoesntMatchFileName.agda`
    // are the five cases, and they are exactly the two halves of the rule.
    let stem = file
        .rsplit('/')
        .next()
        .unwrap_or(file)
        .split('.')
        .next()
        .unwrap_or("");
    let base = file.rsplit('/').next().unwrap_or(file);
    // Everything after the first dot has to be an extension, or the *file
    // name* is not a module name however the header reads.
    let all_ext_dots = base
        .strip_prefix(stem)
        .is_some_and(|rest| matches!(rest, ".agda" | ".lagda") || rest.starts_with(".lagda."));
    if !all_ext_dots || !is_module_component(stem) {
        return Err(format!(
            "the file name {base} is not a module name, which \
             Agda.Interaction.FindFile.checkModuleName rejects and this build \
             does not check"
        ));
    }
    // `Module::name` is the *declared* name, and `_` exactly when the parser
    // inserted a top-level module because the file had no header.  In that
    // case `agda` derives the name from the file, which the test above has
    // just validated, and there is nothing left to compare — which is why
    // this is `!= "_"` and not an unconditional check.  Reading `m.name`
    // unconditionally was a real bug in the first draft: it refused 28 of the
    // 41 `Succeed` cases the arm had just started passing, every one of them
    // a perfectly ordinary headerless file.
    let declared = m.name.to_string();
    if declared != "_" {
        let last = declared.rsplit('.').next().unwrap_or(&declared);
        if last != stem {
            return Err(format!(
                "the top-level module is {declared} but the file is {base}; \
                 Agda.Interaction.FindFile.checkModuleName is not ported"
            ));
        }
    }

    // ---- declarations before the top-level module ---------------------------
    if declaration_precedes_top_level_module(m.decls.as_ref()) {
        return Err(
            "a declaration precedes the top-level module, which \
             spanAllowedBeforeModule does not allow and this build does \
             not report"
                .to_owned(),
        );
    }

    // ---- the declarations --------------------------------------------------
    for d in m.decls.iter() {
        certifiable_decl(d)?;
    }
    Ok(())
}

/// `Agda.Syntax.Concrete.spanAllowedBeforeModule`, asked of a whole parsed
/// file: only imports, module macros, `open`s and `OPTIONS`/`BUILTIN` pragmas
/// may precede the header, and anything else is
/// `[IllegalDeclarationBeforeTopLevelModule]`.
///
/// This build does not report that error — it silently *re-parents* the stray
/// declaration into the module it then invents, which is the exact confusion
/// `~/agda/test/Fail/Issue1077` was written about ("WAS: accepted, creating
/// modules Issue1077 and Issue1077.Issue1077").  So a file this returns `true`
/// for cannot be certified.
///
/// `ds` is [`ParsedModule::decls`], which *includes* the top-level `Module`,
/// so the prefix before it is what upstream's `span` returns.  Every form the
/// predicate allows is already refused by [`certifiable_decl`], so in practice
/// this fires whenever anything at all precedes the header; it is written as
/// upstream's own predicate rather than "the module must come first" so that
/// it stays correct if those forms are ever handled.
///
/// # The unwrapping, and why it is gated on anonymity
///
/// When a declaration *does* precede the header,
/// [`figure_out_top_level_module`](agda_syntax::parser::helpers::figure_out_top_level_module)'s
/// case 3 wraps the whole file in an anonymous `module _`, so `ds` is the
/// singleton `[Module(_)]` and the offending prefix is one level down.  That
/// unwrapping is needed, and missing it made this check vacuous.
///
/// It has to be **gated on the module being anonymous**, and leaving that out
/// refused eight otherwise-clean `Succeed` files (Issue1245, Issue165,
/// Issue168b, Issue318, Issue353, Issue553b, Issue892, OpenModuleShortHand).
/// An ordinary `module A where` with anything at all inside it is *also* a
/// singleton `[Module(_)]`, so the ungated version looked one level down into
/// `A`'s own body, found a nested `module B` with a declaration in front of
/// it, and read that as a declaration before the *top-level* header — which it
/// is not.  Case 3 is the only thing that invents a module and it always names
/// it `_`, so `is_underscore` is exactly the "the parser made this up" test.
///
/// Not unwrapping when we should would be a wrong *accept*, so: a **named**
/// top-level module reaches `ds` as `ds0 ++ [Module] ++ ds2`, where `ds0` is
/// whatever preceded the header — case 1's qualified-name split does not
/// filter it — so `ds` is a singleton exactly when `ds0` and `ds2` are both
/// empty, i.e. exactly when nothing precedes the header.  The residual
/// imprecision is in the safe direction: a user-written top-level
/// `module _ where` is unwrapped too and so held to the stricter rule, which
/// is why `Succeed/Issue1077` is still refused.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn declaration_precedes_top_level_module(ds: &[agda_syntax::concrete::Declaration]) -> bool {
    use agda_syntax::concrete::{Declaration as D, QName};
    let top: &[D] = match ds {
        [D::Module(_, md)] if matches!(&md.name, QName::QName(n) if n.is_underscore()) => {
            md.decls.as_ref()
        }
        ds => ds,
    };
    let Some(i) = top.iter().position(|d| matches!(d, D::Module(..))) else {
        return false;
    };
    top[..i]
        .iter()
        .any(|d| !agda_syntax::concrete::is_allowed_before_module(d))
}

/// Is `s` a single legal Agda module-name component?
///
/// Deliberately strict: ASCII letters, digits, `-` and `_`, not starting with
/// a digit, and not the anonymous-module marker `_`.  `Agda.Syntax.Concrete
/// .Name`'s real rule is wider (it is the lexer's `NameId`), so this
/// under-approximates, which is the direction a precondition on a success arm
/// has to err in.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn is_module_component(s: &str) -> bool {
    !s.is_empty()
        && s != "_"
        && !s.starts_with(|c: char| c.is_ascii_digit())
        && s.chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '_')
}

/// One concrete declaration, and whether this build handles it completely
/// enough for a module containing it to be certified.
///
/// The `match` has **no wildcard arm**: a new
/// `agda_syntax::concrete::Declaration` variant breaks this build rather than
/// being certified by default.
#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable_decl(d: &agda_syntax::concrete::Declaration) -> Result<(), String> {
    // HUNK import-as: `module_depth` counts the enclosing `module ... where`
    // blocks.  `m.decls` includes the file's own top-level module, so a
    // declaration written at the top level of the file is at depth 1 and one
    // inside a nested module is at depth 2 or more.  Only `D::Import` reads
    // it; see that arm.
    certifiable_decl_(d, 0)
}

#[cfg(all(feature = "scope", feature = "typecheck"))]
fn certifiable_decl_(
    d: &agda_syntax::concrete::Declaration,
    module_depth: u32,
) -> Result<(), String> {
    use agda_syntax::concrete::Declaration as D;

    /// The attributes the parser accepts and the scope checker drops.
    ///
    /// `@flat` lands in the modality's cohesion, `@tick` and `@lock` in the
    /// annotation, and `Agda.Syntax.Translation.ConcreteToAbstract` should be
    /// reporting `[AttributeKindNotEnabled]` for all three without the flag
    /// that enables them.  It does not, so `Fail/Issue4927-1` and
    /// `Fail/Issue5034-1` … `-4` checked clean.  Hiding is *not* part of the
    /// test: `{x : A}` is ordinary and fully handled.
    fn plain(info: &agda_syntax::common::ArgInfo) -> bool {
        info.modality == agda_syntax::common::default_modality()
            && info.annotation == agda_syntax::common::default_annotation()
    }
    fn each_at(
        ds: &[agda_syntax::concrete::Declaration],
        module_depth: u32,
    ) -> Result<(), String> {
        for d in ds {
            certifiable_decl_(d, module_depth)?;
        }
        Ok(())
    }
    let no = |what: &str| Err(format!("{what} is not fully handled by this build"));

    match d {
        D::TypeSig(t) => {
            if !plain(&t.info) {
                return no("a modality or lock attribute on a type signature");
            }
            if t.tactic.0.is_some() {
                return no("a tactic attribute");
            }
            Ok(())
        }
        D::FieldSig(f) => {
            if !plain(&f.ty.info) {
                return no("a modality or lock attribute on a field");
            }
            if f.tactic.0.is_some() {
                return no("a tactic attribute");
            }
            Ok(())
        }
        D::FunClause(f) => {
            if !plain(&f.info) {
                return no("a modality or lock attribute on a clause");
            }
            Ok(())
        }
        D::Field(_, ds) => each_at(ds, module_depth),
        D::Postulate(_, ds) => each_at(ds, module_depth),
        D::Mutual(_, ds)
        | D::InterleavedMutual(_, ds)
        | D::InstanceB(_, ds)
        | D::LoneConstructor(_, ds) => each_at(ds, module_depth),
        // `abstract` is *parsed and then ignored*.  `Defn::AbstractDefn`
        // exists and `rules::record`/`rules::data` set `IsAbstract`, but
        // nothing consults either: `conversion` unfolds an abstract definition
        // as if it were transparent, `rules::lhs` splits on an abstract
        // constructor, and the scope checker leaves an abstract constructor in
        // scope.  Measured, all five are `~/agda/test/Fail` cases that reached
        // exit 0: `Abstract` and `Issue546` are `[UnequalTypes]` (`Answer`
        // unfolded to `Bool` outside its block), `Issue2253` is
        // `[SplitOnAbstract]`, `Issue3744` and `AnonymousRecConstrAbstract`
        // are `[AbstractConstructorNotInScope]`.
        //
        // `ignoreAbstractMode` is upstream's switch for all of this and there
        // is no port of it, so an `abstract` block is a block whose *whole
        // point* this build does not implement.
        //
        // Re-checked at this tip and kept.  `crate::typecheck::audit`'s
        // `any_abstract` is the same refusal read off the signature, and its
        // own doc-comment says it is deliberately a *second* guard for one
        // hole rather than a replacement — so the audit does not discharge
        // this arm, it duplicates it.  What would discharge both: a port of
        // `ignoreAbstractMode`, plus `conversion` and `rules::lhs` consulting
        // `IsAbstract`; until then the five `~/agda/test/Fail` cases above are
        // the standing evidence.
        D::Abstract(..) => no("an abstract block"),
        D::Private(_, _, ds) => each_at(ds, module_depth),
        D::Data(_, x) => each_at(&x.constructors, module_depth),
        D::DataDef(_, x) => each_at(&x.constructors, module_depth),
        D::Record(_, x) => each_at(&x.decls, module_depth),
        D::RecordDef(_, x) => each_at(&x.decls, module_depth),
        D::Module(_, x) => each_at(&x.decls, module_depth + 1),
        // A forward declaration: `data D : Set` with the `data D where`
        // somewhere after it, or with no definition at all.
        //
        // This used to refuse outright, on the grounds that `agda` reports
        // `MissingDefinitions` for the lone case and this build does not.
        // **It does now, and in two places, neither of them here.**
        //
        // 1. The nicifier raises `DeclarationWarning_::MissingDefinitions`,
        //    which `crate::warnings` promotes: the name is in upstream's
        //    `errorWarnings`, so `fatal_warnings` turns it into exit 42.
        //    Measured on `module LoneSig where / data D : Set`, which this
        //    build rejects with `[MissingDefinitions]` — the same tag and the
        //    same text `agda` 2.9.0 prints.  `record R : Set` likewise.
        // 2. And on the signature, as a second guard: `checkAxiom` installs a
        //    `Defn::DataOrRecSig` and `check_data_def` / `check_rec_def`
        //    *re-register* the name when the definition arrives, so a
        //    `DataOrRecSig` still `live` at the end of the module is exactly a
        //    signature that never got its definition —
        //    `crate::typecheck::audit`'s coverage row refuses it by name
        //    ("was declared and never defined").
        //
        // Both of them see what the syntactic walk here cannot: this arm could
        // only ever ask "is there a `DataSig`", never "is there a `DataSig`
        // with no matching `DataDef`".
        //
        // Refusing here as well would not be a second guard for one hole, it
        // would be a refusal of the *discharged* case: `data D : Set` followed
        // by `data D where …` is the ordinary shape of a mutually recursive
        // datatype and there is nothing outstanding about it.
        D::DataSig(..) | D::RecordSig(..) => Ok(()),
        // Fixity is resolved by the parser and carries no obligation.
        D::Infix(_) => Ok(()),
        // `open M` for an `M` already in scope.  An `open import` is an
        // `Import`, which is refused below, so this can only name a module in
        // *this* file.
        //
        // # Re-checked, and still necessary
        //
        // The *type checker* has no stake in an `open`: upstream's
        // `Rules/Decl.hs` is `A.Open _ _ dir -> none $ checkImportDirective
        // dir` and `agda_tc::rules::decl`'s `A.Open` arm is the same `Ok(())`,
        // so an `open` puts nothing in the signature and leaves no post-pass
        // obligation for `crate::typecheck::audit` to miss.  Everything an
        // `open` can get wrong is in the scope checker, and most of it is
        // ported: `scope::monad::open_module` raises through `resolve_module`
        // (`NoSuchModule`, `AmbiguousModule`), through
        // `apply_import_directive_m` (`BadImportDirective`) and, for `open
        // public`, through `check_for_clashes`.
        //
        // One thing it got wrong, and it is the case this arm was written
        // for.  `~/agda/test/Fail/Issue8144Data` is
        //
        //     mutual
        //       data D : Set where
        //         c : D
        //       open D
        //
        // which the nicifier splits into `data D : Set` / `open D` / `data D
        // where c : D`, so the `open` runs while `D`'s *module* does not yet
        // exist; `agda` 2.9.0 reports `[NoSuchModule]` ("no module D in scope
        // ---but a data type of that name is in scope whose data module is
        // either not defined yet or hidden").  Measured with this arm loosened
        // and nothing else changed: **exit 0**.
        //
        // # What discharged it
        //
        // The deviation itself, which was in `concrete_to_abstract` and not
        // here.  Upstream's `scopeCheckDataOrRecSig`
        // (`ConcreteToAbstract.hs:2327`) binds only the *name*; it is
        // `scopeCheckDataDef` (`:2403`) and `scopeCheckRecDef` (`:2489`,
        // `:2511`) that `createModule`/`bindModule` the data module.  This
        // port did both at the signature, so `resolve_module` found a module
        // upstream would not have created yet.  The pair now lives at the two
        // definition sites, `Fail/Issue8144Data` is `[NoSuchModule]` again,
        // and `scripts/cert-oracle.sh` pins both directions: `RejOpenMutual`
        // is the file above, `AccOpenAfter` is the same `open D` *after* the
        // definition, and `AccOpenSigThenDef` is the forward-declared
        // `data D : Set` / `data D where` / `open D`, which is what breaks if
        // the module ends up in the wrong place.
        D::Open(..) => Ok(()),
        // `import M`, and `open import M`.  **No longer refused**, and what
        // discharged it is three separate pieces of evidence, none of which is
        // this arm.
        //
        //  1. **The cone is type-checked.**  `crate::typecheck::check_cone`'s
        //     `seed_decls` elaborates every imported module's declarations into
        //     the same `TCState`, and `audit`'s `live(st)` walks the *whole*
        //     signature, so positivity, coverage, termination, confluence,
        //     `fitsIn` and `checkSolvedMetas` cover an imported definition
        //     exactly as they cover a local one.  `RejConeTerm` is the pin.
        //  2. **Every imported module is checked under its own
        //     `{-# OPTIONS #-}`.**  `crate::imports::load` runs
        //     `crate::pragma::read` over the module it is about to scope-check,
        //     seeded from the *command line* and not from the importing file's
        //     pragma, and `check_cone_keeping_state` sets those options on the
        //     `TCState` for the span of that module's `seed_decls`.  Without
        //     this the whole cone was checked under the importing file's
        //     options, which is a wrong accept in both directions: an imported
        //     `--safe` module would have been checked without `--safe`, and an
        //     importer's `--type-in-type` would have leaked into an import that
        //     never asked for it.  `checkOptionsCompatible`
        //     (`Imports.hs:914`, `infectiveCoinfectiveOptions`) is ported in
        //     `crate::imports::options_compatible` and refuses the combinations
        //     upstream errors on.
        //  3. **`front_end_certifiable` runs over every loaded module.**  That
        //     is this whole `match`, the file-name check and
        //     `spanAllowedBeforeModule`, applied to the import's own concrete
        //     syntax — which is what catches a `{-# REWRITE #-}` or a
        //     `{-# TERMINATING #-}` inside an import, since
        //     `concrete_to_abstract::scope_check_pragma` silently drops every
        //     non-`BUILTIN` pragma and nothing downstream could tell.
        //     `RejConePragma` is the pin.
        //
        // The refusal itself has moved to `crate::typecheck::verdict_in_cone`,
        // which revokes the certificate when any module in the cone is
        // incomplete *or* carries a front-end refusal, and to the cone check in
        // `certifiable` above, which reports which module and why.  That is the
        // right home for it: it is a property of the cone, not of a
        // declaration, and a `D::Import` test could only ever see the imports
        // this file spells out — not the ones a *transitively* imported module
        // spells out, which are in the cone all the same.
        //
        // # Two premises of the old refusal, corrected by measurement
        //
        // It used to say honouring this took the `Succeed` exit-0 row from 144
        // to 0, on the grounds that `Agda.Primitive`'s header
        //
        //     {-# OPTIONS --cubical-compatible --safe --no-import-sorts
        //                 --no-sized-types --no-guardedness --no-irrelevance
        //                 --level-universe #-}
        //
        // is refused by this build and `importPrimitives` puts that module in
        // every file's cone.  **Both halves were false at this tip**: there is
        // no `importPrimitiveModules` here, so an import-free file never loads
        // `Agda.Primitive` at all and its exit code cannot move; and of the
        // seven flags on that line, `--safe`, `--no-import-sorts`,
        // `--no-irrelevance` and `--level-universe` have all since landed, so
        // the header is no longer refused wholesale.  A file with no imports
        // has an empty cone and is unaffected by any of this, which is why
        // opening the arm is monotone on `Succeed`.
        //
        // # The forms still refused, each pinned to the case that measured it
        //
        // Opening this arm exposes every gap in the scope checker that only
        // bites a file with an import, because the refusal was masking all of
        // them.  Eight `test/Fail` cases went to exit 0 in the first sweep
        // after it opened; `crate::imports` catches three of them
        // (`AmbiguousTopLevelModuleName`, `Issue6173`, `Issue7208` — see the
        // constants there) and these are the others.
        //
        //  * **`import M as N` — NO LONGER REFUSED.**  The line that stood
        //    here said `~/agda/test/Fail/Issue481` was two `as` clauses
        //    binding the same name with `[ShadowedModule]` unreported.  Both
        //    halves were wrong.  `Issue481` is `open import M as as as`,
        //    which has a module *argument* left over after the as-clause and
        //    so is refused by the `init_args` test below, not by any
        //    as-clause test; and nothing in `scopeCheckImport`'s as-branch
        //    checks for a clash in the first place — `bindModule` is
        //    `Map.insertWith (flip List1.union)`, which appends.
        //    `Issue481`'s `[ShadowedModule]` comes from `checkModuleMacro`
        //    on the *application*.  A plain `import M as N` is now scope
        //    checked (`concrete_to_abstract.rs`, the `HUNK import-as` block),
        //    and `scripts/import-as-oracle.sh` pins what it binds.
        //  * **`open import M args`.**  The shorthand that imports *and*
        //    applies a parameterised module.  `Fail/Issue481a` is the
        //    application followed by `module PM = Common.Issue481ParametrizedModule`,
        //    which is `[NoSuchModule]` upstream because applying the module
        //    takes its *name* out of scope; this build leaves it there.
        //  * **`import Agda.Primitive.Cubical`, written out by the file.**
        //    See the refusal itself for the three measured reasons.
        //
        //  HUNK prim-import: `import Agda.Primitive` — the *fibrant* one — is
        //  **no longer refused**.  The line that stood here named three
        //  unported errors, and on measurement the account was two-thirds
        //  wrong:
        //
        //    * `NeedOptionProp` and `NeedOptionTwoLevel` were real, and are
        //      now ported (`agda_tc::rules::term::univ_checks`, transcribing
        //      `univChecks` at all three of upstream's call sites).  Both
        //      goldens, `Fail/NeedOptionProp` and `Fail/NeedOptionTwoLevel`,
        //      now reach exit 42 with the golden's own tag.
        //    * `AmbiguousName` was **not** unported: `scope::monad`'s
        //      `try_resolve_name_` raises `IllegalAmbiguity` for the suffixed
        //      reading as well as the plain one.  What is incomplete is
        //      `ScopeM::sort_names`, the port's stand-in for
        //      `canHaveSuffixTest`, which `import_primitives` fills from the
        //      *implicit* using-list only.  The direction of that gap is
        //      over-rejection — a suffixed sort name that is not in the set
        //      is `NotInScope`, not silently resolved — except under
        //      `--no-import-sorts`, where the set is empty; that is what
        //      `Fail/AmbiguousSet1` and `Fail/AmbiguousSet1b` exercise, and
        //      both still *reject*, with a different tag, so neither is a
        //      wrong accept.
        //
        //  What the refusal was really masking, and what the message never
        //  named, is `checkSortOfSplitVar`'s **fibrant** arm: `Fail/Issue4951a`
        //  and `Fail/Issue4951b` went to exit 0 the moment it was lifted.
        //  That hole is not about this import at all — four lines with
        //  `--two-level` and no `Agda.Primitive` in them reproduce it — and it
        //  is now closed at `agda_tc::rules::lhs::check_fibrant_split`.
        //
        //  Note what this arm has never refused: the `importPrimitives` probe
        //  itself, which every file gets and which is where `Agda.Primitive`
        //  is in most cones.
        D::Import(i) => {
            use agda_syntax::concrete::ImportAs;
            use agda_syntax::translation::concrete_to_abstract::{
                parse_as_clause, AsClauseName,
            };
            // HUNK import-as: what used to be one refusal for "anything after
            // the module name" is now split by `parseAsClause`.  A well-formed
            // `as` clause with **no** module arguments before it is ported
            // (`concrete_to_abstract.rs`, the `HUNK import-as` block); the two
            // other shapes are not.
            match &i.as_or_args {
                // Never built by the parser; a well-formed clause either way.
                ImportAs::AsName(_) => {}
                ImportAs::RawOpenArgs(args) => {
                    let (init_args, clause) = parse_as_clause(args);
                    if matches!(clause, Some((_, AsClauseName::Illformed))) {
                        return no(
                            "an `as` clause whose right-hand side is not a \
                             simple name (upstream warns [IllformedAsClause] \
                             and checks the file with the clause discarded; \
                             that warning is not ported, so the file would be \
                             accepted with no record of it)",
                        );
                    }
                    if !init_args.is_empty() {
                        return no(
                            "`open import M args`, which applies a parameterised \
                             module (the module's own name stays in scope here \
                             where upstream takes it out, so a later reference to \
                             it is not NoSuchModule)",
                        );
                    }
                }
            }

            // HUNK import-as: the three import shapes that leave a definition
            // in the signature with **no concrete spelling at all**.
            //
            // `InstanceArguments.hs`'s `candidate` opens with
            // `ifNotM (isNameInScope q <$> getScope) (return Nothing)`: an
            // instance the current scope cannot name is not a candidate.  This
            // port has no scope in the type-checking environment, so it cannot
            // run that filter -- `instance_arguments::add_typed_instance`
            // says so, and already refuses a `private instance` for the same
            // reason.  What it could not see until `as` clauses worked is that
            // an *import* narrows the scope the same way, and then an instance
            // that upstream cannot see is a candidate here.
            //
            // Both cases are measured, and both went to **exit 0** at the tip
            // where `as` clauses first bound their alias:
            //
            //  * `~/agda/test/Fail/Issue4373` --
            //    `import Issue4373.A as A hiding (t)` with `t` the only
            //    instance of `A.T`.  `agda` 2.9.0: `[InstanceNoCandidate]`.
            //  * `~/agda/test/Fail/Issue1913b` -- `import ... as I` inside a
            //    nested `module _ where`, whose instance is then used after
            //    that module closes.  `agda` 2.9.0: `[InstanceNoCandidate]`.
            //
            // Three shapes, and the reasoning for each is about *reachability*,
            // not about the directive as such:
            //
            //  1. **A nested import.**  Whatever it binds -- the alias, or the
            //     qualified name via `bindQModule` -- is bound in the enclosing
            //     module's scope and gone when that module closes, while the
            //     definitions stay in the signature for the rest of the file.
            //  2. **`as _` without `open`.**  `whenNothing as` guards the
            //     `bindQModule` and the as-clause is present, so *nothing* is
            //     bound; with `open` the opened names are reachable, unless a
            //     directive removes them, which is case 3.
            //  3. **`using`/`hiding` on an import that does not `open`.**
            //     There the directive is applied to the module's **own scope**
            //     (`ConcreteToAbstract.hs:2676-2683`), so a name it removes has
            //     no spelling left -- not even `M.x`.  With `open` it is
            //     applied to the *opening* instead and the module keeps its
            //     full scope, which is why `open import M hiding (t)` is fine
            //     and `agda` accepts it: `M.t` still resolves.
            //
            // `renaming` alone is deliberately **not** here: every name it
            // touches keeps a spelling, the new one.
            {
                use agda_syntax::common::Using;
                let has_open =
                    matches!(i.open, agda_syntax::concrete::OpenShortHand::DoOpen(_));
                let restricts = matches!(i.directive.using, Using::Using(_))
                    || !i.directive.hiding.is_empty();
                let binds_a_module = match &i.as_or_args {
                    ImportAs::AsName(a) => {
                        !agda_syntax::concrete::name::IsNoName::is_no_name(&a.name)
                    }
                    ImportAs::RawOpenArgs(args) => !matches!(
                        parse_as_clause(args),
                        (_, Some((_, AsClauseName::Wildcard(_))))
                    ),
                };
                if module_depth >= 2 {
                    return no(
                        "an `import` inside a nested module (what it binds goes \
                         out of scope with that module while its definitions \
                         stay in the signature, and InstanceArguments.hs \
                         candidate's isNameInScope filter, which is what makes \
                         that difference visible, has no scope to consult here \
                         -- test/Fail/Issue1913b)",
                    );
                }
                if !binds_a_module && (!has_open || restricts) {
                    return no(
                        "`import M as _`, which binds no name for the module at \
                         all (its definitions are in the signature under no \
                         spelling, and InstanceArguments.hs candidate's \
                         isNameInScope filter has no scope to consult here)",
                    );
                }
                if !has_open && restricts {
                    return no(
                        "a `using`/`hiding` clause on an `import` that does not \
                         `open` (the directive is applied to the module's own \
                         scope, so a name it removes has no spelling left, and \
                         InstanceArguments.hs candidate's isNameInScope filter \
                         has no scope to consult here -- test/Fail/Issue4373)",
                    );
                }
            }
            // HUNK prim-import: `Agda.Primitive` itself is **no longer
            // refused**; `Agda.Primitive.Cubical` still is.  See the note at
            // the head of this arm for what was measured either way.
            if i.name.to_string().starts_with("Agda.Primitive.Cubical") {
                return no(
                    "an explicit import of Agda.Primitive.Cubical (it binds \
                     the interval and the `IsOne`/`Partial` kit, and three \
                     upstream errors that police them are unported: \
                     SplitError.NotADatatype for a split on I \
                     (test/Fail/NoSplitInterval), TriedToCopyConstrainedPrim \
                     for a module application that would copy primPOr \
                     (test/Fail/Issue2446), and checkIsCoFibrant's reading of \
                     IsOne in a Partial left-hand side \
                     (test/Fail/Issue8440) -- all three measured as exit 0 \
                     with this refusal lifted)",
                );
            }
            Ok(())
        }
        // `module M′ = M args`, and its `open M args` shorthand.
        //
        // Grouping this with `D::Import` was never the right *reason* — a
        // `ModuleMacro` applies a module that is already in scope, and how it
        // got there is a separate question that the cone check now answers on
        // its own — but the refusal itself has to stay, and the reason it has
        // to stay was measured here rather than inherited.
        //
        // What is now in place: `agda_tc::rules::decl::check_section_application`
        // is a transcription of `checkSectionApplication'` (telescope,
        // `checkModuleArity`, `checkArguments_`, `addSection'`,
        // `applySection`), `rules::record::record_module_telescope` stores a
        // record module's section at upstream's length so a record module
        // applies like any other, and `monad::signature`'s `copy_def` refuses
        // to copy a definition this build never made.
        //
        // What was not, until this tip: **a copy is a definition the
        // termination checker does not see through.**
        // `~/agda/test/Fail/Issue7751` is
        //
        //     module M (X : Set) where
        //       data X' : Set where
        //     Bad : Set
        //     open M Bad
        //     Bad = X'
        //
        // — `Bad` is defined as a copy of `M.X'` applied to `Bad`, which
        // `agda` 2.9.0 rejects as `[TerminationIssue]` naming the call `Bad`
        // at the module application itself.  Measured with this arm loosened
        // and nothing else changed: **exit 0**, and `-v1` showed the
        // termination row reading `ran`.
        //
        // # What discharged it
        //
        // Not a port of `TermCheck.hs` — the audit was reading manufactured
        // evidence and now does not.  `monad::signature::copy_def_` writes
        // `recursive: ClauseRecursive::NotRecursive` and `terminates:
        // Some(true)` into a copy as *literals*, and those are exactly the
        // fields `crate::typecheck::audit`'s `Ran` route reads; over a
        // signature containing a copy it was reading the copier's footprint
        // and calling it the termination checker's.  `termination_ran` now
        // returns `None` the moment it sees a `Definition::copy`, so
        // `audit::acyclic` gets its say — and `acyclic`'s `call_graph_roots`
        // *does* follow a `Datatype`'s `dataClause`, which is where this
        // cycle lives.  `Fail/Issue7751` is exit 42 again with the arm open,
        // and `scripts/cert-oracle.sh`'s `RejCopyTerm` (the same shape) and
        // `RejCopyTermFun` (the cycle through a copied *function*, so that a
        // `Defn::Datatype` special case would not pass) pin it.
        //
        // The cost is over-rejection, in the permitted direction: a module
        // containing a copy is now held to `acyclic`, which refuses *any*
        // cycle in the call graph rather than the ones the size-change
        // analysis would have refused.
        //
        // # `RecordModuleInstance` is no longer refused
        //
        // This row used to refuse `module M = R {{…}}` (and the `open R {{…}}`
        // the parser desugars into one) on the grounds that it "needs instance
        // search to find the record value".  Both halves of that reason are
        // now false.  Upstream's `checkSectionApplication'` equation for
        // `A.RecordModuleInstance` (`Rules/Decl.hs:1119`) calls no instance
        // machinery at all: it turns the record module's *last* section entry
        // into an instance binder and copies the definitions over that
        // telescope, leaving each later **use** of a copied name to create an
        // ordinary instance metavariable — which
        // `agda_tc::instance_arguments::find_instance`, a module that did not
        // exist when this row was written, then solves.
        //
        // `agda_tc::rules::decl::check_record_module_instance` is that
        // equation, transcribed, and it is the only thing standing here now.
        // It is not a loosening in the dangerous direction: it either does
        // upstream's work, raises `[ModuleArityMismatch]` where upstream does,
        // or stops at `refuse_short_record_section` — which is the guard that
        // the last section entry really is the record value, i.e. that the
        // binder being made an instance is the right one.
        D::ModuleMacro(..) => Ok(()),
        // A pragma.  `{-# BUILTIN #-}` is checked; nothing else is.
        //
        // This used to refuse every pragma, and for `{-# BUILTIN #-}` that is
        // out of date.  `agda_tc::rules::builtin` is a port of
        // `Rules/Builtin.hs`: `scope_check_pragma` emits an `A.Pragma` for a
        // `BUILTIN` (and is documented on why it must), `check_pragma` sends
        // it to `bind_builtin` / `bind_builtin_no_def`, and those **check the
        // named term against the builtin's own type** with `checkExpr` before
        // binding it, run upstream's `verify*` hooks equation for equation,
        // and raise `NotImplemented` for any builtin not in the table.  So a
        // `BUILTIN` pragma either did upstream's work or stopped the run at
        // exit 86; there is no third outcome and nothing is left outstanding.
        //
        // That claim was measured rather than assumed, and it cost one fix to
        // make true.  With this arm loosened,
        // `~/agda/test/Fail/Issue2386MonomorphicEquality` — a `{-# BUILTIN
        // EQUALITY #-}` for a *monomorphic* `_≡_`, which `agda` 2.9.0 rejects
        // with `[InvalidBuiltin]` — reached exit 0, because
        // `rules::builtin::bind_builtin_equality` had transcribed
        // `bindBuiltinEquality`'s `REFL` half and skipped its "polymorphic
        // relation" half (`Builtin.hs:726–739`). That block is ported now and
        // the case is exit 42 again. It is the shape of hazard this arm exists
        // to police: the pragma's *check* has to be complete, not merely
        // present.
        //
        // Everything else stays refused, in three families, because in all
        // three the pragma is *dropped* and nothing records that it was:
        //
        // * `scope_check_pragma` returns no `A.Declaration` for `REWRITE`,
        //   `STATIC`, `INJECTIVE`, `INLINE`, `NOT_PROJECTION_LIKE`, `OVERLAP`
        //   or `DISPLAY`, so `check_pragma`'s refusals for those are
        //   unreachable from source. A dropped `{-# REWRITE #-}` is unsound in
        //   the accepting direction the moment a proof leans on the equation,
        //   and the audit's confluence row cannot see it either: it reads
        //   `sigRewriteRules`, which the dropped pragma never wrote.
        //
        //   **`COMPILE` and `FOREIGN` are no longer in that list.** They were,
        //   with the note "discharging it means porting (1) resolve the name
        //   and (2) `isInModule currentModule` as warnings, and leaving (3)
        //   `addPragma` out with a note; it does **not** mean deleting the
        //   arm". That is what was done:
        //
        //     1. `scope_check_pragma` now runs upstream's
        //        `unambiguousConOrDef` and emits an `A.CompilePragma` /
        //        `A.ForeignPragma`, warning `NotInScope` or
        //        `PragmaCompileWrongName` and dropping the pragma exactly
        //        where upstream does. Both are benign, so `agda` exits 0 and
        //        so does this; both are promoted by name under `-Werror`, so a
        //        `-Werror` run rejects what `agda` rejects.
        //     2. `agda_tc::rules::decl::check_pragma` runs `isInModule
        //        currentModule` on the canonical name. Upstream's `else` is
        //        `uselessPragma`, a benign warning; `agda-tc` has no warning
        //        channel that reaches the driver, so that arm **refuses**
        //        (exit 86) rather than exiting 0 in silence. Over-rejection,
        //        which is the direction this build is allowed to be wrong in.
        //     3. `addPragma` / `addForeignCode` are left out: their only
        //        readers are `getUniqueCompilerPragma` and `getForeignCode`,
        //        both backend-only, and this build has no backend. A recorded
        //        pragma would be a field with no reader.
        //
        //   Measured against `agda` 2.9.0 before any of it was written, since
        //   that settles the design: with no backend loaded, `COMPILE JS`,
        //   `COMPILE GHC`, `COMPILE NoSuchBackend` and `FOREIGN NoSuchBackend`
        //   all exit 0 in silence. An unknown *backend* is neither an error
        //   nor a warning; only an unresolvable *name* warns, and still exits
        //   0. So this is not a loosening that could turn a rejection into an
        //   acceptance in the first place — `addPragma` has no validation at
        //   all — and what it buys is the prelude plus `Agda.Builtin.Bool`,
        //   `.Char`, `.Nat`, `.List`, `.String` and `.Unit`, which between
        //   them are upstream of every real Agda file.
        //
        //   **That last sentence stopped being true when the import cone
        //   landed, and the correction is the whole reason to read this
        //   paragraph.** Re-measured 2026-09-16, on the tip that has
        //   `check_cone_keeping_state` and `PrimitiveData::covered`, with this
        //   arm loosened to `CompilePragma(..) => Ok(())` and nothing else
        //   changed:
        //
        //     * `~/agda/test/Succeed` exit-0 goes **310 → 345**, gaining 35 and
        //       losing none. `Agda/Builtin/{Bool,Unit,Nat,List,IO}.agda` each
        //       carry a `{-# COMPILE JS #-}` or `{-# COMPILE GHC #-}`, so this
        //       arm refuses them, and `verdict_in_cone` revokes the certificate
        //       of *every module that transitively imports one* — which is
        //       essentially every corpus file. It is the largest single blocker
        //       on the `Succeed` corpus.
        //     * `~/agda/test/Fail` exit-0 goes **1 → 5**. That is four wrong
        //       accepts, and they are why the arm must stay shut:
        //       `Issue2580` (`[UnequalTerms]`, implicit absurd match),
        //       `Issue4631AsPatternShadowsConstructor` (`Bool !=< Set`),
        //       `LiteralTooBig` (`[LiteralTooBig]`) and
        //       `Issue1296` (`[SolvedButOpenHoles]`). Each imports
        //       `Agda.Builtin.Bool` or `Agda.Builtin.Nat` and is **today
        //       rejected for nothing but the `COMPILE` pragma in that import**
        //       — verified by hand: with the prim library on the include path
        //       `Issue2580`'s only complaint is this arm, one import away.
        //
        //   So the four are real holes in this build, masked by a guard that
        //   was never aimed at them. Opening the arm means closing them first;
        //   the order is not negotiable, because a wrong accept is the one
        //   unacceptable outcome.
        //
        //   **All four are closed, and the arm is open.** Each was a distinct
        //   pre-existing defect, and each reproduces on the unmodified
        //   baseline binary in a file that mentions no builtin at all:
        //
        //     * `Issue4631…` — `concrete_to_abstract`'s `C.AsP` arm bound the
        //       `@`-variable unconditionally, i.e. the pre-#4631 behaviour.
        //       Now `unambiguousConOrDef`'d, warning
        //       `AsPatternShadowsConstructorOrPatternSynonym` and dropping the
        //       binding, so the right-hand side is the *constructor*.
        //     * `Issue2580` — two bugs at once. `conversion::atom::both_absurd`
        //       had dropped upstream's `isAbsurdLambdaName` guard, so every
        //       user-written absurd match was "an absurd lambda" and two
        //       applications of one compared equal without their spines being
        //       looked at; and `positivity`'s `add_clause_arg_matches` saw no
        //       match in an absurd clause (this port's `rules::lhs` leaves a
        //       `VarP` where upstream splits), so the argument read `Unused`,
        //       hence `Nonvariant`, hence skipped by `compare_elims`. A/B
        //       tested: fixing either alone still accepts the repro.
        //     * `LiteralTooBig` — `expandLitPattern`'s `n > 20` and `n < 0`
        //       guards had nowhere to fire, because `rules::lhs` splits on the
        //       literal instead of expanding it. Ported in `split_arg`'s
        //       `LitP` arm.
        //     * `Issue1296` — an imported module with an interaction point is
        //       `[SolvedButOpenHoles]` upstream (`tcWarningsToError`), and
        //       nothing here asked. `imports::load` now refuses one.
        //
        //   Measured after all four, on the same tip: `Succeed` exit-0
        //   **323 → 363** and `Fail` exit-0 **2 → 2**, i.e. the 40 cases are
        //   collected and no wrong accept is.
        //
        // * `definitions::nice_pragma` drops `{-# POLARITY #-}` outright
        //   (`P::PolarityPragma(..) => Ok(Vec::new())`).
        // * the *attached* pragmas — `TERMINATING`, `NON_TERMINATING`,
        //   `NO_TERMINATION_CHECK`, `CATCHALL`, `NO_POSITIVITY_CHECK`,
        //   `NO_COVERAGE_CHECK`, `NO_UNIVERSE_CHECK`, `ETA`/`ETA_EQUALITY` —
        //   are consumed by the nicifier and folded into the following
        //   declaration. Each of them *switches off* one of the six post-passes
        //   the certificate is about, so certifying a module that carries one
        //   would be certifying the pass that the pragma just cancelled.
        // * an `{-# OPTIONS #-}` inside the module body is `uselessPragma`
        //   upstream — a warning naming the pragma — and this build prints no
        //   such warning, so it would be an exit 0 that is silent where `agda`
        //   is not. (`m.pragmas`, the pragmas *before* the header, are the ones
        //   `crate::pragma` acts on, and `certifiable` checks those above.)
        // * `{-# IMPOSSIBLE #-}` is an internal error upstream and silence
        //   here.
        D::Pragma(p) => match &**p {
            agda_syntax::concrete::Pragma::BuiltinPragma(..)
            | agda_syntax::concrete::Pragma::CompilePragma(..)
            | agda_syntax::concrete::Pragma::ForeignPragma(..) => Ok(()),
            // `{-# NO_POSITIVITY_CHECK #-}`, and only it of the attached
            // pragmas.
            //
            // The nicifier folds this one into the following `data`/`record`
            // and `check_positivity` honours it per definition, so the
            // typechecker already does the right thing; the certificate was the
            // only thing missing, and `Discharge::Cancelled` is now that
            // missing thing. The positivity row reports
            // `positivity_checked == false` as **cancelled by pragma** rather
            // than as `Ran`, so certifying such a module no longer claims a
            // check that did not happen.
            //
            // Measured 2026-09-26: `agda` exits **0** on
            // `{-# NO_POSITIVITY_CHECK #-}` over a genuinely non-positive
            // datatype, exits **42** on the same file under `--safe`
            // (`SafeFlagNoPositivityCheck`), and exits **42** without the
            // pragma.  ragda already matched the second and third; this arm is
            // the first.
            //
            // The other attached pragmas stay refused, and the reason is the
            // same one that used to apply here: each cancels a pass whose
            // ledger row cannot yet say so.  `NO_TERMINATION_CHECK` and
            // `TERMINATING` want a `Cancelled` on the termination row,
            // `NO_COVERAGE_CHECK` one on coverage, and neither has the
            // per-definition footprint `positivity_checked` provides.  Opening
            // them without that is the `terminates: Some(true)` shape again.
            agda_syntax::concrete::Pragma::NoPositivityCheckPragma(..) => Ok(()),
            // `{-# INLINE f #-}` / `NOINLINE`. Unlike the attached pragmas above it
            // cancels no post-pass: termination and coverage still run, on the
            // inlined shape, exactly as upstream's do. So there is no ledger row
            // it could make lie, and certifying a module carrying one is sound.
            // `checkPragma`'s arm is `rules::decl`'s `InlinePragma`.
            agda_syntax::concrete::Pragma::InlinePragma(..) => Ok(()),
            _ => no("a pragma other than BUILTIN, COMPILE or FOREIGN (the scope \
                     checker and the nicifier drop it, so nothing acts on it \
                     and nothing reports that nothing did)"),
        },
        // `syntax f x = …`.  The sibling of `D::Infix` above, and it goes the
        // same way for the same reason.
        //
        // A `syntax` declaration produces **no nice declaration** at all:
        // `concrete::definitions`' `D::Syntax(_) => Ok(Vec::new())` is
        // upstream's `niceDeclarations`, which likewise emits nothing for it.
        // So nothing of it reaches the scope checker, nothing reaches
        // `agda_tc`, there is no signature entry and there is no post-pass
        // obligation for `crate::typecheck::audit` to be unable to see.  Its
        // whole effect is on *parsing*: `concrete::fixity`'s
        // `fixities_and_polarities` folds it into the same `Fixities` map an
        // `infix` goes into (`Fixity_::new(Fixity::NONE, s.notation, …)`) and
        // the mixfix parser reads it from there.  If that were a certification
        // hazard, `D::Infix` would be one too.
        //
        // Everything a `syntax` declaration can get *wrong* is raised by that
        // machinery and is exit 42 today: `notation::mk_notation`'s errors,
        // `plus_fixities`' `MultipleFixityDecls` (`Fail/MultipleNotations`),
        // `UnknownNamesInFixityDecl` (`Fail/Issue1204`,
        // `Fail/UnknownNameInFixityDecl`) and the operator parser's
        // `ParseError` / `NoParseForApplication` / `AmbiguousParseForApplication`
        // (`Fail/SyntaxForOperators`, `Fail/NotationDoesNotUseAllBinders`,
        // `Fail/Issue308b`, `Fail/Issue309a`, `Fail/Issue394-1` … `-4`,
        // `Fail/Issue1129`, the fifteen `Fail/Issue1436-*`, …).
        //
        // Measured rather than argued, because that is what the other arms of
        // this match are held to: of the **46** `~/agda/test/Fail` cases that
        // contain a `syntax` declaration, 39 exit 42 and the other 7 exit 86
        // for an unrelated reason (an `abstract` block, idiom brackets, a
        // `quote` pattern, a tactic attribute, `--rewriting`, an unblocked
        // constraint).  **Not one of them is refused by this arm**, and this
        // arm can only change a file whose reported refusal it is — so
        // loosening it cannot move a `Fail` case.
        //
        // What is *not* claimed: that the notation this build installs parses
        // to the same term upstream's does.  A wrong notation is a
        // "checked a different program" hazard rather than an undischarged
        // obligation, it is the hazard `D::Infix` already carries, and the
        // only handle on it is the corpus — where the eight `Succeed` files
        // this frees all check here and are all accepted by real `agda` 2.9.0.
        D::Syntax(_) => Ok(()),
        D::PatternSyn(..) => no("a pattern synonym"),
        D::Macro(..) => no("a macro block"),
        // `variable x : A`.
        //
        // `agda_tc::rules::decl::check_generalize` is a transcription of
        // `Rules/Decl.hs`'s `checkGeneralize`, and `agda_tc::generalize` is
        // `TypeChecking/Generalize.hs`'s `generalizeType`.  A `variable`
        // reaches the signature as a real `Defn::GeneralizableVar`, which the
        // positivity and termination passes treat exactly as upstream does
        // (`DefPlan::Nothing`, and skipped by `TermCheck`) — an axiom with no
        // clauses has no call graph and no occurrences.
        //
        // What the generalisation *machinery* adds to the signature is the
        // `GeneralizeTel` record, its constructor and its field projections.
        // Those are marked exactly as upstream marks them — `recTerminates =
        // Just True`, `recMutual = Just []`, `_funTerminates = Just True`,
        // `_funMutual = Just []` — so no post-pass has an obligation left open
        // on them, which is the property this gate is about.
        //
        // Still refused elsewhere, not here: a generalisable variable in a
        // *module* telescope or a `data`/`record` signature
        // (`generalizeTelescope`, unported), a generalisation that would need
        // `pruneUnsolvedMetas`, and one with a pending constraint.  All three
        // are `NotImplemented` in `agda_tc::generalize`, i.e. exit 86 with a
        // named reason, which is what this arm would otherwise be duplicating.
        //
        // `each` rather than `Ok(())`: a `variable` block's body is a list of
        // `D::TypeSig`, so the `plain` test above applies to it unchanged.  It
        // has to: `~/agda/test/Fail/Issue4927-6` is nothing but
        //
        //     variable
        //       @♭ A : Set
        //
        // and `agda` 2.9.0 rejects it with `[AttributeKindNotEnabled]` because
        // `--cohesion` is off.  This build does not report that, so without
        // `each` the file reached **exit 0** the moment this arm was loosened —
        // measured, not argued.
        D::Generalize(_, ds) => each_at(ds, module_depth),
        // `primitive` blocks are certifiable since `Rules/Decl.hs`'s
        // `checkPrimitive` landed, and the reason is that every way for one to
        // be *not* fully handled already refuses somewhere else:
        //
        //  * a name that is not a `PrimitiveId` at all, or is one of the ten
        //    `builtinPrimitives` that must be spelled with a `BUILTIN` pragma:
        //    `NoSuchPrimitiveFunction`, exit 42, which is upstream's answer.
        //  * a `PrimitiveId` upstream has and `crate::primitive`'s table does
        //    not: `unimplemented`, exit 86, at the declaration.
        //  * a `PrimitiveId` this port declares but does not *compute*
        //    (`primTransp`, `primHComp`, `primComp`, the Glue family):
        //    `unimplemented`, exit 86, from `reduce.rs` the moment a reduction
        //    needs it.
        //
        // So there is no path on which a `primitive` block is accepted with
        // its meaning unimplemented — which is the only thing this gate is
        // for.  The per-signature checks below still apply: a primitive with
        // a modality or a tactic attribute is refused like any other type
        // signature, and `checkPrimitive` itself rejects a non-default
        // `ArgInfo` with `WrongArgInfoForPrimitive`.
        D::Primitive(_, ds) => each_at(ds, module_depth),
        D::UnquoteDecl(..) | D::UnquoteDef(..) | D::UnquoteData(..) => no("reflection"),
        D::Opaque(..) | D::Unfolding(..) => no("an opaque block"),
    }
}

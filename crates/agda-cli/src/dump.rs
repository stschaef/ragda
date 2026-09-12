//! `--dump-...`: line-oriented dumps of each pipeline stage.
//!
//! **None of these are Agda flags.**  They exist so that a single ported stage
//! can be diffed against the reference implementation across thousands of
//! files without waiting for the stages behind it.  `--dump-tokens` in
//! particular is the lexer's conformance oracle, so its format is a contract:
//! treat a change to it as a change to a golden-file format.
//!
//! # Format, version 1
//!
//! Every dump is UTF-8, LF-terminated, and looks like this:
//!
//! ```text
//! # ragda --dump-tokens v1
//! # file: /abs/path/File.agda
//! 0	1.1-1.7	TokKeyword	"module"
//! 1	1.8-1.9	TokId	"X"
//! 2	1.10-1.15	TokKeyword	"where"
//! 3	3.1-3.1	TokEOF	""
//! ```
//!
//! * Lines beginning with `#` are comments; `grep -v '^#'` leaves only data.
//! * Data lines have exactly four TAB-separated fields:
//!   index, range, kind, detail.  No field contains a TAB or a newline, so
//!   `cut -f3` and `sort`/`uniq -c` work, and `diff` is line-for-line.
//! * The range is always the full `LINE.COL-LINE.COL`, *never* abbreviated the
//!   way Agda's `prettyInterval` abbreviates it.  Abbreviation makes a diff
//!   depend on whether a token happens to span a line break, which is exactly
//!   the kind of noise a 10000-file diff does not need.  Positions count from
//!   1, and the end position is exclusive, as everywhere in
//!   `agda_syntax::position`.
//! * The kind is the Haskell constructor name verbatim (`TokKeyword`, not
//!   `Keyword`), so a dump can be read against `Agda/Syntax/Parser/Tokens.hs`.
//! * The detail is always quoted and escaped by [`escape`], even when it
//!   cannot contain anything interesting, so that every data line has the same
//!   shape.

// The dump format is TAB-separated, so the worked example above contains
// tabs, deliberately.
#![allow(clippy::tabs_in_doc_comments)]

use crate::report::LineCol;
use std::fmt::Write as _;

/// The format version, bumped whenever a data line's shape changes.
pub const FORMAT_VERSION: u32 = 1;

/// Escape a string for the detail field: printable ASCII and non-ASCII pass
/// through, everything that could break the line format does not.
///
/// Deliberately hand-written rather than `{:?}`: this is a golden-file format,
/// and it should not shift under us if `core`'s `Debug for str` changes which
/// code points it escapes.
pub fn escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// The two comment lines every dump starts with.
pub fn header(flag: &str, file: &str) -> String {
    format!("# ragda {flag} v{FORMAT_VERSION}\n# file: {file}\n")
}

/// One data line, before it is rendered.
///
/// The same record serves `--dump-tokens` and `--dump-literate`: they differ
/// only in what goes in `kind` (a `Tok...` constructor, or a `LayerRole`).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Line {
    pub index: usize,
    pub start: LineCol,
    pub end: LineCol,
    pub kind: String,
    pub detail: String,
}

impl Line {
    pub fn new(
        index: usize,
        start: LineCol,
        end: LineCol,
        kind: impl Into<String>,
        detail: &str,
    ) -> Line {
        Line {
            index,
            start,
            end,
            kind: kind.into(),
            detail: escape(detail),
        }
    }

    /// Render as `INDEX \t START-END \t KIND \t DETAIL`, without the newline.
    pub fn render(&self) -> String {
        format!(
            "{}\t{}-{}\t{}\t{}",
            self.index, self.start, self.end, self.kind, self.detail
        )
    }
}

/// Render a whole dump: header, then one line per entry.
pub fn render(flag: &str, file: &str, lines: &[Line]) -> String {
    render_with_notes(flag, file, &[], lines)
}

/// [`render`], with extra `#` comment lines between the header and the data.
///
/// Each note is emitted verbatim after a `# ` prefix, so it must be one line
/// and must not start the line itself.  Notes are comments in the format's
/// sense — `grep -v '^#'` removes them — so adding one never changes the data
/// a golden comparison sees.
pub fn render_with_notes(flag: &str, file: &str, notes: &[String], lines: &[Line]) -> String {
    let mut out = header(flag, file);
    for n in notes {
        out.push_str("# ");
        // Defensive: a note is documentation, and a stray newline in one would
        // silently forge a data line.
        out.push_str(&n.replace('\n', " "));
        out.push('\n');
    }
    for l in lines {
        out.push_str(&l.render());
        out.push('\n');
    }
    out
}

/* -------------------------------------------------------------------------- */
/* Conversions from the ported stages                                         */
/* -------------------------------------------------------------------------- */

/// The whole of a non-literate file, as the single `Code` layer that the
/// literate stage yields for it.
///
/// A plain `.agda` file goes through no literate processor at all in Agda
/// (`literateProcessors` only matches `.lagda*`), so this is exact, not an
/// approximation, and it works today without
/// `agda_syntax::parser::literate`.
pub fn whole_file_as_code_layer(contents: &str) -> Vec<Line> {
    vec![Line::new(
        0,
        LineCol::new(1, 1),
        end_of(contents),
        "Code",
        contents,
    )]
}

/// The position just past the last character of `s`, counting from 1.
/// `movePosByString` restricted to line and column.
///
/// # Deviation from `agda_syntax::position`
///
/// `Position::move_by` there gives `\t` a tab-stop rule (advance the column to
/// the next multiple of 8 plus 1).  `movePos` in Agda 2.9.0 does not: it has
/// exactly two cases, `\n` and everything else, so a tab advances the column by
/// one like any other character.  Column numbers in diagnostics are
/// user-visible, so we follow 2.9.0 here; `position.rs` should be reconciled to
/// match.
fn end_of(s: &str) -> LineCol {
    let mut line = 1u32;
    let mut col = 1u32;
    for c in s.chars() {
        if c == '\n' {
            line += 1;
            col = 1;
        } else {
            col += 1;
        }
    }
    LineCol { line, col }
}

/// Convert one token into a dump line.
///
/// The kind is the `Token` constructor name verbatim; the detail is the
/// token's own text where it has one (identifiers, strings, comments) and the
/// payload constructor's name where it does not (keywords, symbols), so that a
/// dump reads against `Agda/Syntax/Parser/Tokens.hs` without a decoder ring.
///
/// # Reconciliation note
///
/// This is the only place in `agda-cli` that matches on
/// `agda_syntax::parser::tokens::Token`.  It is written against the enum as it
/// stands, but it is behind the off-by-default `lexer` feature because
/// `agda-syntax` does not compile yet.
#[cfg(feature = "lexer")]
pub fn token_line(index: usize, tok: &agda_syntax::parser::tokens::Token) -> Line {
    use agda_syntax::parser::tokens::Token;

    let (kind, detail): (&'static str, String) = match tok {
        Token::TokKeyword(kw, _) => ("TokKeyword", format!("{kw:?}")),
        Token::TokId(_, s) => ("TokId", s.as_str().to_owned()),
        Token::TokQId(parts) => (
            "TokQId",
            parts.iter().map(|(_, s)| s.as_str()).collect::<String>(),
        ),
        Token::TokQual_(q) => ("TokQual", format!("{:?}", q.token)),
        Token::TokLiteral(l) => ("TokLiteral", format!("{l:?}")),
        Token::TokSymbol(sym, _) => ("TokSymbol", format!("{sym:?}")),
        Token::TokString(_, s) => ("TokString", s.clone()),
        Token::TokTeX(_, s) => ("TokTeX", s.clone()),
        Token::TokMarkup(_, s) => ("TokMarkup", s.clone()),
        Token::TokComment(_, s) => ("TokComment", s.clone()),
        Token::TokDummy => ("TokDummy", String::new()),
        Token::TokEOF(_) => ("TokEOF", String::new()),
    };
    Line::new(index, start_of(tok), end_of_range(tok), kind, &detail)
}

/// A token's start and end as the dump prints them.  A token with no range at
/// all (only `TokDummy`) gets `0.0-0.0`, which no real position can be.
#[cfg(any(feature = "lexer", feature = "parser"))]
fn start_of<T: agda_syntax::position::HasRange>(x: &T) -> LineCol {
    x.range()
        .start()
        .map_or(LineCol::new(0, 0), |p| LineCol::new(p.line, p.col))
}

#[cfg(any(feature = "lexer", feature = "parser"))]
fn end_of_range<T: agda_syntax::position::HasRange>(x: &T) -> LineCol {
    x.range()
        .end()
        .map_or(LineCol::new(0, 0), |p| LineCol::new(p.line, p.col))
}

/* -------------------------------------------------------------------------- */
/* Reading a constructor name off a `Debug` impl                              */
/* -------------------------------------------------------------------------- */

/// A [`std::fmt::Write`] sink that accepts at most `limit` bytes and then
/// makes every further write fail.
///
/// The dump's `kind` field is a constructor name, and for the concrete syntax
/// tree the cheapest way to obtain one without a 40-arm match per enum is to
/// read it off the derived `Debug`.  Formatting a whole `Declaration` to get
/// its first word would be absurd — a single top-level `data` declaration can
/// debug-print to megabytes — so the sink refuses everything past the head.
/// `write!` propagates the error, `Debug` gives up, and what was captured is
/// exactly the prefix we wanted.
// Reached only from `cst_lines`, which needs `--features parser`, and from the
// tests.  It is deliberately not behind that feature: the sink and the prefix
// extraction are the part of `--dump-cst` that can be tested today.
#[allow(dead_code)]
struct Head {
    out: String,
    limit: usize,
}

impl std::fmt::Write for Head {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        if self.out.len() >= self.limit {
            return Err(std::fmt::Error);
        }
        self.out.push_str(s);
        Ok(())
    }
}

/// The constructor name at the head of `x`'s derived `Debug` output.
///
/// `App(Range, ...)` gives `App`; a struct `Module { .. }` gives `Module`; a
/// unit variant gives itself.  Never reads more than 64 bytes of output, and
/// never panics: an unrecognisable shape yields the empty string, which shows
/// up in a dump as a blank `kind` field rather than as a crash.
#[allow(dead_code)] // See the note on `Head`.
pub fn debug_head<T: std::fmt::Debug + ?Sized>(x: &T) -> String {
    use std::fmt::Write as _;
    let mut head = Head {
        out: String::new(),
        limit: 64,
    };
    // The error is the sink's own back-pressure, not a failure.
    let _ = write!(head, "{x:?}");
    head.out
        .split(|c: char| !(c.is_alphanumeric() || c == '_'))
        .find(|w| !w.is_empty())
        .unwrap_or("")
        .to_owned()
}

/* -------------------------------------------------------------------------- */
/* The concrete syntax tree                                                   */
/* -------------------------------------------------------------------------- */

/// `--dump-cst`: the parsed module as one line per top-level pragma and
/// declaration.
///
/// Line 0 is the module itself: `kind` `Module`, `detail` the name
/// `figureOutTopLevelModule` settled on (`_` where the parser inserted one).
/// Then one line per top-level `OPTIONS` pragma, and one per declaration of
/// the module's *body*, with `kind` the `Declaration` constructor's name and
/// `detail` empty.
///
/// `Module::decls` is normally a single `Declaration::Module` wrapping
/// everything — `figureOutTopLevelModule` builds it that way — so listing it
/// verbatim would print one useless line.  We unwrap that one level, exactly
/// as `grammar.rs`'s own `top_decls` test helper does, and no further.
///
/// Deliberately shallow.  The dump format is a golden-file contract (see the
/// module docs), and a *flat* list of the body's declarations with exact
/// ranges is enough to diff our parse against Agda's tree shape across
/// thousands of files while the operator parser and the nicifier are still
/// moving; deeper nesting would bake a traversal order into the contract
/// before anything needs one.
#[cfg(feature = "parser")]
pub fn cst_lines(m: &agda_syntax::concrete::Module) -> Vec<Line> {
    use agda_syntax::concrete::Declaration;

    let body: &[Declaration] = match m.decls.as_ref() {
        [Declaration::Module(_, md)] => md.decls.as_ref(),
        ds => ds,
    };

    let mut out = vec![Line::new(
        0,
        start_of(&m.name),
        end_of_range(&m.name),
        "Module",
        &m.name.to_string(),
    )];
    for p in m.pragmas.iter() {
        out.push(Line::new(
            out.len(),
            start_of(p),
            end_of_range(p),
            debug_head(p),
            "",
        ));
    }
    for d in body {
        out.push(Line::new(
            out.len(),
            start_of(d),
            end_of_range(d),
            debug_head(d),
            "",
        ));
    }
    out
}

/// `--dump-cst` with the parser not linked in: statically unreachable, because
/// `pipeline::NoModule` is uninhabited.
#[cfg(not(feature = "parser"))]
pub fn cst_lines(m: &crate::pipeline::NoModule) -> Vec<Line> {
    match *m {}
}

/* -------------------------------------------------------------------------- */
/* The abstract syntax tree                                                   */
/* -------------------------------------------------------------------------- */

/// `--dump-ast`: the scope-checked module as one line per top-level abstract
/// declaration.
///
/// Deliberately the same shape as [`cst_lines`], so that the two dumps can be
/// read side by side: line 0 is the module — `kind` `Module`, `detail` the
/// `ModuleName` scope checking settled on, which is the *abstract* name and so
/// carries the `NameId`s — then one line per declaration of the module's body.
///
/// `TopLevelInfo::decls` is the declarations that preceded the top-level
/// module (`import`s and `open`s) followed by exactly one `Section` for the
/// module itself; we unwrap that `Section` one level, as `cst_lines` unwraps
/// the concrete `Declaration::Module`, and no further.  The declarations
/// before it keep their place, so an `open import` still shows up as a line of
/// its own.
///
/// Shallow for the same reason `cst_lines` is: the format is a golden-file
/// contract and a flat list with exact ranges is what a cross-implementation
/// diff needs.
#[cfg(feature = "scope")]
pub fn ast_lines(c: &crate::pipeline::Checked) -> Vec<Line> {
    use agda_syntax::abstract_syntax::Declaration;

    let decls: &[Declaration] = match c.info.decls.as_slice() {
        // The one `Section` the top-level module became, with nothing before
        // it: unwrap it, exactly as `cst_lines` unwraps its counterpart.
        [Declaration::Section(s)] => s.decls.as_ref(),
        ds => ds,
    };

    let name = c.info.module_name();
    let mut out = vec![Line::new(
        0,
        start_of(&name),
        end_of_range(&name),
        "Module",
        &name.to_string(),
    )];
    for d in decls {
        push_ast_line(&mut out, d);
    }
    out
}

/// One declaration, or — for the wrappers that carry no syntax of their own —
/// the declarations inside it.
///
/// `A.ScopedDecl` is not a declaration a user wrote: `scopeCheckDeclarations`
/// wraps every block in one to record the scope it was checked in, so a dump
/// that listed them would be a list of `ScopedDecl`s and nothing else.  We see
/// through them, and through them only; everything a user wrote gets exactly
/// one line.
#[cfg(feature = "scope")]
fn push_ast_line(out: &mut Vec<Line>, d: &agda_syntax::abstract_syntax::Declaration) {
    use agda_syntax::abstract_syntax::Declaration;
    match d {
        Declaration::ScopedDecl(s) => {
            for inner in s.decls.iter() {
                push_ast_line(out, inner);
            }
            return;
        }
        // The nicifier puts *every* definition in a mutual block, whether or
        // not the user wrote `mutual`, and gives the inserted ones
        // `MutualInfo::default()` -- `Range::None`.  Listing them would be a
        // dump of range-less `Mutual` lines with the declarations hidden
        // inside, so they are seen through too.
        Declaration::Mutual(m) => {
            for inner in m.decls.iter() {
                push_ast_line(out, inner);
            }
            return;
        }
        _ => {}
    }
    out.push(Line::new(
        out.len(),
        start_of(d),
        end_of_range(d),
        debug_head(d),
        &declared_name(d),
    ));
}

/// The name a declaration defines, fully qualified, or the empty string for
/// the few that define none.
///
/// This is the field that makes `--dump-ast` worth having next to
/// `--dump-cst`: the concrete dump can only echo what was written, whereas
/// this one prints the `QName` the scope checker *resolved* it to, so the
/// module path is visible and an unqualified name that was captured by the
/// wrong module shows up as a difference.
///
/// `Display for QName` prints the qualified concrete spelling, not the
/// `NameId`, so the dump does not shift when an unrelated change perturbs the
/// order names are minted in.
#[cfg(feature = "scope")]
fn declared_name(d: &agda_syntax::abstract_syntax::Declaration) -> String {
    use agda_syntax::abstract_syntax::Declaration as D;
    match d {
        D::Axiom(x) => x.name.to_string(),
        D::Generalize(x) => x.name.to_string(),
        D::Field(x) => x.name.to_string(),
        D::Primitive(x) => x.name.to_string(),
        D::Section(x) => x.name.to_string(),
        D::Apply(x) => x.name.to_string(),
        D::Import(x) => x.name.to_string(),
        D::Open(x) => x.name.to_string(),
        D::FunDef(x) => x.name.to_string(),
        D::DataSig(x) => x.name.to_string(),
        D::DataDef(x) => x.name.to_string(),
        D::RecSig(x) => x.name.to_string(),
        D::RecDef(x) => x.name.to_string(),
        D::PatternSynDef(x) => x.name.to_string(),
        D::UnquoteData(x) => x.name.to_string(),
        D::UnquoteDecl(x) => join_names(&x.names),
        D::UnquoteDef(x) => join_names(&x.names),
        D::UnfoldingDecl(x) => join_names(&x.names),
        // A pragma names nothing of its own; `Mutual` and `ScopedDecl` never
        // reach here (see [`push_ast_line`]).
        D::Pragma(_) | D::Mutual(_) | D::ScopedDecl(_) => String::new(),
    }
}

#[cfg(feature = "scope")]
fn join_names(ns: &[agda_syntax::abstract_syntax::name::QName]) -> String {
    ns.iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join(" ")
}

/// `--dump-ast` with the scope checker not linked in: statically unreachable,
/// because `pipeline::NoChecked` is uninhabited.
#[cfg(not(feature = "scope"))]
pub fn ast_lines(c: &crate::pipeline::NoChecked) -> Vec<Line> {
    match *c {}
}

/// The `#` comment lines `--dump-ast` puts under the header.
///
/// Only ever *caveats*, never data: a reader who strips comments gets the same
/// declarations either way.  They exist because a scope check done against an
/// incomplete scope is not the same answer as one done against the real one,
/// and a dump that did not say so would be quietly misleading.
#[cfg(feature = "scope")]
pub fn scope_notes(c: &crate::pipeline::Checked) -> Vec<String> {
    let mut notes = Vec::new();
    if !c.unresolved_imports.is_empty() {
        notes.push(format!(
            "note: {} unresolved import(s), treated as empty modules: {}",
            c.unresolved_imports.len(),
            c.unresolved_imports
                .iter()
                .map(|q| q.to_string())
                .collect::<Vec<_>>()
                .join(" ")
        ));
    }
    for (name, why) in &c.import_failures {
        notes.push(format!("note: could not load {name}: {why}"));
    }
    // Not "N scope warning(s), not rendered by this build" any more.  That
    // note was `docs/SOUNDNESS-AUDIT.md` §4's bug made visible: the warnings
    // it counted included the ones `errorWarnings` makes fatal, and counting
    // them was all that happened to them.  A dump is not a verdict, so this
    // still exits 0 — but it now says which warnings were raised, and which
    // of them would stop a run that went past `--dump-ast`.
    if !c.warnings.is_empty() {
        // The *default* options, deliberately: this note is about
        // `errorWarnings` membership, which is what is fatal whatever `-W` and
        // `--safe` say, and a dump reports the warnings rather than deciding
        // the run.
        let fatal = crate::warnings::fatal(&c.warnings, &crate::options::PragmaOptions::default());
        notes.push(format!(
            "note: {} scope warning(s): {}",
            c.warnings.len(),
            c.warnings
                .iter()
                .map(|w| crate::warnings::named(w).name)
                .collect::<Vec<_>>()
                .join(" ")
        ));
        if !fatal.is_empty() {
            notes.push(format!(
                "note: {} of them are in errorWarnings and are errors, not warnings: {}",
                fatal.len(),
                fatal.iter().map(|w| w.name).collect::<Vec<_>>().join(" ")
            ));
        }
        let unknown = crate::warnings::unclassified(&c.warnings);
        if !unknown.is_empty() {
            notes.push(format!(
                "note: {} warning(s) have no WarningName in this build, so no set \
                 can see them: {}",
                unknown.len(),
                unknown.join(" ")
            ));
        }
    }
    notes
}

#[cfg(not(feature = "scope"))]
pub fn scope_notes(c: &crate::pipeline::NoChecked) -> Vec<String> {
    match *c {}
}

/// Convert one literate layer into a dump line.  The kind is the `LayerRole`
/// constructor name.
#[cfg(feature = "literate")]
pub fn layer_line(index: usize, layer: &agda_syntax::parser::literate::Layer) -> Line {
    use agda_syntax::parser::literate::LayerRole;
    let kind = match layer.role {
        LayerRole::Markup => "Markup",
        LayerRole::Comment => "Comment",
        LayerRole::Code => "Code",
    };
    Line::new(
        index,
        LineCol::new(layer.interval.start.line, layer.interval.start.col),
        LineCol::new(layer.interval.end.line, layer.interval.end.col),
        kind,
        &layer.content,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escaping_keeps_lines_intact() {
        assert_eq!(escape("a\tb\nc"), "\"a\\tb\\nc\"");
        assert_eq!(escape("\"\\"), "\"\\\"\\\\\"");
        assert_eq!(escape("\u{1}"), "\"\\u{1}\"");
        // Non-ASCII is Agda's bread and butter and must survive verbatim.
        assert_eq!(escape("λ→"), "\"λ→\"");
        for s in ["a\tb", "x\ny", "\u{7f}"] {
            let e = escape(s);
            assert!(!e.contains('\t') && !e.contains('\n'));
        }
    }

    #[test]
    fn data_lines_have_four_fields() {
        let l = Line::new(
            3,
            LineCol::new(1, 1),
            LineCol::new(1, 7),
            "TokKeyword",
            "module",
        );
        assert_eq!(l.render(), "3\t1.1-1.7\tTokKeyword\t\"module\"");
        assert_eq!(l.render().split('\t').count(), 4);
    }

    #[test]
    fn ranges_are_never_abbreviated() {
        // Agda would print `11.1-6` here; a dump prints both positions.
        let l = Line::new(0, LineCol::new(11, 1), LineCol::new(11, 6), "TokId", "x");
        assert!(l.render().contains("11.1-11.6"));
    }

    #[test]
    fn header_is_greppable_out() {
        let out = render(
            "--dump-tokens",
            "/a/F.agda",
            &[Line::new(
                0,
                LineCol::new(1, 1),
                LineCol::new(1, 2),
                "TokId",
                "x",
            )],
        );
        let data: Vec<&str> = out.lines().filter(|l| !l.starts_with('#')).collect();
        assert_eq!(data, vec!["0\t1.1-1.2\tTokId\t\"x\""]);
        assert!(out.ends_with('\n'));
    }

    #[test]
    fn end_of_counts_lines_and_tab_stops() {
        assert_eq!(end_of(""), LineCol::new(1, 1));
        assert_eq!(end_of("ab"), LineCol::new(1, 3));
        assert_eq!(end_of("ab\n"), LineCol::new(2, 1));
        assert_eq!(end_of("ab\ncd"), LineCol::new(2, 3));
        // Agda 2.9.0's `movePos` has no tab-stop rule; see `end_of`.
        assert_eq!(end_of("\t"), LineCol::new(1, 2));
        assert_eq!(end_of("a\t"), LineCol::new(1, 3));
    }

    /// `debug_head` is how `--dump-cst` names a constructor, so it has to
    /// behave on the shapes `derive(Debug)` produces.
    #[test]
    fn debug_head_reads_the_constructor_name() {
        #[derive(Debug)]
        #[allow(dead_code)]
        enum E {
            Unit,
            Tuple(u32, &'static str),
            Struct { a: u32 },
        }
        assert_eq!(debug_head(&E::Unit), "Unit");
        assert_eq!(debug_head(&E::Tuple(1, "x")), "Tuple");
        assert_eq!(debug_head(&E::Struct { a: 1 }), "Struct");
        // A name with an underscore survives, as `Fixity_` and friends must.
        #[derive(Debug)]
        struct Fixity_;
        assert_eq!(debug_head(&Fixity_), "Fixity_");
    }

    /// The whole point of the bounded sink: a declaration whose `Debug` output
    /// is enormous must cost us 64 bytes, not all of it.
    #[test]
    fn debug_head_does_not_format_the_whole_value() {
        struct Huge;
        impl std::fmt::Debug for Huge {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, "Huge(")?;
                for _ in 0..1_000_000 {
                    write!(f, "x")?;
                }
                write!(f, ")")
            }
        }
        assert_eq!(debug_head(&Huge), "Huge");
    }

    #[test]
    fn debug_head_of_an_unnameable_shape_is_empty() {
        assert_eq!(debug_head(&[1u8, 2, 3][..]), "1");
        assert_eq!(debug_head(&()), "");
    }

    #[test]
    fn a_plain_file_is_one_code_layer() {
        let ls = whole_file_as_code_layer("module X where\n");
        assert_eq!(ls.len(), 1);
        assert_eq!(ls[0].kind, "Code");
        assert_eq!(ls[0].end, LineCol::new(2, 1));
    }
}

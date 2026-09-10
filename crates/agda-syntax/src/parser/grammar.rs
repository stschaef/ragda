//! Mirrors `Agda.Syntax.Parser.Parser` (`Parser.y`): the grammar of Agda.
//!
//! Ideally, ranges should be as precise as possible, to get messages that
//! emphasize precisely the faulting term(s) upon error.  However, interactive
//! highlighting is only applied at the end of each mutual block, and keywords
//! are only highlighted once (see `TypeChecking.Rules.Decl`).  So if the ranges
//! of two declarations interleave, one must ensure that keyword ranges are not
//! included in the intersection — otherwise they are uncoloured by the
//! interactive highlighting.  That is what the `KwRange`s below are for.
//!
//! # Deviation from the Haskell original
//!
//! Upstream this file is a Happy LALR grammar compiled by a build-time code
//! generator.  Here it is a **hand-written recursive-descent parser**, with a
//! precedence-climbing shape only where the grammar has one (the `Expr` /
//! `Expr1` / `Application` / `Expr3` ladder).  The reasons:
//!
//! * **Error messages.**  Happy's error reporting is a single `happyError =
//!   parseError ""`, which produces no message at all: `Pretty ParseError`
//!   then falls back to printing `errPrevToken ++ "<ERROR>"` and 30 characters
//!   of the remaining input.  Agda works around this in several places (the
//!   hand-written checks in `Helpers.hs` exist largely to produce a message
//!   where the grammar cannot).  A recursive-descent parser knows what it was
//!   looking for and can say so.
//! * **Incrementality.**  An explicit parser can be re-entered at a
//!   declaration boundary; an LALR table driver cannot without keeping the
//!   whole automaton state.  This is a prerequisite for the incremental
//!   re-checking we want later.
//! * **No build-time code generator**, and no generated 100k-entry table in
//!   the binary.
//!
//! The risk this trades for is that a hand-written parser accepts a subtly
//! *different* language.  Two things guard against that:
//!
//! 1. Every function below names the `Parser.y` non-terminal it implements,
//!    and the alternatives are transcribed in the order the grammar lists
//!    them.  A reader can diff the two.
//! 2. Where the grammar is ambiguous and Happy resolves the conflict by
//!    shifting (there are exactly seven, listed under `%expect 7` upstream),
//!    the corresponding decision here is written out and marked
//!    `SHIFT/REDUCE`.
//!
//! ## Where the ambiguity is deliberate
//!
//! Agda's grammar does **not** resolve operator precedence.  An application is
//! a flat [`Expr::RawApp`] of atoms; which of them are operator parts, and how
//! they associate, is decided much later by the mixfix operator parser, which
//! needs the scope to know the fixities.  Nothing here builds an
//! [`Expr::OpApp`], and nothing here looks at a [`crate::fixity::Fixity`].
//! The staging is reproduced exactly: this file produces `RawApp`, `Ident`,
//! `WithApp`, `HiddenArg`, `InstanceArg` and friends, and leaves them
//! unresolved.
//!
//! ## Interaction with the layout algorithm
//!
//! The lexer's layout algorithm inserts virtual braces (`vopen` / `vclose`)
//! and virtual semicolons (`vsemi`).  Two places need the parser to talk back
//! to it, exactly as upstream:
//!
//! * `close ::= vclose | error {% popBlock }` — a layout block may have to be
//!   closed by a parse error, as in `let x = e in e'`, where the lexer cannot
//!   know that the block ends before `in`.  [`Parser::close`] implements this:
//!   consume a `vclose` if there is one, otherwise pop the block.
//! * `beginImpDir` pushes the `imp_dir` lexer state so that `to` lexes as a
//!   keyword inside a `renaming` directive.  See [`Parser::to_keyword`] for
//!   how that is handled here without a lexer state push.
//!
//! Because the layout algorithm runs inside the lexer as tokens are produced,
//! the parser must not pull tokens past a point where it might have to
//! `popBlock`.  The lookahead buffer below is therefore only ever filled at
//! points documented as safe.
//!
//! # Required interface
//!
//! This module is written against modules that are being ported in parallel.
//! The exact shapes it assumes are:
//!
//! * [`TokenSource`] — implemented by the lexer (`crate::parser::lexer`).
//! * `crate::parser::tokens::{Token, Keyword, Symbol, QualifiableToken,
//!   QualifiedToken}` with the constructor spelling of `Tokens.hs`.
//! * `crate::parser::monad::{ParseError, ParseWarning, LexState}`.
//! * `crate::concrete::*` for `Expr`, `Declaration`, `Pattern`, ….
//! * `crate::common::*` for `Arg`, `NamedArg`, `Named`, `Hiding`, ….
//!
//! Every token inspection goes through the small `is_*` / `as_*` helpers in
//! the *Token utilities* section, so a mismatch in the token representation is
//! a handful of lines to fix rather than a thousand.

use crate::common::*;
use crate::concrete::attribute::Attr;
use crate::concrete::name::{Name, QName, simple_hole};
use crate::concrete::*;
use crate::fixity::{Associativity, Fixity, FixityLevel, PrecedenceLevel};
use crate::literal::Literal;
use crate::notation::{HoleName, RString, mk_notation};
use crate::parser::helpers::*;
use crate::parser::monad::{LexState, ParseError, ParseWarning};
use crate::parser::tokens::{Keyword, QualifiableToken, QualifiedToken, Symbol as Sym, Token};
use crate::position::{
    HasRange, Interval, Position, Range, SetRange, SrcFile, fuse_ranges, get_range,
};
use agda_utils::{List1, Symbol, intern};
use std::collections::VecDeque;

/* -------------------------------------------------------------------------- */
/* The lexer interface                                                        */
/* -------------------------------------------------------------------------- */

/// What the grammar needs from the lexer.
///
/// This is exactly the part of `Agda.Syntax.Parser.Monad` that `Parser.y`
/// touches: `%lexer { lexer }` pulls one token at a time, and the semantic
/// actions call `popBlock`, `pushLexState`, `openBracket`, `closeBracket`,
/// `parseWarning` and the `parseError` family.
///
/// Keeping it a trait means the grammar can be unit-tested against a list of
/// tokens without a lexer, which is what the tests at the bottom do.
pub trait TokenSource {
    /// `lexer`: the next token.  Returns `TokEOF` for ever at the end.
    ///
    /// The layout algorithm runs here, so the caller must not ask for a token
    /// it might not want (see the module docs).
    fn next_token(&mut self) -> Result<Token, ParseError>;

    /// `popBlock`: close the innermost layout block.  Errors with
    /// `"There is no layout block to close at this point."` if there is none.
    fn pop_block(&mut self) -> Result<(), ParseError>;

    /// `pushLexState`.
    fn push_lex_state(&mut self, s: LexState);

    /// `openBracket`.
    fn open_bracket(&mut self, tok: &Token) -> Result<Range, ParseError>;

    /// `closeBracket`.
    fn close_bracket(&mut self, tok: &Token) -> Result<Range, ParseError>;

    /// `parseWarning`.
    fn warn(&mut self, w: ParseWarning);

    /// `parseError msg`: an error at the position of the last token read,
    /// carrying the remaining input and the previous token for the fallback
    /// rendering.
    fn error(&mut self, msg: String) -> ParseError;

    /// `parseErrorAt pos msg`.
    fn error_at(&mut self, pos: Position, msg: String) -> ParseError;

    /// `parseSrcFile`.
    fn src_file(&self) -> SrcFile;

    /// `modify' \ st -> st { parseAttributes = a : parseAttributes st }`.
    fn record_attribute(&mut self, a: Attr);
}

/* -------------------------------------------------------------------------- */
/* The parser                                                                 */
/* -------------------------------------------------------------------------- */

/// The recursive-descent parser.
pub struct Parser<S: TokenSource> {
    src: S,
    /// Tokens pulled from the lexer but not yet consumed.
    ///
    /// Normally holds at most one token — Happy's single-token lookahead.  A
    /// handful of productions need two or three; each such place is marked
    /// `LOOKAHEAD` and argues why pre-lexing cannot change a layout decision
    /// there.
    ahead: VecDeque<Token>,
    /// `True` once the lexer has produced `TokEOF`.
    at_eof: bool,
}

impl<S: TokenSource> ParseCtx for Parser<S> {
    fn parse_error_msg(&mut self, msg: String) -> ParseError {
        self.src.error(msg)
    }
    fn parse_error_at_msg(&mut self, pos: Position, msg: String) -> ParseError {
        self.src.error_at(pos, msg)
    }
    fn parse_warning(&mut self, w: ParseWarning) {
        self.src.warn(w)
    }
    fn record_attribute(&mut self, a: Attr) {
        self.src.record_attribute(a)
    }
    fn src_file(&self) -> SrcFile {
        self.src.src_file()
    }
}

impl<S: TokenSource> BracketCtx for Parser<S> {
    fn open_bracket(&mut self, tok: &Token) -> ParseResult<Range> {
        self.src.open_bracket(tok)
    }
    fn close_bracket(&mut self, tok: &Token) -> ParseResult<Range> {
        self.src.close_bracket(tok)
    }
}

/* -------------------------------------------------------------------------- */
/* Token utilities                                                            */
/* -------------------------------------------------------------------------- */

/// The interval of a token, or `None` for the tokens that have none.
fn token_interval(t: &Token) -> Option<Interval> {
    match t {
        Token::TokKeyword(_, i)
        | Token::TokSymbol(_, i)
        | Token::TokId(i, _)
        | Token::TokString(i, _)
        | Token::TokTeX(i, _)
        | Token::TokMarkup(i, _)
        | Token::TokComment(i, _)
        | Token::TokEOF(i) => Some(*i),
        Token::TokQId(parts) => parts.first().map(|p| p.0),
        Token::TokQual_(q) => q.parts.first().map(|p| p.0).or(Some(q.keyword)),
        Token::TokLiteral(l) => l.range.to_interval(),
        Token::TokDummy => None,
    }
}

impl<S: TokenSource> Parser<S> {
    /// Build a parser over a token source.
    pub fn new(src: S) -> Parser<S> {
        Parser {
            src,
            ahead: VecDeque::new(),
            at_eof: false,
        }
    }

    /// Give the token source back.
    pub fn into_source(self) -> S {
        self.src
    }

    /// Fill the lookahead buffer to at least `n` tokens.
    fn fill(&mut self, n: usize) -> ParseResult<()> {
        while self.ahead.len() < n {
            if self.at_eof {
                // Repeat the EOF token; `TokEOF` is idempotent.
                let last = self
                    .ahead
                    .back()
                    .cloned()
                    .unwrap_or(Token::TokEOF(Interval::new(
                        Position::START,
                        Position::START,
                    )));
                self.ahead.push_back(last);
                continue;
            }
            let t = self.src.next_token()?;
            if matches!(t, Token::TokEOF(_)) {
                self.at_eof = true;
            }
            self.ahead.push_back(t);
        }
        Ok(())
    }

    /// The next token, without consuming it.
    fn peek(&mut self) -> ParseResult<&Token> {
        self.fill(1)?;
        Ok(&self.ahead[0])
    }

    /// The `n`th token of lookahead (`0` being [`Parser::peek`]).
    ///
    /// LOOKAHEAD: only used where the layout algorithm cannot be influenced by
    /// the parser between here and there; each call site says why.
    fn peek_at(&mut self, n: usize) -> ParseResult<&Token> {
        self.fill(n + 1)?;
        Ok(&self.ahead[n])
    }

    /// Consume and return the next token.
    fn advance(&mut self) -> ParseResult<Token> {
        self.fill(1)?;
        Ok(self.ahead.pop_front().expect("fill(1) guarantees a token"))
    }

    /// The range of the next token.
    fn peek_range(&mut self) -> ParseResult<Range> {
        let f = self.src.src_file();
        let t = self.peek()?;
        Ok(match token_interval(t) {
            Some(i) => Range::interval(f, i),
            None => Range::None,
        })
    }

    /// The position to report an error at: the start of the next token.
    fn here(&mut self) -> ParseResult<Option<Position>> {
        Ok(self.peek_range()?.start())
    }

    /// A parse error at the next token, with a message.
    fn fail<T>(&mut self, msg: impl Into<String>) -> ParseResult<T> {
        let p = self.here()?;
        parse_error_at(self, p, msg)
    }

    /// Happy's `happyError = parseError ""`: an error with no message, which
    /// the pretty printer renders as `<previous token><ERROR> <input>…`.
    ///
    /// Used where upstream would simply have no production to shift into, so
    /// that the golden `.err` files keep matching.
    fn fail_unexpected<T>(&mut self) -> ParseResult<T> {
        let e = self.src.error(String::new());
        Err(e)
    }

    /* --- token classification ------------------------------------------- */

    fn is_kw(t: &Token, k: Keyword) -> bool {
        matches!(t, Token::TokKeyword(k2, _) if *k2 == k)
    }

    fn is_sym(t: &Token, s: Sym) -> bool {
        matches!(t, Token::TokSymbol(s2, _) if *s2 == s)
    }

    /// Is the next token this keyword?
    fn at_kw(&mut self, k: Keyword) -> ParseResult<bool> {
        Ok(Self::is_kw(self.peek()?, k))
    }

    /// Is the next token this symbol?
    fn at_sym(&mut self, s: Sym) -> ParseResult<bool> {
        Ok(Self::is_sym(self.peek()?, s))
    }

    /// Consume the next token if it is this keyword; report its `KwRange`.
    fn try_kw(&mut self, k: Keyword) -> ParseResult<Option<Interval>> {
        if self.at_kw(k)? {
            match self.advance()? {
                Token::TokKeyword(_, i) => Ok(Some(i)),
                _ => unreachable!(),
            }
        } else {
            Ok(None)
        }
    }

    /// Consume the next token if it is this symbol.
    fn try_sym(&mut self, s: Sym) -> ParseResult<Option<Interval>> {
        if self.at_sym(s)? {
            match self.advance()? {
                Token::TokSymbol(_, i) => Ok(Some(i)),
                _ => unreachable!(),
            }
        } else {
            Ok(None)
        }
    }

    /// Consume this keyword or fail.
    fn expect_kw(&mut self, k: Keyword) -> ParseResult<Interval> {
        match self.try_kw(k)? {
            Some(i) => Ok(i),
            None => self.fail_unexpected(),
        }
    }

    /// Consume this symbol or fail.
    fn expect_sym(&mut self, s: Sym) -> ParseResult<Interval> {
        match self.try_sym(s)? {
            Some(i) => Ok(i),
            None => self.fail_unexpected(),
        }
    }

    /// The range of an interval in the file being parsed.
    fn r(&self, i: Interval) -> Range {
        Range::interval(self.src.src_file(), i)
    }

    /// `kwRange`.
    fn kwr(&self, i: Interval) -> KwRange {
        kw_range(&self.r(i))
    }

    /* --- the meta rules of Parser.y -------------------------------------- */

    /// `maybe_vclose ::= | vclose`.
    fn maybe_vclose(&mut self) -> ParseResult<()> {
        let _ = self.try_sym(Sym::SymCloseVirtualBrace)?;
        Ok(())
    }

    /// `close ::= vclose | error {% popBlock }`.
    ///
    /// A layout block might have to be closed by a parse error.  Example:
    /// `let x = e in e'`; the `let` starts a layout block which should end
    /// before the `in`.  The lexer does not know this, so there is no virtual
    /// close brace; when the parser sees the `in` there will be a parse error,
    /// and that is our cue to close the layout block.
    fn close(&mut self) -> ParseResult<()> {
        if self.try_sym(Sym::SymCloseVirtualBrace)?.is_some() {
            Ok(())
        } else {
            self.src.pop_block()
        }
    }

    /// `vopen`.
    fn vopen(&mut self) -> ParseResult<Interval> {
        self.expect_sym(Sym::SymOpenVirtualBrace)
    }

    /// `semi ::= ';' | vsemi`.
    ///
    /// You can use concrete semicolons in a layout block started with a
    /// virtual brace, so we do not have to distinguish between the two.  You
    /// cannot use a virtual semicolon in a block started by a concrete brace,
    /// but only because the lexer will not generate virtual semis there.
    fn try_semi(&mut self) -> ParseResult<Option<Interval>> {
        if let Some(i) = self.try_sym(Sym::SymSemi)? {
            return Ok(Some(i));
        }
        self.try_sym(Sym::SymVirtualSemi)
    }

    /// `beginImpDir`: enter the `imp_dir` lex state, where `to` is a keyword.
    ///
    /// # Deviation
    ///
    /// Upstream pushes the lexer state exactly one token before the `to`, so
    /// that `to` lexes as `KwTo` there and as an identifier everywhere else
    /// (issue #782: `toz` must stay one identifier, which is why the `imp_dir`
    /// state also lexes identifiers).  Rather than reach into the lexer, we
    /// accept `to` as a keyword *only* at the two positions where the grammar
    /// would have been in the `imp_dir` state, and reject the identifier `to`
    /// in the name position of a `renaming` item — which is what upstream's
    /// lexer state achieves.  `pushLexState` stays on [`TokenSource`] because
    /// nothing else needs it and a future literate-mode change might.
    fn begin_imp_dir(&mut self) {
        let _ = &self.src;
    }

    /// The `to` of a `renaming` directive.
    fn to_keyword(&mut self) -> ParseResult<Interval> {
        if let Some(i) = self.try_kw(Keyword::KwTo)? {
            return Ok(i);
        }
        // The lexer only produces `KwTo` in the `imp_dir` state; see
        // [`Parser::begin_imp_dir`].
        if let Token::TokId(i, s) = self.peek()? {
            if s.as_str() == "to" {
                let i = *i;
                let _ = self.advance()?;
                return Ok(i);
            }
        }
        self.fail_unexpected()
    }

    /* --- Unicode brackets ------------------------------------------------ */

    /// `"(|" ::= "i_(|" {% openBracket $1 }`.
    fn open_idiom(&mut self) -> ParseResult<Option<Range>> {
        let is = matches!(self.peek()?, Token::TokSymbol(Sym::SymOpenIdiomBracket(_), _));
        if !is {
            return Ok(None);
        }
        let t = self.advance()?;
        Ok(Some(self.src.open_bracket(&t)?))
    }

    /// `"|)" ::= "i_|)" {% closeBracket $1 }`.
    fn close_idiom(&mut self) -> ParseResult<Range> {
        let is = matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymCloseIdiomBracket(_), _)
        );
        if !is {
            return self.fail_unexpected();
        }
        let t = self.advance()?;
        self.src.close_bracket(&t)
    }

    /// `"{{" ::= "i_{{" {% openBracket $1 }`.
    fn try_open_double_brace(&mut self) -> ParseResult<Option<Range>> {
        let is = matches!(self.peek()?, Token::TokSymbol(Sym::SymDoubleOpenBrace(_), _));
        if !is {
            return Ok(None);
        }
        let t = self.advance()?;
        Ok(Some(self.src.open_bracket(&t)?))
    }

    /// `"}}" ::= "i_}}" | '}' '}'`.
    ///
    /// To support closing nested records without whitespace between the
    /// closing braces, as in `record {a = record{}}`, the lexer always turns
    /// `}` into single `'}'` tokens regardless of how many there are in a row.
    /// When looking for a closing brace we handle the Unicode version (lexed
    /// as one token) or *two* of the ASCII tokens; `closeTwoBraces` checks
    /// that they are adjacent in the source.
    ///
    /// LOOKAHEAD: two `'}'` tokens.  Safe: `}` never triggers a layout
    /// decision (the layout algorithm only looks at line starts and layout
    /// keywords), so pre-lexing the second one cannot change anything.
    fn close_double_brace(&mut self) -> ParseResult<Range> {
        if matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymDoubleCloseBrace(_), _)
        ) {
            let t = self.advance()?;
            return self.src.close_bracket(&t);
        }
        if Self::is_sym(self.peek()?, Sym::SymCloseBrace)
            && Self::is_sym(self.peek_at(1)?, Sym::SymCloseBrace)
        {
            let i1 = self.expect_sym(Sym::SymCloseBrace)?;
            let i2 = self.expect_sym(Sym::SymCloseBrace)?;
            return close_two_braces(self, i1, i2);
        }
        self.fail_unexpected()
    }

    /// Is the next token an opening double brace?
    fn at_open_double_brace(&mut self) -> ParseResult<bool> {
        Ok(matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymDoubleOpenBrace(_), _)
        ))
    }

    /// Is the next token a closing double brace (either spelling)?
    ///
    /// LOOKAHEAD: see [`Parser::close_double_brace`].
    fn at_close_double_brace(&mut self) -> ParseResult<bool> {
        if matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymDoubleCloseBrace(_), _)
        ) {
            return Ok(true);
        }
        Ok(Self::is_sym(self.peek()?, Sym::SymCloseBrace)
            && Self::is_sym(self.peek_at(1)?, Sym::SymCloseBrace))
    }

    /// `Q_(p) ::= p {% unqualifyToken $1 }`.
    fn qualified_token(&mut self) -> ParseResult<(QName, Range)> {
        let t = match self.advance()? {
            Token::TokQual_(q) => q,
            _ => return self.fail_unexpected(),
        };
        unqualify_token(self, &t)
    }
}

/* -------------------------------------------------------------------------- */
/* Helper rules                                                               */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `Float ::= literal`, restricted to numbers.  Used in fixity
    /// declarations.
    fn float(&mut self) -> ParseResult<Ranged<f64>> {
        let l = match self.peek()? {
            Token::TokLiteral(l) => l.clone(),
            _ => return self.fail_unexpected(),
        };
        let _ = self.advance()?;
        let d = match &l.thing {
            Literal::LitNat(i) => match i64::try_from(i.clone()) {
                Ok(i) => i as f64,
                Err(_) => return self.fail("Expected floating point number"),
            },
            Literal::LitFloat(d) => *d,
            _ => return self.fail("Expected floating point number"),
        };
        Ok(Ranged::new(l.range, d))
    }

    /* --- Names ----------------------------------------------------------- */

    /// `Id ::= id`.
    fn id(&mut self) -> ParseResult<Name> {
        match self.peek()? {
            Token::TokId(i, s) => {
                let (i, s) = (*i, *s);
                let _ = self.advance()?;
                mk_name(self, i, s.as_str())
            }
            _ => self.fail_unexpected(),
        }
    }

    /// Is the next token an `id`?
    fn at_id(&mut self) -> ParseResult<bool> {
        Ok(matches!(self.peek()?, Token::TokId(..)))
    }

    /// `SpaceIds ::= Id SpaceIds | Id`.
    fn space_ids(&mut self) -> ParseResult<List1<Name>> {
        let mut xs = vec![self.id()?];
        while self.at_id()? {
            xs.push(self.id()?);
        }
        Ok(List1::from_vec(xs).expect("SpaceIds: non-empty"))
    }

    /// `MaybeDottedId ::= '..' Id | '.' Id | Id`.
    fn maybe_dotted_id(&mut self) -> ParseResult<Arg<Name>> {
        if let Some(i) = self.try_sym(Sym::SymDotDot)? {
            let r = self.r(i);
            return Ok(default_shape_irrelevant_arg(&r, self.id()?));
        }
        if let Some(i) = self.try_sym(Sym::SymDot)? {
            let r = self.r(i);
            return Ok(default_irrelevant_arg(&r, self.id()?));
        }
        Ok(default_arg(self.id()?))
    }

    /// Does the next token start a `MaybeDottedId`?
    fn at_maybe_dotted_id(&mut self) -> ParseResult<bool> {
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..))
            || Self::is_sym(t, Sym::SymDot)
            || Self::is_sym(t, Sym::SymDotDot))
    }

    /// `MaybeDottedIds ::= MaybeDottedId MaybeDottedIds | MaybeDottedId`.
    fn maybe_dotted_ids(&mut self) -> ParseResult<List1<Arg<Name>>> {
        let mut xs = vec![self.maybe_dotted_id()?];
        while self.at_maybe_dotted_id()? {
            xs.push(self.maybe_dotted_id()?);
        }
        Ok(List1::from_vec(xs).expect("MaybeDottedIds: non-empty"))
    }

    /// `ArgIds`: a space separated list of one or more identifiers, some of
    /// which may be surrounded by braces or dotted.
    ///
    /// The grammar spells out sixteen alternatives; they are the cross product
    /// of {nothing, `.`, `..`} × {bare, `{ }`, `{{ }}`} plus the recursion, so
    /// they are folded into one loop here.  The dot and the braces may not be
    /// swapped: `.{x}` is allowed, `{.x}` is a `MaybeDottedId` inside braces.
    fn arg_ids(&mut self) -> ParseResult<List1<Arg<Name>>> {
        let mut out: Vec<Arg<Name>> = Vec::new();
        loop {
            let dot = if let Some(i) = self.try_sym(Sym::SymDot)? {
                Some((self.r(i), false))
            } else if let Some(i) = self.try_sym(Sym::SymDotDot)? {
                Some((self.r(i), true))
            } else {
                None
            };
            if self.at_open_double_brace()? {
                let _ = self.try_open_double_brace()?;
                let xs = self.dotted_or_plain_ids(dot.as_ref())?;
                let _ = self.close_double_brace()?;
                out.extend(xs.into_vec().into_iter().map(make_instance));
            } else if self.at_sym(Sym::SymOpenBrace)? {
                let _ = self.expect_sym(Sym::SymOpenBrace)?;
                let xs = self.dotted_or_plain_ids(dot.as_ref())?;
                let _ = self.expect_sym(Sym::SymCloseBrace)?;
                out.extend(xs.into_vec().into_iter().map(hide));
            } else {
                // A bare (possibly dotted) identifier; the dot we may already
                // have consumed belongs to it.
                let x = self.id()?;
                out.push(match &dot {
                    None => default_arg(x),
                    Some((r, false)) => default_irrelevant_arg(r, x),
                    Some((r, true)) => default_shape_irrelevant_arg(r, x),
                });
            }
            if !self.at_arg_id_start()? {
                break;
            }
        }
        Ok(List1::from_vec(out).expect("ArgIds: non-empty"))
    }

    /// The `SpaceIds` / `MaybeDottedIds` inside the braces of an `ArgIds`
    /// item: if the braces are already dotted, the contents are plain
    /// identifiers, otherwise each may be dotted itself.
    fn dotted_or_plain_ids(
        &mut self,
        dot: Option<&(Range, bool)>,
    ) -> ParseResult<List1<Arg<Name>>> {
        match dot {
            None => self.maybe_dotted_ids(),
            Some((r, shape)) => {
                let xs = self.space_ids()?;
                Ok(xs.map(|x| {
                    if *shape {
                        default_shape_irrelevant_arg(r, x)
                    } else {
                        default_irrelevant_arg(r, x)
                    }
                }))
            }
        }
    }

    fn at_arg_id_start(&mut self) -> ParseResult<bool> {
        if self.at_open_double_brace()? {
            return Ok(true);
        }
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..))
            || Self::is_sym(t, Sym::SymDot)
            || Self::is_sym(t, Sym::SymDotDot)
            || Self::is_sym(t, Sym::SymOpenBrace))
    }

    /// `ModalArgIds ::= Attributes ArgIds`.
    fn modal_arg_ids(&mut self) -> ParseResult<(TacticAttribute, List1<Arg<Name>>)> {
        let attrs = self.attributes()?;
        let xs = self.arg_ids()?;
        let tac = get_tactic_attr(&attrs);
        let mut out = Vec::with_capacity(xs.len());
        for x in xs {
            out.push(apply_attrs(self, &attrs, x)?);
        }
        Ok((tac, List1::from_vec(out).expect("ModalArgIds: non-empty")))
    }

    /// `Attribute ::= '@' ExprOrAttr`.
    ///
    /// Attributes are parsed as `@` followed by an atomic expression.  Unknown
    /// attributes cause a warning and are ignored.
    fn attribute(&mut self) -> ParseResult<Option<Attr>> {
        let at = self.expect_sym(Sym::SymAs)?;
        let e = self.expr_or_attr()?;
        let r = self.r(at).fuse(&e.range());
        to_attribute(self, r, &e)
    }

    /// `Attributes ::= | Attributes Attribute`.
    ///
    /// The result is in **reverse** order, as upstream.
    fn attributes(&mut self) -> ParseResult<Vec<Attr>> {
        let mut out: Vec<Attr> = Vec::new();
        while self.at_sym(Sym::SymAs)? {
            if let Some(a) = self.attribute()? {
                out.insert(0, a);
            }
        }
        Ok(out)
    }

    /// `Attributes1 ::= Attribute | Attributes1 Attribute`.
    fn attributes1(&mut self) -> ParseResult<Vec<Attr>> {
        if !self.at_sym(Sym::SymAs)? {
            return self.fail_unexpected();
        }
        self.attributes()
    }

    /// `QId ::= q_id | Id`.
    fn qid(&mut self) -> ParseResult<QName> {
        match self.peek()? {
            Token::TokQId(_) => {
                let parts = match self.advance()? {
                    Token::TokQId(p) => p,
                    _ => unreachable!(),
                };
                mk_qname(self, &parts)
            }
            Token::TokId(..) => Ok(QName::QName(self.id()?)),
            _ => self.fail_unexpected(),
        }
    }

    fn at_qid(&mut self) -> ParseResult<bool> {
        Ok(matches!(self.peek()?, Token::TokQId(_) | Token::TokId(..)))
    }

    /// `ModuleName ::= QId`.
    fn module_name(&mut self) -> ParseResult<QName> {
        self.qid()
    }

    /// `BId ::= Id | '_'`.
    fn bid(&mut self) -> ParseResult<Name> {
        if let Some(i) = self.try_sym(Sym::SymUnderscore)? {
            return Ok(simple_hole().set_range(self.r(i)));
        }
        self.id()
    }

    fn at_bid(&mut self) -> ParseResult<bool> {
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..)) || Self::is_sym(t, Sym::SymUnderscore))
    }

    /// `SpaceBIds ::= BId SpaceBIds | BId`.  Used in fixity declarations.
    fn space_bids(&mut self) -> ParseResult<List1<Name>> {
        let mut xs = vec![self.bid()?];
        while self.at_bid()? {
            xs.push(self.bid()?);
        }
        Ok(List1::from_vec(xs).expect("SpaceBIds: non-empty"))
    }

    /// `Strings ::= | string Strings`, and `PragmaStrings`, which is the same
    /// rule under a different name.
    fn strings(&mut self) -> ParseResult<Vec<(Interval, String)>> {
        let mut out = Vec::new();
        while matches!(self.peek()?, Token::TokString(..)) {
            match self.advance()? {
                Token::TokString(i, s) => out.push((i, s)),
                _ => unreachable!(),
            }
        }
        Ok(out)
    }

    /// One `string` token.
    fn string(&mut self) -> ParseResult<(Interval, String)> {
        match self.peek()? {
            Token::TokString(..) => match self.advance()? {
                Token::TokString(i, s) => Ok((i, s)),
                _ => unreachable!(),
            },
            _ => self.fail_unexpected(),
        }
    }

    /// `PragmaName ::= string`.
    fn pragma_name(&mut self) -> ParseResult<Name> {
        let (i, s) = self.string()?;
        mk_name(self, i, &s)
    }

    /// `PragmaQName ::= string`.  Issue #2125: the string may be qualified.
    fn pragma_qname(&mut self) -> ParseResult<QName> {
        let (i, s) = self.string()?;
        pragma_qname(self, i, &s)
    }

    /// `PragmaQNames ::= Strings`.
    fn pragma_qnames(&mut self) -> ParseResult<Vec<QName>> {
        let ss = self.strings()?;
        let mut out = Vec::with_capacity(ss.len());
        for (i, s) in ss {
            out.push(pragma_qname(self, i, &s)?);
        }
        Ok(out)
    }

    /// `PragmaQNames1 ::= PragmaQName PragmaQNames`.
    fn pragma_qnames1(&mut self) -> ParseResult<Vec<QName>> {
        let mut out = vec![self.pragma_qname()?];
        out.extend(self.pragma_qnames()?);
        Ok(out)
    }

    /// `ForeignCode ::= | string ForeignCode | '{-#' ForeignCode '#-}' ForeignCode`.
    fn foreign_code(&mut self) -> ParseResult<Vec<(Interval, String)>> {
        let mut out = Vec::new();
        loop {
            if matches!(self.peek()?, Token::TokString(..)) {
                out.push(self.string()?);
            } else if let Some(i) = self.try_sym(Sym::SymOpenPragma)? {
                out.push((i, "{-#".to_string()));
                out.extend(self.foreign_code()?);
                let j = self.expect_sym(Sym::SymClosePragma)?;
                out.push((j, "#-}".to_string()));
            } else {
                return Ok(out);
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Expressions (terms and types)                                              */
/* -------------------------------------------------------------------------- */

/// One element of an application-or-telescope sequence.
///
/// The LALR grammar has two separate non-terminals here — `Application3`
/// (a list of `Expr3`) and `Telescope1` (a list of `TypedBinding`) — and lets
/// the automaton decide between them by lookahead over the whole group.  A
/// recursive-descent parser cannot do that without unbounded backtracking, so
/// we parse each bracketed group once, keep enough information to be either,
/// and commit when we reach the `->` (or fail to).
enum Item {
    /// An `Expr3` (or, in tail position, an `Expr2`).
    Expr(Expr),
    /// A `TypedBinding`: `(x : A)`, `{x : A}`, `{{x : A}}`, `(let ds)`,
    /// `(open M ...)`, possibly with `.`/`..` and attributes.
    Binding(TypedBinding),
}

impl Item {
    fn range(&self) -> Range {
        match self {
            Item::Expr(e) => e.range(),
            Item::Binding(b) => b.range(),
        }
    }
}

/// Which bracket a [`Group`] was written with.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum GroupKind {
    /// `( … )`
    Paren,
    /// `{ … }`
    Brace,
    /// `{{ … }}`
    DoubleBrace,
}

/// A bracketed group, parsed before we know what it is.
struct Group {
    kind: GroupKind,
    open: Range,
    close: Range,
    /// The whole group, brackets included.
    range: Range,
    /// `Attributes1` written just inside the bracket, in reverse order.
    attrs: Vec<Attr>,
    body: GroupBody,
}

enum GroupBody {
    /// `()`, `{}`, `{{}}`.
    Empty,
    /// `(let ds)` or `(open M …)`.
    Let(List1<Declaration>),
    /// `(e)`: an `Expr4`.
    Expr(Expr),
    /// `(xs : A)`: binders and their type.
    Typed(Expr, Expr),
}

impl<S: TokenSource> Parser<S> {
    /* --- the top of the expression ladder -------------------------------- */

    /// `Expr`, i.e. function types.
    ///
    /// ```text
    /// Expr : TeleArrow Expr                      { Pi $1 $2 }
    ///      | Application3 '->' Expr              { Fun … }
    ///      | Attributes1 Application3 '->' Expr  { Fun … }
    ///      | Expr1 %prec LOWEST                  { $1 }
    /// ```
    ///
    /// `record_update` is the `recordUpdate` parameter of the parameterised
    /// productions: `false` turns `RecordUpdate` into the always-failing
    /// `NoRecordUpdate`, which is what the top level of a left-hand side uses
    /// to avoid a shift/reduce conflict between `record r where …` updates and
    /// `record R where` definitions.
    pub fn expr(&mut self, ru: bool) -> ParseResult<Expr> {
        let attrs = self.attributes()?;
        let items = self.application_items(ru, true, true)?;
        if let Some(arrow) = self.try_sym(Sym::SymArrow)? {
            let arrow = self.r(arrow);
            let body = self.expr(ru)?;
            // TeleArrow: every item has to be a typed binding, and there may
            // be no attributes (the grammar has no `Attributes1 TeleArrow`).
            if attrs.is_empty() && items.iter().all(|i| matches!(i, Item::Binding(_))) {
                let tel: Vec<TypedBinding> = items
                    .into_iter()
                    .map(|i| match i {
                        Item::Binding(b) => b,
                        Item::Expr(_) => unreachable!(),
                    })
                    .collect();
                let tel = List1::from_vec(tel).expect("TeleArrow: non-empty");
                return Ok(Expr::Pi(tel, Box::new(body)));
            }
            let dom_range = get_range(items.as_slice());
            let es = self.items_as_exprs(items)?;
            let dom = default_arg(raw_app(es));
            let dom = if attrs.is_empty() {
                dom
            } else {
                apply_attrs_drop_tactic(self, &attrs, dom)?
            };
            let r = fuse_ranges([
                get_range(attrs.as_slice()),
                dom_range,
                arrow,
                body.range(),
            ]);
            return Ok(Expr::Fun(r, dom, Box::new(body)));
        }
        if !attrs.is_empty() {
            // `Attributes1 Application3` is only a production when followed by
            // `->`.
            return self.fail_unexpected();
        }
        let e = {
            let es = self.items_as_exprs(items)?;
            raw_app(es)
        };
        self.expr1_tail(ru, e)
    }

    /// The `|`-chain of `Expr1 ::= UnnamedWithExprs`, given the first
    /// application.
    fn expr1_tail(&mut self, ru: bool, first: Expr) -> ParseResult<Expr> {
        if !self.at_sym(Sym::SymBar)? {
            return Ok(first);
        }
        let mut rest: Vec<Expr> = Vec::new();
        while self.try_sym(Sym::SymBar)?.is_some() {
            let items = self.application_items(ru, false, true)?;
            let es = self.items_as_exprs(items)?;
            rest.push(raw_app(es));
        }
        let r = fuse_ranges(
            std::iter::once(first.range()).chain(rest.iter().map(|e| e.range())),
        );
        let rest = List1::from_vec(rest).expect("WithApp: non-empty");
        Ok(Expr::WithApp(r, Box::new(first), rest))
    }

    /// `Expr1`.
    fn expr1(&mut self, ru: bool) -> ParseResult<Expr> {
        let items = self.application_items(ru, false, true)?;
        let es = self.items_as_exprs(items)?;
        let e = raw_app(es);
        self.expr1_tail(ru, e)
    }

    /// `Expr4 ::= Expr1 '=' Expr | Expr`.
    ///
    /// Used inside brackets, where an `=` means either a named argument or a
    /// cubical face constraint.
    fn expr4(&mut self, ru: bool) -> ParseResult<Expr> {
        let e = self.expr(ru)?;
        if let Some(eq) = self.try_sym(Sym::SymEqual)? {
            let rhs = self.expr(ru)?;
            let r = fuse_ranges([e.range(), self.r(eq), rhs.range()]);
            return Ok(Expr::Equal(r, Box::new(e), Box::new(rhs)));
        }
        Ok(e)
    }

    /// `Application ::= Expr2 | Expr3 Application`, and its `Application3`
    /// variant `Application3 ::= Expr3 | Expr3 Application3`.
    ///
    /// * `allow_bindings` — whether a bracketed group may turn out to be a
    ///   `TypedBinding` (true only where the caller can build a `Pi`).
    /// * `allow_expr2` — whether the final item may be a lambda, `let`,
    ///   `forall`, `do` or `tactic` (`Application`, not `Application3`).
    fn application_items(
        &mut self,
        ru: bool,
        allow_bindings: bool,
        allow_expr2: bool,
    ) -> ParseResult<Vec<Item>> {
        let mut items: Vec<Item> = Vec::new();
        loop {
            if !self.starts_atom(allow_expr2)? {
                break;
            }
            let (item, tail) = self.atom(ru, allow_bindings, allow_expr2, false)?;
            items.push(item);
            if tail {
                break;
            }
        }
        if items.is_empty() {
            return self.fail_unexpected();
        }
        Ok(items)
    }

    /// `Application3PossiblyEmpty`.  Issue #2671: we allow empty lists of
    /// expressions for the left-hand side of extended lambda clauses.
    fn application3_possibly_empty(&mut self, ru: bool) -> ParseResult<Vec<Expr>> {
        let mut out = Vec::new();
        while self.starts_atom(false)? {
            let (item, _) = self.atom(ru, false, false, false)?;
            out.push(self.item_as_expr(item)?);
        }
        Ok(out)
    }

    /// Turn parsed items into expressions; a typed binding here is a parse
    /// error, exactly as it is upstream (there is no production for it).
    fn items_as_exprs(&mut self, items: Vec<Item>) -> ParseResult<List1<Expr>> {
        let mut out = Vec::with_capacity(items.len());
        for i in items {
            out.push(self.item_as_expr(i)?);
        }
        Ok(List1::from_vec(out).expect("application: non-empty"))
    }

    fn item_as_expr(&mut self, i: Item) -> ParseResult<Expr> {
        match i {
            Item::Expr(e) => Ok(e),
            Item::Binding(b) => {
                let r = b.range();
                let p = r.start();
                parse_error_at(self, p, "")
            }
        }
    }

    /// Can the next token start an `Expr3` (or, if `allow_expr2`, an `Expr2`)?
    fn starts_atom(&mut self, allow_expr2: bool) -> ParseResult<bool> {
        if self.at_open_double_brace()? {
            return Ok(true);
        }
        let t = self.peek()?;
        let yes = match t {
            Token::TokId(..) | Token::TokQId(_) | Token::TokLiteral(_) => true,
            Token::TokQual_(q) => match q.token {
                QualifiableToken::QualDo => allow_expr2,
                QualifiableToken::QualOpenIdiom(_) | QualifiableToken::QualEmptyIdiom => true,
            },
            Token::TokSymbol(s, _) => matches!(
                s,
                Sym::SymQuestionMark
                    | Sym::SymUnderscore
                    | Sym::SymOpenParen
                    | Sym::SymOpenBrace
                    | Sym::SymDot
                    | Sym::SymDotDot
                    | Sym::SymEllipsis
                    | Sym::SymOpenIdiomBracket(_)
                    | Sym::SymEmptyIdiomBracket
            ),
            Token::TokKeyword(k, _) => match k {
                Keyword::KwQuote | Keyword::KwQuoteTerm | Keyword::KwUnquote | Keyword::KwRecord => {
                    true
                }
                Keyword::KwLambda_ => allow_expr2,
                Keyword::KwForall | Keyword::KwLet | Keyword::KwDo | Keyword::KwTactic => {
                    allow_expr2
                }
                _ => false,
            },
            _ => false,
        };
        // `\` is a symbol, not a keyword; handled here to keep the match above
        // readable.
        Ok(yes || (allow_expr2 && Self::is_sym(t, Sym::SymLambda)))
    }

    /// One `Expr3` / `Expr2` / `TypedBinding`.
    ///
    /// Returns the item and whether it swallowed the rest of the application
    /// (an `Expr2` form does).
    fn atom(
        &mut self,
        ru: bool,
        allow_bindings: bool,
        allow_expr2: bool,
        no_curly: bool,
    ) -> ParseResult<(Item, bool)> {
        // --- Expr2: lambdas, lets, forall, do, tactic ---------------------
        if allow_expr2 {
            if self.at_sym(Sym::SymLambda)? {
                return Ok((Item::Expr(self.lambda(ru)?), true));
            }
            if let Some(i) = self.try_kw(Keyword::KwForall)? {
                let bs = self.typed_untyped_bindings1()?;
                let _ = self.expect_sym(Sym::SymArrow)?;
                let body = self.expr(ru)?;
                let _ = i;
                return Ok((Item::Expr(forall_pi(bs, body)), true));
            }
            if let Some(i) = self.try_kw(Keyword::KwLet)? {
                let ds = self.declarations()?;
                let body = if self.try_kw(Keyword::KwIn)?.is_some() {
                    Some(self.expr(ru)?)
                } else {
                    None
                };
                let r = fuse_ranges([
                    self.r(i),
                    ds.range(),
                    body.as_ref().map(|e| e.range()).unwrap_or(Range::None),
                ]);
                return Ok((Item::Expr(Expr::Let(r, ds, body.map(Box::new))), true));
            }
            if let Some(i) = self.try_kw(Keyword::KwDo)? {
                let stmts = self.do_block()?;
                return Ok((Item::Expr(Expr::DoBlock(self.kwr(i), None, stmts)), true));
            }
            if matches!(self.peek()?, Token::TokQual_(q) if q.token == QualifiableToken::QualDo) {
                let (q, kwr) = self.qualified_token()?;
                let stmts = self.do_block()?;
                return Ok((
                    Item::Expr(Expr::DoBlock(kw_range(&kwr), Some(q), stmts)),
                    true,
                ));
            }
            if let Some(i) = self.try_kw(Keyword::KwTactic)? {
                let items = self.application_items(ru, false, false)?;
                let es = self.items_as_exprs(items)?;
                let e = raw_app(es);
                let r = self.r(i).fuse(&e.range());
                return Ok((Item::Expr(Expr::Tactic(r, Box::new(e))), true));
            }
        }
        // --- Expr3 --------------------------------------------------------
        let e = self.expr3(ru, allow_bindings, no_curly)?;
        Ok((e, false))
    }

    /// `Expr3 ::= Expr3Curly | Expr3NoCurly`, plus the `TypedBinding` cases
    /// that share a prefix with it.
    fn expr3(&mut self, ru: bool, allow_bindings: bool, no_curly: bool) -> ParseResult<Item> {
        // Brackets: `( … )`, `{ … }`, `{{ … }}`.
        if self.at_sym(Sym::SymOpenParen)?
            || (!no_curly && (self.at_sym(Sym::SymOpenBrace)? || self.at_open_double_brace()?))
        {
            // `(|` and `(|)` are separate tokens, so they never reach here.
            let g = self.group(ru)?;
            return self.group_as_item(g, allow_bindings, None);
        }
        // `.` and `..`: a dotted expression, or a dotted typed binding.
        if let Some(i) = self.try_sym(Sym::SymDot)? {
            return self.dotted(ru, allow_bindings, no_curly, self.r(i), false);
        }
        if let Some(i) = self.try_sym(Sym::SymDotDot)? {
            return self.dotted(ru, allow_bindings, no_curly, self.r(i), true);
        }
        Ok(Item::Expr(self.expr3_no_curly(ru, no_curly)?))
    }

    /// `'.' Expr3` / `'..' Expr3`, and the `'.' '(' TBind ')'` family of
    /// `TypedBinding`.
    fn dotted(
        &mut self,
        ru: bool,
        allow_bindings: bool,
        no_curly: bool,
        dot: Range,
        shape: bool,
    ) -> ParseResult<Item> {
        if allow_bindings
            && (self.at_sym(Sym::SymOpenParen)?
                || self.at_sym(Sym::SymOpenBrace)?
                || self.at_open_double_brace()?)
        {
            let g = self.group(ru)?;
            if matches!(g.body, GroupBody::Typed(..)) {
                return self.group_as_item(g, true, Some((dot, shape)));
            }
            // Not a typed binding after all: `.(e)` is a dot pattern.
            let e = self.group_as_expr(g)?;
            let r = dot.fuse(&e.range());
            let _ = r;
            return Ok(Item::Expr(if shape {
                Expr::DoubleDot(kw_range(&dot), Box::new(e))
            } else {
                Expr::Dot(kw_range(&dot), Box::new(e))
            }));
        }
        let (item, _) = self.atom(ru, false, false, no_curly)?;
        let e = self.item_as_expr(item)?;
        Ok(Item::Expr(if shape {
            Expr::DoubleDot(kw_range(&dot), Box::new(e))
        } else {
            Expr::Dot(kw_range(&dot), Box::new(e))
        }))
    }

    /// `Expr3NoCurly`.
    fn expr3_no_curly(&mut self, ru: bool, no_curly: bool) -> ParseResult<Expr> {
        let t = self.peek()?.clone();
        match &t {
            Token::TokSymbol(Sym::SymQuestionMark, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::QuestionMark(r, None))
            }
            Token::TokSymbol(Sym::SymUnderscore, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::Underscore(r, None))
            }
            Token::TokKeyword(Keyword::KwQuote, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::Quote(r))
            }
            Token::TokKeyword(Keyword::KwQuoteTerm, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::QuoteTerm(r))
            }
            Token::TokKeyword(Keyword::KwUnquote, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::Unquote(r))
            }
            Token::TokSymbol(Sym::SymEllipsis, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::Ellipsis(r))
            }
            Token::TokSymbol(Sym::SymEmptyIdiomBracket, i) => {
                let r = self.r(*i);
                let _ = self.advance()?;
                Ok(Expr::IdiomBrackets(r, None, Vec::new()))
            }
            Token::TokSymbol(Sym::SymOpenIdiomBracket(_), _) => self.idiom_brackets(ru, None),
            Token::TokQual_(q) if q.token == QualifiableToken::QualEmptyIdiom => {
                let (q, r) = self.qualified_token()?;
                Ok(Expr::IdiomBrackets(r, Some(q), Vec::new()))
            }
            Token::TokQual_(q) if matches!(q.token, QualifiableToken::QualOpenIdiom(_)) => {
                let (q, r) = self.qualified_token()?;
                self.idiom_brackets_after_open(ru, Some(q), r)
            }
            Token::TokKeyword(Keyword::KwRecord, i) => {
                let kw = *i;
                let _ = self.advance()?;
                self.record_expr(ru, kw)
            }
            // `ExprOrAttr ::= QId | literal | '(' Expr4 ')'`; the parenthesised
            // case is handled by the group parser, so only the first two are
            // left here.
            Token::TokId(..) | Token::TokQId(_) => {
                let q = self.qid()?;
                // `Id '@' Expr3` — an as-pattern.  Only an unqualified name
                // can carry one.
                if self.at_sym(Sym::SymAs)? {
                    if let QName::QName(x) = q {
                        let at = self.expect_sym(Sym::SymAs)?;
                        let (item, _) = self.atom(ru, false, false, no_curly)?;
                        let e = self.item_as_expr(item)?;
                        let r = fuse_ranges([x.range(), self.r(at), e.range()]);
                        return Ok(Expr::As(r, x, Box::new(e)));
                    }
                    return self.fail_unexpected();
                }
                Ok(Expr::Ident(q))
            }
            Token::TokLiteral(l) => {
                let l = l.clone();
                let _ = self.advance()?;
                Ok(Expr::Lit(l.range, l.thing))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// `ExprOrAttr ::= QId | literal | '(' Expr4 ')'`.
    fn expr_or_attr(&mut self) -> ParseResult<Expr> {
        if self.at_sym(Sym::SymOpenParen)? {
            let g = self.group(true)?;
            return self.group_as_expr(g);
        }
        match self.peek()? {
            Token::TokId(..) | Token::TokQId(_) => Ok(Expr::Ident(self.qid()?)),
            Token::TokLiteral(l) => {
                let l = l.clone();
                let _ = self.advance()?;
                Ok(Expr::Lit(l.range, l.thing))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// `IdiomBrackets`.
    fn idiom_brackets(&mut self, ru: bool, q: Option<QName>) -> ParseResult<Expr> {
        let open = self
            .open_idiom()?
            .expect("idiom_brackets: called on an opening bracket");
        self.idiom_brackets_after_open(ru, q, open)
    }

    fn idiom_brackets_after_open(
        &mut self,
        ru: bool,
        q: Option<QName>,
        open: Range,
    ) -> ParseResult<Expr> {
        let es = self.unnamed_with_exprs(ru)?;
        let close = self.close_idiom()?;
        let r = fuse_ranges([open, es.range(), close]);
        Ok(Expr::IdiomBrackets(r, q, es.into_vec()))
    }

    /// `UnnamedWithExprs ::= Application3 '|' UnnamedWithExprs | Application`.
    fn unnamed_with_exprs(&mut self, ru: bool) -> ParseResult<List1<Expr>> {
        let mut out = Vec::new();
        loop {
            let items = self.application_items(ru, false, true)?;
            let es = self.items_as_exprs(items)?;
            out.push(raw_app(es));
            if self.try_sym(Sym::SymBar)?.is_none() {
                break;
            }
        }
        Ok(List1::from_vec(out).expect("UnnamedWithExprs: non-empty"))
    }

    /// `WithExprs ::= Application3 ['in' Id] ['|' WithExprs]`.
    fn with_exprs(&mut self, ru: bool) -> ParseResult<List1<Named<Name, Expr>>> {
        let mut out = Vec::new();
        loop {
            let items = self.application_items(ru, false, false)?;
            let es = self.items_as_exprs(items)?;
            let e = raw_app(es);
            let ne = if self.try_kw(Keyword::KwIn)?.is_some() {
                let x = self.id()?;
                named(x, e)
            } else {
                unnamed(e)
            };
            out.push(ne);
            if self.try_sym(Sym::SymBar)?.is_none() {
                break;
            }
        }
        Ok(List1::from_vec(out).expect("WithExprs: non-empty"))
    }

    /// The `record …` expressions:
    ///
    /// ```text
    /// 'record' '{' RecordAssignments '}'           { Rec … }
    /// 'record' 'where' Declarations0               { RecWhere … }
    /// 'record' Expr3NoCurly '{' FieldAssignments '}'  { RecUpdate … }
    /// 'record' Expr3NoCurly 'where' Declarations0     { RecUpdateWhere … }
    /// ```
    ///
    /// The last two are the `RecordUpdate` parameter, absent at the top level
    /// of a left-hand side.
    fn record_expr(&mut self, ru: bool, kw: Interval) -> ParseResult<Expr> {
        let kwr = self.kwr(kw);
        if let Some(open) = self.try_sym(Sym::SymOpenBrace)? {
            let fs = self.record_assignments(ru)?;
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let r = fuse_ranges([
                self.r(kw),
                self.r(open),
                get_range(fs.as_slice()),
                self.r(close),
            ]);
            return Ok(Expr::Rec(kwr, r, fs));
        }
        if let Some(w) = self.try_kw(Keyword::KwWhere)? {
            let ds = self.declarations0()?;
            let r = fuse_ranges([self.r(kw), self.r(w), get_range(ds.as_slice())]);
            return Ok(Expr::RecWhere(kwr, r, ds));
        }
        if !ru {
            // `NoRecordUpdate ::= fail`.
            return self.fail_unexpected();
        }
        // Andreas, 2012-03-16: `Expr3NoCurly` instead of `Id` removes the
        // (harmless) shift/reduce conflict introduced by record updates.
        let e = self.expr3_no_curly(ru, true)?;
        if let Some(open) = self.try_sym(Sym::SymOpenBrace)? {
            let fs = self.field_assignments(ru)?;
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let r = fuse_ranges([
                self.r(kw),
                e.range(),
                self.r(open),
                get_range(fs.as_slice()),
                self.r(close),
            ]);
            return Ok(Expr::RecUpdate(kwr, r, Box::new(e), fs));
        }
        let w = self.expect_kw(Keyword::KwWhere)?;
        let ds = self.declarations0()?;
        let r = fuse_ranges([
            self.r(kw),
            e.range(),
            self.r(w),
            get_range(ds.as_slice()),
        ]);
        Ok(Expr::RecUpdateWhere(kwr, r, Box::new(e), ds))
    }

    /// `RecordAssignments ::= | RecordAssignments1`, the elements separated by
    /// `;`.
    fn record_assignments(&mut self, ru: bool) -> ParseResult<Vec<RecordAssignment>> {
        if self.at_sym(Sym::SymCloseBrace)? {
            return Ok(Vec::new());
        }
        let mut out = vec![self.record_assignment(ru)?];
        while self.try_sym(Sym::SymSemi)?.is_some() {
            out.push(self.record_assignment(ru)?);
        }
        Ok(out)
    }

    /// `RecordAssignment ::= FieldAssignment | ModuleAssignment`.
    ///
    /// LOOKAHEAD: one token past the name, to see whether it is `=`.  Safe:
    /// we are inside concrete braces, where the layout algorithm produces no
    /// virtual tokens.
    fn record_assignment(&mut self, ru: bool) -> ParseResult<RecordAssignment> {
        let is_field = self.at_id()? && Self::is_sym(self.peek_at(1)?, Sym::SymEqual);
        if is_field {
            return Ok(Ok(self.field_assignment(ru)?));
        }
        // `ModuleAssignment ::= ModuleName OpenArgs ImportDirective`.
        let m = self.module_name()?;
        let es = self.open_args(ru)?;
        let dir = self.import_directive()?;
        Ok(Err(ModuleAssignment {
            qname: m,
            expr: es,
            import_dir: dir,
        }))
    }

    /// `FieldAssignments ::= | FieldAssignments1`.
    fn field_assignments(&mut self, ru: bool) -> ParseResult<Vec<FieldAssignment>> {
        if self.at_sym(Sym::SymCloseBrace)? {
            return Ok(Vec::new());
        }
        let mut out = vec![self.field_assignment(ru)?];
        while self.try_sym(Sym::SymSemi)?.is_some() {
            out.push(self.field_assignment(ru)?);
        }
        Ok(out)
    }

    /// `FieldAssignment ::= Id '=' Expr`.
    fn field_assignment(&mut self, ru: bool) -> ParseResult<FieldAssignment> {
        let x = self.id()?;
        let _ = self.expect_sym(Sym::SymEqual)?;
        let e = self.expr(ru)?;
        Ok(FieldAssignment { name: x, expr: e })
    }
}

/* -------------------------------------------------------------------------- */
/* Bracketed groups: expression, typed binding or domain-free binding          */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// Parse one bracketed group, deferring the decision of what it is.
    ///
    /// This is the one place where the LALR grammar's lookahead is replaced by
    /// parse-then-classify.  The alternatives it covers are, from `Parser.y`:
    /// `Expr3Curly`, the parenthesised case of `ExprOrAttr`, all eighteen
    /// `TypedBinding` productions and all twenty `DomainFreeBindingAbsurd`
    /// productions.
    fn group(&mut self, ru: bool) -> ParseResult<Group> {
        let (kind, open) = if let Some(i) = self.try_sym(Sym::SymOpenParen)? {
            (GroupKind::Paren, self.r(i))
        } else if let Some(i) = self.try_sym(Sym::SymOpenBrace)? {
            (GroupKind::Brace, self.r(i))
        } else if let Some(r) = self.try_open_double_brace()? {
            (GroupKind::DoubleBrace, r)
        } else {
            return self.fail_unexpected();
        };

        // `()`, `{}`, `{{}}`.
        if self.at_group_close(kind)? {
            let close = self.group_close(kind)?;
            return Ok(Group {
                kind,
                range: open.fuse(&close),
                open,
                close,
                attrs: Vec::new(),
                body: GroupBody::Empty,
            });
        }

        let attrs = self.attributes()?;

        // `'(' 'let' Declarations ')'` and `'(' Open ')'`.
        if kind == GroupKind::Paren && attrs.is_empty() {
            if self.at_kw(Keyword::KwLet)? {
                let _ = self.expect_kw(Keyword::KwLet)?;
                let ds = self.declarations()?;
                let close = self.group_close(kind)?;
                return Ok(Group {
                    kind,
                    range: open.fuse(&close),
                    open,
                    close,
                    attrs,
                    body: GroupBody::Let(ds),
                });
            }
            if self.at_kw(Keyword::KwOpen)? {
                let d = self.open_decl()?;
                let close = self.group_close(kind)?;
                return Ok(Group {
                    kind,
                    range: open.fuse(&close),
                    open,
                    close,
                    attrs,
                    body: GroupBody::Let(List1::singleton(d)),
                });
            }
        }

        let e = self.expr4(ru)?;
        let body = if self.try_sym(Sym::SymColon)?.is_some() {
            let t = self.expr(ru)?;
            GroupBody::Typed(e, t)
        } else {
            GroupBody::Expr(e)
        };
        let close = self.group_close(kind)?;
        Ok(Group {
            kind,
            range: open.fuse(&close),
            open,
            close,
            attrs,
            body,
        })
    }

    fn at_group_close(&mut self, kind: GroupKind) -> ParseResult<bool> {
        match kind {
            GroupKind::Paren => self.at_sym(Sym::SymCloseParen),
            GroupKind::Brace => self.at_sym(Sym::SymCloseBrace),
            GroupKind::DoubleBrace => self.at_close_double_brace(),
        }
    }

    fn group_close(&mut self, kind: GroupKind) -> ParseResult<Range> {
        match kind {
            GroupKind::Paren => {
                let i = self.expect_sym(Sym::SymCloseParen)?;
                Ok(self.r(i))
            }
            GroupKind::Brace => {
                let i = self.expect_sym(Sym::SymCloseBrace)?;
                Ok(self.r(i))
            }
            GroupKind::DoubleBrace => self.close_double_brace(),
        }
    }

    /// Classify a group in an application: a typed binding if it can be one
    /// and the caller allows it, an expression otherwise.
    fn group_as_item(
        &mut self,
        g: Group,
        allow_bindings: bool,
        dot: Option<(Range, bool)>,
    ) -> ParseResult<Item> {
        let is_binding = matches!(g.body, GroupBody::Typed(..) | GroupBody::Let(_));
        if allow_bindings && is_binding {
            return Ok(Item::Binding(self.group_as_typed_binding(g, dot)?));
        }
        debug_assert!(dot.is_none());
        Ok(Item::Expr(self.group_as_expr(g)?))
    }

    /// A group used as an `Expr3`.
    ///
    /// ```text
    /// Expr3Curly : '{' Expr4 '}' | '{' '}' | "{{" Expr4 "}}" | "{{" "}}"
    /// Expr3NoCurly : … | '(' ')' | …
    /// ExprOrAttr : … | '(' Expr4 ')'
    /// ```
    fn group_as_expr(&mut self, g: Group) -> ParseResult<Expr> {
        if !g.attrs.is_empty() {
            return self.fail_unexpected();
        }
        match (g.kind, g.body) {
            (GroupKind::Paren, GroupBody::Empty) => Ok(Expr::Absurd(g.open.fuse(&g.close))),
            (GroupKind::Paren, GroupBody::Expr(e)) => Ok(Expr::Paren(g.range, Box::new(e))),
            (GroupKind::Brace, GroupBody::Empty) => {
                let r = g.open.fuse(&g.close);
                Ok(Expr::HiddenArg(
                    r.clone(),
                    unnamed(Expr::Absurd(r)),
                ))
            }
            (GroupKind::Brace, GroupBody::Expr(e)) => {
                let ne = maybe_named(self, e)?;
                Ok(Expr::HiddenArg(g.range, ne))
            }
            (GroupKind::DoubleBrace, GroupBody::Empty) => {
                let r = g.open.fuse(&g.close);
                Ok(Expr::InstanceArg(
                    r.clone(),
                    unnamed(Expr::Absurd(r)),
                ))
            }
            (GroupKind::DoubleBrace, GroupBody::Expr(e)) => {
                let ne = maybe_named(self, e)?;
                Ok(Expr::InstanceArg(g.range, ne))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// A group used as a `TypedBinding`.
    ///
    /// `dot` is a preceding `.` (irrelevant) or `..` (shape-irrelevant).  The
    /// grammar uses `makeIrrelevant` for the plain forms and
    /// `makeIrrelevantM` — which additionally checks that no relevance is set
    /// yet — for the ones that carry attributes.
    fn group_as_typed_binding(
        &mut self,
        g: Group,
        dot: Option<(Range, bool)>,
    ) -> ParseResult<TypedBinding> {
        let Group {
            kind,
            open,
            close,
            range,
            attrs,
            body,
        } = g;
        let b = match body {
            // `'(' 'let' Declarations ')'` / `'(' Open ')'`
            GroupBody::Let(ds) => {
                if kind != GroupKind::Paren || !attrs.is_empty() || dot.is_some() {
                    return self.fail_unexpected();
                }
                return Ok(TypedBinding::TLet(open.fuse(&close), ds));
            }
            GroupBody::Typed(binders, ty) => {
                let bs = match kind {
                    // `TBindWithHiding : BIdsWithHiding ':' Expr`
                    GroupKind::Paren => self.bids_with_hiding(binders)?,
                    // `TBind : CommaBIds ':' Expr`
                    GroupKind::Brace | GroupKind::DoubleBrace => self.comma_bids(binders)?,
                };
                let bs = if attrs.is_empty() {
                    bs
                } else {
                    let mut out = Vec::with_capacity(bs.len());
                    for b in bs {
                        out.push(apply_attrs(self, &attrs, set_tactic_attr(&attrs, b))?);
                    }
                    List1::from_vec(out).expect("ModalTBind: non-empty")
                };
                // The range is approximate only for `TypedBindings`.
                let r = range.clone();
                TypedBinding::TBind(r, bs, ty)
            }
            GroupBody::Empty | GroupBody::Expr(_) => return self.fail_unexpected(),
        };
        // Hiding.
        let b = match kind {
            GroupKind::Paren => b,
            GroupKind::Brace => hide(b),
            GroupKind::DoubleBrace => make_instance(b),
        };
        // Irrelevance, then the range of the whole thing.
        let b = match dot {
            None => b,
            Some((r, shape)) if attrs.is_empty() => {
                if shape {
                    make_shape_irrelevant(&r, b)
                } else {
                    make_irrelevant(&r, b)
                }
            }
            Some((r, shape)) => {
                if shape {
                    make_shape_irrelevant_m(self, &r, b)?
                } else {
                    make_irrelevant_m(self, &r, b)?
                }
            }
        };
        Ok(b.set_range(range))
    }

    /// `BIdsWithHiding ::= Application`, interpreted as a sequence of possibly
    /// hidden bound identifiers.
    fn bids_with_hiding(&mut self, e: Expr) -> ParseResult<List1<NamedArg<Binder>>> {
        let es = flatten_raw_app(&e);
        let mut good: Vec<NamedArg<(Name, Option<Expr>)>> = Vec::new();
        for e in es.iter() {
            match expr_as_name_or_hidden_names(e) {
                None => {
                    return self.fail("Expected sequence of possibly hidden bound identifiers");
                }
                Some(xs) => good.extend(xs.into_vec()),
            }
        }
        let mut out = Vec::with_capacity(good.len());
        for x in good {
            let (n, me) = x.un_arg.thing.clone();
            let p = match me {
                None => None,
                Some(e) => Some(expr_to_pattern(self, &e)?),
            };
            out.push(update_named_arg(x, |_| Binder {
                pattern: p,
                name_origin: BinderNameOrigin::UserBinderName,
                name: mk_bound_name_(n),
            }));
        }
        Ok(List1::from_vec(out).expect("BIdsWithHiding: non-empty"))
    }

    /// `CommaBIds ::= CommaBIdAndAbsurds`, rejecting the absurd case.
    fn comma_bids(&mut self, e: Expr) -> ParseResult<List1<NamedArg<Binder>>> {
        match self.comma_bid_and_absurds(e)? {
            Ok(ns) => Ok(ns),
            Err(_) => self.fail("expected sequence of bound identifiers, not absurd pattern"),
        }
    }

    /// `CommaBIdAndAbsurds`.
    ///
    /// ```text
    /// CommaBIdAndAbsurds
    ///   : Application  {% boundNamesOrAbsurd $1 }
    ///   | QId '=' QId  | '_' '=' QId | QId '=' '_' | '_' '=' '_'
    /// ```
    ///
    /// The four `=` forms have already been parsed as an [`Expr::Equal`] by
    /// [`Parser::expr4`]; we take them apart again here.
    #[allow(clippy::type_complexity)]
    fn comma_bid_and_absurds(
        &mut self,
        e: Expr,
    ) -> ParseResult<Result<List1<NamedArg<Binder>>, List1<Expr>>> {
        if let Expr::Equal(_, l, r) = &e {
            let lhs = match &**l {
                Expr::Ident(q) => Some(Some(q.clone())),
                Expr::Underscore(..) => Some(None),
                _ => None,
            };
            let rhs = match &**r {
                Expr::Ident(q) => Some(Ok(q.clone())),
                Expr::Underscore(rr, _) => Some(Err(rr.clone())),
                _ => None,
            };
            if let (Some(lhs), Some(rhs)) = (lhs, rhs) {
                let na = mk_named_arg(self, lhs, rhs)?;
                let b = update_named_arg(na, mk_binder);
                return Ok(Ok(List1::singleton(b)));
            }
            return self.fail_unexpected();
        }
        bound_names_or_absurd(self, flatten_raw_app(&e))
    }
}

/// The atoms of an application, undoing [`raw_app`].
fn flatten_raw_app(e: &Expr) -> List1<Expr> {
    match e {
        Expr::RawApp(_, es) => {
            List1::from_vec(es.iter().cloned().collect()).expect("RawApp has at least two elements")
        }
        e => List1::singleton(e.clone()),
    }
}

/* -------------------------------------------------------------------------- */
/* Bindings                                                                   */
/* -------------------------------------------------------------------------- */

/// One item of a binder sequence, before it is known what kind it is.
enum BinderItem {
    /// One or more domain-free binders.
    Free(List1<NamedArg<Binder>>),
    /// A typed binding.
    Typed(TypedBinding),
    /// `()`, `{}` or `{{}}`: the absurd pattern that ends a `LamBinds`.
    Absurd(Hiding),
    /// An absurd pattern inside a binder group, e.g. `{ p () }`.
    Exprs(List1<Expr>),
}

impl<S: TokenSource> Parser<S> {
    /// `TypedBindings ::= TypedBinding TypedBindings | TypedBinding`.
    fn typed_bindings(&mut self, ru: bool) -> ParseResult<List1<TypedBinding>> {
        let mut out = vec![self.typed_binding(ru)?];
        while self.at_binder_start()? {
            out.push(self.typed_binding(ru)?);
        }
        Ok(List1::from_vec(out).expect("TypedBindings: non-empty"))
    }

    /// `TypedBinding`.
    fn typed_binding(&mut self, ru: bool) -> ParseResult<TypedBinding> {
        let dot = if let Some(i) = self.try_sym(Sym::SymDot)? {
            Some((self.r(i), false))
        } else if let Some(i) = self.try_sym(Sym::SymDotDot)? {
            Some((self.r(i), true))
        } else {
            None
        };
        let g = self.group(ru)?;
        self.group_as_typed_binding(g, dot)
    }

    /// Does the next token start a `TypedBinding` or `DomainFreeBinding`?
    fn at_binder_start(&mut self) -> ParseResult<bool> {
        if self.at_open_double_brace()? {
            return Ok(true);
        }
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..))
            || Self::is_sym(t, Sym::SymUnderscore)
            || Self::is_sym(t, Sym::SymOpenParen)
            || Self::is_sym(t, Sym::SymOpenBrace)
            || Self::is_sym(t, Sym::SymDot)
            || Self::is_sym(t, Sym::SymDotDot))
    }

    /// One item of a binder sequence: `DomainFreeBindingAbsurd`, a
    /// `TypedBinding`, or the `()`/`{}`/`{{}}` of `LamBinds`.
    fn binder_item(&mut self, ru: bool) -> ParseResult<BinderItem> {
        // `'.' BId MaybeAsPattern`, `'..' BId MaybeAsPattern`, and the dotted
        // bracketed forms.
        let dot = if let Some(i) = self.try_sym(Sym::SymDot)? {
            Some((self.r(i), false))
        } else if let Some(i) = self.try_sym(Sym::SymDotDot)? {
            Some((self.r(i), true))
        } else {
            None
        };

        // `BId MaybeAsPattern`
        if self.at_bid()? {
            let x = self.bid()?;
            let p = self.maybe_as_pattern(ru)?;
            let f: Box<dyn FnOnce(NamedArg<Binder>) -> NamedArg<Binder>> = match &dot {
                None => Box::new(|b| b),
                Some((r, false)) => {
                    let r = r.clone();
                    Box::new(move |b| make_irrelevant(&r, b))
                }
                Some((r, true)) => {
                    let r = r.clone();
                    Box::new(move |b| make_shape_irrelevant(&r, b))
                }
            };
            return Ok(BinderItem::Free(List1::singleton(mk_domain_free_(f, p, x))));
        }

        let g = self.group(ru)?;
        let kind = g.kind;
        // `'(' ')'`, `'{' '}'`, `"{{" "}}"`: the absurd binding of `LamBinds`.
        if matches!(g.body, GroupBody::Empty) && dot.is_none() {
            return Ok(BinderItem::Absurd(match kind {
                GroupKind::Paren => Hiding::NotHidden,
                GroupKind::Brace => Hiding::Hidden,
                GroupKind::DoubleBrace => Hiding::Instance(Overlappable::NoOverlap),
            }));
        }
        if matches!(g.body, GroupBody::Typed(..) | GroupBody::Let(_)) {
            return Ok(BinderItem::Typed(self.group_as_typed_binding(g, dot)?));
        }
        // A domain-free binding group.
        let GroupBody::Expr(e) = g.body else {
            return self.fail_unexpected();
        };
        let attrs = g.attrs;
        // `'(' Application ')'`: without attributes and without a dot, a
        // parenthesised *pattern* binder.
        if kind == GroupKind::Paren && attrs.is_empty() && dot.is_none() {
            let p = expr_to_pattern(self, &e)?;
            return Ok(BinderItem::Free(List1::singleton(mk_domain_free_(
                |b| b,
                Some(p),
                simple_hole(),
            ))));
        }
        let bs = match kind {
            // `"{{" CommaBIds "}}"`: the absurd case is not allowed.
            GroupKind::DoubleBrace => Ok(self.comma_bids(e)?),
            _ => self.comma_bid_and_absurds(e)?,
        };
        let bs = match bs {
            Err(es) => return Ok(BinderItem::Exprs(es)),
            Ok(bs) => bs,
        };
        // The argument info the group's attributes and modality apply to.
        let mut ai = default_arg_info();
        ai = match kind {
            GroupKind::Paren => ai,
            GroupKind::Brace => hide(ai),
            GroupKind::DoubleBrace => make_instance(ai),
        };
        if let Some((r, shape)) = &dot {
            ai = if *shape {
                make_shape_irrelevant(r, ai)
            } else {
                make_irrelevant(r, ai)
            };
        }
        let bs = if attrs.is_empty() {
            match kind {
                GroupKind::Paren if dot.is_none() => bs,
                _ => bs.map(|b| set_arg_info(ai.clone(), b)),
            }
        } else {
            apply_attributes(self, &attrs, ai, bs)?
        };
        Ok(BinderItem::Free(bs))
    }

    /// `MaybeAsPattern ::= '@' Expr3 | `.
    fn maybe_as_pattern(&mut self, ru: bool) -> ParseResult<Option<Pattern>> {
        if self.try_sym(Sym::SymAs)?.is_none() {
            return Ok(None);
        }
        let (item, _) = self.atom(ru, false, false, false)?;
        let e = self.item_as_expr(item)?;
        Ok(Some(expr_to_pattern(self, &e)?))
    }

    /// `DomainFreeBinding`: rejects the absurd case.
    fn domain_free_binding(&mut self, ru: bool) -> ParseResult<List1<NamedArg<Binder>>> {
        match self.binder_item(ru)? {
            BinderItem::Free(bs) => Ok(bs),
            BinderItem::Exprs(_) | BinderItem::Absurd(_) => {
                self.fail("expected sequence of bound identifiers, not absurd pattern")
            }
            BinderItem::Typed(_) => self.fail_unexpected(),
        }
    }

    /// `DomainFreeBindings ::= | DomainFreeBinding DomainFreeBindings`.
    fn domain_free_bindings(&mut self, ru: bool) -> ParseResult<Vec<NamedArg<Binder>>> {
        let mut out = Vec::new();
        while self.at_binder_start()? {
            out.extend(self.domain_free_binding(ru)?.into_vec());
        }
        Ok(out)
    }

    /// `TypedUntypedBindings1 ::= (DomainFreeBinding | TypedBinding)+`.
    fn typed_untyped_bindings1(&mut self) -> ParseResult<List1<LamBinding>> {
        let bs = self.typed_untyped_bindings()?;
        match List1::from_vec(bs) {
            Some(bs) => Ok(bs),
            None => self.fail_unexpected(),
        }
    }

    /// `TypedUntypedBindings ::= (DomainFreeBinding | TypedBinding)*`.
    ///
    /// This is the telescope of a `data`, `record` or `module` declaration.
    fn typed_untyped_bindings(&mut self) -> ParseResult<Vec<LamBinding>> {
        let mut out: Vec<LamBinding> = Vec::new();
        while self.at_binder_start()? {
            match self.binder_item(true)? {
                BinderItem::Free(bs) => {
                    out.extend(bs.into_vec().into_iter().map(LamBinding::DomainFree));
                }
                BinderItem::Typed(b) => out.push(LamBinding::DomainFull(b)),
                BinderItem::Absurd(_) | BinderItem::Exprs(_) => {
                    return self
                        .fail("expected sequence of bound identifiers, not absurd pattern");
                }
            }
        }
        Ok(out)
    }
}

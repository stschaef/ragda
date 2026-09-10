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

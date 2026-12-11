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
//! ## Known divergences from `Parser.y`
//!
//! Each of these is a place where this parser accepts or rejects something the
//! LALR grammar does not, or reports a different message.  They are listed so
//! that a later pass can close them one at a time.
//!
//! 1. **`imp_dir`.**  The lexer state that makes `to` a keyword inside a
//!    `renaming` directive is emulated: `to` is accepted as the keyword only
//!    where the grammar expects it, and rejected as a *name* in the two
//!    positions upstream lexes in that state.  A program that uses `to` as an
//!    identifier elsewhere behaves the same.
//! 2. **`Expr4`.**  Upstream is `Expr1 '=' Expr`; here the left operand is a
//!    full `Expr`, so `(A -> B = C)` parses instead of being a parse error.
//! 3. **`Application3` versus `Application`.**  The distinction (whether a
//!    lambda, `let`, `forall`, `do` or `tactic` may be the last atom) is
//!    threaded through as a flag and is honoured for with-expressions,
//!    `tactic` arguments, `OpenArgs` and extended-lambda left-hand sides.
//!    Elsewhere the more permissive form is used.
//! 4. **Bracketed groups.**  A `(…)`, `{…}` or `{{…}}` is parsed once and then
//!    classified, so an ill-formed group is reported by the classifier
//!    (`"expected sequence of bound identifiers"` and friends) where Happy
//!    would have produced its generic empty-message parse error.  The
//!    accepted language is the same; the wording of some errors is not.
//! 5. **End of a layout block.**  Upstream, `close ::= … | error {% popBlock }`
//!    fires on *any* parse error at that point.  Here a small predicate
//!    ([`Parser::starts_declaration`] and its siblings) decides whether the
//!    next token continues the block.  A token that starts a declaration but
//!    then fails is a hard error here and a block-close upstream; both end in
//!    an error, but not necessarily the same one.
//! 6. **`tokensParser`.**  Upstream re-derives each token through the `Token`
//!    non-terminal, which also validates the stream; here the tokens are
//!    passed through unchanged.  The TeX backend cannot tell the difference.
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
use crate::concrete::name::{simple_hole, Name, QName};
use crate::concrete::*;
use crate::concrete::{ImportDirective, ImportedName, Renaming, RewriteEqn, Using};
use crate::fixity::{Associativity, Fixity, FixityLevel, PrecedenceLevel};
use crate::literal::Literal;
use crate::notation::{mk_notation, HoleName, RString};
use crate::parser::helpers::*;
use crate::parser::helpers::expr_to_pattern;
use crate::parser::monad::{LexState, ParseError, ParseWarning};
use crate::parser::tokens::{Keyword, QualifiableToken, Symbol as Sym, Token};
use crate::position::{
    fuse_ranges, get_range, HasRange, Interval, Position, Range, SetRange, SrcFile,
};
use agda_utils::{intern, List1};
use num_traits::ToPrimitive;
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

    /// `parseAttributes`, oldest first, emptied: every attribute the parse
    /// recorded, for `Imports.hs:1401`'s `checkAttributes (srcAttributes
    /// src)`.  The default is for token sources that record nothing.
    fn take_attributes(&mut self) -> Vec<Attr> {
        Vec::new()
    }

    /// `parsePosString pos defaultParseFlags [normal] … s`: a fresh token
    /// source over `s`, starting at `pos`.
    ///
    /// Used only by the `DISPLAY` pragma, which re-parses its own contents as
    /// a function clause.  The default implementation returns `None`, which
    /// makes every `DISPLAY` pragma the parse error upstream gives for a
    /// malformed one; a real lexer should override it.
    fn sub_lexer(&self, _pos: Position, _s: &str) -> Option<Self>
    where
        Self: Sized,
    {
        None
    }

    /// `null (parseInp s)`: has all the input been consumed?  Checked after
    /// re-parsing a `DISPLAY` pragma.
    fn input_exhausted(&self) -> bool {
        true
    }

    /// `parseWarnings`, handed over: the warnings [`Self::warn`] collected.
    /// The default has none to give, which is right for a source whose
    /// `warn` drops them; a real lexer overrides it.
    fn take_warnings(&mut self) -> Vec<ParseWarning> {
        Vec::new()
    }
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
    /// While a production this parser reads ahead of is reduced, the start
    /// of the token Happy would have as its lookahead there: `parseError`
    /// reports at it ([`Parser::reducing_before`]).
    reduce_pos: Option<Position>,
}

impl<S: TokenSource> ParseCtx for Parser<S> {
    fn parse_error_msg(&mut self, msg: String) -> ParseError {
        match self.reduce_pos {
            Some(p) => self.src.error_at(p, msg),
            None => self.src.error(msg),
        }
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
    fn lookahead_start(&mut self) -> Option<Position> {
        // `peek` fills a lookahead buffer; it does not consume.
        self.peek().ok().and_then(|t| t.interval()).map(|i| i.start)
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

impl<S: TokenSource> Parser<S> {
    /// Build a parser over a token source.
    pub fn new(src: S) -> Parser<S> {
        Parser {
            src,
            ahead: VecDeque::new(),
            at_eof: false,
            reduce_pos: None,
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

    /// `parseError msg` in a grammar action: at `parseLastPos`, the start of
    /// the last token the lexer read that set it (a virtual layout token
    /// does not), which is the lookahead when that is a real token.
    fn fail<T>(&mut self, msg: impl Into<String>) -> ParseResult<T> {
        let e = self.parse_error_msg(msg.into());
        Err(e)
    }

    /// Run `k`, which reduces a production that this parser only gets to
    /// after reading past the token starting at `at`, with `parseError`
    /// reporting at `at`, where Happy's lookahead was.
    fn reducing_before<T>(
        &mut self,
        at: Option<Position>,
        k: impl FnOnce(&mut Self) -> ParseResult<T>,
    ) -> ParseResult<T> {
        let new = at.or(self.reduce_pos);
        let saved = std::mem::replace(&mut self.reduce_pos, new);
        let r = k(self);
        self.reduce_pos = saved;
        r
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
        let is = matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymOpenIdiomBracket(_), _)
        );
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
        let is = matches!(
            self.peek()?,
            Token::TokSymbol(Sym::SymDoubleOpenBrace(_), _)
        );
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
            // `fromInteger`, which is `Prelude.fromInteger` at `Double`.
            Literal::LitNat(i) => i.to_f64().unwrap_or(f64::INFINITY),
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
                out.extend(xs.into_vec().into_iter().map(with_instance));
            } else if self.at_sym(Sym::SymOpenBrace)? {
                let _ = self.expect_sym(Sym::SymOpenBrace)?;
                let xs = self.dotted_or_plain_ids(dot.as_ref())?;
                let _ = self.expect_sym(Sym::SymCloseBrace)?;
                out.extend(xs.into_vec().into_iter().map(with_hidden));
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
        // Upstream `Parser.y:519` gives `@ rewrite` its own alternative, with
        // the comment: "`rewrite` is a keyword so does not get parsed as an
        // identifier in ExprOrAttr".
        if let Some(kw) = self.try_kw(Keyword::KwRewrite)? {
            let r = self.r(at).fuse(&self.r(kw));
            return rew_attribute(self, r);
        }
        let e = self.expr_or_attr()?;
        let r = self.r(at).fuse(&e.range());
        to_attribute(self, r, &e)
    }

    /// `Attributes ::= | Attributes Attribute`.
    ///
    /// The result is in **reverse** order, as upstream.
    ///
    /// # `Attributes1` has no counterpart here, and that is not an omission
    ///
    /// `Parser.y:529` also declares `Attributes1 ::= Attribute | Attributes1
    /// Attribute` — the non-empty version — and uses it in **twenty**
    /// productions (`Expr`, `ExtendedOrAbsurdLam` ×3, `ModalTBind`,
    /// `ModalTBindWithHiding`, `DomainFreeBindingAbsurd` ×9, `FunClause`,
    /// `Data`, `DataSig`, `Record`, `RecordSig`; counted at 2.9.0 as
    /// `grep -c Attributes1 Parser.y` minus its own three declaration lines).
    /// **Every one of the twenty is paired with an otherwise identical
    /// production that has no `Attributes` at all**: `'\\' '{' LamClauses
    /// '}'` beside `'\\' Attributes1 '{' LamClauses '}'`, `Application3 '->'
    /// Expr` beside `Attributes1 Application3 '->' Expr`, `'.' '('
    /// CommaBIds ')'` beside `'.' '(' Attributes1 CommaBIds ')'`,
    /// `FunClause : {- empty -} LHS …` beside `| Attributes1 LHS …`, and so
    /// on.  The union of each such pair is exactly one production over the
    /// possibly-empty `Attributes`.
    ///
    /// (The five declaration-level pairs additionally run `onlyErased` on the
    /// attributes in their action.  That is a check on the attribute *values*
    /// and belongs to the action, not to the nonterminal, so it does not make
    /// `Attributes1` load-bearing either.)
    ///
    /// The split exists to keep happy's LALR tables unambiguous, not to
    /// change what the grammar accepts.  A recursive-descent parser decides by
    /// lookahead instead — [`Parser::at_sym`]`(Sym::SymAs)` — so it wants the
    /// merged production and has no use for a "one or more" entry point.  A
    /// `fn attributes1` was transcribed here anyway and nothing ever called
    /// it; it is gone rather than kept, because a second spelling of
    /// [`Parser::attributes`] that fails on the empty case is a trap for the
    /// next caller.
    fn attributes(&mut self) -> ParseResult<Vec<Attr>> {
        let mut out: Vec<Attr> = Vec::new();
        while self.at_sym(Sym::SymAs)? {
            if let Some(a) = self.attribute()? {
                out.insert(0, a);
            }
        }
        Ok(out)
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

impl HasRange for Item {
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
    /// `(xs : A)`: binders, the start of the `:`, and their type.
    Typed(Expr, Option<Position>, Expr),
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
        // Recursive on the nesting of the source (parentheses, arrows,
        // lambdas), which is user-sized: grow the stack on demand, as
        // rustc's parser does (`agda_utils::stack`).  `Parser.y` has no limit.
        agda_utils::stack::ensure_sufficient_stack(|| self.expr_go(ru))
    }

    fn expr_go(&mut self, ru: bool) -> ParseResult<Expr> {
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
            let r = fuse_ranges([get_range(attrs.as_slice()), dom_range, arrow, body.range()]);
            return Ok(Expr::Fun(
                r,
                Box::new(Fun {
                    domain: dom,
                    codomain: body,
                }),
            ));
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
        let r = fuse_ranges(std::iter::once(first.range()).chain(rest.iter().map(|e| e.range())));
        let rest = List1::from_vec(rest).expect("WithApp: non-empty");
        Ok(Expr::WithApp(
            r,
            Box::new(WithApp {
                head: first,
                alternatives: rest,
            }),
        ))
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
        self.expr4_tail(ru, e)
    }

    /// The `'=' Expr` of `Expr4 ::= Expr1 '=' Expr`, given the `Expr1`.
    fn expr4_tail(&mut self, ru: bool, e: Expr) -> ParseResult<Expr> {
        if let Some(eq) = self.try_sym(Sym::SymEqual)? {
            let rhs = self.expr(ru)?;
            let r = fuse_ranges([e.range(), self.r(eq), rhs.range()]);
            return Ok(Expr::Equal(r, Box::new(Equal { lhs: e, rhs })));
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
                Keyword::KwQuote
                | Keyword::KwQuoteTerm
                | Keyword::KwUnquote
                | Keyword::KwRecord => true,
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
        agda_utils::stack::ensure_sufficient_stack(|| self.atom_go(ru, allow_bindings, allow_expr2, no_curly))
    }

    fn atom_go(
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
                return Ok((
                    Item::Expr(Expr::Let(r, Box::new(Let { decls: ds, body }))),
                    true,
                ));
            }
            if let Some(i) = self.try_kw(Keyword::KwDo)? {
                let stmts = self.do_block()?;
                return Ok((
                    Item::Expr(Expr::DoBlock(
                        self.kwr(i),
                        Box::new(DoBlock { name: None, stmts }),
                    )),
                    true,
                ));
            }
            if matches!(self.peek()?, Token::TokQual_(q) if q.token == QualifiableToken::QualDo) {
                let (q, kwr) = self.qualified_token()?;
                let stmts = self.do_block()?;
                return Ok((
                    Item::Expr(Expr::DoBlock(
                        kw_range(&kwr),
                        Box::new(DoBlock {
                            name: Some(q),
                            stmts,
                        }),
                    )),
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
        // `Expr3NoCurly_P : … | '(' ')' | … | ExprOrAttr` and
        // `ExprOrAttr : … | '(' Expr4 ')'`.  Callers that arrive through
        // [`Parser::expr3`] have already dealt with brackets (there a `(…)`
        // may also be a `TypedBinding`), but the ones that ask for an
        // `Expr3NoCurly` in its own right — the `'record' Expr3NoCurly …` of
        // `RecordUpdate`, `Record` and `RecordSig` — have not.
        if self.at_sym(Sym::SymOpenParen)? {
            let g = self.group(ru)?;
            return self.group_as_expr(g);
        }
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
                Ok(Expr::IdiomBrackets(
                    r,
                    Box::new(IdiomBrackets {
                        name: None,
                        exprs: Box::new([]),
                    }),
                ))
            }
            Token::TokSymbol(Sym::SymOpenIdiomBracket(_), _) => self.idiom_brackets(ru, None),
            Token::TokQual_(q) if q.token == QualifiableToken::QualEmptyIdiom => {
                let (q, r) = self.qualified_token()?;
                Ok(Expr::IdiomBrackets(
                    r,
                    Box::new(IdiomBrackets {
                        name: Some(q),
                        exprs: Box::new([]),
                    }),
                ))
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
                        return Ok(Expr::As(r, Box::new(As { name: x, expr: e })));
                    }
                    return self.fail_unexpected();
                }
                Ok(Expr::Ident(Box::new(q)))
            }
            Token::TokLiteral(l) => {
                let l = l.clone();
                let _ = self.advance()?;
                Ok(Expr::Lit(l.range, Box::new(l.thing)))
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
            Token::TokId(..) | Token::TokQId(_) => Ok(Expr::Ident(Box::new(self.qid()?))),
            Token::TokLiteral(l) => {
                let l = l.clone();
                let _ = self.advance()?;
                Ok(Expr::Lit(l.range, Box::new(l.thing)))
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
        Ok(Expr::IdiomBrackets(
            r,
            Box::new(IdiomBrackets {
                name: q,
                exprs: es.into_vec().into_boxed_slice(),
            }),
        ))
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
            return Ok(Expr::Rec(
                kwr,
                Box::new(Rec {
                    range: r,
                    assignments: fs.into_boxed_slice(),
                }),
            ));
        }
        if let Some(w) = self.try_kw(Keyword::KwWhere)? {
            let ds = self.declarations0()?;
            let r = fuse_ranges([self.r(kw), self.r(w), get_range(ds.as_slice())]);
            return Ok(Expr::RecWhere(
                kwr,
                Box::new(RecWhere {
                    range: r,
                    decls: ds.into_boxed_slice(),
                }),
            ));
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
            return Ok(Expr::RecUpdate(
                kwr,
                Box::new(RecUpdate {
                    range: r,
                    expr: e,
                    fields: fs.into_boxed_slice(),
                }),
            ));
        }
        let w = self.expect_kw(Keyword::KwWhere)?;
        let ds = self.declarations0()?;
        let r = fuse_ranges([self.r(kw), e.range(), self.r(w), get_range(ds.as_slice())]);
        Ok(Expr::RecUpdateWhere(
            kwr,
            Box::new(RecUpdateWhere {
                range: r,
                expr: e,
                decls: ds.into_boxed_slice(),
            }),
        ))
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
            return Ok(RecordAssignment::FieldAssignment(
                self.field_assignment(ru)?,
            ));
        }
        // `ModuleAssignment ::= ModuleName OpenArgs ImportDirective`.
        let m = self.module_name()?;
        let es = self.open_args(ru)?;
        let dir = self.import_directive()?;
        Ok(RecordAssignment::ModuleAssignment(ModuleAssignment {
            qname: m,
            expr: es.into_boxed_slice(),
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
        //
        // The first of these is one of the seven documented shift/reduce
        // conflicts (`Parser.y`'s `%expect` comment):
        //
        // ```text
        //   Expr2        -> 'let' Declarations . LetBody
        //   TypedBinding -> '(' 'let' Declarations . ')'
        //     ')'   shift, and enter state 486
        // ```
        //
        // Happy shifts, so a `)` here commits to the telescoping-let
        // `TypedBinding`.  Anything else — in practice `in` — is the
        // `LetBody` of an `Expr2`, which a parenthesised `Expr4` can reach
        // through `ExprOrAttr : '(' Expr4 ')'` and
        // `Application_P : Expr2_P(recordUpdate)`.
        let mut lead: Option<Expr> = None;
        if kind == GroupKind::Paren && attrs.is_empty() {
            if let Some(i) = self.try_kw(Keyword::KwLet)? {
                let ds = self.declarations()?;
                if self.at_sym(Sym::SymCloseParen)? {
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
                // `LetBody : 'in' Expr`.
                let _ = self.expect_kw(Keyword::KwIn)?;
                let b = self.expr(ru)?;
                let r = fuse_ranges([self.r(i), ds.range(), b.range()]);
                lead = Some(Expr::Let(
                    r,
                    Box::new(Let {
                        decls: ds,
                        body: Some(b),
                    }),
                ));
            }
            if lead.is_none() && self.at_kw(Keyword::KwOpen)? {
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

        let e = match lead {
            // The `Expr2` is already a whole `Expr1`, so only `Expr4`'s
            // `Expr1 '=' Expr` can still follow it.
            Some(e) => self.expr4_tail(ru, e)?,
            None => self.expr4(ru)?,
        };
        // `getRange ($1,$2,$3)` (`Paren`, `HiddenArg`, `TBind`, …): the
        // brackets and everything between them.
        let (body, inner) = if let Some(colon) = self.try_sym(Sym::SymColon)? {
            let t = self.expr(ru)?;
            // `self.r`: the token's interval in this file.  An `Interval`'s
            // own range has no file, and `fuseRange` of ranges in different
            // files keeps the left one, dropping the `:`.
            let inner = e.range().fuse(&self.r(colon)).fuse(&t.range());
            (GroupBody::Typed(e, Some(colon.start), t), inner)
        } else {
            let inner = e.range();
            (GroupBody::Expr(e), inner)
        };
        let close = self.group_close(kind)?;
        Ok(Group {
            kind,
            range: open.fuse(&inner).fuse(&close),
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
        let g = self.reattach_group_attributes(g)?;
        match (g.kind, g.body) {
            (GroupKind::Paren, GroupBody::Empty) => Ok(Expr::Absurd(g.open.fuse(&g.close))),
            (GroupKind::Paren, GroupBody::Expr(e)) => Ok(Expr::Paren(g.range, Box::new(e))),
            (GroupKind::Brace, GroupBody::Empty) => {
                let r = g.open.fuse(&g.close);
                Ok(Expr::HiddenArg(
                    r.clone(),
                    Box::new(unnamed(Expr::Absurd(r))),
                ))
            }
            (GroupKind::Brace, GroupBody::Expr(e)) => {
                let ne = maybe_named(self, e)?;
                Ok(Expr::HiddenArg(g.range, Box::new(ne)))
            }
            (GroupKind::DoubleBrace, GroupBody::Empty) => {
                let r = g.open.fuse(&g.close);
                Ok(Expr::InstanceArg(
                    r.clone(),
                    Box::new(unnamed(Expr::Absurd(r))),
                ))
            }
            (GroupKind::DoubleBrace, GroupBody::Expr(e)) => {
                let ne = maybe_named(self, e)?;
                Ok(Expr::InstanceArg(g.range, Box::new(ne)))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// `Expr4` inside a bracket may itself be
    /// `Attributes1 Application3 '->' Expr`, so attributes consumed by
    /// [`Parser::group`] can still belong to the domain of a function type.
    /// Put them back where they belong; anywhere else they are a parse error,
    /// as upstream.
    fn reattach_group_attributes(&mut self, g: Group) -> ParseResult<Group> {
        if g.attrs.is_empty() {
            return Ok(g);
        }
        let Group {
            kind,
            open,
            close,
            range,
            attrs,
            body,
        } = g;
        let GroupBody::Expr(Expr::Fun(r, f)) = body else {
            return self.fail_unexpected();
        };
        let Fun { domain, codomain } = *f;
        let dom = apply_attrs_drop_tactic(self, &attrs, domain)?;
        let r = get_range(attrs.as_slice()).fuse(&r);
        Ok(Group {
            kind,
            open,
            close,
            range,
            attrs: Vec::new(),
            body: GroupBody::Expr(Expr::Fun(
                r,
                Box::new(Fun {
                    domain: dom,
                    codomain,
                }),
            )),
        })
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
            GroupBody::Typed(binders, colon, ty) => {
                // Happy reduces the binders with the `:` as lookahead.
                let bs = self.reducing_before(colon, |p| match kind {
                    // `TBindWithHiding : BIdsWithHiding ':' Expr`
                    GroupKind::Paren => p.bids_with_hiding(binders),
                    // `TBind : CommaBIds ':' Expr`
                    GroupKind::Brace | GroupKind::DoubleBrace => p.comma_bids(binders),
                })?;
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
                TypedBinding::TBind(r, Box::new(TBind { binders: bs, ty }))
            }
            GroupBody::Empty | GroupBody::Expr(_) => return self.fail_unexpected(),
        };
        // Hiding.
        let b = match kind {
            GroupKind::Paren => b,
            GroupKind::Brace => with_hidden(b),
            GroupKind::DoubleBrace => with_instance(b),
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
            let (n, me) = x.thing.thing.clone();
            let p = match me {
                None => None,
                Some(e) => Some(expr_to_pattern(self, e)?),
            };
            out.push(update_named_arg(
                |_| Binder {
                    pattern: p.map(Box::new),
                    name_origin: BinderNameOrigin::UserBinderName,
                    name: BoundName::from_name(n),
                },
                x,
            ));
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
        if let Expr::Equal(_, eq) = &e {
            let lhs = match &eq.lhs {
                Expr::Ident(q) => Some(Some((**q).clone())),
                Expr::Underscore(..) => Some(None),
                _ => None,
            };
            let rhs = match &eq.rhs {
                Expr::Ident(q) => Some(Ok((**q).clone())),
                Expr::Underscore(rr, _) => Some(Err(rr.clone())),
                _ => None,
            };
            if let (Some(lhs), Some(rhs)) = (lhs, rhs) {
                let na = mk_named_arg(self, lhs, rhs)?;
                let b = update_named_arg(Binder::new, na);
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
    ///
    /// Not reachable from any entry point: in an expression the telescope is
    /// recognised by [`Parser::expr`] out of the items it has already parsed.
    /// It is kept because `Telescope1` is part of the grammar and a future
    /// caller (a telescope-only entry point for the interaction mode) will
    /// want it.
    #[allow(dead_code)]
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
        let close = g.close.start();
        let GroupBody::Expr(e) = g.body else {
            return self.fail_unexpected();
        };
        let attrs = g.attrs;
        // `'(' Application ')'`: without attributes and without a dot, a
        // parenthesised *pattern* binder.
        if kind == GroupKind::Paren && attrs.is_empty() && dot.is_none() {
            let p = expr_to_pattern(self, e)?;
            return Ok(BinderItem::Free(List1::singleton(mk_domain_free_(
                |b| b,
                Some(p),
                simple_hole(),
            ))));
        }
        // Happy reduces the binders with the closing bracket as lookahead.
        let bs = self.reducing_before(close, |p| match kind {
            // `"{{" CommaBIds "}}"`: the absurd case is not allowed.
            GroupKind::DoubleBrace => Ok(Ok(p.comma_bids(e)?)),
            _ => Ok(p.comma_bid_and_absurds(e)?),
        })?;
        let bs = match bs {
            Err(es) => return Ok(BinderItem::Exprs(es)),
            Ok(bs) => bs,
        };
        // The argument info the group's attributes and modality apply to.
        let mut ai = default_arg_info();
        match kind {
            GroupKind::Paren => {}
            GroupKind::Brace => hide(&mut ai),
            GroupKind::DoubleBrace => make_instance(&mut ai),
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
                _ => bs.map(|mut b| { b.set_arg_info(ai.clone()); b }),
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
        Ok(Some(expr_to_pattern(self, e)?))
    }

    /// `DomainFreeBinding`: rejects the absurd case.
    fn domain_free_binding(&mut self, ru: bool) -> ParseResult<List1<NamedArg<Binder>>> {
        match self.binder_item(ru)? {
            BinderItem::Free(bs) => Ok(bs),
            BinderItem::Exprs(_) => {
                self.fail("expected sequence of bound identifiers, not absurd pattern")
            }
            // `DomainFreeBindingAbsurd` has no production for an empty
            // `()`/`{}`/`{{}}` (`'(' Application ')'` needs an application,
            // `CommaBIdAndAbsurds` a binder): Happy's own error at the
            // closing bracket, not the `Right` arm's message.
            BinderItem::Absurd(_) | BinderItem::Typed(_) => self.fail_unexpected(),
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
                    out.extend(
                        bs.into_vec()
                            .into_iter()
                            .map(|b| LamBinding::DomainFree(Box::new(b))),
                    );
                }
                BinderItem::Typed(b) => out.push(LamBinding::DomainFull(Box::new(b))),
                BinderItem::Exprs(_) => {
                    return self.fail("expected sequence of bound identifiers, not absurd pattern");
                }
                // As in `domain_free_binding`: no production, Happy's error.
                BinderItem::Absurd(_) => return self.fail_unexpected(),
            }
        }
        Ok(out)
    }
}

/* -------------------------------------------------------------------------- */
/* Lambdas                                                                    */
/* -------------------------------------------------------------------------- */

/// The accumulated result of `LamBinds` / `LamBindsAbsurd`.
#[derive(Default)]
struct LamBindsAcc {
    bindings: Vec<LamBinding>,
    /// `absurdBinding`: a final `()`, `{}` or `{{}}`.
    absurd: Option<Hiding>,
    /// The `Right es` case of `LamBindsAbsurd`: `\ { p () }`.
    exprs: Option<List1<Expr>>,
}

impl<S: TokenSource> Parser<S> {
    /// The `'\\' …` productions:
    ///
    /// ```text
    /// Expr2               : '\\' LamBindings Expr
    /// ExtendedOrAbsurdLam : '\\' [Attributes1] '{' LamClauses '}'
    ///                     | '\\' [Attributes1] 'where' vopen LamWhereClauses close
    ///                     | '\\' [Attributes1] AbsurdLamBindings
    /// ```
    fn lambda(&mut self, ru: bool) -> ParseResult<Expr> {
        let lam = self.expect_sym(Sym::SymLambda)?;
        let lam_r = self.r(lam);
        let attrs = self.attributes()?;

        // `'\\' 'where' vopen LamWhereClauses close`
        if let Some(w) = self.try_kw(Keyword::KwWhere)? {
            let vo = self.vopen()?;
            let cs = self.lam_where_clauses(ru)?;
            self.close()?;
            let r = fuse_ranges([lam_r, self.r(w), self.r(vo)]);
            return ext_lam(self, r, &attrs, reversed(cs));
        }

        // `'\\' '{' …`: either an extended lambda or a hidden binder group.
        // SHIFT/REDUCE: the LALR automaton decides by lookahead over the whole
        // group; we parse the first group once and classify it by the token
        // that follows.
        if self.at_sym(Sym::SymOpenBrace)? {
            let open = self.expect_sym(Sym::SymOpenBrace)?;
            return self.lambda_after_open_brace(ru, lam_r, attrs, open);
        }

        // `'\\' LamBinds …`
        let acc = self.lam_binds(ru, LamBindsAcc::default())?;
        self.lam_after_binds(ru, lam_r, attrs, acc)
    }

    /// The `\ { …` case, after the opening brace has been consumed.
    fn lambda_after_open_brace(
        &mut self,
        ru: bool,
        lam_r: Range,
        attrs: Vec<Attr>,
        open: Interval,
    ) -> ParseResult<Expr> {
        // `\ {}`: `LamBinds ::= '{' '}'`, the hidden absurd binding.
        if self.at_sym(Sym::SymCloseBrace)? {
            let _ = self.expect_sym(Sym::SymCloseBrace)?;
            let acc = self.lam_binds(
                ru,
                LamBindsAcc {
                    absurd: Some(Hiding::Hidden),
                    ..Default::default()
                },
            )?;
            return self.lam_after_binds(ru, lam_r, attrs, acc);
        }
        // A `{-# CATCHALL #-}` can only introduce a clause.
        if self.at_catchall_pragma()? {
            let cs = self.lam_clauses(ru)?;
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let r = fuse_ranges([lam_r, self.r(open), self.r(close)]);
            return ext_lam(self, r, &attrs, reversed(cs));
        }
        let gattrs = self.attributes()?;
        let items = self.application3_possibly_empty(ru)?;

        // `p₁ … pₙ -> e`: an extended lambda.
        if self.at_sym(Sym::SymArrow)? || self.at_semi()? {
            if !gattrs.is_empty() {
                return self.fail_unexpected();
            }
            let first = if self.try_sym(Sym::SymArrow)?.is_some() {
                let e = self.expr(ru)?;
                mk_lam_clause(self, Catchall::NoCatchall, items, RHS::RHS(e))?
            } else {
                match List1::from_vec(items) {
                    None => return self.fail_unexpected(),
                    Some(es) => mk_absurd_lam_clause(self, Catchall::NoCatchall, es)?,
                }
            };
            let mut cs = vec![first];
            while self.try_semi()?.is_some() {
                cs.push(self.lam_clause(ru)?);
            }
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let r = fuse_ranges([lam_r, self.r(open), self.r(close)]);
            let cs = List1::from_vec(cs).expect("LamClauses: non-empty");
            return ext_lam(self, r, &attrs, reversed(cs));
        }

        // Otherwise a hidden binder group: `{x y}`, `{x = y}` or `{x : A}`.
        let e = match List1::from_vec(items) {
            None => return self.fail_unexpected(),
            Some(items) => raw_app(items),
        };
        let e = if let Some(eq) = self.try_sym(Sym::SymEqual)? {
            let rhs = self.expr(ru)?;
            let r = fuse_ranges([e.range(), self.r(eq), rhs.range()]);
            Expr::Equal(r, Box::new(Equal { lhs: e, rhs }))
        } else {
            e
        };
        let item = if self.try_sym(Sym::SymColon)?.is_some() {
            // `LamBinds ::= TypedBinding`, `TypedBinding ::= '{' TBind '}'`.
            let ty = self.expr(ru)?;
            let bs = self.comma_bids(e)?;
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let r = fuse_ranges([self.r(open), self.r(close)]);
            let bs = if gattrs.is_empty() {
                bs
            } else {
                let mut out = Vec::with_capacity(bs.len());
                for b in bs {
                    out.push(apply_attrs(self, &gattrs, set_tactic_attr(&gattrs, b))?);
                }
                List1::from_vec(out).expect("ModalTBind: non-empty")
            };
            let mut b = TypedBinding::TBind(r.clone(), Box::new(TBind { binders: bs, ty }));
            hide(&mut b);
            BinderItem::Typed(b.set_range(r))
        } else {
            let close = self.expect_sym(Sym::SymCloseBrace)?;
            let _ = close;
            match self.comma_bid_and_absurds(e)? {
                Err(es) => BinderItem::Exprs(es),
                Ok(bs) => {
                    let mut ai = default_arg_info();
                    hide(&mut ai);
                    let bs = if gattrs.is_empty() {
                        bs.map(|mut b| { b.set_arg_info(ai.clone()); b })
                    } else {
                        apply_attributes(self, &gattrs, ai, bs)?
                    };
                    BinderItem::Free(bs)
                }
            }
        };
        let mut acc = LamBindsAcc::default();
        self.push_binder_item(&mut acc, item);
        let acc = self.lam_binds(ru, acc)?;
        self.lam_after_binds(ru, lam_r, attrs, acc)
    }

    /// `LamBinds` / `LamBindsAbsurd`: keep taking binder items until one of
    /// them ends the sequence.
    fn lam_binds(&mut self, ru: bool, mut acc: LamBindsAcc) -> ParseResult<LamBindsAcc> {
        while acc.absurd.is_none() && acc.exprs.is_none() && self.at_binder_start()? {
            let item = self.binder_item(ru)?;
            self.push_binder_item(&mut acc, item);
        }
        Ok(acc)
    }

    fn push_binder_item(&mut self, acc: &mut LamBindsAcc, item: BinderItem) {
        match item {
            BinderItem::Free(bs) => acc
                .bindings
                .extend(bs.into_vec().into_iter().map(|b| LamBinding::DomainFree(Box::new(b)))),
            BinderItem::Typed(b) => acc.bindings.push(LamBinding::DomainFull(Box::new(b))),
            BinderItem::Absurd(h) => acc.absurd = Some(h),
            BinderItem::Exprs(es) => acc.exprs = Some(es),
        }
    }

    /// Dispatch on what follows a `LamBinds`:
    ///
    /// ```text
    /// LamBindings       : LamBinds '->'     -- "Absurd lambda cannot have a body."
    /// AbsurdLamBindings : LamBindsAbsurd    -- "Missing body for lambda"
    /// ```
    fn lam_after_binds(
        &mut self,
        ru: bool,
        lam_r: Range,
        attrs: Vec<Attr>,
        acc: LamBindsAcc,
    ) -> ParseResult<Expr> {
        if let Some(es) = acc.exprs {
            return ext_or_abs_lam(self, lam_r, &attrs, Err(es));
        }
        if let Some(arrow) = self.try_sym(Sym::SymArrow)? {
            if acc.absurd.is_some() {
                return self.fail("Absurd lambda cannot have a body.");
            }
            if !attrs.is_empty() {
                // `'\\' Attributes1 AbsurdLamBindings` is the only production
                // with attributes, and it has no body.
                return self.fail("Missing body for lambda");
            }
            let body = self.expr(ru)?;
            let bs = match List1::from_vec(acc.bindings) {
                Some(bs) => bs,
                None => return self.fail_unexpected(),
            };
            // `Lam (getRange ($1,$2,$3))`: `LamBindings`' `'->'` is not in it.
            let _ = arrow;
            let r = fuse_ranges([lam_r, bs.range(), body.range()]);
            return Ok(Expr::Lam(
                r,
                Box::new(Lam {
                    bindings: bs,
                    body,
                }),
            ));
        }
        match acc.absurd {
            None => self.fail("Missing body for lambda"),
            Some(h) => ext_or_abs_lam(self, lam_r, &attrs, Ok((acc.bindings, h))),
        }
    }

    /// `LamClause ::= NonAbsurdLamClause | AbsurdLamClause`.
    fn lam_clause(&mut self, ru: bool) -> ParseResult<LamClause> {
        let catchall = match self.try_catchall_pragma()? {
            Some(r) => Catchall::YesCatchall(r),
            None => Catchall::NoCatchall,
        };
        let items = self.application3_possibly_empty(ru)?;
        if self.try_sym(Sym::SymArrow)?.is_some() {
            let e = self.expr(ru)?;
            return mk_lam_clause(self, catchall, items, RHS::RHS(e));
        }
        // Andreas/FNF: by being more liberal here we avoid shift/reduce and
        // reduce/reduce errors.  Later stages such as scope checking complain
        // if we let something through that we should not.
        match List1::from_vec(items) {
            None => self.fail_unexpected(),
            Some(es) => mk_absurd_lam_clause(self, catchall, es),
        }
    }

    /// `LamClauses ::= LamClauses semi LamClause | AbsurdLamClause semi
    /// LamClause | NonAbsurdLamClause`, in source order.
    fn lam_clauses(&mut self, ru: bool) -> ParseResult<List1<LamClause>> {
        let mut cs = vec![self.lam_clause(ru)?];
        while self.try_semi()?.is_some() {
            cs.push(self.lam_clause(ru)?);
        }
        Ok(List1::from_vec(cs).expect("LamClauses: non-empty"))
    }

    /// `LamWhereClauses ::= LamWhereClauses semi LamClause | LamClause`, in
    /// source order.
    fn lam_where_clauses(&mut self, ru: bool) -> ParseResult<List1<LamClause>> {
        let mut cs = vec![self.lam_clause(ru)?];
        while self.try_semi()?.is_some() {
            if self.at_sym(Sym::SymCloseVirtualBrace)? {
                break;
            }
            cs.push(self.lam_clause(ru)?);
        }
        Ok(List1::from_vec(cs).expect("LamWhereClauses: non-empty"))
    }

    fn at_semi(&mut self) -> ParseResult<bool> {
        let t = self.peek()?;
        Ok(Self::is_sym(t, Sym::SymSemi) || Self::is_sym(t, Sym::SymVirtualSemi))
    }

    /* --- Do-notation ------------------------------------------------------ */

    /// `vopen DoStmts close`.
    fn do_block(&mut self) -> ParseResult<List1<DoStmt>> {
        let _ = self.vopen()?;
        let stmts = self.do_stmts()?;
        self.close()?;
        Ok(stmts)
    }

    /// `DoStmts ::= DoStmt | DoStmt vsemi | DoStmt semi DoStmts`.
    ///
    /// The `DoStmt vsemi` alternative is issue #3046: a trailing virtual semi
    /// before the block closes.
    fn do_stmts(&mut self) -> ParseResult<List1<DoStmt>> {
        let mut out = vec![self.do_stmt()?];
        while self.try_semi()?.is_some() {
            if self.at_sym(Sym::SymCloseVirtualBrace)? || !self.starts_atom(true)? {
                break;
            }
            out.push(self.do_stmt()?);
        }
        Ok(List1::from_vec(out).expect("DoStmts: non-empty"))
    }

    /// `DoStmt ::= Expr DoWhere`.
    fn do_stmt(&mut self) -> ParseResult<DoStmt> {
        let e = self.expr(true)?;
        let cs = self.do_where()?;
        build_do_stmt(self, e, cs)
    }

    /// `DoWhere ::= | 'where' vopen LamWhereClauses close`.
    fn do_where(&mut self) -> ParseResult<Vec<LamClause>> {
        if self.try_kw(Keyword::KwWhere)?.is_none() {
            return Ok(Vec::new());
        }
        let _ = self.vopen()?;
        let cs = self.lam_where_clauses(true)?;
        self.close()?;
        Ok(cs.into_vec())
    }
}

/// Reverse a non-empty list.  The `LamClauses` productions build their list
/// backwards and `extLam` reverses it again; we build forwards and reverse
/// here, so that `extLam` stays a literal port.
fn reversed<T>(xs: List1<T>) -> List1<T> {
    let mut v = xs.into_vec();
    v.reverse();
    List1::from_vec(v).expect("reversed: non-empty")
}

/* -------------------------------------------------------------------------- */
/* Modules and imports                                                        */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `ImportDirective ::= ImportDirective1 ImportDirective | `.
    fn import_directive(&mut self) -> ParseResult<ImportDirective> {
        let mut dir = default_import_dir();
        while let Some(d) = self.import_directive1()? {
            dir = append_import_dir(dir, d);
        }
        Ok(dir)
    }

    /// `ImportDirective1 ::= 'public' | Using | Hiding | RenamingDir`.
    fn import_directive1(&mut self) -> ParseResult<Option<ImportDirective>> {
        if let Some(i) = self.try_kw(Keyword::KwPublic)? {
            let mut d = default_import_dir();
            d.range = self.r(i);
            d.public_open = Some(self.kwr(i));
            return Ok(Some(d));
        }
        if let Some(i) = self.try_kw(Keyword::KwUsing)? {
            // `using` can have an empty list.
            let open = self.expect_sym(Sym::SymOpenParen)?;
            let ns = self.comma_import_names()?;
            let close = self.expect_sym(Sym::SymCloseParen)?;
            let mut d = default_import_dir();
            d.range = fuse_ranges([
                self.r(i),
                self.r(open),
                get_range(ns.as_slice()),
                self.r(close),
            ]);
            d.using = Using::Using(ns);
            return Ok(Some(d));
        }
        if let Some(i) = self.try_kw(Keyword::KwHiding)? {
            // If you want to hide nothing that's fine, isn't it?
            let open = self.expect_sym(Sym::SymOpenParen)?;
            let ns = self.comma_import_names()?;
            let close = self.expect_sym(Sym::SymCloseParen)?;
            let mut d = default_import_dir();
            d.range = fuse_ranges([
                self.r(i),
                self.r(open),
                get_range(ns.as_slice()),
                self.r(close),
            ]);
            d.hiding = ns;
            return Ok(Some(d));
        }
        if let Some(i) = self.try_kw(Keyword::KwRenaming)? {
            let open = self.expect_sym(Sym::SymOpenParen)?;
            let mut rs = Vec::new();
            if !self.at_sym(Sym::SymCloseParen)? {
                rs.push(self.renaming()?);
                while self.try_sym(Sym::SymSemi)?.is_some() {
                    rs.push(self.renaming()?);
                }
            }
            let close = self.expect_sym(Sym::SymCloseParen)?;
            let mut d = default_import_dir();
            d.range = fuse_ranges([
                self.r(i),
                self.r(open),
                get_range(rs.as_slice()),
                self.r(close),
            ]);
            d.renaming = rs;
            return Ok(Some(d));
        }
        Ok(None)
    }

    /// `Renaming ::= ImportName_ 'to' RenamingTarget`.
    fn renaming(&mut self) -> ParseResult<Renaming> {
        let from = self.import_name_(true)?;
        let to_kw = self.to_keyword()?;
        let (fixity, y) = self.renaming_target()?;
        let to = set_imported_name(&from, y);
        Ok(Renaming {
            from,
            to,
            fixity,
            to_range: self.r(to_kw),
        })
    }

    /// `RenamingTarget ::= Id | 'infix' Float Id | 'infixl' Float Id |
    /// 'infixr' Float Id`.
    fn renaming_target(&mut self) -> ParseResult<(Option<Fixity>, Name)> {
        for (kw, assoc) in [
            (Keyword::KwInfix, Associativity::NonAssoc),
            (Keyword::KwInfixL, Associativity::LeftAssoc),
            (Keyword::KwInfixR, Associativity::RightAssoc),
        ] {
            if let Some(i) = self.try_kw(kw)? {
                let d = self.float()?;
                let x = self.id()?;
                let r = self.r(i).fuse(&d.range);
                let f = Fixity::new(r, FixityLevel::Related(PrecedenceLevel(d.thing)), assoc);
                return Ok((Some(f), x));
            }
        }
        Ok((None, self.id()?))
    }

    /// `ImportName_ ::= beginImpDir Id | 'module' beginImpDir Id` and
    /// `ImportName ::= Id | 'module' Id`.
    ///
    /// `imp_dir` says whether we are in the position where upstream pushes the
    /// `imp_dir` lexer state.  That push is the action of `beginImpDir`, an
    /// empty production (`Parser.y:423`) that Happy reduces only once it
    /// holds the lookahead, i.e. the `Id` after it, which was therefore lexed
    /// in the *old* state: that name may be `to` (1lab `Cat.Univalent`'s
    /// `renaming ( to to iso→path ; … )`).  Only the token after it, the
    /// keyword, is lexed in `imp_dir` (`Lexer.x:204`, `endWith` pops it).
    fn import_name_(&mut self, imp_dir: bool) -> ParseResult<ImportedName> {
        if self.try_kw(Keyword::KwModule)?.is_some() {
            if imp_dir {
                self.begin_imp_dir();
            }
            return Ok(ImportedName::ImportedModule(self.id()?));
        }
        if imp_dir {
            self.begin_imp_dir();
        }
        Ok(ImportedName::ImportedName(self.id()?))
    }

    /// `CommaImportNames ::= | CommaImportNames1`, semicolon separated.
    fn comma_import_names(&mut self) -> ParseResult<Vec<ImportedName>> {
        if self.at_sym(Sym::SymCloseParen)? {
            return Ok(Vec::new());
        }
        let mut out = vec![self.import_name_(false)?];
        while self.try_sym(Sym::SymSemi)?.is_some() {
            out.push(self.import_name_(false)?);
        }
        Ok(out)
    }

    /// `OpenArgs ::= | Expr3 OpenArgs`.
    fn open_args(&mut self, ru: bool) -> ParseResult<Vec<Expr>> {
        let mut out = Vec::new();
        while self.starts_atom(false)? {
            let (item, _) = self.atom(ru, false, false, false)?;
            out.push(self.item_as_expr(item)?);
        }
        Ok(out)
    }

    /// Is the next thing `"{{" '...' "}}"`, the record-module-instance
    /// marker?
    ///
    /// LOOKAHEAD: two tokens.  Safe: `{{` and `...` are ordinary tokens on the
    /// same line as the module name and cannot trigger a layout decision.
    fn at_record_module_instance(&mut self) -> ParseResult<bool> {
        if !self.at_open_double_brace()? {
            return Ok(false);
        }
        Ok(Self::is_sym(self.peek_at(1)?, Sym::SymEllipsis))
    }

    /// `"{{" '...' "}}"`.
    fn record_module_instance(&mut self) -> ParseResult<Range> {
        let open = self
            .try_open_double_brace()?
            .expect("record_module_instance: called on `{{`");
        let dots = self.expect_sym(Sym::SymEllipsis)?;
        let close = self.close_double_brace()?;
        Ok(fuse_ranges([open, self.r(dots), close]))
    }
}

/// `defaultImportDir`.
fn default_import_dir() -> ImportDirective {
    ImportDirective {
        range: Range::None,
        using: Using::UseEverything,
        hiding: Vec::new(),
        renaming: Vec::new(),
        public_open: None,
    }
}

/// The `Semigroup` instance of `ImportDirective'`.
fn append_import_dir(i1: ImportDirective, i2: ImportDirective) -> ImportDirective {
    ImportDirective {
        range: i1.range.fuse(&i2.range),
        using: match (i1.using, i2.using) {
            (Using::UseEverything, u) => u,
            (u, Using::UseEverything) => u,
            (Using::Using(mut xs), Using::Using(ys)) => {
                xs.extend(ys);
                Using::Using(xs)
            }
        },
        hiding: {
            let mut xs = i1.hiding;
            xs.extend(i2.hiding);
            xs
        },
        renaming: {
            let mut xs = i1.renaming;
            xs.extend(i2.renaming);
            xs
        },
        public_open: i1.public_open.or(i2.public_open),
    }
}

/// `setImportedName`.
fn set_imported_name(x: &ImportedName, y: Name) -> ImportedName {
    match x {
        ImportedName::ImportedName(_) => ImportedName::ImportedName(y),
        ImportedName::ImportedModule(_) => ImportedName::ImportedModule(y),
    }
}

/* -------------------------------------------------------------------------- */
/* Function clauses                                                           */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `LHS ::= Expr1_P(NoRecordUpdate) {% exprToLHS $1 }`.
    ///
    /// A left-hand side is parsed as an expression and then checked to be a
    /// valid one, so that declarations like `x :: xs ++ ys = e` work when `::`
    /// binds tighter than `++`.  Record updates are excluded at the top level
    /// to keep `record r where …` from clashing with `record R where`.
    fn lhs(&mut self) -> ParseResult<Pattern> {
        let e = self.expr1(false)?;
        expr_to_lhs(self, e)
    }

    /// `WHS ::= | 'with' WithExprs WHS | 'rewrite' UnnamedWithExprs WHS |
    /// 'using' UnnamedWithExprs WHS` — the "With Hand Side", in between the
    /// left and the right hand ones.
    #[allow(clippy::type_complexity)]
    fn whs(&mut self) -> ParseResult<Vec<Result<RewriteEqn, List1<Named<Name, Expr>>>>> {
        let mut out = Vec::new();
        loop {
            if self.try_kw(Keyword::KwWith)?.is_some() {
                let es = self.with_exprs(true)?;
                out.extend(build_with_stmt(self, es)?);
            } else if self.try_kw(Keyword::KwRewrite)?.is_some() {
                let es = self.unnamed_with_exprs(true)?;
                out.push(Ok(RewriteEqn::Rewrite(es.map(|e| ((), e)))));
            } else if self.try_kw(Keyword::KwUsing)?.is_some() {
                let es = self.unnamed_with_exprs(true)?;
                let eqn = build_using_stmt(self, es)?;
                out.push(Ok(eqn));
            } else {
                return Ok(out);
            }
        }
    }

    /// `RHS ::= | '=' Expr | ':' Expr`.
    fn rhs(&mut self) -> ParseResult<RHSOrTypeSigs> {
        if self.try_sym(Sym::SymEqual)?.is_some() {
            return Ok(RHSOrTypeSigs::JustRHS(RHS::RHS(self.expr(true)?)));
        }
        if self.try_sym(Sym::SymColon)?.is_some() {
            return Ok(RHSOrTypeSigs::TypeSigsRHS(self.expr(true)?));
        }
        Ok(RHSOrTypeSigs::JustRHS(RHS::AbsurdRHS))
    }

    /// `WhereClause`.
    ///
    /// ```text
    /// WhereClause : {- empty -}
    ///             | 'where' Declarations0
    ///             | 'module' Attributes Id         'where' Declarations0
    ///             | 'module' Attributes Underscore 'where' Declarations0
    /// ```
    ///
    /// The access modifier on `SomeWhere` is a dummy; it is computed in the
    /// nicifier.
    fn where_clause(&mut self) -> ParseResult<WhereClause> {
        if let Some(w) = self.try_kw(Keyword::KwWhere)? {
            let ds = self.declarations0()?;
            return Ok(WhereClause::AnyWhere(self.r(w), ds.into_boxed_slice()));
        }
        if let Some(m) = self.try_kw(Keyword::KwModule)? {
            let attrs = self.attributes()?;
            let x = if let Some(u) = self.try_sym(Sym::SymUnderscore)? {
                Name::no_name(self.r(u))
            } else {
                self.id()?
            };
            let w = self.expect_kw(Keyword::KwWhere)?;
            let ds = self.declarations0()?;
            let erased = only_erased(self, &attrs)?;
            return Ok(WhereClause::SomeWhere(
                self.r(m).fuse(&self.r(w)),
                Box::new(SomeWhere {
                    erased,
                    name: x,
                    access: Access::PublicAccess,
                    decls: ds.into_boxed_slice(),
                }),
            ));
        }
        Ok(WhereClause::NoWhere)
    }

    /// `FunClause ::= [Attributes1] LHS WHS RHS WhereClause`.
    fn fun_clause(&mut self) -> ParseResult<List1<Declaration>> {
        let attrs = self.attributes()?;
        let lhs = self.lhs()?;
        let with = self.whs()?;
        let rhs = self.rhs()?;
        let wh = self.where_clause()?;
        fun_clause_or_type_sigs(self, &attrs, lhs, with, rhs, wh)
    }
}

/* -------------------------------------------------------------------------- */
/* Sequences of declarations                                                  */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `Declarations ::= vopen Declarations1 close`.
    fn declarations(&mut self) -> ParseResult<List1<Declaration>> {
        let _ = self.vopen()?;
        let ds = self.declarations1()?;
        self.close()?;
        Ok(ds)
    }

    /// `Declarations0 ::= vopen close | Declarations`.
    fn declarations0(&mut self) -> ParseResult<Vec<Declaration>> {
        let _ = self.vopen()?;
        if self.at_sym(Sym::SymCloseVirtualBrace)? {
            self.close()?;
            return Ok(Vec::new());
        }
        // An empty layout block can also be closed by a parse error, e.g.
        // `record R where` immediately followed by a dedented declaration.
        if !self.starts_declaration()? {
            self.close()?;
            return Ok(Vec::new());
        }
        let ds = self.declarations1()?;
        self.close()?;
        Ok(ds.into_vec())
    }

    /// `Declarations1 ::= Declaration semi Declarations1 | Declaration vsemi |
    /// Declaration`.
    fn declarations1(&mut self) -> ParseResult<List1<Declaration>> {
        let mut out: Vec<Declaration> = self.declaration()?.into_vec();
        while self.try_semi()?.is_some() {
            // Issue #3046: a trailing (virtual) semicolon is allowed.
            if !self.starts_declaration()? {
                break;
            }
            out.extend(self.declaration()?.into_vec());
        }
        Ok(List1::from_vec(out).expect("Declarations1: non-empty"))
    }

    /// `TopDeclarations ::= | Declarations1`.
    fn top_declarations(&mut self) -> ParseResult<Vec<Declaration>> {
        if !self.starts_declaration()? {
            return Ok(Vec::new());
        }
        Ok(self.declarations1()?.into_vec())
    }

    /// Could the next token begin a `Declaration`?
    ///
    /// Used only to recognise the end of a block; a token that cannot begin a
    /// declaration ends the block, and [`Parser::close`] then either consumes
    /// the `vclose` or pops the layout block, exactly as the `close ::= vclose
    /// | error {% popBlock }` production does.
    fn starts_declaration(&mut self) -> ParseResult<bool> {
        if self.starts_atom(false)? {
            return Ok(true);
        }
        let t = self.peek()?;
        Ok(match t {
            Token::TokKeyword(k, _) => matches!(
                k,
                Keyword::KwField
                    | Keyword::KwData
                    | Keyword::KwCoData
                    | Keyword::KwRecord
                    | Keyword::KwInfix
                    | Keyword::KwInfixL
                    | Keyword::KwInfixR
                    | Keyword::KwVariable
                    | Keyword::KwMutual
                    | Keyword::KwInterleaved
                    | Keyword::KwAbstract
                    | Keyword::KwPrivate
                    | Keyword::KwInstance
                    | Keyword::KwMacro
                    | Keyword::KwPostulate
                    | Keyword::KwPrimitive
                    | Keyword::KwImport
                    | Keyword::KwOpen
                    | Keyword::KwModule
                    | Keyword::KwSyntax
                    | Keyword::KwPatternSyn
                    | Keyword::KwUnquoteDecl
                    | Keyword::KwUnquoteDef
                    | Keyword::KwOpaque
                    | Keyword::KwUnfolding
                    | Keyword::KwConstructor
                    | Keyword::KwInductive
                    | Keyword::KwCoInductive
                    | Keyword::KwEta
                    | Keyword::KwNoEta
            ),
            Token::TokSymbol(Sym::SymOpenPragma, _) => true,
            // Upstream `Parser.y:1313`:
            //   `Declaration : .. | Attributes1 LHS WHS RHS WhereClause`
            // so an attribute starts a declaration.  Omitting this did not
            // produce a parse error -- it silently ENDED the layout block, so
            // `postulate { @0 A : Set }` parsed as an empty postulate and the
            // declaration vanished from the tree.
            Token::TokSymbol(Sym::SymAs, _) => true,
            _ => false,
        })
    }

    /// `Declaration`: the dispatcher over all the kinds of declaration.
    fn declaration(&mut self) -> ParseResult<List1<Declaration>> {
        let one = |d| Ok(List1::singleton(d));
        let t = self.peek()?.clone();
        match &t {
            Token::TokSymbol(Sym::SymOpenPragma, _) => {
                let p = self.declaration_pragma()?;
                one(Declaration::Pragma(Box::new(p)))
            }
            Token::TokKeyword(k, i) => {
                let i = *i;
                match k {
                    Keyword::KwField => one(self.fields()?),
                    Keyword::KwData => self.data_decl().map(List1::singleton),
                    // `record` begins either a `Record`/`RecordSig`
                    // declaration or a `FunClause` whose left-hand side is
                    // one of the two `Expr3NoCurly_P` record expressions:
                    //
                    // ```text
                    // Record   : 'record' [Attributes1] Expr3NoCurly TypedUntypedBindings …
                    // Expr3NoCurly_P : … | 'record' '{' RecordAssignments '}'
                    //                    | 'record' 'where' Declarations0
                    // ```
                    //
                    // `Expr3NoCurly` can start with neither `{` (that is
                    // `Expr3Curly`) nor `where`, so those two tokens decide
                    // it.  LOOKAHEAD: one token past `record`; safe, because
                    // `record` is not a layout keyword, so no virtual token
                    // can appear between the two.
                    Keyword::KwRecord
                        if Self::is_sym(self.peek_at(1)?, Sym::SymOpenBrace)
                            || Self::is_kw(self.peek_at(1)?, Keyword::KwWhere) =>
                    {
                        self.fun_clause()
                    }
                    Keyword::KwRecord => self.record_decl().map(List1::singleton),
                    Keyword::KwInfix | Keyword::KwInfixL | Keyword::KwInfixR => {
                        one(self.infix_decl()?)
                    }
                    Keyword::KwVariable => one(self.generalize()?),
                    Keyword::KwMutual | Keyword::KwInterleaved => one(self.mutual()?),
                    Keyword::KwAbstract => {
                        let _ = self.advance()?;
                        one(Declaration::Abstract(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwPrivate => {
                        let _ = self.advance()?;
                        one(Declaration::Private(
                            self.kwr(i),
                            Origin::UserWritten,
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwInstance => {
                        let _ = self.advance()?;
                        one(Declaration::InstanceB(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwMacro => {
                        let _ = self.advance()?;
                        one(Declaration::Macro(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwPostulate => {
                        let _ = self.advance()?;
                        one(Declaration::Postulate(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwPrimitive => {
                        let _ = self.advance()?;
                        one(Declaration::Primitive(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwOpaque => {
                        let _ = self.advance()?;
                        one(Declaration::Opaque(
                            self.kwr(i),
                            self.declarations0()?.into_boxed_slice(),
                        ))
                    }
                    Keyword::KwUnfolding => {
                        let _ = self.advance()?;
                        let mut ns = Vec::new();
                        while self.at_qid()? {
                            ns.push(self.qid()?);
                        }
                        one(Declaration::Unfolding(self.kwr(i), ns.into_boxed_slice()))
                    }
                    Keyword::KwImport => one(self.import_decl(OpenShortHand::DontOpen)?),
                    Keyword::KwOpen => self.open_or_import().map(List1::singleton),
                    Keyword::KwModule => self.module_or_macro().map(List1::singleton),
                    Keyword::KwSyntax => one(self.syntax_decl()?),
                    Keyword::KwPatternSyn => one(self.pattern_syn()?),
                    Keyword::KwUnquoteDecl | Keyword::KwUnquoteDef => one(self.unquote_decl()?),
                    _ => self.fun_clause(),
                }
            }
            _ => self.fun_clause(),
        }
    }

    /* --- data ------------------------------------------------------------ */

    /// `Data`, `DataSig` and `Constructor`.
    fn data_decl(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwData)?;
        // `Constructor ::= 'data' '_' 'where' Declarations0`
        if let Some(u) = self.try_sym(Sym::SymUnderscore)? {
            let w = self.expect_kw(Keyword::KwWhere)?;
            let ds = self.declarations0()?;
            let r = fuse_ranges([self.r(kw), self.r(u), self.r(w)]);
            return Ok(Declaration::LoneConstructor(
                kw_range(&r),
                ds.into_boxed_slice(),
            ));
        }
        let attrs = self.attributes()?;
        let x = self.id()?;
        let tel = self.typed_untyped_bindings()?;
        if let Some(c) = self.try_sym(Sym::SymColon)? {
            let e = self.expr(true)?;
            let erased = only_erased(self, &attrs)?;
            if let Some(w) = self.try_kw(Keyword::KwWhere)? {
                let ds = self.declarations0()?;
                let r = fuse_ranges([
                    self.r(kw),
                    get_range(attrs.as_slice()),
                    x.range(),
                    get_range(tel.as_slice()),
                    self.r(c),
                    e.range(),
                    self.r(w),
                    get_range(ds.as_slice()),
                ]);
                return Ok(Declaration::Data(
                    r,
                    Box::new(Data {
                        erased,
                        name: x,
                        params: tel.into_boxed_slice(),
                        ty: e,
                        constructors: ds.into_boxed_slice(),
                    }),
                ));
            }
            let r = fuse_ranges([
                self.r(kw),
                get_range(attrs.as_slice()),
                x.range(),
                get_range(tel.as_slice()),
                self.r(c),
                e.range(),
            ]);
            return Ok(Declaration::DataSig(
                r,
                Box::new(DataSig {
                    erased,
                    name: x,
                    params: tel.into_boxed_slice(),
                    ty: e,
                }),
            ));
        }
        // New case for when we already had a `DataSig`: the sort may be
        // omitted.
        if !attrs.is_empty() {
            return self.fail_unexpected();
        }
        let w = self.expect_kw(Keyword::KwWhere)?;
        let ds = self.declarations0()?;
        let r = fuse_ranges([
            self.r(kw),
            x.range(),
            get_range(tel.as_slice()),
            self.r(w),
            get_range(ds.as_slice()),
        ]);
        Ok(Declaration::DataDef(
            r,
            Box::new(DataDef {
                name: x,
                params: tel.into_boxed_slice(),
                constructors: ds.into_boxed_slice(),
            }),
        ))
    }

    /* --- record ----------------------------------------------------------- */

    /// `Record`, `RecordSig` and `RecordDef`.
    fn record_decl(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwRecord)?;
        let attrs = self.attributes()?;
        // Andreas, 2012-03-16: `Expr3NoCurly` instead of `Id` here removes the
        // (harmless) shift/reduce conflict with record update expressions.
        let ne = self.expr3_no_curly(true, true)?;
        let x = expr_to_name(self, &ne)?;
        let tel = self.typed_untyped_bindings()?;
        if let Some(c) = self.try_sym(Sym::SymColon)? {
            let e = self.expr(true)?;
            let erased = only_erased(self, &attrs)?;
            if let Some(w) = self.try_kw(Keyword::KwWhere)? {
                let (dir, ds) = self.record_declarations()?;
                let r = fuse_ranges([
                    self.r(kw),
                    get_range(attrs.as_slice()),
                    ne.range(),
                    get_range(tel.as_slice()),
                    self.r(c),
                    e.range(),
                    self.r(w),
                    get_range(dir.as_slice()),
                    get_range(ds.as_slice()),
                ]);
                return Ok(Declaration::Record(
                    r,
                    Box::new(Record {
                        erased,
                        name: x,
                        directives: dir.into_boxed_slice(),
                        params: tel.into_boxed_slice(),
                        ty: e,
                        decls: ds.into_boxed_slice(),
                    }),
                ));
            }
            let r = fuse_ranges([
                self.r(kw),
                get_range(attrs.as_slice()),
                ne.range(),
                get_range(tel.as_slice()),
                self.r(c),
                e.range(),
            ]);
            return Ok(Declaration::RecordSig(
                r,
                Box::new(RecordSig {
                    erased,
                    name: x,
                    params: tel.into_boxed_slice(),
                    ty: e,
                }),
            ));
        }
        if !attrs.is_empty() {
            return self.fail_unexpected();
        }
        let w = self.expect_kw(Keyword::KwWhere)?;
        let (dir, ds) = self.record_declarations()?;
        let r = fuse_ranges([
            self.r(kw),
            ne.range(),
            get_range(tel.as_slice()),
            self.r(w),
            get_range(dir.as_slice()),
            get_range(ds.as_slice()),
        ]);
        Ok(Declaration::RecordDef(
            r,
            Box::new(RecordDef {
                name: x,
                directives: dir.into_boxed_slice(),
                params: tel.into_boxed_slice(),
                decls: ds.into_boxed_slice(),
            }),
        ))
    }

    /// `RecordDeclarations ::= vopen RecordDirectives [semi Declarations1]
    /// close`.
    fn record_declarations(&mut self) -> ParseResult<(Vec<RecordDirective>, Vec<Declaration>)> {
        let _ = self.vopen()?;
        let mut dirs = Vec::new();
        let mut decls = Vec::new();
        loop {
            if self.at_sym(Sym::SymCloseVirtualBrace)? || !self.starts_declaration()? {
                break;
            }
            if !self.at_record_directive()? {
                decls = self.declarations1()?.into_vec();
                break;
            }
            dirs.push(self.record_directive()?);
            if self.try_semi()?.is_none() {
                break;
            }
        }
        self.close()?;
        Ok((dirs, decls))
    }

    /// Does the next token start a `RecordDirective` rather than an ordinary
    /// declaration?
    ///
    /// LOOKAHEAD: `pattern` and `instance` also start declarations, so we need
    /// to look one or two tokens further.  Safe: the extra tokens are on the
    /// same line as the keyword, and `instance` has already produced its
    /// `vopen` by the time we look.
    fn at_record_directive(&mut self) -> ParseResult<bool> {
        let kw = match self.peek()? {
            Token::TokKeyword(k, _) => *k,
            _ => return Ok(false),
        };
        Ok(match kw {
            Keyword::KwConstructor
            | Keyword::KwInductive
            | Keyword::KwCoInductive
            | Keyword::KwEta
            | Keyword::KwNoEta => true,
            // `RecordPatternMatching ::= 'pattern'`, as opposed to
            // `PatternSyn ::= 'pattern' Id …`.
            Keyword::KwPatternSyn => {
                let next = self.peek_at(1)?;
                // `TokEOF` counts too: `returnEOF` upstream does not close open
                // layout blocks, so a record ending at end-of-input never gets
                // its `vclose`.  Happy reduces `RecordPatternMatching` here
                // because lookahead `EOF` admits no shift for `PatternSyn`, and
                // `close ::= vclose | error {%% popContext }` takes its error
                // alternative.
                Self::is_sym(next, Sym::SymSemi)
                    || Self::is_sym(next, Sym::SymVirtualSemi)
                    || Self::is_sym(next, Sym::SymCloseVirtualBrace)
                    || matches!(next, Token::TokEOF(_))
            }
            // `'instance' vopen 'constructor' Id close`, as opposed to
            // `InstanceB ::= 'instance' Declarations0`.
            Keyword::KwInstance => {
                Self::is_sym(self.peek_at(1)?, Sym::SymOpenVirtualBrace)
                    && Self::is_kw(self.peek_at(2)?, Keyword::KwConstructor)
            }
            _ => false,
        })
    }

    /// `RecordDirective`.
    fn record_directive(&mut self) -> ParseResult<RecordDirective> {
        if let Some(i) = self.try_kw(Keyword::KwInductive)? {
            return Ok(RecordDirective::Induction(Ranged::new(
                self.r(i),
                Induction::Inductive,
            )));
        }
        if let Some(i) = self.try_kw(Keyword::KwCoInductive)? {
            return Ok(RecordDirective::Induction(Ranged::new(
                self.r(i),
                Induction::CoInductive,
            )));
        }
        if let Some(i) = self.try_kw(Keyword::KwEta)? {
            return Ok(RecordDirective::Eta(Ranged::new(
                self.r(i),
                HasEta0::YesEta,
            )));
        }
        if let Some(i) = self.try_kw(Keyword::KwNoEta)? {
            return Ok(RecordDirective::Eta(Ranged::new(
                self.r(i),
                HasEta0::NoEta(()),
            )));
        }
        if let Some(i) = self.try_kw(Keyword::KwPatternSyn)? {
            return Ok(RecordDirective::PatternOrCopattern(self.r(i)));
        }
        // `RecordConstructorName`.
        if let Some(i) = self.try_kw(Keyword::KwInstance)? {
            let _ = self.vopen()?;
            let _ = self.expect_kw(Keyword::KwConstructor)?;
            let x = self.id()?;
            self.close()?;
            return Ok(RecordDirective::Constructor(
                x,
                IsInstance::InstanceDef(self.kwr(i)),
            ));
        }
        let _ = self.expect_kw(Keyword::KwConstructor)?;
        let x = self.id()?;
        Ok(RecordDirective::Constructor(x, IsInstance::NotInstanceDef))
    }

    /* --- fields, generalisation, fixity ----------------------------------- */

    /// `Fields ::= 'field' ArgTypeSignaturesOrEmpty`.
    fn fields(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwField)?;
        let sigs = self.arg_type_signatures_or_empty()?;
        let fs = sigs
            .into_iter()
            .map(|Arg { info, thing }| match thing {
                Declaration::TypeSig(sig) => {
                    let TypeSig {
                        info: info2,
                        tactic: tac,
                        name: x,
                        ty: t,
                    } = *sig;
                    let inst = match info2.get_hiding() {
                        Hiding::Instance(_) => IsInstance::InstanceDef(KwRange::default()),
                        _ => IsInstance::NotInstanceDef,
                    };
                    Declaration::FieldSig(Box::new(FieldSig {
                        instance: inst,
                        tactic: tac,
                        name: x,
                        ty: Arg { info, thing: t },
                    }))
                }
                _ => unreachable!("Fields: ArgTypeSigs produces only type signatures"),
            })
            .collect();
        Ok(Declaration::Field(self.kwr(kw), fs))
    }

    /// `ArgTypeSignaturesOrEmpty ::= vopen ArgTypeSignatures0 close`.
    fn arg_type_signatures_or_empty(&mut self) -> ParseResult<Vec<Arg<Declaration>>> {
        let _ = self.vopen()?;
        let mut out = Vec::new();
        loop {
            if self.at_sym(Sym::SymCloseVirtualBrace)? || !self.starts_arg_type_sigs()? {
                break;
            }
            out.extend(self.arg_type_sigs()?.into_vec());
            if self.try_semi()?.is_none() {
                break;
            }
        }
        self.close()?;
        Ok(out)
    }

    /// `ArgTypeSignatures ::= vopen ArgTypeSignatures1 close`, the non-empty
    /// variant used by `'instance' ArgTypeSignatures`.
    fn arg_type_signatures(&mut self) -> ParseResult<List1<Arg<Declaration>>> {
        let _ = self.vopen()?;
        let mut out: Vec<Arg<Declaration>> = self.arg_type_sigs()?.into_vec();
        while self.try_semi()?.is_some() {
            if self.at_sym(Sym::SymCloseVirtualBrace)? || !self.starts_arg_type_sigs()? {
                break;
            }
            out.extend(self.arg_type_sigs()?.into_vec());
        }
        self.close()?;
        Ok(List1::from_vec(out).expect("ArgTypeSignatures: non-empty"))
    }

    fn starts_arg_type_sigs(&mut self) -> ParseResult<bool> {
        if self.at_open_double_brace()? {
            return Ok(true);
        }
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..))
            || Self::is_sym(t, Sym::SymAs)
            || Self::is_sym(t, Sym::SymDot)
            || Self::is_sym(t, Sym::SymDotDot)
            || Self::is_sym(t, Sym::SymOpenBrace)
            || Self::is_kw(t, Keyword::KwOverlap)
            || Self::is_kw(t, Keyword::KwInstance))
    }

    /// `ArgTypeSigs`.
    fn arg_type_sigs(&mut self) -> ParseResult<List1<Arg<Declaration>>> {
        if let Some(kw) = self.try_kw(Keyword::KwOverlap)? {
            let (tac, xs) = self.modal_arg_ids()?;
            let _ = self.expect_sym(Sym::SymColon)?;
            let e = self.expr(true)?;
            let mut out = Vec::with_capacity(xs.len());
            for x in xs {
                let mut d = x.map(|x| type_sig(default_arg_info(), tac.clone(), x, e.clone()));
                match d.get_hiding() {
                    Hiding::Instance(_) => {
                        make_instance_(Overlappable::YesOverlap, &mut d);
                        out.push(d);
                    }
                    _ => {
                        let r = self.r(kw);
                        return parse_error_range(
                            self,
                            &r,
                            "The 'overlap' keyword only applies to instance fields (fields marked with {{ }})",
                        );
                    }
                }
            }
            return Ok(List1::from_vec(out).expect("ArgTypeSigs: non-empty"));
        }
        if self.at_kw(Keyword::KwInstance)? {
            let _ = self.expect_kw(Keyword::KwInstance)?;
            let sigs = self.arg_type_signatures()?;
            return Ok(sigs.map(|a| {
                a.map(|d| match d {
                    Declaration::TypeSig(mut sig) => {
                        make_instance(&mut sig.info);
                        Declaration::TypeSig(sig)
                    }
                    _ => unreachable!("ArgTypeSigs: not a type signature"),
                })
            }));
        }
        let (tac, xs) = self.modal_arg_ids()?;
        let _ = self.expect_sym(Sym::SymColon)?;
        let e = self.expr(true)?;
        Ok(xs.map(|x| x.map(|x| type_sig(default_arg_info(), tac.clone(), x, e.clone()))))
    }

    /// `ModalArgTypeSigs ::= ModalArgIds ':' Expr`.
    fn modal_arg_type_sigs(&mut self) -> ParseResult<List1<Declaration>> {
        let (tac, xs) = self.modal_arg_ids()?;
        let _ = self.expect_sym(Sym::SymColon)?;
        let e = self.expr(true)?;
        Ok(xs.map(|Arg { info, thing: x }| type_sig(info, tac.clone(), x, e.clone())))
    }

    /// `Generalize ::= 'variable' Block0(ModalArgTypeSigs)`.
    fn generalize(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwVariable)?;
        let _ = self.vopen()?;
        let mut out: Vec<Declaration> = Vec::new();
        loop {
            if self.at_sym(Sym::SymCloseVirtualBrace)? || !self.starts_arg_type_sigs()? {
                break;
            }
            out.extend(self.modal_arg_type_sigs()?.into_vec());
            if self.try_semi()?.is_none() {
                break;
            }
        }
        self.close()?;
        Ok(Declaration::Generalize(
            self.kwr(kw),
            out.into_boxed_slice(),
        ))
    }

    /// `Infix ::= ('infix' | 'infixl' | 'infixr') Float SpaceBIds`.
    fn infix_decl(&mut self) -> ParseResult<Declaration> {
        for (kw, assoc) in [
            (Keyword::KwInfix, Associativity::NonAssoc),
            (Keyword::KwInfixL, Associativity::LeftAssoc),
            (Keyword::KwInfixR, Associativity::RightAssoc),
        ] {
            if let Some(i) = self.try_kw(kw)? {
                let d = self.float()?;
                let xs = self.space_bids()?;
                let r = fuse_ranges([self.r(i), d.range.clone(), xs.range()]);
                let f = Fixity::new(r, FixityLevel::Related(PrecedenceLevel(d.thing)), assoc);
                return Ok(Declaration::Infix(Box::new(Infix {
                    fixity: f,
                    names: xs,
                })));
            }
        }
        self.fail_unexpected()
    }

    /// `Mutual ::= 'mutual' Declarations0 | 'interleaved' 'mutual'
    /// Declarations0`.
    fn mutual(&mut self) -> ParseResult<Declaration> {
        if let Some(i) = self.try_kw(Keyword::KwInterleaved)? {
            let j = self.expect_kw(Keyword::KwMutual)?;
            let ds = self.declarations0()?;
            let r = self.r(i).fuse(&self.r(j));
            return Ok(Declaration::InterleavedMutual(
                kw_range(&r),
                ds.into_boxed_slice(),
            ));
        }
        let i = self.expect_kw(Keyword::KwMutual)?;
        Ok(Declaration::Mutual(self.kwr(i), self.declarations0()?.into_boxed_slice()))
    }
}

/* -------------------------------------------------------------------------- */
/* Modules, imports and the rest of the declarations                          */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `Import ::= MaybeOpen 'import' ModuleName OpenArgs ImportDirective`.
    fn import_decl(&mut self, open: OpenShortHand) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwImport)?;
        let m = self.module_name()?;
        let es = self.open_args(true)?;
        let dir = self.import_directive()?;
        Ok(Declaration::Import(Box::new(Import {
            open,
            kw: self.kwr(kw),
            name: m,
            as_or_args: ImportAs::RawOpenArgs(es.into_boxed_slice()),
            directive: dir,
        })))
    }

    /// The three things that can start with `open`.
    fn open_or_import(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwOpen)?;
        // `MaybeOpen 'import' …`
        if self.at_kw(Keyword::KwImport)? {
            return self.import_decl(OpenShortHand::DoOpen(self.kwr(kw)));
        }
        // `'open' 'module' Attributes Id TypedUntypedBindings '='
        //   ModuleApplication ImportDirective`
        if let Some(m) = self.try_kw(Keyword::KwModule)? {
            let attrs = self.attributes()?;
            let x = self.id()?;
            let tel = self.typed_untyped_bindings()?;
            let _ = self.expect_sym(Sym::SymEqual)?;
            let ma = self.module_application(tel.into_iter().map(add_type).collect())?;
            let dir = self.import_directive()?;
            let erased = only_erased(self, &attrs)?;
            let r = fuse_ranges([
                self.r(kw),
                self.r(m),
                get_range(attrs.as_slice()),
                x.range(),
                ma.range(),
                dir.range(),
            ]);
            return Ok(Declaration::ModuleMacro(
                r,
                Box::new(ModuleMacro {
                    erased,
                    name: x,
                    application: ma,
                    open: OpenShortHand::DoOpen(self.kwr(kw)),
                    directive: dir,
                }),
            ));
        }
        self.open_decl_after_kw(kw)
    }

    /// `Open`, from the `open` keyword on.
    fn open_decl(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwOpen)?;
        self.open_decl_after_kw(kw)
    }

    fn open_decl_after_kw(&mut self, kw: Interval) -> ParseResult<Declaration> {
        let m = self.module_name()?;
        // `'open' ModuleName "{{" '...' "}}" ImportDirective`
        if self.at_record_module_instance()? {
            let _ = self.record_module_instance()?;
            let dir = self.import_directive()?;
            let r = m.range();
            return Ok(Declaration::Private(
                KwRange::default(),
                Origin::Inserted,
                Box::new([Declaration::ModuleMacro(
                    r.clone(),
                    Box::new(ModuleMacro {
                        erased: default_erased(),
                        name: Name::no_name(r.beginning_of()),
                        application: ModuleApplication::RecordModuleInstance(r, Box::new(m)),
                        open: OpenShortHand::DoOpen(self.kwr(kw)),
                        directive: dir,
                    }),
                )]),
            ));
        }
        let es = self.open_args(true)?;
        let dir = self.import_directive()?;
        if es.is_empty() {
            return Ok(Declaration::Open(
                self.kwr(kw),
                Box::new(Open {
                    name: m,
                    directive: dir,
                }),
            ));
        }
        // `open M e₁ … eₙ` is sugar for an inserted private module macro.
        let r = fuse_ranges([self.r(kw), m.range(), get_range(es.as_slice()), dir.range()]);
        let app_range = m.range().fuse(&get_range(es.as_slice()));
        let name = Name::no_name(m.range().beginning_of());
        Ok(Declaration::Private(
            KwRange::default(),
            Origin::Inserted,
            Box::new([Declaration::ModuleMacro(
                r,
                Box::new(ModuleMacro {
                    erased: default_erased(),
                    name,
                    application: ModuleApplication::SectionApp(
                        app_range,
                        Box::new(SectionApp {
                            telescope: Box::new([]),
                            name: m,
                            args: es.into_boxed_slice(),
                        }),
                    ),
                    open: OpenShortHand::DoOpen(self.kwr(kw)),
                    directive: dir,
                }),
            )]),
        ))
    }

    /// `ModuleApplication ::= ModuleName "{{" '...' "}}" | ModuleName
    /// OpenArgs`.
    fn module_application(&mut self, ts: Vec<TypedBinding>) -> ParseResult<ModuleApplication> {
        let m = self.module_name()?;
        if self.at_record_module_instance()? {
            let dots = self.record_module_instance()?;
            if !ts.is_empty() {
                return self
                    .fail("No bindings allowed for record module with non-canonical implicits");
            }
            return Ok(ModuleApplication::RecordModuleInstance(
                m.range().fuse(&dots),
                Box::new(m),
            ));
        }
        let es = self.open_args(true)?;
        let r = m.range().fuse(&get_range(es.as_slice()));
        Ok(ModuleApplication::SectionApp(
            r,
            Box::new(SectionApp {
                telescope: ts.into_boxed_slice(),
                name: m,
                args: es.into_boxed_slice(),
            }),
        ))
    }

    /// `Module` and the unqualified `ModuleMacro`.
    fn module_or_macro(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwModule)?;
        let attrs = self.attributes()?;
        let (m, underscore) = if let Some(u) = self.try_sym(Sym::SymUnderscore)? {
            (QName::QName(Name::no_name(self.r(u))), true)
        } else {
            (self.module_name()?, false)
        };
        let tel = self.typed_untyped_bindings()?;
        if self.try_sym(Sym::SymEqual)?.is_some() {
            if underscore {
                return self.fail_unexpected();
            }
            let ma = self.module_application(tel.into_iter().map(add_type).collect())?;
            let dir = self.import_directive()?;
            let erased = only_erased(self, &attrs)?;
            let name = ensure_unqual(self, m)?;
            let r = fuse_ranges([
                self.r(kw),
                get_range(attrs.as_slice()),
                name.range(),
                ma.range(),
                dir.range(),
            ]);
            return Ok(Declaration::ModuleMacro(
                r,
                Box::new(ModuleMacro {
                    erased,
                    name,
                    application: ma,
                    open: OpenShortHand::DontOpen,
                    directive: dir,
                }),
            ));
        }
        let w = self.expect_kw(Keyword::KwWhere)?;
        let ds = self.declarations0()?;
        let erased = only_erased(self, &attrs)?;
        let tel: Vec<TypedBinding> = tel.into_iter().map(add_type).collect();
        let r = fuse_ranges([
            self.r(kw),
            get_range(attrs.as_slice()),
            m.range(),
            get_range(tel.as_slice()),
            self.r(w),
            get_range(ds.as_slice()),
        ]);
        Ok(Declaration::Module(
            r,
            Box::new(ModuleDecl {
                erased,
                name: m,
                telescope: tel.into_boxed_slice(),
                decls: ds.into_boxed_slice(),
            }),
        ))
    }

    /* --- syntax, pattern synonyms, unquoting ------------------------------ */

    /// `Syntax ::= 'syntax' Id HoleNames '=' SimpleIds`.
    ///
    /// Syntax declarations are allowed only for simple names (without holes).
    fn syntax_decl(&mut self) -> ParseResult<Declaration> {
        let _ = self.expect_kw(Keyword::KwSyntax)?;
        let x = self.id()?;
        let holes = self.hole_names()?;
        let _ = self.expect_sym(Sym::SymEqual)?;
        let ids = self.simple_ids()?;
        if x.name_parts().len() != 1 {
            return self
                .fail("Syntax declarations are allowed only for simple names (without holes)");
        }
        match mk_notation(&holes, &ids) {
            Err(err) => self.fail(format!("Malformed syntax declaration: {err}")),
            Ok(n) => Ok(Declaration::Syntax(Box::new(Syntax {
                name: x,
                notation: n,
            }))),
        }
    }

    /// `HoleNames ::= | HoleNames HoleName`.
    fn hole_names(&mut self) -> ParseResult<Vec<NamedArg<HoleName>>> {
        let mut out = Vec::new();
        while self.at_hole_name()? {
            out.push(self.hole_name()?);
        }
        Ok(out)
    }

    fn at_hole_name(&mut self) -> ParseResult<bool> {
        if self.at_open_double_brace()? {
            return Ok(true);
        }
        let t = self.peek()?;
        Ok(matches!(t, Token::TokId(..))
            || Self::is_sym(t, Sym::SymOpenBrace)
            || Self::is_sym(t, Sym::SymOpenParen))
    }

    /// `HoleName`.
    fn hole_name(&mut self) -> ParseResult<NamedArg<HoleName>> {
        if self.at_open_double_brace()? {
            let _ = self.try_open_double_brace()?;
            let h = self.simple_hole_or_named()?;
            let _ = self.close_double_brace()?;
            return Ok(with_instance(h));
        }
        if self.try_sym(Sym::SymOpenBrace)?.is_some() {
            let h = self.simple_hole_or_named()?;
            let _ = self.expect_sym(Sym::SymCloseBrace)?;
            return Ok(with_hidden(h));
        }
        Ok(default_named_arg(self.simple_top_hole()?))
    }

    /// `'{' SimpleHole '}'` versus `'{' SimpleId '=' SimpleHole '}'`.
    ///
    /// LOOKAHEAD: one token past the identifier.  Safe: a `syntax`
    /// declaration is a single logical line and the braces are concrete.
    fn simple_hole_or_named(&mut self) -> ParseResult<NamedArg<HoleName>> {
        if self.at_id()? && Self::is_sym(self.peek_at(1)?, Sym::SymEqual) {
            let x = self.simple_id()?;
            let _ = self.expect_sym(Sym::SymEqual)?;
            let h = self.simple_hole()?;
            return Ok(default_arg(user_named(x, h)));
        }
        Ok(default_named_arg(self.simple_hole()?))
    }

    /// `SimpleTopHole ::= SimpleId | '(' '\\' SimpleIdsOrWildcards '->'
    /// SimpleId ')'`.
    fn simple_top_hole(&mut self) -> ParseResult<HoleName> {
        if self.try_sym(Sym::SymOpenParen)?.is_some() {
            let _ = self.expect_sym(Sym::SymLambda)?;
            let xs = self.simple_ids_or_wildcards()?;
            let _ = self.expect_sym(Sym::SymArrow)?;
            let y = self.simple_id()?;
            let _ = self.expect_sym(Sym::SymCloseParen)?;
            return Ok(HoleName::LambdaHole {
                bind_hole_names: xs,
                name: y,
            });
        }
        Ok(HoleName::ExprHole {
            name: self.simple_id()?,
        })
    }

    /// `SimpleHole ::= SimpleId | '\\' SimpleIdsOrWildcards '->' SimpleId`.
    fn simple_hole(&mut self) -> ParseResult<HoleName> {
        if self.try_sym(Sym::SymLambda)?.is_some() {
            let xs = self.simple_ids_or_wildcards()?;
            let _ = self.expect_sym(Sym::SymArrow)?;
            let y = self.simple_id()?;
            return Ok(HoleName::LambdaHole {
                bind_hole_names: xs,
                name: y,
            });
        }
        Ok(HoleName::ExprHole {
            name: self.simple_id()?,
        })
    }

    /// `SimpleId ::= id`, discarding the interval structure of the name.
    fn simple_id(&mut self) -> ParseResult<RString> {
        match self.peek()? {
            Token::TokId(i, s) => {
                let (i, s) = (*i, *s);
                let _ = self.advance()?;
                Ok(Ranged::new(self.r(i), s))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// `SimpleIdOrWildcard ::= SimpleId | '_'`.
    fn simple_id_or_wildcard(&mut self) -> ParseResult<RString> {
        if let Some(i) = self.try_sym(Sym::SymUnderscore)? {
            return Ok(Ranged::new(self.r(i), intern("_")));
        }
        self.simple_id()
    }

    /// `SimpleIdsOrWildcards`, in source order.
    fn simple_ids_or_wildcards(&mut self) -> ParseResult<List1<RString>> {
        let mut out = vec![self.simple_id_or_wildcard()?];
        while self.at_id()? || self.at_sym(Sym::SymUnderscore)? {
            out.push(self.simple_id_or_wildcard()?);
        }
        Ok(List1::from_vec(out).expect("SimpleIdsOrWildcards: non-empty"))
    }

    /// `SimpleIds`, in source order (the grammar builds it reversed and
    /// reverses it again in `Syntax`).
    fn simple_ids(&mut self) -> ParseResult<Vec<RString>> {
        let mut out = vec![self.simple_id()?];
        while self.at_id()? {
            out.push(self.simple_id()?);
        }
        Ok(out)
    }

    /// `PatternSyn ::= 'pattern' Id PatternSynArgs '=' Expr`.
    fn pattern_syn(&mut self) -> ParseResult<Declaration> {
        let kw = self.expect_kw(Keyword::KwPatternSyn)?;
        let x = self.id()?;
        let args = self.domain_free_bindings(true)?;
        let args_range = get_range(args.as_slice());
        let args = pattern_syn_args(self, args)?;
        let eq = self.expect_sym(Sym::SymEqual)?;
        let e = self.expr(true)?;
        // `e` is moved into `expr_to_pattern`, so take its range first.
        let e_range = e.range();
        let p = expr_to_pattern(self, e)?;
        let r = fuse_ranges([self.r(kw), x.range(), args_range, self.r(eq), e_range]);
        Ok(Declaration::PatternSyn(
            r,
            Box::new(PatternSyn {
                name: x,
                args: args.into_boxed_slice(),
                pattern: p,
            }),
        ))
    }

    /// `UnquoteDecl`.
    fn unquote_decl(&mut self) -> ParseResult<Declaration> {
        if let Some(kw) = self.try_kw(Keyword::KwUnquoteDef)? {
            let xs = self.space_ids()?;
            let _ = self.expect_sym(Sym::SymEqual)?;
            let e = self.expr(true)?;
            let r = self.r(kw).fuse(&e.range());
            return Ok(Declaration::UnquoteDef(
                r,
                Box::new(Unquote {
                    names: xs.into_vec().into_boxed_slice(),
                    expr: e,
                }),
            ));
        }
        let kw = self.expect_kw(Keyword::KwUnquoteDecl)?;
        if let Some(d) = self.try_kw(Keyword::KwData)? {
            let x = self.id()?;
            let (c, cs) = if let Some(c) = self.try_kw(Keyword::KwConstructor)? {
                let xs = self.space_ids()?;
                (Some(c), xs.into_vec())
            } else {
                (None, Vec::new())
            };
            let _ = self.expect_sym(Sym::SymEqual)?;
            let e = self.expr(true)?;
            // `getRange($1, $2, $5)`, or `getRange($1, $2, $4, $7)` with the
            // `constructor` keyword (`Parser.y:1464-1465`).
            let r = match c {
                None => fuse_ranges([self.r(kw), self.r(d), e.range()]),
                Some(c) => fuse_ranges([self.r(kw), self.r(d), self.r(c), e.range()]),
            };
            return Ok(Declaration::UnquoteData(
                r,
                Box::new(UnquoteData {
                    name: x,
                    constructors: cs.into_boxed_slice(),
                    expr: e,
                }),
            ));
        }
        let xs = if self.at_id()? {
            self.space_ids()?.into_vec()
        } else {
            Vec::new()
        };
        let _ = self.expect_sym(Sym::SymEqual)?;
        let e = self.expr(true)?;
        let r = self.r(kw).fuse(&e.range());
        Ok(Declaration::UnquoteDecl(
            r,
            Box::new(Unquote {
                names: xs.into_boxed_slice(),
                expr: e,
            }),
        ))
    }
}

/* -------------------------------------------------------------------------- */
/* Pragmas                                                                    */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// Is the next thing a `{-# CATCHALL #-}` pragma?
    ///
    /// LOOKAHEAD: two tokens, both inside pragma braces, where the layout
    /// algorithm is quiescent.
    fn at_catchall_pragma(&mut self) -> ParseResult<bool> {
        if !self.at_sym(Sym::SymOpenPragma)? {
            return Ok(false);
        }
        Ok(Self::is_kw(self.peek_at(1)?, Keyword::KwCATCHALL))
    }

    /// `CatchallPragma ::= '{-#' 'CATCHALL' '#-}'`.
    fn try_catchall_pragma(&mut self) -> ParseResult<Option<Range>> {
        if !self.at_catchall_pragma()? {
            return Ok(None);
        }
        let open = self.expect_sym(Sym::SymOpenPragma)?;
        let kw = self.expect_kw(Keyword::KwCATCHALL)?;
        let close = self.expect_sym(Sym::SymClosePragma)?;
        Ok(Some(fuse_ranges([self.r(open), self.r(kw), self.r(close)])))
    }

    /// `DeclarationPragma`: every pragma the grammar knows.
    fn declaration_pragma(&mut self) -> ParseResult<Pragma> {
        let open = self.expect_sym(Sym::SymOpenPragma)?;
        let open_r = self.r(open);
        let (kw, kwi) = match self.peek()? {
            Token::TokKeyword(k, i) => (*k, *i),
            _ => return self.fail_unexpected(),
        };
        let _ = self.advance()?;
        let kw_r = self.r(kwi);
        // A pragma with no arguments.
        macro_rules! nullary {
            ($mk:expr) => {{
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r.clone(), kw_r.clone(), self.r(close)]);
                #[allow(clippy::redundant_closure_call)]
                return Ok(($mk)(r));
            }};
        }
        // A pragma taking exactly one qualified name.
        macro_rules! one_qname {
            ($mk:expr) => {{
                let q = self.pragma_qname()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r.clone(), kw_r.clone(), q.range(), self.r(close)]);
                #[allow(clippy::redundant_closure_call)]
                return Ok(($mk)(r, Box::new(q)));
            }};
        }
        match kw {
            // OPTIONS pragmas are not allowed everywhere, but we do not give a
            // parse error here; a better error comes from the type checker.
            Keyword::KwOPTIONS => {
                let ss = self.strings()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r,
                    fuse_ranges(ss.iter().map(|(i, _)| self.r(*i))),
                    self.r(close),
                ]);
                Ok(Pragma::OptionsPragma(
                    r,
                    ss.into_iter().map(|(_, s)| s).collect(),
                ))
            }
            Keyword::KwBUILTIN => {
                // Extra rule to accept the keyword REWRITE also as a built-in.
                let name = if let Some(i) = self.try_kw(Keyword::KwREWRITE)? {
                    Ranged::new(self.r(i), intern("REWRITE"))
                } else {
                    let (i, s) = self.string()?;
                    mk_rstring(self, i, &s)
                };
                let q = self.pragma_qname()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, name.range.clone(), q.range(), self.r(close)]);
                Ok(Pragma::BuiltinPragma(r, name, Box::new(q)))
            }
            Keyword::KwREWRITE => {
                let qs = self.pragma_qnames()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r.clone(),
                    get_range(qs.as_slice()),
                    self.r(close),
                ]);
                Ok(Pragma::RewritePragma(r, kw_r, qs.into_boxed_slice()))
            }
            Keyword::KwFOREIGN => {
                let (i, s) = self.string()?;
                let name = mk_rtext(self, i, &s);
                let code = self.foreign_code()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, self.r(i), self.r(close)]);
                Ok(Pragma::ForeignPragma(
                    r,
                    Box::new(ForeignPragma {
                        backend: name,
                        code: recover_layout(&code),
                    }),
                ))
            }
            Keyword::KwCOMPILE => {
                let (i, s) = self.string()?;
                let name = mk_rtext(self, i, &s);
                let q = self.pragma_qname()?;
                let ss = self.strings()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r,
                    self.r(i),
                    q.range(),
                    fuse_ranges(ss.iter().map(|(i, _)| self.r(*i))),
                    self.r(close),
                ]);
                let words: Vec<&str> = ss.iter().map(|(_, s)| s.as_str()).collect();
                Ok(Pragma::CompilePragma(
                    r,
                    Box::new(CompilePragma {
                        backend: name,
                        name: q,
                        text: words.join(" "),
                    }),
                ))
            }
            Keyword::KwSTATIC => one_qname!(Pragma::StaticPragma),
            Keyword::KwINLINE => {
                let q = self.pragma_qname()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, q.range(), self.r(close)]);
                Ok(Pragma::InlinePragma(r, true, Box::new(q)))
            }
            Keyword::KwNOINLINE => {
                let q = self.pragma_qname()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, q.range(), self.r(close)]);
                Ok(Pragma::InlinePragma(r, false, Box::new(q)))
            }
            Keyword::KwNOT_PROJECTION_LIKE => one_qname!(Pragma::NotProjectionLikePragma),
            Keyword::KwINJECTIVE => one_qname!(Pragma::InjectivePragma),
            Keyword::KwINJECTIVE_FOR_INFERENCE => {
                one_qname!(Pragma::InjectiveForInferencePragma)
            }
            Keyword::KwETA => one_qname!(Pragma::EtaPragma),
            // `ETA_EQUALITY` takes no argument; it attaches to the record that
            // follows.  Upstream `Parser.y` treats it as a nullary pragma.
            Keyword::KwETA_EQUALITY => nullary!(Pragma::EtaEqualityPragma),
            Keyword::KwOVERLAPPABLE
            | Keyword::KwOVERLAPPING
            | Keyword::KwOVERLAPS
            | Keyword::KwINCOHERENT => {
                let mode = match kw {
                    Keyword::KwOVERLAPPABLE => OverlapMode::Overlappable,
                    Keyword::KwOVERLAPPING => OverlapMode::Overlapping,
                    Keyword::KwOVERLAPS => OverlapMode::Overlaps,
                    _ => OverlapMode::Incoherent,
                };
                let qs = self.pragma_qnames1()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, get_range(qs.as_slice()), self.r(close)]);
                Ok(Pragma::OverlapPragma(r, qs.into_boxed_slice(), mode))
            }
            Keyword::KwDISPLAY => {
                let (i, s) = self.string()?;
                let ss = self.strings()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r,
                    self.r(i),
                    fuse_ranges(ss.iter().map(|(i, _)| self.r(*i))),
                    self.r(close),
                ]);
                let mut words = vec![s];
                words.extend(ss.into_iter().map(|(_, s)| s));
                self.parse_display_pragma(r, i.start, &words.join(" "))
            }
            Keyword::KwNO_TERMINATION_CHECK => nullary!(|r| Pragma::TerminationCheckPragma(
                r,
                Box::new(TerminationCheck::NoTerminationCheck)
            )),
            Keyword::KwNON_TERMINATING => {
                nullary!(|r| Pragma::TerminationCheckPragma(
                    r,
                    Box::new(TerminationCheck::NonTerminating)
                ))
            }
            Keyword::KwTERMINATING => {
                nullary!(|r| Pragma::TerminationCheckPragma(
                    r,
                    Box::new(TerminationCheck::Terminating)
                ))
            }
            Keyword::KwNON_COVERING => nullary!(Pragma::NoCoverageCheckPragma),
            Keyword::KwCATCHALL => nullary!(Pragma::CatchallPragma),
            Keyword::KwNO_POSITIVITY_CHECK => nullary!(Pragma::NoPositivityCheckPragma),
            Keyword::KwNO_UNIVERSE_CHECK => nullary!(Pragma::NoUniverseCheckPragma),
            Keyword::KwMEASURE => {
                let x = self.pragma_name()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, x.range(), self.r(close)]);
                Ok(Pragma::TerminationCheckPragma(
                    r.clone(),
                    Box::new(TerminationCheck::TerminationMeasure(r, x)),
                ))
            }
            Keyword::KwIMPOSSIBLE => {
                let ss = self.strings()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r,
                    fuse_ranges(ss.iter().map(|(i, _)| self.r(*i))),
                    self.r(close),
                ]);
                Ok(Pragma::ImpossiblePragma(
                    r,
                    ss.into_iter().map(|(_, s)| s).collect(),
                ))
            }
            Keyword::KwPOLARITY => {
                let x = self.pragma_name()?;
                let mut occs = Vec::new();
                while matches!(self.peek()?, Token::TokString(..)) {
                    let (i, s) = self.string()?;
                    occs.push(parse_polarity(self, i, &s)?);
                }
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([
                    open_r,
                    kw_r,
                    x.range(),
                    get_range(occs.as_slice()),
                    self.r(close),
                ]);
                Ok(Pragma::PolarityPragma(
                    r,
                    Box::new(PolarityPragma {
                        name: x,
                        occurrences: occs.into_boxed_slice(),
                    }),
                ))
            }
            Keyword::KwWARNING_ON_USAGE => {
                let q = self.pragma_qname()?;
                let (lr, s) = self.string_literal()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, q.range(), lr, self.r(close)]);
                Ok(Pragma::WarningOnUsage(r, Box::new(q), s.as_ref().into()))
            }
            Keyword::KwWARNING_ON_IMPORT => {
                let (lr, s) = self.string_literal()?;
                let close = self.expect_sym(Sym::SymClosePragma)?;
                let r = fuse_ranges([open_r, kw_r, lr, self.r(close)]);
                Ok(Pragma::WarningOnImport(r, s.as_ref().into()))
            }
            _ => self.fail_unexpected(),
        }
    }

    /// A `literal` token that has to be a string, as `WARNING_ON_USAGE` and
    /// `WARNING_ON_IMPORT` require.
    fn string_literal(&mut self) -> ParseResult<(Range, std::sync::Arc<str>)> {
        let l = match self.peek()? {
            Token::TokLiteral(l) => l.clone(),
            _ => return self.fail("Expected string literal"),
        };
        let _ = self.advance()?;
        match l.thing {
            Literal::LitString(s) => Ok((l.range, s)),
            _ => self.fail("Expected string literal"),
        }
    }

    /// `parseDisplayPragma`: re-parse the contents of a `DISPLAY` pragma as a
    /// single function clause.
    fn parse_display_pragma(&mut self, r: Range, pos: Position, s: &str) -> ParseResult<Pragma> {
        let bad = "Invalid DISPLAY pragma. Should have form {-# DISPLAY LHS = RHS #-}.";
        let Some(src) = self.src.sub_lexer(pos, s) else {
            return self.fail(bad);
        };
        let mut sub = Parser::new(src);
        let ok = sub.fun_clause();
        let exhausted = sub.src.input_exhausted();
        match ok {
            Ok(ds) if ds.len() == 1 && exhausted => match ds.into_vec().pop() {
                Some(Declaration::FunClause(fc))
                    if matches!(fc.rhs, RHS::RHS(_))
                        && matches!(fc.where_clause, WhereClause::NoWhere)
                        && fc.lhs.rewrite_eqn.is_empty()
                        && fc.lhs.with_expr.is_empty() =>
                {
                    let FunClause { lhs, rhs, .. } = *fc;
                    let RHS::RHS(rhs) = rhs else { unreachable!() };
                    Ok(Pragma::DisplayPragma(
                        r,
                        Box::new(DisplayPragma {
                            lhs: lhs.original_pattern,
                            rhs,
                        }),
                    ))
                }
                _ => self.fail(bad),
            },
            _ => self.fail(bad),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

impl<S: TokenSource> Parser<S> {
    /// `moduleParser`: parse a whole module.
    ///
    /// `File ::= vopen TopDeclarations maybe_vclose`.
    pub fn module_parser(&mut self) -> ParseResult<Module> {
        let _ = self.vopen()?;
        let ds = self.top_declarations()?;
        self.maybe_vclose()?;
        // Happy accepts `%name moduleParser File` only on the `%lexer` EOF
        // token (`Parser.y:79`, `%lexer { lexer } { TokEOF{} }`): a `File`
        // followed by anything else is `happyError` on that token.  Without
        // this, `close`'s `error {% popBlock }` arm let a declaration
        // indented between two layout columns end the module body, and
        // everything after it was silently dropped — `postulate A : Set`
        // then ` postulate B : Set` then an ill-typed `x = Set` at column 1
        // was exit 0 (`scripts/soundness-leads-oracle.sh`, `RejStrayIndent*`).
        if !matches!(self.peek()?, Token::TokEOF(_)) {
            return self.fail_unexpected();
        }
        Ok(figure_out_top_level_module(ds))
    }

    /// `moduleNameParser`: parse a module name.
    pub fn module_name_parser(&mut self) -> ParseResult<QName> {
        let x = self.module_name()?;
        // `%name moduleNameParser ModuleName` accepts only on `TokEOF`, as
        // `moduleParser` above does.
        if !matches!(self.peek()?, Token::TokEOF(_)) {
            return self.fail_unexpected();
        }
        Ok(x)
    }

    /// `exprParser`: parse an expression.  Used in interaction.
    pub fn expr_parser(&mut self) -> ParseResult<Expr> {
        self.expr(true)
    }

    /// `exprWhereParser`: parse an expression followed by a where clause.
    /// Used in interaction.
    pub fn expr_where_parser(&mut self) -> ParseResult<ExprWhere> {
        let e = self.expr(true)?;
        let w = self.where_clause()?;
        Ok(ExprWhere { expr: e, where_clause: w })
    }

    /// `funclauseParser`: parse a single function clause.  Used by
    /// `parseDisplayPragma`.
    pub fn funclause_parser(&mut self) -> ParseResult<List1<Declaration>> {
        self.fun_clause()
    }

    /// `holeContentParser`: parse either an expression `e` or a
    /// `(rewrite | with p <-) e₁ | … | eₙ`.  Used by the interaction mode.
    pub fn hole_content_parser(&mut self) -> ParseResult<HoleContent> {
        if self.at_kw(Keyword::KwWith)?
            || self.at_kw(Keyword::KwRewrite)?
            || self.at_kw(Keyword::KwUsing)?
        {
            let whs = self.whs()?;
            let mut out = Vec::with_capacity(whs.len());
            for w in whs {
                match w {
                    Ok(r) => out.push(r),
                    Err(_) => {
                        return self
                            .fail("Cannot declare a 'with' abstraction from inside a hole.");
                    }
                }
            }
            return Ok(HoleContent::HoleContentRewrite(out.into_boxed_slice()));
        }
        Ok(HoleContent::HoleContentExpr(self.expr(true)?))
    }

    /// `tokensParser`: parse the token stream.  Used by the TeX compiler.
    ///
    /// # This is not "drain the lexer", and the difference is observable
    ///
    /// Upstream's `Tokens`/`TokensR` is a grammar rule over the `Token`
    /// nonterminal (`Parser.y:263`), which is an **explicit alphabet**: it
    /// lists every terminal it accepts.  Exactly one token the lexer can
    /// produce is missing from that list — `SymEndComment`, the misplaced
    /// end-comment `-}` (`Lexer.x:124-125`) — so `tokensParser` *fails* on a
    /// `-}` that is not closing a comment, where a plain drain loop would
    /// accept it.
    ///
    /// Every other lexer output is in the alphabet: `tex` and `comment` are
    /// listed, `TokMarkup` is never lexed (the literate interleaver inserts it
    /// *after* this parser has run) and `TokDummy` is never lexed at all —
    /// `Parser.y:244` says so in a comment of its own.
    ///
    /// The divergence is visible through `Cmd_tokenHighlighting`, which is the
    /// one caller whose result a user sees: `generateTokenInfo` catches the
    /// failure into `Nothing` and prints nothing, so `agda` 2.9.0 emits *no*
    /// highlighting for a file containing a stray `-}` — measured, and the
    /// reason `test/interaction/Token-highlighting-with-parse-error`'s golden
    /// is an empty file.  Draining the lexer instead highlighted the `-}` as
    /// an ordinary symbol, which is highlighting for a file that upstream
    /// refuses to lex.  `scripts/token-highlighting-oracle.sh`'s `RejStray*`
    /// rows hold this against the reference binary.
    pub fn tokens_parser(&mut self) -> ParseResult<Vec<Token>> {
        let mut out = Vec::new();
        loop {
            // Peeked rather than advanced so that the error's position is the
            // offending token's, as Happy's is: `happyError` fires on the
            // lookahead it could not shift.
            if Self::is_sym(self.peek()?, Sym::SymEndComment) {
                return self.fail_unexpected();
            }
            let t = self.advance()?;
            if matches!(t, Token::TokEOF(_)) {
                return Ok(out);
            }
            out.push(t);
        }
    }
}

/// `moduleParser`, as a free function mirroring `Agda.Syntax.Parser`.
pub fn module_parser<S: TokenSource>(src: S) -> ParseResult<Module> {
    Parser::new(src).module_parser()
}

/// `moduleParser` together with the `parseWarnings` the run left behind —
/// what `parseFile`'s `(m, ws)` returns and `Agda.Syntax.Parser.parseFile`
/// then raises with `mapM_ (warning . ParseWarning) ws`.  Some of them are
/// in `errorWarnings` (`MismatchedBrackets_`), so a caller that drops them
/// accepts a file Agda rejects.
pub fn module_parser_with_warnings<S: TokenSource>(
    src: S,
) -> (ParseResult<Module>, Vec<ParseWarning>) {
    let mut p = Parser::new(src);
    let r = p.module_parser();
    let ws = p.src.take_warnings();
    (r, ws)
}

/// `moduleParser` together with the file's `parseAttributes`, which
/// `parseFile` hands on as `srcAttributes` (`Interaction/Imports.hs:218`)
/// for `checkAttributes` once the file's options are known.
pub fn module_parser_with_attributes<S: TokenSource>(
    src: S,
) -> ParseResult<(Module, Vec<Attr>)> {
    let mut p = Parser::new(src);
    let m = p.module_parser()?;
    Ok((m, p.src.take_attributes()))
}

/// Both of the above: `parseFile`'s module, its `parseAttributes`, and its
/// `parseWarnings`.  The warnings are handed back whether or not the parse
/// succeeded; on a failure there is nothing for them to accompany.
pub fn module_parser_with_attributes_and_warnings<S: TokenSource>(
    src: S,
) -> (ParseResult<(Module, Vec<Attr>)>, Vec<ParseWarning>) {
    let mut p = Parser::new(src);
    let r = p.module_parser();
    let ws = p.src.take_warnings();
    (r.map(|m| (m, p.src.take_attributes())), ws)
}

/// `moduleNameParser`.
pub fn module_name_parser<S: TokenSource>(src: S) -> ParseResult<QName> {
    Parser::new(src).module_name_parser()
}

/// `exprParser`.
pub fn expr_parser<S: TokenSource>(src: S) -> ParseResult<Expr> {
    Parser::new(src).expr_parser()
}

/// `exprWhereParser`.
pub fn expr_where_parser<S: TokenSource>(src: S) -> ParseResult<ExprWhere> {
    Parser::new(src).expr_where_parser()
}

/// `parsePosString exprWhereParser (startPos Nothing) s`, for a caller that
/// must not instantiate the parser itself.
///
/// The grammar is generic in its token source and so is compiled into every
/// crate that names an instance of it.  The type checker parses one kind of
/// string (`checkFromStringTC`, `Unquote.hs:812`); calling
/// [`expr_where_parser`] from there put a second copy of the whole grammar
/// into the binary (+0.3 MB of text, and that much peak RSS on every run,
/// the ones that parse no string included).  So the driver, which has the
/// one instance, installs it here once ([`install_string_expr_parser`]) and
/// the type checker asks for it by this name.  `None` when no driver did (a
/// unit test), `Some(None)` for a string that does not parse.
pub fn parse_string_expr_where(s: &str) -> Option<Option<ExprWhere>> {
    STRING_EXPR_PARSER.get().map(|f| f(s))
}

/// See [`parse_string_expr_where`].  The first installation stands.
pub fn install_string_expr_parser(f: fn(&str) -> Option<ExprWhere>) {
    let _ = STRING_EXPR_PARSER.set(f);
}

static STRING_EXPR_PARSER: std::sync::OnceLock<fn(&str) -> Option<ExprWhere>> =
    std::sync::OnceLock::new();

/// `funclauseParser`.
pub fn funclause_parser<S: TokenSource>(src: S) -> ParseResult<List1<Declaration>> {
    Parser::new(src).funclause_parser()
}

/// `holeContentParser`.
pub fn hole_content_parser<S: TokenSource>(src: S) -> ParseResult<HoleContent> {
    Parser::new(src).hole_content_parser()
}

/// `tokensParser`.
pub fn tokens_parser<S: TokenSource>(src: S) -> ParseResult<Vec<Token>> {
    Parser::new(src).tokens_parser()
}

/// `tokensParser`, with the warnings `runPM` would raise.
pub fn tokens_parser_with_warnings<S: TokenSource>(
    src: S,
) -> (ParseResult<Vec<Token>>, Vec<ParseWarning>) {
    let mut p = Parser::new(src);
    let r = p.tokens_parser();
    let ws = p.src.take_warnings();
    (r, ws)
}

/// `exprWhereParser`, with the warnings `runPM` would raise.
pub fn expr_where_parser_with_warnings<S: TokenSource>(
    src: S,
) -> (ParseResult<ExprWhere>, Vec<ParseWarning>) {
    let mut p = Parser::new(src);
    let r = p.expr_where_parser();
    let ws = p.src.take_warnings();
    (r, ws)
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::lexer::Lexer;

    /// A parser over a *file*: `Lexer::for_source` opens the top-level layout
    /// block, so the first token is the `vopen` that `File ::= vopen TopLevel
    /// maybe_vclose` consumes.  This is `parseFileFromString`'s
    /// `layoutLexState` and is what [`Parser::module_parser`] needs.
    fn p(src: &str) -> Parser<Lexer<'_>> {
        Parser::new(Lexer::for_source(src))
    }

    /// A parser over a *string*, with no top-level layout block:
    /// `Agda.Syntax.Parser.parse`'s `normalLexState`.  This is what upstream
    /// runs `exprParser` and the other non-file entry points with; they have
    /// no `vopen` to consume.
    fn pe(src: &str) -> Parser<Lexer<'_>> {
        Parser::new(Lexer::for_expression(src))
    }

    fn parse_module(src: &str) -> Module {
        p(src).module_parser().expect("parse should succeed")
    }

    fn parse_expr(src: &str) -> Expr {
        pe(src).expr_parser().expect("parse should succeed")
    }

    /// The declarations of the single top-level module.
    fn top_decls(m: &Module) -> &[Declaration] {
        match &m.decls[..] {
            [Declaration::Module(_, m)] => &m.decls,
            ds => ds,
        }
    }

    /* --- the module header ------------------------------------------------ */

    #[test]
    fn module_header_names_the_module() {
        let m = parse_module("module Foo.Bar where\n\npostulate A : Set\n");
        assert_eq!(m.name.to_string(), "Foo.Bar");
        assert!(m.pragmas.is_empty());
        assert!(matches!(top_decls(&m), [Declaration::Postulate(..)]));
    }

    #[test]
    fn a_missing_module_header_inserts_an_anonymous_module() {
        // Issue #2229: everything except OPTIONS pragmas goes into an
        // anonymous module.
        let m = parse_module("postulate A : Set\n");
        assert!(m.name.is_underscore());
        assert!(matches!(&m.decls[..], [Declaration::Module(..)]));
    }

    #[test]
    fn leading_options_pragmas_are_split_off() {
        let m = parse_module("{-# OPTIONS --safe #-}\nmodule M where\n");
        assert_eq!(m.pragmas.len(), 1);
        assert!(matches!(m.pragmas[0], Pragma::OptionsPragma(..)));
        assert_eq!(m.name.to_string(), "M");
    }

    #[test]
    fn unindented_declarations_move_into_the_top_level_module() {
        // The declarations of the top-level module may be unindented; the
        // parser sees an empty module followed by declarations and rectifies.
        let m = parse_module("module M where\npostulate A : Set\n");
        assert!(matches!(top_decls(&m), [Declaration::Postulate(..)]));
    }

    /* --- application stays unresolved ------------------------------------- */

    #[test]
    fn application_is_a_flat_raw_app() {
        // Operator precedence is not resolved here: `a + b * c` is six atoms
        // in one `RawApp`, for the mixfix parser to sort out later.
        let e = parse_expr("a + b * c");
        match e {
            Expr::RawApp(_, es) => assert_eq!(es.len(), 5),
            e => panic!("expected RawApp, got {e:?}"),
        }
    }

    #[test]
    fn no_op_app_is_ever_built() {
        let e = parse_expr("f x (g y)");
        assert!(!matches!(e, Expr::OpApp(..)));
    }

    /* --- data and record -------------------------------------------------- */

    #[test]
    fn data_declaration_with_constructors() {
        let m = parse_module(
            "module M where\ndata Nat : Set where\n  zero : Nat\n  suc  : Nat -> Nat\n",
        );
        match top_decls(&m) {
            [Declaration::Data(_, d)] => {
                let (x, tel, cs) = (&d.name, &d.params, &d.constructors);
                assert_eq!(x.to_string(), "Nat");
                assert!(tel.is_empty());
                assert_eq!(cs.len(), 2);
            }
            ds => panic!("expected one Data, got {ds:?}"),
        }
    }

    #[test]
    fn lone_data_signature_and_definition() {
        let m = parse_module("module M where\nmutual\n  data D : Set\n  data D where\n    c : D\n");
        match top_decls(&m) {
            [Declaration::Mutual(_, ds)] => {
                assert!(matches!(ds[0], Declaration::DataSig(..)));
                assert!(matches!(ds[1], Declaration::DataDef(..)));
            }
            ds => panic!("expected a mutual block, got {ds:?}"),
        }
    }

    #[test]
    fn lone_constructor_block() {
        let m = parse_module("module M where\ndata _ where\n  c : D\n");
        assert!(matches!(top_decls(&m), [Declaration::LoneConstructor(..)]));
    }

    #[test]
    fn record_with_all_directives() {
        let m = parse_module(
            "module M where\n\
             record R : Set where\n\
             \x20 inductive\n\
             \x20 no-eta-equality\n\
             \x20 pattern\n\
             \x20 constructor mk\n\
             \x20 field\n\
             \x20   fst : Set\n",
        );
        match top_decls(&m) {
            [Declaration::Record(_, rd)] => {
                let (x, dirs, ds) = (&rd.name, &rd.directives, &rd.decls);
                assert_eq!(x.to_string(), "R");
                assert_eq!(dirs.len(), 4);
                assert!(matches!(dirs[0], RecordDirective::Induction(_)));
                assert!(matches!(dirs[1], RecordDirective::Eta(_)));
                assert!(matches!(dirs[2], RecordDirective::PatternOrCopattern(_)));
                assert!(matches!(dirs[3], RecordDirective::Constructor(..)));
                assert!(matches!(&ds[..], [Declaration::Field(..)]));
            }
            ds => panic!("expected a record, got {ds:?}"),
        }
    }

    #[test]
    fn instance_constructor_is_a_record_directive_not_a_block() {
        let m = parse_module("module M where\nrecord R : Set where\n  instance constructor mk\n");
        match top_decls(&m) {
            [Declaration::Record(_, rd)] => match &rd.directives[0] {
                RecordDirective::Constructor(_, IsInstance::InstanceDef(_)) => {}
                d => panic!("expected an instance constructor, got {d:?}"),
            },
            ds => panic!("expected a record, got {ds:?}"),
        }
    }

    #[test]
    fn a_lone_pattern_directive_is_not_a_pattern_synonym() {
        let m = parse_module("module M where\nrecord R : Set where\n  pattern\n");
        match top_decls(&m) {
            [Declaration::Record(_, rd)] => {
                let dirs = &rd.directives;
                assert!(matches!(dirs[0], RecordDirective::PatternOrCopattern(_)));
            }
            ds => panic!("expected a record, got {ds:?}"),
        }
    }

    #[test]
    fn a_record_update_may_update_a_parenthesised_expression() {
        // `Succeed/RecordUpdateSyntax.agda`.  `RecordUpdate : 'record'
        // Expr3NoCurly '{' FieldAssignments '}'`, and `Expr3NoCurly_P` reaches
        // `ExprOrAttr : … | '(' Expr4 ')'`, so the updated expression need not
        // be a bare name.
        let e = parse_expr("record (f x) { p = a }");
        match e {
            Expr::RecUpdate(_, u) => {
                assert!(matches!(u.expr, Expr::Paren(..)), "got {:?}", u.expr);
                assert_eq!(u.fields.len(), 1);
            }
            e => panic!("expected a record update, got {e:?}"),
        }
    }

    #[test]
    fn a_record_pattern_may_be_the_left_hand_side_of_a_declaration() {
        // `Succeed/Issue3200.agda`, `Succeed/RecordWhere.agda`.  A `record`
        // at declaration position is a `Record`/`RecordSig` only if what
        // follows can start the `Expr3NoCurly` of `Record : 'record'
        // Expr3NoCurly TypedUntypedBindings …`.  Neither `{` (that is
        // `Expr3Curly`) nor `where` can, so both of those instead begin the
        // `Expr3NoCurly_P` record expressions, i.e. a `FunClause` left-hand
        // side.
        let m = parse_module("module M where\nrecord { fld = bla } = r\n");
        match top_decls(&m) {
            [Declaration::FunClause(fc)] => {
                assert!(
                    matches!(&fc.lhs.original_pattern, Pattern::RecP(..)),
                    "got {:?}",
                    fc.lhs.original_pattern
                );
            }
            ds => panic!("expected a function clause, got {ds:?}"),
        }
    }

    #[test]
    fn record_followed_by_a_name_is_still_a_record_declaration() {
        // The other side of the same decision: anything that can start an
        // `Expr3NoCurly` keeps `record` a declaration.
        let m = parse_module("module M where\nrecord R : Set where\n  field f : Set\n");
        assert!(matches!(top_decls(&m), [Declaration::Record(..)]));
    }

    /* --- where blocks ----------------------------------------------------- */

    #[test]
    fn where_blocks_nest() {
        let m = parse_module(
            "module M where\n\
             f : Set\n\
             f = g\n\
             \x20 where\n\
             \x20 g : Set\n\
             \x20 g = h\n\
             \x20   where\n\
             \x20   h : Set\n\
             \x20   h = i\n\
             \x20     where\n\
             \x20     i : Set\n\
             \x20     i = Set\n",
        );
        fn depth(w: &WhereClause) -> usize {
            fn inner(ds: &[Declaration]) -> usize {
                1 + ds
                    .iter()
                    .filter_map(|d| match d {
                        Declaration::FunClause(fc) => Some(depth(&fc.where_clause)),
                        _ => None,
                    })
                    .max()
                    .unwrap_or(0)
            }
            match w {
                WhereClause::NoWhere => 0,
                WhereClause::AnyWhere(_, ds) => inner(ds),
                WhereClause::SomeWhere(_, sw) => inner(&sw.decls),
            }
        }
        let outer = top_decls(&m)
            .iter()
            .find_map(|d| match d {
                Declaration::FunClause(fc) => Some(&fc.where_clause),
                _ => None,
            })
            .expect("a function clause");
        assert_eq!(depth(outer), 3);
    }

    #[test]
    fn named_where_module() {
        let m = parse_module("module M where\nf : Set\nf = A\n  module N where\n  A : Set\n");
        let w = top_decls(&m)
            .iter()
            .find_map(|d| match d {
                Declaration::FunClause(fc) => Some(&fc.where_clause),
                _ => None,
            })
            .expect("a function clause");
        match w {
            WhereClause::SomeWhere(_, sw) if sw.access == Access::PublicAccess => {
                let x = &sw.name;
                assert_eq!(x.to_string(), "N")
            }
            w => panic!("expected a named where, got {w:?}"),
        }
    }

    /* --- let and lambdas -------------------------------------------------- */

    #[test]
    fn let_in_closes_its_layout_block_on_the_in() {
        // The lexer cannot know that the block ends before `in`; the parser
        // pops it (`close ::= vclose | error {% popBlock }`).
        let e = parse_expr("let x = a in x");
        match e {
            Expr::Let(_, l) if l.body.is_some() => assert_eq!(l.decls.len(), 1),
            e => panic!("expected a let with a body, got {e:?}"),
        }
    }

    #[test]
    fn let_without_a_body_is_do_notation_let() {
        let e = parse_expr("let x = a");
        assert!(matches!(&e, Expr::Let(_, l) if l.body.is_none()));
    }

    #[test]
    fn a_parenthesised_let_may_have_a_body() {
        // `Succeed/Lambda.agda`, `Succeed/Issue427.agda`.  A parenthesis
        // reaches `Expr2` — `ExprOrAttr : '(' Expr4 ')'`, `Expr4 : Expr`,
        // `Expr : Expr1`, `Application_P : Expr2_P(recordUpdate)` — so
        // `Expr2_P : 'let' Declarations LetBody` applies inside it too.
        let e = parse_expr("(let x = a in x)");
        match e {
            Expr::Paren(_, b) => match *b {
                Expr::Let(_, l) => {
                    assert_eq!(l.decls.len(), 1);
                    assert!(l.body.is_some());
                }
                e => panic!("expected a let with a body, got {e:?}"),
            },
            e => panic!("expected a parenthesised expression, got {e:?}"),
        }
    }

    #[test]
    fn a_parenthesised_let_without_in_is_a_telescoping_let() {
        // The other half of the same shift/reduce conflict: on `)` Happy
        // shifts, committing to `TypedBinding : '(' 'let' Declarations ')'`.
        // A telescoping let is not an expression, so this must not parse as
        // one.
        assert!(pe("(let x = a)").expr_parser().is_err());
        // But it is fine where a telescope is expected.
        let e = parse_expr("(let x = a) -> B");
        assert!(matches!(e, Expr::Pi(..)), "expected a Pi, got {e:?}");
    }

    #[test]
    fn ascii_and_unicode_lambdas_agree() {
        let a = parse_expr("\\ x -> x");
        let u = parse_expr("\u{3bb} x \u{2192} x");
        assert!(matches!(a, Expr::Lam(..)));
        assert!(matches!(u, Expr::Lam(..)));
    }

    #[test]
    fn pattern_lambda_with_several_clauses() {
        let e = parse_expr("\\ { zero -> a ; (suc n) -> b }");
        match e {
            Expr::ExtendedLam(_, el) => assert_eq!(el.clauses.len(), 2),
            e => panic!("expected an extended lambda, got {e:?}"),
        }
    }

    #[test]
    fn lambda_where_is_an_extended_lambda() {
        let e = parse_expr("\\ where\n  zero -> a\n  (suc n) -> b\n");
        match e {
            Expr::ExtendedLam(_, el) => assert_eq!(el.clauses.len(), 2),
            e => panic!("expected an extended lambda, got {e:?}"),
        }
    }

    #[test]
    fn hidden_lambda_binder_is_not_an_extended_lambda() {
        // `\ {x} -> e` is a lambda over a hidden binder; `\ { x -> e }` is an
        // extended lambda.  The distinguishing token is the `->`.
        assert!(matches!(parse_expr("\\ {x} -> x"), Expr::Lam(..)));
        assert!(matches!(parse_expr("\\ { x -> x }"), Expr::ExtendedLam(..)));
    }

    #[test]
    fn typed_lambda_binder() {
        assert!(matches!(parse_expr("\\ {A : Set} -> A"), Expr::Lam(..)));
    }

    #[test]
    fn absurd_lambdas() {
        assert!(matches!(parse_expr("\\ ()"), Expr::AbsurdLam(..)));
        assert!(matches!(parse_expr("\\ {}"), Expr::AbsurdLam(..)));
        assert!(matches!(parse_expr("\\ x ()"), Expr::Lam(..)));
    }

    #[test]
    fn an_absurd_lambda_may_not_have_a_body() {
        let err = pe("\\ () -> x").expr_parser().unwrap_err();
        assert!(format!("{err}").contains("Absurd lambda cannot have a body."));
    }

    /* --- telescopes ------------------------------------------------------- */

    #[test]
    fn telescopes_with_all_four_binder_kinds() {
        // Explicit, hidden, instance and let bindings, in one pi type.
        let e = parse_expr("(x : A) {y : B} {{z : C}} (let w = d) -> R");
        match e {
            Expr::Pi(tel, _) => {
                assert_eq!(tel.len(), 4);
                assert!(matches!(tel[0].get_hiding(), Hiding::NotHidden));
                assert!(matches!(tel[1].get_hiding(), Hiding::Hidden));
                assert!(matches!(tel[2].get_hiding(), Hiding::Instance(_)));
                assert!(matches!(tel[3], TypedBinding::TLet(..)));
            }
            e => panic!("expected a Pi, got {e:?}"),
        }
    }

    #[test]
    fn irrelevant_and_shape_irrelevant_binders() {
        let e = parse_expr(".(x : A) -> B");
        match e {
            Expr::Pi(tel, _) => {
                assert!(matches!(tel[0].get_relevance(), Relevance::Irrelevant(_)))
            }
            e => panic!("expected a Pi, got {e:?}"),
        }
        let e = parse_expr("..(x : A) -> B");
        match e {
            Expr::Pi(tel, _) => assert!(matches!(
                tel[0].get_relevance(),
                Relevance::ShapeIrrelevant(_)
            )),
            e => panic!("expected a Pi, got {e:?}"),
        }
    }

    #[test]
    fn a_parenthesised_expression_is_not_a_telescope() {
        assert!(matches!(parse_expr("(A) -> B"), Expr::Fun(..)));
    }

    #[test]
    fn forall_binders_get_underscore_types() {
        let e = parse_expr("forall x {y} -> A");
        match e {
            Expr::Pi(tel, _) => {
                assert_eq!(tel.len(), 2);
                assert!(matches!(
                    &tel[0],
                    TypedBinding::TBind(_, b) if matches!(b.ty, Expr::Underscore(..))
                ));
            }
            e => panic!("expected a Pi, got {e:?}"),
        }
    }

    #[test]
    fn an_open_in_a_telescope_is_a_let_binding() {
        let e = parse_expr("(open M using (x)) -> A");
        match e {
            Expr::Pi(tel, _) => assert!(matches!(tel[0], TypedBinding::TLet(..))),
            e => panic!("expected a Pi, got {e:?}"),
        }
    }

    /* --- with and rewrite ------------------------------------------------- */

    #[test]
    fn with_clause() {
        let m = parse_module("module M where\nf x with g x\n... | y = y\n");
        let lhs = top_decls(&m)
            .iter()
            .find_map(|d| match d {
                Declaration::FunClause(fc) => Some(&fc.lhs),
                _ => None,
            })
            .expect("a function clause");
        assert_eq!(lhs.with_expr.len(), 1);
        assert!(lhs.rewrite_eqn.is_empty());
    }

    #[test]
    fn rewrite_clause() {
        let m = parse_module("module M where\nf x rewrite p x = q\n");
        let lhs = top_decls(&m)
            .iter()
            .find_map(|d| match d {
                Declaration::FunClause(fc) => Some(&fc.lhs),
                _ => None,
            })
            .expect("a function clause");
        assert_eq!(lhs.rewrite_eqn.len(), 1);
        assert!(matches!(lhs.rewrite_eqn[0], RewriteEqn::Rewrite(_)));
    }

    #[test]
    fn with_in_names_the_equation() {
        let m = parse_module("module M where\nf x with g x in eq\n... | y = y\n");
        let lhs = top_decls(&m)
            .iter()
            .find_map(|d| match d {
                Declaration::FunClause(fc) => Some(&fc.lhs),
                _ => None,
            })
            .expect("a function clause");
        assert!(lhs.with_expr[0].name.is_some());
    }

    #[test]
    fn rewrite_after_with_is_rejected() {
        let err = p("module M where\nf x with a rewrite b = c\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}")
            .contains("Cannot use rewrite / pattern-matching with after a with-abstraction."));
    }

    #[test]
    fn a_type_signature_may_not_have_a_where_clause() {
        let err = p("module M where\nf : Set\n  where\n  g : Set\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}").contains("A type signature cannot have a where clause"));
    }

    /* --- do-notation ------------------------------------------------------ */

    #[test]
    fn do_block_with_bind_then_and_let() {
        let e = parse_expr("do\n  x <- m\n  let y = x\n  f y\n");
        match e {
            Expr::DoBlock(_, db) if db.name.is_none() => {
                let stmts = &db.stmts;
                assert_eq!(stmts.len(), 3);
                assert!(matches!(stmts[0], DoStmt::DoBind(..)));
                assert!(matches!(stmts[1], DoStmt::DoLet(..)));
                assert!(matches!(stmts[2], DoStmt::DoThen(_)));
            }
            e => panic!("expected a do block, got {e:?}"),
        }
    }

    #[test]
    fn do_bind_with_where_clauses() {
        let e = parse_expr("do\n  just x <- m\n    where nothing -> n\n  f x\n");
        match e {
            Expr::DoBlock(_, db) => match &db.stmts[0] {
                DoStmt::DoBind(_, b) => assert_eq!(b.clauses.len(), 1),
                s => panic!("expected a bind, got {s:?}"),
            },
            e => panic!("expected a do block, got {e:?}"),
        }
    }

    #[test]
    fn unicode_left_arrow_binds_too() {
        let e = parse_expr("do\n  x \u{2190} m\n  f x\n");
        match e {
            Expr::DoBlock(_, db) => assert!(matches!(db.stmts[0], DoStmt::DoBind(..))),
            e => panic!("expected a do block, got {e:?}"),
        }
    }

    #[test]
    fn only_pattern_matching_do_statements_may_have_where_clauses() {
        let err = pe("do\n  m\n    where x -> y\n").expr_parser().unwrap_err();
        assert!(format!("{err}")
            .contains("Only pattern matching do-statements can have where clauses."));
    }

    /* --- mixfix and syntax ------------------------------------------------ */

    #[test]
    fn fixity_declaration() {
        let m = parse_module("module M where\ninfixl 6 _+_ _-_\n");
        match top_decls(&m) {
            [Declaration::Infix(inf)] => {
                let (f, xs) = (&inf.fixity, &inf.names);
                assert_eq!(f.assoc, Associativity::LeftAssoc);
                assert_eq!(xs.len(), 2);
            }
            ds => panic!("expected a fixity declaration, got {ds:?}"),
        }
    }

    #[test]
    fn syntax_declaration_with_a_binder_hole() {
        let m = parse_module(
            "module M where\nsyntax fmap (\\ x -> e) xs = for x \u{2208} xs return e\n",
        );
        match top_decls(&m) {
            [Declaration::Syntax(syn)] => {
                let (x, n) = (&syn.name, &syn.notation);
                assert_eq!(x.to_string(), "fmap");
                // for _ ∈ _ return _, with the first hole a binder.
                assert_eq!(n.len(), 6);
                assert!(n.iter().any(|part| part.is_binder()));
            }
            ds => panic!("expected a syntax declaration, got {ds:?}"),
        }
    }

    #[test]
    fn syntax_declarations_need_a_simple_name() {
        let err = p("module M where\nsyntax _+_ x y = x plus y\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}")
            .contains("Syntax declarations are allowed only for simple names (without holes)"));
    }

    #[test]
    fn pattern_synonym() {
        let m = parse_module("module M where\npattern one = suc zero\n");
        assert!(matches!(top_decls(&m), [Declaration::PatternSyn(..)]));
    }

    /* --- pragmas ---------------------------------------------------------- */

    /// Parse a module whose only declaration is the given pragma.
    fn pragma(src: &str) -> Pragma {
        let m = parse_module(&format!("module M where\n{src}\n"));
        match top_decls(&m) {
            [Declaration::Pragma(p)] => (**p).clone(),
            ds => panic!("expected one pragma, got {ds:?}"),
        }
    }

    #[test]
    fn every_pragma_form_parses() {
        assert!(matches!(
            pragma("{-# BUILTIN NATURAL Nat #-}"),
            Pragma::BuiltinPragma(..)
        ));
        // The keyword REWRITE is accepted as a built-in name too.
        assert!(matches!(
            pragma("{-# BUILTIN REWRITE _\u{2261}_ #-}"),
            Pragma::BuiltinPragma(..)
        ));
        assert!(matches!(
            pragma("{-# REWRITE p q #-}"),
            Pragma::RewritePragma(..)
        ));
        assert!(matches!(
            pragma("{-# COMPILE GHC f = id #-}"),
            Pragma::CompilePragma(..)
        ));
        assert!(matches!(
            pragma("{-# FOREIGN GHC import Data.List #-}"),
            Pragma::ForeignPragma(..)
        ));
        assert!(matches!(
            pragma("{-# STATIC f #-}"),
            Pragma::StaticPragma(..)
        ));
        assert!(matches!(
            pragma("{-# INJECTIVE f #-}"),
            Pragma::InjectivePragma(..)
        ));
        assert!(matches!(
            pragma("{-# INJECTIVE_FOR_INFERENCE f #-}"),
            Pragma::InjectiveForInferencePragma(..)
        ));
        assert!(matches!(
            pragma("{-# INLINE f #-}"),
            Pragma::InlinePragma(_, true, _)
        ));
        assert!(matches!(
            pragma("{-# NOINLINE f #-}"),
            Pragma::InlinePragma(_, false, _)
        ));
        assert!(matches!(
            pragma("{-# NOT_PROJECTION_LIKE f #-}"),
            Pragma::NotProjectionLikePragma(..)
        ));
        assert!(matches!(
            pragma("{-# IMPOSSIBLE oh no #-}"),
            Pragma::ImpossiblePragma(..)
        ));
        assert!(matches!(
            pragma("{-# TERMINATING #-}"),
            Pragma::TerminationCheckPragma(_, tc) if *tc == TerminationCheck::Terminating
        ));
        assert!(matches!(
            pragma("{-# NON_TERMINATING #-}"),
            Pragma::TerminationCheckPragma(_, tc) if *tc == TerminationCheck::NonTerminating
        ));
        assert!(matches!(
            pragma("{-# NO_TERMINATION_CHECK #-}"),
            Pragma::TerminationCheckPragma(_, tc) if *tc == TerminationCheck::NoTerminationCheck
        ));
        assert!(matches!(
            pragma("{-# MEASURE m #-}"),
            Pragma::TerminationCheckPragma(_, tc)
                if matches!(*tc, TerminationCheck::TerminationMeasure(..))
        ));
        assert!(matches!(
            pragma("{-# NON_COVERING #-}"),
            Pragma::NoCoverageCheckPragma(_)
        ));
        assert!(matches!(
            pragma("{-# CATCHALL #-}"),
            Pragma::CatchallPragma(_)
        ));
        assert!(matches!(
            pragma("{-# NO_POSITIVITY_CHECK #-}"),
            Pragma::NoPositivityCheckPragma(_)
        ));
        assert!(matches!(
            pragma("{-# NO_UNIVERSE_CHECK #-}"),
            Pragma::NoUniverseCheckPragma(_)
        ));
        assert!(matches!(pragma("{-# ETA R #-}"), Pragma::EtaPragma(..)));
        assert!(matches!(
            pragma("{-# POLARITY f ++ - * _ #-}"),
            Pragma::PolarityPragma(..)
        ));
        assert!(matches!(
            pragma("{-# WARNING_ON_USAGE f \"don't\" #-}"),
            Pragma::WarningOnUsage(..)
        ));
        assert!(matches!(
            pragma("{-# WARNING_ON_IMPORT \"don't\" #-}"),
            Pragma::WarningOnImport(..)
        ));
        assert!(matches!(
            pragma("{-# DISPLAY f x = g x #-}"),
            Pragma::DisplayPragma(..)
        ));
        for (src, mode) in [
            ("{-# OVERLAPPABLE i #-}", OverlapMode::Overlappable),
            ("{-# OVERLAPPING i #-}", OverlapMode::Overlapping),
            ("{-# OVERLAPS i #-}", OverlapMode::Overlaps),
            ("{-# INCOHERENT i #-}", OverlapMode::Incoherent),
        ] {
            match pragma(src) {
                Pragma::OverlapPragma(_, qs, m) => {
                    assert_eq!(qs.len(), 1);
                    assert_eq!(m, mode);
                }
                p => panic!("expected an overlap pragma, got {p:?}"),
            }
        }
    }

    #[test]
    fn options_pragma_keeps_its_words() {
        let m = parse_module("{-# OPTIONS --safe --cubical #-}\nmodule M where\n");
        match &m.pragmas[0] {
            Pragma::OptionsPragma(_, ws) => assert_eq!(&ws[..], &["--safe", "--cubical"]),
            p => panic!("expected an OPTIONS pragma, got {p:?}"),
        }
    }

    #[test]
    fn foreign_pragma_recovers_its_layout() {
        match pragma("{-# FOREIGN GHC\n  data X = X\n  #-}") {
            Pragma::ForeignPragma(_, fp) => assert!(fp.code.contains("data X = X")),
            p => panic!("expected a FOREIGN pragma, got {p:?}"),
        }
    }

    /* --- imports and modules ---------------------------------------------- */

    #[test]
    fn import_directives_accumulate() {
        let m =
            parse_module("module M where\nopen import N using (a; b) renaming (c to d) public\n");
        match top_decls(&m) {
            [Declaration::Import(imp)] if matches!(imp.open, OpenShortHand::DoOpen(_)) => {
                let dir = &imp.directive;
                match &dir.using {
                    Using::Using(ns) => assert_eq!(ns.len(), 2),
                    u => panic!("expected a using directive, got {u:?}"),
                }
                assert_eq!(dir.renaming.len(), 1);
                assert!(dir.public_open.is_some());
            }
            ds => panic!("expected an import, got {ds:?}"),
        }
    }

    #[test]
    fn renaming_to_a_fixity() {
        let m = parse_module("module M where\nopen N renaming (a to infixl 5 b)\n");
        let d = &top_decls(&m)[0];
        let dir = match d {
            Declaration::Open(_, o) => &o.directive,
            d => panic!("expected an open, got {d:?}"),
        };
        assert!(dir.renaming[0].fixity.is_some());
    }

    #[test]
    fn open_with_arguments_becomes_a_private_module_macro() {
        let m = parse_module("module M where\nopen N a b\n");
        match top_decls(&m) {
            [Declaration::Private(_, Origin::Inserted, ds)] => {
                assert!(matches!(ds[0], Declaration::ModuleMacro(..)))
            }
            ds => panic!("expected an inserted private block, got {ds:?}"),
        }
    }

    #[test]
    fn module_macro() {
        let m = parse_module("module M where\nmodule N = P Q\n");
        assert!(matches!(top_decls(&m), [Declaration::ModuleMacro(..)]));
    }

    #[test]
    fn record_module_instance() {
        let m = parse_module("module M where\nmodule N = P {{...}}\n");
        match top_decls(&m) {
            [Declaration::ModuleMacro(_, mm)] => {
                let ma = &mm.application;
                assert!(matches!(ma, ModuleApplication::RecordModuleInstance(..)))
            }
            ds => panic!("expected a module macro, got {ds:?}"),
        }
    }

    #[test]
    fn a_qualified_module_macro_name_is_rejected() {
        let err = p("module M where\nmodule N.O = P\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}").contains("Qualified name not allowed here"));
    }

    /* --- assorted error messages ------------------------------------------ */

    #[test]
    fn a_name_may_not_contain_two_underscores() {
        let err = p("module M where\npostulate a__b : Set\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}").contains("a name cannot contain two consecutive underscores"));
    }

    #[test]
    fn an_invalid_left_hand_side_says_so() {
        // Checked against `agda` 2.9.0, which reports
        // `Not a valid pattern: f (\u{3bb} x \u{2192} x)` at the start of the
        // left-hand side.
        let err = p("module M where\nf (\\ x -> x) = 2\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}").contains("Not a valid pattern"));
    }

    #[test]
    fn with_in_a_type_signature_is_illegal() {
        let err = p("module M where\nf x with a : Set\n")
            .module_parser()
            .unwrap_err();
        assert!(format!("{err}").contains("Illegal: with in type signature"));
    }
}

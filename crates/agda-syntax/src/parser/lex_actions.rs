//! Mirrors `Agda.Syntax.Parser.LexActions`.
//!
//! The building blocks from which the lexer is constructed: the actions that
//! turn a matched lexeme into a [`Token`], the number readers, and the
//! predicates that upstream guard Alex rules.
//!
//! # Deviation from the Haskell original
//!
//! * `LexAction r`, a `newtype` over
//!   `PreviousInput -> CurrentInput -> TokenLength -> Parser r` with hand-written
//!   `Functor`/`Applicative`/`Monad`/`MonadState` instances, is gone.  An action
//!   here is a `&mut self` method on [`ParseState`] taking the token's byte
//!   length; the "previous input" is the state's own cursor and the "current
//!   input" is derived from it.  The combinators built on top of `LexAction`
//!   (`andThen`, `begin`, `end`, `beginWith`, `endWith`, `skip`, `revisit`)
//!   were only ever a way to sequence two state updates, and are inlined at
//!   their call sites in [`crate::parser::lexer`], where the control flow they
//!   encode — "push this start code and re-scan", "pop and carry on" — is
//!   visible instead of hidden behind a combinator.
//!
//! * `LexPredicate` and its `.&&.`/`.||.`/`not'` algebra likewise vanish; the
//!   hand-written scanner tests the same conditions directly.  [`followed_by`],
//!   [`at_eof`] and `ParseState::in_state` are kept because they document the
//!   guards in `Lexer.x`.
//!
//! * `stringToken`, upstream a `LexAction` that drives
//!   `Agda.Syntax.Parser.StringLiterals` through the `LookAhead` monad, becomes
//!   [`ParseState::string_token`], which hands the rest of the buffer to
//!   [`crate::parser::string_literals`] and is told how many bytes were
//!   consumed.  The escape-decoding algorithm is unchanged; only the plumbing
//!   is.
//!
//! * `isSub`/`readSubscript` are not ported: they are dead code upstream (the
//!   subscript digits U+2080–U+2089 are simply ordinary identifier characters,
//!   see [`crate::parser::lexer::is_id_char`]).

use crate::literal::{Literal, RLiteral};
use crate::parser::string_literals::{self, LitLexError};
use num_bigint::BigInt;
use crate::parser::lexer::Step;
use crate::parser::monad::{ParseError, ParseState};
use crate::parser::tokens::{
    IntervalWithFile, Keyword, QualifiableToken, QualifiedToken, Symbol, Token,
};
use crate::position::{HasRange, Interval, Position};
use agda_utils::{intern, Symbol as InternedStr};

/* -------------------------------------------------------------------------- */
/* Post-processing                                                            */
/* -------------------------------------------------------------------------- */

/// `postToken`: rewrite the unicode identifiers that stand for symbols.
///
/// These are lexed as ordinary identifiers — they are alphabetic or printable
/// non-ASCII, hence identifier characters — and turned into their symbol
/// counterparts here, so that the identifier rule does not need a special case
/// for each of them.
pub fn post_token(t: Token) -> Token {
    let Token::TokId(r, s) = &t else { return t };
    let sym = match s.as_str() {
        "\u{3bb}" => Symbol::SymLambda,             // λ
        "\u{2026}" => Symbol::SymEllipsis,          // …
        "\u{2192}" => Symbol::SymArrow,             // →
        "\u{2983}" => Symbol::SymDoubleOpenBrace(true), // ⦃
        "\u{2984}" => Symbol::SymDoubleCloseBrace(true), // ⦄
        "\u{2987}" => Symbol::SymOpenIdiomBracket(true), // ⦇
        "\u{2988}" => Symbol::SymCloseIdiomBracket(true), // ⦈
        "\u{2987}\u{2988}" => Symbol::SymEmptyIdiomBracket, // ⦇⦈
        "\u{2200}" => return Token::TokKeyword(Keyword::KwForall, *r), // ∀
        _ => return t,
    };
    Token::TokSymbol(sym, *r)
}

/* -------------------------------------------------------------------------- */
/* Numbers                                                                    */
/* -------------------------------------------------------------------------- */

/// `number`: read a `@prettynumber`, i.e. a decimal, `0x`- or `0b`-prefixed
/// numeral whose digit groups may be separated by underscores.
///
/// The lexer has already checked that the digits are in range, so e.g. `E`
/// cannot appear in a binary numeral.
/// Like Haskell's `Integer`, the result is arbitrary-precision: Agda literals
/// are not bounded by any machine word.
pub fn number(s: &str) -> BigInt {
    let (radix, digits) = match s.as_bytes() {
        [b'0', b'x', rest @ ..] => (16u32, rest),
        [b'0', b'b', rest @ ..] => (2, rest),
        rest => (10, rest),
    };
    let mut n = BigInt::from(0u32);
    for &c in digits {
        if c == b'_' {
            continue;
        }
        let d = (c as char).to_digit(radix).unwrap_or(0);
        n = n * radix + d;
    }
    n
}

/// `integer`: a [`number`] with an optional leading minus sign.
pub fn integer(s: &str) -> BigInt {
    match s.strip_prefix('-') {
        Some(rest) => -number(rest),
        None => number(s),
    }
}

/* -------------------------------------------------------------------------- */
/* Predicates                                                                 */
/* -------------------------------------------------------------------------- */

/// `followedBy`: is `c` the next character of the input?
pub fn followed_by(rest: &str, c: char) -> bool {
    rest.starts_with(c)
}

/// `eof`: are we at the end of the file?
pub fn at_eof(rest: &str) -> bool {
    rest.is_empty()
}

/* -------------------------------------------------------------------------- */
/* Actions                                                                    */
/* -------------------------------------------------------------------------- */

impl<'a> ParseState<'a> {
    /// `token`: the most general way of parsing a token.
    ///
    /// Consumes `len` bytes, records them as the previous token, and sets the
    /// last position to where the token started, so that
    /// [`ParseState::parse_interval`] spans it.  Returns the lexeme.
    pub fn take_token(&mut self, len: usize) -> &'a str {
        let start = self.lex_input();
        let s = &self.input[start.offset..start.offset + len];
        let end = self.advanced(start, len);
        self.set_lex_input(end);
        self.set_prev_token(s);
        self.set_last_pos(start.pos);
        s
    }

    /// `withInterval`: consume `len` bytes and hand the lexeme and its interval
    /// to `f`.
    pub fn with_interval<T>(&mut self, len: usize, f: impl FnOnce(IntervalWithFile, &'a str) -> T) -> T {
        let s = self.take_token(len);
        let i = self.parse_interval();
        f(i, s)
    }

    /// `withInterval_`: consume `len` bytes and return a token built from the
    /// interval alone.
    pub fn with_interval_<T>(&mut self, len: usize, f: impl FnOnce(IntervalWithFile) -> T) -> T {
        self.take_token(len);
        let i = self.parse_interval();
        f(i)
    }

    /// `symbol`: parse a [`Symbol`] token.
    pub fn symbol_token(&mut self, s: Symbol, len: usize) -> Token {
        self.with_interval_(len, |i| Token::TokSymbol(s, i))
    }

    /// `keyword`: parse a [`Keyword`] token, entering the `layout` start code
    /// for the unconditional layout keywords.
    pub fn keyword_token(&mut self, k: Keyword, len: usize) -> Token {
        if k.is_layout_keyword() {
            // `withLayout k cont`: the state change happens *before* the token
            // is built, as `andThen` prescribes.
            self.enter_layout(k);
        }
        self.with_interval_(len, |i| Token::TokKeyword(k, i))
    }

    /// `literal'`: parse a literal from the lexeme.
    pub fn literal_token(&mut self, len: usize, f: impl FnOnce(&str) -> Literal) -> Token {
        let s = self.take_token(len);
        let i = self.parse_interval();
        Token::TokLiteral(RLiteral::new(i.range(), f(s)))
    }

    /// `stringToken`: the shared action behind `litString` and `litChar`.
    ///
    /// Assumes the opening delimiter is the next character.  Sets the last
    /// position to the delimiter — `setLastPos (backupPos $ lexPos inp')`, so
    /// that a lexical error inside the literal points at the literal — hands the
    /// rest of the buffer to [`crate::parser::string_literals`], and resumes
    /// after the bytes it consumed.
    ///
    /// As upstream, `setPrevToken` is deliberately *not* called here.
    pub fn string_token(&mut self, delimiter: char) -> Result<Token, ParseError> {
        let inp = self.lex_input();
        let after = self.advanced(inp, delimiter.len_utf8());
        self.set_last_pos(after.pos.backup());
        self.set_lex_input(after);
        let body = self.rest_from(after);
        let lexed = if delimiter == '\'' {
            string_literals::lit_char(body, after.pos, self.src_file)
        } else {
            string_literals::lit_string(body, after.pos, self.src_file)
        };
        match lexed {
            Ok((lit, consumed)) => {
                let end = self.advanced(after, consumed);
                self.set_lex_input(end);
                Ok(Token::TokLiteral(lit))
            }
            Err(e) => Err(self.lit_error(e)),
        }
    }

    /// `litError`: turn a string-literal failure into a parse error.
    ///
    /// [`LitLexError`]'s `Display` already carries the
    /// "Lexical error in string or character literal: " prefix that upstream's
    /// `litError` prepends (and, like upstream, omits it for the
    /// "must contain a single character" message).
    fn lit_error(&mut self, e: LitLexError) -> ParseError {
        let msg = e.to_string();
        let p = e.range.end().or_else(|| e.range.start());
        self.parse_error_maybe_at(p, msg)
    }

    /// `returnEOF`: called at the end of the file.
    ///
    /// Note that, following Agda issue #3480, this deliberately does *not* set
    /// the last position: leaving it where the last real token was gives much
    /// more useful error locations, especially in the common case of a long
    /// commented-out tail.
    pub fn return_eof(&mut self) -> Token {
        self.set_prev_token("<EOF>");
        Token::TokEOF(self.point_interval(self.pos))
    }

    /// The `AlexError` branch of `lexToken`.
    pub fn lexical_error(&mut self) -> ParseError {
        let hint = match self.rest().chars().next() {
            Some('\t') => " (you may want to replace tabs with spaces)",
            Some(c) if !is_print(c) => " (unprintable character)",
            _ => "",
        };
        // As upstream, this is `parseError`, not `lexError`: the position of the
        // last token is more useful than the current one here.
        self.parse_error(format!("Lexical error{hint}:"))
    }

    /* ---------------------------------------------------------------- */
    /* Identifiers                                                      */
    /* ---------------------------------------------------------------- */

    /// `mkName`: compute the intervals for the dot-separated substrings of a
    /// name.
    ///
    /// Dots are included: the intervals generated for `A.B.x` correspond to
    /// `A.`, `B.` and `x`.
    fn mk_name(
        &self,
        i: IntervalWithFile,
        parts: &[&str],
    ) -> Vec<(IntervalWithFile, InternedStr)> {
        let mut out = Vec::with_capacity(parts.len());
        let mut p0: Position = i.start();
        let p1 = i.end();
        for (k, part) in parts.iter().enumerate() {
            if k + 1 == parts.len() {
                out.push((
                    IntervalWithFile::new(i.file, Interval::new(p0, p1)),
                    intern(part),
                ));
            } else {
                let p = p0.move_by_str(part).move_by('.');
                out.push((
                    IntervalWithFile::new(i.file, Interval::new(p0, p)),
                    intern(part),
                ));
                p0 = p;
            }
        }
        out
    }

    /// `qualifiedToken`: parse a potentially-qualified token.
    ///
    /// This action lexes both identifiers — which do not always have a
    /// qualifier, in which case a `TokId` is returned — *and* the "qualified
    /// keywords" `do`, `(|` and `(|)`.  It may therefore modify the layout
    /// state, since qualified `do` is a layout keyword.
    ///
    /// Examples: `Foo.Bar.f`, `Foo.do`.
    pub fn qualified_token(&mut self, len: usize) -> Result<Token, ParseError> {
        let s = self.take_token(len);
        let i = self.parse_interval();
        // `List1.wordsBy (== '.')`: dot-separated, dropping empties.
        let words: Vec<&str> = s.split('.').filter(|w| !w.is_empty()).collect();
        match words.len() {
            0 => Err(self.lex_error("lex error on ..")),
            1 => Ok(Token::TokId(i, intern(words[0]))),
            _ => {
                let mut parts = self.mk_name(i, &words);
                let (last_i, last_s) = *parts.last().expect("non-empty");
                let qual = match last_s.as_str() {
                    // For qualified `do` we have to pretend to be a layout
                    // keyword.
                    "do" => {
                        self.enter_layout(Keyword::KwDo);
                        QualifiableToken::QualDo
                    }
                    "(|)" | "\u{2987}\u{2988}" => QualifiableToken::QualEmptyIdiom,
                    "(|" => QualifiableToken::QualOpenIdiom(false),
                    "\u{2987}" => QualifiableToken::QualOpenIdiom(true),
                    _ => return Ok(Token::TokQId(parts)),
                };
                parts.pop();
                Ok(Token::TokQual(QualifiedToken {
                    token: qual,
                    qualifier: parts,
                    interval: last_i,
                }))
            }
        }
    }

    /* ---------------------------------------------------------------- */
    /* The main loop                                                    */
    /* ---------------------------------------------------------------- */

    /// `lexToken`: scan the input to find the next token.
    ///
    /// Upstream this calls `alexScanUser` and dispatches on the `AlexReturn`;
    /// here [`ParseState::step`] does the scanning directly and reports whether
    /// it produced a token or merely consumed input.  The `AlexSkip` case, and
    /// every action that upstream tail-calls `lexToken`, become another turn of
    /// this loop, so a file of nothing but comments and blank lines costs no
    /// stack.
    pub fn lex_token(&mut self) -> Result<Token, ParseError> {
        loop {
            match self.step()? {
                Step::Emit(t) => return Ok(post_token(t)),
                Step::Continue => {}
            }
        }
    }

}

/// Haskell's `isPrint`, approximated.
///
/// Rust's standard library exposes only `char::is_control` (general category
/// `Cc`), where Haskell excludes `Cc`, `Cf`, `Cs`, `Co` and `Cn`.  The
/// difference shows up only in the "unprintable character" hint of a lexical
/// error message and in whether a format or unassigned character may occur in
/// an identifier; see [`crate::parser::lexer::to_ascii`].
pub fn is_print(c: char) -> bool {
    !c.is_control()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::monad::ParseFlags;
    use crate::position::SrcFile;

    fn state(input: &str) -> ParseState<'_> {
        ParseState::new(SrcFile::NONE, ParseFlags::DEFAULT, input, vec![0])
    }

    #[test]
    fn numbers_in_every_radix() {
        let n = |i: i64| BigInt::from(i);
        assert_eq!(number("0"), n(0));
        assert_eq!(number("123"), n(123));
        assert_eq!(number("1_000_000"), n(1_000_000));
        assert_eq!(number("0x1F"), n(31));
        assert_eq!(number("0xff"), n(255));
        assert_eq!(number("0b1011"), n(11));
        assert_eq!(number("0b1_0"), n(2));
        assert_eq!(integer("-42"), n(-42));
        assert_eq!(integer("-0x10"), n(-16));
        // Arbitrary precision, exactly as Haskell's `Integer`.
        assert_eq!(
            number("340282366920938463463374607431768211457").to_string(),
            "340282366920938463463374607431768211457"
        );
    }

    #[test]
    fn post_token_rewrites_unicode_symbols() {
        let i = IntervalWithFile::from_positions(SrcFile::NONE, Position::START, Position::START);
        let id = |s: &str| Token::TokId(i, intern(s));
        assert_eq!(
            post_token(id("λ")),
            Token::TokSymbol(Symbol::SymLambda, i)
        );
        assert_eq!(post_token(id("→")), Token::TokSymbol(Symbol::SymArrow, i));
        assert_eq!(
            post_token(id("⦇⦈")),
            Token::TokSymbol(Symbol::SymEmptyIdiomBracket, i)
        );
        assert_eq!(
            post_token(id("∀")),
            Token::TokKeyword(Keyword::KwForall, i)
        );
        // Anything else is left alone.
        assert_eq!(post_token(id("foo")), id("foo"));
    }

    #[test]
    fn mk_name_includes_the_trailing_dot() {
        let s = state("A.B.x");
        let i = IntervalWithFile::from_positions(
            SrcFile::NONE,
            Position::new(1, 1, 1),
            Position::new(6, 1, 6),
        );
        let parts = s.mk_name(i, &["A", "B", "x"]);
        assert_eq!(parts.len(), 3);
        // "A." spans columns 1..3, "B." 3..5, "x" 5..6.
        assert_eq!((parts[0].0.start().col, parts[0].0.end().col), (1, 3));
        assert_eq!((parts[1].0.start().col, parts[1].0.end().col), (3, 5));
        assert_eq!((parts[2].0.start().col, parts[2].0.end().col), (5, 6));
        assert_eq!(parts[2].1.as_str(), "x");
    }

    #[test]
    fn take_token_sets_the_interval() {
        let mut s = state("abc def");
        let lexeme = s.take_token(3);
        assert_eq!(lexeme, "abc");
        let i = s.parse_interval();
        assert_eq!(i.start().col, 1);
        assert_eq!(i.end().col, 4);
        assert_eq!(s.prev_token, "abc");
        assert_eq!(s.rest(), " def");
    }
}

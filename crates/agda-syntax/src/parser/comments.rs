//! Mirrors `Agda.Syntax.Parser.Comments`.
//!
//! The lex actions for nested comments and holes.  As is well known, nesting
//! cannot be done by regular expressions (which, incidentally, is probably the
//! reason why C comments do not nest), so both are scanned by hand with a
//! [`LookAhead`], simply counting up for *open* delimiters and down for *close*
//! delimiters.
//!
//! # Deviation from the Haskell original
//!
//! * The `LexAction` wrapper is gone; these are `&mut self` methods on
//!   [`ParseState`] taking the input before and after the opening delimiter,
//!   which is exactly the `\ inp inp' _ ->` that upstream's actions receive.
//!
//! * `nestedComment` returns `Option<Token>`: `None` stands for the upstream
//!   `else lexToken` branch, i.e. "no token here, keep scanning".  The caller
//!   ([`crate::parser::lexer`]) loops rather than recursing, so a file made of
//!   a million comments does not build a million stack frames.
//!
//! * `skipBlock`'s recursion on the nesting depth becomes a `while` loop over a
//!   counter, for the same reason.

use crate::parser::look_ahead::{LookAhead, LookAheadError};
use crate::parser::monad::{LexInput, ParseError, ParseFlags, ParseState};
use crate::parser::tokens::{IntervalWithFile, Symbol, Token};
use crate::position::Interval;

/// `keepComments`: should comment tokens be output?
///
/// Upstream this is a `LexPredicate`; here the flags are all it ever looked at.
pub fn keep_comments(flags: ParseFlags) -> bool {
    flags.keep_comments
}

/// Skip a block of text enclosed by the given open and close strings.
///
/// Assumes the first open string has been consumed.  Open/close pairs may be
/// nested.  On success the parser's input is synchronised to just after the
/// final close string.
pub fn skip_block(la: &mut LookAhead<'_, '_>, open: &str, close: &str) -> Result<(), ParseError> {
    let mut n: u32 = 1;
    while n > 0 {
        match la.match_alts(&[open, close])? {
            Some(0) => n += 1,
            Some(1) => n -= 1,
            // No delimiter here; `match` has already stepped over one
            // character for us.
            _ => {}
        }
    }
    la.sync();
    Ok(())
}

impl<'a> ParseState<'a> {
    /// `keepCommentsM`.
    pub fn keep_comments_m(&self) -> bool {
        keep_comments(self.flags)
    }

    /// `nestedComment`: manually lex a block comment.
    ///
    /// Assumes an *open comment* has been lexed: `inp` is the input at the `{`
    /// and `after_open` the input just past `{-`.  Returns the comment token
    /// when [`ParseFlags::keep_comments`] is set, and otherwise `None`, meaning
    /// the comment is discarded and a real token should be scanned next.
    pub fn nested_comment(
        &mut self,
        inp: LexInput,
        after_open: LexInput,
    ) -> Result<Option<Token>, ParseError> {
        self.set_lex_input(after_open);
        let mut la = LookAhead::new(self, LookAheadError::At(inp.pos, "Unterminated '{-'"));
        skip_block(&mut la, "{-", "-}")?;
        if !self.keep_comments_m() {
            return Ok(None);
        }
        let end = self.lex_input();
        let i = IntervalWithFile::new(self.src_file, Interval::new(inp.pos, end.pos));
        let s = self.input[inp.offset..end.offset].to_owned();
        Ok(Some(Token::TokComment(i, s)))
    }

    /// `hole`: lex a hole (`{! ... !}`).  Holes can be nested.
    ///
    /// Returns `TokSymbol SymQuestionMark`.
    pub fn hole(&mut self, inp: LexInput, after_open: LexInput) -> Result<Token, ParseError> {
        self.set_lex_input(after_open);
        let mut la = LookAhead::new(self, LookAheadError::At(inp.pos, "Unterminated '{!'"));
        skip_block(&mut la, "{!", "!}")?;
        let i = IntervalWithFile::new(self.src_file, Interval::new(inp.pos, self.pos));
        Ok(Token::TokSymbol(Symbol::SymQuestionMark, i))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::position::SrcFile;

    fn state(input: &str) -> ParseState<'_> {
        ParseState::new(SrcFile::NONE, ParseFlags::DEFAULT, input, vec![0])
    }

    /// Position the state just past a two-character opening delimiter and run
    /// `skip_block`, returning what is left of the input.
    fn skip(input: &str, open: &str, close: &str) -> Result<String, ParseError> {
        let mut s = state(input);
        let inp = s.lex_input();
        let after = s.advanced(inp, open.len());
        s.set_lex_input(after);
        let mut la = LookAhead::new(&mut s, LookAheadError::At(inp.pos, "Unterminated"));
        skip_block(&mut la, open, close)?;
        Ok(s.rest().to_owned())
    }

    #[test]
    fn a_flat_comment_is_skipped() {
        assert_eq!(skip("{- hi -}rest", "{-", "-}").unwrap(), "rest");
    }

    #[test]
    fn comments_nest() {
        assert_eq!(
            skip("{- a {- b -} c -}rest", "{-", "-}").unwrap(),
            "rest"
        );
        assert_eq!(
            skip("{-{-{- x -}-}-}rest", "{-", "-}").unwrap(),
            "rest"
        );
    }

    #[test]
    fn an_unterminated_comment_is_an_error() {
        let e = skip("{- a {- b -}", "{-", "-}").unwrap_err();
        assert!(format!("{e}").contains("Unterminated"), "{e}");
    }

    #[test]
    fn holes_nest_too() {
        assert_eq!(skip("{! a {! b !} !}rest", "{!", "!}").unwrap(), "rest");
    }

    #[test]
    fn nested_comment_token_carries_the_whole_comment() {
        let mut s = ParseState::new(
            SrcFile::NONE,
            ParseFlags {
                keep_comments: true,
            },
            "{- a {- b -} -}x",
            vec![0],
        );
        let inp = s.lex_input();
        let after = s.advanced(inp, 2);
        let t = s.nested_comment(inp, after).unwrap().unwrap();
        match t {
            Token::TokComment(_, text) => assert_eq!(text, "{- a {- b -} -}"),
            other => panic!("{other:?}"),
        }
        assert_eq!(s.rest(), "x");
    }

    #[test]
    fn a_discarded_comment_still_consumes_the_input() {
        let mut s = state("{- a -}x");
        let inp = s.lex_input();
        let after = s.advanced(inp, 2);
        assert!(s.nested_comment(inp, after).unwrap().is_none());
        assert_eq!(s.rest(), "x");
    }
}

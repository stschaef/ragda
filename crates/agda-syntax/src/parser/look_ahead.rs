//! Mirrors `Agda.Syntax.Parser.LookAhead`.
//!
//! When lexing by hand — nested comments, holes, string literals — we need to
//! look ahead.  A [`LookAhead`] keeps a second cursor into the input, and
//! provides the means to synchronise it with the real cursor in the
//! [`ParseState`] ([`LookAhead::sync`]) or to throw it away
//! ([`LookAhead::rollback`]).
//!
//! # Deviation from the Haskell original
//!
//! * Upstream this is `ReaderT ErrorFunction (StateT AlexInput Parser)`.  Here
//!   it is a struct borrowing the [`ParseState`] mutably and carrying a `Copy`
//!   [`LexInput`] cursor.  Look-ahead therefore costs nothing at all: no
//!   allocation, no list traversal, just a `usize` and a [`Position`] moving
//!   forward, with the buffer untouched.
//!
//! * `ErrorFunction`, a rank-2 `forall a. String -> LookAhead a`, becomes the
//!   two-variant [`LookAheadError`].  Upstream only ever instantiates it two
//!   ways — `Comments` reports a fixed message at the position where the block
//!   started, `StringLiterals` syncs and then prefixes the message — so an enum
//!   is both exhaustive and cheaper than a closure.  Errors are values here
//!   rather than a control effect, so every operation that can fail returns
//!   `Result`.
//!
//! * `match`/`match'` return the *index* of the alternative that matched rather
//!   than running a continuation, since Rust closures cannot be stored in a
//!   list of heterogeneous continuations without boxing.  The scanning
//!   behaviour — longest match wins, and on failure the cursor sits just after
//!   the first character — is preserved exactly.

use crate::parser::monad::{LexInput, ParseError, ParseState};
use crate::position::Position;

/// How a [`LookAhead`] turns a message into a [`ParseError`].
///
/// See the module note: this replaces the upstream rank-2 `ErrorFunction`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LookAheadError {
    /// `runLookAhead (\_ -> liftP $ parseErrorAt p msg)`, as used by
    /// `Agda.Syntax.Parser.Comments`: report a fixed message at a fixed
    /// position, ignoring the one the failing operation supplied.
    At(Position, &'static str),
    /// `litError`, as used by `Agda.Syntax.Parser.StringLiterals`: consume the
    /// look-ahead, then raise a lexical error whose message is `prefix` followed
    /// by the supplied one.
    SyncThenLexError(&'static str),
}

/// The look-ahead "monad": a second cursor over the input of a [`ParseState`].
pub struct LookAhead<'s, 'p> {
    state: &'p mut ParseState<'s>,
    input: LexInput,
    err: LookAheadError,
}

impl<'s, 'p> LookAhead<'s, 'p> {
    /// `runLookAhead err`: start looking ahead from the parser's current
    /// position.
    pub fn new(state: &'p mut ParseState<'s>, err: LookAheadError) -> Self {
        let input = state.lex_input();
        LookAhead { state, input, err }
    }

    /// `liftP`: the underlying parser state.
    pub fn state(&mut self) -> &mut ParseState<'s> {
        self.state
    }

    /// `getInput`: the current look-ahead position.
    pub fn input(&self) -> LexInput {
        self.input
    }

    /// `setInput`: move the look-ahead position.
    pub fn set_input(&mut self, inp: LexInput) {
        self.input = inp;
    }

    /// `lookAheadError`.
    pub fn look_ahead_error(&mut self, msg: &str) -> ParseError {
        match self.err {
            LookAheadError::At(p, m) => self.state.parse_error_at(p, m),
            LookAheadError::SyncThenLexError(prefix) => {
                self.sync();
                self.state.lex_error(format!("{prefix}{msg}"))
            }
        }
    }

    /// `nextCharMaybe`: look at the next character, if there is one.
    pub fn next_char_maybe(&mut self) -> Option<char> {
        let (c, inp) = self.state.next_char(self.input)?;
        self.input = inp;
        Some(c)
    }

    /// `nextChar`: look at the next character; fails at end of input.
    pub fn next_char(&mut self) -> Result<char, ParseError> {
        match self.next_char_maybe() {
            Some(c) => Ok(c),
            None => Err(self.look_ahead_error("unexpected end of file")),
        }
    }

    /// `sync`: consume all the characters up to the look-ahead position.
    pub fn sync(&mut self) {
        self.state.set_lex_input(self.input);
    }

    /// `rollback`: undo the look-ahead, restoring the input from the state.
    pub fn rollback(&mut self) {
        self.input = self.state.lex_input();
    }

    /// `eatNextChar`: [`LookAhead::next_char`] followed by [`LookAhead::sync`].
    pub fn eat_next_char(&mut self) -> Result<char, ParseError> {
        let c = self.next_char()?;
        self.sync();
        Ok(c)
    }

    /// `match`: case on the current input.
    ///
    /// If one of `alts` matches we move past it and return its index; the
    /// longest alternative wins.  If none matches, the look-ahead is advanced by
    /// exactly one character and `None` is returned.  Only the look-ahead
    /// position is affected.
    pub fn match_alts(&mut self, alts: &[&str]) -> Result<Option<usize>, ParseError> {
        let c = self.next_char()?;
        Ok(self.match_alts_from(c, alts))
    }

    /// `match'`: as [`LookAhead::match_alts`], but the first character is given
    /// rather than read from the input.  Consequently the input is *not*
    /// advanced in the default case.
    pub fn match_alts_from(&mut self, c: char, alts: &[&str]) -> Option<usize> {
        // The failure continuation: where to leave the cursor, and what to
        // report, if no longer match turns up.  Initially "here, no match".
        let mut fallback: (LexInput, Option<usize>) = (self.input, None);

        // Live alternatives, with the characters matched so far stripped off.
        let mut live: Vec<(&str, usize)> = alts
            .iter()
            .enumerate()
            .map(|(i, s)| (*s, i))
            .filter(|(s, _)| !s.is_empty())
            .collect();

        let mut cur = c;
        loop {
            // Drop the alternatives that do not start with `cur`, and strip it
            // from those that do.
            live.retain_mut(|(s, _)| match s.strip_prefix(cur) {
                Some(rest) => {
                    *s = rest;
                    true
                }
                None => false,
            });
            if live.is_empty() {
                break;
            }
            // A complete match: remember it and keep looking for a longer one.
            if let Some(&(_, i)) = live.iter().find(|(s, _)| s.is_empty()) {
                fallback = (self.input, Some(i));
            }
            match self.next_char_maybe() {
                Some(c2) => cur = c2,
                None => break,
            }
        }

        self.input = fallback.0;
        fallback.1
    }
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
    fn look_ahead_does_not_move_the_parser() {
        let mut s = state("abcdef");
        {
            let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
            assert_eq!(la.next_char().unwrap(), 'a');
            assert_eq!(la.next_char().unwrap(), 'b');
        }
        assert_eq!(s.rest(), "abcdef");
    }

    #[test]
    fn sync_commits_the_look_ahead() {
        let mut s = state("abcdef");
        {
            let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
            la.next_char().unwrap();
            la.next_char().unwrap();
            la.sync();
        }
        assert_eq!(s.rest(), "cdef");
    }

    #[test]
    fn rollback_undoes_the_look_ahead() {
        let mut s = state("abcdef");
        let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
        la.next_char().unwrap();
        la.rollback();
        assert_eq!(la.next_char().unwrap(), 'a');
    }

    #[test]
    fn match_takes_the_longest_alternative() {
        let mut s = state("abcz");
        let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
        assert_eq!(la.match_alts(&["ab", "abc"]).unwrap(), Some(1));
        assert_eq!(la.next_char().unwrap(), 'z');
    }

    #[test]
    fn match_falls_back_one_character() {
        let mut s = state("xyz");
        let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
        assert_eq!(la.match_alts(&["ab", "cd"]).unwrap(), None);
        // Exactly one character was consumed by the failed match.
        assert_eq!(la.next_char().unwrap(), 'y');
    }

    #[test]
    fn a_partial_longer_match_rewinds_to_the_shorter_one() {
        // "ab" matches; "abcd" starts to match but runs out, so we must be left
        // just after "ab", not after "abc".
        let mut s = state("abcx");
        let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
        assert_eq!(la.match_alts(&["ab", "abcd"]).unwrap(), Some(0));
        assert_eq!(la.next_char().unwrap(), 'c');
    }

    #[test]
    fn match_at_end_of_input_is_an_error() {
        let mut s = state("");
        let mut la = LookAhead::new(&mut s, LookAheadError::At(Position::START, "boom"));
        assert!(la.match_alts(&["ab"]).is_err());
    }
}

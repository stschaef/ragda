//! Mirrors `Agda.Syntax.Parser.StringLiterals`.
//!
//! The code that decodes the body of a string or character literal, escape
//! sequences and all. Both share one decoder (`lexString`/[`lex_literal_body`]):
//! a string literal accepts any number of decoded characters, and a character
//! literal is exactly a string literal whose decoded body happens to be one
//! character long, checked after the fact.
//!
//! # Deviation from the Haskell original
//!
//! Upstream implements this by hand-lexing inside the `LookAhead` monad
//! (`Agda.Syntax.Parser.LookAhead`), layered over the Alex lexer's mutable,
//! streaming input (`Agda.Syntax.Parser.Alex`) and the wider `Parser` monad
//! (`Agda.Syntax.Parser.Monad`). None of that exists in this port yet — it is
//! pure plumbing for driving a *streaming* lexer with a live input buffer,
//! not part of the escape-decoding algorithm itself, and it belongs to
//! `parser::lexer`/`parser::monad`, owned elsewhere. Concretely, `LookAhead`
//! keeps *two* input positions: the `Parser`'s committed position, and a
//! local speculative one that `nextChar`/`match'`/`readNumAcc` advance while
//! probing ahead; `sync` commits the speculative position back to the
//! `Parser`, and `rollback` discards it and re-reads the committed one. That
//! two-position dance exists only because Alex's `AlexInput` is an opaque,
//! mutable cursor over a live token stream that only one client (the
//! `Parser`) is allowed to own at a time.
//!
//! Here, the entire literal body is already available as a `&str` slice (as
//! it is everywhere in this port — see `agda_syntax::position`'s module
//! docs), and `std::str::Chars::as_str` gives an O(1), allocation-free
//! snapshot of "the rest of the input". So the two-position dance collapses
//! to a single [`Cursor`] with `mark`/`restore` (`Cursor::mark` clones the
//! `Chars` iterator and the current `Position` — both cheap value types),
//! and every place upstream calls `sync` or `rollback` is replaced by simply
//! *not* calling `restore`, or calling it, respectively. The escape-decoding
//! algorithm itself — in particular the ASCII control-code name table and
//! `match'`'s longest-prefix-with-backtracking search over it (ported as
//! [`match_escape_name`]) — is ported faithfully.
//!
//! The public entry points, [`lit_string`] and [`lit_char`], take the
//! literal's body as a `&str` (everything after the opening delimiter,
//! extending past the closing one — the caller need not know in advance
//! where the literal ends) plus the [`Position`] of its first character, and
//! return the decoded [`RLiteral`] together with how many bytes of the input
//! were consumed, so the caller (the not-yet-ported `parser::lexer`) can
//! resume lexing from there. This replaces upstream's `litString`/`litChar`,
//! which return a `Token` (`TokLiteral (Ranged ...)`) — `Token` lives in
//! `parser::tokens`, a placeholder owned elsewhere, so `RLiteral` (defined in
//! `crate::literal`, owned here) is the analogous value this module *can*
//! produce; wrapping it in a `Token` is left to the future lexer.
//!
//! # Surrogates
//!
//! Haskell's `Char` accepts any code point `0 ..= 0x10FFFF`, including the
//! UTF-16 surrogate range `0xD800 ..= 0xDFFF`, which is not a valid Unicode
//! scalar value and so has no representation as a Rust `char` at all. Agda's
//! lexer does not exclude them — `readNumAcc`'s only guard is
//! `i >= ord minBound && i <= ord maxBound` — and `test/Fail/Issue4999.agda`
//! really does contain the escape `'\xD800'`, which lexes fine upstream (the
//! file fails later, for an unrelated reason). So the decoder here works in
//! raw scalar values (`u32`) rather than `char`s, exactly as
//! [`crate::literal::Literal::LitChar`] does, and a surrogate escape is
//! *accepted*. Only a value genuinely above `0x10FFFF` is rejected, as
//! [`LitLexErrorKind::CharacterLiteralOutOfBounds`] — upstream's `chr` errors
//! there too.
//!
//! The one place a surrogate cannot survive is inside a **string** literal,
//! and that is not a deviation either: upstream's `litString` finishes with
//! `LitString . T.pack`, and `Data.Text`'s `pack` maps every unpaired
//! surrogate to the replacement character `U+FFFD` (`Data.Text.Internal.safe`).
//! [`decode_string_literal`] does the same thing for the same reason — a
//! `LitString` is a `Rc<str>` here and a `Text` upstream, and neither can hold
//! a surrogate. A *character* literal keeps the raw value, since
//! `LitChar`/`Char` can hold one.

use crate::common::Ranged;
use crate::literal::{Literal, RLiteral};
use crate::position::{Position, Range, SrcFile};
use std::rc::Rc;

/* -------------------------------------------------------------------------- */
/* Public entry points                                                        */
/* -------------------------------------------------------------------------- */

/// Lex a string literal. `litString` upstream.
///
/// Assumes the opening `"` has already been lexed by the caller: `body` is
/// everything from the character right after it onwards (it may extend well
/// past the literal's end — only the prefix up to and including the matching
/// unescaped `"` is consumed), and `start` is that first character's
/// position.
///
/// On success, returns the decoded [`RLiteral`] (ranged over both
/// delimiters) and the number of bytes of `body` consumed; the caller
/// resumes lexing at `&body[consumed..]`.
///
/// This wraps the result in [`Ranged::new`] — `crate::common` is still a
/// placeholder as of this writing, so this one call site assumes the
/// constructor upstream's `Ranged` will surely need; see the module
/// documentation.
pub fn lit_string(body: &str, start: Position, file: SrcFile) -> Result<(RLiteral, usize), LitLexError> {
    let (literal, range, consumed) = decode_string_literal(body, start, file)?;
    Ok((Ranged::new(range, literal), consumed))
}

/// Lex a character literal. `litChar` upstream.
///
/// A character literal is decoded exactly like a string literal (with `'`
/// as the delimiter instead of `"`) and then checked to have decoded to
/// exactly one character — so `''` and `'ab'` are both rejected, as
/// [`LitLexErrorKind::NotASingleCharacter`], the same way upstream's
/// `litChar` rejects them after calling `lexString`.
pub fn lit_char(body: &str, start: Position, file: SrcFile) -> Result<(RLiteral, usize), LitLexError> {
    let (literal, range, consumed) = decode_char_literal(body, start, file)?;
    Ok((Ranged::new(range, literal), consumed))
}

/// The actual decoding behind [`lit_string`], kept separate so it can be
/// unit-tested without depending on `crate::common::Ranged`'s exact API
/// (still a placeholder as of this writing).
fn decode_string_literal(body: &str, start: Position, file: SrcFile) -> Result<(Literal, Range, usize), LitLexError> {
    let mut cursor = Cursor::new(body, start, file);
    let scalars = lex_literal_body(&mut cursor, '"')?;
    let range = cursor.span_from(start.backup());
    let consumed = cursor.consumed_bytes(body);
    // `T.pack` upstream, including its treatment of unpaired surrogates: see
    // the module documentation's "Surrogates" section.
    let text: String = scalars.into_iter().map(pack_scalar).collect();
    Ok((Literal::LitString(Rc::from(text)), range, consumed))
}

/// `Data.Text.Internal.safe`, the character-level part of `T.pack`: an
/// unpaired surrogate becomes the replacement character, everything else is
/// itself. This is the only lossy step in the decoder, and it is upstream's.
fn pack_scalar(v: u32) -> char {
    char::from_u32(v).unwrap_or('\u{FFFD}')
}

/// The actual decoding behind [`lit_char`]; see [`decode_string_literal`].
fn decode_char_literal(body: &str, start: Position, file: SrcFile) -> Result<(Literal, Range, usize), LitLexError> {
    let mut cursor = Cursor::new(body, start, file);
    let scalars = lex_literal_body(&mut cursor, '\'')?;
    let range = cursor.span_from(start.backup());
    match scalars.as_slice() {
        // Unlike the string case this keeps the raw scalar value, so an
        // unpaired surrogate reaches `LitChar` intact, as it does upstream.
        [v] => {
            let consumed = cursor.consumed_bytes(body);
            Ok((Literal::LitChar(*v), range, consumed))
        }
        _ => Err(LitLexError {
            kind: LitLexErrorKind::NotASingleCharacter,
            range,
        }),
    }
}

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// A failure while decoding a string or character literal, with the precise
/// [`Range`] of the offending input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LitLexError {
    pub kind: LitLexErrorKind,
    pub range: Range,
}

/// What went wrong. Corresponds to the distinct `lookAheadError`/`lexError`
/// call sites upstream (`litError` prefixes all of these except
/// [`LitLexErrorKind::NotASingleCharacter`] with "Lexical error in string or
/// character literal: ", exactly as [`std::fmt::Display for LitLexError`]
/// does).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LitLexErrorKind {
    /// The literal was not closed before the input ran out.
    UnexpectedEndOfFile,
    /// `\^` was not followed by a character in `'@'..='_'`.
    InvalidControlCharacter,
    /// `\x`/`\o` was not followed by at least one digit of the right base.
    NonDigitInNumeral,
    /// A `\x`/`\o`/decimal numeral escape named a code point above
    /// `0x10FFFF`, i.e. outside `ord minBound ..= ord maxBound`. Upstream
    /// rejects exactly the same values (`readNumAcc`'s guard), and in
    /// particular *not* the UTF-16 surrogates — see the module
    /// documentation's "Surrogates" section.
    CharacterLiteralOutOfBounds,
    /// The character(s) after a backslash matched no known escape.
    BadEscapeCode,
    /// A string gap (`\ ... \`) contained a non-whitespace character before
    /// its closing backslash.
    NonSpaceInStringGap,
    /// A character literal did not decode to exactly one character.
    NotASingleCharacter,
}

impl std::fmt::Display for LitLexErrorKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let msg = match self {
            LitLexErrorKind::UnexpectedEndOfFile => "unexpected end of file",
            LitLexErrorKind::InvalidControlCharacter => "invalid control character",
            LitLexErrorKind::NonDigitInNumeral => "non-digit in numeral",
            LitLexErrorKind::CharacterLiteralOutOfBounds => "character literal out of bounds",
            LitLexErrorKind::BadEscapeCode => "bad escape code",
            LitLexErrorKind::NonSpaceInStringGap => "non-space in string gap",
            LitLexErrorKind::NotASingleCharacter => {
                "character literal must contain a single character"
            }
        };
        f.write_str(msg)
    }
}

impl std::fmt::Display for LitLexError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.kind {
            // `litChar`'s own check calls `lexError` directly, not
            // `litError`, so it skips the "Lexical error in ..." prefix.
            LitLexErrorKind::NotASingleCharacter => write!(f, "{}", self.kind),
            _ => write!(f, "Lexical error in string or character literal: {}", self.kind),
        }
    }
}

impl std::error::Error for LitLexError {}

/* -------------------------------------------------------------------------- */
/* The cursor                                                                 */
/* -------------------------------------------------------------------------- */

/// A position in the input plus everything from there on, cheap to save and
/// restore. See the module documentation for how this stands in for
/// upstream's `LookAhead` state.
struct Cursor<'a> {
    rest: std::str::Chars<'a>,
    pos: Position,
    file: SrcFile,
}

/// A saved [`Cursor`] state, for backtracking. `Clone` (not `Copy`, since
/// `std::str::Chars` itself is only `Clone`) but cheap: cloning a `Chars`
/// just copies its two boundary pointers, no allocation.
#[derive(Clone)]
struct Mark<'a> {
    rest: std::str::Chars<'a>,
    pos: Position,
}

impl<'a> Cursor<'a> {
    fn new(input: &'a str, start: Position, file: SrcFile) -> Self {
        Cursor {
            rest: input.chars(),
            pos: start,
            file,
        }
    }

    /// `getInput`.
    fn mark(&self) -> Mark<'a> {
        Mark {
            rest: self.rest.clone(),
            pos: self.pos,
        }
    }

    /// `setInput`/`rollback`.
    fn restore(&mut self, m: Mark<'a>) {
        self.rest = m.rest;
        self.pos = m.pos;
    }

    /// `nextCharMaybe`, without consuming.
    fn peek(&self) -> Option<char> {
        self.rest.clone().next()
    }

    /// `eatNextChar` (`nextChar` immediately followed by `sync`): reads and
    /// commits one character.
    fn next(&mut self) -> Option<char> {
        let c = self.rest.next()?;
        self.pos = self.pos.move_by(c);
        Some(c)
    }

    fn error(&self, kind: LitLexErrorKind) -> LitLexError {
        LitLexError {
            kind,
            range: Range::from_positions(self.file, self.pos, self.pos),
        }
    }

    fn error_from(&self, from: Position, kind: LitLexErrorKind) -> LitLexError {
        LitLexError {
            kind,
            range: Range::from_positions(self.file, from, self.pos),
        }
    }

    /// The range from `from` to the cursor's current position. Used to build
    /// the successful literal's range (`getParseInterval` upstream).
    fn span_from(&self, from: Position) -> Range {
        Range::from_positions(self.file, from, self.pos)
    }

    /// How many bytes of `original` (which must be the exact slice this
    /// cursor was built from) have been consumed so far.
    fn consumed_bytes(&self, original: &'a str) -> usize {
        original.len() - self.rest.as_str().len()
    }
}

/* -------------------------------------------------------------------------- */
/* The meat: lexString / lexStringGap / lexChar / lexEscape                   */
/* -------------------------------------------------------------------------- */

/// `lexString`: decode a literal body up to (and consuming) the matching
/// unescaped `delimiter`.
///
/// Yields raw scalar values rather than a `String`, because a decoded
/// character may be an unpaired surrogate; see the module documentation.
/// Upstream's accumulator is a Haskell `String`, i.e. a `[Char]`, which can
/// hold surrogates for the same reason this `Vec<u32>` can.
fn lex_literal_body(cursor: &mut Cursor, delimiter: char) -> Result<Vec<u32>, LitLexError> {
    let mut s = Vec::new();
    loop {
        match cursor.peek() {
            None => return Err(cursor.error(LitLexErrorKind::UnexpectedEndOfFile)),
            Some(c) if c == delimiter => {
                cursor.next();
                return Ok(s);
            }
            Some('\\') => {
                let backslash_mark = cursor.mark();
                cursor.next();
                match cursor.peek() {
                    // `\&` is the empty escape: consumed, contributes nothing.
                    // Its purpose is disambiguation, e.g. "\SO\&H" spells
                    // "\SO" followed by 'H', where "\SOH" would instead spell
                    // one character.
                    Some('&') => {
                        cursor.next();
                    }
                    // A string gap: whitespace (possibly spanning lines)
                    // between two backslashes, dropped from the result.
                    Some(w) if w.is_whitespace() => {
                        cursor.next();
                        lex_string_gap(cursor)?;
                    }
                    // Anything else after the backslash is a real escape:
                    // roll back to before it and let `lex_char` (via
                    // `lex_escape`) decode it, since that needs its own
                    // variable-length look-ahead (numerals, escape names).
                    _ => {
                        cursor.restore(backslash_mark);
                        s.push(lex_char(cursor)?);
                    }
                }
            }
            Some(_) => {
                s.push(lex_char(cursor)?);
            }
        }
    }
}

/// `lexStringGap`: consume whitespace up to and including the closing
/// backslash of a string gap.
fn lex_string_gap(cursor: &mut Cursor) -> Result<(), LitLexError> {
    loop {
        match cursor.next() {
            None => return Err(cursor.error(LitLexErrorKind::UnexpectedEndOfFile)),
            Some('\\') => return Ok(()),
            Some(c) if c.is_whitespace() => continue,
            Some(_) => return Err(cursor.error(LitLexErrorKind::NonSpaceInStringGap)),
        }
    }
}

/// `lexChar`: decode one (possibly escaped) character, as a raw scalar value.
fn lex_char(cursor: &mut Cursor) -> Result<u32, LitLexError> {
    match cursor.next() {
        None => Err(cursor.error(LitLexErrorKind::UnexpectedEndOfFile)),
        Some('\\') => lex_escape(cursor),
        // An unescaped character came from the `&str` input, so it is a `char`
        // and hence never a surrogate.
        Some(c) => Ok(c as u32),
    }
}

/// `lexEscape`: decode an escape sequence, the backslash already consumed.
fn lex_escape(cursor: &mut Cursor) -> Result<u32, LitLexError> {
    let start = cursor.pos;
    match cursor.next() {
        None => Err(cursor.error(LitLexErrorKind::UnexpectedEndOfFile)),
        Some('^') => match cursor.next() {
            // `chr (ord c - ord '@')`, always in `0x00 ..= 0x1F`.
            Some(c) if ('@'..='_').contains(&c) => Ok(c as u32 - '@' as u32),
            _ => Err(cursor.error_from(start, LitLexErrorKind::InvalidControlCharacter)),
        },
        Some('x') => read_num(cursor, 16, start),
        Some('o') => read_num(cursor, 8, start),
        Some(d) if d.is_ascii_digit() => {
            let first = d.to_digit(10).expect("ascii digit");
            read_num_acc(cursor, 10, first, start)
        }
        Some(c) => match_escape_name(cursor, c)
            .map(|c| c as u32)
            .ok_or_else(|| cursor.error_from(start, LitLexErrorKind::BadEscapeCode)),
    }
}

/// `readNum`: read one mandatory digit in the given `radix`, then continue
/// as [`read_num_acc`].
fn read_num(cursor: &mut Cursor, radix: u32, start: Position) -> Result<u32, LitLexError> {
    let c = cursor
        .next()
        .ok_or_else(|| cursor.error(LitLexErrorKind::UnexpectedEndOfFile))?;
    match c.to_digit(radix) {
        Some(d) => read_num_acc(cursor, radix, d, start),
        None => Err(cursor.error_from(start, LitLexErrorKind::NonDigitInNumeral)),
    }
}

/// `readNumAcc`: greedily consume further digits in `radix`, accumulating
/// the numeral's value, then bounds-check it as a code point.
///
/// The check is upstream's exactly — `i >= ord minBound && i <= ord maxBound`,
/// i.e. `0 ..= 0x10FFFF` — and deliberately *not* Rust's `char::from_u32`,
/// which additionally rejects the UTF-16 surrogates. See the module
/// documentation's "Surrogates" section.
///
/// # Deviation from the Haskell original
///
/// Upstream accumulates into an unbounded-in-principle but actually
/// machine-word-sized `Int`, with no explicit overflow guard; an absurdly
/// long numeral (thousands of digits) could in principle wrap around.
/// Wrapping arithmetic on a value that is about to be bounds-checked as a
/// code point is not a behaviour worth reproducing exactly, so this
/// accumulates with saturating arithmetic instead: an overflowing numeral
/// saturates to `u32::MAX`, which then fails the same
/// [`LitLexErrorKind::CharacterLiteralOutOfBounds`] check any
/// too-large-but-non-overflowing numeral would fail. No numeral naming a real
/// code point is affected.
fn read_num_acc(cursor: &mut Cursor, radix: u32, first_digit: u32, start: Position) -> Result<u32, LitLexError> {
    let mut acc: u32 = first_digit;
    loop {
        let mark = cursor.mark();
        match cursor.peek().and_then(|c| c.to_digit(radix)) {
            Some(d) => {
                cursor.next();
                acc = acc.saturating_mul(radix).saturating_add(d);
            }
            None => {
                cursor.restore(mark);
                break;
            }
        }
    }
    if acc <= MAX_CODE_POINT {
        Ok(acc)
    } else {
        Err(cursor.error_from(start, LitLexErrorKind::CharacterLiteralOutOfBounds))
    }
}

/// `ord (maxBound :: Char)`. `ord minBound` is 0, which a `u32` cannot go
/// below, so only the upper half of upstream's guard needs stating.
const MAX_CODE_POINT: u32 = 0x10FFFF;

/* -------------------------------------------------------------------------- */
/* The escape-name table (`sillyEscapeChars`)                                 */
/* -------------------------------------------------------------------------- */

/// `sillyEscapeChars`: every named escape other than `\^X` control escapes
/// and `\x`/`\o`/decimal numerals (handled directly in [`lex_escape`]).
///
/// This is the correctness-critical table for the port: it must name every
/// escape Agda's lexer accepts, character for character. The nine
/// abbreviations (`\a` .. `\'`) come first, followed by the 34 ASCII
/// control-code names (`\NUL` .. `\US`, `\SP`, `\DEL`) in the same order
/// upstream lists them. `tests::escape_table_matches_ascii_control_names`
/// cross-checks the control-code portion against
/// `crate::literal::ASCII_CONTROL_NAMES`, which the `Display` impl for
/// `LitString`/`LitChar` uses to *print* the very same escapes this table
/// *parses* — so the two cannot silently drift apart.
const SILLY_ESCAPE_CHARS: &[(&str, char)] = &[
    ("a", '\u{7}'),
    ("b", '\u{8}'),
    ("f", '\u{c}'),
    ("n", '\n'),
    ("r", '\r'),
    ("t", '\t'),
    ("v", '\u{b}'),
    ("\\", '\\'),
    ("\"", '\"'),
    ("'", '\''),
    ("NUL", '\u{0}'),
    ("SOH", '\u{1}'),
    ("STX", '\u{2}'),
    ("ETX", '\u{3}'),
    ("EOT", '\u{4}'),
    ("ENQ", '\u{5}'),
    ("ACK", '\u{6}'),
    ("BEL", '\u{7}'),
    ("BS", '\u{8}'),
    ("HT", '\u{9}'),
    ("LF", '\u{a}'),
    ("VT", '\u{b}'),
    ("FF", '\u{c}'),
    ("CR", '\u{d}'),
    ("SO", '\u{e}'),
    ("SI", '\u{f}'),
    ("DLE", '\u{10}'),
    ("DC1", '\u{11}'),
    ("DC2", '\u{12}'),
    ("DC3", '\u{13}'),
    ("DC4", '\u{14}'),
    ("NAK", '\u{15}'),
    ("SYN", '\u{16}'),
    ("ETB", '\u{17}'),
    ("CAN", '\u{18}'),
    ("EM", '\u{19}'),
    ("SUB", '\u{1a}'),
    ("ESC", '\u{1b}'),
    ("FS", '\u{1c}'),
    ("GS", '\u{1d}'),
    ("RS", '\u{1e}'),
    ("US", '\u{1f}'),
    ("SP", ' '),
    ("DEL", '\u{7f}'),
];

/// `match'`: find the *longest* entry of [`SILLY_ESCAPE_CHARS`] whose name
/// starts with `first` (already consumed by the caller) followed by
/// whatever further characters the cursor yields, backtracking to the
/// longest complete match found if further characters stop matching
/// anything (e.g. `"SOH"` and `"SO"` are both entries: given input `SOH`,
/// this returns `\SOH`'s value; given `SOx`, it returns `\SO`'s value and
/// leaves `x` unconsumed).
///
/// Returns `None`, with the cursor restored to just after `first`, if no
/// entry starts with `first` at all.
fn match_escape_name(cursor: &mut Cursor, first: char) -> Option<char> {
    let initial_mark = cursor.mark();

    let mut candidates: Vec<(&'static str, char)> = SILLY_ESCAPE_CHARS
        .iter()
        .filter_map(|&(name, val)| strip_first_char(name, first).map(|rest| (rest, val)))
        .collect();
    if candidates.is_empty() {
        return None;
    }

    // A candidate whose name is exactly `first` is already a complete match.
    let mut best: Option<(char, Mark)> = candidates
        .iter()
        .find(|(rest, _)| rest.is_empty())
        .map(|&(_, v)| (v, initial_mark.clone()));

    loop {
        let Some(next_char) = cursor.peek() else {
            break;
        };
        let narrowed: Vec<(&str, char)> = candidates
            .iter()
            .filter_map(|&(rest, v)| strip_first_char(rest, next_char).map(|r| (r, v)))
            .collect();
        if narrowed.is_empty() {
            break;
        }
        cursor.next();
        candidates = narrowed;
        if let Some(&(_, v)) = candidates.iter().find(|(rest, _)| rest.is_empty()) {
            best = Some((v, cursor.mark()));
        }
    }

    match best {
        Some((v, mark)) => {
            cursor.restore(mark);
            Some(v)
        }
        None => {
            cursor.restore(initial_mark);
            None
        }
    }
}

fn strip_first_char(s: &str, c: char) -> Option<&str> {
    let mut chars = s.chars();
    if chars.next() == Some(c) {
        Some(chars.as_str())
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::literal::ASCII_CONTROL_NAMES;
    use crate::position::Position;

    const FILE: SrcFile = SrcFile::NONE;

    fn pos1() -> Position {
        Position::new(2, 1, 2) // as if right after an opening delimiter at (1,1,1)
    }

    // These go through `decode_string_literal`/`decode_char_literal` (the
    // private core behind `lit_string`/`lit_char`) rather than the public
    // API, so that the bulk of this test suite does not depend on
    // `crate::common::Ranged`'s exact field/constructor names, which are not
    // yet settled (`common` is still a placeholder as of this writing). One
    // integration-style test near the bottom, `public_api_wraps_in_ranged`,
    // does go through the public functions.

    fn decode_string(src: &str) -> Result<(String, usize), LitLexError> {
        let (lit, _range, n) = decode_string_literal(src, pos1(), FILE)?;
        match lit {
            Literal::LitString(s) => Ok((s.to_string(), n)),
            _ => unreachable!(),
        }
    }

    /// The decoded scalar value, which may be a surrogate and so is *not*
    /// narrowed to a `char` here.
    fn decode_char(src: &str) -> Result<(u32, usize), LitLexError> {
        let (lit, _range, n) = decode_char_literal(src, pos1(), FILE)?;
        match lit {
            Literal::LitChar(c) => Ok((c, n)),
            _ => unreachable!(),
        }
    }

    /* ---------------------------------------------------------------- */
    /* Plain content, delimiters, and gaps                               */
    /* ---------------------------------------------------------------- */

    #[test]
    fn decodes_plain_text_up_to_the_delimiter() {
        let (s, n) = decode_string("hello\" world").unwrap();
        assert_eq!(s, "hello");
        assert_eq!(&"hello\" world"[n..], " world");
    }

    #[test]
    fn empty_string_literal() {
        let (s, _) = decode_string("\"").unwrap();
        assert_eq!(s, "");
    }

    #[test]
    fn unterminated_string_is_an_error() {
        let err = decode_string("no closing quote").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::UnexpectedEndOfFile);
    }

    #[test]
    fn empty_escape_is_dropped() {
        // `\&` disambiguates but contributes nothing.
        let (s, _) = decode_string("a\\&b\"").unwrap();
        assert_eq!(s, "ab");
    }

    #[test]
    fn string_gap_is_removed_and_can_span_lines() {
        let (s, _) = decode_string("a\\  \n  \\b\"").unwrap();
        assert_eq!(s, "ab");
    }

    #[test]
    fn non_space_in_string_gap_is_an_error() {
        let err = decode_string("a\\ x\\b\"").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::NonSpaceInStringGap);
    }

    /* ---------------------------------------------------------------- */
    /* Named escapes: the nine abbreviations                             */
    /* ---------------------------------------------------------------- */

    #[test]
    fn abbreviated_escapes_decode_correctly() {
        let cases: &[(&str, char)] = &[
            ("\\a", '\u{7}'),
            ("\\b", '\u{8}'),
            ("\\f", '\u{c}'),
            ("\\n", '\n'),
            ("\\r", '\r'),
            ("\\t", '\t'),
            ("\\v", '\u{b}'),
            ("\\\\", '\\'),
            ("\\\"", '\"'),
            ("\\'", '\''),
        ];
        for &(src, expected) in cases {
            let full = format!("{src}\"");
            let (s, _) = decode_string(&full).unwrap();
            assert_eq!(s.chars().collect::<Vec<_>>(), vec![expected], "escape {src:?}");
        }
    }

    /* ---------------------------------------------------------------- */
    /* Named escapes: every ASCII control code, including SO/SOH overlap */
    /* ---------------------------------------------------------------- */

    #[test]
    fn every_control_code_name_decodes_to_its_character() {
        for &(name, expected) in SILLY_ESCAPE_CHARS {
            if name.len() == 1 {
                continue; // covered by abbreviated_escapes_decode_correctly
            }
            let src = format!("\\{name}\"");
            let (s, _) = decode_string(&src).unwrap();
            assert_eq!(
                s.chars().collect::<Vec<_>>(),
                vec![expected],
                "escape name {name:?}"
            );
        }
    }

    #[test]
    fn longest_match_prefers_soh_over_so() {
        let (s, n) = decode_string("\\SOH\"").unwrap();
        assert_eq!(s, "\u{1}"); // SOH, not SO
        assert_eq!(n, "\\SOH\"".len());
    }

    #[test]
    fn shorter_match_used_when_longer_one_fails() {
        // "\SOx" cannot extend to "\SOH", so it must fall back to "\SO",
        // leaving 'x' for the next character.
        let (s, _) = decode_string("\\SOx\"").unwrap();
        assert_eq!(s, "\u{e}x");
    }

    #[test]
    fn escape_disambiguation_with_empty_escape() {
        // "\SO" followed by a *literal* 'H', disambiguated via `\&`.
        let (s, _) = decode_string("\\SO\\&H\"").unwrap();
        assert_eq!(s, "\u{e}H");
    }

    #[test]
    fn bad_escape_code_is_an_error() {
        let err = decode_string("\\Q\"").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::BadEscapeCode);
    }

    /* ---------------------------------------------------------------- */
    /* Control-character escapes: \^X                                    */
    /* ---------------------------------------------------------------- */

    #[test]
    fn caret_escape_decodes_control_characters() {
        let (s, _) = decode_string("\\^@\"").unwrap(); // '@' - '@' = NUL
        assert_eq!(s, "\u{0}");
        let (s, _) = decode_string("\\^A\"").unwrap(); // 'A' - '@' = 1 (SOH)
        assert_eq!(s, "\u{1}");
        let (s, _) = decode_string("\\^_\"").unwrap(); // '_' - '@' = 31 (US)
        assert_eq!(s, "\u{1f}");
    }

    #[test]
    fn caret_escape_out_of_range_is_an_error() {
        let err = decode_string("\\^a\"").unwrap_err(); // lowercase not allowed
        assert_eq!(err.kind, LitLexErrorKind::InvalidControlCharacter);
    }

    /* ---------------------------------------------------------------- */
    /* Numeric escapes: \x, \o, and bare decimal                         */
    /* ---------------------------------------------------------------- */

    #[test]
    fn hex_escape() {
        let (s, _) = decode_string("\\x41\"").unwrap();
        assert_eq!(s, "A");
    }

    #[test]
    fn octal_escape() {
        let (s, _) = decode_string("\\o101\"").unwrap();
        assert_eq!(s, "A"); // 0o101 == 65 == 'A'
    }

    #[test]
    fn decimal_escape() {
        let (s, _) = decode_string("\\65\"").unwrap();
        assert_eq!(s, "A");
    }

    #[test]
    fn numeric_escape_greedily_consumes_all_digits() {
        let (s, _) = decode_string("\\120a\"").unwrap();
        assert_eq!(s, "xa"); // 120 == 'x', then literal 'a'
    }

    #[test]
    fn hex_escape_without_digits_is_an_error() {
        let err = decode_string("\\xz\"").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::NonDigitInNumeral);
    }

    #[test]
    fn numeric_escape_out_of_unicode_range_is_an_error() {
        let err = decode_string("\\x110000\"").unwrap_err(); // one past U+10FFFF
        assert_eq!(err.kind, LitLexErrorKind::CharacterLiteralOutOfBounds);
    }

    #[test]
    fn numeric_escape_naming_a_surrogate_is_accepted_in_a_char_literal() {
        // Agda's lexer has no surrogate exclusion, and `'\xD800'` really
        // occurs in `test/Fail/Issue4999.agda`; rejecting it would make this
        // port refuse a file Agda accepts. See the module docs.
        let (v, n) = decode_char("\\xD800'").unwrap();
        assert_eq!(v, 0xD800);
        assert_eq!(n, "\\xD800'".len());
        assert!(char::from_u32(v).is_none(), "the whole point: not a `char`");

        // Both ends of the surrogate block, and via each numeral base.
        assert_eq!(decode_char("\\xDFFF'").unwrap().0, 0xDFFF);
        assert_eq!(decode_char("\\o154000'").unwrap().0, 0xD800); // 0o154000
        assert_eq!(decode_char("\\55296'").unwrap().0, 0xD800); // decimal
    }

    #[test]
    fn surrogate_in_a_string_literal_becomes_the_replacement_character() {
        // Not a deviation: upstream's `litString` ends in `T.pack`, and
        // `Data.Text`'s `pack` maps unpaired surrogates to U+FFFD. Only a
        // *character* literal can carry the raw value.
        // `\\&` terminates the hex numeral, which would otherwise swallow the
        // following `b` as a sixth hex digit.
        let (s, _) = decode_string("a\\xD800\\&b\"").unwrap();
        assert_eq!(s, "a\u{FFFD}b");
    }

    #[test]
    fn the_code_point_just_below_the_surrogate_block_is_unaffected() {
        assert_eq!(decode_char("\\xD7FF'").unwrap().0, 0xD7FF);
        assert_eq!(decode_char("\\xE000'").unwrap().0, 0xE000);
    }

    #[test]
    fn the_largest_code_point_is_accepted() {
        // `ord (maxBound :: Char)` exactly, the boundary of upstream's guard.
        assert_eq!(decode_char("\\x10FFFF'").unwrap().0, 0x10FFFF);
    }

    #[test]
    fn absurdly_long_numeral_reports_out_of_bounds_rather_than_panicking() {
        let src = format!("\\{}\"", "9".repeat(200));
        let err = decode_string(&src).unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::CharacterLiteralOutOfBounds);
    }

    /* ---------------------------------------------------------------- */
    /* Character literals                                                */
    /* ---------------------------------------------------------------- */

    #[test]
    fn char_literal_decodes_one_character() {
        let (c, n) = decode_char("x'").unwrap();
        assert_eq!(c, 'x' as u32);
        assert_eq!(n, "x'".len());
    }

    #[test]
    fn char_literal_decodes_an_escape() {
        let (c, _) = decode_char("\\n'").unwrap();
        assert_eq!(c, '\n' as u32);
    }

    #[test]
    fn empty_char_literal_is_an_error() {
        let err = decode_char("'").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::NotASingleCharacter);
    }

    #[test]
    fn multi_character_char_literal_is_an_error() {
        let err = decode_char("ab'").unwrap_err();
        assert_eq!(err.kind, LitLexErrorKind::NotASingleCharacter);
    }

    /* ---------------------------------------------------------------- */
    /* Ranges                                                             */
    /* ---------------------------------------------------------------- */

    #[test]
    fn range_covers_both_delimiters() {
        // start = position of 'h' in `hi"`, i.e. one past the opening quote
        // at (1, 1, 1); the range should run from that opening quote through
        // the closing one.
        let (_lit, range, _n) = decode_string_literal("hi\"", pos1(), FILE).unwrap();
        let iv = range.to_interval().unwrap();
        assert_eq!(iv.start.col, 1); // the opening quote
        assert_eq!(iv.end.col, 5); // one past the closing quote
    }

    #[test]
    fn public_api_wraps_the_decoded_literal_in_ranged() {
        use crate::position::HasRange;

        let (rlit, n) = lit_string("hi\"", pos1(), FILE).unwrap();
        assert_eq!(n, "hi\"".len());
        let iv = rlit.range().to_interval().unwrap();
        assert_eq!((iv.start.col, iv.end.col), (1, 5));

        let (rlit, n) = lit_char("x'", pos1(), FILE).unwrap();
        assert_eq!(n, "x'".len());
        assert!(!rlit.range().is_none());
    }

    /* ---------------------------------------------------------------- */
    /* Table consistency                                                  */
    /* ---------------------------------------------------------------- */

    #[test]
    fn escape_table_matches_ascii_control_names() {
        // The parser's decode table and `Literal`'s Display escaping must
        // agree on every control code's name, or round-tripping breaks.
        for (i, &name) in ASCII_CONTROL_NAMES.iter().enumerate() {
            let expected_char = char::from_u32(i as u32).unwrap();
            let found = SILLY_ESCAPE_CHARS
                .iter()
                .find(|&&(n, _)| n == name)
                .unwrap_or_else(|| panic!("{name:?} missing from SILLY_ESCAPE_CHARS"));
            assert_eq!(found.1, expected_char, "name {name:?}");
        }
    }

    #[test]
    fn escape_table_has_no_duplicate_names() {
        for i in 0..SILLY_ESCAPE_CHARS.len() {
            for j in (i + 1)..SILLY_ESCAPE_CHARS.len() {
                assert_ne!(
                    SILLY_ESCAPE_CHARS[i].0, SILLY_ESCAPE_CHARS[j].0,
                    "duplicate escape name {:?}",
                    SILLY_ESCAPE_CHARS[i].0
                );
            }
        }
    }
}

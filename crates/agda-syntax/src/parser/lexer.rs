//! Mirrors `Agda.Syntax.Parser.Lexer`.
//!
//! The scanner: it recognises exactly the language described by `Lexer.x`,
//! driven by the same start-code state machine.
//!
//! # Deviation from the Haskell original
//!
//! **This is a hand-written, direct-coded scanner, not a generated DFA.**
//!
//! Upstream, `Lexer.x` is an Alex specification compiled to a table-driven
//! automaton.  Because Alex 3 works on bytes and Agda's identifiers are
//! essentially "any printable Unicode", `Agda.Syntax.Parser.Alex.alexGetByte`
//! plays a trick: before the automaton sees a character it is folded down to one
//! of a handful of ASCII stand-ins — whitespace other than tab and newline
//! becomes `' '`, non-ASCII alphabetic characters become `'z'`, other non-ASCII
//! printable characters become `'+'`, and everything else becomes `'\1'`.  (The
//! specification's comment "it is important that there are no keywords
//! containing `z`, `+`, `' '` or `\1`" is what keeps this sound.)  Every
//! character therefore costs a fold, a table index, and a state transition.
//!
//! Here the character classes are predicates ([`is_id_char`] and friends),
//! written *in terms of the same fold* — [`to_ascii`] is a transliteration of
//! `alexGetByte`'s `toASCII`, so the classes are the ones Alex sees, exactly —
//! and the rules are a decision tree over `&str` prefixes and byte offsets.
//! Recognising a keyword is one string comparison rather than eight table
//! lookups; skipping a run of spaces is a `take_while`; and the whole scanner
//! reads top-to-bottom next to the `Lexer.x` rules it implements, so it can be
//! diffed against them.
//!
//! Alex's disambiguation — **longest match wins, ties broken by the earlier
//! rule** — is not free, and is reproduced explicitly:
//!
//! * where at most one rule can match at a position, the tree simply tests them
//!   in a safe order, with a comment justifying it;
//! * where several genuinely compete (keywords, symbols, numbers and qualified
//!   identifiers all start on the same characters), the candidates are collected
//!   with their `Lexer.x` rule priorities and the best is picked by
//!   [`Cand::better`].
//!
//! Two consequences of Alex's rules that are worth spelling out, because they
//! look like bugs and are not:
//!
//! * `--` at the start of a token *always* begins a line comment, even in
//!   `-->`: the comment rule runs to the end of the line, so it is never
//!   shorter than the identifier rule, and it comes first.
//! * The `"-}"` and `@ident "-}"` rules ("misplaced end-comment") carry no start
//!   code in `Lexer.x`, so Alex enables them in *every* start code, including
//!   `bol`, `layout` and `empty_layout`, where they beat the empty-match rules.
//!   We implement them in those six start codes.  In `pragma`/`fpragma` they are
//!   unreachable — the `TokString` rule always matches at least as much and
//!   comes earlier — so omitting them there is observationally identical.
//!
//! # Deviation: tabs
//!
//! `$white_nonl` excludes `\t`, so a tab outside a comment, string or pragma is
//! a lexical error, with the hint "you may want to replace tabs with spaces".
//! That is upstream behaviour and is preserved.

use crate::parser::comments::keep_comments;
use crate::parser::layout::Offside;
use crate::parser::lex_actions::{integer, is_print};
use crate::concrete::attribute::Attr;
use crate::parser::grammar::TokenSource;
use crate::parser::monad::{LexState, ParseError, ParseFlags, ParseState, ParseWarning};
use crate::parser::tokens::{Keyword, Symbol, Token};
use crate::literal::Literal;
use crate::position::{Position, PositionWithFile, Range, SrcFile};
use agda_utils::intern;

/* -------------------------------------------------------------------------- */
/* Lex states                                                                 */
/* -------------------------------------------------------------------------- */

/// The initial state for parsing a regular, non-literate file.  `normal`.
pub const NORMAL: LexState = 0;

/// The state for the code blocks of a literate file.
///
/// Every `<0,code>` rule of `Lexer.x` is enabled here as well; the two start
/// codes differ only in what the *literate* driver does around them.
pub const CODE: LexState = 1;

/// The layout state, entered when we see a layout keyword
/// ([`ParseState::enter_layout`]) and exited at the next token
/// ([`ParseState::new_layout_block`]).  `layout`.
pub const LAYOUT: LexState = 2;

/// Entered from [`ParseState::new_layout_block`] when the token following a
/// layout keyword is to the left of (or in the same column as) the current
/// layout context.  Example:
///
/// ```text
/// data Empty : Set where
/// foo : Empty -> Nat
/// ```
///
/// Here the second line is not part of the `where` clause, since it has the
/// same indentation as the `data` definition; what we have to do is insert an
/// empty layout block `{}` after the `where`.  The only thing that can happen in
/// this state is [`ParseState::empty_layout`], generating the closing brace; the
/// open brace was generated on the way in.  `empty_layout`.
pub const EMPTY_LAYOUT: LexState = 3;

/// Entered at the beginning of each line.  You cannot lex anything in this
/// state; to exit you have to check the layout rule, which is
/// [`ParseState::offside_rule`]'s job.  `bol`.
pub const BOL: LexState = 4;

/// Can only be entered by the parser.  In this state the only keyword is `to`,
/// and it is only a keyword in this state.  The lexer never enters it by itself.
///
/// Identifiers are lexable here too (Agda issue #782): `toz` must lex as the
/// identifier `toz`, not as `to` followed by `z` after leaving the state.
pub const IMP_DIR: LexState = 5;

/// The state inside a pragma.  `pragma`.
pub const PRAGMA: LexState = 6;

/// The state inside a `FOREIGN` or `COMPILE` pragma.  This has to be different
/// so that we do not lex further strings as pragma keywords.  `fpragma`.
pub const FPRAGMA: LexState = 7;

/// `normalLexState`: parse without top-level layout.
pub fn normal_lex_state() -> Vec<LexState> {
    vec![NORMAL]
}

/// `layoutLexState`: parse with top-level layout.
///
/// Innermost start code last; upstream this is `[layout, normal]`.
pub fn layout_lex_state() -> Vec<LexState> {
    vec![NORMAL, LAYOUT]
}

/* -------------------------------------------------------------------------- */
/* Character classes                                                          */
/* -------------------------------------------------------------------------- */

/// `Agda.Syntax.Parser.Alex.alexGetByte`'s `toASCII`.
///
/// A transliteration of the fold Alex 3 sees, so that the character classes
/// below are literally the ones in `Lexer.x`.  See the module documentation.
///
/// The one approximation is Haskell's `isPrint`, which excludes the general
/// categories `Cc`, `Cf`, `Cs`, `Co` and `Cn`, where
/// [`crate::parser::lex_actions::is_print`] only excludes `Cc`: format and
/// unassigned characters are treated as printable, hence as identifier
/// characters, rather than as lexical errors.
pub fn to_ascii(c: char) -> char {
    if c.is_whitespace() && c != '\t' && c != '\n' {
        ' '
    } else if c.is_ascii() {
        c
    } else if is_print(c) {
        if c.is_alphabetic() {
            'z'
        } else {
            '+'
        }
    } else {
        '\u{1}'
    }
}

/// `$op = [ \- \! \# \$ \% \& \* \+ \/ \< \= \> \^ \| \~ \? \` \[ \] \, \: ]`,
/// on the folded character.
fn is_op(a: char) -> bool {
    matches!(
        a,
        '-' | '!'
            | '#'
            | '$'
            | '%'
            | '&'
            | '*'
            | '+'
            | '/'
            | '<'
            | '='
            | '>'
            | '^'
            | '|'
            | '~'
            | '?'
            | '`'
            | '['
            | ']'
            | ','
            | ':'
    )
}

/// `$alpha = [ A-Z a-z _ ]`, on the folded character.  Note that every non-ASCII
/// alphabetic character folds to `z` and so lands here.
fn is_alpha(a: char) -> bool {
    a.is_ascii_alphabetic() || a == '_'
}

/// `$idstart = [ $digit $alpha $op ]`.
pub fn is_id_start(c: char) -> bool {
    let a = to_ascii(c);
    a.is_ascii_digit() || is_alpha(a) || is_op(a)
}

/// `$idchar = [ $idstart ' \\ ]`.
///
/// This is what makes `x₁` an identifier: the subscript digits U+2080–U+2089 are
/// printable and not alphabetic, so they fold to `+`, which is in `$op`.  Primes
/// are in the class outright.
pub fn is_id_char(c: char) -> bool {
    let a = to_ascii(c);
    a.is_ascii_digit() || is_alpha(a) || is_op(a) || a == '\'' || a == '\\'
}

/// `$nonalpha = $idchar # $alpha`.
fn is_nonalpha(c: char) -> bool {
    is_id_char(c) && !is_alpha(to_ascii(c))
}

/// `$white_nonl = $white # \t # \n`.
fn is_white_nonl(c: char) -> bool {
    to_ascii(c) == ' '
}

/// `$white_notab = $white # \t`.
fn is_white_notab(c: char) -> bool {
    c == '\n' || to_ascii(c) == ' '
}

/* -------------------------------------------------------------------------- */
/* Scanners for the macro definitions of Lexer.x                              */
/* -------------------------------------------------------------------------- */

fn run_while(s: &str, p: impl Fn(char) -> bool) -> usize {
    let mut n = 0;
    for c in s.chars() {
        if !p(c) {
            break;
        }
        n += c.len_utf8();
    }
    n
}

fn ascii_run(s: &str, p: impl Fn(u8) -> bool) -> usize {
    s.bytes().take_while(|&b| p(b)).count()
}

/// The maximal run of `$idchar`s.
fn id_run(s: &str) -> usize {
    run_while(s, is_id_char)
}

/// `@ident = @start $idchar* | [_] $idchar+`, where
/// `@start = ($idstart # [_]) | \\ [ $nonalpha ]`.
///
/// Returns the length in bytes, or 0 if there is no identifier here.  The
/// maximal `$idchar` run is always the longest identifier, because validity
/// depends only on the first one or two characters.
pub fn ident_len(s: &str) -> usize {
    let m = id_run(s);
    if m == 0 {
        return 0;
    }
    let mut cs = s[..m].chars();
    let c0 = cs.next().expect("non-empty");
    let a0 = to_ascii(c0);
    if a0 == '_' {
        // `[_] $idchar+`: at least one more character.
        if m > c0.len_utf8() {
            m
        } else {
            0
        }
    } else if is_id_start(c0) {
        m
    } else if c0 == '\\' {
        // `\\ [$nonalpha]`: a name can't start with `\x`, so that `\x -> x`
        // lexes as a lambda.
        match cs.next() {
            Some(c1) if is_nonalpha(c1) => m,
            _ => 0,
        }
    } else {
        // `'`, the only other `$idchar` that is not an `$idstart`.
        0
    }
}

/// `@q_ident = (@ident \.)* @ident`.
pub fn q_ident_len(s: &str) -> usize {
    let mut e = ident_len(s);
    if e == 0 {
        return 0;
    }
    while s[e..].starts_with('.') {
        let n = ident_len(&s[e + 1..]);
        if n == 0 {
            break;
        }
        e += 1 + n;
    }
    e
}

/// `@namespace "(|" /[$white]` and `@namespace "(|)"`, the qualified idiom
/// brackets.
fn ns_idiom_len(s: &str) -> usize {
    let mut e = 0;
    loop {
        let t = &s[e..];
        if t.starts_with("(|)") {
            return e + 3;
        }
        if let Some(rest) = t.strip_prefix("(|") {
            return match rest.chars().next() {
                Some(c) if c.is_whitespace() => e + 2,
                _ => 0,
            };
        }
        let n = ident_len(t);
        if n == 0 || !t[n..].starts_with('.') {
            return 0;
        }
        e += n + 1;
    }
}

/// `"-}"` and `@ident "-}"`, the misplaced end-comment.
///
/// The `@ident` can only end one character before the maximal `$idchar` run,
/// because `}` is not an `$idchar` and `-` is: the `-` of the `-}` must be the
/// run's last character.
fn end_comment_len(s: &str) -> usize {
    if s.starts_with("-}") {
        return 2;
    }
    let m = id_run(s);
    if m >= 2 && s.as_bytes()[m - 1] == b'-' && s[m..].starts_with('}') && ident_len(&s[..m - 1]) == m - 1
    {
        m + 1
    } else {
        0
    }
}

/// `$digit+ ([_] $digit+)*` for a given digit predicate.
fn digit_groups(s: &str, p: impl Fn(u8) -> bool + Copy) -> usize {
    let mut i = ascii_run(s, p);
    if i == 0 {
        return 0;
    }
    while s.as_bytes().get(i) == Some(&b'_') {
        let n = ascii_run(&s[i + 1..], p);
        if n == 0 {
            break;
        }
        i += 1 + n;
    }
    i
}

/// `@prettynumber`.
fn pretty_number_len(s: &str) -> usize {
    let mut best = digit_groups(s, |b| b.is_ascii_digit());
    if let Some(rest) = s.strip_prefix("0x") {
        let n = digit_groups(rest, |b| b.is_ascii_hexdigit());
        if n > 0 {
            best = best.max(2 + n);
        }
    }
    if let Some(rest) = s.strip_prefix("0b") {
        let n = digit_groups(rest, |b| b == b'0' || b == b'1');
        if n > 0 {
            best = best.max(2 + n);
        }
    }
    best
}

/// `@integer = [\-]? @prettynumber`.
pub fn integer_len(s: &str) -> usize {
    match s.strip_prefix('-') {
        Some(rest) => {
            let n = pretty_number_len(rest);
            if n > 0 {
                1 + n
            } else {
                0
            }
        }
        None => pretty_number_len(s),
    }
}

/// `@exponent = [eE] [\-\+]? $digit+`.
fn exponent_len(s: &str) -> usize {
    let b = s.as_bytes();
    if b.first().is_none_or(|&c| c != b'e' && c != b'E') {
        return 0;
    }
    let mut i = 1;
    if matches!(b.get(i), Some(b'-') | Some(b'+')) {
        i += 1;
    }
    let n = ascii_run(&s[i..], |c| c.is_ascii_digit());
    if n == 0 {
        0
    } else {
        i + n
    }
}

/// `@float = [\-]? @decimal \. @decimal @exponent? | [\-]? @decimal @exponent`.
pub fn float_len(s: &str) -> usize {
    let (neg, t) = match s.strip_prefix('-') {
        Some(rest) => (1, rest),
        None => (0, s),
    };
    let d1 = ascii_run(t, |c| c.is_ascii_digit());
    if d1 == 0 {
        return 0;
    }
    let mut best = 0;
    // `@decimal \. @decimal @exponent?`
    if t[d1..].starts_with('.') {
        let d2 = ascii_run(&t[d1 + 1..], |c| c.is_ascii_digit());
        if d2 > 0 {
            let len = d1 + 1 + d2;
            best = best.max(neg + len + exponent_len(&t[len..]));
        }
    }
    // `@decimal @exponent`
    let e = exponent_len(&t[d1..]);
    if e > 0 {
        best = best.max(neg + d1 + e);
    }
    best
}

/// The maximal `. # [ $white \" ]+` (pragma) or `. # [ $white ]+` (fpragma) run.
fn pragma_string_run(s: &str, fpragma: bool) -> usize {
    run_while(s, |c| !c.is_whitespace() && (fpragma || c != '"'))
}

/* -------------------------------------------------------------------------- */
/* Keyword tables                                                             */
/* -------------------------------------------------------------------------- */

/// The `<0,code>` keywords, plus `using`/`hiding`/`renaming`/`public`.
///
/// `to` is deliberately absent: it is a keyword only in [`IMP_DIR`].
///
/// A keyword can only win the longest-match contest against `@q_ident` when it
/// spans the *whole* maximal identifier, since every keyword is made of
/// `$idchar`s; so an exact match is all we ever need, and the compiler turns
/// this into a length switch plus a memcmp.
pub fn keyword_of(s: &str) -> Option<Keyword> {
    use Keyword::*;
    Some(match s {
        "abstract" => KwAbstract,
        "codata" => KwCoData,
        "coinductive" => KwCoInductive,
        "constructor" => KwConstructor,
        "data" => KwData,
        "do" => KwDo,
        "eta-equality" => KwEta,
        "field" => KwField,
        "forall" => KwForall,
        "import" => KwImport,
        "in" => KwIn,
        "inductive" => KwInductive,
        "infix" => KwInfix,
        "infixl" => KwInfixL,
        "infixr" => KwInfixR,
        "instance" => KwInstance,
        "interleaved" => KwInterleaved,
        "let" => KwLet,
        "macro" => KwMacro,
        "module" => KwModule,
        "mutual" => KwMutual,
        "no-eta-equality" => KwNoEta,
        "open" => KwOpen,
        "overlap" => KwOverlap,
        "pattern" => KwPatternSyn,
        "postulate" => KwPostulate,
        "primitive" => KwPrimitive,
        "private" => KwPrivate,
        "quote" => KwQuote,
        "quoteTerm" => KwQuoteTerm,
        "record" => KwRecord,
        "rewrite" => KwRewrite,
        "syntax" => KwSyntax,
        "tactic" => KwTactic,
        "unquote" => KwUnquote,
        "unquoteDecl" => KwUnquoteDecl,
        "unquoteDef" => KwUnquoteDef,
        "variable" => KwVariable,
        "where" => KwWhere,
        "with" => KwWith,
        "opaque" => KwOpaque,
        "unfolding" => KwUnfolding,
        "using" => KwUsing,
        "hiding" => KwHiding,
        "renaming" => KwRenaming,
        "public" => KwPublic,
        _ => return None,
    })
}

/// The `<pragma_>` keywords.
pub fn pragma_keyword_of(s: &str) -> Option<Keyword> {
    use Keyword::*;
    Some(match s {
        "BUILTIN" => KwBUILTIN,
        "CATCHALL" => KwCATCHALL,
        "COMPILE" => KwCOMPILE,
        "FOREIGN" => KwFOREIGN,
        "DISPLAY" => KwDISPLAY,
        "ETA" => KwETA,
        "ETA_EQUALITY" => KwETA_EQUALITY,
        "IMPOSSIBLE" => KwIMPOSSIBLE,
        "INJECTIVE" => KwINJECTIVE,
        "INJECTIVE_FOR_INFERENCE" => KwINJECTIVE_FOR_INFERENCE,
        "INLINE" => KwINLINE,
        "INCOHERENT" => KwINCOHERENT,
        "NOINLINE" => KwNOINLINE,
        "NOT_PROJECTION_LIKE" => KwNOT_PROJECTION_LIKE,
        "LINE" => KwLINE,
        "MEASURE" => KwMEASURE,
        "NO_POSITIVITY_CHECK" => KwNO_POSITIVITY_CHECK,
        "NO_TERMINATION_CHECK" => KwNO_TERMINATION_CHECK,
        "NO_UNIVERSE_CHECK" => KwNO_UNIVERSE_CHECK,
        "NON_COVERING" => KwNON_COVERING,
        "NON_TERMINATING" => KwNON_TERMINATING,
        "OPTIONS" => KwOPTIONS,
        "POLARITY" => KwPOLARITY,
        "OVERLAPPABLE" => KwOVERLAPPABLE,
        "OVERLAPPING" => KwOVERLAPPING,
        "OVERLAPS" => KwOVERLAPS,
        "REWRITE" => KwREWRITE,
        "STATIC" => KwSTATIC,
        "TERMINATING" => KwTERMINATING,
        "WARNING_ON_USAGE" => KwWARNING_ON_USAGE,
        "WARNING_ON_IMPORT" => KwWARNING_ON_IMPORT,
        _ => return None,
    })
}

/* -------------------------------------------------------------------------- */
/* The scanner                                                                */
/* -------------------------------------------------------------------------- */

/// One turn of the scanner: either a token was produced, or input was consumed
/// (or a start code pushed) and we should go round again.
///
/// This stands in for Alex's `AlexReturn`: `AlexEOF` becomes
/// `Emit(TokEOF ..)`, `AlexSkip` becomes `Continue`, `AlexToken` becomes
/// `Emit`, and `AlexError` becomes the `Err` of the enclosing `Result`.
#[derive(Clone, PartialEq, Debug)]
pub enum Step {
    Emit(Token),
    Continue,
}

/// A competing rule: how much it matches, and its position in `Lexer.x`.
#[derive(Clone, Copy)]
struct Cand {
    len: usize,
    prio: u8,
    act: Act,
}

/// Rule priorities, in `Lexer.x` order.  Lower wins ties.
const P_KEYWORD: u8 = 0;
const P_SYMBOL: u8 = 1;
const P_LITERAL: u8 = 2;
const P_INTEGER: u8 = 3;
const P_FLOAT: u8 = 4;
const P_QUALIFIED: u8 = 5;

#[derive(Clone, Copy)]
enum Act {
    Kw(Keyword),
    Sym(Symbol),
    LitChar,
    LitString,
    Int,
    Float,
    Qualified,
}

impl Cand {
    /// Alex's disambiguation: longest match wins, ties go to the earlier rule.
    fn better(best: &mut Option<Cand>, len: usize, prio: u8, act: Act) {
        if len == 0 {
            return;
        }
        let take = match best {
            None => true,
            Some(b) => len > b.len || (len == b.len && prio < b.prio),
        };
        if take {
            *best = Some(Cand { len, prio, act });
        }
    }
}

impl<'a> ParseState<'a> {
    /// One step of `alexScanUser` plus the action it selects.
    ///
    /// Dispatches on the current start code, exactly as Alex does.
    pub fn step(&mut self) -> Result<Step, ParseError> {
        match self.current_lex_state() {
            PRAGMA => self.step_pragma(false),
            FPRAGMA => self.step_pragma(true),
            BOL => self.step_bol(),
            LAYOUT => self.step_layout(),
            EMPTY_LAYOUT => self.step_empty_layout(),
            IMP_DIR => self.step_code(true),
            // NORMAL and CODE share every rule.
            _ => self.step_code(false),
        }
    }

    /* ---------------------------------------------------------------- */
    /* Rules shared by the six non-pragma start codes                   */
    /* ---------------------------------------------------------------- */

    /// `skip`: throw away `len` bytes of input without producing a token.
    fn skip_bytes(&mut self, len: usize) {
        let inp = self.lex_input();
        let adv = self.advanced(inp, len);
        self.set_lex_input(adv);
    }

    /// The `"--" .*` rules.
    ///
    /// Both carry `confirmLayout`, since a line comment implies the end of a
    /// line; whether a token comes out depends on
    /// [`ParseFlags::keep_comments`](crate::parser::monad::ParseFlags::keep_comments).
    /// The `followedBy '\n' .||. eof` guard is vacuous — `.` does not match a
    /// newline, so after the longest match the next character is `\n` or there
    /// is none — and is not reproduced.
    fn line_comment(&mut self) -> Step {
        let s = self.rest();
        let n = s.find('\n').unwrap_or(s.len());
        self.confirm_layout();
        if keep_comments(self.flags) {
            Step::Emit(self.with_interval(n, |i, t| Token::TokComment(i, t.to_owned())))
        } else {
            self.skip_bytes(n);
            Step::Continue
        }
    }

    /// The `"{-" / { not' (followedBy '#') }` rule.
    fn block_comment(&mut self) -> Result<Step, ParseError> {
        let inp = self.lex_input();
        let after = self.advanced(inp, 2);
        Ok(match self.nested_comment(inp, after)? {
            Some(t) => Step::Emit(t),
            None => Step::Continue,
        })
    }

    /// The rules of `<0,code,bol_,layout_,empty_layout_,imp_dir_>` that do not
    /// depend on the start code, in `Lexer.x` order.
    ///
    /// Returns `None` when none of them applies.  Each is safe to test in this
    /// order: whitespace, `--`, `{-` and `-}` start on distinct characters,
    /// except that `--` and the end-comment rules both start on `-`, and the
    /// line comment runs to the end of the line so it is never the shorter
    /// match.
    fn common_rules(&mut self) -> Result<Option<Step>, ParseError> {
        let s = self.rest();
        let Some(c) = s.chars().next() else {
            return Ok(None);
        };
        // <0,code,bol_,layout_,empty_layout_,imp_dir_> $white_nonl+ ;
        if is_white_nonl(c) {
            let n = run_while(s, is_white_nonl);
            self.skip_bytes(n);
            return Ok(Some(Step::Continue));
        }
        // "--" .*
        if s.starts_with("--") {
            return Ok(Some(self.line_comment()));
        }
        // "{-" / { not' (followedBy '#') }
        if s.starts_with("{-") && !s.starts_with("{-#") {
            return self.block_comment().map(Some);
        }
        // "-}" and @ident "-}"
        let n = end_comment_len(s);
        if n > 0 {
            return Ok(Some(Step::Emit(
                self.symbol_token(Symbol::SymEndComment, n),
            )));
        }
        Ok(None)
    }

    /* ---------------------------------------------------------------- */
    /* <0>, <code> and <imp_dir_>                                       */
    /* ---------------------------------------------------------------- */

    fn step_code(&mut self, imp_dir: bool) -> Result<Step, ParseError> {
        let s = self.rest();
        let Some(c) = s.chars().next() else {
            return Ok(Step::Emit(self.return_eof()));
        };

        // <0,code,imp_dir_> \n { begin bol_ }
        // `begin` revisits the newline in the new start code, so nothing is
        // consumed here.
        if c == '\n' {
            self.push_lex_state(BOL);
            return Ok(Step::Continue);
        }

        // <0,code,pragma_> "{-#" { beginWith pragma $ symbol SymOpenPragma }
        // Not enabled in imp_dir_, where `{-#` is therefore a lexical error:
        // the `{-` rule's `not' (followedBy '#')` guard rejects it too.
        if !imp_dir && s.starts_with("{-#") {
            self.push_lex_state(PRAGMA);
            return Ok(Step::Emit(self.symbol_token(Symbol::SymOpenPragma, 3)));
        }

        // `common_rules` only touches the state on the branches that produce a
        // step, so `s` is still the current input when it returns `None`; it is
        // re-read anyway so that the invariant is not load-bearing.
        if let Some(step) = self.common_rules()? {
            return Ok(step);
        }
        let s = self.rest();

        // Everything starting with `{` other than `{-`, which `common_rules`
        // has already dealt with.  `{` is not an `$idchar`, so no identifier
        // rule competes and the longest prefix simply wins.
        if !imp_dir && c == '{' {
            if s.starts_with("{!") {
                // <0,code> "{!" { hole }
                let inp = self.lex_input();
                let after = self.advanced(inp, 2);
                return Ok(Step::Emit(self.hole(inp, after)?));
            }
            // <0,code> "{{" /[^[!\-]] { symbol (SymDoubleOpenBrace False) }
            // Andreas, 2019-08-08, issue #3962: don't lex `{{` if followed by
            // `-`, since Emacs would confuse it with the start of a comment.
            if s.starts_with("{{")
                && s[2..]
                    .chars()
                    .next()
                    .is_some_and(|n| !matches!(n, '[' | '!' | '-'))
            {
                return Ok(Step::Emit(
                    self.symbol_token(Symbol::SymDoubleOpenBrace(false), 2),
                ));
            }
            // <0,code> "{" { symbol SymOpenBrace }  -- you can't use braces for layout
            return Ok(Step::Emit(self.symbol_token(Symbol::SymOpenBrace, 1)));
        }

        // The genuinely ambiguous rules: keywords, symbols, literals, numbers
        // and qualified identifiers all start on overlapping characters.
        let run = id_run(s);
        let qualified = q_ident_len(s).max(ns_idiom_len(s));
        let mut best: Option<Cand> = None;

        // Keywords.  See `keyword_of` for why an exact match suffices.
        if run > 0 && qualified == run {
            let word = &s[..run];
            let kw = if imp_dir {
                // <imp_dir_> to { endWith $ keyword KwTo }
                (word == "to").then_some(Keyword::KwTo)
            } else {
                keyword_of(word)
            };
            if let Some(k) = kw {
                Cand::better(&mut best, run, P_KEYWORD, Act::Kw(k));
            }
        }

        if !imp_dir {
            // Special symbols, `<0,code>`.
            let (len, sym) = symbol_at(s);
            Cand::better(&mut best, len, P_SYMBOL, Act::Sym(sym));

            // <0,code> \' { litChar } and <0,code,pragma_> \" { litString }
            if c == '\'' {
                Cand::better(&mut best, 1, P_LITERAL, Act::LitChar);
            } else if c == '"' {
                Cand::better(&mut best, 1, P_LITERAL, Act::LitString);
            }

            Cand::better(&mut best, integer_len(s), P_INTEGER, Act::Int);
            Cand::better(&mut best, float_len(s), P_FLOAT, Act::Float);
        }

        // <0,code> @namespace "(|" /[$white], <0,code> @namespace "(|)" and
        // <0,code,imp_dir_> @q_ident, all handled by `qualifiedToken`.
        Cand::better(&mut best, qualified, P_QUALIFIED, Act::Qualified);

        let Some(Cand { len, act, .. }) = best else {
            return Err(self.lexical_error());
        };
        Ok(Step::Emit(match act {
            Act::Kw(k) => {
                if imp_dir {
                    // `endWith`: leave imp_dir_ before building the token.
                    self.pop_lex_state();
                }
                self.keyword_token(k, len)
            }
            Act::Sym(sym) => self.symbol_token(sym, len),
            Act::LitChar => self.string_token('\'')?,
            Act::LitString => self.string_token('"')?,
            Act::Int => self.literal_token(len, |t| Literal::LitNat(integer(t))),
            Act::Float => self.literal_token(len, |t| {
                Literal::LitFloat(t.parse::<f64>().unwrap_or(f64::NAN))
            }),
            Act::Qualified => self.qualified_token(len)?,
        }))
    }

    /* ---------------------------------------------------------------- */
    /* <bol_>                                                           */
    /* ---------------------------------------------------------------- */

    fn step_bol(&mut self) -> Result<Step, ParseError> {
        let s = self.rest();
        // The `()` rule is guarded by `not' eof`, so at the end of the file
        // there is no rule left and Alex reports EOF.  This is what keeps a
        // file from ending in a burst of virtual close braces.
        let Some(c) = s.chars().next() else {
            return Ok(Step::Emit(self.return_eof()));
        };
        // <bol_> \n { confirmLayout `andThen` skip }
        if c == '\n' {
            self.confirm_layout();
            self.skip_bytes(1);
            return Ok(Step::Continue);
        }
        if let Some(step) = self.common_rules()? {
            return Ok(step);
        }
        // <bol_> () / { not' eof } { offsideRule }
        Ok(match self.offside_rule()? {
            Offside::Emit(t) => Step::Emit(t),
            Offside::Continue => Step::Continue,
        })
    }

    /* ---------------------------------------------------------------- */
    /* <layout_>                                                        */
    /* ---------------------------------------------------------------- */

    fn step_layout(&mut self) -> Result<Step, ParseError> {
        let s = self.rest();
        if let Some(c) = s.chars().next() {
            // <layout_> \n { confirmLayout `andThen` skip }
            if c == '\n' {
                self.confirm_layout();
                self.skip_bytes(1);
                return Ok(Step::Continue);
            }
            if let Some(step) = self.common_rules()? {
                return Ok(step);
            }
        }
        // <layout_> () { endWith newLayoutBlock }
        //
        // Unlike `bol_`, this rule has no `eof` guard: a file ending right
        // after a layout keyword still opens (and then immediately closes) a
        // block.
        self.pop_lex_state();
        Ok(Step::Emit(self.new_layout_block()))
    }

    /* ---------------------------------------------------------------- */
    /* <empty_layout_>                                                  */
    /* ---------------------------------------------------------------- */

    fn step_empty_layout(&mut self) -> Result<Step, ParseError> {
        if self.rest().chars().next().is_some() {
            if let Some(step) = self.common_rules()? {
                return Ok(step);
            }
        }
        // <empty_layout_> () { emptyLayout }
        Ok(Step::Emit(self.empty_layout()))
    }

    /* ---------------------------------------------------------------- */
    /* <pragma_> and <fpragma_>                                         */
    /* ---------------------------------------------------------------- */

    /// The pragma start codes.
    ///
    /// Note that newlines are ordinary whitespace here (`$white_notab`): layout
    /// is not processed inside a pragma, and `bol_` is never entered.  The
    /// global `-}` / `@ident "-}"` rules are unreachable in these states, since
    /// the `TokString` rule always matches at least as much and comes earlier in
    /// `Lexer.x`; see the module documentation.
    fn step_pragma(&mut self, fpragma: bool) -> Result<Step, ParseError> {
        let s = self.rest();
        let Some(c) = s.chars().next() else {
            return Ok(Step::Emit(self.return_eof()));
        };

        // <pragma_,fpragma_> $white_notab ;   (one character at a time)
        // A tab matches nothing and is a lexical error, as everywhere else.
        if is_white_notab(c) {
            self.skip_bytes(c.len_utf8());
            return Ok(Step::Continue);
        }

        // <0,code,pragma_> \" { litString }.  Only in pragma_: in fpragma_ the
        // quote is an ordinary `TokString` character.
        if !fpragma && c == '"' {
            return Ok(Step::Emit(self.string_token('"')?));
        }

        // Every remaining rule competes with the maximal `TokString` run, and
        // every one of them is made of `TokString` characters, so it wins
        // exactly when it spans the whole run.
        let run = pragma_string_run(s, fpragma);

        if run == 3 {
            if s.starts_with("{-#") {
                // <pragma_> stays in pragma, <fpragma_> stays in fpragma.
                self.push_lex_state(if fpragma { FPRAGMA } else { PRAGMA });
                return Ok(Step::Emit(self.symbol_token(Symbol::SymOpenPragma, 3)));
            }
            if s.starts_with("#-}") {
                // <pragma_,fpragma_> "#-}" { endWith $ symbol SymClosePragma }
                self.pop_lex_state();
                return Ok(Step::Emit(self.symbol_token(Symbol::SymClosePragma, 3)));
            }
        }

        if !fpragma {
            if let Some(k) = pragma_keyword_of(&s[..run]) {
                // COMPILE and FOREIGN switch to fpragma_ so that the rest of the
                // pragma is not lexed as pragma keywords:
                // `endWith $ beginWith fpragma $ keyword Kw...`
                if matches!(k, Keyword::KwCOMPILE | Keyword::KwFOREIGN) {
                    self.pop_lex_state();
                    self.push_lex_state(FPRAGMA);
                }
                return Ok(Step::Emit(self.keyword_token(k, run)));
            }
        }

        if run > 0 {
            // We recognise string literals in pragmas, so the `TokString` class
            // excludes `"` in pragma_ (but not in fpragma_).
            Ok(Step::Emit(
                self.with_interval(run, |i, t| Token::TokString(i, t.to_owned())),
            ))
        } else {
            Err(self.lexical_error())
        }
    }
}

/// The `<0,code>` special-symbol rules.  Returns the longest match and its
/// symbol, or `(0, _)` if none applies.
fn symbol_at(s: &str) -> (usize, Symbol) {
    use Symbol::*;
    let none = (0, SymDot);
    let Some(c) = s.chars().next() else {
        return none;
    };
    match c {
        '.' => {
            if s.starts_with("...") {
                (3, SymEllipsis)
            } else if s.starts_with("..") {
                (2, SymDotDot)
            } else {
                (1, SymDot)
            }
        }
        ';' => (1, SymSemi),
        ':' => (1, SymColon),
        '=' => (1, SymEqual),
        '_' => (1, SymUnderscore),
        '?' => (1, SymQuestionMark),
        '|' => {
            if s.starts_with("|)") {
                (2, SymCloseIdiomBracket(false))
            } else {
                (1, SymBar)
            }
        }
        '(' => {
            if s.starts_with("(|)") {
                (3, SymEmptyIdiomBracket)
            } else if s.starts_with("(|")
                && s[2..].chars().next().is_some_and(char::is_whitespace)
            {
                (2, SymOpenIdiomBracket(false))
            } else {
                (1, SymOpenParen)
            }
        }
        ')' => (1, SymCloseParen),
        '-' => {
            if s.starts_with("->") {
                (2, SymArrow)
            } else {
                none
            }
        }
        '\\' => (1, SymLambda),
        '@' => (1, SymAs),
        '}' => (1, SymCloseBrace),
        // `{` is handled before the candidate machinery; see `step_code`.
        _ => none,
    }
}

/* -------------------------------------------------------------------------- */
/* Entry points                                                               */
/* -------------------------------------------------------------------------- */

/// An incremental lexer over one buffer.
///
/// `lexer :: (Token -> Parser a) -> Parser a` upstream, the continuation-passing
/// form Happy wants; here the caller pulls tokens instead.
pub struct Lexer<'a> {
    /// The parser state, exposed so that a parser can drive the start-code
    /// stack (`pushLexState imp_dir`) and read the accumulated warnings.
    pub state: ParseState<'a>,
    finished: bool,
    /// `parseAttributes`: the attributes the grammar has recorded, most
    /// recently recorded first, as upstream's `a : parseAttributes st`.
    ///
    /// This is the one piece of upstream's `ParseState` that the scanner never
    /// touches, so it lives here rather than in [`ParseState`].
    attributes: Vec<Attr>,
}

impl<'a> Lexer<'a> {
    /// Lex a file, with the top-level layout block.  `layoutLexState`.
    pub fn new(file: SrcFile, input: &'a str, flags: ParseFlags) -> Lexer<'a> {
        Lexer::with_lex_state(file, input, flags, layout_lex_state())
    }

    /// Lex an expression, without a top-level layout block.  `normalLexState`.
    pub fn new_expression(file: SrcFile, input: &'a str, flags: ParseFlags) -> Lexer<'a> {
        Lexer::with_lex_state(file, input, flags, normal_lex_state())
    }

    /// Lex with an explicit start-code stack, innermost last.
    pub fn with_lex_state(
        file: SrcFile,
        input: &'a str,
        flags: ParseFlags,
        lex_state: Vec<LexState>,
    ) -> Lexer<'a> {
        Lexer {
            state: ParseState::new(file, flags, input, lex_state),
            finished: false,
            attributes: Vec::new(),
        }
    }

    /// A token source over a string of Agda source, *with* the top-level
    /// layout block: `parseFileFromString`'s `layoutLexState`.
    ///
    /// This is the shape `moduleParser` needs — `File ::= vopen TopLevel
    /// maybe_vclose` starts on the virtual open brace that the `layout` start
    /// code emits.  For the entry points upstream runs with `normalLexState`
    /// (`exprParser` and friends) use [`Lexer::for_expression`].
    pub fn for_source(input: &'a str) -> Lexer<'a> {
        Lexer::new(SrcFile::NONE, input, ParseFlags::DEFAULT)
    }

    /// A token source over a string, *without* the top-level layout block:
    /// `Agda.Syntax.Parser.parse`'s `normalLexState`.
    ///
    /// `exprParser`, `exprWhereParser`, `funclauseParser`,
    /// `holeContentParser`, `moduleNameParser` and `tokensParser` are all run
    /// this way upstream; none of them has a `vopen` to consume.
    pub fn for_expression(input: &'a str) -> Lexer<'a> {
        Lexer::new_expression(SrcFile::NONE, input, ParseFlags::DEFAULT)
    }

    /// `lexToken`: the next token, `TokEOF` at the end.
    pub fn next_token(&mut self) -> Result<Token, ParseError> {
        self.state.lex_token()
    }

    /// The attributes recorded through [`TokenSource::record_attribute`], most
    /// recently recorded first.  `parseAttributes`.
    ///
    /// Stored oldest-first so `record_attribute` can be an O(1) `push`; the
    /// reversal happens here, once, rather than as an O(n) memmove per
    /// attribute.
    #[inline]
    #[must_use]
    pub fn attributes(&self) -> impl DoubleEndedIterator<Item = &Attr> + ExactSizeIterator {
        self.attributes.iter().rev()
    }

    /// The warnings the lexer and the parser have accumulated.
    /// `parseWarnings`.
    pub fn warnings(&self) -> &[ParseWarning] {
        &self.state.warnings
    }
}

/// The seam between the scanner and the grammar.
///
/// Almost every method is a one-line forward to [`ParseState`], which already
/// holds the pieces of `Agda.Syntax.Parser.Monad`'s state that the grammar's
/// semantic actions touch: the layout context (`popBlock`), the start-code
/// stack (`pushLexState`), the bracket stack (`openBracket` / `closeBracket`),
/// the warnings and the two error constructors.  Nothing here changes what the
/// scanner recognises.
impl<'a> TokenSource for Lexer<'a> {
    fn next_token(&mut self) -> Result<Token, ParseError> {
        Lexer::next_token(self)
    }

    fn pop_block(&mut self) -> Result<(), ParseError> {
        self.state.pop_block()
    }

    fn push_lex_state(&mut self, s: LexState) {
        self.state.push_lex_state(s)
    }

    fn open_bracket(&mut self, tok: &Token) -> Result<Range, ParseError> {
        // Upstream this is `__IMPOSSIBLE__`: the parser only calls it for the
        // three opening tokens `ParseState::open_bracket` knows about.
        match self.state.open_bracket(tok) {
            Some(r) => Ok(r),
            None => Err(self.state.parse_error("Not an opening bracket")),
        }
    }

    fn close_bracket(&mut self, tok: &Token) -> Result<Range, ParseError> {
        // Likewise `__IMPOSSIBLE__` upstream.
        match self.state.close_bracket(tok) {
            Some(r) => Ok(r),
            None => Err(self.state.parse_error("Not a closing bracket")),
        }
    }

    fn warn(&mut self, w: ParseWarning) {
        self.state.parse_warning(w)
    }

    fn take_warnings(&mut self) -> Vec<ParseWarning> {
        std::mem::take(&mut self.state.warnings)
    }

    fn error(&mut self, msg: String) -> ParseError {
        self.state.parse_error(msg)
    }

    fn error_at(&mut self, pos: Position, msg: String) -> ParseError {
        self.state.parse_error_at(pos, msg)
    }

    fn src_file(&self) -> SrcFile {
        self.state.src_file
    }

    fn record_attribute(&mut self, a: Attr) {
        // Upstream is `a : parseAttributes st`, an O(1) cons.  `insert(0, ..)`
        // would be an O(n) memmove per attribute; push here and reverse once
        // in `attributes()`, the field's only reader.
        self.attributes.push(a);
    }

    fn take_attributes(&mut self) -> Vec<Attr> {
        std::mem::take(&mut self.attributes)
    }

    /// `parsePosString pos defaultParseFlags [normal] funclauseParser s`.
    ///
    /// The sub-lexer has to borrow its input for `'a`, but `s` is a string the
    /// caller has just built by re-joining the pragma's tokens, so the text is
    /// interned — which leaks it, deduplicated.  `DISPLAY` pragmas are rare
    /// and their contents repeat across a library, so this is bounded.
    fn sub_lexer(&self, pos: Position, s: &str) -> Option<Lexer<'a>> {
        let input: &'static str = intern(s).as_str();
        Some(Lexer {
            state: ParseState::new_at(
                PositionWithFile {
                    file: self.state.src_file,
                    position: pos,
                },
                ParseFlags::DEFAULT,
                input,
                normal_lex_state(),
            ),
            finished: false,
            attributes: Vec::new(),
        })
    }

    /// `null (parseInp s)`.
    fn input_exhausted(&self) -> bool {
        self.state.rest().is_empty()
    }
}

/// Tokens come out until `TokEOF`, which is yielded and then ends the stream.
impl<'a> Iterator for Lexer<'a> {
    type Item = Result<Token, ParseError>;

    fn next(&mut self) -> Option<Self::Item> {
        if self.finished {
            return None;
        }
        match self.next_token() {
            Err(e) => {
                self.finished = true;
                Some(Err(e))
            }
            Ok(t) => {
                if matches!(t, Token::TokEOF(_)) {
                    self.finished = true;
                }
                Some(Ok(t))
            }
        }
    }
}

/// Lex a whole file, with the top-level layout block.
///
/// The returned vector ends with the `TokEOF` token, as the parser expects.
pub fn lex_file(
    file: SrcFile,
    input: &str,
    flags: ParseFlags,
) -> Result<Vec<Token>, ParseError> {
    Lexer::new(file, input, flags).collect()
}

/// Lex exactly one token from a string, in the `normal` start code.
///
/// `parse defaultParseFlags [0] (lexer return)` upstream, used by
/// `mkName`'s `isValidId` to check that a part of a mixfix name is a plain
/// identifier.
pub fn lex_one_token(input: &str) -> Result<Token, ParseError> {
    Lexer::new_expression(SrcFile::NONE, input, ParseFlags::DEFAULT).next_token()
}

/// Lex a string as an expression, without a top-level layout block.
pub fn lex_expression(
    file: SrcFile,
    input: &str,
    flags: ParseFlags,
) -> Result<Vec<Token>, ParseError> {
    Lexer::new_expression(file, input, flags).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::tokens::Symbol::*;
    use crate::parser::tokens::{Keyword::*, Token::*};

    /// Lex with the top-level layout block, dropping the EOF token.
    fn lex(s: &str) -> Vec<Token> {
        let mut ts = lex_file(SrcFile::NONE, s, ParseFlags::DEFAULT).expect(s);
        assert!(matches!(ts.pop(), Some(TokEOF(_))));
        ts
    }

    /// Lex without the top-level layout block, dropping the EOF token.
    fn lexe(s: &str) -> Vec<Token> {
        let mut ts = lex_expression(SrcFile::NONE, s, ParseFlags::DEFAULT).expect(s);
        assert!(matches!(ts.pop(), Some(TokEOF(_))));
        ts
    }

    fn err(s: &str) -> ParseError {
        lex_file(SrcFile::NONE, s, ParseFlags::DEFAULT).expect_err(s)
    }

    /// A compact rendering, so that expectations read like the source.
    fn show(ts: &[Token]) -> String {
        ts.iter()
            .map(|t| match t {
                TokKeyword(k, _) => format!("{k:?}"),
                TokId(_, s) => s.as_str().to_owned(),
                TokQId(parts) => parts
                    .iter()
                    .map(|(_, s)| s.as_str())
                    .collect::<Vec<_>>()
                    .join("."),
                TokQual_(q) => format!("qual({:?})", q.token),
                TokLiteral(l) => format!("{:?}", l.thing),
                TokSymbol(s, _) => format!("{s:?}"),
                TokString(_, s) => format!("str({s})"),
                TokComment(_, s) => format!("comment({s})"),
                TokTeX(_, s) | TokMarkup(_, s) => format!("lit({s})"),
                TokDummy => "dummy".to_owned(),
                TokEOF(_) => "EOF".to_owned(),
            })
            .collect::<Vec<_>>()
            .join(" ")
    }

    fn syms(ts: &[Token]) -> Vec<Symbol> {
        ts.iter()
            .filter_map(|t| match t {
                TokSymbol(s, _) => Some(*s),
                _ => None,
            })
            .collect()
    }

    /* ------------------------------------------------------------------ */
    /* Character classes                                                  */
    /* ------------------------------------------------------------------ */

    #[test]
    fn to_ascii_matches_alex_get_byte() {
        assert_eq!(to_ascii(' '), ' ');
        assert_eq!(to_ascii('\u{a0}'), ' '); // NBSP: whitespace, so ' '
        assert_eq!(to_ascii('\t'), '\t');
        assert_eq!(to_ascii('\n'), '\n');
        assert_eq!(to_ascii('x'), 'x');
        assert_eq!(to_ascii('λ'), 'z'); // non-ASCII alphabetic
        assert_eq!(to_ascii('→'), '+'); // non-ASCII printable, not alphabetic
        assert_eq!(to_ascii('₁'), '+'); // subscript digit
        assert_eq!(to_ascii('\u{7f}'), '\u{7f}'); // ASCII passes through
    }

    #[test]
    fn identifier_characters() {
        for c in ['x', '_', '0', '-', ':', '\'', '\\', 'λ', '→', '₁'] {
            assert!(is_id_char(c), "{c:?}");
        }
        for c in [' ', '\t', '\n', '(', ')', '{', '}', ';', '@', '.', '"'] {
            assert!(!is_id_char(c), "{c:?}");
        }
    }

    #[test]
    fn identifier_starts() {
        assert_eq!(ident_len("foo bar"), 3);
        assert_eq!(ident_len("_foo"), 4);
        // A bare `_` is not an identifier; it is SymUnderscore.
        assert_eq!(ident_len("_ "), 0);
        // A name can't start with `\x`, so that `\x -> x` is a lambda.
        assert_eq!(ident_len("\\x"), 0);
        // ... but `\+` is fine, `+` being a non-alphabetic identifier char.
        assert_eq!(ident_len("\\+y"), 3);
        // A prime cannot start a name.
        assert_eq!(ident_len("'a'"), 0);
        assert_eq!(ident_len("x'"), 2);
    }

    #[test]
    fn qualified_identifier_lengths() {
        assert_eq!(q_ident_len("A.B.x rest"), 5);
        // A trailing dot is not part of the name.
        assert_eq!(q_ident_len("A.B."), 3);
        assert_eq!(q_ident_len("x..y"), 1);
    }

    /* ------------------------------------------------------------------ */
    /* Identifiers and qualified names                                    */
    /* ------------------------------------------------------------------ */

    #[test]
    fn qualified_names_split_on_dots() {
        assert_eq!(show(&lexe("A.B.x")), "A.B.x");
        match &lexe("A.B.x")[0] {
            TokQId(parts) => {
                assert_eq!(parts.len(), 3);
                // "A." spans columns 1..3, "B." 3..5, "x" 5..6.
                assert_eq!((parts[0].0.start.col, parts[0].0.end.col), (1, 3));
                assert_eq!((parts[1].0.start.col, parts[1].0.end.col), (3, 5));
                assert_eq!((parts[2].0.start.col, parts[2].0.end.col), (5, 6));
            }
            t => panic!("{t:?}"),
        }
        assert_eq!(show(&lexe("x")), "x");
        // `x..y` is `x`, `..`, `y`, not a qualified name.
        assert_eq!(show(&lexe("x..y")), "x SymDotDot y");
        // A trailing dot is a separate token.
        assert_eq!(show(&lexe("A.B.")), "A.B SymDot");
    }

    #[test]
    fn qualified_do_is_a_layout_keyword() {
        let ts = lexe("M.do x");
        assert!(matches!(&ts[0], TokQual_(q) if q.token == crate::parser::tokens::QualifiableToken::QualDo));
        // The virtual open brace follows, exactly as for an unqualified `do`.
        assert!(matches!(ts[1], TokSymbol(SymOpenVirtualBrace, _)));
    }

    #[test]
    fn qualified_idiom_brackets() {
        use crate::parser::tokens::QualifiableToken as Q;
        let ts = lexe("M.(| x |)");
        assert!(matches!(&ts[0], TokQual_(q) if q.token == Q::QualOpenIdiom(false)));
        assert_eq!(show(&lexe("M.(|)")), "qual(QualEmptyIdiom)");
        // Unqualified, these are plain symbols.
        assert_eq!(show(&lexe("(|)")), "SymEmptyIdiomBracket");
        assert_eq!(show(&lexe("(| x |)")), "SymOpenIdiomBracket(false) x SymCloseIdiomBracket(false)");
        // `(|` is only an idiom bracket when followed by whitespace.
        assert_eq!(show(&lexe("(|x")), "SymOpenParen |x");
    }

    #[test]
    fn unicode_identifiers_become_symbols() {
        assert_eq!(show(&lexe("λ x → x")), "SymLambda x SymArrow x");
        assert_eq!(show(&lexe("∀ x")), "KwForall x");
        assert_eq!(show(&lexe("⦃ x ⦄")), "SymDoubleOpenBrace(true) x SymDoubleCloseBrace(true)");
        assert_eq!(show(&lexe("⦇⦈")), "SymEmptyIdiomBracket");
        assert_eq!(show(&lexe("…")), "SymEllipsis");
        // Subscripts and primes are ordinary identifier characters.
        assert_eq!(show(&lexe("x₁ y'")), "x₁ y'");
    }

    #[test]
    fn operators_are_identifiers_but_reserved_symbols_are_not() {
        assert_eq!(show(&lexe("::")), "::");
        assert_eq!(show(&lexe("==")), "==");
        assert_eq!(show(&lexe("->>")), "->>");
        assert_eq!(show(&lexe("_+_")), "_+_");
        assert_eq!(show(&lexe("!")), "!");
        // ... whereas the one-character forms are symbols.
        assert_eq!(show(&lexe(": = ? | \\ @ _")),
            "SymColon SymEqual SymQuestionMark SymBar SymLambda SymAs SymUnderscore");
    }

    /* ------------------------------------------------------------------ */
    /* Reserved symbols                                                   */
    /* ------------------------------------------------------------------ */

    #[test]
    fn every_reserved_symbol() {
        let cases: &[(&str, Symbol)] = &[
            (".", SymDot),
            ("..", SymDotDot),
            ("...", SymEllipsis),
            (";", SymSemi),
            (":", SymColon),
            ("=", SymEqual),
            ("_", SymUnderscore),
            ("?", SymQuestionMark),
            ("|", SymBar),
            ("(", SymOpenParen),
            (")", SymCloseParen),
            ("->", SymArrow),
            ("\\", SymLambda),
            ("@", SymAs),
            ("{", SymOpenBrace),
            ("}", SymCloseBrace),
            ("(|)", SymEmptyIdiomBracket),
            ("|)", SymCloseIdiomBracket(false)),
            ("-}", SymEndComment),
        ];
        for (src, sym) in cases {
            assert_eq!(syms(&lexe(src)), vec![*sym], "{src}");
        }
        // These need a right context.
        assert_eq!(syms(&lexe("(| ")), vec![SymOpenIdiomBracket(false)]);
        assert_eq!(syms(&lexe("{{x")), vec![SymDoubleOpenBrace(false)]);
        // Issue #3962: `{{-` is `{` `{-`... which is an unterminated comment,
        // so check the milder `{{!` instead: not a double brace.
        assert_eq!(syms(&lexe("{{!x!}")), vec![SymOpenBrace, SymQuestionMark]);
        // `}}` is deliberately *not* one token; the parser glues them.
        assert_eq!(syms(&lexe("}}")), vec![SymCloseBrace, SymCloseBrace]);
    }

    #[test]
    fn misplaced_end_comments() {
        // The motivating example from Lexer.x: `f {x-} = x-`.
        assert_eq!(show(&lexe("f {x-} = x-")), "f SymOpenBrace SymEndComment SymEqual x-");
        // The end-comment rule wins over the identifier rule.
        assert_eq!(show(&lexe("foo-}")), "SymEndComment");
        // Even when the `-}` is buried in a run of identifier characters.
        assert_eq!(show(&lexe("foo--}")), "SymEndComment");
    }

    #[test]
    fn holes() {
        assert_eq!(show(&lexe("{! x !}")), "SymQuestionMark");
        // Holes nest.
        assert_eq!(show(&lexe("{! {! !} !}")), "SymQuestionMark");
        assert!(format!("{}", err("{! oops")).contains("Unterminated '{!'"));
    }

    /* ------------------------------------------------------------------ */
    /* Comments                                                           */
    /* ------------------------------------------------------------------ */

    #[test]
    fn block_comments_nest() {
        assert_eq!(show(&lexe("x {- a {- b -} c -} y")), "x y");
        assert_eq!(show(&lexe("{-{-{--}-}-}z")), "z");
        assert!(format!("{}", err("x {- a {- b -}")).contains("Unterminated '{-'"));
    }

    #[test]
    fn line_comments_run_to_the_end_of_the_line() {
        assert_eq!(
            show(&lex("x -- hello\ny")),
            "SymOpenVirtualBrace x SymVirtualSemi y"
        );
        // `-->` is a comment, not an operator: the comment rule matches to the
        // end of the line and comes first.
        assert_eq!(show(&lexe("--> not an operator")), "");
        // ... but only at the start of a token.
        assert_eq!(show(&lexe("x-->y")), "x-->y");
    }

    #[test]
    fn comments_can_be_kept() {
        let flags = ParseFlags {
            keep_comments: true,
        };
        let ts = lex_expression(SrcFile::NONE, "x -- hi\n{- y -}", flags).unwrap();
        let texts: Vec<&str> = ts
            .iter()
            .filter_map(|t| match t {
                TokComment(_, s) => Some(s.as_str()),
                _ => None,
            })
            .collect();
        assert_eq!(texts, vec!["-- hi", "{- y -}"]);
    }

    /* ------------------------------------------------------------------ */
    /* Literals                                                           */
    /* ------------------------------------------------------------------ */

    #[test]
    fn numeric_literals() {
        assert_eq!(show(&lexe("123")), "LitNat(123)");
        assert_eq!(show(&lexe("0x1F")), "LitNat(31)");
        assert_eq!(show(&lexe("0b1011")), "LitNat(11)");
        assert_eq!(show(&lexe("1_000_000")), "LitNat(1000000)");
        assert_eq!(show(&lexe("-42")), "LitNat(-42)");
        assert_eq!(show(&lexe("1.5")), "LitFloat(1.5)");
        assert_eq!(show(&lexe("1e5")), "LitFloat(100000.0)");
        assert_eq!(show(&lexe("-1.5e-3")), "LitFloat(-0.0015)");
        // Digits followed by letters are an identifier, not a number.
        assert_eq!(show(&lexe("123abc")), "123abc");
        assert_eq!(show(&lexe("0xZZ")), "0xZZ");
        // A dotted "float" with a third component is a qualified name.
        assert_eq!(show(&lexe("1.5.2")), "1.5.2");
    }

    /* ------------------------------------------------------------------ */
    /* Keywords                                                           */
    /* ------------------------------------------------------------------ */

    #[test]
    fn keywords_lose_to_longer_identifiers() {
        assert_eq!(show(&lexe("data")), "KwData");
        assert_eq!(show(&lexe("dataX")), "dataX");
        assert_eq!(show(&lexe("data.x")), "data.x");
        assert_eq!(show(&lexe("in")), "KwIn");
        assert_eq!(show(&lexe("inductive")), "KwInductive");
        assert_eq!(show(&lexe("infix infixl infixr")), "KwInfix KwInfixL KwInfixR");
        assert_eq!(show(&lexe("eta-equality")), "KwEta");
        assert_eq!(show(&lexe("no-eta-equality")), "KwNoEta");
        assert_eq!(show(&lexe("quote quoteTerm")), "KwQuote KwQuoteTerm");
    }

    #[test]
    fn to_is_a_keyword_only_in_imp_dir() {
        assert_eq!(show(&lexe("to")), "to");
        let mut lx = Lexer::new_expression(SrcFile::NONE, "to z", ParseFlags::DEFAULT);
        lx.state.push_lex_state(IMP_DIR);
        assert!(matches!(lx.next_token().unwrap(), TokKeyword(KwTo, _)));
        // `endWith` popped imp_dir_ again.
        assert_eq!(lx.state.current_lex_state(), NORMAL);

        // Issue #782: `toz` must not lex as `to` followed by `z`.
        let mut lx = Lexer::new_expression(SrcFile::NONE, "toz", ParseFlags::DEFAULT);
        lx.state.push_lex_state(IMP_DIR);
        assert!(matches!(lx.next_token().unwrap(), TokId(_, s) if s.as_str() == "toz"));
    }

    /* ------------------------------------------------------------------ */
    /* Pragmas                                                            */
    /* ------------------------------------------------------------------ */

    #[test]
    fn pragmas() {
        assert_eq!(
            show(&lexe("{-# OPTIONS --safe #-}")),
            "SymOpenPragma KwOPTIONS str(--safe) SymClosePragma"
        );
        assert_eq!(
            show(&lexe("{-# BUILTIN NATURAL Nat #-}")),
            "SymOpenPragma KwBUILTIN str(NATURAL) str(Nat) SymClosePragma"
        );
        // Layout is not processed inside a pragma: the newline is whitespace.
        assert_eq!(
            show(&lexe("{-# OPTIONS\n  --safe #-}")),
            "SymOpenPragma KwOPTIONS str(--safe) SymClosePragma"
        );
        // A word that merely starts with a keyword is a string, not a keyword.
        assert_eq!(
            show(&lexe("{-# INJECTIVE_FOR_INFERENCE #-}")),
            "SymOpenPragma KwINJECTIVE_FOR_INFERENCE SymClosePragma"
        );
        assert_eq!(
            show(&lexe("{-# OPTIONSX #-}")),
            "SymOpenPragma str(OPTIONSX) SymClosePragma"
        );
    }

    #[test]
    fn compile_pragmas_switch_to_the_fpragma_state() {
        // In fpragma_, `OPTIONS` is not a keyword any more.
        assert_eq!(
            show(&lexe("{-# COMPILE GHC OPTIONS #-}")),
            "SymOpenPragma KwCOMPILE str(GHC) str(OPTIONS) SymClosePragma"
        );
        assert_eq!(
            show(&lexe("{-# FOREIGN GHC import Data.List #-}")),
            "SymOpenPragma KwFOREIGN str(GHC) str(import) str(Data.List) SymClosePragma"
        );
    }

    /* ------------------------------------------------------------------ */
    /* Layout                                                             */
    /* ------------------------------------------------------------------ */

    #[test]
    fn a_module_with_declarations_at_column_one() {
        // The top-level layout block opens before the first token, and each
        // declaration at column 1 gets a virtual semicolon.
        let ts = lex("postulate\n  A : Set\nB : Set\n");
        assert_eq!(
            show(&ts),
            "SymOpenVirtualBrace KwPostulate SymOpenVirtualBrace A SymColon Set \
             SymCloseVirtualBrace SymVirtualSemi B SymColon Set"
        );
    }

    #[test]
    fn nested_where_blocks() {
        let ts = lex("f = a\n  where\n    g = b\n      where\n        h = c\nk = d\n");
        // Two nested blocks open and both close when `k` appears at column 1.
        assert_eq!(
            show(&ts),
            "SymOpenVirtualBrace f SymEqual a KwWhere SymOpenVirtualBrace g SymEqual b \
             KwWhere SymOpenVirtualBrace h SymEqual c SymCloseVirtualBrace \
             SymCloseVirtualBrace SymVirtualSemi k SymEqual d"
        );
    }

    #[test]
    fn let_in_does_not_close_the_block() {
        // The lexer emits no virtual close brace before `in`: it cannot know
        // that the block ends there, so the parser closes it on the parse
        // error.  (Parser.y: `close : vclose | error {% popBlock }`.)
        assert_eq!(
            show(&lexe("let x = 1 in x")),
            "KwLet SymOpenVirtualBrace x SymEqual LitNat(1) KwIn x"
        );
    }

    #[test]
    fn do_blocks_lay_out() {
        assert_eq!(
            show(&lexe("do x\n   y")),
            "KwDo SymOpenVirtualBrace x SymVirtualSemi y"
        );
    }

    #[test]
    fn an_empty_layout_block_is_opened_and_closed_at_once() {
        // The classic example from Lexer.x: the second line is not part of the
        // `where`, so an empty block `{}` is inserted.
        let ts = lex("data Empty : Set where\nfoo : Empty\n");
        assert_eq!(
            show(&ts),
            "SymOpenVirtualBrace KwData Empty SymColon Set KwWhere SymOpenVirtualBrace \
             SymCloseVirtualBrace SymVirtualSemi foo SymColon Empty"
        );
    }

    #[test]
    fn layout_keywords_stack_on_one_line() {
        // Issue #1145.  `private module M where` opens three blocks, the first
        // two only tentatively.
        let ts = lex("private module M where\n  postulate A : Set\n");
        assert_eq!(
            show(&ts),
            "SymOpenVirtualBrace KwPrivate SymOpenVirtualBrace KwModule M KwWhere \
             SymOpenVirtualBrace KwPostulate SymOpenVirtualBrace A SymColon Set"
        );
    }

    #[test]
    fn a_comment_confirms_the_layout() {
        // `confirmLayout` runs on line comments too, so a comment line between
        // declarations does not disturb the offside rule.
        assert_eq!(
            show(&lex("a = 1\n-- note\nb = 2\n")),
            "SymOpenVirtualBrace a SymEqual LitNat(1) SymVirtualSemi b SymEqual LitNat(2)"
        );
    }

    #[test]
    fn lex_one_token_sees_only_the_first_token() {
        // What `mkName`'s `isValidId` does: re-lex a name part with a trailing
        // space and check that a single identifier comes back.
        assert!(matches!(lex_one_token("foo ").unwrap(), TokId(..)));
        assert!(matches!(lex_one_token("A.foo ").unwrap(), TokQId(..)));
        assert!(matches!(lex_one_token(" ").unwrap(), TokEOF(_)));
        assert!(matches!(
            lex_one_token("where ").unwrap(),
            TokKeyword(KwWhere, _)
        ));
    }

    #[test]
    fn a_realistic_module() {
        // Everything at once: a pragma, a module header, nested layout, a line
        // comment, a hole, literals, unicode and qualified names.
        let src = concat!(
            "{-# OPTIONS --cubical #-}\n",
            "module Demo where\n",
            "\n",
            "open import Agda.Primitive using (Level) renaming (lsuc to lsuc\u{27})\n",
            "\n",
            "-- A definition.\n",
            "f : (A : Set) \u{2192} A \u{2192} A\n",
            "f A x = g x\n",
            "  where\n",
            "    g : A \u{2192} A\n",
            "    g y = {! y !}\n",
            "\n",
            "n\u{2081} = 0x1F\n",
        );
        let ts = lex_file(SrcFile::NONE, src, ParseFlags::DEFAULT).unwrap();
        assert_eq!(
            show(&ts),
            // Note the `{} ;` after the header's `where`: the declarations that
            // follow are at column 1, which is *not* to the right of the
            // top-level layout column, so the module's block is lexed as empty
            // and the declarations land in the top-level block.  That is
            // upstream behaviour, and it is why `Parser.y` has
            // `figureOutTopLevelModule` to move them back inside.
            "SymOpenVirtualBrace SymOpenPragma KwOPTIONS str(--cubical) SymClosePragma \
             SymVirtualSemi KwModule Demo KwWhere SymOpenVirtualBrace SymCloseVirtualBrace \
             SymVirtualSemi KwOpen KwImport Agda.Primitive KwUsing SymOpenParen Level \
             SymCloseParen KwRenaming SymOpenParen lsuc to lsuc\u{27} SymCloseParen \
             SymVirtualSemi f SymColon SymOpenParen A SymColon Set SymCloseParen SymArrow A \
             SymArrow A SymVirtualSemi f A x SymEqual g x KwWhere SymOpenVirtualBrace g \
             SymColon A SymArrow A SymVirtualSemi g y SymEqual SymQuestionMark \
             SymCloseVirtualBrace SymVirtualSemi n\u{2081} SymEqual LitNat(31) EOF"
        );
    }

    #[test]
    fn tabs_are_a_lexical_error() {
        let e = err("x\ty");
        assert!(format!("{e}").contains("replace tabs with spaces"), "{e}");
    }
}

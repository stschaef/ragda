//! Mirrors `Agda.Syntax.Parser.Monad`, and the state part of
//! `Agda.Syntax.Parser.Alex`.
//!
//! Everything the lexer and the parser need lives in [`ParseState`]: the
//! remaining input, the layout-context stack, the lexer start-code stack, the
//! parse flags, the accumulated warnings and the open-bracket stack.
//!
//! # Deviation from the Haskell original
//!
//! * **No monad transformer stack.**  Upstream, `Parser` is
//!   `StateT ParseState (Either ParseError)`, and every lexer action is a
//!   `newtype LexAction r = LexAction (AlexInput -> AlexInput -> Int -> Parser r)`
//!   with its own `Functor`/`Applicative`/`Monad`/`MonadState` instances.  Here
//!   `ParseState` is a plain struct and the actions are `&mut self` methods
//!   returning `Result<_, ParseError>`.  The behaviour is identical — `StateT s
//!   (Either e)` *is* "mutate the state, or bail out with an error" — but there
//!   is no closure allocation per action, no dictionary passing, and the borrow
//!   checker enforces the single-threading of the state that the `StateT` was
//!   only conventionally providing.
//!
//! * **The input is a `&str` plus a byte offset**, not a `String` cursor that is
//!   repeatedly `take`n and `drop`ped.  Upstream `parseInp :: String` relies on
//!   sharing the tail of a cons list; slicing the original buffer is the direct
//!   equivalent, is `O(1)`, and never copies.  `Position::pos` still counts
//!   *characters* from 1, exactly as `movePos` does, so ranges are unchanged;
//!   the byte offset is bookkeeping that never escapes.
//!
//! * `AlexInput` becomes [`LexInput`] and drops the `lexSrcFile` field: the
//!   source file is fixed for the whole parse and lives in the [`ParseState`].
//!   `alexGetByte`, the trick that squeezes Unicode into the bytes Alex 3 can
//!   handle, has no counterpart at all; see
//!   [`crate::parser::lexer`] for what replaces it.
//!
//! * `LayoutContext` is a `Vec` whose **last** element is the innermost block,
//!   where the Haskell list has the innermost block at its *head*.  Pushing and
//!   popping are then amortised `O(1)` without allocating a cons cell, and
//!   `confirmedLayoutColumn` walks backwards instead of forwards.  Every
//!   function in [`crate::parser::layout`] is written against this convention.
//!
//! * `parseWarnings` is kept in order of occurrence rather than reversed;
//!   pushing onto the end of a `Vec` is already `O(1)`, so the upstream trick of
//!   accumulating in reverse buys nothing.
//!
//! * `ParseError::ReadFileError` stores the `IOError`'s rendering rather than
//!   the error itself, because `std::io::Error` is neither `Clone` nor `PartialEq`
//!   and the value is only ever printed.  Its `errPath :: RangeFile` becomes a
//!   [`SrcFile`] handle, whose [`SrcFile::NONE`] is exactly the "empty" file
//!   that `killRange` installs upstream.
//!
//! * `parseAttributes` is omitted until `Agda.Syntax.Concrete.Attribute` is
//!   ported; nothing in the lexer touches it.  Likewise `parseWarningName`
//!   returns a `&'static str` rather than an `Agda.Interaction.Options.Warnings`
//!   `WarningName`, which lives in a crate that does not exist yet.

use crate::parser::tokens::{Keyword, QualifiableToken, Symbol, Token};
use crate::position::{HasRange, Interval, Position, PositionWithFile, Range, SrcFile};

/* -------------------------------------------------------------------------- */
/* Lexer start codes                                                          */
/* -------------------------------------------------------------------------- */

/// For context-sensitive lexing Alex provides what its documentation calls
/// *start codes*.  It is really an integer representing the state of the lexer,
/// so we call it `LexState` instead.
///
/// The values themselves are in [`crate::parser::lexer`].
pub type LexState = u32;

/* -------------------------------------------------------------------------- */
/* Layout                                                                     */
/* -------------------------------------------------------------------------- */

/// A (layout) column.
pub type Column = u32;

/// Status of a layout column (see Agda issue #1145).
///
/// A layout column is `Tentative` until we encounter a new line.  This allows
/// stacking of layout keywords on one line.
///
/// Inside a [`LayoutContext`] the sequence of `Confirmed` columns needs to be
/// strictly increasing.  `Tentative` columns between `Confirmed` columns need to
/// be strictly increasing as well.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayoutStatus {
    /// The token defining the layout column was on the same line as the layout
    /// keyword and we have not seen a new line yet.
    Tentative,
    /// We have seen a new line since the layout keyword and the layout column
    /// has not been superseded by a smaller column.
    Confirmed,
}

/// Layout at the specified [`Column`], introduced by the given [`Keyword`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LayoutBlock {
    pub keyword: Keyword,
    pub status: LayoutStatus,
    pub column: Column,
}

/// The stack of layout blocks; the **last** element is the innermost block.
///
/// When we encounter a layout keyword we push a `Tentative` block once the
/// column is known; see [`crate::parser::layout`].
pub type LayoutContext = Vec<LayoutBlock>;

/* -------------------------------------------------------------------------- */
/* Brackets                                                                   */
/* -------------------------------------------------------------------------- */

/// Information about an opening unicode-able bracket, needed to parse its
/// closing delimiter correctly.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OpenBracket {
    /// An opening idiom bracket.
    OpenIdiomBracket {
        /// `true` if the user wrote `⦇`.
        unicode: bool,
        /// Position of the opening bracket.
        interval: Interval,
    },
    /// An opening double brace.
    OpenDoubleBrace {
        /// `true` if the user wrote `⦃`.
        unicode: bool,
        /// Position of the opening bracket.
        interval: Interval,
    },
}

impl OpenBracket {
    pub fn unicode(self) -> bool {
        match self {
            OpenBracket::OpenIdiomBracket { unicode, .. }
            | OpenBracket::OpenDoubleBrace { unicode, .. } => unicode,
        }
    }

    pub fn interval(self) -> Interval {
        match self {
            OpenBracket::OpenIdiomBracket { interval, .. }
            | OpenBracket::OpenDoubleBrace { interval, .. } => interval,
        }
    }

    /// The name and the ASCII/unicode delimiters, used by the
    /// `MismatchedBrackets` warning message.
    pub fn delimiters(self) -> (&'static str, &'static str, &'static str) {
        match self {
            OpenBracket::OpenIdiomBracket { unicode: true, .. } => ("Idiom brackets", "⦇", "⦈"),
            OpenBracket::OpenIdiomBracket { unicode: false, .. } => ("Idiom brackets", "(|", "|)"),
            OpenBracket::OpenDoubleBrace { unicode: true, .. } => ("Double braces", "⦃", "⦄"),
            OpenBracket::OpenDoubleBrace { unicode: false, .. } => ("Double braces", "{{", "}}"),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Flags                                                                      */
/* -------------------------------------------------------------------------- */

/// Parser flags.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct ParseFlags {
    /// Should comment tokens be returned by the lexer?
    pub keep_comments: bool,
}

impl ParseFlags {
    /// `defaultParseFlags`.
    pub const DEFAULT: ParseFlags = ParseFlags {
        keep_comments: false,
    };
}

/* -------------------------------------------------------------------------- */
/* Errors and warnings                                                        */
/* -------------------------------------------------------------------------- */

/// Parse errors: what you get if parsing fails.
#[derive(Clone, PartialEq, Debug)]
pub enum ParseError {
    /// Errors that arise at a specific position in the file.
    ParseError {
        /// Where the error occurred.  `None` after [`ParseError::kill_range`].
        pos: Option<PositionWithFile>,
        /// The remaining input.
        input: String,
        /// The previous token.
        prev_token: String,
        /// Hopefully an explanation of what happened.
        msg: String,
    },
    /// Parse errors that concern a range in a file.
    OverlappingTokensError {
        /// The range of the bigger overlapping token.
        range: Range,
    },
    /// Parse errors that concern a whole file.
    InvalidExtensionError {
        /// The file which the error concerns; [`SrcFile::NONE`] after
        /// [`ParseError::kill_range`].
        path: SrcFile,
        valid_exts: Vec<String>,
    },
    ReadFileError {
        path: SrcFile,
        /// The rendering of the underlying `IOError`; see the module note.
        io_error: String,
    },
}

impl ParseError {
    /// `killRange`.
    pub fn kill_range(self) -> ParseError {
        match self {
            ParseError::ParseError {
                input,
                prev_token,
                msg,
                ..
            } => ParseError::ParseError {
                pos: None,
                input,
                prev_token,
                msg,
            },
            ParseError::OverlappingTokensError { .. } => ParseError::OverlappingTokensError {
                range: Range::None,
            },
            ParseError::InvalidExtensionError { valid_exts, .. } => {
                ParseError::InvalidExtensionError {
                    path: SrcFile::NONE,
                    valid_exts,
                }
            }
            ParseError::ReadFileError { io_error, .. } => ParseError::ReadFileError {
                path: SrcFile::NONE,
                io_error,
            },
        }
    }
}

impl HasRange for ParseError {
    fn range(&self) -> Range {
        match self {
            ParseError::ParseError { pos: None, .. } => Range::None,
            ParseError::ParseError { pos: Some(p), .. } => {
                Range::from_positions(p.file, p.position, p.position)
            }
            ParseError::OverlappingTokensError { range } => range.clone(),
            ParseError::InvalidExtensionError { path, .. }
            | ParseError::ReadFileError { path, .. } => {
                if path.is_none() {
                    Range::None
                } else {
                    Range::beginning_of_file(*path)
                }
            }
        }
    }
}

/// Renders as `pretty` does upstream.
impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseError::ParseError {
                pos,
                input,
                prev_token,
                msg,
            } => {
                if let Some(p) = pos {
                    write!(f, "{p}: ")?;
                }
                writeln!(f, "error: [ParseError]")?;
                if !msg.is_empty() {
                    write!(f, "{msg}")
                } else {
                    // Happy errors have no message, so print the context instead.
                    let cut = input
                        .char_indices()
                        .nth(30)
                        .map_or(input.len(), |(i, _)| i);
                    // `sep [text $ errPrevToken ++ "<ERROR>", text $ take 30 errInput ++ "..."]`.
                    use crate::common::pretty::{render, sep, text};
                    let d: crate::common::pretty::Doc = sep([
                        text(format!("{prev_token}<ERROR>")),
                        text(format!("{}...", &input[..cut])),
                    ]);
                    write!(f, "{}", render(&d))
                }
            }
            ParseError::OverlappingTokensError { range } => {
                if !range.is_none() {
                    write!(f, "{range}: ")?;
                }
                write!(
                    f,
                    "error: [OverlappingTokensError]\nMulti-line comment spans one or more literate text blocks."
                )
            }
            ParseError::InvalidExtensionError { path, valid_exts } => {
                if let Some(p) = path.path() {
                    write!(f, "{p}: ")?;
                }
                write!(
                    f,
                    "error: [InvalidExtensionError]\nUnsupported extension.\nSupported extensions are: {}",
                    valid_exts.join(", ")
                )
            }
            ParseError::ReadFileError { path, io_error } => {
                if let Some(p) = path.path() {
                    writeln!(f, "Cannot read file {p}")?;
                }
                write!(f, "Error: {io_error}")
            }
        }
    }
}

impl std::error::Error for ParseError {}

/// Warnings for parsing.
///
/// `Eq` as well as `PartialEq` because `ScopeWarning::Parse` wraps this and
/// that enum is `Eq`; every payload here (`Range`, `String`, `OpenBracket`)
/// already is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ParseWarning {
    /// A multi-line comment spanning one or more literate text blocks; the
    /// range is that of the bigger overlapping token.
    OverlappingTokensWarning { range: Range },
    /// The `String` is the error message.
    MisplacedAttributes(Range, String),
    /// Unknown polarity, ignored.
    UnknownPolarity(Range, String),
    /// Unknown attribute, ignored.  The `Range` includes the `@`, the `String`
    /// does not.
    UnknownAttribute(Range, String),
    /// Unsupported attribute.
    UnsupportedAttribute(Range, Option<String>),
    /// Multiple attributes.
    MultipleAttributes(Range, Option<String>),
    /// The closing bracket (at the `Range`) was closed with a unicode-ness that
    /// does not match that of the [`OpenBracket`].
    MismatchedBrackets(Range, OpenBracket),
}

impl ParseWarning {
    /// `parseWarningName`.  See the module note on why this is a string.
    pub fn warning_name(&self) -> &'static str {
        match self {
            ParseWarning::OverlappingTokensWarning { .. } => "OverlappingTokensWarning",
            ParseWarning::MisplacedAttributes(..) => "MisplacedAttributes",
            ParseWarning::UnknownPolarity(..) => "UnknownPolarity",
            ParseWarning::UnknownAttribute(..) => "UnknownAttribute",
            ParseWarning::UnsupportedAttribute(..) => "UnsupportedAttribute",
            ParseWarning::MultipleAttributes(..) => "MultipleAttributes",
            ParseWarning::MismatchedBrackets(..) => "MismatchedBrackets",
        }
    }
}

impl HasRange for ParseWarning {
    fn range(&self) -> Range {
        match self {
            ParseWarning::OverlappingTokensWarning { range } => range.clone(),
            ParseWarning::MisplacedAttributes(r, _)
            | ParseWarning::UnknownPolarity(r, _)
            | ParseWarning::UnknownAttribute(r, _)
            | ParseWarning::UnsupportedAttribute(r, _)
            | ParseWarning::MultipleAttributes(r, _)
            | ParseWarning::MismatchedBrackets(r, _) => r.clone(),
        }
    }
}

/// Does not include printing of the range, as upstream.
impl std::fmt::Display for ParseWarning {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ParseWarning::OverlappingTokensWarning { .. } => {
                write!(f, "Multi-line comment spans one or more literate text blocks.")
            }
            ParseWarning::MisplacedAttributes(_, s) => write!(f, "{s}"),
            ParseWarning::UnknownPolarity(_, s) => {
                // `"Replacing unknown polarity" <+> text s <+> "by" <+> pretty Mixed`
                // (`Parser/Monad.hs:377`); `pretty Mixed` is `*`
                // (`test/Succeed/InvalidPolarity.warn`).
                write!(f, "Replacing unknown polarity {s} by *")
            }
            ParseWarning::UnknownAttribute(_, s) => write!(f, "Ignoring unknown attribute: @{s}"),
            ParseWarning::UnsupportedAttribute(_, ms) => match ms {
                None => write!(f, "Attributes are not supported here."),
                Some(s) => write!(f, "{s} attributes are not supported here."),
            },
            ParseWarning::MultipleAttributes(_, ms) => match ms {
                None => write!(f, "Multiple attributes (ignored)."),
                Some(s) => write!(f, "Multiple {s} attributes (ignored)."),
            },
            ParseWarning::MismatchedBrackets(_, brk) => {
                let (nm, op, cl) = brk.delimiters();
                write!(f, "{nm} opened with `{op}` must be closed with `{cl}`.")
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* The lexer's view of the input                                              */
/* -------------------------------------------------------------------------- */

/// What the lexer manipulates: `AlexInput`, minus the source file.
///
/// A `LexInput` is a *position in the buffer*; it is `Copy`, so speculative
/// look-ahead is a matter of keeping an extra one around and either storing it
/// back or throwing it away.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LexInput {
    /// Current position.  `lexPos`.
    pub pos: Position,
    /// Byte offset into the buffer.  See the module note.
    pub offset: usize,
    /// Previously read character.  `lexPrevChar`; Alex needs it for patterns
    /// with a left context.
    pub prev_char: char,
}

/* -------------------------------------------------------------------------- */
/* The parser state                                                           */
/* -------------------------------------------------------------------------- */

/// `ParseState`: everything the parser and the lexer could ever need.
#[derive(Clone, Debug)]
pub struct ParseState<'a> {
    /// The file being parsed.
    pub src_file: SrcFile,
    /// Position at the current input location.
    pub pos: Position,
    /// Position of the last token.
    pub last_pos: Position,
    /// The whole input.  The *remaining* input is `&input[offset..]`.
    pub input: &'a str,
    /// Byte offset of [`ParseState::pos`] into [`ParseState::input`].
    pub offset: usize,
    /// The character before the remaining input.
    pub prev_char: char,
    /// The previous token.
    pub prev_token: String,
    /// The stack of layout blocks; innermost last.
    pub layout: LayoutContext,
    /// The status of the coming layout block.
    pub lay_status: LayoutStatus,
    /// The keyword for the coming layout block.
    pub lay_kw: Keyword,
    /// The state of the lexer.  States nest, so this is a stack; the **last**
    /// element is the current start code.
    pub lex_state: Vec<LexState>,
    /// Parametrization of the parser.
    pub flags: ParseFlags,
    /// Warnings, in order of occurrence.
    pub warnings: Vec<ParseWarning>,
    /// Stack of open unicode/ASCII brackets.
    pub brackets: Vec<OpenBracket>,
}

impl<'a> ParseState<'a> {
    /// `initStatePos`.
    ///
    /// `lex_state` is given innermost-last, so `parseFileFromString`'s
    /// `layoutLexState = [layout, normal]` is written
    /// `vec![lexer::NORMAL, lexer::LAYOUT]`.
    pub fn new_at(
        pos: PositionWithFile,
        flags: ParseFlags,
        input: &'a str,
        lex_state: Vec<LexState>,
    ) -> ParseState<'a> {
        ParseState {
            src_file: pos.file,
            pos: pos.position,
            last_pos: pos.position,
            input,
            offset: 0,
            prev_char: '\n',
            prev_token: String::new(),
            // The first block will be from the top-level layout.
            layout: Vec::new(),
            // For the to-be-determined column of the top-level layout.
            lay_status: LayoutStatus::Confirmed,
            // Layout keyword for the top-level layout.  Does not mean that the
            // top-level block is a mutual block; it is just there for better
            // errors on stray `constructor` declarations.
            lay_kw: Keyword::KwMutual,
            lex_state,
            flags,
            warnings: Vec::new(),
            brackets: Vec::new(),
        }
    }

    /// `initState`: start at the beginning of the given file.
    pub fn new(
        file: SrcFile,
        flags: ParseFlags,
        input: &'a str,
        lex_state: Vec<LexState>,
    ) -> ParseState<'a> {
        ParseState::new_at(
            PositionWithFile {
                file,
                position: Position::START,
            },
            flags,
            input,
            lex_state,
        )
    }

    /* ---------------------------------------------------------------- */
    /* The input                                                        */
    /* ---------------------------------------------------------------- */

    /// The remaining input.  `parseInp`.
    pub fn rest(&self) -> &'a str {
        &self.input[self.offset..]
    }

    /// The remaining input as seen from an arbitrary look-ahead point.
    pub fn rest_from(&self, inp: LexInput) -> &'a str {
        &self.input[inp.offset..]
    }

    /// `getLexInput`.
    pub fn lex_input(&self) -> LexInput {
        LexInput {
            pos: self.pos,
            offset: self.offset,
            prev_char: self.prev_char,
        }
    }

    /// `setLexInput`.
    pub fn set_lex_input(&mut self, inp: LexInput) {
        self.pos = inp.pos;
        self.offset = inp.offset;
        self.prev_char = inp.prev_char;
    }

    /// `alexGetChar`: the next character and the input after it.
    pub fn next_char(&self, inp: LexInput) -> Option<(char, LexInput)> {
        let c = self.rest_from(inp).chars().next()?;
        Some((
            c,
            LexInput {
                pos: inp.pos.move_by(c),
                offset: inp.offset + c.len_utf8(),
                prev_char: c,
            },
        ))
    }

    /// Advance a [`LexInput`] over `n_bytes` bytes of input.
    ///
    /// `n_bytes` must land on a character boundary; every caller derives it
    /// from a scan of the same buffer.
    pub fn advanced(&self, inp: LexInput, n_bytes: usize) -> LexInput {
        let s = &self.input[inp.offset..inp.offset + n_bytes];
        LexInput {
            pos: inp.pos.move_by_str(s),
            offset: inp.offset + n_bytes,
            prev_char: s.chars().next_back().unwrap_or(inp.prev_char),
        }
    }

    /* ---------------------------------------------------------------- */
    /* Positions                                                        */
    /* ---------------------------------------------------------------- */

    /// `setParsePos`.
    pub fn set_parse_pos(&mut self, p: Position) {
        self.pos = p;
    }

    /// `setLastPos`.
    pub fn set_last_pos(&mut self, p: Position) {
        self.last_pos = p;
    }

    /// `setPrevToken`.
    pub fn set_prev_token(&mut self, t: &str) {
        self.prev_token.clear();
        self.prev_token.push_str(t);
    }

    /// `getParseInterval`: between the last position and the current position.
    pub fn parse_interval(&self) -> Interval {
        Interval::from_positions(self.last_pos, self.pos)
    }

    /// A zero-width interval at `p`.  `posToInterval f p p`.
    pub fn point_interval(&self, p: Position) -> Interval {
        Interval::new(p, p)
    }

    /// The range of a token in *this* file.
    ///
    /// Tokens carry a file-less [`Interval`] (see [`crate::parser::tokens`]),
    /// so this is what stands in for the upstream `HasRange Token` instance
    /// where the file matters.
    pub fn token_range(&self, t: &Token) -> Range {
        Range::from_intervals(self.src_file, t.range().intervals().to_vec())
    }

    /* ---------------------------------------------------------------- */
    /* Lexer states                                                     */
    /* ---------------------------------------------------------------- */

    /// `getLexState`.  Innermost start code last.
    pub fn lex_states(&self) -> &[LexState] {
        &self.lex_state
    }

    /// The current start code, i.e. `head` of the Haskell `parseLexState`.
    ///
    /// The stack is never empty: `initState` is always given at least one
    /// state, and [`ParseState::pop_lex_state`] is only ever called after a
    /// matching push.  Upstream this is an `__IMPOSSIBLE__`.
    pub fn current_lex_state(&self) -> LexState {
        *self
            .lex_state
            .last()
            .expect("the lexer start-code stack is never empty")
    }

    /// `pushLexState`.
    pub fn push_lex_state(&mut self, s: LexState) {
        self.lex_state.push(s);
    }

    /// `popLexState`.
    pub fn pop_lex_state(&mut self) {
        self.lex_state
            .pop()
            .expect("the lexer start-code stack is never empty");
    }

    /// `inState`: is the given start code somewhere on the stack?
    pub fn in_state(&self, s: LexState) -> bool {
        self.lex_state.contains(&s)
    }

    /// `getParseFlags`.
    pub fn parse_flags(&self) -> ParseFlags {
        self.flags
    }

    /* ---------------------------------------------------------------- */
    /* Layout                                                           */
    /* ---------------------------------------------------------------- */

    /// `getContext`.
    pub fn context(&self) -> &LayoutContext {
        &self.layout
    }

    /// `setContext`.
    pub fn set_context(&mut self, ctx: LayoutContext) {
        self.layout = ctx;
    }

    /// `topBlock`: the innermost layout block.
    pub fn top_block(&self) -> Option<LayoutBlock> {
        self.layout.last().copied()
    }

    /// `popBlock`.
    pub fn pop_block(&mut self) -> Result<(), ParseError> {
        match self.layout.pop() {
            Some(_) => Ok(()),
            None => Err(self.parse_error("There is no layout block to close at this point.")),
        }
    }

    /// `pushBlock`.
    pub fn push_block(&mut self, b: LayoutBlock) {
        self.layout.push(b);
    }

    /// `resetLayoutStatus`: when we see a layout keyword, by default we expect
    /// a `Tentative` block.
    pub fn reset_layout_status(&mut self) {
        self.lay_status = LayoutStatus::Tentative;
    }

    /* ---------------------------------------------------------------- */
    /* Brackets                                                         */
    /* ---------------------------------------------------------------- */

    /// `openBracket`: push the [`OpenBracket`] corresponding to an opening
    /// token.
    ///
    /// Returns `None` for a token that is not an opening bracket; upstream that
    /// case is `__IMPOSSIBLE__` because the parser only calls this for the
    /// three tokens below.
    pub fn open_bracket(&mut self, tok: &Token) -> Option<Range> {
        let brk = match tok {
            Token::TokSymbol(Symbol::SymOpenIdiomBracket(u), i) => OpenBracket::OpenIdiomBracket {
                unicode: *u,
                interval: *i,
            },
            Token::TokSymbol(Symbol::SymDoubleOpenBrace(u), i) => OpenBracket::OpenDoubleBrace {
                unicode: *u,
                interval: *i,
            },
            Token::TokQual_(q) => match q.token {
                QualifiableToken::QualOpenIdiom(u) => OpenBracket::OpenIdiomBracket {
                    unicode: u,
                    interval: q.keyword,
                },
                _ => return None,
            },
            _ => return None,
        };
        let r = Range::interval(self.src_file, brk.interval());
        self.brackets.push(brk);
        Some(r)
    }

    /// `closeBracket`: pop an [`OpenBracket`], warning with
    /// [`ParseWarning::MismatchedBrackets`] if the closing token's unicode-ness
    /// does not match the opening one's.
    ///
    /// As upstream, this is only called by the parser when it is already
    /// expecting a closing delimiter of the right kind; the `None` cases are
    /// `__IMPOSSIBLE__` there.
    pub fn close_bracket(&mut self, tok: &Token) -> Option<Range> {
        let (sym, ivl) = match tok {
            Token::TokSymbol(s, i) => (*s, *i),
            _ => return None,
        };
        let rng = Range::interval(self.src_file, ivl);
        let open = *self.brackets.last()?;
        let closing_unicode = match (open, sym) {
            (OpenBracket::OpenIdiomBracket { .. }, Symbol::SymCloseIdiomBracket(u)) => u,
            (OpenBracket::OpenDoubleBrace { .. }, Symbol::SymDoubleCloseBrace(u)) => u,
            _ => return None,
        };
        if open.unicode() != closing_unicode {
            self.parse_warning(ParseWarning::MismatchedBrackets(rng.clone(), open));
        }
        self.brackets.pop();
        Some(rng)
    }

    /* ---------------------------------------------------------------- */
    /* Errors and warnings                                              */
    /* ---------------------------------------------------------------- */

    /// `parseWarning`: record a warning.
    pub fn parse_warning(&mut self, w: ParseWarning) {
        self.warnings.push(w);
    }

    /// `parseError`: an error at the position of the last token.
    pub fn parse_error(&self, msg: impl Into<String>) -> ParseError {
        ParseError::ParseError {
            pos: Some(PositionWithFile {
                file: self.src_file,
                position: self.last_pos,
            }),
            input: self.rest().to_owned(),
            prev_token: self.prev_token.clone(),
            msg: msg.into(),
        }
    }

    /// `parseErrorAt`: fake a parse error at the specified position.
    ///
    /// Used, for instance, when lexing nested comments, which when failing will
    /// always fail at the end of the file; a more informative position is the
    /// beginning of the failing comment.
    pub fn parse_error_at(&mut self, p: Position, msg: impl Into<String>) -> ParseError {
        self.set_last_pos(p);
        self.parse_error(msg)
    }

    /// `parseError'`: use `parse_error_at` or `parse_error` as appropriate.
    pub fn parse_error_maybe_at(
        &mut self,
        p: Option<Position>,
        msg: impl Into<String>,
    ) -> ParseError {
        match p {
            None => self.parse_error(msg),
            Some(p) => self.parse_error_at(p, msg),
        }
    }

    /// `parseErrorRange`: report a parse error at the beginning of the range.
    pub fn parse_error_range<R: HasRange + ?Sized>(
        &mut self,
        r: &R,
        msg: impl Into<String>,
    ) -> ParseError {
        let p = r.range().start();
        self.parse_error_maybe_at(p, msg)
    }

    /// `lexError`: an error at the *current* position.
    ///
    /// For lexical errors we want to report the current position as the site of
    /// the error, whereas for parse errors the previous position is the
    /// interesting one (it is the position of the token we just lexed).
    pub fn lex_error(&mut self, msg: impl Into<String>) -> ParseError {
        let p = self.pos;
        self.parse_error_at(p, msg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn state(input: &str) -> ParseState<'_> {
        ParseState::new(SrcFile::NONE, ParseFlags::DEFAULT, input, vec![0])
    }

    #[test]
    fn initial_state_matches_init_state_pos() {
        let s = state("hello");
        assert_eq!(s.pos, Position::START);
        assert_eq!(s.last_pos, Position::START);
        assert_eq!(s.prev_char, '\n');
        assert!(s.layout.is_empty());
        assert_eq!(s.lay_status, LayoutStatus::Confirmed);
        assert_eq!(s.lay_kw, Keyword::KwMutual);
        assert_eq!(s.rest(), "hello");
    }

    #[test]
    fn advancing_counts_characters_not_bytes() {
        let s = state("λx");
        let inp = s.lex_input();
        let adv = s.advanced(inp, 'λ'.len_utf8());
        // One *character* consumed, two bytes.
        assert_eq!(adv.pos.pos, 2);
        assert_eq!(adv.pos.col, 2);
        assert_eq!(adv.offset, 2);
        assert_eq!(adv.prev_char, 'λ');
        assert_eq!(s.rest_from(adv), "x");
    }

    #[test]
    fn next_char_is_alex_get_char() {
        let s = state("a\nb");
        let (c, i1) = s.next_char(s.lex_input()).unwrap();
        assert_eq!(c, 'a');
        let (c, i2) = s.next_char(i1).unwrap();
        assert_eq!(c, '\n');
        assert_eq!(i2.pos.line, 2);
        assert_eq!(i2.pos.col, 1);
        let (c, i3) = s.next_char(i2).unwrap();
        assert_eq!(c, 'b');
        assert!(s.next_char(i3).is_none());
    }

    #[test]
    fn lex_state_stack_is_innermost_last() {
        let mut s = ParseState::new(SrcFile::NONE, ParseFlags::DEFAULT, "", vec![0, 7]);
        assert_eq!(s.current_lex_state(), 7);
        s.push_lex_state(9);
        assert_eq!(s.current_lex_state(), 9);
        assert!(s.in_state(0) && s.in_state(7) && s.in_state(9));
        s.pop_lex_state();
        assert_eq!(s.current_lex_state(), 7);
    }

    #[test]
    fn popping_an_empty_layout_context_is_an_error() {
        let mut s = state("");
        assert!(s.pop_block().is_err());
        s.push_block(LayoutBlock {
            keyword: Keyword::KwWhere,
            status: LayoutStatus::Confirmed,
            column: 3,
        });
        assert_eq!(s.top_block().unwrap().column, 3);
        assert!(s.pop_block().is_ok());
    }

    #[test]
    fn kill_range_forgets_the_position_but_not_the_message() {
        let s = state("rest");
        let e = s.parse_error("boom").kill_range();
        match e {
            ParseError::ParseError { pos, msg, .. } => {
                assert!(pos.is_none());
                assert_eq!(msg, "boom");
            }
            _ => panic!(),
        }
    }

    #[test]
    fn mismatched_brackets_warn() {
        use crate::parser::tokens::Symbol as S;
        let mut s = state("");
        let i = s.point_interval(Position::START);
        let open = Token::TokSymbol(S::SymOpenIdiomBracket(true), i);
        assert!(s.open_bracket(&open).is_some());
        let close = Token::TokSymbol(S::SymCloseIdiomBracket(false), i);
        assert!(s.close_bracket(&close).is_some());
        assert_eq!(s.warnings.len(), 1);
        assert_eq!(s.warnings[0].warning_name(), "MismatchedBrackets");
        assert!(s.brackets.is_empty());
    }
}

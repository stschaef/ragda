//! Mirrors `Agda.Syntax.Parser.Tokens`.
//!
//! The token type produced by the lexer and consumed by the parser, together
//! with the keyword and symbol alphabets and the "qualifiable token"
//! machinery that lets `do` and the idiom brackets appear module-qualified.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream `Token` stores identifier text as `String`.  Here it is an
//!   [`agda_utils::Symbol`], a 4-byte interned handle, so that comparing two
//!   identifiers is an integer comparison and the lexer allocates nothing per
//!   identifier after the first occurrence.  The token text is still
//!   recoverable with [`agda_utils::Symbol::as_str`].  Free-form text
//!   (`TokString`, `TokComment`, `TokTeX`, `TokMarkup`) stays a `String`: it is
//!   never compared and interning it would only grow the global table.
//!
//! * The Haskell `Interval` in this module is `Interval' SrcFile`, i.e. an
//!   interval *with* a file, whereas `agda_syntax::position::Interval` is
//!   `Interval' ()`.  We therefore introduce [`IntervalWithFile`], the exact
//!   counterpart of the Haskell `Interval`, named after the existing
//!   [`PositionWithFile`].  Behaviour is unchanged; the type arguably belongs
//!   in `position.rs` and can be moved there without touching any use site.
//!
//! * The pattern synonym `TokQual` is a plain variant carrying a
//!   [`QualifiedToken`]; Rust has no pattern synonyms, and the `TokQual_`
//!   spelling has no purpose here.
//!
//! * `layoutKeywords :: [Keyword]` becomes the predicate
//!   [`Keyword::is_layout_keyword`] (plus the array [`LAYOUT_KEYWORDS`] for
//!   completeness), which is a jump table rather than a list scan.

use crate::literal::RLiteral;
use crate::position::{HasRange, Interval, Position, Range, SrcFile};
use agda_utils::Symbol as InternedStr;

/* -------------------------------------------------------------------------- */
/* Intervals with a file                                                      */
/* -------------------------------------------------------------------------- */

/// `Interval = Interval' SrcFile`: a half-open interval together with the file
/// it points into.
///
/// See the module documentation for why this is not
/// [`crate::position::Interval`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct IntervalWithFile {
    pub file: SrcFile,
    pub interval: Interval,
}

impl IntervalWithFile {
    pub const fn new(file: SrcFile, interval: Interval) -> Self {
        IntervalWithFile { file, interval }
    }

    /// `posToInterval`: an interval between two positions, in either order.
    pub fn from_positions(file: SrcFile, p1: Position, p2: Position) -> Self {
        IntervalWithFile {
            file,
            interval: Interval::from_positions(p1, p2),
        }
    }

    pub fn start(&self) -> Position {
        self.interval.start
    }

    pub fn end(&self) -> Position {
        self.interval.end
    }
}

impl HasRange for IntervalWithFile {
    fn range(&self) -> Range {
        Range::interval(self.file, self.interval)
    }
}

impl std::fmt::Display for IntervalWithFile {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self.file.path() {
            None => write!(f, "{}", self.interval),
            Some(p) => write!(f, "{}:{}", p, self.interval),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Keywords                                                                   */
/* -------------------------------------------------------------------------- */

/// `Keyword`.  Spelling is kept verbatim from the Haskell, including the
/// screaming-snake-case pragma keywords.
#[allow(non_camel_case_types)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Keyword {
    KwLet,
    KwIn,
    KwWhere,
    KwData,
    KwCoData,
    KwDo,
    KwPostulate,
    KwAbstract,
    KwPrivate,
    KwInstance,
    KwInterleaved,
    KwMutual,
    KwOverlap,
    KwOpen,
    KwImport,
    KwModule,
    KwPrimitive,
    KwMacro,
    KwInfix,
    KwInfixL,
    KwInfixR,
    KwWith,
    KwRewrite,
    KwForall,
    KwRecord,
    KwConstructor,
    KwField,
    KwInductive,
    KwCoInductive,
    KwEta,
    KwNoEta,
    KwHiding,
    KwUsing,
    KwRenaming,
    KwTo,
    KwPublic,
    KwOpaque,
    KwUnfolding,
    KwOPTIONS,
    KwBUILTIN,
    KwLINE,
    KwFOREIGN,
    KwCOMPILE,
    KwIMPOSSIBLE,
    KwSTATIC,
    KwINJECTIVE,
    KwINJECTIVE_FOR_INFERENCE,
    KwINLINE,
    KwNOINLINE,
    KwETA,
    KwNO_TERMINATION_CHECK,
    KwTERMINATING,
    KwNON_TERMINATING,
    KwNOT_PROJECTION_LIKE,
    KwNON_COVERING,
    KwWARNING_ON_USAGE,
    KwWARNING_ON_IMPORT,
    KwMEASURE,
    KwDISPLAY,
    KwREWRITE,
    KwOVERLAPPABLE,
    KwOVERLAPPING,
    KwOVERLAPS,
    KwINCOHERENT,
    KwQuote,
    KwQuoteTerm,
    KwUnquote,
    KwUnquoteDecl,
    KwUnquoteDef,
    KwSyntax,
    KwPatternSyn,
    KwTactic,
    KwCATCHALL,
    KwVariable,
    KwNO_POSITIVITY_CHECK,
    KwPOLARITY,
    KwNO_UNIVERSE_CHECK,
}

/// `layoutKeywords`: the *unconditional* layout keywords.
///
/// Some keywords introduce layout only in certain circumstances; those are not
/// listed here.  (As of Agda 2.7 there are none left: the conditional handling
/// of `constructor` was removed for issue #5356 and `data _ where` is used
/// instead.  See [`Keyword::is_layout_keyword`].)
pub const LAYOUT_KEYWORDS: &[Keyword] = &[
    Keyword::KwAbstract,
    Keyword::KwDo,
    Keyword::KwField,
    Keyword::KwInstance,
    Keyword::KwLet,
    Keyword::KwMacro,
    Keyword::KwMutual,
    Keyword::KwPostulate,
    Keyword::KwPrimitive,
    Keyword::KwPrivate,
    Keyword::KwVariable,
    Keyword::KwWhere,
    Keyword::KwOpaque,
];

impl Keyword {
    /// `k `elem` layoutKeywords`.
    pub fn is_layout_keyword(self) -> bool {
        use Keyword::*;
        matches!(
            self,
            KwAbstract
                | KwDo
                | KwField
                | KwInstance
                | KwLet
                | KwMacro
                | KwMutual
                | KwPostulate
                | KwPrimitive
                | KwPrivate
                | KwVariable
                | KwWhere
                | KwOpaque
        )
    }
}

/* -------------------------------------------------------------------------- */
/* Symbols                                                                    */
/* -------------------------------------------------------------------------- */

/// `Symbol`: the special (non-identifier) tokens.
///
/// Note that this shadows nothing: the interned-string type of
/// `agda_utils` is imported here under the alias `InternedStr` precisely so
/// that this enum can keep its upstream name.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Symbol {
    /// `.`
    SymDot,
    /// `;`
    SymSemi,
    /// layout-implied `;`
    SymVirtualSemi,
    /// `|`
    SymBar,
    /// `:`
    SymColon,
    /// `->` or `→`
    SymArrow,
    /// `=`
    SymEqual,
    /// `\` or `λ`
    SymLambda,
    /// `_`
    SymUnderscore,
    /// `?`
    SymQuestionMark,
    /// `@`
    SymAs,
    /// `(`
    SymOpenParen,
    /// `)`
    SymCloseParen,

    /// `(|)` or `⦇⦈`
    SymEmptyIdiomBracket,
    /// `(|` or `⦇`; `true` if unicode.
    SymOpenIdiomBracket(bool),
    /// `|)` or `⦈`; `true` if unicode.
    SymCloseIdiomBracket(bool),

    /// `{{` or `⦃`; `true` if unicode.
    SymDoubleOpenBrace(bool),
    /// `}}` or `⦄`; `true` if unicode.
    SymDoubleCloseBrace(bool),
    /// `{`
    SymOpenBrace,
    /// `}`
    SymCloseBrace,
    /// layout-implied `{`
    SymOpenVirtualBrace,
    /// layout-implied `}`
    SymCloseVirtualBrace,
    /// `{-#`
    SymOpenPragma,
    /// `#-}`
    SymClosePragma,
    /// `...` or `…`
    SymEllipsis,
    /// `..`
    SymDotDot,
    /// A misplaced end-comment `-}`.
    SymEndComment,
}

/* -------------------------------------------------------------------------- */
/* Qualified tokens                                                           */
/* -------------------------------------------------------------------------- */

/// `QualifiableToken`: "tokens" which may appear module-qualified.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum QualifiableToken {
    /// qualified `do`
    QualDo,
    /// qualified `(|)` or `⦇⦈`
    QualEmptyIdiom,
    /// qualified `(|` or `⦇`; `true` if unicode.
    QualOpenIdiom(bool),
}

/// A sequence of module names followed by one of the allowed
/// [`QualifiableToken`]s.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct QualifiedToken {
    /// The token itself.
    pub token: QualifiableToken,
    /// Parts of the qualifying identifier, together with their ranges.
    ///
    /// As for `TokQId`, the interval of a part *includes* its trailing dot.
    pub qualifier: Vec<(IntervalWithFile, InternedStr)>,
    /// Range of the token being qualified.
    pub interval: IntervalWithFile,
}

impl HasRange for QualifiedToken {
    fn range(&self) -> Range {
        let mut r = Range::None;
        for (i, _) in &self.qualifier {
            r = r.fuse(&i.range());
        }
        r.fuse(&self.interval.range())
    }
}

/* -------------------------------------------------------------------------- */
/* Tokens                                                                     */
/* -------------------------------------------------------------------------- */

/// `Token`.
#[derive(Clone, PartialEq, Debug)]
pub enum Token {
    /// A keyword.
    TokKeyword(Keyword, IntervalWithFile),
    /// An identifier or operator with no qualifier.
    TokId(IntervalWithFile, InternedStr),
    /// A qualified name with a non-empty namespace.
    ///
    /// The intervals for `A.B.x` correspond to `A.`, `B.` and `x` — that is,
    /// each namespace part's interval includes its trailing dot.
    TokQId(Vec<(IntervalWithFile, InternedStr)>),
    /// A qualified `do` or idiom bracket.
    TokQual(QualifiedToken),
    /// A literal.
    TokLiteral(RLiteral),
    /// A special symbol.
    TokSymbol(Symbol, IntervalWithFile),
    /// Arbitrary string (not enclosed in double quotes), used in pragmas.
    TokString(IntervalWithFile, String),
    /// Literate-mode text.
    TokTeX(IntervalWithFile, String),
    /// Literate-mode markup.
    TokMarkup(IntervalWithFile, String),
    /// A comment, when [`crate::parser::monad::ParseFlags::keep_comments`] is set.
    TokComment(IntervalWithFile, String),
    /// Dummy token, to keep the grammar's cases from overlapping.
    TokDummy,
    /// End of file.
    TokEOF(IntervalWithFile),
}

impl Token {
    /// The `QualifiedToken` payload, mirroring the upstream `TokQual` pattern
    /// synonym's three-field view.
    pub fn as_qual(&self) -> Option<(&QualifiableToken, &[(IntervalWithFile, InternedStr)], &IntervalWithFile)> {
        match self {
            Token::TokQual(q) => Some((&q.token, &q.qualifier, &q.interval)),
            _ => None,
        }
    }

    /// The interval of a token that has exactly one, i.e. everything but
    /// `TokQId`, `TokLiteral` and `TokDummy`.  Convenience; no counterpart
    /// upstream.
    pub fn interval(&self) -> Option<IntervalWithFile> {
        match self {
            Token::TokKeyword(_, i)
            | Token::TokId(i, _)
            | Token::TokSymbol(_, i)
            | Token::TokString(i, _)
            | Token::TokTeX(i, _)
            | Token::TokMarkup(i, _)
            | Token::TokComment(i, _)
            | Token::TokEOF(i) => Some(*i),
            Token::TokQual(q) => Some(q.interval),
            Token::TokQId(_) | Token::TokLiteral(_) | Token::TokDummy => None,
        }
    }
}

impl HasRange for Token {
    fn range(&self) -> Range {
        match self {
            Token::TokKeyword(_, i)
            | Token::TokId(i, _)
            | Token::TokSymbol(_, i)
            | Token::TokString(i, _)
            | Token::TokTeX(i, _)
            | Token::TokMarkup(i, _)
            | Token::TokComment(i, _)
            | Token::TokEOF(i) => i.range(),
            Token::TokQId(parts) => {
                let mut r = Range::None;
                for (i, _) in parts {
                    r = r.fuse(&i.range());
                }
                r
            }
            Token::TokQual(q) => q.range(),
            Token::TokLiteral(l) => l.range(),
            Token::TokDummy => Range::None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn layout_keywords_agree_with_the_predicate() {
        for k in LAYOUT_KEYWORDS {
            assert!(k.is_layout_keyword(), "{k:?}");
        }
        // A few that must *not* introduce layout.
        for k in [
            Keyword::KwData,
            Keyword::KwRecord,
            Keyword::KwConstructor,
            Keyword::KwInterleaved,
            Keyword::KwUnfolding,
            Keyword::KwIn,
        ] {
            assert!(!k.is_layout_keyword(), "{k:?}");
        }
    }

    #[test]
    fn token_stays_small() {
        // A token stream is the biggest thing the front end allocates; keep an
        // eye on the size so a careless payload does not double it.
        assert!(
            std::mem::size_of::<Token>() <= 72,
            "{}",
            std::mem::size_of::<Token>()
        );
        assert_eq!(std::mem::size_of::<IntervalWithFile>(), 28);
    }

    #[test]
    fn qid_range_spans_every_part() {
        let f = SrcFile::NONE;
        let p = |n: u32| Position::new(n, 1, n);
        let a = IntervalWithFile::from_positions(f, p(1), p(3));
        let b = IntervalWithFile::from_positions(f, p(3), p(4));
        let tok = Token::TokQId(vec![(a, agda_utils::intern("A")), (b, agda_utils::intern("x"))]);
        assert_eq!(tok.range().to_interval(), Some(Interval::new(p(1), p(4))));
    }
}

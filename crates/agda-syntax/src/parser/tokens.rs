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
//!   interval *with* a file, whereas [`crate::position::Interval`] is
//!   `Interval' ()`.  Tokens here carry the file-less interval: a token stream
//!   comes from exactly one file, which the
//!   [`ParseState`](crate::parser::monad::ParseState) already knows, so
//!   repeating a `SrcFile` in every token would cost four bytes per token to
//!   store a constant.  [`ParseState::token_range`](crate::parser::monad::ParseState::token_range)
//!   is how you get a file-carrying [`Range`] back; the [`HasRange`] instance
//!   below, like the one for `Interval` in `position.rs`, yields
//!   [`SrcFile::NONE`](crate::position::SrcFile::NONE).
//!
//! * The pattern synonym `TokQual` has no Rust counterpart, so the real
//!   constructor `TokQual_` keeps its name and [`Token::as_qual`] provides the
//!   three-field view the synonym gave.
//!
//! * `layoutKeywords :: [Keyword]` becomes the predicate
//!   [`Keyword::is_layout_keyword`] (plus the array [`LAYOUT_KEYWORDS`] for
//!   completeness), which is a jump table rather than a list scan.

use crate::literal::RLiteral;
use crate::position::{HasRange, Interval, Range};
use agda_utils::Symbol as InternedStr;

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
    KwETA_EQUALITY,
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
    pub parts: Vec<(Interval, InternedStr)>,
    /// Range of the token being qualified.
    pub keyword: Interval,
}

impl HasRange for QualifiedToken {
    fn range(&self) -> Range {
        let mut r = Range::None;
        for (i, _) in &self.parts {
            r = r.fuse(&i.range());
        }
        r.fuse(&self.keyword.range())
    }
}

/* -------------------------------------------------------------------------- */
/* Tokens                                                                     */
/* -------------------------------------------------------------------------- */

/// `Token`.
#[derive(Clone, PartialEq, Debug)]
pub enum Token {
    /// A keyword.
    TokKeyword(Keyword, Interval),
    /// An identifier or operator with no qualifier.
    TokId(Interval, InternedStr),
    /// A qualified name with a non-empty namespace.
    ///
    /// The intervals for `A.B.x` correspond to `A.`, `B.` and `x` — that is,
    /// each namespace part's interval includes its trailing dot.
    TokQId(Vec<(Interval, InternedStr)>),
    /// A qualified `do` or idiom bracket.
    TokQual_(QualifiedToken),
    /// A literal.
    TokLiteral(RLiteral),
    /// A special symbol.
    TokSymbol(Symbol, Interval),
    /// Arbitrary string (not enclosed in double quotes), used in pragmas.
    TokString(Interval, String),
    /// Literate-mode text.
    TokTeX(Interval, String),
    /// Literate-mode markup.
    TokMarkup(Interval, String),
    /// A comment, when [`crate::parser::monad::ParseFlags::keep_comments`] is set.
    TokComment(Interval, String),
    /// Dummy token, to keep the grammar's cases from overlapping.
    TokDummy,
    /// End of file.
    TokEOF(Interval),
}

impl Token {
    /// The `QualifiedToken` payload, mirroring the upstream `TokQual` pattern
    /// synonym's three-field view.
    pub fn as_qual(&self) -> Option<(QualifiableToken, &[(Interval, InternedStr)], Interval)> {
        match self {
            Token::TokQual_(q) => Some((q.token, &q.parts, q.keyword)),
            _ => None,
        }
    }

    /// The interval of a token that has exactly one, i.e. everything but
    /// `TokQId`, `TokLiteral` and `TokDummy`.  Convenience; no counterpart
    /// upstream.
    pub fn interval(&self) -> Option<Interval> {
        match self {
            Token::TokKeyword(_, i)
            | Token::TokId(i, _)
            | Token::TokSymbol(_, i)
            | Token::TokString(i, _)
            | Token::TokTeX(i, _)
            | Token::TokMarkup(i, _)
            | Token::TokComment(i, _)
            | Token::TokEOF(i) => Some(*i),
            Token::TokQual_(q) => Some(q.keyword),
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
            Token::TokQual_(q) => q.range(),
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
        // A token stream is the biggest thing the front end allocates, so keep
        // an eye on the size.  It is entirely dominated by `RLiteral`, whose
        // `Literal::LitMeta` variant is 88 bytes on its own; every other
        // variant fits in 64.  Boxing that variant in `crate::literal` would
        // halve a token stream, and is the obvious next win.
        assert!(
            std::mem::size_of::<Token>() <= 128,
            "{}",
            std::mem::size_of::<Token>()
        );
        assert_eq!(std::mem::size_of::<Interval>(), 24);
    }

    #[test]
    fn qid_range_spans_every_part() {
        use crate::position::Position;
        let p = |n: u32| Position::new(n, 1, n);
        let a = Interval::new(p(1), p(3));
        let b = Interval::new(p(3), p(4));
        let tok = Token::TokQId(vec![(a, agda_utils::intern("A")), (b, agda_utils::intern("x"))]);
        assert_eq!(tok.range().to_interval(), Some(Interval::new(p(1), p(4))));
    }
}

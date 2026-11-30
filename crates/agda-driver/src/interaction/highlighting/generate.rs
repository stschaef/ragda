//! The lexer-only part of `Agda.Interaction.Highlighting.Generate`.
//!
//! # Deviation from the Haskell original
//!
//! `Generate.hs` is 813 lines and almost all of it runs inside the type
//! checker: `nameKinds` reads `stImports`/`stSignature`/`stPatternSyns`,
//! `computeUnsolvedInfo` reads the open metas and constraints,
//! `errorHighlighting`/`warningHighlighting` read `TCErr`/`TCWarning`, and
//! `printHighlightingInfo` writes to the interaction output callback.
//!
//! Exactly one function does not: [`token_highlighting`], which maps a token
//! stream to a highlighting map.  The lexer is at parity in this port, so
//! this is the first — and currently the only — *producer* of highlighting
//! information that can be ported honestly.  It is what
//! `Cmd_tokenHighlighting` is built on, and what upstream falls back to for a
//! file that does not even parse.
//!
//! `generateTokenInfo` (read the file, lex it, call this) lives in
//! [`crate::interaction::interaction_top`], where the file system is.

use crate::interaction::highlighting::precise::{Aspects, HighlightingInfo};
use crate::interaction::highlighting::range::r_to_r;
use agda_syntax::common::aspect::Aspect;
use agda_syntax::literal::Literal;
use agda_syntax::parser::tokens::{Keyword, QualifiableToken, Symbol, Token};
use agda_syntax::position::{HasRange, Range};

/// `tokenHighlighting`: syntax highlighting for a token stream.
pub fn token_highlighting(tokens: &[Token]) -> HighlightingInfo {
    // `mconcat` over the tokens, as a left fold of singletons (the
    // accumulator kept as a map: a per-token list round trip was quadratic
    // in the file).
    let items: Vec<(agda_utils::range::Ranges, Aspects)> = tokens
        .iter()
        .filter_map(token_to_hi)
        .map(|(a, r)| (r_to_r(&r), Aspects::of_aspect(a)))
        .collect();
    HighlightingInfo::foldl_singletons(items.iter().map(|(rs, m)| (rs.clone(), m)))
}

/// `tokenToHI`.
fn token_to_hi(t: &Token) -> Option<(Aspect, Range)> {
    let hi = |a: Aspect, r: Range| Some((a, r));
    match t {
        Token::TokKeyword(Keyword::KwForall, i) => hi(Aspect::Symbol, i.range()),
        // Issue #4361: `REWRITE` is not always a keyword.
        Token::TokKeyword(Keyword::KwREWRITE, _) => None,
        Token::TokKeyword(_, i) => hi(Aspect::Keyword, i.range()),
        Token::TokSymbol(Symbol::SymQuestionMark, i) => hi(Aspect::Hole, i.range()),
        Token::TokSymbol(_, i) => hi(Aspect::Symbol, i.range()),
        Token::TokComment(i, _) => hi(Aspect::Comment, i.range()),
        Token::TokTeX(i, _) => hi(Aspect::Background, i.range()),
        Token::TokMarkup(i, _) => hi(Aspect::Markup, i.range()),
        Token::TokId(..) | Token::TokQId(..) => None,
        Token::TokString(i, _) => hi(Aspect::Pragma, i.range()),
        Token::TokDummy | Token::TokEOF(..) => None,
        Token::TokQual_(q) => match q.token {
            QualifiableToken::QualDo => hi(Aspect::Keyword, q.keyword.range()),
            QualifiableToken::QualOpenIdiom(_) | QualifiableToken::QualEmptyIdiom => {
                hi(Aspect::Symbol, q.keyword.range())
            }
        },
        Token::TokLiteral(l) => match &l.thing {
            Literal::LitNat(_) | Literal::LitWord64(_) | Literal::LitFloat(_) => {
                hi(Aspect::Number, l.range())
            }
            Literal::LitString(_)
            | Literal::LitChar(_)
            | Literal::LitQName(_)
            | Literal::LitMeta(_) => hi(Aspect::String, l.range()),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::common::pretty::pretty_show;
    use agda_syntax::parser::monad::ParseFlags;
    use agda_utils::range::Range as URange;

    /// Lex a string the way `generateTokenInfoFromSource` does.
    fn lex(input: &str) -> Vec<Token> {
        let flags = ParseFlags {
            keep_comments: true,
        };
        agda_syntax::parser::grammar::tokens_parser(
            agda_syntax::parser::lexer::Lexer::new(
                agda_syntax::position::SrcFile::NONE,
                input,
                flags,
            ),
        )
        .expect("the fixtures all lex")
    }

    fn spans(info: &HighlightingInfo) -> Vec<(URange, String)> {
        info.to_list()
            .iter()
            .map(|(r, m)| {
                (
                    *r,
                    crate::interaction::highlighting::common::to_atoms(m).join("+"),
                )
            })
            .collect()
    }

    #[test]
    fn keywords_symbols_and_holes_get_their_own_aspects() {
        let info = token_highlighting(&lex("module M where\nf = ?"));
        let got = spans(&info);
        // `module` and `where` are keywords, `=` a symbol, `?` a hole, and
        // the identifiers contribute nothing.
        let atoms: Vec<&str> = got.iter().map(|(_, a)| a.as_str()).collect();
        assert_eq!(atoms, ["keyword", "keyword", "symbol", "hole"]);
    }

    #[test]
    fn forall_is_a_symbol_not_a_keyword() {
        let info = token_highlighting(&lex("f : forall a -> a"));
        let atoms: Vec<String> = spans(&info).into_iter().map(|(_, a)| a).collect();
        assert!(atoms.contains(&"symbol".to_string()));
        assert!(!atoms.contains(&"keyword".to_string()));
    }

    #[test]
    fn numeric_and_string_literals_are_distinguished() {
        let info = token_highlighting(&lex(r#"x = 42
y = "s"
z = 'c'"#));
        let atoms: Vec<String> = spans(&info).into_iter().map(|(_, a)| a).collect();
        assert_eq!(
            atoms,
            ["symbol", "number", "symbol", "string", "symbol", "string"]
        );
    }

    #[test]
    fn comments_are_highlighted_as_comments() {
        let info = token_highlighting(&lex("-- hello\nf = ?"));
        let atoms: Vec<String> = spans(&info).into_iter().map(|(_, a)| a).collect();
        assert_eq!(atoms[0], "comment");
    }

    #[test]
    fn the_ranges_are_one_based_and_half_open() {
        // `module` occupies the first six characters, so positions 1..7.
        let info = token_highlighting(&lex("module M where"));
        assert_eq!(info.to_list()[0].0, URange { from: 1, to: 7 });
        assert!(info.invariant());
    }

    #[test]
    fn the_result_survives_the_emacs_encoding() {
        let info = token_highlighting(&lex("f = ?"));
        let forms = crate::interaction::highlighting::emacs::lispify_highlighting_info_(
            &crate::interaction::base::ModuleToSource::new(),
            &info,
        );
        assert_eq!(pretty_show(&forms[0]), "(3 4 (symbol) t)");
        assert_eq!(pretty_show(&forms[1]), "(5 6 (hole) t)");
    }

    #[test]
    fn an_empty_token_stream_highlights_nothing() {
        assert!(token_highlighting(&lex("")).is_empty());
    }
}

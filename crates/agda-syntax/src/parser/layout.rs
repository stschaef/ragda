//! Mirrors `Agda.Syntax.Parser.Layout`.
//!
//! The lex actions that implement Agda's layout rule.  The [`ParseState`] keeps
//! a stack of [`LayoutBlock`]s recording the indentation column of every layout
//! block in scope.  For the incomplete program
//!
//! ```text
//! f x = x'
//!   where
//!     x' = do y <- foo x; bar ...
//! ```
//!
//! the layout context at `...` is (innermost first) columns 13, 5, 1: the block
//! opened by `do` and started by `y`, the `where` clause started by `x'`, and
//! the top-level block.
//!
//! # Stacking layout keywords
//!
//! Since April 2021 (Agda issue #1145) layout keywords may be stacked on one
//! line:
//!
//! ```text
//! private module M where
//!    postulate A : Set
//!              private
//!                B : Set
//! ```
//!
//! Every column carries a [`LayoutStatus`].  A column introduced by a layout
//! keyword is [`Tentative`](LayoutStatus::Tentative) until a newline is seen;
//! then it becomes [`Confirmed`](LayoutStatus::Confirmed).  In the example
//! above:
//!
//! * the first `private` block (column 8) is still `Tentative` when `where` is
//!   encountered, and in fact never becomes `Confirmed`;
//! * the `postulate` block (column 12) is `Tentative` until the newline after
//!   `A : Set`;
//! * the `module` block (column 4) is `Confirmed` from the start, because the
//!   first token after `where` is on a new line, and so is the second `private`
//!   block (column 16).
//!
//! A new layout column has to be strictly to the right of the last **confirmed**
//! column only.  Tentative blocks buried under confirmed ones are passive: they
//! can only wait to be closed.
//!
//! Block confirmation ([`ParseState::confirm_layout`]) is driven from the lexer
//! on newline characters (except those inside a block comment):
//!
//! * in ordinary mode a newline confirms the top unconfirmed blocks;
//! * in the `layout` start code, following a layout keyword, a newline confirms
//!   nothing but records that the *coming* block should be confirmed from the
//!   start — that is what [`ParseState::lay_status`] is for.
//!
//! New blocks are created as follows.  A layout keyword enters the `layout`
//! start code ([`ParseState::enter_layout`]).  The state is left by
//! [`ParseState::new_layout_block`] at the token that marks the new column,
//! which pushes a block with that column and the pending status — but only if
//! the column is strictly right of the last confirmed one.  If that check fails
//! we enter `empty_layout` instead, whose sole job is to emit the closing brace
//! that balances the opening one we have already emitted.  (We can only produce
//! one token at a time, so the way to produce two is to produce the first and
//! enter a state in which the only thing that can happen is producing the
//! second.)
//!
//! The offside rule ([`ParseState::offside_rule`], start code `bol`) is
//! unchanged from before #1145: on a new line it compares the first token's
//! column with the top layout column, tentative or confirmed, and closes blocks
//! while the token is to the left of it.
//!
//! # Deviation from the Haskell original
//!
//! * The layout context is a `Vec` with the innermost block **last**; see
//!   [`crate::parser::monad`].  `confirmTentativeBlocks`, which upstream
//!   rebuilds a prefix of the list, becomes an in-place walk backwards from the
//!   top of the stack, allocating nothing.
//!
//! * `offsideRule`'s `GT` case, which upstream recurses into `lexToken`, returns
//!   [`Offside::Continue`] so that the caller's loop keeps scanning; this makes
//!   the whole lexer iterative.

use crate::parser::lexer;
use crate::parser::monad::{Column, LayoutBlock, LayoutStatus, ParseError, ParseState};
use crate::parser::tokens::{Symbol, Token};
use crate::position::Position;

/// What [`ParseState::offside_rule`] decided.
#[derive(Clone, PartialEq, Debug)]
pub enum Offside {
    /// A virtual token was produced.
    Emit(Token),
    /// The token is to the right of the layout column: nothing to do, carry on
    /// scanning.  Upstream this is the `GT` branch's `lexToken`.
    Continue,
}

/// Confirm all top `Tentative` layout columns; if a column is given, only those
/// below it.
///
/// Ensures that the newly confirmed columns are strictly increasing towards the
/// top of the stack.  `confirmTentativeBlocks`.
pub fn confirm_tentative_blocks(ctx: &mut [LayoutBlock], mcol: Option<Column>) {
    let mut bound = mcol;
    for block in ctx.iter_mut().rev() {
        match block.status {
            LayoutStatus::Tentative if bound.is_none_or(|c| block.column < c) => {
                block.status = LayoutStatus::Confirmed;
                bound = Some(block.column);
            }
            _ => break,
        }
    }
}

/// The confirmed layout column, or 0 if there is none.
///
/// 0 should only be the answer when we are looking at the very first token, for
/// the top-level layout block.  `confirmedLayoutColumn`.
pub fn confirmed_layout_column(ctx: &[LayoutBlock]) -> Column {
    for block in ctx.iter().rev() {
        match block.status {
            LayoutStatus::Confirmed => return block.column,
            LayoutStatus::Tentative => continue,
        }
    }
    0
}

impl<'a> ParseState<'a> {
    /// `enterLayout`: enter the `layout` start code for the given keyword.
    pub fn enter_layout(&mut self, kw: crate::parser::tokens::Keyword) {
        self.push_lex_state(lexer::LAYOUT);
        self.lay_kw = kw;
    }

    /// `getOffside`: the position of a location relative to the current layout
    /// context.
    pub fn get_offside(&self, loc: Position) -> std::cmp::Ordering {
        match self.top_block() {
            Some(b) => loc.col.cmp(&b.column),
            // No layout block at all: everything is "inside".
            None => std::cmp::Ordering::Greater,
        }
    }

    /// `offsideRule`.
    ///
    /// Executed for the first token in each line (start code `bol`), except when
    /// the last token was a layout keyword.  Checks the position of the token
    /// relative to the current layout context.  If the token is
    ///
    /// * *to the left*: exit the current block and return a virtual close brace,
    ///   staying in `bol`;
    /// * *in the same column*: leave `bol` and return a virtual semicolon;
    /// * *to the right*: leave `bol` and continue lexing.
    pub fn offside_rule(&mut self) -> Result<Offside, ParseError> {
        let p = self.pos;
        let i = self.point_interval(p);
        match self.get_offside(p) {
            std::cmp::Ordering::Less => {
                self.pop_block()?;
                Ok(Offside::Emit(Token::TokSymbol(
                    Symbol::SymCloseVirtualBrace,
                    i,
                )))
            }
            std::cmp::Ordering::Equal => {
                self.pop_lex_state();
                Ok(Offside::Emit(Token::TokSymbol(Symbol::SymVirtualSemi, i)))
            }
            std::cmp::Ordering::Greater => {
                self.pop_lex_state();
                Ok(Offside::Continue)
            }
        }
    }

    /// `emptyLayout`.
    ///
    /// Only executed from the `empty_layout` start code.  Exits it, enters
    /// `bol`, and returns the virtual close brace that closes the empty layout
    /// block started by [`ParseState::new_layout_block`].
    pub fn empty_layout(&mut self) -> Token {
        let i = self.point_interval(self.pos);
        self.pop_lex_state();
        self.push_lex_state(lexer::BOL);
        Token::TokSymbol(Symbol::SymCloseVirtualBrace, i)
    }

    /// `newLayoutBlock`: start a new layout block.
    ///
    /// This is how to get out of the `layout` start code.  Either the current
    /// token is strictly to the right of the confirmed layout column — then we
    /// open a block at its column — or it is not, and we have an *empty* layout
    /// block, so we enter `empty_layout` to emit the matching close brace next.
    /// Either way we return a virtual open brace without consuming any input.
    pub fn new_layout_block(&mut self) -> Token {
        let p = self.pos;
        let i = self.point_interval(p);
        let offset: Column = p.col;
        // Get and reset the status of the coming layout block.
        let status = self.lay_status;
        self.reset_layout_status();
        let kw = self.lay_kw;
        let prev_offs = confirmed_layout_column(self.context());
        if prev_offs >= offset {
            self.push_lex_state(lexer::EMPTY_LAYOUT);
        } else {
            if status == LayoutStatus::Confirmed {
                confirm_tentative_blocks(&mut self.layout, Some(offset));
            }
            self.push_block(LayoutBlock {
                keyword: kw,
                status,
                column: offset,
            });
        }
        Token::TokSymbol(Symbol::SymOpenVirtualBrace, i)
    }

    /// `confirmLayout`.
    ///
    /// At a new line we confirm either the existing tentative layout columns
    /// or, if the last token was a layout keyword, the expected new one.
    pub fn confirm_layout(&mut self) {
        if self.current_lex_state() == lexer::LAYOUT {
            // `confirmedLayoutComing`: mark the pending block as confirmed.
            self.lay_status = LayoutStatus::Confirmed;
        } else {
            // `confirmLayoutAtNewLine`.
            confirm_tentative_blocks(&mut self.layout, None);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::monad::ParseFlags;
    use crate::parser::tokens::Keyword;
    use crate::position::SrcFile;

    fn block(status: LayoutStatus, column: Column) -> LayoutBlock {
        LayoutBlock {
            keyword: Keyword::KwWhere,
            status,
            column,
        }
    }

    fn state(input: &str) -> ParseState<'_> {
        ParseState::new(SrcFile::NONE, ParseFlags::DEFAULT, input, vec![lexer::NORMAL])
    }

    #[test]
    fn confirmed_column_skips_tentative_ones() {
        use LayoutStatus::*;
        // innermost last
        let ctx = vec![block(Confirmed, 1), block(Confirmed, 5), block(Tentative, 9)];
        assert_eq!(confirmed_layout_column(&ctx), 5);
        assert_eq!(confirmed_layout_column(&[]), 0);
        assert_eq!(confirmed_layout_column(&vec![block(Tentative, 9)]), 0);
    }

    #[test]
    fn confirming_stops_at_the_first_confirmed_block() {
        use LayoutStatus::*;
        let mut ctx = vec![block(Confirmed, 1), block(Tentative, 5), block(Tentative, 9)];
        confirm_tentative_blocks(&mut ctx, None);
        assert!(ctx.iter().all(|b| b.status == Confirmed));
        assert_eq!(
            ctx.iter().map(|b| b.column).collect::<Vec<_>>(),
            vec![1, 5, 9]
        );
    }

    #[test]
    fn confirming_keeps_the_confirmed_columns_decreasing_downwards() {
        use LayoutStatus::*;
        // The 8-column block sits *above* a 12-column one: confirming from the
        // top must stop as soon as the columns stop decreasing, so the buried
        // 8-column block stays tentative.
        let mut ctx = vec![block(Tentative, 8), block(Tentative, 12)];
        confirm_tentative_blocks(&mut ctx, Some(10));
        // 12 is not < 10, so nothing is confirmed at all.
        assert_eq!(ctx[1].status, Tentative);
        assert_eq!(ctx[0].status, Tentative);

        let mut ctx = vec![block(Tentative, 8), block(Tentative, 12)];
        confirm_tentative_blocks(&mut ctx, None);
        assert_eq!(ctx[1].status, Confirmed);
        // 8 < 12, so it is confirmed too.
        assert_eq!(ctx[0].status, Confirmed);

        let mut ctx = vec![block(Tentative, 12), block(Tentative, 8)];
        confirm_tentative_blocks(&mut ctx, None);
        assert_eq!(ctx[1].status, Confirmed);
        // 12 is not < 8: the buried block stays tentative forever.
        assert_eq!(ctx[0].status, Tentative);
    }

    #[test]
    fn a_column_left_of_the_confirmed_one_opens_an_empty_block() {
        let mut s = state("");
        s.push_block(block(LayoutStatus::Confirmed, 5));
        s.pos = Position::new(10, 2, 3);
        s.lay_status = LayoutStatus::Confirmed;
        let t = s.new_layout_block();
        assert!(matches!(
            t,
            Token::TokSymbol(Symbol::SymOpenVirtualBrace, _)
        ));
        assert_eq!(s.current_lex_state(), lexer::EMPTY_LAYOUT);
        // No block was pushed.
        assert_eq!(s.context().len(), 1);
        // ... and the matching close brace comes next.
        let t = s.empty_layout();
        assert!(matches!(
            t,
            Token::TokSymbol(Symbol::SymCloseVirtualBrace, _)
        ));
        assert_eq!(s.current_lex_state(), lexer::BOL);
    }

    #[test]
    fn confirm_layout_in_the_layout_state_only_marks_the_pending_block() {
        let mut s = state("");
        s.push_block(block(LayoutStatus::Tentative, 5));
        s.push_lex_state(lexer::LAYOUT);
        s.confirm_layout();
        assert_eq!(s.lay_status, LayoutStatus::Confirmed);
        // The existing tentative block is untouched.
        assert_eq!(s.top_block().unwrap().status, LayoutStatus::Tentative);
    }
}

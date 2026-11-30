//! Mirrors `Agda.Syntax.Parser`: lexer, layout algorithm and grammar.

pub mod comments;
pub mod grammar;
pub mod helpers;
pub mod layout;
pub mod lex_actions;
pub mod lexer;
pub mod literate;
pub mod look_ahead;
pub mod monad;
pub mod string_literals;
pub mod tokens;

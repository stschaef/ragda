#![forbid(unsafe_code)]
//! `Agda.Syntax.*`: positions, tokens, the parser, and the concrete, abstract
//! and internal syntaxes.
//!
//! Rust module paths mirror the Haskell module tree, so `Agda.Syntax.Parser.Lexer`
//! is `agda_syntax::parser::lexer`.

pub mod position;
pub mod top_level_module_name;

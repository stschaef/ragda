#![forbid(unsafe_code)]
//! `Agda.Syntax.*`: positions, tokens, the parser, and the concrete, abstract
//! and internal syntaxes.
//!
//! Rust module paths mirror the Haskell module tree, so `Agda.Syntax.Parser.Lexer`
//! is `agda_syntax::parser::lexer`.  The sole exception is
//! `Agda.Syntax.Abstract`, which becomes `abstract_syntax` because `abstract`
//! is a reserved word in Rust.

pub mod abstract_syntax;
pub mod builtin;
pub mod common;
pub mod concrete;
pub mod fixity;
pub mod info;
pub mod literal;
pub mod notation;
#[cfg(any())] pub mod parser; // TEMP: disabled to typecheck concrete::definitions
pub mod position;
pub mod scope;
pub mod top_level_module_name;

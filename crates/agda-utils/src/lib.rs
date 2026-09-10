#![forbid(unsafe_code)]
//! Shared low-level utilities for the Rust Agda/Mikan implementation.
//!
//! Corresponds loosely to `Agda.Utils.*` in the Haskell sources, but leans on
//! the Rust standard library wherever the Haskell code was working around
//! laziness or the lack of mutable state.

pub mod interner;
pub mod list1;

pub use interner::{Symbol, intern, resolve, with_resolved};
pub use list1::List1;

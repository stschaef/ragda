#![forbid(unsafe_code)]
//! Shared low-level utilities for the Rust Agda/Mikan implementation.
//!
//! Corresponds loosely to `Agda.Utils.*` in the Haskell sources, but leans on
//! the Rust standard library wherever the Haskell code was working around
//! laziness or the lack of mutable state.

pub mod bimap;
pub mod file_name;
pub mod impossible;
pub mod interner;
pub mod list1;
pub mod suffix;
pub mod trie;
pub mod var_set;

pub use bimap::{BiMap, HasTag};
pub use file_name::AbsolutePath;
pub use interner::{Symbol, intern, resolve, with_resolved};
pub use list1::List1;
pub use suffix::Suffix;
pub use trie::Trie;
pub use var_set::VarSet;

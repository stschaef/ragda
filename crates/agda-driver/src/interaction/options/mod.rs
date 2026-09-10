//! Mirrors `Agda.Interaction.Options`: Agda's option system — command-line
//! flags, `{-# OPTIONS ... #-}` pragmas, warning modes, and the coherence
//! checks between them.
//!
//! Upstream this module is a thin facade re-exporting
//! [`base`], [`has_options`] and [`types`]; the same three `pub use`s are
//! kept here. Every other submodule corresponds to one more
//! `Agda.Interaction.Options.*` file (or, where noted in its own module
//! docs, to a dependency this crate does not yet own — see [`getopt`],
//! [`with_default`] and [`edit_distance`]).

pub mod arguments;
pub mod base;
pub mod default;
pub mod edit_distance;
pub mod errors;
pub mod getopt;
pub mod has_options;
pub mod help;
pub mod lenses;
pub mod profile_options;
pub mod types;
pub mod warnings;
pub mod with_default;

pub use base::*;
pub use has_options::*;
pub use types::*;

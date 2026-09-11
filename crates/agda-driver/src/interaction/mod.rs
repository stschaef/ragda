//! Mirrors `Agda.Interaction.*`.
//!
//! Two parts are ported so far:
//!
//! * the option system ([`options`]) — command-line flags, `{-# OPTIONS #-}`
//!   pragmas, warning modes;
//! * the interactive protocol — the command grammar ([`base`]), the response
//!   types ([`response`]), the two response encodings ([`emacs_top`],
//!   [`json_top`], on top of [`emacs`], [`emacs_command`] and [`json`]), the
//!   highlighting types and encoders ([`highlighting`]), and the top-level
//!   state machine and read-eval-print loop ([`interaction_top`],
//!   [`agda_top`]).
//!
//! # Soundness
//!
//! The protocol layer is deliberately type-checker-free.  A command that
//! would need the type checker, the scope checker, Mimer, a backend or an
//! interface file returns a structured
//! [`interaction_top::Unimplemented`] — never a plausible-looking wrong
//! answer.  The same rule shapes the *types*: the
//! [`response::DisplayInfo`] variants whose payload is reified internal
//! syntax are not ported at all, so nothing in this crate can construct a
//! goal list, a normal form, a context or a case split.  A wrong goal list
//! is worse for the user than no goal list.
//!
//! `crates/agda-driver/tests/interaction_golden.rs` checks that property
//! against the whole of upstream's `test/interaction` corpus, and checks the
//! command grammar against all 1254 command lines in it.

pub mod agda_top;
pub mod base;
pub mod emacs;
pub mod emacs_command;
pub mod emacs_top;
pub mod highlighting;
pub mod imports;
pub mod interaction_top;
pub mod json;
pub mod json_top;
pub mod options;
pub mod response;
pub mod serialise;

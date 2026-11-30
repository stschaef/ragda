#![forbid(unsafe_code)]
//! `Agda.Interaction.*`, `Agda.Compiler.*`.
//!
//! Only `Agda.Interaction.Options` (the option system: command-line flags,
//! `{-# OPTIONS #-}` pragmas, warning modes) is ported so far; see
//! [`interaction::options`].

pub mod interaction;


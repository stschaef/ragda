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
//!   [`agda_top`]);
//! * library resolution ([`library`]) — `.agda-lib` files, library names and
//!   include paths;
//! * interface files ([`imports`], [`serialise`]).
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
//! The one command that *does* reach outside is `Cmd_load`, and it does so
//! through [`interaction_top::FileLoader`], a trait the caller implements —
//! `agda-cli`'s `interaction::PipelineLoader` runs the real front end behind
//! it.  Its result type, [`interaction_top::LoadResult`], has three arms:
//! "rejected", "cannot decide", and a success the **loader** must evidence.
//!
//! The success arm exists because `agda-cli`'s `typecheck.rs` grew one: a
//! `Verdict::Checked` carries an `audit::Certificate` that cannot be
//! constructed without every post-pass `errorWarnings` covers having run and
//! objected to nothing.  So `(agda2-status-action "Checked")` here and
//! `ragda File.agda` exiting 0 are deliberately the same statement, with the
//! same evidence and no second door.
//!
//! The *other* claim a clean load makes — `(agda2-goals-action '())`, "this
//! file has no holes" — is a different claim with different evidence, and
//! nothing in this crate may infer it from the first.  It is discharged by
//! the loader, which refuses to build the success arm for a file whose text
//! contains a `?` or a `{!`.  A protocol telling a user their file has no
//! holes because nothing looked is the worst answer this layer can give, and
//! that is what the split is for.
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
pub mod library;
pub mod loaded_file_cache;
pub mod options;
pub mod response;
pub mod rich;
pub mod serialise;

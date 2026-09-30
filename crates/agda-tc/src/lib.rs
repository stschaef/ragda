#![forbid(unsafe_code)]
//! `Agda.TypeChecking.*` and `Agda.Termination.*`: the type checker core.
//!
//! Rust module paths mirror the Haskell module tree, so
//! `Agda.TypeChecking.Monad.Base` is `agda_tc::monad::base`.  The one
//! exception is [`syntax_internal`], which is `Agda.Syntax.Internal`: it lives
//! here rather than in `agda-syntax` because the term arena that backs it is a
//! field of `TCState`.
//!
//! The architecture — the arena and its two tiers, the undo journal that
//! replaces upstream's whole-state snapshots, the constraint wake-up index and
//! the single abstract-machine evaluator — is specified in
//! `docs/TYPECHECKER-DESIGN.md`.  Read it before adding a module here.

pub mod check_internal;
pub mod compiled_clause;
pub mod constraints;
pub mod conversion;
pub mod coverage;
pub mod dialect;
pub mod free;
pub mod generalize;
pub mod i_apply_confluence;
pub mod instance_arguments;
pub mod meta_vars;
pub mod monad;
pub mod patterns;
pub mod polarity;
pub mod positivity;
pub mod pretty;
pub mod primitive;
pub mod reduce;
pub mod rules;
pub mod serialise;
pub mod substitute;
pub mod syntax_internal;
pub mod telescope;
pub mod termination;

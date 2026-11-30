#![forbid(unsafe_code)]
//! `Agda.TypeChecking.*` and `Agda.Termination.*`: the type checker core.
//!
//! Rust module paths mirror the Haskell module tree, so
//! `Agda.TypeChecking.Monad.Base` is `agda_tc::monad::base`.  The one
//! exception is [`syntax_internal`], which is `Agda.Syntax.Internal`: it lives
//! here rather than in `agda-syntax` because the term arena that backs it is a
//! field of `TCState`.
//!
//! The architecture rests on the arena and its two tiers, the undo journal
//! that replaces upstream's whole-state snapshots, the constraint wake-up
//! index and the single abstract-machine evaluator.  Read their module docs
//! before adding a module here.

pub mod check_internal;
pub mod compiled_clause;
pub mod confluence;
pub mod constraints;
pub mod error_names;
pub mod level_constraints;
pub mod conversion;
pub mod coverage;
pub mod dialect;
pub mod discrim_tree;
pub mod empty;
pub mod error_pretty;
pub mod forcing;
pub mod free;
pub mod generalize;
pub mod injectivity;
pub mod promote_state;
pub mod iapply_confluence;
pub mod instance_arguments;
pub mod interaction;
pub mod mem_guard;
pub mod meta_vars;
pub mod monad;
pub mod patterns;
pub mod opacity;
pub mod polarity;
pub mod projection_like;
pub mod positivity;
pub mod pretty;
pub mod primitive;
pub mod reconstruct_parameters;
pub mod reduce;
pub mod stats;
pub mod reflection;
pub mod rewriting;
pub mod rules;
pub mod sized_types;
pub mod serialise;
pub mod substitute;
pub mod syntax_internal;
pub mod lock;
pub mod telescope;
pub mod warning_pretty;
pub mod termination;

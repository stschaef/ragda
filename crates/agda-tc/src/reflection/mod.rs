//! Reflection: `Agda.TypeChecking.Quote`, `Agda.TypeChecking.EtaContract`
//! and (later stages) `Agda.TypeChecking.Unquote`.
//!
//! | upstream | here |
//! |---|---|
//! | `TypeChecking/Quote.hs` `quotingKit` | [`quote::QuotingKit`] |
//! | `TypeChecking/EtaContract.hs` `etaContract` | [`eta::eta_contract`] |
//!
//! # Refusals
//!
//! Every shape whose reflected form this port cannot produce *exactly* as
//! upstream does is a [`crate::monad::base::TCErr::NotImplemented`], never an
//! approximation: `quoteTerm` output is compared by the conversion checker, so
//! a reflected term that differs from upstream's in one constructor makes
//! `quoteTerm e ≡ ...` provable for the wrong right-hand side.

pub mod app;
pub mod decls;
pub mod defn;
pub mod eta;
pub mod eval;
pub mod quote;
pub mod reflected;
pub mod to_abstract;
pub mod unquote;

use crate::monad::base::{DepthErrorData, TCErr, Tc, TCM};

/// The depth budget for the structural walks in this module.  A term's
/// *depth* is user-controlled, so every walk here carries it rather than
/// trusting the Rust stack — the same arrangement `generalize`'s
/// `instantiate_full` uses.
pub(crate) const MAX_DEPTH: u32 = 2_000;

pub(crate) fn depth_check(tc: &Tc<'_>, d: u32, what: &'static str) -> TCM<()> {
    if d < MAX_DEPTH {
        return Ok(());
    }
    Err(TCErr::DepthExceeded(Box::new(DepthErrorData {
        what,
        limit: MAX_DEPTH,
        call: tc.env.call.clone(),
    })))
}

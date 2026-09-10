//! Mirrors `Agda.Utils.WithDefault`.
//!
//! Represents a boolean-ish option that starts out at its default value but
//! can still be overridden by an *implied* setting derived from another
//! flag, as distinct from the user explicitly setting it to what happens to
//! be the default (upstream's example: `--cubical` implies `--without-K`,
//! but only if the user hasn't set `--without-K` themselves; in the second
//! case, an explicit setting that contradicts the implied one is the user's
//! mistake to fix, not something to silently override).
//!
//! # Deviation from the Haskell original
//! Upstream encodes the default value as a *type-level* `Bool`
//! (`WithDefault' a (b :: Bool)`, via `DataKinds`/`KindSignatures`), so
//! `collapseDefault` and friends can recover "what is the default here"
//! purely from the type, with no value ever threaded for it -- a
//! `WithDefault' a 'True` cannot even be asked for a default of `False`.
//! Rust has no ergonomic type-level `Bool` short of const-generics
//! machinery that would cost more than it buys for what is, in practice, a
//! handful of command-line flags, so the default here is a plain runtime
//! value, supplied explicitly at every call site that needs it
//! ([`WithDefault::collapse_default`], [`WithDefault::keep_default`]). This
//! is a real trade-off, not a cosmetic one: the Haskell compiler rejects, at
//! compile time, a call site that gets the default wrong; this port only
//! catches that if a test happens to exercise the call site. Callers should
//! keep the default value next to the `WithDefault` it governs (e.g. as a
//! `const` beside the option's definition) rather than re-deriving it ad
//! hoc at each use.
//!
//! - The phantom-`Bool`-indexed type `WithDefault' a b` collapses to plain
//!   `WithDefault<A>`; the Haskell alias `WithDefault b = WithDefault' Bool
//!   b` is likewise just `WithDefault<bool>` here, needing no separate
//!   alias.
//! - `lensCollapseDefault`/`lensKeepDefault` (van Laarhoven lenses onto the
//!   collapsed value) are not ported: this crate has no general `Lens` type
//!   yet for these to target, and [`WithDefault::collapse_default`]/
//!   [`WithDefault::keep_default`] already give direct, if non-lens, access
//!   to the same behaviour (a lens-returning variant can be layered on once
//!   a `Lens` type exists).
//! - The `NFData` instance is not ported: it exists upstream only to force a
//!   value to WHNF, and every Rust value is already fully evaluated by
//!   construction.

use crate::boolean::Boolean;
use crate::null::Null;

/// `WithDefault' a` with the phantom default-tag dropped (see the module
/// deviation note); `A` is typically `bool`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WithDefault<A> {
    Default,
    Value(A),
}

impl<A> Default for WithDefault<A> {
    fn default() -> Self {
        WithDefault::Default
    }
}

/// The null value of `WithDefault<A>` is `Default`.
impl<A> Null for WithDefault<A> {
    fn is_null(&self) -> bool {
        matches!(self, WithDefault::Default)
    }
}

impl<A> WithDefault<A> {
    /// `setDefault`: if still at `Default`, set it to `v`; leave an already
    /// explicitly-set value alone.
    pub fn set_default(&mut self, v: A) {
        if let WithDefault::Default = self {
            *self = WithDefault::Value(v);
        }
    }

    /// `collapseDefault`, with the default value supplied explicitly instead
    /// of recovered from a type-level tag (see the module deviation note).
    pub fn collapse_default(self, default: A) -> A {
        match self {
            WithDefault::Default => default,
            WithDefault::Value(v) => v,
        }
    }

    /// `lensKeepDefault`'s update direction: set to `new`, but collapse back
    /// to `Default` if `new` happens to equal the (explicitly supplied)
    /// default value.
    pub fn keep_default(&mut self, new: A, default: &A)
    where
        A: PartialEq,
    {
        *self = if new == *default {
            WithDefault::Default
        } else {
            WithDefault::Value(new)
        };
    }

    /// `not'`: flip a boolean-valued `WithDefault`, leaving `Default` as
    /// `Default`. Upstream's version also flips the type-level default
    /// (`WithDefault b -> WithDefault (Not b)`); this port carries no
    /// default in the type to flip (see the module deviation note), so this
    /// is exactly the value-level half of upstream's definition.
    pub fn not(&self) -> Self
    where
        A: Boolean,
    {
        match self {
            WithDefault::Default => WithDefault::Default,
            WithDefault::Value(b) => WithDefault::Value(b.not()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn default_is_null_a_value_is_not() {
        assert!(WithDefault::<bool>::Default.is_null());
        assert!(!WithDefault::Value(true).is_null());
        assert!(WithDefault::<bool>::default().is_null());
    }

    #[test]
    fn set_default_only_overwrites_default() {
        let mut d = WithDefault::Default;
        d.set_default(true);
        assert_eq!(d, WithDefault::Value(true));

        let mut v = WithDefault::Value(false);
        v.set_default(true); // already explicitly set: unaffected
        assert_eq!(v, WithDefault::Value(false));
    }

    #[test]
    fn collapse_default_uses_the_supplied_default_only_when_unset() {
        assert_eq!(WithDefault::Default.collapse_default(true), true);
        assert_eq!(WithDefault::Value(false).collapse_default(true), false);
    }

    #[test]
    fn keep_default_folds_an_explicit_default_value_back_to_default() {
        let mut w = WithDefault::Default;
        w.keep_default(true, &true); // matches the default: stays collapsed
        assert_eq!(w, WithDefault::Default);

        let mut w = WithDefault::Default;
        w.keep_default(false, &true); // differs from the default: an explicit Value
        assert_eq!(w, WithDefault::Value(false));
    }

    #[test]
    fn not_flips_a_value_but_leaves_default_alone() {
        assert_eq!(WithDefault::Value(true).not(), WithDefault::Value(false));
        assert_eq!(WithDefault::<bool>::Default.not(), WithDefault::Default);
    }
}

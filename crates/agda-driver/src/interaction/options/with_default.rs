//! Mirrors `Agda.Utils.WithDefault` and the `Boolean`/`IsBool` classes of
//! `Agda.Utils.Boolean` that it depends on.
//!
//! # Representation notes
//!
//! Upstream, a pragma-option flag with a statically known default value has
//! type `WithDefault' a b`, where `b` is a type-level `Bool` naming the
//! default: `Default` means "the user hasn't touched this flag, use the
//! default", `Value v` means "the user set it explicitly to `v`, keep it even
//! if it happens to equal the default". Distinguishing these two matters
//! because *implying* one flag from another (`--cubical` implying
//! `--without-K`, say) must not override a value the user gave explicitly.
//!
//! Rust's const generics let us keep the same shape: [`WithDefault<T, D>`]
//! carries the default as a `bool` const parameter `D`, exactly as the
//! Haskell `DataKinds` promoted `'True`/`'False` do.
//!
//! # Deviation from the Haskell original
//!
//! The `Boolean`/`IsBool` classes canonically belong to `Agda.Utils.Boolean`,
//! i.e. `agda_utils::boolean` in this port, and `WithDefault` itself to
//! `Agda.Utils.WithDefault`, i.e. `agda_utils::with_default`. Neither exists
//! yet in the `agda-utils` crate (which this crate does not own), so both are
//! defined here for now. When they land upstream, this module should be
//! deleted and its uses repointed at the real ones; the API below is designed
//! to match exactly so that the swap is mechanical.

use std::fmt;

/// Two-element types built from a `bool`. `Agda.Utils.Boolean.Boolean`.
pub trait Boolean {
    fn from_bool(b: bool) -> Self;
}

/// Two-element types projected onto a `bool`. `Agda.Utils.Boolean.IsBool`.
pub trait IsBool {
    fn to_bool(&self) -> bool;
}

impl Boolean for bool {
    fn from_bool(b: bool) -> Self {
        b
    }
}

impl IsBool for bool {
    fn to_bool(&self) -> bool {
        *self
    }
}

/// A potentially-uninitialised value of type `T`, whose default (when
/// uninitialised) is the const parameter `DEFAULT`.
///
/// `WithDefault' a b` upstream; `WithDefault b = WithDefault' Bool b` is the
/// common case, and is what almost every [`crate::interaction::options::types::PragmaOptions`]
/// boolean field uses (`_optUseUnicode` is the one exception, with `T =`
/// [`crate::interaction::options::types::UnicodeOrAscii`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WithDefault<T, const DEFAULT: bool> {
    /// The user has not set this flag. `Default`.
    Default,
    /// The user set this flag explicitly. `Value`.
    Value(T),
}

impl<T, const DEFAULT: bool> Default for WithDefault<T, DEFAULT> {
    /// The `Null` instance upstream: `empty = Default`.
    fn default() -> Self {
        WithDefault::Default
    }
}

impl<T, const DEFAULT: bool> WithDefault<T, DEFAULT> {
    /// Is this value still at its default? `Agda.Utils.Null.null`.
    pub fn is_default(&self) -> bool {
        matches!(self, WithDefault::Default)
    }

    /// The value the user gave explicitly, if any.
    pub fn explicit(&self) -> Option<&T> {
        match self {
            WithDefault::Default => None,
            WithDefault::Value(v) => Some(v),
        }
    }
}

impl<T: Boolean + Clone, const DEFAULT: bool> WithDefault<T, DEFAULT> {
    /// Collapse a potentially-uninitialised value to a concrete `T`, using
    /// `DEFAULT` when it is still [`WithDefault::Default`].
    ///
    /// `collapseDefault`.
    pub fn collapse(&self) -> T {
        match self {
            WithDefault::Default => T::from_bool(DEFAULT),
            WithDefault::Value(v) => v.clone(),
        }
    }

    /// Set the value, but only if it is still at its default; an explicit
    /// value already present is left untouched.
    ///
    /// `setDefault`. This is how one pragma option implies another: implying
    /// `--without-K` from `--cubical` must not clobber an explicit
    /// `--with-K`.
    pub fn set_default(self, b: T) -> Self {
        match self {
            WithDefault::Default => WithDefault::Value(b),
            v => v,
        }
    }
}

impl<const DEFAULT: bool> WithDefault<bool, DEFAULT> {
    /// `not'`: negate, preserving `Default`-ness (and flipping which default
    /// the result should be read against — the type parameter flips too,
    /// which upstream expresses at the type level via `Not b`; here the
    /// caller picks the target default explicitly).
    pub fn negated<const NOT_DEFAULT: bool>(self) -> WithDefault<bool, NOT_DEFAULT> {
        match self {
            WithDefault::Default => WithDefault::Default,
            WithDefault::Value(b) => WithDefault::Value(!b),
        }
    }
}

impl<T: fmt::Display, const DEFAULT: bool> fmt::Display for WithDefault<T, DEFAULT> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WithDefault::Default => write!(f, "Default"),
            WithDefault::Value(v) => write!(f, "{v}"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn collapse_uses_the_const_default_when_unset() {
        let d: WithDefault<bool, true> = WithDefault::Default;
        assert!(d.collapse());
        let d2: WithDefault<bool, false> = WithDefault::Default;
        assert!(!d2.collapse());
    }

    #[test]
    fn collapse_returns_the_explicit_value_when_set() {
        let v: WithDefault<bool, true> = WithDefault::Value(false);
        assert!(!v.collapse());
    }

    #[test]
    fn set_default_does_not_clobber_an_explicit_value() {
        let v: WithDefault<bool, false> = WithDefault::Value(false);
        assert_eq!(v.set_default(true), WithDefault::Value(false));
        let d: WithDefault<bool, false> = WithDefault::Default;
        assert_eq!(d.set_default(true), WithDefault::Value(true));
    }

    #[test]
    fn is_default_and_explicit_agree() {
        let d: WithDefault<bool, true> = WithDefault::Default;
        assert!(d.is_default());
        assert_eq!(d.explicit(), None);
        let v: WithDefault<bool, true> = WithDefault::Value(false);
        assert!(!v.is_default());
        assert_eq!(v.explicit(), Some(&false));
    }
}

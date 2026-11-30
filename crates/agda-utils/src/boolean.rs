//! Mirrors `Agda.Utils.Boolean`.
//!
//! Boolean algebras, and types isomorphic to `Bool`, given default
//! implementations of `not`/`and`/`or` once a type says how it maps to and
//! from a `bool`.
//!
//! # Deviation from the Haskell original
//!
//! Haskell overloads the operator names `not`, `&&`, `||` themselves (via
//! `RebindableSyntax`/hiding `Prelude`'s). Rust cannot give user types the
//! `!`/`&&`/`||` operators (the latter two do not desugar through a trait at
//! all — they are short-circuiting control flow), so the methods are named
//! `not`, `and`, `or` instead. `Boolean`'s method-default-via-`IsBool`
//! trick (`default not :: IsBool a => a -> a`) becomes a blanket impl: every
//! `IsBool` type gets `Boolean` for free by round-tripping through `bool`,
//! and only [`Boolean::from_bool`] and [`IsBool::to_bool`] need to be given.
//!
//! `instance Boolean b => Boolean (a -> b)` (pointwise lifting of `Boolean`
//! to functions returning a `Boolean`) is not ported: nothing downstream
//! builds a `Boolean` instance for a function type, and Rust's closures do
//! not implement traits by return type without a wrapper newtype we would be
//! inventing for a single, unused instance.

/// `Agda.Utils.Boolean.Boolean`: types built from a `bool`.
pub trait Boolean: Sized {
    /// `fromBool`.
    fn from_bool(b: bool) -> Self;

    /// `true`.
    fn bool_true() -> Self {
        Self::from_bool(true)
    }

    /// `false`.
    fn bool_false() -> Self {
        Self::from_bool(false)
    }

    /// `not`.
    fn not(&self) -> Self;

    /// `(&&)`.
    fn and(&self, other: &Self) -> Self;

    /// `(||)`.
    fn or(&self, other: &Self) -> Self;

    /// `implies`.
    fn implies(&self, other: &Self) -> Self {
        other.or(&self.not())
    }

    /// `butNot`: set difference, dual to `implies`.
    fn but_not(&self, other: &Self) -> Self {
        self.and(&other.not())
    }
}

/// `Agda.Utils.Boolean.IsBool`: types isomorphic to `Bool`.
///
/// `Boolean::not`/`and`/`or` are supplied for free (see the module
/// deviation note) once a type implements this.
pub trait IsBool: Boolean + Eq {
    /// `toBool`.
    fn to_bool(&self) -> bool;

    /// `ifThenElse`.
    fn if_then_else<T>(&self, then: T, otherwise: T) -> T {
        if self.to_bool() {
            then
        } else {
            otherwise
        }
    }
}

impl Boolean for bool {
    fn from_bool(b: bool) -> Self {
        b
    }
    fn not(&self) -> Self {
        !*self
    }
    fn and(&self, other: &Self) -> Self {
        *self && *other
    }
    fn or(&self, other: &Self) -> Self {
        *self || *other
    }
}

impl IsBool for bool {
    fn to_bool(&self) -> bool {
        *self
    }
}

/// Blanket `not`/`and`/`or` for any [`IsBool`] type, matching the Haskell
/// `default` methods of class `Boolean` that dispatch through `IsBool`.
///
/// Types other than `bool` should implement [`Boolean::from_bool`] and
/// [`IsBool::to_bool`] and get this trio for free; see the module doc for why
/// `bool` itself is given a direct (non-blanket) impl instead.
pub fn not_via_bool<A: Boolean + IsBool>(a: &A) -> A {
    A::from_bool(!a.to_bool())
}

pub fn and_via_bool<A: Boolean + IsBool>(a: &A, b: &A) -> A {
    A::from_bool(a.to_bool() && b.to_bool())
}

pub fn or_via_bool<A: Boolean + IsBool>(a: &A, b: &A) -> A {
    A::from_bool(a.to_bool() || b.to_bool())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Clone, Copy, PartialEq, Eq, Debug)]
    struct Flag(bool);

    impl Boolean for Flag {
        fn from_bool(b: bool) -> Self {
            Flag(b)
        }
        fn not(&self) -> Self {
            not_via_bool(self)
        }
        fn and(&self, other: &Self) -> Self {
            and_via_bool(self, other)
        }
        fn or(&self, other: &Self) -> Self {
            or_via_bool(self, other)
        }
    }

    impl IsBool for Flag {
        fn to_bool(&self) -> bool {
            self.0
        }
    }

    #[test]
    fn bool_true_false_round_trip() {
        assert!(bool::bool_true());
        assert!(!bool::bool_false());
        assert_eq!(Flag::bool_true(), Flag(true));
    }

    #[test]
    fn iso_type_gets_not_and_or_for_free() {
        let t = Flag(true);
        let f = Flag(false);
        assert_eq!(t.not(), f);
        assert_eq!(t.and(&f), f);
        assert_eq!(t.or(&f), t);
    }

    #[test]
    fn implies_and_but_not_match_their_definitions() {
        let t = Flag(true);
        let f = Flag(false);
        assert_eq!(f.implies(&t), t.or(&f.not())); // by definition
        assert_eq!(f.implies(&f), f.not());
        assert_eq!(t.but_not(&f), t.and(&f.not()));
    }
}

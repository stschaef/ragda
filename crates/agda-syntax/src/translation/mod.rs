//! Mirrors `Agda.Syntax.Translation.*`: the conversions between the three
//! syntaxes.
//!
//! | Haskell                                      | here                     |
//! |----------------------------------------------|--------------------------|
//! | `Agda.Syntax.DoNotation`                     | [`do_notation`]          |
//! | `Agda.Syntax.Translation.ConcreteToAbstract` | [`concrete_to_abstract`] |
//! | `Agda.Syntax.Translation.AbstractToConcrete` | not ported               |
//! | `Agda.Syntax.Translation.InternalToAbstract` | not ported               |
//! | `Agda.Syntax.Translation.ReflectedToAbstract`| not ported               |
//!
//! There was no `Translation/` directory here at all before
//! [`concrete_to_abstract`] landed, and the original wave plan
//! does not list the module; see that module's header for what it covers and
//! what it does not.

pub mod concrete_to_abstract;
// `Agda.Syntax.DoNotation` is not under `Translation/` upstream, but it is a
// desugaring that only the scope checker calls, so it lives beside its one
// caller rather than in a directory of its own.
pub mod do_notation;
pub mod idiom_brackets;

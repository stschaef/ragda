//! Mirrors `Agda.Syntax.Translation.*`: the conversions between the three
//! syntaxes.
//!
//! | Haskell                                      | here                     |
//! |----------------------------------------------|--------------------------|
//! | `Agda.Syntax.Translation.ConcreteToAbstract` | [`concrete_to_abstract`] |
//! | `Agda.Syntax.Translation.AbstractToConcrete` | not ported               |
//! | `Agda.Syntax.Translation.InternalToAbstract` | not ported               |
//! | `Agda.Syntax.Translation.ReflectedToAbstract`| not ported               |
//!
//! There was no `Translation/` directory here at all before
//! [`concrete_to_abstract`] landed, and `TYPECHECKER-DESIGN.md` §5's wave plan
//! does not list the module; see that module's header for what it covers and
//! what it does not.

pub mod concrete_to_abstract;

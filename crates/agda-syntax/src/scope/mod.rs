//! Mirrors `Agda.Syntax.Scope.*`: the representation of scopes, i.e. of the
//! mapping from the concrete names the user writes to the abstract names the
//! type checker reads.
//!
//! | Haskell                          | here                     |
//! |----------------------------------|--------------------------|
//! | `Agda.Syntax.Scope.Base`         | [`base`]                 |
//! | `Agda.Syntax.Scope.Operator`     | [`operator`]             |
//! | `Agda.Syntax.Scope.State`        | [`state`]                |
//! | `Agda.Syntax.Scope.UnusedImports`| [`unused_imports`]       |
//! | `Agda.Syntax.Scope.Monad`        | [`monad`]                |
//!
//! `AbstractName`, `AbstractModule`, `KindOfName`, `WhyInScope` and
//! `NameMetadata` are *not* here: upstream moved them into
//! `Agda.Syntax.Abstract.Name`, so they live in
//! [`crate::abstract_syntax::name`].
//!
//! The three modules other than [`base`] are thin, and two of them are
//! `ScopeM` (= `TCM`) code upstream; see their own deviation notes for what
//! that means for the port.
//!
//! # Representation, and the checker that sits on it
//!
//! This is worth spelling out, because "scope" names two different things
//! upstream and they are in different modules here.
//!
//! [`base`], [`operator`], [`state`] and [`unused_imports`] are the scope
//! *representation* and the pure operations on it: 111 of the 111 top-level
//! definitions of `Scope.Base` (minus the `Applicative`-generic traversals and
//! `scopePolarities`, both noted in [`base`]), all 6 of `Scope.Operator`, all
//! 4 of `Scope.State` and all 8 of `Scope.UnusedImports`.  There is not one
//! `todo!` or `unimplemented!` in them.
//!
//! [`monad`] is the *stateful* half — `resolveName`, `bindName`, `openModule`,
//! `createModule`, `freshAbstractName`, `computeFixitiesAndPolarities`,
//! `checkNoShadowing` — and the scope *checker* proper, which turns a
//! [`crate::concrete::Module`] into abstract syntax, is
//! [`crate::translation::concrete_to_abstract`].  Upstream both are
//! `ScopeM = TCM`; here [`monad::ScopeM`] owns exactly the state they touch,
//! because `agda-tc` depends on `agda-syntax` and not the other way round.
//! See that module's header for the argument and for what `agda-tc` has to
//! supply (only [`monad::ImportResolver`]).
//!
//! So the entry point a caller wants is
//! [`crate::translation::concrete_to_abstract::scope_check_module`], and the
//! pipeline's `Stage::ScopeCheck` has something to call.
//!
//! The pure layer is separately exercised on real Agda source by
//! `tests/scope_real_input.rs`:
//!
//! * building a [`base::ScopeInfo`] and binding names into it
//!   ([`base::Scope::add_name_to_scope`], [`base::merge_scope`]);
//! * resolving concrete to abstract ([`base::ScopeInfo::scope_lookup`]) and
//!   back ([`base::ScopeInfo::inverse_scope_lookup_name`]);
//! * applying import directives with Agda's diagnostics
//!   ([`base::apply_import_directive_checked`]);
//! * supplying the notation scope to the mixfix operator parser, through the
//!   `impl NotationsInScope for ScopeInfo` in [`operator`].  That impl was
//!   written long before it was wired: `concrete::operators` is monad-free
//!   here and abstracts over its scope with a trait, and until [`monad`]
//!   landed the only implementor was a test mock.

pub mod base;
pub mod monad;
pub mod operator;
pub mod pmap;
pub mod state;
pub mod unused_imports;

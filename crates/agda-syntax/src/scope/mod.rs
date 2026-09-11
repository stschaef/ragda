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
//! | `Agda.Syntax.Scope.Monad`        | not ported (needs `TCM`) |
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
//! # There is no scope *checker* here
//!
//! This is worth spelling out, because "scope" names two different things
//! upstream and only one of them is in this crate.
//!
//! What is here is the scope *representation* and the pure operations on it:
//! 111 of the 111 top-level definitions of `Scope.Base` (minus the
//! `Applicative`-generic traversals and `scopePolarities`, both noted in
//! [`base`]), all 6 of `Scope.Operator`, all 4 of `Scope.State` and all 8 of
//! `Scope.UnusedImports`.  There is not one `todo!` or `unimplemented!` in the
//! module.
//!
//! What is *not* here is the thing that turns a parsed module into abstract
//! syntax:
//!
//! * `Agda.Syntax.Scope.Monad` (1168 lines) — `resolveName`, `bindName`,
//!   `openModule`, `createModule`, `copyScope`, `freshAbstractName`,
//!   `computeFixitiesAndPolarities`, `checkNoShadowing`.  All of it is
//!   `ScopeM = TCM`: it needs the name supply, the error/warning monad and the
//!   interface store.
//! * `Agda.Syntax.Translation.ConcreteToAbstract` (4219 lines) —
//!   `scopeCheckModule`, `ToAbstract` for every concrete form.  This is the
//!   scope checker proper, and it is also `TCM`.
//!
//! So a caller cannot "scope-check a [`crate::concrete::Module`]" yet: there
//! is no function that consumes a `Declaration` in this module at all (the
//! only concrete types it mentions are names and import directives).  The
//! pipeline's `Stage::ScopeCheck` therefore has nothing to call; it is
//! *blocked on `Scope.Monad` + `ConcreteToAbstract`*, which in turn are
//! blocked on `TCM`.
//!
//! What *is* reachable from outside the crate today, and is exercised on real
//! Agda source by `tests/scope_real_input.rs`:
//!
//! * building a [`base::ScopeInfo`] and binding names into it
//!   ([`base::Scope::add_name_to_scope`], [`base::merge_scope`]);
//! * resolving concrete to abstract ([`base::ScopeInfo::scope_lookup`]) and
//!   back ([`base::ScopeInfo::inverse_scope_lookup_name`]);
//! * applying import directives with Agda's diagnostics
//!   ([`base::apply_import_directive_checked`]);
//! * supplying the notation scope to the mixfix operator parser, through the
//!   `impl NotationsInScope for ScopeInfo` in [`operator`].  That impl is the
//!   one thing that was written but never wired: `concrete::operators` is
//!   monad-free here and abstracts over its scope with a trait, and until now
//!   the only implementor was a test mock, so
//!   [`crate::concrete::operators::parse_application`] could not be called
//!   with a real scope.

pub mod base;
pub mod operator;
pub mod state;
pub mod unused_imports;

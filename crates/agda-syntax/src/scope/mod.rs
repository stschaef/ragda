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

pub mod base;
pub mod operator;
pub mod state;
pub mod unused_imports;

#![forbid(unsafe_code)]
//! Shared low-level utilities for the Rust Agda/Mikan implementation.
//!
//! Corresponds loosely to `Agda.Utils.*` in the Haskell sources, but leans on
//! the Rust standard library wherever the Haskell code was working around
//! laziness or the lack of mutable state.

pub mod bimap;
pub mod boolean;
pub mod favorites;
pub mod file_name;
pub mod impossible;
pub mod interner;
pub mod list1;
pub mod null;
pub mod partial_ord;
pub mod po_monoid;
pub mod semi_ring;
pub mod singleton;
pub mod size;
pub mod suffix;
pub mod trie;
pub mod var_set;

pub use bimap::{BiMap, HasTag};
pub use boolean::{Boolean, IsBool};
pub use favorites::Favorites;
pub use file_name::AbsolutePath;
pub use interner::{Symbol, intern, resolve, with_resolved};
pub use list1::List1;
pub use null::Null;
pub use partial_ord::{Comparable, PartialOrdering};
pub use po_monoid::{LeftClosedPOMonoid, POMonoid, POSemigroup};
pub use semi_ring::{SemiRing, StarSemiRing};
pub use singleton::Singleton;
pub use size::{HasSize, SizedThing};
pub use suffix::Suffix;
pub use trie::Trie;
pub use var_set::VarSet;

// -----------------------------------------------------------------------
// Haskell utility modules subsumed by the Rust standard library
// -----------------------------------------------------------------------
//
// The Haskell `Agda.Utils.*` tree contains a long tail of modules that exist
// only to work around Haskell's laziness, its lack of mutable state, or a
// missing standard-library function. None of that reason to exist survives
// the move to Rust; the table below records, for every such module, what a
// caller should reach for instead, so that a reader diffing the two trees
// can see that nothing was silently dropped.
//
// This list, and the individual "why skipped" notes left in the modules
// below it, is maintained by whichever agent last triaged `Agda.Utils.*`;
// see `PORTING.md` for the porting conventions it follows.

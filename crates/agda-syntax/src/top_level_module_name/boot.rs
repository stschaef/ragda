//! Mirrors `Agda.Syntax.TopLevelModuleName.Boot`.
//!
//! In Haskell this is a separate "boot" module purely to break an import cycle
//! with `Agda.Syntax.Position`.  Rust has no such restriction between modules
//! of one crate, but the split is kept so that the correspondence with the
//! original tree stays one-to-one.

use agda_utils::{List1, Symbol};
use std::hash::{Hash, Hasher};

/// A hash of a top-level module name.
///
/// Agda uses this as the *identity* of a module: interface files and the
/// `BiMap` of loaded modules are keyed by it.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]
pub struct ModuleNameHash(pub u64);

impl ModuleNameHash {
    /// `noModuleNameHash` in the Haskell sources.
    pub const NONE: ModuleNameHash = ModuleNameHash(0);

    pub fn is_none(self) -> bool {
        self.0 == 0
    }
}

impl std::fmt::Debug for ModuleNameHash {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "ModuleNameHash {}", self.0)
    }
}

/// The dot-separated components of a top-level module name, e.g.
/// `["Data", "List", "Base"]`.
pub type TopLevelModuleNameParts = List1<Symbol>;

/// A module name that names a source file, generic over the kind of range
/// information attached to it.
///
/// # Deviation from the Haskell original
///
/// Upstream derives `Eq`/`Ord`/`Hashable` *from `moduleNameId` alone*, so two
/// distinct module names that happened to collide in 64 bits would be
/// identified with each other.  Here `Eq` and `Ord` compare the interned
/// `parts`, which is both collision-free and no more expensive: the parts are
/// `u32` symbols, so the comparison is a short integer-slice compare.  `Hash`
/// still uses the precomputed id, so hashing stays O(1).
#[derive(Clone, Debug)]
pub struct TopLevelModuleName<R> {
    pub range: R,
    pub id: ModuleNameHash,
    pub parts: TopLevelModuleNameParts,
    /// Was this module name constructed from a file name rather than declared
    /// in the file?
    pub inferred: bool,
}

impl<R> PartialEq for TopLevelModuleName<R> {
    fn eq(&self, other: &Self) -> bool {
        // Fast path: the ids differ, so the names certainly do.
        self.id == other.id && self.parts.as_slice() == other.parts.as_slice()
    }
}

impl<R> Eq for TopLevelModuleName<R> {}

impl<R> PartialOrd for TopLevelModuleName<R> {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl<R> Ord for TopLevelModuleName<R> {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Lexicographic in the module name's components, comparing the text so
        // that the order is the one a user would expect from a sorted listing.
        let a = self.parts.iter().map(|s| s.as_str());
        let b = other.parts.iter().map(|s| s.as_str());
        a.cmp(b)
    }
}

impl<R> Hash for TopLevelModuleName<R> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.id.hash(state);
    }
}

impl<R> TopLevelModuleName<R> {
    /// Replace the range component, as `fmap` does in Haskell.
    pub fn map_range<S>(self, f: impl FnOnce(R) -> S) -> TopLevelModuleName<S> {
        TopLevelModuleName {
            range: f(self.range),
            id: self.id,
            parts: self.parts,
            inferred: self.inferred,
        }
    }

    /// The module name rendered with dots, e.g. `Data.List.Base`.
    pub fn to_dotted_string(&self) -> String {
        let mut out = String::new();
        for (i, part) in self.parts.iter().enumerate() {
            if i > 0 {
                out.push('.');
            }
            out.push_str(part.as_str());
        }
        out
    }
}

impl<R> std::fmt::Display for TopLevelModuleName<R> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (i, part) in self.parts.iter().enumerate() {
            if i > 0 {
                f.write_str(".")?;
            }
            f.write_str(part.as_str())?;
        }
        Ok(())
    }
}

//! Mirrors `Agda.Syntax.TopLevelModuleName`.
//!
//! A *top-level* module name is the name in a file's module header, e.g.
//! `Data.List.Base`.  Agda keys interfaces, the module graph and the `Range`
//! machinery by it, so the type comes in two flavours, both of which live in
//! [`boot`]:
//!
//! * [`RawTopLevelModuleName`] — the dotted components, compared component by
//!   component (linear time);
//! * [`TopLevelModuleName`] — the same, plus a [`ModuleNameHash`] computed once
//!   so that comparisons are constant time.
//!
//! The hash is *not* a property of the name: it is assigned by
//! `Agda.TypeChecking.Monad.State.topLevelModuleName`, which is also
//! responsible for detecting collisions.  [`unsafe_top_level_module_name`] is
//! the unchecked constructor, named as upstream names it.
//!
//! # Deviation from the Haskell original
//!
//! * `TopLevelModuleName' Range` is written `TopLevelModuleName<Range>`; no
//!   alias is introduced, since the generic type already carries the name.
//! * `Ord` on [`RawTopLevelModuleName`] compares the *text* of the interned
//!   components rather than their symbol indices, so that a sorted listing of
//!   module names does not depend on the order in which they were parsed.  This
//!   matches `boot`'s ordering of [`TopLevelModuleName`].
//! * [`hash_raw_top_level_module_name`] maps a hash of zero to 1; see its
//!   documentation.
//! * `rawTopLevelModuleNameForModuleName` and `rawTopLevelModuleNameForModule`
//!   are *not* ported here: they need `Agda.Syntax.Abstract.Name.ModuleName`
//!   and `Agda.Syntax.Concrete.Module`, neither of which exists yet.  They are
//!   thin wrappers around the same three fields as
//!   [`raw_top_level_module_name_for_qname`] and should be added next to it
//!   when those types land.
//! * The lens `lensTopLevelModuleNameParts` is just the public `parts` field.

pub mod boot;

pub use boot::{ModuleNameHash, TopLevelModuleName, TopLevelModuleNameParts};

use crate::concrete::name::{string_name_parts, IsNoName, Name, NameInScope, QName};
use crate::position::{HasRange, KillRange, Range, SetRange};
use agda_utils::{intern, AbsolutePath, List1, Symbol};
use std::cmp::Ordering;
use std::path::{Path, PathBuf};

/* -------------------------------------------------------------------------- */
/* Raw top-level module names                                                 */
/* -------------------------------------------------------------------------- */

/// A top-level module name with linear-time comparisons.
#[derive(Clone, Debug)]
pub struct RawTopLevelModuleName {
    pub range: Range,
    pub parts: TopLevelModuleNameParts,
    /// Was this module name constructed from a file name rather than declared
    /// in the file?
    pub inferred: bool,
}

impl RawTopLevelModuleName {
    /// `size`: the number of dot-separated components.
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// Always `false`; a module name has at least one component.
    pub fn is_empty(&self) -> bool {
        false
    }
}

/// As upstream, only the components are compared: neither the range nor the
/// `inferred` flag is part of a module name's identity.
impl PartialEq for RawTopLevelModuleName {
    fn eq(&self, other: &Self) -> bool {
        self.parts.as_slice() == other.parts.as_slice()
    }
}

impl Eq for RawTopLevelModuleName {}

impl Ord for RawTopLevelModuleName {
    fn cmp(&self, other: &Self) -> Ordering {
        let a = self.parts.iter().map(|s| s.as_str());
        let b = other.parts.iter().map(|s| s.as_str());
        a.cmp(b)
    }
}

impl PartialOrd for RawTopLevelModuleName {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Consistent with [`PartialEq`]: interned components hash by symbol, and equal
/// text always interns to the same symbol.
impl std::hash::Hash for RawTopLevelModuleName {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.parts.as_slice().hash(state);
    }
}

/// `rawTopLevelModuleNameToString`: the components joined with dots.
impl std::fmt::Display for RawTopLevelModuleName {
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

impl HasRange for RawTopLevelModuleName {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl SetRange for RawTopLevelModuleName {
    fn set_range(self, r: Range) -> Self {
        RawTopLevelModuleName { range: r, ..self }
    }
}

impl KillRange for RawTopLevelModuleName {
    fn kill_range(self) -> Self {
        self.set_range(Range::None)
    }
}

impl IsNoName for RawTopLevelModuleName {
    fn is_no_name(&self) -> bool {
        self.parts.len() == 1 && self.parts.head().as_str() == "_"
    }
}

/* -------------------------------------------------------------------------- */
/* Hashing                                                                    */
/* -------------------------------------------------------------------------- */

/// `Data.Digest.Murmur64`'s `murmur_m` and `murmur_r` (murmur-hash-0.1.0.11).
const MURMUR_M: u64 = 0xc6a4_a793_5bd1_e995;
const MURMUR_R: u32 = 47;
/// `defaultSeed = 0xdeadbeef -- not 0, otherwise hash64 [0] == hash64 []`.
const MURMUR_SEED: u64 = 0xdead_beef;

/// `Agda.Utils.Hash.hashString = asWord64 . hash64` (`Utils/Hash.hs:46`), at
/// `String`.
///
/// murmur-hash-0.1.0.11, `Data/Digest/Murmur64.hs`:
///
/// ```haskell
/// hash64 = hash64WithSeed defaultSeed
/// hash64WithSeed seed a = hash64End (hash64Add a (Hash64 seed))
/// instance Hashable64 a => Hashable64 [a] where hash64Add = hash64AddFoldable
/// instance Hashable64 Char where hash64Add c = hash64AddInt (ord c)
/// hash64AddWord64 k (Hash64 h) =
///   let k1 = k * murmur_m; k2 = k1 `xor` (k1 `shiftR` murmur_r); k3 = k2 * murmur_m
///       h1 = h * murmur_m; h2 = h1 `xor` k3
///   in Hash64 h2
/// hash64End (Hash64 h) =
///   let h1 = h `xor` (h `shiftR` murmur_r); h2 = h1 * murmur_m
///       h3 = h2 `xor` (h2 `shiftR` murmur_r)
///   in Hash64 h3
/// ```
///
/// A Haskell `String` is a list of code points, so the fold is over `char`s,
/// not UTF-8 bytes.
#[must_use]
pub fn hash_string(s: &str) -> u64 {
    let mut h = MURMUR_SEED;
    for c in s.chars() {
        let k = u64::from(c).wrapping_mul(MURMUR_M);
        let k = (k ^ (k >> MURMUR_R)).wrapping_mul(MURMUR_M);
        h = h.wrapping_mul(MURMUR_M) ^ k;
    }
    let h = h ^ (h >> MURMUR_R);
    let h = h.wrapping_mul(MURMUR_M);
    h ^ (h >> MURMUR_R)
}

/// `hashRawTopLevelModuleName = ModuleNameHash . hashString .
/// rawTopLevelModuleNameToString` (`Syntax/TopLevelModuleName.hs:94`).
///
/// The values are upstream's, and that is observable: `primQNameToWord64s`
/// returns a name's module hash as its second component, and `Ord NameId`
/// compares it after the counter.  It is also a pure function of the dotted
/// name (stable within a run, across runs and across builds), which is what
/// interface files need.
///
/// # Deviation
///
/// Zero is `noModuleNameHash` ([`ModuleNameHash::NONE`]).  Upstream does not
/// guard against a module name hashing to it; this port maps that case
/// (probability 2^-64 per name) to 1, so that `NONE` stays unambiguous.
pub fn hash_raw_top_level_module_name(m: &RawTopLevelModuleName) -> ModuleNameHash {
    hash_dotted_module_name(&m.to_string())
}

/// [`hash_raw_top_level_module_name`], given the dotted name directly.
///
/// `rawTopLevelModuleNameToString` is the only thing the hash depends on, and
/// the two callers that have to agree with each other — the file on the command
/// line (`agda_cli::pipeline::scope_check`) and a module reached through an
/// `import` (`agda_cli::imports::FileImports::load`) — both hold the dotted
/// string and neither holds a `RawTopLevelModuleName`.  Interning the parts
/// only to join them again would be the only work either of them did.
///
/// # Why this matters more than it looks
///
/// A `ModuleNameHash` is the module half of every [`NameId`] the scope check
/// mints, and a `NameId` is the identity of an `A.QName` — `Name`'s `PartialEq`
/// is `self.id == other.id` and nothing else.  So this function decides whether
/// "the name `A.zero`" means the same thing in two different runs.  Anything
/// that assigns the hash from *load order* instead makes a name's identity a
/// function of which file was on the command line, which is precisely what an
/// interface file cannot survive: the definitions in `A.agdai` would be keyed
/// under one identity when `A` is checked and another when `A` is imported.
///
/// [`NameId`]: crate::abstract_syntax::name::NameId
#[must_use]
pub fn hash_dotted_module_name(dotted: &str) -> ModuleNameHash {
    let h = hash_string(dotted);
    ModuleNameHash(if h == 0 { 1 } else { h })
}

/* -------------------------------------------------------------------------- */
/* Building raw names                                                         */
/* -------------------------------------------------------------------------- */

/// `rawTopLevelModuleNameForQName`: read a qualified name as a module name.
///
/// The qualified name is assumed to be a top-level module name, i.e. every
/// component is an ordinary identifier.
pub fn raw_top_level_module_name_for_qname(q: &QName) -> RawTopLevelModuleName {
    RawTopLevelModuleName {
        range: q.range(),
        parts: q.qname_parts().map(|n| intern(&n.to_raw_name())),
        inferred: q.is_no_name(),
    }
}

/* -------------------------------------------------------------------------- */
/* Top-level module names                                                     */
/* -------------------------------------------------------------------------- */

/// `unsafeTopLevelModuleName`: pair a raw name with a hash.
///
/// "Unsafe" as upstream means it: this does not check that the hash is free of
/// collisions.  That is `Agda.TypeChecking.Monad.State.topLevelModuleName`'s
/// job.  (Nothing here is `unsafe` in the Rust sense; the crate forbids that.)
pub fn unsafe_top_level_module_name(
    m: RawTopLevelModuleName,
    h: ModuleNameHash,
) -> TopLevelModuleName<Range> {
    TopLevelModuleName {
        range: m.range,
        id: h,
        parts: m.parts,
        inferred: m.inferred,
    }
}

impl<R> TopLevelModuleName<R> {
    /// `size`: the number of dot-separated components.
    pub fn len(&self) -> usize {
        self.parts.len()
    }

    /// Always `false`; a module name has at least one component.
    pub fn is_empty(&self) -> bool {
        false
    }
}

impl TopLevelModuleName<Range> {
    /// `rawTopLevelModuleName`: forget the hash.
    pub fn raw(&self) -> RawTopLevelModuleName {
        RawTopLevelModuleName {
            range: self.range.clone(),
            parts: self.parts.clone(),
            inferred: self.inferred,
        }
    }

    /// Drop the range, giving the form stored in a
    /// [`crate::position::RangeFile`].
    ///
    /// This is what keeps the `RangeFile` -> `Range` -> `SrcFile` cycle finite;
    /// see [`crate::position`].
    pub fn forget_range(self) -> TopLevelModuleName<()> {
        self.map_range(|_| ())
    }

    /// `topLevelModuleNameToQName`.
    ///
    /// The range of every [`Name`] part is the whole range of the module name,
    /// and every part is marked [`NameInScope::NotInScope`], as upstream.
    pub fn to_qname(&self) -> QName {
        let r = self.range.clone();
        let mk = |s: Symbol| Name::Name {
            range: r.clone(),
            in_scope: NameInScope::NotInScope,
            parts: string_name_parts(s.as_str()),
        };
        let mut it = self.parts.iter().rev();
        let last = *it.next().expect("module names are non-empty");
        let mut q = QName::QName(mk(last));
        for &p in it {
            q = QName::Qual(mk(p), std::sync::Arc::new(q));
        }
        q
    }

    /// `moduleNameToFileName`: `A.B.C` with extension `agda` becomes
    /// `A/B/C.agda`, relative to the project root.
    pub fn to_file_name(&self, ext: &str) -> PathBuf {
        let mut path = PathBuf::new();
        for part in self.parts.init() {
            path.push(part.as_str());
        }
        // Haskell's `<.>`, which appends (never replaces) and inserts the dot
        // only if the extension does not already carry one.
        let mut file = self.parts.last().as_str().to_owned();
        if !ext.is_empty() {
            if !ext.starts_with('.') {
                file.push('.');
            }
            file.push_str(ext);
        }
        path.push(file);
        path
    }
}

impl HasRange for TopLevelModuleName<Range> {
    fn range(&self) -> Range {
        self.range.clone()
    }
}

impl SetRange for TopLevelModuleName<Range> {
    fn set_range(self, r: Range) -> Self {
        TopLevelModuleName { range: r, ..self }
    }
}

impl KillRange for TopLevelModuleName<Range> {
    fn kill_range(self) -> Self {
        self.set_range(Range::None)
    }
}

/// `projectRoot`: the directory a module's file tree is rooted at.
///
/// If the module `A.B.C` is located in the file `/foo/A/B/C.agda`, then the
/// root is `/foo/`: one directory step per component of the module name.
///
/// Precondition: the module name is well-formed, i.e. the file really is at the
/// path its module name dictates.
pub fn project_root(file: AbsolutePath, m: &TopLevelModuleName<Range>) -> AbsolutePath {
    let mut p: &Path = file.as_path();
    for _ in 0..m.len() {
        // `takeDirectory "/" == "/"`: the root is its own parent.
        p = p.parent().unwrap_or(p);
    }
    AbsolutePath::from_absolute(p)
}

/// The components of a dotted module name, for tests and for callers that have
/// a string rather than a parsed name.
///
/// Not in the Haskell original, where the same thing is spelled
/// `List1.fromList . splitOn "."`.
pub fn parts_from_dotted(s: &str) -> TopLevelModuleNameParts {
    List1::from_vec(s.split('.').map(intern).collect()).expect("non-empty module name")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::concrete::name::simple_name;

    fn raw(s: &str) -> RawTopLevelModuleName {
        RawTopLevelModuleName {
            range: Range::None,
            parts: parts_from_dotted(s),
            inferred: false,
        }
    }

    fn named(s: &str) -> TopLevelModuleName<Range> {
        let r = raw(s);
        let h = hash_raw_top_level_module_name(&r);
        unsafe_top_level_module_name(r, h)
    }

    #[test]
    fn raw_names_print_dotted() {
        assert_eq!(raw("Data.List.Base").to_string(), "Data.List.Base");
        assert_eq!(raw("A").to_string(), "A");
        assert_eq!(raw("Data.List.Base").len(), 3);
    }

    /// The values are upstream's: each was read off agda 2.9.0 as the second
    /// component of `primQNameToWord64s (quote x)` for a name `x` of that
    /// module.  If this test fails, the on-disk interface format has changed
    /// and its version number has to change with it.
    #[test]
    fn the_hash_is_upstreams_murmur64() {
        assert_eq!(
            hash_raw_top_level_module_name(&raw("Agda.Builtin.Nat")),
            ModuleNameHash(13537827747504913145)
        );
        assert_eq!(
            hash_raw_top_level_module_name(&raw("W2")),
            ModuleNameHash(8087878517773674380)
        );
    }

    #[test]
    fn the_hash_is_a_function_of_the_dotted_name_only() {
        let mut with_range = raw("Data.List");
        with_range.range = Range::beginning_of_file(crate::position::SrcFile::NONE);
        with_range.inferred = true;
        assert_eq!(
            hash_raw_top_level_module_name(&with_range),
            hash_raw_top_level_module_name(&raw("Data.List"))
        );
        // Distinct names get distinct hashes (no accidental collisions here).
        assert_ne!(
            hash_raw_top_level_module_name(&raw("Data.List")),
            hash_raw_top_level_module_name(&raw("Data.Lists"))
        );
        // And the reserved "no hash" value is never produced.
        assert!(!hash_raw_top_level_module_name(&raw("A")).is_none());
    }

    #[test]
    fn equality_ignores_range_and_inferred() {
        let mut a = raw("Data.List");
        a.inferred = true;
        a.range = Range::beginning_of_file(crate::position::SrcFile::NONE);
        assert_eq!(a, raw("Data.List"));
        assert_ne!(a, raw("Data.Lists"));
    }

    #[test]
    fn ordering_is_lexicographic_in_the_components() {
        assert!(raw("Data.List") < raw("Data.Lists"));
        assert!(raw("Data.List") < raw("Data.List.Base"));
        assert!(raw("A.Z") < raw("B.A"));
    }

    #[test]
    fn a_lone_underscore_is_the_no_name_module() {
        assert!(raw("_").is_no_name());
        assert!(!raw("A").is_no_name());
        assert!(!raw("_._").is_no_name());
    }

    #[test]
    fn qname_round_trip() {
        let q = QName::QName(simple_name("Data"))
            .qualify(simple_name("List"))
            .qualify(simple_name("Base"));
        let r = raw_top_level_module_name_for_qname(&q);
        assert_eq!(r.to_string(), "Data.List.Base");
        assert!(!r.inferred);
        // ... and back.
        let m = unsafe_top_level_module_name(r, ModuleNameHash::NONE);
        assert_eq!(m.to_qname().to_string(), "Data.List.Base");
        assert_eq!(m.to_qname().qname_parts().len(), 3);
    }

    #[test]
    fn an_anonymous_module_name_is_inferred() {
        let q = QName::QName(Name::no_name_());
        let r = raw_top_level_module_name_for_qname(&q);
        assert!(r.inferred);
        assert_eq!(r.to_string(), "_");
        assert!(r.is_no_name());
    }

    #[test]
    fn qname_parts_of_a_module_name_are_not_in_scope() {
        use crate::concrete::name::LensInScope;
        let m = named("Data.List");
        for p in m.to_qname().qname_parts().iter() {
            assert_eq!(p.is_in_scope(), NameInScope::NotInScope);
        }
    }

    #[test]
    fn file_names_follow_the_dots() {
        assert_eq!(
            named("Data.List.Base").to_file_name("agda"),
            PathBuf::from("Data/List/Base.agda")
        );
        // A leading dot in the extension is not doubled.
        assert_eq!(
            named("Data.List.Base").to_file_name(".agdai"),
            PathBuf::from("Data/List/Base.agdai")
        );
        assert_eq!(named("A").to_file_name("agda"), PathBuf::from("A.agda"));
        assert_eq!(named("A").to_file_name(""), PathBuf::from("A"));
    }

    #[test]
    fn project_root_strips_one_directory_per_component() {
        let file = AbsolutePath::from_absolute("/foo/A/B/C.agda");
        assert_eq!(project_root(file, &named("A.B.C")).as_str(), "/foo");
        let file = AbsolutePath::from_absolute("/foo/C.agda");
        assert_eq!(project_root(file, &named("C")).as_str(), "/foo");
        // Walking off the top of the file system stops at the root.
        let file = AbsolutePath::from_absolute("/C.agda");
        assert_eq!(project_root(file, &named("A.B.C")).as_str(), "/");
    }

    #[test]
    fn raw_round_trips_through_the_hashed_form() {
        let m = named("Data.List.Base");
        assert_eq!(m.raw(), raw("Data.List.Base"));
        assert_eq!(m.len(), 3);
        assert!(m.clone().kill_range().range.is_none());
        assert_eq!(
            m.clone().forget_range().to_dotted_string(),
            "Data.List.Base"
        );
    }
}

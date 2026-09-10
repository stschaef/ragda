//! Mirrors the parts of `Agda.TypeChecking.Serialise.Instances.Common` whose
//! types are already ported: positions, ranges, file types, and the small
//! identifier newtypes of `Agda.Syntax.Common`.
//!
//! # Two things upstream does here that are easy to miss
//!
//! **Ranges are thrown away.**
//!
//! ```haskell
//! -- | Ranges are always deserialised as 'noRange'.
//! instance EmbPrj Range where
//!   icod_ _ = icodeN' ()
//!   value _ = return noRange
//! ```
//!
//! Every `Range` in an interface — and the internal syntax is *full* of them —
//! costs one shared node holding `()` and comes back as `noRange`.  Only two
//! ranges survive: `nameBindingSite`, through the [`SerialisedRange`] wrapper,
//! because "go to definition" needs it; and the ranges reachable from the
//! scope, for the same reason.  We keep the policy exactly, because it is not
//! an optimisation, it is *semantics*: an interface is relocatable, and a
//! range that pointed into a file the importer does not have would be a lie.
//!
//! **A serialised range names a module, not a file.**
//!
//! ```haskell
//! instance EmbPrj RangeFile where
//!   icod_ (RangeFile _ Nothing)  = __IMPOSSIBLE__
//!   icod_ (RangeFile _ (Just a)) = icode a
//!   value r = do { m <- value r; ... findFile'' incs m ... }
//! ```
//!
//! The interface stores the *top-level module name* and the reader turns it
//! back into a path with the current include directories.  That is what makes
//! a `_build` directory movable between machines.  It also means decoding a
//! range needs the include path, which is why [`SerialisedRange`] here stops
//! at the module name and leaves resolution to the caller: see the gap note
//! at [`SerialisedRange`].
//!
//! # Invariants
//!
//! * `Range` round-trips to [`Range::None`], never to anything else.  Tested.
//! * [`SerialisedRange`] round-trips its intervals exactly, and preserves the
//!   `Range::One` / `Range::Many` distinction by reconstructing through
//!   `Range::from_intervals`, which restores the representation invariant.

use crate::interaction::serialise::base::{Dec, Decode, Enc, Encode, Error, Result};
use agda_syntax::common::{FileType, MetaId, ModuleNameHash, NameId, OpaqueId, ProblemId};
use agda_syntax::position::{Interval, Position, Range};
use agda_syntax::top_level_module_name::boot::TopLevelModuleName;
use agda_utils::{intern, List1, Symbol};

/* -------------------------------------------------------------------------- */
/* Symbols                                                                    */
/* -------------------------------------------------------------------------- */

/// Interned identifiers go through the interface string table and are
/// re-interned on the way in.
///
/// # Deviation from the Haskell original
///
/// Upstream's `stringD`/`sTextD` tables are per interface: the string
/// `"Cubical.Foundations.Prelude"` appears in the decoded heap once for every
/// interface that mentions it.  Measured over 120 modules of
/// `cubical-categorical-logic`, 88 545 stored strings reduce to 10 307
/// distinct ones — a factor of **8.6** that upstream pays in full and we do
/// not, because `agda_utils::intern` is process-wide.
impl Encode for Symbol {
    fn encode(&self, e: &mut Enc) {
        e.put_interned(self.as_str());
    }
}

impl Decode for Symbol {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        Ok(intern(d.get_interned()?))
    }
}

/* -------------------------------------------------------------------------- */
/* Positions and ranges                                                       */
/* -------------------------------------------------------------------------- */

impl Encode for Position {
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(self.pos as u64);
        e.w.uvarint(self.line as u64);
        e.w.uvarint(self.col as u64);
    }
}

impl Decode for Position {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let at = d.r.pos();
        let p = Position {
            pos: small(d.r.uvarint()?, at)?,
            line: small(d.r.uvarint()?, at)?,
            col: small(d.r.uvarint()?, at)?,
        };
        if !p.invariant() {
            return Err(Error::Malformed {
                at,
                what: "Position (all components count from 1)",
            });
        }
        Ok(p)
    }
}

fn small(v: u64, at: usize) -> Result<u32> {
    u32::try_from(v).map_err(|_| Error::Malformed {
        at,
        what: "position component",
    })
}

impl Encode for Interval {
    fn encode(&self, e: &mut Enc) {
        // Deviation: the end position is written as a *delta* from the start.
        // Intervals are almost always a single token wide, so all three deltas
        // are one varint byte; upstream writes six independent `Word32`s
        // through the node table. This is only used inside `SerialisedRange`,
        // which is rare, but it costs nothing to get right.
        self.start.encode(e);
        e.w.uvarint((self.end.pos - self.start.pos) as u64);
        e.w.uvarint((self.end.line - self.start.line) as u64);
        e.w.uvarint(self.end.col as u64);
    }
}

impl Decode for Interval {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let at = d.r.pos();
        let start = Position::decode(d)?;
        let dpos = small(d.r.uvarint()?, at)?;
        let dline = small(d.r.uvarint()?, at)?;
        let col = small(d.r.uvarint()?, at)?;
        let end = Position {
            pos: start.pos + dpos,
            line: start.line + dline,
            col,
        };
        let i = Interval { start, end };
        if !i.invariant() {
            return Err(Error::Malformed {
                at,
                what: "Interval (start <= end)",
            });
        }
        Ok(i)
    }
}

/// `instance EmbPrj Range`: written as nothing, read back as `noRange`.
impl Encode for Range {
    fn encode(&self, _e: &mut Enc) {}
}

impl Decode for Range {
    fn decode(_d: &mut Dec<'_>) -> Result<Self> {
        Ok(Range::None)
    }
}

/// `newtype SerialisedRange`: a range that *is* written out.
///
/// Used for `nameBindingSite` and inside the scope.  The file is identified by
/// its top-level module name, which is what makes the interface relocatable.
///
/// # Gap
///
/// Decoding yields the module name rather than a live
/// [`agda_syntax::position::SrcFile`], because turning a module name back into
/// a path is `findFile''` — it needs the include directories and it mutates
/// the `ModuleToSource` map, neither of which exists in this port yet.  The
/// caller supplies the last step:
///
/// ```ignore
/// let sr = SerialisedRange::decode(&mut d)?;
/// let range = sr.resolve(|m| src_file_for_module(m, &include_dirs))?;
/// ```
///
/// See `docs/INTERFACE-DESIGN.md` §9, gap G3.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SerialisedRange {
    /// `rangeFile`, as a module name.  `None` for a range with no file, which
    /// upstream cannot represent (`icod_ (RangeFile _ Nothing) = __IMPOSSIBLE__`)
    /// but which our `Range::None` and file-less ranges need.
    pub file: Option<TopLevelModuleName<()>>,
    pub intervals: Vec<Interval>,
}

impl SerialisedRange {
    /// Rebuild a [`Range`], given a way to turn a module name into a
    /// `SrcFile`.
    pub fn resolve<F>(self, mut src_file: F) -> Range
    where
        F: FnMut(&TopLevelModuleName<()>) -> agda_syntax::position::SrcFile,
    {
        match self.file {
            None => Range::None,
            Some(m) => Range::from_intervals(src_file(&m), self.intervals),
        }
    }
}

impl Encode for SerialisedRange {
    fn encode(&self, e: &mut Enc) {
        e.put_option(&self.file);
        e.put_slice(&self.intervals);
    }
}

impl Decode for SerialisedRange {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let file = d.get_option()?;
        let intervals = d.get_vec()?;
        Ok(SerialisedRange { file, intervals })
    }
}

/* -------------------------------------------------------------------------- */
/* Module names                                                               */
/* -------------------------------------------------------------------------- */

impl Encode for ModuleNameHash {
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(self.0);
    }
}

impl Decode for ModuleNameHash {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        Ok(ModuleNameHash(d.r.uvarint()?))
    }
}

/// `instance EmbPrj TopLevelModuleName`.
///
/// The `range` parameter is `()` here: a top-level module name stored in an
/// interface never carries a range, because it is exactly the thing ranges are
/// resolved *through*.  `RangeFile`'s documentation in `position.rs` makes the
/// same point — the stored name is `killRange`d on construction so that the
/// `RangeFile -> Range -> SrcFile` cycle stays finite.
impl Encode for TopLevelModuleName<()> {
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(self.id.0);
        e.w.uvarint(self.parts.as_slice().len() as u64);
        for p in self.parts.as_slice() {
            p.encode(e);
        }
        e.w.bool(self.inferred);
    }
}

impl Decode for TopLevelModuleName<()> {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let at = d.r.pos();
        let id = ModuleNameHash(d.r.uvarint()?);
        let n = d.r.bounded_len()?;
        let mut parts = Vec::with_capacity(n);
        for _ in 0..n {
            parts.push(Symbol::decode(d)?);
        }
        let inferred = d.r.bool()?;
        let parts = List1::from_vec(parts).ok_or(Error::Malformed {
            at,
            what: "TopLevelModuleName (must have at least one component)",
        })?;
        Ok(TopLevelModuleName {
            range: (),
            id,
            parts,
            inferred,
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Identifiers                                                                */
/* -------------------------------------------------------------------------- */

macro_rules! id_pair_codec {
    ($t:ident) => {
        impl Encode for $t {
            fn encode(&self, e: &mut Enc) {
                e.w.uvarint(self.0);
                e.w.uvarint((self.1).0);
            }
        }
        impl Decode for $t {
            fn decode(d: &mut Dec<'_>) -> Result<Self> {
                let n = d.r.uvarint()?;
                let m = d.r.uvarint()?;
                Ok($t(n, ModuleNameHash(m)))
            }
        }
    };
}

id_pair_codec!(NameId);
id_pair_codec!(OpaqueId);

impl Encode for MetaId {
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(self.id);
        e.w.uvarint(self.module.0);
    }
}

impl Decode for MetaId {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let id = d.r.uvarint()?;
        let module = ModuleNameHash(d.r.uvarint()?);
        Ok(MetaId { id, module })
    }
}

impl Encode for ProblemId {
    fn encode(&self, e: &mut Enc) {
        e.w.uvarint(self.0 as u64);
    }
}

impl Decode for ProblemId {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let at = d.r.pos();
        let n = d.r.uvarint()?;
        Ok(ProblemId(n.try_into().map_err(|_| Error::Malformed {
            at,
            what: "ProblemId",
        })?))
    }
}

/* -------------------------------------------------------------------------- */
/* Enumerations                                                               */
/* -------------------------------------------------------------------------- */

/// `iFileType`.
///
/// Upstream derives the codec from `Enum`/`Bounded`
/// (`default icod_ x = return $! fromIntegral $! fromEnum x`), which means the
/// *declaration order* of the constructors is part of the interface format.
/// We spell the tags out instead: a new file type inserted in the middle of
/// the enum would otherwise silently reinterpret every existing interface,
/// and the compiler cannot warn about it.
impl Encode for FileType {
    fn encode(&self, e: &mut Enc) {
        e.w.u8(match self {
            FileType::AgdaFileType => 0,
            FileType::MdFileType => 1,
            FileType::RstFileType => 2,
            FileType::TexFileType => 3,
            FileType::OrgFileType => 4,
            FileType::TypstFileType => 5,
            FileType::TreeFileType => 6,
        });
    }
}

impl Decode for FileType {
    fn decode(d: &mut Dec<'_>) -> Result<Self> {
        let at = d.r.pos();
        Ok(match d.r.u8()? {
            0 => FileType::AgdaFileType,
            1 => FileType::MdFileType,
            2 => FileType::RstFileType,
            3 => FileType::TexFileType,
            4 => FileType::OrgFileType,
            5 => FileType::TypstFileType,
            6 => FileType::TreeFileType,
            _ => {
                return Err(Error::Malformed {
                    at,
                    what: "FileType",
                })
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::serialise::base::Reader;
    use crate::interaction::serialise::strings::StringTable;

    fn round_trip<T: Encode + Decode + PartialEq + std::fmt::Debug>(x: &T) -> T {
        let mut e = Enc::new();
        x.encode(&mut e);
        let table_bytes = e.strings.finish();
        let body = e.w.into_vec();
        let table = StringTable::parse(&table_bytes).unwrap();
        let mut d = Dec::new(Reader::new(&body), table);
        let y = T::decode(&mut d).expect("decode");
        assert!(d.r.is_empty(), "decoder did not consume the whole encoding");
        y
    }

    fn module_name(dotted: &str) -> TopLevelModuleName<()> {
        TopLevelModuleName {
            range: (),
            id: ModuleNameHash(crate::interaction::serialise::hash::hash_string(dotted)),
            parts: List1::from_vec(dotted.split('.').map(intern).collect()).unwrap(),
            inferred: false,
        }
    }

    #[test]
    fn symbols_round_trip_through_the_string_table() {
        let s = intern("Cubical.Foundations.Prelude");
        assert_eq!(round_trip(&s), s);
    }

    #[test]
    fn equal_symbols_share_one_string_table_entry() {
        let mut e = Enc::new();
        for _ in 0..100 {
            intern("isEquiv").encode(&mut e);
        }
        assert_eq!(e.strings.len(), 1);
        // 100 four-byte handles and one seven-byte string, against upstream's
        // one shared node per occurrence plus `8 + 4*7` bytes for the string.
        assert_eq!(e.w.pos(), 400);
    }

    #[test]
    fn positions_and_intervals_round_trip() {
        let p = Position::new(1234, 56, 7);
        assert_eq!(round_trip(&p), p);
        let i = Interval::new(Position::new(10, 2, 3), Position::new(17, 2, 10));
        assert_eq!(round_trip(&i), i);
    }

    #[test]
    fn a_position_that_breaks_the_invariant_is_rejected() {
        let mut e = Enc::new();
        e.w.uvarint(0); // pos = 0, violating `positionInvariant`
        e.w.uvarint(1);
        e.w.uvarint(1);
        let table_bytes = e.strings.finish();
        let body = e.w.into_vec();
        let table = StringTable::parse(&table_bytes).unwrap();
        let mut d = Dec::new(Reader::new(&body), table);
        assert!(Position::decode(&mut d).is_err());
    }

    #[test]
    fn ranges_are_dropped_exactly_as_upstream_drops_them() {
        // `instance EmbPrj Range where icod_ _ = icodeN' (); value _ = noRange`
        let file = agda_syntax::position::SrcFile::NONE;
        let r = Range::from_positions(file, Position::new(1, 1, 1), Position::new(9, 1, 9));
        let mut e = Enc::new();
        r.encode(&mut e);
        assert_eq!(e.w.pos(), 0, "a Range must cost nothing on disk");
        let table_bytes = e.strings.finish();
        let body = e.w.into_vec();
        let table = StringTable::parse(&table_bytes).unwrap();
        let mut d = Dec::new(Reader::new(&body), table);
        assert!(Range::decode(&mut d).unwrap().is_none());
    }

    #[test]
    fn serialised_ranges_keep_their_intervals() {
        let sr = SerialisedRange {
            file: Some(module_name("Cubical.Core.Primitives")),
            intervals: vec![
                Interval::new(Position::new(1, 1, 1), Position::new(4, 1, 4)),
                Interval::new(Position::new(20, 3, 1), Position::new(25, 3, 6)),
            ],
        };
        assert_eq!(round_trip(&sr), sr);
    }

    #[test]
    fn a_serialised_range_resolves_to_the_right_shape() {
        let one = SerialisedRange {
            file: Some(module_name("M")),
            intervals: vec![Interval::new(Position::START, Position::new(4, 1, 4))],
        };
        let r = one.resolve(|_| agda_syntax::position::SrcFile::NONE);
        assert!(matches!(r, Range::One { .. }));
        let none = SerialisedRange {
            file: None,
            intervals: vec![],
        };
        assert!(none
            .resolve(|_| agda_syntax::position::SrcFile::NONE)
            .is_none());
    }

    #[test]
    fn module_names_round_trip() {
        let m = module_name("Cubical.Categories.Displayed.Section.Base");
        assert_eq!(round_trip(&m), m);
    }

    #[test]
    fn an_empty_module_name_is_rejected() {
        let mut e = Enc::new();
        e.w.uvarint(0); // hash
        e.w.uvarint(0); // no parts
        e.w.bool(false);
        let table_bytes = e.strings.finish();
        let body = e.w.into_vec();
        let table = StringTable::parse(&table_bytes).unwrap();
        let mut d = Dec::new(Reader::new(&body), table);
        assert!(TopLevelModuleName::<()>::decode(&mut d).is_err());
    }

    #[test]
    fn identifiers_round_trip() {
        let n = NameId(1234, ModuleNameHash(0xdead_beef));
        assert_eq!(round_trip(&n), n);
        let o = OpaqueId(7, ModuleNameHash(9));
        assert_eq!(round_trip(&o), o);
        let m = MetaId::new(42, ModuleNameHash(1));
        assert_eq!(round_trip(&m), m);
        let p = ProblemId(3);
        assert_eq!(round_trip(&p), p);
    }

    #[test]
    fn every_file_type_round_trips_and_the_tags_are_pinned() {
        for (t, tag) in [
            (FileType::AgdaFileType, 0u8),
            (FileType::MdFileType, 1),
            (FileType::RstFileType, 2),
            (FileType::TexFileType, 3),
            (FileType::OrgFileType, 4),
            (FileType::TypstFileType, 5),
            (FileType::TreeFileType, 6),
        ] {
            assert_eq!(round_trip(&t), t);
            let mut e = Enc::new();
            t.encode(&mut e);
            assert_eq!(e.w.as_slice(), &[tag], "the tag for {t:?} must not move");
        }
    }

    #[test]
    fn an_unknown_file_type_tag_is_rejected() {
        let body = vec![200u8];
        let mut d = Dec::new(Reader::new(&body), StringTable::EMPTY);
        assert!(FileType::decode(&mut d).is_err());
    }
}

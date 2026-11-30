//! The section table: the container format of an `.agdai` file.
//!
//! There is no counterpart to this module upstream.  Upstream's whole
//! interface is a single zstd frame holding one `Encoded` tuple, which has to
//! be decompressed and decoded in its entirety before any part of it can be
//! looked at:
//!
//! ```haskell
//! type Encoded =
//!   ( Word32, AL.Array Node, AL.Array String, AL.Array TL.Text
//!   , AL.Array T.Text, AL.Array Integer, AL.Array VarSet, AL.Array Double )
//! ```
//!
//! That is a reasonable choice when the decoder has to build boxed Haskell
//! values anyway.  It is the wrong choice for us, because our whole memory
//! argument is that the bytes on disk *are* the bytes in memory: a term arena
//! is already a flat array of POD records, so it should be readable in place,
//! and a field nobody looks at should cost nothing.  A file split into
//! independently addressable, individually aligned sections is what makes both
//! possible.
//!
//! ```text
//!   offset            size            field
//!   0                 24              interface prefix (see super::prefix)
//!   24                4               section_count : u32
//!   28                4               flags : u32
//!   32                16*count        directory
//!   ...                               section bodies, each at its aligned offset
//! ```
//!
//! Each directory entry is
//!
//! ```text
//!   0   4   kind     : u32   (SectionKind)
//!   4   4   encoding : u32   (Encoding)
//!   8   4   offset   : u32   from the start of the file
//!   12  4   len      : u32   bytes
//! ```
//!
//! # Why this shape
//!
//! * **Fixed-size directory entries, all `u32`.** The directory is read once,
//!   in one bounded pass, before anything else is trusted.  A 4 GiB ceiling on
//!   an interface file is not a limitation worth spending eight bytes a field
//!   on: the largest `.agdai` measured across `agda-stdlib`, `cubical` and
//!   `cubical-categorical-logic` is 1.4 MB, and the largest whole library is
//!   112 MB spread over 711 files.
//! * **Absolute offsets, natural alignment.** A section holding fixed-size
//!   records starts at a multiple of its record alignment. Since a
//!   memory-mapped file begins at a page boundary, an aligned section offset is
//!   an aligned address, which is the precondition for handing out a typed
//!   slice with `zerocopy`/`bytemuck` and no copy.
//! * **Unknown kinds are skipped, not fatal.** Adding an *optional* section —
//!   a highlighting index, a profiling side table — does not need a format
//!   bump. Changing the meaning of an existing one does.
//! * **Per-section encoding.** The hot sections (the term arena) are stored
//!   raw so they can be mapped; the cold ones may be compressed. See
//!   [`Encoding`].
//!
//! # Invariants
//!
//! * Every section body lies inside the file and after the directory.
//! * Sections do not overlap, and appear in the directory in increasing offset
//!   order. Both are checked by [`Image::parse`], so a corrupt file is
//!   rejected rather than mis-read.
//! * A given [`SectionKind`] appears at most once.
//! * `offset % kind.align() == 0`.

use super::base::{Error, Reader, Result, Writer};
use super::prefix::{InterfacePrefix, PREFIX_SIZE};

/// Offset of the section count.
pub const DIRECTORY_HEADER_OFFSET: usize = PREFIX_SIZE;
/// Offset of the first directory entry.
pub const DIRECTORY_OFFSET: usize = PREFIX_SIZE + 8;
/// Size of one directory entry.
pub const DIRECTORY_ENTRY_SIZE: usize = 16;

/* -------------------------------------------------------------------------- */
/* Section kinds                                                              */
/* -------------------------------------------------------------------------- */

/// What a section holds.
///
/// A newtype rather than an `enum` so that an unrecognised kind is an ordinary
/// value that can be skipped, rather than a decoding failure.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SectionKind(pub u32);

impl SectionKind {
    // -- Structural ---------------------------------------------------------

    /// The scalar fields of `Interface`: hashes, file type, module names,
    /// imported modules with their hashes.  Always present, always first.
    pub const HEADER: SectionKind = SectionKind(1);
    /// The string table (`super::strings`).
    pub const STRINGS: SectionKind = SectionKind(2);
    /// `iSource`: the module's source text, verbatim.
    ///
    /// Optional. Upstream always stores it, so that the HTML and LaTeX
    /// backends can render without re-reading a possibly changed file. It is
    /// 0.9% of the uncompressed image in the measured corpus, so it stays, but
    /// as its own section: nothing but those backends ever reads it, and as a
    /// separate section it is never paged in.
    pub const SOURCE: SectionKind = SectionKind(3);
    /// `iDefaultPragmaOptions`, `iFilePragmaOptions`, `iOptionsUsed`.
    ///
    /// Read on *every* load, before anything else, because
    /// `recheckBecausePragmaOptionsChanged` can invalidate the interface. Kept
    /// small and separate for that reason.
    pub const OPTIONS: SectionKind = SectionKind(4);
    /// `iWarnings`, `iUserWarnings`, `iImportWarning`.
    pub const WARNINGS: SectionKind = SectionKind(5);
    /// `iForeignCode`.
    pub const FOREIGN_CODE: SectionKind = SectionKind(6);
    /// `iHighlighting`.
    pub const HIGHLIGHTING: SectionKind = SectionKind(7);
    /// `iBuiltin`.
    pub const BUILTINS: SectionKind = SectionKind(8);
    /// `iPatternSyns`.
    pub const PATTERN_SYNS: SectionKind = SectionKind(9);
    /// `iOpaqueBlocks` and `iOpaqueNames`.
    pub const OPAQUE: SectionKind = SectionKind(10);
    /// `iPartialDefs`.
    pub const PARTIAL_DEFS: SectionKind = SectionKind(11);
    /// `iInsideScope`.
    pub const SCOPE: SectionKind = SectionKind(12);
    /// `iDisplayForms`.
    pub const DISPLAY_FORMS: SectionKind = SectionKind(13);
    /// `iMetaBindings`.
    pub const META_BINDINGS: SectionKind = SectionKind(14);
    /// The `Name` / `ModuleName` / `QName` tables.
    pub const NAMES: SectionKind = SectionKind(15);
    /// The source modules of the module's parameterless module applications
    /// (`PrintSites::display_origins`): upstream's `addDisplayForms` gave the
    /// copies display forms, which live in `iDisplayForms` there.
    pub const DISPLAY_ORIGINS: SectionKind = SectionKind(16);
    /// The module's own warning report (`reportWarningsForModule`'s
    /// blocks, each with its sort key and name), for an importer that loads
    /// the image; for the answer to the file on the command line, every
    /// warning of its load (`iWarnings`).  Opaque to this crate.
    pub const WARNING_REPORT: SectionKind = SectionKind(17);

    // -- The term arena -----------------------------------------------------
    //
    // These are the sections that dominate the file and the ones that are
    // mapped rather than decoded.  Each holds fixed-size POD records; see
    // `super::image`.

    /// `agda_tc::syntax_internal::Node`, 20 bytes each.
    pub const ARENA_NODES: SectionKind = SectionKind(32);
    /// The parallel free-variable-bound array, `u32` each.
    pub const ARENA_LOOSE: SectionKind = SectionKind(33);
    /// `Elim`, 16 bytes each.
    pub const ARENA_ELIMS: SectionKind = SectionKind(34);
    /// `PlusLevel`, 8 bytes each.
    pub const ARENA_PLUS: SectionKind = SectionKind(35);
    /// `Dom`, 20 bytes each.
    pub const ARENA_DOMS: SectionKind = SectionKind(36);
    /// `Subst`, 12 bytes each.
    pub const ARENA_SUBSTS: SectionKind = SectionKind(37);
    /// Backing store for `Subst::Cons` runs, `u32` each.
    pub const ARENA_SUBST_TERMS: SectionKind = SectionKind(38);
    /// Interned `ArgInfo` values (variable-length records + an index).
    pub const ARENA_ARG_INFOS: SectionKind = SectionKind(39);
    /// Interned `ConHead` values.
    pub const ARENA_CON_HEADS: SectionKind = SectionKind(40);
    /// Interned `Literal` values.
    pub const ARENA_LITERALS: SectionKind = SectionKind(41);
    /// Interned `Option<NamedName>` values.
    pub const ARENA_NAMED_NAMES: SectionKind = SectionKind(42);
    /// Interned `PatternInfo` values.
    pub const ARENA_PATTERN_INFOS: SectionKind = SectionKind(43);
    /// Interned `QName` values.  A `QNameId` means nothing outside the
    /// `Terms` whose table it indexes, so the table is part of the image and
    /// the decoder rebuilds it through `Terms::intern_qname`.
    pub const ARENA_QNAMES: SectionKind = SectionKind(44);
    /// Interned `MetaId` values.
    pub const ARENA_METAS: SectionKind = SectionKind(45);
    /// The region table: the shared region, then one per definition.
    ///
    /// This is the section that makes `DEFINITION_INDEX`'s promise true; see
    /// the two-tier layout note in `super::graph`.
    pub const ARENA_REGIONS: SectionKind = SectionKind(46);

    // -- The signature ------------------------------------------------------

    /// One fixed-size record per `Definition`, giving its name and the ranges
    /// of arena it occupies.  This is the index that makes per-definition
    /// lazy loading possible.
    pub const DEFINITION_INDEX: SectionKind = SectionKind(64);
    /// The variable-length part of each `Definition`.
    pub const DEFINITION_BLOB: SectionKind = SectionKind(65);
    /// `_sigSections`: module telescopes.
    ///
    /// **Reserved and still unwritten, with a named prerequisite.**
    ///
    /// The open question was what a `Section` means in another run, because
    /// this port's `Section` is `{ telescope, checkpoint: CheckpointId }` and a
    /// `CheckpointId` is a dense index into *this* run's
    /// `Checkpoints` vector — context-local, like the `CCId` that
    /// `Decoded::install_into` has to remap.
    ///
    /// Upstream settles the byte format and does not have the question:
    ///
    /// ```haskell
    /// newtype Section = Section { _secTelescope :: Telescope }   -- Monad/Base.hs
    /// instance EmbPrj Section where
    ///   icod_ (Section a) = icodeN' Section a                    -- Serialise/Instances/Internal.hs
    /// ```
    ///
    /// One field.  The checkpoint is not part of a `Section` at all upstream:
    /// it lives in `stModuleCheckpoints`, which is in `PostScopeState` and is
    /// therefore **not in the `Interface`**.  So the on-disk representation is
    /// the telescope, full stop, and an imported module simply *has no
    /// checkpoint* in the importing run.  `getModuleCheckpoint` returns
    /// `Maybe CheckpointId` and `getModuleParameterSub` turns a `Nothing` into
    /// "no parameters to apply" — a branch that already exists here, in
    /// `rules::decl::module_params_to_apply`.
    ///
    /// What blocks the section is therefore not the representation but this
    /// port's *fusion* of the two upstream tables (see `Signature::sections`'s
    /// own deviation note).  `Section::checkpoint` is a total `CheckpointId`
    /// with no absent value, so a decoder would have to fabricate one, and
    /// `CheckpointId::ROOT` is **not** "absent": it is a real checkpoint — the
    /// empty context — whose substitution is the identity.  Handing that to a
    /// module with non-empty parameters produces a silently wrong
    /// substitution, i.e. a definition applied to a dangling de Bruijn index,
    /// which is the exact failure `module_params_to_apply`'s own doc warns
    /// about: it typechecks and means something else.
    ///
    /// The prerequisite is one field: `Section::checkpoint` becomes
    /// `Option<CheckpointId>`, upstream's `Maybe`.  It has exactly **one**
    /// reader in the tree (`rules::decl::module_params_to_apply`) and that
    /// reader already opens with the `None` branch, so the change is the field,
    /// three `add_section` call sites, and an `and_then`.  It is a
    /// type-checker change, not a serialiser one, which is why it is not made
    /// here.
    ///
    /// A second prerequisite, cheaper to state than to fix: a section's
    /// telescope comes from `context_telescope()` and is a bare `Telescope`, so
    /// it is subject to the same scratch-tier hole as `RecordData::tel`; see
    /// `super::defs::roots`.  A `SIG_SECTIONS` written today would be refused
    /// for some modules for that reason alone.
    pub const SIG_SECTIONS: SectionKind = SectionKind(66);
    /// `_sigRewriteRules`.
    pub const REWRITE_RULES: SectionKind = SectionKind(67);
    /// `_sigInstances`.
    pub const INSTANCES: SectionKind = SectionKind(68);
    /// The compiled case trees, one per `CCId` any definition refers to.
    ///
    /// `funCompiled` is a `CCId` into `Signature`'s `cc` arena, which the
    /// image cannot name, so the trees live here and a definition refers to
    /// one by position.  See `super::trees` for the pre-order encoding and
    /// why both directions are iterative.
    pub const COMPILED_CLAUSES: SectionKind = SectionKind(69);

    /// The alignment a section of this kind is written at.
    ///
    /// Only the record sections need more than 1; giving everything else 8
    /// costs at most seven bytes a section and keeps offsets readable in a hex
    /// dump.
    pub const fn align(self) -> usize {
        match self.0 {
            // 20-byte records of four-byte fields, and the `u32` arrays.
            32..=38 => 4,
            _ => 8,
        }
    }

    /// A short name, for `-v import.iface:10` and for test failures.
    pub fn name(self) -> &'static str {
        match self {
            SectionKind::HEADER => "header",
            SectionKind::STRINGS => "strings",
            SectionKind::SOURCE => "source",
            SectionKind::OPTIONS => "options",
            SectionKind::WARNINGS => "warnings",
            SectionKind::FOREIGN_CODE => "foreign-code",
            SectionKind::HIGHLIGHTING => "highlighting",
            SectionKind::BUILTINS => "builtins",
            SectionKind::PATTERN_SYNS => "pattern-syns",
            SectionKind::OPAQUE => "opaque",
            SectionKind::PARTIAL_DEFS => "partial-defs",
            SectionKind::SCOPE => "scope",
            SectionKind::DISPLAY_FORMS => "display-forms",
            SectionKind::META_BINDINGS => "meta-bindings",
            SectionKind::NAMES => "names",
            SectionKind::DISPLAY_ORIGINS => "display-origins",
            SectionKind::WARNING_REPORT => "warning-report",
            SectionKind::ARENA_NODES => "arena.nodes",
            SectionKind::ARENA_LOOSE => "arena.loose",
            SectionKind::ARENA_ELIMS => "arena.elims",
            SectionKind::ARENA_PLUS => "arena.plus",
            SectionKind::ARENA_DOMS => "arena.doms",
            SectionKind::ARENA_SUBSTS => "arena.substs",
            SectionKind::ARENA_SUBST_TERMS => "arena.subst-terms",
            SectionKind::ARENA_ARG_INFOS => "arena.arg-infos",
            SectionKind::ARENA_CON_HEADS => "arena.con-heads",
            SectionKind::ARENA_LITERALS => "arena.literals",
            SectionKind::ARENA_NAMED_NAMES => "arena.named-names",
            SectionKind::ARENA_PATTERN_INFOS => "arena.pattern-infos",
            SectionKind::ARENA_QNAMES => "arena.qnames",
            SectionKind::ARENA_METAS => "arena.metas",
            SectionKind::ARENA_REGIONS => "arena.regions",
            SectionKind::DEFINITION_INDEX => "definition-index",
            SectionKind::DEFINITION_BLOB => "definition-blob",
            SectionKind::SIG_SECTIONS => "sig.sections",
            SectionKind::REWRITE_RULES => "sig.rewrite-rules",
            SectionKind::INSTANCES => "sig.instances",
            _ => "unknown",
        }
    }
}

/// How a section body is stored.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Encoding(pub u32);

impl Encoding {
    /// Stored verbatim.  Mappable; the only encoding the arena sections use.
    pub const RAW: Encoding = Encoding(0);
    /// zstd frame.  Reserved: the hot sections must not use it, since
    /// they are read in place; the cold ones may.
    pub const ZSTD: Encoding = Encoding(1);
}

/* -------------------------------------------------------------------------- */
/* Directory                                                                  */
/* -------------------------------------------------------------------------- */

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SectionEntry {
    pub kind: SectionKind,
    pub encoding: Encoding,
    pub offset: u32,
    pub len: u32,
}

/* -------------------------------------------------------------------------- */
/* Building                                                                   */
/* -------------------------------------------------------------------------- */

/// Assembles an interface file from its sections.
#[derive(Debug, Default)]
pub struct ImageBuilder {
    sections: Vec<(SectionKind, Encoding, Vec<u8>)>,
}

impl ImageBuilder {
    pub fn new() -> ImageBuilder {
        ImageBuilder::default()
    }

    /// Add a section.  Panics on a duplicate kind, which is a programming
    /// error rather than a data error.
    pub fn push(&mut self, kind: SectionKind, body: Vec<u8>) {
        self.push_encoded(kind, Encoding::RAW, body)
    }

    pub fn push_encoded(&mut self, kind: SectionKind, encoding: Encoding, body: Vec<u8>) {
        assert!(
            !self.sections.iter().any(|(k, _, _)| *k == kind),
            "duplicate section {}",
            kind.name()
        );
        self.sections.push((kind, encoding, body));
    }

    /// Add a section only if it has content, so that an interface with, say,
    /// no rewrite rules does not carry an empty section.
    pub fn push_nonempty(&mut self, kind: SectionKind, body: Vec<u8>) {
        if !body.is_empty() {
            self.push(kind, body);
        }
    }

    /// Hand back the sections, so that a caller assembling a larger image can
    /// record a checksum for each before pushing it on.
    pub fn into_sections(self) -> Vec<(SectionKind, Vec<u8>)> {
        self.sections
            .into_iter()
            .map(|(k, _, body)| (k, body))
            .collect()
    }

    /// Lay the file out.
    ///
    /// Sections are emitted in ascending kind order, which makes the directory
    /// sorted by offset as well and lets [`Image::parse`] check for overlap in
    /// one pass.
    pub fn finish(mut self, prefix: &InterfacePrefix) -> Result<Vec<u8>> {
        self.sections.sort_by_key(|(k, _, _)| *k);
        let count = self.sections.len();
        let body_start = DIRECTORY_OFFSET + count * DIRECTORY_ENTRY_SIZE;

        // First pass: assign offsets.
        let mut entries = Vec::with_capacity(count);
        let mut at = body_start;
        for (kind, encoding, body) in &self.sections {
            let align = kind.align();
            at = (at + align - 1) & !(align - 1);
            let offset = u32::try_from(at).map_err(|_| Error::TooLarge {
                what: "interface file",
            })?;
            let len = u32::try_from(body.len()).map_err(|_| Error::TooLarge {
                what: "interface section",
            })?;
            entries.push(SectionEntry {
                kind: *kind,
                encoding: *encoding,
                offset,
                len,
            });
            at += body.len();
        }

        let mut w = Writer::with_capacity(at);
        prefix.write(&mut w);
        w.u32(count as u32);
        w.u32(0); // flags, reserved
        for e in &entries {
            w.u32(e.kind.0);
            w.u32(e.encoding.0);
            w.u32(e.offset);
            w.u32(e.len);
        }
        debug_assert_eq!(w.pos(), body_start);
        for ((_, _, body), e) in self.sections.iter().zip(&entries) {
            while w.pos() < e.offset as usize {
                w.u8(0);
            }
            w.raw(body);
        }
        Ok(w.into_vec())
    }
}

/* -------------------------------------------------------------------------- */
/* Reading                                                                    */
/* -------------------------------------------------------------------------- */

/// A validated, borrowed view of an interface file.
///
/// Holds the whole file as a slice — in production, the slice a `memmap2::Mmap`
/// derefs to — plus the parsed directory.  Nothing else has been touched: the
/// section bodies are still untouched pages.
#[derive(Debug, Clone)]
pub struct Image<'a> {
    bytes: &'a [u8],
    prefix: InterfacePrefix,
    dir: Vec<SectionEntry>,
}

impl<'a> Image<'a> {
    /// Validate the prefix and the directory.
    ///
    /// This is bounded work — `O(number of sections)` — regardless of how big
    /// the file is, which is the property that makes opening an interface
    /// cheap.
    pub fn parse(bytes: &'a [u8]) -> Result<Image<'a>> {
        let mut r = Reader::new(bytes);
        let prefix = InterfacePrefix::read_checked(&mut r)?;
        let count = r.u32()? as usize;
        let _flags = r.u32()?;

        let dir_bytes = count
            .checked_mul(DIRECTORY_ENTRY_SIZE)
            .ok_or(Error::TooLarge { what: "directory" })?;
        if r.remaining() < dir_bytes {
            return Err(Error::UnexpectedEof {
                at: r.pos(),
                want: dir_bytes,
            });
        }

        let body_start = DIRECTORY_OFFSET + dir_bytes;
        let mut dir = Vec::with_capacity(count);
        let mut watermark = body_start;
        for _ in 0..count {
            let kind = SectionKind(r.u32()?);
            let encoding = Encoding(r.u32()?);
            let offset = r.u32()? as usize;
            let len = r.u32()? as usize;
            let end = offset.checked_add(len).ok_or(Error::BadSection {
                kind: kind.0,
                what: "offset + length overflows",
            })?;
            if offset < watermark || end > bytes.len() {
                return Err(Error::BadSection {
                    kind: kind.0,
                    what: "out of range or overlapping a previous section",
                });
            }
            if offset % kind.align() != 0 {
                return Err(Error::BadSection {
                    kind: kind.0,
                    what: "misaligned",
                });
            }
            if dir.iter().any(|e: &SectionEntry| e.kind == kind) {
                return Err(Error::BadSection {
                    kind: kind.0,
                    what: "duplicate",
                });
            }
            watermark = end;
            dir.push(SectionEntry {
                kind,
                encoding,
                offset: offset as u32,
                len: len as u32,
            });
        }
        Ok(Image {
            bytes,
            prefix,
            dir,
        })
    }

    pub fn prefix(&self) -> &InterfacePrefix {
        &self.prefix
    }

    pub fn directory(&self) -> &[SectionEntry] {
        &self.dir
    }

    pub fn total_len(&self) -> usize {
        self.bytes.len()
    }

    fn entry(&self, kind: SectionKind) -> Option<&SectionEntry> {
        self.dir.iter().find(|e| e.kind == kind)
    }

    /// The raw body of a section, if it is present and stored raw.
    ///
    /// Returns `None` for an absent section; a compressed section is an error
    /// here rather than a silent miss, because reading it needs a decompressor
    /// the caller has to supply.
    pub fn section(&self, kind: SectionKind) -> Result<Option<&'a [u8]>> {
        match self.entry(kind) {
            None => Ok(None),
            Some(e) if e.encoding == Encoding::RAW => {
                Ok(Some(&self.bytes[e.offset as usize..(e.offset + e.len) as usize]))
            }
            Some(e) => Err(Error::BadSection {
                kind: e.kind.0,
                what: "is compressed; decompress before reading",
            }),
        }
    }

    /// A section that must be present.
    pub fn require(&self, kind: SectionKind) -> Result<&'a [u8]> {
        self.section(kind)?.ok_or(Error::BadSection {
            kind: kind.0,
            what: "missing",
        })
    }

    /// A section as a sequence of fixed-size records.
    ///
    /// The length must be an exact multiple of the record size, which catches
    /// a truncated arena immediately rather than at the last element.
    pub fn records<const N: usize>(&self, kind: SectionKind) -> Result<Records<'a, N>> {
        match self.section(kind)? {
            None => Ok(Records { bytes: &[] }),
            Some(b) => Records::new(b, kind),
        }
    }
}

/// A borrowed slice of fixed-size POD records.
///
/// # Deviation from the Haskell original
///
/// This is the whole point of the format.  Upstream's `nodeA :: AL.Array Node`
/// is an array of *pointers* to boxed `Node` values that the decoder allocated
/// while walking the file; here the records are the file's bytes, and
/// [`Records::get`] is an offset computation.
///
/// The accessor returns `&[u8; N]` rather than `&T` because
/// `#![forbid(unsafe_code)]` rules out a pointer cast in this crate. The two
/// production options are both fine — the `unsafe` lives in the dependency,
/// where it belongs:
///
/// * `zerocopy::FromBytes` + `Immutable` + `KnownLayout` on the record type,
///   then `<[RawNode]>::ref_from_bytes(body)`, which checks length and
///   alignment and returns `&[RawNode]`;
/// * `bytemuck::try_cast_slice::<u8, RawNode>(body)`, same idea, stricter
///   `Pod` requirements (no padding, every bit pattern valid).
///
/// Until one of those is on the dependency list, `get` plus
/// `u32::from_le_bytes` compiles to the same single load on a little-endian
/// target, so nothing is lost but a type.
#[derive(Debug, Clone, Copy)]
pub struct Records<'a, const N: usize> {
    bytes: &'a [u8],
}

impl<'a, const N: usize> Records<'a, N> {
    pub fn new(bytes: &'a [u8], kind: SectionKind) -> Result<Records<'a, N>> {
        if bytes.len() % N != 0 {
            return Err(Error::BadSection {
                kind: kind.0,
                what: "length is not a multiple of the record size",
            });
        }
        Ok(Records { bytes })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len() / N
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Record `i`, or `None` if out of range.
    #[inline]
    pub fn get(&self, i: usize) -> Option<&'a [u8; N]> {
        let start = i.checked_mul(N)?;
        let end = start.checked_add(N)?;
        if end > self.bytes.len() {
            return None;
        }
        self.bytes[start..end].try_into().ok()
    }

    pub fn iter(&self) -> impl Iterator<Item = &'a [u8; N]> + '_ {
        (0..self.len()).filter_map(move |i| self.get(i))
    }

    /// The underlying bytes, for handing to a slice cast.
    pub fn as_bytes(&self) -> &'a [u8] {
        self.bytes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prefix() -> InterfacePrefix {
        InterfacePrefix::new(1, 2)
    }

    #[test]
    fn empty_image_round_trips() {
        let bytes = ImageBuilder::new().finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        assert_eq!(*img.prefix(), prefix());
        assert!(img.directory().is_empty());
        assert!(img.section(SectionKind::HEADER).unwrap().is_none());
        assert!(img.require(SectionKind::HEADER).is_err());
    }

    #[test]
    fn sections_round_trip_and_are_aligned() {
        let mut b = ImageBuilder::new();
        b.push(SectionKind::HEADER, vec![1, 2, 3]);
        b.push(SectionKind::STRINGS, vec![4; 7]);
        b.push(SectionKind::ARENA_NODES, vec![5; 40]);
        b.push(SectionKind::ARENA_LOOSE, vec![6; 8]);
        let bytes = b.finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        assert_eq!(img.require(SectionKind::HEADER).unwrap(), &[1, 2, 3]);
        assert_eq!(img.require(SectionKind::STRINGS).unwrap(), &[4; 7]);
        assert_eq!(img.require(SectionKind::ARENA_NODES).unwrap(), &[5; 40]);
        for e in img.directory() {
            assert_eq!(
                e.offset as usize % e.kind.align(),
                0,
                "section {} is misaligned",
                e.kind.name()
            );
        }
    }

    #[test]
    fn records_view_slices_a_section() {
        let mut b = ImageBuilder::new();
        let mut body = Vec::new();
        for i in 0..5u32 {
            body.extend_from_slice(&i.to_le_bytes());
            body.extend_from_slice(&[0u8; 16]);
        }
        b.push(SectionKind::ARENA_NODES, body);
        let bytes = b.finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        let recs = img.records::<20>(SectionKind::ARENA_NODES).unwrap();
        assert_eq!(recs.len(), 5);
        for i in 0..5usize {
            let r = recs.get(i).unwrap();
            assert_eq!(u32::from_le_bytes([r[0], r[1], r[2], r[3]]), i as u32);
        }
        assert!(recs.get(5).is_none());
        // An absent section reads as an empty record slice, not an error: a
        // module with no substitutions simply has none.
        assert!(img
            .records::<12>(SectionKind::ARENA_SUBSTS)
            .unwrap()
            .is_empty());
    }

    #[test]
    fn a_ragged_record_section_is_rejected() {
        let mut b = ImageBuilder::new();
        b.push(SectionKind::ARENA_NODES, vec![0; 21]);
        let bytes = b.finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        assert!(img.records::<20>(SectionKind::ARENA_NODES).is_err());
    }

    #[test]
    fn truncation_anywhere_is_rejected_not_panicked_on() {
        let mut b = ImageBuilder::new();
        b.push(SectionKind::HEADER, vec![1, 2, 3]);
        b.push(SectionKind::ARENA_NODES, vec![7; 100]);
        let bytes = b.finish(&prefix()).unwrap();
        for cut in 0..bytes.len() {
            match Image::parse(&bytes[..cut]) {
                Err(_) => {}
                Ok(img) => {
                    // If it parsed, every section it claims must be readable.
                    for e in img.directory() {
                        assert!(img.section(e.kind).unwrap().is_some());
                    }
                }
            }
        }
    }

    #[test]
    fn a_directory_pointing_outside_the_file_is_rejected() {
        let mut b = ImageBuilder::new();
        b.push(SectionKind::HEADER, vec![1, 2, 3]);
        let mut bytes = b.finish(&prefix()).unwrap();
        // Corrupt the first entry's length.
        let len_at = DIRECTORY_OFFSET + 12;
        bytes[len_at..len_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(
            Image::parse(&bytes),
            Err(Error::BadSection { .. })
        ));
    }

    #[test]
    fn unknown_section_kinds_are_carried_not_rejected() {
        let mut b = ImageBuilder::new();
        b.push(SectionKind(4242), vec![9; 4]);
        let bytes = b.finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        assert_eq!(img.directory().len(), 1);
        assert_eq!(img.directory()[0].kind.name(), "unknown");
        assert!(img.section(SectionKind::HEADER).unwrap().is_none());
    }

    #[test]
    fn push_nonempty_omits_empty_sections() {
        let mut b = ImageBuilder::new();
        b.push_nonempty(SectionKind::REWRITE_RULES, Vec::new());
        b.push_nonempty(SectionKind::INSTANCES, vec![1]);
        let bytes = b.finish(&prefix()).unwrap();
        let img = Image::parse(&bytes).unwrap();
        assert_eq!(img.directory().len(), 1);
    }

    #[test]
    fn overhead_is_a_fixed_small_number_of_bytes() {
        // 24 prefix + 8 count/flags + 16 per section. An interface with a
        // dozen sections pays under 250 bytes of container overhead, against
        // a median measured interface of 60-114 KB.
        let mut b = ImageBuilder::new();
        for k in 1..=13u32 {
            b.push(SectionKind(k), vec![0; 8]);
        }
        let bytes = b.finish(&prefix()).unwrap();
        let payload = 13 * 8;
        assert!(bytes.len() - payload <= 250, "overhead {}", bytes.len() - payload);
    }
}

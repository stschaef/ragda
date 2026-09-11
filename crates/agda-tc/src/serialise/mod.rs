//! `Agda.TypeChecking.Serialise`: interface images.
//!
//! `docs/TYPECHECKER-DESIGN.md` §1.10 is the specification, §5 says to build
//! this early because *the interface format constrains the arena layout*, and
//! §6.2's benchmark 4 — the warm re-check that separates interface-loading RSS
//! from checking RSS, "the single biggest lever for interactive use" — cannot
//! be run until an image exists at all.
//!
//! # The format
//!
//! ```text
//! [ magic "RAGDAI\0\0" ][ format version ][ shape hash ][ source hash ]
//! [ section count ][ section table: (kind, offset, length, checksum) * n ]
//! [ STRINGS ][ QNAMES ][ METAS ][ ARGINFOS ][ LITERALS ][ CONHEADS ]
//! [ NODES ][ ELIMS ][ PLUS ][ DOMS ][ REGIONS ][ DEFS ][ MODULE ]
//! ```
//!
//! The four arena arrays — nodes, elims, level summands, domains — are stored
//! in the arena's own shape, with every index rewritten to be image-local.
//! [`graph`] lays them out as `[shared][def 0][def 1]...` so that relocating
//! one definition is a bounded forward pass; see that module for why the
//! two-tier layout is what §1.10's "a `Definition` occupies a contiguous node
//! range" has to become in the presence of hash-consing.
//!
//! # How it fails
//!
//! The standing rule is that a serialiser which silently loses or mangles a
//! definition is a soundness bug with a long fuse: the wrong thing gets
//! accepted on the *next* run.  So:
//!
//! * the magic, the format version and a **shape hash** are checked before
//!   anything else is read.  The shape hash is a compile-time hash of a string
//!   naming every type the format encodes and its variant count, so adding a
//!   `Defn` constructor without bumping [`FORMAT_VERSION`] still rejects old
//!   images rather than misreading them;
//! * every section carries its own length and checksum, so truncation and bit
//!   rot are errors rather than garbage;
//! * every index, tag and length is bounds-checked on the way in
//!   ([`bytes::Reader`]), and no `unsafe` and no `transmute` is involved —
//!   see [`bytes`] for why `bytemuck::cast_slice` on the arena's records is
//!   not available;
//! * anything the format cannot represent is [`Error::Unsupported`] or
//!   [`Error::NoInterner`] at *encode* time.  Nothing is written as `None`
//!   because there was nowhere to put it.
//!
//! # Interning identity
//!
//! A `QNameId` means nothing outside the [`Terms`] whose table it indexes, so
//! the tables are part of the image and the decoder rebuilds them through
//! `Terms`'s own `intern_*` methods.  That gives the property a round trip
//! actually needs — identity, not structure:
//!
//! * decoding into the arena the image came from returns **the same handles**,
//!   because the persistent tier is hash-consed (§1.4) all the way down;
//! * decoding into a fresh arena returns handles that are equal exactly when
//!   the originals were.
//!
//! Both are pinned by tests.

pub mod bytes;
pub mod defs;
pub mod graph;
pub mod tables;

#[cfg(test)]
mod tests;

use crate::monad::base::ModuleId;
use crate::monad::state::{Definition, NodeRange};
use crate::syntax_internal::{
    Abs, ArgInfoId, ConHeadId, DomId, Elim, LevelId, LitId, PlusLevel, QNameId, SortId, TermId,
    Terms, Tier, Type,
};
use agda_syntax::abstract_syntax::name::ModuleName;
use agda_syntax::common::MetaId;
use agda_utils::Symbol;
use bytes::{fnv1a, fnv1a_str, Reader, Writer};
use defs::Live;
use graph::{tag, Graph, ImgDom, ImgElim, ImgNode, ImgPlus, Region};

/* -------------------------------------------------------------------------- */
/* Versioning                                                                 */
/* -------------------------------------------------------------------------- */

/// `RAGDAI` plus a two-byte generation, so that a file from a completely
/// different layout generation is rejected by the very first eight bytes.
pub const MAGIC: [u8; 8] = *b"RAGDAI\x01\x00";

/// Bumped in the same commit as any change to the byte layout.
///
/// Upstream carries the same discipline and the same warning:
///
/// > NOTE: Every time the interface format is changed the interface version
/// > number should be bumped _in the same patch_.
pub const FORMAT_VERSION: u32 = 1;

/// A description of every type the format encodes, hashed at compile time into
/// [`SHAPE_HASH`].
///
/// This is belt and braces for the case the discipline above fails: someone
/// adds a `Defn` constructor, the exhaustive matches in [`defs`] force them to
/// give it a code, and they forget to bump [`FORMAT_VERSION`].  Because the
/// variant counts are written here and checked against the real ones by
/// `shape_string_is_accurate` in the tests, the string changes, the hash
/// changes, and an old image is rejected loudly instead of being read with the
/// codes shifted.
pub const SHAPE_STRING: &str = concat!(
    "ragdai/1;",
    "NodeTag=24;Defn=9;Term=11;Sort=12;Elim=3;Subst=6;",
    "Literal=7;Hiding=3;Relevance=3;Quantity=3;Cohesion=4;ModalPolarity=5;",
    "Origin=9;FreeVariables=2;Lock=3;RewriteAnn=2;ConOrigin=5;ProjOrigin=3;",
    "Univ=3;Induction=2;PatternOrCopattern=2;DataOrRecord=2;Associativity=3;",
    "FixityLevel=2;NameInScope=2;NamePart=2;Polarity=4;Occurrence=6;",
    "ClauseRecursive=3;IsAbstract=2;IsOpaque=2;IsForced=2;EtaEquality=2;",
    "Blocker=5;Language=3;Catchall=2;ExpandedEllipsis=2;Modality=4;",
    "ranges=dropped;binding-site=dropped;notation=refused;",
);

/// [`SHAPE_STRING`], hashed.
pub const SHAPE_HASH: u64 = fnv1a_str(SHAPE_STRING);

/* -------------------------------------------------------------------------- */
/* Errors                                                                     */
/* -------------------------------------------------------------------------- */

/// Why an image could not be written or read.
///
/// Every variant is a *refusal*.  There is deliberately no variant meaning
/// "read it anyway".
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Error {
    /// The first eight bytes are not [`MAGIC`].
    BadMagic,
    /// Written by a different [`FORMAT_VERSION`].
    VersionMismatch { found: u32, expected: u32 },
    /// Written by a build whose [`SHAPE_STRING`] differs.
    ShapeMismatch { found: u64, expected: u64 },
    /// A section or a record ran off the end.
    Truncated {
        what: &'static str,
        need: usize,
        have: usize,
    },
    /// A section had bytes left over: the writer and the reader disagree about
    /// a record size, so every later field would be read from the wrong place.
    TrailingBytes { what: &'static str, left: usize },
    /// A section's bytes do not hash to what the section table says.
    Checksum {
        kind: u32,
        found: u64,
        expected: u64,
    },
    /// A section named in the table twice, or a required one missing.
    BadSectionTable { kind: u32 },
    /// A tag byte does not name a variant.
    BadTag { what: &'static str, tag: u32 },
    /// An index points outside its table.
    BadIndex { what: &'static str, i: u32 },
    /// An over-long or over-wide LEB128.
    BadVarint,
    /// A string field was not UTF-8.
    BadUtf8 { what: &'static str },
    /// A length that does not fit in the machine, or a table over 2^32.
    TooLarge,
    /// `Vec::try_reserve` failed; §6.1 item 2.
    OutOfMemory,
    /// A non-empty list was encoded empty.
    Empty { what: &'static str },
    /// A scratch-tier handle reached the serialiser.  §8 risk 1.
    ScratchHandle { raw: u32 },
    /// The reserved node index 0 was reached.
    NullHandle,
    /// The persistent tier is meant to be a DAG and was not.
    Cycle,
    /// A reference was used before it was laid out: the root set for a
    /// definition is incomplete.  An encoder bug, caught loudly.
    Unplaced,
    /// An image node was used where a node of another kind was expected.
    WrongNodeKind { want: &'static str },
    /// §1.10 phase 2 would not work on this layout: a definition's private
    /// range references a node ahead of it.
    LayoutForward { at: u32, to: u32 },
    /// §1.10 phase 2 would not work on this layout: a definition's private
    /// range references another definition's private range.
    LayoutCrossRegion { region: u32, at: u32, to: u32 },
    /// The datum needs an interner the arena does not expose.  See the
    /// interface requests in the module docs.
    NoInterner { table: &'static str },
    /// The datum has no representation in this version of the format, and
    /// dropping it would change what the next run accepts.
    Unsupported { what: &'static str },
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::BadMagic => write!(f, "not an interface image"),
            Error::VersionMismatch { found, expected } => write!(
                f,
                "interface format version {found}, this build writes {expected}"
            ),
            Error::ShapeMismatch { found, expected } => write!(
                f,
                "interface shape hash {found:#x}, this build writes {expected:#x}"
            ),
            Error::Truncated { what, need, have } => {
                write!(f, "truncated {what}: need {need} bytes, have {have}")
            }
            Error::TrailingBytes { what, left } => {
                write!(f, "{left} bytes left over after reading {what}")
            }
            Error::Checksum {
                kind,
                found,
                expected,
            } => write!(
                f,
                "section {kind} checksum {found:#x}, expected {expected:#x}"
            ),
            Error::BadSectionTable { kind } => write!(f, "bad section table entry {kind}"),
            Error::BadTag { what, tag } => write!(f, "{tag} does not name a {what}"),
            Error::BadIndex { what, i } => write!(f, "{what} index {i} is out of range"),
            Error::BadVarint => write!(f, "malformed varint"),
            Error::BadUtf8 { what } => write!(f, "{what} is not UTF-8"),
            Error::TooLarge => write!(f, "interface image too large"),
            Error::OutOfMemory => write!(f, "out of memory building the interface image"),
            Error::Empty { what } => write!(f, "{what} must not be empty"),
            Error::ScratchHandle { raw } => write!(
                f,
                "a scratch-tier handle ({raw:#x}) reached the serialiser; it would be \
                 reclaimed and read back as a wrong term"
            ),
            Error::NullHandle => write!(f, "the reserved node index 0 reached the serialiser"),
            Error::Cycle => write!(f, "the persistent term arena is not a DAG"),
            Error::Unplaced => write!(f, "a term was referenced before it was laid out"),
            Error::WrongNodeKind { want } => write!(f, "expected a {want} node"),
            Error::LayoutForward { at, to } => write!(
                f,
                "node {at} references node {to}, which is not behind it; \
                 per-definition relocation would not work"
            ),
            Error::LayoutCrossRegion { region, at, to } => write!(
                f,
                "region {region}: node {at} references node {to} in another \
                 definition's private range; per-definition relocation would not work"
            ),
            Error::NoInterner { table } => write!(
                f,
                "cannot relocate a {table}: the arena exposes no interner for it"
            ),
            Error::Unsupported { what } => {
                write!(f, "the interface format cannot represent {what} yet")
            }
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

/* -------------------------------------------------------------------------- */
/* Sections                                                                   */
/* -------------------------------------------------------------------------- */

mod kind {
    pub const STRINGS: u32 = 1;
    pub const QNAMES: u32 = 2;
    pub const METAS: u32 = 3;
    pub const ARGINFOS: u32 = 4;
    pub const LITERALS: u32 = 5;
    pub const CONHEADS: u32 = 6;
    pub const NODES: u32 = 7;
    pub const ELIMS: u32 = 8;
    pub const PLUS: u32 = 9;
    pub const DOMS: u32 = 10;
    pub const REGIONS: u32 = 11;
    pub const DEFS: u32 = 12;
    pub const MODULE: u32 = 13;
    pub const ALL: [u32; 13] = [
        STRINGS, QNAMES, METAS, ARGINFOS, LITERALS, CONHEADS, NODES, ELIMS, PLUS, DOMS, REGIONS,
        DEFS, MODULE,
    ];
}

/// The fixed-size prefix: 8 + 4 + 8 + 8 + 4 bytes.
const HEADER_LEN: usize = 32;
/// One section-table entry: kind, offset, length, checksum.
const ENTRY_LEN: usize = 4 + 4 + 4 + 8;

/// What can be learned from an image without relocating any of it.
///
/// This is the cheap half of §6.2's benchmark 4: deciding whether a cached
/// interface is still current must not cost a relocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub format_version: u32,
    pub shape_hash: u64,
    /// Whatever the driver hashes the source with; this module does not
    /// interpret it.
    pub source_hash: u64,
}

/// Read and validate the header only.
pub fn read_header(bs: &[u8]) -> Result<Header> {
    if bs.len() < HEADER_LEN {
        return Err(Error::Truncated {
            what: "header",
            need: HEADER_LEN,
            have: bs.len(),
        });
    }
    if bs[0..8] != MAGIC {
        return Err(Error::BadMagic);
    }
    let mut r = Reader::new(&bs[8..HEADER_LEN], "header");
    let format_version = r.u32()?;
    if format_version != FORMAT_VERSION {
        return Err(Error::VersionMismatch {
            found: format_version,
            expected: FORMAT_VERSION,
        });
    }
    let shape_hash = r.u64()?;
    if shape_hash != SHAPE_HASH {
        return Err(Error::ShapeMismatch {
            found: shape_hash,
            expected: SHAPE_HASH,
        });
    }
    let source_hash = r.u64()?;
    Ok(Header {
        format_version,
        shape_hash,
        source_hash,
    })
}

struct Sections<'a> {
    map: [Option<&'a [u8]>; 16],
}

impl<'a> Sections<'a> {
    fn parse(bs: &'a [u8]) -> Result<Sections<'a>> {
        read_header(bs)?;
        let mut r = Reader::new(&bs[HEADER_LEN - 4..HEADER_LEN], "section count");
        let n = r.u32()? as usize;
        let table_end = HEADER_LEN
            .checked_add(n.checked_mul(ENTRY_LEN).ok_or(Error::TooLarge)?)
            .ok_or(Error::TooLarge)?;
        if table_end > bs.len() {
            return Err(Error::Truncated {
                what: "section table",
                need: table_end,
                have: bs.len(),
            });
        }
        let mut map: [Option<&[u8]>; 16] = [None; 16];
        let mut tr = Reader::new(&bs[HEADER_LEN..table_end], "section table");
        for _ in 0..n {
            let kind = tr.u32()?;
            let off = tr.u32()? as usize;
            let len = tr.u32()? as usize;
            let sum = tr.u64()?;
            let end = off.checked_add(len).ok_or(Error::TooLarge)?;
            if end > bs.len() {
                return Err(Error::Truncated {
                    what: "section",
                    need: end,
                    have: bs.len(),
                });
            }
            let body = &bs[off..end];
            let found = fnv1a(body);
            if found != sum {
                return Err(Error::Checksum {
                    kind,
                    found,
                    expected: sum,
                });
            }
            let slot = map
                .get_mut(kind as usize)
                .ok_or(Error::BadSectionTable { kind })?;
            if slot.is_some() {
                return Err(Error::BadSectionTable { kind });
            }
            *slot = Some(body);
        }
        Ok(Sections { map })
    }

    fn get(&self, kind: u32) -> Result<Reader<'a>> {
        let body = self.map[kind as usize].ok_or(Error::BadSectionTable { kind })?;
        Ok(Reader::new(body, section_name(kind)))
    }
}

fn section_name(kind: u32) -> &'static str {
    match kind {
        kind::STRINGS => "STRINGS",
        kind::QNAMES => "QNAMES",
        kind::METAS => "METAS",
        kind::ARGINFOS => "ARGINFOS",
        kind::LITERALS => "LITERALS",
        kind::CONHEADS => "CONHEADS",
        kind::NODES => "NODES",
        kind::ELIMS => "ELIMS",
        kind::PLUS => "PLUS",
        kind::DOMS => "DOMS",
        kind::REGIONS => "REGIONS",
        kind::DEFS => "DEFS",
        kind::MODULE => "MODULE",
        _ => "section",
    }
}

/* -------------------------------------------------------------------------- */
/* Encoding                                                                   */
/* -------------------------------------------------------------------------- */

/// Write a module's definitions as an interface image.
///
/// `defs` is given explicitly rather than taken from a `Signature`, because
/// `Signature::defs` is private and has no iterator; see the interface
/// requests.
pub fn encode_module(
    t: &Terms,
    module: &ModuleName,
    source_hash: u64,
    defs: &[&Definition],
) -> Result<Vec<u8>> {
    let roots: Vec<Vec<graph::Ref>> = defs
        .iter()
        .map(|d| defs::roots(d))
        .collect::<Result<Vec<_>>>()?;
    let mut g = Graph::build(t, &roots)?;

    // The payloads, which may still extend the local tables.
    let mut payloads: Vec<Vec<u8>> = Vec::new();
    for d in defs {
        let mut w = Writer::new();
        defs::Enc { g: &mut g }.definition(&mut w, d)?;
        payloads.push(w.into_vec());
    }

    // The layout property §1.10 phase 2 depends on.  Checked on the way out,
    // not only in the tests: an image that does not have it is not one this
    // format promises, and finding out at *load* time would be too late.
    g.check_layout()?;

    let mut secs: Vec<(u32, Vec<u8>)> = Vec::new();

    // CONHEADS, first of the tables to be *written*, because a `ConHead`
    // refers to names by id and so may still extend the name table.  Nothing
    // it writes extends any other table, so one pass reaches the fixed point.
    let mut w = Writer::new();
    w.uvar(g.con_heads.items.len() as u64);
    let con_heads = g.con_heads.items.clone();
    for c in &con_heads {
        let ch = t.con_head(*c).clone();
        let qs = &mut g.qnames;
        tables::enc_con_head(&mut w, &ch, |q| qs.intern(q));
    }
    secs.push((kind::CONHEADS, w.into_vec()));

    // STRINGS: the symbol table.
    let mut w = Writer::new();
    w.seq(g.syms.items.iter(), |w, s| w.str(s.as_str()));
    secs.push((kind::STRINGS, w.into_vec()));

    // QNAMES.
    let mut w = Writer::new();
    w.uvar(g.qnames.items.len() as u64);
    for q in &g.qnames.items {
        tables::enc_qname(&mut w, t.qname(*q))?;
    }
    secs.push((kind::QNAMES, w.into_vec()));

    // METAS.
    let mut w = Writer::new();
    w.seq(g.metas.items.iter(), |w, m| {
        let id = t.meta_id(*m);
        w.uvar(id.id);
        w.uvar(id.module.0);
    });
    secs.push((kind::METAS, w.into_vec()));

    // ARGINFOS.
    let mut w = Writer::new();
    w.uvar(g.arg_infos.items.len() as u64);
    for i in &g.arg_infos.items {
        tables::enc_arg_info(&mut w, t.arg_info(*i));
    }
    secs.push((kind::ARGINFOS, w.into_vec()));

    // LITERALS.
    let mut w = Writer::new();
    w.uvar(g.lits.items.len() as u64);
    for l in &g.lits.items {
        tables::enc_literal(&mut w, t.literal(*l))?;
    }
    secs.push((kind::LITERALS, w.into_vec()));

    // NODES.
    let mut w = Writer::new();
    w.reserve(g.nodes.len() * 20)?;
    w.uvar(g.nodes.len() as u64);
    for n in &g.nodes {
        w.u8(n.tag);
        w.u8(n.flags);
        w.u16(n.len);
        w.u32(n.a);
        w.u32(n.b);
        w.u32(n.c);
        w.u32(n.d);
    }
    secs.push((kind::NODES, w.into_vec()));

    // ELIMS.
    let mut w = Writer::new();
    w.uvar(g.elims.len() as u64);
    for e in &g.elims {
        match e {
            ImgElim::Apply { info, term } => {
                w.u8(0);
                w.uvar(u64::from(*info));
                w.uvar(u64::from(*term));
            }
            ImgElim::Proj { origin, name } => {
                w.u8(1);
                w.u8(*origin);
                w.uvar(u64::from(*name));
            }
            ImgElim::IApply { x, y, r } => {
                w.u8(2);
                w.uvar(u64::from(*x));
                w.uvar(u64::from(*y));
                w.uvar(u64::from(*r));
            }
        }
    }
    secs.push((kind::ELIMS, w.into_vec()));

    // PLUS.
    let mut w = Writer::new();
    w.seq(g.plus.iter(), |w, p| {
        w.uvar(u64::from(p.n));
        w.uvar(u64::from(p.atom));
    });
    secs.push((kind::PLUS, w.into_vec()));

    // DOMS.
    let mut w = Writer::new();
    w.seq(g.doms.iter(), |w, d| {
        w.uvar(u64::from(d.info));
        w.bool(d.is_finite);
        w.opt(d.tactic, |w, x| w.uvar(u64::from(x)));
        w.opt(d.sort, |w, x| w.uvar(u64::from(x)));
        w.uvar(u64::from(d.value));
    });
    secs.push((kind::DOMS, w.into_vec()));

    // REGIONS: the shared region, then one per definition.
    let mut w = Writer::new();
    w.uvar((g.regions.len() + 1) as u64);
    for r in std::iter::once(&g.shared).chain(g.regions.iter()) {
        for v in [
            r.node_start,
            r.node_len,
            r.elim_start,
            r.elim_len,
            r.plus_start,
            r.plus_len,
            r.dom_start,
            r.dom_len,
        ] {
            w.uvar(u64::from(v));
        }
    }
    secs.push((kind::REGIONS, w.into_vec()));

    // DEFS: the index, then the payload blobs.
    let mut w = Writer::new();
    w.uvar(payloads.len() as u64);
    let mut off = 0u64;
    for p in &payloads {
        w.uvar(off);
        w.uvar(p.len() as u64);
        off += p.len() as u64;
    }
    for p in &payloads {
        w.raw(p);
    }
    secs.push((kind::DEFS, w.into_vec()));

    // MODULE.
    let mut w = Writer::new();
    tables::enc_module_name(&mut w, module)?;
    secs.push((kind::MODULE, w.into_vec()));

    assemble(source_hash, &secs)
}

fn assemble(source_hash: u64, secs: &[(u32, Vec<u8>)]) -> Result<Vec<u8>> {
    let mut out = Writer::new();
    out.raw(&MAGIC);
    out.u32(FORMAT_VERSION);
    out.u64(SHAPE_HASH);
    out.u64(source_hash);
    out.u32(Writer::len32(secs.len())?);
    debug_assert_eq!(out.len(), HEADER_LEN);

    let body_start = HEADER_LEN + secs.len() * ENTRY_LEN;
    let mut off = Writer::len32(body_start)?;
    for (k, body) in secs {
        out.u32(*k);
        out.u32(off);
        out.u32(Writer::len32(body.len())?);
        out.u64(fnv1a(body));
        off = off
            .checked_add(Writer::len32(body.len())?)
            .ok_or(Error::TooLarge)?;
    }
    for (_, body) in secs {
        out.raw(body);
    }
    Ok(out.into_vec())
}

/* -------------------------------------------------------------------------- */
/* Decoding                                                                   */
/* -------------------------------------------------------------------------- */

/// A module image, relocated into a live [`Terms`].
pub struct Decoded {
    pub header: Header,
    pub module: ModuleName,
    pub defs: Vec<Definition>,
    /// The shared region, then one per definition, in image coordinates.
    pub shared: Region,
    pub regions: Vec<Region>,
    /// Image node index to live handle, for callers that want to relocate more
    /// than the definitions (§1.10 phase 2 will).
    pub nodes: Vec<Live>,
}

impl Decoded {
    /// The `DefSlot::Undecoded` records §1.10 wants a `Signature` to hold.
    ///
    /// Nothing can install them yet — `Signature::defs` is private and there
    /// is no setter — so this exists to pin the shape and to be the thing the
    /// phase-2 work calls.  The range is the definition's *private* node
    /// range; relocating it also needs the shared region, which is
    /// `regions[0]` of the image.
    #[must_use]
    pub fn undecoded_slots(&self, module: ModuleId) -> Vec<crate::monad::state::DefSlot> {
        self.regions
            .iter()
            .map(|r| crate::monad::state::DefSlot::Undecoded {
                module,
                range: NodeRange {
                    start: r.node_start,
                    len: r.node_len,
                },
            })
            .collect()
    }
}

/// Read an image and relocate all of it into `t`.
///
/// This is §1.10's phase 1 — "may relocate the whole image on load — simple,
/// correct, still no per-object allocation and no GC".  Phase 2 relocates one
/// definition at a time; the layout [`graph`] produces is what makes that a
/// bounded operation, and [`Decoded::undecoded_slots`] is where it starts.
pub fn decode_module(bs: &[u8], t: &mut Terms) -> Result<Decoded> {
    let header = read_header(bs)?;
    let secs = Sections::parse(bs)?;
    for k in kind::ALL {
        secs.get(k)?;
    }

    // -- the tables, in dependency order ----------------------------------
    let mut r = secs.get(kind::STRINGS)?;
    let syms: Vec<Symbol> = r.seq(|r| Ok(agda_utils::interner::intern(r.str()?)))?;
    r.finish()?;

    let mut r = secs.get(kind::QNAMES)?;
    let n = r.seq_len()?;
    let mut qnames: Vec<QNameId> = Vec::new();
    qnames.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let q = tables::dec_qname(&mut r)?;
        qnames.push(t.intern_qname(q));
    }
    r.finish()?;

    let mut r = secs.get(kind::METAS)?;
    let metas: Vec<MetaId> = r.seq(|r| {
        let id = r.uvar()?;
        let m = r.uvar()?;
        Ok(MetaId {
            id,
            module: agda_syntax::top_level_module_name::boot::ModuleNameHash(m),
        })
    })?;
    r.finish()?;

    let mut r = secs.get(kind::ARGINFOS)?;
    let n = r.seq_len()?;
    let mut arg_infos: Vec<ArgInfoId> = Vec::new();
    arg_infos.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let ai = tables::dec_arg_info(&mut r)?;
        arg_infos.push(t.intern_arg_info(ai));
    }
    r.finish()?;

    let mut r = secs.get(kind::LITERALS)?;
    let n = r.seq_len()?;
    let mut lits: Vec<LitId> = Vec::new();
    lits.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let l = tables::dec_literal(&mut r)?;
        lits.push(t.intern_literal(l));
    }
    r.finish()?;

    let mut r = secs.get(kind::CONHEADS)?;
    let n = r.seq_len()?;
    let mut con_heads: Vec<ConHeadId> = Vec::new();
    con_heads.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let c = tables::dec_con_head(&mut r, |i| {
            qnames
                .get(i as usize)
                .copied()
                .ok_or(Error::BadIndex { what: "qname", i })
        })?;
        con_heads.push(t.intern_con_head(c));
    }
    r.finish()?;

    // -- the slabs --------------------------------------------------------
    let mut r = secs.get(kind::ELIMS)?;
    let img_elims: Vec<ImgElim> = r.seq(|r| {
        Ok(match r.u8()? {
            0 => ImgElim::Apply {
                info: r.uvar32()?,
                term: r.uvar32()?,
            },
            1 => ImgElim::Proj {
                origin: r.u8()?,
                name: r.uvar32()?,
            },
            2 => ImgElim::IApply {
                x: r.uvar32()?,
                y: r.uvar32()?,
                r: r.uvar32()?,
            },
            tg => {
                return Err(Error::BadTag {
                    what: "Elim",
                    tag: u32::from(tg),
                })
            }
        })
    })?;
    r.finish()?;

    let mut r = secs.get(kind::PLUS)?;
    let img_plus: Vec<ImgPlus> = r.seq(|r| {
        Ok(ImgPlus {
            n: r.uvar32()?,
            atom: r.uvar32()?,
        })
    })?;
    r.finish()?;

    let mut r = secs.get(kind::DOMS)?;
    let img_doms: Vec<ImgDom> = r.seq(|r| {
        Ok(ImgDom {
            info: r.uvar32()?,
            is_finite: r.bool()?,
            tactic: r.opt(Reader::uvar32)?,
            sort: r.opt(Reader::uvar32)?,
            value: r.uvar32()?,
        })
    })?;
    r.finish()?;

    let mut r = secs.get(kind::NODES)?;
    let n = r.seq_len()?;
    let mut img_nodes: Vec<ImgNode> = Vec::new();
    img_nodes.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        img_nodes.push(ImgNode {
            tag: r.u8()?,
            flags: r.u8()?,
            len: r.u16()?,
            a: r.u32()?,
            b: r.u32()?,
            c: r.u32()?,
            d: r.u32()?,
        });
    }
    r.finish()?;

    let mut r = secs.get(kind::REGIONS)?;
    let regions_all: Vec<Region> = r.seq(|r| {
        Ok(Region {
            node_start: r.uvar32()?,
            node_len: r.uvar32()?,
            elim_start: r.uvar32()?,
            elim_len: r.uvar32()?,
            plus_start: r.uvar32()?,
            plus_len: r.uvar32()?,
            dom_start: r.uvar32()?,
            dom_len: r.uvar32()?,
        })
    })?;
    r.finish()?;
    let (shared, regions) = regions_all
        .split_first()
        .ok_or(Error::Empty { what: "REGIONS" })?;

    let mut r = secs.get(kind::MODULE)?;
    let module = tables::dec_module_name(&mut r)?;
    r.finish()?;

    // -- relocation -------------------------------------------------------
    let reloc = Relocator {
        img_nodes: &img_nodes,
        img_elims: &img_elims,
        img_plus: &img_plus,
        img_doms: &img_doms,
        syms: &syms,
        qnames: &qnames,
        metas: &metas,
        lits: &lits,
        arg_infos: &arg_infos,
        con_heads: &con_heads,
    };
    let (nodes, doms) = reloc.run(t)?;

    // -- the definition payloads ------------------------------------------
    let mut r = secs.get(kind::DEFS)?;
    let n = r.seq_len()?;
    let mut index: Vec<(usize, usize)> = Vec::new();
    index.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        index.push((r.uvar_usize()?, r.uvar_usize()?));
    }
    let blob_at = r.pos();
    let blob = r.raw(r.remaining())?;
    let _ = blob_at;
    let dec = defs::Dec {
        nodes: &nodes,
        doms: &doms,
        qnames: &qnames,
        con_heads: &con_heads,
        syms: &syms,
    };
    let mut out = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for (off, len) in index {
        let end = off.checked_add(len).ok_or(Error::TooLarge)?;
        if end > blob.len() {
            return Err(Error::Truncated {
                what: "DEFS payload",
                need: end,
                have: blob.len(),
            });
        }
        let mut pr = Reader::new(&blob[off..end], "definition");
        out.push(dec.definition(&mut pr, t)?);
        pr.finish()?;
    }

    Ok(Decoded {
        header,
        module,
        defs: out,
        shared: *shared,
        regions: regions.to_vec(),
        nodes,
    })
}

/* -------------------------------------------------------------------------- */
/* The relocator                                                              */
/* -------------------------------------------------------------------------- */

/// Turn the image arrays back into live arena handles.
///
/// One forward pass over the node array.  Nothing recurses: the layout
/// guarantees every reference points behind the node that makes it, so a
/// `for` loop is enough however deep the source term was (§6.1 item 3).
///
/// Everything goes through the arena's own constructors, which is what makes
/// interning identity survive: a node the target arena already holds comes
/// back as *that* node, not a copy.
struct Relocator<'a> {
    img_nodes: &'a [ImgNode],
    img_elims: &'a [ImgElim],
    img_plus: &'a [ImgPlus],
    img_doms: &'a [ImgDom],
    syms: &'a [Symbol],
    qnames: &'a [QNameId],
    metas: &'a [MetaId],
    lits: &'a [LitId],
    arg_infos: &'a [ArgInfoId],
    con_heads: &'a [ConHeadId],
}

macro_rules! lookup {
    ($self:ident, $field:ident, $what:literal, $i:expr) => {
        $self
            .$field
            .get($i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: $what, i: $i })
    };
}

impl Relocator<'_> {
    fn run(&self, t: &mut Terms) -> Result<(Vec<Live>, Vec<DomId>)> {
        let mut live: Vec<Live> = Vec::new();
        live.try_reserve(self.img_nodes.len())
            .map_err(|_| Error::OutOfMemory)?;
        let mut doms: Vec<Option<DomId>> = vec![None; self.img_doms.len()];

        for (i, n) in self.img_nodes.iter().enumerate() {
            let i = i as u32;
            let v = match n.tag {
                tag::VAR => {
                    let es = self.spine(&live, i, n)?;
                    Live::Term(t.var(Tier::Persistent, n.a, &es))
                }
                tag::LAM => {
                    let info = lookup!(self, arg_infos, "arginfo", n.a)?;
                    let name = lookup!(self, syms, "symbol", n.b)?;
                    let body = at(&live, i, n.c)?.term()?;
                    Live::Term(t.lam(
                        Tier::Persistent,
                        info,
                        Abs {
                            name,
                            kind: graph::abs_kind_of(n.flags),
                            body,
                        },
                    ))
                }
                tag::LIT => {
                    let l = lookup!(self, lits, "literal", n.a)?;
                    Live::Term(t.lit(Tier::Persistent, l))
                }
                tag::DEF => {
                    let f = lookup!(self, qnames, "qname", n.a)?;
                    let es = self.spine(&live, i, n)?;
                    Live::Term(t.def(Tier::Persistent, f, &es))
                }
                tag::CON => {
                    let c = lookup!(self, con_heads, "conhead", n.a)?;
                    let ci = graph::con_origin_of(n.flags)?;
                    let es = self.spine(&live, i, n)?;
                    Live::Term(t.con(Tier::Persistent, c, ci, &es))
                }
                tag::PI => {
                    let d = self.dom(t, &mut doms, &live, i, n.a)?;
                    let name = lookup!(self, syms, "symbol", n.b)?;
                    let sort = at(&live, i, n.c)?.sort()?;
                    let term = at(&live, i, n.d)?.term()?;
                    Live::Term(t.pi(
                        Tier::Persistent,
                        d,
                        Abs {
                            name,
                            kind: graph::abs_kind_of(n.flags),
                            body: Type { sort, term },
                        },
                    ))
                }
                tag::SORT => {
                    let s = at(&live, i, n.a)?.sort()?;
                    Live::Term(t.sort_term(Tier::Persistent, s))
                }
                tag::LEVEL => {
                    let l = at(&live, i, n.a)?.level()?;
                    Live::Term(t.level_term(Tier::Persistent, l))
                }
                tag::META_V => {
                    let m = lookup!(self, metas, "meta", n.a)?;
                    let es = self.spine(&live, i, n)?;
                    Live::Term(t.meta_v(Tier::Persistent, m, &es))
                }
                tag::DONT_CARE => {
                    let x = at(&live, i, n.a)?.term()?;
                    Live::Term(t.dont_care(Tier::Persistent, x))
                }
                tag::DUMMY => {
                    let es = self.spine(&live, i, n)?;
                    if n.flags & graph::FLAG_BRAVE != 0 {
                        let x = at(&live, i, n.a)?.term()?;
                        Live::Term(t.dummy_brave(Tier::Persistent, x, &es))
                    } else {
                        let s = lookup!(self, syms, "symbol", n.a)?;
                        Live::Term(t.dummy(Tier::Persistent, s, &es))
                    }
                }
                tag::UNIV => {
                    let u = tables::univ_of(n.flags)?;
                    let l = at(&live, i, n.a)?.level()?;
                    Live::Sort(t.univ_sort(Tier::Persistent, u, l))
                }
                tag::INF => {
                    let u = tables::univ_of(n.flags)?;
                    Live::Sort(t.inf_sort(Tier::Persistent, u, n.a))
                }
                tag::SIZE_UNIV => Live::Sort(
                    t.nullary_sort(Tier::Persistent, crate::syntax_internal::NodeTag::SizeUniv),
                ),
                tag::LOCK_UNIV => Live::Sort(
                    t.nullary_sort(Tier::Persistent, crate::syntax_internal::NodeTag::LockUniv),
                ),
                tag::LEVEL_UNIV => Live::Sort(
                    t.nullary_sort(Tier::Persistent, crate::syntax_internal::NodeTag::LevelUniv),
                ),
                tag::INTERVAL_UNIV => Live::Sort(t.nullary_sort(
                    Tier::Persistent,
                    crate::syntax_internal::NodeTag::IntervalUniv,
                )),
                tag::PI_SORT => {
                    let d = self.dom(t, &mut doms, &live, i, n.a)?;
                    let s = at(&live, i, n.b)?.sort()?;
                    let name = lookup!(self, syms, "symbol", n.c)?;
                    let body = at(&live, i, n.d)?.sort()?;
                    Live::Sort(t.pi_sort(
                        Tier::Persistent,
                        d,
                        s,
                        Abs {
                            name,
                            kind: graph::abs_kind_of(n.flags),
                            body,
                        },
                    ))
                }
                tag::FUN_SORT => {
                    let a = at(&live, i, n.a)?.sort()?;
                    let b = at(&live, i, n.b)?.sort()?;
                    Live::Sort(t.fun_sort(Tier::Persistent, a, b))
                }
                tag::UNIV_SORT => {
                    let s = at(&live, i, n.a)?.sort()?;
                    Live::Sort(t.univ_sort_of(Tier::Persistent, s))
                }
                tag::META_S => {
                    let m = lookup!(self, metas, "meta", n.a)?;
                    let es = self.spine(&live, i, n)?;
                    Live::Sort(t.meta_s(Tier::Persistent, m, &es))
                }
                tag::DEF_S => {
                    let f = lookup!(self, qnames, "qname", n.a)?;
                    let es = self.spine(&live, i, n)?;
                    Live::Sort(t.def_s(Tier::Persistent, f, &es))
                }
                tag::DUMMY_S => {
                    let s = lookup!(self, syms, "symbol", n.a)?;
                    Live::Sort(t.dummy_s(Tier::Persistent, s))
                }
                tag::MAX => {
                    let ps = self.summands(&live, i, n)?;
                    Live::Level(t.max_level(Tier::Persistent, n.a, &ps))
                }
                other => {
                    return Err(Error::BadTag {
                        what: "node tag",
                        tag: u32::from(other),
                    })
                }
            };
            live.push(v);
        }

        // Domains reached only through a `Telescope` — a clause's `tel`, a
        // record's `_recTel` — have no `Pi` or `PiSort` node pointing at them,
        // so the loop above never built them.  They are still in the image
        // (the root walk put them there), and by now every node they reference
        // is live, so a second pass finishes them.  Anything still missing
        // after that is an encoder bug and stays `Unplaced` rather than
        // becoming a fabricated domain.
        let ceiling = u32::try_from(live.len()).map_err(|_| Error::TooLarge)?;
        for i in 0..self.img_doms.len() {
            let i = u32::try_from(i).map_err(|_| Error::TooLarge)?;
            self.dom(t, &mut doms, &live, ceiling, i)?;
        }

        let doms = doms
            .into_iter()
            .map(|d| d.ok_or(Error::Unplaced))
            .collect::<Result<Vec<_>>>()?;
        Ok((live, doms))
    }

    fn slice_bounds(&self, start: u32, len: u16, total: usize) -> Result<(usize, usize)> {
        let s = start as usize;
        let e = s.checked_add(len as usize).ok_or(Error::TooLarge)?;
        if e > total {
            return Err(Error::BadIndex {
                what: "slab range",
                i: start,
            });
        }
        Ok((s, e))
    }

    fn spine(&self, live: &[Live], at: u32, n: &ImgNode) -> Result<Vec<Elim>> {
        if n.len == 0 {
            return Ok(Vec::new());
        }
        let (s, e) = self.slice_bounds(n.b, n.len, self.img_elims.len())?;
        let mut out = Vec::new();
        out.try_reserve(e - s).map_err(|_| Error::OutOfMemory)?;
        for ie in &self.img_elims[s..e] {
            out.push(match *ie {
                ImgElim::Apply { info, term } => Elim::Apply(
                    lookup!(self, arg_infos, "arginfo", info)?,
                    term_at(live, at, term)?,
                ),
                ImgElim::Proj { origin, name } => Elim::Proj(
                    tables::proj_origin_of(origin)?,
                    lookup!(self, qnames, "qname", name)?,
                ),
                ImgElim::IApply { x, y, r } => Elim::IApply(
                    term_at(live, at, x)?,
                    term_at(live, at, y)?,
                    term_at(live, at, r)?,
                ),
            });
        }
        Ok(out)
    }

    fn summands(&self, live: &[Live], at: u32, n: &ImgNode) -> Result<Vec<PlusLevel>> {
        if n.len == 0 {
            return Ok(Vec::new());
        }
        let (s, e) = self.slice_bounds(n.b, n.len, self.img_plus.len())?;
        let mut out = Vec::new();
        out.try_reserve(e - s).map_err(|_| Error::OutOfMemory)?;
        for p in &self.img_plus[s..e] {
            out.push(PlusLevel {
                n: p.n,
                atom: term_at(live, at, p.atom)?,
            });
        }
        Ok(out)
    }

    /// Build image domain `i`, memoised.  Its children are all behind the node
    /// that first uses it, so they are already live.
    fn dom(
        &self,
        t: &mut Terms,
        doms: &mut [Option<DomId>],
        live: &[Live],
        at: u32,
        i: u32,
    ) -> Result<DomId> {
        if let Some(d) = doms.get(i as usize).copied().flatten() {
            return Ok(d);
        }
        let img = self
            .img_doms
            .get(i as usize)
            .ok_or(Error::BadIndex { what: "dom", i })?;
        let d = crate::syntax_internal::Dom {
            info: lookup!(self, arg_infos, "arginfo", img.info)?,
            name: crate::syntax_internal::NamedNameId::NONE,
            is_finite: img.is_finite,
            tactic: img.tactic.map(|x| term_at(live, at, x)).transpose()?,
            sort: img.sort.map(|x| sort_at(live, at, x)).transpose()?,
            value: term_at(live, at, img.value)?,
        };
        let id = t.alloc_dom(Tier::Persistent, d);
        doms[i as usize] = Some(id);
        Ok(id)
    }
}

fn at(live: &[Live], at: u32, j: u32) -> Result<Live> {
    if j >= at {
        return Err(Error::LayoutForward { at, to: j });
    }
    live.get(j as usize)
        .copied()
        .ok_or(Error::BadIndex { what: "node", i: j })
}

fn term_at(live: &[Live], a: u32, j: u32) -> Result<TermId> {
    at(live, a, j)?.term()
}

fn sort_at(live: &[Live], a: u32, j: u32) -> Result<SortId> {
    at(live, a, j)?.sort()
}

/// Keep the unused-import checker honest about handles the public API mentions
/// only in documentation.
#[allow(dead_code)]
fn _handles(_: LevelId, _: SortId, _: TermId) {}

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
//! [ 24-byte prefix: source hash | full hash | format id ]   <- prefix
//! [ section count ][ flags ]
//! [ directory: (kind, encoding, offset, length) * n ]       <- section
//! [ HEADER: shape hash | module name | (kind, checksum) * n ]
//! [ STRINGS ]                                               <- strings
//! [ ARENA_NODES ][ ARENA_ELIMS ][ ARENA_PLUS ][ ARENA_DOMS ] <- image
//! [ ARENA_ARG_INFOS ][ ARENA_CON_HEADS ][ ARENA_LITERALS ]
//! [ ARENA_QNAMES ][ ARENA_METAS ][ ARENA_REGIONS ]
//! [ DEFINITION_INDEX ][ DEFINITION_BLOB ]                   <- defs
//! ```
//!
//! This is **one** format, reconciled from two that were written in parallel:
//! the container — [`prefix`], [`section`], [`strings`], [`hash`], [`image`] —
//! and the payload — [`graph`], [`defs`], [`tables`].  The container won on
//! three counts the flat header it replaced could not be given without
//! becoming it: a `full_hash` so that staleness can be decided transitively
//! from a 16-byte read, an open [`section::SectionKind`] space where an
//! unknown section is skipped rather than fatal, and per-section alignment so
//! the arena is read as records rather than decoded.  What came the other way
//! is the checking: the shape hash and a checksum per section.
//!
//! The four arena arrays — nodes, elims, level summands, domains — are stored
//! in the arena's own shape, as fixed-size records, with every index rewritten
//! to be image-local and index 0 reserved as the sentinel so that a zero means
//! `None` in four bytes.  [`graph`] lays them out as
//! `[sentinel][shared][def 0][def 1]...` so that relocating one definition is
//! a bounded forward pass; see that module for why the two-tier layout is what
//! §1.10's "a `Definition` occupies a contiguous node range" has to become in
//! the presence of hash-consing.
//!
//! # How it fails
//!
//! The standing rule is that a serialiser which silently loses or mangles a
//! definition is a soundness bug with a long fuse: the wrong thing gets
//! accepted on the *next* run.  So:
//!
//! * the format id, and a **shape hash**, are checked before anything else is
//!   read.  The shape hash is a compile-time hash of a string naming every
//!   type the format encodes and its variant count, so adding a `Defn`
//!   constructor without bumping [`FORMAT_VERSION`] still rejects old images
//!   rather than misreading them;
//! * every section carries its own length, and a checksum in the `HEADER`
//!   section, so truncation and bit rot are errors rather than garbage;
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

pub mod base;
pub mod builtins;
pub mod bytes;
pub mod defs;
pub mod graph;
pub mod hash;
pub mod image;
pub mod instances;
pub mod prefix;
pub mod section;
pub mod strings;
pub mod tables;
pub mod trees;

#[cfg(test)]
mod tests;

/* -------------------------------------------------------------------------- */
/* Where a CCId's tree comes from                                             */
/* -------------------------------------------------------------------------- */

/// Where [`encode_module`] finds the compiled case tree a `CCId` names.
///
/// `Signature`'s `cc` arena is not reachable from [`Terms`] — it belongs to the
/// signature, not to the term arena — so the encoder cannot resolve a `CCId`
/// by itself.  A trait rather than an extra `&TCState` parameter because the
/// tests build a `Terms` with no signature behind it at all, and because the
/// *only* thing the encoder needs is this one lookup.
///
/// # The refusal is the point
///
/// [`CcSource::require`] is an error and not an `Option`.  A definition whose
/// `funCompiled` was written as `None` because the source could not find it
/// reduces differently on the next run — it falls back to the clause list,
/// which may have been compiled away — and that is a wrong accept manufactured
/// by the encoder.  The standing rule is that nothing is written which cannot
/// be read back.
pub trait CcSource {
    /// The tree, if this source has one.
    fn cc_tree(&self, id: crate::monad::state::CCId) -> Option<std::rc::Rc<CompiledClauses>>;

    /// The tree, or [`Error::Unsupported`] naming the field that wanted it.
    fn require(
        &self,
        id: crate::monad::state::CCId,
        what: &'static str,
    ) -> Result<std::rc::Rc<CompiledClauses>> {
        self.cc_tree(id).ok_or(Error::Unsupported { what })
    }
}

/// A source with no case trees at all.
///
/// Every `CCId` is [`Error::Unsupported`], which is exactly the behaviour the
/// format had before case trees were encodable, and exactly what a caller that
/// has a `Terms` and no `Signature` should get.
impl CcSource for () {
    fn cc_tree(&self, _: crate::monad::state::CCId) -> Option<std::rc::Rc<CompiledClauses>> {
        None
    }
}

impl CcSource for crate::monad::state::TCState {
    fn cc_tree(&self, id: crate::monad::state::CCId) -> Option<std::rc::Rc<CompiledClauses>> {
        self.cc_tree(id)
    }
}

use crate::monad::base::ModuleId;
use crate::compiled_clause::CompiledClauses;
use crate::monad::state::{Definition, Defn, NodeRange};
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
use hash::Hash;
use image::{ArenaImage, ArenaWriter, RawDom, RawElim, RawNode, RawPlusLevel};
use prefix::InterfacePrefix;
use section::{Image, ImageBuilder, SectionKind};
use strings::{StringTable, StringTableBuilder};

/* -------------------------------------------------------------------------- */
/* Versioning                                                                 */
/* -------------------------------------------------------------------------- */

/// Bumped in the same commit as any change to the byte layout.
///
/// This is the low word of [`prefix::FORMAT_ID`], which is what is actually on
/// disk; `format_id_agrees_with_the_format_version` pins the two together, so
/// bumping one without the other is a test failure rather than a file two
/// builds disagree about.
///
/// Upstream carries the same discipline and the same warning:
///
/// > NOTE: Every time the interface format is changed the interface version
/// > number should be bumped _in the same patch_.
pub const FORMAT_VERSION: u32 = 8;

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
    // Added in FORMAT_VERSION 7: `DatatypeData::positivity_checked` and its
    // `RecordData` twin.  Naming it here means an older image fails the shape
    // check rather than being read with the byte absent -- which would default
    // the field and so could turn a cancelled positivity check into a
    // certificate claiming the check ran.
    "data-record=positivity_checked;",
    // Added in FORMAT_VERSION 8: `ConstructorData::inline` (`conInline`).
    "constructor=inline;",
    // Added in FORMAT_VERSION 2 and extended in 3.  The OPTIONS section
    // carries the option
    // fingerprint, the imported-module hashes and the certificate; naming it
    // here means an image written before it existed fails the shape check
    // instead of being read with the section merely absent, which would read
    // as "no certificate" on a file that in fact predates the concept.
    "provenance=options_hash+imports+unresolved+certificate;",
    // Added in FORMAT_VERSION 4.  `iBuiltin`, keyed by the pragma spelling
    // rather than by the discriminant; see [`builtins`] for why the string is
    // the stable half.  Named here so that an image written before the section
    // existed fails the shape check rather than being read with the section
    // merely absent -- which would read as "this module binds no builtins" on a
    // file that in fact predates the concept, and a module whose `BUILTIN SUC`
    // silently vanished does not reduce.
    "builtins=local,key=pragma-string;",
    // Added in FORMAT_VERSION 5.  `PrimitiveData::covered` -- whether a
    // `Defn::Primitive`'s clauses carry the coverage check that ran on them
    // while the definition was still a `Defn::Function`.  Named here because
    // the alternative reading of an older image is the *dangerous* direction:
    // the byte is simply absent, and a decoder that filled in `true` would be
    // certifying a coverage check nobody ran.  Failing the shape check is the
    // only honest way to read an image that predates the field.
    "primitive=covered;",
    // Added in FORMAT_VERSION 6.  `PrimitiveData::terminates` -- whether a
    // `Defn::Primitive`'s clauses carry the termination check that ran on them
    // while the definition was still a `Defn::Function`, *and* whether it
    // answered yes.  Named here for the reason `primitive=covered` is: the
    // byte is simply absent from an older image, and a decoder that filled in
    // `true` would be certifying a size-change analysis nobody ran.
    "primitive=terminates;",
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
    /// The prefix does not carry our [`prefix::FORMAT_ID`].  Kept as a
    /// distinct variant because the tests name it; the container raises
    /// [`base::Error::WrongFormat`] for the same condition.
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
    ///
    /// `what` names the `Definition` field it came out of, or
    /// `"a reachable subterm"` when the backstop in `Graph::build` caught it
    /// below the roots.  A raw index on its own is what 86 of the 237
    /// certifying `test/Succeed` modules got instead of an interface, and it
    /// identifies nothing: the fix is in whichever pass stored the handle, and
    /// the field is the only thing that says which pass that is.
    ScratchHandle { raw: u32, what: &'static str },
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
    /// A boxed recursive tree nested deeper than [`trees::MAX_DEPTH`].
    ///
    /// Raised at *both* ends, and both are load-bearing.  At decode time it is
    /// a memory-safety guard: `CompiledClauses` and `Pattern` are boxed
    /// recursive types with the compiler's **derived** drop glue, so a tree a
    /// corrupt file made a hundred thousand deep overflows the stack when the
    /// decoded value is released — after the decoder itself, which is
    /// iterative, has returned successfully.  At encode time it keeps the
    /// invariant that nothing is written which cannot be read back.
    TooDeep { what: &'static str, depth: usize },
    /// The container — prefix, section directory, string table, arena
    /// records — rejected the file.  See [`base::Error`].
    Container(base::Error),
}

impl From<base::Error> for Error {
    fn from(e: base::Error) -> Error {
        Error::Container(e)
    }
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
            Error::ScratchHandle { raw, what } => write!(
                f,
                "a scratch-tier handle ({raw:#x}) reached the serialiser in {what}; it \
                 would be reclaimed and read back as a wrong term"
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
            Error::TooDeep { what, depth } => write!(
                f,
                "{what} nests {depth} deep, over the limit of {}",
                trees::MAX_DEPTH
            ),
            Error::Container(e) => write!(f, "{e}"),
        }
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;

/* -------------------------------------------------------------------------- */
/* Sections                                                                   */
/* -------------------------------------------------------------------------- */

/* -------------------------------------------------------------------------- */
/* The container                                                              */
/* -------------------------------------------------------------------------- */

//  The container is [`section`] — 24-byte [`prefix::InterfacePrefix`], then a
//  section directory of `(kind, encoding, offset, len)`, then the bodies at
//  their natural alignment.  It won over the flat magic-plus-table this module
//  used to carry for three reasons, all of them properties the flat one could
//  not be given without becoming it:
//
//  1. **`full_hash`.**  The prefix stores the hash of the module's whole
//     dependency cone next to the hash of its own source, so
//     `getStoredInterface`'s recursive freshness check is 16 bytes read at
//     offset 0 per module.  A header with only `source_hash` cannot decide
//     whether an interface is stale, because staleness is transitive.
//  2. **An open kind space.**  Unknown [`SectionKind`]s are skipped, so a
//     highlighting index or a profiling table can be added without a format
//     bump.  The flat table was a 16-slot array with all thirteen kinds
//     required; adding one was a format break.
//  3. **Alignment.**  The arena sections hold fixed-size records at their
//     natural alignment, so relocation reads records rather than decoding
//     varints.  That is also what [`image::Records`] is for.
//
//  What came the other way, from the flat table, is the checking: the
//  directory carries no checksums, so [`SectionKind::HEADER`] carries a
//  `(kind, fnv1a)` pair for every other section, and [`SHAPE_HASH`] is checked
//  before any of them is read.

/// The shape hash and the module name: what [`SectionKind::HEADER`] holds
/// besides the checksum table.
///
/// This is the cheap half of §6.2's benchmark 4: deciding whether a cached
/// interface is still current must not cost a relocation, and
/// [`prefix::probe_hashes`] does it in sixteen bytes without even coming here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Header {
    pub format_version: u32,
    pub shape_hash: u64,
    /// `iSourceHash`: the hash of the module's own source text.
    pub source_hash: Hash,
    /// `iFullHash`: the hash of its whole dependency cone.
    pub full_hash: Hash,
}

/* -------------------------------------------------------------------------- */
/* Provenance: what makes an image *this* build's, and what it certifies      */
/* -------------------------------------------------------------------------- */

/// Everything an image records about the world outside the byte format.
///
/// [`SectionKind::OPTIONS`]'s doc says it is "read on *every* load, before
/// anything else, because `recheckBecausePragmaOptionsChanged` can invalidate
/// the interface", and this is what it holds.  The imported-module hashes ride
/// in the same section rather than in `HEADER` because staleness needs the two
/// together and wants exactly one section read to decide.
///
/// # Deviation from the Haskell original
///
/// Upstream stores `iDefaultPragmaOptions`, `iFilePragmaOptions` and
/// `iOptionsUsed` as whole `PragmaOptions` records and compares them with
/// `blankOut used /= blankOut current`.  We store a **64-bit fingerprint** of
/// the same blanked record instead.  What is preserved is the decision: a
/// fingerprint mismatch is exactly an option-set mismatch, up to a 2^-64
/// collision.  What is gained is layering — `agda-tc` cannot see
/// `PragmaOptions`, which lives in `agda-driver`, and a container that had to
/// would invert the crate dependency.  The fingerprint is opaque here on
/// purpose; [`crate::serialise`] never interprets it, it only compares.
///
/// What is *lost* is the ability to say **which** option differs in the
/// `-v import.iface:5` message.  That is a diagnostic, not a decision.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Provenance {
    /// A fingerprint of the option set, the dialect and the binary the module
    /// was checked under.  Two images agree iff the fingerprints do.
    pub options_hash: u64,
    /// `iImportedModules`: the dotted name of every module in the direct
    /// import list, with the full hash recorded for it at write time.
    pub imported_modules: Vec<(String, Hash)>,
    /// Modules the writing run looked for and **did not find**.
    ///
    /// Upstream has no counterpart because upstream aborts: a module it cannot
    /// resolve is a hard error and no interface is written.  This build
    /// compensates for one such failure rather than aborting —
    /// `importPrimitives` probes for `Agda.Primitive` on every file and
    /// synthesises the sorts when it is absent — so an interface can be
    /// written for a module that was checked against a *synthesised*
    /// `Agda.Primitive`.  Such a module is not the same module as one checked
    /// against the real one, and nothing else in this record can say so: a
    /// module that never loaded has no hash to record.
    ///
    /// So the names are recorded, and a reader checks that each of them still
    /// fails to resolve.  Cheap — no file is read, only looked for — and it
    /// closes the case where the real `Agda.Primitive` appears on the include
    /// path between two runs.
    pub unresolved: Vec<String>,
    /// The audit rows recorded at the moment the writer certified this module.
    ///
    /// `None` means the writer could **not** certify it.  There is no third
    /// state: a certificate is either what the check produced or absent, and
    /// a reader that finds `None` must re-check.
    pub certificate: Option<Vec<String>>,
    /// `iWarnings`: the warning report the writing run printed, **rendered**.
    ///
    /// Empty for a module that warned about nothing, and then no `WARNINGS`
    /// section is written at all -- which is 131 of the 142 `test/Succeed`
    /// modules that get an interface.  The other 11 are why this field exists:
    /// a warm load used to return an empty stdout for all 142, so those 11
    /// printed a warning cold and nothing warm, and the `.warn` golden beside
    /// each of them is the cold answer.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream stores `iWarnings :: [TCWarning]` -- structured warnings that
    /// the reading run renders itself.  This stores the rendered bytes.
    ///
    /// What is gained is exactly the property that matters: a warm run must
    /// print what the cold run printed, and the way to be sure of that is to
    /// print the same bytes.  Re-rendering from structure would mean the warm
    /// path and the cold path each had a renderer, and two renderers that have
    /// to agree are two renderers that eventually will not.
    ///
    /// What is lost is the ability to re-render under different `-W` flags.
    /// That is not a loss here: the `-W` words are part of the command line,
    /// the command line is folded into [`Provenance::options_hash`] verbatim,
    /// and a different one therefore invalidates the image rather than
    /// re-rendering it.
    ///
    /// It rides in its own section ([`section::SectionKind::WARNINGS`]) and
    /// **not** in `OPTIONS`, so that [`read_probe`] -- which runs once per cone
    /// module on a warm run -- never pages it in.
    pub warnings: String,
}

/// Evidence that a *validated* image recorded a certificate.
///
/// The field is private and there is no public constructor, no `Default` and
/// no way to build one from a `Vec<String>`: the only source of a
/// `CertificateRecord` is [`decode_module`], and [`decode_module`] produces one
/// only after [`prefix::FORMAT_ID`], [`SHAPE_HASH`] and **every section
/// checksum** have been checked.
///
/// That is the whole point.  `agda-cli`'s `Verdict::Checked` carries an
/// `audit::Certificate` whose sole constructor is `Ledger::certify`; loading a
/// module from an interface must not manufacture one.  Handing it a
/// `CertificateRecord` instead means the certificate it produces is a *replay*
/// of one that was really issued, by a binary with this fingerprint, over
/// bytes that hash to what the writer said they would.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CertificateRecord {
    rows: Vec<String>,
}

impl CertificateRecord {
    /// The audit rows as the writer recorded them.
    #[must_use]
    pub fn rows(&self) -> &[String] {
        &self.rows
    }
}

/// The cheap staleness probe: prefix plus the `HEADER` and `OPTIONS` sections,
/// relocating nothing and reading no arena.
///
/// **The certificate is deliberately not here.**  This function does not
/// verify section checksums — it is the 167-times-per-warm-run path and
/// verifying them would mean hashing the whole file — so what it returns is
/// only fit for a *conservative* decision.  A corrupt `OPTIONS` yields a wrong
/// fingerprint, which reads as stale, which re-checks.  A corrupt certificate
/// would read as an accept, so the certificate is reachable only through
/// [`decode_module`], which checks every section first.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Probe {
    pub header: Header,
    pub module: ModuleName,
    pub options_hash: u64,
    pub imported_modules: Vec<(String, Hash)>,
    pub unresolved: Vec<String>,
}

/// Read the prefix, the header and the options section without verifying the
/// body.  See [`Probe`] for why that is enough, and for what it is not enough
/// for.
pub fn read_probe(bs: &[u8]) -> Result<Probe> {
    let img = Image::parse(bs)?;
    let (shape_hash, module, _sums) = read_header_section(&img)?;
    let p = read_options_section(&img)?;
    Ok(Probe {
        header: Header {
            format_version: FORMAT_VERSION,
            shape_hash,
            source_hash: img.prefix().source_hash,
            full_hash: img.prefix().full_hash,
        },
        module,
        options_hash: p.options_hash,
        imported_modules: p.imported_modules,
        unresolved: p.unresolved,
    })
}

/// The `OPTIONS` section: fingerprint, imported modules, certificate.
fn read_options_section(img: &Image<'_>) -> Result<Provenance> {
    let mut r = Reader::new(img.require(SectionKind::OPTIONS)?, "OPTIONS");
    let options_hash = r.u64()?;
    let imported_modules = r.seq(|r| {
        let name = r.str()?.to_owned();
        Ok((name, r.u64()?))
    })?;
    let unresolved = r.seq(|r| Ok(r.str()?.to_owned()))?;
    let certificate = r.opt(|r| r.seq(|r| Ok(r.str()?.to_owned())))?;
    r.finish()?;
    Ok(Provenance {
        options_hash,
        imported_modules,
        unresolved,
        certificate,
        // Not in this section; `pass_the_gates` calls
        // `read_warnings_section` next.  `read_probe` leaves it empty on
        // purpose: the probe reads unverified bytes, and these go to a
        // terminal.
        warnings: String::new(),
    })
}

/// The `WARNINGS` section: the report the writing run printed, verbatim.
///
/// Absent means "this module warned about nothing", which is 131 of the 142
/// `test/Succeed` modules that get an interface at all -- so the section is
/// optional and its absence is not an error.
///
/// Reached only from [`pass_the_gates`], after [`check_checksums`]: these bytes
/// are written to the user's stdout, so the alternative to verifying them first
/// is printing whatever happens to be in the file.
fn read_warnings_section(img: &Image<'_>) -> Result<String> {
    let Some(body) = img.section(SectionKind::WARNINGS)? else {
        return Ok(String::new());
    };
    // Not `from_utf8_lossy`: a warning report that is not UTF-8 is a corrupt
    // image, and silently substituting U+FFFD would put the replacement
    // character into a `.warn` comparison and call it a match.
    String::from_utf8(body.to_vec()).map_err(|_| Error::BadUtf8 { what: "WARNINGS" })
}

fn write_options_section(p: &Provenance) -> Vec<u8> {
    let mut w = Writer::new();
    w.u64(p.options_hash);
    w.seq(p.imported_modules.iter(), |w, (name, h)| {
        w.str(name);
        w.u64(*h);
    });
    w.seq(p.unresolved.iter(), |w, n| w.str(n));
    w.opt(p.certificate.as_ref(), |w, rows| {
        w.seq(rows.iter(), |w, row| w.str(row));
    });
    w.into_vec()
}

/// Read and validate the prefix and the header section, relocating nothing.
pub fn read_header(bs: &[u8]) -> Result<Header> {
    let img = Image::parse(bs)?;
    let (shape_hash, _module, _sums) = read_header_section(&img)?;
    Ok(Header {
        format_version: FORMAT_VERSION,
        shape_hash,
        source_hash: img.prefix().source_hash,
        full_hash: img.prefix().full_hash,
    })
}

/// The `HEADER` section: shape hash, module name, then the checksum table.
fn read_header_section(img: &Image<'_>) -> Result<(u64, ModuleName, Vec<(u32, u64)>)> {
    let mut r = Reader::new(img.require(SectionKind::HEADER)?, "HEADER");
    let shape_hash = r.u64()?;
    if shape_hash != SHAPE_HASH {
        return Err(Error::ShapeMismatch {
            found: shape_hash,
            expected: SHAPE_HASH,
        });
    }
    let module = tables::dec_module_name(&mut r)?;
    let sums = r.seq(|r| Ok((r.u32()?, r.u64()?)))?;
    r.finish()?;
    Ok((shape_hash, module, sums))
}

/// Every section body hashes to what the header says it does.
///
/// The directory has no checksum field, so this is where truncation and bit
/// rot become errors rather than garbage.  A section present in the file but
/// absent from the table, or the other way round, is equally an error: a
/// silently ignored section is a silently dropped definition.
fn check_checksums(img: &Image<'_>, sums: &[(u32, u64)]) -> Result<()> {
    for (kind, expected) in sums {
        let body = img
            .section(SectionKind(*kind))?
            .ok_or(Error::BadSectionTable { kind: *kind })?;
        let found = fnv1a(body);
        if found != *expected {
            return Err(Error::Checksum {
                kind: *kind,
                found,
                expected: *expected,
            });
        }
    }
    for e in img.directory() {
        if e.kind != SectionKind::HEADER && !sums.iter().any(|(k, _)| *k == e.kind.0) {
            return Err(Error::BadSectionTable { kind: e.kind.0 });
        }
    }
    Ok(())
}

/// A section body under construction, with its checksum recorded as it is
/// handed over.
#[derive(Default)]
struct Sections {
    b: ImageBuilder,
    sums: Vec<(u32, u64)>,
}

impl Sections {
    fn push(&mut self, kind: SectionKind, body: Vec<u8>) {
        self.sums.push((kind.0, fnv1a(&body)));
        self.b.push(kind, body);
    }

    /// [`Sections::push`] for an optional section, which is absent rather than
    /// empty when it has nothing to say.
    ///
    /// The checksum has to be skipped along with the body: [`check_checksums`]
    /// requires every kind in the table to be present in the file, so a
    /// checksum recorded for a section that was not written is a
    /// `BadSectionTable` on every load.
    fn push_nonempty(&mut self, kind: SectionKind, body: Vec<u8>) {
        if !body.is_empty() {
            self.push(kind, body);
        }
    }

    /// Hand over what an [`ArenaWriter`] produced, recording each section's
    /// checksum.  The writer's own `install` cannot do this because it does
    /// not know about the header.
    fn push_arena(&mut self, w: ArenaWriter) {
        let mut inner = ImageBuilder::new();
        w.install(&mut inner);
        for (kind, body) in inner.into_sections() {
            self.push(kind, body);
        }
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
///
/// `prefix` carries `iSourceHash` and `iFullHash`; this module does not
/// compute them, because the dependency cone is the driver's business
/// (`agda_driver::interaction::serialise::invalidation`).
pub fn encode_module(
    t: &Terms,
    cc: &dyn CcSource,
    module: &ModuleName,
    prefix: &InterfacePrefix,
    provenance: &Provenance,
    defs: &[&Definition],
    builtin_things: &crate::monad::builtin::BuiltinThings,
) -> Result<Vec<u8>> {
    let roots: Vec<Vec<graph::Ref>> = defs
        .iter()
        .map(|d| defs::roots(d, cc))
        .collect::<Result<Vec<_>>>()?;
    // `iBuiltin`, before the graph is laid out, because a binding's term has to
    // be *in* the image for the section to name it by index.  See
    // [`builtins`] for why the section exists and why only the local half of
    // the table is written.
    let builtin_list = builtins::ordered(builtin_things);
    let builtin_roots = builtins::roots(&builtin_list);
    // Blame the field before the graph walk does, for the reason `defs::Watch`
    // exists: the backstop inside `Ownership::visit` can only say "a reachable
    // subterm", and `iBuiltin` is a table the *pragma* filled, so "which
    // definition" is the wrong question and the field name is the whole
    // diagnostic.  `Builtin::Builtin` is a `Persistent<TermId>`, so reaching
    // this is a `Persistent` wrapper that lied; the refusal is what makes that
    // a missing interface rather than a wrong term.
    for r in &builtin_roots {
        if let Err(Error::ScratchHandle { raw, .. }) = r.check_persistent() {
            return Err(Error::ScratchHandle {
                raw,
                what: "iBuiltin",
            });
        }
    }
    let mut g = Graph::build(t, &roots, &builtin_roots)?;

    // The payloads, which may still extend the local tables.
    let mut ccs = defs::CcTable::default();
    let mut payloads: Vec<Vec<u8>> = Vec::new();
    for d in defs {
        let mut w = Writer::new();
        defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
        }
        .definition(&mut w, d)?;
        payloads.push(w.into_vec());
    }

    // The layout property §1.10 phase 2 depends on.  Checked on the way out,
    // not only in the tests: an image that does not have it is not one this
    // format promises, and finding out at *load* time would be too late.
    g.check_layout()?;

    let mut secs = Sections::default();

    // OPTIONS: the fingerprint, the import hashes and the certificate.  First,
    // because it is what a staleness probe reads and what a reader must be
    // able to reject on before it has looked at a single term.
    secs.push(SectionKind::OPTIONS, write_options_section(provenance));

    // WARNINGS: what the writing run printed, verbatim.  See
    // `Provenance::warnings`.  `push_nonempty`, so a module that warned about
    // nothing carries no section -- the overwhelming majority.
    secs.push_nonempty(
        SectionKind::WARNINGS,
        provenance.warnings.as_bytes().to_vec(),
    );

    // COMPILED_CLAUSES, before any table section, because encoding a case tree
    // extends four of them: the constructor keys, the projection names, the
    // literal keys and the bound-variable names.  Writing it after `CONHEADS`
    // would silently drop whatever it added.
    let trees = std::mem::take(&mut ccs.trees);
    let body = {
        let mut e = defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
        };
        trees::enc_cc_section(&mut e, &trees)?
    };
    secs.push(SectionKind::COMPILED_CLAUSES, body);

    // BUILTINS, before `CONHEADS` and therefore before `QNAMES`, because a
    // `PrimFun`'s name and every `BUILTIN REWRITE` relation is a `QName` that
    // need not appear anywhere else in the image.  Writing it after `QNAMES`
    // would silently drop whatever it added, which is the same trap the
    // `COMPILED_CLAUSES` comment above records.
    //
    // No section at all for a module that binds nothing -- the overwhelming
    // majority; the pragma appears in `Agda.Builtin.*` and `Agda.Primitive` and
    // almost nowhere else.  The empty body is *not* written as a zero-length
    // sequence, because `push_nonempty` tests the bytes and a `uvar 0` is one
    // byte, not none.
    if !builtin_list.is_empty() {
        let body = builtins::encode(&mut g, &builtin_list)?;
        secs.push(SectionKind::BUILTINS, body);
    }

    // CONHEADS, first of the *table* sections to be written, because a
    // `ConHead` refers to names by id and so may still extend the name table.
    // Nothing it writes extends any other table, so one pass reaches the fixed
    // point.
    let mut w = Writer::new();
    w.uvar(g.con_heads.items.len() as u64);
    let con_heads = g.con_heads.items.clone();
    for c in &con_heads {
        let ch = t.con_head(*c).clone();
        let qs = &mut g.qnames;
        tables::enc_con_head(&mut w, &ch, |q| qs.intern(q));
    }
    secs.push(SectionKind::ARENA_CON_HEADS, w.into_vec());

    // PATTERN_INFOS, before STRINGS, because a `PatternInfo` is a `PatOrigin`
    // and a list of as-names and every one of those is a symbol.
    let mut w = Writer::new();
    w.uvar(g.pattern_infos.items.len() as u64);
    let pattern_infos = g.pattern_infos.items.clone();
    for p in &pattern_infos {
        let info = t.pattern_info(*p).clone();
        let syms = &mut g.syms;
        tables::enc_pattern_info(&mut w, &info, |s| syms.intern(s));
    }
    secs.push(SectionKind::ARENA_PATTERN_INFOS, w.into_vec());

    // STRINGS: the symbol table, in the container's own offset-array form, so
    // that a lookup is one bounds check and no per-entry length header.
    let mut sb = StringTableBuilder::new();
    for (i, s) in g.syms.items.iter().enumerate() {
        // `Table` is an interner, so this is injective and order-preserving;
        // if it ever stops being, an image index would mean two symbols.
        let ix = sb.intern(s.as_str());
        debug_assert_eq!(ix as usize, i, "the symbol table is not injective");
    }
    secs.push(SectionKind::STRINGS, sb.finish());

    // QNAMES.
    let mut w = Writer::new();
    w.uvar(g.qnames.items.len() as u64);
    for q in &g.qnames.items {
        tables::enc_qname(&mut w, t.qname(*q))?;
    }
    secs.push(SectionKind::ARENA_QNAMES, w.into_vec());

    // METAS.
    let mut w = Writer::new();
    w.seq(g.metas.items.iter(), |w, m| {
        let id = t.meta_id(*m);
        w.uvar(id.id);
        w.uvar(id.module.0);
    });
    secs.push(SectionKind::ARENA_METAS, w.into_vec());

    // ARGINFOS.
    let mut w = Writer::new();
    w.uvar(g.arg_infos.items.len() as u64);
    for i in &g.arg_infos.items {
        tables::enc_arg_info(&mut w, t.arg_info(*i));
    }
    secs.push(SectionKind::ARENA_ARG_INFOS, w.into_vec());

    // LITERALS.
    let mut w = Writer::new();
    w.uvar(g.lits.items.len() as u64);
    for l in &g.lits.items {
        tables::enc_literal(&mut w, t.literal(*l))?;
    }
    secs.push(SectionKind::ARENA_LITERALS, w.into_vec());

    // The four arena arrays, as fixed-size records at their natural
    // alignment.  No varints here: these sections are the bulk of the file
    // and the point of the layout is that relocation reads records.
    let mut arena = ArenaWriter::new();
    for n in &g.nodes {
        arena.push_node_unbounded(RawNode {
            tag: n.tag,
            flags: n.flags,
            len: n.len,
            a: n.a,
            b: n.b,
            c: n.c,
            d: n.d,
        });
    }
    for e in &g.elims {
        arena.push_elim(match *e {
            ImgElim::Apply { info, term } => RawElim {
                tag: RawElim::APPLY,
                a: info,
                b: term,
                c: 0,
            },
            ImgElim::Proj { origin, name } => RawElim {
                tag: RawElim::PROJ,
                a: u32::from(origin),
                b: name,
                c: 0,
            },
            ImgElim::IApply { x, y, r } => RawElim {
                tag: RawElim::IAPPLY,
                a: x,
                b: y,
                c: r,
            },
        });
    }
    for p in &g.plus {
        arena.push_plus(RawPlusLevel {
            n: p.n,
            atom: p.atom,
        });
    }
    for d in &g.doms {
        if d.info & RawDom::IS_FINITE != 0 {
            // `is_finite` rides in the top bit of the `ArgInfo` index, which
            // is only sound while the table is small.  Refuse rather than
            // corrupt the index.
            return Err(Error::TooLarge);
        }
        arena.push_dom(RawDom {
            info: d.info | if d.is_finite { RawDom::IS_FINITE } else { 0 },
            // Named domains are refused at encode time; see `defs::roots`.
            name: image::SENTINEL,
            tactic: d.tactic.unwrap_or(image::SENTINEL),
            sort: d.sort.unwrap_or(image::SENTINEL),
            value: d.value,
        });
    }
    secs.push_arena(arena);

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
    secs.push(SectionKind::ARENA_REGIONS, w.into_vec());

    // The definition index and the payload blobs, which is what the container
    // declared `DEFINITION_INDEX` and `DEFINITION_BLOB` for and never wrote.
    let mut w = Writer::new();
    w.uvar(payloads.len() as u64);
    let mut off = 0u64;
    for p in &payloads {
        w.uvar(off);
        w.uvar(p.len() as u64);
        off += p.len() as u64;
    }
    secs.push(SectionKind::DEFINITION_INDEX, w.into_vec());

    let mut w = Writer::new();
    for p in &payloads {
        w.raw(p);
    }
    secs.push(SectionKind::DEFINITION_BLOB, w.into_vec());

    // HEADER last, because it carries every other section's checksum.
    let mut w = Writer::new();
    w.u64(SHAPE_HASH);
    tables::enc_module_name(&mut w, module)?;
    let sums = std::mem::take(&mut secs.sums);
    w.seq(sums.iter(), |w, (k, s)| {
        w.u32(*k);
        w.u64(*s);
    });
    secs.b.push(SectionKind::HEADER, w.into_vec());

    Ok(secs.b.finish(prefix)?)
}

/// A module image, relocated into a live [`Terms`].
pub struct Decoded {
    pub header: Header,
    pub module: ModuleName,
    /// The option fingerprint and the imported-module hashes, read from a
    /// section whose checksum has been verified.
    pub options_hash: u64,
    pub imported_modules: Vec<(String, Hash)>,
    /// Modules the writing run looked for and did not find; see
    /// [`Provenance::unresolved`].
    pub unresolved: Vec<String>,
    /// What the writer certified, if anything.  `None` is not an error and is
    /// not a licence: it means the module was not certified when this image
    /// was written, and a caller that wants a verdict must re-check.
    pub certificate: Option<CertificateRecord>,
    /// `iWarnings`, rendered: what the writing run printed, or empty.  A warm
    /// load must put these bytes on stdout.  See [`Provenance::warnings`] for
    /// why they are stored rendered rather than structured.
    pub warnings: String,
    /// The definitions, **with image-local `CCId`s**.
    ///
    /// A `Definition`'s `funCompiled`/`primCompiled` is a position in
    /// [`Decoded::compiled_clauses`], not a slot in any live `Signature`'s
    /// `cc` arena.  [`Decoded::install_into`] is what turns one into the
    /// other, and it is the only sound way to get these definitions into a
    /// `TCState`: pushing them straight through `add_definition` would leave
    /// every function pointing at whatever tree already occupied that slot.
    pub defs: Vec<Definition>,
    /// The compiled case trees, in image order.
    pub compiled_clauses: Vec<CompiledClauses>,
    /// `iBuiltin`: the `{-# BUILTIN #-}` and `primitive` bindings the module
    /// made itself, with their terms already relocated into `t`.
    ///
    /// Empty for a module that bound none, which is almost all of them.
    /// [`Decoded::install_into`] merges these into the target's *imported*
    /// half, which is upstream's `Interaction/Imports.hs` behaviour; see
    /// [`builtins`] for why leaving them out is a wrong answer rather than a
    /// conservative one.
    pub builtins: Vec<(agda_syntax::builtin::SomeBuiltin, crate::monad::builtin::Builtin)>,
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
    /// Put a decoded image's definitions into a signature, translating the
    /// image-local `CCId`s as it goes.
    ///
    /// This is the *only* sound way to install them, and the reason is the
    /// note on [`Decoded::defs`]: a definition arrives holding a position in
    /// [`Decoded::compiled_clauses`], and a position is not a slot.  Pushing
    /// the definitions straight through `TCState::add_definition` would leave
    /// every function's `funCompiled` pointing at whatever tree the signature
    /// already had at that index — a *different* case tree, silently, which is
    /// a wrong answer at reduction time and therefore a wrong accept.
    ///
    /// The trees go in first so that every `CCId` handed out is already live.
    /// Returns the number of definitions installed.
    ///
    /// `Result`, and not `usize`, because the alternative to an error is a
    /// guess. `Dec::cc_ref` bounds-checks every index against the tree list, so
    /// an out-of-range one should be unreachable — but "should be" is how a
    /// dropped case tree gets written as a `None`, and that is the failure this
    /// whole function exists to prevent. It refuses instead.
    pub fn install_into(
        self,
        st: &mut crate::monad::state::TCState,
    ) -> Result<usize> {
        use crate::monad::state::CCId;
        let live: Vec<CCId> = self
            .compiled_clauses
            .into_iter()
            .map(|t| st.add_cc(t))
            .collect();
        let remap = |id: &mut Option<CCId>| -> Result<()> {
            if let Some(CCId(i)) = *id {
                *id = Some(live.get(i as usize).copied().ok_or(Error::BadIndex {
                    what: "compiled clauses",
                    i,
                })?);
            }
            Ok(())
        };
        let n = self.defs.len();
        for mut d in self.defs {
            match &mut d.the_def {
                Defn::Function(f) => remap(&mut f.compiled)?,
                Defn::Primitive(p) => remap(&mut p.compiled)?,
                _ => {}
            }
            // **`_sigInstances` is rebuilt here, not read from a section.**
            //
            // `Signature::instances` is a `QNameId -> [DefId]` index keyed by
            // the *class* — the head of the instance's type — and a `DefId` is
            // a position in the signature being installed into, so an image
            // cannot name one.  What an image *can* name is `defInstance`,
            // which is that same class `QName` and already travels in
            // `DEFINITION_BLOB`; the index is a derived view of it.
            //
            // So the section the container reserved (`INSTANCES`) stays
            // unwritten on purpose: a second copy of this fact on disk could
            // disagree with the definitions beside it, and an instance table
            // that disagrees with the signature is exactly the wrong accept
            // this must not have.  `monad::signature::copy_def_` rebuilds it
            // the same way when it copies a definition, and for the same
            // reason.
            //
            // Getting this wrong is not a crash.  A module installed with an
            // empty instance table resolves instance search differently from
            // one that was checked: fewer candidates, so an
            // `InstanceNoCandidate` where `agda` succeeds, or a *unique*
            // candidate where `agda` reports an ambiguity.  Both are silent.
            let class = d.instance;
            let id = st.add_definition(d);
            if let Some(c) = class {
                st.add_instance(c, id);
            }
        }

        // **`iBuiltin` is read from a section, not rebuilt.**
        //
        // The opposite of the `_sigInstances` decision three paragraphs up, and
        // for the opposite reason.  An instance is a *derived index* over
        // `defInstance`, which travels in `DEFINITION_BLOB`, so a second copy
        // could disagree with the definitions beside it.  A builtin binding is
        // derived from nothing in the image: the `{-# BUILTIN #-}` pragma is the
        // only witness, `i0` and `i1` are constructors so no scan of
        // `Defn::Primitive` finds them, and the module's declarations are not
        // here to re-run.  There is nothing to disagree with, and the
        // alternative to reading it is an empty table.
        //
        // The merge is into the *imported* half (`stImportedBuiltins`), which
        // is `Interaction/Imports.hs`'s `Map.unionWith unionBuiltin`: what this
        // image records is local to the module that wrote it and imported from
        // the point of view of whoever is installing it.  `merge_imported`
        // reads `other.local`, so the staging table is built with `set_local`.
        if !self.builtins.is_empty() {
            let mut staged = crate::monad::builtin::BuiltinThings::new();
            staged.set_local(self.builtins.into_iter().collect());
            st.builtins_mut().merge_imported(&staged);
            // The same call `bind_builtin_name` makes, and for the same reason:
            // `set_nat_constructors` and `CubicalNames` are *derived* caches of
            // this table, and a merge that left them stale would register
            // `BUILTIN SUC` while `reduce` went on believing there was none --
            // the failure mode this whole section exists to prevent, moved one
            // step later.
            crate::monad::builtin::refresh_derived_registries(st);
        }
        Ok(n)
    }

    /// The `DefSlot::Undecoded` records §1.10 wants a `Signature` to hold.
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

/// What [`pass_the_gates`] hands back once an image has earned it.
struct Gated {
    header: Header,
    module: ModuleName,
    provenance: Provenance,
}

/// **The one door.**  Run the checks that gate a [`CertificateRecord`], in the
/// order that makes them mean something, and read the provenance record only
/// after they have all passed.
///
/// # Why this is a function and not two copies of five lines
///
/// A `CertificateRecord` is what licenses `Verdict::Checked` without
/// re-checking the module, so the question "what was verified before this
/// certificate was believed?" must have exactly one answer.  There are two
/// decoders — [`decode_module`] materialises, [`decode_module_lazy`] does not —
/// and if each spelled its own prologue then the two could drift, and the
/// cheaper one drifting is how a certificate gets believed on an image the
/// expensive one would have refused.  They share this instead.
///
/// The order is the content:
///
/// 1. `Image::parse` — the 24-byte prefix and the format id, done by the
///    caller because it owns the borrow.
/// 2. [`read_header_section`] — this build's `SHAPE_HASH`, or refuse.
/// 3. [`check_checksums`] — **every section body** hashed against the header's
///    table, in both directions: a section in the file but not the table is as
///    much an error as the reverse.
/// 4. Only now [`read_options_section`], which is where the certificate rows
///    live, and [`read_warnings_section`], whose bytes go straight to the
///    user's stdout -- so they must be checksummed first for a reason one step
///    shorter than the certificate's: an unverified `WARNINGS` section is
///    arbitrary bytes on a terminal.
///
/// Step 4 after step 3 is the whole point. `read_probe` deliberately never
/// gets here: it reads the same fields from *unverified* bytes, which is why
/// nothing believed on its strength may be an accept.
fn pass_the_gates(img: &Image<'_>) -> Result<Gated> {
    let (shape_hash, module, sums) = read_header_section(img)?;
    check_checksums(img, &sums)?;
    let mut provenance = read_options_section(img)?;
    provenance.warnings = read_warnings_section(img)?;
    Ok(Gated {
        header: Header {
            format_version: FORMAT_VERSION,
            shape_hash,
            source_hash: img.prefix().source_hash,
            full_hash: img.prefix().full_hash,
        },
        module,
        provenance,
    })
}

/// An image that has been **verified but not materialised**: §1.10 phase 2.
///
/// # What this is for
///
/// Phase 1 ([`decode_module`]) relocates the whole image into a live [`Terms`]
/// on load.  That is correct, and for a module whose definitions are about to
/// be *used* it is also what you want.  It is entirely wasted, however, on the
/// path that motivated interfaces in the first place: a warm re-check of the
/// module the user named.  There the only question is "did this module already
/// certify?", the answer is the certificate, and the definitions are dropped
/// unread on the next line.  `crates/agda-cli/src/iface.rs` did exactly that —
/// decoded a whole arena and threw it away — which is why a warm load bought
/// time and no memory at all.
///
/// Measured on the generated chain modules, the eager path costs roughly
/// **29 bytes of resident memory per byte of image**, all of it transient and
/// all of it discarded.  This type costs the image's own bytes and a region
/// table.
///
/// # Why this is exactly as sound as the eager path
///
/// The thing a warm load *trusts* is the [`CertificateRecord`], and the gate
/// on minting one is unchanged and unbypassed: the format id and the 24-byte
/// prefix (`Image::parse`), the shape hash ([`read_header_section`]), and
/// **every section body hashed against the header's table**
/// ([`check_checksums`]) — all three run here, in that order, before the
/// options section is read at all.  A certificate this type hands out has
/// passed precisely the checks a certificate from [`decode_module`] passed.
///
/// What is *not* done here is building live arena handles out of the node,
/// elim and dom slabs.  That is not a check being skipped, it is a cost not
/// being paid: the tag validation, the index bounds checks and the
/// `NonZeroU32` guards exist to keep a corrupt image from producing a bogus
/// `&[Node]`, and no `Node` is produced.  [`ArenaImage::validate`] still runs,
/// because it is a single non-allocating pass and catches a truncated or
/// mis-sized slab before any later reader indexes into it.
///
/// **The 21 corruption tests still test [`decode_module`], unchanged.**  They
/// have to: it is still the function that materialises.  `lazy_load_refuses_
/// everything_the_eager_load_refuses` in [`tests`] is what keeps this
/// function from drifting into accepting an image its eager twin rejects on
/// any ground this one also claims to check.
pub struct LazyModule {
    pub header: Header,
    pub module: ModuleName,
    pub options_hash: u64,
    pub imported_modules: Vec<(String, Hash)>,
    pub unresolved: Vec<String>,
    pub certificate: Option<CertificateRecord>,
    /// `iWarnings`, rendered: what the writing run printed, or empty.  A warm
    /// load must put these bytes on stdout.  See [`Provenance::warnings`] for
    /// why they are stored rendered rather than structured.
    pub warnings: String,
    /// How many definitions the image holds.  Known from the region table
    /// without decoding a single one — which is the whole point.
    pub def_count: usize,
    /// The shared region, then one per definition, in image coordinates.
    pub shared: Region,
    pub regions: Vec<Region>,
    /// The image itself, retained so a definition can be relocated later.
    ///
    /// Held rather than borrowed because the caller reads the file into a
    /// `Vec<u8>` and wants to drop its own copy; the bytes are the *small*
    /// side of this trade by a factor of ~29.
    bytes: Vec<u8>,
}

impl LazyModule {
    /// The image's size on disk.
    #[must_use]
    pub fn image_len(&self) -> usize {
        self.bytes.len()
    }

    /// The bytes, for a caller that wants to finish the job eagerly.
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// Materialise the whole image after all, reusing the bytes this already
    /// holds.
    ///
    /// The escape hatch for a caller that started lazily and then found it
    /// needed the definitions — an importing module, once cross-module warm
    /// loading is wired.  It re-runs [`decode_module`] rather than trying to
    /// resume, because resuming would mean a second code path that has to
    /// agree with the first about every check, and that is the shape of bug
    /// this subsystem cannot afford.
    pub fn force(&self, t: &mut Terms) -> Result<Decoded> {
        decode_module(&self.bytes, t)
    }

    /// The [`DefSlot::Undecoded`] records a `Signature` should hold for this
    /// image's definitions.
    ///
    /// [`DefSlot::Undecoded`]: crate::monad::state::DefSlot::Undecoded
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

/// Verify an image without materialising it: §1.10's phase 2.
///
/// Runs every check that gates a [`CertificateRecord`] — format id, shape
/// hash, every section checksum — plus [`ArenaImage::validate`] and a bounds
/// check of the definition index against the blob it indexes into.  Does
/// **not** build arena handles, definitions or case trees.
///
/// See [`LazyModule`] for why that is sound and for what it costs.
pub fn decode_module_lazy(bs: Vec<u8>) -> Result<LazyModule> {
    let img = Image::parse(&bs)?;
    let Gated {
        header,
        module,
        provenance,
    } = pass_the_gates(&img)?;

    // One non-allocating pass over the slabs.  Cheap, and it turns a truncated
    // or mis-sized arena into an error here rather than a `BadIndex` from
    // whichever definition happens to be relocated first, months later.
    let arena = ArenaImage::open(&img)?;
    arena.validate()?;

    let mut r = Reader::new(img.require(SectionKind::ARENA_REGIONS)?, "ARENA_REGIONS");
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
    let (shared, regions) = (*shared, regions.to_vec());

    // The definition index, checked against the blob but not followed.  A
    // region table and an index that disagree about how many definitions there
    // are is a corrupt image, and catching it here costs one comparison.
    let mut r = Reader::new(
        img.require(SectionKind::DEFINITION_INDEX)?,
        "DEFINITION_INDEX",
    );
    let n = r.seq_len()?;
    let blob_len = img.require(SectionKind::DEFINITION_BLOB)?.len();
    for _ in 0..n {
        let off = r.uvar_usize()?;
        let len = r.uvar_usize()?;
        let end = off.checked_add(len).ok_or(Error::TooLarge)?;
        if end > blob_len {
            return Err(Error::Truncated {
                what: "DEFINITION_BLOB payload",
                need: end,
                have: blob_len,
            });
        }
    }
    r.finish()?;
    if n != regions.len() {
        return Err(Error::BadSectionTable {
            kind: SectionKind::DEFINITION_INDEX.0,
        });
    }

    Ok(LazyModule {
        header,
        module,
        options_hash: provenance.options_hash,
        imported_modules: provenance.imported_modules,
        unresolved: provenance.unresolved,
        certificate: provenance.certificate.map(|rows| CertificateRecord { rows }),
        warnings: provenance.warnings,
        def_count: n,
        shared,
        regions,
        bytes: bs,
    })
}

/// Read an image and relocate all of it into `t`.
///
/// This is §1.10's phase 1 — "may relocate the whole image on load — simple,
/// correct, still no per-object allocation and no GC".  [`decode_module_lazy`]
/// is phase 2: same verification, nothing materialised.
pub fn decode_module(bs: &[u8], t: &mut Terms) -> Result<Decoded> {
    let img = Image::parse(bs)?;
    // The same door [`decode_module_lazy`] goes through, and for the same
    // reason: the certificate is read only after every section body has been
    // hashed against the header's table.
    let Gated {
        header,
        module,
        provenance,
    } = pass_the_gates(&img)?;

    let sec = |k: SectionKind| -> Result<Reader<'_>> {
        Ok(Reader::new(img.require(k)?, k.name()))
    };

    // -- the tables, in dependency order ----------------------------------
    let st = StringTable::parse(img.require(SectionKind::STRINGS)?)?;
    let mut syms: Vec<Symbol> = Vec::new();
    syms.try_reserve(st.len() as usize)
        .map_err(|_| Error::OutOfMemory)?;
    for i in 0..st.len() {
        syms.push(agda_utils::interner::intern(st.get(i)?));
    }

    let mut r = sec(SectionKind::ARENA_QNAMES)?;
    let n = r.seq_len()?;
    let mut qnames: Vec<QNameId> = Vec::new();
    qnames.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let q = tables::dec_qname(&mut r)?;
        qnames.push(t.intern_qname(q));
    }
    r.finish()?;

    let mut r = sec(SectionKind::ARENA_METAS)?;
    let metas: Vec<MetaId> = r.seq(|r| {
        let id = r.uvar()?;
        let m = r.uvar()?;
        Ok(MetaId {
            id,
            module: agda_syntax::top_level_module_name::boot::ModuleNameHash(m),
        })
    })?;
    r.finish()?;

    let mut r = sec(SectionKind::ARENA_ARG_INFOS)?;
    let n = r.seq_len()?;
    let mut arg_infos: Vec<ArgInfoId> = Vec::new();
    arg_infos.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let ai = tables::dec_arg_info(&mut r)?;
        arg_infos.push(t.intern_arg_info(ai));
    }
    r.finish()?;

    let mut r = sec(SectionKind::ARENA_LITERALS)?;
    let n = r.seq_len()?;
    let mut lits: Vec<LitId> = Vec::new();
    lits.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let l = tables::dec_literal(&mut r)?;
        lits.push(t.intern_literal(l));
    }
    r.finish()?;

    let mut r = sec(SectionKind::ARENA_CON_HEADS)?;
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

    // `PatternInfo` is re-interned through `Terms::intern_pattern_info`, which
    // is what makes a pattern decoded into the arena it came from carry the
    // *same* `PatternInfoId`s rather than merely equal ones.
    let mut r = sec(SectionKind::ARENA_PATTERN_INFOS)?;
    let n = r.seq_len()?;
    let mut pattern_infos: Vec<crate::syntax_internal::PatternInfoId> = Vec::new();
    pattern_infos.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let p = tables::dec_pattern_info(&mut r, |i| {
            syms.get(i as usize)
                .copied()
                .ok_or(Error::BadIndex { what: "symbol", i })
        })?;
        pattern_infos.push(t.intern_pattern_info(p));
    }
    r.finish()?;

    // -- the slabs, read as records rather than decoded -------------------
    let arena = ArenaImage::open(&img)?;
    arena.validate()?;

    let mut img_elims: Vec<ImgElim> = Vec::new();
    img_elims
        .try_reserve(arena.elims.len())
        .map_err(|_| Error::OutOfMemory)?;
    for i in 0..arena.elims.len() as u32 {
        let e = arena.elim(i)?;
        img_elims.push(match e.tag {
            RawElim::APPLY => ImgElim::Apply {
                info: e.a,
                term: e.b,
            },
            RawElim::PROJ => ImgElim::Proj {
                origin: u8::try_from(e.a).map_err(|_| Error::BadTag {
                    what: "ProjOrigin",
                    tag: e.a,
                })?,
                name: e.b,
            },
            RawElim::IAPPLY => ImgElim::IApply {
                x: e.a,
                y: e.b,
                r: e.c,
            },
            tg => return Err(Error::BadTag { what: "Elim", tag: tg }),
        });
    }

    let mut img_plus: Vec<ImgPlus> = Vec::new();
    img_plus
        .try_reserve(arena.plus.len())
        .map_err(|_| Error::OutOfMemory)?;
    for i in 0..arena.plus.len() as u32 {
        let p = arena.plus(i)?;
        img_plus.push(ImgPlus {
            n: p.n,
            atom: p.atom,
        });
    }

    let mut img_doms: Vec<ImgDom> = Vec::new();
    img_doms
        .try_reserve(arena.doms.len())
        .map_err(|_| Error::OutOfMemory)?;
    for i in 0..arena.doms.len() as u32 {
        let d = arena.dom(i)?;
        if d.name != image::SENTINEL {
            // The encoder refuses named domains, so a name here is either a
            // file from a future format or a corrupt one.  Either way it must
            // not be dropped: a `Dom` that loses its name prints differently
            // and resolves named arguments differently.
            return Err(Error::Unsupported {
                what: "a named domain",
            });
        }
        img_doms.push(ImgDom {
            info: d.arg_info(),
            is_finite: d.is_finite(),
            tactic: (d.tactic != image::SENTINEL).then_some(d.tactic),
            sort: (d.sort != image::SENTINEL).then_some(d.sort),
            value: d.value,
        });
    }

    let mut img_nodes: Vec<ImgNode> = Vec::new();
    img_nodes
        .try_reserve(arena.nodes.len())
        .map_err(|_| Error::OutOfMemory)?;
    for i in 0..arena.nodes.len() as u32 {
        let n = arena.node(i)?;
        img_nodes.push(ImgNode {
            tag: n.tag,
            flags: n.flags,
            len: n.len,
            a: n.a,
            b: n.b,
            c: n.c,
            d: n.d,
        });
    }

    let mut r = sec(SectionKind::ARENA_REGIONS)?;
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
    let mut r = sec(SectionKind::DEFINITION_INDEX)?;
    let n = r.seq_len()?;
    let mut index: Vec<(usize, usize)> = Vec::new();
    index.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        index.push((r.uvar_usize()?, r.uvar_usize()?));
    }
    r.finish()?;
    let blob = img.require(SectionKind::DEFINITION_BLOB)?;

    // The case trees, before the definitions, because a definition's payload
    // refers to one by position and the position has to be bounds-checkable
    // when it is read.
    // `iBuiltin`.  After relocation, because a binding names a node by image
    // index and the live handle is what goes into the table.  Absent is
    // "this module bound none": the section is only written when it is
    // non-empty, and an image from before the section existed cannot reach here
    // at all -- `SHAPE_HASH` changed in the same commit.
    let builtin_list = match img.section(SectionKind::BUILTINS)? {
        None => Vec::new(),
        Some(body) => builtins::decode(
            body,
            |i| {
                nodes
                    .get(i as usize)
                    .copied()
                    .ok_or(Error::BadIndex { what: "builtin term", i })?
                    .term()
            },
            |i| {
                qnames
                    .get(i as usize)
                    .copied()
                    .ok_or(Error::BadIndex { what: "qname", i })
            },
        )?,
    };

    let cc_body = img.require(SectionKind::COMPILED_CLAUSES)?;
    let n_ccs = {
        let mut r = Reader::new(cc_body, "COMPILED_CLAUSES");
        r.seq_len()?
    };
    let dec = defs::Dec {
        nodes: &nodes,
        doms: &doms,
        qnames: &qnames,
        con_heads: &con_heads,
        syms: &syms,
        lits: &lits,
        pattern_infos: &pattern_infos,
        n_ccs,
    };
    let compiled_clauses = trees::dec_cc_section(&dec, cc_body)?;
    let mut out = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for (off, len) in index {
        let end = off.checked_add(len).ok_or(Error::TooLarge)?;
        if end > blob.len() {
            return Err(Error::Truncated {
                what: "DEFINITION_BLOB payload",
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
        options_hash: provenance.options_hash,
        imported_modules: provenance.imported_modules,
        unresolved: provenance.unresolved,
        certificate: provenance.certificate.map(|rows| CertificateRecord { rows }),
        warnings: provenance.warnings,
        defs: out,
        compiled_clauses,
        builtins: builtin_list,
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
    fn run(&self, t: &mut Terms) -> Result<(Vec<Live>, Vec<Option<DomId>>)> {
        let mut live: Vec<Live> = Vec::new();
        live.try_reserve(self.img_nodes.len())
            .map_err(|_| Error::OutOfMemory)?;
        let mut doms: Vec<Option<DomId>> = vec![None; self.img_doms.len()];

        for (i, n) in self.img_nodes.iter().enumerate() {
            let i = i as u32;
            if i == image::SENTINEL {
                // Index 0 is the reserved sentinel and is never a term.  It is
                // not relocated — a fabricated `Var 0 []` here would be a real
                // node in the target arena that no source term asked for — and
                // dereferencing it is `NullHandle`.
                live.push(Live::Null);
                continue;
            }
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
        for i in 1..self.img_doms.len() {
            let i = u32::try_from(i).map_err(|_| Error::TooLarge)?;
            self.dom(t, &mut doms, &live, ceiling, i)?;
        }
        // Domain 0 is the reserved sentinel: nothing references it, so nothing
        // built it, and it stays `None`.  Every *other* missing domain is an
        // encoder bug and is `Unplaced` rather than a fabricated domain.
        for (i, d) in doms.iter().enumerate() {
            if i != image::SENTINEL as usize && d.is_none() {
                return Err(Error::Unplaced);
            }
        }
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
    if j == image::SENTINEL {
        return Err(Error::NullHandle);
    }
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

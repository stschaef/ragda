//! `Agda.TypeChecking.Serialise`: interface images.
//!
//! It is built early because *the interface format constrains the arena
//! layout*, and because the warm re-check benchmark, which separates
//! interface-loading RSS from checking RSS ("the single biggest lever for
//! interactive use"), cannot be run until an image exists at all.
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
//! "a `Definition` occupies a contiguous node range" has to become in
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
//!   because the persistent tier is hash-consed all the way down;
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
pub mod instantiate;
pub mod instances;
pub mod rewrite_rules;
pub mod prefix;
pub mod scope;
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
pub const FORMAT_VERSION: u32 = 55;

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
    "ranges=dropped;binding-site=dropped;",
    // Added in FORMAT_VERSION 14 (provisional; the coordinator assigns the
    // final number): `Fixity_::notation`, encoded after the fixity of every
    // serialised `A.Name` (`instance EmbPrj Fixity'`,
    // `Instances/Common.hs:212`).  It replaces `notation=refused`.  An older
    // image has no notation bytes, and read with this layout would mis-frame
    // every field after the first name's fixity.
    "fixity=notation;",
    // Added in FORMAT_VERSION 7: `DatatypeData::positivity_checked` and its
    // `RecordData` twin.  Naming it here means an older image fails the shape
    // check rather than being read with the byte absent -- which would default
    // the field and so could turn a cancelled positivity check into a
    // certificate claiming the check ran.
    "data-record=positivity_checked;",
    // Added in FORMAT_VERSION 8: `ConstructorData::inline` (`conInline`).
    "constructor=inline;",
    "definition=instance_overlap;",
    "datatype=transp_ix;",
    // FORMAT_VERSION 12: no layout change, but content written by older
    // builds is wrong in two soundness-relevant ways -- a BUILTIN sort's
    // name typed as `sort s` (so `IUniv : IUniv`) instead of `sort (univSort
    // s)`, and module-copy names in oldest-first order (so a copied data
    // type's `dataCons` named the wrong copy).  Bumped so such images are
    // rebuilt rather than replayed.
    "content=sort-name-univsort+copy-newest-first;",
    // FORMAT_VERSION 13: clause telescopes keep delta's names and absurd
    // variables carry PatOAbsurd, so reflection quotes them as upstream does.
    "content=clause-tel-names+absurd-origin;",
    // FORMAT_VERSION 17: `Projection::like_orig`, the `projOrig` of a
    // projection-like function (`TypeChecking/ProjectionLike.hs`), encoded
    // after `projIndex`.
    // FunctionFlags gains NEVER_PROJECTION (bit 128) in the same u16.
    "projection=like_orig+never-projection;",
    // FORMAT_VERSION 18: no layout
    // change, but makeProjection now runs by default, so an image written by
    // a 17 build (where it was off) holds no projection-like definitions.
    // Reading one is safe (every consumer handles both), but its importers
    // would not see upstream's projection-likeness; bumped so it is rebuilt.
    "content=projection-like-on;",
    // FORMAT_VERSION 24: no layout change, but `mutual_checks` now runs
    // `instantiateDefinitionType` (Rules/Decl.hs:281,381), whose
    // `instantiateFull` ends in `etaOnce`: stored definition types are
    // eta-short.  An image written by a 23 build holds eta-long types, which
    // reflection's `getType` would observe (Succeed/Issue1269), so a warm run
    // would differ from a cold one; bumped so such images are rebuilt.
    "content=def-types-eta-short;",
    // FORMAT_VERSION 25 (provisional; the coordinator assigns the final
    // number): no layout change, but the driver now runs
    // `importPrimitiveModules` (`Interaction/Imports.hs:729`), so the
    // interval builtins are bound while every module is checked and every
    // `--cubical-compatible` data type's image carries `defineCompData`'s
    // `hcomp-D` and projections.  An image written by a 24 build lacks them
    // when its module was checked before `Agda.Primitive.Cubical`, and a
    // warm run would then leave `hcomp` at its type stuck where a cold one
    // computes; bumped so such images are rebuilt.
    "content=prim-modules-preloaded;",
    // FORMAT_VERSION 26: no layout change, but stored content changed
    // (33066139): recordExpressionsToCopatterns in compiled clauses and the
    // `copattern_lhs` flag, transferOrigins' Inserted clause-argument
    // origins, named record-constructor binders (`telePi_`), DontCare in
    // Prop-typed bodies (`irrelevantIfProp`), levelMax-canonical levels.
    "content=copattern-translation+prop-dontcare+named-con-binders;",
    // FORMAT_VERSION 28: no layout change, but an importer's stored scope is
    // now `restrictPrivate`d (`iScope = publicModules`, Imports.hs:1620): the
    // SCOPE section no longer carries the cone's privately opened names.  An
    // older image still carries them (verdicts unaffected, memory not).
    "content=restrict-private-scopes;",
    // FORMAT_VERSION 29: no layout change, but NameIds now follow upstream's
    // supply (nextFresh' steps by 2, TC names odd; Monad/Base.hs:1256) and the
    // module hash is Murmur64 of the dotted name (Utils/Hash.hs:46), so every
    // stored NameId differs from a 28 image.
    "content=upstream-nameids;",
    // FORMAT_VERSION 30: no layout change, but cubical-compatible indexed data
    // now carry the generated trX-con clauses (createMissingIndexedClauses,
    // Coverage/Cubical.hs:50); an older image lacks them, so a warm import
    // would stay stuck where a cold check reduces.
    "content=trx-con-clauses;",
    // FORMAT_VERSION 31: no layout change, but a record's default constructor
    // is now named `R.constructor` (ConcreteToAbstract.hs:2527), not `R`, so
    // stored constructor QNames differ from a 30 image.
    "content=record-constructor-names;",
    // FORMAT_VERSION 32 (provisional; the coordinator assigns the final
    // number): no layout change, but functions on cubical-compatible indexed
    // families now carry the trX-trX and trX-hcomp clauses
    // (Coverage/Cubical.hs:107, :363), and functions on indexed HITs are
    // checked at all; an older image lacks the clauses.
    "content=trx-trx-hcomp-clauses;",
    // FORMAT_VERSION 33: no layout change, but copies made by copyDef's isVar0
    // arm keep a projection-like original's projection-likeness, and candidate
    // domains read through reduceDefCopies (#8686), so stored projection-like
    // info of copies differs from a 32 image.
    "content=projlike-copies-8686;",
    // FORMAT_VERSION 34: no layout change, but stored clause bodies are
    // eta-contracted by instantiateFull's etaOnce (Rules/Def.hs:355), which
    // reflection can observe; an older image holds the uncontracted bodies.
    "content=clause-eta-once;",
    // FORMAT_VERSION 27 (provisional; the coordinator assigns the final
    // number): named domains.  `ImgDom::name` indexes the new
    // `ARENA_NAMED_NAMES` section (origin + text); an older image has no such
    // section and is refused rather than read with every name dropped.
    // `RawDom::name` is that index plus one (0 is SENTINEL); d34e533c wrote
    // it 0-based and read the first name back as unnamed.
    "dom=named-name+1;",
    // FORMAT_VERSION 20 (provisional; the coordinator assigns the final
    // number): `funInv` / `primInv` (`instance EmbPrj FunctionInverse'`),
    // after `funOpaque` and before `primCompiled`.  Dropped before, which made
    // every imported definition `NotInjective` and a module's verdict depend
    // on whether its imports came from interfaces.
    "function=inv;primitive=inv;",
    // FORMAT_VERSION 22: the audit's opt-out footprints, so an importer's
    // audit reports
    // what the defining module's certificate said.  `DatatypeData::
    // universe_check_off` after `dataTranspIx`; `RecordData::
    // universe_check_off` then `termination_off` after `recComp`.  An older
    // image read with the byte absent would report a NO_UNIVERSE_CHECK type's
    // universe row as Ran.
    "data-record=universe_check_off;record=termination_off;",
    // FORMAT_VERSION 23: `iPatternSyns`, the module's own pattern synonyms, at
    // the end
    // of the `SCOPE` section (`scope::ScopePayload::pattern_syns`).  An older
    // image has no such list, and a module defining one wrote no image.
    "scope=pattern_syns;",
    // FORMAT_VERSION 38 (provisional; the coordinator assigns the final
    // number): the `DISPLAY_FORMS` section, the display forms of a module's
    // `DISPLAY` pragmas (`iDisplayForms` and `defDisplay`).  An older image
    // has none, and its importers would print without them.
    "section=display_forms;",
    // FORMAT_VERSION 55: `DISPLAY_FORMS` also carries the forms of the
    // module's module applications (`addDisplayForms`), each with a kind
    // byte before its head.  An older image has neither, and its importers
    // would print a name raw where upstream applies a copy's display form.
    "display_forms=kind+module-applications;",
    // FORMAT_VERSION 43 (assigned at merge; 41 on its branch; no other
    // number): the `DISPLAY_ORIGINS` section, the modules this module's
    // parameterless module applications copied from.  An older image has
    // none, and an importer would print a name of such a module raw where
    // upstream applies the copy's display form.
    "section=display_origins;",
    // FORMAT_VERSION 54: the `WARNING_REPORT` section (a module's own
    // warning report, read back by an importer, and every warning of the
    // load for the answer to the file on the command line) and the
    // `HIGHLIGHTING` section (`iHighlighting`, replayed by an interaction
    // load).  An older image has neither, and its importers would print no
    // warning of it.
    "section=warning_report+highlighting;",
    // FORMAT_VERSION 36 (provisional; the coordinator assigns the final
    // number): `Definition::instance_key`, an instance's path in upstream's
    // instance discrimination tree (`insertDT`, InstanceArguments.hs:1180),
    // after `instance_overlap`.  An older image has no such bytes.
    "definition=instance_key;",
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
    // Added in FORMAT_VERSION 15 (provisional; the coordinator assigns the
    // final number).  What an *importing* run needs that a warm run of the
    // module itself did not: `Provenance::top_level` and `Provenance::deps`
    // at the end of `OPTIONS`, the `SCOPE` section (`iScope`,
    // `iInsideScope`'s import surface; see [`scope`]) and the `SIG_SECTIONS`
    // section (`sigSections`).  An older image has none of the three, and
    // reading its `OPTIONS` with this layout would run off the end.
    "provenance=top_level+deps;scope=import-surface;sig-sections=tele;",
    // Added in FORMAT_VERSION 16: the `REWRITE_RULES` section
    // (`sigRewriteRules`, see
    // [`rewrite_rules`]).  An older image has no such section, which would
    // read as "this module added no rule": a module whose rules silently
    // vanished on import, so named here to make it fail the shape check.
    // FORMAT_VERSION 19 (provisional): NLPat gains PPi and PSort (codes 5,
    // 6) with NLPType/NLPSort.
    "rewrite-rules=name+head+tel+ty+rhs+top+nlpat7+nlpsort6;",
    // Provisional (the coordinator assigns the number): a rule's and a
    // `PDef`/`PBoundVar`'s eliminations are `PElims`, a `Proj` among them
    // (`0 origin qname`, an `Apply` its arginfo index + 1).
    "rewrite-rules=pelims;",
    // FORMAT_VERSION 21 (provisional; the coordinator assigns the final
    // number): the `OPAQUE` section (`iOpaqueBlocks` / `iOpaqueNames` and
    // the image's `OpaqueId` table), and `defOpaque`'s `OpaqueDef` written
    // as a position in that table rather than as the writing run's block
    // index, which named an arbitrary block of the importing run.
    "opaque=ids+blocks+names;defopaque=image-position;",
    // FORMAT_VERSION 35 (provisional; the coordinator assigns the final
    // number): no layout change, but an image is now a function of the module
    // and the images it was checked against, whichever run writes it:
    // type-checker `NameId`s count from zero per module
    // (`TCState::enter_tc_name_space`), `defMutual` is image-relative
    // (`defs::OpaqueEnc::mutual`), and the `SCOPE` section's module table and
    // name parts are in value order.  An image written by a 34 build names
    // its module's generated names by that run's counter, which a module
    // checked now could mint again; bumped so such images are rebuilt.
    "content=per-module-name-ids+image-relative-mutual+canonical-scope;",
    // FORMAT_VERSION 37 (provisional; the coordinator assigns the final
    // number): each `ARENA_QNAMES` entry is followed by a bool, "some
    // occurrence of this name was respelled" (`QNames::respelled`).  The
    // stored `nameConcrete` is the definition's again; a 36 image could hold
    // a respelled occurrence's instead.
    // The bool is "this module's own check respelled an occurrence"
    // (`QNames::respelled_by_module`); it first meant "any module of the
    // writing run did", and an image of that kind must not be read.
    "qname=name+respelled-by-module;",
    // FORMAT_VERSION 40 (provisional; the coordinator assigns the final
    // number): no layout change, but every data constructor's `ConHead` now
    // carries `conFields`, its `conProj` is set, and the data projections
    // `c-i` are projection-like definitions of the image
    // (`rules::data_comp::define_projections`, `Rules/Data.hs:303-318`).  A 39
    // image has none, so a clause applied to an imported constructor pattern
    // would be refused warm and quoted cold; under `--cubical-compatible` its
    // `hcomp-D` applies the old `c-i` to the parameters as well.
    "content=data-projections;",
    // FORMAT_VERSION 41 (provisional; the coordinator assigns the final
    // number): the `PARTIAL_DEFS` section, `iPartialDefs`.  A 40 image of a
    // module with a `{-# NON_COVERING #-}` function has none, and an importer
    // that loaded it would take the partial case tree for a covering one.
    "partial-defs=names;",
    // FORMAT_VERSION 42: no layout change, but `Definition::instance_key` is
    // computed differently: a level (a `Level` term, or a `Def` headed by a
    // level builtin) is a flexible key, as upstream's reduced Level term.  A
    // 41 image carries rigid `_⊔_` keys and would reproduce the old lookup.
    "content=instance-key-level-flex;",
    // FORMAT_VERSION 44: no layout change, but telescope binder types are
    // checked under workOnTypes (checkDomain LamNotPi), so a module, data or
    // record telescope keeps a module-application copy an older image has
    // unfolded.
    "content=telescope-types-work-on-types;",
    // FORMAT_VERSION 45: no layout change, but module-application copies now
    // store the original's defArgOccurrences and defPolarity (an older image
    // has them empty, which reads as all-Mixed).
    "content=copy-occurrences;",
    // FORMAT_VERSION 47 (assigned at merge; 45 on its branch): the `ARENA_QNAMES` bool is now "an occurrence written here
    // carried a spelling other than the entry's" (`graph::SpelledTable`),
    // and each `LitQName` in `ARENA_LITERALS` is followed by the same bool.
    "qname=name+spelled-occurrence;lit-qname=literal+spelled-occurrence;",
    // FORMAT_VERSION 49 (assigned at merge): no layout change, but stored content changed: bound
    // names carry `instanceMetadata` (an older image has them all not-instance, which would
    // change the UnusedImports warnings).
    "content=instance-metadata;",
    // FORMAT_VERSION 48 (provisional; the coordinator assigns the final
    // number): a rewrite rule's elimination patterns gain `IApply x y r`
    // (tag 1, three patterns); an `Apply`'s arginfo index is now offset by 2.
    "rewrite-pelim=iapply;",
    // FORMAT_VERSION 50 (assigned by the coordinator): scope merges keep the
    // left map's key (`PMap::union_with_left`, `Data.Map.unionWith`), and a
    // level's summands are ordered by name and structure; same layout,
    // different content (which concrete-name key range survives a merge).
    "content=scope-union-left;",
    // FORMAT_VERSION 51 (assigned by the coordinator): one spelling per name,
    // the first occurrence's in the writer's walk (upstream's `icodeMemo
    // qnameD`), read back for every occurrence; the "spelled otherwise" bool
    // after each `ARENA_QNAMES` entry and each `LitQName` is gone.
    "qname=name-first-spelling;lit-qname=literal-first-spelling;",
    // FORMAT_VERSION 52 (provisional; the coordinator assigns the final
    // number): same layout, but a level's summands order `ArgInfo`s by value
    // (`syntax_internal::ord::arg_info_order`), and a module of a one-process
    // build is written after its imports were installed from their images,
    // as a `-j` worker's are, so a `-j1` build's images equal a `-j4` build's.
    "content=level-order-stable;",
    // FORMAT_VERSION 53 (assigned by the coordinator): no layout change, but
    // an instance's discrimination-tree path keys a `Pi` or `Lam` whose
    // variable does not occur as upstream's `isNoAbs` does (a non-dependent
    // codomain, `ConstK`); an older image holds `FlexK` there.
    "content=instance-key-noabs;",
);

/// The `OPAQUE` section, decoded: see `defs::Enc::opaque_section`.
#[derive(Clone, Debug, Default)]
pub struct OpaqueImage {
    /// Image position to `OpaqueId`.
    pub ids: Vec<agda_syntax::common::OpaqueId>,
    /// `iOpaqueBlocks`: (image position, saturated unfolding set).
    pub blocks: Vec<(u32, Vec<QNameId>)>,
    /// `iOpaqueNames`: (name, image position).
    pub names: Vec<(QNameId, u32)>,
}

impl OpaqueImage {
    fn decode(body: &[u8], qnames: &[QNameId]) -> Result<OpaqueImage> {
        let mut r = Reader::new(body, "OPAQUE");
        let q = |i: u32| -> Result<QNameId> {
            qnames
                .get(i as usize)
                .copied()
                .ok_or(Error::BadIndex { what: "opaque qname", i })
        };
        let mut out = OpaqueImage::default();
        let n = r.seq_len()?;
        for _ in 0..n {
            let k = r.uvar32()?;
            let m = r.seq_len()?;
            let mut qs = Vec::new();
            qs.try_reserve(m).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..m {
                qs.push(q(r.uvar32()?)?);
            }
            out.blocks.push((k, qs));
        }
        let n = r.seq_len()?;
        for _ in 0..n {
            let name = q(r.uvar32()?)?;
            out.names.push((name, r.uvar32()?));
        }
        let n = r.seq_len()?;
        for _ in 0..n {
            let c = r.u64()?;
            let h = r.u64()?;
            out.ids.push(agda_syntax::common::OpaqueId(
                c,
                agda_syntax::top_level_module_name::ModuleNameHash(h),
            ));
        }
        r.finish()?;
        let len = out.ids.len() as u32;
        for &(k, _) in &out.blocks {
            if k >= len {
                return Err(Error::BadIndex { what: "opaque block", i: k });
            }
        }
        for &(_, k) in &out.names {
            if k >= len {
                return Err(Error::BadIndex { what: "opaque name's block", i: k });
            }
        }
        Ok(out)
    }

    /// `mergeInterface`'s `stOpaqueBlocks %= Map.union oblock` and
    /// `stOpaqueIds %= Map.union oid` (`Interaction/Imports.hs:405-406`):
    /// install this image's blocks and names into `st`, and return, per image
    /// position, the run-local block index.
    ///
    /// `Map.union` is left-biased: a block or name `st` already has (the
    /// module was checked from source earlier in this run, or another image
    /// brought it) is kept.  A position that is neither known to `st` nor one
    /// of this image's own blocks names a block of a module that was never
    /// installed, which a well-formed cone cannot produce (every import is
    /// installed before its importer): refused, not guessed, since an
    /// `OpaqueDef` pointing at the wrong block unfolds the wrong names.
    fn install(&self, st: &mut crate::monad::state::TCState) -> Result<Vec<u32>> {
        let mut map: Vec<u32> = Vec::with_capacity(self.ids.len());
        for (k, id) in self.ids.iter().enumerate() {
            if let Some(&i) = st.opaque_blocks.index.get(id) {
                map.push(i);
                continue;
            }
            let Some((_, qs)) = self.blocks.iter().find(|(b, _)| *b as usize == k) else {
                return Err(Error::Unsupported {
                    what: "an opaque definition whose block is in no installed module",
                });
            };
            let set: rustc_hash::FxHashSet<QNameId> = qs.iter().copied().collect();
            map.push(st.opaque_blocks.push_block(*id, set));
        }
        for &(q, k) in &self.names {
            st.opaque_blocks.names.entry(q).or_insert(map[k as usize]);
        }
        Ok(map)
    }
}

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
    /// `Vec::try_reserve` failed.
    OutOfMemory,
    /// A non-empty list was encoded empty.
    Empty { what: &'static str },
    /// A scratch-tier handle reached the serialiser.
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
    /// Lazy per-definition loading would not work on this layout: a definition's private
    /// range references a node ahead of it.
    LayoutForward { at: u32, to: u32 },
    /// Lazy per-definition loading would not work on this layout: a definition's private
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
/// This is the cheap half of the warm re-check: deciding whether a cached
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
    /// Whether [`Provenance::warnings`] is the report this module prints when
    /// it is the file on the command line.
    ///
    /// `false` for an image written while the module was being checked as an
    /// *import* (`createInterface` for a non-main module): its `warnings` is
    /// empty, the module's own report being in [`Provenance::report`], and
    /// an empty `warnings` would be a lie to a later warm run of the module
    /// itself.  Such an image is only ever read as an import; the warm path
    /// for the file on the command line refuses it.
    pub top_level: bool,
    /// `iImportedModules` in upstream's sense, the **direct** imports, each
    /// with the identity ([`image_id`]) of the very image of it that this
    /// module was checked against; `None` when this image may not be used as
    /// an import at all.
    ///
    /// # Why an image identity and not upstream's `iFullHash`
    ///
    /// Upstream records each import's full hash, which is a function of
    /// *source* text, and relies on a re-check of an unchanged import minting
    /// the same names.  This build checks the cone in one `TCState` and
    /// installs an imported module's definitions by `QName`, so the question
    /// that has to be answered is stronger: are the names, definitions and
    /// scope this image refers to *exactly* the ones the importer will have?
    /// The identity of the import's image answers it by construction: an
    /// importing run may use this image only if every direct import was
    /// itself installed from the image recorded here, and those images pin
    /// their own imports the same way.  Anything else re-checks.
    ///
    /// `None` covers every reason the module is usable only as a warm answer
    /// for itself: an import that had no image, a scope this build could not
    /// encode, a metavariable left in a definition.
    pub deps: Option<Vec<(String, u64)>>,
    /// The `SCOPE` section's body, already encoded ([`scope`]); empty when the
    /// image is not importable.
    pub scope: Vec<u8>,
    /// The `WARNING_REPORT` section's body (`iWarnings`, structured by the
    /// writer, which alone reads it back); empty when there is nothing to
    /// report, and then no section is written.
    pub report: Vec<u8>,
    /// The `HIGHLIGHTING` section's body (`iHighlighting`, encoded by the
    /// writer); empty when the writing run computed none.
    pub highlighting: Vec<u8>,
}

/// The identity of an image: a hash of its 24-byte prefix and its `HEADER`
/// section, which holds the shape hash, the module name and the checksum of
/// every other section.
///
/// So two images with the same identity agree on every section body, up to a
/// 64-bit collision in the section checksums.  It is what
/// [`Provenance::deps`] records and what an importing run compares.
///
/// # Errors
///
/// Whatever [`Image::parse`] refuses.
pub fn image_id(bs: &[u8]) -> Result<u64> {
    let img = Image::parse(bs)?;
    let header = img.require(SectionKind::HEADER)?;
    let p = img.prefix();
    let mut h = fnv1a(header);
    h = agda_utils::hash::combine_word(h, p.source_hash);
    h = agda_utils::hash::combine_word(h, p.full_hash);
    Ok(h)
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
    /// [`Provenance::top_level`], unverified.
    pub top_level: bool,
    /// [`Provenance::deps`], unverified: fit for deciding "stale", never for
    /// deciding "fresh".
    pub deps: Option<Vec<(String, u64)>>,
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
        top_level: p.top_level,
        deps: p.deps,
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
    let top_level = r.bool()?;
    let deps = r.opt(|r| {
        r.seq(|r| {
            let name = r.str()?.to_owned();
            Ok((name, r.u64()?))
        })
    })?;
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
        top_level,
        deps,
        // Its own section, read by `LazyModule::scope` after the gates.
        scope: Vec::new(),
        // Their own sections, read by `LazyModule::report_section` and
        // `LazyModule::highlighting_section` after the gates.
        report: Vec::new(),
        highlighting: Vec::new(),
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
    w.bool(p.top_level);
    w.opt(p.deps.as_ref(), |w, ds| {
        w.seq(ds.iter(), |w, (name, h)| {
            w.str(name);
            w.u64(*h);
        });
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
    encode_module_with(
        t,
        cc,
        module,
        prefix,
        provenance,
        defs,
        &ImportSurface {
            builtins: &builtins::ordered(builtin_things),
            sections: &[],
            rewrite_rules: &[],
            display_forms: &[],
            display_failed: &[],
            display_origins: &[],
            opaque: None,
            partial_defs: None,
        },
    )
}

/// What an image needs beyond its definitions to be *imported*, as opposed to
/// replayed as a warm answer for the module itself.
///
/// `mergeInterface`'s inputs that live in the `Signature` rather than in a
/// `Definition`: `iBuiltin` and `sigSections`.  The scope is the other half and
/// rides in [`Provenance::scope`], because it is already bytes by the time the
/// type checker is done with the module.
pub struct ImportSurface<'a> {
    /// `iBuiltin`: the bindings *this module* made, in [`builtins::ordered`]
    /// order.  A caller checking a whole cone in one `TCState` must pass this
    /// module's bindings only, not the state's whole local table.
    pub builtins: &'a [(agda_syntax::builtin::SomeBuiltin, crate::monad::builtin::Builtin)],
    /// `sigSections` of this module's own modules: every section whose
    /// module name lies under this one.  `moduleParamsToApply` and
    /// `applySection` (`module X = M args`) read them in an importer.
    pub sections: &'a [(ModuleName, crate::syntax_internal::Telescope)],
    /// `sigRewriteRules` of the module's own signature: the rules its
    /// `REWRITE` pragmas added (`TCState::module_rewrite_rules`).
    pub rewrite_rules: &'a [crate::monad::state::RewriteRule],
    /// The display forms this module made that an importer can open (of its
    /// `DISPLAY` pragmas, and of its module applications: `true`), and the
    /// heads of its pragmas that made none (`TCState::module_display_forms`).
    pub display_forms: &'a [(QNameId, bool, crate::monad::state::LocalDisplayForm)],
    pub display_failed: &'a [QNameId],
    /// The modules this module's parameterless module applications copied
    /// from without making display forms (`TCState::module_display_origins`).
    pub display_origins: &'a [ModuleName],
    /// `stOpaqueBlocks` / `stOpaqueIds` of the writing run, from which the
    /// `OPAQUE` section takes this module's blocks and names.  `None` only
    /// for a state with no opaque block at all (the unit tests): a
    /// definition that is `OpaqueDef` is then refused.
    pub opaque: Option<&'a crate::opacity::OpaqueTables>,
    /// `getPartialDefs` of the writing run (`TCState::partial_defs`), from
    /// which the `PARTIAL_DEFS` section takes this module's own
    /// (`iPartialDefs = stLocalPartialDefs`).  `None` writes none (the unit
    /// tests).
    pub partial_defs: Option<&'a rustc_hash::FxHashMap<QNameId, bool>>,
}

/// [`encode_module`], with the import surface given explicitly.
///
/// One behaviour on top of the plain encoder: an image whose definitions still
/// mention a **metavariable** is written as *not importable*
/// ([`Provenance::deps`] `None`).  A `MetaId` names a slot in the writing
/// run's meta store; installed into another run it would name whatever that
/// run put there.  Upstream instantiates the whole interface first
/// (`instantiateFull` in `buildInterface`); this build does not yet, so it
/// declines instead, and the image still serves as a warm answer for the
/// module itself, which never relocates a term.
pub fn encode_module_with(
    t: &Terms,
    cc: &dyn CcSource,
    module: &ModuleName,
    prefix: &InterfacePrefix,
    provenance: &Provenance,
    defs: &[&Definition],
    surface: &ImportSurface<'_>,
) -> Result<Vec<u8>> {
    let roots: Vec<Vec<graph::Ref>> = defs
        .iter()
        .map(|d| defs::roots(d, cc, t))
        .collect::<Result<Vec<_>>>()?;
    // `iBuiltin`, before the graph is laid out, because a binding's term has to
    // be *in* the image for the section to name it by index.  See
    // [`builtins`] for why the section exists and why only the local half of
    // the table is written.
    let builtin_list = surface.builtins;
    let mut builtin_roots = builtins::roots(builtin_list);
    // `sigSections`: each telescope's domains are shared roots, for the reason
    // the builtins' terms are -- they belong to no one definition.
    for (_, tel) in surface.sections {
        defs::push_tele(&mut builtin_roots, tel);
    }
    // `sigRewriteRules`: a rule belongs to no one definition either (its head
    // may be another module's).  Its telescope, type, right-hand side and
    // every `PTerm` are roots.
    for r in surface.rewrite_rules {
        defs::push_tele(&mut builtin_roots, &r.tel);
        builtin_roots.push(graph::Ref::Sort(r.ty.get().sort));
        builtin_roots.push(graph::Ref::Term(r.ty.get().term));
        builtin_roots.push(graph::Ref::Term(r.rhs.get()));
        rewrite_rules::push_pat_roots(&mut builtin_roots, &r.pats);
    }
    // Display forms: a form belongs to no one definition either (its head
    // may be another module's).
    for (_, _, df) in surface.display_forms {
        for p in &df.pats {
            builtin_roots.push(graph::Ref::Term(*p));
        }
        builtin_roots.push(graph::Ref::Term(df.rhs));
    }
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
    let mut opq = defs::OpaqueEnc::new(surface.opaque.map(|o| o.ids.clone()).unwrap_or_default());
    let mut payloads: Vec<Vec<u8>> = Vec::new();
    for d in defs {
        let mut w = Writer::new();
        defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
            opq: &mut opq,
        }
        .definition(&mut w, d)?;
        payloads.push(w.into_vec());
    }

    // The layout property lazy loading depends on.  Checked on the way out,
    // not only in the tests: an image that does not have it is not one this
    // format promises, and finding out at *load* time would be too late.
    g.check_layout()?;

    let mut secs = Sections::default();

    // See [`encode_module_with`]: a metavariable in a definition makes the
    // image a warm answer only.  `Graph::build` has visited every root by now,
    // so the meta table is complete.
    let importable = provenance.deps.is_some() && g.metas.items.is_empty();
    if provenance.deps.is_some() && !importable && std::env::var_os("RAGDA_IFACE_DEBUG").is_some() {
        eprintln!(
            "IFACEDEBUG {module}: {} metavariable(s) reachable, not importable",
            g.metas.items.len()
        );
        // Which root reaches one: each definition's roots on their own, then
        // the shared ones.
        for (d, rs) in defs.iter().zip(&roots) {
            if Graph::build(t, std::slice::from_ref(rs), &[]).is_ok_and(|g| !g.metas.items.is_empty()) {
                eprintln!("IFACEDEBUG {module}:   meta reached from {}", t.qname(d.name));
            }
        }
        if Graph::build(t, &[], &builtin_roots).is_ok_and(|g| !g.metas.items.is_empty()) {
            eprintln!("IFACEDEBUG {module}:   meta reached from a shared root (builtins, sections, rules, display forms)");
        }
        for (x, _, df) in surface.display_forms {
            let rs: Vec<graph::Ref> = df.pats.iter().chain([&df.rhs]).map(|p| graph::Ref::Term(*p)).collect();
            if Graph::build(t, &[], &rs).is_ok_and(|g| !g.metas.items.is_empty()) {
                eprintln!("IFACEDEBUG {module}:   meta reached from a display form of {}", t.qname(*x));
            }
        }
    }
    let downgraded;
    let provenance = if importable || provenance.deps.is_none() {
        provenance
    } else {
        downgraded = Provenance {
            deps: None,
            scope: Vec::new(),
            ..provenance.clone()
        };
        &downgraded
    };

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
    // WARNING_REPORT and HIGHLIGHTING: opaque to this crate, absent when
    // empty.  Covered by the header's checksum table like every section.
    secs.push_nonempty(SectionKind::WARNING_REPORT, provenance.report.clone());
    secs.push_nonempty(SectionKind::HIGHLIGHTING, provenance.highlighting.clone());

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
            opq: &mut opq,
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
        let body = builtins::encode(&mut g, builtin_list)?;
        secs.push(SectionKind::BUILTINS, body);
    }

    // SIG_SECTIONS and SCOPE: the import surface, only on an image that can be
    // imported.  `SIG_SECTIONS` before the table sections for the reason the
    // two above are: a telescope entry's name is a symbol, which may extend
    // `STRINGS`.  `SCOPE` is self-contained bytes.
    if provenance.deps.is_some() {
        let mut w = Writer::new();
        w.uvar(surface.sections.len() as u64);
        for (m, tel) in surface.sections {
            tables::enc_module_name(&mut w, m)?;
            defs::Enc {
                g: &mut g,
                t,
                ccs: &mut ccs,
                cc,
                opq: &mut opq,
            }
            .tele_pub(&mut w, tel)?;
        }
        secs.push(SectionKind::SIG_SECTIONS, w.into_vec());
        secs.push(SectionKind::SCOPE, provenance.scope.clone());
    }

    // REWRITE_RULES: `sigRewriteRules`, on every image that has any (a warm
    // answer for the module itself needs them as much as an importer does).
    // Before the table sections, since a rule names qnames, symbols and
    // argument infos.
    if !surface.rewrite_rules.is_empty() {
        let mut e = defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
            opq: &mut opq,
        };
        let body = rewrite_rules::encode(&mut e, surface.rewrite_rules)?;
        secs.push(SectionKind::REWRITE_RULES, body);
    }
    // DISPLAY_FORMS: `iDisplayForms` and the `defDisplay` this module's
    // `DISPLAY` pragmas and module applications added, in the order they
    // were made (kind 1: a module application's):
    //
    //   k:uvar  k × failed-head:qname
    //   n:uvar  n × (kind:uvar  head:qname  vars:uvar  m:uvar  m × term  rhs:term)
    //
    // Before the table sections, since a form names qnames and terms.
    if !surface.display_forms.is_empty() || !surface.display_failed.is_empty() {
        let mut e = defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
            opq: &mut opq,
        };
        let mut w = Writer::new();
        w.uvar(surface.display_failed.len() as u64);
        for x in surface.display_failed {
            let h = e.qname_ix(*x);
            w.uvar(u64::from(h));
        }
        w.uvar(surface.display_forms.len() as u64);
        for (x, app, df) in surface.display_forms {
            w.uvar(u64::from(*app));
            let h = e.qname_ix(*x);
            w.uvar(u64::from(h));
            w.uvar(u64::from(df.n));
            w.uvar(df.pats.len() as u64);
            for p in &df.pats {
                let i = e.term_ix(*p)?;
                w.uvar(u64::from(i));
            }
            let r = e.term_ix(df.rhs)?;
            w.uvar(u64::from(r));
        }
        secs.push(SectionKind::DISPLAY_FORMS, w.into_vec());
    }
    // PARTIAL_DEFS: `iPartialDefs = stLocalPartialDefs`
    // (`Interaction/Imports.hs:1665`, `:1703`), the module's own functions
    // whose coverage check found a missing case, in definition order:
    //
    //   n:uvar  n × name:qname
    //
    // Before the table sections, since it names qnames.  No section when the
    // module has none.
    if let Some(partial) = surface.partial_defs {
        let own: Vec<QNameId> = defs
            .iter()
            .map(|d| d.name)
            .filter(|x| partial.contains_key(x))
            .collect();
        if !own.is_empty() {
            let mut e = defs::Enc {
                g: &mut g,
                t,
                ccs: &mut ccs,
                cc,
                opq: &mut opq,
            };
            let mut w = Writer::new();
            w.uvar(own.len() as u64);
            for x in own {
                let h = e.qname_ix(x);
                w.uvar(u64::from(h));
            }
            secs.push(SectionKind::PARTIAL_DEFS, w.into_vec());
        }
    }
    // DISPLAY_ORIGINS: `n:uvar  n × module-name`, in the order the
    // applications were checked.
    if !surface.display_origins.is_empty() {
        let mut w = Writer::new();
        w.uvar(surface.display_origins.len() as u64);
        for m in surface.display_origins {
            tables::enc_module_name(&mut w, m)?;
        }
        secs.push(SectionKind::DISPLAY_ORIGINS, w.into_vec());
    }
    // OPAQUE: `iOpaqueBlocks` / `iOpaqueNames` and the image's `OpaqueId`
    // table (see `defs::OpaqueEnc`).  After every payload, because a
    // definition's `defOpaque` names a block by its position in that table;
    // before the table sections, because a block's unfolding set names
    // qnames.  No section when the module neither defines nor names a block.
    {
        let own: rustc_hash::FxHashSet<agda_syntax::top_level_module_name::ModuleNameHash> =
            defs.iter().map(|d| t.qname(d.name).name.id.1).collect();
        let empty = crate::opacity::OpaqueTables::default();
        let mut e = defs::Enc {
            g: &mut g,
            t,
            ccs: &mut ccs,
            cc,
            opq: &mut opq,
        };
        let body = e.opaque_section(surface.opaque.unwrap_or(&empty), &own)?;
        if !opq.local.is_empty() {
            secs.push(SectionKind::OPAQUE, body);
        }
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
        // One spelling per name, the first occurrence's this walk met
        // (`Table::intern` keeps the first handle per entry): upstream's
        // serialiser memoises a `QName` on its `NameId` (`icodeMemo
        // qnameD`, `Serialise/Instances/Internal.hs`), so every occurrence
        // in an interface reads back with the spelling it met first.  The
        // text, not the run-local handle: which spelling this run interned
        // first for the name is its history, not the module's.
        tables::enc_qname(&mut w, &t.qname_as_spelled(*q))?;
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

    // NAMED NAMES: the names of named domains.
    let mut w = Writer::new();
    w.uvar(g.named_names.items.len() as u64);
    for n in &g.named_names.items {
        let Some(nn) = t.named_name(*n) else {
            return Err(Error::NullHandle);
        };
        tables::enc_named_name(&mut w, nn);
    }
    secs.push(SectionKind::ARENA_NAMED_NAMES, w.into_vec());

    // LITERALS.
    let mut w = Writer::new();
    w.uvar(g.lits.items.len() as u64);
    for l in &g.lits.items {
        let lit = t.literal(*l).into_owned();
        // A `LitQName` with the spelling of its first occurrence, as for
        // `ARENA_QNAMES`.
        let lit = match lit {
            agda_syntax::literal::Literal::LitQName(q) => {
                let id = t.lookup_qname(&q).map(|i| i.with_spelling(l.spelling()));
                match id {
                    Some(i) => agda_syntax::literal::Literal::LitQName(Box::new(t.qname_as_spelled(i))),
                    None => agda_syntax::literal::Literal::LitQName(q),
                }
            }
            other => other,
        };
        tables::enc_literal(&mut w, &lit)?;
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
            // `RawDom::name` is the `ARENA_NAMED_NAMES` index *plus one*.
            // That table is 0-based, with no reserved slot, so its first
            // name is index 0, which is `SENTINEL`.  Written as-is, the first
            // distinct name of every module was read back as "unnamed", and
            // `dom_label` then fell back to the `Abs` name: for
            // `f : {x = y : Nat} → Nat` an importer accepted `f {y = 3}`
            // (a wrong accept) and rejected `f {x = 3}`.
            name: match d.name {
                None => image::SENTINEL,
                Some(n) => n.checked_add(1).ok_or(Error::TooLarge)?,
            },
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
    /// `sigSections` of the module's own modules, from `SIG_SECTIONS`; empty
    /// for an image that is not importable.
    pub sections: Vec<(ModuleName, crate::syntax_internal::Telescope)>,
    /// `sigRewriteRules` of the module's own signature, from `REWRITE_RULES`;
    /// replayed by [`Decoded::install_into`] through
    /// `rewriting::register_rule`.
    pub rewrite_rules: Vec<crate::monad::state::RewriteRule>,
    /// The display forms the module made (`true`: of a module application)
    /// and the heads of its pragmas that made none, from `DISPLAY_FORMS`;
    /// merged by [`Decoded::install_into`].
    pub display_forms: Vec<(QNameId, bool, crate::monad::state::LocalDisplayForm)>,
    pub display_failed: Vec<QNameId>,
    /// `iPartialDefs`, from `PARTIAL_DEFS`: the module's functions with a
    /// missing case; merged by [`Decoded::install_into`].
    pub partial_defs: Vec<QNameId>,
    /// The modules the module's parameterless module applications copied
    /// from, from `DISPLAY_ORIGINS`; merged by [`Decoded::install_into`].
    pub display_origins: Vec<ModuleName>,
    /// `iOpaqueBlocks` / `iOpaqueNames`, from `OPAQUE`.  Every `OpaqueDef k`
    /// in `defs` is a position `k` in its `ids`, not yet a block of any run;
    /// [`Decoded::install_into`] maps it.
    pub opaque: OpaqueImage,
    /// The shared region, then one per definition, in image coordinates.
    pub shared: Region,
    pub regions: Vec<Region>,
    /// Image node index to live handle, for callers that want to relocate more
    /// than the definitions (lazy loading will).
    pub nodes: Vec<Live>,
}

impl Decoded {
    /// The `DefSlot::Undecoded` records a `Signature` holds.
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
    /// `mergeInterface` (`Interaction/Imports.hs:315`) for an image being
    /// *imported* into a run that checks another module: the definitions,
    /// case trees and builtins as [`Decoded::install_into`] installs them, then
    /// the module's `sigSections`.
    ///
    /// Two things differ from installing a module's own image, and both are
    /// about identities that belong to the *writing* run:
    ///
    /// * **`defMutual`.**  A `MutualId` is a position in the writing run's
    ///   `stMutualBlocks`, which upstream does not serialise.  Kept as it is,
    ///   `addConstant`'s `setMutualBlock` would file the imported names into
    ///   whichever of *this* run's blocks happens to have that number, and
    ///   `mutualChecks` of that block would then run over another module's
    ///   definitions.  So the module gets one fresh block of its own, which
    ///   nothing in this run ever checks.
    /// * **The section checkpoint.**  Upstream an imported module has a
    ///   section and no `stModuleCheckpoints` entry, so
    ///   `getModuleParameterSub` misses.  Here every section carries one; the
    ///   root is the checkpoint whose substitution is a plain weakening, which
    ///   gives `moduleParamsToApply` the same `[]` for every use site outside
    ///   the module -- and an importer is never inside it.
    pub fn install_imported(
        mut self,
        st: &mut crate::monad::state::TCState,
    ) -> Result<usize> {
        let block = st.new_mutual_block();
        for d in &mut self.defs {
            d.mutual = block;
        }
        let sections = std::mem::take(&mut self.sections);
        let n = self.install_into(st)?;
        for (m, tel) in sections {
            let mid = st.side.intern_module(m);
            st.add_section(mid, tel, crate::monad::base::CheckpointId::ROOT)
                .map_err(|()| Error::Unsupported {
                    what: "a section already present with a different telescope",
                })?;
        }
        Ok(n)
    }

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
        // The opaque blocks before any definition: `defOpaque` was written as
        // a position in the image's `OpaqueId` table, and becomes this run's
        // index for that block here (see `crate::opacity::OpaqueTables`).
        let opaque_map = self.opaque.install(st)?;
        let remap_opaque = |o: &mut crate::monad::state::IsOpaque| -> Result<()> {
            if let crate::monad::state::IsOpaque::OpaqueDef(k) = *o {
                let i = *opaque_map
                    .get(k as usize)
                    .ok_or(Error::BadIndex { what: "opaque block", i: k })?;
                *o = crate::monad::state::IsOpaque::OpaqueDef(i);
            }
            Ok(())
        };
        let n = self.defs.len();
        for mut d in self.defs {
            // `AbstractDefn` wraps the function or primitive it hides; its
            // depth is the user's, so a loop.
            let mut defn = &mut d.the_def;
            while let Defn::AbstractDefn(inner) = defn {
                defn = &mut **inner;
            }
            match defn {
                Defn::Function(f) => {
                    remap(&mut f.compiled)?;
                    remap_opaque(&mut f.opaque)?;
                }
                Defn::Primitive(p) => {
                    remap(&mut p.compiled)?;
                    remap_opaque(&mut p.opaque)?;
                }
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
        // `sigRewriteRules`, after the definitions they name are in: each rule
        // is replayed through `register_rule`, which also redoes
        // `updateDefsForRewrites` and `setMatchableSymbols'` on the
        // definitions it touches (`importSignature`'s `fixupDefs`,
        // `Interaction/Imports.hs:430`; #8218).  A rule that cannot be
        // replayed refuses the install rather than being dropped.
        for r in self.rewrite_rules {
            crate::rewriting::register_rule(st, r).map_err(|_| Error::Unsupported {
                what: "a rewrite rule this build cannot replay",
            })?;
        }
        // The forms' origin is the module whose names they were made among
        // (`StoredDisplayForm::origin`).
        let origin = agda_syntax::top_level_module_name::hash_dotted_module_name(&self.module.to_string());
        st.import_display_forms(origin, self.display_forms, self.display_failed);
        // `mergeInterface`'s `stImportedPartialDefs` union
        // (`Interaction/Imports.hs:401`).
        st.import_partial_defs(self.partial_defs);
        st.import_display_origins(self.display_origins);
        Ok(n)
    }

    /// The `DefSlot::Undecoded` records a `Signature` holds.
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

/// An image that has been **verified but not materialised**: lazy loading.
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
    /// See [`Provenance::top_level`].
    pub top_level: bool,
    /// See [`Provenance::deps`].  Read after every section checksum.
    pub deps: Option<Vec<(String, u64)>>,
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

    /// The `SCOPE` section's body, or `None` if the image has none.
    ///
    /// Safe to hand to a decoder: a `LazyModule` exists only after
    /// [`pass_the_gates`] has hashed every section against the header, so
    /// these bytes are the ones the writer wrote.
    pub fn scope_section(&self) -> Result<Option<&[u8]>> {
        Ok(Image::parse(&self.bytes)?.section(SectionKind::SCOPE)?)
    }

    /// The `WARNING_REPORT` section's body ([`Provenance::report`]), or
    /// `None`.  Verified, as [`LazyModule::scope_section`] is.
    pub fn report_section(&self) -> Result<Option<&[u8]>> {
        Ok(Image::parse(&self.bytes)?.section(SectionKind::WARNING_REPORT)?)
    }

    /// The `HIGHLIGHTING` section's body ([`Provenance::highlighting`]), or
    /// `None`.  Verified, as [`LazyModule::scope_section`] is.
    pub fn highlighting_section(&self) -> Result<Option<&[u8]>> {
        Ok(Image::parse(&self.bytes)?.section(SectionKind::HIGHLIGHTING)?)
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

/// The `WARNING_REPORT` section of an image ([`LazyModule::report_section`])
/// without verifying, decoding or even reading the rest of it: the format
/// id, the shape hash and that one section's checksum.  For a caller that
/// prints what an interface recorded before it has decided whether to use
/// the interface (`loadInterfaceFile`'s `reportWarningsForModule`).
pub fn verified_report_section(bs: &[u8]) -> Result<Option<&[u8]>> {
    let img = Image::parse(bs)?;
    let (_, _, sums) = read_header_section(&img)?;
    let kind = SectionKind::WARNING_REPORT;
    let body = img.section(kind)?;
    match (body, sums.iter().find(|(k, _)| *k == kind.0)) {
        (None, None) => Ok(None),
        (Some(body), Some((_, expected))) => {
            let found = fnv1a(body);
            if found != *expected {
                return Err(Error::Checksum { kind: kind.0, found, expected: *expected });
            }
            Ok(Some(body))
        }
        _ => Err(Error::BadSectionTable { kind: kind.0 }),
    }
}

/// Verify an image without materialising it: lazy loading.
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
        top_level: provenance.top_level,
        deps: provenance.deps,
        def_count: n,
        shared,
        regions,
        bytes: bs,
    })
}

/// Read an image and relocate all of it into `t`.
///
/// This is phase 1 — "may relocate the whole image on load — simple,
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
        // Every occurrence read from here carries the spelling the image
        // stores for the name (see the writer), as upstream's decoded
        // `QName` does: the entry's own if it is that, else a respelling.
        qnames.push(t.intern_decoded_qname(q));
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

    let mut r = sec(SectionKind::ARENA_NAMED_NAMES)?;
    let n = r.seq_len()?;
    let mut named_names: Vec<crate::syntax_internal::NamedNameId> = Vec::new();
    named_names.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let nn = tables::dec_named_name(&mut r)?;
        named_names.push(t.intern_named_name(Some(nn)));
    }
    r.finish()?;

    let mut r = sec(SectionKind::ARENA_LITERALS)?;
    let n = r.seq_len()?;
    let mut lits: Vec<LitId> = Vec::new();
    lits.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let l = tables::dec_literal(&mut r)?;
        // A `LitQName` carries its stored spelling, as for `ARENA_QNAMES`.
        let spelling = match &l {
            agda_syntax::literal::Literal::LitQName(q) => t.intern_decoded_qname((**q).clone()).spelling(),
            _ => 0,
        };
        let id = t.intern_literal(l);
        lits.push(if spelling != 0 { id.with_spelling(spelling) } else { id });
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
        img_doms.push(ImgDom {
            // One-based on disk; see the encoder.
            name: (d.name != image::SENTINEL).then(|| d.name - 1),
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
        named_names: &named_names,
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
    // `sigSections`, absent on an image that is not importable.
    let sections = match img.section(SectionKind::SIG_SECTIONS)? {
        None => Vec::new(),
        Some(body) => {
            let mut r = Reader::new(body, "SIG_SECTIONS");
            let n = r.seq_len()?;
            let mut v = Vec::new();
            v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..n {
                let m = tables::dec_module_name(&mut r)?;
                let tel = dec.tele_pub(&mut r)?;
                v.push((m, tel));
            }
            r.finish()?;
            v
        }
    };
    let rewrite_rules = match img.section(SectionKind::REWRITE_RULES)? {
        None => Vec::new(),
        Some(body) => rewrite_rules::decode(&dec, &arg_infos, body)?,
    };
    let display_origins = match img.section(SectionKind::DISPLAY_ORIGINS)? {
        None => Vec::new(),
        Some(body) => {
            let mut r = Reader::new(body, "DISPLAY_ORIGINS");
            let v = r.seq(tables::dec_module_name)?;
            r.finish()?;
            v
        }
    };
    let (display_forms, display_failed) = match img.section(SectionKind::DISPLAY_FORMS)? {
        None => (Vec::new(), Vec::new()),
        Some(body) => {
            let mut r = Reader::new(body, "DISPLAY_FORMS");
            let k = r.seq_len()?;
            let mut failed = Vec::new();
            failed.try_reserve(k).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..k {
                failed.push(dec.qname_at(r.uvar32()?)?);
            }
            let n = r.seq_len()?;
            let mut v = Vec::new();
            v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..n {
                let app = match r.uvar32()? {
                    0 => false,
                    1 => true,
                    i => return Err(Error::BadIndex { what: "display form kind", i }),
                };
                let x = dec.qname_at(r.uvar32()?)?;
                let vars = r.uvar32()?;
                let m = r.seq_len()?;
                let mut pats = Vec::new();
                pats.try_reserve(m).map_err(|_| Error::OutOfMemory)?;
                for _ in 0..m {
                    pats.push(dec.term_at(r.uvar32()?)?);
                }
                let rhs = dec.term_at(r.uvar32()?)?;
                v.push((x, app, crate::monad::state::LocalDisplayForm { n: vars, pats, rhs }));
            }
            r.finish()?;
            (v, failed)
        }
    };
    let partial_defs = match img.section(SectionKind::PARTIAL_DEFS)? {
        None => Vec::new(),
        Some(body) => {
            let mut r = Reader::new(body, "PARTIAL_DEFS");
            let n = r.seq_len()?;
            let mut v = Vec::new();
            v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..n {
                let i = r.uvar32()?;
                v.push(
                    *qnames
                        .get(i as usize)
                        .ok_or(Error::BadIndex { what: "partial definition's qname", i })?,
                );
            }
            r.finish()?;
            v
        }
    };
    let opaque = match img.section(SectionKind::OPAQUE)? {
        None => OpaqueImage::default(),
        Some(body) => OpaqueImage::decode(body, &qnames)?,
    };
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
        sections,
        rewrite_rules,
        display_forms,
        display_failed,
        partial_defs,
        display_origins,
        opaque,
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
/// `for` loop is enough however deep the source term was.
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
    named_names: &'a [crate::syntax_internal::NamedNameId],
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
                    let idx = t.intern_image_meta_id(m);
                    Live::Term(t.meta_v_at(Tier::Persistent, idx, &es))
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
                    let idx = t.intern_image_meta_id(m);
                    Live::Sort(t.meta_s_at(Tier::Persistent, idx, &es))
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
            name: match img.name {
                None => crate::syntax_internal::NamedNameId::NONE,
                Some(n) => lookup!(self, named_names, "named name", n)?,
            },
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

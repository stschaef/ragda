//! Mirrors `Agda.Syntax.Internal` (together with `Agda.Syntax.Internal.Blockers`,
//! `.Elim` and `.Univ`, which upstream re-exports from it).
//!
//! This is the internal syntax: de Bruijn-indexed, spine-form, beta-normal
//! terms, plus the clauses, patterns and explicit substitutions that operate on
//! them.  The reasoning behind the representation is summarised
//! below.
//!
//! # Deviation from the Haskell original
//!
//! Upstream `Term` is a boxed Haskell sum with cons-list spines.  A single
//! application `f x` costs a `Def` constructor (24 bytes), a cons cell (24), an
//! `Apply` (16) and an `Arg` (24) — 88 bytes in four separate heap objects,
//! before the ~2x headroom GHC's copying collector needs.
//!
//! Here, terms, sorts and levels live in one arena of uniform, POD, 20-byte
//! [`Node`]s addressed by 4-byte handles ([`TermId`], [`SortId`], [`LevelId`]),
//! with elimination spines in a side slab.  `f x` costs one 20-byte node plus
//! one 16-byte [`Elim`], in two contiguous arrays: **36 bytes against 88**, with
//! no per-object allocator header and three nodes to a cache line.
//!
//! What is preserved: the constructors, their names, their arguments and their
//! meaning; the `Abs`/`NoAbs` distinction; the `Substitution` algebra; the
//! `Blocker` normal form.  What is gained: ~3x less memory for the same term
//! graph, structural sharing (equal subterms in the persistent tier *are* one
//! object, so `==` is an integer compare), O(1) bulk reclamation of reduction
//! garbage, and a representation that is byte-identical on disk and in memory.
//!
//! This is not a new idea: upstream already uses exactly this shape for
//! *serialised* terms (`Agda/TypeChecking/Serialise/Node.hs` is a flat array of
//! fixed-size records holding `Word32` indices, hash-consed, with a reserved
//! index range for `Var i []`).  We promote it to be the only representation.
//!
//! Point-by-point deviations, each justified where it appears:
//!
//! * [`Type`] is an 8-byte `Copy` pair rather than a node — upstream's `El`
//!   costs a constructor and two pointers for what is always consumed
//!   immediately.
//! * [`Abs`] is folded into the binding node (a flag bit plus a name), rather
//!   than being a separate heap object.
//! * `ArgInfo`, `Literal`, `ConHead`, `NamedName` and `PatternInfo` are
//!   *interned* and referred to by 4-byte ids.  A whole development contains a
//!   few dozen distinct `ArgInfo` values.
//! * `QName` is interned too, as [`QNameId`] into [`QNames`].  The syntax
//!   `QName` is a whole `ModuleName` plus a `Name` and cannot be four bytes;
//!   see [`QNameId`].
//! * `argInfoFreeVariables` is not consulted: the arena caches a free-variable
//!   bound per node (see [`Terms::loose`]), which subsumes it and is available
//!   for every node rather than only for domains.
//! * [`Tele`] is a `Vec`, not a cons list; upstream's `size`/`telToList` are
//!   O(n) and allocate.
//! * [`Subst::Cons`] carries a *run* of terms rather than a single one, so
//!   `parallelS` over a 40-argument telescope is one node and a contiguous
//!   slice instead of 40 heap cells.
//! * The `Impossible` witnesses in `EmptyS`/`Strengthen` are dropped in favour
//!   of `#[track_caller]`.
//! * Upstream's `Integer` level and universe offsets are `u32` here, with a
//!   checked constructor.  See [`Level`].
//!
//! # Invariants
//!
//! * [`Terms::loose`] is an upper bound: `loose(t) == 0` implies `t` is closed,
//!   and `loose(t) <= k` implies no de Bruijn index `>= k` occurs free.  It is
//!   never *wrong*, only (in the `u32::MAX` saturating case) imprecise.
//! * A [`Tele`] entry's binder is always `Abs`, never `NoAbs` (upstream states
//!   this in a comment on `ExtendTel`); hence [`TeleEntry`] has no kind flag.
//! * [`Blocker`] values are always in the normal form produced by
//!   [`Blocker::all`] / [`Blocker::any`]: nested same-kind sets are flattened,
//!   singletons collapsed, and `UnblockOnAny` absorbs [`Blocker::ALWAYS`].
//!   Equality against `ALWAYS` is used pervasively as a control-flow test, so
//!   the normal form is load-bearing.  Enforced by making the smart
//!   constructors the only way to build a set.
//! * A [`Term::Con`] spine contains only `Apply` and `IApply` eliminations, and
//!   `IApply` only for data constructors.
//! * A [`Pattern::ProjP`] can only appear by itself, and `ConP`/`DefP`
//!   subpatterns contain no projection copatterns.

//! # What this module needs from the rest of `agda-syntax`
//!
//! Those modules are being ported in parallel.  This is the exact contract;
//! a reconciliation pass fixes up any mismatch, and each item is used at the
//! path the naming convention dictates.
//!
//! From `agda_syntax::abstract_syntax::name`: `QName` (`Clone + Eq + Hash`,
//! compared by identity) and `ModuleName`.  A `QName` there is a `ModuleName`
//! plus a `Name`, and is *not* a handle: scope checking and printing need
//! every part of it.  The internal syntax therefore names definitions by
//! [`QNameId`], a four-byte index into [`QNames`], and calls [`QNames::qname`]
//! when it needs the record back.
//!
//! From `agda_syntax::common`: `Arg<A>`, `NamedArg<A>`, `ArgInfo` (`Clone +
//! PartialEq`; its `FreeVariables` field is not read here), `NamedName`,
//! `Hiding`, `Origin`, `ProjOrigin` (`Copy`), `ConOrigin` (`Copy`),
//! `Induction`, `DataOrRecord`, `Catchall`, `ExpandedEllipsis`, `MetaId` and
//! `ProblemId`.
//!
//! This contract was written before those modules landed and predicted a
//! narrower shape for three of them.  What was actually ported is upstream's
//! shape, and the arena adapts:
//!
//! * `ConOrigin` is a plain five-variant fieldless enum, not a newtype with
//!   `from_raw`/`to_raw`.  The node encoding is local to this module: see
//!   [`con_info`].
//! * `MetaId` is upstream's `{ id: u64, module: ModuleNameHash }`, not a `u32`
//!   newtype, so it does not fit a node field.  It is interned like `QName`:
//!   see [`MetaIdx`] and [`MetaIds`].
//! * `ProblemId` is used only outside the arena ([`Blocker`]), so its
//!   representation does not matter here.
//!
//! From `agda_syntax::literal`: `Literal`.
//! From `agda_syntax::position`: `Range`.
//! From `agda_utils`: `Symbol` (a `u32` newtype, with
//! `Symbol::index`/`Symbol::from_index`).
//!
//! # Note on module placement
//!
//! Upstream this is `Agda.Syntax.Internal`, so by the mirrored module tree it would
//! belong in `agda_syntax::internal`.  It lives in `agda_tc` because the arena
//! that backs it ([`Terms`]) is a field of `TCState` and its lifetime
//! discipline is a type-checker concern.  If the crate split is revisited,
//! move the file and re-export; nothing here depends on the crate boundary.

use agda_syntax::abstract_syntax::name::{ModuleName, NameId, QName};
use agda_syntax::common::{
    Arg, ArgInfo, Catchall, ConOrigin, DataOrRecord, ExpandedEllipsis, Induction, MetaId, NamedArg,
    NamedName, PatternOrCopattern, ProblemId, ProjOrigin,
};
use agda_syntax::literal::Literal;
use agda_syntax::position::Range;
use agda_utils::Symbol;
use rustc_hash::FxHashMap;
use std::num::NonZeroU32;
use global_ids::{global_arg_info, put_local};

/// [`QNameId`] appears in every [`Term::Def`], [`Term::Con`] and
/// [`Elim::Proj`].  The node layout budgets four bytes for it.  If this
/// assertion fires, the internal syntax has silently doubled in size.
///
/// The assertion used to be on `agda_syntax::abstract_syntax::name::QName`
/// itself.  That name is 320 bytes and stays that way — see [`QNameId`] — so
/// the four-byte requirement moved onto the handle.
const _: () = assert!(std::mem::size_of::<QNameId>() == 4);

/* -------------------------------------------------------------------------- */
/* Handles                                                                    */
/* -------------------------------------------------------------------------- */

/// Selects the scratch arena.  The
/// persistent tier is hash-consed and outlives a type-checking problem; the
/// scratch tier is bump-allocated, holds reduction garbage, and is reclaimed
/// by truncation at problem boundaries.
pub(crate) const SCRATCH_BIT: u32 = 1 << 31;
/// [`Terms::subst_info`] not computed yet for this scratch substitution.
pub(crate) const SUBST_INFO_UNSET: (u32, i32) = (u32::MAX, i32::MIN);

/// A spine or level-summand handle read out of a node: the slab index `b`,
/// with the owning node's tier bit.  Nodes store the bare index; every
/// [`Elims`] / [`PlusSlice`] a reader sees names its tier, so a spine is read
/// from the slab it lives in whatever handle the reader thinks it came from
/// (a forced deferred node is scratch, its
/// result may be persistent).  For a tag with no spine, `b` holds something
/// else and the handle is never read.  The empty handle is always
/// [`Elims::EMPTY`], whichever tier: `Term` views compare with `==`, and
/// `Var i []` must look the same in both tiers.
#[inline]
pub(crate) fn tag_start(b: u32, len: u16, owner_raw: u32) -> u32 {
    if len == 0 {
        0
    } else {
        b | (owner_raw & SCRATCH_BIT)
    }
}

macro_rules! node_handle {
    ($(#[$m:meta])* $name:ident) => {
        $(#[$m])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(NonZeroU32);

        impl $name {
            /// The raw index, with the arena-selecting bit still set.
            #[inline]
            pub fn raw(self) -> u32 {
                self.0.get()
            }
            /// Is this handle into the scratch arena?
            #[inline]
            pub fn is_scratch(self) -> bool {
                self.0.get() & SCRATCH_BIT != 0
            }
            #[inline]
            pub(crate) fn from_raw(raw: u32) -> Self {
                $name(NonZeroU32::new(raw).expect("node index 0 is the reserved sentinel"))
            }
            #[inline]
            fn index(self) -> usize {
                (self.0.get() & !SCRATCH_BIT) as usize
            }
        }
    };
}

node_handle! {
    /// A term.  Corresponds to upstream's `Term`, which conflates the node with
    /// the reference to it; here [`Term`] is the node and `TermId` the
    /// reference.  4 bytes, and `Option<TermId>` is also 4 (niche).
    TermId
}
impl TermId {
    /// The handle an `A.ProblemEq` carries, read back as a term handle.
    ///
    /// `A.InternalTermId` exists so that `agda-syntax` can carry a
    /// type-checker term through the abstract syntax without depending on this
    /// module (see its doc comment); the representations are identical by
    /// construction, so this and [`TermId::to_abstract`] are the identity on
    /// bits.  Pinned by a test at the bottom of this file.
    #[must_use]
    pub fn from_abstract(i: agda_syntax::abstract_syntax::InternalTermId) -> TermId {
        TermId(i.0)
    }

    /// The inverse of [`TermId::from_abstract`].
    #[must_use]
    pub fn to_abstract(self) -> agda_syntax::abstract_syntax::InternalTermId {
        agda_syntax::abstract_syntax::InternalTermId(self.0)
    }
}

node_handle! {
    /// A sort.  `Sort' Term` upstream.
    SortId
}
node_handle! {
    /// A level.  `Level' Term` upstream.
    LevelId
}

/// A `Dom<_>` record in the side arena.  Domains are common in telescopes but
/// cold on the reduction path, so they live outside the 20-byte hot array.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct DomId(pub u32);

impl DomId {
    /// Is this handle into the scratch arena?
    #[inline]
    #[must_use]
    pub fn is_scratch(self) -> bool {
        self.0 & SCRATCH_BIT != 0
    }

    /// The handle an `A.ProblemEq` carries, read back as a domain handle.
    /// See [`TermId::from_abstract`].
    #[must_use]
    pub fn from_abstract(i: agda_syntax::abstract_syntax::InternalDomId) -> DomId {
        DomId(i.0)
    }

    /// The inverse of [`DomId::from_abstract`].
    #[must_use]
    pub fn to_abstract(self) -> agda_syntax::abstract_syntax::InternalDomId {
        agda_syntax::abstract_syntax::InternalDomId(self.0)
    }
}

/// An interned `QName`: the four-byte handle by which the internal syntax
/// names a definition, a constructor or a projection.  Resolved through
/// [`QNames::qname`].
///
/// # Deviation from the Haskell original
///
/// Upstream's `Term` carries `Agda.Syntax.Abstract.Name.QName` — a
/// `ModuleName` and a `Name` — by value.  Ported faithfully, that record is
/// 320 bytes: a `Name` embeds two whole concrete names and a `Fixity'`, and
/// scope checking and printing need all of it.  Shrinking it would cost the
/// front end more than it saves the back end, so the two layers keep the
/// representation each needs and the type checker interns instead.
///
/// Interning is exact rather than approximate, because upstream's `Eq QName`
/// already looks only at the `NameId`: two `QName`s are equal exactly when
/// they denote the same definition, so equal names always get the same id and
/// `==` on ids *is* upstream's `==` on names — one integer compare in the hot
/// path of every `Def`/`Con`/`Proj` comparison.
///
/// One caveat: [`Ord`] here is the order names were first interned in, not
/// upstream's order by `NameId`.  That is fine for the canonical forms that
/// need only *a* total order ([`BlockerSet`], sorted branch tables), but
/// anything reporting names in a user-visible order must resolve through
/// [`QNames::qname`] and compare the records.
///
/// # The occurrence's spelling
///
/// Upstream's `QName` also carries the `nameConcrete` of *its occurrence*:
/// `resolveName'` (`Scope/Monad.hs:397-399`, `updateConcreteName`) and an
/// import directive's `renaming` (`Scope/Monad.hs:958`) set it to what was
/// written, and it travels with the name through `Def`, `Proj` and
/// `LitQName` into every term built from it.  `pickName`
/// (`TypeChecking/Unquote.hs:201-216`) reads it.  `Eq QName` ignores it.
///
/// So a handle is `index | spelling << 25`: the low [`QNameId::INDEX_BITS`]
/// bits name the table entry, the next seven say which spelling this
/// occurrence had ([`QNames::occurrence_spelling`]): `0` the entry's own
/// (`QName::name.concrete` as stored), `1..=126` one of the entry's
/// recorded respellings, [`QNameId::SPELLING_UNKNOWN`] a spelling this run
/// cannot know (an interface image collapsed it).  `Eq`, `Hash` and `Ord`
/// look at the index alone, as upstream's look at the `NameId` alone; the
/// node and spine interners compare the raw word, so two occurrences of one
/// name with two spellings are two nodes, as they are two values upstream.
#[derive(Clone, Copy, Debug)]
pub struct QNameId(pub u32);

impl QNameId {
    /// How many low bits name the table entry.
    pub const INDEX_BITS: u32 = 25;
    /// The entry bits.
    pub const INDEX_MASK: u32 = (1 << Self::INDEX_BITS) - 1;
    /// The spelling of an occurrence whose spelling is not known.
    pub const SPELLING_UNKNOWN: u32 = 0x7f;
    /// The first spelling slot of an occurrence read from an interface
    /// image ([`QNames::intern_decoded`]): slots `IMAGE_SLOT_BASE..
    /// SPELLING_UNKNOWN` are numbered per name for the whole process, so a
    /// decoded node means the same spelling in every `-j` worker's state;
    /// slots `1..IMAGE_SLOT_BASE` are a state's own, one per spelling of one
    /// module's check.
    pub const IMAGE_SLOT_BASE: u32 = 96;
    /// The table entry.
    #[inline]
    #[must_use]
    pub fn index(self) -> u32 {
        self.0 & Self::INDEX_MASK
    }
    /// Which spelling this occurrence had; see the type's documentation.
    #[inline]
    #[must_use]
    pub fn spelling(self) -> u32 {
        (self.0 >> Self::INDEX_BITS) & 0x7f
    }
    /// The same name with the entry's own spelling.
    #[inline]
    #[must_use]
    pub fn unspelled(self) -> QNameId {
        QNameId(self.index())
    }
    /// The same name with spelling `s`.
    #[inline]
    #[must_use]
    pub fn with_spelling(self, s: u32) -> QNameId {
        debug_assert!(s <= Self::SPELLING_UNKNOWN);
        QNameId(self.index() | (s << Self::INDEX_BITS))
    }
    /// Equal as names *and* as spellings: what hash-consing compares.
    #[inline]
    #[must_use]
    pub fn same_occurrence(self, o: QNameId) -> bool {
        self.0 == o.0
    }
}

impl PartialEq for QNameId {
    #[inline]
    fn eq(&self, o: &QNameId) -> bool {
        self.index() == o.index()
    }
}
impl Eq for QNameId {}
impl std::hash::Hash for QNameId {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.index().hash(h);
    }
}
impl PartialOrd for QNameId {
    #[inline]
    fn partial_cmp(&self, o: &QNameId) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for QNameId {
    #[inline]
    fn cmp(&self, o: &QNameId) -> std::cmp::Ordering {
        self.index().cmp(&o.index())
    }
}

/// An interned `ConHead`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConHeadId(pub u32);

/// An interned `Literal`.
///
/// A natural number below [`LIT_IMM_BIT`] is *immediate*: the id is
/// `LIT_IMM_BIT | n` and no table entry exists (see
/// [`Terms::intern_literal`]).  Every other literal indexes the table with
/// its low [`LitId::INDEX_BITS`] bits.
///
/// A `LitQName`'s handle also carries the spelling of the occurrence it was
/// made from, in bits 24..31, as a [`QNameId`] does (see there): upstream's
/// `LitQName x` holds `x` with its `nameConcrete`, which `pickName` reads
/// once `x` heads a reflected `def`.  `Eq`, `Hash` and `Ord` ignore it, so
/// `LitId` equality is still `Literal` equality (`Case::lit_branch` looks
/// keys up by id); a node stores the raw word.
#[derive(Clone, Copy, Debug)]
pub struct LitId(pub u32);

impl LitId {
    /// How many low bits of a table literal's handle index the table.
    pub const INDEX_BITS: u32 = 24;
    /// The identity bits: the whole word for an immediate natural, the
    /// index for a table literal.
    #[inline]
    #[must_use]
    pub fn key(self) -> u32 {
        if self.0 & LIT_IMM_BIT != 0 {
            self.0
        } else {
            self.0 & ((1 << Self::INDEX_BITS) - 1)
        }
    }
    /// A `LitQName`'s occurrence spelling ([`QNameId::spelling`]); `0` for
    /// every other literal.
    #[inline]
    #[must_use]
    pub fn spelling(self) -> u32 {
        if self.0 & LIT_IMM_BIT != 0 {
            0
        } else {
            (self.0 >> Self::INDEX_BITS) & 0x7f
        }
    }
    /// The same literal with spelling `s` (a table literal only).
    #[inline]
    #[must_use]
    pub fn with_spelling(self, s: u32) -> LitId {
        debug_assert!(self.0 & LIT_IMM_BIT == 0 && s <= QNameId::SPELLING_UNKNOWN);
        LitId(self.key() | (s << Self::INDEX_BITS))
    }
}

impl PartialEq for LitId {
    #[inline]
    fn eq(&self, o: &LitId) -> bool {
        self.key() == o.key()
    }
}
impl Eq for LitId {}
impl std::hash::Hash for LitId {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, h: &mut H) {
        self.key().hash(h);
    }
}
impl PartialOrd for LitId {
    #[inline]
    fn partial_cmp(&self, o: &LitId) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl Ord for LitId {
    #[inline]
    fn cmp(&self, o: &LitId) -> std::cmp::Ordering {
        self.key().cmp(&o.key())
    }
}

/// The tag of an immediate natural-number [`LitId`].
pub const LIT_IMM_BIT: u32 = 1 << 31;

/// An interned `ArgInfo`.  A whole development has a few dozen distinct values,
/// so this is 4 bytes with full fidelity and near-perfect deduplication.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ArgInfoId(pub u32);

/// An interned `Maybe NamedName`; `NamedNameId::NONE` is `Nothing`.
///
/// # Deviation from the Haskell original
///
/// `NamedName = WithOrigin (Ranged ArgName)` carries a [`Range`] (32 bytes).
/// Storing one in every `Dom` would cost more than the `Dom` itself, and the
/// overwhelming majority of domains are unnamed.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct NamedNameId(pub u32);

/// An interned `PatternInfo`.  `defaultPatternInfo` dominates.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct PatternInfoId(pub u32);

impl PatternInfoId {
    /// `defaultPatternInfo` — `PatOSystem` with no as-names.
    ///
    /// Slot 0 is seeded with it by [`Terms::new`], so this handle is valid in
    /// every `Terms` and needs no interning step.  Every hand-built pattern in
    /// the port already writes `PatternInfoId(0)` meaning exactly this; the
    /// constant gives that literal a name and pins the invariant.
    pub const DEFAULT: PatternInfoId = PatternInfoId(0);
}

/// The process-wide tables behind [`ArgInfoId`], [`NamedNameId`] and
/// [`PatternInfoId`]: one id space for every [`Terms`] of the process, so
/// that a handle means the same value in every `-j` worker's state (the
/// first stage of sharing decoded interfaces between workers, as upstream's
/// `workerModules` does, `Interaction/Imports.hs:498`).
///
/// A state still keeps its own copy of each value it interned, indexed by
/// the global id ([`Terms::arg_info`] and friends read it): the tables'
/// equalities ignore ranges (`Relevance`'s and `RewriteAnn`'s origins,
/// `Ranged`'s range), and a state must read back the range it interned
/// first, not whichever another worker interned first.  The global
/// representative is read only for an id the state never interned.
mod global_ids {
    use super::{ArgInfo, NamedName, PatternInfo};
    use agda_utils::global_table::GlobalTable;
    use std::sync::OnceLock;

    /// `ArgInfo` is `Eq` but not `Hash`, and a development has a few dozen
    /// distinct ones: one bucket, scanned (as `Terms::intern_arg_info`'s
    /// own table always was).  Slot 0 is `defaultArgInfo`.
    pub(super) fn arg_infos() -> &'static GlobalTable<ArgInfo> {
        static T: OnceLock<GlobalTable<ArgInfo>> = OnceLock::new();
        T.get_or_init(|| {
            let t = GlobalTable::new();
            let z = t.intern(&agda_syntax::common::default_arg_info(), 0);
            debug_assert_eq!(z, 0);
            t
        })
    }

    /// The process-wide [`super::QNameId`] index of each name, by its
    /// `NameId` (upstream's `Eq QName`).  Only the key is global: the
    /// record a state reads back (its spelling, fixity and binding site) is
    /// the state's own, [`super::QNames::names`], which an entry's reopening
    /// replaces.
    pub(super) fn qname_ids() -> &'static GlobalTable<agda_syntax::abstract_syntax::name::NameId> {
        static T: OnceLock<GlobalTable<agda_syntax::abstract_syntax::name::NameId>> = OnceLock::new();
        T.get_or_init(GlobalTable::new)
    }

    /// The process-wide [`super::ConHeadId`] of each constructor, by its
    /// name's [`super::QNameId`] index (`ConHead`'s `Eq` is by `conName`).
    /// Only the key is global, as for [`qname_ids`].
    pub(super) fn con_head_ids() -> &'static GlobalTable<u32> {
        static T: OnceLock<GlobalTable<u32>> = OnceLock::new();
        T.get_or_init(GlobalTable::new)
    }

    /// The image spelling slots of each name, by [`super::QNameId`] index
    /// ([`super::QNameId::IMAGE_SLOT_BASE`]): slot `IMAGE_SLOT_BASE + k` is
    /// the `k`-th text an image read in this process held for the name.
    #[allow(clippy::type_complexity)]
    pub(super) fn image_spellings(
    ) -> &'static std::sync::Mutex<rustc_hash::FxHashMap<u32, Vec<&'static agda_syntax::concrete::name::Name>>> {
        static T: OnceLock<std::sync::Mutex<rustc_hash::FxHashMap<u32, Vec<&'static agda_syntax::concrete::name::Name>>>> =
            OnceLock::new();
        T.get_or_init(Default::default)
    }

    /// The metas read from interface images ([`super::MetaIds::intern_image`]).
    pub(super) fn image_metas() -> &'static GlobalTable<agda_syntax::common::MetaId> {
        static T: OnceLock<GlobalTable<agda_syntax::common::MetaId>> = OnceLock::new();
        T.get_or_init(GlobalTable::new)
    }

    /// The table literals ([`super::LitId`]), hashed by
    /// `Terms::intern_literal`'s `lit_hash`.
    pub(super) fn literals() -> &'static GlobalTable<agda_syntax::literal::Literal> {
        static T: OnceLock<GlobalTable<agda_syntax::literal::Literal>> = OnceLock::new();
        T.get_or_init(GlobalTable::new)
    }

    /// Slot 0 is `Nothing`, [`super::NamedNameId::NONE`].
    pub(super) fn named_names() -> &'static GlobalTable<Option<NamedName>> {
        static T: OnceLock<GlobalTable<Option<NamedName>>> = OnceLock::new();
        T.get_or_init(|| {
            let t = GlobalTable::new();
            let z = t.intern(&None, fx(&None::<NamedName>));
            debug_assert_eq!(z, 0);
            t
        })
    }

    /// Slot 0 is `defaultPatternInfo`, [`super::PatternInfoId::DEFAULT`].
    pub(super) fn pattern_infos() -> &'static GlobalTable<PatternInfo> {
        static T: OnceLock<GlobalTable<PatternInfo>> = OnceLock::new();
        T.get_or_init(|| {
            let t = GlobalTable::new();
            let d = PatternInfo::default();
            let z = t.intern(&d, fx(&d));
            debug_assert_eq!(z, 0);
            t
        })
    }

    /// A state's copy of a value at its global id, growing the sparse view.
    pub(super) fn put_local<T>(v: &mut Vec<Option<T>>, id: u32, x: T) {
        let i = id as usize;
        if v.len() <= i {
            v.resize_with(i + 1, || None);
        }
        debug_assert!(v[i].is_none(), "a state interned one class twice");
        v[i] = Some(x);
    }

    /// [`super::Terms::arg_info`] of an id the state never interned.
    #[cold]
    #[inline(never)]
    #[track_caller]
    pub(super) fn global_arg_info(i: super::ArgInfoId) -> &'static ArgInfo {
        arg_infos().get(i.0).unwrap_or_else(|| panic!("ArgInfoId {} was never interned", i.0))
    }

    pub(super) fn fx<T: std::hash::Hash>(v: &T) -> u64 {
        use std::hash::Hasher;
        let mut h = rustc_hash::FxHasher::default();
        v.hash(&mut h);
        h.finish()
    }
}

/// A substitution node.  [`SubstId::ID`] is `IdS`, so "no substitution" is free
/// and the `applySubst IdS t = t` short-circuit is one comparison.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubstId(pub u32);

/// An interned `MetaId`: the four-byte handle a `MetaV`/`MetaS` node stores.
///
/// # Deviation from the Haskell original
///
/// The design assumes metas
/// are named by a dense `u32`, which is what makes them a node field and the
/// meta store a `Vec`.  `agda_syntax::common::MetaId`, however, is the
/// faithful port of upstream's `MetaId { metaId :: !Word64, metaModule ::
/// !ModuleNameHash }` — twelve bytes of payload, dense only *within* one
/// module, as the `local`/`remote` split requires.  A `u32` node
/// field cannot round-trip that.
///
/// So `MetaId` is interned, in the same way and for the same reason as
/// [`QNameId`]: the node holds a [`MetaIdx`], [`MetaIds`] holds the record,
/// and [`Terms::term`] resolves one to the other so that the *view* still
/// carries upstream's `MetaId`.  Blockers, the meta store and everything else
/// outside the arena keep using `MetaId` and are unaffected, which also keeps
/// `Ord` on metas upstream's order rather than interning order.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct MetaIdx(pub u32);

impl MetaIdx {
    /// The process-wide range: metas read from interface images
    /// ([`MetaIds::intern_image`]).
    pub const IMAGE_BIT: u32 = 1 << 31;
}

/// [`MetaIds::meta_id`] of a handle in the image range.
#[cold]
#[inline(never)]
#[track_caller]
fn image_meta(idx: MetaIdx) -> MetaId {
    *global_ids::image_metas()
        .get(idx.0 & !MetaIdx::IMAGE_BIT)
        .unwrap_or_else(|| panic!("image MetaIdx {} was never interned", idx.0 & !MetaIdx::IMAGE_BIT))
}

impl NamedNameId {
    /// `Nothing`.
    pub const NONE: NamedNameId = NamedNameId(0);
    #[inline]
    pub fn is_none(self) -> bool {
        self.0 == 0
    }
}

impl SubstId {
    /// `IdS`.
    pub const ID: SubstId = SubstId(0);
}

/// A contiguous run of terms in the arena's term slab, used by [`Subst::Cons`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TermSlice {
    pub start: u32,
    pub len: u32,
}

/* -------------------------------------------------------------------------- */
/* The name table                                                             */
/* -------------------------------------------------------------------------- */

/// The name table: [`QNameId`] to `QName` and back.
///
/// This is the type checker's interning layer for names.  It is a field of [`Terms`] (and
/// so, transitively, of `TCState`), reached through [`Terms::qname`] and
/// [`Terms::intern_qname`].
///
/// Unlike the term arena this table has no scratch tier and is never
/// truncated: a name interned once is interned for the life of the process,
/// which is what makes a [`QNameId`] safe to store in long-lived state and in
/// an interface image.  It is also small — one entry per *definition* in the
/// development, not per node — so it is not the permanent leak a global intern
/// table would be for terms.
///
/// A future serialiser writes `names` out as the "name tables" part of the
/// interface image and rebuilds `ids` on load.
pub struct QNames {
    /// id to name, this state's record of each name it interned, at the
    /// name's process-wide index ([`global_ids::qname_ids`]); `None` for
    /// the indices it has not interned.  Append-only.
    names: Vec<Option<QName>>,
    /// The indices of `names` this state holds, in interning order: what
    /// [`QNames::len`] counts and [`QNames::forget_module_since`]'s mark
    /// indexes.
    order: Vec<u32>,
    /// name to id.
    ///
    /// Keyed on `NameId`, not on `QName`.  `QName`'s `Hash` and `Eq` already
    /// delegate to `Name`, which hashes and compares `self.id` alone, so this
    /// is the *same* map — but a `QName` key would store a second copy of the
    /// whole 320-byte record (a `ModuleName` plus a `Name`, each embedding two
    /// concrete names by value) for every definition in the development.  On a
    /// stdlib-sized development that is tens of megabytes and a deep clone per
    /// intern, both for nothing.
    ids: FxHashMap<NameId, QNameId>,
    /// The respellings of each entry that some occurrence was interned with,
    /// each with the module whose check interned it (its epoch,
    /// [`QNames::begin_module`]): spelling `k` of entry `i`
    /// ([`QNameId::spelling`]) is `spellings[i][k - 1]`.  One spelling
    /// written in two modules is two slots, so a handle says which module's
    /// occurrence it is ([`QNames::occurrence_spelling`]).  Sparse: only
    /// names an import directive renamed.
    spellings: FxHashMap<u32, Vec<(agda_syntax::concrete::name::Name, u32)>>,
    /// Which modules' checks met an occurrence of an entry spelled otherwise
    /// than the entry, by epoch ([`QNames::begin_module`]);
    /// [`QNames::IMAGE_EPOCH`] for "an interface image said so"
    /// ([`QNames::mark_spelled_in_image`]).  See
    /// [`QNames::occurrence_spelling`] for why this is needed.
    spelled_by: FxHashMap<u32, smallvec::SmallVec<[u32; 2]>>,
    /// The module being checked, counted from 0 for the first one of the
    /// run.
    epoch: u32,
    /// Entries whose record is to be replaced by the next name interned
    /// for them ([`QNames::forget_module_since`]).
    reopened: rustc_hash::FxHashSet<u32>,
    /// The image spelling slots ([`QNameId::IMAGE_SLOT_BASE`]) this state
    /// met, by entry: slot and text, a copy of what
    /// [`global_ids::image_spellings`] numbered.
    image_spellings: FxHashMap<u32, smallvec::SmallVec<[(u32, &'static agda_syntax::concrete::name::Name); 1]>>,
}

impl Default for QNames {
    fn default() -> Self {
        QNames::new()
    }
}

impl QNames {
    /// An empty table.
    pub fn new() -> QNames {
        QNames {
            names: Vec::new(),
            order: Vec::new(),
            ids: FxHashMap::default(),
            spellings: FxHashMap::default(),
            spelled_by: FxHashMap::default(),
            epoch: 0,
            reopened: rustc_hash::FxHashSet::default(),
            image_spellings: FxHashMap::default(),
        }
    }

    /// The module being checked is taken back out of the state, to be
    /// installed from its image (`TCState::restore_module_checkpoint`):
    /// forget what its check told this table, so that the names are known
    /// as they would be had only the image been read.  Its respellings and
    /// "spelled otherwise" marks go, and the entries first interned since
    /// `mark` take the record of the next name interned for them (the
    /// image's) instead of the one the check interned.  Handles stay valid:
    /// an entry keeps its index and its identity (`NameId`).
    pub fn forget_module_since(&mut self, mark: usize) {
        let e = self.epoch;
        for v in self.spellings.values_mut() {
            while v.last().is_some_and(|(_, x)| *x == e) {
                v.pop();
            }
        }
        self.spellings.retain(|_, v| !v.is_empty());
        for v in self.spelled_by.values_mut() {
            v.retain(|x| *x != e);
        }
        self.spelled_by.retain(|_, v| !v.is_empty());
        for k in mark..self.order.len() {
            let i = self.order[k];
            self.spellings.remove(&i);
            self.image_spellings.remove(&i);
            self.spelled_by.remove(&i);
            self.reopened.insert(i);
        }
    }

    /// A reopened entry ([`QNames::forget_module_since`]) takes `q`'s record.
    fn reopen(&mut self, id: QNameId, q: &QName) -> bool {
        if !self.reopened.is_empty() && self.reopened.remove(&id.index()) {
            self.names[id.index() as usize] = Some(q.clone());
            return true;
        }
        false
    }

    /// The epoch [`QNames::mark_spelled_in_image`] records.
    pub const IMAGE_EPOCH: u32 = u32::MAX;

    /// A module's check starts: occurrences interned from here on belong
    /// to it.
    pub fn begin_module(&mut self) {
        self.epoch += 1;
        debug_assert!(self.epoch != Self::IMAGE_EPOCH);
    }

    fn note_spelled(&mut self, index: u32, epoch: u32) {
        let v = self.spelled_by.entry(index).or_default();
        if !v.contains(&epoch) {
            v.push(epoch);
        }
    }

    /// The process-wide image slot of spelling `c` of entry `index`
    /// ([`QNameId::IMAGE_SLOT_BASE`]), or [`QNameId::SPELLING_UNKNOWN`]
    /// once the name has more image spellings than slots.
    fn image_slot(&mut self, index: u32, c: &agda_syntax::concrete::name::Name) -> u32 {
        if let Some(&(s, _)) = self.image_spellings.get(&index).and_then(|v| v.iter().find(|(_, x)| *x == c)) {
            return s;
        }
        let (s, text) = {
            let mut g = global_ids::image_spellings().lock().unwrap_or_else(std::sync::PoisonError::into_inner);
            let v = g.entry(index).or_default();
            match v.iter().position(|x| *x == c) {
                Some(k) => (QNameId::IMAGE_SLOT_BASE + k as u32, v[k]),
                None if (v.len() as u32) < QNameId::SPELLING_UNKNOWN - QNameId::IMAGE_SLOT_BASE => {
                    let leaked: &'static agda_syntax::concrete::name::Name = Box::leak(Box::new(c.clone()));
                    v.push(leaked);
                    (QNameId::IMAGE_SLOT_BASE + v.len() as u32 - 1, leaked)
                }
                // A spelling this run does not keep: `pickName` refuses.
                None => return QNameId::SPELLING_UNKNOWN,
            }
        };
        self.image_spellings.entry(index).or_default().push((s, text));
        s
    }

    /// The text of image slot `s` of entry `index`: this state's copy, or
    /// the process-wide one for a slot another state numbered.
    fn image_text(&self, index: u32, s: u32) -> Option<&agda_syntax::concrete::name::Name> {
        if let Some(&(_, c)) = self.image_spellings.get(&index).and_then(|v| v.iter().find(|(k, _)| *k == s)) {
            return Some(c);
        }
        let g = global_ids::image_spellings().lock().unwrap_or_else(std::sync::PoisonError::into_inner);
        g.get(&index).and_then(|v| v.get((s - QNameId::IMAGE_SLOT_BASE) as usize)).copied()
    }

    /// An interface image read says that the occurrences of `id` in it
    /// were not all spelled as its entry (`ARENA_QNAMES`).
    pub fn mark_spelled_in_image(&mut self, id: QNameId) {
        self.note_spelled(id.index(), Self::IMAGE_EPOCH);
    }

    /// Intern a name. Idempotent: equal names always get the same entry.
    ///
    /// Takes `q` by value and never clones it.
    ///
    /// An entry stores one `nameConcrete`: the spelling it was first
    /// interned with, which is its definition's.  Upstream's `QName` carries
    /// the spelling of *its occurrence* instead: `resolveName'`
    /// (`Scope/Monad.hs:397-399`, `updateConcreteName`) and an import
    /// directive's `renaming` (`Scope/Monad.hs:958`) overwrite
    /// `nameConcrete` with what was written, while the names a definition
    /// stores (`recFields`, say) keep the defining spelling.
    ///
    /// The stored spelling therefore never changes.  Record expressions and
    /// record patterns match the fields the user wrote against it
    /// (`rules/record.rs`, `rules/lhs.rs`), so `record { _≈_ = … }` must
    /// still find the field after `renaming (_≈_ to _~_)`.  The
    /// occurrence's spelling rides on the handle instead ([`QNameId`]'s
    /// spelling bits), and [`QNames::occurrence_spelling`] reads it back.
    pub fn intern(&mut self, q: QName) -> QNameId {
        let epoch = self.epoch;
        self.intern_at(q, epoch)
    }

    /// [`QNames::intern`] for an occurrence read from an interface image:
    /// it carries the spelling the image stores for the name, as upstream's
    /// decoded `QName` carries its `nameConcrete`, under
    /// [`QNames::IMAGE_EPOCH`] rather than the epoch of whichever module's
    /// turn it is.  One slot per spelling then serves every image read, so
    /// a name respelled by many modules (the standard library's `ℕ` for
    /// `Nat`) does not run out of slots and fall back to the entry's own
    /// spelling, which made what an importer's image stores depend on what
    /// else the process had read.  `occurrence_spelling` answers `None`
    /// for it, as for any occurrence not of the module being checked.
    pub fn intern_decoded(&mut self, q: QName) -> QNameId {
        self.intern_at(q, Self::IMAGE_EPOCH)
    }

    fn intern_at(&mut self, q: QName, epoch: u32) -> QNameId {
        if let Some(&id) = self.ids.get(&q.name.id) {
            if self.reopen(id, &q) {
                return id;
            }
            let stored = &self.qname(id).name.concrete;
            if q.name.concrete == *stored {
                return id;
            }
            self.note_spelled(id.index(), epoch);
            if epoch == Self::IMAGE_EPOCH {
                return id.with_spelling(self.image_slot(id.index(), &q.name.concrete));
            }
            let v = self.spellings.entry(id.index()).or_default();
            if let Some(k) = v
                .iter()
                .position(|(c, e)| *e == epoch && *c == q.name.concrete)
            {
                return id.with_spelling(k as u32 + 1);
            }
            if v.len() + 1 >= QNameId::IMAGE_SLOT_BASE as usize {
                // Out of spelling slots.  A slot is one spelling *of one
                // module's*, so a name respelled the same way in more than
                // 125 modules of a run (stdlib's `ℕ` for `Nat`) runs out.
                // Reuse a slot with the same text from another module: as
                // that module's occurrence, `occurrence_spelling` answers
                // `None` for it here, exactly as for an unknown spelling, so
                // `pickName` refuses as before; but the text is kept, which
                // the interface writer stores (`spelled_text`).  Otherwise
                // the stored spelling of a name depended on how many modules
                // the run had checked before (stdlib -j1 against -j4).
                if let Some(k) = v.iter().position(|(c, _)| *c == q.name.concrete) {
                    return id.with_spelling(k as u32 + 1);
                }
                // Or an image's slot with the same text, which is as good:
                // never the current module's occurrence either.
                if let Some(&(s, _)) = self
                    .image_spellings
                    .get(&id.index())
                    .and_then(|v| v.iter().find(|(_, c)| **c == q.name.concrete))
                {
                    return id.with_spelling(s);
                }
                // A spelling this run does not keep: `pickName` refuses.
                return id.with_spelling(QNameId::SPELLING_UNKNOWN);
            }
            v.push((q.name.concrete.clone(), epoch));
            return id.with_spelling(v.len() as u32);
        }
        let idx = global_ids::qname_ids().intern(&q.name.id, global_ids::fx(&q.name.id));
        assert!(idx < QNameId::INDEX_MASK, "name table exhausted");
        let id = QNameId(idx);
        self.ids.insert(q.name.id, id);
        put_local(&mut self.names, idx, q);
        self.order.push(idx);
        id
    }

    /// [`QNames::intern`] for the interface reader: the entry's spelling is
    /// not an occurrence, so the handle has the entry's own spelling.  The
    /// image says when the name's occurrences in it have a spelling this run
    /// cannot know (`serialise`, `ARENA_QNAMES`).
    pub fn intern_stored(&mut self, q: QName) -> QNameId {
        if let Some(&id) = self.ids.get(&q.name.id) {
            self.reopen(id, &q);
            return id;
        }
        self.intern(q)
    }

    /// The name behind a handle: the `qname()` accessor.  Printing,
    /// error reporting and signature lookup go through it.  This is the
    /// entry, with the defining spelling, whatever the handle's spelling.
    ///
    /// Panics if the handle was not produced by this table.
    #[inline]
    pub fn qname(&self, id: QNameId) -> &QName {
        match self.names.get(id.index() as usize) {
            Some(Some(q)) => q,
            _ => panic!("QNameId {} was never interned in this state", id.index()),
        }
    }

    /// [`Self::qname`], or `None` for a handle this table did not produce.
    #[inline]
    #[must_use]
    pub fn get(&self, id: QNameId) -> Option<&QName> {
        self.names.get(id.index() as usize).and_then(Option::as_ref)
    }

    /// The concrete name this occurrence was written with, whichever module
    /// interned it: what upstream's `QName` value carries in its
    /// `nameConcrete`.  The entry's own for spelling `0` and, as nothing
    /// better is known, for [`QNameId::SPELLING_UNKNOWN`].  For the
    /// interface writer, which stores one spelling per name; not for
    /// printing, which goes through [`Self::occurrence_spelling`].
    #[must_use]
    pub fn spelled_text(&self, id: QNameId) -> &agda_syntax::concrete::name::Name {
        let n = &self.qname(id).name;
        match id.spelling() {
            0 | QNameId::SPELLING_UNKNOWN => &n.concrete,
            k if k >= QNameId::IMAGE_SLOT_BASE => self.image_text(id.index(), k).unwrap_or(&n.concrete),
            k => self
                .spellings
                .get(&id.index())
                .and_then(|v| v.get(k as usize - 1))
                .map_or(&n.concrete, |(c, _)| c),
        }
    }

    /// `nameConcrete` of the occurrence behind a handle: what upstream's
    /// `prettyShow (qnameName q)` prints (`pickName`), asked while the
    /// current module ([`QNames::begin_module`]) is checked.
    ///
    /// Upstream reads an imported module's terms back from its interface,
    /// where every occurrence of a name has the spelling the serialiser met
    /// first for its `NameId` (`graph::SpelledTable`): agda 2.9.0 answers
    /// "n" for a type written `N₁.Hombre → Nat` in an imported module, cold
    /// or warm, and "h" in the module itself.  This run checks a cold import
    /// into the same arena, so `None`, "this run cannot know", when
    ///
    /// * the handle says so ([`QNameId::SPELLING_UNKNOWN`]: read from an
    ///   image that held another spelling of the name);
    /// * it is a respelling another module's check interned: that module's
    ///   own occurrence;
    /// * it has the entry's own spelling, and another module's check (or an
    ///   image read) met another spelling of the name: it may be an
    ///   occurrence in that module's terms;
    /// * the entry's own spelling is not its canonical one (a copy of a
    ///   renamed name), where which spelling upstream's occurrence carries
    ///   has not been worked out.
    pub fn occurrence_spelling(&self, id: QNameId) -> Option<&agda_syntax::concrete::name::Name> {
        let n = &self.qname(id).name;
        match id.spelling() {
            0 => {
                if let Some(es) = self.spelled_by.get(&id.index()) {
                    if es.iter().any(|&e| e != self.epoch) {
                        return None;
                    }
                }
                (n.concrete == n.canonical).then_some(&n.concrete)
            }
            QNameId::SPELLING_UNKNOWN => None,
            // An image's occurrence: never the current module's.
            k if k >= QNameId::IMAGE_SLOT_BASE => None,
            k => match self.spellings.get(&id.index()).and_then(|v| v.get(k as usize - 1)) {
                Some((c, e)) if *e == self.epoch => Some(c),
                _ => None,
            },
        }
    }


    /// The handle of an already-interned name, without interning it.
    #[inline]
    pub fn lookup(&self, q: &QName) -> Option<QNameId> {
        self.ids.get(&q.name.id).copied()
    }

    /// How many distinct names are interned.  Reported by the memory
    /// statistics as the intern-table size.
    #[inline]
    pub fn len(&self) -> usize {
        self.order.len()
    }

    /// Is the table empty?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.order.is_empty()
    }

    /// Every interned name, in handle order.
    pub fn iter(&self) -> impl Iterator<Item = (QNameId, &QName)> + '_ {
        self.names
            .iter()
            .enumerate()
            .filter_map(|(i, q)| Some((QNameId(i as u32), q.as_ref()?)))
    }
}

/* -------------------------------------------------------------------------- */
/* The meta table                                                             */
/* -------------------------------------------------------------------------- */

/// The meta table: [`MetaIdx`] to `MetaId` and back.
///
/// The same shape as [`QNames`], and for the same reason (see [`MetaIdx`]): a
/// `MetaId` does not fit in the four bytes a node field has.  It is likewise
/// never truncated, so a [`MetaIdx`] stays valid for the life of the process.
///
/// It is small — one entry per *metavariable ever mentioned in a stored term*,
/// not per node — and metas within a module are already dense, so in practice
/// the handle is nearly the module-local `metaId` with a compressed module
/// hash.
#[derive(Default)]
pub struct MetaIds {
    /// handle to meta; indexed by [`MetaIdx`], append-only.
    metas: Vec<MetaId>,
    /// meta to handle.
    ids: FxHashMap<MetaId, MetaIdx>,
}

impl MetaIds {
    /// An empty table.
    pub fn new() -> MetaIds {
        MetaIds::default()
    }

    /// Intern a meta.  Idempotent: equal `MetaId`s always get the same handle.
    pub fn intern(&mut self, m: MetaId) -> MetaIdx {
        if let Some(&idx) = self.ids.get(&m) {
            return idx;
        }
        let i = self.metas.len() as u32;
        assert!(i < MetaIdx::IMAGE_BIT, "meta table exhausted");
        let idx = MetaIdx(i);
        self.metas.push(m);
        self.ids.insert(m, idx);
        idx
    }

    /// The meta behind a handle.
    ///
    /// Panics if the handle was not produced by this table.
    #[inline]
    pub fn meta_id(&self, idx: MetaIdx) -> MetaId {
        if idx.0 & MetaIdx::IMAGE_BIT != 0 {
            return image_meta(idx);
        }
        self.metas[idx.0 as usize]
    }

    /// Intern a meta read from an interface image: a handle in the
    /// process-wide range ([`MetaIdx::IMAGE_BIT`]), so that a decoded node
    /// names the same meta in every `-j` worker's state.  A meta is a
    /// `MetaId` and nothing else, so the global table needs no per-state
    /// copy.  The state's own metas stay in its own dense range: they are
    /// made all the time and a process-wide table would keep every one.
    pub fn intern_image(&mut self, m: MetaId) -> MetaIdx {
        let i = global_ids::image_metas().intern(&m, global_ids::fx(&m));
        assert!(i < MetaIdx::IMAGE_BIT, "image meta table exhausted");
        MetaIdx(i | MetaIdx::IMAGE_BIT)
    }

    /// The handle of an already-interned meta, without interning it: the
    /// state's own if it has one, else the image range's.
    #[inline]
    pub fn lookup(&self, m: MetaId) -> Option<MetaIdx> {
        if let Some(&i) = self.ids.get(&m) {
            return Some(i);
        }
        global_ids::image_metas().lookup(&m, global_ids::fx(&m)).map(|i| MetaIdx(i | MetaIdx::IMAGE_BIT))
    }

    /// How many distinct metas are interned.
    #[inline]
    pub fn len(&self) -> usize {
        self.metas.len()
    }

    /// Is the table empty?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.metas.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* Function type domain                                                       */
/* -------------------------------------------------------------------------- */

/// `Dom' t e`: a function-type domain.
///
/// Upstream distinguishes `Dom` from `Arg` because an irrelevance annotation in
/// a function domain is not an irrelevant argument.  `Dom` is used in
/// [`Term::Pi`], in the context and in [`Telescope`].
///
/// `[cubical]` When `is_finite` is set for the domain of a `Pi`, elements are
/// compared by tabulating the domain type; only supported when the domain is
/// `primIsOne`, to obtain the correct equality for partial elements.
///
/// # Deviation from the Haskell original
///
/// Upstream is generic in the payload (`Dom' t e`), instantiated at both
/// `Dom Type` (in `Pi`) and `Dom' Term Term` (in `PiSort`).  Here one record
/// serves both: `sort` is `Some` exactly when the payload is a [`Type`].
#[derive(Clone, Copy, Debug)]
pub struct Dom {
    /// `domInfo`.
    pub info: ArgInfoId,
    /// `domName`, e.g. `x` in `{x = y : A} -> B`.
    pub name: NamedNameId,
    /// `domIsFinite`: is this a partial type (`true`) or a Pi type (`false`)?
    pub is_finite: bool,
    /// `domTactic`: `@tactic e`.
    pub tactic: Option<TermId>,
    /// The sort of [`Dom::value`], present iff the payload is a [`Type`].
    pub sort: Option<SortId>,
    /// `unDom`.
    pub value: TermId,
}

/// `LocalEquation' t`: an elaborated `@rewrite` equation.
#[derive(Clone, Debug)]
pub struct LocalEquation {
    /// `lEqContext`.
    pub context: Tele,
    /// `lEqLHS`.
    pub lhs: TermId,
    /// `lEqRHS`.
    pub rhs: TermId,
    /// `lEqType`.
    pub ty: Type,
}

/// `RewDom' t`: the `@rewrite` annotation on a function-type domain.
///
/// # Deviation from the Haskell original
///
/// Upstream this is a sixth `DomInfo` field, `domInfoRew :: Maybe (RewDom' t)`.
/// Here it lives in a **sparse side table** keyed by [`DomId`]
/// ([`Terms::dom_rew`]), for two reasons:
///
/// * `@rewrite` is an opt-in annotation, so the overwhelming majority of
///   domains do not have one.  A sixth field would cost four bytes in *every*
///   `Dom` — the record is 24 bytes and full — to represent something almost
///   always absent.  This is the same "big cold record referenced by identity"
///   treatment the interning layer gives `ArgInfo`, `Literal` and `ConHead`.
/// * It keeps `size_of::<Dom>() == 24`, which the node-size test pins.
///
/// Nothing is lost: the datum is present in every build, `Dom` still *has* an
/// `@rewrite` annotation as far as every caller is concerned, and no `#[cfg]`
/// is involved.  Whether a `@rewrite` domain may be *created* is
/// [`DialectPolicy::rewriting`](crate::dialect::DialectPolicy), not a feature.
#[derive(Clone, Debug)]
pub struct RewDom {
    /// `rewDomEq`: the elaborated equation.
    pub eq: LocalEquation,
    /// `rewDomRew`: the equation as a directed rewrite rule.
    ///
    /// `None` **iff invalidated by a substitution**, which is upstream's
    /// documented meaning and not merely "not computed yet": checking *against*
    /// a `@rewrite` domain with this absent is fine, but being *inside* a
    /// `@rewrite` context with it absent is an internal error.  See
    /// [`Terms::dom_rew_invalid`] and the propagation note on
    /// `substitute::apply_subst_dom`.
    pub rule: Option<RewriteRuleId>,
}

/// A directed rewrite rule, in `Signature`'s table.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct RewriteRuleId(pub u32);

impl Dom {
    /// The payload as a [`Type`].  Panics if this is a `Dom' Term Term`.
    #[inline]
    pub fn as_type(&self) -> Type {
        Type {
            sort: self.sort.expect("Dom does not carry a sort"),
            term: self.value,
        }
    }
}

/// Upstream's `Eq (Dom' t a)` ignores `Origin`, `FreeVariables` and the tactic.
/// Since [`ArgInfoId`] is canonically interned, comparing ids would *not*
/// reproduce that, so the comparison is written out.
impl PartialEq for Dom {
    fn eq(&self, other: &Self) -> bool {
        // `info` is compared through the interner by the caller
        // (`Terms::dom_eq`); this instance covers the structural fields only.
        self.name == other.name
            && self.is_finite == other.is_finite
            && self.sort == other.sort
            && self.value == other.value
    }
}

/* -------------------------------------------------------------------------- */
/* Constructor heads                                                          */
/* -------------------------------------------------------------------------- */

/// `ConHead`: a constructor together with the record fields it stores.
///
/// Keeping the field names here allows reduction of projection redexes outside
/// the type-checking monad, e.g. during substitution and application.
#[derive(Clone, Debug)]
pub struct ConHead {
    /// `conName`.
    pub name: QNameId,
    /// `conDataRecord`: data or record constructor?
    ///
    /// Upstream's field is the alias `type DataOrRecord = DataOrRecord'
    /// PatternOrCopattern`.  That alias collides with the base type's name in
    /// Rust and was dropped when `agda_syntax::common::record` was ported, so
    /// it is spelled out here.
    pub data_record: DataOrRecord<PatternOrCopattern>,
    /// `conInductive`: record constructors can be coinductive.
    pub inductive: Induction,
    /// `conFields`: the names of the record fields.  `Arg` is stored because the
    /// info in the constructor arguments might not be accurate, because of
    /// subtyping (issue #2170).
    pub fields: Box<[Arg<QNameId>]>,
}

/// Upstream compares and orders `ConHead` by `conName` alone.
impl PartialEq for ConHead {
    fn eq(&self, other: &Self) -> bool {
        self.name == other.name
    }
}
impl Eq for ConHead {}
impl PartialOrd for ConHead {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for ConHead {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.name.cmp(&other.name)
    }
}

/// `ConInfo`, an alias for `ConOrigin` upstream.
pub type ConInfo = ConOrigin;

/* -------------------------------------------------------------------------- */
/* Binders                                                                    */
/* -------------------------------------------------------------------------- */

/// `Abs` vs `NoAbs`.
///
/// `Abs`: the body has (at least) one free variable, and lives in the extended
/// context.  `NoAbs` is a pseudo-binder that introduces no variable; its body
/// lives in the *outer* context, so `NoAbs x b` is `Abs x (raise 1 b)`.  The
/// distinction is kept (as one flag bit) because it saves that raise.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum AbsKind {
    Abs,
    NoAbs,
}

/// `Abs a` / `NoAbs a`, flattened.
///
/// # Deviation from the Haskell original
///
/// Upstream `Abs` is a two-constructor sum, hence a separate heap object per
/// binder.  Here the discriminant is a flag bit and the name a 4-byte
/// [`Symbol`], both stored inline in the binding node.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Abs<A> {
    /// `absName`.
    pub name: Symbol,
    pub kind: AbsKind,
    /// `unAbs`.  Danger, as upstream: this does not shift variables.
    pub body: A,
}

impl<A> Abs<A> {
    pub fn abs(name: Symbol, body: A) -> Self {
        Abs {
            name,
            kind: AbsKind::Abs,
            body,
        }
    }
    pub fn no_abs(name: Symbol, body: A) -> Self {
        Abs {
            name,
            kind: AbsKind::NoAbs,
            body,
        }
    }
    pub fn is_no_abs(&self) -> bool {
        matches!(self.kind, AbsKind::NoAbs)
    }
}

/* -------------------------------------------------------------------------- */
/* Types                                                                      */
/* -------------------------------------------------------------------------- */

/// `El`: a term with a sort annotation.
///
/// # Deviation from the Haskell original
///
/// Not an arena node.  A `Type` is always consumed immediately by whatever
/// holds it, so an 8-byte `Copy` pair stored inline is strictly better than a
/// node plus an indirection.  Its two components are still shared.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Type {
    /// `_getSort`.
    pub sort: SortId,
    /// `unEl`.
    pub term: TermId,
}

/* -------------------------------------------------------------------------- */
/* Eliminations                                                               */
/* -------------------------------------------------------------------------- */

/// `Elim' a`: an elimination, subsuming application and projection.
///
/// 16 bytes, `Copy`, POD.  Spines are contiguous slices of these.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Elim {
    /// `Apply (Arg a)`.
    Apply(ArgInfoId, TermId),
    /// `Proj o f`: projection at a record projection name.
    Proj(ProjOrigin, QNameId),
    /// `IApply x y r`: path elimination; `x` and `y` are the endpoints.
    IApply(TermId, TermId, TermId),
}

impl Elim {
    /// `isApplyElim`.  As upstream, `IApply _ _ r` counts as applying `r`.
    pub fn is_apply(self) -> Option<TermId> {
        match self {
            Elim::Apply(_, t) => Some(t),
            Elim::IApply(_, _, r) => Some(r),
            Elim::Proj(..) => None,
        }
    }
    /// `isProperApplyElim`: the `Apply` variant only.
    pub fn is_proper_apply(self) -> bool {
        matches!(self, Elim::Apply(..))
    }
    /// `isProjElim`.
    pub fn is_proj(self) -> Option<(ProjOrigin, QNameId)> {
        match self {
            Elim::Proj(o, f) => Some((o, f)),
            _ => None,
        }
    }
}

/// A contiguous elimination spine in the arena's elim slab.
///
/// # Deviation from the Haskell original
///
/// `Elims = [Elim]` upstream: one cons cell (24 bytes) per elimination.  Here a
/// spine is `(start, len)` into a flat array, so the empty spine — by far the
/// most common, since every `Var i []` has one — costs nothing at all, and
/// `length`/indexing are O(1) rather than O(n).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct Elims {
    /// The slab index, with [`SCRATCH_BIT`] set for a scratch spine (see
    /// [`tag_start`]).  Nodes store the bare index.
    pub start: u32,
    pub len: u16,
}

impl Elims {
    /// The empty spine.
    pub const EMPTY: Elims = Elims { start: 0, len: 0 };

    pub fn is_empty(self) -> bool {
        self.len == 0
    }
    pub fn len(self) -> usize {
        self.len as usize
    }
}

/* -------------------------------------------------------------------------- */
/* Universes                                                                  */
/* -------------------------------------------------------------------------- */

/// `Univ`: the flavour of a standard universe.  Ordering `UProp < UType < USSet`
/// is significant, as upstream.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum Univ {
    /// Fibrant universe of propositions.
    UProp = 0,
    /// Fibrant universe.
    UType = 1,
    /// Non-fibrant universe.
    USSet = 2,
}

impl Univ {
    /// `univUniv`: the successor universe type of a universe.
    pub fn univ_univ(self) -> Univ {
        match self {
            Univ::UProp | Univ::UType => Univ::UType,
            Univ::USSet => Univ::USSet,
        }
    }
    /// `funUniv`: the universe of a function space.
    pub fn fun_univ(self, cod: Univ) -> Univ {
        if self == Univ::USSet || cod == Univ::USSet {
            Univ::USSet
        } else {
            cod
        }
    }
}

/// `IsFibrant`.  Ordering `IsFibrant < IsStrict` is significant.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum IsFibrant {
    IsFibrant,
    IsStrict,
}

/// `UnivSize`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum UnivSize {
    /// `Prop/Set/SSet l`.
    USmall,
    /// `(Prop/Set/SSet)omega_i`.
    ULarge,
}

/* -------------------------------------------------------------------------- */
/* The node                                                                   */
/* -------------------------------------------------------------------------- */

/// The tag of an arena [`Node`].
///
/// Terms, sorts and levels share one node array and one intern table: they are
/// mutually recursive (`Sort' t` contains `Term`s, `Term` contains `Sort`s), so
/// splitting them would buy nothing and cost a second allocator, a second
/// intern table and a second free-variable pass.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum NodeTag {
    // Term
    Var,
    Lam,
    Lit,
    Def,
    Con,
    Pi,
    Sort,
    Level,
    MetaV,
    DontCare,
    Dummy,
    // Sort' t
    Univ,
    Inf,
    SizeUniv,
    LockUniv,
    LevelUniv,
    IntervalUniv,
    PiSort,
    FunSort,
    UnivSort,
    MetaS,
    DefS,
    DummyS,
    // Level' t
    Max,
    // A pending substitution: `applySubst rho body`, upstream's thunk.
    // Scratch only; see [`Terms::force`].
    Deferred,
}

impl NodeTag {
    /// Is this the tag of a `Sort'` node?
    #[inline]
    pub(crate) fn is_sort(self) -> bool {
        matches!(
            self,
            NodeTag::Univ
                | NodeTag::Inf
                | NodeTag::SizeUniv
                | NodeTag::LockUniv
                | NodeTag::LevelUniv
                | NodeTag::IntervalUniv
                | NodeTag::PiSort
                | NodeTag::FunSort
                | NodeTag::UnivSort
                | NodeTag::MetaS
                | NodeTag::DefS
                | NodeTag::DummyS
        )
    }
}

/// A packed arena node: 20 bytes, `#[repr(C)]`, plain old data.
///
/// Four `u32` payload slots plus a four-byte header.  Being POD is what makes
/// the arena serialisable and memory-mappable without a decode pass.
/// Being uniform is what makes indices
/// work and removes the per-object allocator header.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: NodeTag,
    /// Per-tag bits: `NoAbs` for binders, [`ConInfo`] for `Con`, [`Univ`] for
    /// `Univ`/`Inf`, "is `DummyBrave`" for `Dummy`.
    pub flags: u8,
    /// Spine or level-summand count, where the tag has one.
    pub len: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

/* -------------------------------------------------------------------------- */
/* Views                                                                      */
/* -------------------------------------------------------------------------- */

/// `Term`: raw values.
///
/// `Def` is used for both defined and undefined constants; assume there is a
/// type declaration and a definition for every constant, even if the definition
/// is an empty list of clauses.
///
/// This is the *view* of an arena node: obtain one with [`Terms::term`].  The
/// stored form is a [`Node`]; the spine of a `Var`/`Def`/`Con`/`MetaV`/`Dummy`
/// is an [`Elims`] handle, read back with [`Terms::elims`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Term {
    /// `x es`, neutral.
    Var(u32, Elims),
    /// Terms are beta normal.  Relevance is ignored.
    Lam(ArgInfoId, Abs<TermId>),
    Lit(LitId),
    /// `f es`, possibly a delta/iota redex.
    Def(QNameId, Elims),
    /// `c es` or `record { fs = es }`.  The spine allows only `Apply` and
    /// `IApply` eliminations, and `IApply` only for data constructors.
    Con(ConHeadId, ConInfo, Elims),
    /// Dependent or non-dependent function space.
    Pi(DomId, Abs<Type>),
    Sort(SortId),
    Level(LevelId),
    MetaV(MetaId, Elims),
    /// Irrelevant stuff in relevant position, created in an irrelevant context:
    /// an internal version of the irrelevance axiom `.irrAx : .A -> A`.
    DontCare(TermId),
    /// A (part of a) term used only for internal purposes.  The eliminations
    /// accumulate in case a dummy is applied to more of them; they never affect
    /// type checking and syntactic checks are free to ignore them.
    Dummy(DummyKind, Elims),
}

/// `DummyTermKind`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DummyKind {
    /// `DummyNamed`: the symbol describes where the term was generated.  It
    /// should not be used to convey actual information.
    DummyNamed(Symbol),
    /// `DummyBrave`: collects applications to a `BraveTerm`.
    DummyBrave(TermId),
}

/// `Sort' t`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Sort {
    /// `Prop l`, `Set l`, `SSet l`.  The pattern synonyms `Prop`/`Type`/`SSet`
    /// are [`Sort::prop`], [`Sort::set`], [`Sort::sset`].
    Univ(Univ, LevelId),
    /// `Propomega_i`, `(S)Setomega_i`.
    Inf(Univ, u32),
    /// `SizeUniv`, inhabited by `Size`.
    SizeUniv,
    /// `LockUniv`, a sort for locks.
    LockUniv,
    /// `LevelUniv`, inhabited by `Level`.  Reduces to `Set 0` without
    /// `--level-universe`.
    LevelUniv,
    /// `IntervalUniv`, inhabited by the cubical interval.
    IntervalUniv,
    /// The sort of a Pi type.
    PiSort(DomId, SortId, Abs<SortId>),
    /// The sort of a non-dependent function type.
    FunSort(SortId, SortId),
    /// The sort of another sort.
    UnivSort(SortId),
    MetaS(MetaId, Elims),
    /// A postulated sort.
    DefS(QNameId, Elims),
    /// Replaces the abuse of `Prop` for a dummy sort.
    DummyS(Symbol),
}

impl Sort {
    /// `pattern Prop l = Univ UProp l`.
    pub fn prop(l: LevelId) -> Sort {
        Sort::Univ(Univ::UProp, l)
    }
    /// `pattern Type l = Univ UType l`.
    pub fn set(l: LevelId) -> Sort {
        Sort::Univ(Univ::UType, l)
    }
    /// `pattern SSet l = Univ USSet l`.
    pub fn sset(l: LevelId) -> Sort {
        Sort::Univ(Univ::USSet, l)
    }
    /// `sortUniv`.
    pub fn univ(self) -> Option<Univ> {
        match self {
            Sort::Univ(u, _) | Sort::Inf(u, _) => Some(u),
            _ => None,
        }
    }
    /// `isProp`.
    pub fn is_prop(self) -> bool {
        self.univ() == Some(Univ::UProp)
    }
}

/// `Level' t`: a maximum expression, a closed level plus 0..n [`PlusLevel`]s.
///
/// # Deviation from the Haskell original
///
/// Upstream's closed part is an `Integer`.  Level offsets in real developments
/// are small; a `u32` covers 4 billion and is checked by [`Levels::max`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Level {
    /// The closed part of the maximum.
    pub constant: u32,
    /// The summands, a contiguous run in the arena's `plus` slab.
    pub plus: PlusSlice,
}

/// `PlusLevel' t = Plus !Integer t`: an atom plus a number.  8 bytes.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(C)]
pub struct PlusLevel {
    pub n: u32,
    /// `LevelAtom = Term` upstream.
    pub atom: TermId,
}

/// A contiguous run of [`PlusLevel`]s.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct PlusSlice {
    /// The slab index, with [`SCRATCH_BIT`] set in the scratch tier, as
    /// [`Elims::start`].
    pub start: u32,
    pub len: u16,
}

impl PlusSlice {
    pub const EMPTY: PlusSlice = PlusSlice { start: 0, len: 0 };
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

/* -------------------------------------------------------------------------- */
/* Blocked terms                                                              */
/* -------------------------------------------------------------------------- */

/// `NotBlocked' t`: why reduction failed to make progress, when it was not a
/// meta that stopped us.
///
/// The [`std::ops::Add`]-like combination is [`NotBlocked::join`]:
/// `ReallyNotBlocked` is the unit, `MissingClauses` is absorptive, `StuckOn` is
/// second strongest, and ties take the left.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotBlocked {
    /// The elimination is neutral and blocks a pattern match.
    StuckOn(Elim),
    /// Not enough arguments were supplied to complete the matching.
    Underapplied,
    /// We matched an absurd clause; the result is a neutral `Def`.
    AbsurdMatch,
    /// We ran out of clauses for the name: all considered clauses produced an
    /// actual mismatch.  Happens when a function application is reduced before
    /// all its clauses have been added.
    MissingClauses(QNameId),
    /// Reduction was not blocked; we reached a whnf that can be anything but a
    /// stuck `Def`.
    ReallyNotBlocked,
}

impl Default for NotBlocked {
    fn default() -> Self {
        NotBlocked::ReallyNotBlocked
    }
}

impl NotBlocked {
    /// The `Semigroup` instance.
    pub fn join(self, other: NotBlocked) -> NotBlocked {
        use NotBlocked::*;
        match (self, other) {
            (ReallyNotBlocked, b) => b,
            (b @ MissingClauses(_), _) => b,
            (_, b @ MissingClauses(_)) => b,
            (b @ StuckOn(_), _) => b,
            (_, b @ StuckOn(_)) => b,
            (b, _) => b,
        }
    }

    /// `stuckOn e r`: the new blocking reason when matching failed on
    /// elimination `e` that itself came with reason `self`.
    ///
    /// `MissingClauses` must be propagated (that blockage can be lifted later,
    /// when more clauses are added).  `StuckOn e0` is also propagated, since it
    /// is more precise than `StuckOn e` (`e0` is usually a subterm of `e`), and
    /// the lhs/coverage checker uses `StuckOn (Apply (Arg _ (Var i [])))` to
    /// decide what to split on.  `Underapplied` must *not* be propagated: it
    /// would claim that the whole application is underapplied, which it is not.
    pub fn stuck_on(self, e: Elim) -> NotBlocked {
        match self {
            r @ NotBlocked::MissingClauses(_) => r,
            r @ NotBlocked::StuckOn(_) => r,
            _ => NotBlocked::StuckOn(e),
        }
    }
}

/// `Blocker`: what is causing the blocking, i.e. which metas, problems or
/// definitions must be resolved to unblock a computation or constraint.
///
/// # Invariant
///
/// Always in the normal form produced by [`Blocker::all`] and [`Blocker::any`].
/// Every `b == Blocker::ALWAYS` test in the type checker relies on it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Blocker {
    UnblockOnAll(BlockerSet),
    UnblockOnAny(BlockerSet),
    /// Unblock when the meta is instantiated.
    UnblockOnMeta(MetaId),
    UnblockOnProblem(ProblemId),
    /// Unblock when the function is defined.
    UnblockOnDef(QNameId),
}

/// A `Set Blocker`: sorted and deduplicated.  Shared, because the same blocker
/// is typically attached to a `Blocked`, a `PatternErr` and a constraint at the
/// same time.
///
/// The empty set is `None`, never an empty `Arc`: `alwaysUnblock` and
/// `neverUnblock` are built and dropped on every reduction step, and an empty
/// `Arc<[_]>` costs an atomic increment and decrement each time.  Equality,
/// order, hashing and `Debug` are those of the element slice, as they were
/// when the field was an `Arc<[Blocker]>`.
#[derive(Clone, Default)]
pub struct BlockerSet(Option<std::sync::Arc<[Blocker]>>);

impl BlockerSet {
    fn from_sorted_dedup(v: Vec<Blocker>) -> BlockerSet {
        BlockerSet(if v.is_empty() { None } else { Some(v.into()) })
    }
    #[inline]
    fn as_slice(&self) -> &[Blocker] {
        self.0.as_deref().unwrap_or(&[])
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_none()
    }
    pub fn iter(&self) -> std::slice::Iter<'_, Blocker> {
        self.as_slice().iter()
    }
    pub fn len(&self) -> usize {
        self.as_slice().len()
    }
}

impl PartialEq for BlockerSet {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}
impl Eq for BlockerSet {}
impl PartialOrd for BlockerSet {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for BlockerSet {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}
impl std::hash::Hash for BlockerSet {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state)
    }
}
impl std::fmt::Debug for BlockerSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("BlockerSet").field(&self.as_slice()).finish()
    }
}

impl Blocker {
    /// `alwaysUnblock = UnblockOnAll Set.empty`.
    pub fn always() -> Blocker {
        Blocker::UnblockOnAll(BlockerSet::default())
    }
    /// `neverUnblock = UnblockOnAny Set.empty`.
    pub fn never() -> Blocker {
        Blocker::UnblockOnAny(BlockerSet::default())
    }
    pub fn is_always(&self) -> bool {
        matches!(self, Blocker::UnblockOnAll(s) if s.is_empty())
    }
    pub fn is_never(&self) -> bool {
        matches!(self, Blocker::UnblockOnAny(s) if s.is_empty())
    }

    fn normalise(mut v: Vec<Blocker>) -> Vec<Blocker> {
        v.sort();
        v.dedup();
        v
    }

    /// `unblockOnAll`: flatten nested `UnblockOnAll`, collapse a singleton.
    ///
    /// Note the asymmetry with [`Blocker::any`]: `all` does *not* absorb
    /// [`Blocker::never`].  Upstream has no such simplification and the type
    /// checker depends on its absence.
    pub fn all(bs: impl IntoIterator<Item = Blocker>) -> Blocker {
        let mut out = Vec::new();
        for b in bs {
            match b {
                Blocker::UnblockOnAll(s) => out.extend(s.iter().cloned()),
                b => out.push(b),
            }
        }
        let out = Blocker::normalise(out);
        if out.len() == 1 {
            out.into_iter().next().unwrap()
        } else {
            Blocker::UnblockOnAll(BlockerSet::from_sorted_dedup(out))
        }
    }

    /// `unblockOnAny`: flatten nested `UnblockOnAny`, collapse a singleton, and
    /// absorb [`Blocker::always`].
    pub fn any(bs: impl IntoIterator<Item = Blocker>) -> Blocker {
        let mut out = Vec::new();
        for b in bs {
            match b {
                Blocker::UnblockOnAny(s) => out.extend(s.iter().cloned()),
                b => out.push(b),
            }
        }
        let out = Blocker::normalise(out);
        if out.len() == 1 {
            return out.into_iter().next().unwrap();
        }
        if out.iter().any(Blocker::is_always) {
            return Blocker::always();
        }
        Blocker::UnblockOnAny(BlockerSet::from_sorted_dedup(out))
    }

    /// `unblockOnEither`.
    pub fn either(self, other: Blocker) -> Blocker {
        Blocker::any([self, other])
    }
    /// `unblockOnBoth`.
    pub fn both(self, other: Blocker) -> Blocker {
        Blocker::all([self, other])
    }

    /// `allBlockingMetas`.
    pub fn blocking_metas(&self, out: &mut Vec<MetaId>) {
        match self {
            Blocker::UnblockOnAll(s) | Blocker::UnblockOnAny(s) => {
                for b in s.iter() {
                    b.blocking_metas(out);
                }
            }
            Blocker::UnblockOnMeta(m) => out.push(*m),
            _ => {}
        }
    }

    /// `onBlockingMetasM` (`Blockers.hs:131`), in the identity monad: replace
    /// every `UnblockOnMeta x` by `f x`, rebuilding with the smart
    /// constructors.
    pub fn on_blocking_metas(&self, f: &mut impl FnMut(MetaId) -> Blocker) -> Blocker {
        match self {
            Blocker::UnblockOnAll(s) => {
                let v: Vec<Blocker> = s.iter().map(|b| b.on_blocking_metas(f)).collect();
                Blocker::all(v)
            }
            Blocker::UnblockOnAny(s) => {
                let v: Vec<Blocker> = s.iter().map(|b| b.on_blocking_metas(f)).collect();
                Blocker::any(v)
            }
            Blocker::UnblockOnMeta(m) => f(*m),
            b => b.clone(),
        }
    }

    /// `allBlockingProblems`.
    pub fn blocking_problems(&self, out: &mut Vec<ProblemId>) {
        match self {
            Blocker::UnblockOnAll(s) | Blocker::UnblockOnAny(s) => {
                for b in s.iter() {
                    b.blocking_problems(out);
                }
            }
            Blocker::UnblockOnProblem(p) => out.push(*p),
            _ => {}
        }
    }

    /// `allBlockingDefs`.
    pub fn blocking_defs(&self, out: &mut Vec<QNameId>) {
        match self {
            Blocker::UnblockOnAll(s) | Blocker::UnblockOnAny(s) => {
                for b in s.iter() {
                    b.blocking_defs(out);
                }
            }
            Blocker::UnblockOnDef(q) => out.push(*q),
            _ => {}
        }
    }

    /// `unblockMeta`: substitute [`Blocker::always`] for the given meta and
    /// renormalise.  This is how the constraint queue wakes constraints.
    pub fn unblock_meta(&self, x: MetaId) -> Blocker {
        match self {
            Blocker::UnblockOnMeta(y) if *y == x => Blocker::always(),
            Blocker::UnblockOnAll(s) => Blocker::all(s.iter().map(|b| b.unblock_meta(x))),
            Blocker::UnblockOnAny(s) => Blocker::any(s.iter().map(|b| b.unblock_meta(x))),
            b => b.clone(),
        }
    }

    /// `unblockProblem`.
    pub fn unblock_problem(&self, p: ProblemId) -> Blocker {
        match self {
            Blocker::UnblockOnProblem(q) if *q == p => Blocker::always(),
            Blocker::UnblockOnAll(s) => Blocker::all(s.iter().map(|b| b.unblock_problem(p))),
            Blocker::UnblockOnAny(s) => Blocker::any(s.iter().map(|b| b.unblock_problem(p))),
            b => b.clone(),
        }
    }

    /// `unblockDef`.
    pub fn unblock_def(&self, q: QNameId) -> Blocker {
        match self {
            Blocker::UnblockOnDef(r) if *r == q => Blocker::always(),
            Blocker::UnblockOnAll(s) => Blocker::all(s.iter().map(|b| b.unblock_def(q))),
            Blocker::UnblockOnAny(s) => Blocker::any(s.iter().map(|b| b.unblock_def(q))),
            b => b.clone(),
        }
    }
}

/// `WakeUp`: should a constraint wake up?  If not, we may still have refined its
/// unblocker, and the queue stores the refinement.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum WakeUp {
    WakeUp,
    DontWakeUp(Option<Blocker>),
}

/// `wakeIfBlockedOnMeta`.
pub fn wake_if_blocked_on_meta(x: MetaId, u: &Blocker) -> WakeUp {
    let u2 = u.unblock_meta(x);
    if u2.is_always() {
        WakeUp::WakeUp
    } else {
        WakeUp::DontWakeUp(Some(u2))
    }
}

/// `Blocked' t a`: something where a meta variable may block reduction.  A
/// top-level meta counts as blocking (this changed in Aug 2020).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Blocked<A> {
    Blocked(Blocker, A),
    NotBlocked(NotBlocked, A),
}

/// `Blocked_ = Blocked ()`.
pub type Blocked_ = Blocked<()>;

impl<A> Blocked<A> {
    /// `notBlocked`.
    pub fn not_blocked(a: A) -> Self {
        Blocked::NotBlocked(NotBlocked::ReallyNotBlocked, a)
    }
    /// `blocked`.
    pub fn on_meta(m: MetaId, a: A) -> Self {
        Blocked::Blocked(Blocker::UnblockOnMeta(m), a)
    }
    /// `blockedOn`: degenerates to `notBlocked` when the blocker is
    /// [`Blocker::always`].
    pub fn on(b: Blocker, a: A) -> Self {
        if b.is_always() {
            Blocked::not_blocked(a)
        } else {
            Blocked::Blocked(b, a)
        }
    }
    /// `ignoreBlocking`.
    pub fn ignore(self) -> A {
        match self {
            Blocked::Blocked(_, a) | Blocked::NotBlocked(_, a) => a,
        }
    }
    pub fn value(&self) -> &A {
        match self {
            Blocked::Blocked(_, a) | Blocked::NotBlocked(_, a) => a,
        }
    }
    /// `getBlocker`: [`Blocker::never`] for an unblocked value.
    pub fn blocker(&self) -> Blocker {
        match self {
            Blocked::Blocked(b, _) => b.clone(),
            Blocked::NotBlocked(..) => Blocker::never(),
        }
    }
    pub fn map<B>(self, f: impl FnOnce(A) -> B) -> Blocked<B> {
        match self {
            Blocked::Blocked(b, a) => Blocked::Blocked(b, f(a)),
            Blocked::NotBlocked(n, a) => Blocked::NotBlocked(n, f(a)),
        }
    }
    /// The `Applicative`/`Semigroup` combination: blocking on *all* blockers.
    pub fn combine<B, C>(self, other: Blocked<B>, f: impl FnOnce(A, B) -> C) -> Blocked<C> {
        match (self, other) {
            (Blocked::Blocked(x, a), Blocked::Blocked(y, b)) => {
                Blocked::Blocked(x.both(y), f(a, b))
            }
            (Blocked::Blocked(x, a), other) => Blocked::Blocked(x, f(a, other.ignore())),
            (this, Blocked::Blocked(y, b)) => Blocked::Blocked(y, f(this.ignore(), b)),
            (Blocked::NotBlocked(x, a), Blocked::NotBlocked(y, b)) => {
                Blocked::NotBlocked(x.join(y), f(a, b))
            }
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Telescopes                                                                 */
/* -------------------------------------------------------------------------- */

/// One entry of a [`Tele`].
///
/// The binder of `ExtendTel` is invariantly `Abs`, never `NoAbs` (upstream says
/// so in a comment), so no [`AbsKind`] is stored.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct TeleEntry {
    pub name: Symbol,
    pub dom: DomId,
}

/// `Tele a`: a sequence of types where an argument of the first is bound in the
/// later ones.
///
/// # Deviation from the Haskell original
///
/// A `Vec`, not `EmptyTel | ExtendTel a (Abs (Tele a))`.  Upstream's cons list
/// makes `size` and `telToList` O(n) with an allocation per entry; Cubical
/// routinely has 20-40 entry telescopes and they are walked constantly.
#[derive(Clone, PartialEq, Debug, Default)]
pub struct Tele {
    pub entries: Vec<TeleEntry>,
}

/// `Telescope = Tele (Dom Type)`.
pub type Telescope = Tele;

impl Tele {
    pub fn empty() -> Tele {
        Tele {
            entries: Vec::new(),
        }
    }
    pub fn len(&self) -> usize {
        self.entries.len()
    }
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }
}

/* -------------------------------------------------------------------------- */
/* Explicit substitutions                                                     */
/* -------------------------------------------------------------------------- */

/// `Substitution' a`, as an arena node.
///
/// The typing rules, unchanged from upstream:
///
/// ```text
///                                           G |- u : A r    G |- r : D
/// G |- IdS : G          G |- EmptyS : ()    ---------------------------
///                                              G |- u :# r : D, A
///
///   G |- r : D    |T| = n            G |- r : D                 G |- r : D
/// ---------------------------    -------------------    -------------------------
/// G |- Strengthen n r : D, T     G, P |- Wk |P| r : D    G, Pr |- Lift |P| r : D, P
/// ```
///
/// # Deviation from the Haskell original
///
/// * `Cons` carries a *run* of terms, not a single one.  `parallelS [t1..tn]`
///   is one node plus `4n` contiguous bytes instead of `n` cons cells, and
///   `lookupS` inside a run is index arithmetic rather than an `n`-step walk.
/// * The `Impossible` witnesses of `EmptyS` and `Strengthen` are dropped; use
///   `#[track_caller]` on the constructors instead.
/// * `PatternSubstitution = Substitution' DeBruijnPattern` is *not* represented
///   here.  It is used only by the LHS unifier and with-abstraction, it is
///   cold, and giving it an arena would be machinery for nothing; it lives as a
///   plain boxed enum in `rules::lhs::unify`.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Subst {
    /// `G |- IdS : G`.
    IdS,
    /// Lifts from the empty context; apply to closed terms you want to use in a
    /// non-empty context.
    EmptyS,
    /// Substitution extension, "cons", flattened into a run.
    Cons { terms: TermSlice, tail: SubstId },
    /// Strengthening.  `n` is non-negative; may only be applied to values in
    /// which none of the variables `0 .. n-1` are free after substitution, in
    /// which case `n` is subtracted from all free indices.
    Strengthen { n: u32, tail: SubstId },
    /// Weakening: lift to an extended context.
    Wk { n: u32, tail: SubstId },
    /// Lifting: use this to go under a binder.  `Lift 1 r == var 0 :# Wk 1 r`.
    Lift { n: u32, tail: SubstId },
    /// `composeS outer inner`, pending: `applySubst (Compose outer inner) =
    /// applySubst outer . applySubst inner` (`Substitute.hs:901`).  Upstream's
    /// `composeS` builds its `:#` cells lazily, so composing is O(1) until a
    /// cell is looked up; this is that, as a node.  Lazy mode only, scratch
    /// only: promotion and serialisation never see one.
    Compose { outer: SubstId, inner: SubstId },
}

/* -------------------------------------------------------------------------- */
/* Patterns                                                                   */
/* -------------------------------------------------------------------------- */

/// `PatOrigin`: what did the user write in this position?
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum PatOrigin {
    /// Pattern inserted by the system.
    PatOSystem,
    /// Pattern generated by case split.
    PatOSplit,
    /// Argument to a pattern generated by case split.
    PatOSplitArg(Symbol),
    /// User wrote a variable pattern.
    PatOVar(Symbol),
    /// User wrote a dot pattern.
    PatODot,
    /// User wrote a wildcard pattern.
    PatOWild,
    /// User wrote a constructor pattern.
    PatOCon,
    /// User wrote a record pattern.
    PatORec,
    /// User wrote a literal pattern.
    PatOLit,
    /// User wrote an absurd pattern.
    PatOAbsurd,
}

/// `PatternInfo`.  Interned; see [`PatternInfoId`].
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct PatternInfo {
    pub origin: PatOrigin,
    pub as_names: Vec<Symbol>,
}

/// `MatchPrio` (`Syntax/Internal.hs:741`): "a match priority in the
/// constructors (and literals) of patterns that is computed during lhs
/// checking and decides whether a mismatch should be treated as a hard `No`.
/// Matches that get available earlier have a lower priority.  Lower priority
/// wins, meaning that if we combine a `DontKnow` with a `No` we take the one
/// with the lower priority."  The `Semigroup` is `min`, the unit is 0.
///
/// Only clause-by-clause matching reads it (`patterns::match`), which is
/// how a definition whose clauses are still being checked reduces.  It is
/// not serialised: a loaded definition reduces through its compiled
/// clauses, and a decoded pattern has priority 0.
pub type MatchPrio = u32;

impl Default for PatternInfo {
    /// `defaultPatternInfo`.
    fn default() -> Self {
        PatternInfo {
            origin: PatOrigin::PatOSystem,
            as_names: Vec::new(),
        }
    }
}

/// `ConPatternInfo`.
#[derive(Clone, Debug)]
pub struct ConPatternInfo {
    /// `conPInfo`.
    pub info: PatternInfoId,
    /// `conPRecord`: `false` for a data constructor, `true` for a record one.
    pub record: bool,
    /// `conPFallThrough`: should the match block on non-canonical terms, or may
    /// it proceed to the catch-all clause?
    pub fall_through: bool,
    /// `conPType`: the type of the whole constructor pattern.  Present when the
    /// pattern is generated ordinarily by type checking; absent when it comes
    /// from a plugin.  Needed for with-clause stripping.
    pub ty: Option<Arg<Type>>,
    /// `conPLazy`: lazy patterns are generated by the forcing translation in the
    /// unifier and dropped by the clause compiler when their variables are
    /// unused.
    pub lazy: bool,
    /// `conPPrio`: see [`MatchPrio`].  Set from `_lhsMatchPrio` when the
    /// left-hand-side checker splits (`Rules/LHS.hs:1546`), 0 elsewhere.
    pub prio: MatchPrio,
}

/// `Pattern' x`: variables, constructors, literals and wildcards.
///
/// A `QName` rather than a `Name` in `ConP`, since a constructor may come from
/// a particular namespace (and it meshes with values using `QName`); here that
/// name is interned, as a [`QNameId`].
#[derive(Debug)]
pub enum Pattern<X> {
    /// `x`.
    VarP(PatternInfoId, X),
    /// `.t`.
    DotP(PatternInfoId, TermId),
    /// `c ps`.  The subpatterns contain no projection copatterns.
    ConP(ConHeadId, Box<ConPatternInfo>, Box<[NamedArg<Pattern<X>>]>),
    /// e.g. `5`, `"hello"`.
    LitP(PatternInfoId, LitId),
    /// A projection copattern.  Can only appear by itself.
    ProjP(ProjOrigin, QNameId),
    /// Path elimination pattern: like `VarP` but keeps track of the endpoints.
    IApplyP(PatternInfoId, TermId, TermId, X),
    /// Used for higher inductive types; the name should be the one from
    /// `primHComp`.
    DefP(PatternInfoId, QNameId, Box<[NamedArg<Pattern<X>>]>),
}

/// Derived-equivalent `Clone`, run through
/// [`agda_utils::stack::ensure_sufficient_stack`]: the tree is as deep as the
/// user's source nests, and a derived `clone` would recurse on the stack.
impl<X: Clone> Clone for Pattern<X> {
    fn clone(&self) -> Self {
        agda_utils::stack::ensure_sufficient_stack(|| match self {
            Self::VarP(x0, x1) => Self::VarP(x0.clone(), x1.clone()),
            Self::DotP(x0, x1) => Self::DotP(x0.clone(), x1.clone()),
            Self::ConP(x0, x1, x2) => Self::ConP(x0.clone(), x1.clone(), x2.clone()),
            Self::LitP(x0, x1) => Self::LitP(x0.clone(), x1.clone()),
            Self::ProjP(x0, x1) => Self::ProjP(x0.clone(), x1.clone()),
            Self::IApplyP(x0, x1, x2, x3) => Self::IApplyP(x0.clone(), x1.clone(), x2.clone(), x3.clone()),
            Self::DefP(x0, x1, x2) => Self::DefP(x0.clone(), x1.clone(), x2.clone()),
        })
    }
}

/// `DBPatVar`: a pattern variable numbered by its de Bruijn index, with a name
/// suggestion.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DBPatVar {
    pub name: Symbol,
    pub index: u32,
}

/// `DeBruijnPattern`.
pub type DeBruijnPattern = Pattern<DBPatVar>;

/// `NAPs`: named pattern arguments.
pub type NAPs = Box<[NamedArg<DeBruijnPattern>]>;

impl<X> Pattern<X> {
    /// `patternInfo`.  `ProjP` carries none.
    pub fn info(&self) -> Option<PatternInfoId> {
        match self {
            Pattern::VarP(i, _)
            | Pattern::DotP(i, _)
            | Pattern::LitP(i, _)
            | Pattern::IApplyP(i, _, _, _)
            | Pattern::DefP(i, _, _) => Some(*i),
            Pattern::ConP(_, ci, _) => Some(ci.info),
            Pattern::ProjP(..) => None,
        }
    }
    /// `isProjP`.
    pub fn is_proj(&self) -> Option<(ProjOrigin, QNameId)> {
        match self {
            Pattern::ProjP(o, d) => Some((*o, *d)),
            _ => None,
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Clauses                                                                    */
/* -------------------------------------------------------------------------- */

/// `ClauseRecursive`: does the clause body call any of the mutually recursive
/// functions?
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClauseRecursive {
    YesRecursive,
    NotRecursive,
    /// The analysis has not run yet.
    MaybeRecursive,
}

impl ClauseRecursive {
    /// `couldBeRecursive`.
    pub fn could_be_recursive(self) -> bool {
        !matches!(self, ClauseRecursive::NotRecursive)
    }
    /// `decideRecursive`.
    pub fn decide(b: bool) -> Self {
        if b {
            ClauseRecursive::YesRecursive
        } else {
            ClauseRecursive::NotRecursive
        }
    }
}

/// `Clause`: a list of patterns and a body.
///
/// The telescope holds the types of the pattern variables in dependency order,
/// and the de Bruijn indices say how to get from the order the variables occur
/// in the patterns to the order they occur in the telescope.  The body binds the
/// variables in telescope order:
///
/// ```text
/// clauseTel ~ permute clausePerm (patternVars namedClausePats)
/// ```
///
/// Terms in dot patterns are valid in the clause telescope.  For the purpose of
/// the permutation and the body, dot patterns count as variables.
#[derive(Clone, Debug)]
pub struct Clause {
    pub lhs_range: Range,
    pub full_range: Range,
    /// `D`: the types of the pattern variables, in dependency order.
    pub tel: Telescope,
    /// `D |- ps`.  The de Bruijn indices refer to `tel`.
    pub named_pats: NAPs,
    /// `Some v` with `D |- v` for a regular clause, `None` for an absurd one.
    pub body: Option<TermId>,
    /// `D |- t`: the type of the right-hand side under `tel`.  May be
    /// irrelevant if an irrelevant projection pattern occurred on the left.
    pub ty: Option<Arg<Type>>,
    /// The clause has been labelled `CATCHALL`.
    pub catchall: Catchall,
    /// Computed by the termination checker.
    pub recursive: ClauseRecursive,
    /// `None` means the coverage checker has not run yet, so the clause may be
    /// unreachable.
    pub unreachable: Option<bool>,
    /// Was this clause created by expansion of an ellipsis?
    pub ellipsis: ExpandedEllipsis,
    /// The module associated with the clause's `where` block.
    pub where_module: Option<ModuleName>,
}

/* -------------------------------------------------------------------------- */
/* The arena                                                                  */
/* -------------------------------------------------------------------------- */

/// Which tier a node is allocated in.
///
/// `Persistent` is hash-consed and
/// outlives a type-checking problem; `Scratch` is bump-allocated, holds the
/// evaluator's and the conversion checker's intermediates, and is reclaimed
/// wholesale by [`Terms::truncate_scratch`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Tier {
    Persistent,
    Scratch,
}

impl Tier {
    /// The tier a raw handle belongs to, from its top bit.
    #[inline]
    #[must_use]
    pub const fn of(raw: u32) -> Tier {
        if raw & SCRATCH_BIT != 0 {
            Tier::Scratch
        } else {
            Tier::Persistent
        }
    }
}

/// A watermark for the whole scratch tier: nodes, spines, level summands and
/// domains, which must be reclaimed together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScratchMark {
    pub(crate) nodes: u32,
    pub(crate) elims: u32,
    pub(crate) plus: u32,
    pub(crate) doms: u32,
    pub(crate) substs: u32,
    pub(crate) subst_terms: u32,
}

/// A watermark for the persistent tier: see [`Terms::persistent_mark`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PersistentMark {
    nodes: u32,
    elims: u32,
    plus: u32,
    doms: u32,
    substs: u32,
    subst_terms: u32,
    elim_log: u32,
    plus_log: u32,
}

/// The persistent substitution slabs: plain vectors, or, under
/// `--features persistent-poison`, slabs whose released ranges are holes
/// (see [`Terms::release_persistent_since`]).  A `Vec` in the default build
/// because a [`slab::Slab`] read costs a compare more on a path as hot as
/// [`Terms::subst`] (+1.5% instructions on 1lab when it was one).
#[cfg(feature = "persistent-poison")]
type PSlab<T> = slab::Slab<T>;
#[cfg(not(feature = "persistent-poison"))]
type PSlab<T> = Vec<T>;

#[cfg(feature = "persistent-poison")]
fn pslab<T>(v: Vec<T>) -> PSlab<T> {
    slab::Slab::from_vec(v)
}
#[cfg(not(feature = "persistent-poison"))]
fn pslab<T>(v: Vec<T>) -> PSlab<T> {
    v
}

#[cfg(feature = "persistent-poison")]
fn pslab_bytes<T>(v: &PSlab<T>) -> usize {
    v.heap_bytes()
}
#[cfg(not(feature = "persistent-poison"))]
fn pslab_bytes<T>(v: &PSlab<T>) -> usize {
    v.capacity() * std::mem::size_of::<T>()
}

/// The intern key for a [`Dom`].
///
/// A separate type because upstream's `Eq (Dom' t a)` deliberately ignores
/// `Origin`, `FreeVariables` and the tactic — which is the right equality for
/// conversion checking and the *wrong* one for hash-consing, where two nodes
/// may only be identified if they are identical in every field.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(crate) struct DomKey {
    info: u32,
    name: u32,
    is_finite: bool,
    tactic: Option<u32>,
    sort: Option<u32>,
    value: u32,
}

impl DomKey {
    pub(crate) fn of(d: &Dom) -> DomKey {
        DomKey {
            info: d.info.0,
            name: d.name.0,
            is_finite: d.is_finite,
            tactic: d.tactic.map(TermId::raw),
            sort: d.sort.map(SortId::raw),
            value: d.value.raw(),
        }
    }
}

/// A term id that is known to live in the persistent arena, and is therefore
/// safe to store in long-lived state.
///
/// The only ways to obtain one are to read it out of the persistent arena or to
/// call `promote`.  **Every field of `TCState` that holds a term holds one of
/// these**, which makes "a scratch id escaped into long-lived state" — an error
/// that would produce a wrong term rather than a crash — a type error instead.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Persistent<T>(T);

impl<T: Copy> Persistent<T> {
    /// The underlying handle.
    pub fn get(self) -> T {
        self.0
    }
}

impl Persistent<TermId> {
    #[track_caller]
    pub(crate) fn assume(t: TermId) -> Self {
        debug_assert!(
            !t.is_scratch(),
            "a scratch TermId was about to be stored in long-lived state"
        );
        Persistent(t)
    }
}

impl Persistent<Type> {
    #[track_caller]
    pub(crate) fn assume_ty(t: Type) -> Self {
        debug_assert!(
            !t.term.is_scratch() && !t.sort.is_scratch(),
            "a scratch Type was about to be stored in long-lived state"
        );
        Persistent(t)
    }
}

// **There is deliberately no `Persistent<Telescope>`.**
//
// There used to be `assume_tele`, `#[allow(dead_code)]`, with no caller in the
// tree and this doc:
//
// > A telescope's entries hold `DomId`s, which the arena checks on allocation,
// > so there is nothing extra to verify here; the wrapper exists so that
// > `TCState` fields holding telescopes carry the same marker as everything
// > else that must not be scratch.
//
// Both halves were false.  **Nothing checks that a `DomId` is persistent** —
// `alloc_dom(Tier::Scratch, ..)` is an ordinary call and `rules::data`'s
// `hide_and_rel_tele` makes one per entry — so the constructor verified
// nothing, and no `TCState` field carried the marker, because it had no
// caller: `RecordData::tel` and `Clause::tel` are bare `Telescope`s to this
// day.  A wrapper whose invariant is unchecked and whose only effect is to
// assert that invariant in a doc comment is worse than no wrapper, because the
// next reader believes it.
//
// What would make the claim true is a *promoting* constructor — the telescope
// analogue of [`Terms::promote_ty`], deep-copying each entry's `DomId` into
// the persistent tier — plus the call sites that use it.  There are at least
// three producers of a scratch telescope that outlives its tier; they are
// listed in `crate::serialise::defs::roots`, which is the only thing in the
// program that currently notices.  Reinstate the wrapper in the commit that
// adds them, not before.

/// One tier of the node arena.
#[derive(Default)]
pub(crate) struct Tier1 {
    nodes: slab::Slab<Node>,
    /// `loose[i]` is `1 + (largest free de Bruijn index in nodes[i])`, `0` for a
    /// closed node, `u32::MAX` for "unknown".  Kept in a parallel array rather
    /// than in [`Node`] so that the hot array stays at 20 bytes: it is read only
    /// by `raise`/`applySubst`/the occurs check.
    loose: slab::Slab<u32>,
    elims: slab::Slab<Elim>,
    plus: slab::Slab<PlusLevel>,
    /// `Dom` records.
    ///
    /// # Design call the document did not settle
    ///
    /// The design put `Dom` in "a side arena addressed by `DomId(u32)`" without
    /// saying whether that arena is *tiered*.  It must be: substitution
    /// rebuilds a `Pi` node for every `Pi` it walks through, each with a fresh
    /// `Dom`, so an untiered dom slab would grow without bound across
    /// reductions and quietly undo the point of the scratch tier.  [`DomId`]
    /// therefore carries [`SCRATCH_BIT`] exactly as the node handles do.
    doms: slab::Slab<Dom>,
}

impl Tier1 {
    fn new() -> Tier1 {
        // Index 0 is a reserved sentinel, so that every handle is non-zero and
        // `Option<TermId>` fits in four bytes.
        Tier1 {
            nodes: slab::Slab::from_vec(vec![Node {
                tag: NodeTag::DummyS,
                flags: 0,
                len: 0,
                a: 0,
                b: 0,
                c: 0,
                d: 0,
            }]),
            loose: slab::Slab::from_vec(vec![0]),
            elims: slab::Slab::default(),
            plus: slab::Slab::default(),
            doms: slab::Slab::default(),
        }
    }
}

/// The term arena: nodes, spines, domains and the intern tables.
///
/// This is a field of `TCState`.  Reduction reads it through `&`, the checker
/// mutates it through `&mut`; that borrow is what replaces upstream's `ReduceM`
/// (a pure reader over an immutable `TCState` snapshot, whose whole purpose was
/// to say "reduction may not mutate state").
pub struct Terms {
    persistent: Tier1,
    scratch: Tier1,
    /// Hash-consing, persistent tier only.  Reduction garbage must never enter
    /// this table: a global intern table is a permanent leak, and reduction
    /// produces millions of nodes that are dead microseconds later.
    intern: FxHashMap<Node, TermId>,
    /// Hash-consing for the persistent *spine* slab.
    ///
    /// Node interning works "because spines, domains and everything
    /// else a node points at are themselves canonical".  That is a
    /// *requirement*, not an observation: a node stores its spine as
    /// `(start, len)`, so appending a fresh copy of an identical spine gives a
    /// different `start`, different node bytes, and **no sharing at all**.
    /// Two structurally equal `Def f [x]` terms interning to one node depends
    /// entirely on this table; `persistent_tier_is_hash_consed` in
    /// [`arena`] pins it.
    ///
    /// The key duplicates the slice, 16 bytes per distinct persistent spine.
    /// If that shows up in the statistics counters, replace it with an
    /// `FxHashMap<u64, SmallVec<[Elims; 2]>>` keyed on a content hash and
    /// compare against the slab; the API does not change.
    elim_intern: FxHashMap<Box<[Elim]>, Elims>,
    /// [`Terms::elim_intern`] for the spines holding a `Proj` whose name
    /// carries an occurrence spelling ([`QNameId::spelling`] non-zero),
    /// keyed on the raw words: `Elim`'s `Eq` ignores the spelling, as
    /// upstream's does, so the main table would hand such a spine the
    /// differently spelled one (and `pickName` a wrong letter).  Never
    /// holds a spine without such a `Proj`, so the main table never meets
    /// one with it.
    spelled_elim_intern: FxHashMap<Box<[(u8, u32, u32, u32)]>, Elims>,
    /// Hash-consing for the persistent level-summand slab, for the same reason.
    plus_intern: FxHashMap<Box<[PlusLevel]>, PlusSlice>,
    /// The start of every persistent spine, in allocation order (every one
    /// is interned, in [`Terms::elim_intern`] or
    /// [`Terms::spelled_elim_intern`]), and the same for level summands:
    /// what [`Terms::release_persistent_since`] needs to find the intern
    /// entries of the runs it releases without walking the whole table.
    elim_log: Vec<u32>,
    plus_log: Vec<u32>,
    /// Hash-consing for the persistent [`Dom`] slab.  Without it two
    /// structurally equal `Pi` nodes get different [`DomId`]s and do not share,
    /// which would gut interning for the commonest compound term in a
    /// signature.
    dom_intern: FxHashMap<DomKey, DomId>,
    /// The `@rewrite` annotations, sparse.  See [`RewDom`]: an opt-in
    /// annotation almost no domain carries, so it is a side table rather than
    /// a sixth field in a full 24-byte record.
    rew_doms: FxHashMap<DomId, RewDom>,
    /// The sharing memo of one top-level
    /// [`crate::substitute::apply_subst_term`] call; see [`SubstMemo`].
    pub(crate) subst_memo: crate::substitute::SubstMemo,
    /// One allocation point, one budget check.  `0` means unlimited.
    node_budget: u32,
    /// `--features arena-paranoia`.  A zero-sized no-op without the feature.
    paranoia: arena::Paranoia,
    /// Arena-wide promotion memo: raw scratch handle (term, sort or level;
    /// they share the node slab) to the persistent handle it promoted to.
    /// A scratch node never changes, so the entry stays right for as long as
    /// its index names that node: until a [`Terms::truncate_scratch`] below
    /// it re-uses the index.  `promo_hi` is the node high-water mark at the
    /// last promotion, an upper bound on every key.
    promo: FxHashMap<u32, u32>,
    promo_hi: u32,
    /// The scratch mark `TCState::promote_since` is promoting down to: a
    /// scratch handle below it survives the matching reclamation and is
    /// left alone (a node never points at a younger one, so nothing below
    /// the floor reaches above it).  Zero outside a promotion pass, so
    /// every scratch handle counts as young.
    pub(crate) floor: ScratchMark,
    /// The promotion memos of the current pass (see `with_promo_memo`).
    pass_memo: Option<FxHashMap<u32, u32>>,
    pass_dom_memo: Option<FxHashMap<u32, u32>>,
    /// Scratch bytes the reduction collector has *copied* (survivors moved
    /// above the high-water mark), ever.  Charged to no one: the machine's
    /// allocation budget subtracts it, so that how often a collection runs
    /// cannot change when a reduction refuses.
    pub(crate) gc_copied_bytes: u64,
    /// This state's constructor heads, at their process-wide ids
    /// ([`global_ids::con_head_ids`]); `None` for the ids it has not
    /// interned.  A head's field list is the state's own: it is set after
    /// the head is built ([`Terms::set_con_head_fields`]).
    con_heads: Vec<Option<ConHead>>,
    /// Per head, its fields with their `ArgInfo` interned, as the reduction
    /// machine's eta splits read them ([`Terms::con_field_infos`]).  Filled
    /// on demand; an entry is dropped whenever the head's field list is set.
    con_field_infos: Vec<Option<Box<[(ArgInfoId, QNameId)]>>>,
    /// `intern_arg_info(defaultArgInfo)`, once known.
    default_arg_info_id: Option<ArgInfoId>,
    /// The names that are a `conFields` entry of some interned head, as a
    /// bit set over `QNameId`: the pre-filter of `substitute::def_app`
    /// (`canProject`), so that a `Def` that is no projection costs one bit
    /// test.  Never cleared; a stale bit only sends `def_app` to look.
    field_names: Vec<u64>,
    /// This state's copy of each literal it interned, at its process-wide
    /// index ([`global_ids::literals`]): `Eq` ignores a `LitQName`'s
    /// spelling and ranges, which a state reads back as it interned them.
    literals: Vec<Option<Literal>>,
    /// How many literals `literals` holds.
    literal_count: usize,
    /// Canonicalising index for [`Terms::intern_con_head`].
    con_head_intern: FxHashMap<QNameId, ConHeadId>,
    /// Canonicalising index for [`Terms::intern_literal`], bucketed by a
    /// hand-rolled hash because `Literal` is `Eq` but not `Hash`.
    lit_intern: FxHashMap<u64, smallvec::SmallVec<[LitId; 2]>>,
    /// This state's copy of each `ArgInfo` it interned, at its process-wide
    /// id ([`global_ids`]).  Dense, so that [`Terms::arg_info`] is one
    /// index as before: a slot below the highest id interned here that this
    /// state has not interned holds the global representative, read as
    /// [`Terms::arg_info`] would read it for an id past the end.
    arg_infos: Vec<ArgInfo>,
    /// The ids `arg_infos` holds a copy of this state's for, in interning
    /// order: what
    /// [`Terms::intern_arg_info`] scans.
    arg_info_ids: Vec<ArgInfoId>,
    /// The id [`Terms::intern_arg_info`] last returned: a one-entry cache in
    /// front of its linear scan.  `arg_infos` only grows and holds no two
    /// equal entries, so an equal entry here *is* the one the scan finds.
    arg_info_hint: Option<ArgInfoId>,
    /// The [`QNameId`] table.  Unlike everything else here it is never
    /// truncated; see [`QNames`].
    qnames: QNames,
    /// The [`MetaIdx`] table.  Never truncated either; see [`MetaIds`].
    meta_ids: MetaIds,
    /// This state's copy of each `NamedName` it interned, at its
    /// process-wide id ([`global_ids`]); `None` for slot 0 (`Nothing`) and
    /// for the ids it has not interned.
    named_names: Vec<Option<NamedName>>,
    named_name_intern: FxHashMap<NamedName, NamedNameId>,
    /// The [`PatternInfoId`] table, as `named_names`.  Slot 0 is
    /// `defaultPatternInfo`; see [`Terms::intern_pattern_info`].
    pattern_infos: Vec<Option<PatternInfo>>,
    pattern_info_intern: FxHashMap<PatternInfo, PatternInfoId>,
    substs: PSlab<Subst>,
    /// Scratch-tier substitutions (handles carry [`SCRATCH_BIT`]); see
    /// [`Terms::push_subst`].
    substs_s: slab::Slab<Subst>,
    subst_terms_s: slab::Slab<TermId>,
    /// Backing store for [`Subst::Cons`] runs.
    subst_terms: PSlab<TermId>,
    /// How substitution behaves: see [`crate::substitute::lazy::SubstMode`].
    /// Read once from `RAGDA_SUBST` by [`Terms::new`].
    pub(crate) subst_mode: crate::substitute::lazy::SubstMode,
    /// One entry per deferred slot forced **in place** over a scratch
    /// result younger than the slot, in force order; `key` is the running
    /// maximum of those results' indices, so the log is sorted by it.
    /// [`Terms::truncate_scratch`], [`Terms::reclaim_scratch`] and the
    /// collector pop the suffix at or above their mark and restore those
    /// slots to their `Deferred` form.
    pub(crate) force_log: Vec<ForceLogEntry>,
    /// `(body, rho) -> Deferred { body, rho }`: the deferred node already
    /// built for a pair, so that [`crate::substitute::lazy::defer`] maps one
    /// input node to one output node as eager substitution does.
    /// [`Terms::defer_log`] lists the
    /// entries in allocation order; [`Terms::unforce_from`], which every cut
    /// and collection calls, pops those at or above its mark.
    pub(crate) defer_memo: FxHashMap<(u32, u32), u32>,
    /// `(node index, body, rho)` of every [`Terms::defer_memo`] entry, the
    /// node indices increasing.
    pub(crate) defer_log: Vec<(u32, u32, u32)>,
    /// A lower bound on the index of every scratch node that is `Deferred`
    /// or carries `FLAG_LAZY`; `u32::MAX` when there is none.  A lazy node
    /// reaches a deferred one, which is older (nodes point only at older
    /// nodes), so the smallest index of a live deferred node bounds both.
    /// Lowered by [`Terms::alloc_deferred`]; reset when a truncation cuts at
    /// or below it.  Compaction re-pushes survivors at higher indices, so it
    /// stays a bound there.  Lets [`Terms::is_lazy_raw`] and
    /// [`Terms::force`] answer from the handle alone, with no node read, in
    /// eager mode and for every node older than the first deferred one.
    pub(crate) lazy_floor: u32,
    /// Per scratch substitution, parallel to `substs_s`: `(C, S)` with
    /// `bound(rho, k) <= max(C, k + S)`, the O(1) loose bound of
    /// [`crate::substitute::lazy::subst_loose_bound`].  See
    /// [`Terms::subst_info`].
    subst_info_s: slab::Slab<(u32, i32)>,
    /// The same summaries for persistent substitutions, indexed by handle
    /// and grown on demand (persistent substitutions are never freed).
    subst_info_p: Vec<(u32, i32)>,
    /// [`crate::substitute::lazy`]'s materialise buffers, reused per call.
    pub(crate) mat_bufs: crate::substitute::lazy::MatBufs,
    /// Lazy nodes every reachable deferred node of which is forced (raw
    /// handles), so that [`Terms::force_deep`] stops at them instead of
    /// re-walking a region it already forced.  Cleared whenever a cut
    /// could clear a memo or free a key.
    pub(crate) deep_forced: rustc_hash::FxHashSet<u32>,
    /// `--features cut-check`: `(slot, scratch high-water mark)` of every
    /// force in place, in order; see [`Terms::cut_check`].  Empty otherwise.
    forced_slots: Vec<(u32, u32)>,
    /// `--features subst-stats`; a zero-sized no-op otherwise.
    pub(crate) subst_stats: subst_stats::SubstStats,
}

impl Default for Terms {
    fn default() -> Self {
        Terms::new()
    }
}

impl Terms {
    pub fn new() -> Terms {
        Terms {
            persistent: Tier1::new(),
            scratch: Tier1::new(),
            intern: FxHashMap::default(),
            elim_intern: FxHashMap::default(),
            spelled_elim_intern: FxHashMap::default(),
            plus_intern: FxHashMap::default(),
            elim_log: Vec::new(),
            plus_log: Vec::new(),
            dom_intern: FxHashMap::default(),
            rew_doms: FxHashMap::default(),
            subst_memo: crate::substitute::SubstMemo::default(),
            node_budget: 0,
            paranoia: arena::Paranoia::default(),
            promo: FxHashMap::default(),
            promo_hi: 0,
            floor: ScratchMark { nodes: 0, elims: 0, plus: 0, doms: 0, substs: 0, subst_terms: 0 },
            pass_memo: None,
            pass_dom_memo: None,
            gc_copied_bytes: 0,
            con_heads: Vec::new(),
            con_field_infos: Vec::new(),
            default_arg_info_id: None,
            field_names: Vec::new(),
            literals: Vec::new(),
            literal_count: 0,
            con_head_intern: FxHashMap::default(),
            lit_intern: FxHashMap::default(),
            arg_infos: Vec::new(),
            arg_info_ids: Vec::new(),
            arg_info_hint: None,
            qnames: QNames::new(),
            meta_ids: MetaIds::new(),
            named_names: vec![None],
            named_name_intern: FxHashMap::default(),
            // Slot 0 is `defaultPatternInfo`, so `PatternInfoId::DEFAULT` is
            // valid before anything is interned.  It is not optional: the
            // whole port writes `PatternInfoId(0)` for a system-generated
            // pattern, and with the table empty `Terms::pattern_info` panicked
            // on *every* handle, including that one.
            pattern_infos: vec![Some(PatternInfo::default())],
            pattern_info_intern: FxHashMap::default(),
            substs: pslab(vec![Subst::IdS]),
            subst_terms: pslab(Vec::new()),
            substs_s: slab::Slab::from_vec(vec![Subst::IdS]),
            subst_terms_s: slab::Slab::default(),
            subst_mode: crate::substitute::lazy::SubstMode::from_env(),
            force_log: Vec::new(),
            defer_memo: FxHashMap::default(),
            defer_log: Vec::new(),
            lazy_floor: u32::MAX,
            subst_info_s: slab::Slab::from_vec(vec![SUBST_INFO_UNSET]),
            subst_info_p: Vec::new(),
            mat_bufs: Default::default(),
            deep_forced: Default::default(),
            forced_slots: Vec::new(),
            subst_stats: subst_stats::SubstStats::new(),
        }
    }

    #[inline]
    fn tier(&self, id: u32) -> &Tier1 {
        if id & SCRATCH_BIT != 0 {
            &self.scratch
        } else {
            &self.persistent
        }
    }

    /// The node behind a handle, **through** a forced `Deferred` node.
    ///
    /// Every `&self` reader goes through here (or [`Terms::resolve`]), so a
    /// deferred node is never read as if it were the term it stands for: a
    /// forced one reads as its memo, and an unforced one panics.
    /// [`Terms::raw_node`] is the
    /// undecoded read, for the arena's own walkers.
    #[inline]
    #[track_caller]
    pub fn node(&self, id: TermId) -> Node {
        let n = self.raw_node(id.raw());
        if n.tag == NodeTag::Deferred {
            return self.raw_node(self.resolve_deferred(id.raw(), n));
        }
        n
    }

    /// The node stored at a raw handle (term, sort or level), with no
    /// decoding: a `Deferred` node reads as itself.
    #[inline]
    #[track_caller]
    pub(crate) fn raw_node(&self, raw: u32) -> Node {
        self.check_live(raw);
        #[cfg(feature = "subst-stats")]
        if raw & SCRATCH_BIT != 0 {
            self.subst_stats.mark_read(raw & !SCRATCH_BIT, !self.subst_memo.is_idle());
        }
        self.tier(raw).nodes[(raw & !SCRATCH_BIT) as usize]
    }

    /// The handle a reader should look at in place of `id`: `id` itself,
    /// or the memo of a forced deferred node.  Panics on an unforced one.
    #[inline]
    #[track_caller]
    pub fn resolve(&self, id: TermId) -> TermId {
        let n = self.raw_node(id.raw());
        if n.tag == NodeTag::Deferred {
            return TermId::from_raw(self.resolve_deferred(id.raw(), n));
        }
        id
    }

    /// [`Terms::term`] at a `Deferred` node: the view of its memo.
    #[cold]
    #[inline(never)]
    #[track_caller]
    fn term_deferred(&self, id: TermId, n: Node) -> Term {
        self.term(TermId::from_raw(self.resolve_deferred(id.raw(), n)))
    }

    #[cold]
    #[inline(never)]
    #[track_caller]
    fn resolve_deferred(&self, raw: u32, n: Node) -> u32 {
        if n.c == 0 {
            std::panic::panic_any(UnforcedRead { raw });
        }
        n.c
    }

    /// Is this handle a `Deferred` node (forced or not)?
    #[inline]
    pub fn is_deferred(&self, id: TermId) -> bool {
        self.below_lazy_floor(id.raw()) == false && self.raw_node(id.raw()).tag == NodeTag::Deferred
    }

    /// Can this raw handle not be (or reach) a `Deferred` node, by its index
    /// alone?  True for every persistent handle and, in eager mode, for
    /// everything ([`Terms::lazy_floor`]).
    #[inline(always)]
    pub(crate) fn below_lazy_floor(&self, raw: u32) -> bool {
        raw & SCRATCH_BIT == 0 || (raw & !SCRATCH_BIT) < self.lazy_floor
    }

    /// Lazy mode only: does this handle reach a `Deferred` node?  `false`
    /// for every persistent handle, and for everything in eager mode.
    #[inline]
    pub(crate) fn is_lazy_raw(&self, raw: u32) -> bool {
        if self.below_lazy_floor(raw) {
            return false;
        }
        let n = self.raw_node(raw);
        n.tag == NodeTag::Deferred || n.flags & FLAG_LAZY != 0
    }

    /// Validate a handle under `--features arena-paranoia`; nothing at all
    /// otherwise.  See [`arena::Paranoia`].
    #[inline]
    #[track_caller]
    pub(crate) fn check_live(&self, raw: u32) {
        if raw & SCRATCH_BIT != 0 {
            self.paranoia.check_node((raw & !SCRATCH_BIT) as usize);
        }
    }

    /// The raw node behind a [`SortId`].  Sorts share the node array with
    /// terms, so this is [`Terms::node`] at a different handle type.
    #[inline]
    #[track_caller]
    pub(crate) fn sort_node(&self, id: SortId) -> Node {
        self.check_live(id.raw());
        self.tier(id.raw()).nodes[id.index()]
    }

    #[inline]
    pub(crate) fn tier_mut(&mut self, tier: Tier) -> &mut Tier1 {
        match tier {
            Tier::Persistent => &mut self.persistent,
            Tier::Scratch => &mut self.scratch,
        }
    }

    /// The free-variable bound of a node: `1 + `the largest free de Bruijn
    /// index, `0` if closed, `u32::MAX` if not known.
    ///
    /// This is the one piece of information upstream does not keep and that
    /// makes eager substitution affordable: `raise n t` is the identity when
    /// `loose(t) == 0`, and `applySubst (Lift k r) t` is the identity when
    /// `loose(t) <= k`.  Upstream has a weaker version (`argInfoFreeVariables`)
    /// that only covers domains and is not consulted by `raise`.
    #[inline]
    #[track_caller]
    pub fn loose(&self, id: TermId) -> u32 {
        self.check_live(id.raw());
        self.tier(id.raw()).loose[id.index()]
    }

    /// The free-variable bound of a sort.
    #[inline]
    #[track_caller]
    pub fn loose_sort(&self, id: SortId) -> u32 {
        self.check_live(id.raw());
        self.tier(id.raw()).loose[id.index()]
    }

    /// The free-variable bound of a level.
    #[inline]
    #[track_caller]
    pub fn loose_level(&self, id: LevelId) -> u32 {
        self.check_live(id.raw());
        self.tier(id.raw()).loose[id.index()]
    }

    /// The free-variable bound of a [`Type`]: the join of its two components.
    #[inline]
    pub fn loose_ty(&self, t: Type) -> u32 {
        arena::loose_join(self.loose(t.term), self.loose_sort(t.sort))
    }

    /// Is this term closed?  O(1).
    #[inline]
    pub fn is_closed(&self, id: TermId) -> bool {
        self.loose(id) == 0
    }

    /// The elimination spine behind an [`Elims`] handle in a given tier.
    ///
    /// Prefer [`Terms::spine`], which derives the tier from the owning node
    /// and so cannot be handed the wrong one.
    #[inline]
    #[track_caller]
    pub fn elims(&self, tier: Tier, es: Elims) -> &[Elim] {
        // The handle names its own tier;
        // `tier` is the caller's belief, checked in debug builds.
        if es.len == 0 {
            return &[];
        }
        let scratch = es.start & SCRATCH_BIT != 0;
        debug_assert!(
            es.len == 0 || scratch == (tier == Tier::Scratch),
            "Terms::elims: a {tier:?} read of a spine handle from the other tier"
        );
        let start = (es.start & !SCRATCH_BIT) as usize;
        let t = if scratch {
            if es.len != 0 {
                self.paranoia.check_elims(start, es.len as usize);
            }
            &self.scratch
        } else {
            &self.persistent
        };
        &t.elims[start..start + es.len as usize]
    }

    /// The spine of a node, in the node's own tier.
    ///
    /// A spine handle is meaningless without its tier, and passing the wrong
    /// one reads an unrelated slab — silently, since both slabs hold `Elim`s.
    /// This accessor makes that unrepresentable for the common case, which is
    /// every case in the reducer.
    #[inline]
    #[track_caller]
    pub fn spine(&self, id: TermId) -> &[Elim] {
        let n = self.raw_node(id.raw());
        // # Bug fix, Wave 4
        //
        // `b` is the elims *start* only for the tags that have a spine
        // (`Var`/`Def`/`Con`/`MetaV`/`Dummy`).  A `Lam` or a `Pi` stores the
        // binder's `Symbol` index there instead, and `Lit`/`Sort`/`Level`/
        // `DontCare` store nothing.  All of them have `len == 0`, so the slice
        // is empty either way — but `&slab[start..start]` still panics when
        // `start > slab.len()`, which is exactly what happens as soon as a
        // binder's symbol index outruns the tier's elims slab.
        //
        // `meta_vars::all_metas_in` walks *every* term node and asks for its
        // spine unconditionally, so this fired on five files of
        // `test/Succeed` (`range start index 29 out of range for slice of
        // length 18`).  Fixing it here rather than at that one call site fixes
        // every caller, and costs one already-loaded comparison.
        if n.len == 0 {
            // A `Deferred` node has no spine of its own (`len` 0): read its
            // memo's.  Off the non-empty path, so that path pays nothing.
            if n.tag == NodeTag::Deferred {
                return self.spine(TermId::from_raw(self.resolve_deferred(id.raw(), n)));
            }
            return &[];
        }
        // The node's own tier, read directly: `id` is already resolved.
        let (start, len) = (n.b as usize, n.len as usize);
        if id.is_scratch() {
            self.paranoia.check_elims(start, len);
        }
        &self.tier(id.raw()).elims[start..start + len]
    }

    /// The spine of a sort node (`MetaS`/`DefS`), in its own tier.
    #[inline]
    #[track_caller]
    pub fn sort_spine(&self, id: SortId) -> &[Elim] {
        self.check_live(id.raw());
        let n = self.tier(id.raw()).nodes[id.index()];
        // Same fix as [`Terms::spine`]: only `MetaS` and `DefS` have a spine,
        // and the other tags' `b` field means something else.
        if n.len == 0 {
            // A deferred sort has no spine of its own: read its memo's.
            if n.tag == NodeTag::Deferred {
                return self.sort_spine(SortId::from_raw(self.resolve_deferred(id.raw(), n)));
            }
            return &[];
        }
        self.elims(
            Tier::of(id.raw()),
            Elims {
                start: tag_start(n.b, n.len, id.raw()),
                len: n.len,
            },
        )
    }

    /// A function-type domain.  Tiered; see [`Tier1::doms`].
    #[inline]
    #[track_caller]
    pub fn dom(&self, d: DomId) -> &Dom {
        let idx = (d.0 & !SCRATCH_BIT) as usize;
        if d.0 & SCRATCH_BIT != 0 {
            self.paranoia.check_dom(idx);
        }
        &self.tier(d.0).doms[idx]
    }

    /// `rewDom`: the `@rewrite` annotation on a domain, if it has one.
    ///
    /// A hash lookup, and only on the paths that ask; an ordinary domain costs
    /// nothing.  See [`RewDom`] for why this is a side table.
    #[inline]
    #[must_use]
    pub fn dom_rew(&self, d: DomId) -> Option<&RewDom> {
        self.rew_doms.get(&d)
    }

    /// Attach a `@rewrite` annotation to a domain.
    #[track_caller]
    pub fn set_dom_rew(&mut self, d: DomId, rew: RewDom) {
        self.rew_doms.insert(d, rew);
    }

    /// `invalidRew`: is this a `@rewrite` domain whose rule was invalidated by
    /// a substitution?
    ///
    /// Upstream:
    ///
    /// ```haskell
    /// invalidRew d = case rewDom d of
    ///   Just (RewDom {rewDomRew = Nothing}) -> True
    ///   _ -> False
    /// ```
    #[inline]
    #[must_use]
    pub fn dom_rew_invalid(&self, d: DomId) -> bool {
        matches!(self.rew_doms.get(&d), Some(r) if r.rule.is_none())
    }

    /// `domEq`: the elaborated equation of a `@rewrite` domain.
    #[inline]
    #[must_use]
    pub fn dom_eq(&self, d: DomId) -> Option<&LocalEquation> {
        self.rew_doms.get(&d).map(|r| &r.eq)
    }

    /// How many `@rewrite` domains exist.  A statistics counter, and the number that
    /// says whether the side table was the right call.
    #[must_use]
    pub fn rew_dom_count(&self) -> usize {
        self.rew_doms.len()
    }

    pub fn con_head(&self, c: ConHeadId) -> &ConHead {
        match self.con_heads.get(c.0 as usize) {
            Some(Some(h)) => h,
            _ => panic!("ConHeadId {} was never interned in this state", c.0),
        }
    }
    /// The literal behind a handle.  Borrowed from the table, or built for an
    /// immediate natural (see [`Terms::intern_literal`]).
    pub fn literal(&self, l: LitId) -> std::borrow::Cow<'_, Literal> {
        if l.0 & LIT_IMM_BIT != 0 {
            std::borrow::Cow::Owned(Literal::LitNat(num_bigint::BigInt::from(l.0 & !LIT_IMM_BIT)))
        } else {
            std::borrow::Cow::Borrowed(match self.literals.get(l.key() as usize) {
                Some(Some(x)) => x,
                _ => global_ids::literals()
                    .get(l.key())
                    .unwrap_or_else(|| panic!("LitId {} was never interned", l.key())),
            })
        }
    }
    /// The `ArgInfo` behind a handle: this state's copy if it interned it,
    /// else the process-wide representative ([`global_ids`]).
    #[inline]
    #[track_caller]
    pub fn arg_info(&self, i: ArgInfoId) -> &ArgInfo {
        match self.arg_infos.get(i.0 as usize) {
            Some(a) => a,
            None => global_arg_info(i),
        }
    }
    /// The name behind a [`QNameId`]; the `qname()` accessor.
    #[inline]
    #[must_use]
    pub fn qname(&self, q: QNameId) -> &QName {
        self.qnames.qname(q)
    }
    /// [`Self::qname`], or `None` for a handle the table did not produce.
    #[inline]
    #[must_use]
    pub fn qname_opt(&self, q: QNameId) -> Option<&QName> {
        self.qnames.get(q)
    }

    /// [`QNames::lookup`].
    #[must_use]
    pub fn lookup_qname(&self, q: &QName) -> Option<QNameId> {
        self.qnames.lookup(q)
    }

    /// The name with the spelling this occurrence carries
    /// ([`QNames::spelled_text`]): upstream's `QName` value at it.
    #[must_use]
    pub fn qname_as_spelled(&self, q: QNameId) -> QName {
        let mut n = self.qnames.qname(q).clone();
        n.name.concrete = self.qnames.spelled_text(q).clone();
        n
    }
    /// The whole name table, for the statistics and the serialiser.
    #[inline]
    #[must_use]
    pub fn qnames(&self) -> &QNames {
        &self.qnames
    }
    /// The `MetaId` behind a [`MetaIdx`]; the meta counterpart of
    /// [`Terms::qname`].
    ///
    /// `#[inline]` matters: [`Terms::term`] and [`Terms::sort`] call this on
    /// every `MetaV`/`MetaS` decode, which is on the arena's hottest read path.
    #[inline]
    #[must_use]
    pub fn meta_id(&self, m: MetaIdx) -> MetaId {
        self.meta_ids.meta_id(m)
    }
    /// The whole meta table, for the statistics and the serialiser.
    #[inline]
    #[must_use]
    pub fn meta_ids(&self) -> &MetaIds {
        &self.meta_ids
    }
    /// The `NamedName` behind a handle, as [`Terms::arg_info`].
    pub fn named_name(&self, n: NamedNameId) -> Option<&NamedName> {
        if n == NamedNameId::NONE {
            return None;
        }
        match self.named_names.get(n.0 as usize) {
            Some(Some(x)) => Some(x),
            _ => global_ids::named_names()
                .get(n.0)
                .unwrap_or_else(|| panic!("NamedNameId {} was never interned", n.0))
                .as_ref(),
        }
    }

    /// Intern a `Maybe NamedName`, returning the four-byte handle a `Dom`
    /// stores.
    ///
    /// # Why this exists
    ///
    /// `named_names` was a private `Vec` with a reader and no writer, so it
    /// held only its `None` sentinel and no `Dom` could ever carry a name.
    /// Upstream's `Dom` has `domName :: Maybe NamedName` and uses it for
    /// `{x = p}` argument-by-name; without a writer the interface serialiser
    /// has to *refuse* every named `Dom` rather than encode it, and
    /// `rules/term.rs`'s `mk_dom` has nothing to set. This is the same shape
    /// of gap `intern_pattern_info` closed, found the same way.
    ///
    /// Keyed on the `NamedName` itself rather than scanned, for the reason
    /// given on [`Terms::intern_pattern_info`]: the table is as varied as the
    /// argument names in the source, so a scan would be quadratic in it.
    /// `Ranged`'s `Hash` and `PartialEq` both ignore the range, exactly as
    /// upstream's do, so two occurrences of the same name at different source
    /// positions share a handle.
    pub fn intern_named_name(&mut self, n: Option<NamedName>) -> NamedNameId {
        let Some(n) = n else {
            return NamedNameId::NONE;
        };
        if let Some(&id) = self.named_name_intern.get(&n) {
            return id;
        }
        let key = Some(n);
        let id = NamedNameId(global_ids::named_names().intern(&key, global_ids::fx(&key)));
        let Some(n) = key else { unreachable!() };
        self.named_name_intern.insert(n.clone(), id);
        put_local(&mut self.named_names, id.0, n);
        id
    }

    /// How many named names this state holds, the `None` sentinel
    /// included.
    pub fn named_name_count(&self) -> usize {
        self.named_name_intern.len() + 1
    }
    /// The `PatternInfo` behind a handle, as [`Terms::arg_info`].
    pub fn pattern_info(&self, p: PatternInfoId) -> &PatternInfo {
        match self.pattern_infos.get(p.0 as usize) {
            Some(Some(x)) => x,
            _ => global_ids::pattern_infos()
                .get(p.0)
                .unwrap_or_else(|| panic!("PatternInfoId {} was never interned", p.0)),
        }
    }

    /// Intern a `PatternInfo`, returning the four-byte handle a pattern stores.
    ///
    /// `Agda.Syntax.Internal`'s `PatternInfo` is `PatternInfo { patOrigin ::
    /// PatOrigin, patAsNames :: [Name] }`, and every pattern constructor
    /// carries one.  This is the writer for [`Terms::pattern_info`]'s table,
    /// which did not exist: `pattern_infos` was a private `Vec` with a reader
    /// and no writer, so it stayed empty and the reader panicked on every
    /// handle — including the `PatternInfoId(0)` that `compiled_clause.rs`,
    /// `patterns/match.rs` and the coverage checker all write for a
    /// system-generated pattern.  Slot 0 is now seeded with
    /// `defaultPatternInfo` ([`PatternInfoId::DEFAULT`]), so that handle reads
    /// back as what its writers meant by it.
    ///
    /// # Why a hash map and not `intern_arg_info`'s linear scan
    ///
    /// [`Terms::intern_arg_info`] scans because a development has a few dozen
    /// distinct `ArgInfo`s.  That argument does not carry over: `patAsNames`
    /// makes a `PatternInfo` as varied as the `x@p` patterns in the source, so
    /// the table is O(as-patterns) and a scan would be quadratic in it.  The
    /// map is keyed by the `PatternInfo` itself, which is `Eq` and (now)
    /// `Hash`, so the handle is canonical: equal `PatternInfo`s get equal
    /// `PatternInfoId`s, which is what lets a serialised clause be compared by
    /// handle.
    pub fn intern_pattern_info(&mut self, p: PatternInfo) -> PatternInfoId {
        if p == PatternInfo::default() {
            return PatternInfoId::DEFAULT;
        }
        if let Some(&id) = self.pattern_info_intern.get(&p) {
            return id;
        }
        let id = PatternInfoId(global_ids::pattern_infos().intern(&p, global_ids::fx(&p)));
        self.pattern_info_intern.insert(p.clone(), id);
        put_local(&mut self.pattern_infos, id.0, p);
        id
    }

    /// How many distinct `PatternInfo`s this state has interned, slot 0
    /// included.
    pub fn pattern_info_count(&self) -> usize {
        self.pattern_info_intern.len() + 1
    }
    #[inline]
    #[track_caller]
    pub fn subst(&self, s: SubstId) -> Subst {
        if s.0 & SCRATCH_BIT != 0 {
            self.paranoia.check_subst((s.0 & !SCRATCH_BIT) as usize);
            self.substs_s[(s.0 & !SCRATCH_BIT) as usize]
        } else {
            self.substs[s.0 as usize]
        }
    }

    /// The terms of a [`Subst::Cons`] run.
    #[inline]
    #[track_caller]
    pub fn subst_run(&self, r: TermSlice) -> &[TermId] {
        if r.start & SCRATCH_BIT != 0 {
            let s = (r.start & !SCRATCH_BIT) as usize;
            self.paranoia.check_subst_terms(s, r.len as usize);
            &self.subst_terms_s[s..s + r.len as usize]
        } else {
            &self.subst_terms[r.start as usize..r.start as usize + r.len as usize]
        }
    }

    /// The view of a term node.
    #[inline]
    pub fn term(&self, id: TermId) -> Term {
        self.term_of(id, self.raw_node(id.raw()))
    }

    /// [`Terms::term`] of a node already read at `id` (`raw_node(id)`), so
    /// that [`Terms::view`] reads it once.
    pub(crate) fn term_of(&self, id: TermId, n: Node) -> Term {
        let spine = Elims {
            start: tag_start(n.b, n.len, id.raw()),
            len: n.len,
        };
        match n.tag {
            NodeTag::Var => Term::Var(n.a, spine),
            NodeTag::Lam => Term::Lam(
                ArgInfoId(n.a),
                Abs {
                    name: Symbol::from_index(n.b),
                    kind: abs_kind(n.flags),
                    body: TermId::from_raw(n.c),
                },
            ),
            NodeTag::Lit => Term::Lit(LitId(n.a)),
            NodeTag::Def => Term::Def(QNameId(n.a), spine),
            NodeTag::Con => Term::Con(ConHeadId(n.a), con_info(n.flags), spine),
            NodeTag::Pi => Term::Pi(
                DomId(n.a),
                Abs {
                    name: Symbol::from_index(n.b),
                    kind: abs_kind(n.flags),
                    body: Type {
                        sort: SortId::from_raw(n.c),
                        term: TermId::from_raw(n.d),
                    },
                },
            ),
            NodeTag::Sort => Term::Sort(SortId::from_raw(n.a)),
            NodeTag::Level => Term::Level(LevelId::from_raw(n.a)),
            NodeTag::MetaV => Term::MetaV(self.meta_id(MetaIdx(n.a)), spine),
            NodeTag::DontCare => Term::DontCare(TermId::from_raw(n.a)),
            NodeTag::Dummy => {
                let k = if n.flags & FLAG_BRAVE != 0 {
                    DummyKind::DummyBrave(TermId::from_raw(n.a))
                } else {
                    DummyKind::DummyNamed(Symbol::from_index(n.a))
                };
                Term::Dummy(k, spine)
            }
            // Out of line: a forced deferred node reads as its memo, an
            // unforced one panics.
            NodeTag::Deferred => self.term_deferred(id, n),
            _ => panic!("not a Term node: {:?}", n.tag),
        }
    }

    /// The view of a sort node.
    pub fn sort(&self, id: SortId) -> Sort {
        let n = self.tier(id.raw()).nodes[id.index()];
        let spine = Elims {
            start: tag_start(n.b, n.len, id.raw()),
            len: n.len,
        };
        match n.tag {
            NodeTag::Univ => Sort::Univ(univ(n.flags), LevelId::from_raw(n.a)),
            NodeTag::Inf => Sort::Inf(univ(n.flags), n.a),
            NodeTag::SizeUniv => Sort::SizeUniv,
            NodeTag::LockUniv => Sort::LockUniv,
            NodeTag::LevelUniv => Sort::LevelUniv,
            NodeTag::IntervalUniv => Sort::IntervalUniv,
            NodeTag::PiSort => Sort::PiSort(
                DomId(n.a),
                SortId::from_raw(n.b),
                Abs {
                    name: Symbol::from_index(n.c),
                    kind: abs_kind(n.flags),
                    body: SortId::from_raw(n.d),
                },
            ),
            NodeTag::FunSort => Sort::FunSort(SortId::from_raw(n.a), SortId::from_raw(n.b)),
            NodeTag::UnivSort => Sort::UnivSort(SortId::from_raw(n.a)),
            NodeTag::MetaS => Sort::MetaS(self.meta_id(MetaIdx(n.a)), spine),
            NodeTag::DefS => Sort::DefS(QNameId(n.a), spine),
            NodeTag::DummyS => Sort::DummyS(Symbol::from_index(n.a)),
            // A deferred sort: a forced
            // one reads as its memo, an unforced one is an `UnforcedRead`.
            NodeTag::Deferred => self.sort(SortId::from_raw(self.resolve_deferred(id.raw(), n))),
            _ => panic!("not a Sort node: {:?}", n.tag),
        }
    }

    /// The view of a level node.
    pub fn level(&self, id: LevelId) -> Level {
        let n = self.tier(id.raw()).nodes[id.index()];
        debug_assert_eq!(n.tag, NodeTag::Max);
        Level {
            constant: n.a,
            plus: PlusSlice {
                start: tag_start(n.b, n.len, id.raw()),
                len: n.len,
            },
        }
    }

    /// The summands of a level.
    #[track_caller]
    pub fn plus(&self, tier: Tier, p: PlusSlice) -> &[PlusLevel] {
        // Self-describing, as [`Terms::elims`].
        if p.len == 0 {
            return &[];
        }
        let scratch = p.start & SCRATCH_BIT != 0;
        debug_assert!(
            p.len == 0 || scratch == (tier == Tier::Scratch),
            "Terms::plus: a {tier:?} read of a level-summand handle from the other tier"
        );
        let start = (p.start & !SCRATCH_BIT) as usize;
        let t = if scratch {
            if p.len != 0 {
                self.paranoia.check_plus(start, p.len as usize);
            }
            &self.scratch
        } else {
            &self.persistent
        };
        &t.plus[start..start + p.len as usize]
    }

    /// The summands of a level, in the level's own tier.
    #[inline]
    pub fn level_plus(&self, id: LevelId) -> &[PlusLevel] {
        let l = self.level(id);
        self.plus(Tier::of(id.raw()), l.plus)
    }

    /// Allocate a node, hash-consing it in the persistent tier.
    ///
    /// The intern key is the 20 raw bytes.  That works because spines, domains
    /// and everything else a node points at are themselves canonical, so two
    /// structurally equal terms have byte-equal nodes.
    /// It is also the **single allocation point**: one predictable branch
    /// here turns arena exhaustion into an Agda error instead of an OOM kill,
    /// and it is where the persistent-child invariant is enforced.
    #[track_caller]
    pub(crate) fn alloc(&mut self, tier: Tier, n: Node, loose: u32) -> u32 {
        match tier {
            Tier::Persistent => {
                assert!(
                    n.tag != NodeTag::Deferred,
                    "a deferred node in the persistent tier; materialise it first"
                );
                // The invariant that makes a scratch-id leak unreachable: nothing
                // persistent may reference anything scratch.  Checked at the
                // point of *creation*, so the report names the culprit rather
                // than some later innocent read.
                for c in arena::node_children(&n).into_iter().flatten() {
                    assert!(
                        c & SCRATCH_BIT == 0,
                        "a persistent {:?} node was built over a scratch child; promote it first",
                        n.tag
                    );
                }
                if let Some(&id) = self.intern.get(&n) {
                    return id.raw();
                }
                let idx = self.persistent.nodes.len() as u32;
                assert!(idx < SCRATCH_BIT, "persistent term arena exhausted");
                assert!(
                    self.node_budget == 0 || idx < self.node_budget,
                    "persistent node budget of {} nodes exhausted",
                    self.node_budget
                );
                self.persistent.nodes.push(n);
                self.persistent.loose.push(loose);
                self.intern.insert(n, TermId::from_raw(idx));
                idx
            }
            Tier::Scratch => {
                let mut n = n;
                if self.lazy_floor != u32::MAX && self.lazy_children(&n) {
                    n.flags |= FLAG_LAZY;
                }
                let idx = self.scratch.nodes.len() as u32;
                assert!(idx < SCRATCH_BIT, "scratch term arena exhausted");
                self.scratch.nodes.push(n);
                self.scratch.loose.push(loose);
                self.paranoia.born_node(idx as usize);
                idx | SCRATCH_BIT
            }
        }
    }

    /// Does a scratch node about to be allocated reach a `Deferred` node
    /// through a child?  The children are the lazy positions.
    #[inline(never)]
    fn lazy_children(&self, n: &Node) -> bool {
        let elim_lazy = |e: &Elim| match *e {
            Elim::Apply(_, t) => self.is_lazy_raw(t.raw()),
            Elim::Proj(..) => false,
            Elim::IApply(x, y, r) => {
                self.is_lazy_raw(x.raw()) || self.is_lazy_raw(y.raw()) || self.is_lazy_raw(r.raw())
            }
        };
        match n.tag {
            NodeTag::Var | NodeTag::Def | NodeTag::Con | NodeTag::MetaV | NodeTag::Dummy => {
                (n.tag == NodeTag::Dummy && n.flags & FLAG_BRAVE != 0 && self.is_lazy_raw(n.a))
                    || (n.len != 0
                        && self.scratch.elims[n.b as usize..n.b as usize + n.len as usize]
                            .iter()
                            .any(elim_lazy))
            }
            NodeTag::Lam => self.is_lazy_raw(n.c),
            // The codomain's sort and the domain's sort are lazy positions
            // too.
            NodeTag::Pi => {
                let dom = self.dom(DomId(n.a));
                self.is_lazy_raw(dom.value.raw())
                    || dom.sort.is_some_and(|s| self.is_lazy_raw(s.raw()))
                    || self.is_lazy_raw(n.c)
                    || self.is_lazy_raw(n.d)
            }
            NodeTag::DontCare => self.is_lazy_raw(n.a),
            _ => false,
        }
    }

    /// Allocate `Deferred { body, rho }` (scratch, unforced) with the given
    /// free-variable bound.  Only [`crate::substitute::lazy::defer`] calls this.
    pub(crate) fn alloc_deferred(&mut self, body: TermId, rho: SubstId, loose: u32) -> TermId {
        debug_assert!(
            self.subst_mode.is_lazy(),
            "a deferred node was built in eager mode (RAGDA_SUBST=eager)"
        );
        debug_assert!(!self.is_deferred(body) || self.raw_node(body.raw()).c != 0);
        let n = Node {
            tag: NodeTag::Deferred,
            flags: FLAG_LAZY,
            len: 0,
            a: body.raw(),
            b: rho.0,
            c: 0,
            d: 0,
        };
        let raw = self.alloc(Tier::Scratch, n, loose);
        self.lazy_floor = self.lazy_floor.min(raw & !SCRATCH_BIT);
        TermId::from_raw(raw)
    }

    /// Record the result `r` of forcing the deferred node `d`: overwrite the
    /// slot with `r` when `r` is scratch, keep the indirection `c = r` when
    /// it is persistent.  `r` itself
    /// stays: [`Terms::force`] hands out `r`, never the slot, because a cut
    /// can turn the slot back into a deferred node under a holder that then
    /// reads it through `&Terms`.
    pub(crate) fn set_memo(&mut self, d: TermId, r: TermId) {
        debug_assert!(!self.is_deferred(r), "a memo must be a real node");
        let i = d.index();
        let old = self.scratch.nodes[i];
        debug_assert_eq!(old.tag, NodeTag::Deferred);
        debug_assert_eq!(old.c, 0, "forcing a forced deferred node");
        if !r.is_scratch() {
            // A scratch slot cannot hold a persistent node's fields: a
            // spine's tier is read from the handle that owns it
            // (`tag_start`).  Persistent nodes are never freed: no log.
            self.scratch.nodes[i].c = r.raw();
            return;
        }
        let ri = r.index();
        let rn = self.scratch.nodes[ri];
        let rl = self.scratch.loose[ri];
        let old_loose = self.scratch.loose[i];
        self.scratch.nodes[i] = rn;
        self.scratch.loose[i] = rl;
        if cfg!(feature = "cut-check") {
            self.forced_slots.push((i as u32, self.scratch.nodes.len() as u32));
        }
        // `r` older than the slot is not enough to skip the log.  `r` may be
        // a slot that an earlier force filled in place: its fields then name
        // nodes younger than `r`, possibly younger than this slot too, and
        // the copy above has just given them to this slot.  A cut that
        // restores `r` must restore this slot with it, or it keeps handles
        // into the freed range (and, once those indices are re-used, reads
        // an unrelated term).  A restorable slot is lazy, so the flag finds
        // it; its own entry is still in the log, at a key no larger than the
        // last one, so the running maximum below covers what it reaches.
        // (The flag is also set on a node that merely has a deferred child;
        // logging that one is harmless, the slot is only un-forced earlier
        // than it had to be.)
        if ri > i || rn.flags & FLAG_LAZY != 0 {
            // The slot now points at nodes younger than itself.  The key is
            // the running maximum of the results, so the log is sorted by
            // key whatever order forces finish in, and a suffix pop in
            // [`Terms::unforce_from`] reaches every slot whose contents
            // reach at or above a mark.
            // The slot is restorable: a cut at or below `key` turns it back
            // into a deferred node.  It therefore counts as lazy, so that
            // `materialise` rebuilds it into a fresh node rather than hand
            // out the slot (a materialised term must stay deferred-free
            // across cuts, for the `&Terms` readers it feeds: level atoms),
            // and so that every node built over it is lazy too.
            self.scratch.nodes[i].flags |= FLAG_LAZY;
            // The key is at least the slot's own index.  With an older
            // result (`ri < i`) and an empty log it would otherwise be below
            // the slot: a cut between the two frees the slot and keeps its
            // entry, and a later, lower cut then restores a slot that is
            // already in a hole (agda-categories
            // `Categories.Functor.Monoidal.Properties`: "read of reclaimed
            // scratch slot" inside `unforce_from`).
            let key = self.force_log.last().map_or(0, |e| e.key).max(ri as u32).max(i as u32);
            self.force_log.push(ForceLogEntry {
                slot: i as u32,
                key,
                body: old.a,
                rho: old.b,
                loose: old_loose,
            });
        }
    }

    /// Record the result `r` of forcing the deferred **sort** `d`: always as
    /// the indirection `c = r`, never in place.  Strict sort positions (sort
    /// nodes, `Sort` terms) take the forced result, and a slot that a cut
    /// could turn back into a deferred node must never be what they hold;
    /// with the indirection the slot stays a `Deferred` node and `r` is the
    /// only real node.  A younger scratch `r` is logged exactly as
    /// [`Terms::set_memo`] logs a force in place, so a cut that frees `r`
    /// clears the memo.
    pub(crate) fn set_memo_indirect(&mut self, d: TermId, r: TermId) {
        debug_assert!(!self.is_deferred(r), "a memo must be a real node");
        let i = d.index();
        let old = self.scratch.nodes[i];
        debug_assert_eq!(old.tag, NodeTag::Deferred);
        debug_assert_eq!(old.c, 0, "forcing a forced deferred node");
        self.scratch.nodes[i].c = r.raw();
        if !r.is_scratch() {
            return;
        }
        if cfg!(feature = "cut-check") {
            self.forced_slots.push((i as u32, self.scratch.nodes.len() as u32));
        }
        let ri = r.index();
        if ri > i || self.scratch.nodes[ri].flags & FLAG_LAZY != 0 {
            let key = self.force_log.last().map_or(0, |e| e.key).max(ri as u32).max(i as u32);
            let loose = self.scratch.loose[i];
            self.force_log.push(ForceLogEntry {
                slot: i as u32,
                key,
                body: old.a,
                rho: old.b,
                loose,
            });
        }
    }

    /// `arena-paranoia`: once [`Terms::unforce_from`] has run, no node that
    /// survives a cut at `mark` may name a node at or above it.  A node never
    /// points at a younger one except through a slot forced in place, and
    /// the force log restores exactly those; a slot it misses is caught here,
    /// at the cut, with its index, instead of at whichever later read lands
    /// in the freed range (or, after re-use, nowhere at all).  Only lazy
    /// nodes can be affected, and none is older than the lazy floor.
    fn assert_no_young_child_below(&mut self, mark: &ScratchMark) {
        if cfg!(feature = "cut-check") {
            self.cut_check(mark);
        }
        if !arena::Paranoia::enabled() || self.lazy_floor == u32::MAX {
            return;
        }
        let hw = (mark.nodes as usize).min(self.scratch.nodes.len());
        let mut kids = Vec::new();
        for k in (self.lazy_floor as usize)..hw {
            if self.paranoia.node_dead(k) || self.scratch.nodes.in_hole(k) {
                continue;
            }
            if self.scratch.nodes[k].flags & FLAG_LAZY == 0 {
                continue;
            }
            self.assert_node_names_nothing_young(k, mark, &mut kids, "arena-paranoia");
        }
    }

    /// Panic if scratch node `k`, which survives a cut at `mark`, names a
    /// node (or, for a deferred node, a substitution or memo) at or above it.
    fn assert_node_names_nothing_young(&self, k: usize, mark: &ScratchMark, kids: &mut Vec<TermId>, who: &str) {
        let young = |raw: u32| raw & SCRATCH_BIT != 0 && (raw & !SCRATCH_BIT) >= mark.nodes;
        let n = self.scratch.nodes[k];
        if n.tag == NodeTag::Deferred {
            let rho_young = n.b & SCRATCH_BIT != 0 && (n.b & !SCRATCH_BIT) >= mark.substs;
            assert!(
                !young(n.a) && !rho_young && !young(n.c),
                "{who}: deferred node {k} (below a cut at {}) names a body, substitution or \
                 memo at or above it",
                mark.nodes
            );
            return;
        }
        kids.clear();
        crate::substitute::lazy::lazy_children(self, TermId::from_raw(k as u32 | SCRATCH_BIT), kids);
        if let Some(c) = kids.iter().find(|c| young(c.raw())) {
            panic!(
                "{who}: node {k} (below a cut at {}) holds child {:#x} at or above it: a slot \
                 forced in place that the force log does not restore",
                mark.nodes,
                c.raw()
            );
        }
    }

    /// `--features cut-check`: the same invariant as the `arena-paranoia`
    /// scan, checked only where it can break, so that whole libraries can be
    /// run under it at normal speed (the paranoia scan visits every lazy node
    /// below every cut, and a paranoia build keeps the whole index space).
    ///
    /// A node below a cut can name a node above it only if it is a slot
    /// forced in place *after* the cut's mark was taken: when the mark was
    /// taken nothing above it existed.  [`Terms::set_memo`] records each
    /// force with the scratch high-water mark at that moment, which is
    /// monotone along the record, so the forces since the mark are a suffix.
    /// Each is popped here: its slot is either freed by this cut, or restored
    /// to a deferred node, or it is checked.
    fn cut_check(&mut self, mark: &ScratchMark) {
        let mut kids = Vec::new();
        while let Some(&(slot, hw)) = self.forced_slots.last() {
            if hw <= mark.nodes {
                break;
            }
            self.forced_slots.pop();
            let k = slot as usize;
            if slot >= mark.nodes || k >= self.scratch.nodes.len() || self.scratch.nodes.in_hole(k) {
                continue;
            }
            self.assert_node_names_nothing_young(k, mark, &mut kids, "cut-check");
        }
    }

    /// Every node at or above `nodes` is being freed (truncation or
    /// reclamation, not compaction, which moves survivors up): if the lazy
    /// floor is among them, no deferred node survives.
    fn cut_lazy_floor(&mut self, nodes: u32) {
        if nodes <= self.lazy_floor {
            self.lazy_floor = u32::MAX;
        }
    }

    /// Restore every slot forced in place whose contents reach at or above
    /// `nodes` to its `Deferred` form, before the scratch tier is cut back
    /// to `nodes` or collected above it.
    /// Returns the smallest key popped (`u32::MAX` if none): every
    /// node allocated after one of those forces is at or above it.
    /// Pop the [`Terms::defer_memo`] entries whose node is at or above
    /// `nodes`, as [`Terms::unforce_from`] would, and hand back the live ones
    /// (in log order), for the reduction collector to carry across.
    pub(crate) fn take_defer_entries_from(&mut self, nodes: u32) -> Vec<(u32, u32, u32)> {
        let mut out = Vec::new();
        while let Some(&(node, body, rho)) = self.defer_log.last() {
            if node < nodes {
                break;
            }
            self.defer_log.pop();
            if self.defer_memo.get(&(body, rho)) == Some(&(node | SCRATCH_BIT)) {
                self.defer_memo.remove(&(body, rho));
                out.push((node, body, rho));
            }
        }
        out.reverse();
        out
    }

    pub(crate) fn unforce_from(&mut self, nodes: u32) -> u32 {
        // Any cut may clear a memo a deep-forced region relies on, or free
        // one of its keys.
        if !self.deep_forced.is_empty() {
            if self.deep_forced.capacity() > 1 << 14 {
                self.deep_forced = Default::default();
            } else {
                self.deep_forced.clear();
            }
        }
        // A deferred node at or above the mark is freed or moved: forget it.
        // What stays is older than the mark, and so are its body and its
        // substitution (a node never points at a younger one), so no key
        // that stays can come to name anything else.
        //
        // Every memo entry has a log entry (the log may also hold stale
        // ones), and the log is sorted by node: when the whole log goes, so
        // does the whole memo, and one sweep of a well-filled table is
        // cheaper than a scattered probe per entry.
        if self.defer_log.first().is_some_and(|e| e.0 >= nodes)
            && self.defer_memo.len().saturating_mul(8) >= self.defer_memo.capacity()
        {
            self.defer_log.clear();
            self.defer_memo.clear();
        }
        while let Some(&(node, body, rho)) = self.defer_log.last() {
            if node < nodes {
                break;
            }
            self.defer_log.pop();
            // One probe: remove the entry only if it is this node's.
            if let std::collections::hash_map::Entry::Occupied(e) = self.defer_memo.entry((body, rho)) {
                if *e.get() == node | SCRATCH_BIT {
                    e.remove();
                }
            }
        }
        let mut lowest = u32::MAX;
        while let Some(&e) = self.force_log.last() {
            if e.key < nodes {
                break;
            }
            self.force_log.pop();
            lowest = e.key;
            let i = e.slot as usize;
            self.scratch.nodes[i] = Node {
                tag: NodeTag::Deferred,
                flags: FLAG_LAZY,
                len: 0,
                a: e.body,
                b: e.rho,
                c: 0,
                d: 0,
            };
            self.scratch.loose[i] = e.loose;
        }
        lowest
    }

    /// Recompute `FLAG_LAZY` on every live scratch node in `[from, high
    /// water)`, in index order, after [`Terms::unforce_from`] restored slots
    /// that nodes there may reach.  Each
    /// node's children are older than it once the restore is done, so one
    /// pass in index order reads only final flags.
    pub(crate) fn recompute_lazy_flags(&mut self, from: u32) {
        let hw = self.scratch.nodes.len();
        let mut k = (from as usize).max(self.lazy_floor as usize);
        while k < hw {
            // One live run `[k, end)` at a time.
            k = self.scratch.nodes.live_floor(k);
            let end = self.scratch.nodes.next_hole_start(k).min(hw);
            while k < end {
                let mut n = self.scratch.nodes[k];
                if n.tag != NodeTag::Deferred && !self.paranoia.node_dead(k) {
                    n.flags &= !FLAG_LAZY;
                    if self.lazy_children(&n) {
                        n.flags |= FLAG_LAZY;
                    }
                    self.scratch.nodes[k] = n;
                }
                k += 1;
            }
        }
    }


    /// Cap the number of persistent nodes, so that exhaustion is an Agda error
    /// rather than an OOM kill.  `0` disables the cap.
    pub fn set_node_budget(&mut self, nodes: u32) {
        self.node_budget = nodes;
    }

    /// A watermark for the whole scratch tier.
    ///
    /// Take one at a problem boundary — after a constraint is solved, after a
    /// clause is checked, after a top-level conversion problem completes — and
    /// hand it back to [`Terms::truncate_scratch`].
    ///
    /// **Known limitation**: one very large single problem
    /// (checking one enormous definition) accumulates scratch with no reset
    /// point.  The mitigation is to place reset points *inside* the clause
    /// checker as well as between clauses, and to fail against the node budget
    /// rather than swap.  When the clause checker lands it must take a mark per
    /// left-hand side, not per definition.
    pub fn scratch_mark(&self) -> ScratchMark {
        ScratchMark {
            nodes: self.scratch.nodes.len() as u32,
            elims: self.scratch.elims.len() as u32,
            plus: self.scratch.plus.len() as u32,
            doms: self.scratch.doms.len() as u32,
            substs: self.substs_s.len() as u32,
            subst_terms: self.subst_terms_s.len() as u32,
        }
    }

    /// Is the scratch tier's *index space* nearly used up?
    ///
    /// Reclaimed scratch indices are never handed out again
    /// ([`Terms::reclaim_scratch`]), so a declaration that allocates and
    /// frees billions of nodes runs out of handles (`SCRATCH_BIT`) long
    /// before it runs out of memory, and the allocator's `assert!` then
    /// aborts the process (TypeTopology's `Ordinals.BuraliForti`).  The
    /// hubs of the checker ([`crate::conversion::compare_as`],
    /// [`crate::reduce::whnf_with`]) test this first and refuse instead, while
    /// a quarter of a billion handles of every kind are still left for the
    /// step in progress.
    #[must_use]
    pub fn scratch_index_space_low(&self) -> bool {
        const HEADROOM: usize = 1 << 28;
        let limit = SCRATCH_BIT as usize - HEADROOM;
        self.scratch.nodes.len() >= limit
            || self.scratch.elims.len() >= limit
            || self.scratch.plus.len() >= limit
            || self.scratch.doms.len() >= limit
            || self.substs_s.len() >= limit
            || self.subst_terms_s.len() >= limit
    }

    /// The scratch node slab's logical high-water mark: how many scratch
    /// nodes were ever allocated.  For `RAGDA_MEM_CENSUS`.
    #[must_use]
    pub fn scratch_nodes_hw(&self) -> usize {
        self.scratch.nodes.len()
    }

    /// Reclaim everything in the scratch tier allocated since `mark`.
    ///
    /// O(1): four `Vec::truncate`s.  This is how reduction garbage — well over
    /// 90% of all allocation — is freed.
    ///
    /// # Deviation from the previous signature
    ///
    /// The mark covers all four slabs, not just the node array.  Truncating
    /// the nodes alone leaks the spines, the level summands and the domains,
    /// which between them are most of the bytes.
    ///
    /// **Safety obligation**: no live handle may point above `mark`.  That is
    /// enforced statically for long-lived state by [`Persistent`],
    /// structurally for the persistent tier by the child check in
    /// [`Terms::alloc`], and dynamically for everything else by
    /// `--features arena-paranoia`, under which this marks the range dead
    /// instead of truncating so that a stale handle cannot alias a later
    /// allocation.
    pub fn truncate_scratch(&mut self, mark: ScratchMark) {
        debug_assert!(
            mark.nodes as usize <= self.scratch.nodes.len()
                && mark.elims as usize <= self.scratch.elims.len()
                && mark.plus as usize <= self.scratch.plus.len()
                && mark.doms as usize <= self.scratch.doms.len(),
            "scratch marks must be released in stack order"
        );
        self.unforce_from(mark.nodes);
        self.assert_no_young_child_below(&mark);
        self.cut_lazy_floor(mark.nodes);
        self.subst_stats.cut(mark.nodes, false);
        if self.promo_hi > mark.nodes {
            self.promo.clear();
            self.promo_hi = 0;
        }
        self.paranoia.kill(&mark);
        if arena::Paranoia::enabled() {
            // Keep the index space; see `arena::Paranoia`.  The slabs stay as
            // they are, so a surviving handle names a dead slot and every read
            // of it panics with the epoch that killed it.
            return;
        }
        self.scratch.nodes.truncate(mark.nodes as usize);
        self.scratch.loose.truncate(mark.nodes as usize);
        self.scratch.elims.truncate(mark.elims as usize);
        self.scratch.plus.truncate(mark.plus as usize);
        self.scratch.doms.truncate(mark.doms as usize);
        self.substs_s.truncate(mark.substs as usize);
        self.subst_info_s.truncate(mark.substs as usize);
        self.subst_terms_s.truncate(mark.subst_terms as usize);
    }

    /// Free everything in the scratch tier allocated since `mark`, **without
    /// re-using its indices** ([`slab::Slab::reclaim`]): a handle that survives
    /// into the reclaimed range panics on its first read instead of aliasing
    /// a later node.  This is what makes reclamation at a declaration boundary
    /// safe against a promotion this port forgot: the failure mode is a crash
    /// (a refusal), never a wrong answer.
    ///
    /// The caller's obligation is that nothing it will read again lives above
    /// `mark` — long-lived state must have been promoted
    /// (`TCState::promote_since`).
    pub fn reclaim_scratch(&mut self, mark: ScratchMark) {
        self.unforce_from(mark.nodes);
        self.assert_no_young_child_below(&mark);
        self.cut_lazy_floor(mark.nodes);
        self.subst_stats.cut(mark.nodes, false);
        self.paranoia.kill(&mark);
        // Memo entries for reclaimed keys are dead but harmless: reclaimed
        // indices are never handed out again, so no new node can hit them.
        // Only bound the table's size.
        if self.promo.len() > (1 << 20) {
            self.promo.clear();
            self.promo_hi = 0;
        }
        // Keys at or above `mark` are now in a hole, so a later local
        // truncation (which only re-uses indices above every hole) cannot
        // collide with them.
        self.promo_hi = self.promo_hi.min(mark.nodes);
        self.scratch.nodes.reclaim(mark.nodes as usize);
        self.scratch.loose.reclaim(mark.nodes as usize);
        self.scratch.elims.reclaim(mark.elims as usize);
        self.scratch.plus.reclaim(mark.plus as usize);
        self.scratch.doms.reclaim(mark.doms as usize);
        self.substs_s.reclaim(mark.substs as usize);
        self.subst_info_s.reclaim(mark.substs as usize);
        self.subst_terms_s.reclaim(mark.subst_terms as usize);
    }

    /// Give back the scratch tier's storage capacity beyond what it holds
    /// (and a floor of `keep` slots per slab), once a module's check has
    /// reclaimed its scratch: the tier is otherwise as large as the largest
    /// check this state ever made.  Capacity only; no handle changes.
    pub fn release_scratch_capacity(&mut self, keep: usize) {
        self.scratch.nodes.shrink_capacity(keep);
        self.scratch.loose.shrink_capacity(keep);
        self.scratch.elims.shrink_capacity(keep);
        self.scratch.plus.shrink_capacity(keep);
        self.scratch.doms.shrink_capacity(keep);
        self.substs_s.shrink_capacity(keep);
        self.subst_info_s.shrink_capacity(keep);
        self.subst_terms_s.shrink_capacity(keep);
    }

    /// Where the persistent tier stands: what [`Terms::release_persistent_since`]
    /// gives back down to.
    #[must_use]
    pub fn persistent_mark(&self) -> PersistentMark {
        PersistentMark {
            nodes: self.persistent.nodes.len() as u32,
            elims: self.persistent.elims.len() as u32,
            plus: self.persistent.plus.len() as u32,
            doms: self.persistent.doms.len() as u32,
            substs: self.substs.len() as u32,
            subst_terms: self.subst_terms.len() as u32,
            elim_log: self.elim_log.len() as u32,
            plus_log: self.plus_log.len() as u32,
        }
    }

    /// Give back everything the persistent tier gained since `m`: the
    /// nodes, spines, level summands, domains and substitutions, with their
    /// hash-consing entries.  A module of the cone checked from source is
    /// taken back out of its state once its interface is written
    /// (`TCState::restore_module_checkpoint`), and what its check left in
    /// the persistent tier is garbage that no table of the state reaches
    /// any more: upstream checks the module in `createInterfaceIsolated`'s
    /// `freshTCM` (`Interaction/Imports.hs:1218`), whose heap goes with it.
    ///
    /// The slabs are truncated to `m` and the indices handed out again (see
    /// the end of the body for `--features persistent-poison`, under which
    /// they are not and a read of a released handle panics).  The intern
    /// tables lose the released entries, so hash-consing never answers a
    /// released handle.
    ///
    /// Nothing in the persistent tier below `m` can point into the released
    /// range: a node, spine, summand, domain or substitution only ever
    /// points at older ones (checked at creation, [`Terms::alloc`]).
    pub fn release_persistent_since(&mut self, m: PersistentMark) {
        let nodes_hw = self.persistent.nodes.len() as u32;
        debug_assert!(m.nodes <= nodes_hw && m.elim_log as usize <= self.elim_log.len());
        // Hash-consing: every persistent node, spine, summand run and domain
        // is interned at creation, under its own contents.
        for i in m.nodes..nodes_hw {
            let n = self.persistent.nodes[i as usize];
            if self.intern.get(&n).is_some_and(|t| t.raw() == i) {
                self.intern.remove(&n);
            }
        }
        let elims_hw = self.persistent.elims.len() as u32;
        for k in m.elim_log as usize..self.elim_log.len() {
            let start = self.elim_log[k];
            let end = self.elim_log.get(k + 1).copied().unwrap_or(elims_hw);
            let es: Vec<Elim> = self.persistent.elims[start as usize..end as usize].to_vec();
            let h = Elims { start, len: es.len() as u16 };
            let spelled = es.iter().any(|e| matches!(e, Elim::Proj(_, q) if q.spelling() != 0));
            if spelled {
                let key: Box<[(u8, u32, u32, u32)]> = es
                    .iter()
                    .map(|e| match *e {
                        Elim::Apply(i, t) => (0, i.0, t.raw(), 0),
                        Elim::Proj(o, q) => (1, o as u32, q.0, 0),
                        Elim::IApply(x, y, r) => (2, x.raw(), y.raw(), r.raw()),
                    })
                    .collect();
                if self.spelled_elim_intern.get(&key) == Some(&h) {
                    self.spelled_elim_intern.remove(&key);
                }
            } else if self.elim_intern.get(&es[..]) == Some(&h) {
                self.elim_intern.remove(&es[..]);
            }
        }
        let plus_hw = self.persistent.plus.len() as u32;
        for k in m.plus_log as usize..self.plus_log.len() {
            let start = self.plus_log[k];
            let end = self.plus_log.get(k + 1).copied().unwrap_or(plus_hw);
            let ps: Vec<PlusLevel> = self.persistent.plus[start as usize..end as usize].to_vec();
            let h = PlusSlice { start, len: ps.len() as u16 };
            if self.plus_intern.get(&ps[..]) == Some(&h) {
                self.plus_intern.remove(&ps[..]);
            }
        }
        for i in m.doms..self.persistent.doms.len() as u32 {
            let k = DomKey::of(&self.persistent.doms[i as usize]);
            if self.dom_intern.get(&k) == Some(&DomId(i)) {
                self.dom_intern.remove(&k);
            }
        }
        self.rew_doms.retain(|d, _| d.is_scratch() || d.0 < m.doms);
        // Memos whose keys or values may be released handles.  The
        // promotion memo maps scratch handles to persistent ones; the
        // deferred-node memo is keyed on `(body, substitution)`, either of
        // which may be persistent; the deep-forced set holds raw handles.
        self.promo.clear();
        self.promo_hi = 0;
        self.deep_forced.clear();
        let dead_node = |raw: u32| raw & SCRATCH_BIT == 0 && raw >= m.nodes;
        let dead_subst = |raw: u32| raw & SCRATCH_BIT == 0 && raw >= m.substs;
        let memo = &mut self.defer_memo;
        self.defer_log.retain(|&(node, body, rho)| {
            if dead_node(body) || dead_subst(rho) {
                if memo.get(&(body, rho)) == Some(&(node | SCRATCH_BIT)) {
                    memo.remove(&(body, rho));
                }
                false
            } else {
                true
            }
        });
        self.defer_memo.retain(|&(body, rho), _| !dead_node(body) && !dead_subst(rho));
        // The slabs.  Truncated, so the indices are handed out again: that is
        // only sound because nothing reaches the range (see above), which
        // `--features persistent-poison` tests: there the range becomes a
        // hole ([`slab::Slab::reclaim`]) whose indices are never re-used and
        // whose every read panics, so a handle that outlived the release is
        // a crash instead of a silent alias.  (Holes are not the default: a
        // read below a hole goes through the slab's page table, and the
        // level-summand and domain slabs, whose per-module ranges are smaller
        // than a page, then fall to its binary search: +15% instructions on
        // 1lab.)
        #[cfg(feature = "persistent-poison")]
        {
            self.persistent.nodes.reclaim(m.nodes as usize);
            self.persistent.loose.reclaim(m.nodes as usize);
            self.persistent.elims.reclaim(m.elims as usize);
            self.persistent.plus.reclaim(m.plus as usize);
            self.persistent.doms.reclaim(m.doms as usize);
            self.substs.reclaim(m.substs as usize);
            self.subst_terms.reclaim(m.subst_terms as usize);
        }
        #[cfg(not(feature = "persistent-poison"))]
        {
            self.persistent.nodes.truncate(m.nodes as usize);
            self.persistent.loose.truncate(m.nodes as usize);
            self.persistent.elims.truncate(m.elims as usize);
            self.persistent.plus.truncate(m.plus as usize);
            self.persistent.doms.truncate(m.doms as usize);
            self.substs.truncate(m.substs as usize);
            self.subst_terms.truncate(m.subst_terms as usize);
        }
        self.subst_info_p.truncate((m.substs as usize).min(self.subst_info_p.len()));
        self.elim_log.truncate(m.elim_log as usize);
        self.plus_log.truncate(m.plus_log as usize);
    }

    /// Is this raw node handle (term, sort or level) scratch and at or above
    /// the promotion floor?  See [`Terms::floor`].
    #[inline]
    pub fn young(&self, raw: u32) -> bool {
        raw & SCRATCH_BIT != 0 && (raw & !SCRATCH_BIT) >= self.floor.nodes
    }

    /// [`Terms::young`] for a domain handle.
    #[inline]
    pub fn young_dom(&self, d: DomId) -> bool {
        d.0 & SCRATCH_BIT != 0 && (d.0 & !SCRATCH_BIT) >= self.floor.doms
    }

    /// [`Terms::young`] for a [`Subst::Cons`] run.
    #[inline]
    pub fn young_subst_run(&self, r: TermSlice) -> bool {
        r.start & SCRATCH_BIT != 0 && (r.start & !SCRATCH_BIT) >= self.floor.subst_terms
    }

    /// [`Terms::young`] for a substitution handle.
    #[inline]
    pub fn young_subst(&self, s: SubstId) -> bool {
        s.0 & SCRATCH_BIT != 0 && (s.0 & !SCRATCH_BIT) >= self.floor.substs
    }

    /// Set the promotion floor (see [`Terms::floor`]); `None` resets it.
    pub fn set_floor(&mut self, m: Option<ScratchMark>) {
        if m.is_some() {
            self.pass_memo = Some(FxHashMap::default());
            self.pass_dom_memo = Some(FxHashMap::default());
        } else {
            self.pass_memo = None;
            self.pass_dom_memo = None;
        }
        self.floor = m.unwrap_or(ScratchMark {
            nodes: 0,
            elims: 0,
            plus: 0,
            doms: 0,
            substs: 0,
            subst_terms: 0,
        });
    }

    /// A one-line memory census of the arena, for `RAGDA_MEM_CENSUS`.
    pub fn census(&self) -> String {
        format!(
            "persistent nodes={} elims={} plus={} doms={} | scratch live nodes={} (hw {}) elims={} plus={} doms={} | substs={} subst_terms={} | intern={} elim_intern={} dom_intern={} | literals={} lit_buckets={}",
            self.persistent.nodes.len(),
            self.persistent.elims.len(),
            self.persistent.plus.len(),
            self.persistent.doms.len(),
            self.scratch.nodes.live(),
            self.scratch.nodes.len(),
            self.scratch.elims.live(),
            self.scratch.plus.live(),
            self.scratch.doms.live(),
            self.substs.len(),
            self.subst_terms.len(),
            self.intern.len(),
            self.elim_intern.len(),
            self.dom_intern.len(),
            self.literal_count(),
            self.lit_intern.len(),
        )
    }

    /// Bytes held by the arena's flat tables (vector capacities, and hash
    /// tables at `capacity * (key + value + 1)`), by table, for the memory
    /// census.  Heap owned *by* entries (boxed keys, `QName` parts) is not
    /// followed except where noted.
    pub fn mem_bytes(&self) -> Vec<(&'static str, usize)> {
        use std::mem::size_of;
        fn map<K, V, S>(m: &std::collections::HashMap<K, V, S>) -> usize {
            m.capacity() * (size_of::<K>() + size_of::<V>() + 1)
        }
        fn tier(t: &Tier1) -> usize {
            t.nodes.heap_bytes() + t.loose.heap_bytes() + t.elims.heap_bytes() + t.plus.heap_bytes() + t.doms.heap_bytes()
        }
        let boxed_elims: usize = self.elim_intern.keys().map(|k| k.len() * size_of::<Elim>()).sum();
        vec![
            ("terms.persistent", tier(&self.persistent)),
            ("terms.scratch", tier(&self.scratch)),
            ("terms.intern", map(&self.intern)),
            ("terms.elim_intern", map(&self.elim_intern) + boxed_elims),
            ("terms.plus+dom_intern", map(&self.plus_intern) + map(&self.dom_intern) + map(&self.spelled_elim_intern)),
            (
                "terms.substs",
                pslab_bytes(&self.substs)
                    + self.substs_s.heap_bytes()
                    + self.subst_terms_s.heap_bytes()
                    + pslab_bytes(&self.subst_terms)
                    + self.subst_info_s.heap_bytes()
                    + self.subst_info_p.capacity() * 8,
            ),
            ("terms.promo", map(&self.promo)),
            (
                "terms.qnames(flat)",
                self.qnames.names.capacity() * size_of::<Option<agda_syntax::abstract_syntax::name::QName>>()
                    + self.qnames.order.capacity() * 4 + map(&self.qnames.ids),
            ),
            ("terms.meta_ids", self.meta_ids.metas.capacity() * size_of::<MetaId>() + map(&self.meta_ids.ids)),
            (
                "terms.other",
                self.arg_infos.capacity() * size_of::<ArgInfo>()
                    + self.arg_info_ids.capacity() * size_of::<ArgInfoId>()
                    + self.pattern_infos.capacity() * size_of::<Option<PatternInfo>>()
                    + map(&self.pattern_info_intern)
                    + self.named_names.capacity() * size_of::<Option<NamedName>>()
                    + map(&self.named_name_intern)
                    + self.con_heads.capacity() * size_of::<Option<ConHead>>()
                    + self.literals.capacity() * size_of::<Option<Literal>>()
                    + self.forced_slots.capacity() * 8,
            ),
        ]
    }

    /// Scratch slots actually held in memory (nodes, spine elements, level
    /// summands, domains).
    pub fn scratch_live(&self) -> (usize, usize, usize, usize) {
        (
            self.scratch.nodes.live(),
            self.scratch.elims.live(),
            self.scratch.plus.live(),
            self.scratch.doms.live(),
        )
    }

    /// Bytes of scratch allocated since `mark`, across all five slabs.
    ///
    /// The reduction machine bounds its own memory in bytes rather than in
    /// reduction steps (see `reduce::LiveHeapGuard`), because bytes are
    /// what runs out; this is the term arena's share of the total.  Reported
    /// rather than enforced here: the arena has no idea which allocations
    /// belong to a runaway.
    ///
    /// Counts `len`, not `capacity`: a `Vec` that grew and was truncated keeps
    /// its buffer, and charging a machine for scratch a previous one released
    /// would make the bound depend on history.
    pub fn scratch_bytes_since(&self, mark: ScratchMark) -> u64 {
        fn grew<T>(v: &slab::Slab<T>, then: u32) -> u64 {
            (v.len() as u64).saturating_sub(then as u64) * std::mem::size_of::<T>() as u64
        }
        grew(&self.scratch.nodes, mark.nodes)
            + grew(&self.scratch.loose, mark.nodes)
            + grew(&self.scratch.elims, mark.elims)
            + grew(&self.scratch.plus, mark.plus)
            + grew(&self.scratch.doms, mark.doms)
    }

    /// Nodes live in each tier: the statistics counters.
    pub fn node_counts(&self) -> (usize, usize) {
        (self.persistent.nodes.len(), self.scratch.nodes.live())
    }

    /// Distinct persistent nodes.  The intern hit rate is
    /// reported, and interning is to be revisited if it is below ~30%
    /// on Cubical.
    pub fn intern_size(&self) -> usize {
        self.intern.len()
    }

    /// Intern a `QName`, returning the four-byte handle the nodes store.
    ///
    /// Unlike [`Terms::intern_arg_info`] this is a hash lookup rather than a
    /// linear scan: a development has a few dozen distinct `ArgInfo`s but tens
    /// of thousands of names.
    #[inline]
    pub fn intern_qname(&mut self, q: QName) -> QNameId {
        self.qnames.intern(q)
    }

    /// [`QNames::intern_stored`].
    pub fn intern_stored_qname(&mut self, q: QName) -> QNameId {
        self.qnames.intern_stored(q)
    }

    /// [`QNames::intern_decoded`], for the interface reader.
    pub fn intern_decoded_qname(&mut self, q: QName) -> QNameId {
        self.qnames.intern_decoded(q)
    }

    /// [`QNames::len`].
    #[must_use]
    pub fn qname_count(&self) -> usize {
        self.qnames.len()
    }

    /// [`QNames::forget_module_since`].
    pub fn forget_module_qnames_since(&mut self, mark: usize) {
        self.qnames.forget_module_since(mark);
    }

    /// [`QNames::begin_module`].
    pub fn begin_module_qnames(&mut self) {
        self.qnames.begin_module();
    }

    /// [`QNames::mark_spelled_in_image`], for the interface reader.
    pub fn mark_qname_spelled_in_image(&mut self, q: QNameId) {
        self.qnames.mark_spelled_in_image(q);
    }

    /// A `LitQName` literal for the occurrence `q`, carrying its spelling
    /// (see [`LitId`]): upstream's `quoteName x = Lit (LitQName x)`
    /// (`Quote.hs:352`) keeps `x`'s `nameConcrete`.
    pub fn lit_qname(&mut self, q: QNameId) -> LitId {
        let l = self.intern_literal(Literal::LitQName(Box::new(self.qname(q).clone())));
        l.with_spelling(q.spelling())
    }

    /// The name a `LitQName` literal holds, with the spelling of the
    /// occurrence it was made from ([`Terms::lit_qname`]).  Not
    /// `intern_qname` of the table's `QName`: the table keeps whichever
    /// spelling was interned first for the name.
    pub fn lit_qname_id(&mut self, l: LitId) -> Option<QNameId> {
        let q = match &*self.literal(l) {
            Literal::LitQName(q) => (**q).clone(),
            _ => return None,
        };
        Some(self.qnames.intern_stored(q).with_spelling(l.spelling()))
    }

    /// Intern a `MetaId`, returning the four-byte handle a `MetaV`/`MetaS`
    /// node stores.  See [`MetaIdx`] for why a meta is not stored directly.
    #[inline]
    pub fn intern_meta_id(&mut self, m: MetaId) -> MetaIdx {
        self.meta_ids.intern(m)
    }

    /// [`MetaIds::intern_image`], for the interface reader.
    pub fn intern_image_meta_id(&mut self, m: MetaId) -> MetaIdx {
        self.meta_ids.intern_image(m)
    }

    /// Intern a [`ConHead`].
    ///
    /// **Added by the Wave-2 evaluator** (`reduce.rs`): `con_heads` and
    /// `literals` were private fields with a reader and no writer, so nothing
    /// outside this module could build a `Con` or a `Lit` node at all.
    ///
    /// `ConHead`'s `Eq` is by `conName` alone (upstream's), which is exactly
    /// the identity a handle wants: two `ConHead`s with the same name are the
    /// same constructor, and the field list is derived data.
    pub fn intern_con_head(&mut self, c: ConHead) -> ConHeadId {
        if let Some(&id) = self.con_head_intern.get(&c.name) {
            // The field list is derived data, and a head built without it (a
            // placeholder for a constructor whose definition is read later)
            // must not hide the one that has it.
            if !c.fields.is_empty() && self.con_head(id).fields.is_empty() {
                self.mark_field_names(&c.fields);
                self.con_head_mut(id).fields = c.fields;
                self.forget_con_field_infos(id);
            }
            return id;
        }
        self.mark_field_names(&c.fields);
        let k = c.name.index();
        let id = ConHeadId(global_ids::con_head_ids().intern(&k, global_ids::fx(&k)));
        self.con_head_intern.insert(c.name, id);
        put_local(&mut self.con_heads, id.0, c);
        id
    }

    /// Set `conFields` of an interned head: a data constructor's projections
    /// (`Rules/Data.hs:303-318`) are named after the head was first built
    /// (`rules::data_comp::define_projections`).
    pub fn set_con_head_fields(&mut self, c: ConHeadId, fields: Box<[Arg<QNameId>]>) {
        self.mark_field_names(&fields);
        self.con_head_mut(c).fields = fields;
        self.forget_con_field_infos(c);
    }

    /// `intern_arg_info(default_arg_info())`, remembered: `arg_infos` only
    /// grows and holds no two equal entries, so the id never changes.
    pub fn default_arg_info_id(&mut self) -> ArgInfoId {
        if let Some(id) = self.default_arg_info_id {
            return id;
        }
        let id = self.intern_arg_info(agda_syntax::common::default_arg_info());
        self.default_arg_info_id = Some(id);
        id
    }

    fn con_head_mut(&mut self, c: ConHeadId) -> &mut ConHead {
        match self.con_heads.get_mut(c.0 as usize) {
            Some(Some(h)) => h,
            _ => panic!("ConHeadId {} was never interned in this state", c.0),
        }
    }

    fn forget_con_field_infos(&mut self, c: ConHeadId) {
        if let Some(e) = self.con_field_infos.get_mut(c.0 as usize) {
            *e = None;
        }
    }

    /// The head's fields, each with its `ArgInfo` interned: what
    /// `intern_arg_info` returns for each field's info, in field order,
    /// computed once per head (and again only after its fields are set).
    pub fn con_field_infos(&mut self, c: ConHeadId) -> smallvec::SmallVec<[(ArgInfoId, QNameId); 8]> {
        let i = c.0 as usize;
        if let Some(Some(v)) = self.con_field_infos.get(i) {
            return smallvec::SmallVec::from_slice(v);
        }
        let n = self.con_head(c).fields.len();
        let mut v: Vec<(ArgInfoId, QNameId)> = Vec::with_capacity(n);
        for k in 0..n {
            let (info, q) = {
                let a = &self.con_head(c).fields[k];
                (a.info.clone(), *a.un_arg())
            };
            v.push((self.intern_arg_info(info), q));
        }
        if self.con_field_infos.len() <= i {
            self.con_field_infos.resize(i + 1, None);
        }
        let out = smallvec::SmallVec::from_slice(&v);
        self.con_field_infos[i] = Some(v.into_boxed_slice());
        out
    }

    fn mark_field_names(&mut self, fields: &[Arg<QNameId>]) {
        for f in fields {
            let i = f.un_arg().index() as usize;
            if self.field_names.len() <= i / 64 {
                self.field_names.resize(i / 64 + 1, 0);
            }
            self.field_names[i / 64] |= 1 << (i % 64);
        }
    }

    /// Is `f` a `conFields` entry of some interned constructor head?  May
    /// answer `true` for a name that no longer is one.
    #[inline]
    pub fn is_field_name(&self, f: QNameId) -> bool {
        let i = f.index() as usize;
        self.field_names.get(i / 64).is_some_and(|w| w & (1 << (i % 64)) != 0)
    }

    /// Look a constructor handle up by name without interning.
    pub fn lookup_con_head(&self, q: QNameId) -> Option<ConHeadId> {
        self.con_head_intern.get(&q).copied()
    }

    /// Intern a `Literal`.
    ///
    /// Canonical, so `LitId` equality *is* `Literal` equality — which
    /// `compiled_clause`'s sorted `lit_branches` table already assumes and
    /// which the evaluator's literal/constructor duality for naturals relies
    /// on.
    ///
    /// `Literal` is `Eq` but not `Hash` (it contains an `f64`), so the index
    /// is a hash bucket over a cheap hand-rolled key with an `Eq` scan inside
    /// the bucket.  O(1), and it does not require changing `Literal`.
    ///
    /// # Immediate naturals
    ///
    /// A `LitNat n` with `0 <= n < 2^31` is not entered in the table at all:
    /// its id is `LIT_IMM_BIT | n`.  The table never shrinks, and the
    /// evaluator's literal/constructor duality makes a fresh natural per step
    /// of a loop counting down (`foo (suc n) = foo n`), so a million-step
    /// loop left a million entries (~130 bytes each: the `Literal`, its
    /// `BigInt` digits and the bucket) behind for good -- the whole
    /// remaining per-step slope of `Succeed/Issue2159` scaled up, once the
    /// machine's own heaps were collected.  Canonicity is kept *by
    /// construction*: every small natural, from whatever source and in
    /// whichever session, gets the same id, so `LitId` equality is still
    /// `Literal` equality and no consumer has to change.  (A scratch tier
    /// of literals would have broken that: a scratch `5` and a persistent
    /// `5` would be two ids, and `Case::lit_branch` looks keys up by id.)
    pub fn intern_literal(&mut self, l: Literal) -> LitId {
        if let Literal::LitNat(n) = &l {
            if let Ok(k) = u32::try_from(n) {
                if k < LIT_IMM_BIT {
                    return LitId(LIT_IMM_BIT | k);
                }
            }
        }
        /// Consistent with `Eq`: equal literals have equal tags and payloads.
        /// Collisions are resolved by the `Eq` scan inside the bucket.
        ///
        /// **That sentence used to be false for two of the seven arms, and it
        /// was the bug.**  `LitQName` and `LitMeta` hashed `format!("{x:?}")`,
        /// the *derived* `Debug`, which prints every field — including the
        /// ranges.  Their `Eq` ignores ranges: `QName`'s compares the `NameId`
        /// alone and `TopLevelModuleName`'s the interned parts alone.  So the
        /// same name written in two places hashed to two buckets, the `Eq`
        /// scan inside one bucket never saw the other, and `intern_literal`
        /// handed back two different `LitId`s for two equal literals.
        ///
        /// Everything downstream assumes the opposite — the doc comment above
        /// says so ("`LitId` equality *is* `Literal` equality"), and
        /// `compiled_clause`'s `lit_branches` is a table keyed by `LitId`.  A
        /// literal pattern therefore could not match its own literal: `f
        /// (quote a) = true` applied to `quote a` fell through to the
        /// catch-all.  It was invisible until now only because nothing in the
        /// build produced a `LitQName` — `quote` was refused — and `LitMeta`
        /// still has no producer.
        ///
        /// The arms now call the types' own `Hash`, which is the only thing
        /// that keeps the two in step when either `Eq` changes.
        fn lit_hash(l: &Literal) -> u64 {
            use std::hash::{Hash, Hasher};
            let mut h = rustc_hash::FxHasher::default();
            match l {
                Literal::LitNat(n) => {
                    0u8.hash(&mut h);
                    n.to_string().hash(&mut h);
                }
                Literal::LitWord64(w) => {
                    1u8.hash(&mut h);
                    w.hash(&mut h);
                }
                // `doubleToWord64`, which is what `Eq` compares: every NaN is
                // one key.  Hashing `to_bits` put GHC's `0/0`
                // (`0xFFF8…`) and Rust's `f64::NAN` (`0x7FF8…`) in two
                // buckets, so two `Eq` NaNs interned to two `LitId`s.
                Literal::LitFloat(f) => {
                    2u8.hash(&mut h);
                    agda_utils::float::double_to_word64(*f).hash(&mut h);
                }
                Literal::LitString(s) => {
                    3u8.hash(&mut h);
                    s.hash(&mut h);
                }
                Literal::LitChar(c) => {
                    4u8.hash(&mut h);
                    c.hash(&mut h);
                }
                // `QName`'s `Hash` is its `NameId`, which is exactly what its
                // `Eq` compares.
                Literal::LitQName(q) => {
                    5u8.hash(&mut h);
                    q.hash(&mut h);
                }
                // `LitMetaPayload` derives both, and its `TopLevelModuleName`
                // hashes and compares the module id, ignoring the range in
                // both.
                Literal::LitMeta(m) => {
                    6u8.hash(&mut h);
                    m.hash(&mut h);
                }
            }
            h.finish()
        }
        let h = lit_hash(&l);
        if let Some(bucket) = self.lit_intern.get(&h) {
            for &id in bucket.iter() {
                if self.literals[id.0 as usize].as_ref() == Some(&l) {
                    return id;
                }
            }
        }
        let id = LitId(global_ids::literals().intern(&l, h));
        assert!(id.0 < (1 << LitId::INDEX_BITS), "literal table exhausted");
        put_local(&mut self.literals, id.0, l);
        self.lit_intern.entry(h).or_default().push(id);
        self.literal_count += 1;
        id
    }

    /// How many distinct constructors have been interned.  A statistics counter.
    pub fn con_head_count(&self) -> usize {
        self.con_head_intern.len()
    }
    /// How many distinct literals have been interned.  A statistics counter.
    pub fn literal_count(&self) -> usize {
        self.literal_count
    }

    /// Intern an `ArgInfo`.
    pub fn intern_arg_info(&mut self, info: ArgInfo) -> ArgInfoId
    where
        ArgInfo: PartialEq,
    {
        if let Some(h) = self.arg_info_hint {
            if self.arg_info(h) == &info {
                return h;
            }
        }
        let found = self.arg_info_ids.iter().copied().find(|&i| self.arg_info(i) == &info);
        let id = match found {
            Some(i) => i,
            None => {
                // Never a class this state holds, so its slot (if any) holds
                // the global representative: the first value this state
                // interns for it is the one it keeps.
                let id = ArgInfoId(global_ids::arg_infos().intern(&info, 0));
                let k = id.0 as usize;
                while self.arg_infos.len() < k {
                    let g = global_arg_info(ArgInfoId(self.arg_infos.len() as u32)).clone();
                    self.arg_infos.push(g);
                }
                if k < self.arg_infos.len() {
                    self.arg_infos[k] = info;
                } else {
                    self.arg_infos.push(info);
                }
                self.arg_info_ids.push(id);
                id
            }
        };
        self.arg_info_hint = Some(id);
        id
    }

    /// Push a substitution node, in the scratch tier.
    ///
    /// Substitutions are tiered like terms: almost all of them are built by
    /// `absApp`, `instantiate` and friends and die immediately, and the
    /// only long-lived holder is a checkpoint, whose substitution
    /// `TCState::promote_since` rebuilds with [`Terms::push_subst_persistent`].
    pub fn push_subst(&mut self, s: Subst) -> SubstId {
        if s == Subst::IdS {
            return SubstId::ID;
        }
        let i = self.substs_s.len() as u32;
        assert!(i < SCRATCH_BIT, "scratch substitution arena exhausted");
        // The summary is computed on first use ([`Terms::subst_info`]): most
        // substitutions are never the `rho` of a `defer`.
        self.substs_s.push(s);
        self.paranoia.born_subst(i as usize);
        self.subst_info_s.push(SUBST_INFO_UNSET);
        SubstId(i | SCRATCH_BIT)
    }

    /// `(C, S)` with `bound(rho, k) <= max(C, k + S)` for every `k`, where
    /// `bound(rho, k)` is the free-variable bound of `applySubst rho t` for
    /// a `t` whose bound is `k`.
    /// Memoised per substitution (scratch or persistent), computed on first use: a walk
    /// down the chain to the first node that has one, folded back up.
    /// Iterative along chains; a composition's two halves recurse (on the
    /// composition depth, with a stack guard).
    pub(crate) fn subst_info(&mut self, s: SubstId) -> (u32, i32) {
        let get = |t: &Terms, x: SubstId| -> Option<(u32, i32)> {
            if x == SubstId::ID {
                Some((0, 0))
            } else if x.0 & SCRATCH_BIT != 0 {
                t.paranoia.check_subst((x.0 & !SCRATCH_BIT) as usize);
                let v = t.subst_info_s[(x.0 & !SCRATCH_BIT) as usize];
                (v != SUBST_INFO_UNSET).then_some(v)
            } else {
                t.subst_info_p.get(x.0 as usize).copied().filter(|&v| v != SUBST_INFO_UNSET)
            }
        };
        if let Some(v) = get(self, s) {
            return v;
        }
        // The chain from `s` down to a known summary, outermost first.
        let mut chain: smallvec::SmallVec<[SubstId; 8]> = smallvec::SmallVec::new();
        let mut cur = s;
        let mut base = (0u32, 0i32);
        loop {
            if let Some(v) = get(self, cur) {
                base = v;
                break;
            }
            chain.push(cur);
            match self.subst(cur) {
                Subst::IdS | Subst::EmptyS | Subst::Compose { .. } => break,
                Subst::Cons { tail, .. }
                | Subst::Wk { tail, .. }
                | Subst::Lift { tail, .. }
                | Subst::Strengthen { tail, .. } => cur = tail,
            }
        }
        let mut info = base;
        while let Some(x) = chain.pop() {
            let node = self.subst(x);
            info = match node {
                Subst::Compose { outer, inner } => {
                    let (i, o) = agda_utils::stack::ensure_sufficient_stack(|| {
                        (self.subst_info(inner), self.subst_info(outer))
                    });
                    self.subst_info_step(node, i, o)
                }
                _ => self.subst_info_step(node, info, (0, 0)),
            };
            if x.0 & SCRATCH_BIT != 0 {
                self.subst_info_s[(x.0 & !SCRATCH_BIT) as usize] = info;
            } else {
                let i = x.0 as usize;
                if self.subst_info_p.len() <= i {
                    self.subst_info_p.resize(self.substs.len().max(i + 1), SUBST_INFO_UNSET);
                }
                self.subst_info_p[i] = info;
            }
        }
        info
    }

    /// One layer of the summary, given the tail's (or a composition's inner
    /// half's) and, for a composition, the outer half's.
    fn subst_info_step(&self, s: Subst, (ct, st): (u32, i32), (co, so): (u32, i32)) -> (u32, i32) {
        use arena::{loose_join, LOOSE_UNKNOWN};
        let shift = |c: u32, n: i64| -> u32 {
            if c == 0 || c == LOOSE_UNKNOWN {
                c
            } else {
                let v = c as i64 + n;
                if v <= 0 {
                    0
                } else if v >= LOOSE_UNKNOWN as i64 {
                    LOOSE_UNKNOWN
                } else {
                    v as u32
                }
            }
        };
        let sat = |v: i64| -> i32 { v.clamp(i32::MIN as i64 / 4, i32::MAX as i64 / 4) as i32 };
        match s {
            Subst::IdS => (0, 0),
            // Every variable is gone: the bound is 0 whatever `k`.
            Subst::EmptyS => (0, i32::MIN / 4),
            Subst::Cons { terms, .. } => {
                let r = self.subst_run(terms).iter().fold(0, |a, &u| loose_join(a, self.loose(u)));
                (loose_join(r, ct), sat(st as i64 - terms.len as i64))
            }
            Subst::Wk { n, .. } => (shift(ct, n as i64), sat(st as i64 + n as i64)),
            // `i < n` maps to `Var i` (bound <= n); the rest is the tail raised by `n`.
            Subst::Lift { n, .. } => (loose_join(n, shift(ct, n as i64)), st),
            Subst::Strengthen { n, .. } => (ct, sat(st as i64 - n as i64)),
            // bound(outer, bound(inner, k)) <= max(Co, max(Ci, k + Si) + So).
            Subst::Compose { .. } => (loose_join(co, shift(ct, so as i64)), sat(st as i64 + so as i64)),
        }
    }

    /// Push a substitution node in the persistent tier.  Its tail and terms
    /// must be persistent.
    pub fn push_subst_persistent(&mut self, s: Subst) -> SubstId {
        if s == Subst::IdS {
            return SubstId::ID;
        }
        self.substs.push(s);
        SubstId((self.substs.len() - 1) as u32)
    }

    /// `lookupS`, fused with weakening.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream's original `lookupS` was
    ///
    /// ```haskell
    /// Wk n rho -> applySubst (raiseS n) (lookupS rho i)
    /// ```
    ///
    /// which materialises an intermediate raised term at every `Wk`/`Lift`
    /// layer.  Upstream's `e6cba50efb` ("Optimize lookupS by accumulating
    /// weakenings", now `lookupS'` in `Substitute/Class.hs`) replaces it with
    /// a shift accumulator, and that is what is done here.  Combined with the
    /// flattened [`Subst::Cons`] runs, the whole lookup is a short loop over a
    /// handful of nodes with no allocation.
    ///
    /// Returns either an index into the target context (for a variable) or the
    /// term to substitute together with the shift still to apply.
    #[inline]
    pub fn lookup_subst(&self, s: SubstId, i: u32) -> SubstLookup {
        match self.try_lookup_subst(s, i) {
            Some(l) => l,
            None => panic!("lookupS: strengthening applied to a term with free variables"),
        }
    }

    /// [`Terms::lookup_subst`], with `None` where upstream's `lookupS` is
    /// `throwImpossible err` (`Substitute/Class.hs`: a `Strengthen err n`
    /// met with `i < n`).  Upstream's is a lazy value, and an error only if
    /// something demands it; a caller that must not demand the entry (lazy
    /// composition) suspends on `None` instead.
    pub fn try_lookup_subst(&self, mut s: SubstId, mut i: u32) -> Option<SubstLookup> {
        let mut shift: u32 = 0;
        loop {
            match self.subst(s) {
                Subst::IdS => return Some(SubstLookup::Var(shift + i)),
                Subst::EmptyS => panic!("lookupS: EmptyS"),
                Subst::Cons { terms, tail } => {
                    if (i as usize) < terms.len as usize {
                        let t = self.subst_run(terms)[i as usize];
                        return Some(SubstLookup::Term { term: t, shift });
                    }
                    i -= terms.len;
                    s = tail;
                }
                Subst::Wk { n, tail } => {
                    shift += n;
                    s = tail;
                }
                Subst::Lift { n, tail } => {
                    if i < n {
                        return Some(SubstLookup::Var(shift + i));
                    }
                    shift += n;
                    i -= n;
                    s = tail;
                }
                Subst::Strengthen { n, tail } => {
                    if i < n {
                        return None;
                    }
                    i -= n;
                    s = tail;
                }
                // Looking up through a pending composition substitutes, which
                // allocates: the caller does it.
                Subst::Compose { .. } => {
                    return Some(SubstLookup::Composed { compose: s, i, shift });
                }
            }
        }
    }
}

/// The result of [`Terms::lookup_subst`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SubstLookup {
    /// A de Bruijn variable in the target context.
    Var(u32),
    /// A term, still to be raised by `shift`.
    Term { term: TermId, shift: u32 },
    /// `raise shift (applySubst outer (lookupS inner i))` for `compose =
    /// Compose outer inner`: a lookup that reached a composition.
    Composed { compose: SubstId, i: u32, shift: u32 },
}

/* -------------------------------------------------------------------------- */
/* Arena construction, promotion, and the validation mode                     */
/* -------------------------------------------------------------------------- */

/// The term constructors, [`Terms::promote`], and the `arena-paranoia`
/// validation mode.
///
/// A child module rather than a separate file's worth of `Terms` because the
/// arena's *declaration* — the tiers, the intern tables, the single allocation
/// point — belongs next to the datatypes it stores, while its ~700 lines of
/// constructors and the deep-copy promotion do not.  Child modules can see
/// this module's private items, so `Terms`' fields stay private to
/// `syntax_internal` as a whole.
pub mod arena;
/// Upstream's syntactic `Ord Term`, the order `levelMax` canonicalises by.
pub mod ord;
pub(crate) mod slab;
/// Collection of the scratch tier above a mark, for the reduction machine.
pub(crate) mod compact;
/// `--features subst-stats`: what eager substitution builds and what is read.
pub mod subst_stats;

/* -------------------------------------------------------------------------- */
/* Flag bits                                                                  */
/* -------------------------------------------------------------------------- */

pub(crate) const FLAG_NO_ABS: u8 = 1;
pub(crate) const FLAG_BRAVE: u8 = 2;
/// Some child of this scratch node is a `Deferred` node or carries this bit.
/// Only ever set in lazy mode, never
/// on a persistent node.  Bit 7 is unused by every other flag: `NoAbs` and
/// `Brave` are bits 0-1, [`con_info`] bits 2-4, [`univ`] bits 4-5.
pub(crate) const FLAG_LAZY: u8 = 0x80;

/// The panic payload of an `&Terms` read of an unforced deferred node:
/// never a misread.  Typed, so that the
/// command line turns it into a clean refusal (exit 86, "unimplemented")
/// rather than an abort: the reader that met it is a port gap, not a
/// judgement about the input.
#[derive(Clone, Copy, Debug)]
pub struct UnforcedRead {
    pub raw: u32,
}

impl std::fmt::Display for UnforcedRead {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "unforced deferred node {:#x} read through &Terms: force it first \
             (Terms::view / Terms::force)",
            self.raw
        )
    }
}

/// A deferred slot forced in place over a younger scratch result, and what
/// restores it.
#[derive(Clone, Copy, Debug)]
pub(crate) struct ForceLogEntry {
    /// The slot's scratch index (no tier bit).
    pub(crate) slot: u32,
    /// The running maximum of the results' indices: at least the index of
    /// everything the slot's in-place contents point at.
    pub(crate) key: u32,
    /// The `Deferred` node's body and substitution (raw handles).
    pub(crate) body: u32,
    pub(crate) rho: u32,
    /// The slot's `loose` while it was deferred.
    pub(crate) loose: u32,
}

#[inline]
pub(crate) fn abs_kind(flags: u8) -> AbsKind {
    if flags & FLAG_NO_ABS != 0 {
        AbsKind::NoAbs
    } else {
        AbsKind::Abs
    }
}

#[inline]
pub(crate) fn abs_flag(k: AbsKind) -> u8 {
    match k {
        AbsKind::Abs => 0,
        AbsKind::NoAbs => FLAG_NO_ABS,
    }
}

#[inline]
pub(crate) fn univ(flags: u8) -> Univ {
    match (flags >> 4) & 3 {
        0 => Univ::UProp,
        1 => Univ::UType,
        _ => Univ::USSet,
    }
}

/// The [`ConInfo`] of a `Con` node.
///
/// Bits 0 and 1 of `flags` are [`FLAG_NO_ABS`] and [`FLAG_BRAVE`], which a
/// `Con` node does not use; the constructor origin is the index into
/// [`ConOrigin::ALL`] stored in bits 2 and up.  Like [`univ`] this is total on
/// the six bits so that a corrupt node cannot make the decoder panic; the
/// writer must store an index `< ConOrigin::ALL.len()`.
/// Reads the table rather than duplicating it: a hand-written `match` and
/// `ConOrigin::ALL` can drift apart silently, and a silently wrong decode is
/// the one failure mode this file is built to prevent.  Paired with
/// [`con_flag`], and the pair is round-tripped in the tests.
#[inline]
pub(crate) fn con_info(flags: u8) -> ConInfo {
    let i = usize::from((flags >> 2) & 7);
    // Total on the six available bits, so a corrupt node cannot panic here.
    ConOrigin::ALL[i.min(ConOrigin::ALL.len() - 1)]
}

/// The inverse of [`con_info`]: the `flags` byte for a constructor origin.
///
/// Every writer of a `Con` node must go through this, so that the "the writer
/// stores an index `< ConOrigin::ALL.len()`" obligation is discharged in one
/// place rather than asserted in a comment.
#[inline]
pub(crate) fn con_flag(o: ConInfo) -> u8 {
    let i = ConOrigin::ALL
        .iter()
        .position(|x| *x == o)
        .expect("ConOrigin::ALL is missing a variant");
    debug_assert!(i < 64, "a ConOrigin index must fit in the six spare bits");
    (i as u8) << 2
}

/* -------------------------------------------------------------------------- */
/* Tests                                                                      */
/* -------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::top_level_module_name::ModuleNameHash;
    use std::mem::size_of;

    /// A `MetaId` in the anonymous module, for the blocker tests.  Upstream's
    /// `MetaId` is a module hash plus a module-local counter; these tests only
    /// need distinct metas, so they all live in `ModuleNameHash::NONE`.
    fn meta(n: u64) -> MetaId {
        MetaId::new(n, ModuleNameHash::NONE)
    }

    /// The whole design rests on these numbers.  If one of them moves, either
    /// the change is deliberate and this test
    /// moves with it, or something imported
    /// from `agda-syntax` has grown and the arena has silently got bigger.
    #[test]
    fn node_and_handle_sizes() {
        assert_eq!(
            size_of::<Node>(),
            20,
            "the hot node array must stay at 20 bytes"
        );
        assert_eq!(size_of::<TermId>(), 4);
        assert_eq!(size_of::<SortId>(), 4);
        assert_eq!(size_of::<LevelId>(), 4);
        // The niche in NonZeroU32 is what keeps `Maybe Term` at four bytes.
        assert_eq!(size_of::<Option<TermId>>(), 4);
        assert_eq!(size_of::<Type>(), 8, "Type is an inline pair, not a node");
        assert_eq!(
            size_of::<QNameId>(),
            4,
            "the syntax QName is 320 bytes; the internal syntax must only ever \
             hold the interned handle"
        );
        assert_eq!(
            size_of::<MetaIdx>(),
            4,
            "the syntax MetaId is a u64 plus a module hash; a node must only \
             ever hold the interned handle (see MetaIdx)"
        );
        assert_eq!(size_of::<Elim>(), 16);
        assert_eq!(size_of::<Elims>(), 8);
        assert_eq!(size_of::<PlusLevel>(), 8);
        assert_eq!(size_of::<Abs<TermId>>(), 12);
        assert_eq!(
            size_of::<Dom>(),
            24,
            "Dom lives in a side arena, so 24 is fine"
        );
        assert_eq!(size_of::<Subst>(), 16);
        // `Blocked<TermId>` is returned from every reduction step.
        assert!(size_of::<Blocker>() <= 24);
        assert!(size_of::<Blocked<TermId>>() <= 40);
    }

    /// `f x` must cost one node plus one elimination: 36 bytes, against
    /// upstream's 88 in four heap objects.
    #[test]
    fn application_footprint() {
        assert_eq!(size_of::<Node>() + size_of::<Elim>(), 36);
    }

    #[test]
    fn always_and_never_are_distinct_and_normal() {
        let a = Blocker::always();
        let n = Blocker::never();
        assert!(a.is_always());
        assert!(n.is_never());
        assert_ne!(a, n);
        // The empty `all` and `any` are exactly ALWAYS and NEVER.
        assert_eq!(Blocker::all([]), a);
        assert_eq!(Blocker::any([]), n);
    }

    #[test]
    fn blocker_singletons_collapse() {
        let m = Blocker::UnblockOnMeta(meta(7));
        assert_eq!(Blocker::all([m.clone()]), m);
        assert_eq!(Blocker::any([m.clone()]), m);
    }

    #[test]
    fn blocker_nesting_flattens() {
        let m1 = Blocker::UnblockOnMeta(meta(1));
        let m2 = Blocker::UnblockOnMeta(meta(2));
        let m3 = Blocker::UnblockOnMeta(meta(3));
        let inner = Blocker::all([m1.clone(), m2.clone()]);
        let outer = Blocker::all([inner, m3.clone()]);
        assert_eq!(outer, Blocker::all([m1, m2, m3]));
        // and the flattened form is a set: idempotent and order-insensitive.
        let a = Blocker::UnblockOnMeta(meta(1));
        let b = Blocker::UnblockOnMeta(meta(2));
        assert_eq!(
            Blocker::all([a.clone(), b.clone(), a.clone()]),
            Blocker::all([b, a])
        );
    }

    /// `unblockOnAny` absorbs `alwaysUnblock`; `unblockOnAll` does *not* absorb
    /// `neverUnblock`.  This asymmetry is upstream's and is load-bearing.
    #[test]
    fn blocker_absorption_is_asymmetric() {
        let m = Blocker::UnblockOnMeta(meta(1));
        assert_eq!(
            Blocker::any([m.clone(), Blocker::always()]),
            Blocker::always()
        );
        assert_ne!(
            Blocker::all([m.clone(), Blocker::never()]),
            Blocker::never()
        );
        assert_ne!(Blocker::all([m, Blocker::never()]), Blocker::always());
    }

    /// Waking is substitution of `ALWAYS` for the solved meta, followed by
    /// renormalisation; an `Any` that mentions the meta collapses entirely, an
    /// `All` only sheds one conjunct.
    #[test]
    fn unblock_meta_collapses_correctly() {
        let x = meta(1);
        let y = meta(2);
        let mx = Blocker::UnblockOnMeta(x);
        let my = Blocker::UnblockOnMeta(y);

        assert!(mx.unblock_meta(x).is_always());
        assert_eq!(my.unblock_meta(x), my);

        let any = Blocker::any([mx.clone(), my.clone()]);
        assert!(any.unblock_meta(x).is_always());

        let all = Blocker::all([mx, my.clone()]);
        assert_eq!(all.unblock_meta(x), my);

        assert_eq!(
            wake_if_blocked_on_meta(x, &Blocker::UnblockOnMeta(x)),
            WakeUp::WakeUp
        );
        assert_eq!(
            wake_if_blocked_on_meta(x, &my),
            WakeUp::DontWakeUp(Some(my))
        );
    }

    #[test]
    fn not_blocked_monoid() {
        use NotBlocked::*;
        let q = QNameId(1);
        assert_eq!(ReallyNotBlocked.join(Underapplied), Underapplied);
        assert_eq!(Underapplied.join(ReallyNotBlocked), Underapplied);
        // MissingClauses is absorptive, from either side.
        assert_eq!(Underapplied.join(MissingClauses(q)), MissingClauses(q));
        assert_eq!(MissingClauses(q).join(AbsurdMatch), MissingClauses(q));
        // ReallyNotBlocked is the unit.
        assert_eq!(ReallyNotBlocked.join(ReallyNotBlocked), ReallyNotBlocked);
    }

    #[test]
    fn stuck_on_propagation() {
        use NotBlocked::*;
        let q = QNameId(1);
        let e = Elim::Proj(ProjOrigin::ProjSystem, q);
        let e2 = Elim::Proj(ProjOrigin::ProjSystem, QNameId(2));
        // MissingClauses and StuckOn are propagated ...
        assert_eq!(MissingClauses(q).stuck_on(e), MissingClauses(q));
        assert_eq!(StuckOn(e2).stuck_on(e), StuckOn(e2));
        // ... Underapplied and AbsurdMatch are not.
        assert_eq!(Underapplied.stuck_on(e), StuckOn(e));
        assert_eq!(AbsurdMatch.stuck_on(e), StuckOn(e));
        assert_eq!(ReallyNotBlocked.stuck_on(e), StuckOn(e));
    }

    #[test]
    fn blocked_combination_blocks_on_all() {
        let b1 = Blocked::on_meta(meta(1), ());
        let b2 = Blocked::on_meta(meta(2), ());
        let c = b1.combine(b2, |_, _| ());
        match c {
            Blocked::Blocked(b, ()) => {
                let mut ms = Vec::new();
                b.blocking_metas(&mut ms);
                ms.sort();
                assert_eq!(ms, vec![meta(1), meta(2)]);
            }
            _ => panic!("expected Blocked"),
        }
        // `blockedOn ALWAYS` degenerates to `notBlocked`.
        assert!(matches!(
            Blocked::on(Blocker::always(), ()),
            Blocked::NotBlocked(..)
        ));
    }

    #[test]
    fn universe_arithmetic() {
        assert_eq!(Univ::UProp.univ_univ(), Univ::UType);
        assert_eq!(Univ::UType.univ_univ(), Univ::UType);
        assert_eq!(Univ::USSet.univ_univ(), Univ::USSet);
        assert_eq!(Univ::UProp.fun_univ(Univ::UType), Univ::UType);
        assert_eq!(Univ::USSet.fun_univ(Univ::UType), Univ::USSet);
        assert_eq!(Univ::UType.fun_univ(Univ::USSet), Univ::USSet);
        // Prop < Type < SSet, as upstream's derived Ord.
        assert!(Univ::UProp < Univ::UType && Univ::UType < Univ::USSet);
    }

    #[test]
    fn elim_classification() {
        let q = QNameId(1);
        let t = TermId::from_raw(1);
        let a = Elim::Apply(ArgInfoId(0), t);
        let p = Elim::Proj(ProjOrigin::ProjSystem, q);
        let i = Elim::IApply(t, t, t);
        assert_eq!(a.is_apply(), Some(t));
        assert_eq!(
            i.is_apply(),
            Some(t),
            "IApply counts as applying its endpoint argument"
        );
        assert_eq!(p.is_apply(), None);
        assert!(a.is_proper_apply());
        assert!(!i.is_proper_apply());
        assert_eq!(p.is_proj(), Some((ProjOrigin::ProjSystem, q)));
    }

    /// The `Var i []` prefix, the empty spine and `IdS` are all index zero or a
    /// reserved sentinel, so the commonest values cost nothing.
    #[test]
    fn cheap_defaults() {
        assert!(Elims::EMPTY.is_empty());
        assert_eq!(Elims::EMPTY.len(), 0);
        assert_eq!(SubstId::ID, SubstId(0));
        assert!(NamedNameId::NONE.is_none());
        assert!(PlusSlice::EMPTY.is_empty());
    }

    #[test]
    fn scratch_bit_round_trips() {
        let p = TermId::from_raw(5);
        let s = TermId::from_raw(5 | SCRATCH_BIT);
        assert!(!p.is_scratch());
        assert!(s.is_scratch());
        assert_eq!(p.index(), 5);
        assert_eq!(s.index(), 5, "the arena bit must not leak into the index");
        assert_ne!(p, s);
    }

    /// Interning is exact: upstream compares `QName`s by `NameId` alone, so
    /// equal names must always come back as the same handle, and distinct
    /// names as distinct handles.
    #[test]
    fn qname_interning_is_exact() {
        use agda_syntax::abstract_syntax::name::NameIdSupply;
        use agda_syntax::top_level_module_name::ModuleNameHash;

        let mut supply = NameIdSupply::new(ModuleNameHash::NONE);
        let f = supply.fresh_no_name_().qualify_();
        let g = supply.fresh_no_name_().qualify_();
        assert_ne!(f, g, "the supply hands out distinct NameIds");

        let mut names = QNames::new();
        assert!(names.is_empty());
        let fi = names.intern(f.clone());
        let gi = names.intern(g.clone());
        assert_ne!(fi, gi);
        assert_eq!(names.len(), 2);

        // Idempotent: an equal name interns to the same handle and does not
        // grow the table.
        assert_eq!(names.intern(f.clone()), fi);
        assert_eq!(names.len(), 2);

        // Round trip, and the lookup that does not intern.
        assert_eq!(names.qname(fi), &f);
        assert_eq!(names.qname(gi), &g);
        assert_eq!(names.lookup(&g), Some(gi));
        assert_eq!(
            names.iter().map(|(i, _)| i).collect::<Vec<_>>(),
            vec![fi, gi]
        );
    }

    /// The arena is the type checker's route to the table.
    #[test]
    fn arena_interns_qnames() {
        use agda_syntax::abstract_syntax::name::NameIdSupply;
        use agda_syntax::top_level_module_name::ModuleNameHash;

        let mut supply = NameIdSupply::new(ModuleNameHash::NONE);
        let f = supply.fresh_no_name_().qualify_();
        let mut a = Terms::new();
        let fi = a.intern_qname(f.clone());
        assert_eq!(a.intern_qname(f.clone()), fi);
        assert_eq!(a.qname(fi), &f);
        assert_eq!(a.qnames().len(), 1);

        // A `Def` node stores the handle, and the view hands it back.
        let t = a.def(Tier::Persistent, fi, &[]);
        match a.term(t) {
            Term::Def(g, es) => {
                assert_eq!(g, fi);
                assert!(es.is_empty());
            }
            other => panic!("expected Def, got {other:?}"),
        }
    }

    #[test]
    fn subst_lookup_fuses_weakenings() {
        let mut a = Terms::new();
        // Wk 3 (Wk 2 IdS): looking up variable 1 must give variable 6, with no
        // intermediate term materialised.
        let s0 = a.push_subst(Subst::Wk {
            n: 2,
            tail: SubstId::ID,
        });
        let s1 = a.push_subst(Subst::Wk { n: 3, tail: s0 });
        assert_eq!(a.lookup_subst(s1, 1), SubstLookup::Var(6));
        // Lift n r behaves like the identity below n.
        let s2 = a.push_subst(Subst::Lift { n: 4, tail: s1 });
        assert_eq!(a.lookup_subst(s2, 2), SubstLookup::Var(2));
        // and shifts through above it: 4 + 3 + 2 + (5 - 4) = 10.
        assert_eq!(a.lookup_subst(s2, 5), SubstLookup::Var(10));
        // IdS is the identity.
        assert_eq!(a.lookup_subst(SubstId::ID, 9), SubstLookup::Var(9));
    }

    #[test]
    fn clause_recursive_defaults_to_maybe() {
        assert!(ClauseRecursive::MaybeRecursive.could_be_recursive());
        assert!(ClauseRecursive::YesRecursive.could_be_recursive());
        assert!(!ClauseRecursive::NotRecursive.could_be_recursive());
        assert_eq!(ClauseRecursive::decide(true), ClauseRecursive::YesRecursive);
        assert_eq!(
            ClauseRecursive::decide(false),
            ClauseRecursive::NotRecursive
        );
    }

    #[test]
    fn con_head_equality_is_by_name_only() {
        let mk = |n: u32, ind| ConHead {
            name: QNameId(n),
            data_record: DataOrRecord::IsData,
            inductive: ind,
            fields: Box::new([]),
        };
        assert_eq!(mk(1, Induction::Inductive), mk(1, Induction::Inductive));
        assert_ne!(mk(1, Induction::Inductive), mk(2, Induction::Inductive));
    }

    #[test]
    fn abs_kind_is_one_bit() {
        assert_eq!(abs_kind(abs_flag(AbsKind::Abs)), AbsKind::Abs);
        assert_eq!(abs_kind(abs_flag(AbsKind::NoAbs)), AbsKind::NoAbs);
    }

    /// The `Con` node's origin bits must survive a round trip for *every*
    /// variant, and the decoder must read `ConOrigin::ALL` rather than a
    /// hand-copied table — a silently wrong decode is the failure mode this
    /// whole file is built to avoid.
    #[test]
    fn con_info_round_trips() {
        for o in ConOrigin::ALL {
            assert_eq!(con_info(con_flag(o)), o, "ConOrigin {o:?} did not survive");
        }
        // The origin lives above the two flag bits, so it must not disturb
        // them and they must not disturb it.
        for o in ConOrigin::ALL {
            assert_eq!(con_info(con_flag(o) | FLAG_NO_ABS | FLAG_BRAVE), o);
        }
        // Total on six bits: a corrupt node must not panic the decoder.
        for b in 0u8..=u8::MAX {
            let _ = con_info(b);
        }
    }

    /// `PatternInfoId::DEFAULT` must resolve, and interning must be canonical.
    ///
    /// The first half is the regression: `pattern_infos` was empty, so
    /// `pattern_info(PatternInfoId(0))` — the handle every hand-built pattern
    /// in the port carries — indexed out of bounds and panicked.
    #[test]
    fn the_default_pattern_info_resolves_and_interning_is_canonical() {
        let mut t = Terms::new();
        assert_eq!(*t.pattern_info(PatternInfoId::DEFAULT), PatternInfo::default());
        // `defaultPatternInfo` does not take a new slot.
        assert_eq!(t.intern_pattern_info(PatternInfo::default()), PatternInfoId::DEFAULT);
        assert_eq!(t.pattern_info_count(), 1);

        let p = PatternInfo {
            origin: PatOrigin::PatOCon,
            as_names: vec![agda_utils::intern("x")],
        };
        let a = t.intern_pattern_info(p.clone());
        let b = t.intern_pattern_info(p.clone());
        assert_eq!(a, b, "equal PatternInfos must get one handle");
        assert_ne!(a, PatternInfoId::DEFAULT);
        assert_eq!(*t.pattern_info(a), p);
        assert_eq!(t.pattern_info_count(), 2);

        // A different origin with the same as-names is a different handle: the
        // key is the whole record, not the name list.
        let q = PatternInfo {
            origin: PatOrigin::PatOLit,
            as_names: vec![agda_utils::intern("x")],
        };
        assert_ne!(t.intern_pattern_info(q), a);
    }

    /// The name table must not keep a second copy of every `QName`.
    #[test]
    fn qname_table_is_keyed_on_name_id_only() {
        // Two `QName`s that are `Eq` (same `NameId`) but differ in the parts
        // `Eq` ignores must intern to the same handle, which is what makes
        // keying on `NameId` equivalent to keying on `QName`.
        let mut t = QNames::new();
        let q = QName::default();
        let a = t.intern(q.clone());
        let b = t.intern(q.clone());
        assert_eq!(a, b);
        assert_eq!(t.len(), 1);
        assert_eq!(t.lookup(&q), Some(a));
    }

    /// A respelled occurrence gets a handle equal to the name's, carrying
    /// its own spelling, and leaves the stored spelling alone: record field
    /// matching reads the stored one.
    #[test]
    fn a_respelled_occurrence_keeps_the_stored_spelling() {
        let mut t = QNames::new();
        let mut q = QName::default();
        q.name.concrete = agda_syntax::concrete::name::simple_name("f");
        q.name.canonical = q.name.concrete.clone();
        let a = t.intern(q.clone());
        assert_eq!(a.spelling(), 0);
        let mut occ = q.clone();
        occ.name.concrete = agda_syntax::concrete::name::simple_name("g");
        let b = t.intern(occ.clone());
        assert_eq!(b, a);
        assert!(!b.same_occurrence(a));
        assert_eq!(t.intern(occ.clone()).0, b.0);
        assert_eq!(t.occurrence_spelling(a), Some(&q.name.concrete));
        assert_eq!(t.occurrence_spelling(b), Some(&occ.name.concrete));
        assert_eq!(t.occurrence_spelling(b.with_spelling(QNameId::SPELLING_UNKNOWN)), None);
        assert_eq!(t.qname(b).name.concrete, q.name.concrete);
    }

    /// `A.ProblemEq` carries a term and a domain through the abstract syntax
    /// as opaque handles; the whole point is that reading them back is free
    /// and exact.  `rules/with.rs` mints them and `rules/lhs.rs` resolves them,
    /// so a representation drift here would silently re-point a stripped
    /// with-pattern at a different term.
    #[test]
    fn internal_handles_round_trip_through_the_abstract_syntax() {
        let mut t = Terms::new();
        let l = t.closed_level(Tier::Persistent, 0);
        let s = t.univ_sort(Tier::Persistent, Univ::UType, l);
        let v = t.sort_term(Tier::Persistent, s);
        assert_eq!(TermId::from_abstract(v.to_abstract()), v);

        let info = t.intern_arg_info(agda_syntax::common::default_arg_info());
        let d = t.alloc_dom(
            Tier::Persistent,
            Dom {
                info,
                name: NamedNameId::NONE,
                is_finite: false,
                tactic: None,
                sort: Some(s),
                value: v,
            },
        );
        assert_eq!(DomId::from_abstract(d.to_abstract()), d);

        // A scratch-tier handle has the top bit set; the conversion must carry
        // it, or a scratch term would be read back as a persistent one.
        let vs = t.sort_term(Tier::Scratch, s);
        assert!(vs.is_scratch());
        assert_eq!(TermId::from_abstract(vs.to_abstract()), vs);
    }
}

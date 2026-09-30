//! Mirrors `Agda.Syntax.Internal` (together with `Agda.Syntax.Internal.Blockers`,
//! `.Elim` and `.Univ`, which upstream re-exports from it).
//!
//! This is the internal syntax: de Bruijn-indexed, spine-form, beta-normal
//! terms, plus the clauses, patterns and explicit substitutions that operate on
//! them.  See `docs/TYPECHECKER-DESIGN.md` §1 for the reasoning behind the
//! representation; the short version is below.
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
//!   see [`QNameId`] and `docs/RECONCILE.md` item 14.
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
//! path the naming table in `PORTING.md` dictates.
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
//! Upstream this is `Agda.Syntax.Internal`, so by `PORTING.md` rule 2 it would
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

/// [`QNameId`] appears in every [`Term::Def`], [`Term::Con`] and
/// [`Elim::Proj`].  The node layout budgets four bytes for it.  If this
/// assertion fires, the internal syntax has silently doubled in size.
///
/// The assertion used to be on `agda_syntax::abstract_syntax::name::QName`
/// itself.  That name is 320 bytes and stays that way — see [`QNameId`] — so
/// the four-byte requirement moved onto the handle, which is where
/// `docs/RECONCILE.md` item 14 puts it.
const _: () = assert!(std::mem::size_of::<QNameId>() == 4);

/* -------------------------------------------------------------------------- */
/* Handles                                                                    */
/* -------------------------------------------------------------------------- */

/// Selects the scratch arena.  See `docs/TYPECHECKER-DESIGN.md` §1.5: the
/// persistent tier is hash-consed and outlives a type-checking problem; the
/// scratch tier is bump-allocated, holds reduction garbage, and is reclaimed
/// by truncation at problem boundaries.
const SCRATCH_BIT: u32 = 1 << 31;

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
            fn from_raw(raw: u32) -> Self {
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
/// representation each needs and the type checker interns instead
/// (`docs/TYPECHECKER-DESIGN.md` §1.9, `docs/RECONCILE.md` item 14).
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct QNameId(pub u32);

/// An interned `ConHead`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ConHeadId(pub u32);

/// An interned `Literal`.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct LitId(pub u32);

/// An interned `ArgInfo`.  A whole development has a few dozen distinct values,
/// so this is 4 bytes with full fidelity and near-perfect deduplication.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct ArgInfoId(pub u32);

impl ArgInfoId {
    /// `defaultArgInfo`, which every arena interns first (see `Terms::new`),
    /// so that code without arena access -- `allApplyElims`'s `IApply`
    /// case, `defaultArg r` -- can name it.
    pub const DEFAULT: ArgInfoId = ArgInfoId(0);
}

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

/// A substitution node.  [`SubstId::ID`] is `IdS`, so "no substitution" is free
/// and the `applySubst IdS t = t` short-circuit is one comparison.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct SubstId(pub u32);

/// An interned `MetaId`: the four-byte handle a `MetaV`/`MetaS` node stores.
///
/// # Deviation from the Haskell original
///
/// `docs/TYPECHECKER-DESIGN.md` (the summary table, and §3.1) assumes metas
/// are named by a dense `u32`, which is what makes them a node field and the
/// meta store a `Vec`.  `agda_syntax::common::MetaId`, however, is the
/// faithful port of upstream's `MetaId { metaId :: !Word64, metaModule ::
/// !ModuleNameHash }` — twelve bytes of payload, dense only *within* one
/// module, exactly as §3.1's `local`/`remote` split describes.  A `u32` node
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
/// This is the interning layer of `docs/TYPECHECKER-DESIGN.md` §1.9 and the
/// resolution of `docs/RECONCILE.md` item 14.  It is a field of [`Terms`] (and
/// so, transitively, of `TCState`), reached through [`Terms::qname`] and
/// [`Terms::intern_qname`].
///
/// Unlike the term arena this table has no scratch tier and is never
/// truncated: a name interned once is interned for the life of the process,
/// which is what makes a [`QNameId`] safe to store in long-lived state and in
/// an interface image.  It is also small — one entry per *definition* in the
/// development, not per node — so it is not the permanent leak §1.5 warns
/// about for terms.
///
/// A future serialiser writes `names` out as the "name tables" part of the
/// interface image (§1.10) and rebuilds `ids` on load.
pub struct QNames {
    /// id to name; indexed by [`QNameId`], append-only.
    names: Vec<QName>,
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
            ids: FxHashMap::default(),
        }
    }

    /// Intern a name.  Idempotent: equal names always get the same id.
    ///
    /// Takes `q` by value and never clones it.
    pub fn intern(&mut self, q: QName) -> QNameId {
        if let Some(&id) = self.ids.get(&q.name.id) {
            return id;
        }
        let idx = self.names.len() as u32;
        assert!(idx != u32::MAX, "name table exhausted");
        let id = QNameId(idx);
        self.ids.insert(q.name.id, id);
        self.names.push(q);
        id
    }

    /// The name behind a handle: the `qname()` accessor of §1.9.  Printing,
    /// error reporting and signature lookup go through it.
    ///
    /// Panics if the handle was not produced by this table.
    #[inline]
    pub fn qname(&self, id: QNameId) -> &QName {
        &self.names[id.0 as usize]
    }

    /// The handle of an already-interned name, without interning it.
    #[inline]
    pub fn lookup(&self, q: &QName) -> Option<QNameId> {
        self.ids.get(&q.name.id).copied()
    }

    /// How many distinct names are interned.  Reported by the memory
    /// statistics as the intern-table size (§6.1).
    #[inline]
    pub fn len(&self) -> usize {
        self.names.len()
    }

    /// Is the table empty?
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    /// Every interned name, in handle order.
    pub fn iter(&self) -> impl Iterator<Item = (QNameId, &QName)> + '_ {
        self.names
            .iter()
            .enumerate()
            .map(|(i, q)| (QNameId(i as u32), q))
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
        assert!(i != u32::MAX, "meta table exhausted");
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
        self.metas[idx.0 as usize]
    }

    /// The handle of an already-interned meta, without interning it.
    #[inline]
    pub fn lookup(&self, m: MetaId) -> Option<MetaIdx> {
        self.ids.get(&m).copied()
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
///   treatment §1.9 gives `ArgInfo`, `Literal` and `ConHead`.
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
}

/// A packed arena node: 20 bytes, `#[repr(C)]`, plain old data.
///
/// Four `u32` payload slots plus a four-byte header.  Being POD is what makes
/// the arena serialisable and memory-mappable without a decode pass — see
/// `docs/TYPECHECKER-DESIGN.md` §1.10.  Being uniform is what makes indices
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
    /// `pattern Type l = Univ UType l`.  (Mikan spells this `Type`; the
    /// representation is identical, the rename is a printer concern.)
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
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct BlockerSet(std::sync::Arc<[Blocker]>);

impl BlockerSet {
    fn from_sorted_dedup(v: Vec<Blocker>) -> BlockerSet {
        BlockerSet(v.into())
    }
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    pub fn iter(&self) -> std::slice::Iter<'_, Blocker> {
        self.0.iter()
    }
    pub fn len(&self) -> usize {
        self.0.len()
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
}

/// `Pattern' x`: variables, constructors, literals and wildcards.
///
/// A `QName` rather than a `Name` in `ConP`, since a constructor may come from
/// a particular namespace (and it meshes with values using `QName`); here that
/// name is interned, as a [`QNameId`].
#[derive(Clone, Debug)]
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
/// See `docs/TYPECHECKER-DESIGN.md` §1.5.  `Persistent` is hash-consed and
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
    nodes: Vec<Node>,
    /// `loose[i]` is `1 + (largest free de Bruijn index in nodes[i])`, `0` for a
    /// closed node, `u32::MAX` for "unknown".  Kept in a parallel array rather
    /// than in [`Node`] so that the hot array stays at 20 bytes: it is read only
    /// by `raise`/`applySubst`/the occurs check.
    loose: Vec<u32>,
    elims: Vec<Elim>,
    plus: Vec<PlusLevel>,
    /// `Dom` records.
    ///
    /// # Design call the document did not settle
    ///
    /// §1.2 puts `Dom` in "a side arena addressed by `DomId(u32)`" without
    /// saying whether that arena is *tiered*.  It must be: substitution
    /// rebuilds a `Pi` node for every `Pi` it walks through, each with a fresh
    /// `Dom`, so an untiered dom slab would grow without bound across
    /// reductions and quietly undo the point of the scratch tier.  [`DomId`]
    /// therefore carries [`SCRATCH_BIT`] exactly as the node handles do.
    doms: Vec<Dom>,
}

impl Tier1 {
    fn new() -> Tier1 {
        // Index 0 is a reserved sentinel, so that every handle is non-zero and
        // `Option<TermId>` fits in four bytes.
        Tier1 {
            nodes: vec![Node {
                tag: NodeTag::DummyS,
                flags: 0,
                len: 0,
                a: 0,
                b: 0,
                c: 0,
                d: 0,
            }],
            loose: vec![0],
            elims: Vec::new(),
            plus: Vec::new(),
            doms: Vec::new(),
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
    /// §1.4 says node interning works "because spines, domains and everything
    /// else a node points at are themselves canonical".  That is a
    /// *requirement*, not an observation: a node stores its spine as
    /// `(start, len)`, so appending a fresh copy of an identical spine gives a
    /// different `start`, different node bytes, and **no sharing at all**.
    /// Two structurally equal `Def f [x]` terms interning to one node depends
    /// entirely on this table; `persistent_tier_is_hash_consed` in
    /// [`arena`] pins it.
    ///
    /// The key duplicates the slice, 16 bytes per distinct persistent spine.
    /// If that shows up in the §6.2 counters, replace it with an
    /// `FxHashMap<u64, SmallVec<[Elims; 2]>>` keyed on a content hash and
    /// compare against the slab; the API does not change.
    elim_intern: FxHashMap<Box<[Elim]>, Elims>,
    /// Hash-consing for the persistent level-summand slab, for the same reason.
    plus_intern: FxHashMap<Box<[PlusLevel]>, PlusSlice>,
    /// Hash-consing for the persistent [`Dom`] slab.  Without it two
    /// structurally equal `Pi` nodes get different [`DomId`]s and do not share,
    /// which would gut interning for the commonest compound term in a
    /// signature.
    dom_intern: FxHashMap<DomKey, DomId>,
    /// The `@rewrite` annotations, sparse.  See [`RewDom`]: an opt-in
    /// annotation almost no domain carries, so it is a side table rather than
    /// a sixth field in a full 24-byte record.
    rew_doms: FxHashMap<DomId, RewDom>,
    /// §6.1: one allocation point, one budget check.  `0` means unlimited.
    node_budget: u32,
    /// `--features arena-paranoia`.  A zero-sized no-op without the feature.
    paranoia: arena::Paranoia,
    con_heads: Vec<ConHead>,
    literals: Vec<Literal>,
    /// Canonicalising index for [`Terms::intern_con_head`].
    con_head_intern: FxHashMap<QNameId, ConHeadId>,
    /// Canonicalising index for [`Terms::intern_literal`], bucketed by a
    /// hand-rolled hash because `Literal` is `Eq` but not `Hash`.
    lit_intern: FxHashMap<u64, smallvec::SmallVec<[LitId; 2]>>,
    arg_infos: Vec<ArgInfo>,
    /// The [`QNameId`] table.  Unlike everything else here it is never
    /// truncated; see [`QNames`].
    qnames: QNames,
    /// The [`MetaIdx`] table.  Never truncated either; see [`MetaIds`].
    meta_ids: MetaIds,
    named_names: Vec<Option<NamedName>>,
    named_name_intern: FxHashMap<NamedName, NamedNameId>,
    /// The [`PatternInfoId`] table.  Slot 0 is `defaultPatternInfo`; see
    /// [`Terms::intern_pattern_info`].
    pattern_infos: Vec<PatternInfo>,
    pattern_info_intern: FxHashMap<PatternInfo, PatternInfoId>,
    substs: Vec<Subst>,
    /// Backing store for [`Subst::Cons`] runs.
    subst_terms: Vec<TermId>,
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
            plus_intern: FxHashMap::default(),
            dom_intern: FxHashMap::default(),
            rew_doms: FxHashMap::default(),
            node_budget: 0,
            paranoia: arena::Paranoia::default(),
            con_heads: Vec::new(),
            literals: Vec::new(),
            con_head_intern: FxHashMap::default(),
            lit_intern: FxHashMap::default(),
            // `ArgInfoId::DEFAULT` is slot 0.
            arg_infos: vec![agda_syntax::common::default_arg_info()],
            qnames: QNames::new(),
            meta_ids: MetaIds::new(),
            named_names: vec![None],
            named_name_intern: FxHashMap::default(),
            // Slot 0 is `defaultPatternInfo`, so `PatternInfoId::DEFAULT` is
            // valid before anything is interned.  It is not optional: the
            // whole port writes `PatternInfoId(0)` for a system-generated
            // pattern, and with the table empty `Terms::pattern_info` panicked
            // on *every* handle, including that one.
            pattern_infos: vec![PatternInfo::default()],
            pattern_info_intern: FxHashMap::default(),
            substs: vec![Subst::IdS],
            subst_terms: Vec::new(),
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

    /// The raw node behind a handle.
    #[inline]
    #[track_caller]
    pub fn node(&self, id: TermId) -> Node {
        self.check_live(id.raw());
        self.tier(id.raw()).nodes[id.index()]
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
        let t = match tier {
            Tier::Persistent => &self.persistent,
            Tier::Scratch => {
                if es.len != 0 {
                    self.paranoia.check_elims(es.start as usize, es.len as usize);
                }
                &self.scratch
            }
        };
        &t.elims[es.start as usize..es.start as usize + es.len as usize]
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
        let n = self.node(id);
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
            return &[];
        }
        self.elims(
            Tier::of(id.raw()),
            Elims {
                start: n.b,
                len: n.len,
            },
        )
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
            return &[];
        }
        self.elims(
            Tier::of(id.raw()),
            Elims {
                start: n.b,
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

    /// How many `@rewrite` domains exist.  A §6.2 counter, and the number that
    /// says whether the side table was the right call.
    #[must_use]
    pub fn rew_dom_count(&self) -> usize {
        self.rew_doms.len()
    }

    pub fn con_head(&self, c: ConHeadId) -> &ConHead {
        &self.con_heads[c.0 as usize]
    }
    pub fn literal(&self, l: LitId) -> &Literal {
        &self.literals[l.0 as usize]
    }
    pub fn arg_info(&self, i: ArgInfoId) -> &ArgInfo {
        &self.arg_infos[i.0 as usize]
    }
    /// The name behind a [`QNameId`]; the `qname()` accessor of §1.9.
    #[inline]
    #[must_use]
    pub fn qname(&self, q: QNameId) -> &QName {
        self.qnames.qname(q)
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
    pub fn named_name(&self, n: NamedNameId) -> Option<&NamedName> {
        self.named_names[n.0 as usize].as_ref()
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
        let id = NamedNameId(self.named_names.len() as u32);
        self.named_name_intern.insert(n.clone(), id);
        self.named_names.push(Some(n));
        id
    }

    /// How many slots the named-name table holds, the `None` sentinel
    /// included.
    pub fn named_name_count(&self) -> usize {
        self.named_names.len()
    }
    pub fn pattern_info(&self, p: PatternInfoId) -> &PatternInfo {
        &self.pattern_infos[p.0 as usize]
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
        let id = PatternInfoId(self.pattern_infos.len() as u32);
        self.pattern_info_intern.insert(p.clone(), id);
        self.pattern_infos.push(p);
        id
    }

    /// How many distinct `PatternInfo`s have been interned, slot 0 included.
    pub fn pattern_info_count(&self) -> usize {
        self.pattern_infos.len()
    }
    pub fn subst(&self, s: SubstId) -> Subst {
        self.substs[s.0 as usize]
    }

    /// The terms of a [`Subst::Cons`] run.
    pub fn subst_run(&self, r: TermSlice) -> &[TermId] {
        &self.subst_terms[r.start as usize..r.start as usize + r.len as usize]
    }

    /// The view of a term node.
    pub fn term(&self, id: TermId) -> Term {
        let n = self.node(id);
        let spine = Elims {
            start: n.b,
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
            _ => panic!("not a Term node: {:?}", n.tag),
        }
    }

    /// The view of a sort node.
    pub fn sort(&self, id: SortId) -> Sort {
        let n = self.tier(id.raw()).nodes[id.index()];
        let spine = Elims {
            start: n.b,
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
                start: n.b,
                len: n.len,
            },
        }
    }

    /// The summands of a level.
    #[track_caller]
    pub fn plus(&self, tier: Tier, p: PlusSlice) -> &[PlusLevel] {
        let t = match tier {
            Tier::Persistent => &self.persistent,
            Tier::Scratch => {
                if p.len != 0 {
                    self.paranoia.check_plus(p.start as usize, p.len as usize);
                }
                &self.scratch
            }
        };
        &t.plus[p.start as usize..p.start as usize + p.len as usize]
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
    /// It is also §6.1's **single allocation point**: one predictable branch
    /// here turns arena exhaustion into an Agda error instead of an OOM kill,
    /// and it is where the persistent-child invariant is enforced.
    #[track_caller]
    pub(crate) fn alloc(&mut self, tier: Tier, n: Node, loose: u32) -> u32 {
        match tier {
            Tier::Persistent => {
                // The invariant that makes §8 risk 1 unreachable: nothing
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
                let idx = self.scratch.nodes.len() as u32;
                assert!(idx < SCRATCH_BIT, "scratch term arena exhausted");
                self.scratch.nodes.push(n);
                self.scratch.loose.push(loose);
                self.paranoia.born_node(idx as usize);
                idx | SCRATCH_BIT
            }
        }
    }

    /// Cap the number of persistent nodes, so that exhaustion is an Agda error
    /// rather than an OOM kill (§6.1).  `0` disables the cap.
    pub fn set_node_budget(&mut self, nodes: u32) {
        self.node_budget = nodes;
    }

    /// A watermark for the whole scratch tier.
    ///
    /// Take one at a problem boundary — after a constraint is solved, after a
    /// clause is checked, after a top-level conversion problem completes — and
    /// hand it back to [`Terms::truncate_scratch`].
    ///
    /// **Known limitation, from §1.5**: one very large single problem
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
        }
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
    }

    /// Bytes of scratch allocated since `mark`, across all five slabs.
    ///
    /// The reduction machine bounds its own memory in bytes rather than in
    /// reduction steps (see `reduce::HEAP_BUDGET_BYTES`), because bytes are
    /// what runs out; this is the term arena's share of the total.  Reported
    /// rather than enforced here: the arena has no idea which allocations
    /// belong to a runaway.
    ///
    /// Counts `len`, not `capacity`: a `Vec` that grew and was truncated keeps
    /// its buffer, and charging a machine for scratch a previous one released
    /// would make the bound depend on history.
    pub fn scratch_bytes_since(&self, mark: ScratchMark) -> u64 {
        fn grew<T>(v: &[T], then: u32) -> u64 {
            (v.len() as u64).saturating_sub(then as u64) * std::mem::size_of::<T>() as u64
        }
        grew(&self.scratch.nodes, mark.nodes)
            + grew(&self.scratch.loose, mark.nodes)
            + grew(&self.scratch.elims, mark.elims)
            + grew(&self.scratch.plus, mark.plus)
            + grew(&self.scratch.doms, mark.doms)
    }

    /// Slab lengths per tier, `(nodes, elims, plus, doms)`, for `RAGDA_STATS`.
    pub fn slab_sizes(&self) -> [(usize, usize, usize, usize); 2] {
        let f = |t: &Tier1| (t.nodes.len(), t.elims.len(), t.plus.len(), t.doms.len());
        [f(&self.persistent), f(&self.scratch)]
    }

    /// Nodes live in each tier: the §6.2 counters.
    pub fn node_counts(&self) -> (usize, usize) {
        (self.persistent.nodes.len(), self.scratch.nodes.len())
    }

    /// Distinct persistent nodes.  §6.2 asks for the intern hit rate to be
    /// reported, and §8 risk 5 says to revisit interning if it is below ~30%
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

    /// Intern a `MetaId`, returning the four-byte handle a `MetaV`/`MetaS`
    /// node stores.  See [`MetaIdx`] for why a meta is not stored directly.
    #[inline]
    pub fn intern_meta_id(&mut self, m: MetaId) -> MetaIdx {
        self.meta_ids.intern(m)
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
            return id;
        }
        let id = ConHeadId(self.con_heads.len() as u32);
        self.con_head_intern.insert(c.name, id);
        self.con_heads.push(c);
        id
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
    pub fn intern_literal(&mut self, l: Literal) -> LitId {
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
                Literal::LitFloat(f) => {
                    2u8.hash(&mut h);
                    f.to_bits().hash(&mut h);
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
                if self.literals[id.0 as usize] == l {
                    return id;
                }
            }
        }
        let id = LitId(self.literals.len() as u32);
        self.literals.push(l);
        self.lit_intern.entry(h).or_default().push(id);
        id
    }

    /// How many distinct constructors have been interned.  A §6.2 counter.
    pub fn con_head_count(&self) -> usize {
        self.con_heads.len()
    }
    /// How many distinct literals have been interned.  A §6.2 counter.
    pub fn literal_count(&self) -> usize {
        self.literals.len()
    }

    /// Intern an `ArgInfo`.
    pub fn intern_arg_info(&mut self, info: ArgInfo) -> ArgInfoId
    where
        ArgInfo: PartialEq,
    {
        if let Some(i) = self.arg_infos.iter().position(|x| *x == info) {
            return ArgInfoId(i as u32);
        }
        self.arg_infos.push(info);
        ArgInfoId((self.arg_infos.len() - 1) as u32)
    }

    /// Push a substitution node.
    pub fn push_subst(&mut self, s: Subst) -> SubstId {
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
    /// layer.  Mikan's `perf: fuse weakenings in lookupS` replaces it with a
    /// shift accumulator, and that is what is done here.  Combined with the
    /// flattened [`Subst::Cons`] runs, the whole lookup is a short loop over a
    /// handful of nodes with no allocation.
    ///
    /// Returns either an index into the target context (for a variable) or the
    /// term to substitute together with the shift still to apply.
    pub fn lookup_subst(&self, mut s: SubstId, mut i: u32) -> SubstLookup {
        let mut shift: u32 = 0;
        loop {
            match self.subst(s) {
                Subst::IdS => return SubstLookup::Var(shift + i),
                Subst::EmptyS => panic!("lookupS: EmptyS"),
                Subst::Cons { terms, tail } => {
                    if (i as usize) < terms.len as usize {
                        let t = self.subst_run(terms)[i as usize];
                        return SubstLookup::Term { term: t, shift };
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
                        return SubstLookup::Var(shift + i);
                    }
                    shift += n;
                    i -= n;
                    s = tail;
                }
                Subst::Strengthen { n, tail } => {
                    if i < n {
                        panic!("lookupS: strengthening applied to a term with free variables");
                    }
                    i -= n;
                    s = tail;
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

/* -------------------------------------------------------------------------- */
/* Flag bits                                                                  */
/* -------------------------------------------------------------------------- */

pub(crate) const FLAG_NO_ABS: u8 = 1;
pub(crate) const FLAG_BRAVE: u8 = 2;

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
    match flags >> 4 {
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
    let i = usize::from(flags >> 2);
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
    /// the change is deliberate and this test and
    /// `docs/TYPECHECKER-DESIGN.md` §1.2 move with it, or something imported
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
             hold the interned handle (docs/RECONCILE.md item 14)"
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

    /// The arena is the type checker's route to the table (§1.9).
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

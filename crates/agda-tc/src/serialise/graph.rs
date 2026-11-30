//! The arena walk: ownership analysis, region layout, and the image arrays.
//!
//! This module is the point of the exercise.  The port plan
//! lists the interface format under "cross-cutting, start early, do not leave
//! to the end" and gives the reason — *it constrains the arena layout* — and
//! the design says what it wants:
//!
//! > **Relocate per `Definition`, on first demand.**  Ids in an image are
//! > module-local; a `Definition` occupies a contiguous node range (the
//! > serialiser lays them out that way), so touching a definition relocates
//! > just that range into the live arena [...]  A module that imports Cubical
//! > and uses forty definitions from it pays for forty definitions, not for
//! > Cubical.
//!
//! # The correction the design needs: one contiguous range per definition is not enough
//!
//! "A `Definition` occupies a contiguous node range" cannot be made true on
//! its own, and the reason is the hash-consing of the persistent tier.  In a real
//! module every definition's type mentions the same `Set`, the same `Level 0`,
//! the same `Pi` over the same `Dom`; those are *one* node in the arena,
//! shared by hundreds of definitions.  There are two ways to give each
//! definition a self-contained range and both are bad:
//!
//! * duplicate the shared nodes into every range — the image grows by the
//!   sharing factor, which is exactly the factor hash-consing was built to obtain;
//! * let range `k` reference nodes in range `j < k` — then relocating
//!   definition `k` pulls in range `j`, then range `i`, and "forty
//!   definitions" becomes "the transitive closure", which for a module's last
//!   definition is the whole module.
//!
//! So the layout here is **two-tier**, which is the smallest change that makes
//! the design's claim true:
//!
//! ```text
//! [ shared region ][ def 0 private ][ def 1 private ] ... [ def n-1 private ]
//!   ^ everything reachable from more than one definition
//! ```
//!
//! with one invariant, checked by [`Graph::check_layout`] and pinned by a
//! test:
//!
//! > A node in definition `k`'s private range references only nodes in the
//! > shared region or in definition `k`'s own private range, and always at a
//! > strictly lower image index.
//!
//! Relocating definition `k` is then: relocate the shared region once per
//! module load, then relocate `k`'s private range, in one forward pass with no
//! recursion and no back-patching.  That is lazy per-definition loading, and it is available
//! because the layout was designed for it rather than retrofitted.
//!
//! The same partition is applied to the elimination, level-summand and domain
//! slabs, because a node addresses those by `(start, len)`, and a range that
//! is not relocatable in one array is not relocatable at all.
//!
//! # What "owner" means
//!
//! [`Ownership`] is computed by one worklist pass over the reachable graph.
//! Each reference is unowned, owned by exactly one definition, or [`SHARED`],
//! and only ever moves forward along that chain — so the pass is linear in the
//! edge count with a constant of two.  Promotion to [`SHARED`] propagates
//! *downward*: a shared node's children are shared, which is what makes the
//! shared region downward-closed and hence emittable on its own.
//!
//! # Why this does not read raw node words
//!
//! The design imagined the image as the arena's bytes.  It cannot quite be, for the
//! reasons in [`super::bytes`], and it also cannot be *built* that way from
//! outside `syntax_internal`: `TermId::from_raw` is private, deliberately, so
//! there is no way to turn a `u32` back into a handle.  The walk therefore
//! goes through the typed views ([`Terms::term`], [`Terms::sort`],
//! [`Terms::level`]) and the image records are filled in from them.  The
//! result is the same five words per node in the same roles — the layout the design
//! specifies — reached by an API that cannot fabricate a handle.

use rustc_hash::{FxHashMap, FxHashSet};
use smallvec::SmallVec;

use super::{Error, Result};
use crate::syntax_internal::{
    AbsKind, ArgInfoId, ConHeadId, DomId, DummyKind, Elim, Elims, Level, LevelId, LitId, MetaIdx,
    PlusSlice, QNameId, Sort, SortId, Term, TermId, Terms, Tier, Type,
};
use agda_syntax::common::ConOrigin;
use agda_utils::Symbol;

/// The owner of a reference that more than one definition can reach.
pub const SHARED: u32 = u32::MAX;

/* -------------------------------------------------------------------------- */
/* References into the arena                                                  */
/* -------------------------------------------------------------------------- */

/// One edge target in the arena graph.
///
/// The four arrays are walked together because a `Pi` node's `Dom` and a `Def`
/// node's spine are as much part of the term as its node children are, and a
/// layout that partitions one without the others is not relocatable.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Ref {
    Term(TermId),
    Sort(SortId),
    Level(LevelId),
    Elims(u32, u16),
    Plus(u32, u16),
    Dom(DomId),
}

/// The identity of a [`Ref`], for the ownership and placement maps.
///
/// Terms, sorts and levels share one node array, so one raw index
/// identifies one node whichever handle type reached it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Key {
    Node(u32),
    Elims(u32, u16),
    Plus(u32, u16),
    Dom(u32),
}

impl Ref {
    #[must_use]
    pub fn key(self) -> Key {
        match self {
            Ref::Term(t) => Key::Node(t.raw()),
            Ref::Sort(s) => Key::Node(s.raw()),
            Ref::Level(l) => Key::Node(l.raw()),
            Ref::Elims(s, l) => Key::Elims(s, l),
            Ref::Plus(s, l) => Key::Plus(s, l),
            Ref::Dom(d) => Key::Dom(d.0),
        }
    }

    /// Reject a scratch-tier handle.
    ///
    /// A scratch id in an interface image is a scratch-id leak with the worst possible
    /// fuse: the image would be written from reduction garbage that the next
    /// `truncate_scratch` reclaims, and read back as a wrong term on the *next
    /// run*.  `Definition` stores `Persistent<_>` precisely so this cannot
    /// happen; the check is here because "cannot happen" is not "does not
    /// happen".
    pub fn check_persistent(self) -> Result<()> {
        let raw = match self.key() {
            Key::Node(i) => i,
            Key::Elims(s, _) | Key::Plus(s, _) => s,
            Key::Dom(d) => d,
        };
        if raw & 0x8000_0000 != 0 {
            // The generic blame.  `defs::roots` runs this same check over the
            // root set first, where the field a handle came out of is still in
            // hand, and rewrites `what`; what reaches here is a scratch node
            // hanging *below* a persistent one, which no field names because it
            // is not in one.
            Err(Error::ScratchHandle {
                raw,
                what: "a reachable subterm",
            })
        } else {
            Ok(())
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Stable tag codes                                                           */
/* -------------------------------------------------------------------------- */

/// The image's tag codes.
///
/// Deliberately *not* `NodeTag as u8`: the in-memory discriminant is whatever
/// order the variants happen to be declared in, and reordering them must not
/// silently change what an existing image means.  These numbers are frozen;
/// changing one is an [`super::FORMAT_VERSION`] bump.
pub mod tag {
    pub const VAR: u8 = 0;
    pub const LAM: u8 = 1;
    pub const LIT: u8 = 2;
    pub const DEF: u8 = 3;
    pub const CON: u8 = 4;
    pub const PI: u8 = 5;
    pub const SORT: u8 = 6;
    pub const LEVEL: u8 = 7;
    pub const META_V: u8 = 8;
    pub const DONT_CARE: u8 = 9;
    pub const DUMMY: u8 = 10;
    pub const UNIV: u8 = 11;
    pub const INF: u8 = 12;
    pub const SIZE_UNIV: u8 = 13;
    pub const LOCK_UNIV: u8 = 14;
    pub const LEVEL_UNIV: u8 = 15;
    pub const INTERVAL_UNIV: u8 = 16;
    pub const PI_SORT: u8 = 17;
    pub const FUN_SORT: u8 = 18;
    pub const UNIV_SORT: u8 = 19;
    pub const META_S: u8 = 20;
    pub const DEF_S: u8 = 21;
    pub const DUMMY_S: u8 = 22;
    pub const MAX: u8 = 23;
    /// How many tags the format knows; part of the shape hash.
    pub const COUNT: u8 = 24;
}

/// `flags` bit meaning "this binder is a `NoAbs`".
pub const FLAG_NO_ABS: u8 = 1;
/// `flags` bit meaning "this `Dummy` is a `DummyBrave`".
pub const FLAG_BRAVE: u8 = 1;

/* -------------------------------------------------------------------------- */
/* The shape of an image node                                                 */
/* -------------------------------------------------------------------------- */

/// Which of an image node's four payload words mean what.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// Not used by this tag; always zero.
    Unused,
    /// An index into the image's node array.
    NodeRef,
    /// The start of a run in the image's elimination slab, of length `len`.
    ElimStart,
    /// The start of a run in the image's level-summand slab, of length `len`.
    PlusStart,
    /// An index into the image's domain array.
    DomRef,
    /// An index into a local interner table.
    TableRef,
    /// A plain number: a de Bruijn index, an `Inf` level, a `Max` constant.
    Plain,
}

/// The meaning of `(a, b, c, d)` for a tag code.
///
/// This is the decoder's map of the node array and the input to
/// [`Graph::check_layout`].  It mirrors the constructors in
/// `syntax_internal::arena` word for word, which is what keeps the image's
/// node layout *the arena's* node layout.
pub fn node_shape(t: u8, flags: u8) -> Result<[Word; 4]> {
    use Word::{DomRef, ElimStart, NodeRef, Plain, PlusStart, TableRef, Unused};
    Ok(match t {
        tag::VAR => [Plain, ElimStart, Unused, Unused],
        tag::LAM => [TableRef, TableRef, NodeRef, Unused],
        tag::LIT => [TableRef, Unused, Unused, Unused],
        tag::DEF | tag::DEF_S => [TableRef, ElimStart, Unused, Unused],
        tag::CON => [TableRef, ElimStart, Unused, Unused],
        tag::PI => [DomRef, TableRef, NodeRef, NodeRef],
        tag::SORT | tag::LEVEL | tag::DONT_CARE | tag::UNIV | tag::UNIV_SORT => {
            [NodeRef, Unused, Unused, Unused]
        }
        tag::META_V | tag::META_S => [TableRef, ElimStart, Unused, Unused],
        tag::DUMMY => {
            if flags & FLAG_BRAVE != 0 {
                [NodeRef, ElimStart, Unused, Unused]
            } else {
                [TableRef, ElimStart, Unused, Unused]
            }
        }
        tag::INF => [Plain, Unused, Unused, Unused],
        tag::SIZE_UNIV | tag::LOCK_UNIV | tag::LEVEL_UNIV | tag::INTERVAL_UNIV => {
            [Unused, Unused, Unused, Unused]
        }
        tag::PI_SORT => [DomRef, NodeRef, TableRef, NodeRef],
        tag::FUN_SORT => [NodeRef, NodeRef, Unused, Unused],
        tag::DUMMY_S => [TableRef, Unused, Unused, Unused],
        tag::MAX => [Plain, PlusStart, Unused, Unused],
        _ => {
            return Err(Error::BadTag {
                what: "node tag",
                tag: u32::from(t),
            })
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Children                                                                   */
/* -------------------------------------------------------------------------- */

fn term_children(t: &Terms, id: TermId) -> SmallVec<[Ref; 4]> {
    let mut out: SmallVec<[Ref; 4]> = SmallVec::new();
    let push_spine = |out: &mut SmallVec<[Ref; 4]>, es: Elims| {
        if es.len != 0 {
            out.push(Ref::Elims(es.start, es.len));
        }
    };
    match t.term(id) {
        Term::Var(_, es) | Term::Def(_, es) | Term::Con(_, _, es) | Term::MetaV(_, es) => {
            push_spine(&mut out, es);
        }
        Term::Lam(_, b) => out.push(Ref::Term(b.body)),
        Term::Lit(_) => {}
        Term::Pi(d, cod) => {
            out.push(Ref::Dom(d));
            out.push(Ref::Sort(cod.body.sort));
            out.push(Ref::Term(cod.body.term));
        }
        Term::Sort(s) => out.push(Ref::Sort(s)),
        Term::Level(l) => out.push(Ref::Level(l)),
        Term::DontCare(x) => out.push(Ref::Term(x)),
        Term::Dummy(k, es) => {
            if let DummyKind::DummyBrave(x) = k {
                out.push(Ref::Term(x));
            }
            push_spine(&mut out, es);
        }
    }
    out
}

fn sort_children(t: &Terms, id: SortId) -> SmallVec<[Ref; 4]> {
    let mut out: SmallVec<[Ref; 4]> = SmallVec::new();
    match t.sort(id) {
        Sort::Univ(_, l) => out.push(Ref::Level(l)),
        Sort::Inf(..)
        | Sort::SizeUniv
        | Sort::LockUniv
        | Sort::LevelUniv
        | Sort::IntervalUniv
        | Sort::DummyS(_) => {}
        Sort::PiSort(d, s, cod) => {
            out.push(Ref::Dom(d));
            out.push(Ref::Sort(s));
            out.push(Ref::Sort(cod.body));
        }
        Sort::FunSort(a, b) => {
            out.push(Ref::Sort(a));
            out.push(Ref::Sort(b));
        }
        Sort::UnivSort(s) => out.push(Ref::Sort(s)),
        Sort::MetaS(_, es) | Sort::DefS(_, es) => {
            if es.len != 0 {
                out.push(Ref::Elims(es.start, es.len));
            }
        }
    }
    out
}

fn children(t: &Terms, r: Ref) -> SmallVec<[Ref; 4]> {
    match r {
        Ref::Term(id) => term_children(t, id),
        Ref::Sort(id) => sort_children(t, id),
        Ref::Level(id) => {
            let l = t.level(id);
            if l.plus.len == 0 {
                SmallVec::new()
            } else {
                let mut v = SmallVec::new();
                v.push(Ref::Plus(l.plus.start, l.plus.len));
                v
            }
        }
        Ref::Elims(s, l) => {
            let mut out: SmallVec<[Ref; 4]> = SmallVec::new();
            for e in t.elims(Tier::Persistent, Elims { start: s, len: l }) {
                match *e {
                    Elim::Apply(_, x) => out.push(Ref::Term(x)),
                    Elim::Proj(..) => {}
                    Elim::IApply(x, y, rr) => {
                        out.push(Ref::Term(x));
                        out.push(Ref::Term(y));
                        out.push(Ref::Term(rr));
                    }
                }
            }
            out
        }
        Ref::Plus(s, l) => t
            .plus(Tier::Persistent, PlusSlice { start: s, len: l })
            .iter()
            .map(|p| Ref::Term(p.atom))
            .collect(),
        Ref::Dom(d) => {
            let dom = *t.dom(d);
            let mut out: SmallVec<[Ref; 4]> = SmallVec::new();
            out.push(Ref::Term(dom.value));
            if let Some(s) = dom.sort {
                out.push(Ref::Sort(s));
            }
            if let Some(x) = dom.tactic {
                out.push(Ref::Term(x));
            }
            out
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Ownership                                                                  */
/* -------------------------------------------------------------------------- */

/// One entry of the ownership map.
///
/// The typed [`Ref`] is kept alongside the owner because the shared region's
/// roots are found by scanning this map, and a bare [`Key`] cannot be turned
/// back into a handle: `TermId::from_raw` is private, which is exactly the
/// property that stops the rest of the type checker from fabricating one.
#[derive(Clone, Copy)]
struct Entry {
    r: Ref,
    owner: u32,
}

/// Which reachable references have the same image record.
///
/// The arena hash-conses what it can, but two references can still write the
/// same record: two occurrences of one name with two spellings are two
/// nodes (the image keeps one spelling per name, `SpelledTable`), and so are
/// a term built while the module's imports were checked in the same state
/// and the same term built against their images.  Which of those a run has
/// is its history, not the module's, and owning and laying out the graph by
/// arena identity made the image depend on it: one node in two private
/// regions in one run, one node in the shared region in another.  So the
/// image is laid out by record: a first pass places every reference
/// bottom-up into a scratch image, identifying a reference whose record
/// (with its children already identified) is one already placed, and every
/// later pass treats each class as its first member, the representative.
#[derive(Default)]
struct Canon {
    /// Every key that is not its class's representative, to that.
    rep: FxHashMap<Key, Key>,
    /// Each representative with another member, to those.
    members: FxHashMap<Key, Vec<Key>>,
    /// The names and literals some occurrence carried a spelling of
    /// (`SpelledTable`), merged occurrences included.
    spelled_qnames: Vec<QNameId>,
    spelled_lits: Vec<LitId>,
}

/// An image record, for [`Canon`].
#[derive(PartialEq, Eq, Hash)]
enum Record {
    Node(ImgNode),
    Elims(Vec<ImgElim>),
    Plus(Vec<ImgPlus>),
    Dom(ImgDom),
}

impl Canon {
    fn compute(t: &Terms, roots: &[Vec<Ref>], shared_roots: &[Ref]) -> Result<Canon> {
        let mut g = Graph::default();
        g.push_sentinels();
        let mut seen: FxHashMap<Record, Key> = FxHashMap::default();
        let mut out = Canon::default();
        let all: Vec<Ref> = shared_roots.iter().chain(roots.iter().flatten()).copied().collect();
        let mut stack: Vec<(Ref, bool)> = all.iter().rev().map(|&r| (r, false)).collect();
        let mut on_stack: FxHashSet<Key> = FxHashSet::default();
        while let Some((r, expanded)) = stack.pop() {
            let k = r.key();
            if g.placed.contains_key(&k) {
                continue;
            }
            if expanded {
                let (n0, e0, p0, d0) = (g.nodes.len(), g.elims.len(), g.plus.len(), g.doms.len());
                g.place_raw(t, r)?;
                let rec = match r {
                    Ref::Term(_) | Ref::Sort(_) | Ref::Level(_) => Record::Node(g.nodes[n0]),
                    Ref::Elims(..) => Record::Elims(g.elims[e0..].to_vec()),
                    Ref::Plus(..) => Record::Plus(g.plus[p0..].to_vec()),
                    Ref::Dom(_) => Record::Dom(g.doms[d0]),
                };
                if let Some(&first) = seen.get(&rec) {
                    g.nodes.truncate(n0);
                    g.elims.truncate(e0);
                    g.plus.truncate(p0);
                    g.doms.truncate(d0);
                    let ix = g.ix(first)?;
                    g.placed.insert(k, ix);
                    out.rep.insert(k, first);
                    out.members.entry(first).or_default().push(k);
                } else {
                    seen.insert(rec, k);
                }
                on_stack.remove(&k);
                continue;
            }
            r.check_persistent()?;
            if !on_stack.insert(k) {
                return Err(Error::Cycle);
            }
            stack.push((r, true));
            for c in children(t, r).into_iter().rev() {
                if !g.placed.contains_key(&c.key()) {
                    stack.push((c, false));
                }
            }
        }
        out.spelled_qnames = g.qnames.spelled.iter().map(|&i| g.qnames.items[i as usize]).collect();
        out.spelled_lits = g.lits.spelled.iter().map(|&i| g.lits.items[i as usize]).collect();
        Ok(out)
    }
}

/// Which region each reachable reference belongs to.
#[derive(Default)]
pub struct Ownership {
    map: FxHashMap<Key, Entry>,
    /// Every key of `map`, in the order the walk first reached it: a function
    /// of the roots and of the terms' structure, where a `Key` is an index
    /// into this run's arena.
    order: Vec<Key>,
    /// [`Canon::rep`]: every key is owned as its class's representative.
    canon: FxHashMap<Key, Key>,
}

impl Ownership {
    /// The representative of `k`'s class (see [`Canon`]).
    #[must_use]
    fn rep(&self, k: Key) -> Key {
        self.canon.get(&k).copied().unwrap_or(k)
    }

    #[must_use]
    pub fn get(&self, k: Key) -> Option<u32> {
        self.map.get(&self.rep(k)).map(|e| e.owner)
    }

    /// Claim `k` for `owner`.
    ///
    /// Returns the owner to propagate to the children, or `None` if nothing
    /// changed.  A reference's state only ever moves
    /// `unowned -> one definition -> SHARED`, so each reference pushes its
    /// children at most twice and the pass is linear in the edge count.
    fn claim(&mut self, r: Ref, owner: u32) -> Option<u32> {
        use std::collections::hash_map::Entry as E;
        let k = self.rep(r.key());
        match self.map.entry(k) {
            E::Vacant(v) => {
                self.order.push(*v.key());
                v.insert(Entry { r, owner });
                Some(owner)
            }
            E::Occupied(mut o) => {
                let cur = o.get().owner;
                if cur == owner || cur == SHARED {
                    None
                } else {
                    o.get_mut().owner = SHARED;
                    Some(SHARED)
                }
            }
        }
    }

    /// Walk everything reachable from `roots`, attributing it to `owner`.
    ///
    /// Iterative: unbounded recursion is forbidden, and a term graph is
    /// as deep as the user's source makes it.
    pub fn visit(&mut self, t: &Terms, owner: u32, roots: &[Ref]) -> Result<()> {
        let mut stack: Vec<(Ref, u32)> = roots.iter().map(|&r| (r, owner)).collect();
        while let Some((r, o)) = stack.pop() {
            r.check_persistent()?;
            let Some(next) = self.claim(r, o) else {
                continue;
            };
            for c in children(t, r) {
                stack.push((c, next));
            }
        }
        Ok(())
    }
}

/* -------------------------------------------------------------------------- */
/* The image arrays                                                           */
/* -------------------------------------------------------------------------- */

/// A node in the image: the same five words as
/// [`Node`](crate::syntax_internal::Node), in the same roles, with every index
/// rewritten to be image-local.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct ImgNode {
    pub tag: u8,
    pub flags: u8,
    pub len: u16,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

/// An elimination in the image.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ImgElim {
    Apply { info: u32, term: u32 },
    Proj { origin: u8, name: u32 },
    IApply { x: u32, y: u32, r: u32 },
}

/// A level summand in the image.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ImgPlus {
    pub n: u32,
    pub atom: u32,
}

/// A domain in the image.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct ImgDom {
    pub info: u32,
    /// Index into the `ARENA_NAMED_NAMES` table, `None` for an unnamed domain.
    pub name: Option<u32>,
    pub is_finite: bool,
    pub tactic: Option<u32>,
    pub sort: Option<u32>,
    pub value: u32,
}

/// The extent of one region in the four arrays.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Region {
    pub node_start: u32,
    pub node_len: u32,
    pub elim_start: u32,
    pub elim_len: u32,
    pub plus_start: u32,
    pub plus_len: u32,
    pub dom_start: u32,
    pub dom_len: u32,
}

impl Region {
    #[must_use]
    pub fn node_end(&self) -> u32 {
        self.node_start + self.node_len
    }
}

/// An interning table built during the walk: arena handle to image index.
pub struct Table<K: std::hash::Hash + Eq + Copy> {
    index: FxHashMap<K, u32>,
    pub items: Vec<K>,
}

/// Hand-written, because `#[derive(Default)]` would demand `K: Default` and
/// none of the handle types have one.
impl<K: std::hash::Hash + Eq + Copy> Default for Table<K> {
    fn default() -> Self {
        Table {
            index: FxHashMap::default(),
            items: Vec::new(),
        }
    }
}

impl<K: std::hash::Hash + Eq + Copy> Table<K> {
    pub fn intern(&mut self, k: K) -> u32 {
        if let Some(&i) = self.index.get(&k) {
            return i;
        }
        let i = self.items.len() as u32;
        self.items.push(k);
        self.index.insert(k, i);
        i
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }
}

/// A handle that carries an occurrence spelling ([`QNameId::spelling`]).
pub trait Spelled: std::hash::Hash + Eq + Copy {
    fn spelling_bits(self) -> u32;
}
impl Spelled for QNameId {
    fn spelling_bits(self) -> u32 {
        self.spelling()
    }
}
impl Spelled for LitId {
    fn spelling_bits(self) -> u32 {
        self.spelling()
    }
}

/// A [`Table`] of names (or of literals that hold one) that also records
/// which entries some occurrence met during the walk had a spelling other
/// than the entry's own.
///
/// The image stores one spelling per name, as upstream's does: its
/// serialiser memoises a `QName` on its `NameId` (`icodeMemo qnameD`,
/// `Serialise/Instances/Internal.hs`), so every occurrence of a name in an
/// interface reads back with the spelling the encoder met first.  Which
/// one that is depends on upstream's traversal order, so an entry marked
/// here reads back with [`QNameId::SPELLING_UNKNOWN`].
pub struct SpelledTable<K: Spelled> {
    pub table: Table<K>,
    pub spelled: rustc_hash::FxHashSet<u32>,
}

impl<K: Spelled> Default for SpelledTable<K> {
    fn default() -> Self {
        SpelledTable {
            table: Table::default(),
            spelled: rustc_hash::FxHashSet::default(),
        }
    }
}

impl<K: Spelled> SpelledTable<K> {
    pub fn intern(&mut self, k: K) -> u32 {
        let i = self.table.intern(k);
        if k.spelling_bits() != 0 {
            self.spelled.insert(i);
        }
        i
    }
    #[must_use]
    pub fn is_spelled(&self, i: usize) -> bool {
        self.spelled.contains(&(i as u32))
    }
}

impl<K: Spelled> std::ops::Deref for SpelledTable<K> {
    type Target = Table<K>;
    fn deref(&self) -> &Table<K> {
        &self.table
    }
}

/* -------------------------------------------------------------------------- */
/* The graph                                                                  */
/* -------------------------------------------------------------------------- */

/// The laid-out image of a module's term graph.
#[derive(Default)]
pub struct Graph {
    pub nodes: Vec<ImgNode>,
    pub elims: Vec<ImgElim>,
    pub plus: Vec<ImgPlus>,
    pub doms: Vec<ImgDom>,
    /// Region 0: everything more than one definition reaches.
    pub shared: Region,
    /// One per definition, in definition order, following the shared region.
    pub regions: Vec<Region>,

    /* -- handle-to-image maps, for the definition payload encoder --------- */
    placed: FxHashMap<Key, u32>,
    /// [`Canon`]: each key's representative, and each representative's
    /// other members, so that placing one places them all.
    canon_rep: FxHashMap<Key, Key>,
    canon_members: FxHashMap<Key, Vec<Key>>,

    /* -- local interner tables ------------------------------------------- */
    pub qnames: SpelledTable<QNameId>,
    pub con_heads: Table<ConHeadId>,
    pub metas: Table<MetaIdx>,
    pub lits: SpelledTable<LitId>,
    pub arg_infos: Table<ArgInfoId>,
    /// The named domains' `NamedName`s (`ARENA_NAMED_NAMES`).
    pub named_names: Table<crate::syntax_internal::NamedNameId>,
    pub syms: Table<Symbol>,
    /// `PatternInfo` handles, interned by *value* into the image: a
    /// `PatternInfoId` means nothing outside the `Terms` that issued it, so
    /// the image stores the record and the decoder re-interns it.
    pub pattern_infos: Table<crate::syntax_internal::PatternInfoId>,
}

impl Graph {
    /// Lay out the image.  `roots[k]` is what definition `k` reaches directly.
    ///
    /// `shared_roots` is what the *module* reaches without going through any
    /// one definition — today that is the `BUILTIN` bindings (see
    /// [`super::builtins::roots`]).  They are visited with owner [`SHARED`],
    /// which is not a shortcut: [`Ownership::claim`] treats `SHARED` like any
    /// other owner except that it never demotes, so everything below such a
    /// root lands in the shared region and nothing below it can later be
    /// claimed privately by a definition.  That is exactly the property the
    /// layout invariant needs, because [`Graph::regions`] stays one entry per
    /// definition — `decode_module_lazy` refuses an image where it is not —
    /// so a builtin-only node has nowhere else it could be emitted.
    pub fn build(t: &Terms, roots: &[Vec<Ref>], shared_roots: &[Ref]) -> Result<Graph> {
        let canon = Canon::compute(t, roots, shared_roots)?;
        let mut own = Ownership {
            canon: canon.rep.clone(),
            ..Ownership::default()
        };
        own.visit(t, SHARED, shared_roots)?;
        for (k, rs) in roots.iter().enumerate() {
            own.visit(t, u32::try_from(k).map_err(|_| Error::TooLarge)?, rs)?;
        }

        let mut g = Graph::default();
        g.push_sentinels();
        g.canon_rep = canon.rep;
        g.canon_members = canon.members;

        // The shared region first.  It is downward-closed, so a post-order
        // walk from any shared reference stays inside it.  In the order the
        // ownership walk first reached them, which two runs over the same
        // module agree on.  A `HashMap`'s iteration order is not that, and
        // neither is the order of the keys themselves: they are positions in
        // this run's arena, which depend on what else the run checked first,
        // and an image whose bytes depend on that has a different identity
        // (`super::image_id`) in every run.
        let shared_roots: Vec<Ref> = own
            .order
            .iter()
            .filter_map(|k| own.map.get(k))
            .filter(|e| e.owner == SHARED)
            .map(|e| e.r)
            .collect();
        g.shared = g.emit_region(t, &own, SHARED, &shared_roots)?;

        for (k, rs) in roots.iter().enumerate() {
            let r = g.emit_region(t, &own, k as u32, rs)?;
            g.regions.push(r);
        }
        // A merged occurrence was not walked here; its spelling still counts.
        for q in canon.spelled_qnames {
            if let Some(&i) = g.qnames.table.index.get(&q) {
                g.qnames.spelled.insert(i);
            }
        }
        for l in canon.spelled_lits {
            if let Some(&i) = g.lits.table.index.get(&l) {
                g.lits.spelled.insert(i);
            }
        }
        Ok(g)
    }

    /// Index 0 of every array is the reserved sentinel, so that an image
    /// index has the same meaning as a live handle: `TermId` and friends
    /// wrap `NonZeroU32` and `Tier1::new` puts a dummy node at 0, so a
    /// zero in an image record can mean `None` in exactly four bytes.
    /// `place` never hands out 0, so nothing ever references these; the
    /// decoder refuses to dereference index 0 rather than relocating them.
    fn push_sentinels(&mut self) {
        self.nodes.push(ImgNode::default());
        self.elims.push(ImgElim::Apply { info: 0, term: 0 });
        self.plus.push(ImgPlus { n: 0, atom: 0 });
        self.doms.push(ImgDom {
            info: 0,
            name: None,
            is_finite: false,
            tactic: None,
            sort: None,
            value: 0,
        });
    }

    /// Emit one region in child-before-parent order.
    ///
    /// Iterative post-order: a term graph is as deep as the source makes it,
    /// and the remaining deep recursions get an explicit
    /// stack rather than the Rust one.
    fn emit_region(
        &mut self,
        t: &Terms,
        own: &Ownership,
        region: u32,
        roots: &[Ref],
    ) -> Result<Region> {
        let node_start = len32(self.nodes.len())?;
        let elim_start = len32(self.elims.len())?;
        let plus_start = len32(self.plus.len())?;
        let dom_start = len32(self.doms.len())?;

        let mut stack: Vec<(Ref, bool)> = roots.iter().rev().map(|&r| (r, false)).collect();
        let mut on_stack: FxHashSet<Key> = FxHashSet::default();

        while let Some((r, expanded)) = stack.pop() {
            let k = r.key();
            if own.get(k) != Some(region) || self.placed.contains_key(&k) {
                continue;
            }
            if expanded {
                self.place(t, r)?;
                on_stack.remove(&k);
                continue;
            }
            if !on_stack.insert(k) {
                // The persistent tier is a DAG: a node is interned only after
                // its children exist, so it cannot reach itself.  If it does,
                // the arena invariant is broken and we must not loop forever.
                return Err(Error::Cycle);
            }
            stack.push((r, true));
            for c in children(t, r).into_iter().rev() {
                if own.get(c.key()) == Some(region) && !self.placed.contains_key(&c.key()) {
                    stack.push((c, false));
                }
            }
        }

        Ok(Region {
            node_start,
            node_len: len32(self.nodes.len())? - node_start,
            elim_start,
            elim_len: len32(self.elims.len())? - elim_start,
            plus_start,
            plus_len: len32(self.plus.len())? - plus_start,
            dom_start,
            dom_len: len32(self.doms.len())? - dom_start,
        })
    }

    /// The image index of an already-placed reference.
    pub fn ix(&self, k: Key) -> Result<u32> {
        self.placed.get(&k).copied().ok_or(Error::Unplaced)
    }

    /// The image index of an already-placed term.
    pub fn term_ix(&self, x: TermId) -> Result<u32> {
        self.ix(Key::Node(x.raw()))
    }

    /// The image index of an already-placed type, as `(sort, term)`.
    pub fn type_ix(&self, ty: Type) -> Result<(u32, u32)> {
        Ok((self.ix(Key::Node(ty.sort.raw()))?, self.term_ix(ty.term)?))
    }

    /// Append `r` to the image, rewriting its references to image indices.
    ///
    /// Everything it holds has already been placed, because this is called in
    /// post-order.  A missing one is [`Error::Unplaced`] rather than a
    /// silently wrong index.
    fn place(&mut self, t: &Terms, r: Ref) -> Result<()> {
        self.place_raw(t, r)?;
        // Every member of the class is this record ([`Canon`]).
        let key = r.key();
        let ix = self.ix(key)?;
        let rep = self.canon_rep.get(&key).copied().unwrap_or(key);
        self.placed.insert(rep, ix);
        if let Some(ms) = self.canon_members.get(&rep) {
            for m in ms {
                self.placed.insert(*m, ix);
            }
        }
        Ok(())
    }

    fn place_raw(&mut self, t: &Terms, r: Ref) -> Result<()> {
        let key = r.key();
        match r {
            Ref::Term(id) => {
                let n = self.img_term(t, id)?;
                let ix = len32(self.nodes.len())?;
                self.nodes.push(n);
                self.placed.insert(key, ix);
            }
            Ref::Sort(id) => {
                let n = self.img_sort(t, id)?;
                let ix = len32(self.nodes.len())?;
                self.nodes.push(n);
                self.placed.insert(key, ix);
            }
            Ref::Level(id) => {
                let l: Level = t.level(id);
                let b = if l.plus.len == 0 {
                    0
                } else {
                    self.ix(Key::Plus(l.plus.start, l.plus.len))?
                };
                let ix = len32(self.nodes.len())?;
                self.nodes.push(ImgNode {
                    tag: tag::MAX,
                    flags: 0,
                    len: l.plus.len,
                    a: l.constant,
                    b,
                    ..ImgNode::default()
                });
                self.placed.insert(key, ix);
            }
            Ref::Elims(s, l) => {
                let ix = len32(self.elims.len())?;
                let es: Vec<Elim> = t
                    .elims(Tier::Persistent, Elims { start: s, len: l })
                    .to_vec();
                for e in es {
                    let ie = match e {
                        Elim::Apply(info, x) => ImgElim::Apply {
                            info: self.arg_infos.intern(info),
                            term: self.term_ix(x)?,
                        },
                        Elim::Proj(o, f) => ImgElim::Proj {
                            origin: super::tables::proj_origin_code(o),
                            name: self.qnames.intern(f),
                        },
                        Elim::IApply(x, y, rr) => ImgElim::IApply {
                            x: self.term_ix(x)?,
                            y: self.term_ix(y)?,
                            r: self.term_ix(rr)?,
                        },
                    };
                    self.elims.push(ie);
                }
                self.placed.insert(key, ix);
            }
            Ref::Plus(s, l) => {
                let ix = len32(self.plus.len())?;
                let ps = t
                    .plus(Tier::Persistent, PlusSlice { start: s, len: l })
                    .to_vec();
                for p in ps {
                    let atom = self.term_ix(p.atom)?;
                    self.plus.push(ImgPlus { n: p.n, atom });
                }
                self.placed.insert(key, ix);
            }
            Ref::Dom(d) => {
                let dom = *t.dom(d);
                // A named domain (`{x = …}`, `∀ n → {{_ : C n}}`) carries its
                // name through the `ARENA_NAMED_NAMES` table and is re-interned
                // on load with `Terms::intern_named_name`.  Refusing it made
                // `Agda.Builtin.FromNat` and every module importing it
                // non-importable, so each importer re-checked them from source.
                let name = if dom.name.is_none() {
                    None
                } else {
                    Some(self.named_names.intern(dom.name))
                };
                if t.dom_rew(d).is_some() {
                    // A `@rewrite` domain carries a `LocalEquation` and a
                    // `RewriteRuleId` in a side table and the format has no
                    // slot for them.  Dropping one silently would change what
                    // reduces on the next run.
                    return Err(Error::Unsupported {
                        what: "@rewrite domain",
                    });
                }
                let info = self.arg_infos.intern(dom.info);
                let value = self.term_ix(dom.value)?;
                let sort = dom.sort.map(|s| self.ix(Key::Node(s.raw()))).transpose()?;
                let tactic = dom.tactic.map(|x| self.term_ix(x)).transpose()?;
                let ix = len32(self.doms.len())?;
                self.doms.push(ImgDom {
                    info,
                    name,
                    is_finite: dom.is_finite,
                    tactic,
                    sort,
                    value,
                });
                self.placed.insert(key, ix);
            }
        }
        Ok(())
    }

    fn spine(&self, es: Elims) -> Result<(u32, u16)> {
        if es.len == 0 {
            Ok((0, 0))
        } else {
            Ok((self.ix(Key::Elims(es.start, es.len))?, es.len))
        }
    }

    fn img_term(&mut self, t: &Terms, id: TermId) -> Result<ImgNode> {
        let n = match t.term(id) {
            Term::Var(i, es) => {
                let (b, len) = self.spine(es)?;
                ImgNode {
                    tag: tag::VAR,
                    len,
                    a: i,
                    b,
                    ..ImgNode::default()
                }
            }
            Term::Lam(info, b) => ImgNode {
                tag: tag::LAM,
                flags: abs_flag(b.kind),
                a: self.arg_infos.intern(info),
                b: self.syms.intern(b.name),
                c: self.term_ix(b.body)?,
                ..ImgNode::default()
            },
            Term::Lit(l) => ImgNode {
                tag: tag::LIT,
                a: self.lits.intern(l),
                ..ImgNode::default()
            },
            Term::Def(f, es) => {
                let (b, len) = self.spine(es)?;
                ImgNode {
                    tag: tag::DEF,
                    len,
                    a: self.qnames.intern(f),
                    b,
                    ..ImgNode::default()
                }
            }
            Term::Con(c, ci, es) => {
                let (b, len) = self.spine(es)?;
                ImgNode {
                    tag: tag::CON,
                    flags: con_origin_code(ci),
                    len,
                    a: self.con_heads.intern(c),
                    b,
                    ..ImgNode::default()
                }
            }
            Term::Pi(d, cod) => {
                let (s, x) = self.type_ix(cod.body)?;
                ImgNode {
                    tag: tag::PI,
                    flags: abs_flag(cod.kind),
                    a: self.ix(Key::Dom(d.0))?,
                    b: self.syms.intern(cod.name),
                    c: s,
                    d: x,
                    ..ImgNode::default()
                }
            }
            Term::Sort(s) => ImgNode {
                tag: tag::SORT,
                a: self.ix(Key::Node(s.raw()))?,
                ..ImgNode::default()
            },
            Term::Level(l) => ImgNode {
                tag: tag::LEVEL,
                a: self.ix(Key::Node(l.raw()))?,
                ..ImgNode::default()
            },
            Term::MetaV(m, es) => {
                let (b, len) = self.spine(es)?;
                let idx = t.meta_ids().lookup(m).ok_or(Error::Unplaced)?;
                ImgNode {
                    tag: tag::META_V,
                    len,
                    a: self.metas.intern(idx),
                    b,
                    ..ImgNode::default()
                }
            }
            Term::DontCare(x) => ImgNode {
                tag: tag::DONT_CARE,
                a: self.term_ix(x)?,
                ..ImgNode::default()
            },
            Term::Dummy(k, es) => {
                let (b, len) = self.spine(es)?;
                match k {
                    DummyKind::DummyNamed(s) => ImgNode {
                        tag: tag::DUMMY,
                        len,
                        a: self.syms.intern(s),
                        b,
                        ..ImgNode::default()
                    },
                    DummyKind::DummyBrave(x) => ImgNode {
                        tag: tag::DUMMY,
                        flags: FLAG_BRAVE,
                        len,
                        a: self.term_ix(x)?,
                        b,
                        ..ImgNode::default()
                    },
                }
            }
        };
        Ok(n)
    }

    fn img_sort(&mut self, t: &Terms, id: SortId) -> Result<ImgNode> {
        let n = match t.sort(id) {
            Sort::Univ(u, l) => ImgNode {
                tag: tag::UNIV,
                flags: super::tables::univ_code(u),
                a: self.ix(Key::Node(l.raw()))?,
                ..ImgNode::default()
            },
            Sort::Inf(u, k) => ImgNode {
                tag: tag::INF,
                flags: super::tables::univ_code(u),
                a: k,
                ..ImgNode::default()
            },
            Sort::SizeUniv => nullary(tag::SIZE_UNIV),
            Sort::LockUniv => nullary(tag::LOCK_UNIV),
            Sort::LevelUniv => nullary(tag::LEVEL_UNIV),
            Sort::IntervalUniv => nullary(tag::INTERVAL_UNIV),
            Sort::PiSort(d, s, cod) => ImgNode {
                tag: tag::PI_SORT,
                flags: abs_flag(cod.kind),
                a: self.ix(Key::Dom(d.0))?,
                b: self.ix(Key::Node(s.raw()))?,
                c: self.syms.intern(cod.name),
                d: self.ix(Key::Node(cod.body.raw()))?,
                ..ImgNode::default()
            },
            Sort::FunSort(a, b) => ImgNode {
                tag: tag::FUN_SORT,
                a: self.ix(Key::Node(a.raw()))?,
                b: self.ix(Key::Node(b.raw()))?,
                ..ImgNode::default()
            },
            Sort::UnivSort(s) => ImgNode {
                tag: tag::UNIV_SORT,
                a: self.ix(Key::Node(s.raw()))?,
                ..ImgNode::default()
            },
            Sort::MetaS(m, es) => {
                let (b, len) = self.spine(es)?;
                let idx = t.meta_ids().lookup(m).ok_or(Error::Unplaced)?;
                ImgNode {
                    tag: tag::META_S,
                    len,
                    a: self.metas.intern(idx),
                    b,
                    ..ImgNode::default()
                }
            }
            Sort::DefS(f, es) => {
                let (b, len) = self.spine(es)?;
                ImgNode {
                    tag: tag::DEF_S,
                    len,
                    a: self.qnames.intern(f),
                    b,
                    ..ImgNode::default()
                }
            }
            Sort::DummyS(s) => ImgNode {
                tag: tag::DUMMY_S,
                a: self.syms.intern(s),
                ..ImgNode::default()
            },
        };
        Ok(n)
    }

    /// The lazy-loading invariant, checked.
    ///
    /// Every node in definition `k`'s private range references only the shared
    /// region or definition `k`'s own range, and always at a strictly lower
    /// image index.  If this holds, relocating one definition is
    /// `shared ++ region[k]` in a single forward pass; if it does not, lazy
    /// per-definition loading is not available and the layout is a lie.
    pub fn check_layout(&self) -> Result<()> {
        let shared_end = self.shared.node_end();
        for (ri, reg) in std::iter::once(&self.shared)
            .chain(self.regions.iter())
            .enumerate()
        {
            let ri = ri as u32;
            for ix in reg.node_start..reg.node_end() {
                let n = self.nodes[ix as usize];
                for (k, w) in node_shape(n.tag, n.flags)?.iter().zip([n.a, n.b, n.c, n.d]) {
                    match k {
                        Word::NodeRef => {
                            if w >= ix {
                                return Err(Error::LayoutForward { at: ix, to: w });
                            }
                            if w >= shared_end && !(w >= reg.node_start && w < reg.node_end()) {
                                return Err(Error::LayoutCrossRegion {
                                    region: ri,
                                    at: ix,
                                    to: w,
                                });
                            }
                        }
                        Word::DomRef => self.check_slab(
                            ri,
                            ix,
                            w,
                            1,
                            self.shared.dom_start,
                            self.shared.dom_len,
                            reg.dom_start,
                            reg.dom_len,
                        )?,
                        Word::ElimStart if n.len != 0 => self.check_slab(
                            ri,
                            ix,
                            w,
                            u32::from(n.len),
                            self.shared.elim_start,
                            self.shared.elim_len,
                            reg.elim_start,
                            reg.elim_len,
                        )?,
                        Word::PlusStart if n.len != 0 => self.check_slab(
                            ri,
                            ix,
                            w,
                            u32::from(n.len),
                            self.shared.plus_start,
                            self.shared.plus_len,
                            reg.plus_start,
                            reg.plus_len,
                        )?,
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn check_slab(
        &self,
        region: u32,
        at: u32,
        start: u32,
        len: u32,
        sh_start: u32,
        sh_len: u32,
        own_start: u32,
        own_len: u32,
    ) -> Result<()> {
        let inside = |a: u32, b: u32| start >= a && start + len <= a + b;
        if inside(sh_start, sh_len) || inside(own_start, own_len) {
            Ok(())
        } else {
            Err(Error::LayoutCrossRegion {
                region,
                at,
                to: start,
            })
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Helpers                                                                    */
/* -------------------------------------------------------------------------- */

fn nullary(tag: u8) -> ImgNode {
    ImgNode {
        tag,
        ..ImgNode::default()
    }
}

#[must_use]
pub fn abs_flag(k: AbsKind) -> u8 {
    match k {
        AbsKind::Abs => 0,
        AbsKind::NoAbs => FLAG_NO_ABS,
    }
}

#[must_use]
pub fn abs_kind_of(flags: u8) -> AbsKind {
    if flags & FLAG_NO_ABS != 0 {
        AbsKind::NoAbs
    } else {
        AbsKind::Abs
    }
}

/// A stable code for [`ConOrigin`].  Exhaustive on purpose: a new variant is a
/// compile error here rather than a constructor that serialises as another.
#[must_use]
pub fn con_origin_code(c: ConOrigin) -> u8 {
    match c {
        ConOrigin::ConOSystem => 0,
        ConOrigin::ConOCon => 1,
        ConOrigin::ConORec => 2,
        ConOrigin::ConOSplit => 3,
        ConOrigin::ConORecWhere => 4,
    }
}

pub fn con_origin_of(c: u8) -> Result<ConOrigin> {
    Ok(match c {
        0 => ConOrigin::ConOSystem,
        1 => ConOrigin::ConOCon,
        2 => ConOrigin::ConORec,
        3 => ConOrigin::ConOSplit,
        4 => ConOrigin::ConORecWhere,
        t => {
            return Err(Error::BadTag {
                what: "ConOrigin",
                tag: u32::from(t),
            })
        }
    })
}

fn len32(n: usize) -> Result<u32> {
    u32::try_from(n).map_err(|_| Error::TooLarge)
}

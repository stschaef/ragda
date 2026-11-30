//! The `Definition` payloads: what the per-definition index points at.
//!
//! Each definition contributes two things to the image:
//!
//! * a *region* of the four arena arrays ([`graph`](super::graph)), holding
//!   the nodes, spines, level summands and domains it privately reaches;
//! * a *payload*, a contiguous byte blob in the `DEFS` section, holding the
//!   rest of the record — the flags, the clause structure, the name lists —
//!   with every term referred to by image node index and every name by image
//!   table index.
//!
//! The definition index records both, which is what makes "relocate this one
//! definition" a bounded operation: `shared region ++ region[k] ++ payload[k]`,
//! read forward, no back-patching.
//!
//! # What is refused rather than dropped
//!
//! Three things a `Definition` can hold have no representation here, and each
//! is an [`Error::Unsupported`] or [`Error::NoInterner`] rather than a field
//! quietly written as `None`:
//!
//! * a **compiled case tree** (`funCompiled`, `funSplitTree`, `funTreeless`,
//!   `primInv`, `primCompiled`).  These are `CCId`s into `Signature`'s private
//!   `cc` arena, which has no public accessor.  Writing `None` instead would
//!   be worse than refusing: a function whose case tree vanished reduces
//!   differently, and the wrong thing would be accepted on the *next* run.
//! * a **clause with patterns**.  A `DeBruijnPattern` holds `PatternInfoId`s,
//!   and `Terms` has no `intern_pattern_info`, so a pattern cannot be
//!   relocated into another arena at all.  See the interface requests.
//! * a **`@rewrite` domain**, refused in [`graph`](super::graph) for the same
//!   reason.
//!
//! Everything else round-trips, and the round trip is checked by construction:
//! the decoder rebuilds through `Terms`'s own interning constructors, so a
//! definition decoded into the arena it came from comes back with *the same
//! handles*, not merely equal ones.

use super::bytes::{Reader, Writer};
use super::graph::{Graph, Key, Ref};
use super::tables;
use super::{Error, Result};
use crate::monad::state::{
    CCId,
    CompiledRepresentation, ConstructorData, DatatypeData, DefId, Definition, Defn, DisplayForm,
    EtaEquality, FunctionData, FunctionFlags, IsAbstract, IsForced, IsOpaque, Language, MutualId,
    Polarity, PrimitiveData, Projection, RecordData,
};
use crate::positivity::occurrence::Occurrence;
use crate::syntax_internal::{
    Blocker, Clause, ClauseRecursive, ConHeadId, DomId, Persistent, QNameId, Tele, TeleEntry,
    Telescope, Terms, Type,
};
use agda_syntax::common::{Arg, Catchall, ExpandedEllipsis, MetaId, ProblemId};
use agda_syntax::position::Range;
use agda_utils::Symbol;

/* -------------------------------------------------------------------------- */
/* Roots                                                                      */
/* -------------------------------------------------------------------------- */

/// Every arena reference a definition holds directly.
///
/// This must be *complete*: the payload encoder looks every reference up in
/// the image and a missing one is [`Error::Unplaced`], so an omission here is
/// a loud failure at encode time rather than a definition that decodes short.
/// It is also where a scratch-tier handle is caught, and where it is given a
/// *name*.  [`Ref::check_persistent`] runs again over everything reachable, in
/// `Graph::build`, but by then all that is left of a bad handle is a raw
/// index — and a bare "a scratch-tier handle reached the serialiser" was the
/// whole of what 86 of the 237 certifying `test/Succeed` modules got instead
/// of an interface.  The check is repeated here, over the roots only, because
/// the roots are the one place the field a handle came out of is still in
/// hand.  The two are not redundant: the backstop catches a scratch *child* of
/// a persistent parent, which no field name can describe because it is not in
/// one.
///
/// # The producers, so the next reader does not have to find them again
///
/// This function is the only thing in the program that notices a scratch
/// handle in long-lived state: `TCState::reclaim_scratch`, which is what would
/// turn one into a *dangling* handle, has no caller either, so the bug is
/// latent and the serialiser's refusal is its whole observable effect.  That
/// makes the refusal easy to read as the problem.  It is not; these are:
///
/// | field blamed | where the scratch handle is made |
/// |---|---|
/// | `recTel` | `rules::record`'s `recTel = Γ ++ telh ++ ftel`, stored unpromoted; `telh` comes from `rules::data::hide_and_rel_tele`, whose loop ends in `alloc_dom(Tier::Scratch, ..)` |
/// | `recTel` | `monad::signature`'s `copy_def_`, which re-instantiates `rec.tel` with `tele_apply_tele(.., Tier::Scratch, ..)` and stores *that* back — so promoting at creation alone does not close it |
/// | `clausePats`, `clauseTel`, `clauseBody` | `Clause` has no `Persistent` field at all: `body` is a bare `Option<TermId>` and `tel`'s entries are bare `DomId`s, so a clause needs no `assume` to carry a scratch handle |
/// | `funCompiled` | the case tree, built over those same clause bodies |
///
/// There is deliberately no `Persistent<Telescope>` to hang the fix on; see
/// the note where it used to be, in [`crate::syntax_internal`].  The fix is a
/// promoting telescope constructor plus those call sites, and it is a
/// type-checker change on hot paths with `TermId`-identity consequences —
/// promotion interns, so two entries that were distinct scratch `DomId`s
/// become one persistent id — which is why it is not done here.
///
/// [`Ref::check_persistent`]: super::graph::Ref::check_persistent
pub fn roots(d: &Definition, cc: &dyn super::CcSource, t: &Terms) -> Result<Vec<Ref>> {
    let mut out = Vec::new();
    let mut w = Watch::default();
    push_type(&mut out, d.ty.get());
    w.check(&out, "defType")?;
    for df in &d.display {
        for p in &df.pats {
            out.push(Ref::Term(p.get()));
        }
        out.push(Ref::Term(df.rhs.get()));
    }
    w.check(&out, "defDisplay")?;
    defn_roots(&mut out, &d.the_def, cc, t, &mut w)?;
    w.check(&out, "theDef")?;
    Ok(out)
}

/// A cursor into a growing root list, so each field's contribution can be
/// checked under that field's own name.
///
/// Deliberately not a `Vec<&'static str>` parallel to the roots: the label is
/// only ever read on the failure path, and carrying one per reference would
/// double the allocation of the hottest list in the encoder to say something
/// that is already implied by position.
#[derive(Default)]
struct Watch {
    at: usize,
}

impl Watch {
    /// Check everything pushed since the last call, and blame `what` for it.
    fn check(&mut self, out: &[Ref], what: &'static str) -> Result<()> {
        for r in &out[self.at..] {
            if let Err(Error::ScratchHandle { raw, .. }) = r.check_persistent() {
                return Err(Error::ScratchHandle { raw, what });
            }
        }
        self.at = out.len();
        Ok(())
    }
}

fn push_type(out: &mut Vec<Ref>, t: Type) {
    out.push(Ref::Sort(t.sort));
    out.push(Ref::Term(t.term));
}

pub(super) fn push_tele(out: &mut Vec<Ref>, t: &Tele) {
    for e in &t.entries {
        out.push(Ref::Dom(e.dom));
    }
}

fn clause_roots(out: &mut Vec<Ref>, c: &Clause, w: &mut Watch) -> Result<()> {
    super::trees::pattern_roots(out, &c.named_pats)?;
    w.check(out, "clausePats")?;
    push_tele(out, &c.tel);
    w.check(out, "clauseTel")?;
    if let Some(b) = c.body {
        out.push(Ref::Term(b));
    }
    w.check(out, "clauseBody")?;
    if let Some(t) = &c.ty {
        push_type(out, t.thing);
    }
    w.check(out, "clauseType")?;
    Ok(())
}

/// The clauses of a `funInv` / `primInv` map, as [`defn_roots`] walks a
/// definition's own clauses.
fn inverse_roots(
    out: &mut Vec<Ref>,
    inv: &crate::injectivity::FunctionInverse,
    w: &mut Watch,
) -> Result<()> {
    if let crate::injectivity::FunctionInverse::Inverse(m) = inv {
        for (_, cs) in m.iter() {
            for c in cs {
                clause_roots(out, c, w)?;
            }
        }
    }
    Ok(())
}

fn defn_roots(
    out: &mut Vec<Ref>,
    d: &Defn,
    cc: &dyn super::CcSource,
    t: &Terms,
    w: &mut Watch,
) -> Result<()> {
    match d {
        Defn::Axiom { .. } | Defn::DataOrRecSig { .. } | Defn::GeneralizableVar { .. } => {}
        Defn::AbstractDefn(inner) => defn_roots(out, inner, cc, t, w)?,
        Defn::Function(f) => {
            if let Some(id) = f.compiled {
                let tree = cc.require(id, "funCompiled")?;
                super::trees::cc_roots(out, &tree, t)?;
                w.check(out, "funCompiled")?;
            }
            // Neither is populated by this build: `funSplitTree` is upstream's
            // `SplitTree`, which is unported, and `funTreeless` is a backend
            // field.  Refused rather than dropped, for the reason in the
            // module documentation -- a definition whose case tree vanished
            // reduces differently on the next run.
            no_cc(f.split_tree, "funSplitTree")?;
            no_cc(f.treeless, "funTreeless")?;
            for c in f.clauses.iter() {
                clause_roots(out, c, w)?;
            }
            inverse_roots(out, &f.inv, w)?;
        }
        Defn::Datatype(dt) => {
            if let Some(c) = &dt.clause {
                clause_roots(out, c, w)?;
            }
            push_type(out, dt.sort.get());
            w.check(out, "dataSort")?;
        }
        Defn::Record(r) => {
            if let Some(c) = &r.clause {
                clause_roots(out, c, w)?;
            }
            push_tele(out, &r.tel);
            w.check(out, "recTel")?;
        }
        Defn::Constructor(_) => {}
        Defn::Primitive(p) => {
            inverse_roots(out, &p.inv, w)?;
            if let Some(id) = p.compiled {
                let tree = cc.require(id, "primCompiled")?;
                super::trees::cc_roots(out, &tree, t)?;
                w.check(out, "primCompiled")?;
            }
            for c in p.clauses.iter() {
                clause_roots(out, c, w)?;
            }
        }
    }
    Ok(())
}

fn no_cc(c: Option<crate::monad::state::CCId>, what: &'static str) -> Result<()> {
    if c.is_some() {
        Err(Error::Unsupported { what })
    } else {
        Ok(())
    }
}

/* -------------------------------------------------------------------------- */
/* Small codes                                                                */
/* -------------------------------------------------------------------------- */

fn abstract_code(a: IsAbstract) -> u8 {
    match a {
        IsAbstract::ConcreteDef => 0,
        IsAbstract::AbstractDef => 1,
    }
}

fn abstract_of(c: u8) -> Result<IsAbstract> {
    Ok(match c {
        0 => IsAbstract::ConcreteDef,
        1 => IsAbstract::AbstractDef,
        t => {
            return Err(Error::BadTag {
                what: "IsAbstract",
                tag: u32::from(t),
            })
        }
    })
}

fn polarity_code(p: Polarity) -> u8 {
    match p {
        Polarity::Covariant => 0,
        Polarity::Contravariant => 1,
        Polarity::Invariant => 2,
        Polarity::Nonvariant => 3,
    }
}

fn polarity_of(c: u8) -> Result<Polarity> {
    Ok(match c {
        0 => Polarity::Covariant,
        1 => Polarity::Contravariant,
        2 => Polarity::Invariant,
        3 => Polarity::Nonvariant,
        t => {
            return Err(Error::BadTag {
                what: "Polarity",
                tag: u32::from(t),
            })
        }
    })
}

pub(super) fn occurrence_code(o: Occurrence) -> u8 {
    match o {
        Occurrence::Mixed => 0,
        Occurrence::JustNeg => 1,
        Occurrence::JustPos => 2,
        Occurrence::StrictPos => 3,
        Occurrence::GuardPos => 4,
        Occurrence::Unused => 5,
    }
}

pub(super) fn occurrence_of(c: u8) -> Result<Occurrence> {
    Ok(match c {
        0 => Occurrence::Mixed,
        1 => Occurrence::JustNeg,
        2 => Occurrence::JustPos,
        3 => Occurrence::StrictPos,
        4 => Occurrence::GuardPos,
        5 => Occurrence::Unused,
        t => {
            return Err(Error::BadTag {
                what: "Occurrence",
                tag: u32::from(t),
            })
        }
    })
}

fn recursive_code(c: ClauseRecursive) -> u8 {
    match c {
        ClauseRecursive::YesRecursive => 0,
        ClauseRecursive::NotRecursive => 1,
        ClauseRecursive::MaybeRecursive => 2,
    }
}

fn recursive_of(c: u8) -> Result<ClauseRecursive> {
    Ok(match c {
        0 => ClauseRecursive::YesRecursive,
        1 => ClauseRecursive::NotRecursive,
        2 => ClauseRecursive::MaybeRecursive,
        t => {
            return Err(Error::BadTag {
                what: "ClauseRecursive",
                tag: u32::from(t),
            })
        }
    })
}

/* -------------------------------------------------------------------------- */
/* The encoder                                                                */
/* -------------------------------------------------------------------------- */

/// Everything the payload encoder needs: the laid-out graph plus mutable
/// access to the local tables it may still extend.
pub struct Enc<'a> {
    pub g: &'a mut Graph,
    /// The live arena, for the tables that are interned *by value* rather than
    /// by handle: a `PatternInfoId` means nothing outside the `Terms` that
    /// issued it, so the image stores the `PatternInfo` and the decoder
    /// re-interns it.  See [`super::trees`].
    pub t: &'a Terms,
    /// The compiled case trees this module's definitions refer to, in the
    /// order they were first seen, with the map from live `CCId` to image
    /// index.
    ///
    /// A `CCId` indexes `Signature`'s `cc` arena, which the image cannot name,
    /// so the trees travel in their own section and a definition refers to one
    /// by position.
    pub ccs: &'a mut CcTable,
    /// Where a `CCId` is resolved to a tree.
    pub cc: &'a dyn super::CcSource,
    /// The image's opaque-block table; see [`OpaqueEnc`].
    pub opq: &'a mut OpaqueEnc,
}

/// Live [`CCId`] to image index, with the trees in image order.
#[derive(Default)]
pub struct CcTable {
    index: rustc_hash::FxHashMap<u32, u32>,
    pub trees: Vec<std::rc::Rc<crate::compiled_clause::CompiledClauses>>,
}

impl CcTable {
    /// Record a tree, returning its image index.  Idempotent: two definitions
    /// sharing a `CCId` share the image entry.
    pub fn intern(
        &mut self,
        id: CCId,
        tree: std::rc::Rc<crate::compiled_clause::CompiledClauses>,
    ) -> u32 {
        if let Some(&i) = self.index.get(&id.0) {
            return i;
        }
        let i = self.trees.len() as u32;
        self.trees.push(tree);
        self.index.insert(id.0, i);
        i
    }
}

/// A `ConHeadId`, named so `super::trees` can hold one without importing the
/// arena's module path into its frame types.
pub type ConHeadRef = ConHeadId;

impl Enc<'_> {
    fn qname(&mut self, q: QNameId) -> u32 {
        self.g.qnames.intern(q)
    }
    fn sym(&mut self, s: Symbol) -> u32 {
        self.g.syms.intern(s)
    }
    fn con_head(&mut self, c: ConHeadId) -> u32 {
        self.g.con_heads.intern(c)
    }
    fn term(&mut self, t: crate::syntax_internal::TermId) -> Result<u32> {
        self.g.term_ix(t)
    }

    /* -- the same four, for `super::trees` -------------------------------- */

    pub(super) fn qname_ix(&mut self, q: QNameId) -> u32 {
        self.qname(q)
    }
    pub(super) fn sym_ix(&mut self, s: Symbol) -> u32 {
        self.sym(s)
    }
    pub(super) fn con_head_ix(&mut self, c: ConHeadId) -> u32 {
        self.con_head(c)
    }
    pub(super) fn lit_ix(&mut self, l: crate::syntax_internal::LitId) -> u32 {
        self.g.lits.intern(l)
    }
    pub(super) fn term_ix(&mut self, t: crate::syntax_internal::TermId) -> Result<u32> {
        self.term(t)
    }
    /// Intern a `PatternInfo` by *value* into the image's own table and write
    /// its index.
    pub(super) fn pattern_info_ix(
        &mut self,
        w: &mut Writer,
        i: crate::syntax_internal::PatternInfoId,
    ) -> Result<()> {
        let ix = self.g.pattern_infos.intern(i);
        w.uvar(u64::from(ix));
        Ok(())
    }

    fn dom(&mut self, d: DomId) -> Result<u32> {
        self.g.ix(Key::Dom(d.0))
    }
    pub(super) fn ty(&mut self, w: &mut Writer, t: Type) -> Result<()> {
        let (s, x) = self.g.type_ix(t)?;
        w.uvar(u64::from(s));
        w.uvar(u64::from(x));
        Ok(())
    }
    /// [`Enc::tele`], for the `SIG_SECTIONS` section.
    pub(super) fn tele_pub(&mut self, w: &mut Writer, t: &Tele) -> Result<()> {
        self.tele(w, t)
    }
    fn tele(&mut self, w: &mut Writer, t: &Tele) -> Result<()> {
        w.uvar(t.entries.len() as u64);
        for e in &t.entries {
            let s = self.sym(e.name);
            let d = self.dom(e.dom)?;
            w.uvar(u64::from(s));
            w.uvar(u64::from(d));
        }
        Ok(())
    }
    fn qname_list(&mut self, w: &mut Writer, qs: &[QNameId]) {
        w.uvar(qs.len() as u64);
        for q in qs {
            let i = self.qname(*q);
            w.uvar(u64::from(i));
        }
    }
    fn opt_qname(&mut self, w: &mut Writer, q: Option<QNameId>) {
        match q {
            None => w.bool(false),
            Some(q) => {
                w.bool(true);
                let i = self.qname(q);
                w.uvar(u64::from(i));
            }
        }
    }

    fn blocker(&mut self, w: &mut Writer, b: &Blocker) {
        match b {
            Blocker::UnblockOnAll(s) => {
                w.u8(0);
                w.uvar(s.len() as u64);
                for x in s.iter() {
                    self.blocker(w, x);
                }
            }
            Blocker::UnblockOnAny(s) => {
                w.u8(1);
                w.uvar(s.len() as u64);
                for x in s.iter() {
                    self.blocker(w, x);
                }
            }
            Blocker::UnblockOnMeta(m) => {
                w.u8(2);
                w.uvar(m.id);
                w.uvar(m.module.0);
            }
            Blocker::UnblockOnProblem(p) => {
                w.u8(3);
                w.uvar(p.0);
            }
            Blocker::UnblockOnDef(q) => {
                w.u8(4);
                let i = self.qname(*q);
                w.uvar(u64::from(i));
            }
        }
    }

    /// Write a reference to a compiled case tree, or its absence.
    ///
    /// The tree itself goes in `COMPILED_CLAUSES`; what the payload holds is
    /// its position there.  A `CCId` the source cannot produce a tree for is
    /// [`Error::Unsupported`] and not a `None`: a function whose case tree
    /// vanished reduces differently, and the next run would accept the wrong
    /// thing.
    fn cc_ref(
        &mut self,
        w: &mut Writer,
        id: Option<crate::monad::state::CCId>,
        what: &'static str,
    ) -> Result<()> {
        match id {
            None => w.bool(false),
            Some(id) => {
                w.bool(true);
                let tree = self.cc.require(id, what)?;
                let ix = self.ccs.intern(id, tree);
                w.uvar(u64::from(ix));
            }
        }
        Ok(())
    }

    /// `funInv` / `primInv`: `instance EmbPrj FunctionInverse'`
    /// (`Serialise/Instances/Internal.hs:573`), `NotInjective` as 0 and
    /// `Inverse m` as 1 followed by the map, each head (`instance EmbPrj
    /// TermHead`) with its clauses.
    ///
    /// Dropping it (as this port did) made an imported definition
    /// `NotInjective`, so `useInjectivity` postponed comparisons a run that
    /// checked the same import from source inverted: a module's verdict then
    /// depended on whether its imports came from interfaces
    /// (`Cubical.Data.Nat.Properties`: 0 cold, 86 warm).
    fn inverse(&mut self, w: &mut Writer, inv: &crate::injectivity::FunctionInverse) -> Result<()> {
        use crate::injectivity::{FunctionInverse, TermHead};
        match inv {
            FunctionInverse::NotInjective => w.u8(0),
            FunctionInverse::Inverse(m) => {
                w.u8(1);
                w.uvar(m.len() as u64);
                for (h, cs) in m.iter() {
                    match *h {
                        TermHead::SortHead => w.u8(0),
                        TermHead::PiHead => w.u8(1),
                        TermHead::ConsHead(q) => {
                            w.u8(2);
                            let q = self.qname(q);
                            w.uvar(u64::from(q));
                        }
                        TermHead::VarHead(i) => {
                            w.u8(3);
                            w.uvar(u64::from(i));
                        }
                        TermHead::UnknownHead => w.u8(4),
                    }
                    w.uvar(cs.len() as u64);
                    for c in cs {
                        self.clause(w, c)?;
                    }
                }
            }
        }
        Ok(())
    }

    fn clause(&mut self, w: &mut Writer, c: &Clause) -> Result<()> {
        super::trees::enc_naps(self, w, &c.named_pats)?;
        self.tele(w, &c.tel)?;
        match c.body {
            None => w.bool(false),
            Some(b) => {
                w.bool(true);
                let i = self.term(b)?;
                w.uvar(u64::from(i));
            }
        }
        match &c.ty {
            None => w.bool(false),
            Some(a) => {
                w.bool(true);
                tables::enc_arg_info(w, &a.info);
                self.ty(w, a.thing)?;
            }
        }
        w.bool(matches!(c.catchall, Catchall::YesCatchall(_)));
        w.u8(recursive_code(c.recursive));
        w.opt(c.unreachable, Writer::bool);
        match &c.ellipsis {
            ExpandedEllipsis::NoEllipsis => w.bool(false),
            ExpandedEllipsis::ExpandedEllipsis { with_args, .. } => {
                w.bool(true);
                w.ivar(i64::from(*with_args));
            }
        }
        match &c.where_module {
            None => w.bool(false),
            Some(m) => {
                w.bool(true);
                tables::enc_module_name(w, m)?;
            }
        }
        Ok(())
    }

    /// Encode one definition's payload.
    pub fn definition(&mut self, w: &mut Writer, d: &Definition) -> Result<()> {
        let name = self.qname(d.name);
        w.uvar(u64::from(name));
        self.ty(w, d.ty.get())?;
        // `defArgInfo`'s modality.  Written next to the type because it is
        // part of what a *use* of this definition is checked against: losing
        // it would turn an irrelevant or erased postulate back into a usable
        // one on the next run, which is the accepting direction and so the
        // dangerous one.  See `tables::dec_modality` for why there is no
        // default on the way back.
        tables::enc_modality(w, &d.modality);
        w.seq(d.polarity.iter(), |w, p| w.u8(polarity_code(*p)));
        w.seq(d.arg_occurrences.iter(), |w, o| {
            w.u8(occurrence_code(*o));
        });
        w.uvar(d.generalized_params.len() as u64);
        for g in d.generalized_params.iter() {
            match g {
                None => w.bool(false),
                Some(s) => {
                    w.bool(true);
                    let i = self.sym(*s);
                    w.uvar(u64::from(i));
                }
            }
        }
        w.uvar(d.display.len() as u64);
        for df in d.display.iter() {
            w.uvar(u64::from(df.free_vars));
            w.uvar(df.pats.len() as u64);
            for p in df.pats.iter() {
                let i = self.term(p.get())?;
                w.uvar(u64::from(i));
            }
            let r = self.term(df.rhs.get())?;
            w.uvar(u64::from(r));
        }
        w.uvar(u64::from(self.opq.mutual(d.mutual.0)));
        match &d.compiled_rep {
            None => w.bool(false),
            Some(c) => {
                w.bool(true);
                w.opt(c.ghc.as_deref(), Writer::str);
                w.opt(c.js.as_deref(), Writer::str);
            }
        }
        self.opt_qname(w, d.instance);
        w.u8(super::tables::overlap_mode_code(d.instance_overlap));
        // `Definition::instance_key`: the instance's discrimination-tree path.
        match &d.instance_key {
            None => w.bool(false),
            Some(path) => {
                w.bool(true);
                w.uvar(path.len() as u64);
                for k in path.iter() {
                    use crate::discrim_tree::Key;
                    match k {
                        Key::Rigid(q, a) => {
                            w.u8(0);
                            let i = self.qname(*q);
                            w.uvar(u64::from(i));
                            w.uvar(u64::from(*a));
                        }
                        Key::Local(i, a) => {
                            w.u8(1);
                            w.uvar(u64::from(*i));
                            w.uvar(u64::from(*a));
                        }
                        Key::Pi(h) => {
                            w.u8(2);
                            super::tables::enc_hiding(w, h);
                        }
                        Key::Const => w.u8(3),
                        Key::Sort => w.u8(4),
                        Key::Flex => w.u8(5),
                    }
                }
            }
        }
        w.bool(d.copy);
        // Sorted, so that two encodings of the same definition are byte-equal:
        // a `HashSet`'s iteration order is not stable across runs.
        let mut matchable: Vec<QNameId> = d.matchable.iter().copied().collect();
        // By `NameId`, which every run agrees on; a `QNameId` is this run's
        // interning order.
        matchable.sort_unstable_by_key(|q| self.t.qname(*q).name.id);
        self.qname_list(w, &matchable);
        w.bool(d.no_compilation);
        w.bool(d.injective);
        w.bool(d.copattern_lhs);
        self.blocker(w, &d.blocked);
        match d.language {
            Language::WithoutK => w.u8(0),
            Language::WithK => w.u8(1),
            Language::Cubical(b) => {
                w.u8(2);
                w.bool(b);
            }
        }
        self.defn(w, &d.the_def)
    }

    fn defn(&mut self, w: &mut Writer, d: &Defn) -> Result<()> {
        match d {
            Defn::Axiom { constr_transp } => {
                w.u8(0);
                w.bool(*constr_transp);
            }
            Defn::DataOrRecSig { n_pars } => {
                w.u8(1);
                w.uvar(u64::from(*n_pars));
            }
            Defn::GeneralizableVar { n_gen } => {
                w.u8(2);
                w.uvar(u64::from(*n_gen));
            }
            Defn::AbstractDefn(inner) => {
                w.u8(3);
                self.defn(w, inner)?;
            }
            Defn::Function(f) => {
                w.u8(4);
                self.cc_ref(w, f.compiled, "funCompiled")?;
                no_cc(f.split_tree, "funSplitTree")?;
                no_cc(f.treeless, "funTreeless")?;
                w.uvar(f.clauses.len() as u64);
                for c in f.clauses.iter() {
                    self.clause(w, c)?;
                }
                match &f.mutual {
                    None => w.bool(false),
                    Some(m) => {
                        w.bool(true);
                        self.qname_list(w, m);
                    }
                }
                w.opt(f.terminates, Writer::bool);
                w.u8(abstract_code(f.abstr));
                match &f.projection {
                    None => w.bool(false),
                    Some(p) => {
                        w.bool(true);
                        self.opt_qname(w, p.orig);
                        let ft = self.qname(p.from_type);
                        w.uvar(u64::from(ft));
                        w.uvar(u64::from(p.index));
                        self.opt_qname(w, p.like_orig);
                    }
                }
                w.u16(f.flags.0);
                match f.ext_lam {
                    None => w.bool(false),
                    Some((a, b)) => {
                        w.bool(true);
                        w.uvar(u64::from(a));
                        w.uvar(u64::from(b));
                    }
                }
                self.opt_qname(w, f.with);
                self.opt_qname(w, f.is_kan_op);
                self.opaque(w, f.opaque)?;
                self.inverse(w, &f.inv)?;
            }
            Defn::Datatype(dt) => {
                w.u8(5);
                w.uvar(u64::from(dt.n_pars));
                w.uvar(u64::from(dt.n_ixs));
                match &dt.clause {
                    None => w.bool(false),
                    Some(c) => {
                        w.bool(true);
                        self.clause(w, c)?;
                    }
                }
                self.qname_list(w, &dt.cons);
                self.ty(w, dt.sort.get())?;
                match &dt.mutual {
                    None => w.bool(false),
                    Some(m) => {
                        w.bool(true);
                        self.qname_list(w, m);
                    }
                }
                w.u8(abstract_code(dt.abstr));
                self.qname_list(w, &dt.path_cons);
                w.bool(dt.positivity_checked);
                self.opt_qname(w, dt.transp);
                self.opt_qname(w, dt.transp_ix);
                w.bool(dt.universe_check_off);
            }
            Defn::Record(r) => {
                w.u8(6);
                match &r.clause {
                    None => w.bool(false),
                    Some(c) => {
                        w.bool(true);
                        self.clause(w, c)?;
                    }
                }
                let ch = self.con_head(r.con_head);
                w.uvar(u64::from(ch));
                w.bool(r.named_con);
                w.uvar(r.fields.len() as u64);
                for f in r.fields.iter() {
                    tables::enc_arg_info(w, &f.info);
                    let q = self.qname(f.thing);
                    w.uvar(u64::from(q));
                }
                self.tele(w, &r.tel)?;
                match &r.mutual {
                    None => w.bool(false),
                    Some(m) => {
                        w.bool(true);
                        self.qname_list(w, m);
                    }
                }
                match r.eta_equality {
                    EtaEquality::Specified(b) => {
                        w.u8(0);
                        w.bool(b);
                    }
                    EtaEquality::Inferred(b) => {
                        w.u8(1);
                        w.bool(b);
                    }
                }
                w.bool(r.pattern_matching);
                w.opt(r.induction, |w, i| w.u8(tables::induction_code(i)));
                w.opt(r.terminates, Writer::bool);
                w.u8(abstract_code(r.abstr));
                w.bool(r.positivity_checked);
                self.opt_qname(w, r.comp);
                w.bool(r.universe_check_off);
                w.bool(r.termination_off);
            }
            Defn::Constructor(c) => {
                w.u8(7);
                w.uvar(u64::from(c.n_pars));
                w.uvar(u64::from(c.arity));
                let sc = self.con_head(c.src_con);
                w.uvar(u64::from(sc));
                let dn = self.qname(c.data_name);
                w.uvar(u64::from(dn));
                w.u8(abstract_code(c.abstr));
                w.u8(tables::induction_code(c.inductive));
                match c.comp {
                    None => w.bool(false),
                    Some(k) => {
                        w.bool(true);
                        self.opt_qname(w, k.transp);
                        self.opt_qname(w, k.hcomp);
                    }
                }
                match &c.proj {
                    None => w.bool(false),
                    Some(p) => {
                        w.bool(true);
                        self.qname_list(w, p);
                    }
                }
                w.seq(c.forced.iter(), |w, f| {
                    w.bool(matches!(f, IsForced::Forced));
                });
                match &c.erased {
                    None => w.bool(false),
                    Some(e) => {
                        w.bool(true);
                        w.seq(e.iter(), |w, b| w.bool(*b));
                    }
                }
                w.bool(c.erasure);
                w.bool(c.inline);
            }
            Defn::Primitive(p) => {
                w.u8(8);
                w.u8(abstract_code(p.abstr));
                let n = self.sym(p.name);
                w.uvar(u64::from(n));
                w.uvar(p.clauses.len() as u64);
                for c in p.clauses.iter() {
                    self.clause(w, c)?;
                }
                self.inverse(w, &p.inv)?;
                self.cc_ref(w, p.compiled, "primCompiled")?;
                self.opaque(w, p.opaque)?;
                // `PrimitiveData::covered` and `PrimitiveData::terminates`.
                // Neither is upstream, and neither is derivable from anything
                // else in the image: see their doc comments.
                w.bool(p.covered);
                w.bool(p.terminates);
            }
        }
        Ok(())
    }
}

/// The image's opaque-block table: every `OpaqueId` the image names, in the
/// order first named.  See [`crate::opacity::OpaqueTables`] for why a
/// run-local block index can never be written: `defOpaque`'s `OpaqueDef i` is
/// written as a position in this table, and the `OPAQUE` section maps each
/// position to its `OpaqueId` (upstream serialises the `OpaqueId` itself,
/// `instance EmbPrj OpaqueId`, `Serialise/Instances/Common.hs:313`).
#[derive(Default)]
pub struct OpaqueEnc {
    /// Run-local block index to `OpaqueId` (`OpaqueTables::ids`).
    pub run_ids: Vec<agda_syntax::common::OpaqueId>,
    /// The image table.
    pub local: Vec<agda_syntax::common::OpaqueId>,
    index: rustc_hash::FxHashMap<u32, u32>,
    /// Run-local mutual block to image number; see [`OpaqueEnc::mutual`].
    mutual: rustc_hash::FxHashMap<u32, u32>,
}

impl OpaqueEnc {
    pub fn new(run_ids: Vec<agda_syntax::common::OpaqueId>) -> OpaqueEnc {
        OpaqueEnc {
            run_ids,
            ..OpaqueEnc::default()
        }
    }

    /// The image position of run-local block `i`.
    pub fn local(&mut self, i: u32) -> Result<u32> {
        if let Some(&k) = self.index.get(&i) {
            return Ok(k);
        }
        let id = *self.run_ids.get(i as usize).ok_or(Error::Unsupported {
            what: "an opaque definition whose block has no OpaqueId in this run",
        })?;
        let k = self.local.len() as u32;
        self.local.push(id);
        self.index.insert(i, k);
        Ok(k)
    }

    /// The image number of the run's mutual block `i`: blocks are numbered in
    /// the order the image's definitions first name them.
    ///
    /// A `MutualId` is a position in the writing run's `stMutualBlocks`
    /// (upstream does not serialise it), so written as it is the same module
    /// came out as a different image behind every different cone.  All a
    /// reader uses is which definitions share a block
    /// (`Decoded::install_imported` gives the module one fresh block anyway).
    pub fn mutual(&mut self, i: u32) -> u32 {
        let next = self.mutual.len() as u32;
        *self.mutual.entry(i).or_insert(next)
    }
}

impl Enc<'_> {
    fn opaque(&mut self, w: &mut Writer, o: IsOpaque) -> Result<()> {
        match o {
            IsOpaque::TransparentDef => w.u8(0),
            IsOpaque::OpaqueDef(i) => {
                w.u8(1);
                let k = self.opq.local(i)?;
                w.uvar(u64::from(k));
            }
        }
        Ok(())
    }

    /// The `OPAQUE` section: `iOpaqueBlocks` and `iOpaqueNames`, filtered as
    /// `buildInterface` filters them (`Interaction/Imports.hs:1669-1676`):
    ///
    /// ```haskell
    /// !opaqueBlocks = Map.filterWithKey (\(OpaqueId _ mod) _ -> mod == mh) opaqueBlocks'
    /// isLocal qnm = case nameId qnm of NameId _ mh' -> mh' == mh
    /// !opaqueIds = Map.filterWithKey (\qnm (OpaqueId _ mod) -> isLocal qnm || mod == mh) opaqueIds'
    /// ```
    ///
    /// A block is written with its *saturated* unfolding set only, as
    /// `instance EmbPrj OpaqueBlock` does (`Serialise/Instances/Internal.hs:549`):
    /// "Deserialised blocks are always closed".  `own` is `mh`: the hashes of
    /// the modules the image's definitions were minted in.
    ///
    /// Layout: the image table (`seq (u64 counter, u64 module hash)`, written
    /// last because the names may still extend it), preceded by the blocks
    /// (`seq (position, seq qname)`) and the names (`seq (qname, position)`).
    /// Called after every definition payload, so the table already holds
    /// every block a definition names.
    pub fn opaque_section(
        &mut self,
        tables: &crate::opacity::OpaqueTables,
        own: &rustc_hash::FxHashSet<agda_syntax::top_level_module_name::boot::ModuleNameHash>,
    ) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        // Blocks, in run order (deterministic).
        let mut blocks: Vec<(u32, Vec<u32>)> = Vec::new();
        for (i, id) in tables.ids.iter().enumerate() {
            if !own.contains(&id.1) {
                continue;
            }
            let k = self.opq.local(i as u32)?;
            let mut qs: Vec<QNameId> = tables.unfolding[i].iter().copied().collect();
            qs.sort_unstable_by_key(|q| self.t.qname(*q).name.id);
            let qs = qs.into_iter().map(|q| self.qname(q)).collect();
            blocks.push((k, qs));
        }
        // Names, sorted for a stable image.
        let mut names: Vec<(QNameId, u32)> = tables
            .names
            .iter()
            .filter(|(q, i)| {
                own.contains(&self.t.qname(**q).name.id.1)
                    || tables.ids.get(**i as usize).is_some_and(|id| own.contains(&id.1))
            })
            .map(|(q, i)| (*q, *i))
            .collect();
        names.sort_unstable_by_key(|(q, i)| (self.t.qname(*q).name.id, *i));
        let mut name_rows: Vec<(u32, u32)> = Vec::with_capacity(names.len());
        for (q, i) in names {
            let k = self.opq.local(i)?;
            name_rows.push((self.qname(q), k));
        }
        w.uvar(blocks.len() as u64);
        for (k, qs) in &blocks {
            w.uvar(u64::from(*k));
            w.uvar(qs.len() as u64);
            for q in qs {
                w.uvar(u64::from(*q));
            }
        }
        w.uvar(name_rows.len() as u64);
        for (q, k) in &name_rows {
            w.uvar(u64::from(*q));
            w.uvar(u64::from(*k));
        }
        w.uvar(self.opq.local.len() as u64);
        for id in &self.opq.local {
            w.u64(id.0);
            w.u64((id.1).0);
        }
        Ok(w.into_vec())
    }
}

fn dec_opaque(r: &mut Reader<'_>) -> Result<IsOpaque> {
    Ok(match r.u8()? {
        0 => IsOpaque::TransparentDef,
        1 => IsOpaque::OpaqueDef(r.uvar32()?),
        t => {
            return Err(Error::BadTag {
                what: "IsOpaque",
                tag: u32::from(t),
            })
        }
    })
}

/* -------------------------------------------------------------------------- */
/* The decoder                                                                */
/* -------------------------------------------------------------------------- */

/// What the payload decoder needs: the relocated image, i.e. the mapping from
/// image indices back to live arena handles.
pub struct Dec<'a> {
    /// Image node index to live handle; a node is a term, a sort or a level.
    pub nodes: &'a [Live],
    /// Index 0 is the reserved sentinel and is `None`; see
    /// [`super::Live::Null`].
    pub doms: &'a [Option<DomId>],
    pub qnames: &'a [QNameId],
    pub con_heads: &'a [ConHeadId],
    pub syms: &'a [Symbol],
    pub lits: &'a [crate::syntax_internal::LitId],
    /// Re-interned through `Terms::intern_pattern_info`, which is what makes
    /// decoding into the arena the image came from give back the *same*
    /// `PatternInfoId`s.
    pub pattern_infos: &'a [crate::syntax_internal::PatternInfoId],
    /// How many trees the `COMPILED_CLAUSES` section holds, so that an index
    /// into it can be bounds-checked before it is handed out as a `CCId`.
    pub n_ccs: usize,
}

/// A relocated image node.
#[derive(Clone, Copy, Debug)]
pub enum Live {
    /// Image index 0: the reserved sentinel.  It is never relocated, and
    /// dereferencing it is [`Error::NullHandle`] rather than a fabricated
    /// term.
    Null,
    Term(crate::syntax_internal::TermId),
    Sort(crate::syntax_internal::SortId),
    Level(crate::syntax_internal::LevelId),
}

impl Live {
    pub fn term(self) -> Result<crate::syntax_internal::TermId> {
        match self {
            Live::Term(t) => Ok(t),
            Live::Null => Err(Error::NullHandle),
            _ => Err(Error::WrongNodeKind { want: "Term" }),
        }
    }
    pub fn sort(self) -> Result<crate::syntax_internal::SortId> {
        match self {
            Live::Sort(s) => Ok(s),
            Live::Null => Err(Error::NullHandle),
            _ => Err(Error::WrongNodeKind { want: "Sort" }),
        }
    }
    pub fn level(self) -> Result<crate::syntax_internal::LevelId> {
        match self {
            Live::Level(l) => Ok(l),
            Live::Null => Err(Error::NullHandle),
            _ => Err(Error::WrongNodeKind { want: "Level" }),
        }
    }
}

impl Dec<'_> {
    fn node(&self, i: u32) -> Result<Live> {
        self.nodes
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "node", i })
    }
    fn term(&self, r: &mut Reader<'_>) -> Result<crate::syntax_internal::TermId> {
        let i = r.uvar32()?;
        self.node(i)?.term()
    }
    fn ty(&self, r: &mut Reader<'_>) -> Result<Type> {
        let s = r.uvar32()?;
        let x = r.uvar32()?;
        Ok(Type {
            sort: self.node(s)?.sort()?,
            term: self.node(x)?.term()?,
        })
    }
    fn dom(&self, i: u32) -> Result<DomId> {
        self.doms
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "dom", i })?
            .ok_or(Error::NullHandle)
    }
    fn qname(&self, i: u32) -> Result<QNameId> {
        self.qnames
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "qname", i })
    }
    fn con_head(&self, i: u32) -> Result<ConHeadId> {
        self.con_heads
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "conhead", i })
    }
    fn sym(&self, i: u32) -> Result<Symbol> {
        self.syms
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "symbol", i })
    }

    /* -- the same, for `super::trees` ------------------------------------- */

    pub(super) fn sym_at(&self, i: u32) -> Result<Symbol> {
        self.sym(i)
    }
    pub(super) fn qname_at(&self, i: u32) -> Result<QNameId> {
        self.qname(i)
    }
    pub(super) fn con_head_at(&self, i: u32) -> Result<ConHeadId> {
        self.con_head(i)
    }
    pub(super) fn lit(&self, i: u32) -> Result<crate::syntax_internal::LitId> {
        self.lits
            .get(i as usize)
            .copied()
            .ok_or(Error::BadIndex { what: "literal", i })
    }
    pub(super) fn pattern_info(
        &self,
        i: u32,
    ) -> Result<crate::syntax_internal::PatternInfoId> {
        self.pattern_infos.get(i as usize).copied().ok_or(Error::BadIndex {
            what: "PatternInfo",
            i,
        })
    }
    pub(super) fn term_at(&self, i: u32) -> Result<crate::syntax_internal::TermId> {
        self.node(i)?.term()
    }
    pub(super) fn ty_at(&self, r: &mut Reader<'_>) -> Result<Type> {
        self.ty(r)
    }

    /// [`Dec::tele`], for the `SIG_SECTIONS` section.
    pub(super) fn tele_pub(&self, r: &mut Reader<'_>) -> Result<Telescope> {
        self.tele(r)
    }
    fn tele(&self, r: &mut Reader<'_>) -> Result<Telescope> {
        let n = r.seq_len()?;
        let mut entries = Vec::new();
        entries.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let name = self.sym(r.uvar32()?)?;
            let dom = self.dom(r.uvar32()?)?;
            entries.push(TeleEntry { name, dom });
        }
        Ok(Tele { entries })
    }

    fn qname_list(&self, r: &mut Reader<'_>) -> Result<Box<[QNameId]>> {
        let n = r.seq_len()?;
        let mut v = Vec::new();
        v.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            v.push(self.qname(r.uvar32()?)?);
        }
        Ok(v.into_boxed_slice())
    }

    fn opt_qname(&self, r: &mut Reader<'_>) -> Result<Option<QNameId>> {
        if r.bool()? {
            Ok(Some(self.qname(r.uvar32()?)?))
        } else {
            Ok(None)
        }
    }

    fn blocker(&self, r: &mut Reader<'_>) -> Result<Blocker> {
        Ok(match r.u8()? {
            0 => {
                let n = r.seq_len()?;
                let mut v = Vec::new();
                for _ in 0..n {
                    v.push(self.blocker(r)?);
                }
                Blocker::all(v)
            }
            1 => {
                let n = r.seq_len()?;
                let mut v = Vec::new();
                for _ in 0..n {
                    v.push(self.blocker(r)?);
                }
                Blocker::any(v)
            }
            2 => Blocker::UnblockOnMeta(MetaId {
                id: r.uvar()?,
                module: agda_syntax::top_level_module_name::boot::ModuleNameHash(r.uvar()?),
            }),
            3 => Blocker::UnblockOnProblem(ProblemId(r.uvar()?)),
            4 => Blocker::UnblockOnDef(self.qname(r.uvar32()?)?),
            t => {
                return Err(Error::BadTag {
                    what: "Blocker",
                    tag: u32::from(t),
                })
            }
        })
    }

    /// Read a `CCId` reference: an index into the image's `COMPILED_CLAUSES`
    /// section, or `None`.
    ///
    /// **The `CCId` this returns is image-local.**  It is a position in
    /// [`super::Decoded::compiled_clauses`], not a slot in any `Signature`'s
    /// `cc` arena, and `Decoded::install_into` is what turns it into a live
    /// one.  The type cannot say so, which is why this says so.
    fn cc_ref(&self, r: &mut Reader<'_>) -> Result<Option<crate::monad::state::CCId>> {
        if !r.bool()? {
            return Ok(None);
        }
        let i = r.uvar32()?;
        if i as usize >= self.n_ccs {
            return Err(Error::BadIndex {
                what: "compiled clauses",
                i,
            });
        }
        Ok(Some(crate::monad::state::CCId(i)))
    }

    /// See `Enc::inverse`.
    fn inverse(&self, r: &mut Reader<'_>) -> Result<crate::injectivity::FunctionInverse> {
        use crate::injectivity::{FunctionInverse, TermHead};
        match r.u8()? {
            0 => Ok(FunctionInverse::NotInjective),
            1 => {
                let n = r.seq_len()?;
                let mut m = Vec::with_capacity(n);
                for _ in 0..n {
                    let h = match r.u8()? {
                        0 => TermHead::SortHead,
                        1 => TermHead::PiHead,
                        2 => TermHead::ConsHead(self.qname(r.uvar32()?)?),
                        3 => TermHead::VarHead(r.uvar32()?),
                        4 => TermHead::UnknownHead,
                        t => {
                            return Err(Error::BadTag {
                                what: "TermHead",
                                tag: u32::from(t),
                            })
                        }
                    };
                    let k = r.seq_len()?;
                    let mut cs = Vec::with_capacity(k);
                    for _ in 0..k {
                        cs.push(self.clause(r)?);
                    }
                    m.push((h, cs));
                }
                Ok(FunctionInverse::Inverse(std::rc::Rc::new(m)))
            }
            t => Err(Error::BadTag {
                what: "FunctionInverse",
                tag: u32::from(t),
            }),
        }
    }

    fn clause(&self, r: &mut Reader<'_>) -> Result<Clause> {
        let named_pats = super::trees::dec_naps(self, r)?;
        let tel = self.tele(r)?;
        let body = if r.bool()? { Some(self.term(r)?) } else { None };
        let ty = if r.bool()? {
            let info = tables::dec_arg_info(r)?;
            let thing = self.ty(r)?;
            Some(Arg { info, thing })
        } else {
            None
        };
        let catchall = if r.bool()? {
            Catchall::YesCatchall(Range::None)
        } else {
            Catchall::NoCatchall
        };
        let recursive = recursive_of(r.u8()?)?;
        let unreachable = r.opt(Reader::bool)?;
        let ellipsis = if r.bool()? {
            ExpandedEllipsis::ExpandedEllipsis {
                range: Range::None,
                with_args: i32::try_from(r.ivar()?).map_err(|_| Error::TooLarge)?,
            }
        } else {
            ExpandedEllipsis::NoEllipsis
        };
        let where_module = if r.bool()? {
            Some(tables::dec_module_name(r)?)
        } else {
            None
        };
        Ok(Clause {
            lhs_range: Range::None,
            full_range: Range::None,
            tel,
            named_pats,
            body,
            ty,
            catchall,
            recursive,
            unreachable,
            ellipsis,
            where_module,
        })
    }

    /// Decode one definition's payload.
    ///
    /// `persist` wraps a handle as [`Persistent`]; the caller supplies it
    /// because only the decoder knows the handles came out of the persistent
    /// tier, and `Persistent` is deliberately not constructible otherwise.
    pub fn definition(&self, r: &mut Reader<'_>, t: &mut Terms) -> Result<Definition> {
        let name = self.qname(r.uvar32()?)?;
        let ty = t.promote_ty(self.ty(r)?);
        let modality = tables::dec_modality(r)?;
        let polarity = r.seq(|r| polarity_of(r.u8()?))?.into_boxed_slice();
        let arg_occurrences = r.seq(|r| occurrence_of(r.u8()?))?;
        let n = r.seq_len()?;
        let mut generalized_params = Vec::new();
        generalized_params
            .try_reserve(n)
            .map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            generalized_params.push(if r.bool()? {
                Some(self.sym(r.uvar32()?)?)
            } else {
                None
            });
        }
        let n = r.seq_len()?;
        let mut display = Vec::new();
        display.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
        for _ in 0..n {
            let free_vars = r.uvar32()?;
            let np = r.seq_len()?;
            let mut pats = Vec::new();
            for _ in 0..np {
                pats.push(t.promote(self.term(r)?));
            }
            let rhs = t.promote(self.term(r)?);
            display.push(DisplayForm {
                free_vars,
                pats: pats.into_boxed_slice(),
                rhs,
            });
        }
        let mutual = MutualId(r.uvar32()?);
        let compiled_rep = if r.bool()? {
            let ghc = r.opt(|r| Ok(r.str()?.into()))?;
            let js = r.opt(|r| Ok(r.str()?.into()))?;
            Some(Box::new(CompiledRepresentation { ghc, js }))
        } else {
            None
        };
        let instance = self.opt_qname(r)?;
        let instance_overlap = super::tables::overlap_mode_of(r.u8()?)?;
        let instance_key = if r.bool()? {
            use crate::discrim_tree::Key;
            let n = r.seq_len()?;
            let mut path = Vec::new();
            path.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
            for _ in 0..n {
                path.push(match r.u8()? {
                    0 => {
                        let q = self.qname(r.uvar32()?)?;
                        Key::Rigid(q, r.uvar32()?)
                    }
                    1 => {
                        let i = r.uvar32()?;
                        Key::Local(i, r.uvar32()?)
                    }
                    2 => Key::Pi(super::tables::dec_hiding(r)?),
                    3 => Key::Const,
                    4 => Key::Sort,
                    5 => Key::Flex,
                    tg => {
                        return Err(Error::BadTag {
                            what: "discrim_tree::Key",
                            tag: u32::from(tg),
                        })
                    }
                });
            }
            Some(path.into())
        } else {
            None
        };
        let copy = r.bool()?;
        let matchable = self.qname_list(r)?.iter().copied().collect();
        let no_compilation = r.bool()?;
        let injective = r.bool()?;
        let copattern_lhs = r.bool()?;
        let blocked = self.blocker(r)?;
        let language = match r.u8()? {
            0 => Language::WithoutK,
            1 => Language::WithK,
            2 => Language::Cubical(r.bool()?),
            tg => {
                return Err(Error::BadTag {
                    what: "Language",
                    tag: u32::from(tg),
                })
            }
        };
        let the_def = self.defn(r, t)?;
        Ok(Definition {
            name,
            ty,
            modality,
            polarity,
            arg_occurrences,
            generalized_params: generalized_params.into_boxed_slice(),
            display: display.into_boxed_slice(),
            mutual,
            compiled_rep,
            instance,
            instance_overlap,
            instance_key,
            copy,
            matchable,
            no_compilation,
            injective,
            copattern_lhs,
            blocked,
            language,
            the_def,
        })
    }

    fn defn(&self, r: &mut Reader<'_>, t: &mut Terms) -> Result<Defn> {
        Ok(match r.u8()? {
            0 => Defn::Axiom {
                constr_transp: r.bool()?,
            },
            1 => Defn::DataOrRecSig {
                n_pars: r.uvar32()?,
            },
            2 => Defn::GeneralizableVar {
                n_gen: r.uvar32()?,
            },
            3 => Defn::AbstractDefn(Box::new(self.defn(r, t)?)),
            4 => {
                let compiled = self.cc_ref(r)?;
                let n = r.seq_len()?;
                let mut clauses = Vec::new();
                for _ in 0..n {
                    clauses.push(self.clause(r)?);
                }
                let mutual = if r.bool()? {
                    Some(self.qname_list(r)?)
                } else {
                    None
                };
                let terminates = r.opt(Reader::bool)?;
                let abstr = abstract_of(r.u8()?)?;
                let projection = if r.bool()? {
                    let orig = self.opt_qname(r)?;
                    let from_type = self.qname(r.uvar32()?)?;
                    let index = r.uvar32()?;
                    let like_orig = self.opt_qname(r)?;
                    Some(Box::new(Projection {
                        orig,
                        from_type,
                        index,
                        like_orig,
                    }))
                } else {
                    None
                };
                let flags = FunctionFlags(r.u16()?);
                let ext_lam = if r.bool()? {
                    Some((r.uvar32()?, r.uvar32()?))
                } else {
                    None
                };
                let with = self.opt_qname(r)?;
                let is_kan_op = self.opt_qname(r)?;
                let opaque = dec_opaque(r)?;
                let inv = self.inverse(r)?;
                Defn::Function(Box::new(FunctionData {
                    clauses: clauses.into_boxed_slice(),
                    compiled,
                    split_tree: None,
                    treeless: None,
                    mutual,
                    terminates,
                    abstr,
                    projection,
                    flags,
                    ext_lam,
                    with,
                    is_kan_op,
                    inv,
                    opaque,
                }))
            }
            5 => {
                let n_pars = r.uvar32()?;
                let n_ixs = r.uvar32()?;
                let clause = if r.bool()? {
                    Some(self.clause(r)?)
                } else {
                    None
                };
                let cons = self.qname_list(r)?;
                let sort = t.promote_ty(self.ty(r)?);
                let mutual = if r.bool()? {
                    Some(self.qname_list(r)?)
                } else {
                    None
                };
                let abstr = abstract_of(r.u8()?)?;
                let path_cons = self.qname_list(r)?;
                let positivity_checked = r.bool()?;
                let transp = self.opt_qname(r)?;
                let transp_ix = self.opt_qname(r)?;
                let universe_check_off = r.bool()?;
                Defn::Datatype(Box::new(DatatypeData {
                    universe_check_off,
                    n_pars,
                    n_ixs,
                    clause,
                    cons,
                    sort,
                    mutual,
                    abstr,
                    path_cons,
                    positivity_checked,
                    transp,
                    transp_ix,
                }))
            }
            6 => {
                let clause = if r.bool()? {
                    Some(self.clause(r)?)
                } else {
                    None
                };
                let con_head = self.con_head(r.uvar32()?)?;
                let named_con = r.bool()?;
                let n = r.seq_len()?;
                let mut fields = Vec::new();
                for _ in 0..n {
                    let info = tables::dec_arg_info(r)?;
                    let thing = self.qname(r.uvar32()?)?;
                    fields.push(Arg { info, thing });
                }
                let tel = self.tele(r)?;
                let mutual = if r.bool()? {
                    Some(self.qname_list(r)?)
                } else {
                    None
                };
                let eta_equality = match r.u8()? {
                    0 => EtaEquality::Specified(r.bool()?),
                    1 => EtaEquality::Inferred(r.bool()?),
                    tg => {
                        return Err(Error::BadTag {
                            what: "EtaEquality",
                            tag: u32::from(tg),
                        })
                    }
                };
                let pattern_matching = r.bool()?;
                let induction = r.opt(|r| tables::induction_of(r.u8()?))?;
                let terminates = r.opt(Reader::bool)?;
                let abstr = abstract_of(r.u8()?)?;
                let positivity_checked = r.bool()?;
                let comp = self.opt_qname(r)?;
                let universe_check_off = r.bool()?;
                let termination_off = r.bool()?;
                Defn::Record(Box::new(RecordData {
                    universe_check_off,
                    termination_off,
                    clause,
                    con_head,
                    named_con,
                    fields: fields.into_boxed_slice(),
                    tel,
                    mutual,
                    eta_equality,
                    pattern_matching,
                    induction,
                    terminates,
                    abstr,
                    positivity_checked,
                    comp,
                }))
            }
            7 => {
                let n_pars = r.uvar32()?;
                let arity = r.uvar32()?;
                let src_con = self.con_head(r.uvar32()?)?;
                let data_name = self.qname(r.uvar32()?)?;
                let abstr = abstract_of(r.u8()?)?;
                let inductive = tables::induction_of(r.u8()?)?;
                let comp = if r.bool()? {
                    Some(crate::monad::state::CompKit {
                        transp: self.opt_qname(r)?,
                        hcomp: self.opt_qname(r)?,
                    })
                } else {
                    None
                };
                let proj = if r.bool()? {
                    Some(self.qname_list(r)?)
                } else {
                    None
                };
                let forced = r
                    .seq(|r| {
                        Ok(if r.bool()? {
                            IsForced::Forced
                        } else {
                            IsForced::NotForced
                        })
                    })?
                    .into_boxed_slice();
                let erased = if r.bool()? {
                    Some(r.seq(Reader::bool)?.into_boxed_slice())
                } else {
                    None
                };
                let erasure = r.bool()?;
                let inline = r.bool()?;
                Defn::Constructor(Box::new(ConstructorData {
                    inline,
                    n_pars,
                    arity,
                    src_con,
                    data_name,
                    abstr,
                    inductive,
                    comp,
                    proj,
                    forced,
                    erased,
                    erasure,
                }))
            }
            8 => {
                let abstr = abstract_of(r.u8()?)?;
                let name = self.sym(r.uvar32()?)?;
                let n = r.seq_len()?;
                let mut clauses = Vec::new();
                for _ in 0..n {
                    clauses.push(self.clause(r)?);
                }
                let inv = self.inverse(r)?;
                let compiled = self.cc_ref(r)?;
                let opaque = dec_opaque(r)?;
                let covered = r.bool()?;
                let terminates = r.bool()?;
                Defn::Primitive(Box::new(PrimitiveData {
                    abstr,
                    name,
                    clauses: clauses.into_boxed_slice(),
                    inv,
                    compiled,
                    opaque,
                    covered,
                    terminates,
                }))
            }
            t => {
                return Err(Error::BadTag {
                    what: "Defn",
                    tag: u32::from(t),
                })
            }
        })
    }
}

/// Re-exported so the tests can name it without importing the monad module.
pub type DefIdAlias = DefId;
/// Re-exported for the same reason.
pub type PersistentTerm = Persistent<crate::syntax_internal::TermId>;

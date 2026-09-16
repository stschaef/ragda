//! The `BUILTINS` section: `iBuiltin`, i.e. `stLocalBuiltins`.
//!
//! Upstream's `Interface` carries `iBuiltin :: BuiltinThings`, and
//! `Interaction/Imports.hs` merges it into the importer's *imported* half with
//! `Map.unionWith unionBuiltin`.  This module is that field's byte format.
//!
//! # Why this section is not optional
//!
//! A `{-# BUILTIN #-}` pragma is the only thing that makes four landed passes
//! do anything at all — see [`crate::monad::builtin`]'s table.  `BUILTIN ZERO`
//! and `BUILTIN SUC` are what let `reduce` match a `Lit 3` against a `suc`
//! branch; `BUILTIN LEVEL` is what makes `levelType'` the real
//! `Agda.Primitive.Level`; the interval lattice is six bindings.  None of
//! those names can be recovered by scanning a signature: `i0` and `i1` are
//! *constructors*, so no amount of inspecting `Defn::Primitive` finds them.
//!
//! So a module warm-loaded without this section is not a slower version of the
//! same module, it is a **different** one: an `Agda.Builtin.Nat` whose `suc` is
//! not registered does not reduce.  That is the argument the `INSTANCES` note
//! in [`super::Decoded::install_into`] makes for rebuilding rather than
//! storing, run the other way.  `_sigInstances` is a *derived index* over a
//! fact that already travels in `DEFINITION_BLOB` (`defInstance`), so a second
//! copy on disk could disagree with the definitions beside it.  A builtin
//! binding is **not** derived from anything else in the image — the pragma is
//! the only witness — so there is nothing for it to disagree with, and leaving
//! it out does not produce a conservative answer, it produces a wrong one.
//!
//! # What is written
//!
//! Only the **local** half.  [`BuiltinThings`] splits `stLocalBuiltins` from
//! `stImportedBuiltins` precisely because upstream serialises the first and
//! merges it into the second; writing the imported half too would make a
//! module's interface grow with its whole cone and would double-count every
//! rewrite relation on the way back in.
//!
//! # The key is a string, not a discriminant
//!
//! A [`SomeBuiltin`] is a value of two `enum`s whose *declaration order* is
//! transcribed from Haskell tables that change between Agda releases, and this
//! port is going to grow a Mikan variant of both (see
//! [`agda_syntax::builtin`]'s Mikan note: three renames, one addition, and
//! twenty-odd deletions).  Writing the discriminant would make two builds whose
//! tables differ by one inserted variant read each other's files with every
//! later builtin shifted by one — silently, because a shifted discriminant is
//! still a valid one.
//!
//! The pragma spelling is the thing that is actually stable: it is what the
//! user wrote, `agda_syntax::builtin` calls it "load-bearing and transcribed
//! verbatim", and an unrecognised one is a refusal rather than a shift.
//!
//! There is **no tag distinguishing a [`BuiltinId`] key from a
//! [`PrimitiveId`] one**, because [`agda_syntax::builtin::some_builtin_by_id`]
//! does not need one: the two spelling sets are disjoint (a builtin is
//! `SHOUTING`, a primitive is `primCamelCase`) and
//! `builtin.rs`'s own tests pin both halves — that `by_id` inverts
//! `get_builtin_id` for every variant, and that no builtin's string parses as a
//! primitive or the reverse.  A tag would be a second source of truth for a
//! fact already decided by the string, and two sources of truth that have to
//! agree are two sources of truth that eventually will not.

use super::bytes::{Reader, Writer};
use super::graph::{Graph, Ref};
use super::{Error, Result};
use crate::monad::builtin::{Builtin, BuiltinThings, PrimFun};
use crate::syntax_internal::{Persistent, QNameId, TermId};
use agda_syntax::builtin::{some_builtin_by_id, IsBuiltin, SomeBuiltin};

/// Tag for the [`Builtin`] half of an entry.
const VAL_TERM: u8 = 0;
const VAL_PRIM: u8 = 1;
const VAL_REWRITE: u8 = 2;

/// The bindings to write, in a deterministic order.
///
/// Sorted by pragma spelling rather than left in hash order: an `FxHashMap`'s
/// iteration order would make two runs over the same module produce different
/// bytes, which defeats content hashing and makes the round-trip tests
/// order-dependent — the same reason [`Graph::build`] sorts its shared roots.
/// The spelling is a total order on the keys because it is injective, which is
/// the same `builtin.rs` test the decoder relies on.
#[must_use]
pub fn ordered(things: &BuiltinThings) -> Vec<(SomeBuiltin, Builtin)> {
    let mut v: Vec<(SomeBuiltin, Builtin)> = things
        .local_bindings()
        .map(|(k, b)| (k, b.clone()))
        .collect();
    v.sort_by(|(a, _), (b, _)| a.get_builtin_id().cmp(b.get_builtin_id()));
    v
}

/// Every term a binding holds, as encoder roots.
///
/// A `Builtin::Builtin` is a [`Persistent<TermId>`], so the node it names has
/// to be *in* the image before the section can refer to it by index.  These are
/// visited with owner [`super::graph::SHARED`]: a builtin term belongs to no
/// one definition, and the shared region is the only part of the layout every
/// definition may reference (see [`super::graph`]'s layout invariant).
#[must_use]
pub fn roots(bs: &[(SomeBuiltin, Builtin)]) -> Vec<Ref> {
    bs.iter()
        .filter_map(|(_, b)| match b {
            Builtin::Builtin(t) => Some(Ref::Term(t.get())),
            Builtin::Prim(_) | Builtin::BuiltinRewriteRelations(_) => None,
        })
        .collect()
}

/// Encode the section body.
///
/// Extends `g.qnames`, so this must run **before** `ARENA_QNAMES` is written: a
/// `PrimFun`'s name and a rewrite relation are `QNameId`s that need not appear
/// anywhere else in the image.
pub fn encode(g: &mut Graph, bs: &[(SomeBuiltin, Builtin)]) -> Result<Vec<u8>> {
    let mut w = Writer::new();
    w.uvar(bs.len() as u64);
    for (k, v) in bs {
        w.str(k.get_builtin_id());
        match v {
            Builtin::Builtin(t) => {
                w.u8(VAL_TERM);
                w.uvar(u64::from(g.term_ix(t.get())?));
            }
            Builtin::Prim(pf) => {
                w.u8(VAL_PRIM);
                w.uvar(u64::from(g.qnames.intern(pf.name)));
                w.uvar(u64::from(pf.arity));
                w.seq(pf.arg_occurrences.iter(), |w, o| {
                    w.u8(super::defs::occurrence_code(*o));
                });
            }
            Builtin::BuiltinRewriteRelations(qs) => {
                w.u8(VAL_REWRITE);
                w.uvar(qs.len() as u64);
                for q in qs {
                    w.uvar(u64::from(g.qnames.intern(*q)));
                }
            }
        }
    }
    Ok(w.into_vec())
}

/// Decode the section body.
///
/// `node` resolves an image node index to a live handle and `qname` an image
/// qname index; both refuse an out-of-range index rather than fabricating one,
/// so a corrupt section is [`Error::BadIndex`] and not a wrong term.
pub fn decode(
    body: &[u8],
    node: impl Fn(u32) -> Result<TermId>,
    qname: impl Fn(u32) -> Result<QNameId>,
) -> Result<Vec<(SomeBuiltin, Builtin)>> {
    let mut r = Reader::new(body, "BUILTINS");
    let n = r.seq_len()?;
    let mut out: Vec<(SomeBuiltin, Builtin)> = Vec::new();
    out.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let name = r.str()?;
        let key = some_builtin_by_id(name).ok_or(Error::Unsupported {
            what: "a BUILTIN or primitive name this build does not know",
        })?;
        let vt = r.u8()?;
        let val = match vt {
            VAL_TERM => {
                let t = node(r.uvar32()?)?;
                // `assume`, not a fabricated wrapper: the relocator allocates
                // every node at `Tier::Persistent`, so this holds by
                // construction, and the `debug_assert` inside it is what says
                // so out loud if that ever stops being true.
                Builtin::Builtin(Persistent::assume(t))
            }
            VAL_PRIM => {
                let q = qname(r.uvar32()?)?;
                let arity = r.uvar32()?;
                let occ = r.seq(|r| super::defs::occurrence_of(r.u8()?))?;
                Builtin::Prim(PrimFun {
                    name: q,
                    arity,
                    arg_occurrences: occ,
                })
            }
            VAL_REWRITE => {
                let qs = r.seq(|r| qname(r.uvar32()?))?;
                Builtin::BuiltinRewriteRelations(qs.into_iter().collect())
            }
            t => {
                return Err(Error::BadTag {
                    what: "Builtin",
                    tag: u32::from(t),
                })
            }
        };
        out.push((key, val));
    }
    r.finish()?;
    Ok(out)
}

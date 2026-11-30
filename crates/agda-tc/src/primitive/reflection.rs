//! The `primQName*` / `primMeta*` rows of `primitiveFunctions`
//! (`TypeChecking/Primitive.hs:994`), i.e. every `primitive` that
//! `Agda/Builtin/Reflection.agda` declares.
//!
//! Same arrangement as [`super::scalar`]: [`ROWS`] is the one list the table
//! entry ([`impl_for`]), the arity ([`arity`]) and the body ([`apply`]) are
//! all driven by, so a row cannot have one half without the other.
//!
//! # Three rows compute, two compute for scope-checker names, four refuse
//!
//! Upstream's bodies are Haskell functions on `QName` and `MetaId`:
//!
//! ```haskell
//! PrimQNameEquality |-> mkPrimFun2 ((==) :: Rel QName)
//! PrimQNameLess     |-> mkPrimFun2 ((<) :: Rel QName)
//! PrimShowQName     |-> mkPrimFun1 (T.pack . prettyShow :: QName -> Text)
//! PrimQNameFixity   |-> mkPrimFun1 (nameFixity . qnameName)
//! PrimQNameToWord64s |-> mkPrimFun1 ((\ (NameId x (ModuleNameHash y)) -> (x, y)) . nameId . qnameName)
//! PrimMetaEquality  |-> mkPrimFun2 ((==) :: Rel MetaId)
//! PrimMetaLess      |-> mkPrimFun2 ((<) :: Rel MetaId)
//! PrimShowMeta      |-> mkPrimFun1 (T.pack . prettyShow :: MetaId -> Text)
//! PrimMetaToNat     |-> mkPrimFun1 metaToNat
//! ```
//!
//! **Equality** is `nameId` equality for a `QName` and `(metaId, metaModule)`
//! equality for a `MetaId`, and both are exactly the `PartialEq` this port's
//! `Literal::LitQName` / `LitMeta` already use — the same comparison a
//! `quote x` literal *pattern* is matched by, so the primitive and the case
//! tree cannot disagree.  **`primShowQName`** is `Pretty QName`, which this
//! port has (`abstract_syntax::name::QName`'s `Display`, canonical last
//! component as #4735 requires); `scripts/reflection-oracle.sh` checks its
//! output against the reference binary.
//!
//! The other six **refuse** (exit 86), two of them only in part, when they would fire, rather than go
//! stuck or compute.  `<` on `QName` and `MetaId`, `prettyShow` of a `MetaId`
//! (`_123`), `metaToNat` and the `NameId` pair all expose *which number the
//! fresh-name or fresh-meta supply handed out*, which depends on the exact
//! sequence of allocations the scope checker and elaborator perform.  A
//! primitive that answers `primQNameLess (quote a) (quote b) ≡ true` where
//! `agda` answers `false` is a wrong accept with no error anywhere.  The two
//! `QName` rows compute where the sequence *is* upstream's — a name the scope
//! checker minted (`upstream_name_id`) — and refuse only for the
//! type checker's own names; `scripts/qname-word64-oracle.sh` checks the
//! numbers against the reference binary.  `primQNameFixity` computes the
//! name's `Fixity'` through `ToTerm Fixity'` (`Out::Fixity`).
//!
//! Going *stuck* instead would also be safe in the conversion checker, but it
//! turns "this port cannot say" into a type error (exit 42) on a program agda
//! accepts, and on a `Fail` case into a rejection credited as correct.  The
//! refusal is the honest answer.

use crate::monad::base::{Tc, TCM};
use crate::primitive::build::Build;
use crate::primitive::scalar::{fun, t_builtin, t_pair, Out};
use crate::primitive::PrimitiveImpl;
use agda_syntax::builtin::{BuiltinId, PrimitiveId};
use agda_syntax::literal::Literal;

/// Which `primType` a row has, named after its Haskell type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    QNameQNameToBool,
    QNameToString,
    QNameToFixity,
    QNameToWord64Pair,
    MetaMetaToBool,
    MetaToString,
    MetaToNat,
}

impl Shape {
    const fn arity(self) -> u32 {
        match self {
            Shape::QNameQNameToBool | Shape::MetaMetaToBool => 2,
            _ => 1,
        }
    }
}

/// Every row, once; the second field is `Some(reason)` for a row that
/// refuses rather than computes (see the module header).
const ROWS: &[(PrimitiveId, Shape, Option<&str>)] = {
    use PrimitiveId as P;
    &[
        (P::PrimQNameEquality, Shape::QNameQNameToBool, None),
        (
            P::PrimQNameLess,
            Shape::QNameQNameToBool,
            Some(
                "primQNameLess of a type-checker-generated name (QName order is NameId order, i.e. the order the fresh-name \
                 supply allocated in, which this port does not reproduce)",
            ),
        ),
        (P::PrimShowQName, Shape::QNameToString, None),
        (P::PrimQNameFixity, Shape::QNameToFixity, None),
        (
            P::PrimQNameToWord64s,
            Shape::QNameToWord64Pair,
            Some(
                "primQNameToWord64s of a type-checker-generated name (it exposes the raw NameId, which this port's fresh-name \
                 supply does not reproduce)",
            ),
        ),
        (P::PrimMetaEquality, Shape::MetaMetaToBool, None),
        (
            P::PrimMetaLess,
            Shape::MetaMetaToBool,
            Some(
                "primMetaLess (MetaId order is allocation order, which this port does not \
                 reproduce)",
            ),
        ),
        (
            P::PrimShowMeta,
            Shape::MetaToString,
            Some("primShowMeta (it prints the MetaId number, which this port does not reproduce)"),
        ),
        (
            P::PrimMetaToNat,
            Shape::MetaToNat,
            Some("primMetaToNat (it exposes the MetaId number, which this port does not reproduce)"),
        ),
    ]
};

/// The `NameId` of `q` when it is the one upstream gives the same name, and
/// `None` when this port cannot say.
///
/// Upstream mints a module's names from one supply, `stFreshNameId`, with the
/// module's `hashRawTopLevelModuleName` as the module half: the scope checker
/// from `NameId 0 hash` (`setTopLevelModule`, `Monad/State.hs:466`) and the
/// type checker from `NameId 1 hash` (`cachingStarts`, `Monad/Caching.hs:58`),
/// both by steps of 2 (`nextFresh' = succ . succ`, `Monad/Base.hs:1260`).
/// This port's scope checker is a port of the same `ConcreteToAbstract` and
/// mints from 0 in steps of 2 under the same Murmur64 hash
/// (`NameIdSupply::fresh`, `hash_dotted_module_name`), so an **even** counter
/// under a module hash is upstream's number for the same name.  The type
/// checker's names are odd and live under `tc_name_space`
/// (`TCState::fresh_name_id`): their counters are this port's allocation
/// order, which is not upstream's, so they answer `None`, as does a name with
/// no module (`noModuleNameHash`).
pub(crate) fn upstream_name_id(q: &agda_syntax::abstract_syntax::name::QName) -> Option<agda_syntax::common::NameId> {
    let id = q.name.id;
    (id.0 % 2 == 0 && id.1 != agda_syntax::top_level_module_name::boot::ModuleNameHash::NONE)
        .then_some(id)
}

fn row(p: PrimitiveId) -> Option<(Shape, Option<&'static str>)> {
    ROWS.iter().find(|(q, _, _)| *q == p).map(|(_, s, r)| (*s, *r))
}

/// Is `p` one of this file's rows?
#[must_use]
pub fn is_row(p: PrimitiveId) -> bool {
    row(p).is_some()
}

/// `primFunArity`.
#[must_use]
pub fn arity(p: PrimitiveId) -> u32 {
    row(p).map_or(0, |(s, _)| s.arity())
}

/// The type half: `primType` at the row's Haskell type.
pub fn impl_for(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<Option<PrimitiveImpl>> {
    let Some((shape, _)) = row(p) else {
        return Ok(None);
    };
    let mut b = Build::new(tc);
    let atom = |b: &mut Build<'_, '_>, id| t_builtin(b, id);
    let t = match shape {
        Shape::QNameQNameToBool | Shape::MetaMetaToBool => {
            let x = if shape == Shape::QNameQNameToBool {
                BuiltinId::BuiltinQName
            } else {
                BuiltinId::BuiltinAgdaMeta
            };
            let a = atom(&mut b, x)?;
            let a2 = atom(&mut b, x)?;
            let r = atom(&mut b, BuiltinId::BuiltinBool)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::QNameToString => {
            let a = atom(&mut b, BuiltinId::BuiltinQName)?;
            let r = atom(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        // `instance PrimTerm Fixity' where primTerm _ = primFixity`.
        Shape::QNameToFixity => {
            let a = atom(&mut b, BuiltinId::BuiltinQName)?;
            let r = atom(&mut b, BuiltinId::BuiltinFixity)?;
            fun(&mut b, a, r)
        }
        // `QName -> (Word64, Word64)`, the pair through `PrimTerm (a, b)`.
        Shape::QNameToWord64Pair => {
            let a = atom(&mut b, BuiltinId::BuiltinQName)?;
            let w = crate::monad::builtin::get_builtin_(b.tc.st, BuiltinId::BuiltinWord64)?;
            let pair = t_pair(&mut b, w, w)?;
            let s = b.set_at(0);
            let r = b.el_sort(s, pair);
            fun(&mut b, a, r)
        }
        Shape::MetaToString => {
            let a = atom(&mut b, BuiltinId::BuiltinAgdaMeta)?;
            let r = atom(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        Shape::MetaToNat => {
            let a = atom(&mut b, BuiltinId::BuiltinAgdaMeta)?;
            let r = atom(&mut b, BuiltinId::BuiltinNat)?;
            fun(&mut b, a, r)
        }
    };
    Ok(Some(PrimitiveImpl {
        ty: Some(t),
        arity: shape.arity(),
        arg_occurrences: Vec::new(),
    }))
}

/// The value half.  `Ok(None)` is `NoReduction` (a literal of the wrong
/// variant); `Err(reason)` is a refusing row that would have fired.
pub fn apply(p: PrimitiveId, args: &[Literal]) -> Result<Option<Out>, &'static str> {
    use PrimitiveId as P;
    let Some((shape, refuse)) = row(p) else {
        return Ok(None);
    };
    let qname = |i: usize| match args.get(i) {
        Some(Literal::LitQName(q)) => Some(&**q),
        _ => None,
    };
    let meta = |i: usize| match args.get(i) {
        Some(Literal::LitMeta(m)) => Some(&**m),
        _ => None,
    };
    // Decode first, so a wrong-variant literal is `NoReduction` for a
    // refusing row exactly as for a computing one.
    let decoded = match shape {
        Shape::QNameQNameToBool => qname(0).is_some() && qname(1).is_some(),
        Shape::MetaMetaToBool => meta(0).is_some() && meta(1).is_some(),
        Shape::QNameToString | Shape::QNameToFixity | Shape::QNameToWord64Pair => {
            qname(0).is_some()
        }
        Shape::MetaToString | Shape::MetaToNat => meta(0).is_some(),
    };
    if !decoded {
        return Ok(None);
    }
    // `primQNameToWord64s` and `primQNameLess` read the `NameId`, which is
    // upstream's own exactly for a scope checker's name (see
    // [`upstream_name_id`]); for any other they keep their refusal.
    match p {
        // `(\ (NameId x (ModuleNameHash y)) -> (x, y)) . nameId . qnameName`.
        P::PrimQNameToWord64s => {
            if let Some(id) = qname(0).and_then(upstream_name_id) {
                return Ok(Some(Out::WordPair(id.0, id.1 .0)));
            }
        }
        // `(<) :: Rel QName`: `Ord QName` is `compare `on` qnameName`, and
        // `Ord Name` is `compare `on` nameId`, the derived `(counter, hash)`
        // order of `data NameId = NameId Word64 ModuleNameHash`.
        P::PrimQNameLess => {
            if let (Some(x), Some(y)) = (
                qname(0).and_then(upstream_name_id),
                qname(1).and_then(upstream_name_id),
            ) {
                return Ok(Some(Out::Bool(x < y)));
            }
        }
        _ => {}
    }
    if let Some(why) = refuse {
        return Err(why);
    }
    Ok(Some(match p {
        // `mkPrimFun2 ((==) :: Rel QName)`: `Eq QName` is `nameId` equality.
        P::PrimQNameEquality => Out::Bool(qname(0) == qname(1)),
        // `mkPrimFun1 (T.pack . prettyShow :: QName -> Text)`.
        P::PrimShowQName => Out::Text(qname(0).map(ToString::to_string).unwrap_or_default()),
        // `mkPrimFun2 ((==) :: Rel MetaId)`.
        P::PrimMetaEquality => Out::Bool(meta(0) == meta(1)),
        // `mkPrimFun1 (nameFixity . qnameName)` (`Primitive.hs:997`): the
        // `Fixity'` the name carries, which interfaces keep
        // (`serialise::tables::enc_fixity`).
        P::PrimQNameFixity => {
            let Some(q) = qname(0) else { return Ok(None) };
            let f = &q.name.fixity.fixity;
            Out::Fixity(f.assoc, f.level.level().map(|l| l.0))
        }
        _ => return Ok(None),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_computing_row_is_one_of_the_four() {
        let computing: Vec<_> = ROWS
            .iter()
            .filter(|(_, _, r)| r.is_none())
            .map(|(p, _, _)| *p)
            .collect();
        assert_eq!(
            computing,
            vec![
                PrimitiveId::PrimQNameEquality,
                PrimitiveId::PrimShowQName,
                PrimitiveId::PrimQNameFixity,
                PrimitiveId::PrimMetaEquality
            ]
        );
    }

    #[test]
    fn a_wrong_literal_goes_stuck_even_for_a_refusing_row() {
        for &(p, shape, _) in ROWS {
            let wrong = vec![Literal::LitNat(0u32.into()); shape.arity() as usize];
            assert_eq!(apply(p, &wrong), Ok(None), "{p:?}");
        }
    }
}

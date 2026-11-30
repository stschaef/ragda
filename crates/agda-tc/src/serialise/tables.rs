//! The interner tables, which are part of the format.
//!
//! A [`QNameId`](crate::syntax_internal::QNameId) or a
//! [`MetaIdx`](crate::syntax_internal::MetaIdx) is a four-byte index into a
//! table that belongs to one live [`Terms`](crate::syntax_internal::Terms).
//! It means nothing on its own: the same `QNameId(7)` denotes different names
//! in two processes, and the *same* process will hand out a different id for
//! the same name depending on what it interned first.  So the tables are part
//! of the image, and a round trip has to preserve **identity**, not merely
//! structure:
//!
//! * two references to one name must decode to one id;
//! * two references to different names must decode to different ids;
//! * a name already present in the target arena must decode to *its* id, not
//!   to a fresh one.
//!
//! All three fall out of decoding through the arena's own `intern_*` methods
//! rather than writing table entries directly, and all three are pinned by
//! tests in `serialise::tests`.
//!
//! # What is normalised away, and why that is not a silent loss
//!
//! Every [`Range`] is written as `Range::None`.  This is upstream's own
//! behaviour, not an invention — `Agda.TypeChecking.Serialise.Instances.Common`:
//!
//! ```haskell
//! -- | Ranges are always deserialised as 'noRange'.
//! instance EmbPrj Range where
//!   icod_ _ = icodeN' ()
//!   value _ = return noRange
//! ```
//!
//! Upstream keeps exactly one exception, `SerialisedRange`, used for
//! `A.Name`'s binding site.  Reproducing that needs a `RangeFile`, which needs
//! the module-to-file resolution the driver owns; until the driver has an
//! interface story there is nothing to resolve against, so the binding site is
//! dropped too and this is the first item in the interface requests.
//!
//! Everything that is *not* normalised away is either encoded exactly or
//! refused with [`Error::Unsupported`].  Nothing is dropped quietly.

use super::bytes::{Reader, Writer};
use super::{Error, Result};
use crate::syntax_internal::{ClauseRecursive, ConHead, PatOrigin, PatternInfo, Terms, Univ};
use agda_syntax::abstract_syntax::name::{ModuleName, Name, QName};
use agda_syntax::common::{
    Annotation, Arg, ArgInfo, Cohesion, DataOrRecord, FreeVariables, Hiding, Induction, Lock,
    LockOrigin, ModalPolarity, Modality, NameId, Origin, OriginIrrelevant, OriginRelevant,
    OriginShapeIrrelevant, OverlapMode, Overlappable, PatternOrCopattern, PolarityModality, ProjOrigin,
    Q0Origin, Q1Origin, Quantity, QωOrigin, Relevance, RewriteAnn,
};
use agda_syntax::common::{BoundVariablePosition, Named, Notation, NotationPart, Ranged, WithOrigin};

use agda_syntax::concrete::name::{Name as CName, NameInScope, NamePart};
use agda_syntax::fixity::{Associativity, Fixity, FixityLevel, Fixity_};
use agda_syntax::literal::Literal;
use agda_syntax::position::Range;
use agda_syntax::top_level_module_name::boot::ModuleNameHash;
use agda_utils::{List1, Symbol};
use std::collections::BTreeSet;

/* -------------------------------------------------------------------------- */
/* Small enums                                                                */
/* -------------------------------------------------------------------------- */

/// Every one of these matches exhaustively with no wildcard, so a variant
/// added upstream is a **compile error here** rather than a value that
/// serialises as a different one.  That is the cheapest available form of the
/// standing rule: a serialiser that silently mangles a definition is a
/// soundness bug with a long fuse.
macro_rules! code {
    ($enc:ident, $dec:ident, $ty:ty, $name:literal, $( $variant:pat => $code:literal, $back:expr ),+ $(,)?) => {
        #[must_use]
        pub fn $enc(v: $ty) -> u8 {
            match v {
                $( $variant => $code, )+
            }
        }
        pub fn $dec(c: u8) -> Result<$ty> {
            Ok(match c {
                $( $code => $back, )+
                t => return Err(Error::BadTag { what: $name, tag: u32::from(t) }),
            })
        }
    };
}

code! {
    proj_origin_code, proj_origin_of, ProjOrigin, "ProjOrigin",
    ProjOrigin::ProjPrefix => 0, ProjOrigin::ProjPrefix,
    ProjOrigin::ProjPostfix => 1, ProjOrigin::ProjPostfix,
    ProjOrigin::ProjSystem => 2, ProjOrigin::ProjSystem,
}

code! {
    univ_code, univ_of, Univ, "Univ",
    Univ::UProp => 0, Univ::UProp,
    Univ::UType => 1, Univ::UType,
    Univ::USSet => 2, Univ::USSet,
}

code! {
    origin_code, origin_of, Origin, "Origin",
    Origin::UserWritten => 0, Origin::UserWritten,
    Origin::Inserted => 1, Origin::Inserted,
    Origin::Reflected => 2, Origin::Reflected,
    Origin::CaseSplit => 3, Origin::CaseSplit,
    Origin::Substitution => 4, Origin::Substitution,
    Origin::ExpandedPun => 5, Origin::ExpandedPun,
    Origin::Generalization => 6, Origin::Generalization,
    Origin::ConversionFail => 7, Origin::ConversionFail,
    Origin::RecordSelf => 8, Origin::RecordSelf,
}

code! {
    cohesion_code, cohesion_of, Cohesion, "Cohesion",
    Cohesion::Flat => 0, Cohesion::Flat,
    Cohesion::Continuous => 1, Cohesion::Continuous,
    Cohesion::Sharp => 2, Cohesion::Sharp,
    Cohesion::Squash => 3, Cohesion::Squash,
}

code! {
    polarity_code, polarity_of, ModalPolarity, "ModalPolarity",
    ModalPolarity::UnusedPolarity => 0, ModalPolarity::UnusedPolarity,
    ModalPolarity::StrictlyPositive => 1, ModalPolarity::StrictlyPositive,
    ModalPolarity::Positive => 2, ModalPolarity::Positive,
    ModalPolarity::Negative => 3, ModalPolarity::Negative,
    ModalPolarity::MixedPolarity => 4, ModalPolarity::MixedPolarity,
}

code! {
    induction_code, induction_of, Induction, "Induction",
    Induction::Inductive => 0, Induction::Inductive,
    Induction::CoInductive => 1, Induction::CoInductive,
}

code! {
    pat_or_copat_code, pat_or_copat_of, PatternOrCopattern, "PatternOrCopattern",
    PatternOrCopattern::PatternMatching => 0, PatternOrCopattern::PatternMatching,
    PatternOrCopattern::CopatternMatching => 1, PatternOrCopattern::CopatternMatching,
}

code! {
    assoc_code, assoc_of, Associativity, "Associativity",
    Associativity::NonAssoc => 0, Associativity::NonAssoc,
    Associativity::LeftAssoc => 1, Associativity::LeftAssoc,
    Associativity::RightAssoc => 2, Associativity::RightAssoc,
}

code! {
    overlappable_code, overlappable_of, Overlappable, "Overlappable",
    Overlappable::YesOverlap => 0, Overlappable::YesOverlap,
    Overlappable::NoOverlap => 1, Overlappable::NoOverlap,
}

code! {
    overlap_mode_code, overlap_mode_of, OverlapMode, "OverlapMode",
    OverlapMode::Overlappable => 0, OverlapMode::Overlappable,
    OverlapMode::Overlapping => 1, OverlapMode::Overlapping,
    OverlapMode::Overlaps => 2, OverlapMode::Overlaps,
    OverlapMode::DefaultOverlap => 3, OverlapMode::DefaultOverlap,
    OverlapMode::Incoherent => 4, OverlapMode::Incoherent,
    OverlapMode::FieldOverlap => 5, OverlapMode::FieldOverlap,
}

code! {
    in_scope_code, in_scope_of, NameInScope, "NameInScope",
    NameInScope::InScope => 0, NameInScope::InScope,
    NameInScope::NotInScope => 1, NameInScope::NotInScope,
}

/* -------------------------------------------------------------------------- */
/* ArgInfo                                                                    */
/* -------------------------------------------------------------------------- */

pub fn enc_hiding(w: &mut Writer, h: &Hiding) {
    match h {
        Hiding::Hidden => w.u8(0),
        Hiding::Instance(o) => {
            w.u8(1);
            w.u8(overlappable_code(*o));
        }
        Hiding::NotHidden => w.u8(2),
    }
}

pub fn dec_hiding(r: &mut Reader<'_>) -> Result<Hiding> {
    Ok(match r.u8()? {
        0 => Hiding::Hidden,
        1 => Hiding::Instance(overlappable_of(r.u8()?)?),
        2 => Hiding::NotHidden,
        t => {
            return Err(Error::BadTag {
                what: "Hiding",
                tag: u32::from(t),
            })
        }
    })
}

pub fn enc_relevance(w: &mut Writer, v: &Relevance) {
    match v {
        Relevance::Relevant(o) => {
            w.u8(0);
            w.u8(match o {
                OriginRelevant::ORelInferred => 0,
                OriginRelevant::ORelRelevant(_) => 1,
            });
        }
        Relevance::ShapeIrrelevant(o) => {
            w.u8(1);
            w.u8(match o {
                OriginShapeIrrelevant::OShIrrInferred => 0,
                OriginShapeIrrelevant::OShIrrDotDot(_) => 1,
                OriginShapeIrrelevant::OShIrrShIrr(_) => 2,
                OriginShapeIrrelevant::OShIrrShapeIrrelevant(_) => 3,
            });
        }
        Relevance::Irrelevant(o) => {
            w.u8(2);
            w.u8(match o {
                OriginIrrelevant::OIrrInferred => 0,
                OriginIrrelevant::OIrrDot(_) => 1,
                OriginIrrelevant::OIrrIrr(_) => 2,
                OriginIrrelevant::OIrrIrrelevant(_) => 3,
            });
        }
    }
}

pub fn dec_relevance(r: &mut Reader<'_>) -> Result<Relevance> {
    let outer = r.u8()?;
    let inner = r.u8()?;
    let bad = |what| Error::BadTag {
        what,
        tag: u32::from(inner),
    };
    Ok(match outer {
        0 => Relevance::Relevant(match inner {
            0 => OriginRelevant::ORelInferred,
            1 => OriginRelevant::ORelRelevant(Range::None),
            _ => return Err(bad("OriginRelevant")),
        }),
        1 => Relevance::ShapeIrrelevant(match inner {
            0 => OriginShapeIrrelevant::OShIrrInferred,
            1 => OriginShapeIrrelevant::OShIrrDotDot(Range::None),
            2 => OriginShapeIrrelevant::OShIrrShIrr(Range::None),
            3 => OriginShapeIrrelevant::OShIrrShapeIrrelevant(Range::None),
            _ => return Err(bad("OriginShapeIrrelevant")),
        }),
        2 => Relevance::Irrelevant(match inner {
            0 => OriginIrrelevant::OIrrInferred,
            1 => OriginIrrelevant::OIrrDot(Range::None),
            2 => OriginIrrelevant::OIrrIrr(Range::None),
            3 => OriginIrrelevant::OIrrIrrelevant(Range::None),
            _ => return Err(bad("OriginIrrelevant")),
        }),
        t => {
            return Err(Error::BadTag {
                what: "Relevance",
                tag: u32::from(t),
            })
        }
    })
}

pub fn enc_quantity(w: &mut Writer, q: &Quantity) {
    match q {
        Quantity::Quantity0(o) => {
            w.u8(0);
            w.u8(match o {
                Q0Origin::Q0Inferred => 0,
                Q0Origin::Q0(_) => 1,
                Q0Origin::Q0Erased(_) => 2,
            });
        }
        Quantity::Quantity1(o) => {
            w.u8(1);
            w.u8(match o {
                Q1Origin::Q1Inferred => 0,
                Q1Origin::Q1(_) => 1,
                Q1Origin::Q1Linear(_) => 2,
            });
        }
        Quantity::Quantityω(o) => {
            w.u8(2);
            w.u8(match o {
                QωOrigin::QωInferred => 0,
                QωOrigin::Qω(_) => 1,
                QωOrigin::QωPlenty(_) => 2,
            });
        }
    }
}

pub fn dec_quantity(r: &mut Reader<'_>) -> Result<Quantity> {
    let outer = r.u8()?;
    let inner = r.u8()?;
    let bad = |what| Error::BadTag {
        what,
        tag: u32::from(inner),
    };
    Ok(match outer {
        0 => Quantity::Quantity0(match inner {
            0 => Q0Origin::Q0Inferred,
            1 => Q0Origin::Q0(Range::None),
            2 => Q0Origin::Q0Erased(Range::None),
            _ => return Err(bad("Q0Origin")),
        }),
        1 => Quantity::Quantity1(match inner {
            0 => Q1Origin::Q1Inferred,
            1 => Q1Origin::Q1(Range::None),
            2 => Q1Origin::Q1Linear(Range::None),
            _ => return Err(bad("Q1Origin")),
        }),
        2 => Quantity::Quantityω(match inner {
            0 => QωOrigin::QωInferred,
            1 => QωOrigin::Qω(Range::None),
            2 => QωOrigin::QωPlenty(Range::None),
            _ => return Err(bad("QωOrigin")),
        }),
        t => {
            return Err(Error::BadTag {
                what: "Quantity",
                tag: u32::from(t),
            })
        }
    })
}

/// `Modality`, on its own.
///
/// Factored out of [`enc_arg_info`] because `Definition` carries a bare
/// `Modality` — `defArgInfo`'s only fields that are ever read back — and that
/// field is the one whose loss would be unsound in the *accepting* direction:
/// a `postulate .a : A` whose irrelevance vanished would make `bad = a`
/// compile on the next run, which is exactly what
/// `rules::modality::check_definition_modality` exists to stop.  There is no
/// default on the decode path; see [`dec_modality`].
pub fn enc_modality(w: &mut Writer, m: &Modality) {
    enc_relevance(w, &m.relevance);
    enc_quantity(w, &m.quantity);
    w.u8(cohesion_code(m.cohesion));
    w.u8(polarity_code(m.polarity.ann));
    w.u8(polarity_code(m.polarity.origin));
    w.u8(polarity_code(m.polarity.lock));
}

/// The inverse.  Every component is read from the image; nothing falls back to
/// `default_modality`, because a default here is a silently *weaker* guard.
pub fn dec_modality(r: &mut Reader<'_>) -> Result<Modality> {
    let relevance = dec_relevance(r)?;
    let quantity = dec_quantity(r)?;
    let cohesion = cohesion_of(r.u8()?)?;
    let ann = polarity_of(r.u8()?)?;
    let origin = polarity_of(r.u8()?)?;
    let lock = polarity_of(r.u8()?)?;
    Ok(Modality {
        relevance,
        quantity,
        cohesion,
        polarity: PolarityModality { ann, origin, lock },
    })
}

pub fn enc_arg_info(w: &mut Writer, i: &ArgInfo) {
    enc_hiding(w, &i.hiding);
    // One definition of the modality bytes, shared with `Definition::modality`.
    enc_modality(w, &i.modality);
    w.u8(origin_code(i.origin));
    // The design said "The `FreeVariables` field is dropped from what we store,
    // because the arena's `loose` array subsumes it."  It is *not* dropped here,
    // because `Terms::intern_arg_info` deduplicates by `==` and `==` looks at
    // it, so dropping it would merge two records the live arena keeps apart —
    // which changes an id, which is the one thing a round trip must not do.
    match &i.free_variables {
        FreeVariables::UnknownFVs => w.u8(0),
        FreeVariables::KnownFVs(s) => {
            w.u8(1);
            w.seq(s.iter(), |w, n| w.ivar(i64::from(*n)));
        }
    }
    match &i.annotation.lock {
        Lock::IsNotLock => w.u8(0),
        Lock::IsLock(LockOrigin::LockOLock) => w.u8(1),
        Lock::IsLock(LockOrigin::LockOTick) => w.u8(2),
    }
    match &i.annotation.rewrite {
        RewriteAnn::IsNotRewrite => w.u8(0),
        RewriteAnn::IsRewrite(_) => w.u8(1),
    }
}

pub fn dec_arg_info(r: &mut Reader<'_>) -> Result<ArgInfo> {
    let hiding = dec_hiding(r)?;
    let modality = dec_modality(r)?;
    let origin = origin_of(r.u8()?)?;
    let free_variables = match r.u8()? {
        0 => FreeVariables::UnknownFVs,
        1 => {
            let v = r.seq(|r| i32::try_from(r.ivar()?).map_err(|_| Error::TooLarge))?;
            FreeVariables::KnownFVs(v.into_iter().collect::<BTreeSet<_>>())
        }
        t => {
            return Err(Error::BadTag {
                what: "FreeVariables",
                tag: u32::from(t),
            })
        }
    };
    let lock = match r.u8()? {
        0 => Lock::IsNotLock,
        1 => Lock::IsLock(LockOrigin::LockOLock),
        2 => Lock::IsLock(LockOrigin::LockOTick),
        t => {
            return Err(Error::BadTag {
                what: "Lock",
                tag: u32::from(t),
            })
        }
    };
    let rewrite = match r.u8()? {
        0 => RewriteAnn::IsNotRewrite,
        1 => RewriteAnn::IsRewrite(Range::None),
        t => {
            return Err(Error::BadTag {
                what: "RewriteAnn",
                tag: u32::from(t),
            })
        }
    };
    Ok(ArgInfo {
        hiding,
        modality,
        origin,
        free_variables,
        annotation: Annotation { lock, rewrite },
    })
}

/* -------------------------------------------------------------------------- */
/* Names                                                                      */
/* -------------------------------------------------------------------------- */

pub fn enc_name_id(w: &mut Writer, i: NameId) {
    w.uvar(i.0);
    w.uvar(i.1 .0);
}

pub fn dec_name_id(r: &mut Reader<'_>) -> Result<NameId> {
    let a = r.uvar()?;
    let b = r.uvar()?;
    Ok(NameId(a, ModuleNameHash(b)))
}

fn enc_cname(w: &mut Writer, n: &CName) -> Result<()> {
    match n {
        CName::NoName { id, .. } => {
            w.u8(0);
            enc_name_id(w, *id);
        }
        CName::Name {
            in_scope, parts, ..
        } => {
            w.u8(1);
            w.u8(in_scope_code(*in_scope));
            let ps = parts.as_slice();
            w.uvar(ps.len() as u64);
            for p in ps {
                match p {
                    NamePart::Hole => w.u8(0),
                    NamePart::Id(s) => {
                        w.u8(1);
                        w.str(s.as_str());
                    }
                }
            }
        }
    }
    Ok(())
}

fn dec_cname(r: &mut Reader<'_>) -> Result<CName> {
    Ok(match r.u8()? {
        0 => CName::NoName {
            range: Range::None,
            id: dec_name_id(r)?,
        },
        1 => {
            let in_scope = in_scope_of(r.u8()?)?;
            let parts = r.seq(|r| {
                Ok(match r.u8()? {
                    0 => NamePart::Hole,
                    1 => NamePart::Id(Symbol::intern_str(r.str()?)),
                    t => {
                        return Err(Error::BadTag {
                            what: "NamePart",
                            tag: u32::from(t),
                        })
                    }
                })
            })?;
            CName::Name {
                range: Range::None,
                in_scope,
                parts: List1::from_vec(parts).ok_or(Error::Empty { what: "NameParts" })?.into(),
            }
        }
        t => {
            return Err(Error::BadTag {
                what: "concrete::Name",
                tag: u32::from(t),
            })
        }
    })
}

/// `instance EmbPrj Fixity'`, `Agda/TypeChecking/Serialise/Instances/Common.hs:212`:
///
/// ```haskell
/// icod_ (Fixity' a b r) = icodeN' (\ a b -> Fixity' a b r) a b  -- discard theNameRange
/// ```
///
/// The fixity, then the notation; `theNameRange` is discarded, as upstream.
///
/// The notation is a `syntax` declaration's, carried on every `A.Name` that
/// has one, and an importer's parse depends on it: a name written without it
/// would make the next run parse an operator application differently.  It used
/// to be refused for that reason (`notation=refused` in `SHAPE_STRING`); it is
/// now encoded exactly, part for part, with the ranges normalised away as
/// every other range in the image is (see the module documentation).
/// `NotationPart`'s equality ignores ranges, so the round trip is the identity
/// on everything `==` observes.
fn enc_fixity(w: &mut Writer, f: &Fixity_) -> Result<()> {
    match f.fixity.level {
        FixityLevel::Unrelated => w.u8(0),
        FixityLevel::Related(d) => {
            w.u8(1);
            w.u64(d.0.to_bits());
        }
    }
    w.u8(assoc_code(f.fixity.assoc));
    enc_notation(w, &f.notation);
    Ok(())
}

/// `EmbPrj Notation`: the list instance over `instance EmbPrj NotationPart`,
/// `Instances/Common.hs:222`:
///
/// ```haskell
/// icod_ (VarPart a b)  = icodeN 0 VarPart a b
/// icod_ (HolePart a b) = icodeN 1 HolePart a b
/// icod_ (WildPart a)   = icodeN 2 WildPart a
/// icod_ (IdPart a)     = icodeN' IdPart a
/// ```
///
/// Tags 0-2 are upstream's; `IdPart`, which upstream tells apart by the
/// tagless `icodeN'` arity, gets 3.  Every `Range` (each part's own and the
/// one inside each `Ranged`) is written as nothing and read back as
/// `Range::None`, which is upstream's `instance EmbPrj Range`.
fn enc_notation(w: &mut Writer, n: &Notation) {
    w.uvar(n.len() as u64);
    for p in n {
        match p {
            NotationPart::VarPart { position, .. } => {
                w.u8(0);
                enc_bound_variable_position(w, position.thing);
            }
            NotationPart::HolePart { hole, .. } => {
                w.u8(1);
                // `NamedArg (Ranged Int)`: the `Arg`'s info, the `Named`'s
                // optional `NamedName`, then the hole number.
                enc_arg_info(w, &hole.info);
                match &hole.thing.name {
                    None => w.bool(false),
                    Some(nm) => {
                        w.bool(true);
                        w.u8(origin_code(nm.origin));
                        w.str(nm.thing.thing.as_str());
                    }
                }
                w.uvar(hole.thing.thing.thing as u64);
            }
            NotationPart::WildPart(position) => {
                w.u8(2);
                enc_bound_variable_position(w, position.thing);
            }
            NotationPart::IdPart(s) => {
                w.u8(3);
                w.str(s.thing.as_str());
            }
        }
    }
}

/// `instance EmbPrj BoundVariablePosition`, `Instances/Common.hs:217`.
fn enc_bound_variable_position(w: &mut Writer, b: BoundVariablePosition) {
    w.uvar(b.hole_number as u64);
    w.uvar(b.var_number as u64);
}

fn dec_bound_variable_position(r: &mut Reader<'_>) -> Result<Ranged<BoundVariablePosition>> {
    let hole_number = usize::try_from(r.uvar()?).map_err(|_| Error::TooLarge)?;
    let var_number = usize::try_from(r.uvar()?).map_err(|_| Error::TooLarge)?;
    Ok(Ranged {
        range: Range::None,
        thing: BoundVariablePosition::new(hole_number, var_number),
    })
}

#[cfg(test)]
pub(super) fn dec_notation_for_tests(r: &mut Reader<'_>) -> Result<Notation> {
    dec_notation(r)
}

fn dec_notation(r: &mut Reader<'_>) -> Result<Notation> {
    r.seq(|r| {
        Ok(match r.u8()? {
            0 => NotationPart::VarPart {
                range: Range::None,
                position: dec_bound_variable_position(r)?,
            },
            1 => {
                let info = dec_arg_info(r)?;
                let name = if r.bool()? {
                    let origin = origin_of(r.u8()?)?;
                    let s = Symbol::intern_str(r.str()?);
                    Some(WithOrigin {
                        origin,
                        thing: Ranged {
                            range: Range::None,
                            thing: s,
                        },
                    })
                } else {
                    None
                };
                let n = usize::try_from(r.uvar()?).map_err(|_| Error::TooLarge)?;
                NotationPart::HolePart {
                    range: Range::None,
                    hole: Arg {
                        info,
                        thing: Named {
                            name,
                            thing: Ranged {
                                range: Range::None,
                                thing: n,
                            },
                        },
                    },
                }
            }
            2 => NotationPart::WildPart(dec_bound_variable_position(r)?),
            3 => NotationPart::IdPart(Ranged {
                range: Range::None,
                thing: Symbol::intern_str(r.str()?),
            }),
            t => {
                return Err(Error::BadTag {
                    what: "NotationPart",
                    tag: u32::from(t),
                })
            }
        })
    })
}

fn dec_fixity(r: &mut Reader<'_>) -> Result<Fixity_> {
    let level = match r.u8()? {
        0 => FixityLevel::Unrelated,
        1 => FixityLevel::Related(agda_syntax::fixity::PrecedenceLevel(f64::from_bits(
            r.u64()?,
        ))),
        t => {
            return Err(Error::BadTag {
                what: "FixityLevel",
                tag: u32::from(t),
            })
        }
    };
    let assoc = assoc_of(r.u8()?)?;
    let notation = dec_notation(r)?;
    Ok(Fixity_ {
        fixity: Fixity {
            range: Range::None,
            level,
            assoc,
        },
        notation,
        name_range: Range::None,
    })
}

fn enc_name(w: &mut Writer, n: &Name) -> Result<()> {
    enc_name_id(w, n.id);
    enc_cname(w, &n.concrete)?;
    enc_cname(w, &n.canonical)?;
    enc_fixity(w, &n.fixity)?;
    w.bool(n.is_record_name);
    Ok(())
}

fn dec_name(r: &mut Reader<'_>) -> Result<Name> {
    let id = dec_name_id(r)?;
    let concrete = dec_cname(r)?;
    let canonical = dec_cname(r)?;
    let fixity = dec_fixity(r)?;
    let is_record_name = r.bool()?;
    Ok(Name::from(agda_syntax::abstract_syntax::name::NameData {
        id,
        concrete,
        canonical,
        // See the module docs: upstream serialises this one range through
        // `SerialisedRange`, which needs the driver's module-to-file map.
        binding_site: Range::None,
        fixity,
        is_record_name,
    }))
}

pub fn enc_qname(w: &mut Writer, q: &QName) -> Result<()> {
    let ms = q.module_name.to_list();
    w.uvar(ms.len() as u64);
    for m in ms {
        enc_name(w, m)?;
    }
    enc_name(w, &q.name)
}

pub fn dec_qname(r: &mut Reader<'_>) -> Result<QName> {
    let m = dec_shared_module_name(r)?;
    let name = dec_name(r)?;
    Ok(QName::new(m, name))
}

thread_local! {
    /// Every module name decoded so far, by its encoding.
    static MODULE_NAMES: std::cell::RefCell<std::collections::HashMap<Box<[u8]>, ModuleName>> =
        std::cell::RefCell::new(std::collections::HashMap::new());
}

/// A module name as [`dec_module_name`] reads it, shared with every earlier
/// decode of the same bytes.
///
/// Upstream's decoder shares every repeated value of an interface (each
/// node is decoded once, `Agda.TypeChecking.Serialise.Base`'s `value`
/// memo), so the thousands of names of one module hold one module name.
/// Here a `QName` decoded its module part afresh, one `Rc<[Name]>` per name
/// (about a quarter of a GB of `Cat.Total`'s cone).  The cache is keyed by
/// the **encoding**, not by `Name` equality (which looks only at the
/// `NameId`): equal bytes decode to equal values, spelling included, so
/// handing out the earlier `Rc` changes nothing a reader can observe.  A
/// `ModuleName` is immutable.  The table grows with the distinct module
/// names a run reads, a few thousand.
fn dec_shared_module_name(r: &mut Reader<'_>) -> Result<ModuleName> {
    let start = r.pos();
    let n = r.seq_len()?;
    let mut ms = Vec::new();
    ms.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        ms.push(dec_name(r)?);
    }
    let key = r.since(start);
    if let Some(m) = MODULE_NAMES.with(|t| t.borrow().get(key).cloned()) {
        return Ok(m);
    }
    let m = ModuleName::from_list(ms);
    MODULE_NAMES.with(|t| t.borrow_mut().insert(key.into(), m.clone()));
    Ok(m)
}

pub fn enc_module_name(w: &mut Writer, m: &ModuleName) -> Result<()> {
    let ns = m.to_list();
    w.uvar(ns.len() as u64);
    for n in ns {
        enc_name(w, n)?;
    }
    Ok(())
}

pub fn dec_module_name(r: &mut Reader<'_>) -> Result<ModuleName> {
    dec_shared_module_name(r)
}

/* -------------------------------------------------------------------------- */
/* Literals                                                                   */
/* -------------------------------------------------------------------------- */

pub fn enc_literal(w: &mut Writer, l: &Literal) -> Result<()> {
    match l {
        Literal::LitNat(n) => {
            w.u8(0);
            let (sign, mag) = n.to_bytes_le();
            w.u8(match sign {
                num_bigint::Sign::Minus => 0,
                num_bigint::Sign::NoSign => 1,
                num_bigint::Sign::Plus => 2,
            });
            w.bytes(&mag);
        }
        Literal::LitWord64(x) => {
            w.u8(1);
            w.u64(*x);
        }
        Literal::LitFloat(x) => {
            w.u8(2);
            // Bit pattern, not a decimal rendering: `LitFloat` compares by
            // bits upstream, so a NaN payload or a signed zero that changed
            // would change what the type checker accepts.
            w.u64(x.to_bits());
        }
        Literal::LitString(s) => {
            w.u8(3);
            w.str(s);
        }
        Literal::LitChar(c) => {
            w.u8(4);
            w.uvar(u64::from(*c));
        }
        Literal::LitQName(q) => {
            w.u8(5);
            enc_qname(w, q)?;
        }
        Literal::LitMeta(_) => {
            // The payload is a `TopLevelModuleName<Range>`, whose whole content
            // is the range-carrying module path the driver resolves.  Nothing
            // downstream can consume one yet.
            return Err(Error::Unsupported {
                what: "LitMeta literal",
            });
        }
    }
    Ok(())
}

pub fn dec_literal(r: &mut Reader<'_>) -> Result<Literal> {
    Ok(match r.u8()? {
        0 => {
            let sign = match r.u8()? {
                0 => num_bigint::Sign::Minus,
                1 => num_bigint::Sign::NoSign,
                2 => num_bigint::Sign::Plus,
                t => {
                    return Err(Error::BadTag {
                        what: "BigInt sign",
                        tag: u32::from(t),
                    })
                }
            };
            let mag = r.bytes()?;
            Literal::LitNat(num_bigint::BigInt::from_bytes_le(sign, mag))
        }
        1 => Literal::LitWord64(r.u64()?),
        2 => Literal::LitFloat(f64::from_bits(r.u64()?)),
        3 => Literal::LitString(r.str()?.into()),
        4 => Literal::LitChar(r.uvar32()?),
        5 => Literal::LitQName(Box::new(dec_qname(r)?)),
        t => {
            return Err(Error::BadTag {
                what: "Literal",
                tag: u32::from(t),
            })
        }
    })
}

/* -------------------------------------------------------------------------- */
/* Constructor heads                                                          */
/* -------------------------------------------------------------------------- */

/// A `ConHead`'s `name` and `fields` are [`QNameId`]s, so they are written as
/// indices into the image's name table rather than as names.
pub fn enc_con_head(
    w: &mut Writer,
    c: &ConHead,
    mut qname_ix: impl FnMut(crate::syntax_internal::QNameId) -> u32,
) {
    w.uvar(u64::from(qname_ix(c.name)));
    match &c.data_record {
        DataOrRecord::IsData => w.u8(0),
        DataOrRecord::IsRecord(p) => {
            w.u8(1);
            w.u8(pat_or_copat_code(*p));
        }
    }
    w.u8(induction_code(c.inductive));
    w.seq(c.fields.iter(), |w, f| {
        enc_arg_info(w, &f.info);
        w.uvar(u64::from(qname_ix(f.thing)));
    });
}

pub fn dec_con_head(
    r: &mut Reader<'_>,
    mut qname: impl FnMut(u32) -> Result<crate::syntax_internal::QNameId>,
) -> Result<ConHead> {
    let name = qname(r.uvar32()?)?;
    let data_record = match r.u8()? {
        0 => DataOrRecord::IsData,
        1 => DataOrRecord::IsRecord(pat_or_copat_of(r.u8()?)?),
        t => {
            return Err(Error::BadTag {
                what: "DataOrRecord",
                tag: u32::from(t),
            })
        }
    };
    let inductive = induction_of(r.u8()?)?;
    let n = r.seq_len()?;
    let mut fields = Vec::new();
    fields.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        let info = dec_arg_info(r)?;
        let thing = qname(r.uvar32()?)?;
        fields.push(Arg { info, thing });
    }
    Ok(ConHead {
        name,
        data_record,
        inductive,
        fields: fields.into_boxed_slice(),
    })
}

/* -------------------------------------------------------------------------- */
/* A convenience the arena does not expose                                    */
/* -------------------------------------------------------------------------- */

/// Intern a `QName` in `t` and return its handle.
///
/// The one-line function exists to make the identity argument explicit at the
/// call site: a name is interned through the arena's own table, so a name the
/// target arena already knows gets *its* id rather than a fresh one.
pub fn intern_qname(t: &mut Terms, q: QName) -> crate::syntax_internal::QNameId {
    t.intern_qname(q)
}

/// A `&str` to a `Symbol`, spelled out so the interner call is greppable.
trait InternStr {
    fn intern_str(s: &str) -> Symbol;
}

impl InternStr for Symbol {
    fn intern_str(s: &str) -> Symbol {
        agda_utils::interner::intern(s)
    }
}

/* -------------------------------------------------------------------------- */
/* PatternInfo                                                                */
/* -------------------------------------------------------------------------- */

code! {
    clause_recursive_code, clause_recursive_of, ClauseRecursive, "ClauseRecursive",
    ClauseRecursive::YesRecursive => 0, ClauseRecursive::YesRecursive,
    ClauseRecursive::NotRecursive => 1, ClauseRecursive::NotRecursive,
    ClauseRecursive::MaybeRecursive => 2, ClauseRecursive::MaybeRecursive,
}

/// `PatOrigin`.
///
/// Two of its ten variants carry a name suggestion, so this is written out
/// rather than generated by `code!`; the match is still exhaustive with no
/// wildcard, so a variant added upstream is a compile error here.
pub fn enc_pat_origin(w: &mut Writer, o: &PatOrigin, mut sym: impl FnMut(Symbol) -> u32) {
    match o {
        PatOrigin::PatOSystem => w.u8(0),
        PatOrigin::PatOSplit => w.u8(1),
        PatOrigin::PatOSplitArg(s) => {
            w.u8(2);
            w.uvar(u64::from(sym(*s)));
        }
        PatOrigin::PatOVar(s) => {
            w.u8(3);
            w.uvar(u64::from(sym(*s)));
        }
        PatOrigin::PatODot => w.u8(4),
        PatOrigin::PatOWild => w.u8(5),
        PatOrigin::PatOCon => w.u8(6),
        PatOrigin::PatORec => w.u8(7),
        PatOrigin::PatOLit => w.u8(8),
        PatOrigin::PatOAbsurd => w.u8(9),
    }
}

pub fn dec_pat_origin(
    r: &mut Reader<'_>,
    mut sym: impl FnMut(u32) -> Result<Symbol>,
) -> Result<PatOrigin> {
    Ok(match r.u8()? {
        0 => PatOrigin::PatOSystem,
        1 => PatOrigin::PatOSplit,
        2 => PatOrigin::PatOSplitArg(sym(r.uvar32()?)?),
        3 => PatOrigin::PatOVar(sym(r.uvar32()?)?),
        4 => PatOrigin::PatODot,
        5 => PatOrigin::PatOWild,
        6 => PatOrigin::PatOCon,
        7 => PatOrigin::PatORec,
        8 => PatOrigin::PatOLit,
        9 => PatOrigin::PatOAbsurd,
        t => {
            return Err(Error::BadTag {
                what: "PatOrigin",
                tag: u32::from(t),
            })
        }
    })
}

/// `PatternInfo`, for [`SectionKind::ARENA_PATTERN_INFOS`].
///
/// [`SectionKind::ARENA_PATTERN_INFOS`]: super::section::SectionKind::ARENA_PATTERN_INFOS
pub fn enc_pattern_info(w: &mut Writer, p: &PatternInfo, mut sym: impl FnMut(Symbol) -> u32) {
    enc_pat_origin(w, &p.origin, &mut sym);
    w.uvar(p.as_names.len() as u64);
    for s in &p.as_names {
        w.uvar(u64::from(sym(*s)));
    }
}

pub fn dec_pattern_info(
    r: &mut Reader<'_>,
    mut sym: impl FnMut(u32) -> Result<Symbol>,
) -> Result<PatternInfo> {
    let origin = dec_pat_origin(r, &mut sym)?;
    let n = r.seq_len()?;
    let mut as_names = Vec::new();
    as_names.try_reserve(n).map_err(|_| Error::OutOfMemory)?;
    for _ in 0..n {
        as_names.push(sym(r.uvar32()?)?);
    }
    Ok(PatternInfo { origin, as_names })
}

/// `NamedName = WithOrigin (Ranged ArgName)`, the name of a named domain
/// (`{x = …}` arguments, `∀ n → {{_ : C n}}`).  The range is dropped, as for
/// every other range in the format (`SHAPE_STRING`'s `ranges=dropped`).
pub fn enc_named_name(w: &mut Writer, n: &agda_syntax::common::NamedName) {
    w.u8(origin_code(n.origin));
    w.str(n.thing.thing.as_str());
}

pub fn dec_named_name(r: &mut Reader<'_>) -> Result<agda_syntax::common::NamedName> {
    let origin = origin_of(r.u8()?)?;
    let s = r.str()?;
    Ok(WithOrigin {
        origin,
        thing: Ranged {
            range: Range::None,
            thing: agda_utils::intern(s),
        },
    })
}

//! `Agda.TypeChecking.Primitive`: the `primitiveFunctions` table.
//!
//! Upstream:
//!
//! ```haskell
//! primitiveFunctions :: Map PrimitiveId (TCM (Maybe Type, PrimFun))
//! ```
//!
//! `Nothing` for the type means *trusted*: the primitive's type is taken from
//! the `primitive` declaration in the Agda source.  `Just t` means Haskell
//! supplies the type and `checkPrimitive` checks the declaration against it.
//!
//! # The three answers, and why there are three
//!
//! A lookup here has three outcomes, and collapsing any two of them would be a
//! soundness-relevant change:
//!
//! 1. **Ported.**  [`lookup_primitive_function_q`] returns the type and arity
//!    and `checkPrimitive` proceeds exactly as upstream does.
//! 2. **Upstream has it, this port does not.**  [`TCErr::NotImplemented`], i.e.
//!    exit 86.  It must *not* be `NoSuchPrimitiveFunction`: that is a claim
//!    about the user's program ("there is no such primitive"), and it is false.
//!    Reporting it would turn a gap in this port into a confident rejection of
//!    a correct file.
//! 3. **Upstream does not have it either.**  `NoSuchPrimitiveFunction`, exit
//!    42, which is what upstream says.
//!
//! [`UPSTREAM_PRIMITIVES`] is what separates 2 from 3, transcribed from
//! `primitiveFunctions`' key list.  It is the only reason that list is here.
//!
//! # Deviation from the Haskell original
//!
//! `PrimFun` upstream carries `primFunImplementation :: [Arg Term] -> Int ->
//! ReduceM (Reduced MaybeReducedArgs Term)`.  A Rust closure in the signature
//! would have to be `Box<dyn Fn>` inside a `Definition`, which is serialised;
//! so the *implementation* is dispatched by [`PrimitiveId`] in
//! [`crate::reduce`] instead, and what a `Definition` stores is the id.  The
//! table below is therefore `PrimitiveId -> (Maybe Type, Arity, [Occurrence])`
//! and the bodies live in [`crate::primitive::cubical`].

pub mod build;
pub mod cubical;

use crate::monad::base::{
    CheckpointId, ContextId, RangeId, Tc, TCErr, TypeError, TypeErrorData, TCM,
};
use crate::syntax_internal::Type;
use agda_syntax::builtin::PrimitiveId;
use crate::positivity::occurrence::Occurrence;

/// The `TypeError` constructors this module raises.  Same shape as
/// `rules/builtin.rs`'s: a `GenericError` carrying the upstream name, because
/// the message catalogue is keyed by `(ErrorName, Dialect)` and the renderer,
/// not the raiser, decides the prose.
pub(crate) fn type_error(name: &str, msg: String) -> TCErr {
    TCErr::TypeError(Box::new(TypeErrorData {
        call: None,
        range: RangeId::NONE,
        context: ContextId::EMPTY,
        checkpoint: CheckpointId::ROOT,
        kind: TypeError::GenericError(format!("{name}: {msg}").into_boxed_str()),
    }))
}

/// `NoSuchPrimitiveFunction s`.
pub fn no_such_primitive_function(s: &str) -> TCErr {
    type_error(
        "NoSuchPrimitiveFunction",
        format!("There is no primitive function called {s}"),
    )
}

/// `PrimitiveImpl`: `PrimImpl Type PrimFun`, with the type optional as
/// `primitiveFunctions`' `Maybe Type` is.
pub struct PrimitiveImpl {
    /// `Nothing` = the type is trusted, i.e. taken from the declaration.
    pub ty: Option<Type>,
    /// `primFunArity`.
    pub arity: u32,
    /// `primFunArgOccurrences`.
    pub arg_occurrences: Vec<Occurrence>,
}

/// The keys of upstream's `primitiveFunctions`, transcribed from
/// `TypeChecking/Primitive.hs:860`.
///
/// **This list is about error attribution, not about behaviour.**  See the
/// module header: it is what lets a primitive this port has not got report
/// "unimplemented" rather than "no such primitive".  Adding a name here without
/// adding it to [`primitive_impl`] is therefore safe; *removing* one is not.
#[must_use]
pub fn is_upstream_primitive(p: PrimitiveId) -> bool {
    use PrimitiveId as P;
    matches!(
        p,
        // -- Nat ----------------------------------------------------------
        P::PrimNatPlus
            | P::PrimNatMinus
            | P::PrimNatTimes
            | P::PrimNatDivSucAux
            | P::PrimNatModSucAux
            | P::PrimNatEquality
            | P::PrimNatLess
            | P::PrimShowNat
            // -- Word64 ---------------------------------------------------
            | P::PrimWord64ToNat
            | P::PrimWord64FromNat
            | P::PrimWord64ToNatInjective
            // -- Level ----------------------------------------------------
            | P::PrimLevelZero
            | P::PrimLevelSuc
            | P::PrimLevelMax
            // -- Float ----------------------------------------------------
            | P::PrimFloatEquality
            | P::PrimFloatInequality
            | P::PrimFloatLess
            | P::PrimFloatIsInfinite
            | P::PrimFloatIsNaN
            | P::PrimFloatIsNegativeZero
            | P::PrimFloatIsSafeInteger
            | P::PrimFloatToWord64
            | P::PrimFloatToWord64Injective
            | P::PrimNatToFloat
            | P::PrimIntToFloat
            | P::PrimFloatRound
            | P::PrimFloatFloor
            | P::PrimFloatCeiling
            | P::PrimFloatToRatio
            | P::PrimRatioToFloat
            | P::PrimFloatDecode
            | P::PrimFloatEncode
            | P::PrimShowFloat
            | P::PrimFloatPlus
            | P::PrimFloatMinus
            | P::PrimFloatTimes
            | P::PrimFloatNegate
            | P::PrimFloatDiv
            | P::PrimFloatPow
            | P::PrimFloatSqrt
            | P::PrimFloatExp
            | P::PrimFloatLog
            | P::PrimFloatSin
            | P::PrimFloatCos
            | P::PrimFloatTan
            | P::PrimFloatASin
            | P::PrimFloatACos
            | P::PrimFloatATan
            | P::PrimFloatATan2
            | P::PrimFloatSinh
            | P::PrimFloatCosh
            | P::PrimFloatTanh
            | P::PrimFloatASinh
            | P::PrimFloatACosh
            | P::PrimFloatATanh
            // -- Char -----------------------------------------------------
            | P::PrimCharEquality
            | P::PrimIsLower
            | P::PrimIsDigit
            | P::PrimIsAlpha
            | P::PrimIsSpace
            | P::PrimIsAscii
            | P::PrimIsLatin1
            | P::PrimIsPrint
            | P::PrimIsHexDigit
            | P::PrimToUpper
            | P::PrimToLower
            | P::PrimCharToNat
            | P::PrimCharToNatInjective
            | P::PrimNatToChar
            | P::PrimShowChar
            // -- String ---------------------------------------------------
            | P::PrimStringToList
            | P::PrimStringToListInjective
            | P::PrimStringFromList
            | P::PrimStringFromListInjective
            | P::PrimStringAppend
            | P::PrimStringEquality
            | P::PrimShowString
            | P::PrimStringUncons
            // -- Equality / force ----------------------------------------
            | P::PrimEraseEquality
            | P::PrimForce
            | P::PrimForceLemma
            // -- Reflection ----------------------------------------------
            | P::PrimQNameEquality
            | P::PrimQNameLess
            | P::PrimShowQName
            | P::PrimQNameFixity
            | P::PrimQNameToWord64s
            | P::PrimQNameToWord64sInjective
            | P::PrimMetaEquality
            | P::PrimMetaLess
            | P::PrimShowMeta
            | P::PrimMetaToNat
            | P::PrimMetaToNatInjective
            // -- Cubical ---------------------------------------------------
            | P::PrimIMin
            | P::PrimIMax
            | P::PrimINeg
            | P::PrimPOr
            | P::PrimComp
            | P::PrimTrans
            | P::PrimHComp
            | P::PrimPartial
            | P::PrimPartialP
            | P::PrimGlue
            | P::Prim_glue
            | P::Prim_unglue
            | P::PrimFaceForall
            | P::PrimSubOut
            | P::Prim_glueU
            | P::Prim_unglueU
            | P::PrimLockUniv
    )
}

/// `builtinPrimitives` in `checkPrimitive`: "Certain 'primitive' functions are
/// BUILTIN rather than primitive."  Declaring one of these with a `primitive`
/// block is `NoSuchPrimitiveFunction`.
#[must_use]
pub fn is_builtin_not_primitive(p: PrimitiveId) -> bool {
    use PrimitiveId as P;
    matches!(
        p,
        P::PrimNatPlus
            | P::PrimNatMinus
            | P::PrimNatTimes
            | P::PrimNatDivSucAux
            | P::PrimNatModSucAux
            | P::PrimNatEquality
            | P::PrimNatLess
            | P::PrimLevelZero
            | P::PrimLevelSuc
            | P::PrimLevelMax
    )
}

/// Does this port have a reduction *rule* for the primitive, once it is
/// declared?
///
/// A `false` here is the promise the module header makes: a primitive that is
/// declared but does not compute must *refuse* when a reduction needs it
/// (`reduce.rs` raises [`TCErr::NotImplemented`]), never reduce to something
/// approximate.  `transp` or `hcomp` computing the wrong face is a wrong
/// accept, and the whole point of the cubical machinery is that it computes.
///
/// # `true` does not mean "all of it"
///
/// For the three Kan operations it means "**this port has at least the `φ = i1`
/// equation, and refuses the rest inside `step_prim`**".  The refusal has
/// simply moved one level in: it is no longer at the head of `step_prim` but
/// in the `_` arm of each operation's case, with the same
/// [`TCErr::NotImplemented`] and the same message.  Nothing became
/// approximate; [`crate::reduce`]'s arms say exactly which equation is ported
/// and why the others cannot be done piecemeal.
///
/// Splitting this into "computes fully" and "computes partially" would add a
/// predicate with no reader: the only caller is `reduce.rs`'s `primitive_of`,
/// which asks "is there anything here to run", and `step_prim`, which then
/// decides per case.
#[must_use]
pub fn computes(p: PrimitiveId) -> bool {
    use PrimitiveId as P;
    matches!(
        p,
        // The interval lattice: `primIBin` and De Morgan, ported verbatim.
        P::PrimIMin | P::PrimIMax | P::PrimINeg
        // The face-lattice disjunction and the two `Partial` type formers,
        // which are arity-0 unfoldings to a fixed lambda.
            | P::PrimPOr | P::PrimPartial | P::PrimPartialP
        // The `φ = i1` face of `primTransHComp` and `primComp`'s
        // short-circuit, and nothing else of either.  See the doc above.
            | P::PrimTrans | P::PrimHComp | P::PrimComp
        // `primSubOut'`, **in full**: both of its equations are ported, so
        // this one is not a partial answer.
            | P::PrimSubOut
    )
}

/// `lookupPossiblyTrustedPrimitiveFunction`.
pub fn lookup_possibly_trusted_primitive_function(
    tc: &mut Tc<'_>,
    p: PrimitiveId,
) -> TCM<PrimitiveImpl> {
    if let Some(i) = primitive_impl(tc, p)? {
        return Ok(i);
    }
    if is_upstream_primitive(p) {
        // Case 2 of the module header.  The message names the primitive so a
        // census bucket is one primitive wide.
        return Err(not_ported(p));
    }
    Err(no_such_primitive_function(p.as_str()))
}

/// The `unimplemented` for a primitive upstream has and this port does not.
fn not_ported(p: PrimitiveId) -> TCErr {
    // `PrimitiveId` is a small closed enum, so the `&'static str` that
    // `TCErr::NotImplemented` requires can come off a match rather than a
    // leaked `format!`.
    TCErr::NotImplemented(match p {
        PrimitiveId::PrimGlue => {
            "primitive primGlue (TypeChecking/Primitive/Cubical/Glue.hs is not ported)"
        }
        PrimitiveId::Prim_glue => {
            "primitive prim^glue (TypeChecking/Primitive/Cubical/Glue.hs is not ported)"
        }
        PrimitiveId::Prim_unglue => {
            "primitive prim^unglue (TypeChecking/Primitive/Cubical/Glue.hs is not ported)"
        }
        PrimitiveId::Prim_glueU => {
            "primitive prim^glueU (TypeChecking/Primitive/Cubical/HCompU.hs is not ported)"
        }
        PrimitiveId::Prim_unglueU => {
            "primitive prim^unglueU (TypeChecking/Primitive/Cubical/HCompU.hs is not ported)"
        }
        PrimitiveId::PrimFaceForall => {
            "primitive primFaceForall (TypeChecking/Primitive/Cubical.hs primFaceForall')"
        }
        PrimitiveId::PrimLockUniv => "primitive primLockUniv",
        // `PrimitiveId::as_str` is already `&'static str` — the primitive's own
        // Agda name — so a census bucket is one primitive wide without a
        // per-primitive string here.  The arms above earn their keep by saying
        // *which upstream module* would have to be ported; for the rest the
        // name is the whole of the answer.
        _ => p.as_str(),
    })
}

/// `lookupPrimitiveFunctionQ`:
///
/// ```haskell
/// lookupPrimitiveFunctionQ q = do
///   let s = prettyShow (nameCanonical $ qnameName q)
///   case primitiveById s of
///     Nothing -> typeError $ NoSuchPrimitiveFunction s
///     Just s -> do
///       (t, pf) <- lookupPossiblyTrustedPrimitiveFunction s
///       return (s, t, pf { primFunName = q })
/// ```
pub fn lookup_primitive_function_q(
    tc: &mut Tc<'_>,
    s: &str,
) -> TCM<(PrimitiveId, PrimitiveImpl)> {
    let Some(p) = PrimitiveId::by_id(s) else {
        return Err(no_such_primitive_function(s));
    };
    let i = lookup_possibly_trusted_primitive_function(tc, p)?;
    Ok((p, i))
}

/// The ported half of `primitiveFunctions`.  `Ok(None)` means "not in this
/// port's table"; the caller decides whether that is case 2 or case 3.
fn primitive_impl(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<Option<PrimitiveImpl>> {
    use PrimitiveId as P;
    Ok(Some(match p {
        P::PrimIMin => cubical::prim_imin(tc)?,
        P::PrimIMax => cubical::prim_imax(tc)?,
        P::PrimINeg => cubical::prim_ineg(tc)?,
        P::PrimPOr => cubical::prim_por(tc)?,
        P::PrimPartial => cubical::prim_partial(tc)?,
        P::PrimPartialP => cubical::prim_partial_p(tc)?,
        P::PrimTrans => cubical::prim_trans(tc)?,
        P::PrimHComp => cubical::prim_hcomp(tc)?,
        P::PrimComp => cubical::prim_comp(tc)?,
        P::PrimSubOut => cubical::prim_sub_out(tc)?,
        _ => return Ok(None),
    }))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The ten names `checkPrimitive` rejects outright are exactly upstream's
    /// `builtinPrimitives` list, and every one of them is also an upstream
    /// primitive — which is why the `builtinPrimitives` check has to come
    /// *first* in `checkPrimitive`, before the table lookup.
    #[test]
    fn builtin_primitives_are_all_upstream_primitives() {
        for p in [
            PrimitiveId::PrimNatPlus,
            PrimitiveId::PrimNatMinus,
            PrimitiveId::PrimNatTimes,
            PrimitiveId::PrimNatDivSucAux,
            PrimitiveId::PrimNatModSucAux,
            PrimitiveId::PrimNatEquality,
            PrimitiveId::PrimNatLess,
            PrimitiveId::PrimLevelZero,
            PrimitiveId::PrimLevelSuc,
            PrimitiveId::PrimLevelMax,
        ] {
            assert!(is_builtin_not_primitive(p), "{p:?}");
            assert!(is_upstream_primitive(p), "{p:?}");
        }
    }

    /// Everything this port computes must also be something it can declare.
    #[test]
    fn computing_implies_upstream() {
        for p in PrimitiveId::ALL {
            if computes(*p) {
                assert!(is_upstream_primitive(*p), "{p:?}");
            }
        }
    }

    /// The Kan operations are declarable, and what they have is the `φ = i1`
    /// face and nothing else.
    ///
    /// This test used to assert `!computes(p)`.  It now asserts the weaker
    /// thing that is still true and still the point: whatever `computes` says,
    /// every one of the three is in `reduce.rs`'s `must_refuse_rather_than_stick`
    /// set, so a reduction that needs an equation this port has not got gets
    /// [`TCErr::NotImplemented`] and never a `NoReduction` that the conversion
    /// checker would then treat as a neutral.  A `transp` that reduces to the
    /// wrong face is the wrong accept this whole module is arranged to
    /// prevent, and it is the `_` arm of each case in `step_prim` that
    /// prevents it.
    #[test]
    fn kan_operations_refuse_rather_than_approximate() {
        for p in [
            PrimitiveId::PrimTrans,
            PrimitiveId::PrimHComp,
            PrimitiveId::PrimComp,
        ] {
            assert!(is_upstream_primitive(p), "{p:?}");
            assert!(
                crate::reduce::must_refuse_rather_than_stick(p),
                "{p:?} must refuse rather than go stuck"
            );
        }
    }

    /// The `Glue` family and the two remaining eliminators are untouched: no
    /// equation of any of them is ported, so they refuse at the head.
    #[test]
    fn glue_family_still_refuses_wholesale() {
        for p in [
            PrimitiveId::PrimGlue,
            PrimitiveId::Prim_glue,
            PrimitiveId::Prim_unglue,
            PrimitiveId::Prim_glueU,
            PrimitiveId::Prim_unglueU,
            PrimitiveId::PrimFaceForall,
        ] {
            assert!(is_upstream_primitive(p), "{p:?}");
            assert!(!computes(p), "{p:?} must refuse, not approximate");
            assert!(crate::reduce::must_refuse_rather_than_stick(p), "{p:?}");
        }
    }
}

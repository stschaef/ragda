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
        // `primGlue` and `prim^glue` are ported **in full** — two equations
        // each upstream (`φ = i1` and `NoReduction`), both transcribed — for
        // the same reason `primSubOut` is: a `Glue` type at `φ ≠ i1` genuinely
        // *is* a neutral type former and a `glue t a` genuinely *is* a
        // constructor, so going stuck there is upstream's behaviour and not an
        // approximation of it.
            | P::PrimGlue | P::Prim_glue
        // `prim^unglue` has four equations and three are ported; the two that
        // defer to `doGlueKanOp` refuse from inside their own arm, exactly as
        // the Kan operations do.
            | P::Prim_unglue
        // `Prim_glueU` and `Prim_unglueU` are **not** here, and that is not a
        // claim about their reductions — `reduce.rs` has those arms too, and
        // they are as complete as `prim^glue`'s and `prim^unglue`'s.  It is
        // that neither can be *declared*: see `cubical::hcompu`'s header for
        // the measurement.  Since `primitive_impl` refuses them, no reduction
        // can reach their arms, and listing them here would make `computes`
        // say something this port cannot do.
        // `primFaceForall'`, **in full**: all four of its equations, including
        // `toFaceMapsPrim`, which `decomposeInterval` already supplies.
            | P::PrimFaceForall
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
    // Four arms that used to stand here — `primGlue`, `prim^glue`,
    // `prim^unglue` and `primFaceForall` — are gone because `primitive_impl`
    // now answers for all four, so none of them could reach this function.  A
    // dead arm here is worse than no arm: it reads as a live refusal and would
    // have to be disbelieved by anyone auditing what this port declines to
    // declare.
    //
    // The two that remain are *live*, and their messages say what is actually
    // missing: not the transcription (which is in `cubical::hcompu`) but a
    // match between it and the declaration it was transcribed from.
    TCErr::NotImplemented(match p {
        PrimitiveId::Prim_glueU => {
            "primitive prim^glueU (its type is ported, in \
             primitive/cubical/hcompu.rs, and checkPrimitive does not match it \
             against Agda/Builtin/Cubical/HCompU.agda's own declaration; that \
             module's header has the measurement)"
        }
        PrimitiveId::Prim_unglueU => {
            "primitive prim^unglueU (its type is ported, in \
             primitive/cubical/hcompu.rs, and checkPrimitive does not match it \
             against Agda/Builtin/Cubical/HCompU.agda's own declaration; that \
             module's header has the measurement)"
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
        P::PrimGlue => cubical::glue::prim_glue(tc)?,
        P::Prim_glue => cubical::glue::prim_glue_intro(tc)?,
        P::Prim_unglue => cubical::glue::prim_unglue(tc)?,
        // `Prim_glueU` and `Prim_unglueU` are deliberately **absent**:
        // `cubical::hcompu` has their types, transcribed, and its header
        // records the measurement that keeps them out of this table.  They fall
        // through to `not_ported`, which is where they were before.
        P::PrimFaceForall => cubical::prim_face_forall(tc)?,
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

    /// The `Glue` family is declarable and every one of the six has at least
    /// one ported equation, so none of them refuses *at the head* any more.
    ///
    /// This test used to be `glue_family_still_refuses_wholesale` and asserted
    /// the exact opposite.  What survives the change is the part that was ever
    /// load-bearing: the family's refusals have **moved inwards**, from the
    /// head of `step_prim` into the two `prim^unglue`/`prim^unglueU` arms that
    /// would otherwise have to call `doGlueKanOp`, and dropping out of
    /// `must_refuse_rather_than_stick` is what that move *is*.  It is not a
    /// relaxation: the set never meant "cubical", it meant "a stuck term here
    /// would be an approximation of an answer we owe", and for a `Glue` type at
    /// `φ ≠ i1` there is no such answer.
    #[test]
    fn glue_family_is_declarable_and_computes() {
        for p in [
            PrimitiveId::PrimGlue,
            PrimitiveId::Prim_glue,
            PrimitiveId::Prim_unglue,
            PrimitiveId::PrimFaceForall,
        ] {
            assert!(is_upstream_primitive(p), "{p:?}");
            assert!(computes(p), "{p:?} has ported equations");
            assert!(
                !crate::reduce::must_refuse_rather_than_stick(p),
                "{p:?} refuses from inside its own arm, not at the head"
            );
        }
    }

    /// The two `hcomp`-in-a-universe forms are **withheld**, and this is the
    /// assertion that says so out loud rather than leaving it to be inferred
    /// from a missing line in a `matches!`.
    ///
    /// `cubical::hcompu` has both of their types and `reduce.rs` has both of
    /// their arms; what it does not have is a `checkPrimitive` that can match
    /// the first against `Agda/Builtin/Cubical/HCompU.agda`'s own declaration.
    /// So they must refuse at declaration — the honest 86 — rather than be
    /// registered and fail at 42 with a message that blames the program.
    /// `hcompu`'s header carries the measurement and what flips them on.
    #[test]
    fn hcomp_universe_forms_are_withheld() {
        for p in [PrimitiveId::Prim_glueU, PrimitiveId::Prim_unglueU] {
            assert!(is_upstream_primitive(p), "{p:?}");
            assert!(!computes(p), "{p:?} is withheld, see cubical::hcompu");
            assert!(
                !crate::reduce::must_refuse_rather_than_stick(p),
                "{p:?} is refused by primitive_impl, so no reduction reaches it"
            );
        }
    }

    /// Everything `computes` claims, `reduce.rs` must be able to *enter*: a
    /// primitive with a ported equation and no arity would fire at zero
    /// arguments and then index a spine that is not there.
    ///
    /// This catches the one mistake this file can make silently.  `prim_arity`
    /// has a `_ => 0` fallback, so forgetting to add a primitive to it does not
    /// fail to compile; it makes `enter_prim` accept an empty spine and the
    /// arm's first `spine[idx]` panic.  Every arity below is upstream's
    /// `primFun __IMPOSSIBLE__ n` at the corresponding `primFoo'`.
    #[test]
    fn everything_that_computes_has_an_arity() {
        use PrimitiveId as P;
        for (p, n) in [
            (P::PrimIMin, 2),
            (P::PrimIMax, 2),
            (P::PrimINeg, 1),
            (P::PrimPOr, 6),
            (P::PrimPartial, 0),
            (P::PrimPartialP, 0),
            (P::PrimTrans, 4),
            (P::PrimHComp, 5),
            (P::PrimComp, 5),
            (P::PrimSubOut, 5),
            (P::PrimGlue, 6),
            (P::Prim_glue, 8),
            (P::Prim_unglue, 7),


            (P::PrimFaceForall, 1),
        ] {
            assert!(computes(p), "{p:?}");
            assert_eq!(crate::reduce::prim_arity(p), n, "{p:?}");
        }
        // And nothing that computes is missing from the list above.
        for p in PrimitiveId::ALL {
            if computes(*p) {
                assert!(
                    [
                        P::PrimIMin,
                        P::PrimIMax,
                        P::PrimINeg,
                        P::PrimPOr,
                        P::PrimPartial,
                        P::PrimPartialP,
                        P::PrimTrans,
                        P::PrimHComp,
                        P::PrimComp,
                        P::PrimSubOut,
                        P::PrimGlue,
                        P::Prim_glue,
                        P::Prim_unglue,


                        P::PrimFaceForall,
                    ]
                    .contains(p),
                    "{p:?} computes but has no checked arity"
                );
            }
        }
    }
}

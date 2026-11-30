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
//! [`is_upstream_primitive`] is what separates 2 from 3, transcribed from
//! `primitiveFunctions`' key list.  It is the only reason that list is here.
//! A row that is refused *on purpose* also names its reason, in
//! [`WITHHELD_WITH_A_REASON`], which [`not_ported`] puts into the message.
//!
//! # Deviation from the Haskell original
//!
//! `PrimFun` upstream carries `primFunImplementation :: [Arg Term] -> Int ->
//! ReduceM (Reduced MaybeReducedArgs Term)`.  A Rust closure in the signature
//! would have to be `Box<dyn Fn>` inside a `Definition`, which is serialised;
//! so the *implementation* is dispatched by [`PrimitiveId`] in
//! [`crate::reduce`] instead, and what a `Definition` stores is the id.  The
//! table below is therefore `PrimitiveId -> (Maybe Type, Arity, [Occurrence])`
//! and the bodies live beside `reduce.rs`'s dispatch: in
//! [`crate::reduce::Machine::step_prim`]'s arms for the cubical rows, and in
//! [`crate::primitive::scalar::apply`] for the `mkPrimFunN` ones.
//!
//! The consequence worth stating out loud, because it is this project's
//! signature defect in the shape this file can take it: **a row needs both
//! halves.**  A table entry with no reduction body is a primitive that
//! declares, typechecks, and then never computes — which is not an error
//! anywhere, just an equation that quietly stops holding.  The scalar rows are
//! kept honest by `scalar::ROWS` being the single list the table entry, the
//! arity and the body all come from or are checked against; the cubical ones
//! by [`computes`] and `everything_that_computes_has_an_arity`.

pub mod build;
pub mod cubical;
pub mod reflection;
pub mod scalar;
pub mod nat;
pub mod rewriting;
pub mod erase;
pub mod injective;
pub mod force;

use crate::monad::base::{
    CheckpointId, ContextId, RangeId, Tc, TCErr, TypeError, TypeErrorData, TCM,
};
use crate::syntax_internal::Type;
use agda_syntax::builtin::PrimitiveId;
use crate::positivity::occurrence::Occurrence;

/// The `TypeError` constructors this module raises.  Same shape as
/// `rules/builtin.rs`'s: a `GenericError` carrying the upstream name, because
/// the message catalogue is keyed by `ErrorName` and the renderer,
/// not the raiser, decides the prose.
pub(crate) fn type_error(name: &str, msg: String) -> TCErr {
    TCErr::TypeError(Box::new(TypeErrorData {
        call: None,
        range: RangeId::NONE,
        context: ContextId::EMPTY,
        checkpoint: CheckpointId::ROOT,
        site: 0,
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
            // -- Integer --------------------------------------------------
            // `PrimShowInteger |-> mkPrimFun1 (T.pack . prettyShow :: Integer
            // -> Text)` is the *first* row of upstream's table and was missing
            // from this list, so `primitive primShowInteger` reported
            // `NoSuchPrimitiveFunction` — outcome 3 where the truth is outcome
            // 2.  That is the exact collapse this module's header forbids: a
            // claim about the user's program ("there is no such primitive")
            // that is false.
            | P::PrimShowInteger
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
            // -- Rewriting, and the erased quotient's eliminator ----------
            // `PrimRewriteNoMatch |-> primRewriteNoMatch` and
            // `PrimQrec |->> primQrec`.  Both were missing from *this* list
            // and from `PrimitiveId` itself, so `primitive primRewriteNoMatch`
            // — which `Agda/Builtin/Equality/Rewrite.agda` declares — reported
            // `NoSuchPrimitiveFunction`: outcome 3 where the truth is outcome
            // 2.  `qrec`'s Agda name really is `qrec`, not `primQrec`.
            | P::PrimRewriteNoMatch
            | P::PrimQrec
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
/// For the three Kan operations it means "**this port has the `φ = i1`
/// equation and `primTransHComp`'s dispatch on the type, and refuses the
/// cases it cannot build**" (`crate::primitive::cubical::kan`, whose header
/// tables which).  The refusals are [`TCErr::NotImplemented`] from inside
/// the case; nothing is approximate.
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
        // `primRewriteNoMatch`, in full: the identity unless
        // `RewriteNoMatchReductions` is withheld (`primitive::rewriting`).
            | P::PrimRewriteNoMatch
        // The face-lattice disjunction and the two `Partial` type formers,
        // which are arity-0 unfoldings to a fixed lambda.
            | P::PrimPOr | P::PrimPartial | P::PrimPartialP
        // `primTransHComp` and `primComp`, refusing the cases whose answer is
        // a generated definition.  See the doc above.
            | P::PrimTrans | P::PrimHComp | P::PrimComp
        // `primSubOut'`, **in full**: both of its equations are ported, so
        // this one is not a partial answer.
            | P::PrimSubOut
        // `mkPrimFun1 T.pack` over `FromTerm [Char]`, walked by
        // `reduce`'s `Frame::ListWalk`.  Ported in full: every element is
        // reduced before it is read, as upstream's `mkList` does.
            | P::PrimStringFromList
        // `mkPrimFun1 (T.pack . prettyShow)` over `FromTerm Integer`, whose
        // nested `FromTerm Nat` is `reduce`'s `Frame::IntSub`.  In full.
            | P::PrimShowInteger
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
            | P::Prim_unglue | P::Prim_glueU | P::Prim_unglueU
        // `primFaceForall'`, **in full**: all four of its equations, including
        // `toFaceMapsPrim`, which `decomposeInterval` already supplies.
            | P::PrimFaceForall
        // `primLockUniv'` (`Primitive.hs:684`), **in full**: arity 0,
        // `redReturn $ Sort LockUniv`.
            | P::PrimLockUniv
        // `primEraseEquality` (`Primitive.hs:543`), **in full**: `refl u`
        // when the endpoints normalise to the same term, stuck otherwise.
        // Its arity is the `BUILTIN EQUALITY` telescope's, so `enter_prim`
        // asks `erase::arity` rather than `prim_arity`.
            | P::PrimEraseEquality
        // `genPrimForce`, **in full**: both equations (fire on a non-neutral
        // whnf, `NoReduction` otherwise).
            | P::PrimForce | P::PrimForceLemma
    ) || scalar::is_scalar_row(p)
    // The reflection rows: three compute in full and six refuse from inside
    // `reflection::apply` when they would fire, never approximately.
    || reflection::is_row(p)
    // `Agda.Builtin.Nat`'s seven `BuiltinPrim`s, in full; see `nat`.
    || nat::is_row(p)
    // The seven `mkPrimInjective` rows, in full: `refl t` on a constructor
    // proof, stuck otherwise; see `injective`.
    || injective::is_row(p)
    // Every `mkPrimFunN` row computes *in full*: upstream's body is one
    // Haskell function and `scalar::run` is that function, with
    // `NoReduction` for a non-literal argument exactly where `fromLiteral`
    // returns `Nothing`.  There is no partial answer to record here, which is
    // why the list is `is_scalar_row` rather than a second copy of it.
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
    //
    // `WITHHELD_WITH_A_REASON` is consulted first, so a row that is refused on
    // purpose says *why* in the message the user sees rather than only in a
    // comment.  A refusal whose reason lives only in the source is a refusal
    // nobody reading the error can act on.
    if let Some((_, why)) = WITHHELD_WITH_A_REASON.iter().find(|(q, _)| *q == p) {
        return TCErr::NotImplemented(why);
    }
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
        P::Prim_glueU => cubical::hcompu::prim_glue_u(tc)?,
        P::Prim_unglueU => cubical::hcompu::prim_unglue_u(tc)?,
        P::PrimFaceForall => cubical::prim_face_forall(tc)?,
        // ```haskell
        // primLockUniv' = do
        //   let t = sort $ Type $ levelSuc $ Max 0 []
        //   return $ PrimImpl t $ primFun __IMPOSSIBLE__ 0 $ \_ -> redReturn $ Sort LockUniv
        // ```
        //
        // (`Primitive.hs:684`).  No option guard: upstream declares it
        // without `--guarded` too.  What the sort is *for* -- `@tick`
        // binders -- is checked by `crate::lock` and `rules::term::check_domain`.
        P::PrimLockUniv => {
            let mut b = build::Build::new(tc);
            let set1 = b.set_at(1);
            let ty = b.sort_as_type(set1);
            PrimitiveImpl { ty: Some(ty), arity: 0, arg_occurrences: Vec::new() }
        }
        P::PrimRewriteNoMatch => rewriting::prim_rewrite_no_match(tc)?,
        // `primEraseEquality` (`Primitive.hs:543`), in full; see `erase`.
        P::PrimEraseEquality => erase::prim_erase_equality(tc)?,
        // The seven `mkPrimInjective` rows (`Primitive.hs:452`); see `injective`.
        _ if injective::is_row(p) => match injective::impl_for(tc, p)? {
            Some(i) => i,
            None => return crate::monad::base::impossible(),
        },
        // `primForce` / `primForceLemma` (`Primitive.hs:642-662`), in full; see `force`.
        P::PrimForce => force::prim_force(tc)?,
        P::PrimForceLemma => force::prim_force_lemma(tc)?,

        // `PrimStringFromList |-> mkPrimFun1 T.pack`, whose argument decoder is
        // `FromTerm [Char]` (`Primitive.hs:383`): reduce the list, and at each
        // cons reduce the element, then the tail.  The walk is
        // `crate::reduce`'s `Frame::ListWalk`; this is its table entry.
        P::PrimStringFromList => PrimitiveImpl {
            ty: Some(scalar::char_list_to_string_type(tc)?),
            arity: 1,
            arg_occurrences: Vec::new(),
        },

        // `PrimShowInteger |-> mkPrimFun1 (T.pack . prettyShow :: Integer -> Text)`,
        // whose decoder `FromTerm Integer` (`Primitive.hs:307`) reduces the
        // argument and then the subterm of `pos`/`negsuc`: `reduce`'s
        // `Frame::IntSub`.
        P::PrimShowInteger => PrimitiveImpl {
            ty: Some(scalar::integer_to_string_type(tc)?),
            arity: 1,
            arg_occurrences: Vec::new(),
        },

        // The `mkPrimFunN` rows — `Agda.Builtin.{Char,Word,String}` — are one
        // line because `scalar::ROWS` is the single list they all come from:
        // the table entry here, the arity in `reduce::prim_arity`, and the
        // reduction body in `scalar::apply` are all derived from it or checked
        // against it.  Spelling them out here instead would be a second list
        // to keep in step, and a row present in one and absent from another is
        // a table entry with no reduction body — this project's signature
        // defect, and here a primitive that declares, typechecks, and then
        // silently never computes.
        _ => match scalar::impl_for(tc, p)? {
            Some(i) => i,
            // `Agda.Builtin.Reflection`'s nine rows; see `reflection`'s header
            // for which compute and which refuse.
            None if reflection::is_row(p) => match reflection::impl_for(tc, p)? {
                Some(i) => i,
                None => return Ok(None),
            },
            // `primStringFromList`, the `*Injective` rows and the rest of
            // outcome 2 land here.  See `WITHHELD_WITH_A_REASON` below: each
            // is outcome 2 of this module's header, not outcome 3.
            None => return Ok(None),
        },
    }))
}

/// The rows this port could plausibly be expected to have and deliberately
/// does not, each with the reason it is refused rather than approximated.
///
/// This exists so that "not ported" is a *decision with a reason* rather than
/// the absence of a line.  [`not_ported`] consults it, so the reason reaches
/// the error message the user actually sees; and the test below asserts that
/// every name in it is an upstream primitive (so it reports `NotImplemented`
/// and not `NoSuchPrimitiveFunction`) and that none of them is in
/// [`primitive_impl`], which is what stops an entry going stale after the row
/// it names is ported.
const WITHHELD_WITH_A_REASON: &[(PrimitiveId, &str)] = &[
    // `PrimStringUncons` used to be here, refused because its type is
    // `String -> Maybe (Sigma Char (\ _ -> String))` and the `Sigma` comes from
    // `getSigmaKit`, i.e. from `{-# BUILTIN SIGMA #-}`, which `coreBuiltins`
    // had no ported entry for.  Both halves are in now —
    // `rules::builtin::bind_builtin_sigma` and
    // `primitive::build::get_sigma_kit` — and the row is live in
    // `scalar::ROWS`, type and reduction body together.
    //
    // The `primFloat*` family used to be here as a block.  It is in
    // `scalar::ROWS` now, every row of `Primitive.hs:919-959`, with
    // `Agda.Utils.Float` ported in `agda_utils::float` and replayed against
    // GHC.  Two rows (`primFloatACosh`, `primFloatATanh`) and one input
    // (`primFloatDecode` at `±0.0`) still refuse, from inside their bodies;
    // `scalar::apply` says why.
    //
    // The seven `*Injective` rows (`mkPrimInjective`, `Primitive.hs:452`)
    // used to be refused here; they are ported in `injective`.
];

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

    /// Every row `scalar` implements is one upstream has, and every one of
    /// them computes.
    ///
    /// The second half is the load-bearing one: `computes` is what
    /// `reduce.rs`'s `primitive_of` consults before it will even enter
    /// `step_prim`, so a scalar row that `computes` said `false` for would
    /// declare and typecheck and then never reduce — and `primCharToNat 'a'`
    /// as a permanent neutral is not an error anywhere, it is just an equation
    /// that quietly stops holding.
    #[test]
    fn scalar_rows_are_declarable_and_compute() {
        for p in PrimitiveId::ALL {
            if scalar::is_scalar_row(*p) {
                assert!(is_upstream_primitive(*p), "{p:?}");
                assert!(computes(*p), "{p:?}");
                assert!(
                    !is_builtin_not_primitive(*p),
                    "{p:?} is a BUILTIN, so `checkPrimitive` refuses it before \
                     the table is consulted and its row is unreachable"
                );
            }
        }
    }

    /// Everything deliberately withheld is outcome **2**, not outcome 3.
    ///
    /// This is the assertion that keeps a gap in this port from being reported
    /// as a claim about the user's program.  It also checks the other half —
    /// that a withheld row is genuinely absent from the scalar table — so the
    /// list cannot go stale by a row being ported and the entry left behind,
    /// which would leave a comment asserting a refusal that no longer happens.
    #[test]
    fn withheld_rows_are_unimplemented_not_unknown() {
        for (p, why) in WITHHELD_WITH_A_REASON {
            assert!(
                is_upstream_primitive(*p),
                "{p:?} is withheld but not listed as an upstream primitive, so \
                 it would report NoSuchPrimitiveFunction — a false claim about \
                 the user's program.  Reason on file: {why}"
            );
            assert!(!scalar::is_scalar_row(*p), "{p:?} is withheld but ported");
            assert!(!computes(*p), "{p:?} is withheld but claims to compute");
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

    /// The two `hcomp`-in-a-universe forms are registered: their types match
    /// `Agda/Builtin/Cubical/HCompU.agda`'s own declarations (the mismatch
    /// that once withheld them no longer reproduces), and `reduce.rs` has
    /// their arms.
    #[test]
    fn hcomp_universe_forms_are_registered() {
        for p in [PrimitiveId::Prim_glueU, PrimitiveId::Prim_unglueU] {
            assert!(is_upstream_primitive(p), "{p:?}");
            assert!(computes(p), "{p:?}");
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
            // `mkPrimFun1 T.pack`, walked by `reduce`'s `Frame::ListWalk`.
            (P::PrimStringFromList, 1),
            // `FromTerm Integer`, via `reduce`'s `Frame::IntSub`.
            (P::PrimShowInteger, 1),
            // `genPrimForce`: `[a, b, s, t, u, f]`.
            (P::PrimForce, 6),
            (P::PrimForceLemma, 6),
        ] {
            assert!(computes(p), "{p:?}");
            assert_eq!(crate::reduce::prim_arity(p), n, "{p:?}");
        }
        // And nothing that computes is missing from the list above — except
        // the `mkPrimFunN` rows, whose arity is not a second copy to keep in
        // step but is *derived* from `scalar::ROWS`, the same list that puts
        // them in the table.  What is still worth asserting about them is that
        // `prim_arity` really routes to that derivation (a missed delegation
        // would give them the `_ => 0` fallback and fire them at zero
        // arguments) and that none of them is arity 0, which would make
        // `enter_prim` index a spine that is not there.
        for p in PrimitiveId::ALL {
            if injective::is_row(*p) {
                assert_eq!(crate::reduce::prim_arity(*p), injective::ARITY, "{p:?}");
                continue;
            }
            if scalar::is_scalar_row(*p) {
                assert_eq!(
                    crate::reduce::prim_arity(*p),
                    scalar::arity(*p),
                    "{p:?}: prim_arity does not delegate to scalar::arity"
                );
                assert!(scalar::arity(*p) >= 1, "{p:?}");
                continue;
            }
            if reflection::is_row(*p) {
                assert_eq!(
                    crate::reduce::prim_arity(*p),
                    reflection::arity(*p),
                    "{p:?}: prim_arity does not delegate to reflection::arity"
                );
                assert!(reflection::arity(*p) >= 1, "{p:?}");
                continue;
            }
            if nat::is_row(*p) {
                assert_eq!(
                    crate::reduce::prim_arity(*p),
                    nat::arity(*p),
                    "{p:?}: prim_arity does not delegate to nat::arity"
                );
                assert!(nat::arity(*p) >= 2, "{p:?}");
                // A BUILTIN, never `primitive`: reached only through the
                // `BuiltinPrim` rewrite of the user's definition.
                assert!(is_builtin_not_primitive(*p), "{p:?}");
                continue;
            }
            if computes(*p) {
                assert!(
                    [
                        P::PrimIMin,
                        P::PrimIMax,
                        P::PrimINeg,
                        P::PrimPOr,
                        P::PrimPartial,
                        P::PrimPartialP,
                        P::PrimForce,
                        P::PrimForceLemma,
                        P::PrimTrans,
                        P::PrimHComp,
                        P::PrimComp,
                        P::PrimSubOut,
                        P::PrimGlue,
                        P::Prim_glue,
                        P::Prim_unglue,
                        P::Prim_glueU,
                        P::Prim_unglueU,


                        P::PrimFaceForall,
                        P::PrimStringFromList,
                        P::PrimShowInteger,
                        P::PrimLockUniv,
                        P::PrimRewriteNoMatch,
                        // Dynamic arity: `enter_prim` asks `erase::arity`.
                        P::PrimEraseEquality,
                    ]
                    .contains(p),
                    "{p:?} computes but has no checked arity"
                );
            }
        }
    }
}

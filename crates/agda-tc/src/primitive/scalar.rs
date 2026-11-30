//! The `mkPrimFun1`/`mkPrimFun2` rows of `primitiveFunctions`: the character,
//! machine-word, string and floating-point primitives of
//! `Agda.Builtin.{Char,Word,String,Float}`.
//!
//! Unlike [`super::cubical`], which is only the *type* half of its rows, this
//! file holds **both** halves — [`impl_for`] is `primType` and [`apply`] is
//! the Haskell function `primitiveFunctions` names — and [`ROWS`] is the one
//! list they are both driven by.  See [`crate::primitive`]'s deviation note on
//! why the halves are separated from `reduce.rs`'s dispatch at all, and why a
//! row that has one half and not the other is the mistake this arrangement
//! exists to prevent.
//!
//! # Every row here is trusted arithmetic
//!
//! A cubical primitive that computes a wrong face produces an ill-typed term
//! and something downstream usually notices.  These do not have that safety
//! net: `primCharToNat 'a'` is a *number the conversion checker believes*, so
//! one wrong bit makes `primCharToNat 'a' ≡ 98` typecheck and there is no
//! error anywhere.  Two consequences run through the whole file:
//!
//! * The Unicode answers are **generated from GHC**, not reasoned out —
//!   [`agda_syntax::unicode::data_char`], produced by the same compiler that
//!   built the reference `agda`.
//! * Where upstream's Haskell has a total function this port cannot reproduce
//!   exactly, the row stays at outcome 2 of [`crate::primitive`]'s header
//!   (`NotImplemented`) rather than being approximated.  The float rows are
//!   [`agda_utils::float`], replayed against GHC; the ones that still refuse
//!   do so from inside [`apply`], which says why.
//!
//! # `primType`, transcribed
//!
//! Upstream never writes these types out.  It derives them from the Haskell
//! type of the implementation through the `PrimType`/`PrimTerm` classes:
//!
//! ```haskell
//! instance (PrimType a, PrimType b) => PrimTerm (a -> b) where
//!   primTerm _ = unEl <$> (primType (undefined :: a) --> primType (undefined :: b))
//! default primType _ = el $ primTerm (undefined :: a)
//! el t = El (mkType 0) <$> t
//! ```
//!
//! So *every* `El` in one of these types — the atoms, the arrows, and the
//! arrows' codomains — carries the sort `Set 0`, because `el` overwrites
//! whatever `garr`'s `funSort` computed.  [`fun`] below is that `el ∘ -->`
//! pair, and it is why these signatures do not go through `Build::arrow`
//! alone.

use crate::monad::base::{Tc, TCM};
use crate::monad::builtin::get_builtin_;
use crate::primitive::build::Build;
use crate::primitive::{cubical::impl_of, PrimitiveImpl};
use crate::syntax_internal::{TermId, Tier, Type};
use agda_syntax::builtin::BuiltinId;

/* -------------------------------------------------------------------------- */
/* The `PrimType` instances                                                   */
/* -------------------------------------------------------------------------- */

/// `el t = El (mkType 0) t`: `Primitive/Base.hs`'s `el`, which is what the
/// default `primType` uses for every atom and every arrow alike.
fn el0(b: &mut Build<'_, '_>, t: TermId) -> Type {
    let sort = b.set_at(0);
    b.el_sort(sort, t)
}

/// `primType (undefined :: a)` for an atomic builtin: `el $ primTerm a`.
pub(crate) fn t_builtin(b: &mut Build<'_, '_>, id: BuiltinId) -> TCM<Type> {
    let t = get_builtin_(b.tc.st, id)?;
    Ok(el0(b, t))
}

/// `primType (undefined :: a -> b)`, i.e. `el $ unEl (primType a --> primType b)`.
///
/// The outer `el` is not redundant even though `garr` already computed a sort:
/// it *replaces* that sort with `Set 0`.  For these rows the two agree (every
/// domain and codomain is in `Set 0`), but transcribing the `el` keeps the
/// correspondence with upstream visible rather than relying on the agreement.
pub(crate) fn fun(b: &mut Build<'_, '_>, a: Type, r: Type) -> Type {
    let arr = b.arrow(a, r);
    el0(b, arr.term)
}

/// `primType (undefined :: [a])`: `el $ primList <@> a`.
pub(crate) fn t_list(b: &mut Build<'_, '_>, a: TermId) -> TCM<Type> {
    let l = get_builtin_(b.tc.st, BuiltinId::BuiltinList)?;
    let applied = b.app(l, a);
    Ok(el0(b, applied))
}

/// `primType (undefined :: Maybe a)`: `el $ tMaybe (primTerm a)`, where
/// `tMaybe t = primMaybe <@> t`.
pub(crate) fn t_maybe(b: &mut Build<'_, '_>, a: TermId) -> TCM<Type> {
    let m = get_builtin_(b.tc.st, BuiltinId::BuiltinMaybe)?;
    let applied = b.app(m, a);
    Ok(el0(b, applied))
}

/// `primTerm (undefined :: (a, b))`, the `PrimTerm (a, b)` instance:
///
/// ```haskell
/// primTerm _ = do
///   sigKit <- fromMaybeM (typeError $ NoBindingForBuiltin BuiltinSigma) getSigmaKit
///   let sig = Def (sigmaName sigKit) []
///   a'       <- primType (undefined :: a)
///   b'       <- primType (undefined :: b)
///   Type la  <- pure $ getSort a'
///   Type lb  <- pure $ getSort b'
///   pure sig <#> pure (Level la) <#> pure (Level lb)
///            <@> pure (unEl a')  <@> pure (nolam $ unEl b')
/// ```
///
/// Both components here are atoms in `Set 0` (`Char` and `String`), so `la` and
/// `lb` are `ClosedLevel 0` — `getSort` on the `el` of an atom, which is
/// literally what `el0` above built.  Written as `closed_level 0` rather than
/// read back off the `Type`, because the two components are fixed by the one
/// caller and reading a sort back would be pretending to a generality the
/// function does not have; the doc says which sort it is standing in for.
///
/// **`Def sigmaName []` and not the stored builtin term.**  Upstream builds the
/// head from the `QName` in the kit, and unlike `LIST`/`MAYBE` (see
/// `rules::builtin::t_list_v0`'s note) that is right here, because the two
/// level arguments are supplied explicitly on the next line instead of being
/// inherited from whatever the pragma elaborated.
pub(crate) fn t_pair(b: &mut Build<'_, '_>, x: TermId, y: TermId) -> TCM<TermId> {
    let kit = crate::primitive::build::get_sigma_kit(b.tc)?.ok_or_else(|| {
        crate::monad::base::TCErr::from(
            crate::monad::builtin::BuiltinError::NoBindingForBuiltin(BuiltinId::BuiltinSigma),
        )
    })?;
    let sig = b.tc.st.terms.def(Tier::Scratch, kit.name, &[]);
    let l0 = b.tc.st.terms.closed_level(Tier::Scratch, 0);
    let lvl0 = b.tc.st.terms.level_term(Tier::Scratch, l0);
    let t = b.happ(sig, lvl0);
    let t = b.happ(t, lvl0);
    let t = b.app(t, x);
    // `nolam = Lam defaultArgInfo . NoAbs "_"`.
    let nolam = {
        let info = b
            .tc
            .st
            .terms
            .intern_arg_info(agda_syntax::common::default_arg_info());
        b.tc.st.terms.lam(
            Tier::Scratch,
            info,
            crate::syntax_internal::Abs::no_abs(agda_utils::intern("_"), y),
        )
    };
    Ok(b.app(t, nolam))
}

/* -------------------------------------------------------------------------- */
/* The rows                                                                   */
/* -------------------------------------------------------------------------- */

use agda_syntax::builtin::PrimitiveId;
use agda_syntax::literal::Literal;
use agda_syntax::unicode::data_char;
use num_bigint::BigInt;

/// Which `primType` a row has.  The variants are named after the Haskell type
/// of the function upstream passes to `mkPrimFunN`, because that is literally
/// what `primType` is computed from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    CharToBool,
    CharToChar,
    CharToNat,
    NatToChar,
    CharCharToBool,
    WordToNat,
    NatToWord,
    StringToCharList,
    StringStringToString,
    StringStringToBool,
    CharToString,
    StringToString,
    NatToString,
    /// `T.uncons :: Text -> Maybe (Char, Text)`, i.e. `primStringUncons`.  The
    /// only row whose type mentions `Σ`, and so the only one that needs
    /// `{-# BUILTIN SIGMA #-}` to have run.
    StringToMaybeCharString,
    // -- `Agda.Builtin.Float`: the Haskell types of `Agda.Utils.Float`'s
    // -- functions, `Double` being `primFloat` and `Integer` `primInteger`.
    /// `Double -> Double -> Bool`.
    FloatFloatToBool,
    /// `Double -> Bool`.
    FloatToBool,
    /// `Double -> Maybe Word64`, `doubleToWord64`.
    FloatToMaybeWord,
    /// `Nat -> Double`.
    NatToFloat,
    /// `Integer -> Double`.
    IntToFloat,
    /// `Double -> Maybe Integer`, `doubleRound` and its siblings.
    FloatToMaybeInt,
    /// `Double -> (Integer, Integer)`, `doubleToRatio`.
    FloatToIntPair,
    /// `Integer -> Integer -> Double`, `ratioToDouble`.
    IntIntToFloat,
    /// `Double -> Maybe (Integer, Integer)`, `doubleDecode`.
    FloatToMaybeIntPair,
    /// `Integer -> Integer -> Maybe Double`, `doubleEncode`.
    IntIntToMaybeFloat,
    /// `Double -> Text`, `T.pack . show`.
    FloatToString,
    /// `Double -> Double -> Double`.
    FloatFloatToFloat,
    /// `Double -> Double`.
    FloatToFloat,
}

/// How `mkPrimFunN` decodes one argument: the `FromTerm` instance at the
/// argument's Haskell type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgKind {
    /// `fromLiteral`: reduce the argument, and it must be a `Lit`.
    Lit,
    /// `FromTerm Integer` (`Primitive.hs:307`): reduce the argument, match
    /// `pos u` / `negsuc u`, then reduce `u` and read a `LitNat` off it.
    /// [`apply`] receives the decoded value as a `LitNat` holding the
    /// *signed* integer — `fromTerm`'s result, not a term.
    Integer,
}

impl Shape {
    /// `primFunArity`: how many arguments upstream's `mkPrimFunN` takes.
    const fn arity(self) -> u32 {
        match self {
            Shape::CharCharToBool
            | Shape::StringStringToString
            | Shape::StringStringToBool
            | Shape::FloatFloatToBool
            | Shape::IntIntToFloat
            | Shape::IntIntToMaybeFloat
            | Shape::FloatFloatToFloat => 2,
            _ => 1,
        }
    }

    /// The decoder every argument of this shape uses.  No row mixes the two:
    /// the `Integer` rows take only `Integer`s.
    const fn arg_kind(self) -> ArgKind {
        match self {
            Shape::IntToFloat | Shape::IntIntToFloat | Shape::IntIntToMaybeFloat => {
                ArgKind::Integer
            }
            _ => ArgKind::Lit,
        }
    }
}

/// Every `mkPrimFunN` row this file implements, **once**.
///
/// One list is the whole point.  The three things a row needs — a table entry
/// in [`super::primitive_impl`], an arity in [`crate::reduce::prim_arity`],
/// and a reduction body in [`apply`] — were three separate `match`es in the
/// first draft, and a row present in one and absent from another is this
/// project's signature defect (a producer with no consumer).  Here the first
/// two are *derived* from this table and the third is checked against it by
/// `every_row_has_a_body`.
const ROWS: &[(PrimitiveId, Shape)] = {
    use PrimitiveId as P;
    &[
        // -- Character functions ------------------------------------------
        (P::PrimIsLower, Shape::CharToBool),
        (P::PrimIsDigit, Shape::CharToBool),
        (P::PrimIsAlpha, Shape::CharToBool),
        (P::PrimIsSpace, Shape::CharToBool),
        (P::PrimIsAscii, Shape::CharToBool),
        (P::PrimIsLatin1, Shape::CharToBool),
        (P::PrimIsPrint, Shape::CharToBool),
        (P::PrimIsHexDigit, Shape::CharToBool),
        (P::PrimToUpper, Shape::CharToChar),
        (P::PrimToLower, Shape::CharToChar),
        (P::PrimCharToNat, Shape::CharToNat),
        (P::PrimNatToChar, Shape::NatToChar),
        (P::PrimCharEquality, Shape::CharCharToBool),
        // -- Machine words -------------------------------------------------
        (P::PrimWord64ToNat, Shape::WordToNat),
        (P::PrimWord64FromNat, Shape::NatToWord),
        // -- String functions ----------------------------------------------
        (P::PrimStringToList, Shape::StringToCharList),
        (P::PrimStringAppend, Shape::StringStringToString),
        (P::PrimStringEquality, Shape::StringStringToBool),
        (P::PrimShowChar, Shape::CharToString),
        (P::PrimShowString, Shape::StringToString),
        (P::PrimShowNat, Shape::NatToString),
        (P::PrimStringUncons, Shape::StringToMaybeCharString),
        // -- Floating point functions (`Primitive.hs:919`) ---------------
        (P::PrimFloatEquality, Shape::FloatFloatToBool),
        (P::PrimFloatInequality, Shape::FloatFloatToBool),
        (P::PrimFloatLess, Shape::FloatFloatToBool),
        (P::PrimFloatIsInfinite, Shape::FloatToBool),
        (P::PrimFloatIsNaN, Shape::FloatToBool),
        (P::PrimFloatIsNegativeZero, Shape::FloatToBool),
        (P::PrimFloatIsSafeInteger, Shape::FloatToBool),
        (P::PrimFloatToWord64, Shape::FloatToMaybeWord),
        (P::PrimNatToFloat, Shape::NatToFloat),
        (P::PrimIntToFloat, Shape::IntToFloat),
        (P::PrimFloatRound, Shape::FloatToMaybeInt),
        (P::PrimFloatFloor, Shape::FloatToMaybeInt),
        (P::PrimFloatCeiling, Shape::FloatToMaybeInt),
        (P::PrimFloatToRatio, Shape::FloatToIntPair),
        (P::PrimRatioToFloat, Shape::IntIntToFloat),
        (P::PrimFloatDecode, Shape::FloatToMaybeIntPair),
        (P::PrimFloatEncode, Shape::IntIntToMaybeFloat),
        (P::PrimShowFloat, Shape::FloatToString),
        (P::PrimFloatPlus, Shape::FloatFloatToFloat),
        (P::PrimFloatMinus, Shape::FloatFloatToFloat),
        (P::PrimFloatTimes, Shape::FloatFloatToFloat),
        (P::PrimFloatNegate, Shape::FloatToFloat),
        (P::PrimFloatDiv, Shape::FloatFloatToFloat),
        (P::PrimFloatPow, Shape::FloatFloatToFloat),
        (P::PrimFloatSqrt, Shape::FloatToFloat),
        (P::PrimFloatExp, Shape::FloatToFloat),
        (P::PrimFloatLog, Shape::FloatToFloat),
        (P::PrimFloatSin, Shape::FloatToFloat),
        (P::PrimFloatCos, Shape::FloatToFloat),
        (P::PrimFloatTan, Shape::FloatToFloat),
        (P::PrimFloatASin, Shape::FloatToFloat),
        (P::PrimFloatACos, Shape::FloatToFloat),
        (P::PrimFloatATan, Shape::FloatToFloat),
        (P::PrimFloatATan2, Shape::FloatFloatToFloat),
        (P::PrimFloatSinh, Shape::FloatToFloat),
        (P::PrimFloatCosh, Shape::FloatToFloat),
        (P::PrimFloatTanh, Shape::FloatToFloat),
        (P::PrimFloatASinh, Shape::FloatToFloat),
        (P::PrimFloatACosh, Shape::FloatToFloat),
        (P::PrimFloatATanh, Shape::FloatToFloat),
    ]
};

fn shape_of(p: PrimitiveId) -> Option<Shape> {
    ROWS.iter().find(|(q, _)| *q == p).map(|(_, s)| *s)
}

/// Is `p` one of the rows this file implements?
///
/// This is the only thing that routes [`crate::reduce::Machine::step_prim`]
/// into [`apply`], and the only thing that puts a row in
/// [`super::primitive_impl`]'s table.  Both read [`ROWS`], so there is nothing
/// for them to disagree about.
#[must_use]
pub fn is_scalar_row(p: PrimitiveId) -> bool {
    shape_of(p).is_some()
}

/// `primFunArity` for these rows.
#[must_use]
pub fn arity(p: PrimitiveId) -> u32 {
    shape_of(p).map_or(0, Shape::arity)
}

/// The `FromTerm` decoder of `p`'s arguments; [`ArgKind::Lit`] for a
/// non-row, which nothing asks about.
#[must_use]
pub fn arg_kind(p: PrimitiveId) -> ArgKind {
    shape_of(p).map_or(ArgKind::Lit, Shape::arg_kind)
}

/// The type half of a row: `primType` at the row's Haskell type.
///
/// `Ok(None)` means "not one of these rows", which is what lets
/// [`super::primitive_impl`] delegate the whole family with one line.
pub fn impl_for(tc: &mut Tc<'_>, p: PrimitiveId) -> TCM<Option<PrimitiveImpl>> {
    let Some(shape) = shape_of(p) else {
        return Ok(None);
    };
    let n = shape.arity();
    let mut b = Build::new(tc);
    let t = match shape {
        Shape::CharToBool => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinBool)?;
            fun(&mut b, a, r)
        }
        Shape::CharToChar => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            fun(&mut b, a, r)
        }
        Shape::CharToNat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            fun(&mut b, a, r)
        }
        Shape::NatToChar => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            fun(&mut b, a, r)
        }
        Shape::CharCharToBool => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinBool)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::WordToNat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinWord64)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            fun(&mut b, a, r)
        }
        Shape::NatToWord => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinWord64)?;
            fun(&mut b, a, r)
        }
        Shape::StringToCharList => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let c = get_builtin_(b.tc.st, BuiltinId::BuiltinChar)?;
            let r = t_list(&mut b, c)?;
            fun(&mut b, a, r)
        }
        Shape::StringStringToString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::StringStringToBool => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinBool)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::CharToString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinChar)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        Shape::StringToString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        Shape::NatToString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        // `primType (undefined :: Text -> Maybe (Char, Text))`.
        Shape::StringToMaybeCharString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            let c = get_builtin_(b.tc.st, BuiltinId::BuiltinChar)?;
            let s = get_builtin_(b.tc.st, BuiltinId::BuiltinString)?;
            let pair = t_pair(&mut b, c, s)?;
            let r = t_maybe(&mut b, pair)?;
            fun(&mut b, a, r)
        }
        Shape::FloatFloatToBool => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinBool)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::FloatToBool => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinBool)?;
            fun(&mut b, a, r)
        }
        // `primType (undefined :: Double -> Maybe Word64)`.
        Shape::FloatToMaybeWord => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let w = get_builtin_(b.tc.st, BuiltinId::BuiltinWord64)?;
            let r = t_maybe(&mut b, w)?;
            fun(&mut b, a, r)
        }
        Shape::NatToFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinNat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            fun(&mut b, a, r)
        }
        Shape::IntToFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            fun(&mut b, a, r)
        }
        // `primType (undefined :: Double -> Maybe Integer)`.
        Shape::FloatToMaybeInt => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let i = get_builtin_(b.tc.st, BuiltinId::BuiltinInteger)?;
            let r = t_maybe(&mut b, i)?;
            fun(&mut b, a, r)
        }
        // `primType (undefined :: Double -> (Integer, Integer))`: the pair is
        // `el $ primTerm (a, b)`, a `Σ` at `lzero lzero` as `t_pair` builds it.
        Shape::FloatToIntPair => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let i = get_builtin_(b.tc.st, BuiltinId::BuiltinInteger)?;
            let pair = t_pair(&mut b, i, i)?;
            let r = el0(&mut b, pair);
            fun(&mut b, a, r)
        }
        Shape::IntIntToFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        // `primType (undefined :: Double -> Maybe (Integer, Integer))`.
        Shape::FloatToMaybeIntPair => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let i = get_builtin_(b.tc.st, BuiltinId::BuiltinInteger)?;
            let pair = t_pair(&mut b, i, i)?;
            let r = t_maybe(&mut b, pair)?;
            fun(&mut b, a, r)
        }
        // `primType (undefined :: Integer -> Integer -> Maybe Double)`.
        Shape::IntIntToMaybeFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
            let f = get_builtin_(b.tc.st, BuiltinId::BuiltinFloat)?;
            let r = t_maybe(&mut b, f)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::FloatToString => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
            fun(&mut b, a, r)
        }
        Shape::FloatFloatToFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let a2 = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let inner = fun(&mut b, a2, r);
            fun(&mut b, a, inner)
        }
        Shape::FloatToFloat => {
            let a = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            let r = t_builtin(&mut b, BuiltinId::BuiltinFloat)?;
            fun(&mut b, a, r)
        }
    };
    Ok(Some(impl_of(t, n, Vec::new())))
}

/* -------------------------------------------------------------------------- */
/* The value half                                                             */
/* -------------------------------------------------------------------------- */

/// What a row's Haskell function returns, before `ToTerm` turns it into a
/// `Term`.
///
/// Splitting this out of the encoding is not tidiness: it is what makes the
/// arithmetic testable without a `TCState`, and `every_row_has_a_body` below
/// is the test that a row in [`ROWS`] is not a table entry with no body.
#[derive(Clone, PartialEq, Debug)]
pub enum Out {
    Bool(bool),
    Char(u32),
    Nat(BigInt),
    Word(u64),
    Text(String),
    /// `[Char]`, for `primStringToList`.
    Chars(Vec<u32>),
    /// `Maybe (Char, Text)`, for `primStringUncons`.
    MaybeCharText(Option<(u32, String)>),
    /// `Double`.
    Float(f64),
    /// `Maybe Word64`, for `primFloatToWord64`.
    MaybeWord(Option<u64>),
    /// `Maybe Integer`, for `primFloatRound` and its siblings.
    MaybeInt(Option<BigInt>),
    /// `(Integer, Integer)`, for `primFloatToRatio`.
    IntPair(BigInt, BigInt),
    /// `(Word64, Word64)`, for `primQNameToWord64s`.
    WordPair(u64, u64),
    /// `Fixity'`, for `primQNameFixity`: the associativity and the level
    /// (`None` is `Unrelated`).
    Fixity(agda_syntax::fixity::Associativity, Option<f64>),
    /// `Maybe (Integer, Integer)`, for `primFloatDecode`.
    MaybeIntPair(Option<(BigInt, BigInt)>),
    /// `Maybe Double`, for `primFloatEncode`.
    MaybeFloat(Option<f64>),
    /// Not a value: the row's upstream body has no answer this port can give
    /// (it diverges, or the reference binary's two reducers disagree), so
    /// [`encode`] refuses with this reason rather than inventing one.
    Refuse(&'static str),
}

/// The body of a `mkPrimFunN` row: the Haskell function `primitiveFunctions`
/// names, and nothing else.
///
/// `None` is upstream's `NoReduction`: `fromLiteral`'s `f lit` returned
/// `Nothing` because the literal is of the wrong variant.  In a well-typed
/// term that cannot happen; in an ill-typed one the primitive must go stuck
/// rather than guess.
///
/// Every arm's comment is the line of `primitiveFunctions` it implements.
#[must_use]
pub fn apply(p: PrimitiveId, args: &[Literal]) -> Option<Out> {
    use PrimitiveId as P;

    /// `fromLiteral $ \case LitChar c -> Just c`.
    fn as_char(l: Option<&Literal>) -> Option<u32> {
        match l? {
            Literal::LitChar(c) => Some(*c),
            _ => None,
        }
    }
    /// `fromLiteral $ \case LitNat n -> Just (fromInteger n)`.
    fn as_nat(l: Option<&Literal>) -> Option<&BigInt> {
        match l? {
            Literal::LitNat(n) => Some(n),
            _ => None,
        }
    }
    /// `fromLiteral $ \case LitWord64 n -> Just n`.
    fn as_word(l: Option<&Literal>) -> Option<u64> {
        match l? {
            Literal::LitWord64(w) => Some(*w),
            _ => None,
        }
    }
    /// `fromLiteral $ \case LitString s -> Just s`.
    fn as_text(l: Option<&Literal>) -> Option<&str> {
        match l? {
            Literal::LitString(s) => Some(s),
            _ => None,
        }
    }
    /// `fromLiteral $ \case LitFloat x -> Just x` (`Primitive.hs:343`).
    fn as_float(l: Option<&Literal>) -> Option<f64> {
        match l? {
            Literal::LitFloat(x) => Some(*x),
            _ => None,
        }
    }
    /// `FromTerm Integer`'s result, which the evaluator has already decoded
    /// from `pos`/`negsuc` and hands over as a signed `LitNat` (see
    /// [`ArgKind::Integer`]).
    fn as_int(l: Option<&Literal>) -> Option<&BigInt> {
        as_nat(l)
    }
    use agda_utils::float as F;
    /// Argument `i` at `FromTerm Double`.
    fn f(args: &[Literal], i: usize) -> Option<f64> {
        as_float(args.get(i))
    }

    Some(match p {
        // `PrimIsLower |-> mkPrimFun1 isLower`, and the seven predicates
        // beside it.  Every one is `Data.Char`'s, from GHC's own tables.
        P::PrimIsLower => Out::Bool(data_char::is_lower(as_char(args.first())?)),
        P::PrimIsDigit => Out::Bool(data_char::is_digit(as_char(args.first())?)),
        P::PrimIsAlpha => Out::Bool(data_char::is_alpha(as_char(args.first())?)),
        P::PrimIsSpace => Out::Bool(data_char::is_space(as_char(args.first())?)),
        P::PrimIsAscii => Out::Bool(data_char::is_ascii(as_char(args.first())?)),
        P::PrimIsLatin1 => Out::Bool(data_char::is_latin1(as_char(args.first())?)),
        P::PrimIsPrint => Out::Bool(data_char::is_print(as_char(args.first())?)),
        P::PrimIsHexDigit => Out::Bool(data_char::is_hex_digit(as_char(args.first())?)),

        // `PrimToUpper |-> mkPrimFun1 toUpper`, `PrimToLower` likewise.
        P::PrimToUpper => Out::Char(data_char::to_upper(as_char(args.first())?)),
        P::PrimToLower => Out::Char(data_char::to_lower(as_char(args.first())?)),

        // `PrimCharToNat |-> mkPrimFun1 (fromIntegral . fromEnum :: Char -> Nat)`.
        P::PrimCharToNat => Out::Nat(BigInt::from(as_char(args.first())?)),

        // `PrimNatToChar |-> mkPrimFun1 (integerToChar . unNat)`.
        P::PrimNatToChar => Out::Char(integer_to_char(as_nat(args.first())?)),

        // `PrimCharEquality |-> mkPrimFun2 ((==) :: Rel Char)`.
        //
        // Haskell's `Char` equality is equality of code points and `LitChar`
        // stores the raw code point, so this is `u32` equality — *not* `char`
        // equality, which could not even be asked about a surrogate.
        P::PrimCharEquality => {
            Out::Bool(as_char(args.first())? == as_char(args.get(1))?)
        }

        // `PrimWord64ToNat |-> mkPrimFun1 (fromIntegral :: Word64 -> Nat)`.
        P::PrimWord64ToNat => Out::Nat(BigInt::from(as_word(args.first())?)),

        // `PrimWord64FromNat |-> mkPrimFun1 (fromIntegral :: Nat -> Word64)`.
        P::PrimWord64FromNat => Out::Word(word64_from_integer(as_nat(args.first())?)),

        // `PrimStringToList |-> mkPrimFun1 T.unpack`.
        P::PrimStringToList => {
            Out::Chars(as_text(args.first())?.chars().map(u32::from).collect())
        }

        // `PrimStringAppend |-> mkPrimFun2 (T.append :: Text -> Text -> Text)`.
        P::PrimStringAppend => {
            let (x, y) = (as_text(args.first())?, as_text(args.get(1))?);
            Out::Text(format!("{x}{y}"))
        }

        // `PrimStringEquality |-> mkPrimFun2 ((==) :: Rel Text)`.
        P::PrimStringEquality => {
            Out::Bool(as_text(args.first())? == as_text(args.get(1))?)
        }

        // `PrimShowChar |-> mkPrimFun1 (T.pack . prettyShow . LitChar)`.
        P::PrimShowChar => Out::Text(agda_syntax::literal::show_lit_char_quoted(
            as_char(args.first())?,
        )),

        // `PrimShowString |-> mkPrimFun1 (T.pack . prettyShow . LitString)`.
        P::PrimShowString => {
            Out::Text(agda_syntax::literal::show_text(as_text(args.first())?))
        }

        // `PrimShowNat |-> mkPrimFun1 (T.pack . prettyShow :: Nat -> Text)`,
        // whose `Pretty Nat` is `pretty . toInteger`.
        P::PrimShowNat => Out::Text(as_nat(args.first())?.to_string()),

        // `PrimStringUncons |-> mkPrimFun1 T.uncons`, i.e.
        // `T.uncons :: Text -> Maybe (Char, Text)`: `Nothing` on the empty
        // string, `Just (head, tail)` otherwise.
        //
        // `Text` splits at a *code point*, and so does `str::chars`; the tail
        // is the rest of the string by byte offset, which for UTF-8 is the same
        // split.  Surrogates cannot occur in either representation (see
        // [`encode`]'s `Out::Text` note), so no case is lost here.
        P::PrimStringUncons => Out::MaybeCharText({
            let s = as_text(args.first())?;
            let mut it = s.chars();
            it.next().map(|c| (u32::from(c), it.as_str().to_owned()))
        }),

        // -- Floating point functions -------------------------------------
        //
        // Every body is the `Agda.Utils.Float` function `primitiveFunctions`
        // names (`Primitive.hs:919-959`), ported in `agda_utils::float` and
        // replayed there against GHC 9.10.3 on ~450k vectors.

        // `PrimFloatEquality |-> mkPrimFun2 doubleEq`, `doubleEq = (==)`:
        // IEEE, so `NaN /= NaN` and `0.0 == -0.0`.  Literal *conversion*
        // compares by `doubleDenotEq` instead (`Literal.hs:60`); the two
        // differ on exactly those values, and both are upstream's.
        P::PrimFloatEquality => Out::Bool(F::double_eq(f(args, 0)?, f(args, 1)?)),
        // `PrimFloatInequality |-> mkPrimFun2 doubleLe`.
        P::PrimFloatInequality => Out::Bool(F::double_le(f(args, 0)?, f(args, 1)?)),
        // `PrimFloatLess |-> mkPrimFun2 doubleLt`.
        P::PrimFloatLess => Out::Bool(F::double_lt(f(args, 0)?, f(args, 1)?)),
        // `PrimFloatIsInfinite |-> mkPrimFun1 (isInfinite :: Double -> Bool)`.
        P::PrimFloatIsInfinite => Out::Bool(f(args, 0)?.is_infinite()),
        // `PrimFloatIsNaN |-> mkPrimFun1 (isNaN :: Double -> Bool)`.
        P::PrimFloatIsNaN => Out::Bool(f(args, 0)?.is_nan()),
        // `PrimFloatIsNegativeZero |-> mkPrimFun1 (isNegativeZero :: Double -> Bool)`.
        P::PrimFloatIsNegativeZero => Out::Bool(F::is_negative_zero(f(args, 0)?)),
        // `PrimFloatIsSafeInteger |-> mkPrimFun1 isSafeInteger`.
        P::PrimFloatIsSafeInteger => Out::Bool(F::is_safe_integer(f(args, 0)?)),
        // `PrimFloatToWord64 |-> mkPrimFun1 doubleToWord64`: `Nothing` for
        // *every* NaN, so two NaNs with different payloads are not told apart.
        P::PrimFloatToWord64 => Out::MaybeWord(F::double_to_word64(f(args, 0)?)),
        // `PrimNatToFloat |-> mkPrimFun1 (intToDouble :: Nat -> Double)`.
        P::PrimNatToFloat => Out::Float(F::int_to_double(as_nat(args.first())?)),
        // `PrimIntToFloat |-> mkPrimFun1 (intToDouble :: Integer -> Double)`.
        P::PrimIntToFloat => Out::Float(F::int_to_double(as_int(args.first())?)),
        // `PrimFloatRound |-> mkPrimFun1 doubleRound`: half-to-even, and
        // `Nothing` for NaN and the infinities.
        P::PrimFloatRound => Out::MaybeInt(F::double_round(f(args, 0)?)),
        // `PrimFloatFloor |-> mkPrimFun1 doubleFloor`.
        P::PrimFloatFloor => Out::MaybeInt(F::double_floor(f(args, 0)?)),
        // `PrimFloatCeiling |-> mkPrimFun1 doubleCeiling`.
        P::PrimFloatCeiling => Out::MaybeInt(F::double_ceiling(f(args, 0)?)),
        // `PrimFloatToRatio |-> mkPrimFun1 doubleToRatio`.
        P::PrimFloatToRatio => {
            let (n, d) = F::double_to_ratio(f(args, 0)?);
            Out::IntPair(n, d)
        }
        // `PrimRatioToFloat |-> mkPrimFun2 ratioToDouble`.
        P::PrimRatioToFloat => {
            Out::Float(F::ratio_to_double(as_int(args.first())?, as_int(args.get(1))?))
        }
        // `PrimFloatDecode |-> mkPrimFun1 doubleDecode`.  At `±0.0` upstream's
        // `normalise` never returns, and the reference binary hangs.
        P::PrimFloatDecode => match F::double_decode(f(args, 0)?) {
            F::Decoded::Nothing => Out::MaybeIntPair(None),
            F::Decoded::Just(m, e) => Out::MaybeIntPair(Some((m, e))),
            F::Decoded::Diverges => Out::Refuse(
                "primFloatDecode of 0.0 or -0.0 (Agda.Utils.Float.doubleDecode: \
                 decodeFloat 0 = (0, 0) and normalise halves an even mantissa \
                 forever, so the reference agda does not terminate here)",
            ),
        },
        // `PrimFloatEncode |-> mkPrimFun2 doubleEncode`.
        P::PrimFloatEncode => {
            Out::MaybeFloat(F::double_encode(as_int(args.first())?, as_int(args.get(1))?))
        }
        // `PrimShowFloat |-> mkPrimFun1 (T.pack . show :: Double -> Text)`:
        // GHC's `show`, so `-0.0` is `"-0.0"` and `1e23` is
        // `"9.999999999999999e22"`.
        P::PrimShowFloat => Out::Text(F::show_double(f(args, 0)?)),
        // `PrimFloatPlus |-> mkPrimFun2 doublePlus` and the arithmetic below.
        P::PrimFloatPlus => Out::Float(F::double_plus(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatMinus => Out::Float(F::double_minus(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatTimes => Out::Float(F::double_times(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatNegate => Out::Float(F::double_negate(f(args, 0)?)),
        P::PrimFloatDiv => Out::Float(F::double_div(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatPow => Out::Float(F::double_pow(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatSqrt => Out::Float(F::double_sqrt(f(args, 0)?)),
        P::PrimFloatExp => Out::Float(F::double_exp(f(args, 0)?)),
        P::PrimFloatLog => Out::Float(F::double_log(f(args, 0)?)),
        P::PrimFloatSin => Out::Float(F::double_sin(f(args, 0)?)),
        P::PrimFloatCos => Out::Float(F::double_cos(f(args, 0)?)),
        P::PrimFloatTan => Out::Float(F::double_tan(f(args, 0)?)),
        P::PrimFloatASin => Out::Float(F::double_asin(f(args, 0)?)),
        P::PrimFloatACos => Out::Float(F::double_acos(f(args, 0)?)),
        P::PrimFloatATan => Out::Float(F::double_atan(f(args, 0)?)),
        // `PrimFloatATan2 |-> mkPrimFun2 doubleATan2`: `RealFloat`'s class
        // default, not C's `atan2`.
        P::PrimFloatATan2 => Out::Float(F::double_atan2(f(args, 0)?, f(args, 1)?)),
        P::PrimFloatSinh => Out::Float(F::double_sinh(f(args, 0)?)),
        P::PrimFloatCosh => Out::Float(F::double_cosh(f(args, 0)?)),
        P::PrimFloatTanh => Out::Float(F::double_tanh(f(args, 0)?)),
        // `PrimFloatASinh |-> mkPrimFun1 doubleASinh`: glibc's `asinh`.
        P::PrimFloatASinh => Out::Float(F::double_asinh(f(args, 0)?)),
        // `PrimFloatACosh |-> mkPrimFun1 doubleCosh` and
        // `PrimFloatATanh |-> mkPrimFun1 doubleTanh` — *cosh* and *tanh*, in
        // `Primitive.hs:958-959` — while `Reduce/Fast.hs` maps the same two
        // primitives to `acosh` and `atanh`.  Which one the reference binary
        // computes therefore depends on which reducer reaches the call, and
        // an answer that agrees with one of them is a wrong accept against
        // the other.  The row declares (so `Agda.Builtin.Float` loads), goes
        // stuck on a non-literal as both reducers do, and refuses to fire.
        P::PrimFloatACosh | P::PrimFloatATanh => {
            f(args, 0)?;
            Out::Refuse(
                "primFloatACosh/primFloatATanh on a literal (TypeChecking/Primitive.hs \
                 maps them to doubleCosh/doubleTanh but Reduce/Fast.hs to acosh/atanh, \
                 so the reference agda's answer depends on which reducer runs)",
            )
        }

        // Not one of `ROWS`.  `is_scalar_row` is what routes here, so this arm
        // is unreachable from the evaluator; `every_row_has_a_body` is what
        // keeps it that way, rather than this arm being a silent fallback.
        _ => return None,
    })
}

/// The Unicode replacement character, `Agda.Utils.Char`'s `replacementChar`.
const REPLACEMENT_CHAR: u32 = 0xFFFD;

/// `Agda.Utils.Char.integerToChar`:
///
/// ```haskell
/// integerToChar = replaceSurrogateCodePoint . toEnum . fromIntegral . (`mod` 0x110000)
/// ```
///
/// Two details are load-bearing and neither is obvious.
///
/// * The `mod` is Haskell's `mod` on `Integer`, which takes the sign of the
///   *divisor*: it is the non-negative remainder even for a negative `n`.
///   Rust's `%` takes the sign of the dividend, so this uses a floored
///   remainder.  `LitNat` is a `BigInt` and nothing stops a negative one
///   reaching here — `FromTerm Nat` is `fromLiteral $ \case LitNat n -> ...`
///   with no sign check upstream either — so the two spellings differ on a
///   value that can actually occur.
/// * Surrogates map to `U+FFFD` and not to themselves.  That is what makes
///   `primStringFromList` injective upstream, since `Data.Text` cannot hold a
///   surrogate; dropping it would make `primNatToChar 55296` produce a
///   character no `String` can contain.
#[must_use]
pub fn integer_to_char(n: &BigInt) -> u32 {
    let m = BigInt::from(0x11_0000u32);
    let mut r = n % &m;
    if r < BigInt::from(0u32) {
        r += &m;
    }
    // `0 <= r < 0x110000`, so the conversion cannot fail.
    let c = u32::try_from(r).unwrap_or(0);
    if (0xD800..=0xDFFF).contains(&c) {
        REPLACEMENT_CHAR
    } else {
        c
    }
}

/// `fromIntegral :: Nat -> Word64`, i.e. GHC's `fromInteger` at `Word64`,
/// which is the mathematical `n mod 2^64` — non-negative even for a negative
/// `n`, so `fromIntegral (-1 :: Integer) :: Word64` is `2^64 - 1`.
#[must_use]
pub fn word64_from_integer(n: &BigInt) -> u64 {
    let m = BigInt::from(1u128 << 64);
    let mut r = n % &m;
    if r < BigInt::from(0u32) {
        r += &m;
    }
    u64::try_from(r).unwrap_or(0)
}

/* -------------------------------------------------------------------------- */
/* `ToTerm`: the encoding half                                                */
/* -------------------------------------------------------------------------- */

/// `ToTerm`, for the six result shapes [`Out`] has.
pub fn encode(tc: &mut Tc<'_>, out: Out) -> TCM<TermId> {
    Ok(match out {
        // `instance ToTerm Bool`: `primTrue` / `primFalse`.
        Out::Bool(v) => get_builtin_(
            tc.st,
            if v {
                BuiltinId::BuiltinTrue
            } else {
                BuiltinId::BuiltinFalse
            },
        )?,
        Out::Char(c) => lit(tc, Literal::LitChar(c)),
        Out::Nat(n) => lit(tc, Literal::LitNat(n)),
        Out::Word(w) => lit(tc, Literal::LitWord64(w)),
        // `Data.Text.pack`'s `safe` maps every surrogate to `U+FFFD`, because
        // `Text` stores UTF-8 and cannot represent one.  `Literal::LitString`
        // is an `Rc<str>` and a Rust `str` cannot hold a surrogate either, so
        // the two agree once the replacement is applied — and applying it is
        // not optional, since `char::from_u32` would otherwise have to fail
        // somehow.  No row here can actually produce a surrogate (`Out::Text`
        // is always built from an existing `&str`), which is why this is a
        // `map` and not a refusal.
        Out::Text(s) => lit(tc, Literal::LitString(s.into())),
        Out::Chars(cs) => build_char_list(tc, &cs)?,
        // ```haskell
        // instance ToTerm a => ToTerm (Maybe a) where
        //   toTerm = do
        //     nothing <- primNothing
        //     just    <- primJust
        //     fromA   <- toTerm
        //     return $ maybe (pure nothing) (apply1 just <.> fromA)
        //
        // instance (ToTerm a, ToTerm b) => ToTerm (a, b) where
        //   toTerm = do
        //     sigKit <- fromMaybe __IMPOSSIBLE__ <$> getSigmaKit
        //     let con = Con (sigmaCon sigKit) ConOSystem []
        //     fromA <- toTerm; fromB <- toTerm
        //     pure $ \ (a, b) -> apply2 con <$> fromA a <*> fromB b
        // ```
        //
        // `apply1`/`apply2` are `apply t . map defaultArg`, so every argument
        // here is visible and relevant — the two *level* arguments and the two
        // *type* arguments of `Σ` are **not** supplied, exactly as upstream: a
        // `ConHead` spine carries only the constructor's own fields, the
        // parameters being recovered from the type.
        //
        // The order `[fst, snd]` is the whole soundness content of this arm.
        // It is the `recFields` order, and `rules::builtin::bind_builtin_sigma`
        // is what guarantees that order is `(A, B fst)` and not the reverse —
        // which for `Char`/`String` would be a type error, but for a `Σ` whose
        // two fields share a type would not be.
        Out::MaybeCharText(m) => match m {
            None => get_builtin_(tc.st, BuiltinId::BuiltinNothing)?,
            Some((c, s)) => {
                let kit = crate::primitive::build::get_sigma_kit(tc)?
                    .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())?;
                let con = tc.st.terms.con(
                    Tier::Scratch,
                    kit.con,
                    agda_syntax::common::ConOrigin::ConOSystem,
                    &[],
                );
                let x = lit(tc, Literal::LitChar(c));
                let y = lit(tc, Literal::LitString(s.into()));
                let pair = applys(tc, con, &[x, y]);
                let just = get_builtin_(tc.st, BuiltinId::BuiltinJust)?;
                applys(tc, just, &[pair])
            }
        },
        // `instance ToTerm Double where toTerm = return $ pure . Lit . LitFloat`.
        Out::Float(x) => lit(tc, Literal::LitFloat(x)),
        Out::MaybeWord(m) => {
            let v = m.map(|w| lit(tc, Literal::LitWord64(w)));
            maybe(tc, v)?
        }
        Out::MaybeInt(m) => {
            let v = match m {
                Some(n) => Some(integer(tc, &n)?),
                None => None,
            };
            maybe(tc, v)?
        }
        Out::IntPair(a, b) => int_pair(tc, &a, &b)?,
        // `instance (ToTerm a, ToTerm b) => ToTerm (a, b)` at `Word64`.
        Out::WordPair(a, b) => {
            let kit = crate::primitive::build::get_sigma_kit(tc)?
                .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())?;
            let con = tc.st.terms.con(
                Tier::Scratch,
                kit.con,
                agda_syntax::common::ConOrigin::ConOSystem,
                &[],
            );
            let x = lit(tc, Literal::LitWord64(a));
            let y = lit(tc, Literal::LitWord64(b));
            applys(tc, con, &[x, y])
        }
        // `instance ToTerm Fixity' where toTerm = (. theFixity) <$> toTerm`,
        // and `ToTerm Fixity` (`Primitive.hs:224`): `apply2 fixity a l` with
        // `ToTerm Associativity` (`assocLeft`/`assocRight`/`assocNon`) and
        // `ToTerm FixityLevel` (`unrelated`, or `apply1 related` of the level
        // as a `Double` literal).
        Out::Fixity(a, l) => {
            use agda_syntax::fixity::Associativity as A;
            let a = get_builtin_(
                tc.st,
                match a {
                    A::NonAssoc => BuiltinId::BuiltinAssocNon,
                    A::LeftAssoc => BuiltinId::BuiltinAssocLeft,
                    A::RightAssoc => BuiltinId::BuiltinAssocRight,
                },
            )?;
            let l = match l {
                None => get_builtin_(tc.st, BuiltinId::BuiltinPrecUnrelated)?,
                Some(x) => {
                    let related = get_builtin_(tc.st, BuiltinId::BuiltinPrecRelated)?;
                    let x = lit(tc, Literal::LitFloat(x));
                    applys(tc, related, &[x])
                }
            };
            let fixity = get_builtin_(tc.st, BuiltinId::BuiltinFixityFixity)?;
            applys(tc, fixity, &[a, l])
        }
        Out::MaybeIntPair(m) => {
            let v = match m {
                Some((a, b)) => Some(int_pair(tc, &a, &b)?),
                None => None,
            };
            maybe(tc, v)?
        }
        Out::MaybeFloat(m) => {
            let v = m.map(|x| lit(tc, Literal::LitFloat(x)));
            maybe(tc, v)?
        }
        Out::Refuse(why) => return Err(crate::monad::base::TCErr::NotImplemented(why)),
    })
}

/// `instance ToTerm a => ToTerm (Maybe a)`: `nothing`, or `apply1 just`.
fn maybe(tc: &mut Tc<'_>, v: Option<TermId>) -> TCM<TermId> {
    Ok(match v {
        None => get_builtin_(tc.st, BuiltinId::BuiltinNothing)?,
        Some(x) => {
            let just = get_builtin_(tc.st, BuiltinId::BuiltinJust)?;
            applys(tc, just, &[x])
        }
    })
}

/// `instance ToTerm Integer`:
///
/// ```haskell
/// let intToTerm = fromNat . fromIntegral . abs
/// let fromInt n | n >= 0    = apply pos    [defaultArg $ intToTerm n]
///               | otherwise = apply negsuc [defaultArg $ intToTerm (-n - 1)]
/// ```
fn integer(tc: &mut Tc<'_>, n: &BigInt) -> TCM<TermId> {
    let (c, k) = if n.sign() == num_bigint::Sign::Minus {
        (BuiltinId::BuiltinIntegerNegSuc, -n - 1u32)
    } else {
        (BuiltinId::BuiltinIntegerPos, n.clone())
    };
    let head = get_builtin_(tc.st, c)?;
    let k = lit(tc, Literal::LitNat(k));
    Ok(applys(tc, head, &[k]))
}

/// `instance (ToTerm a, ToTerm b) => ToTerm (a, b)` at `(Integer, Integer)`:
/// `apply2 (Con (sigmaCon sigKit) ConOSystem [])`; see the `MaybeCharText`
/// arm of [`encode`] for why only the two fields are supplied.
fn int_pair(tc: &mut Tc<'_>, a: &BigInt, b: &BigInt) -> TCM<TermId> {
    let kit = crate::primitive::build::get_sigma_kit(tc)?
        .ok_or_else(|| crate::monad::base::impossible::<()>().unwrap_err())?;
    let con = tc.st.terms.con(
        Tier::Scratch,
        kit.con,
        agda_syntax::common::ConOrigin::ConOSystem,
        &[],
    );
    let x = integer(tc, a)?;
    let y = integer(tc, b)?;
    Ok(applys(tc, con, &[x, y]))
}

/// `applys t vs = t `apply` map defaultArg vs`: visible, relevant application.
fn applys(tc: &mut Tc<'_>, f: TermId, args: &[TermId]) -> TermId {
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let es: Vec<crate::syntax_internal::Elim> = args
        .iter()
        .map(|&a| crate::syntax_internal::Elim::Apply(info, a))
        .collect();
    crate::substitute::apply_elims(&mut tc.st.terms, Tier::Scratch, f, &es)
}

/// `Lit l`, in [`Tier::Scratch`] as everything the evaluator builds is.
fn lit(tc: &mut Tc<'_>, l: Literal) -> TermId {
    let id = tc.st.terms.intern_literal(l);
    tc.st.terms.lit(Tier::Scratch, id)
}

/// `buildList`: `foldr cons nil`, with ``cons x xs = primCons `applys` [x, xs]``.
///
/// `applys` is `apply t . map defaultArg`, so both arguments are visible and
/// relevant.  The fold is a reverse loop rather than recursion because the
/// list is user-sized: a string
/// literal can be as long as the source file.
fn build_char_list(tc: &mut Tc<'_>, chars: &[u32]) -> TCM<TermId> {
    let nil = get_builtin_(tc.st, BuiltinId::BuiltinNil)?;
    let cons = get_builtin_(tc.st, BuiltinId::BuiltinCons)?;
    let info = tc
        .st
        .terms
        .intern_arg_info(agda_syntax::common::default_arg_info());
    let mut acc = nil;
    for &c in chars.iter().rev() {
        let x = lit(tc, Literal::LitChar(c));
        acc = crate::substitute::apply_elims(
            &mut tc.st.terms,
            Tier::Scratch,
            cons,
            &[
                crate::syntax_internal::Elim::Apply(info, x),
                crate::syntax_internal::Elim::Apply(info, acc),
            ],
        );
    }
    Ok(acc)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A sample argument list of the right literal shape for a row.
    fn sample(shape: Shape) -> Vec<Literal> {
        let c = Literal::LitChar(u32::from('a'));
        let n = Literal::LitNat(BigInt::from(97u32));
        let w = Literal::LitWord64(97);
        let s = Literal::LitString("ab".into());
        match shape {
            Shape::CharToBool | Shape::CharToChar | Shape::CharToNat | Shape::CharToString => {
                vec![c]
            }
            Shape::NatToChar | Shape::NatToWord | Shape::NatToString => vec![n],
            Shape::CharCharToBool => vec![c.clone(), c],
            Shape::WordToNat => vec![w],
            Shape::StringToCharList
            | Shape::StringToString
            | Shape::StringToMaybeCharString => vec![s],
            Shape::StringStringToString | Shape::StringStringToBool => vec![s.clone(), s],
            Shape::FloatToBool
            | Shape::FloatToMaybeWord
            | Shape::FloatToMaybeInt
            | Shape::FloatToIntPair
            | Shape::FloatToMaybeIntPair
            | Shape::FloatToString
            | Shape::FloatToFloat => vec![Literal::LitFloat(1.5)],
            Shape::FloatFloatToBool | Shape::FloatFloatToFloat => {
                vec![Literal::LitFloat(1.5), Literal::LitFloat(2.5)]
            }
            Shape::NatToFloat | Shape::IntToFloat => vec![n],
            Shape::IntIntToFloat | Shape::IntIntToMaybeFloat => vec![n.clone(), n],
        }
    }

    /// **The producer/consumer check.**  A row in [`ROWS`] gets a table entry
    /// and an arity for free, but its *body* is a separate `match` in
    /// [`apply`], and a row with a table entry and no body would be a
    /// primitive that declares, typechecks, and then never computes.  That is
    /// this project's signature defect and this is the test that prevents it.
    #[test]
    fn every_row_has_a_body() {
        for &(p, shape) in ROWS {
            let args = sample(shape);
            assert!(
                apply(p, &args).is_some(),
                "{p:?} is in ROWS but `apply` has no arm for it"
            );
        }
    }

    /// And the converse: the arity in [`ROWS`] is the number of arguments the
    /// body actually reads.  A row whose `Shape` said 1 and whose body indexed
    /// `args[1]` would panic in the evaluator; here it returns `None`, which
    /// this catches.
    #[test]
    fn arity_is_what_the_body_reads() {
        for &(p, shape) in ROWS {
            let full = sample(shape);
            assert_eq!(full.len() as u32, shape.arity(), "{p:?}");
            if shape.arity() > 0 {
                let short = &full[..full.len() - 1];
                assert!(
                    apply(p, short).is_none(),
                    "{p:?} fired with {} argument(s) when its arity is {}",
                    short.len(),
                    shape.arity()
                );
            }
        }
    }

    /// A literal of the wrong variant is `NoReduction`, never a panic and
    /// never a guess.
    #[test]
    fn a_wrong_literal_goes_stuck() {
        for &(p, shape) in ROWS {
            // A `LitFloat` is the wrong variant for every non-float row and a
            // `LitChar` for every float one.
            let w = match sample(shape).first() {
                Some(Literal::LitFloat(_)) => Literal::LitChar(u32::from('a')),
                _ => Literal::LitFloat(1.0),
            };
            let wrong: Vec<Literal> = sample(shape).iter().map(|_| w.clone()).collect();
            assert!(apply(p, &wrong).is_none(), "{p:?}");
        }
    }

    /// `T.uncons`, including the case `every_row_has_a_body`'s sample cannot
    /// reach: the empty string, which is the only input that answers `Nothing`
    /// and so the only one whose result is not a `Σ` at all.
    ///
    /// The `(head, tail)` order is checked here *and* in
    /// `scripts/sigma-builtin-oracle.sh`, from opposite ends: this pins the
    /// Haskell function, the oracle pins that `fst` and `snd` project the two
    /// components the right way round once `{-# BUILTIN SIGMA #-}` has bound
    /// them.  Neither alone would catch a swap.
    #[test]
    fn uncons_splits_off_the_first_code_point() {
        let go = |s: &str| apply(PrimitiveId::PrimStringUncons, &[Literal::LitString(s.into())]);
        assert_eq!(go(""), Some(Out::MaybeCharText(None)));
        assert_eq!(
            go("abc"),
            Some(Out::MaybeCharText(Some((u32::from('a'), "bc".to_owned()))))
        );
        assert_eq!(
            go("a"),
            Some(Out::MaybeCharText(Some((u32::from('a'), String::new()))))
        );
        // A code point, not a byte: `Text`'s `uncons` and `str::chars` agree.
        assert_eq!(
            go("λx"),
            Some(Out::MaybeCharText(Some((u32::from('λ'), "x".to_owned()))))
        );
    }

    /// `integerToChar`'s two non-obvious clauses, which the oracle checks
    /// against the reference binary and this pins in isolation.
    #[test]
    fn integer_to_char_wraps_and_replaces_surrogates() {
        let c = |n: i64| integer_to_char(&BigInt::from(n));
        assert_eq!(c(97), 97);
        // `mod 0x110000`, not a clamp and not a rejection.
        assert_eq!(c(0x11_0000), 0);
        assert_eq!(c(0x11_0000 + 97), 97);
        // Haskell's `mod` is non-negative for a positive divisor.
        assert_eq!(c(-1), 0x10_FFFF);
        // Surrogates become U+FFFD.
        assert_eq!(c(0xD800), 0xFFFD);
        assert_eq!(c(0xDFFF), 0xFFFD);
        assert_eq!(c(0xD7FF), 0xD7FF);
        assert_eq!(c(0xE000), 0xE000);
    }

    /// `fromIntegral :: Nat -> Word64` is `n mod 2^64`, both directions.
    #[test]
    fn word64_from_integer_wraps() {
        let w = |n: BigInt| word64_from_integer(&n);
        assert_eq!(w(BigInt::from(65u32)), 65);
        assert_eq!(w(BigInt::from(u64::MAX)), u64::MAX);
        assert_eq!(w(BigInt::from(u64::MAX) + 1u32), 0);
        assert_eq!(w(BigInt::from(-1i32)), u64::MAX);
    }

    /// `showChar'` escapes `"` even though `"` is printable — the clause that
    /// `render_lit_char` alone does not have.
    #[test]
    fn show_char_escapes_the_double_quote() {
        let show = |c: char| match apply(PrimitiveId::PrimShowChar, &[Literal::LitChar(u32::from(c))]) {
            Some(Out::Text(s)) => s,
            other => panic!("{other:?}"),
        };
        assert_eq!(show('a'), "'a'");
        assert_eq!(show('\n'), "'\\n'");
        assert_eq!(show('\\'), "'\\\\'");
        assert_eq!(show('"'), "'\\\"'");
        // A single quote is printable and `showChar'` leaves it alone, so
        // upstream really does print `'''`.
        assert_eq!(show('\''), "'''");
    }
}

/// `primType (undefined :: [Char] -> Text)`, for `primStringFromList`.
///
/// Not a row of [`ROWS`]: that table's rows decode *literal* arguments, and
/// this one's argument is a list that has to be walked cell by cell, which is
/// [`crate::reduce`]'s `Frame::ListWalk`.  Only the type is shared, so only the
/// type lives here, built with the same helpers the rows use.
pub(crate) fn char_list_to_string_type(tc: &mut Tc<'_>) -> TCM<Type> {
    let mut b = Build::new(tc);
    let c = get_builtin_(b.tc.st, BuiltinId::BuiltinChar)?;
    let a = t_list(&mut b, c)?;
    let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
    Ok(fun(&mut b, a, r))
}

/// `Integer -> String`, `primShowInteger`'s type (`Primitive.hs`
/// `mkPrimFun1`'s `Integer` is `BUILTIN INTEGER`).
pub(crate) fn integer_to_string_type(tc: &mut Tc<'_>) -> TCM<Type> {
    let mut b = Build::new(tc);
    let a = t_builtin(&mut b, BuiltinId::BuiltinInteger)?;
    let r = t_builtin(&mut b, BuiltinId::BuiltinString)?;
    Ok(fun(&mut b, a, r))
}

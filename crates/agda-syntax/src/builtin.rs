//! Mirrors `Agda.Syntax.Builtin`.
//!
//! The names of everything a source file can bind with a `{-# BUILTIN X Y #-}`
//! pragma or a `primitive` block.  Matching is *by string*: the pragma names
//! the builtin with a literal such as `NATURAL` or `primTransp`, so the
//! spellings below are load-bearing and are transcribed verbatim from the
//! Haskell `getBuiltinId` tables.
//!
//! See `Agda.TypeChecking.Monad.Builtin` for what the type checker then does
//! with them.
//!
//! # Deviation from the Haskell original
//!
//! * Upstream additionally defines ~200 lower-case aliases (`builtinNat =
//!   BuiltinNat`, `builtinSubOut = PrimSubOut`, ...) so that call sites can
//!   write a value rather than a constructor.  In Rust the variants are
//!   already values ([`BuiltinId::BuiltinNat`]), so the aliases are dropped;
//!   nothing is lost, since they were definitionally the constructors.
//! * `BuiltinQuantityω` is spelled [`BuiltinId::BuiltinQuantityOmega`] to keep
//!   identifiers ASCII (a Latin/Greek mixed-script identifier trips rustc's
//!   `mixed_script_confusables` lint).  Its *string*, `"QUANTITY-ω"`, is
//!   unchanged, which is the part the pragma matches on.
//! * `Enum`/`Bounded` become the [`BuiltinId::ALL`] and [`PrimitiveId::ALL`]
//!   slices, in declaration order, which is what upstream's `[minBound ..]`
//!   enumerations are used for.
//! * `getBuiltinId` returns `&'static str` rather than an allocated `String`.
//!
//! # Mikan
//!
//! The Mikan fork (`Mikan.Syntax.Builtin`) carries a *different, smaller* set.
//! Agda's set is the one ported here; the differences, as of the trees this
//! port was taken from, are:
//!
//! Renamed (Mikan calls `Set` `Type`):
//!
//! | Agda                 | Mikan                 | string: Agda -> Mikan     |
//! |----------------------|-----------------------|---------------------------|
//! | `BuiltinSet`         | `BuiltinType`         | `TYPE` (unchanged)        |
//! | `BuiltinSetOmega`    | `BuiltinTypeOmega`    | `SETOMEGA` -> `TYPEOMEGA` |
//! | `BuiltinAgdaSortSet` | `BuiltinAgdaSortType` | `AGDASORTSET` -> `AGDASORTTYPE` |
//!
//! Only in Mikan: `BuiltinCofUniv` (`"COFUNIV"`), the universe of cofibrations;
//! it is also listed in Mikan's `builtinsNoDef`.
//!
//! Only in Agda (absent from Mikan): `BuiltinWord64`, `BuiltinIO`,
//! `BuiltinAgdaLitWord64`, `BuiltinAgdaTCMWorkOnTypes`, `BuiltinRewrite`, the
//! sized-types group (`BuiltinSizeUniv`, `BuiltinSize`, `BuiltinSizeLt`,
//! `BuiltinSizeSuc`, `BuiltinSizeInf`, `BuiltinSizeMax` — so Mikan has no
//! `sizeBuiltins` list and its `builtinsNoDef` does not prepend one), the
//! coinduction group (`BuiltinInf`, `BuiltinSharp`, `BuiltinFlat`), and the
//! modality-reflection group (`BuiltinRelevance`, `BuiltinRelevant`,
//! `BuiltinIrrelevant`, `BuiltinQuantity`, `BuiltinQuantity0`,
//! `BuiltinQuantityω`, `BuiltinModality`, `BuiltinModalityConstructor`).
//!
//! Primitives only in Agda: `PrimWord64FromNat`, `PrimWord64ToNat`,
//! `PrimWord64ToNatInjective`, `PrimFloatToWord64`,
//! `PrimFloatToWord64Injective`, `PrimErase`, `PrimEraseEquality`,
//! `PrimQNameToWord64s`, `PrimQNameToWord64sInjective`, `PrimLockUniv`.
//! Mikan adds no primitives.
//!
//! When the dialect flag lands, the Mikan set should be expressed as a filter
//! plus a rename on this table rather than as a second copy of it.

use crate::position::KillRange;

/* -------------------------------------------------------------------------- */
/* SomeBuiltin                                                                */
/* -------------------------------------------------------------------------- */

/// Either a [`BuiltinId`] or a [`PrimitiveId`], for the lookups that accept
/// both.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum SomeBuiltin {
    BuiltinName(BuiltinId),
    PrimitiveName(PrimitiveId),
}

/// `IsBuiltin`: things convertible to a [`SomeBuiltin`].
pub trait IsBuiltin {
    /// Convert this value to a builtin.
    fn some_builtin(&self) -> SomeBuiltin;

    /// The identifier as it is written in a pragma, generally used for error
    /// messages.
    fn get_builtin_id(&self) -> &'static str;
}

impl IsBuiltin for SomeBuiltin {
    fn some_builtin(&self) -> SomeBuiltin {
        *self
    }

    fn get_builtin_id(&self) -> &'static str {
        match self {
            SomeBuiltin::BuiltinName(x) => x.get_builtin_id(),
            SomeBuiltin::PrimitiveName(x) => x.get_builtin_id(),
        }
    }
}

impl KillRange for SomeBuiltin {
    fn kill_range(self) -> Self {
        self
    }
}

impl std::fmt::Display for SomeBuiltin {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.get_builtin_id())
    }
}

impl From<BuiltinId> for SomeBuiltin {
    fn from(x: BuiltinId) -> SomeBuiltin {
        SomeBuiltin::BuiltinName(x)
    }
}

impl From<PrimitiveId> for SomeBuiltin {
    fn from(x: PrimitiveId) -> SomeBuiltin {
        SomeBuiltin::PrimitiveName(x)
    }
}

/* -------------------------------------------------------------------------- */
/* Builtins                                                                   */
/* -------------------------------------------------------------------------- */

/// A builtin name, bound by a `{-# BUILTIN #-}` pragma.
///
/// The variants are in the Haskell declaration order, which is also the `Ord`
/// order upstream (the `Ord` instance is derived from the `Enum` order); code
/// that sorts builtins therefore agrees with Agda.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
#[allow(clippy::enum_variant_names)]
pub enum BuiltinId {
    BuiltinNat,
    BuiltinSuc,
    BuiltinZero,
    BuiltinNatPlus,
    BuiltinNatMinus,
    BuiltinNatTimes,
    BuiltinNatDivSucAux,
    BuiltinNatModSucAux,
    BuiltinNatEquals,
    BuiltinNatLess,
    BuiltinWord64,
    BuiltinInteger,
    BuiltinIntegerPos,
    BuiltinIntegerNegSuc,
    BuiltinFloat,
    BuiltinChar,
    BuiltinString,
    BuiltinUnit,
    BuiltinUnitUnit,
    BuiltinSigma,
    BuiltinSigmaCon,
    BuiltinBool,
    BuiltinTrue,
    BuiltinFalse,
    BuiltinList,
    BuiltinNil,
    BuiltinCons,
    BuiltinMaybe,
    BuiltinNothing,
    BuiltinJust,
    BuiltinIO,
    BuiltinPath,
    BuiltinPathP,
    BuiltinIntervalUniv,
    BuiltinInterval,
    BuiltinIZero,
    BuiltinIOne,
    BuiltinPartial,
    BuiltinPartialP,
    BuiltinIsOne,
    BuiltinItIsOne,
    BuiltinEquiv,
    BuiltinEquivFun,
    BuiltinEquivProof,
    BuiltinTranspProof,
    BuiltinIsOne1,
    BuiltinIsOne2,
    BuiltinIsOneEmpty,
    BuiltinSub,
    BuiltinSubIn,
    BuiltinSizeUniv,
    BuiltinSize,
    BuiltinSizeLt,
    BuiltinSizeSuc,
    BuiltinSizeInf,
    BuiltinSizeMax,
    BuiltinInf,
    BuiltinSharp,
    BuiltinFlat,
    BuiltinEquality,
    BuiltinRefl,
    BuiltinRewrite,
    BuiltinLevelMax,
    BuiltinLevel,
    BuiltinLevelZero,
    BuiltinLevelSuc,
    BuiltinProp,
    BuiltinSet,
    BuiltinStrictSet,
    BuiltinPropOmega,
    BuiltinSetOmega,
    BuiltinSSetOmega,
    BuiltinLevelUniv,
    BuiltinFromNat,
    BuiltinFromNeg,
    BuiltinFromString,
    BuiltinQName,
    BuiltinAgdaSort,
    BuiltinAgdaSortSet,
    BuiltinAgdaSortLit,
    BuiltinAgdaSortProp,
    BuiltinAgdaSortPropLit,
    BuiltinAgdaSortInf,
    BuiltinAgdaSortUnsupported,
    BuiltinHiding,
    BuiltinHidden,
    BuiltinInstance,
    BuiltinVisible,
    BuiltinRelevance,
    BuiltinRelevant,
    BuiltinIrrelevant,
    BuiltinQuantity,
    BuiltinQuantity0,
    /// Spelled `BuiltinQuantityω` upstream; the Greek letter is written out
    /// here so the identifier stays ASCII.
    BuiltinQuantityOmega,
    BuiltinModality,
    BuiltinModalityConstructor,
    BuiltinAssoc,
    BuiltinAssocLeft,
    BuiltinAssocRight,
    BuiltinAssocNon,
    BuiltinPrecedence,
    BuiltinPrecRelated,
    BuiltinPrecUnrelated,
    BuiltinFixity,
    BuiltinFixityFixity,
    BuiltinArg,
    BuiltinArgInfo,
    BuiltinArgArgInfo,
    BuiltinArgArg,
    BuiltinAbs,
    BuiltinAbsAbs,
    BuiltinAgdaTerm,
    BuiltinAgdaTermVar,
    BuiltinAgdaTermLam,
    BuiltinAgdaTermExtLam,
    BuiltinAgdaTermDef,
    BuiltinAgdaTermCon,
    BuiltinAgdaTermPi,
    BuiltinAgdaTermSort,
    BuiltinAgdaTermLit,
    BuiltinAgdaTermUnsupported,
    BuiltinAgdaTermMeta,
    BuiltinAgdaErrorPart,
    BuiltinAgdaErrorPartString,
    BuiltinAgdaErrorPartTerm,
    BuiltinAgdaErrorPartPatt,
    BuiltinAgdaErrorPartName,
    BuiltinAgdaLiteral,
    BuiltinAgdaLitNat,
    BuiltinAgdaLitWord64,
    BuiltinAgdaLitFloat,
    BuiltinAgdaLitChar,
    BuiltinAgdaLitString,
    BuiltinAgdaLitQName,
    BuiltinAgdaLitMeta,
    BuiltinAgdaClause,
    BuiltinAgdaClauseClause,
    BuiltinAgdaClauseAbsurd,
    BuiltinAgdaPattern,
    BuiltinAgdaPatVar,
    BuiltinAgdaPatCon,
    BuiltinAgdaPatDot,
    BuiltinAgdaPatLit,
    BuiltinAgdaPatProj,
    BuiltinAgdaPatAbsurd,
    BuiltinAgdaDefinitionFunDef,
    BuiltinAgdaDefinitionDataDef,
    BuiltinAgdaDefinitionRecordDef,
    BuiltinAgdaDefinitionDataConstructor,
    BuiltinAgdaDefinitionPostulate,
    BuiltinAgdaDefinitionPrimitive,
    BuiltinAgdaDefinition,
    BuiltinAgdaMeta,
    BuiltinAgdaTCM,
    BuiltinAgdaTCMReturn,
    BuiltinAgdaTCMBind,
    BuiltinAgdaTCMUnify,
    BuiltinAgdaTCMTypeError,
    BuiltinAgdaTCMInferType,
    BuiltinAgdaTCMCheckType,
    BuiltinAgdaTCMNormalise,
    BuiltinAgdaTCMReduce,
    BuiltinAgdaTCMCatchError,
    BuiltinAgdaTCMGetContext,
    BuiltinAgdaTCMExtendContext,
    BuiltinAgdaTCMInContext,
    BuiltinAgdaTCMFreshName,
    BuiltinAgdaTCMDeclareDef,
    BuiltinAgdaTCMDeclarePostulate,
    BuiltinAgdaTCMDeclareData,
    BuiltinAgdaTCMDefineData,
    BuiltinAgdaTCMDefineFun,
    BuiltinAgdaTCMGetType,
    BuiltinAgdaTCMGetDefinition,
    BuiltinAgdaTCMBlock,
    BuiltinAgdaTCMCommit,
    BuiltinAgdaTCMQuoteTerm,
    BuiltinAgdaTCMUnquoteTerm,
    BuiltinAgdaTCMQuoteOmegaTerm,
    BuiltinAgdaTCMIsMacro,
    BuiltinAgdaTCMWithNormalisation,
    BuiltinAgdaTCMWithReconstructed,
    BuiltinAgdaTCMWithExpandLast,
    BuiltinAgdaTCMWithReduceDefs,
    BuiltinAgdaTCMAskNormalisation,
    BuiltinAgdaTCMAskReconstructed,
    BuiltinAgdaTCMAskExpandLast,
    BuiltinAgdaTCMAskReduceDefs,
    BuiltinAgdaTCMFormatErrorParts,
    BuiltinAgdaTCMDebugPrint,
    BuiltinAgdaTCMNoConstraints,
    BuiltinAgdaTCMWorkOnTypes,
    BuiltinAgdaTCMRunSpeculative,
    BuiltinAgdaTCMExec,
    BuiltinAgdaTCMCheckFromString,
    BuiltinAgdaTCMGetInstances,
    BuiltinAgdaTCMSolveInstances,
    BuiltinAgdaTCMPragmaForeign,
    BuiltinAgdaTCMPragmaCompile,
    BuiltinAgdaBlocker,
    BuiltinAgdaBlockerAny,
    BuiltinAgdaBlockerAll,
    BuiltinAgdaBlockerMeta,
}

impl BuiltinId {
    /// Every builtin, in declaration order.  Upstream's `[minBound ..]`.
    pub const ALL: &'static [BuiltinId] = &[
        BuiltinId::BuiltinNat,
        BuiltinId::BuiltinSuc,
        BuiltinId::BuiltinZero,
        BuiltinId::BuiltinNatPlus,
        BuiltinId::BuiltinNatMinus,
        BuiltinId::BuiltinNatTimes,
        BuiltinId::BuiltinNatDivSucAux,
        BuiltinId::BuiltinNatModSucAux,
        BuiltinId::BuiltinNatEquals,
        BuiltinId::BuiltinNatLess,
        BuiltinId::BuiltinWord64,
        BuiltinId::BuiltinInteger,
        BuiltinId::BuiltinIntegerPos,
        BuiltinId::BuiltinIntegerNegSuc,
        BuiltinId::BuiltinFloat,
        BuiltinId::BuiltinChar,
        BuiltinId::BuiltinString,
        BuiltinId::BuiltinUnit,
        BuiltinId::BuiltinUnitUnit,
        BuiltinId::BuiltinSigma,
        BuiltinId::BuiltinSigmaCon,
        BuiltinId::BuiltinBool,
        BuiltinId::BuiltinTrue,
        BuiltinId::BuiltinFalse,
        BuiltinId::BuiltinList,
        BuiltinId::BuiltinNil,
        BuiltinId::BuiltinCons,
        BuiltinId::BuiltinMaybe,
        BuiltinId::BuiltinNothing,
        BuiltinId::BuiltinJust,
        BuiltinId::BuiltinIO,
        BuiltinId::BuiltinPath,
        BuiltinId::BuiltinPathP,
        BuiltinId::BuiltinIntervalUniv,
        BuiltinId::BuiltinInterval,
        BuiltinId::BuiltinIZero,
        BuiltinId::BuiltinIOne,
        BuiltinId::BuiltinPartial,
        BuiltinId::BuiltinPartialP,
        BuiltinId::BuiltinIsOne,
        BuiltinId::BuiltinItIsOne,
        BuiltinId::BuiltinEquiv,
        BuiltinId::BuiltinEquivFun,
        BuiltinId::BuiltinEquivProof,
        BuiltinId::BuiltinTranspProof,
        BuiltinId::BuiltinIsOne1,
        BuiltinId::BuiltinIsOne2,
        BuiltinId::BuiltinIsOneEmpty,
        BuiltinId::BuiltinSub,
        BuiltinId::BuiltinSubIn,
        BuiltinId::BuiltinSizeUniv,
        BuiltinId::BuiltinSize,
        BuiltinId::BuiltinSizeLt,
        BuiltinId::BuiltinSizeSuc,
        BuiltinId::BuiltinSizeInf,
        BuiltinId::BuiltinSizeMax,
        BuiltinId::BuiltinInf,
        BuiltinId::BuiltinSharp,
        BuiltinId::BuiltinFlat,
        BuiltinId::BuiltinEquality,
        BuiltinId::BuiltinRefl,
        BuiltinId::BuiltinRewrite,
        BuiltinId::BuiltinLevelMax,
        BuiltinId::BuiltinLevel,
        BuiltinId::BuiltinLevelZero,
        BuiltinId::BuiltinLevelSuc,
        BuiltinId::BuiltinProp,
        BuiltinId::BuiltinSet,
        BuiltinId::BuiltinStrictSet,
        BuiltinId::BuiltinPropOmega,
        BuiltinId::BuiltinSetOmega,
        BuiltinId::BuiltinSSetOmega,
        BuiltinId::BuiltinLevelUniv,
        BuiltinId::BuiltinFromNat,
        BuiltinId::BuiltinFromNeg,
        BuiltinId::BuiltinFromString,
        BuiltinId::BuiltinQName,
        BuiltinId::BuiltinAgdaSort,
        BuiltinId::BuiltinAgdaSortSet,
        BuiltinId::BuiltinAgdaSortLit,
        BuiltinId::BuiltinAgdaSortProp,
        BuiltinId::BuiltinAgdaSortPropLit,
        BuiltinId::BuiltinAgdaSortInf,
        BuiltinId::BuiltinAgdaSortUnsupported,
        BuiltinId::BuiltinHiding,
        BuiltinId::BuiltinHidden,
        BuiltinId::BuiltinInstance,
        BuiltinId::BuiltinVisible,
        BuiltinId::BuiltinRelevance,
        BuiltinId::BuiltinRelevant,
        BuiltinId::BuiltinIrrelevant,
        BuiltinId::BuiltinQuantity,
        BuiltinId::BuiltinQuantity0,
        BuiltinId::BuiltinQuantityOmega,
        BuiltinId::BuiltinModality,
        BuiltinId::BuiltinModalityConstructor,
        BuiltinId::BuiltinAssoc,
        BuiltinId::BuiltinAssocLeft,
        BuiltinId::BuiltinAssocRight,
        BuiltinId::BuiltinAssocNon,
        BuiltinId::BuiltinPrecedence,
        BuiltinId::BuiltinPrecRelated,
        BuiltinId::BuiltinPrecUnrelated,
        BuiltinId::BuiltinFixity,
        BuiltinId::BuiltinFixityFixity,
        BuiltinId::BuiltinArg,
        BuiltinId::BuiltinArgInfo,
        BuiltinId::BuiltinArgArgInfo,
        BuiltinId::BuiltinArgArg,
        BuiltinId::BuiltinAbs,
        BuiltinId::BuiltinAbsAbs,
        BuiltinId::BuiltinAgdaTerm,
        BuiltinId::BuiltinAgdaTermVar,
        BuiltinId::BuiltinAgdaTermLam,
        BuiltinId::BuiltinAgdaTermExtLam,
        BuiltinId::BuiltinAgdaTermDef,
        BuiltinId::BuiltinAgdaTermCon,
        BuiltinId::BuiltinAgdaTermPi,
        BuiltinId::BuiltinAgdaTermSort,
        BuiltinId::BuiltinAgdaTermLit,
        BuiltinId::BuiltinAgdaTermUnsupported,
        BuiltinId::BuiltinAgdaTermMeta,
        BuiltinId::BuiltinAgdaErrorPart,
        BuiltinId::BuiltinAgdaErrorPartString,
        BuiltinId::BuiltinAgdaErrorPartTerm,
        BuiltinId::BuiltinAgdaErrorPartPatt,
        BuiltinId::BuiltinAgdaErrorPartName,
        BuiltinId::BuiltinAgdaLiteral,
        BuiltinId::BuiltinAgdaLitNat,
        BuiltinId::BuiltinAgdaLitWord64,
        BuiltinId::BuiltinAgdaLitFloat,
        BuiltinId::BuiltinAgdaLitChar,
        BuiltinId::BuiltinAgdaLitString,
        BuiltinId::BuiltinAgdaLitQName,
        BuiltinId::BuiltinAgdaLitMeta,
        BuiltinId::BuiltinAgdaClause,
        BuiltinId::BuiltinAgdaClauseClause,
        BuiltinId::BuiltinAgdaClauseAbsurd,
        BuiltinId::BuiltinAgdaPattern,
        BuiltinId::BuiltinAgdaPatVar,
        BuiltinId::BuiltinAgdaPatCon,
        BuiltinId::BuiltinAgdaPatDot,
        BuiltinId::BuiltinAgdaPatLit,
        BuiltinId::BuiltinAgdaPatProj,
        BuiltinId::BuiltinAgdaPatAbsurd,
        BuiltinId::BuiltinAgdaDefinitionFunDef,
        BuiltinId::BuiltinAgdaDefinitionDataDef,
        BuiltinId::BuiltinAgdaDefinitionRecordDef,
        BuiltinId::BuiltinAgdaDefinitionDataConstructor,
        BuiltinId::BuiltinAgdaDefinitionPostulate,
        BuiltinId::BuiltinAgdaDefinitionPrimitive,
        BuiltinId::BuiltinAgdaDefinition,
        BuiltinId::BuiltinAgdaMeta,
        BuiltinId::BuiltinAgdaTCM,
        BuiltinId::BuiltinAgdaTCMReturn,
        BuiltinId::BuiltinAgdaTCMBind,
        BuiltinId::BuiltinAgdaTCMUnify,
        BuiltinId::BuiltinAgdaTCMTypeError,
        BuiltinId::BuiltinAgdaTCMInferType,
        BuiltinId::BuiltinAgdaTCMCheckType,
        BuiltinId::BuiltinAgdaTCMNormalise,
        BuiltinId::BuiltinAgdaTCMReduce,
        BuiltinId::BuiltinAgdaTCMCatchError,
        BuiltinId::BuiltinAgdaTCMGetContext,
        BuiltinId::BuiltinAgdaTCMExtendContext,
        BuiltinId::BuiltinAgdaTCMInContext,
        BuiltinId::BuiltinAgdaTCMFreshName,
        BuiltinId::BuiltinAgdaTCMDeclareDef,
        BuiltinId::BuiltinAgdaTCMDeclarePostulate,
        BuiltinId::BuiltinAgdaTCMDeclareData,
        BuiltinId::BuiltinAgdaTCMDefineData,
        BuiltinId::BuiltinAgdaTCMDefineFun,
        BuiltinId::BuiltinAgdaTCMGetType,
        BuiltinId::BuiltinAgdaTCMGetDefinition,
        BuiltinId::BuiltinAgdaTCMBlock,
        BuiltinId::BuiltinAgdaTCMCommit,
        BuiltinId::BuiltinAgdaTCMQuoteTerm,
        BuiltinId::BuiltinAgdaTCMUnquoteTerm,
        BuiltinId::BuiltinAgdaTCMQuoteOmegaTerm,
        BuiltinId::BuiltinAgdaTCMIsMacro,
        BuiltinId::BuiltinAgdaTCMWithNormalisation,
        BuiltinId::BuiltinAgdaTCMWithReconstructed,
        BuiltinId::BuiltinAgdaTCMWithExpandLast,
        BuiltinId::BuiltinAgdaTCMWithReduceDefs,
        BuiltinId::BuiltinAgdaTCMAskNormalisation,
        BuiltinId::BuiltinAgdaTCMAskReconstructed,
        BuiltinId::BuiltinAgdaTCMAskExpandLast,
        BuiltinId::BuiltinAgdaTCMAskReduceDefs,
        BuiltinId::BuiltinAgdaTCMFormatErrorParts,
        BuiltinId::BuiltinAgdaTCMDebugPrint,
        BuiltinId::BuiltinAgdaTCMNoConstraints,
        BuiltinId::BuiltinAgdaTCMWorkOnTypes,
        BuiltinId::BuiltinAgdaTCMRunSpeculative,
        BuiltinId::BuiltinAgdaTCMExec,
        BuiltinId::BuiltinAgdaTCMCheckFromString,
        BuiltinId::BuiltinAgdaTCMGetInstances,
        BuiltinId::BuiltinAgdaTCMSolveInstances,
        BuiltinId::BuiltinAgdaTCMPragmaForeign,
        BuiltinId::BuiltinAgdaTCMPragmaCompile,
        BuiltinId::BuiltinAgdaBlocker,
        BuiltinId::BuiltinAgdaBlockerAny,
        BuiltinId::BuiltinAgdaBlockerAll,
        BuiltinId::BuiltinAgdaBlockerMeta,
    ];

    /// The string that names this builtin in a `BUILTIN` pragma.
    pub const fn as_str(self) -> &'static str {
        match self {
            BuiltinId::BuiltinNat => "NATURAL",
            BuiltinId::BuiltinSuc => "SUC",
            BuiltinId::BuiltinZero => "ZERO",
            BuiltinId::BuiltinNatPlus => "NATPLUS",
            BuiltinId::BuiltinNatMinus => "NATMINUS",
            BuiltinId::BuiltinNatTimes => "NATTIMES",
            BuiltinId::BuiltinNatDivSucAux => "NATDIVSUCAUX",
            BuiltinId::BuiltinNatModSucAux => "NATMODSUCAUX",
            BuiltinId::BuiltinNatEquals => "NATEQUALS",
            BuiltinId::BuiltinNatLess => "NATLESS",
            BuiltinId::BuiltinWord64 => "WORD64",
            BuiltinId::BuiltinInteger => "INTEGER",
            BuiltinId::BuiltinIntegerPos => "INTEGERPOS",
            BuiltinId::BuiltinIntegerNegSuc => "INTEGERNEGSUC",
            BuiltinId::BuiltinFloat => "FLOAT",
            BuiltinId::BuiltinChar => "CHAR",
            BuiltinId::BuiltinString => "STRING",
            BuiltinId::BuiltinUnit => "UNIT",
            BuiltinId::BuiltinUnitUnit => "UNITUNIT",
            BuiltinId::BuiltinSigma => "SIGMA",
            BuiltinId::BuiltinSigmaCon => "SIGMACON",
            BuiltinId::BuiltinBool => "BOOL",
            BuiltinId::BuiltinTrue => "TRUE",
            BuiltinId::BuiltinFalse => "FALSE",
            BuiltinId::BuiltinList => "LIST",
            BuiltinId::BuiltinNil => "NIL",
            BuiltinId::BuiltinCons => "CONS",
            BuiltinId::BuiltinMaybe => "MAYBE",
            BuiltinId::BuiltinNothing => "NOTHING",
            BuiltinId::BuiltinJust => "JUST",
            BuiltinId::BuiltinIO => "IO",
            BuiltinId::BuiltinPath => "PATH",
            BuiltinId::BuiltinPathP => "PATHP",
            BuiltinId::BuiltinIntervalUniv => "CUBEINTERVALUNIV",
            BuiltinId::BuiltinInterval => "INTERVAL",
            BuiltinId::BuiltinIZero => "IZERO",
            BuiltinId::BuiltinIOne => "IONE",
            BuiltinId::BuiltinPartial => "PARTIAL",
            BuiltinId::BuiltinPartialP => "PARTIALP",
            BuiltinId::BuiltinIsOne => "ISONE",
            BuiltinId::BuiltinItIsOne => "ITISONE",
            BuiltinId::BuiltinEquiv => "EQUIV",
            BuiltinId::BuiltinEquivFun => "EQUIVFUN",
            BuiltinId::BuiltinEquivProof => "EQUIVPROOF",
            BuiltinId::BuiltinTranspProof => "TRANSPPROOF",
            BuiltinId::BuiltinIsOne1 => "ISONE1",
            BuiltinId::BuiltinIsOne2 => "ISONE2",
            BuiltinId::BuiltinIsOneEmpty => "ISONEEMPTY",
            BuiltinId::BuiltinSub => "SUB",
            BuiltinId::BuiltinSubIn => "SUBIN",
            BuiltinId::BuiltinSizeUniv => "SIZEUNIV",
            BuiltinId::BuiltinSize => "SIZE",
            BuiltinId::BuiltinSizeLt => "SIZELT",
            BuiltinId::BuiltinSizeSuc => "SIZESUC",
            BuiltinId::BuiltinSizeInf => "SIZEINF",
            BuiltinId::BuiltinSizeMax => "SIZEMAX",
            BuiltinId::BuiltinInf => "INFINITY",
            BuiltinId::BuiltinSharp => "SHARP",
            BuiltinId::BuiltinFlat => "FLAT",
            BuiltinId::BuiltinEquality => "EQUALITY",
            BuiltinId::BuiltinRefl => "REFL",
            BuiltinId::BuiltinRewrite => "REWRITE",
            BuiltinId::BuiltinLevelMax => "LEVELMAX",
            BuiltinId::BuiltinLevel => "LEVEL",
            BuiltinId::BuiltinLevelZero => "LEVELZERO",
            BuiltinId::BuiltinLevelSuc => "LEVELSUC",
            BuiltinId::BuiltinProp => "PROP",
            BuiltinId::BuiltinSet => "TYPE",
            BuiltinId::BuiltinStrictSet => "STRICTSET",
            BuiltinId::BuiltinPropOmega => "PROPOMEGA",
            BuiltinId::BuiltinSetOmega => "SETOMEGA",
            BuiltinId::BuiltinSSetOmega => "STRICTSETOMEGA",
            BuiltinId::BuiltinLevelUniv => "LEVELUNIV",
            BuiltinId::BuiltinFromNat => "FROMNAT",
            BuiltinId::BuiltinFromNeg => "FROMNEG",
            BuiltinId::BuiltinFromString => "FROMSTRING",
            BuiltinId::BuiltinQName => "QNAME",
            BuiltinId::BuiltinAgdaSort => "AGDASORT",
            BuiltinId::BuiltinAgdaSortSet => "AGDASORTSET",
            BuiltinId::BuiltinAgdaSortLit => "AGDASORTLIT",
            BuiltinId::BuiltinAgdaSortProp => "AGDASORTPROP",
            BuiltinId::BuiltinAgdaSortPropLit => "AGDASORTPROPLIT",
            BuiltinId::BuiltinAgdaSortInf => "AGDASORTINF",
            BuiltinId::BuiltinAgdaSortUnsupported => "AGDASORTUNSUPPORTED",
            BuiltinId::BuiltinHiding => "HIDING",
            BuiltinId::BuiltinHidden => "HIDDEN",
            BuiltinId::BuiltinInstance => "INSTANCE",
            BuiltinId::BuiltinVisible => "VISIBLE",
            BuiltinId::BuiltinRelevance => "RELEVANCE",
            BuiltinId::BuiltinRelevant => "RELEVANT",
            BuiltinId::BuiltinIrrelevant => "IRRELEVANT",
            BuiltinId::BuiltinQuantity => "QUANTITY",
            BuiltinId::BuiltinQuantity0 => "QUANTITY-0",
            BuiltinId::BuiltinQuantityOmega => "QUANTITY-ω",
            BuiltinId::BuiltinModality => "MODALITY",
            BuiltinId::BuiltinModalityConstructor => "MODALITY-CONSTRUCTOR",
            BuiltinId::BuiltinAssoc => "ASSOC",
            BuiltinId::BuiltinAssocLeft => "ASSOCLEFT",
            BuiltinId::BuiltinAssocRight => "ASSOCRIGHT",
            BuiltinId::BuiltinAssocNon => "ASSOCNON",
            BuiltinId::BuiltinPrecedence => "PRECEDENCE",
            BuiltinId::BuiltinPrecRelated => "PRECRELATED",
            BuiltinId::BuiltinPrecUnrelated => "PRECUNRELATED",
            BuiltinId::BuiltinFixity => "FIXITY",
            BuiltinId::BuiltinFixityFixity => "FIXITYFIXITY",
            BuiltinId::BuiltinArg => "ARG",
            BuiltinId::BuiltinArgInfo => "ARGINFO",
            BuiltinId::BuiltinArgArgInfo => "ARGARGINFO",
            BuiltinId::BuiltinArgArg => "ARGARG",
            BuiltinId::BuiltinAbs => "ABS",
            BuiltinId::BuiltinAbsAbs => "ABSABS",
            BuiltinId::BuiltinAgdaTerm => "AGDATERM",
            BuiltinId::BuiltinAgdaTermVar => "AGDATERMVAR",
            BuiltinId::BuiltinAgdaTermLam => "AGDATERMLAM",
            BuiltinId::BuiltinAgdaTermExtLam => "AGDATERMEXTLAM",
            BuiltinId::BuiltinAgdaTermDef => "AGDATERMDEF",
            BuiltinId::BuiltinAgdaTermCon => "AGDATERMCON",
            BuiltinId::BuiltinAgdaTermPi => "AGDATERMPI",
            BuiltinId::BuiltinAgdaTermSort => "AGDATERMSORT",
            BuiltinId::BuiltinAgdaTermLit => "AGDATERMLIT",
            BuiltinId::BuiltinAgdaTermUnsupported => "AGDATERMUNSUPPORTED",
            BuiltinId::BuiltinAgdaTermMeta => "AGDATERMMETA",
            BuiltinId::BuiltinAgdaErrorPart => "AGDAERRORPART",
            BuiltinId::BuiltinAgdaErrorPartString => "AGDAERRORPARTSTRING",
            BuiltinId::BuiltinAgdaErrorPartTerm => "AGDAERRORPARTTERM",
            BuiltinId::BuiltinAgdaErrorPartPatt => "AGDAERRORPARTPATT",
            BuiltinId::BuiltinAgdaErrorPartName => "AGDAERRORPARTNAME",
            BuiltinId::BuiltinAgdaLiteral => "AGDALITERAL",
            BuiltinId::BuiltinAgdaLitNat => "AGDALITNAT",
            BuiltinId::BuiltinAgdaLitWord64 => "AGDALITWORD64",
            BuiltinId::BuiltinAgdaLitFloat => "AGDALITFLOAT",
            BuiltinId::BuiltinAgdaLitChar => "AGDALITCHAR",
            BuiltinId::BuiltinAgdaLitString => "AGDALITSTRING",
            BuiltinId::BuiltinAgdaLitQName => "AGDALITQNAME",
            BuiltinId::BuiltinAgdaLitMeta => "AGDALITMETA",
            BuiltinId::BuiltinAgdaClause => "AGDACLAUSE",
            BuiltinId::BuiltinAgdaClauseClause => "AGDACLAUSECLAUSE",
            BuiltinId::BuiltinAgdaClauseAbsurd => "AGDACLAUSEABSURD",
            BuiltinId::BuiltinAgdaPattern => "AGDAPATTERN",
            BuiltinId::BuiltinAgdaPatVar => "AGDAPATVAR",
            BuiltinId::BuiltinAgdaPatCon => "AGDAPATCON",
            BuiltinId::BuiltinAgdaPatDot => "AGDAPATDOT",
            BuiltinId::BuiltinAgdaPatLit => "AGDAPATLIT",
            BuiltinId::BuiltinAgdaPatProj => "AGDAPATPROJ",
            BuiltinId::BuiltinAgdaPatAbsurd => "AGDAPATABSURD",
            BuiltinId::BuiltinAgdaDefinitionFunDef => "AGDADEFINITIONFUNDEF",
            BuiltinId::BuiltinAgdaDefinitionDataDef => "AGDADEFINITIONDATADEF",
            BuiltinId::BuiltinAgdaDefinitionRecordDef => "AGDADEFINITIONRECORDDEF",
            BuiltinId::BuiltinAgdaDefinitionDataConstructor => "AGDADEFINITIONDATACONSTRUCTOR",
            BuiltinId::BuiltinAgdaDefinitionPostulate => "AGDADEFINITIONPOSTULATE",
            BuiltinId::BuiltinAgdaDefinitionPrimitive => "AGDADEFINITIONPRIMITIVE",
            BuiltinId::BuiltinAgdaDefinition => "AGDADEFINITION",
            BuiltinId::BuiltinAgdaMeta => "AGDAMETA",
            BuiltinId::BuiltinAgdaTCM => "AGDATCM",
            BuiltinId::BuiltinAgdaTCMReturn => "AGDATCMRETURN",
            BuiltinId::BuiltinAgdaTCMBind => "AGDATCMBIND",
            BuiltinId::BuiltinAgdaTCMUnify => "AGDATCMUNIFY",
            BuiltinId::BuiltinAgdaTCMTypeError => "AGDATCMTYPEERROR",
            BuiltinId::BuiltinAgdaTCMInferType => "AGDATCMINFERTYPE",
            BuiltinId::BuiltinAgdaTCMCheckType => "AGDATCMCHECKTYPE",
            BuiltinId::BuiltinAgdaTCMNormalise => "AGDATCMNORMALISE",
            BuiltinId::BuiltinAgdaTCMReduce => "AGDATCMREDUCE",
            BuiltinId::BuiltinAgdaTCMCatchError => "AGDATCMCATCHERROR",
            BuiltinId::BuiltinAgdaTCMGetContext => "AGDATCMGETCONTEXT",
            BuiltinId::BuiltinAgdaTCMExtendContext => "AGDATCMEXTENDCONTEXT",
            BuiltinId::BuiltinAgdaTCMInContext => "AGDATCMINCONTEXT",
            BuiltinId::BuiltinAgdaTCMFreshName => "AGDATCMFRESHNAME",
            BuiltinId::BuiltinAgdaTCMDeclareDef => "AGDATCMDECLAREDEF",
            BuiltinId::BuiltinAgdaTCMDeclarePostulate => "AGDATCMDECLAREPOSTULATE",
            BuiltinId::BuiltinAgdaTCMDeclareData => "AGDATCMDECLAREDATA",
            BuiltinId::BuiltinAgdaTCMDefineData => "AGDATCMDEFINEDATA",
            BuiltinId::BuiltinAgdaTCMDefineFun => "AGDATCMDEFINEFUN",
            BuiltinId::BuiltinAgdaTCMGetType => "AGDATCMGETTYPE",
            BuiltinId::BuiltinAgdaTCMGetDefinition => "AGDATCMGETDEFINITION",
            BuiltinId::BuiltinAgdaTCMBlock => "AGDATCMBLOCK",
            BuiltinId::BuiltinAgdaTCMCommit => "AGDATCMCOMMIT",
            BuiltinId::BuiltinAgdaTCMQuoteTerm => "AGDATCMQUOTETERM",
            BuiltinId::BuiltinAgdaTCMUnquoteTerm => "AGDATCMUNQUOTETERM",
            BuiltinId::BuiltinAgdaTCMQuoteOmegaTerm => "AGDATCMQUOTEOMEGATERM",
            BuiltinId::BuiltinAgdaTCMIsMacro => "AGDATCMISMACRO",
            BuiltinId::BuiltinAgdaTCMWithNormalisation => "AGDATCMWITHNORMALISATION",
            BuiltinId::BuiltinAgdaTCMWithReconstructed => "AGDATCMWITHRECONSTRUCTED",
            BuiltinId::BuiltinAgdaTCMWithExpandLast => "AGDATCMWITHEXPANDLAST",
            BuiltinId::BuiltinAgdaTCMWithReduceDefs => "AGDATCMWITHREDUCEDEFS",
            BuiltinId::BuiltinAgdaTCMAskNormalisation => "AGDATCMASKNORMALISATION",
            BuiltinId::BuiltinAgdaTCMAskReconstructed => "AGDATCMASKRECONSTRUCTED",
            BuiltinId::BuiltinAgdaTCMAskExpandLast => "AGDATCMASKEXPANDLAST",
            BuiltinId::BuiltinAgdaTCMAskReduceDefs => "AGDATCMASKREDUCEDEFS",
            BuiltinId::BuiltinAgdaTCMFormatErrorParts => "AGDATCMFORMATERRORPARTS",
            BuiltinId::BuiltinAgdaTCMDebugPrint => "AGDATCMDEBUGPRINT",
            BuiltinId::BuiltinAgdaTCMNoConstraints => "AGDATCMNOCONSTRAINTS",
            BuiltinId::BuiltinAgdaTCMWorkOnTypes => "AGDATCMWORKONTYPES",
            BuiltinId::BuiltinAgdaTCMRunSpeculative => "AGDATCMRUNSPECULATIVE",
            BuiltinId::BuiltinAgdaTCMExec => "AGDATCMEXEC",
            BuiltinId::BuiltinAgdaTCMCheckFromString => "AGDATCMCHECKFROMSTRING",
            BuiltinId::BuiltinAgdaTCMGetInstances => "AGDATCMGETINSTANCES",
            BuiltinId::BuiltinAgdaTCMSolveInstances => "AGDATCMSOLVEINSTANCES",
            BuiltinId::BuiltinAgdaTCMPragmaForeign => "AGDATCMPRAGMAFOREIGN",
            BuiltinId::BuiltinAgdaTCMPragmaCompile => "AGDATCMPRAGMACOMPILE",
            BuiltinId::BuiltinAgdaBlocker => "AGDABLOCKER",
            BuiltinId::BuiltinAgdaBlockerAny => "AGDABLOCKERANY",
            BuiltinId::BuiltinAgdaBlockerAll => "AGDABLOCKERALL",
            BuiltinId::BuiltinAgdaBlockerMeta => "AGDABLOCKERMETA",
        }
    }

    /// Look a builtin up by the string used in the `BUILTIN` pragma.
    /// `builtinById` upstream.
    ///
    /// # Deviation from the Haskell original
    ///
    /// Upstream builds a `Data.Map String BuiltinId` at first use.  A `match`
    /// on `&str` needs no allocation, no lazy initialisation and no extra
    /// dependency: rustc compiles it to a switch on the length followed by
    /// length-specialised comparisons, so a miss usually costs one integer
    /// compare.  Builtin lookup happens once per pragma, so even a linear scan
    /// would do; this is simply the cheapest thing that is also the simplest.
    pub fn by_id(s: &str) -> Option<BuiltinId> {
        match s {
            "NATURAL" => Some(BuiltinId::BuiltinNat),
            "SUC" => Some(BuiltinId::BuiltinSuc),
            "ZERO" => Some(BuiltinId::BuiltinZero),
            "NATPLUS" => Some(BuiltinId::BuiltinNatPlus),
            "NATMINUS" => Some(BuiltinId::BuiltinNatMinus),
            "NATTIMES" => Some(BuiltinId::BuiltinNatTimes),
            "NATDIVSUCAUX" => Some(BuiltinId::BuiltinNatDivSucAux),
            "NATMODSUCAUX" => Some(BuiltinId::BuiltinNatModSucAux),
            "NATEQUALS" => Some(BuiltinId::BuiltinNatEquals),
            "NATLESS" => Some(BuiltinId::BuiltinNatLess),
            "WORD64" => Some(BuiltinId::BuiltinWord64),
            "INTEGER" => Some(BuiltinId::BuiltinInteger),
            "INTEGERPOS" => Some(BuiltinId::BuiltinIntegerPos),
            "INTEGERNEGSUC" => Some(BuiltinId::BuiltinIntegerNegSuc),
            "FLOAT" => Some(BuiltinId::BuiltinFloat),
            "CHAR" => Some(BuiltinId::BuiltinChar),
            "STRING" => Some(BuiltinId::BuiltinString),
            "UNIT" => Some(BuiltinId::BuiltinUnit),
            "UNITUNIT" => Some(BuiltinId::BuiltinUnitUnit),
            "SIGMA" => Some(BuiltinId::BuiltinSigma),
            "SIGMACON" => Some(BuiltinId::BuiltinSigmaCon),
            "BOOL" => Some(BuiltinId::BuiltinBool),
            "TRUE" => Some(BuiltinId::BuiltinTrue),
            "FALSE" => Some(BuiltinId::BuiltinFalse),
            "LIST" => Some(BuiltinId::BuiltinList),
            "NIL" => Some(BuiltinId::BuiltinNil),
            "CONS" => Some(BuiltinId::BuiltinCons),
            "MAYBE" => Some(BuiltinId::BuiltinMaybe),
            "NOTHING" => Some(BuiltinId::BuiltinNothing),
            "JUST" => Some(BuiltinId::BuiltinJust),
            "IO" => Some(BuiltinId::BuiltinIO),
            "PATH" => Some(BuiltinId::BuiltinPath),
            "PATHP" => Some(BuiltinId::BuiltinPathP),
            "CUBEINTERVALUNIV" => Some(BuiltinId::BuiltinIntervalUniv),
            "INTERVAL" => Some(BuiltinId::BuiltinInterval),
            "IZERO" => Some(BuiltinId::BuiltinIZero),
            "IONE" => Some(BuiltinId::BuiltinIOne),
            "PARTIAL" => Some(BuiltinId::BuiltinPartial),
            "PARTIALP" => Some(BuiltinId::BuiltinPartialP),
            "ISONE" => Some(BuiltinId::BuiltinIsOne),
            "ITISONE" => Some(BuiltinId::BuiltinItIsOne),
            "EQUIV" => Some(BuiltinId::BuiltinEquiv),
            "EQUIVFUN" => Some(BuiltinId::BuiltinEquivFun),
            "EQUIVPROOF" => Some(BuiltinId::BuiltinEquivProof),
            "TRANSPPROOF" => Some(BuiltinId::BuiltinTranspProof),
            "ISONE1" => Some(BuiltinId::BuiltinIsOne1),
            "ISONE2" => Some(BuiltinId::BuiltinIsOne2),
            "ISONEEMPTY" => Some(BuiltinId::BuiltinIsOneEmpty),
            "SUB" => Some(BuiltinId::BuiltinSub),
            "SUBIN" => Some(BuiltinId::BuiltinSubIn),
            "SIZEUNIV" => Some(BuiltinId::BuiltinSizeUniv),
            "SIZE" => Some(BuiltinId::BuiltinSize),
            "SIZELT" => Some(BuiltinId::BuiltinSizeLt),
            "SIZESUC" => Some(BuiltinId::BuiltinSizeSuc),
            "SIZEINF" => Some(BuiltinId::BuiltinSizeInf),
            "SIZEMAX" => Some(BuiltinId::BuiltinSizeMax),
            "INFINITY" => Some(BuiltinId::BuiltinInf),
            "SHARP" => Some(BuiltinId::BuiltinSharp),
            "FLAT" => Some(BuiltinId::BuiltinFlat),
            "EQUALITY" => Some(BuiltinId::BuiltinEquality),
            "REFL" => Some(BuiltinId::BuiltinRefl),
            "REWRITE" => Some(BuiltinId::BuiltinRewrite),
            "LEVELMAX" => Some(BuiltinId::BuiltinLevelMax),
            "LEVEL" => Some(BuiltinId::BuiltinLevel),
            "LEVELZERO" => Some(BuiltinId::BuiltinLevelZero),
            "LEVELSUC" => Some(BuiltinId::BuiltinLevelSuc),
            "PROP" => Some(BuiltinId::BuiltinProp),
            "TYPE" => Some(BuiltinId::BuiltinSet),
            "STRICTSET" => Some(BuiltinId::BuiltinStrictSet),
            "PROPOMEGA" => Some(BuiltinId::BuiltinPropOmega),
            "SETOMEGA" => Some(BuiltinId::BuiltinSetOmega),
            "STRICTSETOMEGA" => Some(BuiltinId::BuiltinSSetOmega),
            "LEVELUNIV" => Some(BuiltinId::BuiltinLevelUniv),
            "FROMNAT" => Some(BuiltinId::BuiltinFromNat),
            "FROMNEG" => Some(BuiltinId::BuiltinFromNeg),
            "FROMSTRING" => Some(BuiltinId::BuiltinFromString),
            "QNAME" => Some(BuiltinId::BuiltinQName),
            "AGDASORT" => Some(BuiltinId::BuiltinAgdaSort),
            "AGDASORTSET" => Some(BuiltinId::BuiltinAgdaSortSet),
            "AGDASORTLIT" => Some(BuiltinId::BuiltinAgdaSortLit),
            "AGDASORTPROP" => Some(BuiltinId::BuiltinAgdaSortProp),
            "AGDASORTPROPLIT" => Some(BuiltinId::BuiltinAgdaSortPropLit),
            "AGDASORTINF" => Some(BuiltinId::BuiltinAgdaSortInf),
            "AGDASORTUNSUPPORTED" => Some(BuiltinId::BuiltinAgdaSortUnsupported),
            "HIDING" => Some(BuiltinId::BuiltinHiding),
            "HIDDEN" => Some(BuiltinId::BuiltinHidden),
            "INSTANCE" => Some(BuiltinId::BuiltinInstance),
            "VISIBLE" => Some(BuiltinId::BuiltinVisible),
            "RELEVANCE" => Some(BuiltinId::BuiltinRelevance),
            "RELEVANT" => Some(BuiltinId::BuiltinRelevant),
            "IRRELEVANT" => Some(BuiltinId::BuiltinIrrelevant),
            "QUANTITY" => Some(BuiltinId::BuiltinQuantity),
            "QUANTITY-0" => Some(BuiltinId::BuiltinQuantity0),
            "QUANTITY-ω" => Some(BuiltinId::BuiltinQuantityOmega),
            "MODALITY" => Some(BuiltinId::BuiltinModality),
            "MODALITY-CONSTRUCTOR" => Some(BuiltinId::BuiltinModalityConstructor),
            "ASSOC" => Some(BuiltinId::BuiltinAssoc),
            "ASSOCLEFT" => Some(BuiltinId::BuiltinAssocLeft),
            "ASSOCRIGHT" => Some(BuiltinId::BuiltinAssocRight),
            "ASSOCNON" => Some(BuiltinId::BuiltinAssocNon),
            "PRECEDENCE" => Some(BuiltinId::BuiltinPrecedence),
            "PRECRELATED" => Some(BuiltinId::BuiltinPrecRelated),
            "PRECUNRELATED" => Some(BuiltinId::BuiltinPrecUnrelated),
            "FIXITY" => Some(BuiltinId::BuiltinFixity),
            "FIXITYFIXITY" => Some(BuiltinId::BuiltinFixityFixity),
            "ARG" => Some(BuiltinId::BuiltinArg),
            "ARGINFO" => Some(BuiltinId::BuiltinArgInfo),
            "ARGARGINFO" => Some(BuiltinId::BuiltinArgArgInfo),
            "ARGARG" => Some(BuiltinId::BuiltinArgArg),
            "ABS" => Some(BuiltinId::BuiltinAbs),
            "ABSABS" => Some(BuiltinId::BuiltinAbsAbs),
            "AGDATERM" => Some(BuiltinId::BuiltinAgdaTerm),
            "AGDATERMVAR" => Some(BuiltinId::BuiltinAgdaTermVar),
            "AGDATERMLAM" => Some(BuiltinId::BuiltinAgdaTermLam),
            "AGDATERMEXTLAM" => Some(BuiltinId::BuiltinAgdaTermExtLam),
            "AGDATERMDEF" => Some(BuiltinId::BuiltinAgdaTermDef),
            "AGDATERMCON" => Some(BuiltinId::BuiltinAgdaTermCon),
            "AGDATERMPI" => Some(BuiltinId::BuiltinAgdaTermPi),
            "AGDATERMSORT" => Some(BuiltinId::BuiltinAgdaTermSort),
            "AGDATERMLIT" => Some(BuiltinId::BuiltinAgdaTermLit),
            "AGDATERMUNSUPPORTED" => Some(BuiltinId::BuiltinAgdaTermUnsupported),
            "AGDATERMMETA" => Some(BuiltinId::BuiltinAgdaTermMeta),
            "AGDAERRORPART" => Some(BuiltinId::BuiltinAgdaErrorPart),
            "AGDAERRORPARTSTRING" => Some(BuiltinId::BuiltinAgdaErrorPartString),
            "AGDAERRORPARTTERM" => Some(BuiltinId::BuiltinAgdaErrorPartTerm),
            "AGDAERRORPARTPATT" => Some(BuiltinId::BuiltinAgdaErrorPartPatt),
            "AGDAERRORPARTNAME" => Some(BuiltinId::BuiltinAgdaErrorPartName),
            "AGDALITERAL" => Some(BuiltinId::BuiltinAgdaLiteral),
            "AGDALITNAT" => Some(BuiltinId::BuiltinAgdaLitNat),
            "AGDALITWORD64" => Some(BuiltinId::BuiltinAgdaLitWord64),
            "AGDALITFLOAT" => Some(BuiltinId::BuiltinAgdaLitFloat),
            "AGDALITCHAR" => Some(BuiltinId::BuiltinAgdaLitChar),
            "AGDALITSTRING" => Some(BuiltinId::BuiltinAgdaLitString),
            "AGDALITQNAME" => Some(BuiltinId::BuiltinAgdaLitQName),
            "AGDALITMETA" => Some(BuiltinId::BuiltinAgdaLitMeta),
            "AGDACLAUSE" => Some(BuiltinId::BuiltinAgdaClause),
            "AGDACLAUSECLAUSE" => Some(BuiltinId::BuiltinAgdaClauseClause),
            "AGDACLAUSEABSURD" => Some(BuiltinId::BuiltinAgdaClauseAbsurd),
            "AGDAPATTERN" => Some(BuiltinId::BuiltinAgdaPattern),
            "AGDAPATVAR" => Some(BuiltinId::BuiltinAgdaPatVar),
            "AGDAPATCON" => Some(BuiltinId::BuiltinAgdaPatCon),
            "AGDAPATDOT" => Some(BuiltinId::BuiltinAgdaPatDot),
            "AGDAPATLIT" => Some(BuiltinId::BuiltinAgdaPatLit),
            "AGDAPATPROJ" => Some(BuiltinId::BuiltinAgdaPatProj),
            "AGDAPATABSURD" => Some(BuiltinId::BuiltinAgdaPatAbsurd),
            "AGDADEFINITIONFUNDEF" => Some(BuiltinId::BuiltinAgdaDefinitionFunDef),
            "AGDADEFINITIONDATADEF" => Some(BuiltinId::BuiltinAgdaDefinitionDataDef),
            "AGDADEFINITIONRECORDDEF" => Some(BuiltinId::BuiltinAgdaDefinitionRecordDef),
            "AGDADEFINITIONDATACONSTRUCTOR" => Some(BuiltinId::BuiltinAgdaDefinitionDataConstructor),
            "AGDADEFINITIONPOSTULATE" => Some(BuiltinId::BuiltinAgdaDefinitionPostulate),
            "AGDADEFINITIONPRIMITIVE" => Some(BuiltinId::BuiltinAgdaDefinitionPrimitive),
            "AGDADEFINITION" => Some(BuiltinId::BuiltinAgdaDefinition),
            "AGDAMETA" => Some(BuiltinId::BuiltinAgdaMeta),
            "AGDATCM" => Some(BuiltinId::BuiltinAgdaTCM),
            "AGDATCMRETURN" => Some(BuiltinId::BuiltinAgdaTCMReturn),
            "AGDATCMBIND" => Some(BuiltinId::BuiltinAgdaTCMBind),
            "AGDATCMUNIFY" => Some(BuiltinId::BuiltinAgdaTCMUnify),
            "AGDATCMTYPEERROR" => Some(BuiltinId::BuiltinAgdaTCMTypeError),
            "AGDATCMINFERTYPE" => Some(BuiltinId::BuiltinAgdaTCMInferType),
            "AGDATCMCHECKTYPE" => Some(BuiltinId::BuiltinAgdaTCMCheckType),
            "AGDATCMNORMALISE" => Some(BuiltinId::BuiltinAgdaTCMNormalise),
            "AGDATCMREDUCE" => Some(BuiltinId::BuiltinAgdaTCMReduce),
            "AGDATCMCATCHERROR" => Some(BuiltinId::BuiltinAgdaTCMCatchError),
            "AGDATCMGETCONTEXT" => Some(BuiltinId::BuiltinAgdaTCMGetContext),
            "AGDATCMEXTENDCONTEXT" => Some(BuiltinId::BuiltinAgdaTCMExtendContext),
            "AGDATCMINCONTEXT" => Some(BuiltinId::BuiltinAgdaTCMInContext),
            "AGDATCMFRESHNAME" => Some(BuiltinId::BuiltinAgdaTCMFreshName),
            "AGDATCMDECLAREDEF" => Some(BuiltinId::BuiltinAgdaTCMDeclareDef),
            "AGDATCMDECLAREPOSTULATE" => Some(BuiltinId::BuiltinAgdaTCMDeclarePostulate),
            "AGDATCMDECLAREDATA" => Some(BuiltinId::BuiltinAgdaTCMDeclareData),
            "AGDATCMDEFINEDATA" => Some(BuiltinId::BuiltinAgdaTCMDefineData),
            "AGDATCMDEFINEFUN" => Some(BuiltinId::BuiltinAgdaTCMDefineFun),
            "AGDATCMGETTYPE" => Some(BuiltinId::BuiltinAgdaTCMGetType),
            "AGDATCMGETDEFINITION" => Some(BuiltinId::BuiltinAgdaTCMGetDefinition),
            "AGDATCMBLOCK" => Some(BuiltinId::BuiltinAgdaTCMBlock),
            "AGDATCMCOMMIT" => Some(BuiltinId::BuiltinAgdaTCMCommit),
            "AGDATCMQUOTETERM" => Some(BuiltinId::BuiltinAgdaTCMQuoteTerm),
            "AGDATCMUNQUOTETERM" => Some(BuiltinId::BuiltinAgdaTCMUnquoteTerm),
            "AGDATCMQUOTEOMEGATERM" => Some(BuiltinId::BuiltinAgdaTCMQuoteOmegaTerm),
            "AGDATCMISMACRO" => Some(BuiltinId::BuiltinAgdaTCMIsMacro),
            "AGDATCMWITHNORMALISATION" => Some(BuiltinId::BuiltinAgdaTCMWithNormalisation),
            "AGDATCMWITHRECONSTRUCTED" => Some(BuiltinId::BuiltinAgdaTCMWithReconstructed),
            "AGDATCMWITHEXPANDLAST" => Some(BuiltinId::BuiltinAgdaTCMWithExpandLast),
            "AGDATCMWITHREDUCEDEFS" => Some(BuiltinId::BuiltinAgdaTCMWithReduceDefs),
            "AGDATCMASKNORMALISATION" => Some(BuiltinId::BuiltinAgdaTCMAskNormalisation),
            "AGDATCMASKRECONSTRUCTED" => Some(BuiltinId::BuiltinAgdaTCMAskReconstructed),
            "AGDATCMASKEXPANDLAST" => Some(BuiltinId::BuiltinAgdaTCMAskExpandLast),
            "AGDATCMASKREDUCEDEFS" => Some(BuiltinId::BuiltinAgdaTCMAskReduceDefs),
            "AGDATCMFORMATERRORPARTS" => Some(BuiltinId::BuiltinAgdaTCMFormatErrorParts),
            "AGDATCMDEBUGPRINT" => Some(BuiltinId::BuiltinAgdaTCMDebugPrint),
            "AGDATCMNOCONSTRAINTS" => Some(BuiltinId::BuiltinAgdaTCMNoConstraints),
            "AGDATCMWORKONTYPES" => Some(BuiltinId::BuiltinAgdaTCMWorkOnTypes),
            "AGDATCMRUNSPECULATIVE" => Some(BuiltinId::BuiltinAgdaTCMRunSpeculative),
            "AGDATCMEXEC" => Some(BuiltinId::BuiltinAgdaTCMExec),
            "AGDATCMCHECKFROMSTRING" => Some(BuiltinId::BuiltinAgdaTCMCheckFromString),
            "AGDATCMGETINSTANCES" => Some(BuiltinId::BuiltinAgdaTCMGetInstances),
            "AGDATCMSOLVEINSTANCES" => Some(BuiltinId::BuiltinAgdaTCMSolveInstances),
            "AGDATCMPRAGMAFOREIGN" => Some(BuiltinId::BuiltinAgdaTCMPragmaForeign),
            "AGDATCMPRAGMACOMPILE" => Some(BuiltinId::BuiltinAgdaTCMPragmaCompile),
            "AGDABLOCKER" => Some(BuiltinId::BuiltinAgdaBlocker),
            "AGDABLOCKERANY" => Some(BuiltinId::BuiltinAgdaBlockerAny),
            "AGDABLOCKERALL" => Some(BuiltinId::BuiltinAgdaBlockerAll),
            "AGDABLOCKERMETA" => Some(BuiltinId::BuiltinAgdaBlockerMeta),
            _ => None,
        }
    }

    /// Does this builtin come without a definition in Agda syntax?
    /// `isBuiltinNoDef`.
    pub fn is_builtin_no_def(self) -> bool {
        BUILTINS_NO_DEF.contains(&self)
    }
}

impl IsBuiltin for BuiltinId {
    fn some_builtin(&self) -> SomeBuiltin {
        SomeBuiltin::BuiltinName(*self)
    }

    fn get_builtin_id(&self) -> &'static str {
        self.as_str()
    }
}

impl KillRange for BuiltinId {
    fn kill_range(self) -> Self {
        self
    }
}

impl std::fmt::Display for BuiltinId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The sized-types builtins.  `sizeBuiltins`.
pub const SIZE_BUILTINS: &[BuiltinId] = &[
    BuiltinId::BuiltinSizeUniv,
    BuiltinId::BuiltinSize,
    BuiltinId::BuiltinSizeLt,
    BuiltinId::BuiltinSizeSuc,
    BuiltinId::BuiltinSizeInf,
    BuiltinId::BuiltinSizeMax,
];

/// Builtins that come without a definition in Agda syntax.  `builtinsNoDef`.
///
/// These give names to Agda-internal concepts that cannot be assigned an Agda
/// type.  An example would be a user-defined name for `Set`:
///
/// ```text
/// {-# BUILTIN TYPE Type #-}
/// ```
///
/// The type of `Type` would be `Type : Level → Setω`, which is not valid Agda.
pub const BUILTINS_NO_DEF: &[BuiltinId] = &[
    // sizeBuiltins ++ ...
    BuiltinId::BuiltinSizeUniv,
    BuiltinId::BuiltinSize,
    BuiltinId::BuiltinSizeLt,
    BuiltinId::BuiltinSizeSuc,
    BuiltinId::BuiltinSizeInf,
    BuiltinId::BuiltinSizeMax,
    // (builtinConId, commented out upstream too)
    BuiltinId::BuiltinIntervalUniv,
    BuiltinId::BuiltinInterval,
    BuiltinId::BuiltinPartial,
    BuiltinId::BuiltinPartialP,
    BuiltinId::BuiltinIsOne,
    BuiltinId::BuiltinSub,
    BuiltinId::BuiltinIZero,
    BuiltinId::BuiltinIOne,
    BuiltinId::BuiltinProp,
    BuiltinId::BuiltinSet,
    BuiltinId::BuiltinStrictSet,
    BuiltinId::BuiltinPropOmega,
    BuiltinId::BuiltinSetOmega,
    BuiltinId::BuiltinSSetOmega,
    BuiltinId::BuiltinLevelUniv,
];

/// `isBuiltinNoDef`, as a free function to match the Haskell spelling.
pub fn is_builtin_no_def(b: BuiltinId) -> bool {
    b.is_builtin_no_def()
}

/* -------------------------------------------------------------------------- */
/* Primitives                                                                 */
/* -------------------------------------------------------------------------- */

/// A primitive name, bound by a `primitive` block.
///
/// As with [`BuiltinId`], the variants follow the Haskell declaration order so
/// that `Ord` agrees with upstream's derived instance.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
#[allow(clippy::enum_variant_names)]
// `Prim_glue` and friends keep the Haskell spelling of the `prim^glue` family;
// see the naming rule in PORTING.md.
#[allow(non_camel_case_types)]
pub enum PrimitiveId {
    // Cubical
    PrimIMin,
    PrimIMax,
    PrimINeg,
    PrimPartial,
    PrimPartialP,
    PrimSubOut,
    PrimGlue,
    Prim_glue,
    Prim_unglue,
    Prim_glueU,
    Prim_unglueU,
    PrimFaceForall,
    PrimComp,
    PrimPOr,
    PrimTrans,
    PrimHComp,
    // Integer
    PrimShowInteger,
    // Natural
    PrimNatPlus,
    PrimNatMinus,
    PrimNatTimes,
    PrimNatDivSucAux,
    PrimNatModSucAux,
    PrimNatEquality,
    PrimNatLess,
    PrimShowNat,
    // Word64
    PrimWord64FromNat,
    PrimWord64ToNat,
    PrimWord64ToNatInjective,
    // Level
    PrimLevelZero,
    PrimLevelSuc,
    PrimLevelMax,
    // Float
    PrimFloatEquality,
    PrimFloatInequality,
    PrimFloatLess,
    PrimFloatIsInfinite,
    PrimFloatIsNaN,
    PrimFloatIsNegativeZero,
    PrimFloatIsSafeInteger,
    PrimFloatToWord64,
    PrimFloatToWord64Injective,
    PrimNatToFloat,
    PrimIntToFloat,
    PrimFloatRound,
    PrimFloatFloor,
    PrimFloatCeiling,
    PrimFloatToRatio,
    PrimRatioToFloat,
    PrimFloatDecode,
    PrimFloatEncode,
    PrimShowFloat,
    PrimFloatPlus,
    PrimFloatMinus,
    PrimFloatTimes,
    PrimFloatNegate,
    PrimFloatDiv,
    PrimFloatPow,
    PrimFloatSqrt,
    PrimFloatExp,
    PrimFloatLog,
    PrimFloatSin,
    PrimFloatCos,
    PrimFloatTan,
    PrimFloatASin,
    PrimFloatACos,
    PrimFloatATan,
    PrimFloatATan2,
    PrimFloatSinh,
    PrimFloatCosh,
    PrimFloatTanh,
    PrimFloatASinh,
    PrimFloatACosh,
    PrimFloatATanh,
    // Character
    PrimCharEquality,
    PrimIsLower,
    PrimIsDigit,
    PrimIsAlpha,
    PrimIsSpace,
    PrimIsAscii,
    PrimIsLatin1,
    PrimIsPrint,
    PrimIsHexDigit,
    PrimToUpper,
    PrimToLower,
    PrimCharToNat,
    PrimCharToNatInjective,
    PrimNatToChar,
    PrimShowChar,
    // String
    PrimStringToList,
    PrimStringToListInjective,
    PrimStringFromList,
    PrimStringFromListInjective,
    PrimStringAppend,
    PrimStringEquality,
    PrimShowString,
    PrimStringUncons,
    // "Other stuff"
    PrimErase,
    PrimEraseEquality,
    PrimForce,
    PrimForceLemma,
    PrimQNameEquality,
    PrimQNameLess,
    PrimShowQName,
    PrimQNameFixity,
    PrimQNameToWord64s,
    PrimQNameToWord64sInjective,
    PrimMetaEquality,
    PrimMetaLess,
    PrimShowMeta,
    PrimMetaToNat,
    PrimMetaToNatInjective,
    PrimLockUniv,
    // The two keys of upstream's `primitiveFunctions` this enum did not have.
    // Neither is implemented; they are here so that declaring one reports
    // `NotImplemented` (outcome 2 of `agda-tc`'s `primitive` module header)
    // rather than `NoSuchPrimitiveFunction`, which is a *claim about the
    // user's program* and a false one.  Both names are reachable from the
    // shipped library: `Agda/Builtin/Equality/Rewrite.agda` declares
    // `primRewriteNoMatch` and `Agda/Builtin/Erased/Quotient.agda` declares
    // `qrec`.
    PrimRewriteNoMatch,
    /// `PrimQrec`, whose Agda name is **`qrec`** and not `primQrec`:
    /// `Agda/Syntax/Builtin.hs:1053` spells it that way and
    /// `Agda/Builtin/Erased/Quotient.agda` declares it under that name.  It is
    /// the one primitive whose spelling is not `primCamelCase`; the
    /// "no builtin's string parses as a primitive" invariant still holds,
    /// since every builtin is `SHOUTING`.
    PrimQrec,
}

impl PrimitiveId {
    /// Every primitive, in declaration order.  Upstream's `[minBound ..]`.
    pub const ALL: &'static [PrimitiveId] = &[
        PrimitiveId::PrimIMin,
        PrimitiveId::PrimIMax,
        PrimitiveId::PrimINeg,
        PrimitiveId::PrimPartial,
        PrimitiveId::PrimPartialP,
        PrimitiveId::PrimSubOut,
        PrimitiveId::PrimGlue,
        PrimitiveId::Prim_glue,
        PrimitiveId::Prim_unglue,
        PrimitiveId::Prim_glueU,
        PrimitiveId::Prim_unglueU,
        PrimitiveId::PrimFaceForall,
        PrimitiveId::PrimComp,
        PrimitiveId::PrimPOr,
        PrimitiveId::PrimTrans,
        PrimitiveId::PrimHComp,
        PrimitiveId::PrimShowInteger,
        PrimitiveId::PrimNatPlus,
        PrimitiveId::PrimNatMinus,
        PrimitiveId::PrimNatTimes,
        PrimitiveId::PrimNatDivSucAux,
        PrimitiveId::PrimNatModSucAux,
        PrimitiveId::PrimNatEquality,
        PrimitiveId::PrimNatLess,
        PrimitiveId::PrimShowNat,
        PrimitiveId::PrimWord64FromNat,
        PrimitiveId::PrimWord64ToNat,
        PrimitiveId::PrimWord64ToNatInjective,
        PrimitiveId::PrimLevelZero,
        PrimitiveId::PrimLevelSuc,
        PrimitiveId::PrimLevelMax,
        PrimitiveId::PrimFloatEquality,
        PrimitiveId::PrimFloatInequality,
        PrimitiveId::PrimFloatLess,
        PrimitiveId::PrimFloatIsInfinite,
        PrimitiveId::PrimFloatIsNaN,
        PrimitiveId::PrimFloatIsNegativeZero,
        PrimitiveId::PrimFloatIsSafeInteger,
        PrimitiveId::PrimFloatToWord64,
        PrimitiveId::PrimFloatToWord64Injective,
        PrimitiveId::PrimNatToFloat,
        PrimitiveId::PrimIntToFloat,
        PrimitiveId::PrimFloatRound,
        PrimitiveId::PrimFloatFloor,
        PrimitiveId::PrimFloatCeiling,
        PrimitiveId::PrimFloatToRatio,
        PrimitiveId::PrimRatioToFloat,
        PrimitiveId::PrimFloatDecode,
        PrimitiveId::PrimFloatEncode,
        PrimitiveId::PrimShowFloat,
        PrimitiveId::PrimFloatPlus,
        PrimitiveId::PrimFloatMinus,
        PrimitiveId::PrimFloatTimes,
        PrimitiveId::PrimFloatNegate,
        PrimitiveId::PrimFloatDiv,
        PrimitiveId::PrimFloatPow,
        PrimitiveId::PrimFloatSqrt,
        PrimitiveId::PrimFloatExp,
        PrimitiveId::PrimFloatLog,
        PrimitiveId::PrimFloatSin,
        PrimitiveId::PrimFloatCos,
        PrimitiveId::PrimFloatTan,
        PrimitiveId::PrimFloatASin,
        PrimitiveId::PrimFloatACos,
        PrimitiveId::PrimFloatATan,
        PrimitiveId::PrimFloatATan2,
        PrimitiveId::PrimFloatSinh,
        PrimitiveId::PrimFloatCosh,
        PrimitiveId::PrimFloatTanh,
        PrimitiveId::PrimFloatASinh,
        PrimitiveId::PrimFloatACosh,
        PrimitiveId::PrimFloatATanh,
        PrimitiveId::PrimCharEquality,
        PrimitiveId::PrimIsLower,
        PrimitiveId::PrimIsDigit,
        PrimitiveId::PrimIsAlpha,
        PrimitiveId::PrimIsSpace,
        PrimitiveId::PrimIsAscii,
        PrimitiveId::PrimIsLatin1,
        PrimitiveId::PrimIsPrint,
        PrimitiveId::PrimIsHexDigit,
        PrimitiveId::PrimToUpper,
        PrimitiveId::PrimToLower,
        PrimitiveId::PrimCharToNat,
        PrimitiveId::PrimCharToNatInjective,
        PrimitiveId::PrimNatToChar,
        PrimitiveId::PrimShowChar,
        PrimitiveId::PrimStringToList,
        PrimitiveId::PrimStringToListInjective,
        PrimitiveId::PrimStringFromList,
        PrimitiveId::PrimStringFromListInjective,
        PrimitiveId::PrimStringAppend,
        PrimitiveId::PrimStringEquality,
        PrimitiveId::PrimShowString,
        PrimitiveId::PrimStringUncons,
        PrimitiveId::PrimErase,
        PrimitiveId::PrimEraseEquality,
        PrimitiveId::PrimForce,
        PrimitiveId::PrimForceLemma,
        PrimitiveId::PrimQNameEquality,
        PrimitiveId::PrimQNameLess,
        PrimitiveId::PrimShowQName,
        PrimitiveId::PrimQNameFixity,
        PrimitiveId::PrimQNameToWord64s,
        PrimitiveId::PrimQNameToWord64sInjective,
        PrimitiveId::PrimMetaEquality,
        PrimitiveId::PrimMetaLess,
        PrimitiveId::PrimShowMeta,
        PrimitiveId::PrimMetaToNat,
        PrimitiveId::PrimMetaToNatInjective,
        PrimitiveId::PrimLockUniv,
        PrimitiveId::PrimRewriteNoMatch,
        PrimitiveId::PrimQrec,
    ];

    /// The string that names this primitive in a `primitive` block.
    pub const fn as_str(self) -> &'static str {
        match self {
            // Cubical
            PrimitiveId::PrimIMin => "primIMin",
            PrimitiveId::PrimIMax => "primIMax",
            PrimitiveId::PrimINeg => "primINeg",
            PrimitiveId::PrimPartial => "primPartial",
            PrimitiveId::PrimPartialP => "primPartialP",
            PrimitiveId::PrimSubOut => "primSubOut",
            PrimitiveId::PrimGlue => "primGlue",
            PrimitiveId::Prim_glue => "prim^glue",
            PrimitiveId::Prim_unglue => "prim^unglue",
            PrimitiveId::Prim_glueU => "prim^glueU",
            PrimitiveId::Prim_unglueU => "prim^unglueU",
            PrimitiveId::PrimFaceForall => "primFaceForall",
            PrimitiveId::PrimComp => "primComp",
            PrimitiveId::PrimPOr => "primPOr",
            PrimitiveId::PrimTrans => "primTransp",
            PrimitiveId::PrimHComp => "primHComp",
            // Integer
            PrimitiveId::PrimShowInteger => "primShowInteger",
            // Natural
            PrimitiveId::PrimNatPlus => "primNatPlus",
            PrimitiveId::PrimNatMinus => "primNatMinus",
            PrimitiveId::PrimNatTimes => "primNatTimes",
            PrimitiveId::PrimNatDivSucAux => "primNatDivSucAux",
            PrimitiveId::PrimNatModSucAux => "primNatModSucAux",
            PrimitiveId::PrimNatEquality => "primNatEquality",
            PrimitiveId::PrimNatLess => "primNatLess",
            PrimitiveId::PrimShowNat => "primShowNat",
            // Word64
            PrimitiveId::PrimWord64FromNat => "primWord64FromNat",
            PrimitiveId::PrimWord64ToNat => "primWord64ToNat",
            PrimitiveId::PrimWord64ToNatInjective => "primWord64ToNatInjective",
            // Level
            PrimitiveId::PrimLevelZero => "primLevelZero",
            PrimitiveId::PrimLevelSuc => "primLevelSuc",
            PrimitiveId::PrimLevelMax => "primLevelMax",
            // Float
            PrimitiveId::PrimFloatEquality => "primFloatEquality",
            PrimitiveId::PrimFloatInequality => "primFloatInequality",
            PrimitiveId::PrimFloatLess => "primFloatLess",
            PrimitiveId::PrimFloatIsInfinite => "primFloatIsInfinite",
            PrimitiveId::PrimFloatIsNaN => "primFloatIsNaN",
            PrimitiveId::PrimFloatIsNegativeZero => "primFloatIsNegativeZero",
            PrimitiveId::PrimFloatIsSafeInteger => "primFloatIsSafeInteger",
            PrimitiveId::PrimFloatToWord64 => "primFloatToWord64",
            PrimitiveId::PrimFloatToWord64Injective => "primFloatToWord64Injective",
            PrimitiveId::PrimNatToFloat => "primNatToFloat",
            PrimitiveId::PrimIntToFloat => "primIntToFloat",
            PrimitiveId::PrimFloatRound => "primFloatRound",
            PrimitiveId::PrimFloatFloor => "primFloatFloor",
            PrimitiveId::PrimFloatCeiling => "primFloatCeiling",
            PrimitiveId::PrimFloatToRatio => "primFloatToRatio",
            PrimitiveId::PrimRatioToFloat => "primRatioToFloat",
            PrimitiveId::PrimFloatDecode => "primFloatDecode",
            PrimitiveId::PrimFloatEncode => "primFloatEncode",
            PrimitiveId::PrimShowFloat => "primShowFloat",
            PrimitiveId::PrimFloatPlus => "primFloatPlus",
            PrimitiveId::PrimFloatMinus => "primFloatMinus",
            PrimitiveId::PrimFloatTimes => "primFloatTimes",
            PrimitiveId::PrimFloatNegate => "primFloatNegate",
            PrimitiveId::PrimFloatDiv => "primFloatDiv",
            PrimitiveId::PrimFloatPow => "primFloatPow",
            PrimitiveId::PrimFloatSqrt => "primFloatSqrt",
            PrimitiveId::PrimFloatExp => "primFloatExp",
            PrimitiveId::PrimFloatLog => "primFloatLog",
            PrimitiveId::PrimFloatSin => "primFloatSin",
            PrimitiveId::PrimFloatCos => "primFloatCos",
            PrimitiveId::PrimFloatTan => "primFloatTan",
            PrimitiveId::PrimFloatASin => "primFloatASin",
            PrimitiveId::PrimFloatACos => "primFloatACos",
            PrimitiveId::PrimFloatATan => "primFloatATan",
            PrimitiveId::PrimFloatATan2 => "primFloatATan2",
            PrimitiveId::PrimFloatSinh => "primFloatSinh",
            PrimitiveId::PrimFloatCosh => "primFloatCosh",
            PrimitiveId::PrimFloatTanh => "primFloatTanh",
            PrimitiveId::PrimFloatASinh => "primFloatASinh",
            PrimitiveId::PrimFloatACosh => "primFloatACosh",
            PrimitiveId::PrimFloatATanh => "primFloatATanh",
            // Character
            PrimitiveId::PrimCharEquality => "primCharEquality",
            PrimitiveId::PrimIsLower => "primIsLower",
            PrimitiveId::PrimIsDigit => "primIsDigit",
            PrimitiveId::PrimIsAlpha => "primIsAlpha",
            PrimitiveId::PrimIsSpace => "primIsSpace",
            PrimitiveId::PrimIsAscii => "primIsAscii",
            PrimitiveId::PrimIsLatin1 => "primIsLatin1",
            PrimitiveId::PrimIsPrint => "primIsPrint",
            PrimitiveId::PrimIsHexDigit => "primIsHexDigit",
            PrimitiveId::PrimToUpper => "primToUpper",
            PrimitiveId::PrimToLower => "primToLower",
            PrimitiveId::PrimCharToNat => "primCharToNat",
            PrimitiveId::PrimCharToNatInjective => "primCharToNatInjective",
            PrimitiveId::PrimNatToChar => "primNatToChar",
            PrimitiveId::PrimShowChar => "primShowChar",
            // String
            PrimitiveId::PrimStringToList => "primStringToList",
            PrimitiveId::PrimStringToListInjective => "primStringToListInjective",
            PrimitiveId::PrimStringFromList => "primStringFromList",
            PrimitiveId::PrimStringFromListInjective => "primStringFromListInjective",
            PrimitiveId::PrimStringAppend => "primStringAppend",
            PrimitiveId::PrimStringEquality => "primStringEquality",
            PrimitiveId::PrimShowString => "primShowString",
            PrimitiveId::PrimStringUncons => "primStringUncons",
            // "Other stuff"
            PrimitiveId::PrimErase => "primErase",
            PrimitiveId::PrimEraseEquality => "primEraseEquality",
            PrimitiveId::PrimForce => "primForce",
            PrimitiveId::PrimForceLemma => "primForceLemma",
            PrimitiveId::PrimQNameEquality => "primQNameEquality",
            PrimitiveId::PrimQNameLess => "primQNameLess",
            PrimitiveId::PrimShowQName => "primShowQName",
            PrimitiveId::PrimQNameFixity => "primQNameFixity",
            PrimitiveId::PrimQNameToWord64s => "primQNameToWord64s",
            PrimitiveId::PrimQNameToWord64sInjective => "primQNameToWord64sInjective",
            PrimitiveId::PrimMetaEquality => "primMetaEquality",
            PrimitiveId::PrimMetaLess => "primMetaLess",
            PrimitiveId::PrimShowMeta => "primShowMeta",
            PrimitiveId::PrimMetaToNat => "primMetaToNat",
            PrimitiveId::PrimMetaToNatInjective => "primMetaToNatInjective",
            PrimitiveId::PrimLockUniv => "primLockUniv",
            PrimitiveId::PrimRewriteNoMatch => "primRewriteNoMatch",
            PrimitiveId::PrimQrec => "qrec",
        }
    }

    /// Look a primitive up by its identifier.  `primitiveById` upstream.
    ///
    /// See [`BuiltinId::by_id`] for why this is a `match` and not a map.
    pub fn by_id(s: &str) -> Option<PrimitiveId> {
        match s {
            // Cubical
            "primIMin" => Some(PrimitiveId::PrimIMin),
            "primIMax" => Some(PrimitiveId::PrimIMax),
            "primINeg" => Some(PrimitiveId::PrimINeg),
            "primPartial" => Some(PrimitiveId::PrimPartial),
            "primPartialP" => Some(PrimitiveId::PrimPartialP),
            "primSubOut" => Some(PrimitiveId::PrimSubOut),
            "primGlue" => Some(PrimitiveId::PrimGlue),
            "prim^glue" => Some(PrimitiveId::Prim_glue),
            "prim^unglue" => Some(PrimitiveId::Prim_unglue),
            "prim^glueU" => Some(PrimitiveId::Prim_glueU),
            "prim^unglueU" => Some(PrimitiveId::Prim_unglueU),
            "primFaceForall" => Some(PrimitiveId::PrimFaceForall),
            "primComp" => Some(PrimitiveId::PrimComp),
            "primPOr" => Some(PrimitiveId::PrimPOr),
            "primTransp" => Some(PrimitiveId::PrimTrans),
            "primHComp" => Some(PrimitiveId::PrimHComp),
            // Integer
            "primShowInteger" => Some(PrimitiveId::PrimShowInteger),
            // Natural
            "primNatPlus" => Some(PrimitiveId::PrimNatPlus),
            "primNatMinus" => Some(PrimitiveId::PrimNatMinus),
            "primNatTimes" => Some(PrimitiveId::PrimNatTimes),
            "primNatDivSucAux" => Some(PrimitiveId::PrimNatDivSucAux),
            "primNatModSucAux" => Some(PrimitiveId::PrimNatModSucAux),
            "primNatEquality" => Some(PrimitiveId::PrimNatEquality),
            "primNatLess" => Some(PrimitiveId::PrimNatLess),
            "primShowNat" => Some(PrimitiveId::PrimShowNat),
            // Word64
            "primWord64FromNat" => Some(PrimitiveId::PrimWord64FromNat),
            "primWord64ToNat" => Some(PrimitiveId::PrimWord64ToNat),
            "primWord64ToNatInjective" => Some(PrimitiveId::PrimWord64ToNatInjective),
            // Level
            "primLevelZero" => Some(PrimitiveId::PrimLevelZero),
            "primLevelSuc" => Some(PrimitiveId::PrimLevelSuc),
            "primLevelMax" => Some(PrimitiveId::PrimLevelMax),
            // Float
            "primFloatEquality" => Some(PrimitiveId::PrimFloatEquality),
            "primFloatInequality" => Some(PrimitiveId::PrimFloatInequality),
            "primFloatLess" => Some(PrimitiveId::PrimFloatLess),
            "primFloatIsInfinite" => Some(PrimitiveId::PrimFloatIsInfinite),
            "primFloatIsNaN" => Some(PrimitiveId::PrimFloatIsNaN),
            "primFloatIsNegativeZero" => Some(PrimitiveId::PrimFloatIsNegativeZero),
            "primFloatIsSafeInteger" => Some(PrimitiveId::PrimFloatIsSafeInteger),
            "primFloatToWord64" => Some(PrimitiveId::PrimFloatToWord64),
            "primFloatToWord64Injective" => Some(PrimitiveId::PrimFloatToWord64Injective),
            "primNatToFloat" => Some(PrimitiveId::PrimNatToFloat),
            "primIntToFloat" => Some(PrimitiveId::PrimIntToFloat),
            "primFloatRound" => Some(PrimitiveId::PrimFloatRound),
            "primFloatFloor" => Some(PrimitiveId::PrimFloatFloor),
            "primFloatCeiling" => Some(PrimitiveId::PrimFloatCeiling),
            "primFloatToRatio" => Some(PrimitiveId::PrimFloatToRatio),
            "primRatioToFloat" => Some(PrimitiveId::PrimRatioToFloat),
            "primFloatDecode" => Some(PrimitiveId::PrimFloatDecode),
            "primFloatEncode" => Some(PrimitiveId::PrimFloatEncode),
            "primShowFloat" => Some(PrimitiveId::PrimShowFloat),
            "primFloatPlus" => Some(PrimitiveId::PrimFloatPlus),
            "primFloatMinus" => Some(PrimitiveId::PrimFloatMinus),
            "primFloatTimes" => Some(PrimitiveId::PrimFloatTimes),
            "primFloatNegate" => Some(PrimitiveId::PrimFloatNegate),
            "primFloatDiv" => Some(PrimitiveId::PrimFloatDiv),
            "primFloatPow" => Some(PrimitiveId::PrimFloatPow),
            "primFloatSqrt" => Some(PrimitiveId::PrimFloatSqrt),
            "primFloatExp" => Some(PrimitiveId::PrimFloatExp),
            "primFloatLog" => Some(PrimitiveId::PrimFloatLog),
            "primFloatSin" => Some(PrimitiveId::PrimFloatSin),
            "primFloatCos" => Some(PrimitiveId::PrimFloatCos),
            "primFloatTan" => Some(PrimitiveId::PrimFloatTan),
            "primFloatASin" => Some(PrimitiveId::PrimFloatASin),
            "primFloatACos" => Some(PrimitiveId::PrimFloatACos),
            "primFloatATan" => Some(PrimitiveId::PrimFloatATan),
            "primFloatATan2" => Some(PrimitiveId::PrimFloatATan2),
            "primFloatSinh" => Some(PrimitiveId::PrimFloatSinh),
            "primFloatCosh" => Some(PrimitiveId::PrimFloatCosh),
            "primFloatTanh" => Some(PrimitiveId::PrimFloatTanh),
            "primFloatASinh" => Some(PrimitiveId::PrimFloatASinh),
            "primFloatACosh" => Some(PrimitiveId::PrimFloatACosh),
            "primFloatATanh" => Some(PrimitiveId::PrimFloatATanh),
            // Character
            "primCharEquality" => Some(PrimitiveId::PrimCharEquality),
            "primIsLower" => Some(PrimitiveId::PrimIsLower),
            "primIsDigit" => Some(PrimitiveId::PrimIsDigit),
            "primIsAlpha" => Some(PrimitiveId::PrimIsAlpha),
            "primIsSpace" => Some(PrimitiveId::PrimIsSpace),
            "primIsAscii" => Some(PrimitiveId::PrimIsAscii),
            "primIsLatin1" => Some(PrimitiveId::PrimIsLatin1),
            "primIsPrint" => Some(PrimitiveId::PrimIsPrint),
            "primIsHexDigit" => Some(PrimitiveId::PrimIsHexDigit),
            "primToUpper" => Some(PrimitiveId::PrimToUpper),
            "primToLower" => Some(PrimitiveId::PrimToLower),
            "primCharToNat" => Some(PrimitiveId::PrimCharToNat),
            "primCharToNatInjective" => Some(PrimitiveId::PrimCharToNatInjective),
            "primNatToChar" => Some(PrimitiveId::PrimNatToChar),
            "primShowChar" => Some(PrimitiveId::PrimShowChar),
            // String
            "primStringToList" => Some(PrimitiveId::PrimStringToList),
            "primStringToListInjective" => Some(PrimitiveId::PrimStringToListInjective),
            "primStringFromList" => Some(PrimitiveId::PrimStringFromList),
            "primStringFromListInjective" => Some(PrimitiveId::PrimStringFromListInjective),
            "primStringAppend" => Some(PrimitiveId::PrimStringAppend),
            "primStringEquality" => Some(PrimitiveId::PrimStringEquality),
            "primShowString" => Some(PrimitiveId::PrimShowString),
            "primStringUncons" => Some(PrimitiveId::PrimStringUncons),
            // "Other stuff"
            "primErase" => Some(PrimitiveId::PrimErase),
            "primEraseEquality" => Some(PrimitiveId::PrimEraseEquality),
            "primForce" => Some(PrimitiveId::PrimForce),
            "primForceLemma" => Some(PrimitiveId::PrimForceLemma),
            "primQNameEquality" => Some(PrimitiveId::PrimQNameEquality),
            "primQNameLess" => Some(PrimitiveId::PrimQNameLess),
            "primShowQName" => Some(PrimitiveId::PrimShowQName),
            "primQNameFixity" => Some(PrimitiveId::PrimQNameFixity),
            "primQNameToWord64s" => Some(PrimitiveId::PrimQNameToWord64s),
            "primQNameToWord64sInjective" => Some(PrimitiveId::PrimQNameToWord64sInjective),
            "primMetaEquality" => Some(PrimitiveId::PrimMetaEquality),
            "primMetaLess" => Some(PrimitiveId::PrimMetaLess),
            "primShowMeta" => Some(PrimitiveId::PrimShowMeta),
            "primMetaToNat" => Some(PrimitiveId::PrimMetaToNat),
            "primMetaToNatInjective" => Some(PrimitiveId::PrimMetaToNatInjective),
            "primLockUniv" => Some(PrimitiveId::PrimLockUniv),
            "primRewriteNoMatch" => Some(PrimitiveId::PrimRewriteNoMatch),
            "qrec" => Some(PrimitiveId::PrimQrec),
            _ => None,
        }
    }
}

impl IsBuiltin for PrimitiveId {
    fn some_builtin(&self) -> SomeBuiltin {
        SomeBuiltin::PrimitiveName(*self)
    }

    fn get_builtin_id(&self) -> &'static str {
        self.as_str()
    }
}

impl KillRange for PrimitiveId {
    fn kill_range(self) -> Self {
        self
    }
}

impl std::fmt::Display for PrimitiveId {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Look up either a builtin or a primitive by string, preferring the builtin.
///
/// # Deviation from the Haskell original
///
/// There is no upstream counterpart; `Agda.TypeChecking.Monad.Builtin` does
/// the two lookups by hand at each call site.  The two namespaces are
/// disjoint (builtins are `SHOUTY`, primitives are `primCamelCase`), so the
/// preference never actually has to break a tie — see the test below.
pub fn some_builtin_by_id(s: &str) -> Option<SomeBuiltin> {
    BuiltinId::by_id(s)
        .map(SomeBuiltin::BuiltinName)
        .or_else(|| PrimitiveId::by_id(s).map(SomeBuiltin::PrimitiveName))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_builtin_round_trips_through_its_string() {
        for &b in BuiltinId::ALL {
            assert_eq!(BuiltinId::by_id(b.as_str()), Some(b), "{b:?}");
        }
        for &p in PrimitiveId::ALL {
            assert_eq!(PrimitiveId::by_id(p.as_str()), Some(p), "{p:?}");
        }
    }

    #[test]
    fn all_lists_every_variant_exactly_once() {
        // `ALL` is written out by hand, so check it against the enum's own
        // notion of how many variants there are: the discriminants are
        // 0..len-1 in declaration order, so the set of discriminants must be
        // exactly {0, ..., len-1}.
        let mut ds: Vec<u8> = BuiltinId::ALL.iter().map(|&b| b as u8).collect();
        ds.sort_unstable();
        assert_eq!(ds, (0..BuiltinId::ALL.len() as u8).collect::<Vec<_>>());

        let mut ds: Vec<u8> = PrimitiveId::ALL.iter().map(|&p| p as u8).collect();
        ds.sort_unstable();
        assert_eq!(ds, (0..PrimitiveId::ALL.len() as u8).collect::<Vec<_>>());
    }

    #[test]
    fn the_table_has_the_size_the_haskell_has() {
        // If a builtin is added upstream, this is the test that notices.
        assert_eq!(BuiltinId::ALL.len(), 203);
        // 113 is `data PrimitiveId`'s own constructor count in
        // `Agda/Syntax/Builtin.hs`, counted there rather than inferred from
        // `primitiveById`'s map: this table stood at 111 because
        // `PrimRewriteNoMatch` and `PrimQrec` were missing, and both are
        // declared by modules the shipped library ships.
        assert_eq!(PrimitiveId::ALL.len(), 113);
    }

    #[test]
    fn strings_are_distinct_within_each_table() {
        let mut ss: Vec<&str> = BuiltinId::ALL.iter().map(|b| b.as_str()).collect();
        ss.sort_unstable();
        let n = ss.len();
        ss.dedup();
        assert_eq!(ss.len(), n);

        let mut ss: Vec<&str> = PrimitiveId::ALL.iter().map(|p| p.as_str()).collect();
        ss.sort_unstable();
        let n = ss.len();
        ss.dedup();
        assert_eq!(ss.len(), n);
    }

    #[test]
    fn the_two_namespaces_are_disjoint() {
        for &p in PrimitiveId::ALL {
            assert_eq!(BuiltinId::by_id(p.as_str()), None, "{p:?}");
        }
        for &b in BuiltinId::ALL {
            assert_eq!(PrimitiveId::by_id(b.as_str()), None, "{b:?}");
        }
    }

    #[test]
    fn the_spellings_that_are_easy_to_get_wrong() {
        // Not "SET": the pragma for the sort is `{-# BUILTIN TYPE _ #-}`.
        assert_eq!(BuiltinId::BuiltinSet.as_str(), "TYPE");
        assert_eq!(BuiltinId::BuiltinSetOmega.as_str(), "SETOMEGA");
        assert_eq!(BuiltinId::BuiltinSSetOmega.as_str(), "STRICTSETOMEGA");
        // Not "SIZEINFINITY", and `INFINITY` is coinduction's, not size's.
        assert_eq!(BuiltinId::BuiltinInf.as_str(), "INFINITY");
        assert_eq!(BuiltinId::BuiltinSizeInf.as_str(), "SIZEINF");
        // Hyphens, and a non-ASCII character, in the modality builtins.
        assert_eq!(BuiltinId::BuiltinQuantity0.as_str(), "QUANTITY-0");
        assert_eq!(BuiltinId::BuiltinQuantityOmega.as_str(), "QUANTITY-ω");
        assert_eq!(
            BuiltinId::BuiltinModalityConstructor.as_str(),
            "MODALITY-CONSTRUCTOR"
        );
        // The interval universe's pragma name does not mention "INTERVAL"
        // in the way the constructor does.
        assert_eq!(BuiltinId::BuiltinIntervalUniv.as_str(), "CUBEINTERVALUNIV");
        // `PrimTrans` is spelled `primTransp`.
        assert_eq!(PrimitiveId::PrimTrans.as_str(), "primTransp");
        // The `prim^` family keeps its caret.
        assert_eq!(PrimitiveId::Prim_glue.as_str(), "prim^glue");
        assert_eq!(PrimitiveId::Prim_unglueU.as_str(), "prim^unglueU");
    }

    #[test]
    fn unknown_names_are_rejected() {
        assert_eq!(BuiltinId::by_id("NOTABUILTIN"), None);
        assert_eq!(BuiltinId::by_id(""), None);
        assert_eq!(BuiltinId::by_id("natural"), None);
        assert_eq!(PrimitiveId::by_id("primNotAPrimitive"), None);
        assert_eq!(some_builtin_by_id("NOTABUILTIN"), None);
    }

    #[test]
    fn some_builtin_finds_both_namespaces() {
        assert_eq!(
            some_builtin_by_id("NATURAL"),
            Some(SomeBuiltin::BuiltinName(BuiltinId::BuiltinNat))
        );
        assert_eq!(
            some_builtin_by_id("primIMax"),
            Some(SomeBuiltin::PrimitiveName(PrimitiveId::PrimIMax))
        );
        assert_eq!(
            BuiltinId::BuiltinNat.some_builtin().get_builtin_id(),
            "NATURAL"
        );
        assert_eq!(
            PrimitiveId::PrimIMax.some_builtin().get_builtin_id(),
            "primIMax"
        );
    }

    #[test]
    fn builtins_without_a_definition() {
        assert!(BuiltinId::BuiltinSet.is_builtin_no_def());
        assert!(BuiltinId::BuiltinInterval.is_builtin_no_def());
        // Every sized-types builtin is in the no-def list.
        for &b in SIZE_BUILTINS {
            assert!(b.is_builtin_no_def(), "{b:?}");
        }
        // ... but ordinary data builtins are not.
        assert!(!BuiltinId::BuiltinNat.is_builtin_no_def());
        assert!(!BuiltinId::BuiltinList.is_builtin_no_def());
        assert_eq!(BUILTINS_NO_DEF.len(), SIZE_BUILTINS.len() + 15);
    }

    #[test]
    fn an_id_is_one_byte() {
        // The type checker keys several dense tables by builtin; keep it small.
        assert_eq!(std::mem::size_of::<BuiltinId>(), 1);
        assert_eq!(std::mem::size_of::<PrimitiveId>(), 1);
        assert_eq!(std::mem::size_of::<SomeBuiltin>(), 2);
    }

    #[test]
    fn kill_range_is_the_identity() {
        assert_eq!(BuiltinId::BuiltinNat.kill_range(), BuiltinId::BuiltinNat);
        assert_eq!(PrimitiveId::PrimIMin.kill_range(), PrimitiveId::PrimIMin);
    }

    #[test]
    fn display_is_the_pragma_spelling() {
        assert_eq!(BuiltinId::BuiltinNatPlus.to_string(), "NATPLUS");
        assert_eq!(PrimitiveId::PrimNatPlus.to_string(), "primNatPlus");
        assert_eq!(
            SomeBuiltin::PrimitiveName(PrimitiveId::PrimHComp).to_string(),
            "primHComp"
        );
    }
}

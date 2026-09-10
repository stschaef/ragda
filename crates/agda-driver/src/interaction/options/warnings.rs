//! Mirrors `Agda.Interaction.Options.Warnings`.
//!
//! The warning-mode machinery: [`WarningName`] enumerates every warning Agda
//! can raise (this is the list `test/test-suite-covers-warnings.sh` checks
//! for completeness against the rest of the codebase), [`WarningMode`] is the
//! pair of "which are on" and "promote to error", and [`warning_mode_update`]
//! interprets one `-W`/`--warning` argument as an update to a `WarningMode`.
//!
//! # Deviation from the Haskell original
//!
//! `Agda.Utils.Singleton`'s `singleton` and `Data.Set`'s operators are
//! replaced by plain [`std::collections::BTreeSet`] methods; behaviour is
//! unchanged, only spelling.

use std::collections::BTreeSet;

/// The flags that changed name in a newer version of Agda, an unrecognised
/// `-W` group/name, or `-Wno<ErrorWarning>`, all of which are reported but do
/// not by themselves abort parsing. `OptionWarning`'s `WarningProblem` case
/// specifically; see [`super::base::OptionWarning`] for the whole type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WarningModeError {
    /// An unrecognised warning name.
    Unknown(String),
    /// An attempt to turn off a warning that is always an error.
    NoNoError(String),
    /// `-WnoUnusedImports=all` specifically: not supported, use
    /// `-WnoUnusedImports`.
    NoUnusedImportsAll,
}

impl WarningModeError {
    /// `prettyWarningModeError`.
    pub fn pretty(&self) -> String {
        match self {
            WarningModeError::Unknown(w) => format!("Unknown warning flag: {w}."),
            WarningModeError::NoNoError(w) => format!(
                "You may only turn off benign warnings. The warning {w} is a non-fatal error and thus cannot be ignored."
            ),
            WarningModeError::NoUnusedImportsAll => {
                "-WnoUnusedImports=all is not supported, use -WnoUnusedImports instead.".to_string()
            }
        }
    }
}

/// A set of warnings to display, plus whether to promote all warnings to
/// fatal errors. `WarningMode`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct WarningMode {
    /// Invariant: when [`WarningName::UnusedImportsAll`] is in the set, so is
    /// [`WarningName::UnusedImports`].
    pub warning_set: BTreeSet<WarningName>,
    pub warn_to_error: bool,
}

impl WarningMode {
    /// `defaultWarningMode`: the curated `"warn"` set, warnings not promoted
    /// to errors.
    pub fn default_mode() -> WarningMode {
        WarningMode { warning_set: usual_warnings(), warn_to_error: false }
    }

    /// `lensSingleWarning`: is a given warning currently on?
    pub fn contains(&self, w: WarningName) -> bool {
        self.warning_set.contains(&w)
    }
}

impl Default for WarningMode {
    fn default() -> Self {
        WarningMode::default_mode()
    }
}

/// `defaultWarningSet`: the name of the group [`WarningMode::default_mode`]
/// starts from.
pub const DEFAULT_WARNING_SET: &str = "warn";

/// Compute the effect of one `-W`/`--warning` argument on a [`WarningMode`].
///
/// `warningModeUpdate`. Handles, in order: `error`/`noerror` (promote/demote
/// all warnings), a group name (`all`, `warn`, `ignore` — replaces the whole
/// set), a bare warning name (adds it; adding
/// [`WarningName::UnusedImportsAll`] also adds [`WarningName::UnusedImports`],
/// preserving the set's invariant), and `no<Name>` (removes it — refused for
/// a warning that is always an error, and for `noUnusedImports=all`
/// specifically, which upstream does not support).
pub fn warning_mode_update(s: &str) -> Result<Box<dyn FnOnce(WarningMode) -> WarningMode>, WarningModeError> {
    if s == "error" {
        return Ok(Box::new(|mut m| {
            m.warn_to_error = true;
            m
        }));
    }
    if s == "noerror" {
        return Ok(Box::new(|mut m| {
            m.warn_to_error = false;
            m
        }));
    }
    if let Some((_name, set)) = warning_sets().into_iter().find(|(name, _)| *name == s) {
        return Ok(Box::new(move |mut m| {
            m.warning_set = set;
            m
        }));
    }
    match s.strip_prefix("no") {
        None => {
            let w = string_to_warning_name(s)?;
            let names = if w == WarningName::UnusedImportsAll { unused_imports_warnings() } else { singleton(w) };
            Ok(Box::new(move |mut m| {
                m.warning_set.extend(names);
                m
            }))
        }
        Some(rest) => {
            let w = string_to_warning_name(rest)?;
            if error_warnings().contains(&w) {
                return Err(WarningModeError::NoNoError(rest.to_string()));
            }
            let names = match w {
                WarningName::UnusedImports => unused_imports_warnings(),
                WarningName::UnusedImportsAll => return Err(WarningModeError::NoUnusedImportsAll),
                w => singleton(w),
            };
            Ok(Box::new(move |mut m| {
                for n in &names {
                    m.warning_set.remove(n);
                }
                m
            }))
        }
    }
}

fn string_to_warning_name(s: &str) -> Result<WarningName, WarningModeError> {
    WarningName::from_str(s).ok_or_else(|| WarningModeError::Unknown(s.to_string()))
}

fn singleton(w: WarningName) -> BTreeSet<WarningName> {
    let mut s = BTreeSet::new();
    s.insert(w);
    s
}

/* -------------------------------------------------------------------------- */
/* Named warning sets                                                        */
/* -------------------------------------------------------------------------- */

/// `warningSets`: the groups `-W` accepts besides individual warning names,
/// in the order they should be listed (`untable` in [`usage_warning`] then
/// sorts them).
pub fn warning_sets() -> Vec<(&'static str, BTreeSet<WarningName>)> {
    vec![
        ("all", all_warnings()),
        ("warn", usual_warnings()),
        ("ignore", error_warnings()),
    ]
}

/// Human-readable description of each entry of [`warning_sets`], in the same
/// order, for [`usage_warning`].
fn warning_set_descriptions() -> Vec<(&'static str, &'static str)> {
    vec![
        ("all", "All of the existing warnings"),
        ("warn", "Default warning level"),
        ("ignore", "Ignore all the benign warnings"),
    ]
}

pub fn no_warnings() -> BTreeSet<WarningName> {
    BTreeSet::new()
}

pub fn all_warnings() -> BTreeSet<WarningName> {
    ALL_WARNING_NAMES.iter().copied().collect()
}

pub fn unsolved_warnings() -> BTreeSet<WarningName> {
    [WarningName::UnsolvedMetaVariables, WarningName::UnsolvedInteractionMetas, WarningName::UnsolvedConstraints]
        .into_iter()
        .collect()
}

pub fn incomplete_match_warnings() -> BTreeSet<WarningName> {
    singleton(WarningName::CoverageIssue)
}

/// Warnings enabled by `--exact-split`.
pub fn exact_split_warnings() -> BTreeSet<WarningName> {
    [WarningName::CoverageNoExactSplit, WarningName::InlineNoExactSplit, WarningName::ShouldBeEtaRecordPattern]
        .into_iter()
        .collect()
}

/// Both of these are disabled together by `-WnoUnusedImports`.
pub fn unused_imports_warnings() -> BTreeSet<WarningName> {
    [WarningName::UnusedImports, WarningName::UnusedImportsAll].into_iter().collect()
}

/// The default `"warn"` set: everything except the exact-split-only warnings
/// and the noisy-by-default ones (mixfix fixity, telescope shadowing, and
/// unused imports, which are opt-in).
pub fn usual_warnings() -> BTreeSet<WarningName> {
    let mut ws = all_warnings();
    for w in exact_split_warnings() {
        ws.remove(&w);
    }
    for w in [
        WarningName::UnknownFixityInMixfixDecl,
        WarningName::ShadowingInTelescope,
        WarningName::UnusedImports,
        WarningName::UnusedImportsAll,
    ] {
        ws.remove(&w);
    }
    ws
}

/// Warnings that are always on and cannot be turned off — Agda calls these
/// "error warnings" even though they are reported through the ordinary
/// warning machinery, because they indicate the program is simply wrong
/// (`errorWarnings`).
pub fn error_warnings() -> BTreeSet<WarningName> {
    use WarningName::*;
    [
        CoverageIssue,
        InvalidCharacterLiteral,
        MissingDefinitions,
        MissingDataDeclaration,
        NotAllowedInMutual,
        NotStrictlyPositive,
        ConstructorDoesNotFitInData,
        OverlappingTokensWarning,
        PragmaCompiled,
        RecursiveRecordNeedsInductivity,
        SafeFlagPostulate,
        SafeFlagPragma,
        SafeFlagNonTerminating,
        SafeFlagTerminating,
        SafeFlagWithoutKFlagPrimEraseEquality,
        SafeFlagNoPositivityCheck,
        SafeFlagPolarity,
        SafeFlagNoUniverseCheck,
        SafeFlagInjective,
        SafeFlagNoCoverageCheck,
        TerminationIssue,
        TooManyArgumentsToSort,
        UnsolvedMetaVariables,
        UnsolvedInteractionMetas,
        UnsolvedConstraints,
        InfectiveImport,
        CoInfectiveImport,
        // 2024-02-15: ConfluenceCheckingIncompleteBecauseOfMeta used to be
        // here but was demoted to a benign warning; kept out on purpose.
        RewriteNonConfluent,
        RewriteMaybeNonConfluent,
        RewriteAmbiguousRules,
        RewriteMissingRule,
        LocalRewriteOutsideTelescope,
        InferredLocalRewrite,
        TopLevelPolarity,
        // Recoverable parse errors.
        MismatchedBrackets,
        // Recoverable scope-checking errors.
        HiddenNotInArgumentPosition,
        InstanceNotInArgumentPosition,
        MacroInLetBindings,
        AbstractInLetBindings,
        IllegalDeclarationInDataDefinition,
        UnknownNamesInFixityDecl,
        UnknownNamesInPolarityPragmas,
    ]
    .into_iter()
    .collect()
}

/* -------------------------------------------------------------------------- */
/* Warning names                                                             */
/* -------------------------------------------------------------------------- */

/// Every warning Agda can raise, one constructor each. `WarningName`.
///
/// This is meant to be in one-to-one correspondence with the warnings
/// actually raised elsewhere in the codebase; upstream's
/// `test/test-suite-covers-warnings.sh` checks that correspondence, which is
/// why the flag names (see [`WarningName::to_flag_name`]) must be pinned
/// exactly.
///
/// Variant names drop the Haskell constructors' trailing `_` (a
/// lens-avoidance convention with no meaning of its own; see
/// `PORTING.md`/naming table — the *spelling* is otherwise kept verbatim).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum WarningName {
    // Option warnings
    OptionRenamed,
    WarningProblem,
    LocalRewritingConfluenceCheck,
    // Parser warnings
    OverlappingTokensWarning,
    MisplacedAttributes,
    UnknownPolarity,
    UnknownAttribute,
    UnsupportedAttribute,
    MultipleAttributes,
    MismatchedBrackets,
    // Library warnings
    LibUnknownField,
    // Nicifier warnings
    DefinitionBeforeDeclaration,
    DivergentModalityInClause,
    EmptyAbstract,
    EmptyConstructor,
    EmptyField,
    EmptyGeneralize,
    EmptyInstance,
    EmptyMacro,
    EmptyMutual,
    EmptyPostulate,
    EmptyPrimitive,
    EmptyPrivate,
    EmptyRewritePragma,
    EmptyWhere,
    EmptyPolarityPragma,
    HiddenGeneralize,
    InvalidCatchallPragma,
    InvalidConstructorBlock,
    InvalidCoverageCheckPragma,
    InvalidDataOrRecDefParameter,
    InvalidEtaEqualityPragma,
    InvalidNoPositivityCheckPragma,
    InvalidNoUniverseCheckPragma,
    DuplicateRecordDirective,
    InvalidTerminationCheckPragma,
    InvalidTacticAttribute,
    MissingDataDeclaration,
    MissingDefinitions,
    NotAllowedInMutual,
    OpenImportAbstract,
    OpenImportPrivate,
    PolarityPragmasButNotPostulates,
    PragmaCompiled,
    PragmaNoTerminationCheck,
    ShadowingInTelescope,
    UnknownFixityInMixfixDecl,
    UnknownNamesInFixityDecl,
    UnknownNamesInPolarityPragmas,
    UselessAbstract,
    UselessImport,
    UselessInstance,
    UselessMacro,
    UselessPrivate,
    // Scope and type checking warnings
    AbsurdPatternRequiresAbsentRHS,
    AsPatternShadowsConstructorOrPatternSynonym,
    PatternShadowsConstructor,
    CantGeneralizeOverSorts,
    ClashesViaRenaming,
    CoverageIssue,
    CoverageNoExactSplit,
    InlineNoExactSplit,
    DeprecationWarning,
    DuplicateUsing,
    FixingCohesion,
    FixingPolarity,
    FixingRelevance,
    MisplacedRewrite,
    FixityInRenamingModule,
    InvalidCharacterLiteral,
    UnusedImports,
    UnusedImportsAll,
    UselessPragma,
    IllegalDeclarationInDataDefinition,
    IllformedAsClause,
    InstanceArgWithExplicitArg,
    InstanceWithExplicitArg,
    InstanceNoOutputTypeName,
    InteractionMetaBoundaries,
    InversionDepthReached,
    ModuleDoesntExport,
    NotInScope,
    NotStrictlyPositive,
    ConstructorDoesNotFitInData,
    CoinductiveEtaRecord,
    /// `UnguardedEtaRecordW_` upstream; the flag name is `UnguardedEtaRecord`
    /// (see [`WarningName::to_flag_name`]) — the trailing `W` in the Haskell
    /// constructor avoids a clash with a same-named error, which does not
    /// apply to the flag namespace.
    UnguardedEtaRecordW,
    UnsupportedIndexedMatch,
    OldBuiltin,
    BuiltinDeclaresIdentifier,
    PlentyInHardCompileTimeMode,
    PragmaCompileErased,
    PragmaCompileList,
    PragmaCompileMaybe,
    PragmaCompileUnparsable,
    PragmaCompileWrong,
    PragmaCompileWrongName,
    PragmaExpectsDefinedSymbol,
    PragmaExpectsUnambiguousConstructorOrFunction,
    PragmaExpectsUnambiguousProjectionOrFunction,
    UnknownJSPrimitive,
    NoMain,
    NotARewriteRule,
    RewriteLHSNotDefinitionOrConstructor,
    RewriteVariablesNotBoundByLHS,
    RewriteVariablesBoundMoreThanOnce,
    RewriteVariablesBoundInSingleton,
    RewriteLHSReduces,
    RewriteHeadSymbolIsProjectionLikeFunction,
    RewriteHeadSymbolIsTypeConstructor,
    RewriteHeadSymbolContainsMetas,
    RewriteConstructorParametersNotGeneral,
    RewriteContainsUnsolvedMetaVariables,
    RewriteBlockedOnProblems,
    RewriteRequiresDefinitions,
    RewriteDoesNotTargetRewriteRelation,
    RewriteBeforeFunctionDefinition,
    RewriteBeforeMutualFunctionDefinition,
    ConfluenceCheckingIncompleteBecauseOfMeta,
    ConfluenceForCubicalNotSupported,
    RewriteMaybeNonConfluent,
    RewriteNonConfluent,
    RewriteAmbiguousRules,
    RewriteMissingRule,
    DuplicateRewriteRule,
    LocalRewriteOutsideTelescope,
    InferredLocalRewrite,
    SafeFlagInjective,
    SafeFlagNoCoverageCheck,
    SafeFlagNonTerminating,
    SafeFlagNoPositivityCheck,
    SafeFlagNoUniverseCheck,
    SafeFlagPolarity,
    SafeFlagPostulate,
    SafeFlagPragma,
    SafeFlagTerminating,
    SafeFlagWithoutKFlagPrimEraseEquality,
    ShouldBeEtaRecordPattern,
    TerminationIssue,
    TooManyArgumentsToSort,
    UnreachableClauses,
    UnsolvedConstraints,
    UnsolvedInteractionMetas,
    UnsolvedMetaVariables,
    UselessHiding,
    UselessInline,
    UselessPatternDeclarationForRecord,
    UselessPublic,
    UselessTactic,
    UserWarning,
    InvalidDisplayForm,
    UnusedVariablesInDisplayForm,
    RewritesNothing,
    RecursiveRecordNeedsInductivity,
    WithClauseProjectionFixityMismatch,
    WithoutKFlagPrimEraseEquality,
    ConflictingPragmaOptions,
    WrongInstanceDeclaration,
    TooManyPolarities,
    TopLevelPolarity,
    // Checking consistency of options
    CoInfectiveImport,
    InfectiveImport,
    // Record field warnings
    DuplicateFields,
    TooManyFields,
    // Opaque/unfolding
    MissingTypeSignatureForOpaque,
    NotAffectedByOpaque,
    UnfoldingWrongName,
    UnfoldTransparentName,
    UselessOpaque,
    // Recoverable scope checking errors
    HiddenNotInArgumentPosition,
    InstanceNotInArgumentPosition,
    MacroInLetBindings,
    AbstractInLetBindings,
    // Cubical
    FaceConstraintCannotBeHidden,
    FaceConstraintCannotBeNamed,
    // Backends
    CustomBackendWarning,
}

/// Every [`WarningName`], in declaration order. Mirrors `[minBound..maxBound]`
/// upstream.
pub const ALL_WARNING_NAMES: [WarningName; 175] = {
    use WarningName::*;
    [
        OptionRenamed,
        WarningProblem,
        LocalRewritingConfluenceCheck,
        OverlappingTokensWarning,
        MisplacedAttributes,
        UnknownPolarity,
        UnknownAttribute,
        UnsupportedAttribute,
        MultipleAttributes,
        MismatchedBrackets,
        LibUnknownField,
        DefinitionBeforeDeclaration,
        DivergentModalityInClause,
        EmptyAbstract,
        EmptyConstructor,
        EmptyField,
        EmptyGeneralize,
        EmptyInstance,
        EmptyMacro,
        EmptyMutual,
        EmptyPostulate,
        EmptyPrimitive,
        EmptyPrivate,
        EmptyRewritePragma,
        EmptyWhere,
        EmptyPolarityPragma,
        HiddenGeneralize,
        InvalidCatchallPragma,
        InvalidConstructorBlock,
        InvalidCoverageCheckPragma,
        InvalidDataOrRecDefParameter,
        InvalidEtaEqualityPragma,
        InvalidNoPositivityCheckPragma,
        InvalidNoUniverseCheckPragma,
        DuplicateRecordDirective,
        InvalidTerminationCheckPragma,
        InvalidTacticAttribute,
        MissingDataDeclaration,
        MissingDefinitions,
        NotAllowedInMutual,
        OpenImportAbstract,
        OpenImportPrivate,
        PolarityPragmasButNotPostulates,
        PragmaCompiled,
        PragmaNoTerminationCheck,
        ShadowingInTelescope,
        UnknownFixityInMixfixDecl,
        UnknownNamesInFixityDecl,
        UnknownNamesInPolarityPragmas,
        UselessAbstract,
        UselessImport,
        UselessInstance,
        UselessMacro,
        UselessPrivate,
        AbsurdPatternRequiresAbsentRHS,
        AsPatternShadowsConstructorOrPatternSynonym,
        PatternShadowsConstructor,
        CantGeneralizeOverSorts,
        ClashesViaRenaming,
        CoverageIssue,
        CoverageNoExactSplit,
        InlineNoExactSplit,
        DeprecationWarning,
        DuplicateUsing,
        FixingCohesion,
        FixingPolarity,
        FixingRelevance,
        MisplacedRewrite,
        FixityInRenamingModule,
        InvalidCharacterLiteral,
        UnusedImports,
        UnusedImportsAll,
        UselessPragma,
        IllegalDeclarationInDataDefinition,
        IllformedAsClause,
        InstanceArgWithExplicitArg,
        InstanceWithExplicitArg,
        InstanceNoOutputTypeName,
        InteractionMetaBoundaries,
        InversionDepthReached,
        ModuleDoesntExport,
        NotInScope,
        NotStrictlyPositive,
        ConstructorDoesNotFitInData,
        CoinductiveEtaRecord,
        UnguardedEtaRecordW,
        UnsupportedIndexedMatch,
        OldBuiltin,
        BuiltinDeclaresIdentifier,
        PlentyInHardCompileTimeMode,
        PragmaCompileErased,
        PragmaCompileList,
        PragmaCompileMaybe,
        PragmaCompileUnparsable,
        PragmaCompileWrong,
        PragmaCompileWrongName,
        PragmaExpectsDefinedSymbol,
        PragmaExpectsUnambiguousConstructorOrFunction,
        PragmaExpectsUnambiguousProjectionOrFunction,
        UnknownJSPrimitive,
        NoMain,
        NotARewriteRule,
        RewriteLHSNotDefinitionOrConstructor,
        RewriteVariablesNotBoundByLHS,
        RewriteVariablesBoundMoreThanOnce,
        RewriteVariablesBoundInSingleton,
        RewriteLHSReduces,
        RewriteHeadSymbolIsProjectionLikeFunction,
        RewriteHeadSymbolIsTypeConstructor,
        RewriteHeadSymbolContainsMetas,
        RewriteConstructorParametersNotGeneral,
        RewriteContainsUnsolvedMetaVariables,
        RewriteBlockedOnProblems,
        RewriteRequiresDefinitions,
        RewriteDoesNotTargetRewriteRelation,
        RewriteBeforeFunctionDefinition,
        RewriteBeforeMutualFunctionDefinition,
        ConfluenceCheckingIncompleteBecauseOfMeta,
        ConfluenceForCubicalNotSupported,
        RewriteMaybeNonConfluent,
        RewriteNonConfluent,
        RewriteAmbiguousRules,
        RewriteMissingRule,
        DuplicateRewriteRule,
        LocalRewriteOutsideTelescope,
        InferredLocalRewrite,
        SafeFlagInjective,
        SafeFlagNoCoverageCheck,
        SafeFlagNonTerminating,
        SafeFlagNoPositivityCheck,
        SafeFlagNoUniverseCheck,
        SafeFlagPolarity,
        SafeFlagPostulate,
        SafeFlagPragma,
        SafeFlagTerminating,
        SafeFlagWithoutKFlagPrimEraseEquality,
        ShouldBeEtaRecordPattern,
        TerminationIssue,
        TooManyArgumentsToSort,
        UnreachableClauses,
        UnsolvedConstraints,
        UnsolvedInteractionMetas,
        UnsolvedMetaVariables,
        UselessHiding,
        UselessInline,
        UselessPatternDeclarationForRecord,
        UselessPublic,
        UselessTactic,
        UserWarning,
        InvalidDisplayForm,
        UnusedVariablesInDisplayForm,
        RewritesNothing,
        RecursiveRecordNeedsInductivity,
        WithClauseProjectionFixityMismatch,
        WithoutKFlagPrimEraseEquality,
        ConflictingPragmaOptions,
        WrongInstanceDeclaration,
        TooManyPolarities,
        TopLevelPolarity,
        CoInfectiveImport,
        InfectiveImport,
        DuplicateFields,
        TooManyFields,
        MissingTypeSignatureForOpaque,
        NotAffectedByOpaque,
        UnfoldingWrongName,
        UnfoldTransparentName,
        UselessOpaque,
        HiddenNotInArgumentPosition,
        InstanceNotInArgumentPosition,
        MacroInLetBindings,
        AbstractInLetBindings,
        FaceConstraintCannotBeHidden,
        FaceConstraintCannotBeNamed,
        CustomBackendWarning,
    ]
};

impl WarningName {
    /// The `-W`/`--warning` flag spelling: the constructor name, minus the
    /// trailing `_` that upstream drops via `initWithDefault`, with two
    /// special cases. `warningNameToString`.
    pub fn to_flag_name(self) -> String {
        match self {
            WarningName::UnguardedEtaRecordW => "UnguardedEtaRecord".to_string(),
            WarningName::UnusedImportsAll => "UnusedImports=all".to_string(),
            w => format!("{w:?}"),
        }
    }

    /// Parse a `-W`/`--warning` flag spelling back to a [`WarningName`].
    /// `string2WarningName`.
    pub fn from_str(s: &str) -> Option<WarningName> {
        ALL_WARNING_NAMES.iter().copied().find(|w| w.to_flag_name() == s)
    }

    /// Completion of "This warning is about ...", used to build
    /// [`usage_warning`]. Empty for names deliberately left undocumented
    /// (there are none at present, but the type allows it, matching
    /// upstream's "leave String empty to skip that name"). `warningNameDescription`.
    pub fn description(self) -> &'static str {
        use WarningName::*;
        match self {
            OptionRenamed => "Renamed options.",
            WarningProblem => "Problems with switching warnings.",
            LocalRewritingConfluenceCheck => "Confluence checking local rewrite rules in not yet implemented.",
            OverlappingTokensWarning => "Multi-line comments spanning one or more literate text blocks.",
            MisplacedAttributes => "Attributes where they are not supported.",
            UnknownPolarity => "Unknown polarities.",
            UnknownAttribute => "Unknown attributes.",
            UnsupportedAttribute => "Unsupported attributes.",
            MultipleAttributes => "Multiple attributes.",
            MismatchedBrackets => "Mismatched brackets.",
            LibUnknownField => "Unknown fields in library files.",
            DivergentModalityInClause => "Divergent modalities in function clauses.",
            EmptyAbstract => "Empty `abstract' blocks.",
            EmptyConstructor => "Empty `constructor' blocks.",
            EmptyField => "Empty `field` blocks.",
            EmptyGeneralize => "Empty `variable' blocks.",
            EmptyInstance => "Empty `instance' blocks.",
            EmptyMacro => "Empty `macro' blocks.",
            EmptyMutual => "Empty `mutual' blocks.",
            EmptyPostulate => "Empty `postulate' blocks.",
            EmptyPrimitive => "Empty `primitive' blocks.",
            EmptyPrivate => "Empty `private' blocks.",
            EmptyRewritePragma => "Empty `REWRITE' pragmas.",
            EmptyWhere => "Empty `where' blocks.",
            EmptyPolarityPragma => "`POLARITY' pragmas giving no polarities.",
            HiddenGeneralize => "Hidden identifiers in variable blocks.",
            InvalidCatchallPragma => "`CATCHALL' pragmas before a non-function clause.",
            InvalidConstructorBlock => "`constructor' blocks outside of `interleaved mutual' blocks.",
            InvalidCoverageCheckPragma => "Coverage checking pragmas before non-function or `mutual' blocks.",
            InvalidDataOrRecDefParameter => {
                "Invalid decorations of parameters of a `data' or `record' definition (that is separate of the `data' or `record' declaration)."
            }
            InvalidEtaEqualityPragma => {
                "Eta equality pragmas before something other than a `record' type declaration."
            }
            InvalidNoPositivityCheckPragma => {
                "Positivity checking pragmas before non-`data', `record' or `mutual' blocks."
            }
            InvalidNoUniverseCheckPragma => "Universe checking pragmas before non-`data' or `record' declaration.",
            DuplicateRecordDirective => "Conflicting directives in a record declaration.",
            InvalidTacticAttribute => "Misplaced @(tactic ...) attributes.",
            InvalidTerminationCheckPragma => "Termination checking pragmas before non-function or `mutual' blocks.",
            MissingDataDeclaration => "Constructor definitions not associated to a data declaration.",
            MissingDefinitions => "Declarations not associated to a definition.",
            NotAllowedInMutual => "Declarations not allowed in a mutual block.",
            OpenImportAbstract => "`open' or `import' statements in 'abstract' blocks.",
            OpenImportPrivate => "`open' or `import' statements in 'private' blocks.",
            PolarityPragmasButNotPostulates => "Polarity pragmas for non-postulates.",
            PragmaCompiled => "'COMPILE' pragmas in safe mode.",
            PragmaNoTerminationCheck => "`NO_TERMINATION_CHECK' pragmas; such are deprecated.",
            ShadowingInTelescope => "Repeated variable names in telescopes.",
            UnknownFixityInMixfixDecl => "Mixfix names without an associated fixity declaration.",
            UnknownNamesInFixityDecl => "Names not declared in the same scope as their syntax or fixity declaration.",
            UnknownNamesInPolarityPragmas => "Names not declared in the same scope as their polarity pragmas.",
            UselessAbstract => "`abstract' blocks where they have no effect.",
            UselessHiding => "Names in `hiding' directive that are anyway not imported.",
            UselessImport => "`import' statements that do not bring anything into scope.",
            UselessInline => "`INLINE' pragmas where they have no effect.",
            UselessInstance => "`instance' blocks where they have no effect.",
            UselessMacro => "`macro' blocks where they have no effect.",
            UselessPrivate => "`private' blocks where they have no effect.",
            UselessPublic => "`public' directives that have no effect.",
            UselessPatternDeclarationForRecord => "`pattern' attributes where they have no effect.",
            UselessTactic => "`@tactic` attributes where they have no effect.",
            AbsurdPatternRequiresAbsentRHS => "Clauses with an absurd pattern that have a right hand side.",
            AsPatternShadowsConstructorOrPatternSynonym => {
                "@-patterns that shadow constructors or pattern synonyms."
            }
            PatternShadowsConstructor => "Pattern variables that shadow constructors.",
            CantGeneralizeOverSorts => "Attempts to generalize over sort metas in 'variable' declaration.",
            ClashesViaRenaming => "Clashes introduced by `renaming'.",
            CoverageIssue => "Failed coverage checks.",
            CoverageNoExactSplit => "Failed exact split checks.",
            InlineNoExactSplit => "Failed exact split checks after inlining record constructors.",
            DeprecationWarning => "Deprecated features.",
            DefinitionBeforeDeclaration => "Definitions that occur before their declarations.",
            FixingRelevance => "Correcting invalid user-written relevance attribute.",
            FixingCohesion => "Correcting invalid user-written cohesion attribute.",
            FixingPolarity => "Correcting invalid user-written polarity attribute.",
            MisplacedRewrite => "Ignoring invalid user-written local rewrite attribute.",
            InvalidCharacterLiteral => "Illegal character literals.",
            UselessPragma => "Pragmas that get ignored.",
            IllegalDeclarationInDataDefinition => "Declarations not allowed in `data' definitions.",
            IllformedAsClause => "Illformed `as'-clauses in `import' statements.",
            InstanceNoOutputTypeName => {
                "Instance arguments whose type does not end in a named or variable type; those are never considered by instance search."
            }
            InstanceArgWithExplicitArg => {
                "Instance arguments with explicit arguments; those are never considered by instance search."
            }
            InstanceWithExplicitArg => {
                "`instance` declarations with explicit arguments; those are never considered by instance search."
            }
            InversionDepthReached => "Inversions of pattern-matching failures due to exhausted inversion depth.",
            ModuleDoesntExport => "Imported names that are not actually exported.",
            DuplicateUsing => "Repeated names in using directive.",
            FixityInRenamingModule => "Fixity annotations in `renaming' directive for `module'.",
            NotInScope => "Out of scope names.",
            NotStrictlyPositive => "Failed strict positivity checks.",
            ConstructorDoesNotFitInData => "Failed constructor size checks.",
            CoinductiveEtaRecord => "Record type declared as both coinductive and having eta-equality.",
            UnguardedEtaRecordW => {
                "Record type declared with eta-equality that has an unguarded recursive occurrence."
            }
            UnsupportedIndexedMatch => {
                "Failures to compute full equivalence when splitting on indexed family."
            }
            OldBuiltin => "Deprecated `BUILTIN' pragmas.",
            BuiltinDeclaresIdentifier => {
                "`BUILTIN' pragmas that declare a new identifier but have been given an existing one."
            }
            PlentyInHardCompileTimeMode => "Uses of @\u{03c9} or @plenty in hard compile-time mode.",
            PragmaCompileErased => "`COMPILE' pragmas targeting an erased symbol.",
            PragmaCompileList => "`COMPILE GHC' pragmas for lists.",
            PragmaCompileMaybe => "`COMPILE GHC' pragmas for `MAYBE'.",
            PragmaCompileUnparsable => "Unparsable `COMPILE GHC' pragmas.",
            PragmaCompileWrong => "Ill-formed `COMPILE GHC' pragmas.",
            PragmaCompileWrongName => {
                "`COMPILE' pragmas referring to identifiers that are neither definitions nor constructors.'"
            }
            PragmaExpectsDefinedSymbol => "Pragmas referring to identifiers that are not defined symbols.",
            PragmaExpectsUnambiguousConstructorOrFunction => {
                "Pragmas referring to identifiers that are not unambiguous constructors or functions.'"
            }
            PragmaExpectsUnambiguousProjectionOrFunction => {
                "Pragmas referring to identifiers that are not unambiguous projections or functions.'"
            }
            UnknownJSPrimitive => {
                "Primitive compiled to `Undefined' by the JS backend because it is not in the list of known primitives."
            }
            NoMain => "Compilation of modules that do not define `main'.",
            NotARewriteRule => {
                "`REWRITE pragmas referring to identifiers that are neither definitions nor constructors.'"
            }
            RewriteLHSNotDefinitionOrConstructor => "Rewrite rule head symbol is not a defined symbol or constructor.",
            RewriteVariablesNotBoundByLHS => "Rewrite rule does not bind all of its variables.",
            RewriteVariablesBoundMoreThanOnce => "Constructor-headed rewrite rule has non-linear parameters.",
            RewriteVariablesBoundInSingleton => {
                "Rewrite rule binds some variables in possibly definitionally singular contexts."
            }
            RewriteLHSReduces => "Rewrite rule LHS is not in weak-head normal form.",
            RewriteHeadSymbolIsProjectionLikeFunction => "Rewrite rule head symbol is a projection-like function.",
            RewriteHeadSymbolIsTypeConstructor => "Rewrite rule head symbol is a type constructor.",
            RewriteHeadSymbolContainsMetas => "Definition of rewrite rule head symbol contains unsolved metas.",
            RewriteConstructorParametersNotGeneral => {
                "Constructor-headed rewrite rule parameters are not fully general."
            }
            RewriteContainsUnsolvedMetaVariables => "Rewrite rule contains unsolved metas.",
            RewriteBlockedOnProblems => "Checking rewrite rule blocked by unsolved constraint.",
            RewriteRequiresDefinitions => "Checking rewrite rule blocked by missing definition.",
            RewriteDoesNotTargetRewriteRelation => "Rewrite rule does not target the rewrite relation.",
            RewriteBeforeFunctionDefinition => "Rewrite rule is not yet defined.",
            RewriteBeforeMutualFunctionDefinition => "Mutually declaration with the rewrite rule is not yet defined.",
            ConfluenceCheckingIncompleteBecauseOfMeta => "Incomplete confluence checks because of unsolved metas.",
            ConfluenceForCubicalNotSupported => "Incomplete confluence checks because of `--cubical'.",
            RewriteMaybeNonConfluent => "Failed local confluence checks while computing overlap.",
            RewriteNonConfluent => "Failed local confluence checks while joining critical pairs.",
            RewriteAmbiguousRules => "Failed global confluence checks because of overlapping rules.",
            RewriteMissingRule => "Failed global confluence checks because of missing rule.",
            DuplicateRewriteRule => "Duplicate rewrite rules.",
            LocalRewriteOutsideTelescope => "'@rewrite' arguments are (currently) only allowed in module telescopes.",
            InferredLocalRewrite => "Tried to solve a meta with an '@rewrite' function.",
            SafeFlagInjective => "`INJECTIVE' pragmas with the safe flag.",
            SafeFlagNoCoverageCheck => "`NON_COVERING` pragmas with the safe flag.",
            SafeFlagNonTerminating => "`NON_TERMINATING' pragmas with the safe flag.",
            SafeFlagNoPositivityCheck => "`NO_POSITIVITY_CHECK' pragmas with the safe flag.",
            SafeFlagNoUniverseCheck => "`NO_UNIVERSE_CHECK' pragmas with the safe flag.",
            SafeFlagPolarity => "`POLARITY' pragmas with the safe flag.",
            SafeFlagPostulate => "`postulate' blocks with the safe flag.",
            SafeFlagPragma => "Unsafe `OPTIONS' pragmas with the safe flag.",
            SafeFlagTerminating => "`TERMINATING' pragmas with the safe flag.",
            SafeFlagWithoutKFlagPrimEraseEquality => "`primEraseEquality' used with the safe and without-K flags.",
            ConflictingPragmaOptions => "Conflicting pragma options.",
            TerminationIssue => "Failed termination checks.",
            UnreachableClauses => "Unreachable function clauses.",
            UnsolvedConstraints => "Unsolved constraints.",
            UnsolvedInteractionMetas => "Unsolved interaction meta variables.",
            InteractionMetaBoundaries => "Interaction meta variables that have unsolved boundary constraints.",
            UnsolvedMetaVariables => "Unsolved meta variables.",
            UserWarning => "User-defined warnings via one of the 'WARNING_ON_*' pragmas.",
            InvalidDisplayForm => "Invalid display forms.",
            UnusedVariablesInDisplayForm => "Bound but unused variables in display forms.",
            ShouldBeEtaRecordPattern => "Irrefutable record pattern without eta.",
            TooManyArgumentsToSort => "Extra arguments given to a sort.",
            RecursiveRecordNeedsInductivity => "Recursive records declared neither `inductive' nor `coinductive'.",
            RewritesNothing => "`rewrite' clauses that do not fire.",
            WithClauseProjectionFixityMismatch => {
                "With clauses using projections in different fixities than their parent clauses."
            }
            WithoutKFlagPrimEraseEquality => "Uses of `primEraseEquality' with the without-K flags.",
            WrongInstanceDeclaration => "Instances that do not adhere to the required format.",
            TooManyPolarities => "Too many polarities given in POLARITY pragma.",
            TopLevelPolarity => "Declaring definitions with an explicit polarity annotation.",
            UnusedImports => "Identifiers brought into scope but never referenced.",
            UnusedImportsAll => "Identifiers brought into scope but never referenced (strict version).",
            CoInfectiveImport => "Importing a file not using e.g. `--safe'  from one which does.",
            InfectiveImport => "Importing a file using e.g. `--cubical' into one which does not.",
            DuplicateFields => "Record expressions with duplicate field names.",
            TooManyFields => "Record expressions with invalid field names.",
            MissingTypeSignatureForOpaque => "Definitions that are `abstract` or `opaque` yet lack type signatures.",
            NotAffectedByOpaque => "Declarations unaffected by enclosing `opaque` blocks.",
            UnfoldingWrongName => "Names in `unfolding` clause that are not unambiguous functions.",
            UnfoldTransparentName => "Non-`opaque` names mentioned in an `unfolding` clause.",
            UselessOpaque => "`opaque` blocks that have no effect.",
            HiddenNotInArgumentPosition => "Hidden argument with no matching function.",
            InstanceNotInArgumentPosition => "Instance argument with no matching function.",
            MacroInLetBindings => "Macros can not be let-bound.",
            AbstractInLetBindings => "Let bindings can not contain abstract declarations.",
            FaceConstraintCannotBeHidden => "Face constraint patterns that are given as implicit arguments.",
            FaceConstraintCannotBeNamed => "Face constraint patterns that are given as named arguments.",
            CustomBackendWarning => "Custom warnings from backends.",
        }
    }
}

/* -------------------------------------------------------------------------- */
/* --help=warning                                                             */
/* -------------------------------------------------------------------------- */

/// The text of `agda --help=warning`. `usageWarning`.
pub fn usage_warning() -> String {
    let severe: Vec<WarningName> = ALL_WARNING_NAMES.iter().copied().filter(|w| error_warnings().contains(w)).collect();
    let benign: Vec<WarningName> = ALL_WARNING_NAMES.iter().copied().filter(|w| !error_warnings().contains(w)).collect();

    let group_rows: Vec<(String, String)> =
        warning_set_descriptions().into_iter().map(|(n, d)| (n.to_string(), d.to_string())).collect();

    [
        "The -W or --warning option can be used to disable or enable different warnings. The flag -W error (or --warning=error) can be used to turn all warnings into errors, while -W noerror turns this off again.".to_string(),
        String::new(),
        "A group of warnings can be enabled by -W group, where group is one of the following:".to_string(),
        String::new(),
        untable(group_rows),
        "Individual benign warnings can be turned on and off by -W Name and -W noName, respectively, where Name comes from the following list (warnings marked with 'd' are turned on by default):".to_string(),
        String::new(),
        warning_table(true, &benign),
        "Error warnings are always on and cannot be turned off:".to_string(),
        String::new(),
        warning_table(false, &severe),
    ]
    .join("\n")
}

fn warning_table(print_d: bool, ws: &[WarningName]) -> String {
    let usual = usual_warnings();
    let rows: Vec<(String, String)> = ws
        .iter()
        .filter(|w| !w.description().is_empty())
        .map(|&w| {
            let marker = if print_d { if usual.contains(&w) { "d" } else { " " } } else { "" };
            let content = if print_d { format!("{marker} {}", w.description()) } else { format!(" {}", w.description()) };
            (w.to_flag_name(), content)
        })
        .collect();
    untable(rows)
}

/// `untable`: a two-column table, first column left-padded to the widest
/// header in the (already-sorted) row set, one row per line.
fn untable(mut rows: Vec<(String, String)>) -> String {
    rows.sort();
    let len = rows.iter().map(|(h, _)| h.chars().count()).max().unwrap_or(0);
    let mut out = String::new();
    for (hdr, cnt) in &rows {
        out.push_str(hdr);
        let pad = 1 + len.saturating_sub(hdr.chars().count());
        out.extend(std::iter::repeat_n(' ', pad));
        out.push_str(cnt);
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_warning_name_round_trips_through_its_flag_name() {
        for w in ALL_WARNING_NAMES {
            assert_eq!(WarningName::from_str(&w.to_flag_name()), Some(w), "{w:?}");
        }
    }

    #[test]
    fn unused_imports_all_uses_the_special_flag_spelling() {
        assert_eq!(WarningName::UnusedImportsAll.to_flag_name(), "UnusedImports=all");
        assert_eq!(WarningName::UnguardedEtaRecordW.to_flag_name(), "UnguardedEtaRecord");
    }

    /// `warning_mode_update`'s `Ok` case is a `Box<dyn FnOnce>`, which has no
    /// `Debug` impl, so `Result::unwrap_err` (which needs `T: Debug` to
    /// print the `Ok` value on a wrongly-succeeding call) doesn't apply;
    /// match it out by hand instead.
    fn expect_err(s: &str) -> WarningModeError {
        match warning_mode_update(s) {
            Err(e) => e,
            Ok(_) => panic!("expected {s:?} to be rejected"),
        }
    }

    #[test]
    fn default_mode_is_the_warn_set_not_promoted_to_error() {
        let m = WarningMode::default_mode();
        assert!(!m.warn_to_error);
        assert_eq!(m.warning_set, usual_warnings());
    }

    #[test]
    fn error_warnings_cannot_be_turned_off() {
        let err = expect_err("noUnsolvedMetaVariables");
        assert_eq!(err, WarningModeError::NoNoError("UnsolvedMetaVariables".to_string()));
    }

    #[test]
    fn turning_off_an_error_warning_reports_which_one() {
        let err = expect_err("noTerminationIssue");
        assert!(matches!(err, WarningModeError::NoNoError(w) if w == "TerminationIssue"));
    }

    #[test]
    fn enabling_unused_imports_all_also_enables_unused_imports() {
        let update = warning_mode_update("UnusedImports=all").unwrap();
        let m = update(WarningMode { warning_set: no_warnings(), warn_to_error: false });
        assert!(m.contains(WarningName::UnusedImports));
        assert!(m.contains(WarningName::UnusedImportsAll));
    }

    #[test]
    fn disabling_unused_imports_all_specifically_is_refused() {
        let err = expect_err("noUnusedImports=all");
        assert_eq!(err, WarningModeError::NoUnusedImportsAll);
    }

    #[test]
    fn disabling_unused_imports_drops_both_variants() {
        let update = warning_mode_update("noUnusedImports").unwrap();
        let m = update(WarningMode { warning_set: unused_imports_warnings(), warn_to_error: false });
        assert!(!m.contains(WarningName::UnusedImports));
        assert!(!m.contains(WarningName::UnusedImportsAll));
    }

    #[test]
    fn error_flag_promotes_everything() {
        let update = warning_mode_update("error").unwrap();
        assert!(update(WarningMode::default_mode()).warn_to_error);
    }

    #[test]
    fn unknown_warning_name_is_reported() {
        let err = expect_err("TotallyNotAWarning");
        assert_eq!(err, WarningModeError::Unknown("TotallyNotAWarning".to_string()));
    }

    #[test]
    fn group_selects_the_named_set() {
        let update = warning_mode_update("all").unwrap();
        let m = update(WarningMode { warning_set: no_warnings(), warn_to_error: false });
        assert_eq!(m.warning_set, all_warnings());
    }

    #[test]
    fn usual_warnings_excludes_exact_split_and_unused_imports() {
        let usual = usual_warnings();
        assert!(!usual.contains(&WarningName::CoverageNoExactSplit));
        assert!(!usual.contains(&WarningName::UnusedImports));
        assert!(!usual.contains(&WarningName::UnknownFixityInMixfixDecl));
        assert!(!usual.contains(&WarningName::ShadowingInTelescope));
        assert!(usual.contains(&WarningName::NotStrictlyPositive));
    }

    #[test]
    fn usage_warning_pins_the_group_table_header_and_order() {
        let text = usage_warning();
        assert!(text.contains("all    All of the existing warnings\n"));
        assert!(text.contains("ignore Ignore all the benign warnings\n"));
        assert!(text.contains("warn   Default warning level\n"));
    }

    #[test]
    fn usage_warning_marks_default_benign_warnings_with_d() {
        let text = usage_warning();
        assert!(text.contains(
            "AbsurdPatternRequiresAbsentRHS                d Clauses with an absurd pattern that have a right hand side.\n"
        ));
        assert!(text.contains("CoverageNoExactSplit                            Failed exact split checks.\n"));
    }

    #[test]
    fn all_warning_names_are_unique() {
        let set: BTreeSet<WarningName> = ALL_WARNING_NAMES.into_iter().collect();
        assert_eq!(set.len(), ALL_WARNING_NAMES.len());
    }
}

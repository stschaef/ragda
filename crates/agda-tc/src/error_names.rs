//! The `TypeError` constructors this port reports under upstream's name: the
//! one central split between a type error agda raises too (a vetted name)
//! and this port's own catch-all (`GenericError` outside [`GENERIC_NAMED`],
//! or any constructor not in [`NAMES`]).
//!
//! Moved here from `agda-cli`'s `typecheck` so that the type checker can ask
//! the same question: `reflection::eval`'s `catchTC` catches exactly the
//! errors [`type_error_name`] names, and anything else stays a refusal.

use crate::monad::base::TypeError;


/// The `TypeError` constructor's name, which is the tag `test/Fail`'s goldens
/// carry in `error: [...]`.
///
/// `None` when it is not a name this crate has vetted; the caller then
/// reports `Unsupported` rather than inventing a tag.
pub fn type_error_name(k: &TypeError) -> Option<&'static str> {
    // A *dotted* tag, and the only one that has to be computed rather than
    // looked up: upstream's `errorNameString` joins `CannotQuote` to the
    // constructor of the nested `CannotQuote` enum, so the constructor head
    // alone (`CannotQuote`) is not a name any golden carries — all sixteen of
    // them say `CannotQuote.Expression`, `.Hidden`, `.Ambiguous`, `.Nothing`
    // or `.Pattern`.  Looking the *result* up in `NAMES` rather than
    // returning it directly keeps the invariant that every printed tag is a
    // vetted one, so the two table tests still cover these five.
    if let TypeError::CannotQuote(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    // `CannotQuoteTerm` likewise (`CannotQuoteTerm.Hidden`, `.Nothing`).
    if let TypeError::CannotQuoteTerm(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    // `SplitError` is dotted the same way (`SplitError.NotADatatype`).
    if let TypeError::SplitError(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    // And `UnquoteFailed` (`Unquote.StaleMeta`).
    if let TypeError::UnquoteFailed(w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    // And `ImpossibleConstructor` (`ImpossibleConstructor.UnifyConflict`).
    if let TypeError::ImpossibleConstructor(_, w) = k {
        let dotted = w.error_name();
        return NAMES.iter().copied().find(|n| **n == *dotted);
    }
    // `GenericError("<Name>: ...")` from the two raisers that spell an
    // upstream constructor this way on purpose -- `rules::builtin::type_error`
    // and `primitive::type_error` ("the message catalogue is keyed by
    // `ErrorName` and the renderer, not the raiser, decides the
    // prose") -- plus the few literal raises of the same shape.  Only the
    // names in [`GENERIC_NAMED`] are read; any other `GenericError` stays the
    // unvetted catch-all.
    if let TypeError::Rendered { name, .. } = k {
        return GENERIC_NAMED.iter().chain(NAMES.iter()).copied().find(|n| *n == *name);
    }
    if let TypeError::GenericError(m) = k {
        let (head, _) = m.split_once(": ")?;
        return GENERIC_NAMED.iter().copied().find(|n| **n == *head);
    }
    let head = constructor_head(k);
    NAMES.iter().copied().find(|n| **n == *head)
}

/// The upstream `TypeError` constructors `agda-tc` raises as
/// `GenericError("<Name>: <prose>")` and whose name this crate prints.
///
/// Measured before it was written: a Fail census at `e7c5d5fe`
/// (`scripts/refusal-census/fail-run.sh`) put 43 refused cases on a
/// `GenericError` with one of these prefixes, and the golden named the same
/// constructor for 40 of them.  The three that differ (`Issue4520`:
/// `BuiltinMustBeDef` where agda says `AmbiguousName`; `Issue2788c`:
/// `NeedOptionCubical` / `CoInfectiveImport`; `Quotient-constructor`:
/// `NoSuchBuiltinName` / `TrustedBuiltin`) are still rejections.  On the
/// Succeed side the only first-fire raises were `BuiltinInParameterisedModule`
/// (`Issue2824Nat`) and `DuplicateBuiltinBinding` (`BuiltinSucWarning`),
/// both traced to `rules::builtin::bind_builtin` and closed there (refused).
/// `Ambiguity:` is a prefix of the same shape that is *not* an upstream name
/// and is deliberately absent.
pub const GENERIC_NAMED: &[&str] = &[
    "BuiltinInParameterisedModule",
    "BuiltinMustBeConstructor",
    "BuiltinMustBeData",
    "BuiltinMustBeDef",
    "BuiltinMustBeFunction",
    "BuiltinMustBePostulate",
    "DuplicateBuiltinBinding",
    "DuplicatePrimitiveBinding",
    // `errNotPi`, `errNotPath`, `errNotProjOf`, `errNotConOf`
    // (`Rewriting/NonLinPattern.hs:392-436`), raised by
    // `agda_tc::rewriting`'s `patternFrom`.  Golden: `Fail/Issue6112`.
    "IlltypedRewriteRule",
    "IncorrectTypeForRewriteRelation",
    "InvalidBuiltin",
    "LiteralTooBig",
    "NeedOptionCubical",
    "NegativeLiteralInPattern",
    "NoBindingForBuiltin",
    "NoSuchBuiltinName",
    "NoSuchPrimitiveFunction",
    // Sized types (`crate::sized_types`), each raised at the one upstream
    // site of the constructor: `EmptyTypeOfSizes` (`SizedTypes.hs:83`),
    // `NeedOptionSizedTypes` (`Monad/SizedTypes.hs:42`),
    // `PostulatedSizeInModule` (`Rules/Decl.hs:659`),
    // `CannotSolveSizeConstraints` (`SizedTypes/Solve.hs:396`, `:570`) and
    // `ContradictorySizeConstraint` (`SizedTypes/Solve.hs:371`).
    "EmptyTypeOfSizes",
    "NeedOptionSizedTypes",
    "PostulatedSizeInModule",
    "CannotSolveSizeConstraints",
    "ContradictorySizeConstraint",
];

/// The constructor head of the `Debug` rendering: the port keeps the Haskell
/// spelling, so this is the upstream constructor (`agda-cli`'s
/// `constructor_head` is the same function).
fn constructor_head(k: &TypeError) -> String {
    let s = format!("{k:?}");
    s.split(['(', ' ', '{']).next().unwrap_or("").to_owned()
}

/// The `TypeError` constructors this crate is willing to print, spelled as
/// the goldens spell them.
///
/// A table rather than a `match` for two reasons: a constructor added to
/// `agda-tc` does not break the build of a crate whose author cannot edit
/// it, and a constructor *removed* from this list stops being printed rather
/// than being printed wrongly.  `GenericError` is deliberately absent — see
/// [`verdict`].
///
/// `UnsolvedMetas` and `UnsolvedConstraints` are also deliberately absent,
/// and for a *different* reason: `decl::check_solved` raises them at the end
/// of every declaration where upstream reports them once at the end of the
/// module, so the port raises them strictly more often than `agda` does.
/// That is the safe direction for a verdict but the wrong one for a *tag*,
/// so they stay `Unsupported` until the reporting is module-scoped.
///
/// **That was an argument; here is the measurement.**  A first-blocker census
/// over both corpora, joined against `scripts/score.sh`'s own `golden_key`
/// applied to all 1850 goldens:
///
/// | constructor | `Fail` cases reaching it | goldens the tag would match | `Succeed` cases (files `agda` accepts) |
/// |---|---|---|---|
/// | `UnsolvedConstraints` | 51 | **32** | **60** |
/// | `UnsolvedMetas` | 7 | 0 — all seven goldens say `[UnsolvedConstraints]`, which is not this constructor's spelling | 4 |
/// | `NotLeqSort` | 13 | **0** | **29** (one port defect, since closed: now vetted, see its entry) |
/// | `Impossible` | 6 | 0 | 5 |
/// | `InvalidInstanceHeadType` | 2 | **2** | **0** |
///
/// Only the last had a clean record, and it was the only one this table gained
/// then.  `NotLeqSort` joined it once all of its wrong raises were traced to a
/// single cause and that cause was closed.
/// Naming `UnsolvedConstraints` would buy 32 scored cases and pay with 19
/// `Fail` cases given a name their golden contradicts plus 60 `Succeed` files
/// rejected under a confident tag — which is the trade this table exists to
/// refuse.  The `unimplemented` line now carries the `Constraint` constructor
/// and `Blocker` of each stuck constraint ([`stuck_shapes`]) so that a future
/// attempt starts from a shape rather than from a count; the shapes were
/// looked at, and the best of them (`{ValueCmp/UnblockOnMeta}` alone) is 17
/// goldens matched against 3 contradicted and 22 `Succeed` files, which is not
/// clean either.
///
/// The five rows above are the *whole* census: `agda_tc`'s `TypeError` has 60
/// variants, 53 of them are vetted here, and the seven that are not are the
/// three still-refused rows above plus `GenericError` and `NoSuchName` (each
/// with its own arm in [`unfinished`]), `ScopeError` — whose only
/// constructions in the entire workspace are inside a `#[cfg(test)]` test in
/// `agda_tc::monad::base`, so it cannot reach this table from the binary — and
/// `UnequalSorts`, which has no raise site at all and is not an Agda 2.9.0
/// name either (see the removal note at the end of the table).
///
/// A number of the entries name a `TypeError` constructor `agda-tc` does not
/// have yet.  Those are inert by construction — [`type_error_name`] looks a
/// *constructor head* up in this table, so an entry with no constructor is
/// never reached — and are left in deliberately; see the four hiding errors
/// below for what that is for.  (`MetaIrrelevantSolution`, `NotAnExpression`,
/// `NotAValidLetBinding` and `ShouldBeEmpty` are the ones with no
/// `agda_tc::monad::base::TypeError` variant at all today.
/// `SortOfSplitVarError` left this list when `agda_tc::rules::lhs`'s
/// `check_fibrant_split` gave it a raise site.)
///
/// This paragraph used to give an exact count of the table and of the inert
/// half.  It had drifted by four, which is what a hand-maintained count does,
/// so it is gone; what is *asserted* instead is the pair of properties that
/// can actually go wrong:
///
///   * [`tests::every_vetted_error_tag_is_a_real_agda_error_name`] — every
///     entry is a name `agda --help=error` or the `errorWarnings` catalogue
///     lists, so no entry can put an invented tag in `error: [...]`.  The
///     table carried `UnequalSorts`, which is neither, until that was noticed
///     by hand.
///   * [`tests::the_vetted_tags_are_distinct`] — no entry appears twice.
///     `VariableIsIrrelevant` and `VariableIsErased` each did, silently,
///     because [`type_error_name`] takes the first match.
pub const NAMES: &[&str] = &[
    // `Generalize.hs:543`'s `prePrune`, raised by `crate::generalize`'s
    // `prune_unsolved_metas` exactly where upstream raises it.  Golden:
    // `Fail/Issue8161`.
    "GeneralizationPrepruneErrorRefinedContext",
    // `Rewriting/Confluence.hs`'s `errorWarnings`, raised by
    // `agda_tc::confluence` once its check returns.  Goldens:
    // `Fail/LocalRewritingNotConfluent`, `Fail/RewritingNonConfluent1-4`, …
    "RewriteNonConfluent",
    "RewriteMaybeNonConfluent",
    "RewriteAmbiguousRules",
    "RewriteMissingRule",
    // `primEraseEquality`'s `errorWarnings` member under `--safe
    // --without-K`, raised by `agda_tc::primitive::erase`.  Golden:
    // `Fail/UnsafePrimEraseEquality`.
    "SafeFlagWithoutKFlagPrimEraseEquality",
    // `quote`, both halves.  These five are reached from *two* raise sites —
    // `agda_tc::rules::term::check_quote` for a term and
    // `ScopeError::CannotQuote` for a pattern — and `type_error_name` has the
    // only arm in this file that computes a tag instead of matching a
    // constructor head, because upstream's name for them is dotted.  Every
    // one of the five has at least one `test/Fail` golden: `QuoteNothing` and
    // `QuoteMustBeAppliedToIdentifier` (`.Nothing`), `QuoteHidden` and
    // `QuotePatternHidden` (`.Hidden`), `AmbiguousQuote` (`.Ambiguous`),
    // `QuoteLiteral`/`QuoteMeta`/`QuoteSet1`/`Issue4534`/`QuotePatternSynonym`
    // (`.Expression`), and `QuotePattern`/`QuotePatternAbsurd`/
    // `QuotePatternLiteral`/`QuotePatternWildcard` (`.Pattern`).
    "CannotQuote.Nothing",
    "CannotQuote.Hidden",
    "CannotQuote.Ambiguous",
    "CannotQuote.Expression",
    "CannotQuote.Pattern",
    // A reflected `typeError` (`Unquote.hs` `tcTypeError`), raised only by
    // that primitive; seven `test/Fail` goldens carry it (`Issue3461`,
    // `Issue5317`, `Issue3553`, `Issue5699`, …).
    "UserError",
    // Unquoting a meta quoted in another module (`Unquote.hs:461`); the
    // golden is `StaleMetaLiteral`.
    "Unquote.StaleMeta",
    // `unquoteDecl`/`unquoteDef` whose computation is stuck on an unsolved
    // meta (`unquoteTop`'s `UnquoteFailed (BlockedOnMeta …)`); a tactic
    // postpones instead. The golden is `Fail/UnquoteBlocked`.
    "Unquote.BlockedOnMeta",
    // `getType`/`getDefinition` of a name not in the signature
    // (`Unquote.hs:924`, `constInfo`).
    "Unquote.UnboundName",
    // `declareDef` with a hidden argument (`Unquote.hs:997`), a `TypeError`
    // like `UnboundName`; the golden is `UnquoteCannotDeclareHiddenFunction`.
    "Unquote.CannotDeclareHiddenFunction",
    // `throwError`s of `UnquoteM`'s `ExceptT`, named when the unquote run
    // ends (`reflection::unquote::at_run_boundary`) and never shown to
    // `catchTC`.  Goldens: `UnquoteCommitTC`, `UnquoteCommitAfterDef`;
    // `Issue1228b`; `Issue1228`; `Issue7227`; `PostulateMacro`,
    // `StrangeRecursiveUnquote`; `Issue7326`.
    "Unquote.CommitAfterDef",
    "Unquote.ConInsteadOfDef",
    "Unquote.DefInsteadOfCon",
    "Unquote.EscapingVariable",
    "Unquote.NonCanonical",
    "Unquote.PatLamWithoutClauses",
    // `Rules/Term.hs:1546`; the golden is `UnquoteTermNothing`.
    "Unquote.NakedUnquote",
    // `runUnquoteM`'s `isDefined` (`Unquote.hs:123`).  Goldens:
    // `UnquoteDeclNotDefined`, `UnquoteDeclHelperNotDefined`.
    "Unquote.MissingDefinition",
    // `tcDefineData` / `tcDefineFun` (`Unquote.hs:1044`, `:1106`); the golden
    // is `UnquoteMissingDeclaration`.
    "Unquote.MissingDeclaration",
    // `tcDefineData` (`Unquote.hs:1048`); the golden is
    // `UnquoteDefineDataOverFun`.
    "Unquote.DefineDataNotData",
    // `splitPars` (`Unquote.hs:1172`); the golden is `Issue7576`.
    "Unquote.TooManyParameters",
    // `Rules/Term.hs:1542`, `:1545`.  Goldens: `QuoteTermHidden`,
    // `QuoteTermNothing`.
    "CannotQuoteTerm.Hidden",
    "CannotQuoteTerm.Nothing",
    // `requireAllowExec` (`Unquote.hs:1187`); the golden is
    // `NeedOptionAllowExec`.
    "NeedOptionAllowExec",
    // `ReflectedToAbstract.hs`'s `mkVar` and `checkClauseTelescopeBindings`
    // (`:297`), and `Rules/Def.hs:144`'s `checkMacroType`.  Goldens:
    // `Issue1303`, `Issue2006`, `TermSplicingOutOfScope`; `Issue5044`;
    // `MacroNotToTerm`.
    "DeBruijnIndexOutOfScope",
    "MissingBindingsForTelescopeVariables",
    "MacroResultTypeMismatch",
    "ShouldBePi",
    // `telePiPath`'s `getLevel` (`Telescope/Path.hs:71`); raised by
    // `rules::with::tele_pi_path_`.
    "PathAbstractionFailed",
    "ShouldBeASort",
    "ShouldBeRecordType",
    // The reflection `declareDef` of a name already in the signature
    // (`Unquote.hs:1007`).
    "ClashingDefinition",
    "UnequalTerms",
    // The `FailAsTypes` half of upstream's `ConversionError_`, split out in
    // `agda_tc::conversion::fail_conversion`.  `test/Fail` has 148 goldens
    // naming it against 162 naming `UnequalTerms`, and they were all one
    // constructor here, so half of every conversion failure was mislabelled.
    "UnequalTypes",
    // `UnequalSorts`, `UnequalLevel`, `UnequalRelevance`, `UnequalQuantity`,
    // `UnequalCohesion` and `UnequalHiding` **used to be listed here and are
    // not upstream names**; see the note at the end of this table.
    "NotAValidLetBinding",
    "NotInScope",
    "NoSuchModule",
    "AmbiguousName",
    // `VariableIsIrrelevant` and `VariableIsErased` were listed here *and*
    // again in the `rules/modality.rs` block below, where the raise sites are
    // documented.  `type_error_name` takes the first match, so the duplicates
    // were silent; `tests::the_vetted_tags_are_distinct` is what found them,
    // and the copies with the provenance are the ones kept.
    // The four hiding errors.  All four were listed here before `agda-tc` had
    // a constructor for any of them, so all four were inert; they now have
    // raise sites, each ported from a named upstream one:
    //
    // | name | upstream raise site | `test/Fail` goldens it unblocks |
    // |---|---|---|
    // | `WrongHidingInApplication` | `Rules/Application.hs:691` (`wrongPi`, no implicits inserted) | `WrongHidingInApplication` |
    // | `WrongNamedArgument`       | `Rules/Application.hs:693` (`wrongPi`, implicits inserted)    | `WrongNamedArgument` |
    // | `WrongHidingInLambda`      | `Rules/Term.hs:660`/`857`                                     | `WrongHidingInLambda` |
    // | `WrongHidingInLHS`         | `Rules/LHS.hs:244`, `ProblemRest.hs:126`, `Implicit.hs:102`   | `WrongHidingInLHS`, `Issue2075`, `Issue3074` |
    "WrongHidingInApplication",
    // `Rules/Term.hs:460` (data parameter) and `:553` (typed lambda binder):
    // `TacticDataParam`, `Issue6783`.
    "TacticAttributeNotAllowed",
    "WrongHidingInLambda",
    "WrongHidingInLHS",
    // Pattern synonyms, `TypeChecking/Patterns/Abstract.hs:91-92`,
    // `Rules/Application.hs:169` and `Monad/State.hs:585`.  Each is raised
    // from the same `insertImplicitPatSynArgs`/`mergePatternSynDefs` verdict
    // upstream raises it from, which is pure syntax: no solver involved.
    // Goldens: `PatternSynonymOverapplied`, `PatternSynonymUnderapplied`,
    // `PatternSynonymOverloaded` and kin in `test/Fail`.
    "BadArgumentsToPatternSynonym",
    "TooFewArgumentsToPatternSynonym",
    "CannotResolveAmbiguousPatternSynonym",
    // `Rules/LHS.hs:1069`/`:1638`, a `let` pattern that is not a record
    // pattern; raised by `rules::lhs` under `LetOrClause::LetLHS`.  Goldens:
    // `LetPatternData` and kin.
    "ShouldBeRecordPattern",
    // `isDataOrRecordType`'s `notData` (`Rules/LHS.hs:1741`), raised by
    // `rules::lhs::not_a_datatype` for the shapes whose classification does
    // not depend on how complete this port's reducer is: a variable, a
    // `Pi`, a sort, a postulate, a neutral stuck application.  Goldens:
    // `IlltypedPattern`, `MatchOnFunctions`, `RecordPattern0` and kin.  Also
    // `isDataOrRecordType`'s split on the interval (`Rules/LHS.hs:1681`),
    // `test/Fail/NoSplitInterval`, raised in `rules::lhs::is_data_or_record_type`.
    "SplitError.NotADatatype",
    "WrongNamedArgument",
    "SortOfSplitVarError",
    // `checkSortOfSplitVar`'s `splitOnPropError` (`Rules/LHS.hs:2142`),
    // raised by `rules::lhs::check_prop_split`.  Goldens: `Prop-NoMatch`,
    // `Prop-EqNoEliminator`, `Issue3124` and kin.
    "SplitInProp",
    // `guessRecordType`'s `[]` arm (`Rules/Term.hs:1185`), raised by
    // `rules::record::guess_record_type`.  Goldens: `Fail/InferRecordTypes-1`
    // to `-3`, `Fail/Issue4267a`.
    "NoKnownRecordWithSuchFields",
    "SplitError",
    // `createMissingHCompClause`'s `cannotCreate` (`Coverage/Cubical.hs`),
    // `test/Fail/CannotCreateMissingClause`.
    "SplitError.CannotCreateMissingClause",
    // `splitArg`'s `stuck Nothing errs` (`Rules/LHS.hs:1505`), raised only
    // when `rules::lhs::unify` certifies that upstream's unifier is stuck too.
    // Goldens: `WithoutK1`, `Issue2446b`, `SetDetection` and kin.
    "SplitError.UnificationStuck",
    // `splitArg`'s `NoUnify neg -> hardTypeError $ ImpossibleConstructor
    // (conName c) neg` (`Rules/LHS.hs:1511`): the unifier's `Conflict`,
    // `LitConflict` and `Cycle` steps (`Unify.hs:675`, `:754`, `:684`).
    // Goldens: `Issue2079`, `LiteralConflict` (conflict), `OccursCheck`
    // (cycle).
    "ImpossibleConstructor.UnifyConflict",
    "ImpossibleConstructor.UnifyCycle",
    // `constructs`' `constrT` (`Rules/Data.hs:1885-1886`), raised by
    // `rules::data`'s constructor target check.  Goldens:
    // `ShouldEndInApplicationOfTheDatatype`, `Issue2840`, `Issue3537`.
    "ShouldEndInApplicationOfTheDatatype",
    // `ensureNoNamedWhereInRefinedContext` (`Rules/Def.hs:1310`),
    // `agda_tc::rules::decl::ensure_no_named_where_in_refined_context`,
    // reachable once a module parameter can be refined (`rules::def`'s
    // flattened re-check).  Goldens: `Issue2897`, `Issue2897b`.
    "NamedWhereModuleInRefinedContext",
    // `applySection'`'s `noCopyList` (`Monad/Signature.hs:565`),
    // `test/Fail/Issue2446`.
    "TriedToCopyConstrainedPrim",
    // `cubicalPrimitiveArgsCheck`'s six checks (`Rules/Application.hs:1757`
    // on), `agda_tc::rules::cubical_args`.
    "CubicalPrimitiveNotFullyApplied",
    // `occursCheck`'s hard failure (`MetaVars/Occurs.hs:537`), raised from
    // `meta_vars::occurs::abort_var` only.  It used to be withheld: this port
    // raised it where agda does not (`Cubical.Structures.Function`'s
    // `functionUnivalentStr`), because the occurs walk composed a binder's
    // modality into its body, so the body of a `Partial` system was
    // irrelevant and never reduced.  With `underBinder` ported as upstream
    // has it, the raise sites agree.  Goldens: `MetaCannotDependOn`,
    // `Issue376Fail`, `Issue3655b`; caught by `catchTC` in
    // `Cubical.Displayed.Auto`'s `tryConstant`, as agda catches it.
    "MetaCannotDependOn",
    // `MetaOccursInItself` was here; upstream deleted the error in 2024 (see
    // the note at the end of this table).
    "MetaIrrelevantSolution",
    // `TypeChecking/InstanceArguments.hs`, ported in
    // `agda_tc::instance_arguments`.  Both are raised from exactly one site
    // each, at upstream's own: `InstanceNoCandidate` from `findInstance'`'s
    // `Just (errs, [])` arm (`:571`), `InstanceSearchDepthExhausted` from
    // `checkCandidates`' `checkDepth` (`:920`).  Verified against real `agda`
    // 2.9.0 on `scripts/instance-oracle.sh`'s `RejNoCand` and `RejDepth`,
    // which it tags `[InstanceNoCandidate]` and
    // `[InstanceSearchDepthExhausted]`.
    "InstanceNoCandidate",
    "InstanceSearchDepthExhausted",
    // `Rules/Decl.hs:865`, `checkPragma`'s `OverlapPragma` arm, raised from
    // that one site in `agda_tc::rules::decl::check_pragma`.  Verified
    // against `agda` 2.9.0 on `test/Fail/OverlapMultiple`, whose golden is
    // `[DuplicateOverlapPragma]`.
    "DuplicateOverlapPragma",
    // `InstanceArguments.hs:80`/`:81` — `initialInstanceCandidates`'
    // `NoOutputTypeName` and `OutputTypeVisiblePi` arms, ported verbatim at
    // `agda_tc::instance_arguments::initial_instance_candidates`.  Named in
    // `Errors/Names.hs:239` (`InvalidInstanceHeadType {} ->
    // InvalidInstanceHeadType_`).
    //
    // Three `test/Fail` goldens carry `[InvalidInstanceHeadType]` as their
    // first `error: [...]`: `Issue1003`, `Issue1322` and
    // `UnknownImplicitInstance`.  A first-blocker census over both corpora
    // reaches the raise site in **two** of them (`Issue1003`,
    // `UnknownImplicitInstance`) and in **no `test/Succeed` case at all**, so
    // this entry moves two cases from exit 86 to exit 42 with the golden's own
    // tag and mis-names nothing.  It is the only one of the five constructors
    // in the "not a verdict this build will stand behind" census with a clean
    // record; the other four are documented where they are raised.
    //
    // The condition is syntactic — the goal's output type is a sort, or a
    // visible `Pi` is left — so unlike a conversion or a constraint verdict it
    // does not depend on how complete this port's solver is.
    "InvalidInstanceHeadType",
    "FunctionTypeInSizeUniv",
    "InvalidTypeSort",
    // Projection (copattern) patterns, all five raised by `agda_tc::rules::lhs`
    // and each corresponding to **exactly one** raise site in all of
    // `~/agda/src/full/Agda/`, so the constructor is not a judgement call:
    //
    //   IllformedProjectionPatternAbstract  Rules/LHS.hs:206  Names.hs:142
    //   CannotEliminateWithPattern          Rules/LHS.hs:1104 Names.hs:77
    //   ComatchingDisabledForRecord         Rules/LHS.hs:1113 Names.hs:89
    //   WrongHidingInProjection             Rules/LHS.hs:1866 Names.hs:262
    //   CannotEliminateWithProjection       Rules/LHS.hs:1816 Names.hs:78
    //
    // Each was already a rejection with upstream's own message text going out
    // as `GenericError`, hence exit 86; only the name was missing.  Goldens in
    // `test/Fail` carrying the tag as their first `error: [...]`: 10, 3, 2 and
    // 8 `.err` files respectively, plus `Issue3491` for the first.
    //
    // `CannotEliminateWithPattern` was already in this table with **no
    // `TypeError` variant spelled that way**, so it vetted a name nothing
    // could raise; `TypeError::CannotEliminateWithPattern`
    // is the missing half.  The spelling was checked and is upstream's.
    //
    // `AmbiguousProjection` (`Names.hs:63`): its only upstream raise site is
    // `disambiguateProjection`'s *second* pass, which is ported now (both
    // passes, `agda_tc::rules::lhs::disambiguate_projection`).  Golden:
    // `Fail/Issue1976-constraints3`.
    "AmbiguousProjection",
    //
    // # What each one actually moves, measured
    //
    // A census over `test/Fail` on this tip, cross-referenced against the
    // goldens, prints exactly ten `error: [...]` lines from these five, and
    // every one matches its golden:
    //
    //   CannotEliminateWithProjection  5  CopatternsSplitErrorWithUnboundDBIndex,
    //                                     Issue2332, Issue2928, Issue950, Issue950a
    //   CannotEliminateWithPattern     4  Issue3130ParenthesizedProjectionPattern,
    //                                     Issue7722, RepeatedVariableInPattern,
    //                                     TooManyArgumentsInLHS
    //   WrongHidingInProjection        1  Issue1413WrongHiding
    //   ComatchingDisabledForRecord    0
    //   IllformedProjectionPatternAbstract 0
    //
    // The last two are vetted but **unreached**: their four goldens are all
    // blocked earlier (`--sized-types` for `Issue1015a` and
    // `Issue1015OnlyRecord`, record patterns for
    // `Issue4560NoCopatternMatchingWithoutEta` and `Issue3491`).  They are
    // kept because each is tied to both halves of the bar — a golden that
    // names it and an `Errors/Names.hs` entry — and their raise sites are
    // upstream's own; but nothing in either corpus exercises them, so treat
    // them as unverified end to end.
    "IllformedProjectionPatternAbstract",
    "CannotEliminateWithPattern",
    "CannotEliminateWithProjection",
    "ComatchingDisabledForRecord",
    "WrongHidingInProjection",
    "ShouldBeEmpty",
    "AbstractConstructorNotInScope",
    // `compareElims`'s `Nothing` arm (`Conversion.hs:1204`), raised by
    // `conversion::elims` at that arm.  No golden names it (`Fail/Issue8126`
    // is the case that no longer raises it); checked against the 2.9.0
    // binary on a cubical `ΣPathP (q , p)` with swapped components.
    "MismatchedProjectionsError",
    // `Rules/LHS.hs:1692`, `isDataOrRecordType`'s `AbstractDefn{}` arm, the
    // only raise site upstream (`Errors/Names.hs:222`).  Raised by
    // `agda_tc::rules::lhs::is_data_or_record_type` at exactly that arm: the
    // split type is hidden by `agda_tc::opacity::get_const_info`.
    // `test/Fail/Issue2253`'s golden is `[SplitOnAbstract]`.
    "SplitOnAbstract",
    "NotAnExpression",
    // `DoesNotConstructAnElementOf`, `NotAProperTerm` and
    // `SetOmegaNotValidType` were here; they are pre-2.9.0 names (see the note
    // at the end of this table).
    // `Irrelevance.hs`'s `usableMod`.  A real `TypeError` upstream, and the tag
    // `Fail/Issue5920a`/`b` and the rest of the modality goldens carry.
    "UnusableAtModality",
    // `covFillTele` and `hcomp` in `Coverage/Cubical.hs`'s generated
    // `transpX-D` clauses (`coverage::trx_clauses`).  Goldens:
    // `Fail/Issue6060`, `Issue7535` (`CannotGenerateTransportClause`),
    // `Fail/Issue5730-without-k`, `Issue6001` (`CannotGenerateHCompClause`).
    "CannotGenerateTransportClause",
    "CannotGenerateHCompClause",
    // `mutualChecks`.  Both are `errorWarnings` members upstream, so `agda`
    // exits 42 on them and the goldens carry these exact tags.
    "NotStrictlyPositive",
    "RecursiveRecordNeedsInductivity",
    "UnguardedEtaRecord",
    // `compileClauses`' call to `Coverage.hs`, ported in
    // `agda_tc::coverage` and wired in
    // `agda_tc::compiled_clause::compile_clauses`.  Also an `errorWarnings`
    // member, so `agda` exits 42 on it; 14 `test/Fail` goldens carry
    // `[CoverageIssue]` (17 occurrences).  Raised only for
    // `Coverage::Incomplete`; `Coverage::CannotDecide` stays exit 86.
    "CoverageIssue",
    // `Rules/Term.hs`'s modality guards, ported in `rules/modality.rs`:
    // `checkVariableModality`, `checkDefinitionModality` and
    // `lambdaModalityCheck`.  Each was a `GenericError` carrying upstream's
    // message text and is now upstream's own constructor.  The goldens for
    // these are `[VariableIsIrrelevant]` (19 in `test/Fail`),
    // `[VariableIsErased]` (24) and `[DefinitionIsErased]` (30).
    "VariableIsIrrelevant",
    "VariableIsErased",
    "VariableIsOfUnusableCohesion",
    "VariableIsOfUnusablePolarity",
    "DefinitionIsIrrelevant",
    "DefinitionIsErased",
    "ProjectionIsIrrelevant",
    "WrongIrrelevanceInLambda",
    "WrongQuantityInLambda",
    "WrongCohesionInLambda",
    "WrongPolarityInLambda",
    // Guarded Cubical's lock checks: `lambdaAnnotationCheck`
    // (`Rules/Term.hs:747`), `checkLockedVars` (`TypeChecking/Lock.hs`) and
    // `checkDomain`'s missing `primLockUniv` (`Rules/Term.hs:341`), ported in
    // `agda_tc::rules::modality`, `agda_tc::lock` and `agda_tc::rules::term`.
    // Goldens: `test/Fail/WrongAnnotationInLambda`, `Issue6523`/`Issue6913`
    // (`DoesNotMentionTicks`), `TickJoin` and the `TickVariable*` family
    // (`ReferencesFutureVariables`), `Issue5033` (`NoBindingForPrimitive`).
    "WrongAnnotationInLambda",
    "DoesNotMentionTicks",
    "ReferencesFutureVariables",
    "NoBindingForPrimitive",
    // `Rules/Data.hs`'s `bindParameters`, `checkDataSort`,
    // `checkDataTargetSort` and `fitSort`.  `ConstructorDoesNotFitInData` is
    // an `errorWarnings` member (`Interaction/Options/Warnings.hs:174`), the
    // rest are ordinary `TypeError`s.
    "UnexpectedParameter",
    "NoParameterOfName",
    "UnexpectedModalityAnnotationInParameter",
    "ExpectedBindingForParameter",
    "UnexpectedTypeSignatureForParameter",
    "SortDoesNotAdmitDataDefinitions",
    "SortCannotDependOnItsIndex",
    "ConstructorDoesNotFitInData",
    // `Conversion.hs:1442` (`leqSort`'s `postponeIfBlocked`) and `:1556`
    // (`leqLevel`'s `notok`), ported at `agda_tc::conversion::not_leq_sort`.
    //
    // Refused until 2026-10-20, when the census put 26 `test/Succeed` and 17
    // `test/Fail` cases on the raise and not one `Fail` golden among them
    // named it.  Every one of those 43 was the same port defect:
    // `rules::data::WITHOUT_K` was a `const true`, so `checkIndexSorts` ran on
    // with-K files.  With the option read, a census over both corpora reaches
    // an *unrenamed* `NotLeqSort` (i.e. not caught by `fitSort` into
    // `ConstructorDoesNotFitInData`) in exactly one case, `Fail/Issue3420-
    // Identity`, whose golden is `[NotLeqSort]`, and in no `test/Succeed`
    // case.  `scripts/index-sorts-oracle.sh`'s `RejLargeIndexWithoutK` and
    // `RejLargeIndexCubicalCompatible` check the tag against `agda`'s.
    "NotLeqSort",
    // `Rules/Decl.hs`: `A.Field{} -> typeError FieldOutsideRecord`.
    "FieldOutsideRecord",
    // `Rules/Decl.hs`'s `checkModuleArity`, reached from
    // `checkSectionApplication`.  Three `test/Fail` goldens name it:
    // `ModuleArityMismatch`, `ModuleArityMismatchEmptyTel` and
    // `InstanceArgumentsModNotParameterised`.
    "ModuleArityMismatch",
    // `Rules/Def.hs`'s `checkClause` and `checkRHS`.  Both were
    // `GenericError`s, so both exited 86 while rejecting for the golden's own
    // reason; `rules/def.rs`'s module documentation asked for exactly this.
    "AbsentRHSRequiresAbsurdPattern",
    "UnexpectedWithPatterns",
    // `TypeChecking/With.hs`'s `stripWithClausePatterns` and
    // `Rules/Term.hs`'s `inferExprForWith`.  `test/Fail` goldens: five name
    // `WithClausePatternMismatch`, three `TooFewPatternsInWithClause`, one
    // `TooManyPatternsInWithClause` and five `WithOnFreeVariable`.
    "WithClausePatternMismatch",
    "TooFewPatternsInWithClause",
    "TooManyPatternsInWithClause",
    "WithOnFreeVariable",
    // `Rules/LHS.hs:1410`'s split on a dotted constructor pattern.  One
    // `test/Fail` golden: `ForcedConstructorNotInstantiated`.
    "ForcedConstructorNotInstantiated",
    // `Rules/Def.hs`'s `rewriteEqnRHS`.  Two `test/Fail` goldens name it.
    "CannotRewriteByNonEquation",
    // `Rules/LHS.hs`'s `recheckStrippedWithPattern`, via
    // `agda_tc::check_internal`.  Two `test/Fail` goldens name it:
    // `Issue2892` and `Issue2998-illtyped`.  It is raised only for a genuine
    // type error from the re-check; a port gap comes back as
    // `NotImplemented` and still exits 86, because relabelling a gap as a
    // statement about the user's program is exactly what this table exists to
    // prevent.
    "IllTypedPatternAfterWithAbstraction",
    // `mutualChecks`'s `checkTermination_`, via
    // `agda_tc::termination::term_check`.  Also an `errorWarnings` member, and
    // the first tag of 104 of the 1850 `test/Fail` goldens.
    "TerminationIssue",
    // `Rules/LHS.hs`'s `updateProblemEqs` (`checkArgs`, `Rules/LHS.hs:245`)
    // and `disambiguateConstructor`'s `wrongDatatype` (`Rules/LHS.hs:1968`).
    // Both were `GenericError`s spelling out upstream's wording by hand.
    // `test/Fail` goldens: three name `WrongNumberOfConstructorArguments`
    // (`WrongNumberOfConstructorArguments`, `Issue1202`, `Issue2935`) and one
    // names `ConstructorPatternInWrongDatatype` (`ShouldBeApplicationOf`).
    //
    // `ConstructorPatternInWrongDatatype` is only raised when *every*
    // alternative was found in the signature and rejected for upstream's own
    // reason; see the raise site, which keeps the `GenericError` when a
    // candidate was discarded because this port had no definition for it.
    "WrongNumberOfConstructorArguments",
    "ConstructorPatternInWrongDatatype",
    // `Rules/LHS.hs:1906-1907`, `disambiguateConstructor`'s two failures.
    "CantResolveOverloadedConstructorsTargetingSameDatatype",
    "AmbiguousConstructor",
    // `Rules/Application.hs`'s `badCon`.
    "ConstructorDoesNotTargetGivenType",
    // `Rules/Application.hs:1588-1600`, `refuseProj*`: the three ways
    // `inferOrCheckProjApp` gives up on an overloaded projection.  Goldens:
    // `Fail/Issue1944-UnappliedOverloadedProjectionNotRecord`,
    // `Fail/Issue1944-instance`; `scripts/proj-disamb-oracle.sh`'s
    // `RejProjNotRecord` checks the tag against `agda`'s.
    "AmbiguousOverloadedProjection",
    // `Rules/Term.hs:1839`, `checkKnownArgument arg []`.  Golden:
    // `Fail/Issue1944-checkParams`.
    "InvalidProjectionParameter",
    // `Rules/LHS.hs:1310`/`:1363`, `splitLit` and `splitCon`'s
    // `unless (usableRelevance info)`.  Ten `test/Fail` goldens name it; nine
    // are behind the `--experimental-irrelevance` option gate, so
    // `IrrelevantRecordMatching` is the one this unblocks today.
    "SplitOnIrrelevant",
    // `checkMatchingAllowed` (`Rules/LHS.hs:1631-1632`), raised by
    // `rules::lhs::check_matching_allowed` at upstream's call site.  Goldens:
    // `DataRecordCoinductive`, `MatchingOnCoinductiveRecord` and
    // `Issue4560NoPatternMatchingWithoutEta`, all three measured to reach the
    // raise site and nothing else of the census to.
    "SplitOnCoinductive",
    "SplitOnNonEtaRecord",
    // `checkPath`'s `Just{} -> typeError PatternInPathLambda`
    // (`Rules/Term.hs:470`).  Goldens: `Issue5856`, `Issue5856b`, the only
    // census rows reaching it.
    "PatternInPathLambda",
    // `orderFieldsFail` on a record pattern (`Records.hs:118`), raised by
    // `rules::lhs::insert_missing_fields_pat`.  Golden: `RecordPattern2`.
    "TooManyFields",
    // `Rules/Term.hs:1106`, raised by `rules::record::expand_module_assigns`.
    // Golden: `RecordFromModuleAmb`.
    "AmbiguousField",
    // `splitArg`'s `softTypeError $ SplitOnNonVariable v a`
    // (`Rules/LHS.hs:1057`), only where `isEtaVar` is certainly `Nothing`.
    // Golden: `Issue3014`.
    "SplitOnNonVariable",
    // `checkSharpApplication` (`Rules/Application.hs:1661`), raised by
    // `rules::coinduction::check_sharp_application`.  Golden:
    // `WrongSharpArity`.
    "WrongSharpArity",
    // `isDataOrRecordType`'s `DataOrRecSig{}` arm (`Rules/LHS.hs:1698`).
    // Golden: `SplitOnUnchecked`.
    "SplitOnUnchecked",
    // `A.WithApp _ e es -> typeError $ NotImplemented "type checking of with
    // application"` (`Rules/Term.hs:1528`).  Golden:
    // `WithApplicationNotImplemented`, the only `[NotImplemented]` golden.
    "NotImplemented",
    // The cubical `Partial` left-hand side (`rules/lhs/partial.rs` and
    // `rules/def/system.rs`).  One `test/Fail` golden names each, and the
    // first three are **measured** to reach exit 42 with the golden's tag:
    // `Issue4768` (SplitOnPartial), `FaceConstraintUnsatisfiable` and
    // `FaceConstraintDisjunction`, all three of which were exit 86
    // `GenericError` before the constructors existed.
    //
    // `ExpectedIntervalLiteral` and `PatternInSystem` are vetted alongside
    // them and are **not** reachable today: their goldens stop earlier, on a
    // path-typed target and on `NotInScope` for a higher-inductive
    // constructor respectively.  They are here because their raise sites are
    // upstream's own, so the tag they would print is upstream's own too.
    "SplitOnPartial",
    "FaceConstraintUnsatisfiable",
    "FaceConstraintDisjunction",
    "ExpectedIntervalLiteral",
    "PatternInSystem",
    // `Irrelevance.hs:95`'s `checkIrrelevanceAllowed`, ported in
    // `rules/modality.rs` and called at five of upstream's six sites (the
    // sixth is the `LetPatBind` arm, which is `NotImplemented` here).  Ten
    // `test/Fail` goldens name it, `NoIrrelevance1` .. `NoIrrelevance10`, and
    // they are the *whole* corpus for `--no-irrelevance`: no `Succeed` case
    // passes the flag, so the raise site can only reject.
    "NeedOptionIrrelevance",
    // `Rules/Term.hs:161` and `Rules/Application.hs:1637`, the two
    // `unlessM hasUniversePolymorphism` guards, ported in
    // `agda_tc::rules::term::is_type` and
    // `agda_tc::rules::application::univ_sort`.  Exactly one `test/Fail`
    // golden names it, `NeedOptionUniversePolymorphism.err`, and it is the
    // *whole* corpus for the raise site: the only other `test/Fail` case
    // carrying `--no-universe-polymorphism` is `Issue202`, whose golden is
    // `[CoInfectiveImport]` and which never reaches the type checker.  No
    // `test/Succeed` case can reach it either -- with the flag the guard
    // always fires, and `agda` accepts those files, so a `Succeed` case
    // reaching this raise site would be `agda` disagreeing with itself.
    "NeedOptionUniversePolymorphism",
    // `checkLHS_`'s `--no-pattern-matching` guard (`Rules/LHS.hs:1017`),
    // `agda_tc::rules::lhs::check_lhs`.  Golden: `NoPatternMatching`.
    "NeedOptionPatternMatching",
    // `Rules/Application.hs:1616`'s `univChecks`, called at all three of
    // upstream's sites and ported in `agda_tc::rules::term::univ_checks`.
    // Exactly one `test/Fail` golden names each -- `NeedOptionProp.err` and
    // `NeedOptionTwoLevel.err` -- and those two files are the whole corpus for
    // the raise site, because the only way to name `Prop` or `SSet` without
    // the option that enables it is to write `open import Agda.Primitive`
    // yourself; `importPrimitives` leaves both out of the implicit using-list
    // otherwise, so every other spelling stops at `NotInScope`.  No
    // `test/Succeed` case can reach either: with the option off the guard
    // always fires, so a `Succeed` file reaching it would be `agda`
    // disagreeing with itself.
    "NeedOptionProp",
    "NeedOptionTwoLevel",
    // `Rules/Term.hs:1596`, `checkExpr'`'s `A.Dot{}` arm.  The scope checker's
    // two `InvalidDottedExpression` sites already reach the tag through
    // `ScopeError`; this is the type checker's, and `Issue8119` is its golden.
    "InvalidDottedExpression",
    // `Rules/Record.hs:203`: an `ETA_EQUALITY` pragma on a record that also
    // says `no-eta-equality`.  Golden: `EtaPragmaVsNoEtaEquality`.
    "EtaPragmaVsNoEtaEquality",
    // `Rules/Application.hs:678`/`681`, `checkArgumentsE`'s `shouldBePi`.
    // Seven `test/Fail` goldens name it; `Issue799` is the one that reaches
    // the raise site.  Before this the site raised `ShouldBePi` — a vetted
    // name, printed confidently, and wrong for all four cases that reached it.
    "CannotApply",
    // ---------------------------------------------------------------------
    // Ten names removed: they are not names Agda 2.9.0 can print
    // ---------------------------------------------------------------------
    //
    // This table was checked, entry by entry, against upstream's two name
    // enumerations — `Interaction/Options/Errors.hs`'s `ErrorName` (299
    // constructors) and `Interaction/Options/Warnings.hs`'s `WarningName` —
    // and against every `error: [...]` and `warning: -W[no]...` in all 1850
    // `test/Fail` goldens.  Ten entries matched **none** of the three:
    //
    // | removed | what 2.9.0 prints instead | evidence |
    // |---|---|---|
    // | `UnequalSorts` | `[UnequalTypes]` | `Fail/UnequalSorts.err` line 1 |
    // | `UnequalHiding` | `[UnequalTypes]` | `Fail/UnequalHiding.err` line 1.  The constructor still exists, but as a `ConversionErrorHint` (`Conversion/Errors.hs:115`), and `Errors/Names.hs:39` maps the whole `ConversionError_` wrapper to `UnequalTypes_`/`UnequalTerms_` |
    // | `UnequalRelevance` | `[UnequalTypes]` | `Fail/UnequalRelevance.err` line 1 |
    // | `UnequalLevel`, `UnequalQuantity`, `UnequalCohesion` | — | the spelling occurs nowhere in `src/full/Agda` and in no golden |
    // | `MetaOccursInItself` | `[UnsolvedMetaVariables]` | `Fail/MetaOccursInItself.err:5`.  `MetaVars/Occurs.hs:243-244` is the deletion: "Andreas, 2024-09-28: removed error MetaOccursInItself from code base" |
    // | `SetOmegaNotValidType`, `NotAProperTerm`, `DoesNotConstructAnElementOf` | — | pre-2.9.0 names, absent from `src/full/Agda` and from every golden.  The nearest live names are `InvalidTypeSort`/`SortDoesNotAdmitDataDefinitions` and `ConstructorDoesNotTargetGivenType`, which are *different* errors and not aliases to substitute |
    //
    // Printing any of the ten was a guaranteed mismatch — the same mistake
    // `GenericError` is excluded for, one step earlier: a name no golden
    // contains cannot be the golden's tag.  Nine were inert, in that `agda-tc`
    // has no `TypeError` constructor of that name, so the entry could never be
    // selected.  `UnequalSorts` is the exception: `TypeError::UnequalSorts`
    // exists, but grep finds **no raise site for it anywhere in the crate**,
    // so it could not fire either.
    //
    // Measured delta, over `~/agda/test/Fail` (1849) and `~/agda/test/Succeed`
    // (1994) with `scripts/census.sh`: **zero**.  None of the ten was printed
    // for any case in either corpus before the removal, which is what "could
    // never be selected" predicts.  So this is not a score change; it closes a
    // latent wrong-name.  It is written down rather than done silently because
    // the four hiding errors above show that an entry ahead of its raise site
    // is sometimes deliberate.  These ten are not that: no raise site is
    // coming, because there is no upstream error of that name to port.
];

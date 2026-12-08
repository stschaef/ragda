//! `Agda.TypeChecking.Monad.Options`: the pragma options, as the type checker
//! sees them.
//!
//! Upstream the record itself is `Agda.Interaction.Options.Base.PragmaOptions`
//! and `Agda.TypeChecking.Monad.Options` is only the *reader* — `pragmaOptions
//! = useTC stPragmaOptions` plus the derived predicates `typeInType`,
//! `isPropEnabled`, `isTwoLevelEnabled`, and (from `Monad/Base.hs`)
//! `sizedTypesOption`, `guardednessOption`, `withoutKOption`. This module is
//! both, for the reason in the deviation note below.
//!
//! # Deviation from the Haskell original: where the record lives
//!
//! In Haskell, `Agda.Interaction.Options` sits *below* `Agda.TypeChecking.
//! Monad` — `Monad/Base.hs` imports it, and `stPragmaOptions` is a field of
//! `TCState`. In this port the option machinery went into `agda-driver`,
//! which **depends on `agda-tc`**, so the Haskell dependency is inverted and
//! `agda-tc` cannot name `agda_driver::interaction::options::PragmaOptions`.
//!
//! Rather than move 2400 lines of option table down a crate — which would
//! touch `types.rs`, `base/accessors.rs` and `base/flags.rs`, none of them
//! this change's files — this module carries **the fields the type checker
//! reads, and only those**, with upstream's field names. The two are kept in
//! step by construction rather than by hope:
//!
//! * every field here is named after the `optXxx` accessor it is filled from,
//!   so `agda-cli`'s `tc_pragma_options` is a line-for-line transcription;
//! * `agda-cli`'s `every_field_comes_from_the_driver_accessor` test pins each
//!   one against the `agda_driver` accessor of the same name, in both
//!   polarities, so a field that stops being wired is a test failure rather
//!   than a silent default.
//!
//! What is *not* here is every option that only the driver, the scope checker
//! or a backend reads (`--safe`, the warning mode, `--show-implicit`, the
//! backends' flags). Adding one is adding a field and a line to that
//! transcription.
//!
//! # Why a plain struct and not `WithDefault`
//!
//! Upstream's fields are `WithDefault' a (b :: Bool)` so that
//! `checkPragmaOptions` can tell "the user asked for the default" from "the
//! user said nothing" — which matters for `impliedPragmaOptions` and for the
//! interface-invalidation check. Both of those run in the driver, before
//! this record is built, and every accessor the type checker uses is
//! `collapseDefault . _optX`. So the collapsed value is exactly what reaches
//! `TCState` upstream too, and carrying the three-valued form here would be
//! carrying it to call `collapse()` on it.

use agda_syntax::common::Cubical;

use crate::termination::{CutOff, DEFAULT_CUT_OFF};

/// `PragmaOptions`, restricted to what `agda-tc` reads. See the module docs.
///
/// The defaults are `Agda.Interaction.Options.Default.defaultPragmaOptions`,
/// i.e. the `WithDefault` kind of each field in `Options/Types.hs`. Note
/// `universe_check`, which is `WithDefault 'True`: `--type-in-type` switches
/// it *off*, and [`PragmaOptions::type_in_type`] is upstream's own
/// `typeInType = not . optUniverseCheck`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PragmaOptions {
    /* -- universes ------------------------------------------------------ */
    /// `_optProp`: `--prop`. Adds `Prop` to the implicit
    /// `open import Agda.Primitive` and makes `Prop` a legal sort.
    pub prop: bool,
    /// `_optTwoLevel`: `--two-level`. Adds `SSet`. Implied by `--cubical`,
    /// which is why [`PragmaOptions::two_level_enabled`] exists.
    pub two_level: bool,
    /// `_optUniverseCheck`: **on** by default; `--type-in-type` turns it off.
    pub universe_check: bool,
    /// `_optOmegaInOmega`: `--omega-in-omega`.
    pub omega_in_omega: bool,
    /// `_optCumulativity`: `--cumulativity`.
    pub cumulativity: bool,
    /// `_optLevelUniverse`: `--level-universe`.
    pub level_universe: bool,
    /// `_optUniversePolymorphism`: **on** by default;
    /// `--no-universe-polymorphism` turns it off.
    ///
    /// Read through [`PragmaOptions::has_universe_polymorphism`], which is
    /// upstream's `hasUniversePolymorphism` (`Monad/Options.hs:427`). That
    /// accessor has exactly **four** readers in `~/agda/src/full/Agda/`, and
    /// three of them decide a verdict:
    ///
    /// * `Rules/Term.hs:161` — `isType_`'s `Set ℓ` arm (`A.App` of a small
    ///   universe name to a visible argument): `unlessM
    ///   hasUniversePolymorphism $ typeError NeedOptionUniversePolymorphism`,
    ///   *before* `checkLevel`. Ported in `rules::term::is_type`'s `A.App`
    ///   arm.
    /// * `Rules/Application.hs:1637` — `inferLeveledSort`'s `arg : args`
    ///   branch, the same one-liner in inference position. Ported in
    ///   `rules::application::univ_sort`'s `USmall` / one-visible-argument
    ///   branch.
    /// * `MetaVars.hs:199` — `newSortMeta` is `ifM hasUniversePolymorphism
    ///   (newSortMetaCtx =<< getContextArgs)` and otherwise builds the meta
    ///   with `idP 0` and returns `MetaS x []`, i.e. a sort meta in the
    ///   **empty** context, which the occurs check then forbids from
    ///   mentioning any context variable. Ported in
    ///   `meta_vars::new_sort_meta`.
    ///
    /// The fourth, `Errors.hs:614`, only picks the wording of
    /// `MetaCannotDependOn`, and this build renders no message text for it.
    ///
    /// Every one of the three is a *rejection*: with the option on (the
    /// default) each is the identity, so honouring the flag cannot make this
    /// build accept anything it used to refuse. That is the opposite of the
    /// usual direction for an option gate and is why the flag's own oracle
    /// keys its `Rej` half on the error tag rather than on a refusal.
    pub universe_polymorphism: bool,

    /// `_optPatternMatching`: **on** by default; `--no-pattern-matching` makes
    /// `checkLHS_` reject a left-hand side that is not all variables
    /// (`Rules/LHS.hs:1017`, `NeedOptionPatternMatching`), its one reader.
    /// Off, it only rejects, so honouring it accepts nothing new.
    pub pattern_matching: bool,

    /// `_optCopatterns`: **on** by default; `--no-copatterns` turns it off.
    /// The scope checker reads its own copy (`ScopeOptions::copatterns`, the
    /// `NeedOptionCopatterns` error); this one is read by `makeCase`'s result
    /// split (`Interaction/MakeCase.hs:409`, `failNoCop`), in
    /// `interaction::make_case::split_on_result`.  Off, it only refuses.
    pub copatterns: bool,

    /// `_optForcing`: **on** by default; `--no-forcing` makes
    /// `computeForcingAnnotations` return no annotations (`Forcing.hs:102`),
    /// its one reader, exactly as for a path constructor.
    pub forcing: bool,

    /* -- modalities ----------------------------------------------------- */
    /// `_optIrrelevance`: **on** by default; `--no-irrelevance` turns it off.
    ///
    /// Read by `rules::modality::check_irrelevance_allowed`, the port of
    /// `Irrelevance.hs:95`'s `checkIrrelevanceAllowed`, which is the *only*
    /// consumer upstream too (`isIrrelevanceEnabled`, `Monad/Options.hs:412`,
    /// has two call sites and both are in that one function pair).
    pub irrelevance: bool,

    /* -- consistency ---------------------------------------------------- */
    /// `_optAllowUnsolved`: `--allow-unsolved-metas`.
    ///
    /// Read nowhere in this crate: it is a *warning-set* flag, and
    /// `checkPragmaOptions` implements it by removing `unsolvedWarnings` from
    /// the active set (`Options/Base.hs:816`). It is carried here so that
    /// one record answers the whole question, and `agda-cli`'s post-pass
    /// audit is its only consumer.
    pub allow_unsolved: bool,
    /// `_optAllowIncompleteMatch`: `--allow-incomplete-matches`.
    ///
    /// A *warning-set* flag as well: `checkPragmaOptions`'
    /// `conformWarningsToOption incompleteMatchWarnings (not .
    /// optAllowIncompleteMatch)` (`Options/Base.hs:819`) takes
    /// `CoverageIssue_` out of the active set, so `coverageCheck`'s
    /// `warning $ CoverageIssue f pss` (`Coverage.hs:212`) records nothing.
    /// The function is still listed in `stLocalPartialDefs` (`:210`).  Read
    /// by `compiled_clause::coverage_verdict`.
    pub allow_incomplete_matches: bool,
    /// `_optPositivityCheck`: **on** by default.
    pub positivity_check: bool,
    /// `_optTerminationCheck`: **on** by default.
    pub termination_check: bool,

    /* -- termination ---------------------------------------------------- */
    /// `_optSizedTypes`: `--sized-types`.
    pub sized_types: bool,
    /// `_optIrrelevantProjections`: `--irrelevant-projections`.
    pub irrelevant_projections: bool,
    /// `_optGuardedness`: `--guardedness`.
    pub guardedness: bool,
    /// `_optGuardedness == Value False`: `--no-guardedness` given, rather
    /// than the default.  Read by `TerminationIssue`'s printer only, which
    /// gives no `--guardedness` hint then (issue #7796).
    pub guardedness_off: bool,
    /// `_optTerminationDepth`: `--termination-depth=N` is `CutOff (N - 1)`.
    pub termination_depth: CutOff,

    /* -- equality ------------------------------------------------------- */
    /// `_optWithoutK`: `--without-K`. Implied by `--cubical`.
    pub without_k: bool,
    /// `_optSafe`: `--safe`.  Read by `primitive::erase` only, for
    /// `primEraseEquality`'s `getSafeMode <$> commandLineOptions`
    /// (`Primitive.hs:549`), which picks the fatal
    /// `SafeFlagWithoutKFlagPrimEraseEquality` over the benign
    /// `WithoutKFlagPrimEraseEquality`.  Every other `--safe` restriction is
    /// raised before type checking, by the driver and the scope checker.
    pub safe: bool,
    /// `_optAllowExec`: `--allow-exec`.  Read by the reflection `execTC`
    /// primitive's `requireAllowExec` (`Unquote.hs:1187`).
    pub allow_exec: bool,
    /// `_optCubicalCompatible`: `--cubical-compatible`. Implies
    /// `--without-K`.
    pub cubical_compatible: bool,
    /// `_optCubical`: `--cubical` / `--erased-cubical`.
    pub cubical: Option<Cubical>,
    /// `_optGuarded`: `--guarded` (Clocked Type Theory), *not*
    /// `--guardedness`. Two different options, one letter apart; upstream
    /// spells them `optGuarded` and `optGuardedness` as well.
    pub guarded: bool,
    /// `_optFirstOrder`: `--lossy-unification`.
    pub first_order: bool,
    /// `_optDoubleCheck`: `--double-check`.
    pub double_check: bool,
    /// `_optRewriting`: `--rewriting`.
    pub rewriting: bool,
    /// `_optOccurrence`: **on** by default; `--no-occurrence-analysis` turns
    /// it off.  Read by `positivity::check::plan_definition`: with it off a
    /// function's clauses are not analysed and every argument it matches on
    /// is `Mixed`.
    pub occurrence_analysis: bool,
    /// `_optInferAbsurdClauses`: **on** by default; `--no-infer-absurd-clauses`
    /// turns it off.  Read by `coverage::coverage_check`, which drops a
    /// missing case whose telescope `checkEmptyTel` shows empty
    /// (`Coverage.hs:171`) only when this is set.
    pub infer_absurd_clauses: bool,
    /// `_optAutoInline`: `--auto-inline` (off by default).  Read by
    /// `rules::def::auto_inline` (`TypeChecking/Inlining.hs`), which marks a
    /// function `INLINE` when its case tree passes `shouldInline`.
    pub auto_inline: bool,
    /// `_optEta`: **on** by default; `--no-eta-equality` turns it off.  Read
    /// only by `etaEnabled` in `Rules/Record.hs:199` (`rules::record::
    /// record_eta`): the default eta of an inductive record with no
    /// directive.
    pub eta: bool,
    /// `_optProjectionLike`: **on** by default; `--no-projection-like` turns
    /// it off.  Read by [`crate::projection_like::make_projection`].
    pub projection_like: bool,
    /// `_optBacktrackingInstances`: `--backtracking-instance-search` (off by
    /// default).  Read by `instance_arguments::can_drop_recursive_instance`
    /// (`Monad/Constraints.hs:293`).
    pub backtracking_instances: bool,
    /// `_optQualifiedInstances`: **on** by default; `--no-qualified-instances`
    /// turns it off.  Read by `instance_arguments::candidate`'s
    /// `filterQualified` (`InstanceArguments.hs:365`).
    pub qualified_instances: bool,
    /// `_optExperimentalLazyInstances` (off by default).  Read by
    /// `instance_arguments::should_block_overlap`
    /// (`InstanceArguments.hs:206`).
    pub experimental_lazy_instances: bool,
    /// `_optImportSorts` (the raw field, **on** by default; `--no-import-sorts`
    /// turns it off) and `_optLoadPrimitives` (`--no-load-primitives`).  The
    /// type checker does not read either: they decide what the *scope*
    /// checker's `importPrimitives` brings into scope.  They are carried here
    /// because this record is what `agda_cli::iface::fingerprint` hashes, and
    /// an interface written under one setting must not be believed under the
    /// other (a library `flags: --no-import-sorts` added after a module was
    /// checked would otherwise be answered from the stale interface: a wrong
    /// accept, `scripts/lib-flags-oracle.sh` row `RejStaleIfaceLibNoImportSorts`).
    pub import_sorts: bool,
    /// See [`PragmaOptions::import_sorts`].
    pub load_primitives: bool,
    /// `_optConfluenceCheck`: `--local-confluence-check` /
    /// `--confluence-check`.  Read by `crate::rewriting` and
    /// `crate::confluence` (`Rewriting.hs:155,417,451`, `Rules/Def.hs:474`).
    pub confluence_check: Option<ConfluenceCheck>,
    /// `_optInstanceSearchDepth`: `--instance-search-depth=N`, default 500.
    /// Read by `instance_arguments`' `check_depth` (`maxInstanceSearchDepth`,
    /// `Monad/Options.hs:474`).
    pub instance_search_depth: u32,
    /// `_optInversionMaxDepth`: `--inversion-max-depth=N`, default 50.  Read
    /// by `injectivity::use_injectivity` (`maxInversionDepth`,
    /// `Monad/Options.hs:477`).
    pub inversion_max_depth: u32,
    /// `_optSyntacticEquality`: `--syntactic-equality[=N]`, and
    /// `--no-syntactic-equality` is fuel 0; `None` is unlimited fuel.  The
    /// initial `eSyntacticEqualityFuel` of a module's check
    /// (`Interaction/Imports.hs:1402-1403`).
    pub syntactic_equality: Option<u32>,
    /// `optInjectiveTypeConstructors`: `--injective-type-constructors` (off by
    /// default).  Read only by `injectiveTypeConStrategy`
    /// (`Rules/LHS/Unify.hs:481`).
    pub injective_type_constructors: bool,
    /// `optRequireUniqueMetaSolutions` (the accessor: the field `&& not
    /// optFirstOrder`, `Options/Base.hs:406`).  **On** by default.  Read only
    /// by `compareAs`'s `shortcut` (`Conversion.hs:204`), where with it off a
    /// `funFirstOrder` function (`INJECTIVE_FOR_INFERENCE`) is approximated.
    pub require_unique_meta_solutions: bool,
    /// `__CRASH_WHEN__ "tc.proj.like.crash" 1000` (`ProjectionLike.hs:297`)
    /// fires: `_optVerbose` gives that key exactly that level
    /// (`whenExactVerbosity`, `Monad/Debug.hs:423`).  agda then fails with an
    /// internal error where a function is made projection-like; this build
    /// refuses there.
    pub crash_proj_like: bool,
    /// `__CRASH_WHEN__ "tc.cover.iapply.confluence.crash" 666`
    /// (`IApplyConfluence.hs:52`), likewise.
    pub crash_iapply_confluence: bool,
    /// `optUseUnicode` is `UnicodeOk` (**on** by default; `--no-unicode`
    /// turns it off).  Besides printing, read by `ReflectedToAbstract`'s
    /// `withVar` (`Syntax/Translation/ReflectedToAbstract.hs:67`), which
    /// renames a clashing unquoted binder `x` to `x₁` or, under ASCII, `x1`.
    pub use_unicode: bool,
}

/// `ConfluenceCheck` (`Interaction/Options/Types.hs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ConfluenceCheck {
    LocalConfluenceCheck,
    GlobalConfluenceCheck,
}

impl Default for PragmaOptions {
    /// `defaultPragmaOptions`, collapsed.
    fn default() -> PragmaOptions {
        PragmaOptions {
            prop: false,
            two_level: false,
            universe_check: true,
            omega_in_omega: false,
            cumulativity: false,
            level_universe: false,
            universe_polymorphism: true,
            pattern_matching: true,
            forcing: true,
            irrelevance: true,
            allow_unsolved: false,
            allow_incomplete_matches: false,
            positivity_check: true,
            termination_check: true,
            sized_types: false,
            irrelevant_projections: false,
            guardedness: false,
            guardedness_off: false,
            termination_depth: DEFAULT_CUT_OFF,
            without_k: false,
            safe: false,
            allow_exec: false,
            cubical_compatible: false,
            cubical: None,
            guarded: false,
            first_order: false,
            double_check: false,
            rewriting: false,
            occurrence_analysis: true,
            infer_absurd_clauses: true,
            auto_inline: false,
            eta: true,
            projection_like: true,
            copatterns: true,
            backtracking_instances: false,
            qualified_instances: true,
            experimental_lazy_instances: false,
            import_sorts: true,
            load_primitives: true,
            confluence_check: None,
            instance_search_depth: 500,
            inversion_max_depth: 50,
            syntactic_equality: None,
            injective_type_constructors: false,
            require_unique_meta_solutions: true,
            crash_proj_like: false,
            crash_iapply_confluence: false,
            use_unicode: true,
        }
    }
}

impl PragmaOptions {
    /// `typeInType = not . optUniverseCheck <$> pragmaOptions`
    /// (`Monad/Options.hs:468`).
    #[must_use]
    pub fn type_in_type(self) -> bool {
        !self.universe_check
    }

    /// `isPropEnabled = optProp <$> pragmaOptions` (`Monad/Options.hs:417`).
    #[must_use]
    pub fn prop_enabled(self) -> bool {
        self.prop
    }

    /// `isTwoLevelEnabled = (optTwoLevel || (isJust . optCubical))`
    /// (`Monad/Options.hs:423`).
    #[must_use]
    pub fn two_level_enabled(self) -> bool {
        self.two_level || self.cubical.is_some()
    }

    /// `withoutKOption = optWithoutK <$> pragmaOptions`
    /// (`Monad/Base.hs:6321`).
    #[must_use]
    pub fn without_k_option(self) -> bool {
        self.without_k
    }

    /// `sizedTypesOption` (`Monad/Base.hs:6313`).
    #[must_use]
    pub fn sized_types_option(self) -> bool {
        self.sized_types
    }

    /// `guardednessOption` (`Monad/Base.hs:6317`).
    #[must_use]
    pub fn guardedness_option(self) -> bool {
        self.guardedness
    }

    /// `hasUniversePolymorphism = optUniversePolymorphism <$> pragmaOptions`
    /// (`Monad/Options.hs:427`). See [`PragmaOptions::universe_polymorphism`]
    /// for the four readers.
    #[must_use]
    pub fn has_universe_polymorphism(self) -> bool {
        self.universe_polymorphism
    }

    /// `isIrrelevanceEnabled = optIrrelevance <$> pragmaOptions`
    /// (`Monad/Options.hs:412`).
    #[must_use]
    pub fn irrelevance_enabled(self) -> bool {
        self.irrelevance
    }

    /// `cubicalCompatibleOption`: `--cubical-compatible` implies
    /// `--without-K`, and `--cubical` implies both, so the three are read
    /// together at the sites that gate index unification.
    #[must_use]
    pub fn cubical_compatible_option(self) -> bool {
        self.cubical_compatible || self.cubical.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn defaults_match_upstream_default_pragma_options() {
        let o = PragmaOptions::default();
        // `_optUniverseCheck :: WithDefault 'True`, so `typeInType` is off.
        assert!(!o.type_in_type());
        assert!(!o.prop_enabled());
        assert!(!o.two_level_enabled());
        assert!(!o.without_k_option());
        assert!(!o.sized_types_option());
        assert!(!o.guardedness_option());
        assert!(o.positivity_check);
        assert!(o.termination_check);
        // `_optUniversePolymorphism :: WithDefault 'True`: universe
        // polymorphism is *on* unless `--no-universe-polymorphism` says
        // otherwise, so the three readers in `rules::term`,
        // `rules::application` and `meta_vars` are the identity on a default
        // run.
        assert!(o.has_universe_polymorphism());
        assert_eq!(o.termination_depth, DEFAULT_CUT_OFF);
    }

    #[test]
    fn cubical_implies_two_level_and_cubical_compatible() {
        let o = PragmaOptions { cubical: Some(Cubical::CFull), ..Default::default() };
        assert!(o.two_level_enabled());
        assert!(o.cubical_compatible_option());
    }

    #[test]
    fn type_in_type_is_the_negation_of_the_universe_check() {
        let o = PragmaOptions { universe_check: false, ..Default::default() };
        assert!(o.type_in_type());
    }
}

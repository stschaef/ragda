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
    /// `_optPositivityCheck`: **on** by default.
    pub positivity_check: bool,
    /// `_optTerminationCheck`: **on** by default.
    pub termination_check: bool,

    /* -- termination ---------------------------------------------------- */
    /// `_optSizedTypes`: `--sized-types`.
    pub sized_types: bool,
    /// `_optGuardedness`: `--guardedness`.
    pub guardedness: bool,
    /// `_optTerminationDepth`: `--termination-depth=N` is `CutOff (N - 1)`.
    pub termination_depth: CutOff,

    /* -- equality ------------------------------------------------------- */
    /// `_optWithoutK`: `--without-K`. Implied by `--cubical`.
    pub without_k: bool,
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
            irrelevance: true,
            allow_unsolved: false,
            positivity_check: true,
            termination_check: true,
            sized_types: false,
            guardedness: false,
            termination_depth: DEFAULT_CUT_OFF,
            without_k: false,
            cubical_compatible: false,
            cubical: None,
            guarded: false,
            first_order: false,
            double_check: false,
            rewriting: false,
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

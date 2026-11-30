//! The collapsed/implied-default `optXxx` accessors from
//! `Agda.Interaction.Options.Base` (the "collapse defaults" and "extra
//! trivial accessors" sections).
//!
//! Most of these are a one-line `collapseDefault` away from the underlying
//! [`super::PragmaOptions`] field (already `pub`, see the deviation note on
//! `super::super::types`), which is why they live as methods here rather
//! than duplicating storage: the *value* of, say, `opt_cohesion` is not
//! simply the `cohesion` field, because `--flat-split` implies cohesion even
//! when `cohesion` itself was left at its default. That implication is the
//! part worth porting; plain field access is not.

use super::super::types::{ConfluenceCheck, Cubical, PragmaOptions, UnicodeOrAscii, Verbosity};
use super::super::warnings::WarningMode;
use super::super::with_default::WithDefault;

impl PragmaOptions {
    pub fn opt_show_implicit(&self) -> bool {
        self.show_implicit.collapse()
    }
    pub fn opt_show_generalized(&self) -> bool {
        self.show_generalized.collapse()
    }
    pub fn opt_show_irrelevant(&self) -> bool {
        self.show_irrelevant.collapse()
    }
    pub fn opt_irrelevance(&self) -> bool {
        self.irrelevance.collapse()
    }
    pub fn opt_prop(&self) -> bool {
        self.prop.collapse()
    }
    pub fn opt_level_universe(&self) -> bool {
        self.level_universe.collapse()
    }
    pub fn opt_two_level(&self) -> bool {
        self.two_level.collapse()
    }
    pub fn opt_allow_unsolved(&self) -> bool {
        self.allow_unsolved.collapse()
    }
    pub fn opt_allow_incomplete_match(&self) -> bool {
        self.allow_incomplete_match.collapse()
    }
    pub fn opt_positivity_check(&self) -> bool {
        self.positivity_check.collapse()
    }
    pub fn opt_termination_check(&self) -> bool {
        self.termination_check.collapse()
    }
    pub fn opt_universe_check(&self) -> bool {
        self.universe_check.collapse()
    }
    pub fn opt_omega_in_omega(&self) -> bool {
        self.omega_in_omega.collapse()
    }
    pub fn opt_cumulativity(&self) -> bool {
        self.cumulativity.collapse()
    }
    pub fn opt_sized_types(&self) -> bool {
        self.sized_types.collapse()
    }
    pub fn opt_guardedness(&self) -> bool {
        self.guardedness.collapse()
    }
    pub fn opt_injective_type_constructors(&self) -> bool {
        self.injective_type_constructors.collapse()
    }
    pub fn opt_universe_polymorphism(&self) -> bool {
        self.universe_polymorphism.collapse()
    }
    pub fn opt_irrelevant_projections(&self) -> bool {
        self.irrelevant_projections.collapse()
    }
    pub fn opt_experimental_irrelevance(&self) -> bool {
        self.experimental_irrelevance.collapse()
    }
    pub fn opt_without_k(&self) -> bool {
        self.without_k.collapse()
    }
    pub fn opt_cubical_compatible(&self) -> bool {
        self.cubical_compatible.collapse()
    }
    pub fn opt_copatterns(&self) -> bool {
        self.copatterns.collapse()
    }
    pub fn opt_pattern_matching(&self) -> bool {
        self.pattern_matching.collapse()
    }
    pub fn opt_hidden_argument_puns(&self) -> bool {
        self.hidden_argument_puns.collapse()
    }
    pub fn opt_eta(&self) -> bool {
        self.eta.collapse()
    }
    pub fn opt_forcing(&self) -> bool {
        self.forcing.collapse()
    }
    pub fn opt_projection_like(&self) -> bool {
        self.projection_like.collapse()
    }

    /// `optErasure` is also implied by `optEraseRecordParameters`,
    /// `optFunext` and `optPropext`, and by an explicitly-given
    /// `--erased-matches`.
    pub fn opt_erasure(&self) -> bool {
        self.erasure.collapse()
            || self.opt_erase_record_parameters()
            || self.opt_funext()
            || self.opt_propext()
            || self.erased_matches == WithDefault::Value(true)
    }
    pub fn opt_erased_matches(&self) -> bool {
        self.erased_matches.collapse() && self.opt_erasure()
    }
    pub fn opt_erase_record_parameters(&self) -> bool {
        self.erase_record_parameters.collapse()
    }
    /// `optFunext = collapseDefault . _optFunext || optQuotients`
    /// (`Base.hs:427-428`): "'optFunext' is implied by 'optQuotients'".
    pub fn opt_funext(&self) -> bool {
        self.funext.collapse() || self.opt_quotients()
    }
    /// `optQuotients` (`Base.hs:430`).
    pub fn opt_quotients(&self) -> bool {
        self.quotients.collapse()
    }
    /// `optPropext`.
    pub fn opt_propext(&self) -> bool {
        self.propext.collapse()
    }
    pub fn opt_rewriting(&self) -> bool {
        self.rewriting.collapse()
    }
    pub fn opt_local_rewriting(&self) -> bool {
        self.local_rewriting.collapse()
    }
    pub fn opt_guarded(&self) -> bool {
        self.guarded.collapse()
    }
    pub fn opt_first_order(&self) -> bool {
        self.first_order.collapse()
    }
    /// `--lossy-unification` (`optFirstOrder`) implies
    /// `--no-require-unique-meta-solutions`.
    pub fn opt_require_unique_meta_solutions(&self) -> bool {
        self.require_unique_meta_solutions.collapse() && !self.opt_first_order()
    }
    pub fn opt_postfix_projections(&self) -> bool {
        self.postfix_projections.collapse()
    }
    pub fn opt_keep_pattern_variables(&self) -> bool {
        self.keep_pattern_variables.collapse()
    }
    pub fn opt_infer_absurd_clauses(&self) -> bool {
        self.infer_absurd_clauses.collapse()
    }
    pub fn opt_backtracking_instances(&self) -> bool {
        self.backtracking_instances.collapse()
    }
    pub fn opt_qualified_instances(&self) -> bool {
        self.qualified_instances.collapse()
    }
    pub fn opt_safe(&self) -> bool {
        self.safe.collapse()
    }
    pub fn opt_double_check(&self) -> bool {
        self.double_check.collapse()
    }
    /// `optCompileNoMain`: the negation of `--main`.
    pub fn opt_compile_no_main(&self) -> bool {
        !self.compile_main.collapse()
    }
    pub fn opt_caching(&self) -> bool {
        self.caching.collapse()
    }
    pub fn opt_count_clusters(&self) -> bool {
        self.count_clusters.collapse()
    }
    pub fn opt_auto_inline(&self) -> bool {
        self.auto_inline.collapse()
    }
    pub fn opt_print_pattern_synonyms(&self) -> bool {
        self.print_pattern_synonyms.collapse()
    }
    pub fn opt_fast_reduce(&self) -> bool {
        self.fast_reduce.collapse()
    }
    pub fn opt_call_by_name(&self) -> bool {
        self.call_by_name.collapse()
    }
    /// `--flat-split` (`optFlatSplit`) implies `--cohesion`.
    pub fn opt_cohesion(&self) -> bool {
        self.cohesion.collapse() || self.opt_flat_split()
    }
    pub fn opt_flat_split(&self) -> bool {
        self.flat_split.collapse()
    }
    pub fn opt_polarity(&self) -> bool {
        self.polarity.collapse()
    }
    pub fn opt_occurrence(&self) -> bool {
        self.occurrence.collapse()
    }
    /// `--no-load-primitives` (`not optLoadPrimitives`) implies
    /// `--no-import-sorts`.
    pub fn opt_import_sorts(&self) -> bool {
        self.import_sorts.collapse() && self.opt_load_primitives()
    }
    pub fn opt_load_primitives(&self) -> bool {
        self.load_primitives.collapse()
    }
    pub fn opt_allow_exec(&self) -> bool {
        self.allow_exec.collapse()
    }
    pub fn opt_save_metas(&self) -> bool {
        self.save_metas.collapse()
    }
    pub fn opt_show_identity_substitutions(&self) -> bool {
        self.show_identity_substitutions.collapse()
    }
    pub fn opt_keep_covering_clauses(&self) -> bool {
        self.keep_covering_clauses.collapse()
    }
    pub fn opt_large_indices(&self) -> bool {
        self.large_indices.collapse()
    }
    pub fn opt_forced_argument_recursion(&self) -> bool {
        self.forced_argument_recursion.collapse()
    }
    pub fn opt_quote_metas(&self) -> bool {
        self.quote_metas.collapse()
    }

    // Non-boolean collapsed accessor.
    pub fn opt_use_unicode(&self) -> UnicodeOrAscii {
        self.use_unicode.collapse()
    }

    // Trivial (non-collapsed) accessors, kept for parity with upstream's
    // export list; each is exactly its field. Alphabetical, as upstream.
    pub fn opt_confluence_check(&self) -> Option<ConfluenceCheck> {
        self.confluence_check
    }
    pub fn opt_cubical(&self) -> Option<Cubical> {
        self.cubical
    }
    pub fn opt_instance_search_depth(&self) -> i64 {
        self.instance_search_depth
    }
    pub fn opt_inversion_max_depth(&self) -> i64 {
        self.inversion_max_depth
    }
    pub fn opt_syntactic_equality(&self) -> Option<i64> {
        self.syntactic_equality
    }
    pub fn opt_termination_depth(&self) -> super::super::types::CutOff {
        self.termination_depth
    }
    pub fn opt_verbose(&self) -> &Verbosity {
        &self.verbose
    }
    pub fn opt_warning_mode(&self) -> &WarningMode {
        &self.warning_mode
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::default::default_pragma_options;

    #[test]
    fn erasure_is_implied_by_erase_record_parameters() {
        let mut o = default_pragma_options();
        o.erase_record_parameters = WithDefault::Value(true);
        assert!(o.opt_erasure());
    }

    #[test]
    fn erasure_is_implied_by_an_explicit_erased_matches() {
        let mut o = default_pragma_options();
        o.erased_matches = WithDefault::Value(true); // explicit, even though true is the default
        assert!(o.opt_erasure());
    }

    #[test]
    fn erased_matches_requires_erasure() {
        let mut o = default_pragma_options();
        o.erasure = WithDefault::Value(false);
        o.erased_matches = WithDefault::Default;
        assert!(!o.opt_erased_matches());
    }

    #[test]
    fn cohesion_is_implied_by_flat_split() {
        let mut o = default_pragma_options();
        o.flat_split = WithDefault::Value(true);
        assert!(o.opt_cohesion());
    }

    #[test]
    fn import_sorts_requires_load_primitives() {
        let mut o = default_pragma_options();
        o.load_primitives = WithDefault::Value(false);
        assert!(!o.opt_import_sorts());
    }

    #[test]
    fn require_unique_meta_solutions_is_negated_by_lossy_unification() {
        let mut o = default_pragma_options();
        assert!(o.opt_require_unique_meta_solutions());
        o.first_order = WithDefault::Value(true);
        assert!(!o.opt_require_unique_meta_solutions());
    }

    #[test]
    fn compile_no_main_is_the_negation_of_main() {
        let o = default_pragma_options();
        assert!(!o.opt_compile_no_main());
    }
}

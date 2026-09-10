//! Mirrors `Agda.Interaction.Options.Default`: the default values of
//! [`CommandLineOptions`] and [`PragmaOptions`].
//!
//! Every test that does not override a flag runs against exactly these
//! values, so they are transcribed field-by-field against `defaultOptions`
//! and `defaultPragmaOptions` rather than derived generically.

use std::collections::{BTreeMap, BTreeSet};

use super::profile_options::ProfileOptions;
use super::types::{
    CommandLineOptions, DiagnosticsColours, Parallelism, PragmaOptions, DEFAULT_CUT_OFF,
};
use super::warnings::WarningMode;
use super::with_default::WithDefault;

/// `defaultOptions`.
pub fn default_options() -> CommandLineOptions {
    CommandLineOptions {
        program_name: "agda".to_string(),
        input_file: None,
        include_paths: Vec::new(),
        absolute_include_paths: Vec::new(),
        libraries: Vec::new(),
        override_libraries_file: None,
        default_libs: true,
        use_libs: true,
        trace_imports: 1,
        trusted_executables: BTreeMap::new(),
        print_agda_data_dir: false,
        print_agda_app_dir: false,
        print_options: false,
        print_version: None,
        print_help: None,
        build_library: false,
        setup: false,
        emacs_mode: BTreeSet::new(),
        interactive: false,
        ghci_interaction: false,
        json_interaction: false,
        exit_on_error: false,
        compile_dir: None,
        generate_vim_file: false,
        ignore_interfaces: false,
        ignore_all_interfaces: false,
        write_interfaces: true,
        pragma_options: default_pragma_options(),
        only_scope_checking: false,
        transliterate: false,
        diagnostics_colour: DiagnosticsColours::AutoColour,
        md_only_agda_blocks: false,
        parallel_checking: Parallelism::Sequential,
    }
}

/// `defaultPragmaOptions`.
pub fn default_pragma_options() -> PragmaOptions {
    PragmaOptions {
        show_implicit: WithDefault::Default,
        show_generalized: WithDefault::Default,
        show_irrelevant: WithDefault::Default,
        use_unicode: WithDefault::Default, // UnicodeOk
        verbose: None,
        profiling: ProfileOptions::none(),
        irrelevance: WithDefault::Default,
        prop: WithDefault::Default,
        level_universe: WithDefault::Default,
        two_level: WithDefault::Default,
        allow_unsolved: WithDefault::Default,
        allow_incomplete_match: WithDefault::Default,
        positivity_check: WithDefault::Default,
        termination_check: WithDefault::Default,
        termination_depth: DEFAULT_CUT_OFF,
        universe_check: WithDefault::Default,
        omega_in_omega: WithDefault::Default,
        cumulativity: WithDefault::Default,
        sized_types: WithDefault::Default,
        guardedness: WithDefault::Default,
        injective_type_constructors: WithDefault::Default,
        universe_polymorphism: WithDefault::Default,
        irrelevant_projections: WithDefault::Default,
        experimental_irrelevance: WithDefault::Default,
        without_k: WithDefault::Default,
        cubical_compatible: WithDefault::Default,
        copatterns: WithDefault::Default,
        pattern_matching: WithDefault::Default,
        exact_split: WithDefault::Default,
        hidden_argument_puns: WithDefault::Default,
        eta: WithDefault::Default,
        forcing: WithDefault::Default,
        projection_like: WithDefault::Default,
        erasure: WithDefault::Default,
        erased_matches: WithDefault::Default,
        erase_record_parameters: WithDefault::Default,
        rewriting: WithDefault::Default,
        local_rewriting: WithDefault::Default,
        cubical: None,
        guarded: WithDefault::Default,
        first_order: WithDefault::Default,
        require_unique_meta_solutions: WithDefault::Default,
        postfix_projections: WithDefault::Default,
        keep_pattern_variables: WithDefault::Default,
        infer_absurd_clauses: WithDefault::Default,
        instance_search_depth: 500,
        backtracking_instances: WithDefault::Default,
        qualified_instances: WithDefault::Default,
        inversion_max_depth: 50,
        safe: WithDefault::Default,
        double_check: WithDefault::Default,
        syntactic_equality: None,
        warning_mode: WarningMode::default_mode(),
        compile_main: WithDefault::Default,
        caching: WithDefault::Default,
        count_clusters: WithDefault::Default,
        auto_inline: WithDefault::Default,
        print_pattern_synonyms: WithDefault::Default,
        fast_reduce: WithDefault::Default,
        call_by_name: WithDefault::Default,
        confluence_check: None,
        cohesion: WithDefault::Default,
        flat_split: WithDefault::Default,
        polarity: WithDefault::Default,
        occurrence: WithDefault::Default,
        funext: WithDefault::Default,
        propext: WithDefault::Default,
        quotients: WithDefault::Default,
        import_sorts: WithDefault::Default,
        load_primitives: WithDefault::Default,
        allow_exec: WithDefault::Default,
        save_metas: WithDefault::Default,
        show_identity_substitutions: WithDefault::Default,
        keep_covering_clauses: WithDefault::Default,
        large_indices: WithDefault::Default,
        forced_argument_recursion: WithDefault::Default,
        experimental_lazy_instances: WithDefault::Default,
        quote_metas: WithDefault::Default,
    }
}

impl Default for CommandLineOptions {
    fn default() -> Self {
        default_options()
    }
}

impl Default for PragmaOptions {
    fn default() -> Self {
        default_pragma_options()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::types::{Cubical, UnicodeOrAscii};

    #[test]
    fn default_pragma_options_collapse_to_the_documented_booleans() {
        let d = default_pragma_options();
        // Spot-check a representative sample against the `--help` defaults
        // pinned in `crate::interaction::options::base::tests`.
        assert!(!d.show_implicit.collapse());
        assert!(d.positivity_check.collapse());
        assert!(d.termination_check.collapse());
        assert!(!d.safe.collapse());
        assert!(!d.without_k.collapse());
        assert!(d.copatterns.collapse());
        assert_eq!(d.use_unicode.collapse(), UnicodeOrAscii::UnicodeOk);
        assert_eq!(d.cubical, None::<Cubical>);
        assert_eq!(d.instance_search_depth, 500);
        assert_eq!(d.inversion_max_depth, 50);
        assert_eq!(d.termination_depth, DEFAULT_CUT_OFF);
    }

    #[test]
    fn default_command_line_options_start_with_no_input_file() {
        let o = default_options();
        assert_eq!(o.program_name, "agda");
        assert!(o.input_file.is_none());
        assert!(o.default_libs);
        assert!(o.use_libs);
        assert!(o.write_interfaces);
        assert_eq!(o.trace_imports, 1);
    }

    #[test]
    fn default_warning_mode_is_not_promoted_to_error() {
        assert!(!default_pragma_options().warning_mode.warn_to_error);
    }
}

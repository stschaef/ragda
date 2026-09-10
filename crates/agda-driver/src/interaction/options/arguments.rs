//! Mirrors `Agda.Interaction.Options.Arguments`.
//!
//! Placeholder names and possible-value lists for options whose argument is
//! drawn from a finite set — used both in `--help` text and to drive bash
//! completion.

use super::help::ALL_HELP_TOPICS;
use super::profile_options::ProfileOptions;
use super::warnings::{warning_sets, ALL_WARNING_NAMES};

/* -------------------------------------------------------------------------- */
/* `--colour`/`--color`                                                      */
/* -------------------------------------------------------------------------- */

pub const COLOR_ARG: &str = "COLOR_MODE";
pub const COLOR_VALUES: [&str; 3] = ["always", "auto", "never"];

/* -------------------------------------------------------------------------- */
/* `--emacs-mode`                                                            */
/* -------------------------------------------------------------------------- */

pub const EMACS_MODE_ARG: &str = "EMACS_MODE_COMMAND";
/// `Agda.Setup.EmacsMode.{setupFlag,compileFlag,locateFlag}`.
pub const EMACS_MODE_VALUES: [&str; 3] = ["setup", "compile", "locate"];

/* -------------------------------------------------------------------------- */
/* `--help`                                                                  */
/* -------------------------------------------------------------------------- */

pub const HELP_ARG: &str = "HELP_TOPIC";

pub fn help_values() -> Vec<&'static str> {
    ALL_HELP_TOPICS.iter().map(|(name, _)| *name).collect()
}

/* -------------------------------------------------------------------------- */
/* `--profile`                                                               */
/* -------------------------------------------------------------------------- */

pub const PROFILE_ARG: &str = "TO_PROFILE";

pub fn profile_values() -> Vec<&'static str> {
    ProfileOptions::valid_strings()
}

/* -------------------------------------------------------------------------- */
/* `--trace-imports`                                                         */
/* -------------------------------------------------------------------------- */

pub const TRACE_IMPORTS_ARG: &str = "IMPORT_TRACING_LEVEL";
pub const TRACE_IMPORTS_VALUES: [&str; 4] = ["0", "1", "2", "3"];

/* -------------------------------------------------------------------------- */
/* `--warning`                                                               */
/* -------------------------------------------------------------------------- */

pub const WARNING_ARG: &str = "WARNING";

/// Every value `-W`/`--warning` accepts: the group names, and `Name`/`noName`
/// for `"error"` and every [`WarningName`].
pub fn warning_values() -> Vec<String> {
    let mut vs: Vec<String> = warning_sets().into_iter().map(|(name, _)| name.to_string()).collect();
    let names = std::iter::once("error".to_string()).chain(ALL_WARNING_NAMES.iter().map(|w| w.to_flag_name()));
    for w in names {
        vs.push(w.clone());
        vs.push(format!("no{w}"));
    }
    vs
}

/// `optionValues`: maps each placeholder argument name to its possible
/// values, for `--help` text and bash completion.
pub fn option_values() -> Vec<(&'static str, Vec<String>)> {
    vec![
        (COLOR_ARG, COLOR_VALUES.iter().map(|s| s.to_string()).collect()),
        (EMACS_MODE_ARG, EMACS_MODE_VALUES.iter().map(|s| s.to_string()).collect()),
        (HELP_ARG, help_values().iter().map(|s| s.to_string()).collect()),
        (PROFILE_ARG, profile_values().iter().map(|s| s.to_string()).collect()),
        (TRACE_IMPORTS_ARG, TRACE_IMPORTS_VALUES.iter().map(|s| s.to_string()).collect()),
        (WARNING_ARG, warning_values()),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn warning_values_include_group_names_and_error_variants() {
        let vs = warning_values();
        assert!(vs.contains(&"all".to_string()));
        assert!(vs.contains(&"warn".to_string()));
        assert!(vs.contains(&"ignore".to_string()));
        assert!(vs.contains(&"error".to_string()));
        assert!(vs.contains(&"noerror".to_string()));
        assert!(vs.contains(&"NotStrictlyPositive".to_string()));
        assert!(vs.contains(&"noNotStrictlyPositive".to_string()));
    }

    #[test]
    fn option_values_covers_every_finite_argument() {
        let ov = option_values();
        assert_eq!(ov.len(), 6);
        assert!(ov.iter().any(|(k, _)| *k == WARNING_ARG));
    }
}

//! Mirrors `Agda.Interaction.Options.ProfileOptions`.
//!
//! The things `--profile=X` can measure, and the small set-with-mutual-
//! exclusion logic that validates a comma/repeated `--profile` invocation.

use std::collections::BTreeSet;

use super::edit_distance::is_close;

/// One thing `--profile` can measure.
///
/// [`ProfileOption::Internal`], [`ProfileOption::Modules`] and
/// [`ProfileOption::Definitions`] are mutually exclusive with each other.
///
/// NOTE: changing this type requires bumping the interface version number,
/// same as upstream — profiling options are serialised into `.agdai` files.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ProfileOption {
    /// Measure time taken by various parts of the system (type checking,
    /// serialization, etc).
    Internal,
    /// Measure time spent on individual (Agda) modules.
    Modules,
    /// Measure time spent on individual (Agda) definitions.
    Definitions,
    /// Measure things related to sharing.
    Sharing,
    /// Collect detailed statistics about serialization.
    Serialize,
    /// Collect statistics about constraint solving.
    Constraints,
    /// Count number of created metavariables.
    Metas,
    /// Measure time of interactive commands.
    Interactive,
    /// Collect statistics about conversion checking.
    Conversion,
    /// Collect statistics about instance search.
    Instances,
    /// Collect statistics about section applications.
    Sections,
}

/// Every [`ProfileOption`], in declaration order (mirrors `deriving Bounded`
/// plus `Enum` upstream).
pub const ALL_PROFILE_OPTIONS: [ProfileOption; 11] = [
    ProfileOption::Internal,
    ProfileOption::Modules,
    ProfileOption::Definitions,
    ProfileOption::Sharing,
    ProfileOption::Serialize,
    ProfileOption::Constraints,
    ProfileOption::Metas,
    ProfileOption::Interactive,
    ProfileOption::Conversion,
    ProfileOption::Instances,
    ProfileOption::Sections,
];

impl ProfileOption {
    /// The flag spelling: lowercased constructor name. `optName`.
    pub fn name(self) -> &'static str {
        match self {
            ProfileOption::Internal => "internal",
            ProfileOption::Modules => "modules",
            ProfileOption::Definitions => "definitions",
            ProfileOption::Sharing => "sharing",
            ProfileOption::Serialize => "serialize",
            ProfileOption::Constraints => "constraints",
            ProfileOption::Metas => "metas",
            ProfileOption::Interactive => "interactive",
            ProfileOption::Conversion => "conversion",
            ProfileOption::Instances => "instances",
            ProfileOption::Sections => "sections",
        }
    }
}

/// `Internal`, `Modules` and `Definitions` are mutually exclusive.
fn incompatible(a: ProfileOption, b: ProfileOption) -> bool {
    use ProfileOption::{Definitions, Internal, Modules};
    if a == b {
        return false;
    }
    const SETS: [[ProfileOption; 3]; 1] = [[Internal, Modules, Definitions]];
    SETS.iter().any(|set| set.contains(&a) && set.contains(&b))
}

/// A set of [`ProfileOption`]s. `ProfileOptions`.
#[derive(Clone, PartialEq, Eq, Default, Debug)]
pub struct ProfileOptions(BTreeSet<ProfileOption>);

impl ProfileOptions {
    /// The empty set of profiling options. `noProfileOptions`.
    pub fn none() -> Self {
        ProfileOptions::default()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Strings accepted by [`ProfileOptions::add`]. `validProfileOptionStrings`.
    pub fn valid_strings() -> Vec<&'static str> {
        std::iter::once("all").chain(ALL_PROFILE_OPTIONS.iter().map(|o| o.name())).collect()
    }

    fn parse(s: &str) -> Result<ProfileOption, String> {
        ALL_PROFILE_OPTIONS.iter().find(|o| o.name() == s).copied().ok_or_else(|| {
            // `Map.keys names`: in the names' order, not the options'.
            let mut names: Vec<&str> = ALL_PROFILE_OPTIONS.iter().map(|o| o.name()).collect();
            names.sort_unstable();
            let hint = match names.iter().filter(|n| is_close(s, n, 3)).collect::<Vec<_>>() {
                v if v.is_empty() => format!("Valid options are {}, or all.", names.join(", ")),
                v => format!(
                    "Did you mean {}?",
                    v.iter().map(|n| n.to_string()).collect::<Vec<_>>().join(" or ")
                ),
            };
            format!("Not a valid profiling option: '{s}'. {hint}")
        })
    }

    fn add_all(self) -> Self {
        let mut set = self.0;
        for o in ALL_PROFILE_OPTIONS {
            if !set.iter().any(|&existing| incompatible(o, existing)) {
                set.insert(o);
            }
        }
        ProfileOptions(set)
    }

    /// Parse and add a profiling option. The special string `"all"` adds
    /// every option compatible with what's already present, preferring the
    /// first of any mutually-incompatible group — so `--profile=all` sets
    /// [`ProfileOption::Internal`] over `Modules`/`Definitions`, but
    /// `--profile=modules --profile=all` keeps `Modules` and does not add
    /// `Internal`. `addProfileOption`.
    pub fn add(self, s: &str) -> Result<Self, String> {
        if s == "all" {
            return Ok(self.add_all());
        }
        let o = Self::parse(s)?;
        let conflicts: Vec<ProfileOption> = self.0.iter().copied().filter(|&e| incompatible(o, e)).collect();
        match conflicts.first() {
            None => {
                let mut set = self.0;
                set.insert(o);
                Ok(ProfileOptions(set))
            }
            Some(&c) => Err(format!("Cannot use profiling option '{s}' with '{}'", c.name())),
        }
    }

    /// `containsProfileOption`.
    pub fn contains(&self, o: ProfileOption) -> bool {
        self.0.contains(&o)
    }

    /// Use only for serialization. `profileOptionsToList`.
    pub fn to_list(&self) -> Vec<ProfileOption> {
        self.0.iter().copied().collect()
    }

    /// Use only for serialization. `profileOptionsFromList`.
    pub fn from_list(opts: impl IntoIterator<Item = ProfileOption>) -> Self {
        ProfileOptions(opts.into_iter().collect())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn adding_a_valid_option_succeeds() {
        let opts = ProfileOptions::none().add("sharing").unwrap();
        assert!(opts.contains(ProfileOption::Sharing));
    }

    #[test]
    fn internal_modules_definitions_are_mutually_exclusive() {
        let opts = ProfileOptions::none().add("modules").unwrap();
        let err = opts.add("internal").unwrap_err();
        assert!(err.contains("Cannot use profiling option 'internal' with 'modules'"), "{err}");
    }

    #[test]
    fn unknown_option_suggests_a_close_match() {
        let err = ProfileOptions::none().add("sharng").unwrap_err();
        assert!(err.contains("Did you mean sharing?"), "{err}");
    }

    #[test]
    fn all_prefers_internal_over_modules_and_definitions() {
        let opts = ProfileOptions::none().add("all").unwrap();
        assert!(opts.contains(ProfileOption::Internal));
        assert!(!opts.contains(ProfileOption::Modules));
        assert!(!opts.contains(ProfileOption::Definitions));
    }

    #[test]
    fn all_after_modules_keeps_modules_and_skips_internal() {
        let opts = ProfileOptions::none().add("modules").unwrap().add("all").unwrap();
        assert!(opts.contains(ProfileOption::Modules));
        assert!(!opts.contains(ProfileOption::Internal));
        assert!(!opts.contains(ProfileOption::Definitions));
    }

    #[test]
    fn valid_strings_starts_with_all() {
        assert_eq!(ProfileOptions::valid_strings().first(), Some(&"all"));
    }
}

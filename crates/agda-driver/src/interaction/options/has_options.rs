//! Mirrors `Agda.Interaction.Options.HasOptions`.
//!
//! # Deviation from the Haskell original
//!
//! Upstream, `HasOptions` is a `mtl`-style class with default
//! `MonadTrans`-lifting implementations so that any monad transformer stack
//! built over a `HasOptions` base automatically gets an instance too (the
//! eight `instance HasOptions m => HasOptions (SomeTransformer m)` lines).
//! Rust has no monad-transformer hierarchy to lift through: the type
//! checking monad this trait will eventually be implemented for
//! (`Agda.TypeChecking.Monad.Base`'s `TCM`, not yet ported — that is
//! `agda-tc`'s type, not this crate's) is expected to implement it directly,
//! once it exists. This module therefore keeps only the trait itself.

use super::types::{CommandLineOptions, PragmaOptions};

/// Something that can report the options currently in effect.
/// `HasOptions`.
pub trait HasOptions {
    /// The pragma options currently in effect. `pragmaOptions`.
    fn pragma_options(&self) -> PragmaOptions;
    /// The command line options currently in effect. `commandLineOptions`.
    fn command_line_options(&self) -> CommandLineOptions;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::default::{default_options, default_pragma_options};

    struct Fixed(CommandLineOptions);

    impl HasOptions for Fixed {
        fn pragma_options(&self) -> PragmaOptions {
            self.0.pragma_options.clone()
        }
        fn command_line_options(&self) -> CommandLineOptions {
            self.0.clone()
        }
    }

    #[test]
    fn a_direct_implementation_reports_its_options() {
        let fixed = Fixed(default_options());
        assert_eq!(fixed.pragma_options(), default_pragma_options());
        assert_eq!(fixed.command_line_options().program_name, "agda");
    }
}

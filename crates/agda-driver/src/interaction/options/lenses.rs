//! Mirrors `Agda.Interaction.Options.Lenses`.
//!
//! # Deviation from the Haskell original
//!
//! Upstream's lenses are largely there so `TCState`/`PersistentTCState`
//! (`Agda.TypeChecking.Monad.Base`, owned by the not-yet-written `agda-tc`
//! type checker state) can reach through to the options they embed —
//! `instance LensSafeMode TCState`, `instance LensIncludePaths
//! PersistentTCState`, and the `modifyXxx :: MonadTCState m => ...`
//! convenience wrappers built on them. None of that exists yet in this
//! port, so only the two records this crate *does* own — [`PragmaOptions`]
//! and [`CommandLineOptions`] — get lens traits here. When `agda-tc` grows a
//! `TCState`, add `LensSafeMode`/`LensIncludePaths`/`LensVerbosity`
//! instances for it there (mirroring the upstream instances) rather than
//! adding a `TCState` dependency to this crate.
//!
//! Every field these lenses touch is already `pub` (see the deviation note
//! on `PORTING.md`'s naming table in `super::types`), so `get`/`set`/`map`
//! are one-liners; they exist mainly so callers can write
//! `x.map_safe_mode(|b| !b)` generically over either record, matching the
//! upstream classes' purpose.

use super::types::{CommandLineOptions, PragmaOptions};
use super::types::Verbosity;
use super::with_default::WithDefault;
use agda_utils::AbsolutePath;

/// `LensSafeMode`.
pub trait LensSafeMode {
    fn get_safe_mode(&self) -> bool;
    fn set_safe_mode(&mut self, b: bool);
    fn map_safe_mode(&mut self, f: impl FnOnce(bool) -> bool) {
        self.set_safe_mode(f(self.get_safe_mode()));
    }
}

impl LensSafeMode for PragmaOptions {
    fn get_safe_mode(&self) -> bool {
        self.safe.collapse()
    }
    fn set_safe_mode(&mut self, b: bool) {
        self.safe = WithDefault::Value(b);
    }
}

impl LensSafeMode for CommandLineOptions {
    fn get_safe_mode(&self) -> bool {
        self.pragma_options.get_safe_mode()
    }
    fn set_safe_mode(&mut self, b: bool) {
        self.pragma_options.set_safe_mode(b);
    }
}

/// `LensIncludePaths`.
pub trait LensIncludePaths {
    fn get_absolute_include_paths(&self) -> &[AbsolutePath];
    fn set_absolute_include_paths(&mut self, paths: Vec<AbsolutePath>);
    fn map_absolute_include_paths(&mut self, f: impl FnOnce(Vec<AbsolutePath>) -> Vec<AbsolutePath>) {
        let paths = self.get_absolute_include_paths().to_vec();
        self.set_absolute_include_paths(f(paths));
    }
}

impl LensIncludePaths for CommandLineOptions {
    fn get_absolute_include_paths(&self) -> &[AbsolutePath] {
        &self.absolute_include_paths
    }
    fn set_absolute_include_paths(&mut self, paths: Vec<AbsolutePath>) {
        self.absolute_include_paths = paths;
    }
}

/// `LensVerbosity` / `LensPersistentVerbosity` (identical for the records
/// this crate owns — the persistent/local split is a `TCState` distinction
/// that does not apply here).
pub trait LensVerbosity {
    fn get_verbosity(&self) -> &Verbosity;
    fn set_verbosity(&mut self, v: Verbosity);
}

impl LensVerbosity for PragmaOptions {
    fn get_verbosity(&self) -> &Verbosity {
        &self.verbose
    }
    fn set_verbosity(&mut self, v: Verbosity) {
        self.verbose = v;
    }
}

impl LensVerbosity for CommandLineOptions {
    fn get_verbosity(&self) -> &Verbosity {
        self.pragma_options.get_verbosity()
    }
    fn set_verbosity(&mut self, v: Verbosity) {
        self.pragma_options.set_verbosity(v);
    }
}

/// `LensPragmaOptions`.
pub trait LensPragmaOptions {
    fn get_pragma_options(&self) -> &PragmaOptions;
    fn set_pragma_options(&mut self, opts: PragmaOptions);
    fn map_pragma_options(&mut self, f: impl FnOnce(PragmaOptions) -> PragmaOptions) {
        let opts = self.get_pragma_options().clone();
        self.set_pragma_options(f(opts));
    }
}

impl LensPragmaOptions for CommandLineOptions {
    fn get_pragma_options(&self) -> &PragmaOptions {
        &self.pragma_options
    }
    fn set_pragma_options(&mut self, opts: PragmaOptions) {
        self.pragma_options = opts;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::interaction::options::default::default_options;

    #[test]
    fn safe_mode_lens_round_trips_through_command_line_options() {
        let mut o = default_options();
        assert!(!o.get_safe_mode());
        o.set_safe_mode(true);
        assert!(o.get_safe_mode());
        assert!(o.pragma_options.safe.explicit().is_some());
    }

    #[test]
    fn map_pragma_options_applies_a_function_to_the_whole_record() {
        let mut o = default_options();
        o.map_pragma_options(|mut p| {
            p.safe = WithDefault::Value(true);
            p
        });
        assert!(o.get_safe_mode());
    }

    #[test]
    fn include_paths_lens_round_trips() {
        let mut o = default_options();
        let p = AbsolutePath::from_absolute("/tmp/does-not-need-to-exist");
        o.set_absolute_include_paths(vec![p]);
        assert_eq!(o.get_absolute_include_paths(), &[p]);
    }
}

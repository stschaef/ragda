//! When a cached interface may be used, and when the module must be
//! re-type-checked.
//!
//! Mirrors the decision procedure spread across
//! `Agda.Interaction.Imports.getStoredInterface` /
//! `loadDecodedModule` / `readInterface`, plus
//! `Agda.Interaction.Options.Base.recheckBecausePragmaOptionsChanged` and
//! `Agda.TypeChecking.Serialise.deserializeInterface`.
//!
//! Upstream expresses this as a chain of `ExceptT String TCM` actions whose
//! error strings are the `-v import.iface:5` explanation.  Here it is a
//! function from the facts to a [`Staleness`], so that the *policy* can be
//! unit-tested without a type checker, an include path or a file system.  The
//! strings are reproduced verbatim in [`Staleness::reason`], because
//! `test/interaction` golden files contain them.
//!
//! # The rule, in one place
//!
//! An interface for module `M` at path `p` may be used iff **all** of:
//!
//! 1. Neither `--ignore-interfaces` (unless `M` is a builtin module) nor
//!    `--ignore-all-interfaces` is in force.
//! 2. The file exists and its 24-byte prefix carries our [`prefix::FORMAT_ID`](agda_tc::serialise::prefix::FORMAT_ID).
//! 3. `prefix.source_hash == hash_text(current source of p)`.
//! 4. `iTopLevelModuleName == M` — otherwise it is not a staleness error at
//!    all but the hard error `OverlappingProjects`.
//! 5. `!recheck_because_pragma_options_changed(iOptionsUsed, current options)`,
//!    where "current options" already has the library `.agda-lib` pragmas and
//!    the file's own `{-# OPTIONS #-}` pragmas applied (issue #5250).
//! 6. For every `(N, h)` in `iImportedModules`, the *current* full hash of `N`
//!    is `h`.  This is recursive — obtaining `N`'s current full hash means
//!    resolving `N`'s own interface first — and it is what makes the check
//!    transitive without reading the whole cone's bodies: only the 16-byte
//!    prefixes are read.
//!
//! Note what is **not** on the list: modification times, the compiler version
//! as such (it is folded into the format id and the `_build/<version>/`
//! directory), and the *infective/coinfective* option check.  That last one is
//! deliberate: `checkOptionsCompatible` raises `InfectiveImport` /
//! `CoInfectiveImport` *warnings* and does not invalidate anything, because an
//! interface checked with `--safe` is still a valid interface when the
//! importer is not `--safe`.  See [`options_compatible_kinds`].
//!
//! # Invariants
//!
//! * Every failure is *conservative*: when in doubt, re-type-check.  A wrong
//!   "fresh" is a wrong answer; a wrong "stale" is only slow.
//! * A decode failure of any kind — truncation, wrong format, corruption —
//!   maps to [`Staleness::Corrupt`], never to a panic and never to a hard
//!   error.  Upstream gets this from `tryDecode` catching `ErrorCall`; we get
//!   it from `agda_tc::serialise::base::Error`.

use agda_tc::serialise::hash::Hash;
use crate::interaction::options::types::PragmaOptions;
use agda_syntax::top_level_module_name::boot::TopLevelModuleName;

/// Why an interface could not be used, or that it can.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Staleness {
    /// The interface is current and may be merged into the state.
    Fresh,
    /// `--ignore-all-interfaces`.
    IgnoringAllInterfaces,
    /// `--ignore-interfaces` and this is not a builtin module.
    IgnoringInterfaces,
    /// No `.agdai` at the expected path.
    NoInterfaceFile,
    /// The file exists but is not one of ours, or is damaged.
    Corrupt,
    /// The source has changed since the interface was written.
    SourceHashMismatch { stored: Hash, current: Hash },
    /// A cached in-memory interface is older than the file on disk.
    ///
    /// `getStoredInterface`'s second branch: the module is in
    /// `stDecodedModules` but the file's `iFullHash` differs, so the file has
    /// been rebuilt by another process (or another window of the same editor)
    /// since we decoded it.
    CachedHashMismatch { cached: Hash, on_disk: Hash },
    /// `recheckBecausePragmaOptionsChanged` said yes.
    OptionsChanged,
    /// One or more imports have moved on.
    ImportsChanged(Vec<StaleImport>),
}

/// One out-of-date entry of `iImportedModules`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaleImport {
    pub module: String,
    pub recorded: Hash,
    pub latest: Hash,
}

impl Staleness {
    pub fn is_fresh(&self) -> bool {
        matches!(self, Staleness::Fresh)
    }

    /// The `-v import.iface:5` explanation.
    ///
    /// The wording follows `Imports.hs` closely enough that the golden files
    /// in `test/interaction` keep matching; where upstream interpolates a
    /// `show`n `Word64` we interpolate the same decimal.
    pub fn reason(&self) -> String {
        match self {
            Staleness::Fresh => "the interface is up-to-date".to_owned(),
            Staleness::IgnoringAllInterfaces => "we're ignoring all interface files".to_owned(),
            Staleness::IgnoringInterfaces => {
                "we're ignoring non-builtin interface files".to_owned()
            }
            Staleness::NoInterfaceFile => "the interface file could not be found".to_owned(),
            Staleness::Corrupt => "bad interface, re-type checking".to_owned(),
            Staleness::SourceHashMismatch { stored, current } => format!(
                "the source hash ({current}) does not match the source hash for the interface ({stored})"
            ),
            Staleness::CachedHashMismatch { cached, on_disk } => format!(
                "the cached interface hash ({cached}) does not match interface file ({on_disk})"
            ),
            Staleness::OptionsChanged => "options changed".to_owned(),
            Staleness::ImportsChanged(xs) => xs
                .iter()
                .map(|x| {
                    format!(
                        "module hash for imported module {} is out of date (import cached={}, latest={})",
                        x.module, x.recorded, x.latest
                    )
                })
                .collect::<Vec<_>>()
                .join("\n"),
        }
    }
}

/// The command-line switches that suppress interface reading and writing.
///
/// `ignoreInterfaces`, `ignoreAllInterfaces`, `writeInterfaces` in
/// `Imports.hs`.  `--ignore-all-interfaces` is the hidden flag that also skips
/// the builtin and primitive modules (`test/Fail/Issue641-all-interfaces.flags`).
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct InterfacePolicy {
    pub ignore_interfaces: bool,
    pub ignore_all_interfaces: bool,
    pub write_interfaces: bool,
}

impl InterfacePolicy {
    /// `ignoreInterfaces`/`ignoreAllInterfaces`, combined.
    ///
    /// Note the asymmetry, which is easy to get wrong: `--ignore-interfaces`
    /// spares the builtin modules, `--ignore-all-interfaces` does not.  Almost
    /// every Agda test suite runs with the former, which is why re-checking
    /// `Agda.Primitive` on every one of 2069 `test/Succeed` cases is not the
    /// dominant cost it would otherwise be.
    pub fn reads_interface_of(self, is_builtin_module: bool) -> Result<(), Staleness> {
        if self.ignore_all_interfaces {
            return Err(Staleness::IgnoringAllInterfaces);
        }
        if self.ignore_interfaces && !is_builtin_module {
            return Err(Staleness::IgnoringInterfaces);
        }
        Ok(())
    }
}

/// What the loader knows about a candidate interface, once its prefix and its
/// header section have been read.
///
/// Deliberately *not* the whole `Interface`: deciding staleness must not need
/// the body.  For a warm run over a 167-module cone this is 167 reads of 24
/// bytes plus 167 small header sections, against upstream's 167 full zstd
/// decompressions and decodes.
#[derive(Debug, Clone)]
pub struct InterfaceFacts<'a> {
    pub source_hash: Hash,
    pub full_hash: Hash,
    pub top_level_module_name: &'a TopLevelModuleName<()>,
    pub options_used: &'a PragmaOptions,
    /// `iImportedModules`: dotted name and the full hash recorded for it.
    pub imported_modules: &'a [(String, Hash)],
}

/// The current state of the world the interface is checked against.
pub struct CurrentFacts<'a, F> {
    pub policy: InterfacePolicy,
    pub is_builtin_module: bool,
    /// `hashText (srcText src)`, or `hashTextFile` if the source has not been
    /// read yet.
    pub source_hash: Hash,
    /// The options in force *after* the library and file pragmas have been
    /// applied.
    pub options: &'a PragmaOptions,
    /// `moduleHash`: the current full hash of an imported module, obtained by
    /// resolving that module's own interface.  Returning `None` means the
    /// import could not be resolved at all, which is a hard error upstream and
    /// is reported here as staleness so the caller can retry by checking.
    pub module_hash: F,
}

/// The whole decision.  `getStoredInterface` + `loadDecodedModule`, minus the
/// I/O and the state merging.
pub fn check<F>(iface: &InterfaceFacts<'_>, current: &mut CurrentFacts<'_, F>) -> Staleness
where
    F: FnMut(&str) -> Option<Hash>,
{
    if let Err(s) = current.policy.reads_interface_of(current.is_builtin_module) {
        return s;
    }
    if iface.source_hash != current.source_hash {
        return Staleness::SourceHashMismatch {
            stored: iface.source_hash,
            current: current.source_hash,
        };
    }
    // Builtin modules are exempt from the options check upstream:
    //   whenNothingM (isBuiltinModule fi) do ... recheckBecause...
    if !current.is_builtin_module
        && recheck_because_pragma_options_changed(iface.options_used, current.options)
    {
        return Staleness::OptionsChanged;
    }
    let mut bad = Vec::new();
    for (name, recorded) in iface.imported_modules {
        match (current.module_hash)(name) {
            Some(latest) if latest == *recorded => {}
            Some(latest) => bad.push(StaleImport {
                module: name.clone(),
                recorded: *recorded,
                latest,
            }),
            None => bad.push(StaleImport {
                module: name.clone(),
                recorded: *recorded,
                latest: 0,
            }),
        }
    }
    if !bad.is_empty() {
        return Staleness::ImportsChanged(bad);
    }
    Staleness::Fresh
}

/* -------------------------------------------------------------------------- */
/* Options                                                                    */
/* -------------------------------------------------------------------------- */

/// `recheckBecausePragmaOptionsChanged`.
///
/// ```haskell
/// recheckBecausePragmaOptionsChanged used current =
///   blankOut used /= blankOut current
/// ```
///
/// The comparison is *structural equality of the whole option record* with a
/// short list of display-only fields blanked, not a hand-maintained list of
/// "options that matter".  That is the right way round: a new option is
/// invalidating by default, and only becomes non-invalidating when someone
/// deliberately adds it to [`blank_out`].  Getting this backwards is issue
/// #2487.
pub fn recheck_because_pragma_options_changed(
    used: &PragmaOptions,
    current: &PragmaOptions,
) -> bool {
    blank_out(used) != blank_out(current)
}

/// `blankOut`: replace the options that cannot affect what a module means with
/// their null values.
///
/// The list is upstream's, field for field.  Every one of them is a
/// presentation or instrumentation switch:
///
/// | upstream field | ours | why it cannot matter |
/// |---|---|---|
/// | `_optShowImplicit` | `show_implicit` | printing only |
/// | `_optShowIrrelevant` | `show_irrelevant` | printing only |
/// | `_optVerbose` | `verbose` | logging only |
/// | `_optProfiling` | `profiling` | instrumentation only |
/// | `_optPostfixProjections` | `postfix_projections` | printing only |
/// | `_optCompileMain` | `compile_main` | back end only |
/// | `_optCaching` | `caching` | an internal cache |
/// | `_optCountClusters` | `count_clusters` | column arithmetic for printing |
/// | `_optPrintPatternSynonyms` | `print_pattern_synonyms` | printing only |
/// | `_optShowIdentitySubstitutions` | `show_identity_substitutions` | printing only |
/// | `_optKeepPatternVariables` | `keep_pattern_variables` | interaction only |
///
/// Note that `--show-generalized` is *not* on upstream's list even though it
/// is also printing-only; we keep the divergence rather than "fixing" it,
/// because doing so would make us accept interfaces upstream rejects and the
/// point of this table is to be diffable.
pub fn blank_out(opts: &PragmaOptions) -> PragmaOptions {
    let mut o = opts.clone();
    o.show_implicit = Default::default();
    o.show_irrelevant = Default::default();
    o.verbose = Default::default();
    o.profiling = Default::default();
    o.postfix_projections = Default::default();
    o.compile_main = Default::default();
    o.caching = Default::default();
    o.count_clusters = Default::default();
    o.print_pattern_synonyms = Default::default();
    o.show_identity_substitutions = Default::default();
    o.keep_pattern_variables = Default::default();
    o
}

/// Whether an option is *infective* (if the import has it, the importer must)
/// or *coinfective* (if the importer has it, the import must).
///
/// `InfectiveCoinfective` in `Agda.Interaction.Options.Base`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InfectiveCoinfective {
    Infective,
    Coinfective,
}

/// A note that `checkOptionsCompatible` is a *warning* pass, not part of
/// staleness.
///
/// It is listed here rather than left implicit because the two checks look
/// alike and are a natural place to introduce a bug: making an infective
/// option invalidate the interface would cause a whole library to be
/// re-checked the first time a user adds `--safe` to one file.  The full table
/// lives in `Agda.Interaction.Options.Base.infectiveCoinfectiveOptions` and
/// belongs with the options module, not here.
pub fn options_compatible_kinds() -> &'static [(&'static str, InfectiveCoinfective)] {
    &[
        ("--safe", InfectiveCoinfective::Coinfective),
        ("--without-K", InfectiveCoinfective::Coinfective),
        ("--no-universe-polymorphism", InfectiveCoinfective::Coinfective),
        ("--cubical-compatible", InfectiveCoinfective::Coinfective),
        ("--prop", InfectiveCoinfective::Infective),
        ("--two-level", InfectiveCoinfective::Infective),
        ("--sized-types", InfectiveCoinfective::Infective),
        ("--guardedness", InfectiveCoinfective::Infective),
        ("--cubical", InfectiveCoinfective::Infective),
        ("--erased-cubical", InfectiveCoinfective::Infective),
        ("--rewriting", InfectiveCoinfective::Infective),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use agda_syntax::top_level_module_name::boot::ModuleNameHash;
    use agda_utils::{intern, List1};

    fn module_name(dotted: &str) -> TopLevelModuleName<()> {
        let parts: Vec<_> = dotted.split('.').map(intern).collect();
        TopLevelModuleName {
            range: (),
            id: ModuleNameHash(agda_tc::serialise::hash::hash_string(dotted)),
            parts: List1::from_vec(parts).expect("non-empty module name"),
            inferred: false,
        }
    }

    struct Fixture {
        name: TopLevelModuleName<()>,
        opts: PragmaOptions,
        imports: Vec<(String, Hash)>,
    }

    fn fixture() -> Fixture {
        Fixture {
            name: module_name("Cubical.Foundations.Prelude"),
            opts: PragmaOptions::default(),
            imports: vec![("Agda.Primitive".to_owned(), 111), ("Cubical.Core".to_owned(), 222)],
        }
    }

    fn facts<'a>(f: &'a Fixture, source_hash: Hash) -> InterfaceFacts<'a> {
        InterfaceFacts {
            source_hash,
            full_hash: 999,
            top_level_module_name: &f.name,
            options_used: &f.opts,
            imported_modules: &f.imports,
        }
    }

    fn latest(h: Hash) -> impl FnMut(&str) -> Option<Hash> {
        move |name| match name {
            "Agda.Primitive" => Some(111),
            "Cubical.Core" => Some(h),
            _ => None,
        }
    }

    #[test]
    fn an_unchanged_module_is_fresh() {
        let f = fixture();
        let opts = PragmaOptions::default();
        let mut cur = CurrentFacts {
            policy: InterfacePolicy::default(),
            is_builtin_module: false,
            source_hash: 42,
            options: &opts,
            module_hash: latest(222),
        };
        assert_eq!(check(&facts(&f, 42), &mut cur), Staleness::Fresh);
    }

    #[test]
    fn a_changed_source_is_stale() {
        let f = fixture();
        let opts = PragmaOptions::default();
        let mut cur = CurrentFacts {
            policy: InterfacePolicy::default(),
            is_builtin_module: false,
            source_hash: 43,
            options: &opts,
            module_hash: latest(222),
        };
        assert!(matches!(
            check(&facts(&f, 42), &mut cur),
            Staleness::SourceHashMismatch { .. }
        ));
    }

    #[test]
    fn a_changed_import_is_stale_and_names_the_import() {
        let f = fixture();
        let opts = PragmaOptions::default();
        let mut cur = CurrentFacts {
            policy: InterfacePolicy::default(),
            is_builtin_module: false,
            source_hash: 42,
            options: &opts,
            module_hash: latest(223),
        };
        match check(&facts(&f, 42), &mut cur) {
            Staleness::ImportsChanged(xs) => {
                assert_eq!(xs.len(), 1);
                assert_eq!(xs[0].module, "Cubical.Core");
                assert_eq!((xs[0].recorded, xs[0].latest), (222, 223));
            }
            other => panic!("expected ImportsChanged, got {other:?}"),
        }
    }

    #[test]
    fn an_unresolvable_import_is_stale_not_a_panic() {
        let f = Fixture {
            imports: vec![("Not.There".to_owned(), 7)],
            ..fixture()
        };
        let opts = PragmaOptions::default();
        let mut cur = CurrentFacts {
            policy: InterfacePolicy::default(),
            is_builtin_module: false,
            source_hash: 42,
            options: &opts,
            module_hash: latest(222),
        };
        assert!(matches!(
            check(&facts(&f, 42), &mut cur),
            Staleness::ImportsChanged(_)
        ));
    }

    #[test]
    fn ignore_interfaces_spares_builtin_modules_but_ignore_all_does_not() {
        let p = InterfacePolicy {
            ignore_interfaces: true,
            ignore_all_interfaces: false,
            write_interfaces: true,
        };
        assert!(p.reads_interface_of(true).is_ok());
        assert_eq!(
            p.reads_interface_of(false),
            Err(Staleness::IgnoringInterfaces)
        );
        let p = InterfacePolicy {
            ignore_all_interfaces: true,
            ..p
        };
        assert_eq!(
            p.reads_interface_of(true),
            Err(Staleness::IgnoringAllInterfaces)
        );
    }

    #[test]
    fn display_only_options_do_not_invalidate() {
        let a = PragmaOptions::default();
        let mut b = a.clone();
        b.show_implicit = crate::interaction::options::with_default::WithDefault::Value(true);
        b.postfix_projections = crate::interaction::options::with_default::WithDefault::Value(false);
        b.keep_pattern_variables = crate::interaction::options::with_default::WithDefault::Value(false);
        assert!(
            !recheck_because_pragma_options_changed(&a, &b),
            "--show-implicit and friends must not invalidate an interface"
        );
    }

    #[test]
    fn semantic_options_do_invalidate() {
        let a = PragmaOptions::default();
        let mut b = a.clone();
        b.prop = crate::interaction::options::with_default::WithDefault::Value(true);
        assert!(recheck_because_pragma_options_changed(&a, &b));

        let mut c = a.clone();
        c.two_level = crate::interaction::options::with_default::WithDefault::Value(true);
        assert!(recheck_because_pragma_options_changed(&a, &c));
    }

    #[test]
    fn blank_out_is_idempotent() {
        let a = PragmaOptions::default();
        assert_eq!(blank_out(&blank_out(&a)), blank_out(&a));
    }

    #[test]
    fn builtin_modules_skip_the_options_check() {
        // `whenNothingM (isBuiltinModule fi)` in `loadDecodedModule`: without
        // this, every `--prop` file would re-check `Agda.Primitive`.
        let f = fixture();
        let mut changed = PragmaOptions::default();
        changed.prop = crate::interaction::options::with_default::WithDefault::Value(true);
        let mut cur = CurrentFacts {
            policy: InterfacePolicy::default(),
            is_builtin_module: true,
            source_hash: 42,
            options: &changed,
            module_hash: latest(222),
        };
        assert_eq!(check(&facts(&f, 42), &mut cur), Staleness::Fresh);
    }

    #[test]
    fn reasons_match_the_upstream_wording() {
        assert_eq!(
            Staleness::IgnoringInterfaces.reason(),
            "we're ignoring non-builtin interface files"
        );
        assert_eq!(Staleness::OptionsChanged.reason(), "options changed");
        assert_eq!(
            Staleness::SourceHashMismatch {
                stored: 1,
                current: 2
            }
            .reason(),
            "the source hash (2) does not match the source hash for the interface (1)"
        );
    }
}

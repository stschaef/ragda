//! `errorWarnings`: the warnings that are always fatal.
//!
//! Upstream this is two things joined at `Agda.Interaction.Imports`'s
//! `getAllWarnings`/`classifyWarnings`: `Agda.Interaction.Options.Warnings`
//! owns the *set* (`errorWarnings`), and `Imports` is where a run that
//! produced one of them stops with `NonFatalErrors` instead of printing a
//! note and carrying on.
//!
//! Only the set is ported (`agda_driver::interaction::options::warnings`);
//! the `Imports` half is this module, because `agda-cli` is what runs the
//! stages here.
//!
//! # Why this is a soundness matter and not a cosmetic one
//!
//! Agda's data type calls `MissingDefinitions`, `NotAllowedInMutual`, every
//! `SafeFlag*`, `TerminationIssue`, `NotStrictlyPositive`, `CoverageIssue` and
//! `UnsolvedMetaVariables` *warnings*.  They are fatal only because they are
//! in this set.  A port that collects them and does not consult the set
//! accepts every lone type signature, every `TERMINATING` under `--safe`,
//! every non-terminating and every non-positive definition — reported, in each
//! case, as a warning that nothing reads.  `docs/SOUNDNESS-AUDIT.md` §4
//! measured it: 62 of the 157 cases the audit calls unsound today, and 440 of
//! the 1364 verdicts a landed type checker would have to gate.
//!
//! # What a warning is named
//!
//! Every warning this build can raise already carries upstream's own name for
//! itself as a `&'static str` — `DeclarationWarning::name`
//! (`declarationWarningName`), and the string `ScopeWarning::Useless` was
//! built with.  So the mapping to [`WarningName`] is
//! [`WarningName::from_str`], i.e. exactly the spelling `-W` uses, and a
//! warning this crate has never heard of cannot be silently dropped: it has no
//! `WarningName`, so [`fatal`] leaves it alone and [`unclassified`] counts it.
//!
//! [`WarningName`]: agda_driver::interaction::options::warnings::WarningName
//! [`WarningName::from_str`]: agda_driver::interaction::options::warnings::WarningName::from_str

#![cfg(feature = "scope")]

use agda_syntax::position::{HasRange, Range};
use agda_syntax::scope::monad::ScopeWarning;

/// One warning, reduced to what deciding its fate needs: upstream's name for
/// it, where it was raised, and how it prints.
pub struct Named {
    /// `warningName`: the `-W` spelling, which is also the tag `test/Fail`'s
    /// goldens carry in `error: [...]`.
    pub name: &'static str,
    pub range: Range,
    /// The rendered body, where the port has a `Pretty` instance for it.
    /// Empty when it does not, which is the honest answer: see
    /// [`crate::pipeline::Checked::warnings`].
    pub message: String,
}

/// Name, locate and render one collected warning.
///
/// `ScopeWarning` is this build's `TCWarning`: four of its five constructors
/// wrap a type that already knows its own upstream name, and the fifth
/// (`Useless`) carries the name directly because its payload is nothing but a
/// range.
pub fn named(w: &ScopeWarning) -> Named {
    match w {
        ScopeWarning::ShadowingInTelescope(xs) => Named {
            name: "ShadowingInTelescope",
            // `List1<(CName, List2<Range>)>`: the warning is about the first
            // shadowed name, which is where upstream points too.
            range: xs.first().map_or(Range::None, |(x, _)| x.range()),
            message: String::new(),
        },
        ScopeWarning::ImportDirective(p) => Named {
            name: import_directive_name(p),
            range: Range::None,
            message: String::new(),
        },
        ScopeWarning::Fixity(f) => {
            let (name, range) = fixity_named(f);
            Named {
                name,
                range,
                message: String::new(),
            }
        }
        // The one with a `Pretty` instance, and the one that matters most:
        // every `MissingDefinitions`, `NotAllowedInMutual` and `SafeFlag*`
        // arrives this way.
        ScopeWarning::Nicifier(d) => Named {
            name: d.name(),
            range: d.range(),
            message: d.to_string(),
        },
        ScopeWarning::Useless(r, name) => Named {
            name,
            range: r.clone(),
            message: String::new(),
        },
    }
}

/// `declarationWarningName`, for the [`ImportDirectiveProblem`]s that are
/// warnings rather than errors.
///
/// [`ImportDirectiveProblem`]: agda_syntax::scope::base::ImportDirectiveProblem
fn import_directive_name(p: &agda_syntax::scope::base::ImportDirectiveProblem) -> &'static str {
    use agda_syntax::scope::base::ImportDirectiveProblem as P;
    match p {
        P::RepeatedNamesInImportDirective(_) => "RepeatedNamesInImportDirective",
        P::DuplicateImports(_) => "DuplicateImports",
        P::ModuleDoesntExport { .. } => "ModuleDoesntExport",
        P::DuplicateUsing(_) => "DuplicateUsing",
        P::UselessHiding(_) => "UselessHiding",
        P::FixityInRenamingModule(_) => "FixityInRenamingModule",
        P::ClashesViaRenaming(..) => "ClashesViaRenaming",
    }
}

/// The same for `computeFixitiesAndPolarities`' warnings, with the range
/// `range_of_names` gives them: the span of the names complained about, which
/// is where the goldens point.
fn fixity_named(f: &agda_syntax::concrete::fixity::FixityWarning) -> (&'static str, Range) {
    use agda_syntax::concrete::fixity::FixityWarning as F;
    let names = |xs: &agda_syntax::concrete::Set1<agda_syntax::concrete::name::Name>| {
        agda_syntax::position::fuse_ranges(xs.iter().map(HasRange::range))
    };
    match f {
        F::UnknownNamesInFixityDecl(xs) => ("UnknownNamesInFixityDecl", names(xs)),
        F::UnknownNamesInPolarityPragmas(xs) => ("UnknownNamesInPolarityPragmas", names(xs)),
        F::UnknownFixityInMixfixDecl(xs) => ("UnknownFixityInMixfixDecl", names(xs)),
        F::PolarityPragmasButNotPostulates(xs) => ("PolarityPragmasButNotPostulates", names(xs)),
        F::EmptyPolarityPragma(r) => ("EmptyPolarityPragma", r.clone()),
    }
}

/// Warnings that are in `errorWarnings` upstream but that **this build raises
/// where Agda does not**, and so must not be promoted yet.
///
/// Promoting a warning is only sound if the warning is.  Both of these come
/// from `ConcreteToAbstract`'s `Expr::HiddenArg`/`Expr::InstanceArg` cases,
/// which fire on *any* `{…}` the expression translator meets — including the
/// named arguments of a module application, `open IOTree {R = λ _ → ⊤}`,
/// which is a hidden argument squarely *in* argument position.
///
/// Measured over `~/agda/test/Succeed`, which Agda accepts in full: promoting
/// them rejected **32 valid files** (23 `InstanceNotInArgumentPosition`, 9
/// `HiddenNotInArgumentPosition`), among them `Issue1551`, `Issue394` and
/// `EraseRecordParameters`.  Against that, over all 1850 `test/Fail` cases it
/// bought **9 rejections of which 8 are for the wrong reason** — their
/// goldens say `InstanceNoCandidate` or `UnsolvedConstraints`, not this —
/// leaving exactly one case, `Issue4880`, where the tag is right.
///
/// Thirty-two wrong answers for one right one is not a trade; and a wrong
/// answer that carries an Agda `ErrorName` is the specific thing
/// `crate::pipeline`'s contract says must never be produced.  **Delete this
/// list when the two call sites in `concrete_to_abstract.rs` learn about
/// argument position** — there is an interface request to that effect.
#[cfg(feature = "warnings")]
const UNRELIABLE: &[&str] = &["HiddenNotInArgumentPosition", "InstanceNotInArgumentPosition"];

/// The warnings in `warns` that `errorWarnings` makes fatal, in the order
/// they were raised.
///
/// `warn_to_error` is `-Werror`/`--warning=error`: it promotes *every*
/// warning, not just this set, which is what upstream's
/// `warningsToError`/`classifyWarnings` does with `optWarningMode`.
#[cfg(feature = "warnings")]
pub fn fatal(warns: &[ScopeWarning], warn_to_error: bool) -> Vec<Named> {
    use agda_driver::interaction::options::warnings::{error_warnings, WarningName};

    let set = error_warnings();
    warns
        .iter()
        .map(named)
        .filter(|n| !UNRELIABLE.contains(&n.name))
        .filter(|n| match WarningName::from_str(n.name) {
            Some(w) => warn_to_error || set.contains(&w),
            // A name with no `WarningName` is not in any set, so it cannot be
            // in `errorWarnings` either; `-Werror` promotes it all the same,
            // because upstream's `-Werror` is about the warning mode and not
            // about the name.  See `unclassified`.
            None => warn_to_error,
        })
        .collect()
}

/// Without the `warnings` feature nothing is promoted, and the pipeline says
/// so in the note it prints.
#[cfg(not(feature = "warnings"))]
pub fn fatal(_warns: &[ScopeWarning], _warn_to_error: bool) -> Vec<Named> {
    Vec::new()
}

/// The warnings whose name this build cannot resolve to a [`WarningName`].
///
/// Not fatal — an unknown name is not evidence of anything — but not silent
/// either: it means the two tables have drifted, which is precisely how a
/// member of `errorWarnings` stops being enforced without anyone noticing.
/// `--dump-ast` prints the count.
///
/// [`WarningName`]: agda_driver::interaction::options::warnings::WarningName
#[cfg(feature = "warnings")]
pub fn unclassified(warns: &[ScopeWarning]) -> Vec<&'static str> {
    use agda_driver::interaction::options::warnings::WarningName;
    warns
        .iter()
        .map(named)
        .filter(|n| WarningName::from_str(n.name).is_none())
        .map(|n| n.name)
        .collect()
}

#[cfg(not(feature = "warnings"))]
pub fn unclassified(_warns: &[ScopeWarning]) -> Vec<&'static str> {
    Vec::new()
}

#[cfg(test)]
#[cfg(feature = "warnings")]
mod tests {
    use agda_driver::interaction::options::warnings::{error_warnings, WarningName};

    /// Every name this crate can produce has to resolve to a `WarningName`,
    /// or the promotion silently does not happen for it.  The names come from
    /// `agda-syntax`; the set comes from `agda-driver`; nothing checks that
    /// they agree except this.
    #[test]
    fn every_declaration_warning_name_is_a_warning_name() {
        // `declarationWarningName'`'s whole range, transcribed from
        // `agda_syntax::concrete::definitions::errors`.
        const NAMES: &[&str] = &[
            "DivergentModalityInClause",
            "EmptyAbstract",
            "EmptyConstructor",
            "EmptyField",
            "EmptyGeneralize",
            "EmptyInstance",
            "EmptyMacro",
            "EmptyMutual",
            "EmptyPrivate",
            "EmptyPostulate",
            "EmptyPrimitive",
            "EmptyPolarityPragma",
            "HiddenGeneralize",
            "InvalidCatchallPragma",
            "InvalidConstructorBlock",
            "InvalidDataOrRecDefParameter",
            "InvalidEtaEqualityPragma",
            "InvalidNoPositivityCheckPragma",
            "InvalidNoUniverseCheckPragma",
            "InvalidTerminationCheckPragma",
            "InvalidCoverageCheckPragma",
            "InvalidTacticAttribute",
            "MisplacedRewrite",
            "MissingDataDeclaration",
            "MissingDefinitions",
            "NotAllowedInMutual",
            "OpenImportPrivate",
            "OpenImportAbstract",
            "PolarityPragmasButNotPostulates",
            "PragmaNoTerminationCheck",
            "PragmaCompiled",
            "SafeFlagInjective",
            "SafeFlagNoCoverageCheck",
            "SafeFlagNoPositivityCheck",
            "SafeFlagNoUniverseCheck",
            "SafeFlagNonTerminating",
            "SafeFlagPolarity",
            "SafeFlagTerminating",
            "ShadowingInTelescope",
            "UnknownFixityInMixfixDecl",
            "UnknownNamesInFixityDecl",
            "UnknownNamesInPolarityPragmas",
            "UselessAbstract",
            "UselessImport",
            "UselessInstance",
            "UselessMacro",
            "UselessPrivate",
        ];
        for n in NAMES {
            assert!(
                WarningName::from_str(n).is_some(),
                "{n} has no WarningName, so errorWarnings cannot see it"
            );
        }
    }

    /// The `WarningName` spellings `ScopeWarning::Useless` is constructed
    /// with in `concrete_to_abstract`.  Two of the three are in
    /// `errorWarnings`, so a typo in either string would turn a fatal error
    /// into nothing at all.
    ///
    /// The constructor's other uses pass free-form English rather than a
    /// name — upstream's `uselessPragma`, whose `UselessPragma` is benign —
    /// and those land in [`unclassified`], which is the conservative answer.
    #[test]
    fn useless_warning_names_resolve_and_two_are_fatal() {
        let set = error_warnings();
        for (n, want_fatal) in [
            ("HiddenNotInArgumentPosition", true),
            ("InstanceNotInArgumentPosition", true),
            ("EmptyWhere", false),
        ] {
            let Some(w) = WarningName::from_str(n) else {
                panic!("{n} has no WarningName");
            };
            assert_eq!(set.contains(&w), want_fatal, "{n}");
        }
    }

    /// The four goldens `docs/SOUNDNESS-AUDIT.md` §4 names as proving this
    /// patch, by the tag their `.err` file carries.
    #[test]
    fn the_audits_proving_goldens_are_in_the_set() {
        let set = error_warnings();
        for n in [
            "MissingDefinitions",
            "NotAllowedInMutual",
            "UnknownNamesInFixityDecl",
            "OverlappingTokensWarning",
            "SafeFlagTerminating",
        ] {
            let w = WarningName::from_str(n).expect(n);
            assert!(set.contains(&w), "{n} is not fatal");
        }
    }

    /// And the ones that must *not* be promoted, or every file with an empty
    /// `where` becomes an error.
    #[test]
    fn benign_warnings_stay_benign() {
        let set = error_warnings();
        for n in ["EmptyWhere", "UselessPrivate", "ShadowingInTelescope", "UnusedImports"] {
            let w = WarningName::from_str(n).expect(n);
            assert!(!set.contains(&w), "{n} should be benign");
        }
    }
}

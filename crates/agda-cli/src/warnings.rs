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
        // `checkAllowedAxiom`'s warning.  An `errorWarnings` member, so the
        // filter below promotes it on the `set.contains` arm with no help
        // from `--safe`: by the time it exists, `--safe` has already been
        // consulted (`concrete_to_abstract::check_allowed_axiom` does not
        // raise it otherwise).  The message is upstream's
        // `"Cannot postulate" <+> prettyTCM x <+> "with safe flag"`.
        ScopeWarning::SafeFlagPostulate(r, x) => Named {
            name: "SafeFlagPostulate",
            range: r.clone(),
            message: format!("Cannot postulate {x} with safe flag"),
        },
        // `warningName (ParseWarning pw) = parseWarningName pw`
        // (`Agda.TypeChecking.Monad.Base`).  `ParseWarning`'s `Display` is
        // upstream's `Pretty ParseWarning`, which prints the body without the
        // range, exactly as the `RANGE: error: [Name]` header wants.
        ScopeWarning::Parse(p) => Named {
            name: p.warning_name(),
            range: p.range(),
            message: p.to_string(),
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

// `HiddenNotInArgumentPosition` and `InstanceNotInArgumentPosition` used to be
// suppressed here by an `UNRELIABLE` list, and are not any more.
//
// Both are in upstream's `errorWarnings`, under the heading "Recoverable
// scope-checking errors" (`Agda.Interaction.Options.Warnings:210-211`), so
// suppressing them was a deliberate unsoundness: this build raised them where
// Agda does not.  `ConcreteToAbstract`'s `Expr::HiddenArg`/`Expr::InstanceArg`
// cases fire on *any* `{…}` the expression translator meets, and the arguments
// of a module application — `open IOTree {R = λ _ → ⊤}` — used to reach them,
// because this port skipped `parseArguments` (`Concrete/Operators.hs:931`),
// whose `go`/`mkArg` is what turns a `C.HiddenArg` into a hidden `NamedArg`.
// Promoting them then cost **32 valid `test/Succeed` files** (23
// `InstanceNotInArgumentPosition`, 9 `HiddenNotInArgumentPosition`).
//
// `to_abstract_module_application` now runs `parseArguments`, and the
// suppression was re-measured rather than deleted on the strength of that.  A
// `--dump-ast` sweep of all 1994 `test/Succeed` cases (432 of which report
// scope warnings at all) finds **zero** raising either name, and of all 1849
// `test/Fail` cases exactly one does — `Issue4880`, whose `.err` is two
// `[HiddenNotInArgumentPosition]` blocks at 7.9-14 and 9.9-14.  So the list
// bought nothing and cost one correct rejection, and it is gone.
//
// What is still missing is the *body*: `ScopeWarning::Useless` carries only a
// range and a name, so the block prints with an empty message where upstream
// prints "`{A}` cannot appear by itself…" (`prettyWarning`, which needs the
// offending expression).  The name and the range are right; the prose is not
// there yet.

/// Which header a warning prints under: `warning'_`
/// (`Agda/TypeChecking/Warnings.hs:117`).
///
/// ```haskell
/// if wn `elem` errorWarnings then "error:" P.<+> P.brackets wref
/// else "warning: -W[no]" <> wref
///   -- Only benign warnings can be deactivated with -WnoXXX.
/// ```
///
/// Membership of `errorWarnings` is the **only** thing that decides it.  In
/// particular `-Werror` does not: a warning promoted by the warning mode is
/// still printed as a warning, and it is the `NonFatalErrors` wrapper around
/// it that makes the run exit 42.  Printing every promoted warning under the
/// `error: [Name]` header — which is what this build did — is why
/// `scripts/score.sh` reported `by warning name 0/28` all session: the 28
/// goldens on the `Fail` side whose only tag is a warning name are keyed on
/// `warning: -W[no]Name`, and `error:` outranks `warning:` in `golden_key`, so
/// the two sides could never agree.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Severity {
    /// In `errorWarnings`: prints `error: [Name]`.
    Error,
    /// Benign, and therefore deactivatable with `-WnoName`: prints
    /// `warning: -W[no]Name`.
    Warning,
}

/// [`Severity`] for one warning name.
///
/// A name with no [`WarningName`] is not in `errorWarnings` — it is not in any
/// set — so it prints as a warning.  See [`unclassified`].
///
/// [`WarningName`]: agda_driver::interaction::options::warnings::WarningName
#[cfg(feature = "warnings")]
#[must_use]
pub fn severity(name: &str) -> Severity {
    use agda_driver::interaction::options::warnings::{error_warnings, WarningName};
    match WarningName::from_str(name) {
        Some(w) if error_warnings().contains(&w) => Severity::Error,
        _ => Severity::Warning,
    }
}

#[cfg(not(feature = "warnings"))]
#[must_use]
pub fn severity(_name: &str) -> Severity {
    Severity::Warning
}

/// One promoted warning, rendered as `agda` renders it: the header
/// [`severity`] chooses, then the body, with nothing between them but a
/// newline.
///
/// Here rather than at the call sites because there are two of them
/// (`crate::pipeline`'s `fatal_warnings` and `with_fatal_warnings`) and they
/// must not drift: a block printed under the wrong header is a golden that can
/// never match, which is exactly the bug this replaced.
#[must_use]
pub fn render(w: &Named) -> String {
    use crate::report::{self, Location};
    let loc = report::src_range(&w.range).map_or(Location::NoRange, Location::Range);
    let head = match severity(w.name) {
        Severity::Error => format!("error: [{}]", w.name),
        Severity::Warning => format!("warning: -W[no]{}", w.name),
    };
    let head = match loc {
        // `Pretty (Range' a)` renders the empty document for `NoRange`, and
        // the header collapses to just the tag.
        Location::NoRange => head,
        loc => format!("{loc}: {head}"),
    };
    if w.message.is_empty() {
        head
    } else {
        format!("{head}\n{}", w.message)
    }
}

/// The warnings in `warns` that this run must treat as errors, in the order
/// they were raised, with duplicates removed.
///
/// Three ways in, all of them upstream's:
///
/// 1. **`errorWarnings`.**  Always fatal, never deactivatable, and printed
///    under the `error:` header.  `getAllWarnings`/`classifyWarnings`.
/// 2. **`-Werror`/`--warning=error`** (`opts.warn_to_error`).  `warnings'`
///    (`Agda/TypeChecking/Warnings.hs:140`) turns an *enabled* warning into a
///    `NonFatalErrors` under it; see the note on the enabled set below.
/// 3. **`--safe`** (`opts.safe`).  `ConcreteToAbstract.niceDecls`
///    (`:1636`) partitions the nicifier's warnings with
///    `unsafeDeclarationWarning` and raises `NonFatalErrors` on the unsafe
///    half — which is why `Fail/Issue586.agda`, whose only option is
///    `--safe`, is a rejection with `PragmaNoTerminationCheck` as its only
///    tag.  This is the one promotion that is *not* about the warning mode,
///    and leaving it out made `--safe` mean nothing for the eight
///    `DeclarationWarning_` constructors upstream calls unsafe.
///
/// # The enabled set
///
/// Upstream's `-Werror` promotes a warning only when its name is in
/// `optWarningMode`'s set, so `-Wall -Werror` and `-Werror` differ.  This port
/// does not thread the set this far — [`crate::options::PragmaOptions`] keeps
/// the two booleans and not the `WarningMode` — so `-Werror` here promotes
/// every warning that was raised, which over-approximates for the four names
/// `usualWarnings` omits (`UnknownFixityInMixfixDecl`, `ShadowingInTelescope`,
/// `UnusedImports`, `UnusedImportsAll`) and for `exactSplitWarnings`.
///
/// Over-approximating is the safe direction here and it is also *free*:
/// `-W` is `Effect::Unhonoured(Stage::TypeCheck)` (see `crate::options`), so a
/// file that reaches the end of scope checking under `-Werror` without being
/// rejected meets the gate and exits 86 regardless.  The promotion can turn an
/// 86 into a 42; it can never turn one into a 0.  Thread the set before
/// removing that gate.
///
/// # Deduplication
///
/// Upstream's warning sink is a **set**: `addWarning` is
/// `stTCWarnings `modifyTCLens` Set.insert tcwarn`
/// (`Agda/TypeChecking/Warnings.hs:85`), so raising the same warning twice
/// prints it once.  [`ScopeM::warn`] pushes to a `Vec`, and it does raise some
/// twice — a warning from inside a record field's *type* comes out once per
/// scope-checking pass over the record, which `--dump-ast` on
/// `record R : Set₁ where field g : {T}` reports as two.  Left alone that is a
/// doubled block in a `.err` transcript.
///
/// This is deduplicated **here**, at the reporting boundary, and not by giving
/// `ScopeM::warn` a `contains()` guard:
///
/// * the guard would run a derived `PartialEq` over a boxed
///   `DeclarationWarning` once per already-collected warning, on a list whose
///   length is user-controlled — `Issue3983` alone raises twelve.  Here `n` is
///   the number of *fatal* warnings in a file that is about to be rejected,
///   which is a handful, and the comparison is over three small rendered
///   fields rather than a syntax tree;
/// * a `BTreeSet` in the sink would reorder the report, as upstream's does.
///   Keeping first-occurrence order changes nothing about the order.
///
/// The key is the rendered triple — name, range, message — because that is
/// exactly what distinguishes two blocks of output: two warnings that agree on
/// all three print identical text, so dropping the second cannot lose
/// information.  It is *weaker* than upstream's `Ord TCWarning`, which also
/// compares the payload; the direction of the difference is that we may merge
/// two warnings upstream would print twice, and that can only happen when the
/// two are indistinguishable in print.
///
/// # Deviation from the Haskell original
///
/// Upstream's set is ordered by `Ord TCWarning`, so its report is in that
/// order and not in the order the warnings were raised.  This one is in the
/// order they were raised, which is *not* source order either: the nicifier
/// walks declaration groups, so `Fail/Issue3983` reports lines 14, 20, 26, 37,
/// 43, 49 and only then 8, 31, 55, 61, 68, 73.  Port `Ord TCWarning` before
/// trusting the *order* of a multi-warning golden; only the content and the
/// count are matched here.
///
/// Measured, so that the next reader does not have to: over all 1849
/// `~/agda/test/Fail` cases this dedup removes **nothing** — every repeat
/// there (`Issue3983` x12, `Issue2880` x3, `Issue2250-2` x3, `Issue5558` x2,
/// `ModuleInMutual` x2, `Issue4880` x2) is at a distinct range.  The path it
/// does fire on is the record one above, which only became reachable when
/// `HiddenNotInArgumentPosition` stopped being suppressed.
///
/// [`ScopeM::warn`]: agda_syntax::scope::monad::ScopeM::warn
/// `optWarningMode`: `defaultWarningMode` with every `-W` argument the run was
/// given folded over it by `warningModeUpdate`, in order.
///
/// That is upstream's own definition (`Interaction/Options/Base.hs`'s
/// `warningModeFlag`), so this and the `WarningMode` the driver's own option
/// parser builds agree by construction — the only reason it is rebuilt here is
/// that [`crate::options::PragmaOptions`] is the `compat` struct, which may
/// not name `WarningName`.  An argument `warningModeUpdate` rejects (a
/// misspelled name, `-Wnoerror` written as `-Wno` + `error`) leaves the mode
/// alone, which is the conservative direction: the warning stays enabled and
/// therefore stays promotable.
#[cfg(feature = "warnings")]
#[must_use]
pub fn warning_mode(
    opts: &crate::options::PragmaOptions,
) -> agda_driver::interaction::options::warnings::WarningMode {
    use agda_driver::interaction::options::warnings::{warning_mode_update, WarningMode};
    let mut m = WarningMode::default_mode();
    for w in &opts.warning_words {
        if let Ok(f) = warning_mode_update(w) {
            m = f(m);
        }
    }
    m
}

#[cfg(feature = "warnings")]
pub fn fatal(warns: &[ScopeWarning], opts: &crate::options::PragmaOptions) -> Vec<Named> {
    use agda_driver::interaction::options::warnings::{error_warnings, WarningName};

    let set = error_warnings();
    let mode = warning_mode(opts);
    let mut seen: Vec<(&'static str, Range, String)> = Vec::new();
    warns
        .iter()
        .filter(|w| {
            // `niceDecls`' `partition unsafeDeclarationWarning`.  Only the
            // *nicifier*'s warnings have the predicate — it is a method on
            // `DeclarationWarning'` and on nothing else — so only they can be
            // promoted this way, which is exactly upstream's scope.
            let unsafe_under_safe = opts.safe
                && match w {
                    ScopeWarning::Nicifier(d) => d.is_unsafe(),
                    _ => false,
                };
            let n = WarningName::from_str(named(w).name);
            unsafe_under_safe
                // `warnings'`: `if wError && enabled`.  The `enabled` half is
                // not decoration — `Fail/OpaqueUseless.agda` is
                // `--warning=error -WnoNotAffectedByOpaque`, and without it the
                // disabled warning fires first and the golden's
                // `UselessOpaque` never gets a chance.  A name with no
                // `WarningName` is in no set, so it is not enabled either;
                // `unclassified` reports it rather than this promoting it.
                || (opts.warn_to_error && n.is_some_and(|w| mode.contains(w)))
                // `errorWarnings`, the always-fatal set, which `-WnoX` cannot
                // touch (`Options/Warnings.hs:133` refuses to try).
                || n.is_some_and(|w| set.contains(&w))
        })
        .map(named)
        // `Set.insert`: keep the first of any set of indistinguishable ones.
        .filter(|n| {
            let key = (n.name, n.range.clone(), n.message.clone());
            if seen.contains(&key) {
                false
            } else {
                seen.push(key);
                true
            }
        })
        .collect()
}

/// Without the `warnings` feature nothing is promoted, and the pipeline says
/// so in the note it prints.
#[cfg(not(feature = "warnings"))]
pub fn fatal(_warns: &[ScopeWarning], _opts: &crate::options::PragmaOptions) -> Vec<Named> {
    Vec::new()
}

/// `delimiter` (`Agda.Utils.String`): four em-dashes, the title, then enough
/// em-dashes to bring the whole thing to 60 columns.
///
/// ```haskell
/// delimiter s = concat [ replicate 4 '\x2014', " ", s, " "
///                      , replicate (54 - length s) '\x2014' ]
/// ```
#[must_use]
fn delimiter(s: &str) -> String {
    let pad = 54usize.saturating_sub(s.chars().count());
    format!("{} {s} {}", "\u{2014}".repeat(4), "\u{2014}".repeat(pad))
}

/// The benign warnings a *successful* run reports, appended to its stdout.
///
/// `Agda.Main.checkFile` ends in
///
/// ```haskell
/// printAccumulatedWarnings
/// ```
///
/// and `Agda.Interaction.Imports.reportWarningsForModule` has already printed
/// the same warnings once as the module finished, so a file that type-checks
/// with warnings prints each of them **twice**, with
/// `delimiter "All done; warnings encountered"` between the two blocks.  That
/// is the shape every one of the 160 `test/Succeed/*.warn` goldens has, and
/// `scripts/score.sh` compares our whole stdout against it word for word — so
/// this is not a cosmetic addition: without it *no* `.warn` case can be
/// credited, whatever the type checker does, and the `Succeed` row was
/// `99/2002` with `160 of them have a .warn golden; 0 matched it`.
///
/// # Which warnings
///
/// The ones in the *enabled* set (`optWarningMode`'s `warningSet`), which here
/// is exactly `usualWarnings` — not as an approximation but as a fact about
/// when this function runs.  `-W` in any spelling stops the run before it can
/// succeed: `--warning=…` is `Effect::Unhonoured(Stage::TypeCheck)` and
/// `-Werror` is not a `--` word, so `crate::pragma` records it as a dropped
/// pragma word; either way the run exits 86 rather than 0.  So an `Outcome::Ok`
/// implies no `-W` was given, and the set is the default one.  If `-W` is ever
/// promoted to `Effect::Honoured`, thread the real set in here.
///
/// That filter is what makes this safe to add.  Of the 110 `test/Succeed`
/// cases this build exits 0 on, 28 raise a scope warning; **23** of them raise
/// `UnknownFixityInMixfixDecl`, which `usualWarnings` deliberately omits
/// (`Options/Warnings.hs:225`) and which none of their goldens mentions.
/// Printing it would have turned 23 passes into failures, because
/// `mkSucceedTest` fails a run that prints a warning with no `.warn` beside
/// it.  The remaining five — `Issue1886-relevance`, `Issue1886-type`,
/// `Issue8206` (`InvalidDataOrRecDefParameter`), `Issue3306`
/// (`HiddenGeneralize`) and `Issue3361` (`EmptyGeneralize`) — all have a
/// `.warn` golden naming exactly that warning.
///
/// # Deviation from the Haskell original
///
/// Upstream's second block is `Set.toAscList` of `Ord TCWarning`, and the
/// first is source order within the module; this prints both in the order the
/// warnings were raised.  The two agree whenever there is one warning, which
/// is every case this currently credits.  See [`fatal`]'s note on ordering.
///
/// Only *scope* warnings are reported.  The type checker's own sink
/// (`TCState::warnings`) is not read here, so nothing it records can change
/// the stdout of a run that already exits 0 — which is why this cannot regress
/// a passing case by a route the measurement above did not cover.
#[cfg(feature = "warnings")]
pub fn on_success(
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    out: crate::pipeline::Outcome,
) -> crate::pipeline::Outcome {
    use agda_driver::interaction::options::warnings::{usual_warnings, WarningName};

    let crate::pipeline::Outcome::Ok { stdout } = out else {
        return out;
    };
    let enabled = usual_warnings();
    let mut seen: Vec<(&'static str, Range, String)> = Vec::new();
    let blocks: Vec<String> = parse
        .iter()
        .chain(warns.iter())
        .map(named)
        // A name with no `WarningName` is in no set, so it is not enabled.
        // `unclassified` is what reports that the tables have drifted.
        .filter(|n| WarningName::from_str(n.name).is_some_and(|w| enabled.contains(&w)))
        // `Set.insert`, as in `fatal`.
        .filter(|n| {
            let key = (n.name, n.range.clone(), n.message.clone());
            if seen.contains(&key) {
                false
            } else {
                seen.push(key);
                true
            }
        })
        .map(|n| render(&n))
        .collect();
    if blocks.is_empty() {
        return crate::pipeline::Outcome::Ok { stdout };
    }
    let body = blocks.join("\n\n");
    crate::pipeline::Outcome::Ok {
        stdout: format!(
            "{stdout}\n{body}\n\n{}\n\n{body}\n",
            delimiter("All done; warnings encountered")
        ),
    }
}

#[cfg(not(feature = "warnings"))]
pub fn on_success(
    _parse: &[ScopeWarning],
    _warns: &[ScopeWarning],
    out: crate::pipeline::Outcome,
) -> crate::pipeline::Outcome {
    out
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
    use super::*;
    use agda_driver::interaction::options::warnings::{error_warnings, WarningName};

    /// A one-interval range in a registered file, so that `Named::range`
    /// round-trips and two warnings can be given the *same* range.
    fn at(start: u32, end: u32) -> Range {
        use agda_syntax::position::{Interval, Position, RangeFile, SrcFile};
        let f = SrcFile::register(RangeFile {
            path: agda_utils::AbsolutePath::new("/tmp/warnings-test.agda").expect("absolute"),
            name: None,
        });
        Range::interval(
            f,
            Interval::new(Position::new(start, 1, start), Position::new(end, 1, end)),
        )
    }

    fn overlapping(r: Range) -> ScopeWarning {
        use agda_syntax::parser::monad::ParseWarning;
        ScopeWarning::Parse(Box::new(ParseWarning::OverlappingTokensWarning { range: r }))
    }

    /// No `--safe`, no `-Werror`: only `errorWarnings` is fatal.
    fn plain() -> crate::options::PragmaOptions {
        crate::options::PragmaOptions::default()
    }

    /// `{-# OPTIONS --safe #-}`.
    fn safe() -> crate::options::PragmaOptions {
        crate::options::PragmaOptions {
            safe: true,
            ..plain()
        }
    }

    /// One nicifier warning, of a constructor whose payload is a bare range.
    fn nicifier(
        w: agda_syntax::concrete::definitions::errors::DeclarationWarning_,
    ) -> ScopeWarning {
        use agda_syntax::concrete::definitions::errors::DeclarationWarning;
        ScopeWarning::Nicifier(Box::new(DeclarationWarning::new(w)))
    }

    /// `delimiter` (`Agda.Utils.String`), which upstream's own doctest pins:
    ///
    /// ```haskell
    /// >>> putStrLn $ delimiter "Title"
    /// ———— Title —————————————————————————————————————————————————
    /// ```
    ///
    /// The count matters: it is one *word* in `scripts/score.sh`'s
    /// whitespace-insensitive comparison, so a run of the wrong length fails
    /// every `.warn` golden with no other symptom.
    #[test]
    fn the_delimiter_is_upstreams() {
        assert_eq!(
            delimiter("Title"),
            "———— Title —————————————————————————————————————————————————"
        );
        assert_eq!(
            delimiter("All done; warnings encountered"),
            "———— All done; warnings encountered ————————————————————————"
        );
    }

    /// `warning'_` (`Warnings.hs:117`): `errorWarnings` picks the header, and
    /// nothing else does.  The whole `by warning name 0/28` was this.
    #[test]
    fn the_header_follows_error_warnings_and_not_the_mode() {
        assert_eq!(severity("OverlappingTokensWarning"), Severity::Error);
        assert_eq!(severity("UselessAbstract"), Severity::Warning);
        // Not a `WarningName` at all, so not in `errorWarnings` either.
        assert_eq!(severity("NoSuchWarningEver"), Severity::Warning);

        let e = render(&named(&overlapping(at(3, 9))));
        assert!(
            e.contains(": error: [OverlappingTokensWarning]"),
            "an errorWarnings member prints as an error: {e}"
        );
        let w = render(&Named {
            name: "UselessAbstract",
            range: at(3, 9),
            message: "body".to_owned(),
        });
        assert!(
            w.contains(": warning: -W[no]UselessAbstract\nbody"),
            "a benign warning prints as a warning: {w}"
        );
    }

    /// `niceDecls`' `partition unsafeDeclarationWarning`
    /// (`ConcreteToAbstract.hs:1638`).  `Fail/Issue586.agda`'s only option is
    /// `--safe` and its only tag is `PragmaNoTerminationCheck`, which is in no
    /// warning set at all — so without this arm the file is accepted.
    #[test]
    fn safe_promotes_the_unsafe_nicifier_warnings_and_only_those() {
        use agda_syntax::concrete::definitions::errors::DeclarationWarning_ as W;
        let unsafe_one = nicifier(W::PragmaNoTerminationCheck(at(3, 9)));
        let safe_one = nicifier(W::InvalidTerminationCheckPragma(at(3, 9)));

        assert!(fatal(std::slice::from_ref(&unsafe_one), &plain()).is_empty());
        assert!(fatal(std::slice::from_ref(&safe_one), &plain()).is_empty());

        let f = fatal(&[unsafe_one, safe_one], &safe());
        assert_eq!(f.len(), 1, "only the unsafe half is promoted");
        assert_eq!(f[0].name, "PragmaNoTerminationCheck");
        assert_eq!(
            severity(f[0].name),
            Severity::Warning,
            "promoted by --safe, but still printed as a warning"
        );
    }

    /// `-Werror` promotes an *enabled* warning, and `-WnoX` is what makes `X`
    /// not one.
    ///
    /// `Fail/OpaqueUseless.agda` is `--warning=error -WnoNotAffectedByOpaque`
    /// and its golden's only tag is `UselessOpaque`: both warnings are raised,
    /// and it is the `-Wno` that decides which one is the rejection.  With the
    /// set ignored the first one wins and the golden can never match.
    #[test]
    fn wno_takes_a_warning_out_of_werrors_reach() {
        use agda_syntax::concrete::definitions::errors::DeclarationWarning_ as W;
        let w = nicifier(W::UselessAbstract(<agda_syntax::common::KwRange as agda_syntax::common::Null>::empty()));

        let werror = crate::options::PragmaOptions {
            warn_to_error: true,
            warning_words: vec!["error".to_owned()],
            ..plain()
        };
        assert_eq!(fatal(std::slice::from_ref(&w), &werror).len(), 1);

        let mut off = werror.clone();
        off.warning_words.push("noUselessAbstract".to_owned());
        assert!(
            fatal(std::slice::from_ref(&w), &off).is_empty(),
            "-WnoUselessAbstract takes it out of the enabled set"
        );
        assert!(warning_mode(&off).warn_to_error, "and leaves -Werror alone");

        // `-Wno` on an `errorWarnings` member is refused by
        // `warningModeUpdate`, so the set is unchanged and the warning stays
        // fatal whatever the mode says.
        let mut cannot = plain();
        cannot.warning_words = vec!["noOverlappingTokensWarning".to_owned()];
        assert_eq!(fatal(&[overlapping(at(3, 9))], &cannot).len(), 1);
    }

    /// The success path prints an *enabled* warning twice, around the banner,
    /// and says nothing about a disabled one.
    ///
    /// `UnknownFixityInMixfixDecl` is the one that matters: 23 of the 110
    /// `test/Succeed` cases this build exits 0 on raise it, none of them has a
    /// `.warn` golden, and `usualWarnings` omits it — so printing it would
    /// turn 23 passes into failures.
    #[test]
    fn only_enabled_warnings_reach_a_successful_runs_stdout() {
        use agda_syntax::concrete::definitions::errors::DeclarationWarning_ as W;
        use crate::pipeline::Outcome;

        let quiet = on_success(
            &[],
            &[nicifier(W::UnknownFixityInMixfixDecl(
                agda_syntax::concrete::Set1::singleton(
                    agda_syntax::concrete::name::simple_name("x"),
                ),
            ))],
            Outcome::Ok {
                stdout: String::new(),
            },
        );
        let Outcome::Ok { stdout } = quiet else {
            panic!("still a success")
        };
        assert_eq!(stdout, "", "usualWarnings omits UnknownFixityInMixfixDecl");

        let loud = on_success(
            &[],
            &[nicifier(W::EmptyGeneralize(
                <agda_syntax::common::KwRange as agda_syntax::common::Null>::empty(),
            ))],
            Outcome::Ok {
                stdout: String::new(),
            },
        );
        let Outcome::Ok { stdout } = loud else {
            panic!("still a success")
        };
        assert_eq!(
            stdout.matches("warning: -W[no]EmptyGeneralize").count(),
            2,
            "reportWarningsForModule and printAccumulatedWarnings both print it: {stdout}"
        );
        assert!(stdout.contains("———— All done; warnings encountered ————————————————————————"));
    }

    /// `Warning.ParseWarning` reaches `errorWarnings` through
    /// `parseWarningName`.  Before this arm existed, `ParseWarning` had no
    /// consumer outside `agda-syntax` at all, and `OverlappingTokensWarning`
    /// — which *is* in the set — could be detected and never reported.
    #[test]
    fn a_parse_warning_is_named_located_and_promoted() {
        let w = overlapping(at(3, 9));
        let n = named(&w);
        assert_eq!(n.name, "OverlappingTokensWarning");
        assert_eq!(n.range, at(3, 9));
        assert_eq!(
            n.message,
            "Multi-line comment spans one or more literate text blocks."
        );
        assert_eq!(fatal(std::slice::from_ref(&w), &plain()).len(), 1);
    }

    /// `Set.insert` (`Agda/TypeChecking/Warnings.hs:85`): the same warning
    /// raised twice is reported once.  The record scope-checker does raise
    /// warnings from a field's type twice, so this is not hypothetical.
    #[test]
    fn an_identical_warning_raised_twice_is_reported_once() {
        let ws = vec![overlapping(at(3, 9)), overlapping(at(3, 9))];
        assert_eq!(fatal(&ws, &plain()).len(), 1);
    }

    /// And two warnings that differ only in *where* they are stay two: the
    /// dedup key is the whole rendered block, not the name.  Both goldens for
    /// `MdSpanningComment` are `OverlappingTokensWarning`.
    #[test]
    fn two_warnings_at_different_ranges_both_survive() {
        let ws = vec![overlapping(at(3, 9)), overlapping(at(20, 40))];
        let f = fatal(&ws, &plain());
        assert_eq!(f.len(), 2);
        assert_eq!(f[0].range, at(3, 9));
        assert_eq!(f[1].range, at(20, 40), "first-occurrence order is kept");
    }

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

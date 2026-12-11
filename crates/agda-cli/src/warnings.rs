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
//! case, as a warning that nothing reads.  A soundness audit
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

thread_local! {
    /// Each file of the load with the hash of the module it holds
    /// (`moduleNameId`), which `Ord RangeFile` compares.
    static FILE_IDS: std::cell::RefCell<Vec<(agda_utils::AbsolutePath, u64)>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Record the load's files for [`cmp_blocks`].
pub fn set_file_ids(ids: Vec<(agda_utils::AbsolutePath, u64)>) {
    FILE_IDS.with(|t| *t.borrow_mut() = ids);
}

/// `f` with the files [`file_key`] knows extended by `ids`, as they were
/// afterwards.
pub fn with_file_ids<T>(ids: Vec<(agda_utils::AbsolutePath, u64)>, f: impl FnOnce() -> T) -> T {
    let saved = FILE_IDS.with(|t| {
        let mut t = t.borrow_mut();
        let saved = t.clone();
        t.extend(ids);
        saved
    });
    let out = f();
    FILE_IDS.with(|t| *t.borrow_mut() = saved);
    out
}

/// One warning, reduced to what deciding its fate needs: upstream's name for
/// it, where it was raised, and how it prints.
#[derive(Clone)]
pub struct Named {
    /// `warningName`: the `-W` spelling, which is also the tag `test/Fail`'s
    /// goldens carry in `error: [...]`.
    pub name: &'static str,
    pub range: Range,
    /// The rendered body, where the port has a `Pretty` instance for it.
    /// Empty when it does not, which is the honest answer: see
    /// [`crate::pipeline::Checked::warnings`].
    pub message: String,
    /// `prettyTCM c`, the third document `warning'_` renders: the
    /// `when scope checking the declaration …` block for the `envCall` that
    /// was live at the raise point.
    ///
    /// `None` when no frame was live — which is upstream's answer too for
    /// every nicifier warning — and, for the type checker's sink, when the
    /// port has no printer for the frame.  It is never reconstructed after the
    /// fact; see [`agda_syntax::scope::monad::ScopeM::warn`].
    pub context: Option<String>,
    /// `agda_tc::monad::state::TCWarning::deferred`: raised, but its text
    /// was not rendered.  Counted wherever a warning's *name* decides
    /// something; never printed by [`on_success`].
    pub deferred: bool,
}

/// The type checker's own sink, brought to the same boundary.
///
/// # What this is, and what it deliberately is not
///
/// [`agda_tc::monad::state::TCWarning`] is upstream's `TCWarning` minus one
/// document.  `warning'_` (`Agda/TypeChecking/Warnings.hs:112-123`) renders
/// three:
///
/// ```haskell
/// p <- vcat
///   [ pure $ P.hsep [ range, header ]   -- this is `render` below
///   , prettyWarning w                   -- this is `TCWarning::message`
///   , prettyTCM c                       -- `envCall`: NOT PORTED
///   ]
/// ```
///
/// The third is the `when checking that the clause … has type …` trailer, and
/// `agda_tc` has no `Pretty` for [`Call`] — `Call::CheckClause(QNameId, u32)`
/// carries a name and a clause *index*, where upstream's `CheckClause` carries
/// the type and the concrete clause.  So the trailer is not printed at all,
/// for the reason [`crate::report::Diagnostic::with_context`] spells out: an
/// outer frame presented where the reader expects the inner one sends the
/// reader to the wrong line.
///
/// The cost is measured, not guessed.  Of the 160 `test/Succeed/*.warn`
/// goldens, **109 contain a `when …` trailer** and cannot match until [`Call`]
/// has a printer; the other 51 can, and 9 of those already do.  Every
/// currently-reachable type-checker warning is in the first group, so this
/// function credits **no** new golden today — what it does is stop the sink
/// from being unreadable, which is the thing that made the row impossible
/// rather than merely hard.
///
/// [`Call`]: agda_tc::monad::base::Call
#[cfg(feature = "typecheck")]
pub fn named_tc(
    side: &agda_tc::monad::state::SideTables,
    w: &agda_tc::monad::state::TCWarning,
) -> Named {
    Named {
        deferred: w.deferred,
        name: w.name,
        range: side.range(w.range).clone(),
        message: w.message.to_string(),
        // `agda_tc` has no `Pretty` for `Call`; see this function's note.
        // A raise site that knows its frame exactly supplies it rendered.
        context: w.context.as_deref().map(str::to_owned),
    }
}

/// Name, locate and render one collected warning.
///
/// `ScopeWarning` is this build's `TCWarning`: four of its five constructors
/// wrap a type that already knows its own upstream name, and the fifth
/// (`Useless`) carries the name directly because its payload is nothing but a
/// range.
pub fn named(w: &ScopeWarning) -> Named {
    match w {
        // `Closure Warning`: the inner warning names, locates and renders
        // itself exactly as it would bare, and the frame becomes the third
        // document.  The recursion is one step — `ScopeM::warn` is the only
        // constructor of this variant and never wraps a wrapped warning.
        ScopeWarning::InCall(inner, call) => Named {
            deferred: false,
            context: Some(call.to_string()),
            ..named(inner)
        },
        ScopeWarning::ShadowingInTelescope(xs) => Named {
            deferred: false,
            name: "ShadowingInTelescope",
            // `ShadowingInTelescope ns -> getRange ns`
            // (`Concrete/Definitions/Errors.hs:413`): the range of the whole
            // list of pairs, i.e. every name and every occurrence fused.
            range: agda_syntax::position::fuse_ranges(xs.iter().flat_map(|(x, rs)| {
                std::iter::once(x.range()).chain(rs.iter().cloned())
            })),
            // `Errors.hs:615-618`:
            //   fwords "Shadowing in telescope, repeated variable names:"
            //   <?> fsep (fmap (pretty . fst) nrs)
            message: std::iter::once(
                "Shadowing in telescope, repeated variable names:".to_owned(),
            )
            .chain(xs.iter().map(|(x, _)| x.to_string()))
            .collect::<Vec<_>>()
            .join(" "),
            context: None,
        },
        ScopeWarning::ImportDirective(p) => {
            let (name, range, message) = import_directive_rendered(p);
            Named {
               deferred: false,
                name,
                range,
                message,
                context: None,
            }
        }
        ScopeWarning::Fixity(f) => {
            let (name, range) = fixity_named(f);
            Named {
               deferred: false,
                name,
                range,
                message: fixity_message(f),
                context: None,
            }
        }
        // The one with a `Pretty` instance, and the one that matters most:
        // every `MissingDefinitions`, `NotAllowedInMutual` and `SafeFlag*`
        // arrives this way.
        ScopeWarning::Nicifier(d) => Named {
            deferred: false,
            name: d.name(),
            range: d.range(),
            message: d.to_string(),
            context: None,
        },
        ScopeWarning::Useless(r, name) => Named {
            deferred: false,
            name,
            range: r.clone(),
            // `fsep . pwords` for all but `UselessOpaque`, a plain `text`.
            message: match *name {
                "UselessOpaque" => useless_message(name).to_owned(),
                _ => agda_syntax::common::pretty::render(&agda_syntax::common::pretty::fsep(
                    agda_syntax::common::pretty::pwords(useless_message(name)),
                )),
            },
            context: None,
        },
        ScopeWarning::Rendered(r, name, message) | ScopeWarning::RenderedDeadcode(r, name, message, _) => Named {
            deferred: false,
            name,
            range: r.clone(),
            message: message.to_string(),
            context: None,
        },
        // `checkAllowedAxiom`'s warning.  An `errorWarnings` member, so the
        // filter below promotes it on the `set.contains` arm with no help
        // from `--safe`: by the time it exists, `--safe` has already been
        // consulted (`concrete_to_abstract::check_allowed_axiom` does not
        // raise it otherwise).  The message is upstream's
        // `"Cannot postulate" <+> prettyTCM x <+> "with safe flag"`.
        ScopeWarning::SafeFlagPostulate(r, x) => Named {
            deferred: false,
            name: "SafeFlagPostulate",
            range: r.clone(),
            message: format!("Cannot postulate {x} with safe flag"),
            context: None,
        },
        // `warningName (ParseWarning pw) = parseWarningName pw`
        // (`Agda.TypeChecking.Monad.Base`).  `ParseWarning`'s `Display` is
        // upstream's `Pretty ParseWarning`, which prints the body without the
        // range, exactly as the `RANGE: error: [Name]` header wants.
        ScopeWarning::Parse(p) => Named {
            deferred: false,
            name: p.warning_name(),
            range: p.range(),
            message: p.to_string(),
            context: None,
        },
    }
}

/// `prettyWarning`, for the [`ScopeWarning::Useless`] names whose upstream
/// rendering is a **constant string**.
///
/// # Why this is a table and not a method on the payload
///
/// `ScopeWarning::Useless` carries a range and a name and nothing else, which
/// is enough for exactly the constructors upstream's `prettyWarning` renders
/// without looking at a payload.  Every line below is transcribed from
/// `Agda/TypeChecking/Pretty/Warning.hs` with its line number, and the
/// backquote-apostrophe pairs are upstream's — `Utils.cleanOutput` normalises
/// both to `'`, which is why the goldens show straight quotes.
///
/// # The names deliberately left empty, and why fabricating them would be worse
///
/// Two `Useless` names have a payload upstream and none here
/// (`HiddenNotInArgumentPosition` / `InstanceNotInArgumentPosition`, which
/// print the offending expression, are `ScopeWarning::Rendered` now):
///
/// * `NotInScope` prints the names and their ranges — `Succeed/Issue4026.warn`
///   is `Not in scope:\n  myNat\n  at Issue4026.agda:1.17-22`;
/// * `PragmaCompileWrongName` prints the name the pragma named.
///
/// A plausible constant for any of those would be a sentence about a program
/// this build did not look at, and `scripts/score.sh` compares transcripts —
/// so it could *credit* a case while saying something false.  The empty string
/// prints the header alone, which is visibly incomplete rather than
/// confidently wrong.  Give `ScopeWarning::Useless` a payload before filling
/// these in.
fn useless_message(name: &str) -> &'static str {
    match name {
        // `Warning.hs:242`
        "EmptyWhere" => "Empty `where' block (ignored)",
        // `Warning.hs:240`
        "EmptyRewritePragma" => "Empty REWRITE pragma",
        // `Warning.hs:726-727`
        "AbstractInLetBindings" => "Abstract definitions are not allowed in let bindings.",
        "MacroInLetBindings" => "Macros can not be defined in let bindings.",
        // `Warning.hs:718`, `fwords`
        "NotAffectedByOpaque" => {
            "Only function definitions can be marked opaque. \
             This definition will be treated as transparent."
        }
        // `Warning.hs:729`
        "UselessOpaque" => "This `opaque` block has no effect.",
        _ => "",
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

/// Name, range and body for an [`ImportDirectiveProblem`] that still reaches
/// the reporting boundary as one.
///
/// `ModuleDoesntExport`, `DuplicateUsing`, `UselessHiding` and
/// `ClashesViaRenaming` no longer do: `apply_import_directive_m` raises them
/// already rendered, at the range upstream's `warning` reads (`eRange`, or the
/// directive's own `rng` under `setCurrentRange` for `ModuleDoesntExport`,
/// `Scope/Monad.hs:923`), with their bodies (`Pretty/Warning.hs:272`, `:293`,
/// `:377`, `:389`) and the ranges their deadcode highlighting covers
/// ([`ScopeWarning::RenderedDeadcode`]).  `RepeatedNamesInImportDirective` and
/// `DuplicateImports` are never warnings (both are `typeError` upstream and
/// `ScopeError::BadImportDirective` here).
///
/// `FixityInRenamingModule` is complete here because its payload carries
/// what it needs: `checkNoFixityInRenamingModule` collects the ranges of the
/// offending fixity annotations, and its body is constant
/// (`Pretty/Warning.hs:391`: `fsep $ pwords "Modules do not have fixity"`).
/// Anything else prints its header alone, with no range: an empty body is
/// visibly short where a guessed one could be wrong.
///
/// [`ScopeWarning::RenderedDeadcode`]: agda_syntax::scope::monad::ScopeWarning::RenderedDeadcode
fn import_directive_rendered(
    p: &agda_syntax::scope::base::ImportDirectiveProblem,
) -> (&'static str, Range, String) {
    use agda_syntax::scope::base::ImportDirectiveProblem as P;
    match p {
        P::FixityInRenamingModule(rs) => (
            "FixityInRenamingModule",
            agda_syntax::position::fuse_ranges(rs.iter().cloned()),
            "Modules do not have fixity".to_owned(),
        ),
        p => (import_directive_name(p), Range::None, String::new()),
    }
}

/// The same for `computeFixitiesAndPolarities`' warnings, with the range
/// `range_of_names` gives them: the span of the names complained about, which
/// is where the goldens point.
/// `prettyWarning (NicifierIssue w)` for the fixity warnings: upstream these
/// *are* `DeclarationWarning'` constructors (`Concrete/Definitions/Errors.hs`,
/// printed at `:489-505` and `:558`), raised through `MonadFixityError`; this
/// port gives them their own enum, so they are mapped back onto
/// `DeclarationWarning_` and printed by its `Pretty` instance.
fn fixity_message(f: &agda_syntax::concrete::fixity::FixityWarning) -> String {
    use agda_syntax::concrete::definitions::errors::DeclarationWarning_ as D;
    use agda_syntax::concrete::fixity::FixityWarning as F;
    let d = match f.clone() {
        F::UnknownNamesInFixityDecl(xs) => D::UnknownNamesInFixityDecl(xs),
        F::UnknownNamesInPolarityPragmas(xs) => D::UnknownNamesInPolarityPragmas(xs),
        F::UnknownFixityInMixfixDecl(xs) => D::UnknownFixityInMixfixDecl(xs),
        F::PolarityPragmasButNotPostulates(xs) => D::PolarityPragmasButNotPostulates(xs),
        F::EmptyPolarityPragma(r) => D::EmptyPolarityPragma(r),
    };
    d.to_string()
}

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
// Both are raised as `ScopeWarning::Rendered` under their `ScopeCheckExpr`
// frame, with the body `prettyWarning` prints ("`{A}` cannot appear by
// itself…", `Warning.hs:731-737`).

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
/// `onlyShowIfUnsolved` (`TypeChecking/Warnings.hs`): `InversionDepthReached`
/// and nothing else.
#[must_use]
pub fn only_show_if_unsolved(name: &str) -> bool {
    name == "InversionDepthReached"
}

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
        Location::NoRange | Location::Absent => head,
        loc => format!("{loc}: {head}"),
    };
    // `vcat [header, prettyWarning w, prettyTCM c]`.  `vcat` drops empty
    // documents, so a warning with no body puts its frame straight under the
    // header and one with neither prints the header alone.
    let mut out = head;
    for doc in [Some(&w.message), w.context.as_ref()].into_iter().flatten() {
        if !doc.is_empty() {
            out.push('\n');
            out.push_str(doc);
        }
    }
    out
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
    let mut seen: Vec<(&'static str, Range, String, Option<String>)> = Vec::new();
    warns
        .iter()
        .filter(|w| {
            // `niceDecls`' `partition unsafeDeclarationWarning`.  Only the
            // *nicifier*'s warnings have the predicate — it is a method on
            // `DeclarationWarning'` and on nothing else — so only they can be
            // promoted this way, which is exactly upstream's scope.
            //
            // Through `inner()`, which is not optional: a warning raised
            // inside a declaration bracket is a `ScopeWarning::InCall` around
            // the nicifier warning, and a bare match would stop promoting it
            // under `--safe` — a wrong accept, silently.
            let unsafe_under_safe = opts.safe
                && match w.inner() {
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
            let key = (n.name, n.range.clone(), n.message.clone(), n.context.clone());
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
pub fn delimiter(s: &str) -> String {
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
/// The ones in the *enabled* set (`optWarningMode`'s `warningSet`), which is
/// [`warning_mode`] of `opts`: `usualWarnings` folded with every `-W` word.
/// It used to be `usualWarnings` outright, on the grounds that any `-W` made
/// the run exit 86; a pragma's `-W` is now honoured when the run ends without
/// `-Werror` (see `crate::pragma::read`), so `-WUnknownFixityInMixfixDecl`
/// must make that warning print, as it does upstream.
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
/// # Order
///
/// Both blocks are `Set.toAscList` of `Ord TCWarning` upstream
/// (`reportWarningsForModule` and `printAccumulatedWarnings`), so both are
/// sorted here by range and then by rendered text.  [`fatal`] still reports in
/// raise order; see its note.
///
/// # Deviation from the Haskell original
///
/// Only this module's warnings are printed.  Upstream's first block also
/// carries every *imported* module's own report, printed as each one is
/// checked (`test/Succeed/WarningOnUsage2`, `ImportWarnings`).
///
/// # The type checker's warnings, and the second filter they need
///
/// `tc` is [`TCState::warnings`], already reduced to [`Named`] by
/// [`named_tc`], and already **sliced to this module** by its caller: the cone
/// is elaborated into the same `TCState`, and a warning an import raised is
/// that import's to report, not this module's (`reportWarningsForModule`).
///
/// They pass one filter the scope warnings do not need: **benign only**.
/// Upstream's successful run cannot have an `errorWarnings` member left in the
/// state — `classifyWarnings` turns one into `NonFatalErrors` and the run
/// fails — so `printAccumulatedWarnings` on an exit-0 run prints benign
/// warnings by construction.  On the scope side `fatal` has already run and
/// enforces that; on the type-checker side nothing has, so [`severity`] is
/// asked directly.
///
/// This is not tidiness.  `rules::decl::check_solved` records
/// `UnsolvedMetaVariables` per mutual block, and dozens of `test/Succeed`
/// cases pass `--allow-unsolved-metas` and exit 0 with open metas; upstream
/// prints nothing for them (none of the 160 `.warn` goldens names that
/// warning) because `--allow-unsolved-metas` is what decides whether the run
/// survives, not whether the note was taken.  Without this filter every one of
/// those passes would turn into a failure.
///
/// # What guarantees a printed warning was actually raised
///
/// Everything below is a `map`/`filter` over vectors the checker *pushed to*.
/// There is no arm that constructs a [`Named`] from a golden, a file name or
/// an option, and none that turns "this pass did not run" into a warning: a
/// pass that did not run pushed nothing, so nothing prints.  The converse —
/// a pass that ran, was rolled back, and left a claim behind — is the state's
/// job and is pinned by `TCState`'s `a_rolled_back_branch_leaves_no_warning`.
/// `highlightWarning` for the parser's and scope checker's warnings of an
/// interaction load (`Interaction/Highlighting/Generate.hs:104`): one
/// highlighting builder per *enabled* warning, in the order raised, each
/// printed as it is raised — before the file's token highlighting, which
/// `createInterface` prints only after scope checking.  `addWarning`
/// highlights an enabled warning only (`TypeChecking/Warnings.hs:87`); the
/// exception it makes, the exact-split warnings, are the type checker's.
///
/// `warningHighlighting' False` is ported for the warnings listed below;
/// any other enabled warning is `Err`, and the load refuses.  A parse
/// warning refuses too: its highlighting also goes into `stTokens`.
#[cfg(feature = "warnings")]
pub fn scope_warning_highlighting(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
) -> Result<Vec<Vec<(Range, agda_syntax::common::aspect::Aspects)>>, String> {
    use agda_driver::interaction::options::warnings::WarningName;
    use agda_syntax::common::aspect::{Aspects, OtherAspect, TokenBased};
    let enabled = warning_mode(opts);
    let on = |w: &ScopeWarning| {
        WarningName::from_str(named(w).name).is_some_and(|n| enabled.contains(n))
    };
    if parse.iter().any(on) {
        return Err("highlighting a parse warning (it also changes stTokens) is not ported".into());
    }
    let other = |a: OtherAspect| Aspects {
        other_aspects: [a].into_iter().collect(),
        token_based: TokenBased::NotOnlyTokenBased,
        ..Aspects::default()
    };
    let mut out = Vec::new();
    for w in warns.iter().filter(|w| on(w)) {
        let bare = match w {
            ScopeWarning::InCall(inner, _) => &**inner,
            w => w,
        };
        let n = named(bare);
        let chunk: Vec<(Range, Aspects)> = match bare {
            // `W.ShadowingInTelescope nrs -> foldMap (shadowingTelHighlighting . snd) nrs`:
            // every occurrence but the last, each `continuous`.
            ScopeWarning::ShadowingInTelescope(xs) => xs
                .iter()
                .flat_map(|(_, rs)| {
                    rs.as_slice()[..rs.len() - 1]
                        .iter()
                        .map(|r| (r.continuous(), other(OtherAspect::ShadowingInTelescope)))
                        .collect::<Vec<_>>()
                })
                .collect(),
            ScopeWarning::Nicifier(_) => match n.name {
                // `deadcodeHighlighting w`: `continuous (getRange w)`.
                "EmptyAbstract" | "EmptyConstructor" | "EmptyInstance" | "EmptyMacro"
                | "EmptyMutual" | "EmptyPostulate" | "EmptyPrimitive" | "EmptyPrivate"
                | "EmptyGeneralize" | "EmptyField" | "EmptyPolarityPragma"
                | "UselessAbstract" | "UselessInstance" | "UselessMacro"
                | "UselessPrivate" | "NotAllowedInMutual" | "DivergentModalityInClause"
                | "UselessImport" | "InvalidCatchallPragma" | "InvalidEtaEqualityPragma"
                | "InvalidNoPositivityCheckPragma" | "InvalidNoUniverseCheckPragma"
                | "InvalidTerminationCheckPragma" | "InvalidCoverageCheckPragma"
                | "InvalidConstructorBlock" | "InvalidDataOrRecDefParameter"
                | "InvalidTacticAttribute" => vec![(n.range.continuous(), other(OtherAspect::Deadcode))],
                // `cosmeticProblemHighlighting w`: `continuousPerLine`
                // (`Generate.hs:689-693`).
                "OpenImportAbstract" | "OpenImportPrivate" => {
                    vec![(n.range.continuous_per_line(), other(OtherAspect::CosmeticProblem))]
                }
                // `errorWarningHighlighting w`: `continuousPerLine`
                // (`Generate.hs:418`).
                "SafeFlagInjective" | "SafeFlagNoCoverageCheck" | "SafeFlagNoPositivityCheck"
                | "SafeFlagNoUniverseCheck" | "SafeFlagNonTerminating" | "SafeFlagPolarity"
                | "SafeFlagTerminating" | "PragmaCompiled" | "UnknownNamesInFixityDecl"
                | "UnknownNamesInPolarityPragmas" => {
                    vec![(n.range.continuous_per_line(), other(OtherAspect::ErrorWarning))]
                }
                // `mempty`.
                "HiddenGeneralize" | "UnknownFixityInMixfixDecl"
                | "PolarityPragmasButNotPostulates" | "PragmaNoTerminationCheck" => Vec::new(),
                // `missingDefinitionHighlighting w`: `continuousPerLine`
                // (`Generate.hs:617-618, 706`).
                "MissingDefinitions" | "MissingDataDeclaration" => {
                    vec![(n.range.continuous_per_line(), other(OtherAspect::MissingDefinition))]
                }
                x => return Err(format!("highlighting the warning {x} is not ported")),
            },
            ScopeWarning::Fixity(_) if n.name == "UnknownFixityInMixfixDecl" => Vec::new(),
            // `UnknownNamesInFixityDecl{} -> errorWarningHighlighting w`,
            // `UnknownNamesInPolarityPragmas{} -> errorWarningHighlighting w`.
            ScopeWarning::Fixity(_)
                if matches!(n.name, "UnknownNamesInFixityDecl" | "UnknownNamesInPolarityPragmas") =>
            {
                vec![(n.range.continuous_per_line(), other(OtherAspect::ErrorWarning))]
            }
            // `HiddenNotInArgumentPosition{} -> errorWarningHighlighting w`,
            // and likewise for the other recoverable scope-checking errors
            // (`Generate.hs:559-563`).
            ScopeWarning::Useless(..) | ScopeWarning::Rendered(..)
                if matches!(
                    n.name,
                    "HiddenNotInArgumentPosition"
                        | "InstanceNotInArgumentPosition"
                        | "MacroInLetBindings"
                        | "AbstractInLetBindings"
                        | "IllegalDeclarationInDataDefinition"
                ) =>
            {
                vec![(n.range.continuous_per_line(), other(OtherAspect::ErrorWarning))]
            }
            // `ModuleDoesntExport _ _ _ xs`, `DuplicateUsing xs`,
            // `UselessHiding xs`, `ClashesViaRenaming _ xs`:
            // `foldMap deadcodeHighlighting xs`, each `continuous`.
            ScopeWarning::RenderedDeadcode(_, _, _, xs) => {
                xs.iter().map(|r| (r.continuous(), other(OtherAspect::Deadcode))).collect()
            }
            // `FixityInRenamingModule rs -> foldMap deadcodeHighlighting rs`.
            ScopeWarning::ImportDirective(p)
                if matches!(**p, agda_syntax::scope::base::ImportDirectiveProblem::FixityInRenamingModule(_)) =>
            {
                match &**p {
                    agda_syntax::scope::base::ImportDirectiveProblem::FixityInRenamingModule(rs) => {
                        rs.iter().map(|r| (r.continuous(), other(OtherAspect::Deadcode))).collect()
                    }
                    _ => unreachable!(),
                }
            }
            // `UserWarning{} -> mempty`, `DeprecationWarning{} -> mempty`,
            // `LibraryWarning{} -> mempty` (`Generate.hs:507-509`).
            _ if matches!(n.name, "UserWarning" | "DeprecationWarning" | "LibraryWarning" | "LibUnknownField") => Vec::new(),
            // `SafeFlagPostulate{} -> errorWarningHighlighting w`:
            // `continuousPerLine (getRange w)` (`Generate.hs:418, 494`).
            ScopeWarning::SafeFlagPostulate(..) => {
                vec![(n.range.continuous_per_line(), other(OtherAspect::ErrorWarning))]
            }
            _ => return Err(format!("highlighting the warning {} is not ported", n.name)),
        };
        out.push(chunk);
    }
    Ok(out)
}

/// `highlightWarning` for the parser's warnings (`ParseWarning w`,
/// `Generate.hs:540-547`), one builder per enabled warning in the order
/// raised.  Only for a load that then stopped on a parse or scope error:
/// these also go into `stTokens` (`Generate.hs:113`), which a load that goes
/// on prints again with the file's tokens, and that is not ported.
#[cfg(feature = "warnings")]
pub fn parse_warning_highlighting(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
) -> Result<Vec<Vec<(Range, agda_syntax::common::aspect::Aspects)>>, String> {
    use agda_driver::interaction::options::warnings::WarningName;
    use agda_syntax::common::aspect::{Aspects, OtherAspect, TokenBased};
    use agda_syntax::parser::monad::ParseWarning as P;
    let enabled = warning_mode(opts);
    let other = |a: OtherAspect| Aspects {
        other_aspects: [a].into_iter().collect(),
        token_based: TokenBased::NotOnlyTokenBased,
        ..Aspects::default()
    };
    let mut out = Vec::new();
    for w in parse {
        let n = named(w);
        if !WarningName::from_str(n.name).is_some_and(|x| enabled.contains(x)) {
            continue;
        }
        let ScopeWarning::Parse(p) = w.inner() else {
            return Err(format!("highlighting the warning {} is not ported", n.name));
        };
        out.push(match &**p {
            // `Pa.MismatchedBrackets{} -> errorWarningHighlighting w`.
            P::MismatchedBrackets(..) => vec![(n.range.continuous_per_line(), other(OtherAspect::ErrorWarning))],
            // `Pa.OverlappingTokensWarning{} -> mempty`.
            P::OverlappingTokensWarning { .. } => Vec::new(),
            // `deadcodeHighlighting w`.
            P::MisplacedAttributes(..)
            | P::UnknownPolarity(..)
            | P::UnknownAttribute(..)
            | P::UnsupportedAttribute(..)
            | P::MultipleAttributes(..) => vec![(n.range.continuous(), other(OtherAspect::Deadcode))],
        });
    }
    Ok(out)
}

/// The rendered benign warnings one module raised, unsorted, each with its
/// warning's name: what survives of its parse, scope and type-checker
/// warnings under the module's own warning mode.
#[cfg(feature = "warnings")]
fn module_blocks_named(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    imported_from: Option<&str>,
) -> Vec<(Range, String, &'static str)> {
    use agda_driver::interaction::options::warnings::WarningName;
    let enabled = warning_mode(opts);
    let mut seen: Vec<(&'static str, Range, String, Option<String>)> = Vec::new();
    parse
        .iter()
        .chain(warns.iter())
        .map(named)
        // `createInterface` of an import ran inside the importer's
        // `ScopeCheckDeclaration` frame: a warning with no frame of its own
        // keeps that one (`Imports.hs:1374`).
        .map(|mut n| {
            if n.context.is_none() {
                n.context = imported_from.map(str::to_owned);
            }
            n
        })
        // A deferred warning with no text of its own: the run that would
        // have rendered it did not, and nothing is printed in its place
        // (`agda_tc::warning_pretty`).  One that has its body but not its
        // frame is printed as it stands.
        .chain(tc.iter().filter(|n| severity(n.name) == Severity::Warning && !(n.deferred && n.message.is_empty())).map(
            |n| Named {
                deferred: false,
                name: n.name,
                range: n.range.clone(),
                message: n.message.clone(),
                context: n.context.clone(),
            },
        ))
        // A name with no `WarningName` is in no set, so it is not enabled.
        // `unclassified` is what reports that the tables have drifted.
        .filter(|n| WarningName::from_str(n.name).is_some_and(|w| enabled.contains(w)))
        // `getAllWarnings`' `showWarn` (`Pretty/Warning.hs:1013-1016`): with no
        // unsolved metas or constraints, an `onlyShowIfUnsolved` warning is
        // dropped.
        .filter(|n| !only_show_if_unsolved(n.name))
        // `Set.insert`, as in `fatal`.
        .filter(|n| {
            let key = (n.name, n.range.clone(), n.message.clone(), n.context.clone());
            if seen.contains(&key) {
                false
            } else {
                seen.push(key);
                true
            }
        })
        .map(|n| (n.range.clone(), render(&n), n.name))
        .collect::<Vec<_>>()
}

/// `compare` of `Ord TCWarning` (`Monad/Base.hs:5583`):
///
/// ```haskell
/// compare = compare `on` tcWarningRange &&& tcWarningString
/// ```
///
/// i.e. by range, then by the rendered text, not the order of raising.  The
/// rendered block stands in for `tcWarningString`.  A `Range` compares its
/// file first, and `Ord RangeFile` is `compare `on` rangeFileName`, whose
/// `Ord TopLevelModuleName` is `compare `on` moduleNameId`, the hash of the
/// dotted name (`Syntax/Position.hs:219`, `TopLevelModuleName/Boot.hs:54`);
/// then the intervals.
#[cfg(feature = "warnings")]
fn cmp_blocks(a: &(Range, String), b: &(Range, String)) -> std::cmp::Ordering {
    file_key(&a.0)
        .cmp(&file_key(&b.0))
        .then_with(|| a.0.intervals().cmp(b.0.intervals()))
        .then_with(|| a.1.cmp(&b.1))
}

/// The file half of [`cmp_blocks`]' order: the hash of the module the range's
/// file holds.  This port's file registry does not record `rangeFileName`
/// for every file, so the load's own table of (file, module name hash) fills
/// in, which is why a block that leaves its load (`crate::chase`) takes its
/// key along.
#[cfg(feature = "warnings")]
pub fn file_key(r: &Range) -> Option<u64> {
    let f = r.file();
    f.module_name().map(|n| n.id.0).or_else(|| {
        let p = f.path()?;
        FILE_IDS.with(|t| t.borrow().iter().find(|(q, _)| *q == p).map(|(_, h)| *h))
    })
}

/// [`cmp_blocks`] for blocks whose [`file_key`] was taken where they were
/// raised.
#[cfg(feature = "warnings")]
pub fn cmp_keyed(
    a: &(Option<u64>, Range, String),
    b: &(Option<u64>, Range, String),
) -> std::cmp::Ordering {
    a.0.cmp(&b.0)
        .then_with(|| a.1.intervals().cmp(b.1.intervals()))
        .then_with(|| a.2.cmp(&b.2))
}

/// One rendered warning as an interface records it (`iWarnings`): the sort
/// key of its file ([`file_key`], taken where it was raised), its range, its
/// text, and upstream's name for it, which says whether it has highlighting
/// ([`highlighting_is_empty`]).
#[derive(Clone, Debug)]
pub struct ReportEntry {
    pub key: Option<u64>,
    pub range: Range,
    pub text: String,
    pub name: String,
}

impl ReportEntry {
    /// The entry as [`cmp_keyed`] and the printers take it.
    #[must_use]
    pub fn keyed(&self) -> (Option<u64>, Range, String) {
        (self.key, self.range.clone(), self.text.clone())
    }
}

/// The `WARNING_REPORT` section's body: each entry's key, intervals, text
/// and name, in order.  The range's file is not recorded: what reads it
/// back orders by the key, which is the file's module name hash.
#[must_use]
pub fn encode_report(entries: &[ReportEntry]) -> Vec<u8> {
    use agda_tc::serialise::bytes::Writer;
    if entries.is_empty() {
        return Vec::new();
    }
    let mut w = Writer::new();
    w.seq(entries.iter(), |w, e| {
        w.opt(e.key, |w, k| w.u64(k));
        w.seq(e.range.intervals().iter(), |w, iv| {
            for p in [iv.start, iv.end] {
                w.uvar(u64::from(p.pos));
                w.uvar(u64::from(p.line));
                w.uvar(u64::from(p.col));
            }
        });
        w.str(&e.text);
        w.str(&e.name);
    });
    w.into_vec()
}

/// One module of an answer's cone, as [`encode_answer_report`] records it:
/// its [`file_key`], its file and `hashText` of its text.
pub type ConeModule = (u64, String, u64);

/// An interaction answer's `iWarnings` ([`encode_report`] of every warning
/// of the load), followed by the modules of its cone in the order a load
/// answered from it reaches them (`loadDecodedModule` of each import in
/// `iImportedModules` order), each of which reports its own warnings out of
/// its own interface as it is reached.
#[must_use]
pub fn encode_answer_report(entries: &[ReportEntry], order: &[ConeModule]) -> Vec<u8> {
    use agda_tc::serialise::bytes::Writer;
    if entries.is_empty() {
        return Vec::new();
    }
    let mut out = encode_report(entries);
    let mut w = Writer::new();
    w.seq(order.iter(), |w, (k, p, h)| {
        w.u64(*k);
        w.str(p);
        w.u64(*h);
    });
    out.extend_from_slice(&w.into_vec());
    out
}

/// [`encode_answer_report`]'s inverse.  The order is `None` for an answer
/// that records none.
#[must_use]
pub fn decode_answer_report(bytes: &[u8]) -> Option<(Vec<ReportEntry>, Option<Vec<ConeModule>>)> {
    use agda_tc::serialise::bytes::Reader;
    let mut r = Reader::new(bytes, "WARNING_REPORT");
    let entries = read_report_entries(&mut r)?;
    if r.at_end() {
        return Some((entries, None));
    }
    let order = r
        .seq(|r| {
            let k = r.u64()?;
            let p = r.str()?.to_owned();
            let h = r.u64()?;
            Ok((k, p, h))
        })
        .ok()?;
    r.finish().ok()?;
    Some((entries, Some(order)))
}

fn read_report_entries(r: &mut agda_tc::serialise::bytes::Reader<'_>) -> Option<Vec<ReportEntry>> {
    use agda_syntax::position::{Interval, Position};
    use agda_tc::serialise::bytes::Reader;
    let pos = |r: &mut Reader<'_>| -> agda_tc::serialise::Result<Position> {
        let p = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        let l = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        let c = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        Ok(Position::new(p, l, c))
    };
    r.seq(|r| {
        let key = r.opt(|r| r.u64())?;
        let ivs = r.seq(|r| {
            let s = pos(r)?;
            let e = pos(r)?;
            Ok(Interval::new(s, e))
        })?;
        let text = r.str()?.to_owned();
        let name = r.str()?.to_owned();
        Ok(ReportEntry {
            key,
            range: Range::from_intervals(agda_syntax::position::SrcFile::NONE, ivs),
            text,
            name,
        })
    })
    .ok()
}

/// [`encode_report`]'s inverse; `None` for bytes it did not write.  The
/// section has passed its checksum before this is asked.
#[must_use]
pub fn decode_report(bytes: &[u8]) -> Option<Vec<ReportEntry>> {
    use agda_syntax::position::{Interval, Position};
    use agda_tc::serialise::bytes::Reader;
    let mut r = Reader::new(bytes, "WARNING_REPORT");
    let pos = |r: &mut Reader<'_>| -> agda_tc::serialise::Result<Position> {
        let p = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        let l = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        let c = u32::try_from(r.uvar()?).unwrap_or(u32::MAX);
        Ok(Position::new(p, l, c))
    };
    let entries = r
        .seq(|r| {
            let key = r.opt(|r| r.u64())?;
            let ivs = r.seq(|r| {
                let s = pos(r)?;
                let e = pos(r)?;
                Ok(Interval::new(s, e))
            })?;
            let text = r.str()?.to_owned();
            let name = r.str()?.to_owned();
            Ok(ReportEntry {
                key,
                range: Range::from_intervals(agda_syntax::position::SrcFile::NONE, ivs),
                text,
                name,
            })
        })
        .ok()?;
    r.finish().ok()?;
    Some(entries)
}

/// Whether `warningHighlighting` of a warning of this name is `mempty`
/// (`Interaction/Highlighting/Generate.hs:428-560`), so that it adds
/// nothing to `stSyntaxInfo`'s closing `warningInfo`.  `false` for every
/// name not listed, which is the direction that refuses.
#[must_use]
pub fn highlighting_is_empty(name: &str) -> bool {
    matches!(
        name,
        "UserWarning"
            | "DeprecationWarning"
            | "LibraryWarning"
            | "LibUnknownField"
            | "UnsupportedIndexedMatch"
            | "ConflictingPragmaOptions"
            | "WithoutKFlagPrimEraseEquality"
            | "ConfluenceForCubicalNotSupported"
            | "InferredLocalRewrite"
            | "UnknownJSPrimitive"
            | "NoMain"
            | "CantGeneralizeOverSorts"
            | "UnsolvedInteractionMetas"
            | "InteractionMetaBoundaries"
            | "BuiltinDeclaresIdentifier"
            | "UselessInline"
            | "InversionDepthReached"
            | "HiddenGeneralize"
            | "UnknownFixityInMixfixDecl"
            | "PolarityPragmasButNotPostulates"
            | "PragmaNoTerminationCheck"
    )
}

/// A module's report as `reportWarningsForModule` prints it (its warnings in
/// `Set.toAscList` order), each block with its warning's name, as an interface
/// records it.
#[cfg(feature = "warnings")]
pub fn module_report(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    scope: &[ScopeWarning],
    tc: &[Named],
    imported_from: Option<&str>,
) -> Vec<ReportEntry> {
    let mut blocks = module_blocks_named(opts, parse, scope, tc, imported_from);
    blocks.sort_by(|a, b| cmp_blocks(&(a.0.clone(), a.1.clone()), &(b.0.clone(), b.1.clone())));
    blocks
        .into_iter()
        .map(|(r, text, name)| ReportEntry { key: file_key(&r), range: r, text, name: name.to_owned() })
        .collect()
}

#[cfg(not(feature = "warnings"))]
pub fn module_report(
    _opts: &crate::options::PragmaOptions,
    _parse: &[ScopeWarning],
    _scope: &[ScopeWarning],
    _tc: &[Named],
    _imported_from: Option<&str>,
) -> Vec<ReportEntry> {
    Vec::new()
}

thread_local! {
    /// The last successful run's accumulated warnings as `Info_AllGoalsWarnings`
    /// renders them (see [`on_success_with_imports`]); taken by the
    /// interaction loader.
    static ALL_WARNINGS_INTERACTION: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Take (and clear) [`ALL_WARNINGS_INTERACTION`].
pub fn take_interaction_warnings() -> Option<String> {
    ALL_WARNINGS_INTERACTION.with(|c| c.borrow_mut().take())
}

thread_local! {
    /// The main module's own warnings, as the last run that checked it to
    /// the end reported them for its batch output: what
    /// [`settle_module_report`] picks `reportWarningsForModule`'s warnings
    /// from.
    static MODULE_OWN: std::cell::RefCell<Option<Vec<ReportEntry>>> = const { std::cell::RefCell::new(None) };
    /// The main module's own `reportWarningsForModule` message
    /// (`createInterface`'s `withMsgs`, `Imports.hs:1371-1375`), `Some`
    /// only when it has a warning to print.  Taken by the interaction
    /// loader, which sends it as running info.
    static MODULE_REPORT: std::cell::RefCell<Option<String>> = const { std::cell::RefCell::new(None) };
}

/// Record the main module's own warnings for [`settle_module_report`].
pub fn set_module_own(own: Vec<ReportEntry>) {
    MODULE_OWN.with(|c| *c.borrow_mut() = Some(own));
}

/// A warning whose `tcWarningOrigin` is `Strict.Nothing` (no range, so no
/// file): `reportWarningsForModule`'s filter drops it from every module's
/// report, and only `printAccumulatedWarnings` lists it (a library file's
/// warning raised by `setLibraryPaths`, before any file is read).
pub fn is_rangeless(e: &ReportEntry) -> bool {
    e.key.is_none() && e.range.intervals().is_empty()
}

/// `reportWarningsForModule x ws` (`Imports.hs:1104`) for the main module,
/// whose [`file_key`] is `main`, out of what [`set_module_own`] recorded:
///
/// ```haskell
/// unlessNull (filter ((Strict.Just (Just x) ==) . fmap rangeFileName . tcWarningOrigin) ws) \ ws ->
///   alwaysReportSDoc "warning" 1 $ P.vcat $ concatMap (\ w -> [ "", P.prettyTCM w ]) ws
/// ```
///
/// `ws` is `classifyWarnings`' `tcWarnings`, the benign warnings, of which
/// only those whose range lies in the module itself; each is printed after
/// an empty line.  Nothing is printed when none is left.
///
/// A warning that has a range but no file this port can name cannot be
/// told in or out of the module: `Err`, and the load refuses rather than
/// print a report that may lack it.
pub fn settle_module_report(main: u64) -> Result<(), String> {
    let own = MODULE_OWN.with(|c| c.borrow_mut().take()).unwrap_or_default();
    let msg = report_message(&own, main)?;
    MODULE_REPORT.with(|c| *c.borrow_mut() = msg);
    Ok(())
}

/// `reportWarningsForModule x ws`'s message for the module whose
/// [`file_key`] is `module`, out of `entries` (see
/// [`settle_module_report`]): `None` when it prints nothing.
pub fn report_message(entries: &[ReportEntry], module: u64) -> Result<Option<String>, String> {
    let mut ws: Vec<&ReportEntry> = Vec::new();
    for e in entries.iter().filter(|e| severity(&e.name) == Severity::Warning) {
        match e.key {
            Some(k) if k == module => ws.push(e),
            Some(_) => {}
            // `tcWarningOrigin` of a range-less warning is `Strict.Nothing`.
            None if e.range.intervals().is_empty() => {}
            None => {
                return Err(format!(
                    "the module's warning {} has a range whose file is not known here, so its \
                     report (reportWarningsForModule) cannot tell whether it is the module's",
                    e.name
                ))
            }
        }
    }
    Ok((!ws.is_empty()).then(|| ws.iter().map(|e| format!("\n{}", e.text)).collect::<Vec<_>>().join("\n")))
}

/// Take (and clear) [`MODULE_REPORT`], and anything [`set_module_own`]
/// left unsettled.
pub fn take_module_report() -> Option<String> {
    MODULE_OWN.with(|c| c.borrow_mut().take());
    MODULE_REPORT.with(|c| c.borrow_mut().take())
}

#[cfg(feature = "warnings")]
#[allow(dead_code)]
pub fn on_success(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    out: crate::pipeline::Outcome,
) -> crate::pipeline::Outcome {
    on_success_with_imports(opts, parse, warns, tc, &[], &[], out)
}

/// The two lists a successful run's warnings come to: this module's own
/// report (`reportWarningsForModule`), and every warning of the load in
/// `Ord TCWarning` order (`stTCWarnings`, `printAccumulatedWarnings`).
#[cfg(feature = "warnings")]
pub struct Accumulated {
    pub own: Vec<ReportEntry>,
    pub all: Vec<ReportEntry>,
}

/// [`Accumulated`] of a module whose imports reported `imports` and whose
/// `-j` workers reported `reported`.
#[cfg(feature = "warnings")]
pub fn accumulate(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    imports: &[Vec<ReportEntry>],
    reported: &[ReportEntry],
) -> Accumulated {
    let own = module_report(opts, parse, warns, tc, None);
    let mut all: Vec<ReportEntry> = imports
        .iter()
        .flatten()
        .cloned()
        .chain(own.iter().cloned())
        .chain(reported.iter().cloned())
        .collect();
    all.sort_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()));
    // `Set.insert`: one entry per (file, range, text), whichever of the
    // lists it came from.
    all.dedup_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()) == std::cmp::Ordering::Equal);
    Accumulated { own, all }
}

/// The blocks of a report as the terminal prints them: an empty line
/// between two.
#[must_use]
pub fn join_blocks(m: &[ReportEntry]) -> String {
    m.iter().map(|e| e.text.as_str()).collect::<Vec<_>>().join("\n\n")
}

/// The stdout of a run whose reports were printed in `reports` order and
/// whose accumulated warnings are `all`: each non-empty report, then
/// `printAccumulatedWarnings`' banner and block; empty when nothing warned.
#[must_use]
pub fn reports_stdout(reports: &[&[ReportEntry]], all: &[ReportEntry]) -> String {
    if all.is_empty() {
        return String::new();
    }
    let first: Vec<String> = reports.iter().filter(|m| !m.is_empty()).map(|m| join_blocks(m)).collect();
    let first = first.join("\n\n");
    let first = if first.is_empty() { String::new() } else { format!("\n{first}\n") };
    format!("{first}\n{}\n\n{}\n", delimiter("All done; warnings encountered"), join_blocks(all))
}

/// The interaction buffers' rendering of the accumulated warnings:
/// `prettyTCWarnings` is `intercalate "\n"` (`Pretty/Warning.hs:904`),
/// where the batch block puts an empty line before each
/// (`printAccumulatedWarnings`).
#[must_use]
pub fn interaction_rendering(all: &[ReportEntry]) -> String {
    all.iter().map(|e| e.text.as_str()).collect::<Vec<_>>().join("\n")
}

/// The warnings an interaction load that failed lists with its error:
/// `prettyInfoError`'s `getAllWarningsOfTCErr`, every warning of the load
/// (`getAllWarnings AllWarnings`, in `Ord TCWarning` order) but the
/// unsolved ones, rendered as the accumulated block renders them.  `None`:
/// there are none.
#[cfg(feature = "warnings")]
pub fn interaction_error_warnings(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    imports: &[Vec<ReportEntry>],
    reported: &[ReportEntry],
) -> Result<Option<String>, String> {
    let Accumulated { all, .. } = accumulate(opts, parse, warns, tc, imports, reported);
    // The accumulated block holds the warnings proper; the error warnings
    // the checker recorded and went on from (`TerminationIssue`, …) are in
    // `stTCWarnings` too, rendered as the goal listing's error block renders
    // them.
    let mut ws: Vec<ReportEntry> = all;
    for n in tc.iter().filter(|n| severity(n.name) == Severity::Error) {
        if matches!(n.name, "UnsolvedMetaVariables" | "UnsolvedInteractionMetas" | "UnsolvedConstraints") {
            continue;
        }
        if n.message.is_empty() {
            return Err(format!(
                "the load recorded the error warning {} and then failed; its body, which the \
                 error buffer lists under the error, is not rendered",
                n.name
            ));
        }
        ws.push(ReportEntry { key: file_key(&n.range), range: n.range.clone(), text: render(n), name: n.name.to_owned() });
    }
    ws.retain(|e| !matches!(e.name.as_str(), "UnsolvedMetaVariables" | "UnsolvedInteractionMetas" | "UnsolvedConstraints"));
    // `Set TCWarning`: `Ord TCWarning` order, one entry each.
    ws.sort_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()));
    ws.dedup_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()) == std::cmp::Ordering::Equal);
    Ok((!ws.is_empty()).then(|| interaction_rendering(&ws)))
}

thread_local! {
    /// Set by a batch run rejected for the error warnings its check recorded
    /// and went on from (`NonFatalErrors`), rather than for an error that
    /// stopped it: the two print the warnings around the error differently.
    static NON_FATAL_FAILURE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Mark the current batch run's rejection as `NonFatalErrors`.
pub fn mark_non_fatal_failure() {
    NON_FATAL_FAILURE.with(|c| c.set(true));
}

/// Take (and clear) [`mark_non_fatal_failure`]'s mark.
pub fn take_non_fatal_failure() -> bool {
    NON_FATAL_FAILURE.with(|c| c.replace(false))
}

/// Set [`ALL_WARNINGS_INTERACTION`], as a replayed load does.
pub fn set_interaction_warnings(s: String) {
    ALL_WARNINGS_INTERACTION.with(|c| *c.borrow_mut() = Some(s));
}

/// The `———— Warnings ———` block of a load with goals, for the goal
/// listings that follow it to render again with the live
/// `InteractionMetaBoundaries` (`getAllWarnings`' `getAllUnsolvedWarnings`
/// part, `Pretty/Warning.hs:983`), the rest of `stTCWarnings` as the load
/// left it.  The closure answers, for the boundary warning `(range, text)`
/// (or none), the block [`on_success_with_imports`] would have rendered for
/// the load with that warning in place of its own
/// ([`interaction_rendering`], as [`take_interaction_warnings`] gives it):
/// one string, or none when nothing is left to list; and beside it the
/// block a command's error lists (`getAllWarningsOfTCErr`, as
/// [`interaction_error_warnings`] renders it for a failed load): the same
/// warnings with the load's error warnings among them (`None`: one of
/// those has no rendered body).
#[cfg(feature = "warnings")]
pub fn goals_warnings_rerender(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    imports: &[Vec<ReportEntry>],
    reported: &[ReportEntry],
) -> std::rc::Rc<dyn Fn(Option<(Range, String)>) -> (Vec<String>, Option<Vec<String>>)> {
    const IMB: &str = "InteractionMetaBoundaries";
    const UNSOLVED: [&str; 3] = ["UnsolvedMetaVariables", "UnsolvedInteractionMetas", "UnsolvedConstraints"];
    let rest: Vec<Named> = tc.iter().filter(|n| n.name != IMB).cloned().collect();
    let Accumulated { all, .. } = accumulate(opts, parse, warns, &rest, imports, reported);
    // The error warnings, as `interaction_error_warnings` adds them; one
    // whose body is not rendered leaves the error block unknown.
    let errs: Option<Vec<ReportEntry>> = rest
        .iter()
        .filter(|n| severity(n.name) == Severity::Error && !UNSOLVED.contains(&n.name))
        .map(|n| {
            (!n.message.is_empty()).then(|| ReportEntry {
                key: file_key(&n.range),
                range: n.range.clone(),
                text: render(n),
                name: n.name.to_owned(),
            })
        })
        .collect();
    let opts = opts.clone();
    let one = |all: &[ReportEntry]| {
        let s = interaction_rendering(all);
        let s = s.trim();
        if s.is_empty() {
            Vec::new()
        } else {
            vec![s.to_owned()]
        }
    };
    let sort = |all: &mut Vec<ReportEntry>| {
        all.sort_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()));
        all.dedup_by(|a, b| cmp_keyed(&a.keyed(), &b.keyed()) == std::cmp::Ordering::Equal);
    };
    std::rc::Rc::new(move |b: Option<(Range, String)>| {
        let mut all = all.clone();
        if let Some((range, message)) = b {
            let n = Named { name: IMB, range, message, context: None, deferred: false };
            all.extend(module_report(&opts, &[], &[], &[n], None));
            sort(&mut all);
        }
        let listed = one(&all);
        all.retain(|e| !UNSOLVED.contains(&e.name.as_str()));
        let in_error = errs.as_ref().map(|errs| {
            all.extend(errs.iter().cloned());
            sort(&mut all);
            one(&all)
        });
        (listed, in_error)
    })
}

/// [`on_success`], for a module whose imports raised warnings too: each
/// import's report (`imports`, in the order upstream prints them) is printed
/// before this module's own, and the final `printAccumulatedWarnings` block
/// holds the union of all of them (`stTCWarnings` is one `Set TCWarning`).
#[cfg(feature = "warnings")]
pub fn on_success_with_imports(
    opts: &crate::options::PragmaOptions,
    parse: &[ScopeWarning],
    warns: &[ScopeWarning],
    tc: &[Named],
    imports: &[Vec<ReportEntry>],
    reported: &[ReportEntry],
    out: crate::pipeline::Outcome,
) -> crate::pipeline::Outcome {
    // A failed run prints what it accumulated before the error too
    // (`runTCMPrettyErrors`, `Main.hs:461`: `s2s ++ [ s1 ]`).  The module's own
    // `reportWarningsForModule` is not run when its check raised the error
    // (`withMsgs`' `bracket_` finaliser), so only the imports' first reports
    // precede that block.
    let (stdout, failed) = match out {
        crate::pipeline::Outcome::Ok { stdout } => (stdout, None),
        crate::pipeline::Outcome::Failed { text, error } => (String::new(), Some((text, error))),
        other => return other,
    };
    // `reported`: the reports of imports a `-j` worker checked and printed
    // (`crate::chase`); they are in `stTCWarnings`, so in the final block,
    // and were printed as their module finished, so not again here.
    let Accumulated { own, all } = accumulate(opts, parse, warns, tc, imports, reported);
    if let Some((text, error)) = failed {
        // A `-j` worker keeps its failure to itself (`crate::chase`).
        #[cfg(all(feature = "scope", feature = "typecheck", feature = "pragma-options"))]
        if crate::chase::is_worker() {
            return crate::pipeline::Outcome::Failed { text, error };
        }
        // `raiseNonFatalErrors` (`Imports.hs:907`): the module was checked to
        // the end, so its own `reportWarningsForModule` ran (`Imports.hs:1374`,
        // the benign warnings only) and nothing else precedes the error:
        // `getAllWarningsOfTCErr` is empty for `NonFatalErrors`.
        if take_non_fatal_failure() {
            let own: Vec<ReportEntry> = own
                .into_iter()
                .filter(|e| severity(&e.name) == Severity::Warning && !is_rangeless(e))
                .collect();
            let mut reports: Vec<&[ReportEntry]> = imports.iter().map(Vec::as_slice).collect();
            reports.push(&own);
            let lead: String = reports
                .iter()
                .filter(|m| !m.is_empty())
                .map(|m| format!("\n{}\n", join_blocks(m)))
                .collect();
            return crate::pipeline::Outcome::Failed { text: format!("{lead}{text}"), error };
        }
        if all.is_empty() {
            return crate::pipeline::Outcome::Failed { text, error };
        }
        let firsts: Vec<String> = imports.iter().filter(|m| !m.is_empty()).map(|m| join_blocks(m)).collect();
        let lead = if firsts.is_empty() { String::new() } else { format!("\n{}\n", firsts.join("\n\n")) };
        return crate::pipeline::Outcome::Failed { text: format!("{lead}{}\n\n{text}", join_blocks(&all)), error };
    }
    // The module was checked to the end: its own report, which an
    // interaction load sends as running info.
    set_module_own(own.clone());
    if all.is_empty() {
        return crate::pipeline::Outcome::Ok { stdout };
    }
    // A `-j` worker (and a `--build-library` module) prints its
    // `reportWarningsForModule` and leaves `printAccumulatedWarnings` to the
    // end of the whole run, keeping its blocks for it.
    #[cfg(all(feature = "scope", feature = "typecheck", feature = "pragma-options"))]
    if crate::chase::is_worker() {
        let mut first: Vec<String> = imports.iter().filter(|m| !m.is_empty()).map(|m| join_blocks(m)).collect();
        let own: Vec<ReportEntry> = own.iter().filter(|e| !is_rangeless(e)).cloned().collect();
        if !own.is_empty() {
            first.push(join_blocks(&own));
        }
        let first = first.join("\n\n");
        if let Some(id) = crate::chase::worker_image() {
            crate::chase::publish_report(id, all.iter().map(ReportEntry::keyed).collect());
        }
        if first.is_empty() {
            return crate::pipeline::Outcome::Ok { stdout };
        }
        return crate::pipeline::Outcome::Ok { stdout: format!("{stdout}\n{first}\n") };
    }
    set_interaction_warnings(interaction_rendering(&all));
    let own: Vec<ReportEntry> = own.into_iter().filter(|e| !is_rangeless(e)).collect();
    let mut reports: Vec<&[ReportEntry]> = imports.iter().map(Vec::as_slice).collect();
    reports.push(&own);
    crate::pipeline::Outcome::Ok { stdout: format!("{stdout}{}", reports_stdout(&reports, &all)) }
}


#[cfg(not(feature = "warnings"))]
pub fn on_success(
    _opts: &crate::options::PragmaOptions,
    _parse: &[ScopeWarning],
    _warns: &[ScopeWarning],
    _tc: &[Named],
    out: crate::pipeline::Outcome,
) -> crate::pipeline::Outcome {
    out
}

#[cfg(not(feature = "warnings"))]
pub fn on_success_with_imports(
    _opts: &crate::options::PragmaOptions,
    _parse: &[ScopeWarning],
    _warns: &[ScopeWarning],
    _tc: &[Named],
    _imports: &[Vec<ReportEntry>],
    _reported: &[ReportEntry],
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


/// Is a warning called `name` enabled under any of the warning modes the
/// `-W` words of `modes` build (each starting from `defaultWarningMode`)?
///
/// For the warnings an *imported* module raised into the shared type-checker
/// sink, which records no module: `getAllWarnings` (`Imports.hs:1372`) keeps
/// a warning only if the module that raised it had it enabled
/// (`warning'_`'s `applyWarningMode`), and this answers "possibly" whenever
/// any module of the load might have.  A name this build cannot classify is
/// treated as enabled, which over-counts — the safe direction for its one
/// caller, which refuses on a count.
#[cfg(feature = "warnings")]
pub fn enabled_in_any(name: &str, modes: &[&crate::options::PragmaOptions]) -> bool {
    use agda_driver::interaction::options::warnings::WarningName;
    let Some(w) = WarningName::from_str(name) else {
        return true;
    };
    modes.iter().any(|o| warning_mode(o).contains(w))
}

#[cfg(not(feature = "warnings"))]
pub fn enabled_in_any(_name: &str, _modes: &[&crate::options::PragmaOptions]) -> bool {
    true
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

    /// A report reads back from its interface bytes with the key, the
    /// intervals, the text and the name it was written with, so that an
    /// importer orders and prints it as the run that wrote it did.
    #[test]
    fn a_report_round_trips_through_its_interface_bytes() {
        let es = vec![
            ReportEntry { key: Some(7), range: at(3, 9), text: "a\nb".into(), name: "UserWarning".into() },
            ReportEntry { key: None, range: Range::None, text: String::new(), name: String::new() },
        ];
        let bytes = encode_report(&es);
        let back = decode_report(&bytes).expect("decodes");
        assert_eq!(back.len(), 2);
        for (a, b) in back.iter().zip(&es) {
            assert_eq!(cmp_keyed(&a.keyed(), &b.keyed()), std::cmp::Ordering::Equal);
            assert_eq!(a.range.intervals(), b.range.intervals());
            assert_eq!((&a.text, &a.name), (&b.text, &b.name));
        }
        assert!(encode_report(&[]).is_empty());
        assert!(decode_report(&bytes[..bytes.len() - 1]).is_none());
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
            deferred: false,
            name: "UselessAbstract",
            range: at(3, 9),
            message: "body".to_owned(),
            context: None,
        });
        assert!(
            w.contains(": warning: -W[no]UselessAbstract\nbody"),
            "a benign warning prints as a warning: {w}"
        );
        // `vcat [header, prettyWarning w, prettyTCM c]`: the frame is the third
        // document, under the body, and a warning with no body still gets it.
        let c = render(&Named {
            deferred: false,
            name: "UselessAbstract",
            range: at(3, 9),
            message: String::new(),
            context: Some("when scope checking the declaration\n  f = x".to_owned()),
        });
        assert!(
            c.ends_with(
                "warning: -W[no]UselessAbstract\nwhen scope checking the declaration\n  f = x"
            ),
            "an empty body is dropped and the frame stays: {c}"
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
            &crate::options::PragmaOptions::default(),
            &[],
            &[nicifier(W::UnknownFixityInMixfixDecl(
                agda_syntax::concrete::Set1::singleton(
                    agda_syntax::concrete::name::simple_name("x"),
                ),
            ))],
            &[],
            Outcome::Ok {
                stdout: String::new(),
            },
        );
        let Outcome::Ok { stdout } = quiet else {
            panic!("still a success")
        };
        assert_eq!(stdout, "", "usualWarnings omits UnknownFixityInMixfixDecl");

        let loud = on_success(
            &crate::options::PragmaOptions::default(),
            &[],
            // A ranged warning: `reportWarningsForModule` drops a range-less
            // one (`tcWarningOrigin` is `Strict.Nothing`).
            &[nicifier(W::EmptyGeneralize(agda_syntax::common::kw_range(&at(3, 9))))],
            &[],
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

    /// The four goldens the soundness audit named as proving this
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

/// `warnUnusedImports` (`Syntax/Scope/UnusedImports.hs:139`) and the
/// rendering of its `UnusedImports m mnames` (`Pretty/Warning.hs:333-338`).
///
/// `prettyTCM m` is `lookupModule` (`AbstractToConcrete.hs:374`): the
/// shortest name `scope` (the checked file's final scope) has for the
/// module, else its full dotted name.
///
/// `disambiguated` is `stDisambiguatedNames` as far as this port records it
/// (constructor applications and constructor patterns); an ambiguous lookup
/// with no entry counts every candidate as used, so a name may go unreported,
/// never be reported wrongly.
#[cfg(feature = "warnings")]
pub fn unused_imports_warnings(
    st: &agda_syntax::scope::base::UnusedImportsState,
    scope: &agda_syntax::scope::base::ScopeInfo,
    disambiguated: &std::collections::BTreeMap<u32, agda_syntax::abstract_syntax::name::QName>,
    qualified_instances: bool,
    warn_all: bool,
) -> Vec<Named> {
    agda_syntax::scope::unused_imports::unused_imports(
        st,
        disambiguated,
        qualified_instances,
        warn_all,
    )
    .into_iter()
    .map(|w| {
        // `withCurrentModule parent`: the scope with `parent` current, its
        // inverse recomputed (`setCurrentModule`).
        let in_parent = agda_syntax::scope::state::set_current_module(scope.clone(), w.parent.clone());
        let m = match in_parent.inverse_scope_lookup_module(&w.module).first() {
            Some(y) => y.to_string(),
            None => w.module.to_string(),
        };
        let message = match &w.names {
            None => format!("Redundant opening of {m}"),
            Some(xs) => format!(
                "Opening {m} brings the following unused names into scope: {}",
                xs.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")
            ),
        };
        Named { deferred: false, name: "UnusedImports", range: w.range, message, context: None }
    })
    .collect()
}

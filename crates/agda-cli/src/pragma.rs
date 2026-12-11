//! `{-# OPTIONS ... #-}`: the options a file sets about itself.
//!
//! Upstream this is `Agda.Interaction.Imports.parseSource`, which pulls
//! `moduleHeaderPragmas` off the parsed module and hands them to
//! `setPragmaOptions` → `parsePragmaOptions` → `checkPragmaOptions` before
//! anything is scope-checked, so that the rest of the run sees the file's own
//! options and not just the command line's.
//!
//! # Why this module exists
//!
//! It did not.  The parser produced `Pragma::OptionsPragma` and **no consumer
//! existed anywhere in `agda-cli`**, so `{-# OPTIONS --safe #-}` at the top of
//! a file did nothing at all, while `ragda --safe` on the command line
//! correctly refused to pretend it had been obeyed.  That is the worst shape
//! of soundness bug, because the entire point of `--safe` is a soundness guarantee and the guard
//! was already implemented one call away.
//!
//! # The two tables, and which one is the authority
//!
//! * **This crate's** [`crate::options`] table decides both whether an option
//!   *exists* and whether it is *obeyed*.  It is the same table the command
//!   line goes through — so an option in a pragma stops the pipeline at
//!   exactly the stage the same option on the command line stops it at, with
//!   the same wording, which is the property the audit asked for — and it is
//!   the one that was built by probing `agda` 2.9.0 rather than transcribed,
//!   so it is the one that is complete.
//! * **`agda-driver`'s** `parse_pragma_options` supplies what a name table
//!   cannot: `checkPragmaOptions`' coherence checks, and the
//!   `PragmaOptions` record that `optSafe` and the warning mode are read out
//!   of.
//!
//! The order matters, and it was measured.  An earlier revision let
//! `agda-driver` decide legality, on the reasoning that it is the port of the
//! thing that decides it upstream.  That rejected **25 files of
//! `~/agda/test/Succeed`** — every `LocalRewrite*`, plus `Quotient` and
//! `Issue1076` — with `[OptionError] Unrecognized option`, because
//! `pragmaOptions()` in `agda-driver` does not yet list `--local-rewriting` or
//! `--erased-quotients` and [`crate::options::SPECS`] does.  So an
//! `Unrecognized` verdict from `agda-driver` is evidence about its table, not
//! about the file, and is discarded; everything else it says is kept.

#![cfg(feature = "pragma-options")]

use agda_syntax::concrete::{Module, Pragma};
use agda_syntax::position::Range;

use crate::options::{Effect, Invocation, Unhonoured};
use crate::report::{Diagnostic, Location};

/// What the file's own `{-# OPTIONS #-}` pragmas came to.
#[derive(Clone, Debug, Default)]
pub struct FileOptions {
    /// Options the pragma set that this build accepts but does not obey,
    /// ready to be appended to [`crate::options::RagdaOptions::unhonoured`].
    pub unhonoured: Vec<Unhonoured>,
    /// `optSafe` after the pragmas.
    pub safe: bool,
    /// `optWarningMode.warnToError`, i.e. `--warning=error` in the pragma.
    pub warn_to_error: bool,
    /// The argument of every `-W`/`--warning` in the pragmas, in order, for
    /// [`crate::options::PragmaOptions::warning_words`] to append to the
    /// command line's.
    pub warning_words: Vec<String>,
    /// `OptionWarning (WarningProblem err)` for every `-W` argument
    /// `warningModeUpdate` rejected: the pragma's range and the rendered body.
    pub option_warnings: Vec<(Range, String)>,
    /// How many pragmas were read: the library's `flags:` fields plus the
    /// file's own `OPTIONS` pragmas.  Zero means neither said anything and
    /// nothing here applies beyond what the command line already carried.
    ///
    /// A library's `flags:` counts, and has to: it is the reader
    /// (`crate::pipeline::file_options`) that decides whether to fold this
    /// record back into the `Invocation`, and a library that set `--safe`
    /// with no pragma in the file is exactly the case that must not be
    /// skipped.  An **empty** `flags:` field contributes nothing —
    /// `crate::libraries::library_options` drops it — so
    /// `test/interaction/Issue5250/Issue5250.agda-lib`, which is literally
    /// `flags:` with no words, still leaves this at zero.
    pub count: usize,
    /// `optVerbose` after the pragmas, on top of the command line's.
    pub verbose: Vec<(Vec<String>, u32)>,
    /// **The whole record**, after the command line and then the file's
    /// pragmas, as `checkPragmaOptions` left it.
    ///
    /// [`FileOptions::safe`] and [`FileOptions::warn_to_error`] are two fields
    /// of this and are kept as their own for the callers that only want them.
    /// Everything else the type checker reads comes off here, through
    /// [`crate::typecheck::tc_pragma_options`] — this is the near end of the
    /// wire that ends at `TCState::set_pragma_options`.
    ///
    /// It is populated even when `count` is 0, because the *command line* can
    /// carry pragma options with no pragma in the file at all (every `.flags`
    /// file in `~/agda/test` is exactly that).
    pub pragma_options: agda_driver::interaction::options::PragmaOptions,
    /// Words of an `OPTIONS` pragma that reached **neither** table: they are
    /// not in [`FileOptions::pragma_options`] and they are not in
    /// [`FileOptions::unhonoured`], so nothing downstream can tell they were
    /// asked for.
    ///
    /// Three ways in, and all three are real:
    ///
    /// * a word `crate::options::lookup_long` does not know but
    ///   `agda-driver`'s table does (`--erased-quotients` was one until this
    ///   crate's table caught up);
    /// * a word that is not a `--long` option at all — `-W SomeWarning` in a
    ///   pragma is legal Agda and [`unhonoured`] cannot see it, because it
    ///   matches on the `--` prefix;
    /// * a pragma the driver's parser rejected as `Unrecognized option`,
    ///   which makes this module fall back to reading two fields off the raw
    ///   words and drop the rest of the record.
    ///
    /// A run whose pragma put a word in here did *not* do everything it was
    /// asked to, so `crate::pipeline::certifiable` refuses it. It does not
    /// stop the run: the file may still be rejected for a real reason, and
    /// turning that into exit 86 would lose a verdict rather than gain one.
    pub dropped: Vec<String>,
    /// Which `__CRASH_WHEN__` sites (`crate::options::crash_when_sites`) the
    /// verbosity the run ends with reaches: the command line's `-v`s, then
    /// the pragmas'.
    pub crash_when: [bool; 2],
}

/// The body of `typeError $ OptionError s`, which a pragma's options raise:
/// `OptionError s -> fwords s` (`Errors.hs:267`), the message's words
/// filled into lines.
fn option_error(s: &str) -> String {
    agda_syntax::common::pretty::render(&agda_syntax::common::pretty::fwords(s))
}

/// `checkAttributes` (`Syntax/Translation/ConcreteToAbstract.hs:4177-4211`),
/// run as `Imports.hs:1401` runs it: over every attribute the parser recorded
/// for the file (`srcAttributes`), right after `setOptionsFromSourcePragmas`.
///
/// # Why this is a whole-file pass and not a per-site guard
///
/// It used to be approximated by two guards on the *elaborated* signature
/// (`crate::typecheck`'s `domain_attributes` for `@lock`/`@♭` on a function
/// domain, `crate::pipeline::certifiable` for the declaration spelling), and
/// `@0` was not checked anywhere: `f : @0 Bool → Bool`, `c : @0 Bool → D`,
/// `{@0 b : Bool}` and `module M (@0 b : Bool)` were all exit 0 without
/// `--erasure`, where `agda` reports `[AttributeKindNotEnabled]`
/// (`scripts/soundness-leads-oracle.sh`, `RejErased*`).  Upstream checks the
/// parser's list, which has every site by construction.
///
/// The first offending attribute in source order is reported, as upstream's
/// left-to-right walk over the oldest-first `srcAttributes` does.
pub fn check_attributes(
    attrs: &[agda_syntax::concrete::attribute::Attr],
    o: &agda_driver::interaction::options::PragmaOptions,
) -> Result<(), Diagnostic> {
    use agda_syntax::common::{Lock, Quantity, RewriteAnn};
    use agda_syntax::concrete::attribute::Attribute as A;
    for a in attrs {
        let (kind, opt) = match &a.attr {
            A::RelevanceAttribute(_) | A::TacticAttribute(_) => continue,
            A::LockAttribute(Lock::IsNotLock) => continue,
            A::LockAttribute(Lock::IsLock(_)) if !o.opt_guarded() => ("Lock", "--guarded"),
            A::RewriteAttribute(RewriteAnn::IsRewrite(_)) if !o.opt_local_rewriting() => {
                ("Rewrite", "--local-rewriting")
            }
            A::QuantityAttribute(Quantity::Quantity0(_)) if !o.opt_erasure() => {
                ("Erasure", "--erasure")
            }
            A::CohesionAttribute(_) if !o.opt_cohesion() => ("Cohesion", "--cohesion"),
            A::PolarityAttribute(_) if !o.opt_polarity() => ("Polarity", "--polarity"),
            _ => continue,
        };
        let location = crate::report::src_range(&a.range).map_or(Location::NoRange, Location::Range);
        // ```haskell
        // AttributeKindNotEnabled kind opt s -> fsep $
        //   [text kind] ++
        //   pwords "attributes have not been enabled (use" ++
        //   [text opt] ++
        //   pwords "to enable them):" ++
        //   [text s]
        // ```
        // (`Errors.hs:1560`).
        use agda_syntax::common::pretty::{fsep, pwords, render, text};
        let mut ds = vec![text(kind)];
        ds.extend(pwords("attributes have not been enabled (use"));
        ds.push(text(opt));
        ds.extend(pwords("to enable them):"));
        ds.push(text(a.name.to_string()));
        return Err(Diagnostic::new(location, "AttributeKindNotEnabled", render(&fsep(ds))));
    }
    Ok(())
}

/// `setOptionsFromSourcePragmas`: the library's `flags:` and then the
/// module's own top-level `{-# OPTIONS #-}`, both on top of the command line.
///
/// ```haskell
/// srcDefaultPragmas src = map _libPragmas (srcProjectLibs src)
/// srcFilePragmas    src = [ OptionsPragma opts r | C.OptionsPragma r opts <- cpragmas ]
///
/// setOptionsFromSourcePragmas checkOpts src = do
///   mapM_ setOpts (srcDefaultPragmas src)
///   mapM_ setOpts (srcFilePragmas    src)
/// ```
///
/// **That is the whole of the precedence order**, and it is three layers, not
/// two: the command line first (it is `optPragmaOptions`, the record both
/// halves are applied *on top of*), then `library`, then the file's own
/// pragmas.  Each layer can only be overridden by a later one, so a library's
/// `flags: --safe` is in force for the file's own pragma — which is what makes
/// `{-# OPTIONS --type-in-type #-}` under such a library a `SafeFlagPragma`
/// error (step 3 below), measured against `agda` 2.9.0.
///
/// `library` is `srcDefaultPragmas`, i.e. `crate::libraries::library_options`
/// for **this** file; `Module::pragmas` is `moduleHeaderPragmas`, the pragmas
/// before the top-level module declaration, which is the only place Agda
/// honours `OPTIONS`.
///
/// Returns `Err` for a pragma Agda itself rejects — an unrecognised option, a
/// removed one, or one `checkPragmaOptions` refuses — which is a real
/// `error: [OptionError]` and exit 42, not a gap in the port.  A library's
/// `flags:` goes through exactly the same test, and the range in the
/// diagnostic is then the `.agda-lib` file's, not the source file's:
/// `flags: --nonsense-flag` gives
/// `p.agda-lib:1.1: error: [OptionError] Unrecognized option: --nonsense-flag`,
/// which is `agda`'s own rendering of the same case.
pub fn read(
    inv: &Invocation,
    library: &[agda_driver::interaction::library::base::OptionsPragma],
    m: &Module,
) -> Result<FileOptions, Diagnostic> {
    use agda_driver::interaction::options::with_default::WithDefault;
    use agda_driver::interaction::options::{
        parse_pragma_options, unsafe_pragma_options, CommandLineOptions,
    };

    let mut out = FileOptions::default();

    // Seed from the command line, so that `ragda --safe` plus a pragma
    // compose the way `setPragmaOptions` composes them: the pragma is applied
    // *on top of* `optPragmaOptions`, not instead of it.
    //
    // The command line is replayed through the *same* parser the pragma goes
    // through, rather than being transcribed field by field.  Two reasons, and
    // the second is the one that matters:
    //
    //   * `checkPragmaOptions`' coherence checks and `impliedPragmaOptions`
    //     (`--cubical` implies `--without-K` and `--two-level`, and so on) then
    //     apply to a `.flags` file exactly as they apply to a pragma, which is
    //     what upstream does — `runAgdaWithOptions` appends `words flags` to
    //     the driver's argv and the whole lot goes through `parseStandardOptions`.
    //   * every one of the 263 option-gated `test/Succeed` cases carries its
    //     options in one place or the other, and several carry them in both.
    //
    // A word `agda-driver`'s table does not know is dropped: its table is
    // incomplete in ways `crate::options`' is not (see the module header), so
    // an `Unrecognized` from it is evidence about the table.  `crate::options`
    // has already decided legality by the time `apply` recorded the word.
    let mut base = CommandLineOptions::default();
    let cli_words = command_line_pragma_words(&inv.ragda.option_words);
    if !cli_words.is_empty() {
        if let (Ok(opts), _) = parse_pragma_options(&cli_words, &base) {
            base.pragma_options = opts;
        }
    }
    if inv.agda.pragma_options.safe {
        base.pragma_options.safe = WithDefault::Value(true);
    }
    out.safe = inv.agda.pragma_options.safe || base.pragma_options.opt_safe();
    out.warn_to_error =
        inv.agda.pragma_options.warn_to_error || base.pragma_options.warning_mode.warn_to_error;
    out.pragma_options = base.pragma_options.clone();

    // `warnSafeFlagPragma`, for the **command line**.
    //
    // # Why this is here as well as inside the loop, and what it was hiding
    //
    // Upstream raises `SafeFlagPragma` in `setPragmaOptions`
    // (`TypeChecking/Monad/Options.hs:56`), which is not the pragma reader —
    // it is the one setter every source of options goes through, and
    // `setCommandLineOptions'` calls it with `optPragmaOptions opts`.  So
    // `agda --safe --allow-unsolved-metas File.agda` is refused *whether or
    // not the file contains an `OPTIONS` pragma at all*.  This port ran the
    // check only per `OPTIONS` pragma (step 3 of the loop below), so a file
    // with no pragma in it got the unsafe option for free.
    //
    // `~/agda/test/Fail/Issue2152.agda` is that file, and it is titled
    // "Option --allow-unsolved-metas is not --safe".  Its whole content is
    // `Unsolved : Set` / `Unsolved = ?`, it carries no pragma, and its
    // `.flags` is `--safe --allow-unsolved-metas`.  It was reaching exit 0
    // here **only** because call extraction gave up on the metavariable
    // behind its `?` and refused the module for an unrelated reason; the
    // moment `ExtractCalls Term`'s `MetaV` arm stopped doing that (see
    // `termination/term_check.rs`), the wrong accept underneath it became
    // visible.  That is the same shape as the sibling deviation recorded in
    // `termination/monad.rs` — a termination give-up standing in for a check
    // that was never ported — and the fix is to port the check, not to put
    // the give-up back.
    //
    // The message is rangeless because upstream's is: a `SafeFlagPragma` from
    // the command line has no `OPTIONS` pragma to point at, and
    // `Issue2152.err` is three lines with no `FILE:LINE.COL:` prefix, against
    // `SafeFlagPragmas.err`'s prefixed one.
    if out.safe {
        let unsafe_opts = unsafe_pragma_options(&base.pragma_options);
        if !unsafe_opts.is_empty() {
            return Err(Diagnostic::new(
                Location::NoRange,
                "SafeFlagPragma",
                safe_flag_pragma_message(&unsafe_opts),
            ));
        }
    }

    // `mapM_ setOpts (srcDefaultPragmas src)` and then
    // `mapM_ setOpts (srcFilePragmas src)`, in one loop because
    // `setOptionsFromPragma` is the same function for both and every step
    // below — legality, `checkPragmaOptions`, `warnSafeFlagPragma`,
    // `unhonoured` — has to apply to a library's `flags:` exactly as it
    // applies to a file's own `OPTIONS`.  Chained rather than concatenated so
    // that no `Vec` of borrowed words is built for the common case of no
    // library at all.
    let from_library = library
        .iter()
        .map(|p| (&p.strings[..], &p.range));
    let from_file = m.pragmas.iter().filter_map(|p| match p {
        Pragma::OptionsPragma(range, words) => Some((&words[..], range)),
        _ => None,
    });
    // The first `-W` any pragma carried, for the decision after the loop.
    let mut saw_warning: Option<(String, Range)> = None;
    // `_optVerbose` as the pragmas extend it: on top of the command line's,
    // because `setPragmaOptions` applies the pragma to `optPragmaOptions`.
    let mut verbosity = inv.agda.pragma_options.verbose.0.clone();
    // The last `-v` a pragma carried, to name in the refusal below.
    let mut last_verbose: Option<(String, Range)> = None;
    for (words, range) in from_library.chain(from_file) {
        out.count += 1;

        // 0. GetOpt's reading of the two short pragma options, `-v` and
        //    `-W`, as the long words `crate::options` and [`unhonoured`]
        //    know how to classify.  See [`long_spellings`].
        let (longs, shorts_left) = long_spellings(words);
        // A word that is no option at all: nothing below can classify it.
        let any_short_left = !shorts_left.is_empty();
        out.dropped.extend(shorts_left);

        // 1. Does the option exist, and has it been removed?  This crate's
        //    table is the authority; see the module documentation.
        for w in longs.iter() {
            // `--exact-split` is `-W` of the three `exactSplitWarnings`
            // (`Options/Base.hs:1308-1310`); see `crate::options::apply`.
            if let Some(no) = crate::options::exact_split_prefix(w) {
                for x in crate::options::EXACT_SPLIT_WARNINGS {
                    out.warning_words.push(format!("{no}{x}"));
                }
            }
            // `-W X`, `-WX` and `--warning=X` are one option.  Collected
            // whole, because `-WnoX` is what decides whether `X` is enabled
            // and therefore whether `-Werror` promotes it; see
            // [`crate::options::PragmaOptions::warning_words`].
            if let Some(a) = w.strip_prefix("--warning=") {
                // `warningModeFlag` (`Options/Base.hs:1290-1293`):
                //
                //     Left err  -> o <$ tell1 (WarningProblem err)
                //
                // an argument `warningModeUpdate` rejects is not an error but
                // a `WarningProblem` warning, raised at the pragma, and the
                // mode is left as it was (`crate::warnings::warning_mode`
                // skips the word the same way).  Printed
                // `pretty (prettyWarningModeError err) <+> "See --help=warning."`
                // (`:750`, `Options/Warnings.hs:97-106`).
                if let Err(e) =
                    agda_driver::interaction::options::warnings::warning_mode_update(a)
                {
                    use agda_driver::interaction::options::warnings::WarningModeError as E;
                    let msg = match e {
                        E::Unknown(w) => format!("Unknown warning flag: {w}."),
                        E::NoNoError(w) => format!(
                            "You may only turn off benign warnings. The warning {w} \
                             is a non-fatal error and thus cannot be ignored."
                        ),
                        E::NoUnusedImportsAll => "-WnoUnusedImports=all is not supported, \
                                                  use -WnoUnusedImports instead."
                            .to_owned(),
                    };
                    out.option_warnings
                        .push((range.clone(), format!("{msg} See --help=warning.")));
                }
                out.warning_words.push(a.to_owned());
                saw_warning.get_or_insert_with(|| (w.clone(), range.clone()));
            }
            if let Some(a) = w.strip_prefix("--verbose=") {
                // `parse_pragma_options` (step 2) is what rejects a malformed
                // one, with upstream's message; a word it accepts parses here.
                if let Ok(s) = crate::options::parse_verbose(a) {
                    verbosity.push(s);
                    last_verbose = Some((w.clone(), range.clone()));
                }
            }
            let Some(body) = w.strip_prefix("--") else {
                // `long_spellings` only returns `--` words.
                out.dropped.push(w.clone());
                continue;
            };
            {
                let name = body.split('=').next().unwrap_or(body);
                match crate::options::lookup_long(name) {
                    // Unrecognised only if *neither* table has heard of it.
                    // Each is incomplete in the other's direction, and a
                    // name in either is a name `agda` accepts: ours knows
                    // `--local-rewriting`, the driver's knows
                    // `--erased-quotients`.  `test/Succeed/Quotient.agda`
                    // measured the second half of that.
                    None if !driver_knows(name) => {
                        // Upstream's `getOptSimple` reports every bad word of
                        // the pragma in one message ("Unrecognized options:"
                        // and then the "Option error:" block), reflowed
                        // together.  The one-word message is that text only
                        // when no other word of the pragma can be bad: any
                        // other unknown word, or any `=` argument (which
                        // GetOpt may reject), and the body is left out.
                        let lone = longs.iter().filter(|v| *v != w).all(|v| {
                            let b = v.strip_prefix("--").unwrap_or(v);
                            !b.contains('=')
                                && (crate::options::lookup_long(b).is_some() || driver_knows(b))
                        }) && !any_short_left;
                        let body = if lone {
                            option_error(&crate::options::unrecognized_message(w))
                        } else {
                            String::new()
                        };
                        return Err(Diagnostic::new(location(range), "OptionError", body));
                    }
                    // Known to `agda-driver` and not to us: `parse_pragma_options`
                    // will apply it, but `unhonoured` cannot classify it, so
                    // this run cannot claim to have obeyed it.
                    None => out.dropped.push(w.clone()),
                    Some(f) => {
                        if let Effect::Removed(remark) = f.effect {
                            return Err(Diagnostic::new(
                                location(range),
                                "OptionError",
                                option_error(&crate::options::removed_message(f.long, remark)),
                            ));
                        }
                    }
                }
            }
        }

        // 2. Is the *combination* coherent, and what does it come to?
        //    `checkPragmaOptions` is `agda-driver`'s, and so is the record
        //    `optSafe` is read out of.  An `Unrecognized` verdict from it is
        //    about its own table's coverage and is dropped.
        let (result, _warnings) = parse_pragma_options(words, &base);
        match result {
            Ok(opts) => {
                out.safe = opts.opt_safe();
                out.warn_to_error = opts.warning_mode.warn_to_error;
                base.pragma_options = opts;
                out.pragma_options = base.pragma_options.clone();
            }
            Err(e) if e.starts_with("Unrecognized option") => {
                // The driver's table does not have every name ours does, so
                // fall back to reading the two fields we need off the words.
                // The *record* is not updated at all in this arm, so every
                // word of this pragma is dropped as far as the type checker
                // is concerned, whatever `crate::options` made of it.
                out.dropped.extend(words.iter().cloned());
                for w in words.iter() {
                    match w.as_str() {
                        "--safe" => out.safe = true,
                        "--no-safe" => out.safe = false,
                        "-Werror" | "--warning=error" | "-Werror=all" => {
                            out.warn_to_error = true
                        }
                        "-Wnoerror" | "--warning=noerror" => out.warn_to_error = false,
                        _ => {}
                    }
                }
            }
            Err(e) => {
                return Err(Diagnostic::new(
                    location(range),
                    "OptionError",
                    option_error(&e),
                ))
            }
        }

        // 3. `warnSafeFlagPragma`: under `--safe`, an option in
        //    `unsafePragmaOptions` is a `SafeFlagPragma` warning, and
        //    `SafeFlagPragma` is in `errorWarnings`, so it is an error.
        //
        //    This is the other half of the patch, and it is the half that
        //    `--safe` exists for: `{-# OPTIONS --safe --type-in-type #-}`
        //    has to be refused *by the option reader*, because nothing
        //    further down will ever notice.  Seven `test/Fail` cases, among
        //    them `SafeFlagPragmas`, which asks for seven of them at once.
        if out.safe {
            let unsafe_opts = unsafe_pragma_options(&base.pragma_options);
            if !unsafe_opts.is_empty() {
                return Err(Diagnostic::new(
                    location(range),
                    "SafeFlagPragma",
                    safe_flag_pragma_message(&unsafe_opts),
                ));
            }
        }

        // 4. Is each option obeyed?  `--warning` is decided once, below,
        //    because whether it is obeyed depends on the *final* warning mode.
        for w in longs.iter() {
            if w.starts_with("--warning=") {
                continue;
            }
            if let Some(u) = unhonoured(w, range) {
                out.unhonoured.push(u);
            }
        }
    }

    // `-W` in a pragma, decided against the warning mode the run ends with.
    //
    // `warnings'` (`TypeChecking/Warnings.hs:141`) consults the warning set
    // in exactly one place that can change an exit code: `if wError &&
    // enabled`.  Without `warn2Error` the set decides only what is *printed*
    // (`addWarning`), and the always-fatal `errorWarnings` cannot be taken
    // out of it — `-WnoX` for one of them is refused by `warningModeUpdate`
    // (`Options/Warnings.hs:133`) and the `ignore` set *is* `errorWarnings`
    // (`:150`); an unknown name is a `WarningProblem` warning, fatal only under
    // `-Werror` too (`Fail/UnknownWarning` is fatal because its `.flags` is
    // `-W error`).  So when the run ends with `warn_to_error` off, a pragma's
    // `-W` words cannot move the exit code and are honoured — `crate::warnings`
    // reads the same words for what it prints and promotes.  With it on, this
    // build would have to raise every warning `agda` can to certify a clean
    // run, which it cannot, so the option is unhonoured exactly as the command
    // line's `-W` is (`crate::options`' `warning` row).
    if let Some((w, range)) = saw_warning {
        if out.warn_to_error {
            if let Some(u) = unhonoured(&w, &range) {
                out.unhonoured.push(u);
            }
        }
    }

    // `-v` in a pragma: honoured (it changes only what is printed) unless the
    // verbosity the run *ends* with reaches a `__CRASH_WHEN__`; see
    // [`crate::options::verbosity_may_crash`].  Decided on the final trie,
    // the command line's settings first, because a later `-v tc.proj:5` takes
    // back what an earlier `-v tc:1000` gave.
    if let Some((w, range)) = last_verbose {
        // An interaction load reports upstream's debug output for the keys
        // it enables as `agda2-verbose` responses (`reportSLn` under
        // `--interaction`; `test/interaction/Positivity-not-even-once`'s
        // `-vtc.pos.graph:5`, `Issue7863`'s `-v interaction.case:40`).  This
        // port prints none, so the transcript would be missing them.
        if inv.ragda.interaction_load && verbosity.iter().any(|(_, n)| *n > 0) {
            out.unhonoured.push(Unhonoured {
                flag: format!("{w} (in an OPTIONS pragma at {})", pretty_range(&range)),
                stage: crate::pipeline::Stage::TypeCheck,
                detail: "debug output (-v) in an interaction load: the agda2-verbose \
                         responses agda sends are not produced",
            });
        }
    }
    // The `__CRASH_WHEN__` sites the final verbosity reaches go to the type
    // checker, which refuses where agda would crash
    // (`agda_tc::monad::options::PragmaOptions::crash_proj_like`); a run that
    // never reaches the guarded code is unaffected, as upstream.
    out.crash_when = crate::options::crash_when_sites(&verbosity);
    out.verbose = verbosity;
    Ok(out)
}

/// The options a builtin module (`isBuiltinModule`) is checked under when
/// another module imports it: its library's and its own pragmas over the
/// defaults, **not** over the command line's pragma options.
///
/// Upstream never re-checks a builtin module because the options changed
/// (`whenNothingM (isBuiltinModule fi)` around
/// `recheckBecausePragmaOptionsChanged`, `Imports.hs:1150`): its interface is
/// the one built when Agda was installed, under the default options and its
/// own `OPTIONS` pragma, whatever the command line now says.  That is the
/// interface whose `iOptionsUsed` the importer's `checkOptionsCompatible`
/// reads, so an `agda --safe` file importing `Agda.Builtin.Equality.Rewrite`
/// (no `--safe` in its pragma) is a `CoInfectiveImport`.  Seeding the
/// builtin's options from the command line made it look `--safe` and the
/// import compatible.
pub fn read_imported_builtin(
    inv: &Invocation,
    library: &[agda_driver::interaction::library::base::OptionsPragma],
    m: &Module,
) -> Result<FileOptions, Diagnostic> {
    // `mapM_ setOptionsFromPragma (libOptions ++ iFilePragmaOptions i)`
    // (`Imports.hs:1146`) on top of the command line, for its errors alone:
    // `agda --rewriting` on a file importing `Agda.Builtin.Nat`, whose pragma
    // says `--safe`, is a `SafeFlagPragma` at the `import`.  The primitive
    // modules are no exception: `loadDecodedModule` runs it for every
    // interface it loads, and `importPrimitiveModules` loads them for every
    // file, so `agda --safe --with-K` on any file is a `SafeFlagPragma`
    // ("--cubical=compatible and --with-K": `Agda.Primitive`'s pragma says
    // `--cubical-compatible`).
    read(inv, library, m)?;
    let mut own = inv.clone();
    own.ragda.option_words.clear();
    own.agda.pragma_options = crate::options::PragmaOptions {
        verbose: inv.agda.pragma_options.verbose.clone(),
        ..Default::default()
    };
    read(&own, library, m)
}

/// GetOpt's reading of a pragma's short options, which are exactly two:
/// `-v` (`--verbose`) and `-W` (`--warning`) are the only `pragmaOptions`
/// with a short name (`Options/Base.hs:1507`, `:1817`), and both are `ReqArg`,
/// so the argument is either attached (`-vtc:10`, `-WnoX`) or the next word
/// (`-v tc:10`, `-W X`).
///
/// Returns every option as a `--long=arg` word, in order, and separately the
/// words that are not options at all, which nothing here can classify.
/// [`parse_pragma_options`](agda_driver::interaction::options::parse_pragma_options)
/// still gets the original words: this is for *this* crate's tables, which
/// key on long names.
///
/// Before this, any word without a `--` prefix was dropped wholesale, so a
/// `-v` that upstream obeys by printing more, and a `-W` that `crate::warnings`
/// already read, both made the run uncertifiable; and `-W X` as two words was
/// collected as the empty warning `""` while `X` went missing.
fn long_spellings(words: &[String]) -> (Vec<String>, Vec<String>) {
    let mut longs = Vec::with_capacity(words.len());
    let mut other = Vec::new();
    let mut i = 0;
    while i < words.len() {
        let w = &words[i];
        i += 1;
        if w.starts_with("--") {
            // GetOpt's `ReqArg` takes `--warning X` as well as `--warning=X`
            // (`test/Succeed/Issue3989.agda`: `--warning ShadowingInTelescope`).
            // Without the join the argument was dropped as a stray word and
            // the bare `--warning` was refused as unhonoured.
            if matches!(w.as_str(), "--warning" | "--verbose") {
                if let Some(next) = words.get(i) {
                    i += 1;
                    longs.push(format!("{w}={next}"));
                    continue;
                }
            }
            longs.push(w.clone());
            continue;
        }
        let long = match w.get(..2) {
            Some("-v") => "verbose",
            Some("-W") => "warning",
            _ => {
                other.push(w.clone());
                continue;
            }
        };
        let attached = &w[2..];
        let arg = if !attached.is_empty() {
            attached
        } else if let Some(next) = words.get(i) {
            i += 1;
            next.as_str()
        } else {
            // `-v` with nothing after it: `parse_pragma_options` reports it.
            other.push(w.clone());
            continue;
        };
        longs.push(format!("--{long}={arg}"));
    }
    (longs, other)
}

/// One pragma word, resolved against [`crate::options`]' table.
///
/// `None` when the option is honoured, vacuous, or is not an option at all
/// (a bare word, which `parse_pragma_options` has already rejected if it is
/// not allowed).  The `Removed`/`Renamed` effects do not arise here: a
/// removed option has already produced an `OptionError` above, because
/// `deadPragmaOptions` carries upstream's own message for it.
fn unhonoured(word: &str, range: &Range) -> Option<Unhonoured> {
    let name = word.strip_prefix("--")?;
    let name = name.split('=').next().unwrap_or(name);
    let found = crate::options::lookup_long(name)?;
    match found.effect {
        Effect::Unhonoured(stage, detail) => Some(Unhonoured {
            // The range goes in the flag, not the detail, because the
            // `unimplemented` marker is one line and this is the only place
            // that can say *which* pragma is responsible when a file has
            // several.
            flag: format!("{word} (in an OPTIONS pragma at {})", pretty_range(range)),
            stage,
            detail,
        }),
        // `Renamed` costs what its replacement costs: upstream warns
        // (`OptionRenamed`, not an error warning) and runs the replacement.
        Effect::Renamed(new) => crate::options::renamed_cost(found.long, new).map(|u| Unhonoured {
            flag: format!("{word} (in an OPTIONS pragma at {})", pretty_range(range)),
            stage: u.stage,
            detail: u.detail,
        }),
        Effect::Removed(_) => Some(Unhonoured {
            flag: format!("{word} (in an OPTIONS pragma at {})", pretty_range(range)),
            stage: crate::pipeline::Stage::TypeCheck,
            detail: "the option is accepted and recorded in TCState's \
                     PragmaOptions, but this build does not implement what it \
                     switches on",
        }),
        Effect::Honoured | Effect::Vacuous(_) => None,
    }
}

/// The command-line words that are *pragma* options, in order.
///
/// [`crate::options::RagdaOptions::option_words`] holds every long-form word
/// the command line carried; `agda-driver`'s `pragmaOptions()` table is the
/// authority on which of them `parsePragmaOptions` can take, and anything else
/// (`-i`, `--library`, `--dump-cst`) would be a `Bad option in pragma` error.
/// So the list is filtered against that table, by name, before it is replayed.
fn command_line_pragma_words(words: &[String]) -> Vec<String> {
    let table = crate::options::pragma_option_names();
    words
        .iter()
        .filter(|w| {
            let Some(body) = w.strip_prefix("--") else {
                return false;
            };
            let name = body.split('=').next().unwrap_or(body);
            table.contains(name)
        })
        .cloned()
        .collect()
}

/// Is `name` one of the options `agda-driver`'s `deadPragmaOptions ++
/// pragmaOptions` lists?  The second half of the "neither table has heard of
/// it" test; see the call site.
fn driver_knows(name: &str) -> bool {
    // `dead_pragma_options_and_pragma_options` is the concatenation and is
    // not re-exported from `base`; the two halves are.
    use agda_driver::interaction::options::{dead_pragma_options, pragma_options};
    let has = |t: &[agda_driver::interaction::options::getopt::OptDescr<_>]| {
        t.iter().any(|o| o.long.iter().any(|l| *l == name))
    };
    has(&dead_pragma_options()) || has(&pragma_options())
}

/// The body of a `SafeFlagPragma`, for either source of options.
///
/// ```haskell
/// [ fwords $ singPlural (words =<< xs) id (++ "s")
///     "The --safe mode does not allow OPTIONS pragma" ]
/// ```
///
/// `singPlural` counts **words**, not flags, and `xs` is the flag list — so
/// the plural is decided by `length (concatMap words xs)`.  One flag spelled
/// as one word (`--allow-unsolved-metas`) is singular; one spelled as four
/// (`--cubical=compatible and --with-K`) is plural, and so is any two flags.
/// `test/Fail/Issue2152.err` is the singular golden and
/// `test/Fail/SafeFlagPragmas.err` the plural one.
fn safe_flag_pragma_message(unsafe_opts: &[&'static str]) -> String {
    let words: usize = unsafe_opts.iter().map(|s| s.split_whitespace().count()).sum();
    format!(
        "The --safe mode does not allow OPTIONS pragma{}\n{}",
        if words == 1 { "" } else { "s" },
        unsafe_opts.join("\n")
    )
}

/// Where an option error is raised: at the pragma (`setCurrentRange`), whose
/// intervals the interaction load's error highlighting paints.
fn location(r: &Range) -> Location {
    crate::pipeline::note_raised_range(r);
    crate::report::src_range(r).map_or(Location::NoRange, Location::Range)
}

fn pretty_range(r: &Range) -> String {
    match crate::report::src_range(r) {
        Some(s) => s.to_string(),
        None => "<unknown position>".to_owned(),
    }
}

/// Whether any declaration *inside* the module carries an `OPTIONS` pragma.
///
/// Agda **ignores** those, with a `UselessPragma` warning
/// ("Option pragma only allowed at beginning of file, before top module") —
/// `test/Succeed/Issue1076.agda` is the regression test, and it is in
/// `Succeed`, so this is not an error and must not be made one.
/// `UselessPragma` is not in `errorWarnings`.
///
/// Kept as a query anyway, and reported in `--dump-ast`'s notes, because
/// "there is a `--safe` in this file that nothing read" is worth being able
/// to see even when the reason it was not read is that Agda would not have
/// read it either.
pub fn misplaced(m: &Module) -> Option<Range> {
    fn walk(ds: &[agda_syntax::concrete::Declaration]) -> Option<Range> {
        use agda_syntax::concrete::Declaration as D;
        for d in ds {
            let found = match d {
                D::Pragma(p) => match &**p {
                    Pragma::OptionsPragma(r, _) => Some(r.clone()),
                    _ => None,
                },
                D::Private(_, _, ds) | D::Abstract(_, ds) | D::InstanceB(_, ds) => walk(ds),
                D::Mutual(_, ds) => walk(ds),
                D::Module(_, m) => walk(&m.decls),
                _ => None,
            };
            if found.is_some() {
                return found;
            }
        }
        None
    }
    walk(&m.decls)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `--safe` must be *known to the table*, whatever its effect.
    ///
    /// This test used to assert the opposite of what it asserts now: that
    /// `--safe` is recorded as **unhonoured**.  That was the right invariant
    /// while the flag was refused, and it was load-bearing — if `lookup_long`
    /// stopped knowing the name, [`unhonoured`] would return `None` for a
    /// *missing* entry and the pragma would go back to doing nothing at all,
    /// which is the bug this module exists to fix.
    ///
    /// `--safe` is now `Effect::Honoured`, so `unhonoured` returns `None` —
    /// and the whole danger is that it returns `None` for the old reason
    /// instead of the new one.  So the test asks the table directly, and both
    /// halves matter: the name resolves, *and* it resolves to the effect that
    /// means "obeyed" rather than to one that means "excused".
    /// `Effect::Vacuous` would be the bug, because `--safe` can never be a
    /// no-op.
    ///
    /// That it is genuinely obeyed is pinned elsewhere, by files rather than
    /// by tables: `tests/exit_codes.rs`'s `safe_flag_terminating_is_fatal`,
    /// `safe_flag_pragma_is_fatal` and `safe_flag_postulate_is_fatal`.
    #[test]
    fn safe_in_a_pragma_resolves_and_is_obeyed() {
        let f = crate::options::lookup_long("safe").expect("--safe must resolve");
        assert!(
            matches!(f.effect, Effect::Honoured),
            "--safe resolved to {:?}; Vacuous would be a soundness bug and \
             Unhonoured would mean this test should be checking `unhonoured` \
             instead",
            f.effect
        );
        assert!(unhonoured("--safe", &Range::None).is_none());
    }

    /// GetOpt's two spellings of each short pragma option, and a bare word
    /// left alone.  `-W X` as two words used to be collected as the warning
    /// `""` with `X` dropped.
    #[test]
    fn short_pragma_options_read_as_long_ones() {
        let w = |s: &[&str]| s.iter().map(|x| (*x).to_owned()).collect::<Vec<_>>();
        let (longs, other) = long_spellings(&w(&[
            "-v",
            "tc.lhs:50",
            "-vtc.cc:15",
            "-W",
            "ThisIsAnUnknownWarning",
            "-WnoTerminationIssue",
            "--safe",
            "bare",
        ]));
        assert_eq!(
            longs,
            w(&[
                "--verbose=tc.lhs:50",
                "--verbose=tc.cc:15",
                "--warning=ThisIsAnUnknownWarning",
                "--warning=noTerminationIssue",
                "--safe",
            ])
        );
        assert_eq!(other, w(&["bare"]));
        // A trailing `-v` has no argument: left for `parse_pragma_options`.
        assert_eq!(long_spellings(&w(&["-v"])).1, w(&["-v"]));
    }

    #[test]
    fn an_honoured_option_costs_nothing() {
        assert!(unhonoured("--no-libraries", &Range::None).is_none());
    }

    /// A bare word (a backend name, say) is not an option and must not be
    /// mistaken for one.
    #[test]
    fn a_bare_word_is_not_an_option() {
        assert!(unhonoured("safe", &Range::None).is_none());
        assert!(unhonoured("-i", &Range::None).is_none());
    }
}

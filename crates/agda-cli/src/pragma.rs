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
//! of soundness bug in `docs/SOUNDNESS-AUDIT.md` (§5, and §10's number one),
//! because the entire point of `--safe` is a soundness guarantee and the guard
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
    for (words, range) in from_library.chain(from_file) {
        out.count += 1;

        // 1. Does the option exist, and has it been removed?  This crate's
        //    table is the authority; see the module documentation.
        for w in words.iter() {
            // `-W X` is written `-WX` in a pragma (the pragma is a word list,
            // not a command line), and `--warning=X` is the long spelling of
            // the same thing.  Both are collected whole, because `-WnoX` is
            // what decides whether `X` is enabled and therefore whether
            // `-Werror` promotes it; see
            // [`crate::options::PragmaOptions::warning_words`].
            if let Some(a) = w
                .strip_prefix("--warning=")
                .or_else(|| w.strip_prefix("-W").filter(|_| !w.starts_with("--")))
            {
                out.warning_words.push(a.to_owned());
            }
            let Some(body) = w.strip_prefix("--") else {
                // Not a long option, so neither [`unhonoured`] below nor
                // `crate::options` will ever see it.  `-W SomeWarning` in a
                // pragma is the case that matters and it is legal Agda.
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
                        return Err(Diagnostic::new(
                            location(range),
                            "OptionError",
                            crate::options::unrecognized_message(w),
                        ))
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
                                crate::options::removed_message(f.long, remark),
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
                    // `OptionError` is a plain `String` upstream too; its
                    // `Doc` is `text`, so no further layout is applied.
                    e.trim_end().to_owned(),
                ))
            }
        }

        // 3. `warnSafeFlagPragma`: under `--safe`, an option in
        //    `unsafePragmaOptions` is a `SafeFlagPragma` warning, and
        //    `SafeFlagPragma` is in `errorWarnings`, so it is an error.
        //
        //    This is the other half of §5's patch, and it is the half that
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

        // 4. Is each option obeyed?
        for w in words.iter() {
            if let Some(u) = unhonoured(w, range) {
                out.unhonoured.push(u);
            }
        }
    }
    Ok(out)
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
        // `Renamed` is `Unhonoured` in effect: upstream warns and runs the
        // replacement, and the replacement is a pragma option we do not obey.
        Effect::Renamed(_) | Effect::Removed(_) => Some(Unhonoured {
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
    use agda_driver::interaction::options::pragma_options;
    let table = pragma_options();
    words
        .iter()
        .filter(|w| {
            let Some(body) = w.strip_prefix("--") else {
                return false;
            };
            let name = body.split('=').next().unwrap_or(body);
            table.iter().any(|o| o.long.iter().any(|l| *l == name))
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

fn location(r: &Range) -> Location {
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
    /// which is `docs/SOUNDNESS-AUDIT.md` §5.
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

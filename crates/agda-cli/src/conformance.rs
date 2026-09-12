//! The conformance-harness handshake: `ragda --conformance-capabilities`.
//!
//! **Not an Agda flag, and not an Agda concept.**  Upstream has nothing like
//! it.  It exists because of one property of the upstream test suites: under
//! `-v0` a passing `Succeed` case produces *no output at all*
//! (`docs/TEST-SUITES.md` §8.1), so a binary that does nothing and exits 0
//! would "pass" 1908 of the 2069 cases without reading a character of Agda.
//! The harness therefore refuses to credit a pass to any binary that has not
//! first said what it implements, and classifies every case `unsupported`
//! instead (`crates/conformance/src/main.rs`, the honesty rules).
//!
//! # The wire format
//!
//! ```text
//! $ ragda --conformance-capabilities
//! conformance-capabilities 1
//! suites: Succeed Fail
//! ```
//!
//! Derived from the harness's parser, `fn handshake` in
//! `crates/conformance/src/main.rs`, which is the only thing that reads this:
//!
//! * stdout and stderr are concatenated and split into lines; each line is
//!   `trim`med;
//! * a line that **starts with** `conformance-capabilities` sets *advertised*,
//!   **but only if the process also exited 0**;
//! * a line that starts with `suites:` contributes its remainder, split on
//!   whitespace, to the advertised suite set;
//! * every other line is ignored, so extra human-readable lines are safe;
//! * anything else at all — a non-zero exit, no output, a binary that does not
//!   know the flag — means "implements nothing".
//!
//! The suite names are the harness's own spellings, `Suite::name` in
//! `crates/conformance/src/suite.rs`; they are matched exactly, not
//! case-insensitively, by `Capabilities::supports`.
//!
//! # What advertising a suite means
//!
//! It is a claim that this binary can be *driven* through that suite's
//! protocol and produce the answer the suite is judged on — not a claim that
//! the answers are right.  Being wrong is what `fail` is for.  So the list
//! must not include a suite whose cases cannot even reach the front end: the
//! harness would then record 4554 `fail`s where the truth is "not ported
//! yet", which is the same dishonesty as the silent-success problem, pointed
//! the other way.

/// The flag itself.  One place, so the option table and the documentation
/// cannot drift apart.
#[allow(dead_code)] // Used by the tests, and by anything that spells the flag.
pub const FLAG: &str = "--conformance-capabilities";

/// The protocol version printed on the first line.  Bump only if the wire
/// format changes; the harness accepts any suffix today but reads this.
pub const PROTOCOL_VERSION: u32 = 1;

/// Every suite name the harness knows, in `Suite::all()` order.
///
/// Mirrors `Suite::name` in `crates/conformance/src/suite.rs`.  Kept here as
/// the vocabulary [`advertised_suites`] must draw from: a name that is not on
/// this list is silently ignored by the harness, which would look like a
/// working handshake that credits nothing.
#[allow(dead_code)] // The vocabulary; the tests are what check membership.
pub const KNOWN_SUITES: &[&str] = &[
    "Succeed",
    "Fail",
    "Bugs",
    "LibSucceed",
    "CubicalSucceed",
    "UserManual",
    "Perf",
    "BuildSucceed",
    "BuildFail",
    "Interaction",
    "Compiler",
    "LaTeXAndHTML",
    "Interactive",
    "Internal",
];

/// The suites whose protocol is a plain `ragda [FLAGS] FILE` invocation, so
/// that the only thing standing between `ragda` and a verdict on them is the
/// front end itself.
///
/// Taken from `suite::plan` in `crates/conformance/src/suite.rs`: these seven
/// pass flags and one file and read the exit code and the output.  The rest
/// need a different protocol — `BuildSucceed` and `BuildFail` need
/// `--build-library`, `Interaction` needs `--interaction` plus a scripted
/// stdin and a golden transcript, and `Compiler`/`LaTeXAndHTML`/`Interactive`/
/// `Internal` are discovery-only in the harness.
///
/// `--interaction` *does* exist now (`crate::interaction`), but the suite is
/// still not claimed: `scripts/score.sh` measures 3 of its 523 cases passing,
/// and a handshake is a claim about being able to reach a verdict, not about
/// having the flag.
const FILE_MODE_SUITES: &[&str] = &[
    "Succeed",
    "Fail",
    "Bugs",
    "LibSucceed",
    "CubicalSucceed",
    "UserManual",
    "Perf",
];

/// Can the front end carry a real test case to a verdict?
///
/// It cannot, today, but the obstacle has moved twice.
///
/// 1. ~~**The option table.**~~  Done.  Every option name `agda` 2.9.0
///    accepts is now in [`crate::options`]'s table, so the flags every suite
///    passes (`--ignore-interfaces`, `--no-libraries`, `--double-check`,
///    `--vim`, `-v0`, `-i.`, `--ghc-flag=…`, `+RTS … -RTS`) are accepted
///    rather than exiting 71.  Measured over all 4702 case files in
///    `~/agda/test`: **0** option errors.
/// 2. ~~**The lexer and the parser.**~~  Done.
/// 3. ~~**The scope checker.**~~  Done, and wired: `pipeline::run` now runs
///    [`crate::pipeline::Stage::ScopeCheck`] on every input.  Measured with
///    `--dump-ast` over the 4922 case files of `~/agda/test` that are not the
///    three known parser pathologies: 3254 reached the end of scope checking,
///    560 produced a diagnostic, 1106 reported a stage or a construct that is
///    not ported.
/// 4. **The type checker.**  `agda_tc` does not exist, so every file that
///    scope-checks stops at [`crate::pipeline::Stage::TypeCheck`] and exits
///    86.  *This* is what makes the answer unobtainable: a `Succeed` case is
///    judged on type checking succeeding silently, and a `Fail` case on the
///    text of a type error.
///
/// So the list stays empty.  Advertising `Succeed` now would convert ~1900
/// honest `unsupported` verdicts into `fail`s whose real cause is "not ported
/// yet", which is the dishonesty this module exists to prevent, pointed the
/// other way (see the note at the top).
///
/// Flip this to `true` when the type checker lands.  Nothing else in this
/// module needs to change; see `docs/RECONCILE.md` item 19.
const fn front_end_reaches_a_verdict() -> bool {
    false
}

/// The suites this build advertises.
///
/// Empty while [`front_end_reaches_a_verdict`] is false.  An empty list is a
/// *successful* handshake with nothing claimed, which is strictly better than
/// no handshake: the harness then reports every case as
/// `binary does not advertise suite Succeed` rather than
/// `binary does not answer --conformance-capabilities`, and `--fast-unsupported`
/// can skip the executions entirely.
pub fn advertised_suites() -> &'static [&'static str] {
    if front_end_reaches_a_verdict() {
        FILE_MODE_SUITES
    } else {
        &[]
    }
}

/// The whole handshake, newline-terminated, exactly as it goes to stdout.
///
/// The two protocol lines come first; the trailing `note:` lines are ignored
/// by the harness's parser and are there for whoever runs the flag by hand.
pub fn render() -> String {
    let suites = advertised_suites();
    let mut out = format!("conformance-capabilities {PROTOCOL_VERSION}\n");
    // No trailing space when the list is empty: the harness trims the line, but
    // the output is read by people too.
    if suites.is_empty() {
        out.push_str("suites:\n");
    } else {
        out.push_str(&format!("suites: {}\n", suites.join(" ")));
    }
    out.push_str(&format!(
        "note: {} {}, tracking Agda {}\n",
        crate::PROGRAM_NAME,
        crate::VERSION,
        crate::AGDA_VERSION
    ));
    if suites.is_empty() {
        out.push_str(
            "note: no suite is claimed yet: this build lexes, parses and scope\n\
             note: checks, but has no type checker, so no case can reach the\n\
             note: verdict it is judged on and every case is honestly unsupported\n",
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The harness's `fn handshake`, reimplemented from
    /// `crates/conformance/src/main.rs` so that a change to our output that
    /// breaks it fails here rather than silently scoring zero.
    fn harness_parse(text: &str, exit_status_success: bool) -> (bool, Vec<String>) {
        let mut advertised = false;
        let mut suites = Vec::new();
        for line in text.lines() {
            let line = line.trim();
            if line.starts_with("conformance-capabilities") && exit_status_success {
                advertised = true;
            } else if let Some(rest) = line.strip_prefix("suites:") {
                for s in rest.split_whitespace() {
                    suites.push(s.to_owned());
                }
            }
        }
        (advertised, suites)
    }

    #[test]
    fn the_harness_reads_what_we_print() {
        let (advertised, suites) = harness_parse(&render(), true);
        assert!(advertised, "the harness would not see an advertisement");
        assert_eq!(suites, advertised_suites().to_vec());
    }

    /// The advertisement is conditional on exit 0, so a build that ever
    /// returned non-zero for this flag would advertise nothing at all.
    #[test]
    fn a_non_zero_exit_would_advertise_nothing() {
        let (advertised, _) = harness_parse(&render(), false);
        assert!(!advertised);
    }

    /// A suite name the harness does not know is not an error there — it is
    /// simply never matched, so it would look like a working handshake that
    /// credits nothing.
    #[test]
    fn every_advertised_suite_is_a_name_the_harness_knows() {
        for s in advertised_suites() {
            assert!(KNOWN_SUITES.contains(s), "{s} is not a harness suite name");
        }
        for s in FILE_MODE_SUITES {
            assert!(KNOWN_SUITES.contains(s), "{s} is not a harness suite name");
        }
    }

    /// Exactly one `suites:` line: two would be merged by the harness, which
    /// is legal but makes the output ambiguous to read.
    #[test]
    fn exactly_one_protocol_line_of_each_kind() {
        let text = render();
        assert_eq!(
            text.lines()
                .filter(|l| l.starts_with("conformance-capabilities"))
                .count(),
            1
        );
        assert_eq!(text.lines().filter(|l| l.starts_with("suites:")).count(), 1);
        assert!(text.ends_with('\n'));
    }

    /// The suites we would claim once the front end lands must be file-mode
    /// ones; `--build-library` and `--interaction` are separate modes.
    #[test]
    fn no_claim_on_a_mode_we_do_not_have() {
        for s in FILE_MODE_SUITES {
            assert!(!["BuildSucceed", "BuildFail", "Interaction"].contains(s));
        }
    }
}

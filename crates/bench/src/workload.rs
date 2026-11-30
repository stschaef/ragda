//! Workloads, subjects, and the one rule that keeps the scoreboard honest.
//!
//! # Depth: why a front-end number never sits next to a typecheck number
//!
//! `agda` 2.9.0 type checks. `ragda` does not: today it reads a file, reports
//! which pipeline stage is missing, and exits 86. Printing those two wall
//! clocks in the same column would be the single most misleading thing this
//! harness could do, so it cannot: every result carries a [`Depth`], the
//! reporter groups strictly by depth, and cross-depth ratios are emitted as
//! `null` with a reason rather than as a number.
//!
//! `Depth` is not asserted by the harness author — it is *derived from the
//! subject's own output*. `ragda` announces the stage it could not reach on
//! stderr (`ragda: unimplemented: <stage>: …`, a documented contract in
//! `crates/agda-cli/src/pipeline.rs`), so [`Depth::from_ragda_output`] reads
//! the label off the run. That already happened once: before the parser
//! branch was merged the label read `front-end:stops-at-lex` (the lexer would
//! not even build), and it now reads `front-end:stops-at-parse` (the lexer
//! runs, the parser does not exist) without an edit here. When the type
//! checker lands the label becomes `full-check` and ragda's rows drop into the
//! same table as Agda's, again without an edit here.

use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};

/* -------------------------------------------------------------------------- */
/* Depth                                                                      */
/* -------------------------------------------------------------------------- */

/// How far through the pipeline a measured run actually got.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Depth {
    /// The subject did not get as far as lexing: it reported the named stage
    /// unimplemented. `stage` is `ragda`'s own identifier.
    Unimplemented { stage: String },
    /// Tokenised every file and stopped.
    Lex,
    /// Lexed and parsed to a concrete syntax tree.
    Parse,
    /// Scope checked.
    ScopeCheck,
    /// Type checked: the only depth that is comparable with reference Agda.
    FullCheck,
}

impl Depth {
    /// The comparability class. Two results may appear in the same table if
    /// and only if these strings are equal.
    pub fn class(&self) -> String {
        match self {
            Depth::Unimplemented { stage } => format!("front-end:stops-at-{stage}"),
            Depth::Lex => "front-end:lex".to_owned(),
            Depth::Parse => "front-end:parse".to_owned(),
            Depth::ScopeCheck => "front-end:scope-check".to_owned(),
            Depth::FullCheck => "full-check".to_owned(),
        }
    }

    /// Prose for a table caption.
    pub fn describe(&self) -> String {
        match self {
            Depth::Unimplemented { stage } => format!(
                "front end only — ran every stage before `{stage}`, then stopped: `{stage}` is not implemented"
            ),
            Depth::Lex => "front end only — tokenises each file, no parse, no check".to_owned(),
            Depth::Parse => "front end only — lex + parse to CST, no scope check, no check".to_owned(),
            Depth::ScopeCheck => "front end only — lex + parse + scope check, no type checking".to_owned(),
            Depth::FullCheck => "full type check".to_owned(),
        }
    }

    /// Depth order, for "only the deepest class may be compared" and for
    /// clamping a claim to the evidence.
    pub fn rank(&self) -> u32 {
        match self {
            Depth::Unimplemented { .. } => 0,
            Depth::Lex => 1,
            Depth::Parse => 2,
            Depth::ScopeCheck => 3,
            Depth::FullCheck => 4,
        }
    }

    /// The deepest a `ragda` invocation *could* have gone, given the
    /// `--dump-…` flag it was handed. `--dump-tokens` stops after lexing by
    /// request, so a clean exit under it is `Lex` and not a type check; a run
    /// with no dump flag has no ceiling and reports whatever the port reaches,
    /// which is what makes the label upgrade itself.
    pub fn ceiling_for_dump(dump: Option<&str>) -> Depth {
        match dump {
            Some("literate") | Some("tokens") => Depth::Lex,
            Some("cst") => Depth::Parse,
            Some("ast") => Depth::ScopeCheck,
            _ => Depth::FullCheck,
        }
    }

    /// What an `unimplemented: <stage>` marker *claims* was achieved: every
    /// stage before the named one.
    ///
    /// A claim, not evidence — which is why callers intersect it with a probed
    /// ceiling. Today `ragda` reports `unimplemented: typecheck` from a default
    /// run, implying a scope check that `pipeline.rs` does not perform (it
    /// walks past the scope checker unless `--dump-ast` asks for its output),
    /// so this claim alone would overstate the port by one stage.
    pub fn achieved_before(stage: &str) -> Depth {
        match stage {
            "parse" => Depth::Lex,
            "scope-check" => Depth::Parse,
            "typecheck" | "interaction" => Depth::ScopeCheck,
            // `read`, `literate`, `lex`, or anything unrecognised: nothing of
            // the pipeline ran.
            other => Depth::Unimplemented {
                stage: other.to_owned(),
            },
        }
    }

    /// Read the depth off `ragda`'s own output, never deeper than `ceiling`.
    /// The `unimplemented` marker is a documented single-line contract, so the
    /// marker itself is parsed rather than guessed; what the marker *implies*
    /// about earlier stages is then clamped to `ceiling`, which the caller
    /// obtained by evidence.
    pub fn from_ragda_output(ceiling: &Depth, exit_code: Option<i32>, output: &str) -> Depth {
        for line in output.lines() {
            if let Some(rest) = line.trim().strip_prefix("ragda: unimplemented: ") {
                let stage = rest.split(':').next().unwrap_or("unknown").trim();
                let claimed = Depth::achieved_before(stage);
                return if claimed.rank() <= ceiling.rank() {
                    claimed
                } else {
                    ceiling.clone()
                };
            }
        }
        match exit_code {
            // Exit 86 without a marker should not happen; call it unknown
            // rather than invent a depth.
            Some(86) => Depth::Unimplemented {
                stage: "unknown".to_owned(),
            },
            _ => ceiling.clone(),
        }
    }
}

/* -------------------------------------------------------------------------- */
/* Workloads                                                                  */
/* -------------------------------------------------------------------------- */

/// How a subject is pointed at a workload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Entry {
    /// `agda --build-library` in `dir`, driven by the `.agda-lib` there. Used
    /// in place of `doc/Everything.agda` for stdlib as well, because
    /// `Everything.agda` is generated by `cabal run GenerateEverything` and
    /// `--build-library` covers the same 1219 modules without adding a Haskell
    /// build to the measurement.
    BuildLibrary,
    /// A single module, for calibration runs.
    Module(&'static str),
    /// Every source file under `dir`, one process per file, for *all* three
    /// subjects rather than only `ragda`.
    ///
    /// This exists for `~/agda/test`, which is not a library and has no
    /// `.agda-lib`: its files are independent single-module regression tests,
    /// so "check the library" is not a thing that can be asked of it. It is
    /// also the only corpus on which the three subjects can be put at the
    /// *same* depth, because `agda --only-scope-checking` stops exactly where
    /// `ragda` stops today. See [`crate::main`]'s `haskell_sweep`.
    EverySourceFile,
}

#[derive(Clone, Copy, Debug)]
pub struct Workload {
    pub id: &'static str,
    /// Directory holding the `.agda-lib`, as a template for [`expand`]: it
    /// starts with `$HOME` or `$AGDA`. Use [`Workload::root`] for the path.
    pub dir: &'static str,
    pub entry: Entry,
    /// The `+RTS -M` ceiling the project's own build declares, verbatim. This
    /// is the number a Cubical user has in their shell history, and the thing
    /// the port is trying to beat.
    pub declared_rts_max: Option<&'static str>,
    /// Extra flags the project's build applies that are not in its
    /// `.agda-lib`.
    pub extra_flags: &'static [&'static str],
    pub note: &'static str,
}

/// Where `Agda.Builtin.*` and `Agda.Primitive` actually live.
///
/// `agda` resolves these through its compiled-in data directory, so its own
/// test suite never has to say where they are. `ragda` has no data directory,
/// so a sweep that does not pass this measures 1933 files failing to resolve
/// `Bool` — which is a broken harness, not a front-end result. This cost one
/// whole sweep before it was noticed.
///
/// A template like [`Workload::dir`]: [`Workload::flags`] expands it.
pub const PRIM: &str = "-i$AGDA/src/data/lib/prim";

/// Expand a leading `$AGDA` (the Agda source checkout: `AGDA_REFERENCE_REPO`,
/// default `$HOME/agda`) or `$HOME` in a workload path template.
pub fn expand(template: &str) -> String {
    let home = std::env::var("HOME").unwrap_or_default();
    if let Some(rest) = template.strip_prefix("$AGDA") {
        let agda = std::env::var("AGDA_REFERENCE_REPO").unwrap_or_else(|_| format!("{home}/agda"));
        format!("{agda}{rest}")
    } else if let Some(rest) = template.strip_prefix("$HOME") {
        format!("{home}{rest}")
    } else if let Some(i) = template.find("$AGDA") {
        // A flag such as `-i$AGDA/...`.
        format!("{}{}", &template[..i], expand(&template[i..]))
    } else {
        template.to_owned()
    }
}

impl Workload {
    /// The directory holding the `.agda-lib`, with [`Workload::dir`] expanded.
    pub fn root(&self) -> PathBuf {
        PathBuf::from(expand(self.dir))
    }

    /// [`Workload::extra_flags`] with path templates expanded.
    pub fn flags(&self) -> Vec<String> {
        self.extra_flags.iter().map(|f| expand(f)).collect()
    }
}

/// Everything the design doc lists as a real-world workload, plus the two
/// calibration entries the safety rules demand before a whole-library run.
pub const WORKLOADS: &[Workload] = &[
    Workload {
        id: "stdlib",
        dir: "$HOME/agda-stdlib",
        entry: Entry::BuildLibrary,
        declared_rts_max: Some("4.0G"),
        extra_flags: &[],
        note: "Workload 1. 1219 .agda files. GNUmakefile declares -M4.0G -H3.5G.",
    },
    Workload {
        id: "cubical",
        dir: "$HOME/cubical",
        entry: Entry::BuildLibrary,
        declared_rts_max: Some("32G"),
        extra_flags: &[],
        note: "Workload 2. 1192 .agda files. Declares -M32G: the reason this port exists.",
    },
    Workload {
        id: "cubical-core",
        dir: "$HOME/cubical",
        entry: Entry::Module("Cubical/Core/Glue.agda"),
        declared_rts_max: Some("32G"),
        extra_flags: &[],
        note: "Calibration for `cubical`: two modules, so the toolchain is proven before a 10 GiB run.",
    },
    Workload {
        id: "cubical-subset",
        dir: "$HOME/cubical",
        entry: Entry::Module("RagdaBenchSubset.agda"),
        declared_rts_max: Some("32G"),
        extra_flags: &[],
        note: "Subset calibration for `cubical`: the 22 Cubical/Foundations modules and their dependencies. scripts/bench-agda.sh generates the entry module with `gen-everything`, measures it, and deletes it.",
    },
    Workload {
        id: "cubical-hlevels",
        dir: "$HOME/cubical",
        entry: Entry::Module("Cubical/Foundations/HLevels.agda"),
        declared_rts_max: Some("32G"),
        extra_flags: &[],
        note: "The largest slice of Cubical that BOTH agda and mikan can check: mikan rejects \
               Cubical.Reflection.Base (it deleted modalities), which Foundations/Path and \
               Foundations/Univalence import, so anything above them is agda-only.",
    },
    Workload {
        id: "1lab-path",
        dir: "$HOME/1lab",
        entry: Entry::Module("src/1Lab/Path.lagda.md"),
        declared_rts_max: None,
        // 1lab is not registered in ~/.config/agda/libraries, so a single-module
        // run has to repeat its `.agda-lib` flags and include path by hand.
        extra_flags: &[
            "--prop",
            "--no-load-primitives",
            "--postfix-projections",
            "-WnoUnsupportedIndexedMatch",
            "--experimental-lazy-instances",
            "--quote-metas",
            "-isrc",
        ],
        note: "One literate module and its dependencies. The cheap demonstration that agda 2.9.0 \
               cannot check 1lab at all (Prim/Type wants the renamed Typeω) while mikan can.",
    },
    Workload {
        id: "ccl",
        dir: "$HOME/cubical-categorical-logic",
        entry: Entry::BuildLibrary,
        declared_rts_max: Some("16G"),
        extra_flags: &[],
        note: "Workload 3. 472 .agda files, depends on cubical; the hardest interface load.",
    },
    Workload {
        id: "gsa",
        dir: "$HOME/grammars-and-semantic-actions/src",
        entry: Entry::BuildLibrary,
        declared_rts_max: None,
        extra_flags: &[],
        note: "389 real .agda files (4193 more live under .claude/ and are agent scratch). Depends on cubical AND cubical-categorical-logic.",
    },
    Workload {
        id: "1lab",
        dir: "$HOME/1lab",
        entry: Entry::BuildLibrary,
        declared_rts_max: None,
        extra_flags: &[],
        note: "708 .lagda.md + 54 .agda, 179k lines of literate Agda markdown.",
    },
    // ---------------------------------------------------------------------
    // The conformance corpus, measured as a benchmark.
    //
    // These are the only workloads on which all three subjects can be given
    // the *same* argv and the *same* stopping point, because the files are
    // independent single-module tests and `--only-scope-checking` is a real
    // Agda flag. Everything above is a library, where the depth classes do
    // not overlap at all.
    Workload {
        id: "agda-test-succeed",
        dir: "$AGDA/test/Succeed",
        entry: Entry::EverySourceFile,
        declared_rts_max: None,
        // `-i..` is where `Common.*` lives. The third is not optional and is
        // easy to get wrong: `Agda.Builtin.*` ships inside the Agda *binary's*
        // data directory, which `agda` finds by itself and `ragda` cannot, so
        // without it every file that imports a builtin fails to resolve and
        // the sweep measures a broken include path rather than a front end.
        extra_flags: &["-i.", "-i..", PRIM],
        note: "~/agda/test/Succeed: independent single-module tests that reference agda is \
               expected to accept. The only corpus where agda, mikan and ragda can be measured \
               at the same depth (`--only-scope-checking` vs ragda's own stopping point).",
    },
    Workload {
        id: "agda-test",
        dir: "$AGDA/test",
        entry: Entry::EverySourceFile,
        declared_rts_max: None,
        extra_flags: &[
            "-i.",
            "-iSucceed",
            "-iFail",
            "-iBugs",
            "-iUserManual",
            "-iInteraction",
            PRIM,
        ],
        note: "The whole ~/agda/test corpus, every suite: Succeed, Fail, Bugs, UserManual, \
               Interaction fixtures and the rest. Most of it is *expected* to be rejected, so \
               exit codes here are not a pass rate; it is a throughput and footprint workload.",
    },
];

pub fn workload(id: &str) -> Option<&'static Workload> {
    WORKLOADS.iter().find(|w| w.id == id)
}

/// Cold or warm: workload 4 is the warm re-check
/// that separates interface-loading RSS from checking RSS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// `--ignore-interfaces --no-write-interfaces`: check every module from
    /// source, and leave no `_build` behind. The second flag keeps the
    /// measurement out of the user's checkouts, which matters when the
    /// workloads are the user's actual research repositories.
    ///
    /// **This is an upper bound, not the cost of a normal build.** With no
    /// interface to write, Agda re-elaborates a shared dependency once per
    /// root that imports it: on the whole-library Cubical run, 686 module
    /// checks covered only 155 distinct modules, with
    /// `Cubical/Data/Vec/Properties` checked 96 times. Use [`Mode::Build`] for
    /// the number a user actually pays.
    Cold,
    /// `--ignore-interfaces` alone: re-check everything from source but *write*
    /// the interfaces, which is what `make` does and therefore what a user
    /// pays. Each module is checked once and its dependants load it from
    /// `_build`.
    ///
    /// The cost is that it leaves `_build/<version>/` behind in the workload —
    /// ~100 MB for Cubical. That is the library's own gitignored build
    /// directory, it is the prerequisite for the warm re-check workload,
    /// and the flag name says what it does.
    Build,
    /// Read whatever interfaces are already on disk — what an incremental user
    /// feels — but still write none. The workloads here are the user's own
    /// research checkouts; a benchmark that leaves 100 MB of `_build` behind in
    /// them is a benchmark that gets run once.
    Warm,
}

impl Mode {
    pub fn as_str(self) -> &'static str {
        match self {
            Mode::Cold => "cold",
            Mode::Build => "build",
            Mode::Warm => "warm",
        }
    }

    pub fn flags(self) -> &'static [&'static str] {
        match self {
            Mode::Cold => &["--ignore-interfaces", "--no-write-interfaces"],
            Mode::Build => &["--ignore-interfaces"],
            Mode::Warm => &["--no-write-interfaces"],
        }
    }
}

/// Build the argv for a Haskell subject (`agda` or `mikan`: same CLI).
pub fn haskell_argv(
    bin: &str,
    w: &Workload,
    mode: Mode,
    rts_stats_file: &Path,
    rts_max: Option<&str>,
) -> Vec<String> {
    let mut argv = vec![bin.to_owned()];
    match w.entry {
        Entry::BuildLibrary => argv.push("--build-library".to_owned()),
        Entry::Module(rel) => argv.push(rel.to_owned()),
        // Dispatched before this point: a per-file workload has no single
        // entry module, so there is no argv to build here. Returning a
        // plausible-looking one would measure the wrong thing silently.
        Entry::EverySourceFile => unreachable!(
            "EverySourceFile workloads are measured per file, not with one whole-library argv"
        ),
    }
    // Pin -j1 for reproducible residency.
    argv.push("-j1".to_owned());
    argv.extend(mode.flags().iter().map(|s| s.to_string()));
    argv.extend(w.flags());
    argv.push("+RTS".to_owned());
    argv.push(format!("-s{}", rts_stats_file.display()));
    if let Some(m) = rts_max {
        argv.push(format!("-M{m}"));
    }
    argv.push("-RTS".to_owned());
    argv
}

/* -------------------------------------------------------------------------- */
/* Counting the workload                                                      */
/* -------------------------------------------------------------------------- */

pub const AGDA_EXTENSIONS: &[&str] = &[".agda", ".lagda", ".lagda.md", ".lagda.rst", ".lagda.tex"];

/// Directories excluded from every count and every sweep.
///
/// `.claude/` is agent scratch: it holds 4193 of the 4582 `.agda` files under
/// `grammars-and-semantic-actions` and 7802 under `cubical-categorical-logic`.
/// Counting it inflates a workload tenfold. `_build` holds generated
/// interfaces and, in 1lab's case, generated Agda.
pub const EXCLUDED_DIRS: &[&str] = &[".claude", "_build", ".git", ".direnv", "node_modules"];

/// Whether to walk into `p`: a real directory, not excluded, and **not a
/// symlink**.
///
/// The symlink rule is not cosmetic. `grammars-and-semantic-actions/src` and
/// `cubical-categorical-logic` each contain a Nix `result` symlink into
/// `/nix/store`, which holds a *second copy of the library sources*. Following
/// it counted 654 files in a 389-file workload and 944 in a 472-file one — the
/// same order of error as counting `.claude/`. `find` does not follow symlinks
/// by default; `Path::is_dir` does, which is the trap.
fn walkable(p: &Path, name: &str) -> bool {
    if EXCLUDED_DIRS.contains(&name) {
        return false;
    }
    std::fs::symlink_metadata(p)
        .map(|m| m.file_type().is_dir())
        .unwrap_or(false)
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct FileCensus {
    pub files: u64,
    pub lines: u64,
    /// Per-extension breakdown, so "708 `.lagda.md` + 54 `.agda`" is visible
    /// rather than collapsed into one number.
    pub by_extension: Vec<(String, u64)>,
}

pub fn census(dir: &Path) -> FileCensus {
    let mut out = FileCensus::default();
    let mut counts: Vec<(String, u64)> = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if walkable(&p, &name) {
                    stack.push(p);
                }
                continue;
            }
            let Some(ext) = AGDA_EXTENSIONS.iter().find(|x| name.ends_with(*x)) else {
                continue;
            };
            out.files += 1;
            if let Ok(text) = std::fs::read_to_string(&p) {
                out.lines += text.lines().count() as u64;
            }
            match counts.iter_mut().find(|(k, _)| k == *ext) {
                Some((_, n)) => *n += 1,
                None => counts.push(((*ext).to_owned(), 1)),
            }
        }
    }
    counts.sort_by_key(|a| std::cmp::Reverse(a.1));
    out.by_extension = counts;
    out
}

/// How many interface files for `version` are already on disk under the
/// workload's `_build`.
///
/// Without this, "warm" is not a well-defined mode: Cubical has 285 of 1192
/// interfaces built for 2.9.0 and `cubical-categorical-logic` has 569, so a
/// warm run on either is *partially* warm and the number says how much.
pub fn interfaces_present(dir: &Path, version: &str) -> u64 {
    let root = dir.join("_build").join(version);
    let mut n = 0;
    let mut stack = vec![root];
    while let Some(d) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().map(|x| x == "agdai").unwrap_or(false) {
                n += 1;
            }
        }
    }
    n
}

/// Every Agda source file in the workload, sorted, for the front-end sweep.
pub fn source_files(dir: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(d) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&d) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                if walkable(&p, &name) {
                    stack.push(p);
                }
            } else if AGDA_EXTENSIONS.iter().any(|x| name.ends_with(*x)) {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ragda_output_is_read_not_assumed() {
        let d = Depth::from_ragda_output(
            &Depth::FullCheck,
            Some(86),
            "ragda: unimplemented: lex: the lexer is not in this build\n",
        );
        assert_eq!(d, Depth::Unimplemented { stage: "lex".into() });
        assert_eq!(d.class(), "front-end:stops-at-lex");
        // `unimplemented: parse` claims the lexer ran, and that is all.
        let d = Depth::from_ragda_output(
            &Depth::FullCheck,
            Some(86),
            "ragda: unimplemented: parse: the parser is not ported yet (agda_syntax::parser)\n",
        );
        assert_eq!(d, Depth::Lex);
        // `unimplemented: typecheck` claims a scope check too — but the claim
        // is clamped to the evidence. With `--dump-ast` unimplemented, the
        // probed ceiling is `Parse`, and `Parse` is what gets reported.
        let d = Depth::from_ragda_output(
            &Depth::Parse,
            Some(86),
            "ragda: unimplemented: typecheck: there is no type checker yet (agda_tc)\n",
        );
        assert_eq!(d, Depth::Parse);
        // With a scope checker that does produce abstract syntax, the same
        // marker is believed.
        let d = Depth::from_ragda_output(
            &Depth::ScopeCheck,
            Some(86),
            "ragda: unimplemented: typecheck: there is no type checker yet (agda_tc)\n",
        );
        assert_eq!(d, Depth::ScopeCheck);
        // A clean exit with no dump ceiling is the only thing that counts as a
        // full check, so the label upgrades itself as the port grows.
        assert_eq!(
            Depth::from_ragda_output(&Depth::FullCheck, Some(0), ""),
            Depth::FullCheck
        );
        // …but a clean exit under `--dump-tokens` is lexing, not checking.
        assert_eq!(
            Depth::from_ragda_output(&Depth::ceiling_for_dump(Some("tokens")), Some(0), ""),
            Depth::Lex
        );
    }

    #[test]
    fn depth_classes_never_collide() {
        let classes = [
            Depth::Unimplemented { stage: "lex".into() }.class(),
            Depth::Lex.class(),
            Depth::Parse.class(),
            Depth::ScopeCheck.class(),
            Depth::FullCheck.class(),
        ];
        for (i, a) in classes.iter().enumerate() {
            for b in &classes[i + 1..] {
                assert_ne!(a, b);
            }
        }
    }

    #[test]
    fn cold_runs_leave_no_interfaces_behind() {
        let argv = haskell_argv(
            "agda",
            workload("cubical").unwrap(),
            Mode::Cold,
            Path::new("/tmp/x.rts"),
            Some("9G"),
        );
        assert!(argv.contains(&"--ignore-interfaces".to_owned()));
        assert!(argv.contains(&"--no-write-interfaces".to_owned()));
        assert!(argv.contains(&"-j1".to_owned()));
        assert!(argv.contains(&"-M9G".to_owned()));
        assert_eq!(argv.last().unwrap(), "-RTS");
    }

    #[test]
    fn the_census_excludes_agent_scratch() {
        assert!(EXCLUDED_DIRS.contains(&".claude"));
        assert!(EXCLUDED_DIRS.contains(&"_build"));
    }
}

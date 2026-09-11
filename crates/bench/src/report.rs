//! The scoreboard: JSON on disk, Markdown for humans, and a regression gate.
//!
//! # The three columns
//!
//! Every workload gets a row with three first-class subject slots — `agda`,
//! `ragda`, `mikan` — and two explicit winner columns, **fastest** and
//! **smallest peak RSS**, so nobody has to divide numbers in their head. Peak
//! RSS is deliberately the leftmost measurement in every cell: the practical
//! failure mode this port exists to fix is not slowness, it is a 32 GB heap
//! ceiling.
//!
//! A subject that has not been built is reported as `not built`, never
//! omitted: a missing column looks like an oversight, an explicit "not built"
//! is a status.
//!
//! # Why a winner can be "undecidable"
//!
//! A winner is only declared among results at the same [`Depth`]. If `ragda`
//! measured its front end and `agda` type checked, the fastest column reads
//! `agda (sole full-check result)` — it does *not* hand the trophy to the
//! program that did less work. When ragda's depth reaches `full-check` the
//! same code starts comparing them, with no edit here.

use crate::measure::Run;
use crate::workload::{Depth, FileCensus};
use serde::{Deserialize, Serialize};

pub const SCHEMA: u32 = 1;

/// The three subjects, in the order they appear in every table.
pub const SUBJECTS: &[&str] = &["agda", "ragda", "mikan"];

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Status {
    /// Ran to completion, exit 0.
    Ok,
    /// Ran, and the subject rejected the workload (wrong Agda version, real
    /// type error, …). The measurement up to the failure is still recorded and
    /// still interesting; it is simply not a baseline.
    Failed,
    /// The cgroup cap killed it. `cap` in the run says at what.
    OomKilled,
    /// Hit the harness timeout.
    TimedOut,
    /// Not attempted.
    Skipped,
}

impl Status {
    pub fn as_str(&self) -> &'static str {
        match self {
            Status::Ok => "ok",
            Status::Failed => "failed",
            Status::OomKilled => "oom-killed",
            Status::TimedOut => "timed-out",
            Status::Skipped => "skipped",
        }
    }
}

/// §6.2's self-reported counters. The port emits none of these yet — it has no
/// arena and no intern table — but the fields exist and are `null` with a
/// reason, because the intern **hit rate** is the number that decides whether
/// §1.4 (hash-consing the persistent tier) was worth building on: below ~30%
/// on Cubical and the design should be revisited. A field that appears only
/// once someone remembers to add it is a field that gets measured too late.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Counters {
    /// intern table hits / lookups. **The §1.4 verdict number.**
    #[serde(skip_serializing_if = "Option::is_none")]
    pub intern_hit_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub intern_table_entries: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub persistent_nodes_allocated: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub persistent_nodes_live: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub scratch_high_water_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub whnf_cache_hit_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub conv_cache_hit_rate: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub metas_created: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub metas_solved: Option<u64>,
    /// Why the above are empty. Always set when they are.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unavailable_reason: Option<String>,
}

impl Counters {
    pub fn unavailable(why: &str) -> Counters {
        Counters {
            unavailable_reason: Some(why.to_owned()),
            ..Counters::default()
        }
    }
}

/// A per-file sweep, used for front-end subjects: one process per file, so the
/// aggregate is a sum of wall clocks and a **max** of per-file peaks. That is
/// not the same shape of number as a single whole-library process's peak, and
/// the field names say so.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Sweep {
    pub files_attempted: u64,
    pub files_exit_zero: u64,
    /// Summed harness-observed wall clock: includes per-process wrapper
    /// overhead. Use `total_child_wall_ms` when it is available.
    pub total_wall_ms: u64,
    /// Summed GNU-time `%e`: the subjects own lifetimes, wrapper excluded.
    #[serde(default)]
    pub total_child_wall_ms: u64,
    pub max_per_file_peak_rss_bytes: u64,
    pub median_per_file_peak_rss_bytes: u64,
    /// 95th percentile of the per-file peaks. The median and the max disagree
    /// by two orders of magnitude on this corpus (8 MiB against 1.7 GiB), so
    /// quoting either alone describes a different program; p95 is what says
    /// whether the max is one pathological file or a tail.
    #[serde(default)]
    pub p95_per_file_peak_rss_bytes: u64,
    pub max_per_file_wall_ms: u64,
    /// Per-file wall clock, from the same per-file measurements the totals are
    /// summed from.
    #[serde(default)]
    pub median_per_file_wall_ms: u64,
    #[serde(default)]
    pub p95_per_file_wall_ms: u64,
    /// Exit-code histogram, so "1219 files all exited 86" is visible at a
    /// glance instead of implied.
    pub exit_codes: Vec<(i32, u64)>,
    /// Distinct `unimplemented` stages hit across the sweep.
    pub stages_blocked: Vec<String>,
    /// Files the subject lexed and then rejected with a real diagnostic
    /// (exit 42). Kept separate from `stages_blocked`: a rejected file is a
    /// conformance question, not a depth question.
    #[serde(default)]
    pub files_with_diagnostics: u64,
    /// Tokens produced, when the sweep ran with `--dump-tokens`. Zero
    /// otherwise; this is the front end's own throughput numerator.
    #[serde(default)]
    pub tokens: u64,
    /// Files where the *harness* failed, not the subject: exit 126/127, i.e.
    /// the binary could not be executed. Any non-zero value invalidates the
    /// sweep, so it is counted separately from the subject's own exit codes.
    #[serde(default)]
    pub files_harness_error: u64,
    pub aggregation: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Outcome {
    pub workload: String,
    pub subject: String,
    pub subject_version: String,
    pub mode: String,
    /// How the subject was pointed at the workload: `build-library`, or
    /// `module:REL` for a single-entry calibration run. Without this the
    /// scoreboard prints a 1192-file census next to a two-module measurement.
    #[serde(default)]
    pub entry: String,
    pub depth: Depth,
    /// `depth.class()`, denormalised into the JSON so a consumer cannot
    /// compare across depths by accident.
    pub depth_class: String,
    pub status: Status,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub skip_reason: Option<String>,
    pub census: FileCensus,
    /// Interfaces already on disk for the subject's version. Makes "warm"
    /// quantitative rather than a claim.
    #[serde(default)]
    pub interfaces_present: u64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub run: Option<Run>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sweep: Option<Sweep>,
    pub counters: Counters,
}

impl Outcome {
    /// The peak RSS to print. For a sweep this is the max over per-file runs.
    pub fn peak_rss(&self) -> Option<u64> {
        match (&self.run, &self.sweep) {
            (Some(r), _) => r.peak_for_report(),
            (None, Some(s)) => Some(s.max_per_file_peak_rss_bytes),
            _ => None,
        }
    }

    pub fn wall_ms(&self) -> Option<u64> {
        match (&self.run, &self.sweep) {
            (Some(r), _) => Some(r.wall_ms),
            // Prefer the subject's own lifetime over the harness-observed one
            // — except when GNU time's `%e` has underflowed. `%e` is printed
            // with 10 ms resolution, so 389 runs of a 3 ms lexer sum to
            // "10 ms" rather than to ~1.1 s. When the child sum is less than
            // half the observed sum, it is resolution loss and not wrapper
            // overhead, and the observed sum is the honest number.
            (None, Some(s)) => Some(if s.total_child_wall_ms * 2 >= s.total_wall_ms {
                s.total_child_wall_ms
            } else {
                s.total_wall_ms
            }),
            _ => None,
        }
    }

    /// Whether this result may be used to declare a winner: it must have run,
    /// and it must have finished the workload. A run killed at the cap is
    /// reportable but is not a win.
    pub fn eligible(&self) -> bool {
        self.status == Status::Ok && self.wall_ms().is_some()
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Host {
    pub kernel: String,
    pub nproc: u64,
    pub mem_total_bytes: u64,
    pub cap_policy: String,
    pub agda_version: String,
    pub mikan_version: String,
    pub ragda_version: String,
    pub ragda_commit: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Scoreboard {
    pub schema: u32,
    pub generated_unix: u64,
    pub host: Host,
    pub outcomes: Vec<Outcome>,
}

impl Scoreboard {
    pub fn get(&self, workload: &str, subject: &str) -> Option<&Outcome> {
        self.outcomes
            .iter()
            .find(|o| o.workload == workload && o.subject == subject)
    }

    pub fn workloads(&self) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for o in &self.outcomes {
            if !out.contains(&o.workload) {
                out.push(o.workload.clone());
            }
        }
        out
    }
}

/* -------------------------------------------------------------------------- */
/* Winners                                                                    */
/* -------------------------------------------------------------------------- */

/// Which subject won, and — when nobody can be said to have won — why not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Winner {
    /// A genuine comparison: at least two subjects at the same depth.
    Subject { subject: String, margin: String },
    /// Exactly one subject produced a usable result at the deepest available
    /// depth. Naming it "the winner" would be a lie, so it is named as what it
    /// is.
    Sole { subject: String, depth: String },
    /// Nothing usable.
    None { reason: String },
}

impl Winner {
    pub fn render(&self) -> String {
        match self {
            Winner::Subject { subject, margin } => format!("**{subject}** ({margin})"),
            Winner::Sole { subject, depth } => {
                format!("{subject} — sole {depth} result, not a comparison")
            }
            Winner::None { reason } => format!("— ({reason})"),
        }
    }
}

/// Compare only within one depth class, and only among eligible results.
fn winner_by<F: Fn(&Outcome) -> Option<u64>>(
    board: &Scoreboard,
    workload: &str,
    metric: F,
    lower_is_better_label: &str,
) -> Winner {
    let mut candidates: Vec<(&Outcome, u64)> = Vec::new();
    for s in SUBJECTS {
        if let Some(o) = board.get(workload, s) {
            if o.eligible() {
                if let Some(v) = metric(o) {
                    candidates.push((o, v));
                }
            }
        }
    }
    if candidates.is_empty() {
        return Winner::None {
            reason: "no subject completed this workload".to_owned(),
        };
    }
    // Deepest class present wins the right to be compared; shallower results
    // are excluded rather than silently beating deeper ones.
    let deepest = candidates
        .iter()
        .map(|(o, _)| depth_rank(&o.depth))
        .max()
        .unwrap_or(0);
    candidates.retain(|(o, _)| depth_rank(&o.depth) == deepest);
    candidates.sort_by_key(|(_, v)| *v);
    let class = candidates[0].0.depth_class.clone();
    if candidates.len() == 1 {
        return Winner::Sole {
            subject: candidates[0].0.subject.clone(),
            depth: class,
        };
    }
    let (best, bv) = candidates[0];
    let (_, next) = candidates[1];
    let margin = if bv == 0 {
        format!("{lower_is_better_label}: 0")
    } else {
        format!("{:.2}x better than next, at {class}", next as f64 / bv as f64)
    };
    Winner::Subject {
        subject: best.subject.clone(),
        margin,
    }
}

fn depth_rank(d: &Depth) -> u32 {
    d.rank()
}

pub fn fastest(board: &Scoreboard, workload: &str) -> Winner {
    winner_by(board, workload, |o| o.wall_ms(), "wall")
}

pub fn smallest_rss(board: &Scoreboard, workload: &str) -> Winner {
    winner_by(board, workload, |o| o.peak_rss(), "rss")
}

/* -------------------------------------------------------------------------- */
/* Markdown                                                                   */
/* -------------------------------------------------------------------------- */

pub fn mib(bytes: u64) -> String {
    let m = bytes as f64 / (1024.0 * 1024.0);
    if m >= 1024.0 {
        format!("{:.2} GiB", m / 1024.0)
    } else {
        format!("{m:.0} MiB")
    }
}

pub fn secs(ms: u64) -> String {
    if ms >= 60_000 {
        format!("{}m{:02}s", ms / 60_000, (ms % 60_000) / 1000)
    } else {
        format!("{:.2}s", ms as f64 / 1000.0)
    }
}

/// One table cell: peak RSS first, then wall clock, then the depth tag.
fn cell(o: Option<&Outcome>) -> String {
    let Some(o) = o else {
        return "not measured".to_owned();
    };
    match o.status {
        Status::Skipped => format!(
            "not built / skipped<br>{}",
            o.skip_reason.clone().unwrap_or_default()
        ),
        _ => {
            let rss = o
                .peak_rss()
                .map(mib)
                .unwrap_or_else(|| "?".to_owned());
            let wall = o.wall_ms().map(secs).unwrap_or_else(|| "?".to_owned());
            let tag = match o.depth {
                Depth::FullCheck => String::new(),
                _ => format!("<br>`{}`", o.depth_class),
            };
            let status = match o.status {
                Status::Ok => String::new(),
                Status::OomKilled => format!(
                    "<br>**killed at {}**",
                    o.run
                        .as_ref()
                        .and_then(|r| r.cap.as_ref())
                        .map(|c| c.memory_max.clone())
                        .unwrap_or_else(|| "cap".to_owned())
                ),
                Status::TimedOut => "<br>**timed out**".to_owned(),
                Status::Failed => "<br>*incomplete*".to_owned(),
                Status::Skipped => String::new(),
            };
            format!("{rss}<br>{wall}{tag}{status}")
        }
    }
}

pub fn markdown(board: &Scoreboard) -> String {
    let mut s = String::new();
    s.push_str("| workload | scope | agda 2.9.0 | ragda | mikan | smallest peak RSS | fastest |\n");
    s.push_str("|---|---|---|---|---|---|---|\n");
    for w in board.workloads() {
        // The census counts the whole checkout, which is the wrong number next
        // to a single-module calibration run, so the column says what was
        // actually checked.
        let scope = board
            .outcomes
            .iter()
            .find(|o| o.workload == w)
            .map(|o| {
                if o.entry.starts_with("module:") {
                    o.entry.trim_start_matches("module:").to_owned()
                } else {
                    format!("{} files", o.census.files)
                }
            })
            .unwrap_or_default();
        s.push_str(&format!(
            "| `{}` | {} | {} | {} | {} | {} | {} |\n",
            w,
            scope,
            cell(board.get(&w, "agda")),
            cell(board.get(&w, "ragda")),
            cell(board.get(&w, "mikan")),
            smallest_rss(board, &w).render(),
            fastest(board, &w).render(),
        ));
    }
    s
}

/// The per-run detail table: the two GHC numbers §6.2 wants kept apart, their
/// ratio, and a plain-English gloss of every depth that appears.
pub fn markdown_details(board: &Scoreboard) -> String {
    let mut s = String::new();
    s.push_str("| workload | subject | status | peak RSS | max residency | total mem in use | headroom | wall | load |\n");
    s.push_str("|---|---|---|---|---|---|---|---|---|\n");
    for o in &board.outcomes {
        let run = o.run.as_ref();
        let rts = run.and_then(|r| r.rts);
        s.push_str(&format!(
            "| `{}` | {} | {} | {} | {} | {} | {} | {} | {} |\n",
            o.workload,
            o.subject,
            o.status.as_str(),
            o.peak_rss().map(mib).unwrap_or_else(|| "-".into()),
            rts.map(|r| mib(r.max_residency_bytes)).unwrap_or_else(|| "-".into()),
            rts.map(|r| mib(r.total_memory_in_use_bytes))
                .unwrap_or_else(|| "-".into()),
            rts.and_then(|r| r.headroom_ratio())
                .map(|x| format!("{x:.2}x"))
                .unwrap_or_else(|| "-".into()),
            o.wall_ms().map(secs).unwrap_or_else(|| "-".into()),
            run.map(|r| format!("{:.1}", r.machine.loadavg_1min))
                .unwrap_or_else(|| "-".into()),
        ));
    }
    if board.outcomes.iter().any(|o| o.sweep.is_some()) {
        s.push_str(
            "\n| workload | subject | files | exit 0 | tokens | wall | tokens/s | max per-file RSS | median per-file RSS | stopped at |\n",
        );
        s.push_str("|---|---|---|---|---|---|---|---|---|---|\n");
        for o in &board.outcomes {
            let Some(w) = &o.sweep else { continue };
            let wall_ms = o.wall_ms().unwrap_or(0);
            let rate = if wall_ms > 0 && w.tokens > 0 {
                format!("{:.0}k", w.tokens as f64 / wall_ms as f64)
            } else {
                "-".to_owned()
            };
            s.push_str(&format!(
                "| `{}` | {} | {} | {} | {} | {} | {} | {} | {} | {} |\n",
                o.workload,
                o.subject,
                w.files_attempted,
                w.files_exit_zero,
                if w.tokens > 0 {
                    w.tokens.to_string()
                } else {
                    "-".to_owned()
                },
                secs(wall_ms),
                rate,
                mib(w.max_per_file_peak_rss_bytes),
                mib(w.median_per_file_peak_rss_bytes),
                if w.stages_blocked.is_empty() {
                    "-".to_owned()
                } else {
                    w.stages_blocked.join(", ")
                },
            ));
        }
    }
    let mut seen: Vec<String> = Vec::new();
    for o in &board.outcomes {
        if !seen.contains(&o.depth_class) {
            seen.push(o.depth_class.clone());
            s.push_str(&format!("\n`{}`: {}", o.depth_class, o.depth.describe()));
        }
    }
    s.push('\n');
    s
}

/* -------------------------------------------------------------------------- */
/* Gate                                                                       */
/* -------------------------------------------------------------------------- */

/// §6.2's gate: 5% on peak RSS, 15% on wall clock, and a refusal to compare
/// results that did different amounts of work.
pub struct Tolerances {
    pub rss_percent: f64,
    pub wall_percent: f64,
}

impl Default for Tolerances {
    fn default() -> Tolerances {
        Tolerances {
            rss_percent: 5.0,
            wall_percent: 15.0,
        }
    }
}

pub fn compare(base: &Scoreboard, cur: &Scoreboard, tol: &Tolerances) -> (Vec<String>, Vec<String>) {
    let mut regressions = Vec::new();
    let mut notes = Vec::new();
    for o in &cur.outcomes {
        let Some(b) = base.get(&o.workload, &o.subject) else {
            notes.push(format!("new: {}/{}", o.workload, o.subject));
            continue;
        };
        if b.depth_class != o.depth_class {
            notes.push(format!(
                "{}/{}: depth changed {} -> {}; not comparable, baseline must be re-taken",
                o.workload, o.subject, b.depth_class, o.depth_class
            ));
            continue;
        }
        if let (Some(x), Some(y)) = (b.peak_rss(), o.peak_rss()) {
            let delta = (y as f64 - x as f64) / x as f64 * 100.0;
            if delta > tol.rss_percent {
                regressions.push(format!(
                    "{}/{}: peak RSS {} -> {} (+{:.1}%, gate {:.0}%)",
                    o.workload,
                    o.subject,
                    mib(x),
                    mib(y),
                    delta,
                    tol.rss_percent
                ));
            }
        }
        if let (Some(x), Some(y)) = (b.wall_ms(), o.wall_ms()) {
            let delta = (y as f64 - x as f64) / x as f64 * 100.0;
            if delta > tol.wall_percent {
                regressions.push(format!(
                    "{}/{}: wall {} -> {} (+{:.1}%, gate {:.0}%)",
                    o.workload,
                    o.subject,
                    secs(x),
                    secs(y),
                    delta,
                    tol.wall_percent
                ));
            }
        }
    }
    (regressions, notes)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::workload::FileCensus;

    fn outcome(workload: &str, subject: &str, depth: Depth, rss: u64, wall: u64) -> Outcome {
        Outcome {
            workload: workload.to_owned(),
            subject: subject.to_owned(),
            subject_version: "test".to_owned(),
            mode: "cold".to_owned(),
            entry: "build-library".to_owned(),
            depth_class: depth.class(),
            depth,
            status: Status::Ok,
            skip_reason: None,
            census: FileCensus::default(),
            interfaces_present: 0,
            run: None,
            sweep: Some(Sweep {
                total_wall_ms: wall,
                max_per_file_peak_rss_bytes: rss,
                ..Sweep::default()
            }),
            counters: Counters::default(),
        }
    }

    fn board(outcomes: Vec<Outcome>) -> Scoreboard {
        Scoreboard {
            schema: SCHEMA,
            generated_unix: 0,
            host: Host {
                kernel: String::new(),
                nproc: 1,
                mem_total_bytes: 0,
                cap_policy: String::new(),
                agda_version: String::new(),
                mikan_version: String::new(),
                ragda_version: String::new(),
                ragda_commit: String::new(),
            },
            outcomes,
        }
    }

    #[test]
    fn a_front_end_run_never_wins_against_a_type_check() {
        let b = board(vec![
            outcome("cubical", "agda", Depth::FullCheck, 4 << 30, 600_000),
            outcome(
                "cubical",
                "ragda",
                Depth::Unimplemented { stage: "lex".into() },
                40 << 20,
                900,
            ),
        ]);
        // ragda is 600x "faster" and 100x "smaller" at a depth that did no
        // work. The harness must not hand it the trophy.
        match fastest(&b, "cubical") {
            Winner::Sole { subject, depth } => {
                assert_eq!(subject, "agda");
                assert_eq!(depth, "full-check");
            }
            other => panic!("front-end run was allowed to compete: {other:?}"),
        }
        match smallest_rss(&b, "cubical") {
            Winner::Sole { subject, .. } => assert_eq!(subject, "agda"),
            other => panic!("front-end run was allowed to compete: {other:?}"),
        }
    }

    #[test]
    fn same_depth_results_do_compete() {
        let b = board(vec![
            outcome("cubical", "agda", Depth::FullCheck, 4 << 30, 600_000),
            outcome("cubical", "mikan", Depth::FullCheck, 2 << 30, 400_000),
        ]);
        match smallest_rss(&b, "cubical") {
            Winner::Subject { subject, margin } => {
                assert_eq!(subject, "mikan");
                assert!(margin.contains("2.00x"), "{margin}");
            }
            other => panic!("expected a real comparison, got {other:?}"),
        }
    }

    #[test]
    fn an_unbuilt_subject_is_reported_not_omitted() {
        let mut skipped = outcome("cubical", "mikan", Depth::FullCheck, 0, 0);
        skipped.status = Status::Skipped;
        skipped.skip_reason = Some("no mikan binary".to_owned());
        skipped.sweep = None;
        let b = board(vec![
            outcome("cubical", "agda", Depth::FullCheck, 4 << 30, 600_000),
            skipped,
        ]);
        let md = markdown(&b);
        assert!(md.contains("not built / skipped"), "{md}");
        assert!(md.contains("no mikan binary"), "{md}");
        // Three subject columns exist whether or not they were measured.
        assert!(md.contains("| agda 2.9.0 | ragda | mikan |"));
    }

    #[test]
    fn the_gate_refuses_to_compare_across_depths() {
        let base = board(vec![outcome(
            "cubical",
            "ragda",
            Depth::Unimplemented { stage: "lex".into() },
            40 << 20,
            900,
        )]);
        let cur = board(vec![outcome("cubical", "ragda", Depth::Lex, 90 << 20, 9000)]);
        let (regressions, notes) = compare(&base, &cur, &Tolerances::default());
        assert!(regressions.is_empty(), "{regressions:?}");
        assert!(notes[0].contains("depth changed"), "{notes:?}");
    }

    #[test]
    fn the_gate_catches_a_real_regression() {
        let base = board(vec![outcome("cubical", "ragda", Depth::Lex, 100 << 20, 1000)]);
        let cur = board(vec![outcome("cubical", "ragda", Depth::Lex, 120 << 20, 1000)]);
        let (regressions, _) = compare(&base, &cur, &Tolerances::default());
        assert_eq!(regressions.len(), 1);
        assert!(regressions[0].contains("peak RSS"));
    }
}

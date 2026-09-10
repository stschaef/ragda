//! Result model, JSON serialisation, summary tables, baseline diffing and the
//! ours-vs-reference comparison report.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use serde::{Deserialize, Serialize};

use crate::measure::human_bytes;

pub const SCHEMA: u32 = 1;

/// How a case came out. `Unsupported` is deliberately distinct from `Fail`:
/// for a port in progress, "we have not built this yet" is not the same claim
/// as "we produced the wrong answer", and conflating them would flatter or
/// slander the implementation depending on the day.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Outcome {
    Pass,
    Fail,
    Error,
    Timeout,
    Oom,
    Unsupported,
    Skipped,
}

impl Outcome {
    pub fn as_str(self) -> &'static str {
        match self {
            Outcome::Pass => "pass",
            Outcome::Fail => "fail",
            Outcome::Error => "error",
            Outcome::Timeout => "timeout",
            Outcome::Oom => "oom",
            Outcome::Unsupported => "unsupported",
            Outcome::Skipped => "skipped",
        }
    }
    pub fn all() -> &'static [Outcome] {
        &[
            Outcome::Pass,
            Outcome::Fail,
            Outcome::Error,
            Outcome::Timeout,
            Outcome::Oom,
            Outcome::Unsupported,
            Outcome::Skipped,
        ]
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct DiffSummary {
    pub golden: Option<String>,
    pub token_index: usize,
    pub expected_token: String,
    pub actual_token: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CaseResult {
    pub suite: String,
    pub name: String,
    pub input: String,
    pub outcome: Outcome,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub exit_code: Option<i32>,
    pub wall_ms: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub user_ms: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sys_ms: Option<f64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub peak_rss_bytes: Option<u64>,
    pub rss_source: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub diff: Option<DiffSummary>,
}

impl CaseResult {
    pub fn key(&self) -> String {
        format!("{}/{}", self.suite, self.name)
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct HostInfo {
    pub os: String,
    pub arch: String,
    pub cores: usize,
    pub rss_backend: String,
    pub live_rss_enforcement: bool,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RunMeta {
    pub repo: String,
    pub repo_path: String,
    /// `candidate` (our implementation) or `reference` (upstream Haskell Agda).
    pub mode: String,
    pub binary: String,
    pub binary_args: Vec<String>,
    pub suites: Vec<String>,
    pub jobs: usize,
    pub timeout_s: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_rss_bytes: Option<u64>,
    pub disabled_filters: Vec<String>,
    pub capability_handshake: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RunFile {
    pub schema: u32,
    pub tool: String,
    pub created_unix: u64,
    pub meta: RunMeta,
    pub host: HostInfo,
    pub summary: Summary,
    pub cases: Vec<CaseResult>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct SuiteCounts {
    pub total: usize,
    pub pass: usize,
    pub fail: usize,
    pub error: usize,
    pub timeout: usize,
    pub oom: usize,
    pub unsupported: usize,
    pub skipped: usize,
}

impl SuiteCounts {
    fn add(&mut self, o: Outcome) {
        self.total += 1;
        match o {
            Outcome::Pass => self.pass += 1,
            Outcome::Fail => self.fail += 1,
            Outcome::Error => self.error += 1,
            Outcome::Timeout => self.timeout += 1,
            Outcome::Oom => self.oom += 1,
            Outcome::Unsupported => self.unsupported += 1,
            Outcome::Skipped => self.skipped += 1,
        }
    }
    /// Cases that were actually attempted and could have passed.
    pub fn attempted(&self) -> usize {
        self.total - self.skipped - self.unsupported
    }
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct RssStats {
    pub samples: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub median_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub p95_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub max_case: Option<String>,
}

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct Summary {
    pub totals: SuiteCounts,
    pub per_suite: BTreeMap<String, SuiteCounts>,
    pub wall_ms_total: f64,
    pub cpu_ms_total: f64,
    pub rss: RssStats,
}

pub fn summarise(cases: &[CaseResult]) -> Summary {
    let mut s = Summary::default();
    let mut rss: Vec<(u64, String)> = Vec::new();
    for c in cases {
        s.totals.add(c.outcome);
        s.per_suite.entry(c.suite.clone()).or_default().add(c.outcome);
        s.wall_ms_total += c.wall_ms;
        s.cpu_ms_total += c.user_ms.unwrap_or(0.0) + c.sys_ms.unwrap_or(0.0);
        if let Some(b) = c.peak_rss_bytes {
            rss.push((b, c.key()));
        }
    }
    rss.sort();
    s.rss.samples = rss.len();
    if !rss.is_empty() {
        s.rss.median_bytes = Some(rss[rss.len() / 2].0);
        let p95 = ((rss.len() as f64 * 0.95).ceil() as usize).saturating_sub(1);
        s.rss.p95_bytes = Some(rss[p95.min(rss.len() - 1)].0);
        let last = rss.last().unwrap();
        s.rss.max_bytes = Some(last.0);
        s.rss.max_case = Some(last.1.clone());
    }
    s
}

// ---------------------------------------------------------------------------
// printing
// ---------------------------------------------------------------------------

pub fn render_summary(run: &RunFile) -> String {
    let mut out = String::new();
    let s = &run.summary;
    let _ = writeln!(
        out,
        "\n{:<16} {:>6} {:>6} {:>6} {:>6} {:>7} {:>4} {:>12} {:>9}",
        "suite", "total", "pass", "fail", "error", "timeout", "oom", "unsupported", "skipped"
    );
    let _ = writeln!(out, "{}", "-".repeat(80));
    for (suite, c) in &s.per_suite {
        let _ = writeln!(
            out,
            "{:<16} {:>6} {:>6} {:>6} {:>6} {:>7} {:>4} {:>12} {:>9}",
            suite, c.total, c.pass, c.fail, c.error, c.timeout, c.oom, c.unsupported, c.skipped
        );
    }
    let t = &s.totals;
    let _ = writeln!(out, "{}", "-".repeat(80));
    let _ = writeln!(
        out,
        "{:<16} {:>6} {:>6} {:>6} {:>6} {:>7} {:>4} {:>12} {:>9}",
        "TOTAL", t.total, t.pass, t.fail, t.error, t.timeout, t.oom, t.unsupported, t.skipped
    );

    let mut headline = format!("\n{} / {} passing", t.pass, t.total);
    let mut notes = Vec::new();
    if t.unsupported > 0 {
        notes.push(format!("{} unsupported", t.unsupported));
    }
    if t.skipped > 0 {
        notes.push(format!("{} skipped", t.skipped));
    }
    if !notes.is_empty() {
        let _ = write!(headline, " ({})", notes.join(", "));
    }
    let _ = writeln!(out, "{headline}");
    if t.attempted() > 0 {
        let _ = writeln!(
            out,
            "{} / {} of attempted cases passing ({:.1}%)",
            t.pass,
            t.attempted(),
            100.0 * t.pass as f64 / t.attempted() as f64
        );
    }

    let _ = writeln!(
        out,
        "\nwall {:.1}s across {} jobs, cpu {:.1}s",
        s.wall_ms_total / 1000.0,
        run.meta.jobs,
        s.cpu_ms_total / 1000.0
    );
    if s.rss.samples > 0 {
        let _ = writeln!(
            out,
            "peak RSS over {} measured cases: median {}, p95 {}, max {} ({})",
            s.rss.samples,
            s.rss.median_bytes.map(human_bytes).unwrap_or_default(),
            s.rss.p95_bytes.map(human_bytes).unwrap_or_default(),
            s.rss.max_bytes.map(human_bytes).unwrap_or_default(),
            s.rss.max_case.clone().unwrap_or_default(),
        );
    } else {
        let _ = writeln!(
            out,
            "peak RSS: no measurements (rss backend: {})",
            run.host.rss_backend
        );
    }
    if run.meta.max_rss_bytes.is_some() && !run.host.live_rss_enforcement {
        let _ = writeln!(
            out,
            "warning: --max-rss is CLASSIFY-ONLY on this host: no live RSS sampling backend\n\
             (macOS 15+ requires an entitlement for `ps -o rss`). Runaway cases are\n\
             reported as `oom` after the fact but are not killed; lower --jobs."
        );
    }
    out
}

// ---------------------------------------------------------------------------
// baseline diff
// ---------------------------------------------------------------------------

pub struct BaselineDiff {
    pub newly_passing: Vec<String>,
    pub newly_failing: Vec<(String, Outcome, Outcome)>,
    pub other_changes: Vec<(String, Outcome, Outcome)>,
    pub added: Vec<String>,
    pub removed: Vec<String>,
}

pub fn diff_baseline(base: &RunFile, now: &RunFile) -> BaselineDiff {
    let old: BTreeMap<String, Outcome> =
        base.cases.iter().map(|c| (c.key(), c.outcome)).collect();
    let new: BTreeMap<String, Outcome> = now.cases.iter().map(|c| (c.key(), c.outcome)).collect();
    let mut d = BaselineDiff {
        newly_passing: Vec::new(),
        newly_failing: Vec::new(),
        other_changes: Vec::new(),
        added: Vec::new(),
        removed: Vec::new(),
    };
    for (k, o) in &new {
        match old.get(k) {
            None => d.added.push(k.clone()),
            Some(prev) if prev == o => {}
            Some(prev) => {
                if *o == Outcome::Pass {
                    d.newly_passing.push(k.clone());
                } else if *prev == Outcome::Pass {
                    d.newly_failing.push((k.clone(), *prev, *o));
                } else {
                    d.other_changes.push((k.clone(), *prev, *o));
                }
            }
        }
    }
    for k in old.keys() {
        if !new.contains_key(k) {
            d.removed.push(k.clone());
        }
    }
    d
}

pub fn render_baseline_diff(d: &BaselineDiff, limit: usize) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "\nvs baseline: +{} newly passing, -{} regressions, {} other changes, {} added, {} removed",
        d.newly_passing.len(),
        d.newly_failing.len(),
        d.other_changes.len(),
        d.added.len(),
        d.removed.len()
    );
    if !d.newly_failing.is_empty() {
        let _ = writeln!(out, "\nREGRESSIONS (were passing):");
        for (k, from, to) in d.newly_failing.iter().take(limit) {
            let _ = writeln!(out, "  {k}: {} -> {}", from.as_str(), to.as_str());
        }
        if d.newly_failing.len() > limit {
            let _ = writeln!(out, "  … {} more", d.newly_failing.len() - limit);
        }
    }
    if !d.newly_passing.is_empty() {
        let _ = writeln!(out, "\nNEWLY PASSING:");
        for k in d.newly_passing.iter().take(limit) {
            let _ = writeln!(out, "  {k}");
        }
        if d.newly_passing.len() > limit {
            let _ = writeln!(out, "  … {} more", d.newly_passing.len() - limit);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// ours vs reference
// ---------------------------------------------------------------------------

pub struct Pairing {
    pub key: String,
    pub ours_wall_ms: f64,
    pub ref_wall_ms: f64,
    pub ours_rss: Option<u64>,
    pub ref_rss: Option<u64>,
    pub ours_outcome: Outcome,
    pub ref_outcome: Outcome,
}

impl Pairing {
    pub fn time_ratio(&self) -> Option<f64> {
        (self.ref_wall_ms > 0.0).then(|| self.ours_wall_ms / self.ref_wall_ms)
    }
    pub fn rss_ratio(&self) -> Option<f64> {
        match (self.ours_rss, self.ref_rss) {
            (Some(a), Some(b)) if b > 0 => Some(a as f64 / b as f64),
            _ => None,
        }
    }
}

pub fn pair_runs(ours: &RunFile, reference: &RunFile) -> Vec<Pairing> {
    let refs: BTreeMap<&str, &CaseResult> =
        reference.cases.iter().map(|c| (c.name.as_str(), c)).collect();
    let mut out = Vec::new();
    for c in &ours.cases {
        let Some(r) = refs.get(c.name.as_str()) else {
            continue;
        };
        if c.suite != r.suite {
            continue;
        }
        // Only cases both sides actually executed carry meaningful numbers.
        let executed = |o: Outcome| !matches!(o, Outcome::Skipped | Outcome::Unsupported);
        if !executed(c.outcome) || !executed(r.outcome) {
            continue;
        }
        out.push(Pairing {
            key: c.key(),
            ours_wall_ms: c.wall_ms,
            ref_wall_ms: r.wall_ms,
            ours_rss: c.peak_rss_bytes,
            ref_rss: r.peak_rss_bytes,
            ours_outcome: c.outcome,
            ref_outcome: r.outcome,
        });
    }
    out
}

fn geomean(vals: &[f64]) -> Option<f64> {
    let vals: Vec<f64> = vals.iter().copied().filter(|v| *v > 0.0).collect();
    if vals.is_empty() {
        return None;
    }
    let s: f64 = vals.iter().map(|v| v.ln()).sum();
    Some((s / vals.len() as f64).exp())
}

fn median(vals: &mut Vec<f64>) -> Option<f64> {
    if vals.is_empty() {
        return None;
    }
    vals.sort_by(|a, b| a.partial_cmp(b).unwrap());
    Some(vals[vals.len() / 2])
}

pub fn render_comparison(ours: &RunFile, reference: &RunFile, top: usize, markdown: bool) -> String {
    let pairs = pair_runs(ours, reference);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "# {} vs {} ({} paired cases)",
        ours.meta.binary,
        reference.meta.binary,
        pairs.len()
    );
    if pairs.is_empty() {
        let _ = writeln!(
            out,
            "\nNo case was executed by both runs, so there is nothing to compare yet."
        );
        return out;
    }

    let mut time_ratios: Vec<f64> = pairs.iter().filter_map(|p| p.time_ratio()).collect();
    let mut rss_ratios: Vec<f64> = pairs.iter().filter_map(|p| p.rss_ratio()).collect();
    let ours_rss_total: u64 = pairs.iter().filter_map(|p| p.ours_rss).sum();
    let ref_rss_total: u64 = pairs.iter().filter_map(|p| p.ref_rss).sum();
    let ours_wall: f64 = pairs.iter().map(|p| p.ours_wall_ms).sum();
    let ref_wall: f64 = pairs.iter().map(|p| p.ref_wall_ms).sum();

    let _ = writeln!(out, "\n## Aggregate (ratio < 1 means we are better)\n");
    let _ = writeln!(out, "| metric | ours | reference | ratio |");
    let _ = writeln!(out, "|---|---:|---:|---:|");
    let _ = writeln!(
        out,
        "| total wall | {:.1}s | {:.1}s | {:.2}× |",
        ours_wall / 1000.0,
        ref_wall / 1000.0,
        if ref_wall > 0.0 { ours_wall / ref_wall } else { 0.0 }
    );
    let _ = writeln!(
        out,
        "| sum of peak RSS | {} | {} | {:.2}× |",
        human_bytes(ours_rss_total),
        human_bytes(ref_rss_total),
        if ref_rss_total > 0 {
            ours_rss_total as f64 / ref_rss_total as f64
        } else {
            0.0
        }
    );
    let _ = writeln!(
        out,
        "| per-case wall ratio | geomean {:.2}× | median {:.2}× | n={} |",
        geomean(&time_ratios).unwrap_or(0.0),
        median(&mut time_ratios).unwrap_or(0.0),
        time_ratios.len()
    );
    let _ = writeln!(
        out,
        "| per-case RSS ratio | geomean {:.2}× | median {:.2}× | n={} |",
        geomean(&rss_ratios).unwrap_or(0.0),
        median(&mut rss_ratios).unwrap_or(0.0),
        rss_ratios.len()
    );

    let mut by_rss: Vec<&Pairing> = pairs.iter().filter(|p| p.rss_ratio().is_some()).collect();
    by_rss.sort_by(|a, b| {
        b.rss_ratio()
            .unwrap()
            .partial_cmp(&a.rss_ratio().unwrap())
            .unwrap()
    });
    let mut by_time: Vec<&Pairing> = pairs.iter().filter(|p| p.time_ratio().is_some()).collect();
    by_time.sort_by(|a, b| {
        b.time_ratio()
            .unwrap()
            .partial_cmp(&a.time_ratio().unwrap())
            .unwrap()
    });

    let table = |title: &str, rows: Vec<&Pairing>, by_rss: bool, out: &mut String| {
        let _ = writeln!(out, "\n## {title}\n");
        let _ = writeln!(
            out,
            "| case | ours RSS | ref RSS | RSS ratio | ours wall | ref wall | wall ratio |"
        );
        let _ = writeln!(out, "|---|---:|---:|---:|---:|---:|---:|");
        for p in rows {
            let _ = writeln!(
                out,
                "| {} | {} | {} | {} | {:.0} ms | {:.0} ms | {} |",
                p.key,
                p.ours_rss.map(human_bytes).unwrap_or_else(|| "-".into()),
                p.ref_rss.map(human_bytes).unwrap_or_else(|| "-".into()),
                p.rss_ratio()
                    .map(|r| format!("{r:.2}×"))
                    .unwrap_or_else(|| "-".into()),
                p.ours_wall_ms,
                p.ref_wall_ms,
                p.time_ratio()
                    .map(|r| format!("{r:.2}×"))
                    .unwrap_or_else(|| "-".into()),
            );
        }
        let _ = by_rss;
    };

    table(
        "Worst memory regressions",
        by_rss.iter().copied().take(top).collect(),
        true,
        &mut out,
    );
    table(
        "Best memory improvements",
        by_rss.iter().rev().copied().take(top).collect(),
        true,
        &mut out,
    );
    table(
        "Worst time regressions",
        by_time.iter().copied().take(top).collect(),
        false,
        &mut out,
    );

    let disagreements: Vec<&Pairing> = pairs
        .iter()
        .filter(|p| p.ours_outcome != p.ref_outcome)
        .collect();
    let _ = writeln!(
        out,
        "\n## Outcome disagreements: {} of {}\n",
        disagreements.len(),
        pairs.len()
    );
    for p in disagreements.iter().take(top) {
        let _ = writeln!(
            out,
            "- `{}`: ours `{}`, reference `{}`",
            p.key,
            p.ours_outcome.as_str(),
            p.ref_outcome.as_str()
        );
    }
    if !markdown {
        // The report is markdown either way; the flag only suppresses the
        // reminder that it is meant to be pasted somewhere.
        let _ = writeln!(
            out,
            "\n(Rendered as markdown: paste directly into a report or PR.)"
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn case(suite: &str, name: &str, o: Outcome, wall: f64, rss: Option<u64>) -> CaseResult {
        CaseResult {
            suite: suite.into(),
            name: name.into(),
            input: String::new(),
            outcome: o,
            reason: None,
            exit_code: None,
            wall_ms: wall,
            user_ms: Some(wall * 0.9),
            sys_ms: Some(wall * 0.1),
            peak_rss_bytes: rss,
            rss_source: "time_wrapper".into(),
            diff: None,
        }
    }

    fn run_file(cases: Vec<CaseResult>) -> RunFile {
        let summary = summarise(&cases);
        RunFile {
            schema: SCHEMA,
            tool: "conformance".into(),
            created_unix: 0,
            meta: RunMeta {
                repo: "agda".into(),
                repo_path: "/agda".into(),
                mode: "candidate".into(),
                binary: "ragda".into(),
                binary_args: vec![],
                suites: vec!["Succeed".into()],
                jobs: 4,
                timeout_s: 60.0,
                max_rss_bytes: None,
                disabled_filters: vec![],
                capability_handshake: "none".into(),
            },
            host: HostInfo {
                os: "test".into(),
                arch: "test".into(),
                cores: 4,
                rss_backend: "time_wrapper".into(),
                live_rss_enforcement: false,
            },
            summary,
            cases,
        }
    }

    #[test]
    fn summary_counts_and_stats() {
        let cases = vec![
            case("Succeed", "A", Outcome::Pass, 10.0, Some(100)),
            case("Succeed", "B", Outcome::Fail, 20.0, Some(300)),
            case("Fail", "C", Outcome::Unsupported, 1.0, None),
        ];
        let s = summarise(&cases);
        assert_eq!(s.totals.total, 3);
        assert_eq!(s.totals.pass, 1);
        assert_eq!(s.totals.unsupported, 1);
        assert_eq!(s.per_suite["Succeed"].total, 2);
        assert_eq!(s.rss.samples, 2);
        assert_eq!(s.rss.max_bytes, Some(300));
        assert_eq!(s.rss.max_case.as_deref(), Some("Succeed/B"));
        assert_eq!(s.totals.attempted(), 2);
    }

    #[test]
    fn baseline_diff_classifies_changes() {
        let base = run_file(vec![
            case("Succeed", "A", Outcome::Pass, 1.0, None),
            case("Succeed", "B", Outcome::Unsupported, 1.0, None),
        ]);
        let now = run_file(vec![
            case("Succeed", "A", Outcome::Fail, 1.0, None),
            case("Succeed", "B", Outcome::Pass, 1.0, None),
            case("Succeed", "C", Outcome::Pass, 1.0, None),
        ]);
        let d = diff_baseline(&base, &now);
        assert_eq!(d.newly_passing, vec!["Succeed/B"]);
        assert_eq!(d.newly_failing.len(), 1);
        assert_eq!(d.added, vec!["Succeed/C"]);
    }

    #[test]
    fn comparison_pairs_only_executed_cases() {
        let ours = run_file(vec![
            case("Succeed", "A", Outcome::Pass, 100.0, Some(200)),
            case("Succeed", "B", Outcome::Unsupported, 0.0, None),
        ]);
        let reference = run_file(vec![
            case("Succeed", "A", Outcome::Pass, 400.0, Some(800)),
            case("Succeed", "B", Outcome::Pass, 10.0, Some(10)),
        ]);
        let pairs = pair_runs(&ours, &reference);
        assert_eq!(pairs.len(), 1);
        assert!((pairs[0].rss_ratio().unwrap() - 0.25).abs() < 1e-9);
        let text = render_comparison(&ours, &reference, 5, true);
        assert!(text.contains("0.25×"));
    }

    #[test]
    fn json_round_trip() {
        let run = run_file(vec![case("Succeed", "A", Outcome::Pass, 1.0, Some(2))]);
        let text = serde_json::to_string(&run).unwrap();
        let back: RunFile = serde_json::from_str(&text).unwrap();
        assert_eq!(back.cases.len(), 1);
        assert_eq!(back.cases[0].outcome, Outcome::Pass);
    }
}

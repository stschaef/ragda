//! The conformance harness: how much of the real Agda and Mikan test suites
//! does this port pass, and at what cost in time and memory?
//!
//! ```text
//! conformance run      --repo agda --suite Succeed,Fail [--binary …] [--json out.json]
//! conformance list     --repo mikan
//! conformance compare  --ours ours.json --reference agda.json
//! conformance selftest
//! ```
//!
//! The semantics of each suite — how upstream decides pass from fail, what the
//! golden files contain, and how output is normalised before comparison — are
//! specified in `docs/TEST-SUITES.md`, with `file:line` references into the
//! Haskell sources. That document is the contract; this program implements it.
//!
//! ## Honesty rules
//!
//! * A case whose binary said "not implemented" is `unsupported`, never `fail`.
//!   The two are counted separately everywhere.
//! * A binary that has not answered the capability handshake
//!   (`--conformance-capabilities`) is credited with *nothing*: every case is
//!   `unsupported`. This matters because upstream `Succeed` cases pass on
//!   silence (see `docs/TEST-SUITES.md` §8.1), so a stub that exits 0 would
//!   otherwise "pass" 1844 tests without typechecking a single character.
//! * Cases upstream itself disables are `skipped`, with the matching pattern
//!   recorded, and are excluded from the pass rate denominator.

#![forbid(unsafe_code)]

mod filters;
mod measure;
mod normalise;
mod report;
mod runner;
mod suite;

use std::collections::BTreeSet;
use std::io::IsTerminal;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use filters::FilterSet;
use measure::{human_bytes, parse_bytes, RssSource, Sampler, SamplerBackend, TimeWrapper};
use normalise::{first_word_difference, CleanConfig};
use report::{
    diff_baseline, render_baseline_diff, render_comparison, render_summary, summarise, CaseResult,
    DiffSummary, HostInfo, Outcome, RunFile, RunMeta, SCHEMA,
};
use runner::{Executor, Kill, RunResult, RunSpec};
use suite::{Case, Repo, RepoKind, Suite};

const USAGE: &str = "\
conformance — measure this port against the real Agda/Mikan test suites

USAGE:
  conformance run [OPTIONS]
  conformance list [--repo agda|mikan] [--suite S,...]
  conformance compare --ours OURS.json --reference REF.json [--top N]
  conformance selftest [--alloc-mb 256]

RUN OPTIONS:
  --repo agda|mikan        Which reference repository (default: agda)
  --repo-path PATH         Override its location (default: $AGDA_REFERENCE_REPO
                           / $MIKAN_REFERENCE_REPO, else ~/agda, ~/mikan)
  --suite S[,S...]         Suites to run, or `all` / `runnable`
                           (default: runnable)
  --binary PATH            The implementation under test (default: build and use
                           target/<profile>/ragda)
  --binary-arg ARG         Extra leading argument for it; repeatable
  --reference PATH         Run the upstream Haskell agda instead. Implies
                           --assume-capable and disables `unsupported`
                           detection; the run is tagged mode=reference.
  --release                Build/use the release profile of ragda
  --no-build               Do not run `cargo build` for the default binary
  --jobs N                 Parallel cases (default: available cores)
  --timeout SECS           Per-case wall clock limit (default: 60)
  --max-rss SIZE           Per-case peak RSS ceiling, e.g. 2G, 512M
  --no-rts-caps            Ignore the heap caps upstream sets with +RTS -M
  --fdebug                 Also run cases needing an -fdebug build
  --exec                   Also run cases that shell out (GHC/node)
  --assume-capable         Skip the capability handshake (dangerous: see above)
  --fast-unsupported       Do not execute cases the binary cannot support; they
                           are reported `unsupported` without time/RSS numbers
  --package-name S         Value for cleanOutput rule 13 (the cabal unit id)
  --filter SUBSTR          Only cases whose name contains SUBSTR
  --limit N                Only the first N selected cases
  --json PATH              Write machine-readable results
  --baseline PATH          Diff against a previous --json file
  --sample-interval-ms N   RSS sampling period (default: 25)
  --quiet                  No progress output
";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        // Internal helpers, used by `selftest` and by the /usr/bin/time probe.
        Some("__nop") => ExitCode::SUCCESS,
        Some("__burn") => burn(args.get(1).and_then(|s| s.parse().ok()).unwrap_or(64)),
        Some("__spin") => loop {
            std::thread::sleep(Duration::from_millis(50));
        },
        Some("run") => dispatch(run_cmd(&args[1..])),
        Some("list") => dispatch(list_cmd(&args[1..])),
        Some("compare") => dispatch(compare_cmd(&args[1..])),
        Some("selftest") => dispatch(selftest_cmd(&args[1..])),
        Some("-h") | Some("--help") | None => {
            print!("{USAGE}");
            ExitCode::SUCCESS
        }
        Some(other) => {
            eprintln!("conformance: unknown subcommand {other:?}\n");
            print!("{USAGE}");
            ExitCode::from(2)
        }
    }
}

fn dispatch(r: Result<ExitCode, String>) -> ExitCode {
    match r {
        Ok(c) => c,
        Err(e) => {
            eprintln!("conformance: {e}");
            ExitCode::from(2)
        }
    }
}

/// Allocate and touch `mb` megabytes, so that the parent can check its own
/// peak-RSS measurement against a known quantity.
fn burn(mb: usize) -> ExitCode {
    let mut v: Vec<u8> = vec![0; mb * 1024 * 1024];
    // Touch one byte per page so the pages are really resident.
    let mut i = 0;
    while i < v.len() {
        v[i] = (i % 251) as u8;
        i += 4096;
    }
    let checksum: u64 = v.iter().step_by(1024 * 1024).map(|b| *b as u64).sum();
    println!("burned {mb} MiB (checksum {checksum})");
    ExitCode::SUCCESS
}

// ---------------------------------------------------------------------------
// argument parsing
// ---------------------------------------------------------------------------

struct Args {
    flags: BTreeSet<String>,
    values: Vec<(String, String)>,
}

impl Args {
    fn parse(argv: &[String], with_value: &[&str]) -> Result<Args, String> {
        let mut a = Args {
            flags: BTreeSet::new(),
            values: Vec::new(),
        };
        let mut it = argv.iter().peekable();
        while let Some(arg) = it.next() {
            let Some(name) = arg.strip_prefix("--") else {
                return Err(format!("unexpected positional argument {arg:?}"));
            };
            if let Some((k, v)) = name.split_once('=') {
                a.values.push((k.to_owned(), v.to_owned()));
            } else if with_value.contains(&name) {
                let v = it
                    .next()
                    .ok_or_else(|| format!("--{name} needs a value"))?
                    .clone();
                a.values.push((name.to_owned(), v));
            } else {
                a.flags.insert(name.to_owned());
            }
        }
        Ok(a)
    }
    fn has(&self, k: &str) -> bool {
        self.flags.contains(k)
    }
    fn get(&self, k: &str) -> Option<&str> {
        self.values
            .iter()
            .rev()
            .find(|(n, _)| n == k)
            .map(|(_, v)| v.as_str())
    }
    fn all(&self, k: &str) -> Vec<String> {
        self.values
            .iter()
            .filter(|(n, _)| n == k)
            .map(|(_, v)| v.clone())
            .collect()
    }
    fn num<T: std::str::FromStr>(&self, k: &str) -> Result<Option<T>, String> {
        match self.get(k) {
            None => Ok(None),
            Some(v) => v
                .parse()
                .map(Some)
                .map_err(|_| format!("--{k}: cannot parse {v:?}")),
        }
    }
    fn reject_unknown(&self, known_flags: &[&str], known_values: &[&str]) -> Result<(), String> {
        for f in &self.flags {
            if !known_flags.contains(&f.as_str()) {
                return Err(format!("unknown flag --{f}"));
            }
        }
        for (k, _) in &self.values {
            if !known_values.contains(&k.as_str()) {
                return Err(format!("unknown option --{k}"));
            }
        }
        Ok(())
    }
}

fn workspace_root() -> PathBuf {
    // crates/conformance -> crates -> workspace root
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.pop();
    p.pop();
    p
}

fn default_repo_path(kind: RepoKind) -> PathBuf {
    let (env_var, dir) = match kind {
        RepoKind::Agda => ("AGDA_REFERENCE_REPO", "agda"),
        RepoKind::Mikan => ("MIKAN_REFERENCE_REPO", "mikan"),
    };
    if let Ok(p) = std::env::var(env_var) {
        return PathBuf::from(p);
    }
    match std::env::var("HOME") {
        Ok(home) => PathBuf::from(home).join(dir),
        Err(_) => PathBuf::from(dir),
    }
}

fn resolve_repo(a: &Args) -> Result<Repo, String> {
    let kind = match a.get("repo").unwrap_or("agda") {
        "agda" => RepoKind::Agda,
        "mikan" => RepoKind::Mikan,
        other => return Err(format!("--repo must be agda or mikan, not {other:?}")),
    };
    let root = a
        .get("repo-path")
        .map(PathBuf::from)
        .unwrap_or_else(|| default_repo_path(kind));
    if !root.join("test").is_dir() {
        return Err(format!(
            "{} does not look like an Agda/Mikan checkout (no test/ directory)",
            root.display()
        ));
    }
    Ok(Repo { kind, root })
}

fn resolve_suites(a: &Args, repo: &Repo) -> Result<Vec<Suite>, String> {
    let spec = a.get("suite").unwrap_or("runnable");
    let mut out = match spec {
        "runnable" => Suite::default_selection(),
        "all" => Suite::all().to_vec(),
        list => {
            let mut v = Vec::new();
            for name in list.split(',').filter(|s| !s.is_empty()) {
                v.push(Suite::parse(name).ok_or_else(|| format!("unknown suite {name:?}"))?);
            }
            v
        }
    };
    // Suites that simply do not exist in one of the repositories.
    out.retain(|s| {
        !matches!(
            (s, repo.kind),
            (Suite::Perf, RepoKind::Agda)
                | (Suite::Compiler, RepoKind::Mikan)
                | (Suite::LibSucceed, RepoKind::Mikan)
                | (Suite::Interactive, RepoKind::Mikan)
        )
    });
    Ok(out)
}

// ---------------------------------------------------------------------------
// list
// ---------------------------------------------------------------------------

fn list_cmd(argv: &[String]) -> Result<ExitCode, String> {
    let a = Args::parse(argv, &["repo", "repo-path", "suite"])?;
    a.reject_unknown(&[], &["repo", "repo-path", "suite"])?;
    let repo = resolve_repo(&a)?;
    let suites = resolve_suites(&a, &repo)?;
    println!("{} at {}", repo_name(&repo), repo.root.display());
    println!(
        "{:<16} {:>7} {:>9} {:<}",
        "suite", "cases", "skipped", "note"
    );
    println!("{}", "-".repeat(72));
    let mut total = 0;
    for s in suites {
        let cases = suite::discover(&repo, s);
        let skipped = cases.iter().filter(|c| c.preset_skip.is_some()).count();
        let note = cases
            .iter()
            .find_map(|c| c.preset_skip.clone())
            .unwrap_or_default();
        total += cases.len();
        println!(
            "{:<16} {:>7} {:>9} {:<}",
            s.name(),
            cases.len(),
            skipped,
            note
        );
    }
    println!("{}", "-".repeat(72));
    println!("{:<16} {:>7}", "TOTAL", total);
    Ok(ExitCode::SUCCESS)
}

fn repo_name(repo: &Repo) -> &'static str {
    match repo.kind {
        RepoKind::Agda => "agda",
        RepoKind::Mikan => "mikan",
    }
}

// ---------------------------------------------------------------------------
// capability handshake
// ---------------------------------------------------------------------------

struct Capabilities {
    advertised: bool,
    suites: BTreeSet<String>,
    note: String,
}

impl Capabilities {
    fn everything(note: &str) -> Capabilities {
        Capabilities {
            advertised: true,
            suites: Suite::all().iter().map(|s| s.name().to_owned()).collect(),
            note: note.to_owned(),
        }
    }
    fn supports(&self, s: Suite) -> bool {
        self.advertised && self.suites.contains(s.name())
    }
}

/// Ask the binary what it implements.
///
/// Protocol (ours; upstream Agda has nothing like it):
/// ```text
/// $ ragda --conformance-capabilities
/// conformance-capabilities 1
/// suites: Succeed Fail
/// ```
/// Anything else — a non-zero exit, an empty answer, a stub that ignores the
/// flag — means "implements nothing", and every case is reported `unsupported`.
fn handshake(binary: &Path, prefix_args: &[String], cwd: &Path) -> Capabilities {
    let out = Command::new(binary)
        .args(prefix_args)
        .arg("--conformance-capabilities")
        .current_dir(cwd)
        .output();
    let Ok(out) = out else {
        return Capabilities {
            advertised: false,
            suites: BTreeSet::new(),
            note: format!("cannot execute {}", binary.display()),
        };
    };
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let mut suites = BTreeSet::new();
    let mut advertised = false;
    for line in text.lines() {
        let line = line.trim();
        if line.starts_with("conformance-capabilities") && out.status.success() {
            advertised = true;
        } else if let Some(rest) = line.strip_prefix("suites:") {
            for s in rest.split_whitespace() {
                suites.insert(s.to_owned());
            }
        }
    }
    if advertised {
        Capabilities {
            advertised: true,
            suites,
            note: "binary advertised capabilities".to_owned(),
        }
    } else {
        Capabilities {
            advertised: false,
            suites: BTreeSet::new(),
            note: format!(
                "binary does not answer --conformance-capabilities (exit {:?}, {} bytes of output)",
                out.status.code(),
                text.len()
            ),
        }
    }
}

/// Markers that mean "this code path is not written yet" rather than "wrong
/// answer". Only consulted for the candidate implementation, never for
/// `--reference`.
const UNSUPPORTED_MARKERS: [&str; 6] = [
    "not implemented yet",
    "not yet implemented",
    "not implemented",
    "unimplemented",
    "internal error: Unimplemented",
    "not supported yet",
];

/// Exit code by which `ragda` reports "unimplemented" (0, 1, 42, 71, 113 and
/// 120 are taken by Agda itself, `docs/TEST-SUITES.md` §1.2).
///
/// 86 is `RagdaError::Unimplemented` in `crates/agda-cli/src/exit_code.rs`,
/// which is the definition of record: it is documented there, in
/// `crates/agda-cli/src/pipeline.rs`, and in `ragda --help`, and it is paired
/// with 87 for the `--max-heap-mb` budget.  This constant used to read 3;
/// `docs/RECONCILE.md` item 19 settled the disagreement in favour of the side
/// that had published the contract.
const UNSUPPORTED_EXIT_CODE: i32 = 86;

/// The codes upstream `agda` 2.9.0 itself returns (`docs/TEST-SUITES.md` §1.2).
/// [`UNSUPPORTED_EXIT_CODE`] must not be one of them, or "not ported yet" and
/// "ported and wrong" become indistinguishable.
#[cfg(test)]
const AGDA_EXIT_CODES: [i32; 6] = [0, 1, 42, 71, 113, 120];

// ---------------------------------------------------------------------------
// run
// ---------------------------------------------------------------------------

fn run_cmd(argv: &[String]) -> Result<ExitCode, String> {
    const VALUES: &[&str] = &[
        "repo",
        "repo-path",
        "suite",
        "binary",
        "binary-arg",
        "reference",
        "jobs",
        "timeout",
        "max-rss",
        "package-name",
        "filter",
        "limit",
        "json",
        "baseline",
        "sample-interval-ms",
    ];
    const FLAGS: &[&str] = &[
        "release",
        "no-build",
        "no-rts-caps",
        "fdebug",
        "exec",
        "assume-capable",
        "fast-unsupported",
        "quiet",
    ];
    let a = Args::parse(argv, VALUES)?;
    a.reject_unknown(FLAGS, VALUES)?;
    filters::self_check()?;

    let repo = resolve_repo(&a)?;
    let suites = resolve_suites(&a, &repo)?;
    let quiet = a.has("quiet");

    // Which binary, and in which mode?
    let reference = a.get("reference").map(PathBuf::from);
    let prefix_args = a.all("binary-arg");
    let (binary, mode) = match (&reference, a.get("binary")) {
        (Some(r), _) => (r.clone(), "reference"),
        (None, Some(b)) => (PathBuf::from(b), "candidate"),
        (None, None) => (default_ragda(&a, quiet)?, "candidate"),
    };
    if !binary.exists() && binary.components().count() > 1 {
        return Err(format!("no such binary: {}", binary.display()));
    }

    let caps = if mode == "reference" {
        Capabilities::everything("reference binary: handshake skipped")
    } else if a.has("assume-capable") {
        Capabilities::everything("--assume-capable: handshake skipped")
    } else {
        handshake(&binary, &prefix_args, &repo.root)
    };

    // Which upstream disable-lists apply.
    let mut active_filters = vec![
        FilterSet::Always,
        FilterSet::SystemDeps,
        FilterSet::MakefileSetup,
    ];
    if !a.has("fdebug") {
        active_filters.push(FilterSet::FDebug);
    }
    if !a.has("exec") {
        active_filters.push(FilterSet::Exec);
    }

    let jobs = a.num::<usize>("jobs")?.unwrap_or_else(|| {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(4)
    });
    let timeout = Duration::from_secs_f64(a.num::<f64>("timeout")?.unwrap_or(60.0));
    let max_rss = match a.get("max-rss") {
        Some(s) => Some(parse_bytes(s)?),
        None => None,
    };
    let sample_ms = a.num::<u64>("sample-interval-ms")?.unwrap_or(25);
    let honour_rts_caps = !a.has("no-rts-caps");
    let fast_unsupported = a.has("fast-unsupported");

    // Discover.
    let mut cases: Vec<Case> = Vec::new();
    for s in &suites {
        cases.extend(suite::discover(&repo, *s));
    }
    if let Some(f) = a.get("filter") {
        cases.retain(|c| c.name.contains(f) || c.input.contains(f));
    }
    if let Some(n) = a.num::<usize>("limit")? {
        cases.truncate(n);
    }
    if cases.is_empty() {
        return Err("no cases selected".to_owned());
    }

    // Measurement backends.
    let self_exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let time_wrapper = TimeWrapper::detect(&self_exe);
    let sampler_backend = if max_rss.is_some() {
        Sampler::detect_backend()
    } else {
        SamplerBackend::Unavailable
    };
    let sampler = Sampler::start(sampler_backend, Duration::from_millis(sample_ms));
    let scratch = std::env::temp_dir().join(format!("conformance-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let executor = Executor {
        time_wrapper: time_wrapper.clone(),
        sampler: sampler.clone(),
        poll_interval: Duration::from_millis(5),
        report_dir: scratch.clone(),
    };

    if !quiet {
        eprintln!(
            "conformance: {} cases from {} ({}), binary {} [{}]",
            cases.len(),
            repo_name(&repo),
            repo.root.display(),
            binary.display(),
            mode
        );
        eprintln!(
            "conformance: jobs={jobs} timeout={:.0}s rss={} sampler={:?} {}",
            timeout.as_secs_f64(),
            match &time_wrapper {
                Some(tw) => format!("{:?}", tw.flavor),
                None => "unavailable".to_owned(),
            },
            sampler_backend,
            if caps.advertised {
                String::new()
            } else {
                format!("\nconformance: {} -> all cases unsupported", caps.note)
            }
        );
    }

    let clean_cfg = CleanConfig {
        dialect: repo.dialect(),
        agda_bin_name: binary
            .file_name()
            .map(|s| s.to_string_lossy().into_owned())
            .unwrap_or_default(),
        pwd: repo.root.display().to_string(),
        package: a.get("package-name").map(str::to_owned),
    };
    let interaction_pwd = repo
        .abs(suite::interaction_dir(&repo))
        .display()
        .to_string();

    let started = std::time::Instant::now();
    let results = runner::parallel_map(
        &cases,
        jobs,
        |_, case| {
            run_one(
                &repo,
                case,
                &executor,
                &binary,
                &prefix_args,
                mode,
                &caps,
                &active_filters,
                timeout,
                max_rss,
                honour_rts_caps,
                fast_unsupported,
                &clean_cfg,
                &interaction_pwd,
                &scratch,
            )
        },
        |done, total| {
            if quiet || (done % 200 != 0 && done != total) {
                return;
            }
            // `\r` only helps on a terminal; in a log it makes one long line.
            if std::io::stderr().is_terminal() {
                eprint!("\rconformance: {done}/{total} cases");
                if done == total {
                    eprintln!();
                }
            } else {
                eprintln!("conformance: {done}/{total} cases");
            }
        },
    );
    sampler.shutdown();
    let _ = std::fs::remove_dir_all(&scratch);

    let summary = summarise(&results);
    let run = RunFile {
        schema: SCHEMA,
        tool: concat!("conformance ", env!("CARGO_PKG_VERSION")).to_owned(),
        created_unix: SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_secs())
            .unwrap_or(0),
        meta: RunMeta {
            repo: repo_name(&repo).to_owned(),
            repo_path: repo.root.display().to_string(),
            mode: mode.to_owned(),
            binary: binary.display().to_string(),
            binary_args: prefix_args.clone(),
            suites: suites.iter().map(|s| s.name().to_owned()).collect(),
            jobs,
            timeout_s: timeout.as_secs_f64(),
            max_rss_bytes: max_rss,
            disabled_filters: active_filters
                .iter()
                .map(|f| f.as_str().to_owned())
                .collect(),
            capability_handshake: caps.note.clone(),
        },
        host: HostInfo {
            os: std::env::consts::OS.to_owned(),
            arch: std::env::consts::ARCH.to_owned(),
            cores: std::thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(0),
            rss_backend: match &time_wrapper {
                Some(tw) => format!("/usr/bin/time ({:?})", tw.flavor),
                None => format!("sampler ({sampler_backend:?})"),
            },
            live_rss_enforcement: sampler_backend != SamplerBackend::Unavailable,
        },
        summary,
        cases: results,
    };

    print!("{}", render_summary(&run));
    println!(
        "\nharness wall clock: {:.1}s",
        started.elapsed().as_secs_f64()
    );

    if let Some(path) = a.get("json") {
        let text = serde_json::to_string_pretty(&run).map_err(|e| e.to_string())?;
        std::fs::write(path, text).map_err(|e| format!("cannot write {path}: {e}"))?;
        if !quiet {
            println!("wrote {path}");
        }
    }

    let mut regressions = 0;
    if let Some(path) = a.get("baseline") {
        let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
        let base: RunFile = serde_json::from_str(&text).map_err(|e| e.to_string())?;
        let d = diff_baseline(&base, &run);
        regressions = d.newly_failing.len();
        print!("{}", render_baseline_diff(&d, 25));
    }

    Ok(if regressions > 0 {
        ExitCode::from(1)
    } else {
        ExitCode::SUCCESS
    })
}

#[allow(clippy::too_many_arguments)]
fn run_one(
    repo: &Repo,
    case: &Case,
    executor: &Executor,
    binary: &Path,
    prefix_args: &[String],
    mode: &str,
    caps: &Capabilities,
    active_filters: &[FilterSet],
    timeout: Duration,
    max_rss: Option<u64>,
    honour_rts_caps: bool,
    fast_unsupported: bool,
    clean_cfg: &CleanConfig,
    interaction_pwd: &str,
    scratch: &Path,
) -> CaseResult {
    let mut result = CaseResult {
        suite: case.suite.name().to_owned(),
        name: case.name.clone(),
        input: case.input.clone(),
        outcome: Outcome::Skipped,
        reason: None,
        exit_code: None,
        wall_ms: 0.0,
        user_ms: None,
        sys_ms: None,
        peak_rss_bytes: None,
        rss_source: RssSource::None.as_str().to_owned(),
        diff: None,
    };

    if let Some(reason) = &case.preset_skip {
        result.reason = Some(reason.clone());
        return result;
    }
    if let Some((set, pattern)) =
        filters::disabled_by(&case.tasty_path, active_filters, repo.is_mikan())
    {
        result.reason = Some(format!("upstream-disabled ({}: {pattern})", set.as_str()));
        return result;
    }
    // A binary that has not claimed this suite cannot be credited with a pass,
    // whatever it prints (see the honesty rules at the top of this file). We
    // still execute the case, so that the run carries real time and peak-RSS
    // numbers for it; `--fast-unsupported` turns that off.
    let unsupported_by_handshake = (!caps.supports(case.suite)).then(|| {
        if caps.advertised {
            format!("binary does not advertise suite {}", case.suite.name())
        } else {
            caps.note.clone()
        }
    });
    if unsupported_by_handshake.is_some() && fast_unsupported {
        result.outcome = Outcome::Unsupported;
        result.reason = unsupported_by_handshake;
        return result;
    }

    let compile_dir = scratch.join(format!("out-{}-{}", case.suite.name(), case.name));
    let _ = std::fs::create_dir_all(&compile_dir);
    let plan = suite::plan(repo, case, &compile_dir);

    let effective_max_rss = match (max_rss, case.rts_heap_cap) {
        (Some(m), Some(c)) if honour_rts_caps => Some(m.min(c)),
        (Some(m), _) => Some(m),
        (None, Some(c)) if honour_rts_caps => Some(c),
        _ => None,
    };

    let mut args = prefix_args.to_vec();
    args.extend(plan.args.clone());
    let spec = RunSpec {
        program: binary.to_path_buf(),
        args,
        cwd: plan.cwd.clone(),
        env: plan.env.clone(),
        stdin: plan.stdin.clone(),
        timeout,
        max_rss: effective_max_rss,
    };
    let run = executor.run(&spec, &format!("{}-{}", case.suite.name(), case.name));
    let _ = std::fs::remove_dir_all(&compile_dir);

    result.wall_ms = run.wall_ms;
    result.user_ms = run.user_ms;
    result.sys_ms = run.sys_ms;
    result.peak_rss_bytes = run.peak_rss_bytes;
    result.rss_source = run.rss_source.as_str().to_owned();
    result.exit_code = run.exit_code;

    if let Some(err) = &run.spawn_error {
        result.outcome = Outcome::Error;
        result.reason = Some(err.clone());
        return result;
    }
    if let Some(reason) = unsupported_by_handshake {
        result.outcome = Outcome::Unsupported;
        result.reason = Some(match run.killed {
            Some(Kill::Timeout) => format!("{reason} (also: timed out)"),
            Some(Kill::Rss) => format!("{reason} (also: over the RSS ceiling)"),
            None => reason,
        });
        return result;
    }
    match run.killed {
        Some(Kill::Timeout) => {
            result.outcome = Outcome::Timeout;
            result.reason = Some(format!("exceeded {:.0}s", timeout.as_secs_f64()));
            return result;
        }
        Some(Kill::Rss) => {
            result.outcome = Outcome::Oom;
            result.reason = effective_max_rss.map(|m| format!("killed above {}", human_bytes(m)));
            return result;
        }
        None => {}
    }
    // Post-hoc OOM: without a live sampler we can only classify after the fact.
    if let (Some(limit), Some(peak)) = (effective_max_rss, run.peak_rss_bytes) {
        if peak > limit {
            result.outcome = Outcome::Oom;
            result.reason = Some(format!(
                "peak RSS {} over the {} ceiling (not killed: no live sampling on this host)",
                human_bytes(peak),
                human_bytes(limit)
            ));
            return result;
        }
    }
    if mode == "candidate" {
        if let Some(reason) = unsupported_reason(&run) {
            result.outcome = Outcome::Unsupported;
            result.reason = Some(reason);
            return result;
        }
    }

    // Golden comparison.
    let cfg = if case.suite == Suite::Interaction {
        CleanConfig {
            pwd: interaction_pwd.to_owned(),
            ..clean_cfg.clone()
        }
    } else {
        clean_cfg.clone()
    };
    let comparison = suite::verdict(repo, case, &run, &cfg);
    if comparison.golden_missing {
        result.outcome = Outcome::Error;
        result.reason = Some(format!(
            "missing golden file {}",
            comparison
                .golden_path
                .map(|p| p.display().to_string())
                .unwrap_or_default()
        ));
        return result;
    }
    if comparison.passes() {
        result.outcome = Outcome::Pass;
    } else {
        result.outcome = Outcome::Fail;
        if let Some((i, e, a)) = first_word_difference(&comparison.expected, &comparison.actual) {
            result.diff = Some(DiffSummary {
                golden: comparison
                    .golden_path
                    .as_ref()
                    .map(|p| p.display().to_string()),
                token_index: i,
                expected_token: e,
                actual_token: a,
            });
        }
        if run.stderr_filtered {
            result.reason = Some("note: /usr/bin/time diagnostics filtered from stderr".to_owned());
        }
    }
    result
}

fn unsupported_reason(run: &RunResult) -> Option<String> {
    if run.exit_code == Some(UNSUPPORTED_EXIT_CODE) {
        return Some(format!("exit {UNSUPPORTED_EXIT_CODE} (not implemented)"));
    }
    let hay = format!("{}{}", run.stdout, run.stderr);
    let lower = hay.to_lowercase();
    UNSUPPORTED_MARKERS
        .iter()
        .find(|m| lower.contains(&m.to_lowercase()))
        .map(|m| format!("reported {m:?}"))
}

/// Build (unless `--no-build`) and locate `target/<profile>/ragda`.
fn default_ragda(a: &Args, quiet: bool) -> Result<PathBuf, String> {
    let root = workspace_root();
    let profile = if a.has("release") { "release" } else { "debug" };
    if !a.has("no-build") {
        if !quiet {
            eprintln!("conformance: cargo build -p agda-cli --bin ragda ({profile})");
        }
        let mut c = Command::new("cargo");
        c.arg("build")
            .arg("--quiet")
            .args(["-p", "agda-cli", "--bin", "ragda"])
            .current_dir(&root);
        if a.has("release") {
            c.arg("--release");
        }
        let st = c
            .status()
            .map_err(|e| format!("cannot run cargo build: {e}"))?;
        if !st.success() {
            // The workspace is often mid-edit by another agent. A stale binary
            // still gives a usable (if out-of-date) measurement, so say so
            // loudly and carry on rather than losing the run.
            let path = root.join("target").join(profile).join("ragda");
            if path.exists() {
                eprintln!(
                    "conformance: WARNING cargo build failed; falling back to the existing\n\
                     conformance: {} , which may be stale.",
                    path.display()
                );
                return Ok(path);
            }
            return Err("cargo build failed for agda-cli and no previous binary exists".to_owned());
        }
    }
    let path = root.join("target").join(profile).join("ragda");
    if !path.exists() {
        return Err(format!(
            "{} does not exist; build it or pass --binary",
            path.display()
        ));
    }
    Ok(path)
}

// ---------------------------------------------------------------------------
// compare
// ---------------------------------------------------------------------------

fn compare_cmd(argv: &[String]) -> Result<ExitCode, String> {
    const VALUES: &[&str] = &["ours", "reference", "top", "out"];
    let a = Args::parse(argv, VALUES)?;
    a.reject_unknown(&["markdown"], VALUES)?;
    let ours_path = a.get("ours").ok_or("compare needs --ours FILE")?;
    let ref_path = a.get("reference").ok_or("compare needs --reference FILE")?;
    let read = |p: &str| -> Result<RunFile, String> {
        let text = std::fs::read_to_string(p).map_err(|e| format!("cannot read {p}: {e}"))?;
        serde_json::from_str(&text).map_err(|e| format!("cannot parse {p}: {e}"))
    };
    let ours = read(ours_path)?;
    let reference = read(ref_path)?;
    let top = a.num::<usize>("top")?.unwrap_or(15);
    let text = render_comparison(&ours, &reference, top, a.has("markdown"));
    match a.get("out") {
        Some(p) => {
            std::fs::write(p, &text).map_err(|e| format!("cannot write {p}: {e}"))?;
            println!("wrote {p}");
        }
        None => print!("{text}"),
    }
    Ok(ExitCode::SUCCESS)
}

// ---------------------------------------------------------------------------
// selftest
// ---------------------------------------------------------------------------

fn selftest_cmd(argv: &[String]) -> Result<ExitCode, String> {
    let a = Args::parse(argv, &["alloc-mb"])?;
    a.reject_unknown(&[], &["alloc-mb"])?;
    let alloc_mb: u64 = a.num("alloc-mb")?.unwrap_or(256);
    let mut ok = true;

    filters::self_check()?;
    println!(
        "filters: {} + {} patterns, all within the supported subset",
        filters::AGDA.len(),
        filters::MIKAN.len()
    );

    let self_exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let tw = TimeWrapper::detect(&self_exe);
    match &tw {
        Some(tw) => println!("rusage backend: {} ({:?})", tw.path.display(), tw.flavor),
        None => println!("rusage backend: none (peak RSS will come from the sampler, if any)"),
    }
    let backend = Sampler::detect_backend();
    println!("sampler backend: {backend:?}");
    if backend == SamplerBackend::Unavailable {
        println!(
            "  note: no live RSS sampling on this host, so --max-rss classifies but cannot kill"
        );
    }

    let scratch = std::env::temp_dir().join(format!("conformance-selftest-{}", std::process::id()));
    std::fs::create_dir_all(&scratch).map_err(|e| e.to_string())?;
    let sampler = Sampler::start(backend, Duration::from_millis(10));
    let ex = Executor {
        time_wrapper: tw.clone(),
        sampler: sampler.clone(),
        poll_interval: Duration::from_millis(5),
        report_dir: scratch.clone(),
    };

    // 1. Peak RSS of a process with a known footprint.
    let spec = RunSpec {
        program: self_exe.clone(),
        args: vec!["__burn".into(), alloc_mb.to_string()],
        cwd: std::env::current_dir().map_err(|e| e.to_string())?,
        env: vec![],
        stdin: None,
        timeout: Duration::from_secs(120),
        max_rss: Some(4 * 1024 * 1024 * 1024),
    };
    let r = ex.run(&spec, "selftest-burn");
    let want = alloc_mb * 1024 * 1024;
    match r.peak_rss_bytes {
        Some(got) => {
            let lo = want * 3 / 4;
            let hi = want * 3;
            let good = got >= lo && got <= hi;
            ok &= good;
            println!(
                "peak RSS for a {alloc_mb} MiB child: {} (source {}) -> {}",
                human_bytes(got),
                r.rss_source.as_str(),
                if good {
                    "OK"
                } else {
                    "WRONG — check the platform unit (bytes vs kilobytes)"
                }
            );
        }
        None => {
            ok = false;
            println!(
                "peak RSS for a {alloc_mb} MiB child: NOT MEASURED — this host reports nothing"
            );
        }
    }

    // 2. The timeout really kills.
    let spec = RunSpec {
        program: self_exe.clone(),
        args: vec!["__spin".into()],
        cwd: std::env::current_dir().map_err(|e| e.to_string())?,
        env: vec![],
        stdin: None,
        timeout: Duration::from_millis(300),
        max_rss: None,
    };
    let r = ex.run(&spec, "selftest-spin");
    let killed = r.killed == Some(Kill::Timeout);
    ok &= killed;
    println!(
        "timeout kill after 0.3s: {} (wall {:.0} ms)",
        if killed { "OK" } else { "FAILED" },
        r.wall_ms
    );

    // 3. stdout/stderr capture and exit codes survive the time wrapper.
    let spec = RunSpec {
        program: self_exe.clone(),
        args: vec!["__nop".into()],
        cwd: std::env::current_dir().map_err(|e| e.to_string())?,
        env: vec![],
        stdin: None,
        timeout: Duration::from_secs(10),
        max_rss: None,
    };
    let r = ex.run(&spec, "selftest-nop");
    let clean = r.exit_code == Some(0) && r.stderr.is_empty();
    ok &= clean;
    println!(
        "exit code and clean stderr through the wrapper: {}",
        if clean { "OK" } else { "FAILED" }
    );

    sampler.shutdown();
    let _ = std::fs::remove_dir_all(&scratch);
    println!("\nselftest: {}", if ok { "PASS" } else { "FAIL" });
    Ok(if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(v: &[&str]) -> Vec<String> {
        v.iter().map(|s| (*s).to_owned()).collect()
    }

    #[test]
    fn parses_flags_and_values() {
        let a = Args::parse(
            &args(&["--repo", "mikan", "--quiet", "--jobs=8"]),
            &["repo", "jobs"],
        )
        .unwrap();
        assert_eq!(a.get("repo"), Some("mikan"));
        assert_eq!(a.num::<usize>("jobs").unwrap(), Some(8));
        assert!(a.has("quiet"));
    }

    #[test]
    fn rejects_unknown_options() {
        let a = Args::parse(&args(&["--nonsense"]), &[]).unwrap();
        assert!(a.reject_unknown(&["quiet"], &[]).is_err());
    }

    #[test]
    fn repeated_values_accumulate() {
        let a = Args::parse(
            &args(&["--binary-arg", "-x", "--binary-arg", "-y"]),
            &["binary-arg"],
        )
        .unwrap();
        assert_eq!(a.all("binary-arg"), vec!["-x", "-y"]);
    }

    #[test]
    fn unsupported_detection_reads_markers_and_exit_code() {
        let mut r = RunResult::spawn_failure("x".into());
        r.spawn_error = None;
        r.exit_code = Some(UNSUPPORTED_EXIT_CODE);
        assert!(unsupported_reason(&r).is_some());
        r.exit_code = Some(42);
        assert!(unsupported_reason(&r).is_none());
        r.stderr = "ragda: parser not implemented yet".into();
        assert!(unsupported_reason(&r).is_some());
    }

    /// The whole point of a dedicated code: it must not be one Agda can return,
    /// or `unsupported` and `fail` collapse into each other. Mirrors
    /// `ragda_codes_are_disjoint_from_agdas` in `crates/agda-cli/src/exit_code.rs`.
    #[test]
    fn the_unsupported_code_is_not_one_of_agdas() {
        assert!(!AGDA_EXIT_CODES.contains(&UNSUPPORTED_EXIT_CODE));
        // Codes above 125 are claimed by POSIX shells (126, 127, 128+n).
        assert!((2..=125).contains(&UNSUPPORTED_EXIT_CODE));
    }

    /// `ragda`'s marker line and this harness's markers must overlap, so that a
    /// build which loses the exit code is still classified honestly.
    #[test]
    fn the_unimplemented_marker_line_is_recognised() {
        let mut r = RunResult::spawn_failure("x".into());
        r.spawn_error = None;
        r.exit_code = Some(1);
        r.stderr = "ragda: unimplemented: parse: the parser is not in this build".into();
        assert!(unsupported_reason(&r).is_some());
    }
}

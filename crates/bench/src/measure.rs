//! Running one subject on one workload and measuring what it cost.
//!
//! Implements the metric definitions in `docs/TYPECHECKER-DESIGN.md` §6.2:
//! peak RSS (not "total memory in use"), an RSS *curve* sampled at 10 Hz so the
//! shape is visible and not just the summit, wall/user/sys time, and — for
//! Haskell subjects — both numbers GHC's `+RTS -s` reports, so that the
//! representation win (`maximum residency`) and the win a user feels
//! (`total memory in use`, which includes copying-collector headroom) can be
//! reported separately.
//!
//! # Four memory numbers, on purpose
//!
//! They measure different things and disagree by design.  Mixing them up is
//! the easiest way to publish a wrong benchmark, so each one is a separate
//! field with a separate name and never silently substituted for another:
//!
//! | field | source | what it includes |
//! |---|---|---|
//! | `peak_rss_bytes` | GNU `time -f %M`, i.e. `ru_maxrss` | **the headline.** Resident anonymous + file-backed pages of the measured process tree, at its high-water mark. |
//! | `sampled_vmhwm_bytes` | `max` of `/proc/<pid>/VmHWM` over the tracked pids | the kernel's own per-process high-water mark; a cross-check on `%M`, and the only number available if GNU `time` is missing. |
//! | `sampled_rss_curve` | `/proc/<pid>/VmRSS`, summed over the tracked pids, 10 Hz | the curve. A sampled *lower* bound on the peak: a spike between two ticks is invisible. Never reported as the peak. |
//! | `cgroup_peak_bytes` | `memory.peak` of the run's cgroup | the whole cgroup, **page cache included**. Systematically larger than `%M` for a workload that reads 1200 files, which is why it is not the headline. It is what the cap actually enforces, so it is what explains a kill. |
//!
//! # The cap
//!
//! Every reference-Agda run on this machine goes inside a hard cgroup cap
//! (`systemd-run --user --scope -p MemoryMax=… -p MemorySwapMax=0`), because a
//! cold `agda --build-library` on Cubical declares `-M32G` against 32 GB of
//! RAM.  A run that exceeds the cap is killed inside its own cgroup and the
//! machine survives, and "killed at 10 GiB" is itself a publishable data point
//! — so [`Run::oom_killed`] is a first-class result, not an error.

use serde::{Deserialize, Serialize};
use std::io;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

/// §6.2: "Sample RSS at 10 Hz as well, so we get a curve and not just a peak."
pub const SAMPLE_HZ: u64 = 10;

/// The waiter's polling interval grows from [`WAIT_TICK_MIN`] to
/// [`WAIT_TICK_MAX`].
///
/// A fixed 50 ms tick quantises the observed wall clock of a *short* process to
/// 50 ms — fatal for the front-end sweep, where `ragda` lexes a file in single
/// digit milliseconds and a 1219-file sweep would report a minute of work that
/// was really four seconds. Starting at 1 ms and backing off keeps short runs
/// accurate and long runs cheap to wait on.
const WAIT_TICK_MIN: Duration = Duration::from_millis(1);
const WAIT_TICK_MAX: Duration = Duration::from_millis(50);

/* -------------------------------------------------------------------------- */
/* Spec                                                                       */
/* -------------------------------------------------------------------------- */

/// The cgroup memory cap for one run.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Cap {
    /// `MemoryMax`, in `systemd` syntax (`"10G"`).
    pub memory_max: String,
    /// `MemorySwapMax`.  `"0"` everywhere here: swapping a 10 GiB Agda run
    /// makes the wall clock meaningless and the machine unusable.
    pub memory_swap_max: String,
}

impl Cap {
    pub fn of(memory_max: &str) -> Cap {
        Cap {
            memory_max: memory_max.to_owned(),
            memory_swap_max: "0".to_owned(),
        }
    }
}

/// One process to run and measure.
#[derive(Clone, Debug)]
pub struct RunSpec {
    /// Program and arguments, already resolved.
    pub argv: Vec<String>,
    pub cwd: PathBuf,
    /// `None` runs outside any cgroup scope.  Only legitimate for subjects
    /// that cannot grow (the `ragda` front end, which exits in milliseconds);
    /// every reference-Agda run passes a cap.
    pub cap: Option<Cap>,
    pub timeout: Option<Duration>,
    /// Where the subject was told to write `+RTS -s` statistics, if it is a
    /// GHC program and was asked.  The file is read back after the run.
    pub rts_stats_file: Option<PathBuf>,
    /// Captured stdout/stderr go here rather than into the harness's own
    /// output; a cold Cubical build prints 1192 `Checking …` lines.
    pub log_file: Option<PathBuf>,
    /// When set, stdout goes here and only stderr goes to `log_file`. Needed
    /// for `ragda --dump-tokens`, where stdout is the token stream to be
    /// counted and stderr is the `unimplemented` marker to be classified.
    pub stdout_file: Option<PathBuf>,
}

/* -------------------------------------------------------------------------- */
/* Result                                                                     */
/* -------------------------------------------------------------------------- */

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Sample {
    pub t_ms: u64,
    /// Sum of `VmRSS` over the tracked processes.
    pub rss_bytes: u64,
    /// The cgroup's `memory.current`, when the run has a cgroup.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cgroup_bytes: Option<u64>,
}

/// GHC `+RTS -s`, the two numbers §6.2 asks for plus the context to read them.
#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct RtsStats {
    /// `bytes allocated in the heap` — total churn, not a footprint.
    pub allocated_bytes: u64,
    /// `maximum residency` — live heap after a major GC. Compare *this* with a
    /// future ragda arena size: it is the representation win.
    pub max_residency_bytes: u64,
    /// `total memory in use` — arena size including GC headroom and
    /// fragmentation. Compare *this* with ragda's peak RSS: it is the win a
    /// user feels.
    pub total_memory_in_use_bytes: u64,
    /// How many major GCs contributed to `max_residency_bytes`. Zero means the
    /// residency figure is meaningless (no major GC ever ran).
    pub residency_samples: u64,
    pub gc_seconds: f64,
    pub mut_seconds: f64,
    pub productivity_percent: f64,
}

impl RtsStats {
    /// `total memory in use / maximum residency`: the GC headroom factor the
    /// design doc predicts at ~2x. Reported, never assumed.
    /// `None` when there were too few major GCs for `maximum residency` to
    /// mean anything: GHC reports the residency of whatever happened to be
    /// live at the one or two collections it did, so a run that exits in
    /// 30 ms yields ratios like "68x" that describe the RTS start-up, not the
    /// workload. Three samples is the threshold; below it the number is
    /// withheld rather than printed with a caveat nobody reads.
    pub fn headroom_ratio(&self) -> Option<f64> {
        if self.max_residency_bytes == 0 || self.residency_samples < 3 {
            None
        } else {
            Some(self.total_memory_in_use_bytes as f64 / self.max_residency_bytes as f64)
        }
    }
}

/// Machine conditions around the run.  Recorded because this is a shared
/// development box: another agent's `agda` test suite running concurrently
/// inflates wall clock without touching peak RSS, and a measurement you cannot
/// tell apart from a quiet one is a measurement you cannot defend.
#[derive(Clone, Copy, Debug, Default, Serialize, Deserialize)]
pub struct MachineState {
    pub loadavg_1min: f64,
    pub mem_available_bytes_before: u64,
    pub mem_available_bytes_after: u64,
    pub other_agda_processes: u32,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Run {
    pub argv: Vec<String>,
    pub cwd: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cap: Option<Cap>,

    pub exit_code: Option<i32>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub signal: Option<i32>,
    pub timed_out: bool,
    /// The cgroup's `memory.events:oom_kill` counter. Non-zero means the cap
    /// killed it: report it as "killed at `cap.memory_max`", not as a crash.
    pub oom_killed: u64,

    /// Wall clock as the harness saw it: from `spawn` of the outermost wrapper
    /// to reaping it. Includes `systemd-run`'s scope setup (~50-100 ms) and
    /// GNU time's own fork, so for a process that lives 5 ms it is mostly
    /// overhead.
    pub wall_ms: u64,
    /// Wall clock as GNU time saw it (`%e`): the subject's own lifetime, with
    /// the wrapper excluded. The honest per-file number in a sweep of 1219
    /// millisecond-scale runs.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub child_wall_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub user_ms: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sys_ms: Option<u64>,

    /// The headline. `None` only if GNU `time` was unavailable.
    #[serde(skip_serializing_if = "Option::is_none")]
    pub peak_rss_bytes: Option<u64>,
    pub peak_rss_source: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub sampled_vmhwm_bytes: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub cgroup_peak_bytes: Option<u64>,
    /// 10 Hz curve. Long; see `--no-curves` if you want a readable diff.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub sampled_rss_curve: Vec<Sample>,

    #[serde(skip_serializing_if = "Option::is_none")]
    pub rts: Option<RtsStats>,
    pub machine: MachineState,
    /// First lines of the subject's own output, kept so a failed run explains
    /// itself in the JSON without a side trip to the log.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub output_head: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub output_tail: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub log_file: Option<String>,
}

impl Run {
    pub fn succeeded(&self) -> bool {
        self.exit_code == Some(0) && !self.timed_out && self.oom_killed == 0
    }

    /// The peak to report, and where it came from. Prefers `ru_maxrss`, falls
    /// back to `VmHWM`, and only then to the sampled curve — which is a lower
    /// bound, so it is labelled as such.
    pub fn peak_for_report(&self) -> Option<u64> {
        self.peak_rss_bytes.or(self.sampled_vmhwm_bytes).or_else(|| {
            self.sampled_rss_curve
                .iter()
                .map(|s| s.rss_bytes)
                .max()
                .filter(|b| *b > 0)
        })
    }
}

/* -------------------------------------------------------------------------- */
/* Harness                                                                    */
/* -------------------------------------------------------------------------- */

pub struct Harness {
    /// GNU `time`. **Not** `/usr/bin/time` on this machine: NixOS puts it at
    /// `/run/current-system/sw/bin/time`, and `crates/conformance`'s hard-coded
    /// `/usr/bin/time` silently degrades to the sampler here.
    pub time_bin: Option<PathBuf>,
    pub keep_curves: bool,
    pub sample_hz: u64,
}

impl Default for Harness {
    fn default() -> Harness {
        Harness {
            time_bin: detect_time_bin(),
            keep_curves: true,
            sample_hz: SAMPLE_HZ,
        }
    }
}

/// Candidate locations for GNU `time`, most specific first.
///
/// **This machine has no `/usr/bin/time`.** It is NixOS; GNU time lives at
/// `/run/current-system/sw/bin/time`. A harness that probes only
/// `/usr/bin/time` silently loses every RSS and CPU number it was built to
/// collect — that happened to `crates/conformance` and is the single most
/// expensive bug this file can have, so the search is broad, ordered, and
/// each candidate is *executed* before being accepted:
///
/// 1. `$RAGDA_BENCH_TIME`, for a host that puts it somewhere else again;
/// 2. the NixOS system profile;
/// 3. `/usr/bin/time`, `/usr/bin/gtime`, `/bin/time` (Debian, macOS+Homebrew);
/// 4. anything named `time`/`gtime` on `$PATH` — note that a *shell builtin*
///    `time` is invisible here, which is correct: the builtin cannot report
///    `ru_maxrss`.
pub fn detect_time_bin() -> Option<PathBuf> {
    let mut candidates: Vec<PathBuf> = Vec::new();
    if let Ok(p) = std::env::var("RAGDA_BENCH_TIME") {
        candidates.push(PathBuf::from(p));
    }
    for cand in [
        "/run/current-system/sw/bin/time",
        "/usr/bin/time",
        "/usr/bin/gtime",
        "/bin/time",
        "/opt/homebrew/bin/gtime",
    ] {
        candidates.push(PathBuf::from(cand));
    }
    if let Ok(path) = std::env::var("PATH") {
        for dir in path.split(':') {
            candidates.push(Path::new(dir).join("time"));
            candidates.push(Path::new(dir).join("gtime"));
        }
    }
    candidates
        .into_iter()
        .find(|p| p.exists() && gnu_time_works(p))
}

/// Probe by actually running it over a command that is certain to exist: this
/// very binary's `__nop` subcommand. `/bin/true` is **not** certain — on NixOS
/// `/bin` contains only `sh`, and probing with a missing command makes a
/// perfectly good GNU `time` look broken.
fn gnu_time_works(bin: &Path) -> bool {
    let me = match std::env::current_exe() {
        Ok(p) => p,
        Err(_) => return false,
    };
    Command::new(bin)
        .args(["-f", "%M", "-o", "/dev/null"])
        .arg(&me)
        .arg("__nop")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

/// The `-f` format. One `key value` pair per line, so parsing cannot depend on
/// GNU `time`'s human-readable layout.
const TIME_FORMAT: &str = "maxrss_kb %M\nwall_s %e\nuser_s %U\nsys_s %S\nexit %x";

impl Harness {
    pub fn run(&self, spec: &RunSpec) -> io::Result<Run> {
        let unit = format!("ragda-bench-{}-{}.scope", std::process::id(), rand_ish());
        let rusage_path = std::env::temp_dir().join(format!("{unit}.rusage"));
        let _ = std::fs::remove_file(&rusage_path);
        if let Some(p) = &spec.rts_stats_file {
            let _ = std::fs::remove_file(p);
        }

        // Innermost: the subject.  Then GNU time, so %M is the subject's own
        // ru_maxrss and not systemd-run's.  Then the scope, so the cap covers
        // everything including `time` itself.
        let mut argv: Vec<String> = Vec::new();
        if let Some(cap) = &spec.cap {
            for a in ["systemd-run", "--user", "--scope", "--quiet", "--collect"] {
                argv.push(a.to_owned());
            }
            argv.push(format!("--unit={unit}"));
            // `-p` takes `KEY=VALUE` as one argument.
            argv.push("-p".to_owned());
            argv.push(format!("MemoryMax={}", cap.memory_max));
            argv.push("-p".to_owned());
            argv.push(format!("MemorySwapMax={}", cap.memory_swap_max));
            argv.push("--".to_owned());
        }
        if let Some(time_bin) = &self.time_bin {
            argv.push(time_bin.display().to_string());
            argv.push("-f".to_owned());
            argv.push(TIME_FORMAT.to_owned());
            argv.push("-o".to_owned());
            argv.push(rusage_path.display().to_string());
        }
        argv.extend(spec.argv.iter().cloned());

        let log_path = spec.log_file.clone();
        let log = match &log_path {
            Some(p) => {
                if let Some(dir) = p.parent() {
                    let _ = std::fs::create_dir_all(dir);
                }
                Some(std::fs::File::create(p)?)
            }
            None => None,
        };

        let machine_before = (mem_available_bytes(), loadavg_1min(), count_agda_processes());

        let mut cmd = Command::new(&argv[0]);
        cmd.args(&argv[1..]).current_dir(&spec.cwd);
        match &spec.stdout_file {
            Some(p) => cmd.stdout(Stdio::from(std::fs::File::create(p)?)),
            None => match &log {
                Some(f) => cmd.stdout(Stdio::from(f.try_clone()?)),
                None => cmd.stdout(Stdio::null()),
            },
        };
        match &log {
            Some(f) => cmd.stderr(Stdio::from(f.try_clone()?)),
            None => cmd.stderr(Stdio::null()),
        };
        cmd.stdin(Stdio::null());

        let started = Instant::now();
        let mut child = cmd.spawn()?;
        let child_pid = child.id();

        // Sampler.
        let stop = Arc::new(AtomicBool::new(false));
        let samples: Arc<Mutex<Vec<Sample>>> = Arc::new(Mutex::new(Vec::new()));
        let hwm = Arc::new(Mutex::new(0u64));
        // The cgroup's own figures must be read *while the cgroup exists*:
        // `--collect` removes the scope directory as soon as the last process
        // exits, so a post-hoc read is a race that loses more often than it
        // wins. The sampler therefore carries them forward on every tick.
        let cgroup_peak_seen = Arc::new(Mutex::new(0u64));
        let oom_seen = Arc::new(Mutex::new(0u64));
        let cgroup_dir: Arc<Mutex<Option<PathBuf>>> = Arc::new(Mutex::new(None));
        let sampler = {
            let stop = Arc::clone(&stop);
            let samples = Arc::clone(&samples);
            let hwm = Arc::clone(&hwm);
            let cgroup_peak_seen = Arc::clone(&cgroup_peak_seen);
            let oom_seen = Arc::clone(&oom_seen);
            let cgroup_dir = Arc::clone(&cgroup_dir);
            let unit = unit.clone();
            let scoped = spec.cap.is_some();
            let period = Duration::from_millis(1000 / self.sample_hz.max(1));
            std::thread::spawn(move || {
                let mut dir: Option<PathBuf> = None;
                while !stop.load(Ordering::Relaxed) {
                    if scoped && dir.is_none() {
                        dir = find_cgroup_dir(&unit);
                        if dir.is_some() {
                            *cgroup_dir.lock().unwrap() = dir.clone();
                        } else if std::env::var_os("RAGDA_BENCH_DEBUG").is_some() {
                            eprintln!("ragda-bench: cgroup for {unit} not found yet");
                        }
                    }
                    let pids = match &dir {
                        Some(d) => read_cgroup_procs(d),
                        None => descendants(child_pid),
                    };
                    let mut rss = 0u64;
                    let mut local_hwm = 0u64;
                    for pid in pids {
                        if let Some((vmrss, vmhwm)) = read_proc_rss(pid) {
                            rss += vmrss;
                            local_hwm = local_hwm.max(vmhwm);
                        }
                    }
                    {
                        let mut h = hwm.lock().unwrap();
                        *h = (*h).max(local_hwm);
                    }
                    if let Some(d) = dir.as_deref() {
                        if let Some(p) = read_u64(&d.join("memory.peak"))
                            .or_else(|| read_u64(&d.join("memory.current")))
                        {
                            let mut c = cgroup_peak_seen.lock().unwrap();
                            *c = (*c).max(p);
                        }
                        if let Some(k) = read_kv(&d.join("memory.events"), "oom_kill") {
                            let mut o = oom_seen.lock().unwrap();
                            *o = (*o).max(k);
                        }
                    }
                    if rss > 0 {
                        samples.lock().unwrap().push(Sample {
                            t_ms: started.elapsed().as_millis() as u64,
                            rss_bytes: rss,
                            cgroup_bytes: dir.as_deref().and_then(|d| read_u64(&d.join("memory.current"))),
                        });
                    }
                    std::thread::sleep(period);
                }
            })
        };

        // Wait, with a timeout.
        let mut timed_out = false;
        let mut tick = WAIT_TICK_MIN;
        let status = loop {
            match child.try_wait()? {
                Some(s) => break s,
                None => {
                    if let Some(limit) = spec.timeout {
                        if started.elapsed() > limit {
                            timed_out = true;
                            if spec.cap.is_some() {
                                let _ = Command::new("systemctl")
                                    .args(["--user", "kill", "--signal=KILL", &unit])
                                    .stdout(Stdio::null())
                                    .stderr(Stdio::null())
                                    .status();
                            }
                            let _ = child.kill();
                            break child.wait()?;
                        }
                    }
                    std::thread::sleep(tick);
                    tick = (tick * 2).min(WAIT_TICK_MAX);
                }
            }
        };
        let wall_ms = started.elapsed().as_millis() as u64;

        // Take the largest figure the sampler carried forward, plus one last
        // read in case the scope has outlived the child.
        let dir = cgroup_dir.lock().unwrap().clone();
        let last_peak = dir
            .as_deref()
            .and_then(|d| read_u64(&d.join("memory.peak")))
            .unwrap_or(0);
        let last_oom = dir
            .as_deref()
            .and_then(|d| read_kv(&d.join("memory.events"), "oom_kill"))
            .unwrap_or(0);
        let cgroup_peak = match (*cgroup_peak_seen.lock().unwrap()).max(last_peak) {
            0 => None,
            n => Some(n),
        };
        let oom_killed = (*oom_seen.lock().unwrap()).max(last_oom);

        stop.store(true, Ordering::Relaxed);
        let _ = sampler.join();

        let rusage = std::fs::read_to_string(&rusage_path)
            .ok()
            .and_then(|t| parse_gnu_time(&t));
        let _ = std::fs::remove_file(&rusage_path);
        let rts = spec
            .rts_stats_file
            .as_deref()
            .and_then(|p| std::fs::read_to_string(p).ok())
            .and_then(|t| parse_rts_stats(&t));

        let sampled = Arc::try_unwrap(samples)
            .map(|m| m.into_inner().unwrap())
            .unwrap_or_default();
        let sampled_hwm = *hwm.lock().unwrap();
        let (head, tail) = log_path.as_deref().map(log_excerpt).unwrap_or_default();

        let peak_rss_source = if rusage.is_some() {
            "gnu_time_ru_maxrss"
        } else if sampled_hwm > 0 {
            "proc_vmhwm"
        } else {
            "sampler_lower_bound"
        };

        Ok(Run {
            argv: spec.argv.clone(),
            cwd: spec.cwd.display().to_string(),
            cap: spec.cap.clone(),
            exit_code: status.code(),
            signal: exit_signal(&status),
            timed_out,
            oom_killed,
            wall_ms,
            child_wall_ms: rusage.map(|r| (r.wall_s * 1000.0) as u64),
            user_ms: rusage.map(|r| (r.user_s * 1000.0) as u64),
            sys_ms: rusage.map(|r| (r.sys_s * 1000.0) as u64),
            peak_rss_bytes: rusage.map(|r| r.maxrss_kb * 1024),
            peak_rss_source: peak_rss_source.to_owned(),
            sampled_vmhwm_bytes: (sampled_hwm > 0).then_some(sampled_hwm),
            cgroup_peak_bytes: cgroup_peak,
            sampled_rss_curve: if self.keep_curves { sampled } else { Vec::new() },
            rts,
            machine: MachineState {
                loadavg_1min: machine_before.1,
                mem_available_bytes_before: machine_before.0,
                mem_available_bytes_after: mem_available_bytes(),
                other_agda_processes: machine_before.2,
            },
            output_head: head,
            output_tail: tail,
            log_file: log_path.map(|p| p.display().to_string()),
        })
    }
}

/// `std::os::unix::process::ExitStatusExt::signal` without pulling in a
/// platform import at the top of the file.
fn exit_signal(status: &std::process::ExitStatus) -> Option<i32> {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        status.signal()
    }
    #[cfg(not(unix))]
    {
        let _ = status;
        None
    }
}

/// A unit-name nonce. `SystemTime` rather than a dependency on `rand`; the
/// only requirement is that two runs in the same process do not collide.
fn rand_ish() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.subsec_nanos() as u64 ^ d.as_secs())
        .unwrap_or(0)
}

/* -------------------------------------------------------------------------- */
/* /proc and cgroup readers                                                   */
/* -------------------------------------------------------------------------- */

/// `(VmRSS, VmHWM)` in bytes.
fn read_proc_rss(pid: u32) -> Option<(u64, u64)> {
    let text = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
    let mut rss = 0;
    let mut hwm = 0;
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix("VmRSS:") {
            rss = kb_field(rest)?;
        } else if let Some(rest) = line.strip_prefix("VmHWM:") {
            hwm = kb_field(rest)?;
        }
    }
    Some((rss, hwm))
}

fn kb_field(rest: &str) -> Option<u64> {
    rest.split_whitespace()
        .next()?
        .parse::<u64>()
        .ok()
        .map(|kb| kb * 1024)
}

/// Every process in the run's cgroup. With a scope this is exact — no ppid
/// walking, no race with a process that reparents to init.
fn read_cgroup_procs(dir: &Path) -> Vec<u32> {
    std::fs::read_to_string(dir.join("cgroup.procs"))
        .map(|t| t.lines().filter_map(|l| l.trim().parse().ok()).collect())
        .unwrap_or_default()
}

/// Locate the scope's cgroup directory. The predictable path is tried first
/// and a bounded search is the fallback, because the delegation layout
/// (`user@UID.service/app.slice/`) is a systemd implementation detail.
fn find_cgroup_dir(unit: &str) -> Option<PathBuf> {
    let uid = std::fs::read_to_string("/proc/self/loginuid")
        .ok()
        .and_then(|t| t.trim().parse::<u32>().ok())
        .unwrap_or(1000);
    let direct = PathBuf::from(format!(
        "/sys/fs/cgroup/user.slice/user-{uid}.slice/user@{uid}.service/app.slice/{unit}"
    ));
    if direct.is_dir() {
        return Some(direct);
    }
    search_dir(Path::new("/sys/fs/cgroup/user.slice"), unit, 6)
}

fn search_dir(root: &Path, name: &str, depth: u32) -> Option<PathBuf> {
    if depth == 0 {
        return None;
    }
    let entries = std::fs::read_dir(root).ok()?;
    let mut subdirs = Vec::new();
    for e in entries.flatten() {
        let p = e.path();
        if !p.is_dir() {
            continue;
        }
        if p.file_name().map(|n| n == name).unwrap_or(false) {
            return Some(p);
        }
        subdirs.push(p);
    }
    subdirs.into_iter().find_map(|p| search_dir(&p, name, depth - 1))
}

/// Transitive children of `root`, for unscoped runs. Reads `/proc/<pid>/stat`
/// field 4 (ppid); the comm field is parenthesised and may contain spaces, so
/// the split starts after the last `)`.
fn descendants(root: u32) -> Vec<u32> {
    let mut edges: Vec<(u32, u32)> = Vec::new();
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return vec![root];
    };
    for e in entries.flatten() {
        let Some(pid) = e
            .file_name()
            .to_str()
            .and_then(|s| s.parse::<u32>().ok())
        else {
            continue;
        };
        if let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) {
            if let Some(after) = stat.rsplit_once(')') {
                if let Some(ppid) = after.1.split_whitespace().nth(1).and_then(|s| s.parse().ok()) {
                    edges.push((ppid, pid));
                }
            }
        }
    }
    let mut out = vec![root];
    let mut i = 0;
    while i < out.len() {
        let p = out[i];
        for (parent, child) in &edges {
            if *parent == p && !out.contains(child) {
                out.push(*child);
            }
        }
        i += 1;
    }
    out
}

fn read_u64(path: &Path) -> Option<u64> {
    std::fs::read_to_string(path)
        .ok()?
        .trim()
        .parse::<u64>()
        .ok()
}

fn read_kv(path: &Path, key: &str) -> Option<u64> {
    let text = std::fs::read_to_string(path).ok()?;
    for line in text.lines() {
        let mut it = line.split_whitespace();
        if it.next() == Some(key) {
            return it.next()?.parse().ok();
        }
    }
    None
}

pub fn mem_available_bytes() -> u64 {
    std::fs::read_to_string("/proc/meminfo")
        .ok()
        .and_then(|t| {
            t.lines()
                .find_map(|l| l.strip_prefix("MemAvailable:").and_then(kb_field))
        })
        .unwrap_or(0)
}

pub fn loadavg_1min() -> f64 {
    std::fs::read_to_string("/proc/loadavg")
        .ok()
        .and_then(|t| t.split_whitespace().next()?.parse().ok())
        .unwrap_or(0.0)
}

/// How many `agda`/`mikan` processes are running that are not ours. This box is
/// shared with other agents; a wall clock measured against three concurrent
/// `agda` test suites deserves an asterisk, and this is the asterisk.
pub fn count_agda_processes() -> u32 {
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return 0;
    };
    let mut n = 0;
    for e in entries.flatten() {
        let Some(pid) = e.file_name().to_str().and_then(|s| s.parse::<u32>().ok()) else {
            continue;
        };
        if let Ok(comm) = std::fs::read_to_string(format!("/proc/{pid}/comm")) {
            let comm = comm.trim();
            if comm == "agda" || comm == "mikan" {
                n += 1;
            }
        }
    }
    n
}

/* -------------------------------------------------------------------------- */
/* Parsers                                                                    */
/* -------------------------------------------------------------------------- */

#[derive(Clone, Copy, Debug, PartialEq)]
pub struct GnuTime {
    /// `%M`: `ru_maxrss` in **kilobytes** for GNU time (bytes for BSD time,
    /// which this harness does not use — see `crates/conformance/src/measure.rs`
    /// for the cross-platform version of this trap).
    pub maxrss_kb: u64,
    pub wall_s: f64,
    pub user_s: f64,
    pub sys_s: f64,
    pub exit: i32,
}

pub fn parse_gnu_time(text: &str) -> Option<GnuTime> {
    let mut out = GnuTime {
        maxrss_kb: 0,
        wall_s: 0.0,
        user_s: 0.0,
        sys_s: 0.0,
        exit: 0,
    };
    let mut saw_maxrss = false;
    for line in text.lines() {
        let mut it = line.split_whitespace();
        let (Some(key), Some(val)) = (it.next(), it.next()) else {
            continue;
        };
        match key {
            "maxrss_kb" => {
                out.maxrss_kb = val.parse().ok()?;
                saw_maxrss = true;
            }
            "wall_s" => out.wall_s = val.parse().unwrap_or(0.0),
            "user_s" => out.user_s = val.parse().unwrap_or(0.0),
            "sys_s" => out.sys_s = val.parse().unwrap_or(0.0),
            "exit" => out.exit = val.parse().unwrap_or(0),
            _ => {}
        }
    }
    saw_maxrss.then_some(out)
}

/// Scrape `+RTS -s`. Upstream's own harness (`benchmark/Benchmark.hs`) reads
/// only `total memory in use`; §6.2 wants `maximum residency` as well, so both
/// are taken here.
///
/// The lines look like:
/// ```text
///   1,234,567,890 bytes allocated in the heap
///     123,456,789 bytes maximum residency (42 sample(s))
///            1234 MiB total memory in use (0 MB lost due to fragmentation)
///   MUT     time    1.234s  (  1.234s elapsed)
///   GC      time    0.567s  (  0.567s elapsed)
///   Productivity  68.5% of total user, 68.4% of total elapsed
/// ```
pub fn parse_rts_stats(text: &str) -> Option<RtsStats> {
    let mut s = RtsStats::default();
    let mut any = false;
    for line in text.lines() {
        let t = line.trim();
        if let Some(rest) = t.strip_suffix("bytes allocated in the heap") {
            s.allocated_bytes = commas(rest)?;
            any = true;
        } else if let Some(idx) = t.find("bytes maximum residency") {
            s.max_residency_bytes = commas(&t[..idx])?;
            // "… (42 sample(s))": take the *first* parenthesis after the
            // phrase, not the last — "sample(s)" has one too.
            s.residency_samples = t[idx..]
                .split_once('(')
                .and_then(|(_, r)| r.split_whitespace().next())
                .and_then(|n| n.replace(',', "").parse().ok())
                .unwrap_or(0);
            any = true;
        } else if let Some(idx) = t.find("total memory in use") {
            // "1234 MiB total memory in use" — GHC 9.x prints MiB here; older
            // GHCs print MB. Both are 2^20 in practice (GHC's `MB` is mebibytes).
            let head = &t[..idx];
            let mut it = head.split_whitespace();
            let n: f64 = it.next()?.replace(',', "").parse().ok()?;
            let unit = it.next().unwrap_or("MiB");
            let mult = match unit {
                "GiB" | "GB" => 1024.0 * 1024.0 * 1024.0,
                "KiB" | "KB" => 1024.0,
                "bytes" => 1.0,
                _ => 1024.0 * 1024.0,
            };
            s.total_memory_in_use_bytes = (n * mult) as u64;
            any = true;
        } else if let Some(rest) = t.strip_prefix("GC      time") {
            s.gc_seconds = first_seconds(rest).unwrap_or(0.0);
        } else if let Some(rest) = t.strip_prefix("MUT     time") {
            s.mut_seconds = first_seconds(rest).unwrap_or(0.0);
        } else if let Some(rest) = t.strip_prefix("Productivity") {
            s.productivity_percent = rest
                .split_whitespace()
                .next()
                .and_then(|w| w.trim_end_matches('%').parse().ok())
                .unwrap_or(0.0);
        }
    }
    any.then_some(s)
}

fn commas(s: &str) -> Option<u64> {
    s.trim().replace(',', "").parse().ok()
}

fn first_seconds(rest: &str) -> Option<f64> {
    rest.split_whitespace()
        .next()?
        .trim_end_matches('s')
        .parse()
        .ok()
}

fn log_excerpt(path: &Path) -> (Vec<String>, Vec<String>) {
    let Ok(text) = std::fs::read_to_string(path) else {
        return (Vec::new(), Vec::new());
    };
    let lines: Vec<&str> = text.lines().collect();
    let head = lines.iter().take(5).map(|s| s.to_string()).collect();
    let tail = lines
        .iter()
        .rev()
        .take(12)
        .rev()
        .map(|s| s.to_string())
        .collect::<Vec<_>>();
    (head, if lines.len() > 5 { tail } else { Vec::new() })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gnu_time_report_round_trips() {
        let t = "maxrss_kb 430836\nwall_s 23.21\nuser_s 22.00\nsys_s 1.10\nexit 42\n";
        let p = parse_gnu_time(t).unwrap();
        assert_eq!(p.maxrss_kb, 430836);
        assert_eq!(p.exit, 42);
        // The kilobyte-to-byte conversion happens exactly once, here.
        assert_eq!(p.maxrss_kb * 1024, 441_176_064);
    }

    #[test]
    fn rts_stats_yields_both_numbers_and_the_ratio() {
        let s = "\
  25,438,773,760 bytes allocated in the heap
   1,234,567,890 bytes maximum residency (42 sample(s))
            3072 MiB total memory in use (0 MB lost due to fragmentation)
  MUT     time   12.345s  ( 12.400s elapsed)
  GC      time    5.678s  (  5.700s elapsed)
  Productivity  68.5% of total user, 68.4% of total elapsed
";
        let p = parse_rts_stats(s).unwrap();
        assert_eq!(p.max_residency_bytes, 1_234_567_890);
        assert_eq!(p.total_memory_in_use_bytes, 3072 * 1024 * 1024);
        assert_eq!(p.residency_samples, 42);
        assert!((p.gc_seconds - 5.678).abs() < 1e-9);
        assert!((p.productivity_percent - 68.5).abs() < 1e-9);
        let r = p.headroom_ratio().unwrap();
        assert!(r > 2.5 && r < 2.7, "headroom ratio {r}");
    }

    #[test]
    fn residency_without_a_major_gc_has_no_ratio() {
        let s = "        1,024 bytes allocated in the heap\n    0 bytes maximum residency (0 sample(s))\n    3 MiB total memory in use (0 MB lost due to fragmentation)\n";
        let p = parse_rts_stats(s).unwrap();
        assert_eq!(p.residency_samples, 0);
        assert!(p.headroom_ratio().is_none());
    }

    #[test]
    fn this_process_is_visible_in_proc() {
        let (rss, hwm) = read_proc_rss(std::process::id()).expect("own /proc/status");
        assert!(rss > 0 && hwm >= rss);
        assert!(mem_available_bytes() > 0);
    }
}

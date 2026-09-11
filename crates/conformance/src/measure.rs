//! Peak-RSS and CPU-time measurement for child processes.
//!
//! Memory footprint is a first-class goal of this port (see PORTING.md), so the
//! harness measures it for every single case rather than treating it as an
//! optional extra.
//!
//! Two independent mechanisms, because neither is available everywhere:
//!
//! * **Wrapper** (default, authoritative). The case is launched under
//!   `/usr/bin/time`, whose `-o <file>` report carries `getrusage(RUSAGE_CHILDREN)`
//!   `ru_maxrss` for exactly that child. The unit differs by platform — **bytes**
//!   on macOS/BSD, **kilobytes** for GNU `time`'s `%M` — which is the single
//!   easiest thing to get wrong here, so `TimeFlavor::to_bytes` is the only place
//!   that conversion happens and `conformance selftest` checks it against a
//!   process with a known footprint.
//! * **Sampler** (fallback, and the only way to *enforce* a limit). A background
//!   thread polls the resident size of each tracked process group. On Linux this
//!   reads `/proc/<pid>/status`; on macOS it shells out to `ps`. Note that
//!   macOS 15+ refuses `ps -o rss` without an entitlement, so on current macOS
//!   the sampler is unavailable and `--max-rss` degrades to post-hoc
//!   classification (the case is marked `oom` after it finishes, but is not
//!   killed). The harness says so out loud in its summary rather than pretending.
//!
//! We do not call `getrusage`/`proc_pid_rusage` directly: PORTING.md rule 1
//! forbids `unsafe`, and there is no maintained wrapper crate in the workspace.

#![allow(clippy::needless_return)]

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::Duration;

/// Where a reported peak-RSS number came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RssSource {
    /// `/usr/bin/time`, i.e. `ru_maxrss` for the case's process tree.
    TimeWrapper,
    /// Our own polling of `/proc` or `ps`: a lower bound, since a spike between
    /// two ticks is invisible.
    Sampler,
    /// No measurement available on this host.
    None,
}

impl RssSource {
    pub fn as_str(self) -> &'static str {
        match self {
            RssSource::TimeWrapper => "time_wrapper",
            RssSource::Sampler => "sampler",
            RssSource::None => "unavailable",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TimeFlavor {
    /// BSD `time -l` (macOS): `ru_maxrss` printed in **bytes**.
    Bsd,
    /// GNU `time -f`: `%M` is `ru_maxrss` in **kilobytes**.
    Gnu,
}

impl TimeFlavor {
    /// The one place where the platform unit difference is resolved.
    pub fn to_bytes(self, raw: u64) -> u64 {
        match self {
            TimeFlavor::Bsd => raw,
            TimeFlavor::Gnu => raw * 1024,
        }
    }
}

/// Parsed `/usr/bin/time` report.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Rusage {
    pub peak_rss_bytes: u64,
    pub user_ms: f64,
    pub sys_ms: f64,
}

#[derive(Clone, Debug)]
pub struct TimeWrapper {
    pub path: PathBuf,
    pub flavor: TimeFlavor,
}

impl TimeWrapper {
    /// Probe for a usable `time(1)`. `probe_child` is a command that exits
    /// 0 quickly (we use this very binary's `__nop` subcommand, so the probe does
    /// not depend on `true` being installed anywhere in particular).
    ///
    /// Candidates, in order: `$CONFORMANCE_TIME`, `/usr/bin/time`,
    /// `/usr/bin/gtime`, then any `time` or `gtime` on `$PATH`. The `$PATH`
    /// search matters on distributions that do not populate `/usr/bin` —
    /// NixOS puts GNU time at `/run/current-system/sw/bin/time` — where a
    /// hard-coded `/usr/bin/time` silently costs every peak-RSS and CPU-time
    /// number in the run.
    pub fn detect(probe_child: &Path) -> Option<TimeWrapper> {
        Self::candidates()
            .into_iter()
            .find_map(|p| Self::detect_at(p, probe_child))
    }

    fn candidates() -> Vec<PathBuf> {
        let mut out: Vec<PathBuf> = Vec::new();
        let mut push = |p: PathBuf| {
            if p.is_file() && !out.contains(&p) {
                out.push(p);
            }
        };
        if let Some(p) = std::env::var_os("CONFORMANCE_TIME") {
            push(PathBuf::from(p));
        }
        push(PathBuf::from("/usr/bin/time"));
        push(PathBuf::from("/usr/bin/gtime"));
        if let Some(path) = std::env::var_os("PATH") {
            for dir in std::env::split_paths(&path) {
                for name in ["time", "gtime"] {
                    push(dir.join(name));
                }
            }
        }
        out
    }

    fn detect_at(time_path: PathBuf, probe_child: &Path) -> Option<TimeWrapper> {
        let tmp =
            std::env::temp_dir().join(format!("conformance-timeprobe-{}", std::process::id()));

        // BSD first: `-l` is rejected by GNU time, so there is no ambiguity.
        let ok = Command::new(&time_path)
            .args(["-l", "-o"])
            .arg(&tmp)
            .arg(probe_child)
            .arg("__nop")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if ok {
            if let Ok(text) = std::fs::read_to_string(&tmp) {
                if parse_bsd(&text).is_some() {
                    let _ = std::fs::remove_file(&tmp);
                    return Some(TimeWrapper {
                        path: time_path,
                        flavor: TimeFlavor::Bsd,
                    });
                }
            }
        }

        let ok = Command::new(&time_path)
            .args(["-f", GNU_FORMAT, "-o"])
            .arg(&tmp)
            .arg(probe_child)
            .arg("__nop")
            .stdout(std::process::Stdio::null())
            .stderr(std::process::Stdio::null())
            .status()
            .map(|s| s.success())
            .unwrap_or(false);
        if ok {
            if let Ok(text) = std::fs::read_to_string(&tmp) {
                if parse_gnu(&text).is_some() {
                    let _ = std::fs::remove_file(&tmp);
                    return Some(TimeWrapper {
                        path: time_path,
                        flavor: TimeFlavor::Gnu,
                    });
                }
            }
        }
        let _ = std::fs::remove_file(&tmp);
        None
    }

    /// Arguments that turn `program args…` into `time … program args…`.
    pub fn wrap(&self, report: &Path) -> Vec<String> {
        match self.flavor {
            TimeFlavor::Bsd => vec![
                "-l".to_owned(),
                "-o".to_owned(),
                report.display().to_string(),
            ],
            TimeFlavor::Gnu => vec![
                "-f".to_owned(),
                GNU_FORMAT.to_owned(),
                "-o".to_owned(),
                report.display().to_string(),
            ],
        }
    }

    pub fn parse(&self, text: &str) -> Option<Rusage> {
        let raw = match self.flavor {
            TimeFlavor::Bsd => parse_bsd(text),
            TimeFlavor::Gnu => parse_gnu(text),
        }?;
        Some(Rusage {
            peak_rss_bytes: self.flavor.to_bytes(raw.0),
            user_ms: raw.1,
            sys_ms: raw.2,
        })
    }

    /// `/usr/bin/time` writes diagnostics to the *child's* stderr (they share a
    /// file descriptor), so they have to be filtered out of captured output
    /// before golden comparison. Returns `true` for a line that `time` itself
    /// emitted.
    pub fn is_diagnostic_line(line: &str) -> bool {
        line.starts_with("time: ")
            || line.starts_with("Command terminated by signal ")
            || line.starts_with("Command exited with non-zero status ")
    }
}

/// `%M` peak RSS in KB, `%e` wall seconds, `%U` user seconds, `%S` system seconds.
const GNU_FORMAT: &str = "conformance-rusage %M %e %U %S";

/// BSD `time -l`: a first line `<real> real <user> user <sys> sys`, then one
/// `<value>  maximum resident set size` line, value in bytes.
fn parse_bsd(text: &str) -> Option<(u64, f64, f64)> {
    let mut maxrss = None;
    let mut user = 0.0;
    let mut sys = 0.0;
    for line in text.lines() {
        if line.contains("maximum resident set size") {
            maxrss = line.split_whitespace().next().and_then(|t| t.parse().ok());
        } else if line.contains(" real ") || line.trim_end().ends_with(" sys") {
            let toks: Vec<&str> = line.split_whitespace().collect();
            for w in toks.windows(2) {
                match w[1] {
                    "user" => user = w[0].parse().unwrap_or(0.0),
                    "sys" => sys = w[0].parse().unwrap_or(0.0),
                    _ => {}
                }
            }
        }
    }
    maxrss.map(|m| (m, user * 1000.0, sys * 1000.0))
}

/// GNU `time -f`: our own single-line format.
fn parse_gnu(text: &str) -> Option<(u64, f64, f64)> {
    for line in text.lines() {
        let Some(rest) = line.strip_prefix("conformance-rusage ") else {
            continue;
        };
        let toks: Vec<&str> = rest.split_whitespace().collect();
        if toks.len() != 4 {
            continue;
        }
        let m: u64 = toks[0].parse().ok()?;
        let u: f64 = toks[2].parse().ok()?;
        let s: f64 = toks[3].parse().ok()?;
        return Some((m, u * 1000.0, s * 1000.0));
    }
    None
}

// ---------------------------------------------------------------------------
// live sampler
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SamplerBackend {
    /// Read `/proc/<pid>/status` (`VmHWM` is an exact high-water mark).
    Proc,
    /// `ps -A -o pgid=,rss=` (kilobytes).
    Ps,
    /// Nothing usable on this host — notably macOS 15+, where `ps -o rss`
    /// requires an entitlement.
    Unavailable,
}

struct SamplerState {
    backend: SamplerBackend,
    /// process-group id -> peak bytes seen.
    tracked: Mutex<HashMap<i32, u64>>,
    stop: AtomicBool,
}

#[derive(Clone)]
pub struct Sampler {
    state: Arc<SamplerState>,
}

impl Sampler {
    pub fn detect_backend() -> SamplerBackend {
        if Path::new("/proc/self/status").exists() {
            return SamplerBackend::Proc;
        }
        let out = Command::new("ps").args(["-A", "-o", "pgid=,rss="]).output();
        if let Ok(out) = out {
            if out.status.success() {
                let text = String::from_utf8_lossy(&out.stdout);
                let usable = text
                    .lines()
                    .any(|l| l.split_whitespace().count() == 2 && parse_ps_line(l).is_some());
                if usable {
                    return SamplerBackend::Ps;
                }
            }
        }
        SamplerBackend::Unavailable
    }

    /// Start the polling thread. Returns a handle that is cheap to clone; the
    /// thread exits when [`Sampler::shutdown`] is called.
    pub fn start(backend: SamplerBackend, interval: Duration) -> Sampler {
        let state = Arc::new(SamplerState {
            backend,
            tracked: Mutex::new(HashMap::new()),
            stop: AtomicBool::new(false),
        });
        if backend != SamplerBackend::Unavailable {
            let st = Arc::clone(&state);
            std::thread::Builder::new()
                .name("rss-sampler".to_owned())
                .spawn(move || {
                    while !st.stop.load(Ordering::Relaxed) {
                        sample_once(&st);
                        std::thread::sleep(interval);
                    }
                })
                .expect("spawn sampler thread");
        }
        Sampler { state }
    }

    pub fn available(&self) -> bool {
        self.state.backend != SamplerBackend::Unavailable
    }

    pub fn track(&self, pgid: i32) {
        if self.available() {
            self.state.tracked.lock().unwrap().insert(pgid, 0);
        }
    }

    pub fn peak_bytes(&self, pgid: i32) -> Option<u64> {
        if !self.available() {
            return None;
        }
        self.state.tracked.lock().unwrap().get(&pgid).copied()
    }

    pub fn untrack(&self, pgid: i32) -> Option<u64> {
        if !self.available() {
            return None;
        }
        self.state.tracked.lock().unwrap().remove(&pgid)
    }

    pub fn shutdown(&self) {
        self.state.stop.store(true, Ordering::Relaxed);
    }
}

fn sample_once(state: &SamplerState) {
    let ids: Vec<i32> = {
        let g = state.tracked.lock().unwrap();
        if g.is_empty() {
            return;
        }
        g.keys().copied().collect()
    };
    let observed: HashMap<i32, u64> = match state.backend {
        SamplerBackend::Proc => sample_proc(&ids),
        SamplerBackend::Ps => sample_ps(&ids),
        SamplerBackend::Unavailable => return,
    };
    let mut g = state.tracked.lock().unwrap();
    for (pgid, bytes) in observed {
        if let Some(slot) = g.get_mut(&pgid) {
            if bytes > *slot {
                *slot = bytes;
            }
        }
    }
}

/// Sum `VmHWM` (peak RSS, exact) over every process in each tracked group.
fn sample_proc(ids: &[i32]) -> HashMap<i32, u64> {
    let mut out: HashMap<i32, u64> = HashMap::new();
    let Ok(entries) = std::fs::read_dir("/proc") else {
        return out;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else { continue };
        if !name.bytes().all(|b| b.is_ascii_digit()) {
            continue;
        }
        let Ok(stat) = std::fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        // Field 5 is pgrp; comm (field 2) may contain spaces, so start after ')'.
        let Some(close) = stat.rfind(')') else {
            continue;
        };
        let fields: Vec<&str> = stat[close + 1..].split_whitespace().collect();
        let Some(pgrp) = fields.get(2).and_then(|s| s.parse::<i32>().ok()) else {
            continue;
        };
        if !ids.contains(&pgrp) {
            continue;
        }
        let Ok(status) = std::fs::read_to_string(entry.path().join("status")) else {
            continue;
        };
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmHWM:") {
                if let Some(kb) = rest
                    .split_whitespace()
                    .next()
                    .and_then(|t| t.parse::<u64>().ok())
                {
                    *out.entry(pgrp).or_insert(0) += kb * 1024;
                }
                break;
            }
        }
    }
    out
}

fn sample_ps(ids: &[i32]) -> HashMap<i32, u64> {
    let mut out: HashMap<i32, u64> = HashMap::new();
    let Ok(res) = Command::new("ps").args(["-A", "-o", "pgid=,rss="]).output() else {
        return out;
    };
    for line in String::from_utf8_lossy(&res.stdout).lines() {
        if let Some((pgid, kb)) = parse_ps_line(line) {
            if ids.contains(&pgid) {
                *out.entry(pgid).or_insert(0) += kb * 1024;
            }
        }
    }
    out
}

fn parse_ps_line(line: &str) -> Option<(i32, u64)> {
    let mut it = line.split_whitespace();
    let pgid = it.next()?.parse().ok()?;
    let rss = it.next()?.parse().ok()?;
    if it.next().is_some() {
        return None;
    }
    Some((pgid, rss))
}

/// Kill a whole process group. We shell out to `kill` because `libc::killpg`
/// would need `unsafe` (PORTING.md rule 1) and `Child::kill` reaches only the
/// direct child, leaving the actual checker orphaned and still allocating.
pub fn kill_group(pgid: i32, signal: &str) -> bool {
    Command::new("kill")
        .arg(format!("-{signal}"))
        .arg(format!("-{pgid}"))
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map(|s| s.success())
        .unwrap_or(false)
}

/// Human-readable byte count for the summary tables.
pub fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    let mut v = bytes as f64;
    let mut i = 0;
    while v >= 1024.0 && i + 1 < UNITS.len() {
        v /= 1024.0;
        i += 1;
    }
    if i == 0 {
        format!("{bytes} B")
    } else {
        format!("{v:.1} {}", UNITS[i])
    }
}

/// Parse `--max-rss` values like `512M`, `1.5G`, `1048576`.
pub fn parse_bytes(s: &str) -> Result<u64, String> {
    let s = s.trim();
    let (num, mult) = match s.chars().last() {
        Some('k') | Some('K') => (&s[..s.len() - 1], 1024u64),
        Some('m') | Some('M') => (&s[..s.len() - 1], 1024 * 1024),
        Some('g') | Some('G') => (&s[..s.len() - 1], 1024 * 1024 * 1024),
        _ => (s, 1),
    };
    let num = num.trim_end_matches(['b', 'B']);
    let v: f64 = num
        .parse()
        .map_err(|_| format!("cannot parse byte size {s:?}"))?;
    if v < 0.0 {
        return Err(format!("negative byte size {s:?}"));
    }
    Ok((v * mult as f64) as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bsd_report_is_bytes() {
        let text = "        0.10 real         0.02 user         0.01 sys\n\
                              1163264  maximum resident set size\n\
                                  0  average shared memory size\n";
        let got = parse_bsd(text).unwrap();
        assert_eq!(got.0, 1163264);
        assert_eq!(TimeFlavor::Bsd.to_bytes(got.0), 1163264);
        assert!((got.1 - 20.0).abs() < 1e-6);
        assert!((got.2 - 10.0).abs() < 1e-6);
    }

    #[test]
    fn gnu_report_is_kilobytes() {
        let text = "conformance-rusage 262144 1.23 0.80 0.10\n";
        let got = parse_gnu(text).unwrap();
        assert_eq!(got.0, 262144);
        // 262144 KB is 256 MiB, not 256 KiB: this is the platform trap.
        assert_eq!(TimeFlavor::Gnu.to_bytes(got.0), 256 * 1024 * 1024);
        assert!((got.1 - 800.0).abs() < 1e-6);
    }

    #[test]
    fn ps_lines() {
        assert_eq!(parse_ps_line("  1234  5678"), Some((1234, 5678)));
        assert_eq!(parse_ps_line("  1234"), None);
        assert_eq!(parse_ps_line("1234 5678 9"), None);
    }

    #[test]
    fn byte_sizes() {
        assert_eq!(parse_bytes("1024").unwrap(), 1024);
        assert_eq!(parse_bytes("32M").unwrap(), 32 * 1024 * 1024);
        assert_eq!(parse_bytes("1.5G").unwrap(), 1610612736);
        assert!(parse_bytes("banana").is_err());
    }

    #[test]
    fn human_readable() {
        assert_eq!(human_bytes(512), "512 B");
        assert_eq!(human_bytes(1536), "1.5 KiB");
        assert_eq!(human_bytes(256 * 1024 * 1024), "256.0 MiB");
    }

    #[test]
    fn time_diagnostics_are_recognised() {
        assert!(TimeWrapper::is_diagnostic_line(
            "time: command terminated abnormally"
        ));
        assert!(TimeWrapper::is_diagnostic_line(
            "Command terminated by signal 9"
        ));
        assert!(!TimeWrapper::is_diagnostic_line("Foo.agda:1,1-2: error"));
    }
}

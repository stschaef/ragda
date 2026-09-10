//! Running one case: spawn, feed stdin, capture output, enforce a wall-clock
//! timeout and (where the platform allows) an RSS ceiling, and collect
//! `ru_maxrss` / CPU time.

use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

use crate::measure::{kill_group, RssSource, Rusage, Sampler, TimeWrapper};

#[derive(Clone, Debug)]
pub struct RunSpec {
    pub program: PathBuf,
    pub args: Vec<String>,
    pub cwd: PathBuf,
    /// Extra environment variables (`X.vars`, §1.3), added to the inherited env.
    pub env: Vec<(String, String)>,
    pub stdin: Option<String>,
    pub timeout: Duration,
    /// Kill (or, where live sampling is unavailable, flag) above this many bytes.
    pub max_rss: Option<u64>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kill {
    Timeout,
    Rss,
}

#[derive(Clone, Debug)]
pub struct RunResult {
    /// Exit status, `None` when the process was killed or never started.
    pub exit_code: Option<i32>,
    pub stdout: String,
    pub stderr: String,
    pub wall_ms: f64,
    pub user_ms: Option<f64>,
    pub sys_ms: Option<f64>,
    pub peak_rss_bytes: Option<u64>,
    pub rss_source: RssSource,
    pub killed: Option<Kill>,
    /// True when `/usr/bin/time` diagnostics had to be filtered out of stderr.
    pub stderr_filtered: bool,
    pub spawn_error: Option<String>,
}

impl RunResult {
    pub fn spawn_failure(msg: String) -> RunResult {
        RunResult {
            exit_code: None,
            stdout: String::new(),
            stderr: String::new(),
            wall_ms: 0.0,
            user_ms: None,
            sys_ms: None,
            peak_rss_bytes: None,
            rss_source: RssSource::None,
            killed: None,
            stderr_filtered: false,
            spawn_error: Some(msg),
        }
    }
}

/// Shared, immutable execution context.
pub struct Executor {
    pub time_wrapper: Option<TimeWrapper>,
    pub sampler: Sampler,
    pub poll_interval: Duration,
    pub report_dir: PathBuf,
}

impl Executor {
    pub fn run(&self, spec: &RunSpec, tag: &str) -> RunResult {
        let report = self
            .report_dir
            .join(format!("rusage-{}-{}.txt", std::process::id(), sanitise(tag)));

        let mut cmd = match &self.time_wrapper {
            Some(tw) => {
                let mut c = Command::new(&tw.path);
                c.args(tw.wrap(&report));
                c.arg(&spec.program);
                c.args(&spec.args);
                c
            }
            None => {
                let mut c = Command::new(&spec.program);
                c.args(&spec.args);
                c
            }
        };
        cmd.current_dir(&spec.cwd);
        for (k, v) in &spec.env {
            cmd.env(k, v);
        }
        cmd.stdout(Stdio::piped()).stderr(Stdio::piped());
        cmd.stdin(if spec.stdin.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        });
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            // Its own process group, so that a runaway case can be killed whole
            // (the checker may have spawned GHC, node, …).
            cmd.process_group(0);
        }

        let started = Instant::now();
        let mut child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => {
                return RunResult::spawn_failure(format!(
                    "cannot execute {}: {e}",
                    spec.program.display()
                ))
            }
        };
        let pid = child.id() as i32;
        // With `process_group(0)` the child leads its own group, so pgid == pid.
        let pgid = pid;
        if spec.max_rss.is_some() {
            self.sampler.track(pgid);
        }

        let mut stdin_handle = None;
        if let Some(text) = spec.stdin.clone() {
            if let Some(mut sink) = child.stdin.take() {
                stdin_handle = Some(std::thread::spawn(move || {
                    let _ = sink.write_all(text.as_bytes());
                    let _ = sink.flush();
                }));
            }
        }
        let mut out_pipe = child.stdout.take();
        let mut err_pipe = child.stderr.take();
        let out_thread = out_pipe
            .take()
            .map(|mut p| std::thread::spawn(move || read_all(&mut p)));
        let err_thread = err_pipe
            .take()
            .map(|mut p| std::thread::spawn(move || read_all(&mut p)));

        let mut killed = None;
        let status = loop {
            match child.try_wait() {
                Ok(Some(st)) => break Some(st),
                Ok(None) => {}
                Err(e) => {
                    return RunResult::spawn_failure(format!("wait failed: {e}"));
                }
            }
            if started.elapsed() > spec.timeout {
                killed = Some(Kill::Timeout);
            } else if let (Some(limit), Some(seen)) = (spec.max_rss, self.sampler.peak_bytes(pgid)) {
                if seen > limit {
                    killed = Some(Kill::Rss);
                }
            }
            if killed.is_some() {
                kill_group(pgid, "TERM");
                std::thread::sleep(Duration::from_millis(200));
                kill_group(pgid, "KILL");
                let _ = child.wait();
                break None;
            }
            std::thread::sleep(self.poll_interval);
        };
        let wall_ms = started.elapsed().as_secs_f64() * 1000.0;

        if let Some(h) = stdin_handle {
            let _ = h.join();
        }
        let stdout = out_thread.and_then(|h| h.join().ok()).unwrap_or_default();
        let raw_stderr = err_thread.and_then(|h| h.join().ok()).unwrap_or_default();

        let sampled = self.sampler.untrack(pgid);

        // `/usr/bin/time` shares stderr with the child; drop its own lines.
        let (stderr, stderr_filtered) = if self.time_wrapper.is_some() {
            filter_time_diagnostics(&raw_stderr)
        } else {
            (raw_stderr, false)
        };

        let mut rusage: Option<Rusage> = None;
        if let Some(tw) = &self.time_wrapper {
            if let Ok(text) = std::fs::read_to_string(&report) {
                rusage = tw.parse(&text);
            }
            let _ = std::fs::remove_file(&report);
        }

        let (peak, source) = match (rusage, sampled) {
            (Some(r), _) => (Some(r.peak_rss_bytes), RssSource::TimeWrapper),
            (None, Some(s)) if s > 0 => (Some(s), RssSource::Sampler),
            _ => (None, RssSource::None),
        };

        RunResult {
            exit_code: status.and_then(|s| s.code()),
            stdout,
            stderr,
            wall_ms,
            user_ms: rusage.map(|r| r.user_ms),
            sys_ms: rusage.map(|r| r.sys_ms),
            peak_rss_bytes: peak,
            rss_source: source,
            killed,
            stderr_filtered,
            spawn_error: None,
        }
    }
}

fn read_all<R: Read>(r: &mut R) -> String {
    let mut buf = Vec::new();
    let _ = r.read_to_end(&mut buf);
    String::from_utf8_lossy(&buf).into_owned()
}

fn filter_time_diagnostics(text: &str) -> (String, bool) {
    if !text.lines().any(TimeWrapper::is_diagnostic_line) {
        return (text.to_owned(), false);
    }
    let kept: Vec<&str> = text
        .lines()
        .filter(|l| !TimeWrapper::is_diagnostic_line(l))
        .collect();
    let mut out = kept.join("\n");
    if text.ends_with('\n') && !out.is_empty() {
        out.push('\n');
    }
    (out, true)
}

fn sanitise(tag: &str) -> String {
    tag.chars()
        .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
        .collect()
}

/// A fixed-size worker pool over a slice of jobs.
///
/// # Deviation from the obvious choice
///
/// Not `rayon`: the pool has to interleave with the RSS sampler and per-case
/// process supervision, each worker blocks on a child rather than on CPU, and
/// the work items are wildly uneven in cost. A plain index-stealing pool is
/// both smaller and easier to reason about here.
pub fn parallel_map<T: Sync, R: Send>(
    items: &[T],
    jobs: usize,
    f: impl Fn(usize, &T) -> R + Sync,
    progress: impl Fn(usize, usize) + Sync,
) -> Vec<R> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Mutex;

    let next = AtomicUsize::new(0);
    let done = AtomicUsize::new(0);
    let results: Vec<Mutex<Option<R>>> = (0..items.len()).map(|_| Mutex::new(None)).collect();
    let jobs = jobs.max(1).min(items.len().max(1));

    std::thread::scope(|scope| {
        for _ in 0..jobs {
            scope.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= items.len() {
                    break;
                }
                let r = f(i, &items[i]);
                *results[i].lock().unwrap() = Some(r);
                let d = done.fetch_add(1, Ordering::Relaxed) + 1;
                progress(d, items.len());
            });
        }
    });

    results
        .into_iter()
        .map(|m| m.into_inner().unwrap().expect("every job produced a result"))
        .collect()
}

/// Resolve the path of a program the way `Command` would, for error messages.
pub fn describe_program(p: &Path) -> String {
    p.display().to_string()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn time_diagnostics_are_stripped() {
        let (out, filtered) =
            filter_time_diagnostics("real error\ntime: command terminated abnormally\n");
        assert_eq!(out, "real error\n");
        assert!(filtered);
        let (out, filtered) = filter_time_diagnostics("real error\n");
        assert_eq!(out, "real error\n");
        assert!(!filtered);
    }

    #[test]
    fn parallel_map_preserves_order() {
        let items: Vec<usize> = (0..100).collect();
        let got = parallel_map(&items, 8, |_, x| x * 2, |_, _| {});
        assert_eq!(got, items.iter().map(|x| x * 2).collect::<Vec<_>>());
    }
}

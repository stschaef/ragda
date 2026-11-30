//! The process's own memory limit, for the guards that exist only so that a
//! runaway is refused (exit 86) instead of killed.
//!
//! # Why not a fixed size
//!
//! `agda` has no such guard: GHC's heap grows until the operating system
//! stops it.  This port used fixed budgets (256 MiB live in one reduction,
//! 64 MiB for one `checkInternal`, 256 MiB for one instance search), and
//! they refused programs `agda` checks: grammars' `Stress.Pipeline` needs a
//! reduction whose live heap passes 256 MiB (agda peaks at 7.0 GB on it).
//! User decision 2026-11-26: a guard may use memory up to the process's own
//! limit and refuse just before it; with no limit at all there is no guard,
//! as in `agda`.
//!
//! # The limit
//!
//! The tightest of
//!
//! * `memory.max` of the cgroup (v2) the process runs in and of each of its
//!   ancestors (`/proc/self/cgroup`, then `/sys/fs/cgroup/<path>` up to the
//!   root; `max` is no limit);
//! * the soft `RLIMIT_AS` and `RLIMIT_DATA` (read from `/proc/self/limits`,
//!   so that no `unsafe` `getrlimit` is needed);
//! * `RAGDA_MEM_LIMIT=<bytes>`, for tests and must-fail runs.
//!
//! A guard refuses when its projected resident size would pass the limit
//! less a margin for the rest of the process, `max(256 MiB, 10%)`.
//!
//! # Cost
//!
//! The limit is read once per process.  A guard reads the resident size
//! (`/proc/self/status`) only once the memory it accounts for has passed
//! [`ARM_BYTES`], and then once, to fix its baseline: almost every guarded
//! computation is far smaller and never touches `/proc`.

use std::sync::OnceLock;

/// Below this many bytes of its own a guard never reads `/proc`.
pub const ARM_BYTES: u64 = 32 << 20;

#[cfg(test)]
thread_local! {
    /// Tests: a threshold for this thread, whatever the process's limit.
    pub(crate) static TEST_THRESHOLD: std::cell::Cell<Option<u64>> = const { std::cell::Cell::new(None) };
}

/// The threshold: the limit less the margin.  `None`: no limit, no guard.
pub fn threshold() -> Option<u64> {
    #[cfg(test)]
    if let Some(t) = TEST_THRESHOLD.with(|c| c.get()) {
        return Some(t);
    }
    static T: OnceLock<Option<u64>> = OnceLock::new();
    *T.get_or_init(|| {
        let limit = limit()?;
        let margin = (256u64 << 20).max(limit / 10);
        Some(limit.saturating_sub(margin))
    })
}

/// The tightest memory limit on this process, in bytes.
pub fn limit() -> Option<u64> {
    let mut best: Option<u64> = None;
    let mut take = |v: Option<u64>| {
        if let Some(v) = v {
            best = Some(best.map_or(v, |b| b.min(v)));
        }
    };
    take(
        std::env::var("RAGDA_MEM_LIMIT")
            .ok()
            .and_then(|s| s.trim().parse::<u64>().ok()),
    );
    take(cgroup_limit());
    if let Ok(s) = std::fs::read_to_string("/proc/self/limits") {
        take(rlimit(&s, "Max address space"));
        take(rlimit(&s, "Max data size"));
    }
    best
}

/// `memory.max` along the process's cgroup v2 path, tightest first.
fn cgroup_limit() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/cgroup").ok()?;
    // The v2 line is `0::<path>`.
    let path = s.lines().find_map(|l| l.strip_prefix("0::"))?.trim();
    let mut dir = std::path::PathBuf::from("/sys/fs/cgroup");
    dir.push(path.trim_start_matches('/'));
    let root = std::path::Path::new("/sys/fs/cgroup");
    let mut best: Option<u64> = None;
    loop {
        if let Ok(v) = std::fs::read_to_string(dir.join("memory.max")) {
            if let Ok(n) = v.trim().parse::<u64>() {
                best = Some(best.map_or(n, |b| b.min(n)));
            }
        }
        if dir == root || !dir.pop() || !dir.starts_with(root) {
            break;
        }
    }
    best
}

/// The soft limit of one `/proc/self/limits` row, in bytes.
fn rlimit(s: &str, row: &str) -> Option<u64> {
    let rest = s.lines().find_map(|l| l.strip_prefix(row))?;
    rest.split_whitespace().next()?.parse::<u64>().ok()
}

/// The resident set size, in bytes (`VmRSS`).
pub fn rss_bytes() -> Option<u64> {
    let s = std::fs::read_to_string("/proc/self/status").ok()?;
    let kb = s
        .lines()
        .find_map(|l| l.strip_prefix("VmRSS:"))?
        .split_whitespace()
        .next()?
        .parse::<u64>()
        .ok()?;
    Some(kb * 1024)
}

/// One guarded computation's view of the limit.  Cheap to make.
#[derive(Clone, Copy, Debug, Default)]
pub struct Guard {
    /// The resident size the computation started from, fixed the first
    /// time it is needed.
    baseline: Option<u64>,
}

impl Guard {
    pub const fn new() -> Guard {
        Guard { baseline: None }
    }

    /// Would `peak` more bytes of this computation (on top of the resident
    /// size it started from, of which `own` bytes are already its own) pass
    /// the threshold?  `own` is what the computation holds now, used once to
    /// estimate the baseline from the resident size.
    pub fn exceeded(&mut self, own: u64, peak: u64) -> bool {
        if own.max(peak) < ARM_BYTES {
            return false;
        }
        let Some(t) = threshold() else {
            return false;
        };
        let base = match self.baseline {
            Some(b) => b,
            None => {
                let Some(rss) = rss_bytes() else {
                    return false;
                };
                let b = rss.saturating_sub(own);
                self.baseline = Some(b);
                b
            }
        };
        base.saturating_add(peak) > t
    }

    /// [`Guard::exceeded`], or the resident size *now* already past the
    /// threshold.  For a point that is itself costly (a collection), where
    /// reading `/proc` is in the noise: the resident size is what the
    /// operating system kills on, and it includes what was freed but not
    /// returned and what the rest of the process grew by, which the
    /// projection alone does not see (grammars' `Stress.Pipeline` under a
    /// 2.5 GB limit was refused on the projection only after its resident
    /// size had reached 3.1 GB).
    pub fn exceeded_now(&mut self, own: u64, peak: u64) -> bool {
        if self.exceeded(own, peak) {
            return true;
        }
        if own.max(peak) < ARM_BYTES {
            return false;
        }
        match (threshold(), rss_bytes()) {
            (Some(t), Some(rss)) => rss > t,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rlimit_rows_parse() {
        let s = "Limit                     Soft Limit           Hard Limit           Units\n\
                 Max data size             unlimited            unlimited            bytes\n\
                 Max address space         1073741824           unlimited            bytes\n";
        assert_eq!(rlimit(s, "Max address space"), Some(1 << 30));
        assert_eq!(rlimit(s, "Max data size"), None);
    }

    #[test]
    fn a_small_computation_never_reads_proc() {
        let mut g = Guard::new();
        assert!(!g.exceeded(1 << 20, 2 << 20));
        assert!(g.baseline.is_none());
    }
}

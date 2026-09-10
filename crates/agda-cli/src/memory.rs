//! `--max-heap-mb`: fail with a message instead of being OOM-killed.
//!
//! **Not an Agda flag.**  It exists because of PORTING.md's "Memory is a
//! first-class goal", point 5: *fail gracefully rather than being OOM-killed*.
//! A watchdog that reports "you asked for 2 GiB and the term blew past it" is
//! the smallest useful step towards that, and is the difference between a
//! benchmark run that tells you something and one that comes back `Killed`.
//!
//! # Why RSS polling and not a counting allocator
//!
//! The obvious implementation is a `GlobalAlloc` wrapper around
//! `std::alloc::System` that adds up live bytes.  `GlobalAlloc` is an `unsafe`
//! trait, and this crate is `#![forbid(unsafe_code)]` — a rule PORTING.md
//! states without exceptions, and one worth more than a tighter memory
//! reading.  So we sample the process's resident set from a background thread
//! instead.  The trade-offs, stated plainly:
//!
//! * **Granularity.** The budget is enforced within one poll interval
//!   (100 ms), so a single allocation that goes from under budget to far over
//!   it in one step can still be OOM-killed first.  A counting allocator would
//!   catch that exactly.
//! * **What is measured.** RSS is the resident set: it includes the binary,
//!   the stacks and any interned tables, and excludes heap the allocator has
//!   returned to the OS.  It is the number PORTING.md actually asks us to
//!   report ("peak RSS is a headline metric"), so measuring it directly is
//!   arguably the right thing rather than a compromise.
//! * **Portability.** Implemented for Linux (`/proc/self/status`) and macOS
//!   (`ps -o rss=`).  Elsewhere the flag is accepted and a warning says it is
//!   not enforced — never silently ignored.
//!
//! When the port grows an arena for terms, the arena should carry its own
//! budget check; this watchdog is the backstop, not the mechanism.

use crate::exit_code::RagdaError;
use std::time::Duration;

/// How often the watchdog samples RSS.
///
/// On macOS a sample costs a `posix_spawn` of `/bin/ps`, so this is a
/// compromise: four times a second is fine against a type-check that runs for
/// minutes, and cheap enough not to show up in a benchmark.
const POLL: Duration = Duration::from_millis(250);

/// Whether this platform can report RSS at all.
pub fn is_supported() -> bool {
    cfg!(any(target_os = "linux", target_os = "macos"))
}

/// The process's current resident set size in bytes, if it can be read.
pub fn resident_bytes() -> Option<u64> {
    #[cfg(target_os = "linux")]
    {
        let status = std::fs::read_to_string("/proc/self/status").ok()?;
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmRSS:") {
                let kb: u64 = rest.split_whitespace().next()?.parse().ok()?;
                return Some(kb * 1024);
            }
        }
        None
    }
    #[cfg(target_os = "macos")]
    {
        // No /proc on Darwin, and reading `task_info` needs `unsafe`.  `ps`
        // reports RSS in KiB.
        let out = std::process::Command::new("/bin/ps")
            .args(["-o", "rss=", "-p"])
            .arg(std::process::id().to_string())
            .output()
            .ok()?;
        let kb: u64 = String::from_utf8_lossy(&out.stdout).trim().parse().ok()?;
        Some(kb * 1024)
    }
    #[cfg(not(any(target_os = "linux", target_os = "macos")))]
    {
        None
    }
}

/// The message printed when the budget is exceeded.  Fixed format, on stderr,
/// like the `unimplemented` marker and for the same reason: a harness has to
/// be able to tell this apart from a wrong answer.
pub fn exceeded_message(rss_bytes: u64, budget_mb: u64) -> String {
    format!(
        "{}: memory budget exceeded: resident set {} MiB exceeds --max-heap-mb {}",
        crate::PROGRAM_NAME,
        mib(rss_bytes),
        budget_mb
    )
}

/// The warning printed when the flag cannot be honoured on this platform.
pub fn unsupported_message() -> String {
    format!(
        "{}: warning: --max-heap-mb is not enforced on this platform (no way to read RSS without unsafe code)",
        crate::PROGRAM_NAME
    )
}

/// Bytes as MiB with one decimal.  Truncating to whole MiB would report
/// "1 MiB exceeds 1", which reads like a bug rather than a budget.
fn mib(bytes: u64) -> String {
    let tenths = (bytes * 10).div_ceil(1024 * 1024);
    format!("{}.{}", tenths / 10, tenths % 10)
}

/// Start the watchdog.  Returns `false` if the budget cannot be enforced here,
/// in which case the caller should warn.  Does not return at all if the
/// process is already over budget.
///
/// # Limitation
///
/// Between polls the process is unguarded, so a single allocation that goes
/// from comfortably under budget to far over it can still be OOM-killed before
/// the watchdog notices.  A counting `GlobalAlloc` would close that window;
/// see the module documentation for why we do not have one.
///
/// The thread is detached and never joined: it either does nothing for the
/// life of the process or terminates it.  It is a daemon in the sense that the
/// process exits normally without waiting for it, because Rust does not wait
/// for non-main threads.
pub fn install(budget_mb: u64) -> bool {
    if !is_supported() || resident_bytes().is_none() {
        return false;
    }
    let budget_bytes = budget_mb.saturating_mul(1024 * 1024);
    // Check once synchronously.  A process that is already over budget should
    // say so now rather than after the first poll interval, and a short run
    // that finishes before the watchdog is first scheduled should still be
    // caught.
    if let Some(rss) = resident_bytes() {
        if rss > budget_bytes {
            eprintln!("{}", exceeded_message(rss, budget_mb));
            std::process::exit(RagdaError::MemoryBudget.to_int());
        }
    }
    std::thread::Builder::new()
        .name("ragda-memory-watchdog".to_owned())
        .spawn(move || loop {
            if let Some(rss) = resident_bytes() {
                if rss > budget_bytes {
                    eprintln!("{}", exceeded_message(rss, budget_mb));
                    std::process::exit(RagdaError::MemoryBudget.to_int());
                }
            }
            std::thread::sleep(POLL);
        })
        .is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rss_is_readable_where_we_claim_it_is() {
        if is_supported() {
            let rss = resident_bytes().expect("RSS should be readable on this platform");
            // A running test process is at least a megabyte and less than a
            // terabyte; the point is to catch a unit mix-up, not to be tight.
            assert!(rss > 1024 * 1024, "implausibly small RSS: {rss}");
            assert!(rss < 1 << 40, "implausibly large RSS: {rss}");
        }
    }

    #[test]
    fn the_message_is_greppable() {
        let m = exceeded_message(3 * 1024 * 1024 * 1024, 2048);
        assert_eq!(
            m,
            "ragda: memory budget exceeded: resident set 3072.0 MiB exceeds --max-heap-mb 2048"
        );
        // Just over the budget must not read as exactly at it.
        assert!(exceeded_message(1024 * 1024 + 1, 1).contains("1.1 MiB"));
    }
}

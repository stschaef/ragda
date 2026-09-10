//! Mirrors part of `Agda.Utils.Time`.
//!
//! Just [`measure_time`], the one combinator from that module with no
//! standard-library equivalent already in scope at every call site.
//!
//! # Deviation from the Haskell original
//!
//! Only `measureTime` is ported. `ClockTime`/`getClockTime` are exactly
//! `std::time::SystemTime`/`SystemTime::now()`. `CPUTime`/`getCPUTime` (GHC's
//! `System.CPUTime.getCPUTime`, process CPU time in picoseconds, used so
//! that benchmarking numbers are unaffected by the machine being busy with
//! something else) has no portable equivalent in `std` without an extra
//! dependency; [`measure_time`] below uses wall-clock time
//! (`std::time::Instant`) instead, which is the same trade-off every other
//! Rust benchmarking helper in the ecosystem makes without a dedicated
//! CPU-time crate. `fromMilliseconds` and the `Pretty CPUTime` instance are
//! just `Duration::from_millis` and `{:?}`/a caller-side formatter,
//! respectively, so are not ported as separate items. `Agda.Utils.Benchmark`,
//! the accumulating-timings-by-account structure built on this module, is
//! not ported: it has no consumer yet in this port (no `--profile` support
//! exists in `agda-driver`), its `MonadBench` type class is a
//! monad-transformer-generic interface with no direct Rust analogue (see the
//! `agda_utils::null`/`agda_utils::po_monoid` deviation notes for the same
//! kind of call elsewhere in this crate), and its core data structure
//! (`Trie a CPUTime`) is owned by a `Trie` implementation from a different
//! agent still landing in this crate. A concrete, non-transformer port
//! (a `Benchmark<A>` struct wrapping `crate::trie::Trie<A, Duration>`, with
//! `bill_to`/`switch_account`/`reset` as inherent methods taking the current
//! time explicitly rather than through a monad) is straightforward once
//! `agda-driver` actually wants profiling output — revisit then.

use std::time::{Duration, Instant};

/// `measureTime`: run `f`, returning its result paired with how long it took.
///
/// Does not account for time lost to a panic unwinding through `f` (matching
/// upstream's own caveat: "does not work with exceptions").
pub fn measure_time<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    let x = f();
    (x, start.elapsed())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn measure_time_returns_the_result_and_a_nonnegative_duration() {
        let (x, elapsed) = measure_time(|| 1 + 1);
        assert_eq!(x, 2);
        assert!(elapsed >= Duration::ZERO);
    }

    #[test]
    fn measure_time_captures_work_done_inside_the_closure() {
        let (sum, _elapsed) = measure_time(|| (1..=100u64).sum::<u64>());
        assert_eq!(sum, 5050);
    }
}

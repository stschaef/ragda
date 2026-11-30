//! Work counters, for comparing what this checker does with what upstream
//! does on the same input (`agda --profile=conversion --profile=metas`).
//!
//! Diagnostic only: a counter is a per-thread `Cell` bump and never read by
//! the checker.  With `RAGDA_STATS` set, a thread prints its counts to
//! stderr when it exits.  Names follow upstream's ticks where one exists
//! (`Bench`/`tick` strings in `TypeChecking/Conversion.hs`).

use std::cell::Cell;

#[derive(Clone, Copy)]
pub enum Counter {
    /// `tick "compare"` (`compareAs`).
    Compare,
    /// `pointer equality: terms`.
    PointerEq,
    /// `compare equal`: `checkSyntacticEquality` succeeded.
    CompareEqual,
    /// `compare meta shortcut successful`.
    MetaShortcutOk,
    /// `compare at eta record`.
    EtaRecord,
    /// `compare by reduction`-ish: `compareTerm'` entered.
    CompareTerm,
    /// `compareAtom` entered.
    CompareAtom,
    /// `metas`: a meta variable created.
    Metas,
    /// `whnf` calls, and how many the reduce cache answered.
    Whnf,
    WhnfCacheHit,
    /// Reduction machine runs, and their steps.
    MachineRuns,
    MachineSteps,
    /// `solveConstraint_` calls (a woken constraint re-run).
    SolveConstraint,
    /// `compareType` calls.
    CompareType,
    /// `compareElims` argument comparisons.
    CompareArg,
    /// Machine spines built by `spine_of`, and how many were longer than
    /// 4 and than 6 slots.
    SpineBuilt,
    SpineOver4,
    SpineOver6,
    /// `compare meta shortcut` (an assignment shortcut attempted).
    MetaShortcut,
    /// `compare sorts` (`leqSort`, `equalSort`).
    CompareSorts,
    /// `compare levels` (`leqLevel`, `equalLevel`).
    CompareLevels,
    /// `findInstance` entered (no upstream tick; the instance constraint's
    /// attempts are part of `attempted-constraints`).
    FindInstance,
    /// `findInstance: frozen` + `findInstance: recursive`.
    FindInstancePostponed,
    /// `checkCandidateForMeta`.
    CheckCandidate,
    /// `checkCandidateForMeta: yes`.
    CheckCandidateYes,
    /// `doesCandidateSpecialise`.
    CandidateSpecialise,
    /// `instances discarded early` (by the discrimination tree).
    InstancesDiscardedEarly,
}

const N: usize = 27;
const NAMES: [&str; N] = [
    "compare",
    "pointer equality: terms",
    "compare equal",
    "compare meta shortcut successful",
    "compare at eta record",
    "compareTerm'",
    "compareAtom",
    "metas",
    "whnf",
    "whnf cache hit",
    "machine runs",
    "machine steps",
    "solveConstraint",
    "compareType",
    "compareElims arg",
    "spines",
    "spines>4",
    "spines>6",
    "compare meta shortcut",
    "compare sorts",
    "compare levels",
    "findInstance",
    "findInstance: postponed",
    "checkCandidateForMeta",
    "checkCandidateForMeta: yes",
    "doesCandidateSpecialise",
    "instances discarded early",
];

struct Counts([Cell<u64>; N]);

impl Drop for Counts {
    fn drop(&mut self) {
        if enabled() {
            let mut s = String::from("[ragda-stats]");
            for (i, c) in self.0.iter().enumerate() {
                s.push_str(&format!(" {}={}", NAMES[i], c.get()));
            }
            eprintln!("{s}");
        }
    }
}

thread_local! {
    static COUNTS: Counts = Counts(Default::default());
}

/// Whether counting is on (`RAGDA_STATS`): for a caller that bumps several
/// counters at once to test once.
#[inline]
pub fn on() -> bool {
    enabled()
}

fn enabled() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("RAGDA_STATS").is_some())
}

/// `RAGDA_STATS=decls`: also print, per top-level declaration (a mutual
/// block counts as one), the counters it moved.
pub fn per_decl() -> bool {
    static E: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *E.get_or_init(|| std::env::var_os("RAGDA_STATS").is_some_and(|v| v == "decls"))
}

/// The current counts of this thread (all zero unless `RAGDA_STATS` is set).
pub fn snapshot() -> [u64; N] {
    let mut out = [0; N];
    let _ = COUNTS.try_with(|k| {
        for (i, c) in k.0.iter().enumerate() {
            out[i] = c.get();
        }
    });
    out
}

/// Print the counters that moved since `before`, labelled `what`.
pub fn print_delta(what: &str, before: &[u64; N]) {
    let now = snapshot();
    let mut s = format!("[ragda-decl] {what}");
    for i in 0..N {
        let d = now[i] - before[i];
        if d != 0 {
            s.push_str(&format!(" {}={}", NAMES[i], d));
        }
    }
    eprintln!("{s}");
}

/// Add `n` to a counter (a no-op unless `RAGDA_STATS` is set).
#[inline]
pub fn add(c: Counter, n: u64) {
    if enabled() {
        let _ = COUNTS.try_with(|k| {
            let cell = &k.0[c as usize];
            cell.set(cell.get() + n);
        });
    }
}

#[inline]
pub fn bump(c: Counter) {
    add(c, 1);
}

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Who can check what: the dialect compatibility matrix.
#
# This is not a performance measurement, it is a *feasibility* measurement, and
# it turned out to be the most surprising result of the whole exercise: at
# library scale, reference `agda` 2.9.0 and `mikan` have no workload in common.
#
#   * `mikan` rejects `Cubical.Reflection.Base` — it deleted modalities, and
#     that module pattern-matches on `R.modality` — so everything above
#     `Cubical.Foundations.Path` / `.Univalence` is agda-only.
#   * `agda` 2.9.0 rejects `1lab` at its third module: `Prim/Type.lagda.md`
#     wants the renamed `Typeω`, which is Mikan's (and Agda master's) spelling.
#
# Each run below fails, or is cut short, in seconds to a couple of minutes —
# the point is the error, not the throughput. Every run is still capped, still
# sequential, and still records peak RSS up to the point of failure.
#
# Usage: scripts/bench-dialect-matrix.sh [OUT_DIR]
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
OUT="${1:-$ROOT/target/bench}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"
CAP="${RAGDA_BENCH_CAP:-10G}"
MIKAN="${MIKAN_BIN:-${MIKAN_SRC:-$HOME/mikan}/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan}"

mkdir -p "$OUT" "$LOGS"

others="$(pgrep -c -x agda || true)"
mikans="$(pgrep -c -x mikan || true)"
if [ "${others:-0}" -gt 0 ] || [ "${mikans:-0}" -gt 0 ]; then
  echo "refusing to start: another agda/mikan run is in flight" >&2
  [ "${RAGDA_BENCH_FORCE:-0}" = "1" ] || exit 1
fi

mikan_run() { # mikan_run WORKLOAD TIMEOUT
  "$BENCH" run --workload "$1" --subject mikan --mikan "$MIKAN" --mode cold \
    --cap "$CAP" --timeout "$2" --log-dir "$LOGS" --no-curves \
    --out "$OUT/mikan-$1.json" 2>&1 | head -1
}
agda_run() { # agda_run WORKLOAD TIMEOUT
  "$BENCH" run --workload "$1" --subject agda --mode cold \
    --cap "$CAP" --timeout "$2" --log-dir "$LOGS" --no-curves \
    --out "$OUT/agda-$1-cold.json" 2>&1 | head -1
}

# Fast failures first.
mikan_run cubical 600        # fails: Cubical.Reflection.Base, modalities
mikan_run stdlib 600         # expected: the same 2.7-era irrelevance error agda hits
mikan_run ccl 600            # expected: --rewriting was deleted from mikan
mikan_run gsa 600
agda_run 1lab-path 600       # fails: Prim/Type wants Typeω
mikan_run 1lab-path 600      # succeeds: this is mikan's exclusive ground

# The whole 1lab library under mikan. Deliberately *bounded*: a complete run is
# an hour of wall clock, and a 10-minute slice already answers the question
# ("does mikan check what agda cannot, and at what RSS?") with a curve. The
# result is recorded as `timed-out`, with the module count in the log.
mikan_run 1lab 600

# Bounded agda runs on the two libraries whose cold check nests three libraries
# deep (ccl depends on cubical; gsa on both). Also `timed-out` by design: the
# number wanted here is "how much RSS for how many modules", not a completion.
agda_run ccl 300
agda_run gsa 300

echo "=== errors, one line each"
for f in "$LOGS"/*-mikan-cold.log "$LOGS"/1lab-path-agda-cold.log; do
  [ -f "$f" ] || continue
  printf '%s: ' "$(basename "$f")"
  grep -m1 -oE 'error: \[[A-Za-z]+\]' "$f" || echo "(no error line)"
done

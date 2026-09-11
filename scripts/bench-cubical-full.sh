#!/usr/bin/env bash
# The whole-library Cubical run: §6.2 workload 2, the reason this port exists.
#
# ============================== SAFETY =====================================
# `cubical.agda-lib`'s own build declares `+RTS -M32G` on a 32 GB machine.
# This script therefore runs inside a 10 GiB cgroup cap with swap disabled,
# applied by `ragda-bench`, which refuses any cap above 12 GiB:
#
#     systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 -- agda …
#
# Because 32 GiB cannot be honoured under a 10 GiB cap, GHC is given
# `-M9216M` (90% of the cap) instead. Two outcomes are both informative:
#   * a GHC heap overflow  -> "needs more than 9 GiB", in words;
#   * a cgroup OOM kill    -> recorded as `status: oom-killed` with the cap.
# Neither is a harness failure. Both are publishable.
#
# Run NOTHING else heavy at the same time. This is one process, one core
# (`-j1`, for reproducible residency), and up to an hour of wall clock.
# ===========================================================================
#
# Usage: scripts/bench-cubical-full.sh [OUT_DIR] [MODE]
#   MODE: cold (default) = --ignore-interfaces --no-write-interfaces
#         warm           = read the 285 interfaces already on disk, write none
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
OUT="${1:-$ROOT/crates/bench/baseline}"
MODE="${2:-cold}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"
CAP="${RAGDA_BENCH_CAP:-10G}"
TIMEOUT="${RAGDA_BENCH_TIMEOUT:-7200}"

mkdir -p "$OUT" "$LOGS"

# Refuse to start if another Agda is already running: two capped Agda runs at
# once is the one thing the safety rules forbid outright, and a neighbour's
# test suite also makes the wall clock meaningless.
others="$(pgrep -c -x agda || true)"
if [ "${others:-0}" -gt 0 ]; then
  echo "refusing to start: $others other agda process(es) are running" >&2
  echo "wait for them, or run with RAGDA_BENCH_FORCE=1 to override" >&2
  [ "${RAGDA_BENCH_FORCE:-0}" = "1" ] || exit 1
fi

echo "=== agda: cubical, whole library ($MODE, cap $CAP, -j1, timeout ${TIMEOUT}s)"
date -u +"start %Y-%m-%dT%H:%M:%SZ"
"$BENCH" run --workload cubical --subject agda --mode "$MODE" \
  --cap "$CAP" --timeout "$TIMEOUT" --log-dir "$LOGS" \
  --out "$OUT/agda-cubical-$MODE.json"
date -u +"end   %Y-%m-%dT%H:%M:%SZ"

echo "modules checked:"
grep -c 'Checking ' "$LOGS/cubical-agda-$MODE.log" || true
echo "RTS report:"
sed -n '1,12p' "$LOGS/cubical-agda-$MODE.rts" 2>/dev/null || echo "(none: the run did not reach RTS shutdown)"

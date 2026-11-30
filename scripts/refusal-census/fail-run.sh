#!/usr/bin/env bash
# Fail-suite census, in-scope cases only: why each test/Fail case does not score.
#
#   scripts/refusal-census/fail-run.sh [<label>]     # label defaults to fail-$(date +%F)
#   RANK_ONLY=<dir> scripts/refusal-census/fail-run.sh <label>   # re-rank a kept run
#
# Runs every Fail case exactly as the gate's sweep does (scripts/sweep-parallel.sh
# SUITES=fail census=1: the case's .flags, -i prim -i test -i test/Fail,
# --ignore-interfaces --no-write-interfaces, the CPU-time limit), keeping each
# case's whole output (CENSUS_LOG_DIR), then scores it the way scripts/score.sh
# does -- exit 42 AND golden_key(output) == golden_key(.err) -- and writes
# target/census/<label>.txt via fail-rank.pl:
#   * exit 86: FIRST-FIRE ranking by normalised first refusal (rank.pl's norm);
#   * exit 42 with the wrong name, grouped by (ragda key -> golden key);
#   * exit 0: wrong accepts unless the golden itself records ExitSuccess
#     (Issue2723, Issue4723, Issue5929);
#   * other exits (timeout 124, OOM-at-cap 137, signals).
# The run directory (metrics.tsv + logs/) is kept under target/census/<label>/.
#
# Memory: JOBS (default 3) x CASE_MEM (default 2600M) <= 8G of ragda.slice.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
label="${1:-fail-$(date +%F)}"
dir="$here/scripts/refusal-census"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
run="${RANK_ONLY:-}"
if [[ -z "$run" ]]; then
  run="$here/target/census/$label"
  rm -rf "$run"; mkdir -p "$run/logs"
  tmpout="$(mktemp -d "${TMPDIR:-/tmp}/fail-census-$label.XXXXXX")"
  JOBS="${JOBS:-3}" CASE_MEM="${CASE_MEM:-2600M}" SUITES=fail SWEEP_OUT="$tmpout" \
    SWEEP_ORDER_FROM=none census=1 CENSUS_LOG_DIR="$run/logs" \
    RAGDA_CPU_WEIGHT="${RAGDA_CPU_WEIGHT:-50}" \
    "$here/scripts/sweep-parallel.sh" "$label" >&2 || { echo "sweep failed" >&2; exit 1; }
  cp "$tmpout/$label.fail.metrics.tsv" "$run/metrics.tsv"
  rm -rf "$tmpout"
fi
mkdir -p "$here/target/census"
perl "$dir/fail-rank.pl" "$here/scripts/out-of-scope.tsv" "$run" "$agda/test/Fail" \
  > "$here/target/census/$label.txt"
head -60 "$here/target/census/$label.txt"

#!/usr/bin/env bash
# First-fire refusal census of test/Succeed, in-scope cases only.
#
#   scripts/refusal-census/run.sh [<label>]        # label defaults to succeed-$(date +%F)
#   RANK_ONLY=<metrics.tsv> scripts/refusal-census/run.sh <label>   # re-rank, no run
#
# Runs every Succeed case exactly as the gate's sweep does (scripts/sweep-parallel.sh
# with census=1, i.e. scripts/lib/sweep-case.sh: the case's .flags, the same -i
# paths, --ignore-interfaces --no-write-interfaces, a CPU-time limit), drops the
# cases scripts/out-of-scope.tsv lists, and writes
# target/census/<label>.txt via rank.pl:
#   * FIRST-FIRE ranking of exit-86 refusals by their normalised first message
#     (variable tails -- names, numbers, positions -- are normalised, never dropped);
#   * WRONG-REJECTS: Succeed cases exiting 42 (agda accepts these) with error tag;
#   * other non-zero exits (timeouts, signals, OOM at the per-case cap).
#
# Memory: JOBS (default 3) x CASE_MEM (default 2600M) <= 8G of ragda.slice.
# A case killed at that cap shows as exit 137; re-run it alone at 4G if needed.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
label="${1:-succeed-$(date +%F)}"
dir="$here/scripts/refusal-census"
metrics="${RANK_ONLY:-}"
if [[ -z "$metrics" ]]; then
  tmpout="$(mktemp -d "${TMPDIR:-/tmp}/refusal-census-$label.XXXXXX")"
  JOBS="${JOBS:-3}" CASE_MEM="${CASE_MEM:-2600M}" SUITES=succeed SWEEP_OUT="$tmpout" \
    SWEEP_ORDER_FROM=none census=1 RAGDA_CPU_WEIGHT="${RAGDA_CPU_WEIGHT:-50}" \
    "$here/scripts/sweep-parallel.sh" "$label" >&2 || { echo "sweep failed" >&2; exit 1; }
  mkdir -p "$here/target/census"
  metrics="$here/target/census/$label.succeed.metrics.tsv"
  cp "$tmpout/$label.succeed.metrics.tsv" "$metrics"
  rm -rf "$tmpout"
fi
mkdir -p "$here/target/census"
perl "$dir/rank.pl" "$here/scripts/out-of-scope.tsv" "$metrics" > "$here/target/census/$label.txt"
head -40 "$here/target/census/$label.txt"

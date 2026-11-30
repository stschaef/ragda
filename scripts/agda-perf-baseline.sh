#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The reference agda's CPU time and peak RSS on every Succeed corpus case:
# the denominator of the gate's PERF line.
#
#   scripts/agda-perf-baseline.sh [--cached-only]
#
# Writes target/sweep/agda.succeed.metrics.tsv,
#   exit<TAB>basename<TAB>cpu_s(user+sys)<TAB>peak_rss_kb<TAB>wall_s
# in sweep-corpora.sh's glob order.  Each case is the sweep's command line
# minus `-i .../lib/prim` (see scripts/lib/agda-perf-case.sh), run cold.
#
# Every result is cached in ~/.cache/ragda-agda-perf/ (AGDA_PERF_CACHE), keyed
# by the agda binary's sha256, the argv (with the case's .flags) and the
# CONTENTS of the case, its import closure and its .agda-lib files (see
# scripts/lib/agda-perf-keys): not by paths or mtimes, so every worktree and
# every gate finds the same entries.  So this runs agda
# once per case per agda binary, for every worktree; later runs only read the
# cache.  --cached-only never runs agda: cases not yet cached are left out.
#
# Memory: a first pass runs $JOBS (default 2) cases at a time, each in its own
# $CASE_MEM (default 6G) scope under ragda.slice (12G worst case); a case that
# hits that cap is re-run alone with 10G.  CPU limit $TIMEOUT s (default 120),
# wall limit 3x that; a timeout is reported as exit 124 and is not cached.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cached_only=0; [[ "${1:-}" == --cached-only ]] && cached_only=1
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-120}"
wall_s="${WALL_TIMEOUT:-$((3 * timeout_s))}"
jobs="${JOBS:-2}"
case_mem="${CASE_MEM:-6G}"
# Runs per case; CPU time and peak RSS are the per-case medians, so one run
# slowed by a busy machine (cache misses, frequency) does not set the number.
reps="${PERF_REPS:-3}"
timer="$here/scripts/lib/rusage"
cache="${AGDA_PERF_CACHE:-${XDG_CACHE_HOME:-$HOME/.cache}/ragda-agda-perf}"
# The real agda, never the caching shim (scripts/agda-cache/agda): its CPU
# time would be the cache's.
agda_bin="${AGDA_BIN:-}"
if [[ -z "$agda_bin" ]]; then
  while read -r c; do
    [[ "$(realpath "$c")" == */scripts/agda-cache/agda ]] && continue
    agda_bin="$(realpath "$c")"; break
  done < <(type -ap agda)
fi
[[ -x "$agda_bin" ]] || { echo "agda-perf-baseline: no agda found" >&2; exit 2; }
mkdir -p "$cache/bin"
memo="$cache/bin/$(stat -c '%n %s %Y' "$agda_bin" | sha256sum | cut -c1-64)"
if [[ ! -s "$memo" ]]; then sha256sum "$agda_bin" | cut -c1-64 > "$memo.$$" && mv "$memo.$$" "$memo"; fi
agda_sha="$(cat "$memo")"

out="$here/target/sweep"; mkdir -p "$out"
work="$(mktemp -d "${TMPDIR:-/tmp}/agda-perf.XXXXXX")"
trap 'rm -rf "$work"' EXIT
i=0
for f in "$agda/test/Succeed"/*.agda "$agda/test/Succeed"/*.lagda "$agda/test/Succeed"/*.lagda.*; do
  [[ -e "$f" ]] || continue
  b="${f##*/}"; stem="${b%%.*}"
  printf '%06d\t%s\n' "$i" "$f"; i=$((i + 1))
done > "$work/jobs.plain"
# One process computes every case's key (scripts/lib/agda-perf-keys).
"$here/scripts/lib/agda-perf-keys" "$agda_sha" "$timeout_s" "$reps" "$agda" < "$work/jobs.plain" > "$work/jobs"

if [[ $cached_only == 1 ]]; then
  # Lookups only, no process per case: this runs in every gate.
  while IFS=$'\t' read -r idx key f; do
    e="$cache/${key:0:2}/$key"
    [[ -f "$e" ]] && cp "$e" "$work/$idx"
  done < "$work/jobs"
else
  export agda_bin agda timeout_s wall_s case_mem timer work cache reps
  tr '\n' '\0' < "$work/jobs" | xargs -0 -P "$jobs" -n 1 "$here/scripts/lib/agda-perf-case.sh"
fi
# Cases that hit the per-case cap: once more, alone, with the full 10G.
if [[ $cached_only == 0 ]]; then
  for r in "$work"/[0-9]*; do
    [[ -f "$r" ]] || continue
    rc=$(cut -f1 "$r")
    if [[ "$rc" == 137 ]]; then
      idx="${r##*/}"
      line="$(grep -P "^$idx\t" "$work/jobs")"
      rm -f "$r"
      case_mem=10G "$here/scripts/lib/agda-perf-case.sh" "$line"
    fi
  done
fi
cat "$work"/[0-9]* 2>/dev/null > "$out/agda.succeed.metrics.tsv"
n=$(wc -l < "$out/agda.succeed.metrics.tsv")
echo "agda baseline: $n of $(wc -l < "$work/jobs") Succeed cases ($(awk -F'\t' '$1==0' "$out/agda.succeed.metrics.tsv" | wc -l) exit 0) -> $out/agda.succeed.metrics.tsv"

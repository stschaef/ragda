#!/usr/bin/env bash
# Paired A/B comparison of two ragda binaries: CPU, instructions, peak RSS,
# and exit codes, on a fixed sample of test/Succeed.
#
#   scripts/perf/ab.sh <binA> <binB> [<case-list>]
#
# Why: the gate's PERF line (scripts/perf-report.sh) times every case once
# while other agents compile on the box, so gate-to-gate CPU moves about +-20%
# with no code change and a real 10% regression is invisible.  Here both
# binaries run each case back to back, interleaved A,B,B,A,A,B,... K times
# each, so load drift hits both sides alike.
#
# Three measures, ratios B/A (below 1 = B faster/smaller):
#   instr-ratio  user-space instructions retired (scripts/perf/ab-measure,
#                perf_event_open).  Load-independent: an A/A run gives
#                1.0000 [0.9999,1.0001].  The sharpest regression detector,
#                blind to cache/allocator effects.
#   cpu-ratio    user+sys CPU (wait4 rusage), per case the median over reps of
#                the adjacent-pair ratio (see scripts/perf/ab-stats.pl for why).
#                Under the usual load an A/A interval is ~3-5% wide.
#   rss-ratio    peak RSS, per-side median.  A/A: [0.999,1.001].
# Each is a geomean over cases with a 95% percentile-bootstrap interval
# (resampling cases, fixed seed).  An interval that excludes 1.00 is a real
# difference; for CPU, trust it only if instr-ratio agrees in direction or the
# change is plausibly memory-bound.
#
# Cases: <case-list> (default scripts/perf/ab-cases.txt: 60 test/Succeed
# cases, stratified on t74's per-case CPU, see its header).  Each run is the
# gate sweep's command line exactly (scripts/lib/sweep-case.sh, suite
# "succeed"): from ~/agda,
#   ragda --ignore-interfaces --no-write-interfaces \
#     -i src/data/lib/prim -i test -i test/Succeed <case> <.flags words>
# under `timeout` + a `prlimit` CPU cap, each run with its own fresh empty
# RAGDA_IFACE_DIR, after WARMUP discarded runs per side.  Both binaries are
# copied to a private directory first, so a rebuild mid-run cannot mix two
# builds into one side.
#
# Memory: the whole run re-executes itself in ONE systemd-run scope under
# ragda.slice (MemoryMax=$CASE_MEM, default 4G, OOMPolicy=continue: a run
# killed by the cap reports exit 137 and the rest go on; CPUWeight=$RAGDA_CPU_WEIGHT,
# default 50; the gate passes its own).  Runs
# are sequential: at most one ragda is alive at a time.  Never point it at a
# whole library.
#
# Environment: K (runs per side per case, default 5), WARMUP (default 1),
# TIMEOUT (CPU s per run, default 20), CASE_MEM, AB_OUT (output dir, default
# target/ab/<timestamp>-<pid>), BOOT (bootstrap resamples, default 4000).
# Default run: ~2 minutes.
#
# Output, in $AB_OUT: runs.tsv (case side rep exit cpu_s rss_kb instructions)
# and cases.tsv (per case: medians, the three ratios, exit codes, flag).
# `perl scripts/perf/ab-stats.pl runs.tsv cases.tsv` re-summarises.  stdout:
#
#   AB cases=N k=K cpu-ratio=R [lo,hi] instr-ratio=R [lo,hi] rss-ratio=R [lo,hi]
#      slower>5%=n faster>5%=n instr-slower>1%=n exit-mismatch=n
#   AB-SIGN cpu: B slower in s/N, faster in f/N (two-sided sign-test p=..)
#   AB-WORST-CPU / AB-BEST-CPU / AB-WORST-INSTR / AB-WORST-RSS: case(ratio ..)
#   AB-EXIT-MISMATCH: case(A=x B=y) ...   (a BEHAVIOUR change, not perf: chase it)
#
# A case in AB-EXIT-MISMATCH did different work on each side (e.g. a refusal
# that became an accept), so it is left out of every aggregate (cases=N counts
# the rest) and shown only in cases.tsv.
#
# Exit status: 0, or 4 when any case's exit codes differ between A and B (or
# between runs of one side), 2 on bad arguments.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
binA="${1:?usage: $0 <binA> <binB> [<case-list>]}"
binB="${2:?usage: $0 <binA> <binB> [<case-list>]}"
list="${3:-$here/scripts/perf/ab-cases.txt}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
k="${K:-5}"; warm="${WARMUP:-1}"; timeout_s="${TIMEOUT:-20}"
case_mem="${CASE_MEM:-4G}"; boot="${BOOT:-4000}"
timer="$here/scripts/perf/ab-measure"

if [[ "${AB_INNER:-}" != 1 ]]; then
  for b in "$binA" "$binB"; do [[ -x "$b" ]] || { echo "ab: not executable: $b" >&2; exit 2; }; done
  [[ -f "$list" ]] || { echo "ab: no case list $list" >&2; exit 2; }
  out="${AB_OUT:-$here/target/ab/$(date +%Y%m%d-%H%M%S)-$$}"
  mkdir -p "$out"
  AB_INNER=1 AB_OUT="$out" exec systemd-run --user --scope -q --slice=ragda.slice \
    --unit="ab-$$-$RANDOM" -p MemoryMax="$case_mem" -p OOMPolicy=continue -p CPUWeight="${RAGDA_CPU_WEIGHT:-50}" -- \
    "$here/scripts/perf/ab.sh" "$(realpath "$binA")" "$(realpath "$binB")" "$(realpath "$list")"
fi

out="$AB_OUT"
work="$(mktemp -d "${TMPDIR:-/tmp}/ab.XXXXXX")"
trap 'rm -rf "$work"' EXIT
cp "$binA" "$work/A"; cp "$binB" "$work/B"
echo "ab: A=$binA ($(sha256sum < "$binA" | cut -c1-12))" >&2
echo "ab: B=$binB ($(sha256sum < "$binB" | cut -c1-12))" >&2

# Identical to scripts/lib/sweep-case.sh's case_flags.
case_flags() { # $1 = case base name (no extension)
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}

dir="$agda/test/Succeed"
runs="$out/runs.tsv"; : > "$runs"
one() { # $1 = side (A|B), $2 = case path, $3 = rep (0 = warm-up, not recorded)
  local side="$1" f="$2" rep="$3" m="$work/time" ifd rc u s rss wall base
  base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
  ifd="$(mktemp -d "$work/iface.XXXXXX")"
  rm -f "$m"
  # shellcheck disable=SC2046  # case_flags is word-split, as in the sweep
  ( cd "$agda" && RAGDA_IFACE_DIR="$ifd" "$timer" -o "$m" -- \
      timeout "$((3 * timeout_s))" prlimit --cpu="$timeout_s:$((timeout_s + 5))" -- "$work/$side" \
        --ignore-interfaces --no-write-interfaces \
        -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" \
        $([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries) $(case_flags "$base") ) >/dev/null 2>&1
  rc=$?
  rm -rf "$ifd"
  [[ $rc -eq 152 ]] && rc=124
  [[ $rep == 0 ]] && return
  if [[ -s "$m" ]]; then
    IFS=$'\t' read -r u s rss wall ins < <(tail -1 "$m")
    printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "${f##*/}" "$side" "$rep" "$rc" \
      "$(awk -v u="$u" -v s="$s" 'BEGIN { printf "%.6f", u + s }')" "$rss" "$ins" >> "$runs"
  else
    printf '%s\t%s\t%s\t%s\tNA\tNA\tNA\n' "${f##*/}" "$side" "$rep" "$rc" >> "$runs"
  fi
}

t0=$(date +%s); n=0
while IFS= read -r c; do
  c="${c%%#*}"; c="${c//[[:space:]]/}"; [[ -n "$c" ]] || continue
  f="$dir/$c"
  [[ -e "$f" ]] || { echo "ab: missing case $f" >&2; continue; }
  n=$((n + 1))
  for ((w = 0; w < warm; w++)); do one A "$f" 0; one B "$f" 0; done
  # A,B,B,A,A,B,...: each side goes first equally often (for even K).
  for ((i = 1; i <= k; i++)); do
    if ((i % 2)); then one A "$f" "$i"; one B "$f" "$i"; else one B "$f" "$i"; one A "$f" "$i"; fi
  done
done < "$list"
echo "ab: $n cases x $k runs x 2 sides in $(( $(date +%s) - t0 )) s; out $out" >&2

perl "$here/scripts/perf/ab-stats.pl" "$runs" "$out/cases.tsv" "$boot"

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `scripts/sweep-corpora.sh` + `scripts/sweep-fail-noprim.sh`, run with
# bounded parallelism, and with per-case CPU time and peak RSS recorded.
#
#   scripts/sweep-parallel.sh <label>
#
# Writes exactly the files the two sequential scripts write, with the same
# rows in the same order (the per-case results are reassembled in glob order):
#
#   target/sweep/<label>.fail.tsv          exit<TAB>basename   (with -i prim)
#   target/sweep/<label>.succeed.tsv       exit<TAB>basename   (with -i prim)
#   target/sweep/<label>.fail-noprim.tsv   exit<TAB>basename   (no -i prim)
#
# and beside each one a `.metrics.tsv` with
#
#   exit<TAB>basename<TAB>cpu_seconds(user+sys)<TAB>peak_rss_kb<TAB>wall_seconds
#
# measured by scripts/lib/rusage (wait4, microseconds) around the case.  CPU
# time, not wall time, is the number
# to compare: the machine is shared with other jobs and wall time is noisy.
#
# Memory: every case runs in its OWN `systemd-run --scope` under ragda.slice
# with MemoryMax=$CASE_MEM (default 4G), and at most $JOBS (default: CPUs - 2)
# run at once.  Admission is by memory, not by a fixed JOBS x CASE_MEM bound
# (scripts/lib/mempool.pl): a case starts only while ragda.slice -- which the
# other agents' builds and runs share -- has room for its estimate (its peak
# RSS in the last sweep x 1.25 + 32M; 512M for a case with no metrics), with
# the growth still to come of the running cases counted as taken.  Most cases
# peak well under 100M, so the CPUs bound the sweep, not the 4G cap.  The sequential
# scripts ran one case at a time inside one 6G scope; no case of the corpus
# is skipped (the old skip list of 8 was stale: all 8 finish in well under
# a second since 2026-09-12).  A case killed by the
# cap reports exit 137 (OOMPolicy=continue: only that case dies).  The
# sequential scripts had no per-case answer for this: their one scope was
# stopped, ending the whole sweep early.
#
# SUITES (default "fail succeed fail-noprim") picks columns; SWEEP_OUT moves
# the output directory; census=1 adds census.sh's first-blocker column to the
# metrics file (scripts/census.sh uses this).
#
# Timeouts: the sequential scripts use `timeout 20` (wall).  Here a case gets
# a CPU-time limit of $TIMEOUT seconds (default 20) and a wall limit of
# $WALL_TIMEOUT (default 3 x TIMEOUT); either is reported as exit 124, the
# code `timeout` gave sequentially.  A case that times out is run once more
# with $TIMEOUT_RETRY seconds of CPU (default 150; 0 = off), and its row is
# that run's (scripts/lib/sweep-case.sh says why: a timeout must not hide a
# verdict, and CPU time is not load-proof on a hyperthreaded box).  A case
# that ran for 20 s of wall time but under 20 s of CPU sequentially (because
# the box was busy) is the one kind of row that can differ, and the metrics
# file shows its CPU time.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label>}"
ragda="${RAGDA:-$here/target/release/ragda}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
# The corpus is the reference tree's, and so is the primitive library it was
# recorded against: the fail-noprim column (no `-i lib/prim`) reaches it
# through the data directory rather than the bundled 2.9.0 copy.
export Agda_datadir="$agda/src/data"
timeout_s="${TIMEOUT:-20}"
wall_s="${WALL_TIMEOUT:-$((3 * timeout_s))}"
retry_s="${TIMEOUT_RETRY:-150}"
jobs="${JOBS:-$(( $(nproc) > 3 ? $(nproc) - 2 : 1 ))}"
case_mem="${CASE_MEM:-4G}"
timer="$here/scripts/lib/rusage"
suites="${SUITES:-fail succeed fail-noprim}"
ragda="$(realpath "$ragda")"

out="${SWEEP_OUT:-$here/target/sweep}"; mkdir -p "$out"
work="$(mktemp -d "${TMPDIR:-/tmp}/sweep-par-$label.XXXXXX")"
trap 'rm -rf "$work"' EXIT


# One job line per case: <suite-tag> <index> <path>.  Glob order is the order
# the sequential scripts use; the index restores it when reassembling.
list() { # $1 = tag, $2 = corpus dir
  local i=0 f b stem
  for f in "$2"/*.agda "$2"/*.lagda "$2"/*.lagda.*; do
    [[ -e "$f" ]] || continue
    b="${f##*/}"; stem="${b%%.*}"
    printf '%s\t%06d\t%s\n' "$1" "$i" "$f"; i=$((i + 1))
  done
}
: > "$work/jobs"
for s in $suites; do
  case "$s" in
    fail|fail-noprim) list "$s" "$agda/test/Fail" >> "$work/jobs" ;;
    succeed)          list "$s" "$agda/test/Succeed" >> "$work/jobs" ;;
    *) echo "sweep-parallel: unknown suite $s" >&2; exit 2 ;;
  esac
  mkdir -p "$work/$s"
done

# Longest first, when an earlier run's metrics say which cases are slow: the
# tail of a parallel run is its slowest case started last.
prev="${SWEEP_ORDER_FROM:-}"
if [[ -z "$prev" ]]; then
  prev="$(ls -t "$out"/*.succeed.metrics.tsv 2>/dev/null | head -1)"
  [[ -n "$prev" ]] && prev="${prev%.succeed.metrics.tsv}"
fi
# The same metrics give each case's memory estimate for the pool: its last
# peak RSS x 1.25 + 32M (KB; 0 = the pool's default, 512M, for a new case).
awk -F'\t' -v P="${prev:-}" '
  BEGIN { split("fail succeed fail-noprim", S, " ")
          if (P != "") for (k in S) { f = P "." S[k] ".metrics.tsv"
            while ((getline l < f) > 0) { split(l, a, "\t"); t[S[k] "/" a[2]] = a[3]; r[S[k] "/" a[2]] = a[4] } } }
  { n = split($3, p, "/"); c = t[$1 "/" p[n]]; m = r[$1 "/" p[n]]
    est = (m ~ /^[0-9]+$/) ? int(m * 1.25) + 32768 : 0
    print (c == "" ? 0 : c) "\t" est "\t" $0 }' \
  "$work/jobs" | sort -t$'\t' -s -k1,1gr > "$work/jobs.est"
cut -f3- "$work/jobs.est" > "$work/jobs"

census="${census:-0}"
export ragda agda timeout_s wall_s retry_s case_mem timer work census
# The pool (scripts/lib/mempool.pl): at most $JOBS cases at once, and a case
# starts only while ragda.slice (all agents' work, not just this sweep's) has
# room for its estimate; see the header.  Each case keeps its own $CASE_MEM
# scope, named after the pool's MEMPOOL_UNIT so the pool can read its memory.
awk -F'\t' '{ printf "%s/%s\t%s\t1\t-\t%s\t%s\t%s\n", $3, $4, $2, $3, $4, $5 }' "$work/jobs.est" \
  | "$here/scripts/lib/mempool.pl" -j "$jobs" --max-est "$case_mem" --quiet \
      -- "$here/scripts/lib/sweep-case.sh"

# Fail closed.  Stale files for this label go first, so a sweep that dies
# early cannot leave an older complete tsv behind; the tsv is written only
# when every case has a result and no scope failed to start (exit 255 from
# sweep-case.sh); otherwise SWEEP-INCOMPLETE and exit 3.
bad=0
for s in $suites; do
  rm -f "$out/$label.$s.tsv" "$out/$label.$s.metrics.tsv"
  want=$(awk -F'\t' -v s="$s" '$1==s' "$work/jobs" | wc -l)
  got=$(find "$work/$s" -maxdepth 1 -name '[0-9]*' ! -name '*.*' | wc -l)
  noscope=$(cat "$work/$s"/[0-9]* 2>/dev/null | awk -F'\t' '$1==255' | wc -l)
  if [[ "$want" != "$got" || "$want" == 0 || "$noscope" != 0 ]]; then
    echo "SWEEP-INCOMPLETE $label.$s: $got results for $want cases, $noscope without a scope" >&2
    bad=1; continue
  fi
  # Reassembled in index (= glob) order.
  cat "$work/$s"/[0-9]* > "$out/$label.$s.metrics.tsv"
  cut -f1,2 "$out/$label.$s.metrics.tsv" > "$out/$label.$s.tsv"
done
[[ $bad == 0 ]] || exit 3

hist() {
  echo "--- $1 ($(wc -l < "$2") cases)"
  awk -F'\t' '{c[$1]++} END {for (e in c) printf "  exit %-4s %5d\n", e, c[e]}' "$2" \
    | sort -k2 -n
}
for s in $suites; do hist "$s" "$out/$label.$s.tsv"; done
if [[ " $suites " == *" fail "* ]]; then
  echo "--- the three *SpanningComment cases"
  grep -E 'SpanningComment' "$out/$label.fail.tsv" | sed 's/^/  exit /'
fi

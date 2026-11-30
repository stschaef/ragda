#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The full gate, fast: the same checks and the same output lines as the
# coordinator's sequential gate (gate2.sh), with
#   * reference-agda runs answered from a content-addressed cache
#     (scripts/agda-cache/agda, shared by every worktree in ~/.cache);
#   * the oracle loop run by the job pool scripts/lib/mempool.pl: at most
#     $ORACLE_JOBS at a time (default CPUs - 2), each started only while
#     ragda.slice has room for its estimate (its peak in the last gate,
#     target/gate/oracle-mem.tsv), longest first; each oracle in its own
#     $ORACLE_MEM scope (default 4G) with its own TMPDIR and RAGDA_IFACE_DIR
#     (scripts/lib/oracle-one.sh);
#   * both sweeps run by scripts/sweep-parallel.sh through the same pool,
#     $JOBS cases at a time (default CPUs - 2), each case in its own 4G scope,
#     and timed (CPU, peak RSS).
#
#   scripts/gate.sh <label> [<baseline-label>]
#
# Output lines, as gate2.sh:  TESTS passed N failed M / ORACLE-FAIL <script> /
# ORACLES-DONE (n) / FAIL-EXIT0: ... / SUCCEED-EXIT0: n / ALL-DONE
# and FAIL-TIMEOUT: <suite>/<case>... (Fail cases at 124 after the sweep's
# $TIMEOUT_RETRY re-run; any makes FAIL-TIMEOUT-GATE-FAILED, exit 1)
# and, new:
#   SUCCEED-LOST / SUCCEED-GAINED / FAIL-GAINED-EXIT0 / FAIL-LOST-EXIT0 against
#     <baseline-label> (target/sweep/<baseline>.{succeed,fail,fail-noprim}.tsv,
#     or $SWEEP_BASE_DIR/<baseline>.*.tsv), one line each with the cases named;
#   EXIT-MOVED: every case whose exit code changed, with before -> after;
#   PERF: ragda vs the reference agda on the Succeed cases both accept
#     (scripts/perf-report.sh), table in target/sweep/<label>.perf.tsv;
#   PERF-AB vs <baseline-label>: this gate's binary against the baseline
#     gate's, paired on 60 cases (scripts/perf/ab.sh; instructions retired,
#     CPU, peak RSS, each B/A with a 95% interval), then PERF-AB-WORST-INSTR
#     and PERF-AB-EXIT-MISMATCH.  The swept binary is kept as
#     target/gate/<label>.ragda (the newest 6 are kept); with no baseline
#     binary, PERF-AB-NO-BASELINE.  PERF-AB-REGRESSION (instr or rss interval
#     entirely above 1.02) is a flag for the coordinator, not a gate failure;
#     PERF-AB-FAILED means ab.sh gave no summary (also not a gate failure).
#     Full output in target/gate/<label>.ab.log and target/gate/<label>.ab/;
#     ab.sh runs beside the sweep (+~0 wall; its instruction counts do not
#     care about the load, its CPU ratios get noisier);
#   IFACE-PARITY: n rows, 0 FAIL, or IFACE-PARITY-GATE-FAILED (gate exits 1)
#     with IFACE-PARITY-ROW lines: scripts/iface-parity-oracle.sh, cold vs
#     interface-warm imports; its cubical cases run only with CUBICAL_ROOT
#     set to a scratch copy of ~/cubical (else IFACE-PARITY-CUBICAL-SKIPPED);
#   WARM-MISMATCH / WARM-TIMEOUT / WARM-ACCEPTS-COLD-REJECT / WARM-SWEEP:
#     scripts/warm-sweep.sh, cold vs interface-warm over the multi-module
#     Succeed/Fail cases (after the sweeps); a WARM-ACCEPTS-COLD-REJECT row
#     or an incomplete run prints WARM-SWEEP-GATE-FAILED and the gate exits 1;
#   ORACLE-ROWS-WRONG-ACCEPT / ORACLE-ROWS-NEW-NONPASS / ORACLE-ROWS-FIXED /
#     ORACLE-ROWS-NO-BASELINE / ORACLE-ROWS-GATE-FAILED: every oracle's
#     non-PASS rows against <baseline-label>'s (scripts/lib/oracle-rows.sh),
#     outputs kept in target/sweep/<label>.oracles/.  ORACLE-ROWS-GATE-FAILED
#     (a WRONG-ACCEPT row, a new non-PASS row, or no saved baseline outputs)
#     makes the gate exit 1.
#
# Memory: every heavy step runs under ragda.slice, and each step first waits
# for >= 10G free.  The oracle and sweep pools admit a job only while the
# slice's used memory (every agent's, page cache excluded) plus the growth
# still expected of the running jobs stays under MEMPOOL_BUDGET (default 14G,
# below the slice's 16G MemoryHigh and 18G MemoryMax) and MemAvailable stays
# above MEMPOOL_FLOOR (default 4G); see scripts/lib/mempool.pl.
# Stage wall times go to target/gate/<label>.times.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [<baseline-label>]}"
base="${2:-}"
cd "$here"
. "$here/scripts/lib/agda-cache.sh"
mkdir -p target/gate target/sweep
times="target/gate/$label.times"; : > "$times"
waitmem() { while [ "$(free -g | awk '/^Mem:/{print $7}')" -lt 10 ]; do echo "waiting for memory ($(free -g | awk '/^Mem:/{print $7}')G avail)"; sleep 120; done; }
# CPU priority within ragda.slice (agents' builds have the default 100): every
# scope this gate starts, and the per-case scopes the sweep and oracle helpers
# start, pass -p CPUWeight=$RAGDA_CPU_WEIGHT.
export RAGDA_CPU_WEIGHT="${RAGDA_CPU_WEIGHT:-1000}"
cap() { systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=$1 -p CPUWeight="$RAGDA_CPU_WEIGHT" -- "${@:2}"; }
t0=0; st() { t0=$(date +%s); }
en() { printf '%s\t%d\n' "$1" "$(( $(date +%s) - t0 ))" >> "$times"; }
export CARGO_BUILD_JOBS="${CARGO_BUILD_JOBS:-4}"
# GATE_STAGES (default: all four) runs a subset, e.g. GATE_STAGES=oracles to
# re-run only the oracle loop.  Without "sweeps" the gate stops after the
# oracles: FAIL-EXIT0 is never printed from sweep files it did not write.
stages=" ${GATE_STAGES:-build tests oracles sweeps} "
want() { [[ "$stages" == *" $1 "* ]]; }

# GATE_CARGO_JOBS (default 8): the gate's compiles get twice the jobs an
# agent's do.  Measured peak at 8 jobs: 3.8G for the test compile (cap 8G).
# A compile that fails at 8 jobs is retried once at 4 before it counts, so a
# memory squeeze is not reported as a broken build.
gjobs="${GATE_CARGO_JOBS:-8}"

if want build; then
waitmem; st
if ! cap 6G env CARGO_BUILD_JOBS="$gjobs" cargo build --release -q -p agda-cli >target/build.log 2>&1 \
   && ! cap 6G env CARGO_BUILD_JOBS=4 cargo build --release -q -p agda-cli >target/build.log 2>&1; then
  grep -E "^error" -A6 target/build.log | head -20; echo "BUILD-FAILED"; echo ALL-DONE; exit 1
fi
en build
fi

if want tests; then
waitmem; st
# cargo-nextest runs the test binaries side by side (cargo test runs them one
# after another: interface_files 23 s, agda_syntax 21 s, agda_tc 15 s in a
# row); the doc-tests, which nextest does not run, go through
# `cargo test --doc`.  Same tests, same outcomes: the (name, ok|ignored) list
# of all 2820 was checked identical to cargo test's.  Without cargo-nextest,
# plain cargo test as before.
tlog="target/gate/$label.tests.log"
if cargo nextest --version >/dev/null 2>&1; then
  run_tests() { # $1 = jobs
    cap 8G env CARGO_BUILD_JOBS="$1" cargo nextest run --release --workspace --no-fail-fast \
      --hide-progress-bar --status-level fail --final-status-level fail > "$tlog" 2>&1
    cap 8G env CARGO_BUILD_JOBS="$1" cargo test --release -q --workspace --doc >> "$tlog" 2>&1
  }
  run_tests "$gjobs"
  grep -qE '^ +Summary .* tests run' "$tlog" || run_tests 4
  grep -E '^ +(FAIL|SIGSEGV|SIGABRT|SIGKILL|TIMEOUT) |^error|Killed|Failed to start' "$tlog" | head -40
  awk '/^ +Summary .* tests run/ { for (i = 2; i <= NF; i++) { if ($i ~ /^passed/) p += $(i-1); if ($i ~ /^failed/) f += $(i-1) } s = 1 }
       /^test result/ { p += $4; f += $6; d = 1 }
       END { print "TESTS passed", p + 0, "failed", f + 0
             if (!s || !d) print "TESTS-INCOMPLETE: no " (s ? "doc-test" : "nextest") " results (build failed or scope killed)" }' "$tlog" \
    | tee "target/gate/$label.tests.summary"
else
  cap 8G cargo test --release -q --workspace 2>&1 | grep -E "^test result|panicked|^error|Killed|Failed to start" \
    | awk '/^test result/{p+=$4;f+=$6;next}{print}END{print "TESTS passed",p+0,"failed",f+0; if (p == 0) print "TESTS-INCOMPLETE: no test results (build failed or scope killed)"}' \
    | tee "target/gate/$label.tests.summary"
fi
# A failed or incomplete test run fails the gate (exit 1), like an oracle-row
# regression; it is never just a line to be noticed.
if ! grep -qE '^TESTS passed [0-9]+ failed 0$' "target/gate/$label.tests.summary" \
   || grep -q '^TESTS-INCOMPLETE' "target/gate/$label.tests.summary"; then
  echo "TESTS-GATE-FAILED: see target/gate/$label.tests.log"
  rows_rc=1
fi
en tests
fi

rows_rc=${rows_rc:-0}
if want oracles; then
# Oracles: longest first (by the last gate's times), ORACLE_JOBS at a time.
waitmem; st
od="target/gate/$label.oracles"; rm -rf "$od"; mkdir -p "$od"
ot="target/gate/oracle-times.tsv"; touch "$ot"
# Each oracle's peak memory in the last gate (scripts/lib/mempool.pl --peaks),
# as the pool's estimate for it: peak x 1.5 + 128M, at least 512M (an oracle
# that starts its own scopes, e.g. via the agda cache, has memory the pool
# cannot attribute to it; the slice total still counts it); 0 (the default,
# 1536M) for an oracle not seen before.
om="target/gate/oracle-mem.tsv"; touch "$om"
n=0; for s in scripts/*-oracle.sh; do n=$((n + 1)); done
for s in scripts/*-oracle.sh; do
  printf '%s\t%s\t%s\n' "$(awk -F'\t' -v s="$s" '$1==s{t=$2}END{print t+0}' "$ot")" "$s" \
    "$(awk -F'\t' -v s="$s" '$1==s && $2 ~ /^[0-9]+$/ {e=int($2 * 1.5) + 131072; if (e < 524288) e = 524288}END{print e+0}' "$om")"
done | sort -t$'\t' -k1,1nr | awk -F'\t' '{ printf "%s\t%s\t1\t-\t%s\n", $2, $3, $2 }' \
  | "$here/scripts/lib/mempool.pl" -j "${ORACLE_JOBS:-$(( $(nproc) > 3 ? $(nproc) - 2 : 1 ))}" \
      --default-est 1536M --max-est "${ORACLE_MEM:-4G}" --peaks "$od/mem.tsv" \
      -- "$here/scripts/lib/oracle-one.sh" "$od"
cut -f1,2 "$od/mem.tsv" > "$om"
for s in scripts/*-oracle.sh; do
  nm="$(basename "$s" .sh)"
  rc="$(cat "$od/$nm.rc" 2>/dev/null || echo missing)"
  [[ "$rc" == 0 ]] || echo "ORACLE-FAIL $s"
  printf '%s\t%s\n' "$s" "$(cat "$od/$nm.ms" 2>/dev/null || echo 0)"
done > "$od/times.tsv.tmp"
grep -v '^ORACLE-FAIL' "$od/times.tsv.tmp" > "$ot"
# Fail closed: an oracle that exits non-zero (a MISMATCH/WRONG-ACCEPT row, or
# one killed before its last row, e.g. by its memory cap) fails the gate.  A
# killed oracle's truncated output can otherwise read as rows "fixed".
if grep '^ORACLE-FAIL' "$od/times.tsv.tmp"; then
  echo "ORACLE-FAIL-GATE-FAILED: an oracle exited non-zero"; rows_rc=1
fi
rm -f "$od/times.tsv.tmp"
echo "ORACLES-DONE ($n)"
# Interface-import parity (scripts/iface-parity-oracle.sh): a module's verdict
# must not depend on whether its imports came from interface files, which
# the --ignore-interfaces sweeps never see.  Its FAIL(warm)/FAIL(write)/FAIL(importable) rows
# are not status words to oracle-rows.sh, so they are checked here, fail
# closed: the oracle's own summary must be present (the output directory was
# emptied above, so it is this run's), name as many rows as the case list
# has cases (counted here independently), with no FAIL row and exit 0.
# Otherwise IFACE-PARITY-GATE-FAILED, and the gate exits 1.
ip="$od/iface-parity-oracle"
ip_want=$(grep -v '^\s*#' scripts/iface-import-parity/cases.txt | grep -v '^\s*$' \
          | { if [[ -n "${CUBICAL_ROOT:-}" ]]; then cat; else grep -v '^cubical:'; fi; } | wc -l)
ip_sum=$(grep -m1 '^iface-parity: rows=' "$ip.out" 2>/dev/null)
grep -q '^note: cubical cases skipped' "$ip.out" 2>/dev/null \
  && echo "IFACE-PARITY-CUBICAL-SKIPPED: set CUBICAL_ROOT to a scratch copy of ~/cubical"
if [[ "$(cat "$ip.rc" 2>/dev/null)" == 0 && "$ip_sum" == "iface-parity: rows=$ip_want want=$ip_want fail=0" && $ip_want -gt 0 ]]; then
  echo "IFACE-PARITY: $ip_want rows, 0 FAIL"
else
  grep -E '^FAIL\(|^BAD-CASE |^  ---' "$ip.out" 2>/dev/null | sed 's/^/IFACE-PARITY-ROW: /'
  echo "IFACE-PARITY-GATE-FAILED: rc=$(cat "$ip.rc" 2>/dev/null || echo missing) summary='${ip_sum:-none}' want=$ip_want (see $ip.out)"
  rows_rc=1
fi
en oracles
# Oracle rows (scripts/lib/oracle-rows.sh): an oracle that exits 0 can still
# have a NEW over-reject, since documented over-rejects do not fail it.  The
# normalised outputs are kept in target/sweep/<label>.oracles/ as the
# baseline of later gates; their non-PASS rows are diffed against
# <baseline-label>'s (ORACLE-ROWS-NEW-NONPASS / ORACLE-ROWS-FIXED, or
# ORACLE-ROWS-NO-BASELINE), and a WRONG-ACCEPT row is reported with or without
# a baseline.  Any of those failures prints ORACLE-ROWS-GATE-FAILED and makes
# the gate exit 1.
"$here/scripts/lib/oracle-rows.sh" normalise "$od" "target/sweep/$label.oracles"
"$here/scripts/lib/oracle-rows.sh" diff "target/sweep/$label.oracles" \
  ${base:+"${SWEEP_BASE_DIR:-$here/target/sweep}/$base.oracles"} || rows_rc=1
fi

want sweeps || { echo ALL-DONE; exit "$rows_rc"; }
waitmem; st
# Fail closed: no clean FAIL-EXIT0 unless every sweep file is complete and
# was written by THIS run.  Stale files for the label are removed first;
# sweep-parallel.sh itself refuses to write a short tsv (exit 3); and the row
# counts are checked here against the corpus, counted independently.
rm -f target/sweep/"$label".{fail,succeed,fail-noprim}{,.metrics}.tsv
# The A/B against the baseline gate's binary (scripts/perf/ab.sh), started
# beside the sweep and collected after it.  The binary saved is the one the
# sweep runs (a copy: a later build must not change a baseline).  Stale
# output for the label goes first, so a summary is always this run's.
rm -rf "target/gate/$label.ragda" "target/gate/$label.ab" "target/gate/$label.ab.log"
cp target/release/ragda "target/gate/$label.ragda"
ab_pid=
if [[ -n "$base" && "$base" != "$label" && -x "target/gate/$base.ragda" ]]; then
  CASE_MEM=2G AB_OUT="$here/target/gate/$label.ab" \
    scripts/perf/ab.sh "target/gate/$base.ragda" "target/gate/$label.ragda" \
    > "target/gate/$label.ab.log" 2>&1 &
  ab_pid=$!
fi
sweep_t0=$(date +%s)
scripts/sweep-parallel.sh "$label" > "target/sweep-$label-parallel.log" 2>&1; sweep_rc=$?
en sweeps
st
if [[ -n "$ab_pid" ]]; then wait "$ab_pid"; fi
en ab-wait
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
corpus_count() { local f b n=0; for f in "$1"/*.agda "$1"/*.lagda "$1"/*.lagda.*; do
  [[ -e "$f" ]] || continue; b="${f##*/}"; n=$((n + 1)); done; echo $n; }
nfail=$(corpus_count "$agda_repo/test/Fail"); nsucc=$(corpus_count "$agda_repo/test/Succeed")
sweep_ok=1
[[ $sweep_rc == 0 ]] || { echo "SWEEP-FAILED exit $sweep_rc (see target/sweep-$label-parallel.log)"; sweep_ok=0; }
for x in fail:$nfail fail-noprim:$nfail succeed:$nsucc; do
  f="target/sweep/$label.${x%%:*}.tsv"
  rows=$(wc -l < "$f" 2>/dev/null || echo 0)
  if [[ ! -f "$f" || $(stat -c %Y "$f") -lt $sweep_t0 || "$rows" != "${x##*:}" || "${x##*:}" == 0 ]]; then
    echo "SWEEP-INCOMPLETE $f has $rows rows, want ${x##*:} (fresh since $sweep_t0)"; sweep_ok=0
  fi
done
if [[ $sweep_ok != 1 ]]; then echo ALL-DONE; exit 1; fi

echo "FAIL-EXIT0:"; awk -F'\t' '$1==0{print $2}' target/sweep/$label.fail.tsv target/sweep/$label.fail-noprim.tsv | sort | uniq -c
# Fail closed on wrong accepts: a Fail case may exit 0 only if agda 2.9.0
# itself accepts it (docs: the allowed set).  Anything else is a WRONG ACCEPT.
fail_exit0_allowed='^(Issue2723|Issue4723|Issue5929)\.agda$'
fwa=$(awk -F'\t' '$1==0{print $2}' target/sweep/$label.fail.tsv target/sweep/$label.fail-noprim.tsv \
      | sort -u | grep -Ev "$fail_exit0_allowed" | tr '\n' ' ')
if [[ -n "$fwa" ]]; then echo "FAIL-EXIT0-WRONG-ACCEPT-GATE-FAILED: $fwa"; rows_rc=1; fi
echo "SUCCEED-EXIT0: $(awk -F'\t' '$1==0' target/sweep/$label.succeed.tsv | wc -l)"
# A Fail case that times out has no verdict, and might be a wrong accept the
# 124 conceals.  sweep-case.sh already re-ran it with $TIMEOUT_RETRY (150 s)
# of CPU, so a 124 here is a case that needs more than that: fail closed.
ftmo=$(awk -F'\t' '$1==124{print FILENAME ":" $2}' target/sweep/$label.fail.tsv target/sweep/$label.fail-noprim.tsv \
       | sed 's|target/sweep/[^.]*\.||; s|\.tsv:|/|' | tr '\n' ' ')
echo "FAIL-TIMEOUT: $ftmo"
if [[ -n "$ftmo" ]]; then echo "FAIL-TIMEOUT-GATE-FAILED: a Fail case without a verdict after the retry"; rows_rc=1; fi

# The warm sweep (scripts/warm-sweep.sh): the ~690 multi-module Succeed/Fail
# cases, checked cold (writing interfaces into a fresh cache) and then warm
# (imports read back from them).  The sweeps above use --ignore-interfaces,
# so this is the one place the gate sees interface fidelity on the corpus.
# Informational (WARM-MISMATCH / WARM-TIMEOUT lines), except that a case
# warm accepts and cold rejects (WARM-ACCEPTS-COLD-REJECT: the direction that
# can be a wrong accept) or an incomplete run fails the gate.  ~1.5 min.
waitmem; st
"$here/scripts/warm-sweep.sh" "$label" > "target/gate/$label.warm.log" 2>&1; warm_rc=$?
grep -E '^WARM-' "target/gate/$label.warm.log"
if [[ $warm_rc != 0 ]] || ! grep -q '^WARM-SWEEP cases=[1-9]' "target/gate/$label.warm.log"; then
  echo "WARM-SWEEP-GATE-FAILED: exit $warm_rc (see target/gate/$label.warm.log)"
  rows_rc=1
fi
en warm-sweep

if [[ -n "$base" ]]; then
  bdir="${SWEEP_BASE_DIR:-$here/target/sweep}"
  # names() <tsv> <exit-0?>: case names whose exit is (==0 | !=0)
  for s in succeed fail fail-noprim; do
    bf="$bdir/$base.$s.tsv"; af="target/sweep/$label.$s.tsv"
    if [[ ! -f "$bf" ]]; then echo "BASELINE-MISSING $bf"; continue; fi
    awk -F'\t' -v S="$s" -v BF="$bf" '
      BEGIN { while ((getline l < BF) > 0) { split(l, a, "\t"); b[a[2]] = a[1] } }
      { if (!($2 in b)) { if ($1 == 0) gain = gain " " $2 " (new)"; next }
        if (b[$2] == 0 && $1 != 0) lost = lost " " $2 "(" $1 ")"
        if (b[$2] != 0 && $1 == 0) gain = gain " " $2 "(" b[$2] ")"
        if (b[$2] != $1) moved = moved " " $2 ":" b[$2] "->" $1 }
      END { up = (S == "succeed") ? "SUCCEED" : (S == "fail" ? "FAIL" : "FAIL-NOPRIM")
            if (S == "succeed") { print up "-LOST:" lost; print up "-GAINED:" gain }
            else { print up "-GAINED-EXIT0:" gain; print up "-LOST-EXIT0:" lost }
            print up "-EXIT-MOVED:" moved }' "$af"
  done
fi

st
"$here/scripts/perf-report.sh" "$label" 2>&1 | grep -E '^PERF'
en perf

# PERF-AB (started beside the sweep, collected above).  Fail closed: a
# summary is reported only from this run's log, and only with every field.
if [[ -z "$ab_pid" ]]; then
  echo "PERF-AB-NO-BASELINE${base:+: no target/gate/$base.ragda}"
else
  abl="target/gate/$label.ab.log"
  sum=$(grep -m1 '^AB cases=' "$abl" 2>/dev/null)
  if [[ "$sum" =~ cases=([0-9]+).*cpu-ratio=([0-9.]+)\ (\[[0-9.]+,[0-9.]+\]).*instr-ratio=([0-9.]+)\ (\[([0-9.]+),[0-9.]+\]).*rss-ratio=([0-9.]+)\ (\[([0-9.]+),[0-9.]+\]).*slower.5%=([0-9]+).*exit-mismatch=([0-9]+) ]] \
     && (( BASH_REMATCH[1] > 0 )); then
    m=("${BASH_REMATCH[@]}")
    echo "PERF-AB vs $base: cases=${m[1]} instr-ratio=${m[4]} ${m[5]} cpu-ratio=${m[2]} ${m[3]} rss-ratio=${m[7]} ${m[8]} slower>5%=${m[10]} exit-mismatch=${m[11]}"
    sed -n 's/^AB-WORST-INSTR:/PERF-AB-WORST-INSTR:/p' "$abl"
    echo "PERF-AB-EXIT-MISMATCH:$(sed -n 's/^AB-EXIT-MISMATCH://p' "$abl")"
    awk -v i="${m[6]}" -v r="${m[9]}" 'BEGIN { if (i > 1.02 || r > 1.02)
      printf "PERF-AB-REGRESSION: interval lower bound above 1.02 (instr %s, rss %s)\n", i, r }'
  else
    echo "PERF-AB-FAILED: no complete summary in $abl"
  fi
fi
# The newest 6 gate binaries are kept (this one included).
ls -t target/gate/*.ragda 2>/dev/null | tail -n +7 | while IFS= read -r f; do rm -f -- "$f"; done
echo ALL-DONE
exit "$rows_rc"

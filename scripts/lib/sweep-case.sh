#!/usr/bin/env bash
# One case of scripts/sweep-parallel.sh.  Not meant to be run by hand.
#
#   sweep-case.sh "<suite-tag><TAB><index><TAB><path>"
#
# Environment (exported by sweep-parallel.sh): ragda agda timeout_s wall_s
# case_mem timer work.  Writes one line
#   exit<TAB>basename<TAB>cpu_s<TAB>peak_rss_kb<TAB>wall_s
# to $work/<suite-tag>/<index>.
#
# The ragda command line is sweep-corpora.sh's (fail, succeed) or
# sweep-fail-noprim.sh's (fail-noprim), character for character.
set -uo pipefail
IFS=$'\t' read -r tag idx f <<< "$1"

# Identical to sweep-corpora.sh's case_flags.
case_flags() { # $1 = case base name (no extension)
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}

b="${f##*/}"
dir="${f%/*}"
base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
case "$tag" in
  fail-noprim) incs=(-i "$agda/test" -i "$dir") ;;
  *)           incs=(-i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir") ;;
esac
m="$work/$tag/$idx.time"
# census mode (scripts/census.sh) keeps the output to classify the first blocker.
log=/dev/null; [[ "${census:-0}" == 1 ]] && log="$work/$tag/$idx.log"
# Outermost to innermost: own memory-capped scope in ragda.slice; lib/rusage
# (rusage of everything below it); the wall backstop; the CPU limit; ragda.
# The scope gets an explicit unique name: systemd-run's default
# (run-p<pid>-i<n>) once collided with a stale unit ("was already loaded"),
# which ended gate2's whole sweep.  If the scope still fails to start, rusage
# never ran and left no record, which no real outcome of the case does (an OOM
# kills ragda only, OOMPolicy=continue); retry then, and report exit 255 after
# three attempts rather than invent an exit code.
run_case() { # $1 = CPU limit (s), $2 = wall limit (s); sets rc
  local attempt
  for attempt in 1 2 3; do
    rm -f "$m"
    # The library flag is upstream's own runner's: `--no-libraries`
    # (test/Succeed/Tests.hs:174-176, test/Fail/Tests.hs:80), except
    # `--no-default-libraries` for Succeed/Issue481.  It goes after the file
    # and before the case's .flags, as runAgdaWithOptions appends them.  Every
    # corpus runner in scripts/ (sweep-corpora, sweep-fail-noprim, warm-sweep,
    # perf/ab, agda-perf-case and -keys, score.sh) passes the same flag.
    # shellcheck disable=SC2046  # case_flags is word-split, as sequentially
    ( cd "$agda" && systemd-run --user --scope -q --slice=ragda.slice \
        --unit="${MEMPOOL_UNIT:-sweep-$tag-$idx-$$}-$attempt-$RANDOM" \
        -p MemoryMax="$case_mem" -p OOMPolicy=continue ${RAGDA_CPU_WEIGHT:+-p CPUWeight=$RAGDA_CPU_WEIGHT} -- \
        "$timer" -o "$m" -- \
        timeout "$2" prlimit --cpu="$1:$(($1 + 5))" -- "$ragda" \
          --ignore-interfaces --no-write-interfaces \
          "${incs[@]}" "$f" $([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries) $(case_flags "$base") ) >"$log" 2>&1
    rc=$?
    [[ -s "$m" ]] && break
    echo "sweep-case: $tag/$b: no scope (attempt $attempt, rc $rc)" >&2
    rc=255
    sleep 1
  done
  # SIGXCPU (128+24) is this runner's timeout; `timeout` said 124 for it.
  [[ $rc -eq 152 ]] && rc=124
}
run_case "$timeout_s" "$wall_s"
# A timeout is re-run once with the larger allowance $retry_s (CPU s, default
# 150; wall 3x; 0 = no retry), and the case's row is that run's.  Two reasons:
#   * a timeout must never hide a verdict.  A Fail case that would exit 0
#     given more time is a wrong accept the 124 conceals, and FAIL-EXIT0 only
#     counts exit 0.  TerminationFailureSlowerWithHigherCutoff always timed
#     out at 20 s; it needs ~35 s of CPU (agda: 4 s) and then rejects with
#     [TerminationIssue], which is now what the sweep sees;
#   * a case near the limit flips with load: CPU time is not load-proof on
#     this box (6 cores, 12 hyperthreads; a busy sibling bills ~1.3-1.5x).
#     NonTerminatingClauseInDefByCopatterns (Succeed, 86) measured 11.7-17.6 s
#     across gates.
# A case still at 124 after the retry is a real non-answer; the gate reports
# every Fail case at 124 (FAIL-TIMEOUT) and fails on a new one.
if [[ $rc -eq 124 && "${retry_s:-150}" -gt "$timeout_s" ]]; then
  echo "sweep-case: $tag/$b: timeout at ${timeout_s}s CPU; retried with ${retry_s:-150}s" >&2
  run_case "${retry_s:-150}" "$((3 * ${retry_s:-150}))"
fi
if [[ -s "$m" ]]; then
  IFS=$'\t' read -r u s rss wall < <(tail -1 "$m")
  cpu=$(awk -v u="$u" -v s="$s" 'BEGIN { printf "%.3f", u + s }')
else
  cpu=NA rss=NA wall=NA
fi
row=$(printf '%s\t%s\t%s\t%s\t%s' "$rc" "$b" "$cpu" "$rss" "$wall")
if [[ "${census:-0}" == 1 ]]; then
  # census.sh's classification, verbatim; appended as a sixth column.
  o=$(cat "$log")
  # CENSUS_LOG_DIR (scripts/refusal-census/fail-run.sh): keep the whole
  # output, to score the error name against the golden afterwards.
  [[ -n "${CENSUS_LOG_DIR:-}" ]] && cp "$log" "$CENSUS_LOG_DIR/$tag.$b.log"
  rm -f "$log"
  case $rc in
    0)  why=ok ;;
    86) why=$(printf '%s' "$o" | grep -m1 -oE 'unimplemented: [^:]+: .*' | head -1); why=${why:-unimplemented: ?} ;;
    42) why=$(printf '%s' "$o" | grep -m1 -oE '\[[A-Za-z]+\]' | head -1); why="error ${why:-[?]}" ;;
    124) why=timeout ;;
    *)  why="exit $rc" ;;
  esac
  row="$row	$why"
fi
printf '%s\n' "$row" > "$work/$tag/$idx"
rm -f "$m"

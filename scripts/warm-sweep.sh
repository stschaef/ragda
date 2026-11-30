#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Warm-vs-cold over the multi-module test/Succeed and test/Fail cases.
#
#   scripts/warm-sweep.sh <label>
#
# A case is multi-module when it imports a module whose source is a sibling
# test module: <case dir>/<A/B>.agda or test/<A/B>.agda (test/Common, ...),
# i.e. anything on the sweep's include path other than the primitive library.
# For each, in its own fresh interface cache:
#
#   cold   default mode, -v1: everything checked from source, and an image
#          written for every module of the cone that certifies;
#   warm   the file's own image deleted, then the same command again: the
#          imports now come out of their images.
#
# The command line is scripts/lib/sweep-case.sh's (cwd ~/agda; -i prim -i test
# -i <dir>; the case's .flags; CPU limit $TIMEOUT, default 20 s), minus
# --ignore-interfaces --no-write-interfaces.  Each run in its own
# MemoryMax=$CASE_MEM (default 4G) scope under ragda.slice, $JOBS (default CPUs - 2)
# cases at a time.
#
# Writes target/sweep/<label>.warm.tsv:
#   suite<TAB>case<TAB>cold_exit<TAB>cold_tag<TAB>warm_exit<TAB>warm_tag<TAB>loaded
# where *_tag is the first `[ErrorName]` of a 42 (else -) and loaded counts
# the warm run's `loaded from` trace lines, and prints
#   WARM-MISMATCH <suite>/<case> cold=<exit>[tag] warm=<exit>[tag]
#       one per case whose exit or 42-tag differs (timeouts on either side
#       (124) are reported as WARM-TIMEOUT instead: CPU noise, not verdicts);
#   WARM-ACCEPTS-COLD-REJECT <suite>/<case> ...
#       the subset with warm 0 and cold non-0 (non-timeout): the direction
#       that could be a wrong accept;
#   WARM-SWEEP cases=<n> mismatch=<m> warm-accepts-cold-reject=<k>
# Exit 0 iff every case has a row and k = 0 (mismatches in the other
# direction are informational: over-rejects, not soundness).  Fail closed:
# a short run (a case with no row) exits 3 and writes no tsv.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label>}"
ragda="$(realpath "${RAGDA:-$here/target/release/ragda}")"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
out="${SWEEP_OUT:-$here/target/sweep}"; mkdir -p "$out"
work="$(mktemp -d "${TMPDIR:-/tmp}/warm-sweep-$label.XXXXXX")"
trap 'rm -rf "$work"' EXIT
tsv="$out/$label.warm.tsv"; rm -f "$tsv"
export ragda agda work
export timeout_s="${TIMEOUT:-20}" case_mem="${CASE_MEM:-4G}"

# Case discovery: an `import M` line whose M resolves to a file under the
# case's directory or test/.
multi() { # $1 = file; exit 0 iff it imports a sibling test module
  local f=$1 dir=${1%/*} m p
  while IFS= read -r m; do
    p=${m//./\/}
    for r in "$dir" "$agda/test"; do
      for e in agda lagda lagda.md lagda.tex lagda.rst lagda.org; do
        [[ -f "$r/$p.$e" ]] && return 0
      done
    done
  done < <(grep -oE "^[[:space:]]*(open[[:space:]]+)?import[[:space:]]+[^[:space:](){};]+" "$f" \
           | awk '{print $NF}' | sort -u)
  return 1
}
: > "$work/jobs"
for s in Succeed Fail; do
  for f in "$agda/test/$s"/*.agda "$agda/test/$s"/*.lagda "$agda/test/$s"/*.lagda.*; do
    [[ -e "$f" ]] || continue
    multi "$f" && printf '%s\t%s\n' "$s" "$f" >> "$work/jobs"
  done
done
n=$(wc -l < "$work/jobs")
[[ $n -gt 0 ]] || { echo "WARM-SWEEP-INCOMPLETE: no cases found under $agda/test"; exit 3; }
# WARM_LIST=1: print the case list and stop.  WARM_ONLY=<regex>: keep only the
# cases whose "<suite>/<file>" matches (for re-running a mismatch).
if [[ -n "${WARM_ONLY:-}" ]]; then
  awk -F'\t' -v R="$WARM_ONLY" '{ n = split($2, p, "/"); if (($1 "/" p[n]) ~ R) print }' "$work/jobs" > "$work/jobs.f"
  mv "$work/jobs.f" "$work/jobs"; n=$(wc -l < "$work/jobs")
fi
[[ -n "${WARM_LIST:-}" ]] && { cat "$work/jobs"; exit 0; }

one() { # one "<suite><TAB><path>"
  local s f b dir base t i flags rc tag
  IFS=$'\t' read -r s f <<< "$1"
  b="${f##*/}"; dir="${f%/*}"
  base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
  t="$work/$s.$b"; mkdir -p "$t/cache"
  # sweep-case.sh's case_flags, verbatim.
  flags=()
  if [[ -f "$base.flags" ]]; then
    read -r -a flags < <(tr -s '[:space:]' '\n' < "$base.flags" | awk '
      $0 == "+RTS" { rts = 1; next }
      $0 == "-RTS" { rts = 0; next }
      rts == 1     { next }
      NF           { print }' | tr '\n' ' ')
  fi
  for run in cold warm; do
    if [[ $run == warm ]]; then
      own=$(grep '^ragda: -v: import.iface: wrote ' "$t/cold.err" | grep -v ' for import ' \
            | sed 's/^ragda: -v: import.iface: wrote \(.*\.agdai\) (.*/\1/' | head -1)
      [[ -n "$own" ]] && rm -f "$own"
    fi
    for attempt in 1 2 3; do
      ( cd "$agda" && RAGDA_IFACE_DIR="$t/cache" systemd-run --user --scope -q --slice=ragda.slice \
          --unit="${MEMPOOL_UNIT:-warm-$$}-$run-$attempt-$RANDOM" -p MemoryMax="$case_mem" -p OOMPolicy=continue \
          ${RAGDA_CPU_WEIGHT:+-p CPUWeight=$RAGDA_CPU_WEIGHT} -- \
          timeout "$((3 * timeout_s))" prlimit --cpu="$timeout_s:$((timeout_s + 5))" -- "$ragda" -v1 \
            -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" $([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries) "${flags[@]}" \
          >"$t/$run.out" 2>"$t/$run.err" )
      rc=$?
      head -1 "$t/$run.err" | grep -q '^Failed to start transient scope' || break
      rc=255; sleep 1
    done
    [[ $rc -eq 152 ]] && rc=124
    tag=-
    [[ $rc == 42 ]] && tag=$(cat "$t/$run.out" "$t/$run.err" | grep -v '^ragda: -v: ' \
                             | grep -m1 -oE '\[[A-Za-z0-9.]+\]' | head -1)
    printf '%s\t%s\n' "$rc" "${tag:--}" > "$t/$run.res"
  done
  loaded=$(grep -c 'import.iface: .*: loaded from ' "$t/warm.err")
  printf '%s\t%s\t%s\t%s\t%s\n' "$s" "$b" "$(cat "$t/cold.res")" "$(cat "$t/warm.res")" "$loaded" > "$work/$s.$b.row"
  rm -rf "$t"
}
export -f one
# The job pool (scripts/lib/mempool.pl, as scripts/sweep-parallel.sh): at most
# $JOBS cases at once (default CPUs - 2), each admitted only while ragda.slice
# has room for it (estimate 512M; each run keeps its own $CASE_MEM cap).
awk -F'\t' '{ printf "%d\t0\t1\t-\t%s\t%s\n", NR, $1, $2 }' "$work/jobs" \
  | "$here/scripts/lib/mempool.pl" -j "${JOBS:-$(( $(nproc) > 3 ? $(nproc) - 2 : 1 ))}" \
      --max-est "$case_mem" --quiet -- bash -c 'one "$1"' _

got=$(find "$work" -maxdepth 1 -name '*.row' | wc -l)
noscope=$(cat "$work"/*.row 2>/dev/null | awk -F'\t' '$3==255 || $5==255' | wc -l)
if [[ "$got" != "$n" || "$noscope" != 0 ]]; then
  echo "WARM-SWEEP-INCOMPLETE: $got rows for $n cases, $noscope without a scope"; exit 3
fi
cat "$work"/*.row | sort > "$tsv"
awk -F'\t' '
  { c = $3 ($4 == "-" ? "" : $4); w = $5 ($6 == "-" ? "" : $6) }
  $3 == $5 && $4 == $6 { next }
  $3 == 124 || $5 == 124 { print "WARM-TIMEOUT " $1 "/" $2 " cold=" c " warm=" w; next }
  { mm++; print "WARM-MISMATCH " $1 "/" $2 " cold=" c " warm=" w " loaded=" $7 }
  $5 == 0 && $3 != 0 { k++; bad[k] = "WARM-ACCEPTS-COLD-REJECT " $1 "/" $2 " cold=" c " warm=0" }
  END { for (i = 1; i <= k; i++) print bad[i]
        printf "WARM-SWEEP cases=%d mismatch=%d warm-accepts-cold-reject=%d\n", NR, mm, k
        exit (k > 0) }' "$tsv"

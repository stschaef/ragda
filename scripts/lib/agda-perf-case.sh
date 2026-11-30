#!/usr/bin/env bash
# One case of scripts/agda-perf-baseline.sh.  Not meant to be run by hand.
#
#   agda-perf-case.sh "<index><TAB><key><TAB><path>"
#
# Environment (exported by agda-perf-baseline.sh): agda_bin agda timeout_s
# wall_s case_mem timer work cache reps.
#
# Runs the reference agda on one Succeed case with sweep-corpora.sh's command
# line minus `-i .../lib/prim` (agda finds its own primitives), cold:
# --ignore-interfaces so no .agdai is read, --no-write-interfaces so none is
# written (and parallel cases cannot race on one).  It runs $reps times; the
# result
#   exit<TAB>basename<TAB>cpu_s<TAB>peak_rss_kb<TAB>wall_s
# carries the MEDIAN cpu, rss and wall over the runs (each median taken
# separately), measured by scripts/lib/rusage (microsecond CPU times).  It is
# cached under $cache/<key> (key from scripts/lib/agda-perf-keys) and written
# to $work/<index>.
set -uo pipefail
IFS=$'\t' read -r idx key f <<< "$1"

case_flags() { # identical to sweep-corpora.sh's
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}
b="${f##*/}"; dir="${f%/*}"
base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
# shellcheck disable=SC2207
args=(--ignore-interfaces --no-write-interfaces -i "$agda/test" -i "$dir" "$f" $([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries) $(case_flags "$base"))
entry="$cache/${key:0:2}/$key"
if [[ -f "$entry" ]]; then
  cp "$entry" "$work/$idx"
  exit 0
fi
m="$work/$idx.time"
runs="$work/$idx.runs"; : > "$runs"
rcs=""
for ((k = 1; k <= reps; k++)); do
  rm -f "$m"
  ( cd "$agda" && systemd-run --user --scope -q --slice=ragda.slice --unit="agda-perf-$idx-$$-$k-$RANDOM" \
      -p MemoryMax="$case_mem" -p OOMPolicy=continue ${RAGDA_CPU_WEIGHT:+-p CPUWeight=$RAGDA_CPU_WEIGHT} -- \
      "$timer" -o "$m" -- \
      timeout "$wall_s" prlimit --cpu="$timeout_s:$((timeout_s + 5))" -- "$agda_bin" "${args[@]}" ) >/dev/null 2>&1
  rc=$?
  [[ $rc -eq 152 ]] && rc=124
  [[ -s "$m" ]] || rc=255          # the scope never started
  rcs="$rcs $rc"
  [[ -s "$m" ]] && tail -1 "$m" >> "$runs"
  # A run that did not end in one of agda's own verdicts ends the case.
  case "$rc" in 0|1|42|71|113|120) ;; *) break ;; esac
done
rm -f "$m"
# The verdict must be the same on every run; if it is not, report it as 255
# (and do not cache) rather than pick one.
first=$(echo $rcs | cut -d' ' -f1)
for r in $rcs; do [[ "$r" == "$first" ]] || first=255; done
nruns=$(wc -l < "$runs")
if [[ $nruns -gt 0 ]]; then
  med() { cut -f"$1" "$runs" | sort -g | awk '{a[NR]=$1} END {print (NR % 2) ? a[(NR+1)/2] : (a[NR/2] + a[NR/2+1]) / 2}'; }
  cpu=$(awk '{printf "%.6f\n", $1 + $2}' "$runs" | sort -g | awk '{a[NR]=$1} END {printf "%.3f", (NR % 2) ? a[(NR+1)/2] : (a[NR/2] + a[NR/2+1]) / 2}')
  rss=$(med 3); wall=$(med 4)
  rss=${rss%.*}
else
  cpu=NA rss=NA wall=NA
fi
rm -f "$runs"
row=$(printf '%s\t%s\t%s\t%s\t%s' "$first" "$b" "$cpu" "$rss" "$wall")
printf '%s\n' "$row" > "$work/$idx"
# Only a verdict agda itself gave, on all $reps runs, is a fact about the
# input; a timeout or a memory kill is a fact about this machine's load and is
# retried next time.
if [[ $nruns -eq $reps ]]; then
  case "$first" in
    0|1|42|71|113|120)
      mkdir -p "${entry%/*}"
      printf '%s\n' "$row" > "$entry.$$" && mv "$entry.$$" "$entry" ;;
  esac
fi

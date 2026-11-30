#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# ragda vs the reference agda, on the Succeed cases both accept.
#
#   scripts/perf-report.sh <label> [<agda-metrics.tsv>]
#
# Reads target/sweep/<label>.succeed.metrics.tsv (scripts/sweep-parallel.sh)
# and the agda baseline (default target/sweep/agda.succeed.metrics.tsv,
# refreshed from the shared cache by `scripts/agda-perf-baseline.sh
# --cached-only` on every run).  Writes target/sweep/<label>.perf.tsv:
#
#   case  ragda_cpu  agda_cpu  cpu_ratio  ragda_rss_kb  agda_rss_kb  rss_ratio
#
# and prints
#
#   PERF cases=N cpu-geomean=R (ragda/agda) slower=K rss-geomean=R bigger=K
#   PERF-AGDA>=0.5s ...                 (the same, cases agda needs >= 0.5 s for)
#   PERF-WORST-CPU: case(ratio) ...     (10 largest ragda/agda CPU ratios)
#   PERF-WORST-RSS: case(ratio) ...     (10 largest ragda/agda RSS ratios)
#   PERF-SLOWEST-CPU: ...               (10 largest absolute ragda CPU times)
#   PERF-AGDA-REJECTS-RAGDA-ACCEPTS-NEW (n): ..., PERF-FOLLOWS-NEWER-UPSTREAM (n):
#     ... and PERF-KNOWN-{ARTEFACT,AGDA-CRASH} (n): ... (see
#     scripts/perf/known-version-skew.txt)
#
# CPU is user+sys seconds from scripts/lib/rusage (microseconds); both sides
# are floored at 1 ms so a ratio is always defined.  CPU time, not wall:
# the machine is shared.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [<agda-metrics.tsv>]}"
r="$here/target/sweep/$label.succeed.metrics.tsv"
a="${2:-$here/target/sweep/agda.succeed.metrics.tsv}"
[[ -f "$r" ]] || { echo "PERF unavailable: no $r (run scripts/sweep-parallel.sh)"; exit 1; }
# Refreshed from the shared cache on every report (a few seconds: one
# process computes all keys), so a baseline file written while the cache was
# still filling, or under an older key, never sticks.  An explicit file
# argument is used as given.
if [[ -z "${2:-}" ]]; then "$here/scripts/agda-perf-baseline.sh" --cached-only >/dev/null 2>&1; fi
[[ -s "$a" ]] || { echo "PERF unavailable: no agda baseline (run scripts/agda-perf-baseline.sh)"; exit 1; }
t="$here/target/sweep/$label.perf.tsv"
awk -F'\t' -v A="$a" '
  BEGIN { OFS = "\t"
          while ((getline l < A) > 0) { split(l, x, "\t"); if (x[1] == 0 && x[3] != "NA") { ac[x[2]] = x[3]; ar[x[2]] = x[4] } } }
  $1 == 0 && $3 != "NA" && ($2 in ac) {
    rc = ($3 < 0.001 ? 0.001 : $3); acpu = (ac[$2] < 0.001 ? 0.001 : ac[$2])
    printf "%s\t%.3f\t%.3f\t%.3f\t%d\t%d\t%.3f\n", $2, $3, ac[$2], rc / acpu, $4, ar[$2], $4 / ar[$2] }
' "$r" > "$t"
n=$(wc -l < "$t")
missing=$(awk -F'\t' -v A="$a" 'BEGIN{while((getline l<A)>0){split(l,x,"\t");s[x[2]]=1}} $1==0 && !($2 in s)' "$r" | wc -l)
summary() { # $1 = line tag, $2 = minimum agda CPU seconds for a case to count
  awk -F'\t' -v M="$missing" -v T="$1" -v MIN="$2" '
    $3 >= MIN { n++; lc += log($4); lr += log($7); if ($4 > 1) slow++; if ($7 > 1) big++
      rcpu += $2; acpu += $3 }
    END { if (n == 0) { print T " cases=0"; exit }
          printf "%s cases=%d cpu-geomean=%.3f slower=%d rss-geomean=%.3f bigger=%d cpu-total=%.1fs/%.1fs (ragda/agda) no-agda-baseline=%d\n",
                 T, n, exp(lc / n), slow + 0, exp(lr / n), big + 0, rcpu, acpu, M }' "$t"
}
summary PERF 0
# The same over the cases agda itself needs at least half a second for: most
# corpus cases are tiny, and there agda's fixed start-up cost (loading its
# primitive modules) dominates the ratio.
summary 'PERF-AGDA>=0.5s' 0.5
printf 'PERF-WORST-CPU:'; sort -t$'\t' -k4,4gr "$t" | head -10 | awk -F'\t' '{printf " %s(%.1fx %.3fs/%.3fs)", $1, $4, $2, $3}'; echo
printf 'PERF-WORST-RSS:'; sort -t$'\t' -k7,7gr "$t" | head -10 | awk -F'\t' '{printf " %s(%.1fx %dM/%dM)", $1, $7, $5/1024, $6/1024}'; echo
# The slowest cases in absolute ragda CPU: a 2x ratio on 0.2 s is noise, a
# 0.9x ratio on 10 s is a real slow spot.
printf 'PERF-SLOWEST-CPU:'; sort -t$'\t' -k2,2gr "$t" | head -10 | awk -F'\t' '{printf " %s(%.3fs, agda %.3fs, %.2fx)", $1, $2, $3, $4}'; echo

# A soundness lead, not a perf number: Succeed cases ragda accepts and the
# reference agda binary rejects or crashes on (the test suite is newer than
# the binary).  Cases already examined are in scripts/perf/known-version-skew.txt
# and are reported by category; anything else is NEW and needs a look, since
# the binary is the reference and a new entry may be a wrong accept.
known="$here/scripts/perf/known-version-skew.txt"
awk -F'\t' -v A="$a" -v K="$known" '
  BEGIN { while ((getline l < A) > 0) { split(l, x, "\t"); if (x[1] != 0) e[x[2]] = x[1] }
          while ((getline l < K) > 0) { if (l ~ /^#/ || l == "") continue; split(l, x, "\t"); cat[x[1]] = x[2] } }
  $1 == 0 && ($2 in e) { c = ($2 in cat) ? cat[$2] : "NEW"; s[c] = s[c] " " $2 "(agda " e[$2] ")"; n[c]++ }
  END { print "PERF-AGDA-REJECTS-RAGDA-ACCEPTS-NEW (" n["NEW"] + 0 "):" s["NEW"]
        # Deliberate deviations from the 2.9.0 binary (user decision
        # 2026-10-30: follow newer upstream), counted, never hidden.
        print "PERF-FOLLOWS-NEWER-UPSTREAM (" n["version-skew"] + 0 "):" s["version-skew"]
        print "PERF-KNOWN-ARTEFACT (" n["artefact"] + 0 "):" s["artefact"]
        print "PERF-KNOWN-AGDA-CRASH (" n["agda-crash"] + 0 "):" s["agda-crash"] }' "$r"
echo "PERF-TABLE: $t"

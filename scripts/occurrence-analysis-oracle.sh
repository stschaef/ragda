#!/usr/bin/env bash
# --no-occurrence-analysis (upstream a21561873c; Positivity/
# OccurrenceAnalysis.hs:708-724): a function's clauses are not analysed, and
# each argument its first (eta-expanded) clause matches is `Matched`, i.e.
# Mixed.  Two things read that: the positivity checker (a data type used in
# an argument of a function is no longer strictly positive) and polarity (an
# argument the function ignores is no longer Nonvariant, so two applications
# that differ there are no longer equal).
#
# The *On*/*Off* pairs are the same program under --occurrence-analysis and
# --no-occurrence-analysis: Acc* must exit 0 under both ragda and agda 2.9.0,
# Rej* non-zero under both, AGDA-MISMATCH is reported first.  With the option
# honoured wrongly (no edges at all for an unanalysed function) every
# argument reads Unused and the RejOff* rows are wrong ACCEPTS.
#
# AccOffLambdaBody: `Id D` with `Id = λ A → A` reduces to `D` before it is
# analysed, so the option does not reach it; agda accepts.
# RejOffUnevenClauses: `G b D` is stuck, and `G true = λ A → A` matches one
# argument where its eta-expanded clause matches two.  Only the FIRST
# clause's patterns count upstream; ragda tops the count up to the arity
# (more Mixed, never fewer), which agrees here.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/occurrence-analysis-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
want_rows=11
bad=0
rows=0
if [ ! -x "$ragda" ]; then echo "NO-RAGDA: $ragda is not an executable"; exit 1; fi
for f in "$cases"/*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  rows=$((rows + 1))
  printf "%-26s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
if [ $rows -ne $want_rows ]; then echo "ROWS-MISSING: $rows of $want_rows rows ran"; bad=1; fi
exit $bad

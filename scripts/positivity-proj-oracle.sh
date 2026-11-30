#!/usr/bin/env bash
# Occurrence analysis through projections (`unSpine` in
# TypeChecking/Positivity/OccurrenceAnalysis.hs:449, Syntax/Internal.hs:1316),
# checked against real `agda` 2.9.0.
#
#   scripts/positivity-proj-oracle.sh
#
# Acc* must exit 0 under both ragda and agda, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# Positivity has two consumers, and each gets rows:
#
#   * Rej*Neg / Acc*Pos: a data type that reaches a negative (resp. positive)
#     occurrence only through a projection in a clause body of a stuck mutual
#     function.  A lost occurrence is a WRONG-ACCEPT of a non-strictly-positive
#     type, i.e. a proof of ⊥.
#   * Rej*Polarity: `defArgOccurrences` feeds `computePolarity`, and an
#     argument reported `Unused` becomes `Nonvariant`, which `compareElims`
#     SKIPS.  `F a x ≡ F b x` by refl is then a WRONG-ACCEPT.
#
# Var / Def spines and a two-projection (nested) spine are each covered.
# Before this port all of them were exit 86 ("projection in a Var spine").
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/positivity-proj-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-30s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

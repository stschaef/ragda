#!/usr/bin/env bash
# Left-hand-side refusals: let-bound patterns (`checkLetBinding'`'s
# `LetPatBind`, Rules/Term.hs:2017), pattern synonyms (expandPatternSynonyms,
# TypeChecking/Patterns/Abstract.hs:66, and Rules/Application.hs:161), and a
# constructor pattern at a type that is not a data or record type
# (isDataOrRecordType, Rules/LHS.hs:1667).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  The Rej rows that matter for soundness
# are the ≡-by-refl ones: a let pattern bound to the wrong projections, a
# synonym expanded to the wrong constructor or with its hidden parameter
# matched against the wrong argument, each of which still type-checks unless
# the equation is decided.  RejLetRefutable is the refutable let pattern agda
# must reject.  Helper modules live in cases/lib (not rows).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lhs-refusals-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  # No `-i $prim` for agda: it collides with agda's own bundled copy.
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-write-interfaces --no-libraries -i "$cases" -i "$cases/lib" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries \
    -i "$cases" -i "$cases/lib" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

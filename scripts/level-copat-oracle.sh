#!/usr/bin/env bash
# Level-constraint simplification (TypeChecking/LevelConstraints.hs, called
# from addConstraintTCM) and copattern definitions published clause by clause
# (addClauses' defCopatternLHS).  Acc* must exit 0 under ragda and agda 2.9.0,
# Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# AccLevelSimplifyGen: `_x = _x ⊔ _y` parked next to `_y = _x ⊔ _y` is
#   `_x = _y`; without the simplification both metas were generalised
#   separately and the signature failed NotLeqSort (Foundations.Equiv's
#   compEquivIdEquiv).
# AccLevelOccursBlockAny / RejLevelOccursBlockAny: the minimised interaction
#   of the left-to-right occurs check with that simplification.  The failed
#   `_x := _x ⊔ _y` must stay blocked on any of `_x`, `_y` (`reduceB` of a
#   Level is `blockAny`, Reduce.hs:514), not only on whichever metas the walk
#   met before `_x`; otherwise `_y := _x` never re-wakes it, `_x` stays
#   constrained, is pruned instead of generalised, and is left unsolved.
# AccCopatSelfEta / RejCopatSelfEta: a later copattern clause needs an
#   earlier one under a projection, so the comparison must eta-expand at the
#   record type (Foundations.Equiv's LiftEquiv).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/level-copat-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

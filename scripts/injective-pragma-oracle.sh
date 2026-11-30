#!/usr/bin/env bash
# {-# INJECTIVE f #-} (Rules/Decl.hs:830 markInjective) and the unifier's
# injectivePragmaStrategy / TypeConInjectivity (Rules/LHS/Unify.hs:505-516,
# :778-789): an equation `f us = f vs` at an INJECTIVE head becomes the
# equations `us = vs`.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej*
# non-zero under both, and AGDA-MISMATCH is reported first.
#
# Every Rej row is a clause that type-checks only if the unifier proves an
# equation it must not: RejNoPragma (no pragma), RejReducing (the head reduces
# away before the strategy looks), RejOtherHead (two heads),
# RejTwoArgsSwapped (the wrong pair of arguments).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/injective-pragma-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

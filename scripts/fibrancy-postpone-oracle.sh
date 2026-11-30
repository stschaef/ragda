#!/usr/bin/env bash
# checkSortOfSplitVar on a target whose sort is blocked (Rules/LHS.hs:2137,
# isFibrant' Irrelevance.hs:423): the SortOfSplitVarError carries the
# blocker and catchIlltypedPatternBlockedOnMeta (Rules/Term.hs:1028)
# postpones the definition (CheckFunDef, Rules/Def.hs:130) until the meta is
# solved.  Acc rows solve it to a fibrant type; Rej twins solve it to a
# strict (SSet) type, or never solve it.
# Must-fail (throwaway build, reverted): check_fibrant_split passing a
# blocked target as fibrant -> RejFibSplitMetaStrict WRONG-ACCEPT.
#
# Acc*/Rej* must exit 0 / non-zero under both ragda and agda 2.9.0;
# AGDA-MISMATCH is reported first.
#
# Run under ragda.slice, e.g.
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/fibrancy-postpone-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/fibrancy-postpone-oracle/cases"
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
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=PASS
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

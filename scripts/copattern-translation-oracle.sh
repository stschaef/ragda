#!/usr/bin/env bash
# recordExpressionsToCopatterns (RecordPatterns.hs:321): a clause whose body
# is a record expression of a copattern eta record is compiled as copattern
# clauses, so the application is stuck until projected.  Every row is closed
# by refl (or by the termination checker), so a wrong reduction is a wrong
# ACCEPT.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero
# under both, and AGDA-MISMATCH is reported first.  A row whose name starts
# with neither is checked for agreement only (SAME / DIFFERENT; DIFFERENT
# fails).
#
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=6G -- \
#     scripts/copattern-translation-oracle.sh [ragda]
#
# Must-fail (commit that added the oracle): with the translation's field
# values swapped (each branch given the next field's value) RejDupWrongField
# turns WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/copattern-translation-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) want=any ;; esac
  cp "$f" "$tmp/"
  (cd "$tmp" && timeout 120 agda --ignore-interfaces --no-default-libraries "$n.agda" >/dev/null 2>&1); a=$?
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i "$prim" "$n.agda" >/dev/null 2>&1); r=$?
  rm -f "$tmp/$n.agda"
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$want" = any ]; then
    if [ "$av" = "$rv" ]; then verdict=SAME
    elif [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1
    elif [ $r -eq 86 ] && [ $known -eq 1 ]; then verdict=KNOWN-OVER-REJECT
    else verdict=DIFFERENT; bad=1
    fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-24s want=%-3s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

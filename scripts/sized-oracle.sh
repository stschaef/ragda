#!/usr/bin/env bash
# Sized types (TypeChecking/SizedTypes.hs, SizedTypes/Solve.hs, the size
# cases of Conversion.hs and Termination/TermCheck.hs).  Acc* must exit 0
# under both ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.  A wrong size comparison or a wrong size-meta solution
# typechecks the very programs the Rej rows are, so each Rej row is a
# definition that is only well typed if the size order is wrong
# (RejLtSelf: i < i; RejInfLtVar: ∞ < i; RejMetaUnsolvable: a solution of
# _ < i; RejEmptyLambda: binding j : Size< i for a possibly-zero i).
#
# Every case runs as the main module of a cold run.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/sized-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  if [[ -n "${SKIP_AGDA:-}" ]]; then a=$([ $want = ok ] && echo 0 || echo 1)
  else
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

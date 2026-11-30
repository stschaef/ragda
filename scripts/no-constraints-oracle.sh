#!/usr/bin/env bash
# The reflection primitive `noConstraints` (tcNoConstraints, Unquote.hs:777;
# reallyNoConstraints, Constraints.hs:164): the computation is a problem of
# its own, and a constraint of that problem left unsolved is the catchable
# error UnsolvedConstraints.
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/no-constraints-oracle.sh [path-to-ragda]
#
# Rows:
#   AccNoConstraintsCaught / RejNoConstraintsCaught   a constraint is left:
#       the error is caught and the handler's answer (5) stands, not 6
#   AccNoConstraintsSolved / RejNoConstraintsSolved   the constraint is added
#       and solved inside: no error, the answer is 6, not 5
#   RejNoConstraintsLeft   nothing catches the failure: the declaration is
#       rejected
#   AccNoConstraintsPostponed / RejNoConstraintsPostponed   the Solved pair
#       inside a postponed type-checking problem, which resumes under the
#       environment it was postponed in (enterClosure, Monad/Closure.hs:14),
#       not "solving constraints": the woken constraint is solved at once,
#       the answer is suc 6, not suc 5
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/no-constraints-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

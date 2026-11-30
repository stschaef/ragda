#!/usr/bin/env bash
# The IsEmpty constraint (TypeChecking/Empty.hs ensureEmptyType, solved by
# Constraints.hs:297 solveConstraint_ (IsEmpty r t) = ensureEmptyType r t).
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
# * DontKnow on a blocked type posts the constraint, which is re-decided
#   when the meta is solved: discharged when the type turns out empty
#   (AccIsEmptyLaterEmpty), ShouldBeEmpty when it does not
#   (RejIsEmptyLaterNonEmpty), and left over when nothing solves the meta
#   (RejIsEmptyMetaNeverSolved).
# * DontKnow on a certified UnificationStuck with no meta in the telescope
#   is blocked on neverUnblock: the constraint is never discharged and the
#   module is rejected with [UnsolvedConstraints] (RejIsEmptyStuckForever,
#   upstream's Fail/Issue835).  AccIsEmptyRefuted is the decided sibling.
# * --cubical-compatible, an indexed family in an emptiness check: splitLast's
#   dummy Prop target must not be held to createMissingHCompClause's
#   obligation (upstream meets it only in `cover`).  AccIsEmptyCubCompatIndexed
#   (a record whose one field is a non-empty indexed family and the other ⊥)
#   OVER-REJECTs with SplitError.CannotCreateMissingClause when it is
#   (9bcbcc29 fixed it; the regression came with c17df990).
#   RejIsEmptyCubCompatIndexed is the inhabited twin (ShouldBeEmpty).
#
# Must-fail evidence (a throwaway build, reverted): ensure_empty_type
# returning Ok on DontKnow instead of posting the constraint ->
# RejIsEmptyLaterNonEmpty and RejIsEmptyStuckForever WRONG-ACCEPT.
#
# Reference agda runs under a 10G memory cap, ragda under 4G, per the
# project rules.
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/is-empty-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -- agda "$@"
  else
    agda "$@"
  fi
}
# Every ragda run is capped at 4G (brief rule 4).  systemd-run --scope
# passes the child's exit status through.
run_ragda() {
  if command -v systemd-run >/dev/null 2>&1; then
    timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- "$ragda" "$@"
  else
    timeout 60 "$ragda" "$@"
  fi
}
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  # `Fail*` rows are upstream test/Fail cases fixed after the installed
  # agda 2.9.0 was built: ragda must reject, and the reference verdict is
  # shown but not trusted (AGDA-STALE when it accepts).
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  run_agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ $stale -eq 1 ] && [ "$rv" = no ]; then
    verdict=$([ "$av" = no ] && echo PASS || echo PASS-AGDA-STALE)
  elif [ $stale -eq 1 ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

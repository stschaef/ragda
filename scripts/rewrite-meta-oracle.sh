#!/usr/bin/env bash
# `rewrite` by an equation whose left-hand side is an unsolved meta
# (test/interaction/Issue1110b: `f x rewrite bla ? = ?`).
#
# rewrite's isReflexive test (Rules/Def.hs, rewriteEqnRHS) is
# `tryConversion $ dontAssignMetas $ equalTerm …`.  With a meta on one side
# the assignment is refused with `patternViolation alwaysUnblock`
# (assignWrapper) and the comparison is parked as a constraint; upstream parks
# on the sleeping list (addConstraint', Monad/Constraints.hs:232), so
# `noConstraints` finds it and the test answers "not reflexive".  ragda put an
# alwaysUnblock constraint on the awake queue instead and re-solved it forever
# (4 GB in 7 s).
#
# A ragda run that is killed or times out (status >= 124) is KILLED, never a
# pass: a Rej row must be *rejected*, not merely fail to finish.  RMBase.agda
# is the shared helper (not a row).  Acc* must exit 0 under both ragda and
# agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# Rows:
# * RejRewriteMetaEqn: the Issue1110b shape with `_`.
# * AccRewriteVar / RejRewriteVarWrong: the twin with the argument given, and
#   its own wrong version.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/rewrite-meta-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=1G timeout 60 "$ragda" "$@"
}
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  ragda_run --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ $r -ge 124 ]; then verdict=KILLED; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

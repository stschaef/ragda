#!/usr/bin/env bash
# REWRITE rules that patternFrom (Rewriting/NonLinPattern.hs) declares
# illegal or ill-typed:
#
# * a pattern violation (abortIfBlocked / blockOnMetasIn) is checkRewriteRule's
#   failureBlocked (Rewriting.hs:270): the warning
#   RewriteContainsUnsolvedMetaVariables, the rule dropped (Fail/RewriteRuleOpenMeta,
#   Fail/Issue6006);
# * assertConOf / assertPi / assertProjOf failing is the hard error
#   IlltypedRewriteRule (NonLinPattern.hs:392-436, Fail/Issue6112).
#
# A ragda run that is killed or times out (status >= 124) is KILLED, never a
# pass.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both; AGDA-MISMATCH is reported first.
#
# Rows:
# * RejOpenMeta, RejOpenMetaArg: a meta in the left-hand side.
# * RejIlltyped: Issue6112.  RejIlltypedUse: the same, with the rule used, so
#   accepting the ill-typed rule as a PTerm makes it WRONG-ACCEPT.
# * AccConTwin: the rule well-typed (no G1), and used.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/rewrite-illegal-oracle/cases"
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

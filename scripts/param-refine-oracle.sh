#!/usr/bin/env bash
# Module-parameter refinement: upstream's checkLeftHandSide puts the ambient
# context into the problem as inserted variable patterns (Rules/LHS.hs:726-737)
# and re-enters it for the right-hand side under paramSub (:827).  This port
# keeps it ambient and, when a split has to refine a context variable
# (unify::AMBIENT_PARAMETER_STUCK), re-checks the definition flattened
# (rules::def::check_fun_def_flattened).  Acc* must exit 0 under both ragda
# and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# * The refinement holds on the clause's right-hand side (AccRefineParam,
#   AccRefineAnonWhere, AccRefineExtLam) and nowhere else: not in another
#   definition of the module (RejRefineLeakOtherDef), not in another clause
#   (RejRefineLeakOtherClause), not in another clause of a pattern lambda
#   (RejRefineExtLamLeak), and not through a named where-module
#   (RejRefineNamedWhere, [NamedWhereModuleInRefinedContext]).
#
# * paramSub: a refining clause's right-hand side sees the module's other
#   definitions at the refined parameter (AccRefineParamSub), and a clause
#   that does not refine sees them at the parameter itself
#   (RejRefineParamSubLeak).
#
# Must-fail evidence (env-gated sabotage in with_lhs_context's flattened
# branch, a throwaway build, reverted):
#   no paramSub checkpoint      -> AccRefineParamSub OVER-REJECT,
#                                  RejRefineNamedWhere WRONG-ACCEPT;
#   first clause's paramSub
#   reused for every clause     -> RejRefineParamSubLeak WRONG-ACCEPT.
#
# Reference agda runs under a 10G memory cap, ragda under 4G, per the
# project rules.
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/param-refine-oracle/cases"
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

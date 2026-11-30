#!/usr/bin/env bash
# The unifier's strategy search (Rules/LHS/Unify.hs: rightToLeftStrategy,
# completeStrategyAt, tryUnifyStep) and the steps it ported alongside.  Acc*
# must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# What the rows pin, step by step (each Rej row is the must-fail twin of the
# Acc row beside it):
#
# * SkipIrrelevantEquation (`skipIrrelevantStrategy`, Unify.hs:513): an
#   equation at an irrelevant index, or at a Prop-valued type, is skipped,
#   never refuted.  RejPropIndexConflict and RejIrrelevantIndexConflict were
#   WRONG ACCEPTS at b7fcaa9: the old unifier answered Conflict on two
#   distinct constructors there, and coverage dropped a reachable case.
# * LitConflict (`literalStrategy`, Unify.hs:382): distinct literals refute
#   (AccLitConflictString); equal ones do not (RejLitEqualNotConflict, where
#   only coverage meets `"a" =?= "a"`; AccLitEqualBoth is its sibling).
# * Cycle (`dataStrategy`, Unify.hs:343): `suc n =?= n` refutes (AccCycle);
#   `n =?= suc (p n)` with `p` a postulate is not strongly rigid, and
#   upstream is stuck there (RejCycleUnderDef).  An occurrence under an
#   irrelevant argument, or under an argument whose type is a Prop, is not
#   strongly rigid either (FailCycleUnderIrrelevant / FailCycleUnderProp,
#   upstream's Fail/Issue8694{,-prop}; AccCycleAbsurd is the relevant
#   sibling).  FailCycleUnderProp exited 0 in this branch's first sweep,
#   before the domain-sort check in `inductive_con_args`: a proof of Empty.
#
# Must-fail evidence (each sabotage env-gated in a throwaway build, then
# reverted): Skip disabled -> RejIrrelevantIndexConflict WRONG-ACCEPT; equal
# literals as LitConflict -> RejLitEqualNotConflict WRONG-ACCEPT; any
# occurrence counted as a cycle -> RejCycleUnderDef WRONG-ACCEPT; EtaExpandVar
# binding both fields to one variable -> RejEtaExpandVarOtherField
# WRONG-ACCEPT; the hdu fallback taken under --without-K -> lhs-unify-oracle's
# RejWeakK and RejInjIx accepted; isEtaVar ignoring the argument order ->
# RejEtaVarFlipped WRONG-ACCEPT; EtaExpandEquation reversing one side's fields
# -> RejEtaExpandEquationSwap WRONG-ACCEPT.
# * EtaExpandVar (Unify.hs:398, :679): a projected variable is expanded and
#   the right field solved (AccEtaExpandVar / RejEtaExpandVarOtherField).
# * EtaExpandEquation (Unify.hs:433, :712): `pair x y =?= p` at an eta
#   record with `p` a postulate splits into one equation per field, each on
#   its own side (AccEtaExpandEquation / RejEtaExpandEquationSwap).
# * isEtaVar under Pi (Records.hs:968): `\ x y -> h x y` is `h`, but
#   `\ x y -> h y x` is not (AccEtaVarLambda / RejEtaVarFlipped).
# * Injectivity's higher-dimensional unification (Unify.hs:551): decomposing
#   at an indexed family under --without-K (AccHduWithoutK), with the new
#   equations read off the right sides (RejHduWrongSide).
# * isHom and right-to-left order (Unify.hs:243, :267): Succeed/Issue1071's
#   heterogeneous equation is postponed until it becomes homogeneous
#   (AccIsHomRightToLeft).
#
# * consOfHIT (Unify.hs:551, :674): `base' =?= base` at a HIT whose point
#   constructors a path joins is stuck, not a Conflict (RejHitConflict).
#   AccNoHitConflict, the path-free sibling, was a KNOWN-OVER-REJECT while
#   the coverage checker refused every split of an indexed family under
#   --cubical; that split is now checked, and the Conflict reaches coverage.
#   RejHitConflict still exits 86 (the coverage checker cannot decide its
#   split), so the guard is not yet shown load-bearing by a mutation.
#
# * Certified UnifyStuck (Unify.hs:964 failure, Rules/LHS.hs:1505 `stuck`):
#   a stuck search with no port gap in any visited state is upstream's soft
#   SplitError.UnificationStuck, so checkLHS tries the next split
#   (AccStuckTryNextSplit, Succeed/Issue1411-2) and reports it only when every
#   split fails (RejStuckEverySplit, RejStuckHeterogeneous, RejKWithoutK; all
#   three agree with agda's tag).  Must-fail: the certified result read as a
#   hard refusal -> AccStuckTryNextSplit OVER-REJECT (86); read as Unifies ->
#   RejKWithoutK and RejStuckEverySplit WRONG-ACCEPT (exit 0).
#
# Reference agda runs under a 10G memory cap, ragda under 4G, per the
# project rules.
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/unify-strategy-oracle/cases"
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

#!/usr/bin/env bash
# `@tactic` arguments: `checkTacticAttribute` (Rules/Term.hs:459) on a Pi
# binder, the tactic carried as `domTactic` (`setTacRewTel`, raised past the
# names of its binding group), and run by `implicitCheckedArgs`
# (TypeChecking/Implicit.hs:136) when the hidden argument is inserted; plus
# `scopeCheckTactic`'s UselessTactic drop for a non-hidden binder
# (ConcreteToAbstract.hs:1278).
#
# Acc* must exit 0 under ragda and agda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  Every Acc row has a Rej twin differing in
# one value, so a tactic that is skipped, run at the wrong place, or run on
# the wrong context cannot pass both.
#
# Must-fail (measured):
#  * don't run the tactic in `application::inserted_meta` -> RejTacticFails,
#    RejTacticIllTyped, RejTacticDisagrees, RejTacticValue WRONG-ACCEPT (the
#    hole is solved by unification instead), AccTacticGroupRaise OVER-REJECT;
#  * don't raise the tactic past the earlier names of its binding group
#    (`check_pi_binders_at`) -> RejTacticGroupRaise WRONG-ACCEPT,
#    AccTacticGroupRaise OVER-REJECT;
#  * `unquote_tactic` drops the tactic instead of parking it on neverUnblock
#    while an instance candidate is considered -> RejTacticInstancePostponed
#    WRONG-ACCEPT;
#  * `unquote_tactic` runs the tactic eagerly inside the candidate check ->
#    RejTacticInstanceAmbiguous WRONG-ACCEPT (the tactic's failure discards
#    one of two candidates; agda postpones it and reports the ambiguity);
#  * `rules::record`'s field telescope drops the field's tactic ->
#    AccTacticField OVER-REJECT (the omitted field is left an unsolved meta),
#    and RejTacticFieldCopattern's refusal becomes a [CoverageIssue].
#
# Module and record parameters (a telescope checked `LamNotPi
# ModTelNotData`, where the tactic is checked and kept): *TacticModuleParam,
# *TacticRecordParam.  A module's section telescope is read back off the
# context, whose entries all carry the tactic as checked OUTSIDE the binding
# group (Rules/Term.hs:420-428; only the returned telescope is raised), so
# for the second name of `{@(tactic t m) a b : Nat}` the tactic's `m` reads
# `a`: agda 2.9.0 computes with that, and AccTacticModuleGroupUnraised /
# RejTacticModuleGroupRaised pin it.  Must-fail (measured 2026-11-22):
#  * raise the tactic past the earlier names, as a Pi does ->
#    RejTacticModuleGroupRaised WRONG-ACCEPT, AccTacticModuleGroupUnraised
#    OVER-REJECT;
#  * `check_telescope_binders` drops the tactic -> RejTacticModuleParam
#    WRONG-ACCEPT (unification solves the parameter), AccTacticModuleParam
#    and AccTacticModuleGroupUnraised OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/tactic-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai
rm -rf "$cases"/_build
exit $bad

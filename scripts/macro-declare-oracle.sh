#!/usr/bin/env bash
# declareDef / defineFun from a macro: inFreshModuleIfFreeParams
# (Monad/Signature.hs:1480) runs the macro in the current module when the
# module parameter substitution is IdS (context = the module's parameters),
# and under further variables (a clause's patterns) in a fresh section over
# the whole context (reflection::eval::in_fresh_module_if_free_params).
# AccFreshSectionOrder / RejFreshSectionOrder{A,B}: the section re-applies
# the context in order, module parameters first.  AccFreshSectionBlock /
# RejFreshSectionBlock: a blocked tactic re-runs in its fresh section.
#
# Must-fail for the fresh section (throwaway builds, reverted):
# * skip the fresh module -> AccMacroDeclareClauseVars, AccFreshSectionOrder,
#   AccFreshSectionBlock OVER-REJECT (86).
# * free_vars_to_apply reversing a two-variable application ->
#   AccFreshSectionOrder, AccMacroDeclare OVER-REJECT (42).
#
# RejMacroDeclareParamMeaning: a module parameter must keep its meaning in
# the declared definition.  RejMacroDeclareLoop: a macro-declared loop is
# termination-checked.  RejMacroDeclareClauseVars: the clause-variable twin.
#
# Must-fail (throwaway builds, reverted):
# * module_parameter_sub_is_id answering false (the pre-port refusal) ->
#   AccMacroDeclare OVER-REJECT (86).
# * answering true always: no row moves, because two later guards refuse a
#   definition under non-parameter binders on their own (add_constant's
#   "type signature under binders that are not module parameters" and, with
#   that one disabled too, checkFunDefS's "function definition under
#   binders ...").  The clause-variable rows stay 86 at every layer; the
#   guard here is the first of three, not the only one.
#
# Acc*/Rej* must exit 0 / non-zero under both ragda and agda 2.9.0;
# AGDA-MISMATCH is reported first.
#
# Run under ragda.slice, e.g.
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/macro-declare-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/macro-declare-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=""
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

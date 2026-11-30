#!/usr/bin/env bash
# Postponed elaboration that reflection depends on:
#  * an ambiguous constructor at a blocked target: disambiguateByArgs, then
#    a DisambiguateConstructor problem (Rules/Application.hs:1144-1309);
#  * quoteTerm of a term with unsolved metas: a DoQuoteTerm problem
#    (Rules/Term.hs:1686);
#  * a tactic whose TC computation blocks on a meta: rolled back and posted
#    as an UnquoteTactic constraint (Rules/Term.hs:1707); unquoteDecl reports
#    UnquoteFailed BlockedOnMeta instead.
#  * a copattern clause whose target type is blocked: its projection
#    pattern is CannotEliminateWithProjection with the blocker (notRecord,
#    Rules/LHS.hs:1812), and catchIlltypedPatternBlockedOnMeta
#    (Rules/Term.hs:1032) postpones the definition (Acc/RejProjBlockedTarget;
#    refusing instead, as before, is exit 86 on the Acc row).
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Must-fail: postponing without trying disambiguateByArgs turns
# AccAmbigByArgs into OVER-REJECT (nothing else fixes X); quoting before
# the metas are solved turns AccTacticSeesResolved into OVER-REJECT (the
# macro's argument is quoted as a meta). The *Quote* rows are resolved before
# quoteTerm runs in both agda and ragda (the disambiguation resumes inside
# `sel c d`), so they pin the answer, not the postponement.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/postpone-oracle/cases"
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
exit $bad

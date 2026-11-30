#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Instance candidates selected by the discrimination tree (`getScopeDefs`,
# InstanceArguments.hs:273-310; `lookupDT`, DiscrimTree.hs).  Acc* must exit 0
# under both ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.  Acc rows pin the chosen instance by refl on its `val`.
#
# The tree only ever narrows the candidates, so the rows that matter for
# soundness are the ambiguities (RejTwoSurvive, RejMetaGoalAmbig,
# RejConstLamAmbig): every candidate the goal can match must survive the
# lookup, including through a flexible (meta) goal position, a constant
# lambda (`ConstK`) and a non-dependent `Pi`.  A lookup that discards one
# leaves a unique candidate and accepts.  AccEtaArg: an argument of eta
# record type is a wildcard in the instance's path (`etaExpansionDummy`).
# AccLocalVarHead/RejLocalVarHead: a module parameter in the head.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/instance-dt-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-22s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

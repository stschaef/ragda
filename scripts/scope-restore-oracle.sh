#!/usr/bin/env bash
# The installed scope after a sub-expression (Monad/State.hs:192 localScope,
# under checkExpr' at Rules/Term.hs:1500 and checkDontExpandLast at :1928).
# Every expression carries the scope it was scope-checked in (A.ScopedExpr),
# checkExpr' installs it (scopedExpr, :1479) and localScope puts the outer one
# back afterwards.  The installed scope is what instance search's candidate
# filter reads (isNameInScope, InstanceArguments.hs:313; filterQualified,
# :366), and with it reflection's getInstances.
#
# Rej{LetArgThenInst,LetModule,WhereBody,LetArgThenInstSig,NoQualLetArg,
# TacticLetArg}: the last explicit argument is a `let open M a in a`, and the
# instance (or tactic) argument inserted after it must NOT see what the let
# opened.  All six were wrong accepts before local_scope was ported.
# Acc*Inner: the same instance is found inside the let.
# AccPostponedInsideSolvedOutside / RejCreatedOutsideSolvedInside: a
# constraint is solved in the scope it was created in (clScope), wherever it
# wakes up.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/scope-restore-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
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

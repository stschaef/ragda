#!/usr/bin/env bash
# Let-bindings a with-function inherits from its parent clause
# (Rules/Def.hs:570 wfLetBindings, :724 installInheritedLets, :1148; the
# with-function is checked under unsafeInTopContext, which keeps
# envLetBindings and the checkpoints, so bindings of an *enclosing* clause
# are read through their checkpoint under paramSub, Rules/LHS.hs:675).
#
# Every binding here has the type of its neighbours, so one read at the wrong
# de Bruijn index is still well typed; the rows pin the value by refl on
# neutral arguments.  WLBase.agda is the shared helper (not a row).  Acc* must
# exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Rows:
# * AccOuterAs / RejOuterAsIndexN, RejOuterAsUnsuc, RejOuterAsValue: an
#   as-pattern of the enclosing clause used by a with-clause of a `where`
#   function (stdlib Data.Digit).  ragda refused these (86: the name did not
#   resolve) before the lets were carried.
# * AccRefined / RejRefinedTwo: the with-clause refines a variable the binding
#   mentions; a with-clause of a with-clause.
# * {Acc,Rej}ModuleTelPattern: a pattern in a module telescope.
# * AccOuterUsing / RejOuterUsing, RejOwnUsingWith: a
#   `using` of the enclosing clause, and a
#   `using` of the parent clause across its own `with`.
# * {Acc,Rej}OuterAsNullary: the `where` function has no patterns
#   (test/Succeed/WithLeftLet's f₅), so its clause shares the enclosing
#   clause's checkpoint.  The enclosing clause's as-binding is an Inserted let
#   and must still reach the with-clause: only the Inserted lets the *parent*
#   clause made are not inherited (Rules/Def.hs:1146-1148).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/with-lets-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" "$@"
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
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

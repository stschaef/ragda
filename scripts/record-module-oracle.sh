#!/usr/bin/env bash
# Module parts of record expressions: `record { M }`, `record { x = e ; M args
# using/hiding/renaming … }` (Rules/Term.hs expandModuleAssigns and
# ConcreteToAbstract.hs's `ToAbstract C.ModuleAssignment`).  Acc* must exit 0
# under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# The rows are equations closed by refl, so a module part that supplies the
# wrong name (an ignored `hiding`, the module's value overriding an explicit
# field, a `renaming` dropped) is a wrong ACCEPT, not a type error.
#
# RejModPartHiding / RejModPartUsing / RejModPartPrivate: the directive (or
# privacy) removes a field, which is then missing.  RejModPartAmbiguous: two
# modules both export `y` (AmbiguousField).  RejModPartWrongType: the module's
# `y` is `Set`.  RejModPartExplicitWins: an explicit field is never looked up
# in the modules.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/record-module-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
  else
    agda "$@"
  fi
}
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-32s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
# agda 2.9.0 writes an interface beside each case; do not leave them behind.
rm -f "$cases"/*.agdai
exit $bad

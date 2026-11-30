#!/usr/bin/env bash
# The top-level module of a file: `figureOutTopLevelModule`
# (Syntax/Parser/Helpers.hs:53) and `toAbstract (TopLevel ...)`
# (Syntax/Translation/ConcreteToAbstract.hs:1488-1584).  Acc* must exit 0
# under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.  Every case's file name is its row name,
# because the rule under test compares a module name with the file's.
#
# A headerless file is wrapped in a module `_` the parser invents, and its
# body is an ordinary module body: declarations may precede a nested module
# (AccStrayOtherName, AccOwnNameSecond).  It is
# `[IllegalDeclarationBeforeTopLevelModule]` only when the FIRST nested module
# carries the file's own name (issues #1077/#2808: RejStrayOwnName,
# RejStrayOwnNameFlat), and only when the `_` was invented, which upstream
# tells by its range being `beginningOfFile` (AccUserAnon is
# `Succeed/Issue1077`'s shape: a user-written `module _ where`).  Upstream
# scope-checks the stray prefix first, so its errors win
# (RejStrayOwnNameScopeErr).  RejStrayOtherName is AccStrayOtherName with
# `T true` turned into `T false`: it proves the wrapped body is type-checked
# at all, so the Acc row is not passing by being skipped.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/toplevel-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

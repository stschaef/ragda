#!/usr/bin/env bash
# Reflection errors and catchTC.  catchTC catches TCM exceptions: declareDef
# of a defined name (ClashingDefinition, Unquote.hs:1007), getType /
# getDefinition of an unbound name (Unquote.UnboundName, :925), declareDef of
# a hidden name (Unquote.CannotDeclareHiddenFunction, :997), a de Bruijn
# index out of scope (ReflectedToAbstract's mkVar).  It does NOT catch the
# `throwError`s of UnquoteM's ExceptT (Unquote.hs:684, "Don't catch Unquote
# errors!"): StaleMeta, ConInsteadOfDef, DefInsteadOfCon, CommitAfterDef,
# NonCanonical.  In the Rej*Caught rows of that kind the handler would make
# the file check, so catching one is a wrong ACCEPT: RejStaleMetaCaught was
# one until the errors were routed around catchTC.  ReflectCatchBase and
# ReflectCatchStale are helpers.  Acc* must exit 0 under ragda and agda
# 2.9.0, Rej* non-zero under both; AGDA-MISMATCH first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/reflect-catch-oracle/cases"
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

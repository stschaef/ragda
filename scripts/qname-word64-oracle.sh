#!/usr/bin/env bash
# primQNameToWord64s / primQNameLess expose a name's NameId (counter, module
# hash).  Upstream's scope checker mints counters 0, 2, 4, ... from
# setTopLevelModule (Monad/State.hs:466; nextFresh' = succ . succ,
# Monad/Base.hs:1260) under hashRawTopLevelModuleName = Murmur64 of the dotted
# name (Syntax/TopLevelModuleName.hs:94); the type checker's names are odd
# (cachingStarts, Monad/Caching.hs:58) and ragda refuses those.  Acc* must exit
# 0 under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# AccQNameWord64sScope: 47 names over postulates, data, records (constructor,
#   fields, record-module defs), parameterised/nested modules, module
#   applications, open renaming, pattern synonyms, mutual and interleaved
#   mutual, generalisation, with, where, pattern lambda, abstract, private,
#   opaque, instance, let, copatterns, unquoteDecl, imported builtins; the
#   expected list was printed by agda 2.9.0.
# AccQNameWord64sHash: the Murmur64 module half; primQNameLess in and across
#   modules.
# RejQNameWord64sStepOne: the counter a supply stepping by 1 would give.
# RejQNameLessSwapped: the reversed order.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/qname-word64-oracle/cases"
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

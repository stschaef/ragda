#!/usr/bin/env bash
# The cone checked while the file on the command line is scope checked
# (agda-cli typecheck.rs ConeCheck): each import is type checked right after
# its own scope check, as upstream's getInterface does from scopeCheckImport.
#
# What that cannot do early is mergeInterface's confluence check of an
# imported module's rules in the world it is merged into
# (Interaction/Imports.hs:354-377), which is scheduled over the whole import
# graph: once a module with a confluence check of its own is loaded, the rest
# of the cone waits for the end of the scope check.  The Merge rows put such
# a check in a world that is not the main module's: EC.B merges EC.A1 and
# EC.A2, whose rules on the same left-hand side are not joinable (Rej) or are
# (Acc).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/early-cone-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-default-libraries -i . "$f" >/dev/null 2>&1 ); a=$?
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" >/dev/null 2>&1 ); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-24s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

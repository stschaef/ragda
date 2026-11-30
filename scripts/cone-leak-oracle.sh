#!/usr/bin/env bash
# What one module of a one-process build sees of modules it does not import.
#
# Upstream checks every module in its own TCState holding only its imports'
# interfaces (createInterfaceIsolated's freshTCM, Interaction/Imports.hs:1218,
# then getInterface/mergeInterface per import), so a sibling module -- one
# that is checked in the same run but not imported -- is invisible to it:
# its builtins, instances, rewrite rules and leftover constraints included.
# This port checks the whole cone in one state, so anything looked up in
# the whole state rather than through the import closure leaks.  A leak can
# reject (a sibling's leftovers charged to a module) or, worse, accept (a
# sibling's builtin or rule making a module typecheck that agda rejects).
#
# Each case is a directory cases/<Name>/ whose Main.agda imports a sibling S
# before a module U that does not import S.  Acc* must exit 0 under agda
# 2.9.0 and ragda, Rej* non-zero under both; ragda is run twice, without
# interfaces and writing them to a fresh cache (the path where a module is
# dropped and installed from its image), and a third time at -j4 against
# another fresh cache (the -j workers' sessions, `crate::chase::Session`).  AGDA-MISMATCH is reported first.
#
# AccSiblingBuiltin pins that agda 2.9.0 itself keeps a builtin a module
# bound earlier in the run (U's literal is accepted without importing S).
# Must-fail (2026-11-27): ignoring TCState::rewrite_visible (rules of every
# module of the run in force) turns RejSiblingRewrite into WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/cone-leak-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
bad=0
for d in "$cases"/*/; do
  n="$(basename "$d")"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  c="$work/$n"; mkdir -p "$c"; cp -r "$d". "$c/src"
  ( cd "$c/src" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-default-libraries -i . Main.agda >/dev/null 2>&1 ); a=$?
  ( cd "$c/src" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- \
      "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" Main.agda >/dev/null 2>&1 ); r=$?
  ( cd "$c/src" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- \
      env RAGDA_IFACE_DIR="$c/cache" RAGDA_PRIM_IFACE_DIR="$c/cache/prim" \
      "$ragda" -i . -i "$prim" Main.agda >/dev/null 2>&1 ); w=$?
  ( cd "$c/src" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- \
      env RAGDA_IFACE_DIR="$c/cache4" RAGDA_PRIM_IFACE_DIR="$c/cache4/prim" \
      "$ragda" -j4 -i . -i "$prim" Main.agda >/dev/null 2>&1 ); j=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  verdict=PASS
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  else
    for x in $r $w $j; do
      xv=$([ $x -eq 0 ] && echo ok || echo no)
      if [ "$xv" != "$want" ]; then
        if [ "$want" = no ]; then verdict=WRONG-ACCEPT; else verdict=OVER-REJECT; fi
        bad=1
      fi
    done
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%3s written=%3s j4=%3s  %s\n" "$n" "$want" "$av" "$a" "$r" "$w" "$j" "$verdict"
done
exit $bad

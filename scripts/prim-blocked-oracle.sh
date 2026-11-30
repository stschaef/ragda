#!/usr/bin/env bash
# A cubical primitive that does not reduce is blocked on what the arguments
# it forced are blocked on: reducePrimitive's `NoReduction args1'` arm is
# `blockAll $ map mredToBlocked es1'` (Reduce.hs:787-791), over the
# `reduced s` entries each implementation returns (Primitive/Cubical/Glue.hs:
# 301, :329, :410; HCompU.hs:228, :301; Base.hs:114, :142; Cubical.hs:83,
# :791-793).  Read as neutral instead, conversion fails where upstream
# postpones (1lab Cat.Functor.Equivalence.Path, `F₀ ?x =?= unglue ?g`).
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/prim-blocked-oracle.sh [path-to-ragda]
#
# Rows:
#   AccUnglueBlockedArg   `a =?= prim^unglue ?g`, then ?g := prim^glue t a
#   RejUnglueBlockedArg   the same constraint wakes as `a' =?= a`
#   AccGluePhiBlocked     `T0 =?= primGlue A {φ = ?j} …`, then ?j := i1
#   RejGluePhiBlocked     the same, ?j := i0
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/prim-blocked-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

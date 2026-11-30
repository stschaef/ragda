#!/usr/bin/env bash
# What an importer receives of an import's scope: `iScope = publicModules $
# iInsideScope i` (Interaction/Imports.hs:1620), the modules reachable from
# the import's root through non-private names (Syntax/Scope/Base.hs:1209),
# on the cold path (a scope check) and on the warm path (the scope section of
# an interface, rebuilt and filtered the same way).
#
# Each row is a Main importing helpers under cases/PM/.  Acc* must exit 0
# under agda 2.9.0 and under ragda both cold and warm (interfaces written by a
# first ragda run, then read back by a second); Rej* non-zero under all three.
# AGDA-MISMATCH is reported first.  WARM-DIFFERS: ragda's cold and warm
# output differ.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/public-modules-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
rg() { ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
           timeout 120 "$ragda" -v0 "$@" ); }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-default-libraries -i . "$f" >/dev/null 2>&1 ); a=$?
  rg --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" >"$T/cold" 2>&1; c=$?
  # Warm: interfaces written by a first run over a copy of the tree, then the
  # main file edited (one trailing newline) so the second run re-checks it
  # from source and answers its imports from their interfaces.
  cache="$T/$n.cache"; tree="$T/$n.tree"; mkdir -p "$cache"; cp -r "$cases" "$tree"
  ( cd "$tree" && RAGDA_IFACE_DIR="$cache" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 120 "$ragda" -v0 -i . -i "$prim" "$n.agda" >/dev/null 2>&1 )
  echo >> "$tree/$n.agda"
  ( cd "$tree" && RAGDA_IFACE_DIR="$cache" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 120 "$ragda" -v0 -i . -i "$prim" "$n.agda" ) 2>&1 | sed "s|$tree|$cases|g" >"$T/warm"; w=${PIPESTATUS[0]}
  av=$([ $a -eq 0 ] && echo ok || echo no)
  cv=$([ $c -eq 0 ] && echo ok || echo no)
  wv=$([ $w -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$cv" != "$want" ] || [ "$wv" != "$want" ]; then
    if [ "$want" = no ]; then verdict=WRONG-ACCEPT; else verdict=OVER-REJECT; fi; bad=1
  elif [ "$want" = ok ] && ! cmp -s "$T/cold" "$T/warm"; then verdict=WARM-DIFFERS; bad=1
  else verdict=PASS
  fi
  printf "%-22s want=%-2s agda=%-2s (%3s) cold=%-2s (%3s) warm=%-2s (%3s)  %s\n" \
    "$n" "$want" "$av" "$a" "$cv" "$c" "$wv" "$w" "$verdict"
done
exit $bad

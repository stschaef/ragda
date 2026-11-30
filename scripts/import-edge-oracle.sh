#!/usr/bin/env bash
# getOptionsCompatibilityWarnings (Interaction/Imports.hs:941) runs once per
# import EDGE upstream, also when the imported module is already loaded.
# Against real `agda` 2.9.0.
#
#   scripts/import-edge-oracle.sh [path-to-ragda]
#
# Each case is a directory with Main.agda importing M first and then P,
# which imports M again: M's first load is by a compatible importer (Main),
# its second edge (P -> M) is the incompatible one.
#
# * RejEdgeInfective: Main and M use --rewriting, P does not
#   (agda: InfectiveImport).
# * RejEdgeCoinfectiveSafe: P uses --safe, M does not (CoInfectiveImport).
# * RejEdgeCoinfectiveWithoutK: P uses --without-K, M does not
#   (CoInfectiveImport).
# * AccEdgeCompatible: every edge compatible (P and M --safe).
#
# ragda refuses (86) the Rej rows rather than rendering agda's error.
# Must-fail (measured on main 7aa91ba6, where the check ran only at a
# module's first load): all three Rej rows exit 0, WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/import-edge-oracle/cases"
ragda="$(realpath "${1:-${RAGDA:-$root/target/release/ragda}}")"  # runs cd into each case
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
bad=0
for d in "$cases"/*/; do
  n="$(basename "$d")"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "${work:?}/$n"; cp -r "$d" "$work/$n"
  ( cd "$work/$n" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i . Main.agda >/dev/null 2>&1 ); a=$?
  rm -rf "$work/$n/_build"
  ( cd "$work/$n" && timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" Main.agda >/dev/null 2>&1 ); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

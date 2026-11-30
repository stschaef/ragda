#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Projection-likeness (TypeChecking/ProjectionLike.hs), checked against real
# `agda` 2.9.0.
#
# Rows:
#   Acc*  must exit 0 under both agda and ragda.
#   Rej*  must exit non-zero under both.
#   Must* must exit non-zero under ragda; agda is not judged, because the
#         2.9.0 binary predates the fix (issue #8686: a projection-like
#         function over an irrelevant or copy-reduced parameter is a closed
#         proof of true == false there).
#
# makeProjection (crates/agda-tc/src/projection_like.rs) runs by default;
# RAGDA_PROJECTION_LIKE_TRACE=1 prints its verdicts.
#
# Usage: scripts/projlike-oracle.sh [path/to/ragda]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/projlike-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work/"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  case "$stem" in
    Acc*)  want=ok ;;
    Rej*)  want=no ;;
    Must*) want=no ;;
    *)     want=?  ;;
  esac
  if [[ "$stem" == Must* ]]; then
    ra=-1; ok_a=skip
  else
    # No `-i …/prim` for `agda` (it collides with agda's bundled prim).
    systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
      agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
    ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  fi
  systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
    "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != skip && "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-26s want=%-3s agda=%-4s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

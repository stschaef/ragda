#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The types of the sorts' own names, checked against real `agda` 2.9.0.
#
#   scripts/sort-name-oracle.sh [path-to-ragda]
#
# Run it under the slice:
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/sort-name-oracle.sh
#
# `Acc*` rows must exit 0 under both binaries; `Rej*` rows non-zero under
# both.  AGDA-MISMATCH (the row itself is wrong) is reported ahead of
# OVER-REJECT / WRONG-ACCEPT.
#
# A BUILTIN sort's name is a `PrimitiveSort` constant whose type is
# `sort (univSort s)` (`Rules/Builtin.hs:1045`): `IUniv : SSet₁`,
# `LevelUniv : Set₁`.  This port used to give it `sort s`, so a sort was its
# own type (`IUniv : IUniv`), a type-in-type-shaped hole.
#
#   * `AccIUnivType` — `IUniv : SSet₁` and `I : IUniv` (`Succeed/CubicalPrims`).
#   * `AccLevelUnivType` — `LevelUniv : Set₁` and `Level : LevelUniv`.
#   * `RejIUnivSelf`, `RejLevelUnivSelf` — **the must-fail rows**: both
#     were accepted with the old `sort s` typing.
#   * `RejIInSet`, `RejIUnivSet1` — the strict interval universe does not
#     escape into `Set`/`Set₁`.
#   * `RejSetSelf`, `RejPropSelf`, `RejSSetSelf`, `RejSetOmegaSelf` — the
#     same question for the sorts the elaborator reaches through
#     `isNameOfUniv` rather than the definition.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/sort-name-oracle/cases"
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
  # No `-i …/prim` for `agda` (it collides with agda's bundled prim).
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

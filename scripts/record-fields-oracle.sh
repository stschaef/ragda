#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Omitted record fields (TypeChecking/Records.hs:141 insertMissingFields,
# called from Rules/Term.hs:1168 checkRecordExpression): an omitted visible
# field becomes a placeholder `_`, solved by unification or left unsolved.
# Checked against real `agda` 2.9.0.
#
# Rows:
#   Acc*  must exit 0 under both agda and ragda.
#   Rej*  must exit non-zero under both.  Every Acc row has a Rej twin whose
#         `refl` claims a different value for the inferred field, so a
#         placeholder solved to the wrong value is a WRONG-ACCEPT.
#   RejMissingFieldUnsolved / RejMissingHiddenUnsolved: a placeholder nothing
#         solves (agda: [UnsolvedMetaVariables]); ragda must not accept it.
#   RejMissingSolvedLater: the placeholder is frozen at the end of its
#         declaration, so a later `refl` cannot solve it.
#
# Usage: scripts/record-fields-oracle.sh [path/to/ragda]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/record-fields-oracle/cases"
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
    *)     want=?  ;;
  esac
  # No `-i …/prim` for `agda` (it collides with agda's bundled prim).
  systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-32s want=%-3s agda=%-4s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

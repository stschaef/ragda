#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Four name-resolution faults that all surfaced as the GenericError
# "variable x is not in scope" (exit 86), checked against real `agda` 2.9.0:
#
#   *Let*: a let-bound name is unbound for its own right-hand side
#     (ConcreteToAbstract.hs:1838 `unbindVariable top`; AssocList.delete
#     removes the newest binding only, so an outer local -- not a top-level
#     definition -- is what the right-hand side sees).
#   *DotAs*: dot and absurd patterns are checked under the as-bindings
#     (Rules/LHS.hs:834 `bindAsPatterns asb $ mapM_ checkDotPattern dots`).
#   *MacroInsertedVar*: a reflected `var i` naming a binder the checker
#     inserted (an implicit lambda) resolves to that binder.
#   *ParamSolvedVar*: a pattern variable that unification solves to a
#     module parameter (`a z (refl w)` against `Id x z`, `w := x`) names
#     that parameter on the right-hand side (Rules/LHS/Problem.hs:329-380,
#     where Γ is part of the pattern telescope; TypeTopology MGS.hlevels).
#
# Acc* must exit 0 under both agda and ragda, Rej* non-zero under both.
# Every Acc row has a Rej twin whose `refl` names the value a wrong
# resolution would give, so a variable bound to the wrong binder is a
# WRONG-ACCEPT rather than a type error.
#
# Usage: scripts/shadow-var-oracle.sh [path/to/ragda]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/shadow-var-oracle/cases"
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

#!/usr/bin/env bash
# Leftover constraints a declaration carries on, checked against agda 2.9.0.
#
#   scripts/deferred-leftover-oracle.sh [path-to-ragda]
#
# Acc* rows must exit 0 under both binaries, Rej* rows non-zero under both.
# AGDA-MISMATCH (a row whose name disagrees with agda) is reported first.
#
# Two mechanisms (rules::decl::check_solved, constraints.rs):
#
# * *Section rows.*  A module telescope's meta that is not generalised (the
#   level of a parameterised module's type, TypeTopology Games.alpha-beta's
#   `Xt : 𝑻`) is frozen only when the section ends (`checkDecl`'s
#   `freezeMetas (openMetas metas)` covers metasCreatedBy the section).  A
#   member's leftover `_m ≤ u` on it is handed to the section, and a later
#   member may solve it (AccSectionMetaLaterSolve), to something false
#   (RejSectionMetaLaterSolveFalse), or nothing does and the section's end
#   reports it (RejSectionMetaSolvedOutside).  RejDeclMetaFrozenLaterUse is
#   a meta the member itself made: frozen at its end, never solved.
#   Must-fail: dropping the handed-over constraints instead of stealing them
#   to the section makes RejSectionMetaLaterSolveFalse WRONG-ACCEPT.
#
# * *Boundary rows.*  A hole in a HIT clause leaves `?0 i0 = base` faces
#   (checkIApplyConfluence_, isFaceConstraint), which agda postpones for
#   good; under --allow-unsolved-metas it accepts with them (1lab
#   Talks.Topos2024 is AccHoleHitTwoBlocks's shape), and they must hide no
#   later call (RejHoleHitThenLoop) or error (RejHoleHitThenError).
#   Without the flag the same programs are rejected (Rej*NoFlag).  A face is
#   only vouched for on a *frozen* meta: a sibling of the hole's own block
#   may still solve it, and confluence then checks the solution
#   (RejHoleFaceSolvedInBlock / AccHoleFaceSolvedInBlock); a later
#   declaration cannot, in agda either (AccHoleFaceLaterFrozen*: agda
#   accepts with `?0 i = north` unsolved; ragda KNOWN-OVER-REJECT, 86).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/deferred-leftover-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work"/

# Documented over-rejects, only while ragda refuses with 86.
known="AccHoleFaceLaterFrozenWrong AccHoleFaceLaterFrozenRight"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$verdict" != "AGDA-MISMATCH" && "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  if [[ "$verdict" == OVER-REJECT && $rr -eq 86 && " $known " == *" $stem "* ]]; then
    verdict=KNOWN-OVER-REJECT
  fi
  [[ "$verdict" != PASS && "$verdict" != KNOWN-OVER-REJECT ]] && fail=1
  printf '%-32s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

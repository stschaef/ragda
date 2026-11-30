#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Overloaded **projection applications**, checked against real `agda` 2.9.0.
#
#   scripts/proj-disamb-oracle.sh [path-to-ragda]
#
# Run it under the slice:
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/proj-disamb-oracle.sh
#
# `Acc*` rows must exit 0 under both binaries; `Rej*` rows non-zero under
# both.  AGDA-MISMATCH (the row itself is wrong) is reported ahead of
# OVER-REJECT / WRONG-ACCEPT.
#
# `inferOrCheckProjApp` (`Rules/Application.hs:1373`) picks which field an
# overloaded projection name means from the type of its principal argument
# (or, unapplied, from the expected type).  A wrong pick can type-check the
# wrong program, so the rows pin *which* candidate was chosen with
# `T true = Unit; T false = Empty`:
#
#   * `AccProjWhich` / `RejProjWhich` — the twin pair; they differ only in
#     whether the principal argument is the `S` (field `true`) or the `R`
#     (field `false`).
#   * `AccProjResume` / `RejProjResume` — the principal argument's type is a
#     meta when the projection is checked, so the application is postponed
#     (`CheckProjAppToKnownPrincipalArg`) and resumed once the type is
#     known.  The pair differs only in the field's value.
#   * `AccProjUnapplied` — no visible argument: the expected type supplies
#     the record (first case of `inferOrCheckProjApp`), prefix `g = f` and
#     postfix `s .f`.
#   * `AccProjCopy` — issue #1973's shape: a candidate projection of a module
#     copy, whose `getDefType` must go through `origProjection`.
#
# The must-fail rows: `RejProjBlockedForever` (the type never becomes known;
# a "pick the first candidate" port accepts `h : R → Bool`) and
# `RejProjNotApplied` (no argument and no expected type).
# `RejProjNotRecord` is `refuseProjNotRecordType`.
#
# `{Acc,Rej}ProjInherited` / `RejProjInheritedParams` (ccl census
# 2026-10-29, Cubical.Algebra.AbGroup.Base / Group.DirProd): inherited
# projections (`open R r public` in a record).  Without parameters the
# re-export's first argument is the principal one and it is kept as a
# candidate.  With parameters, upstream reaches it only through
# makeProjection (ProjectionLike.hs, unported), so this port refuses (86)
# where it used to drop the candidate and report a wrong
# [AmbiguousOverloadedProjection] (the Acc twin of RejProjInheritedParams:
# agda 0, ragda 86 now, 42 before).  Must-fail (a throwaway build): refusing
# every non-projection candidate that mentions the record, kept or not,
# turns Succeed/Issue2422 (AccProjInherited's shape) from 0 into 86.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/proj-disamb-oracle/cases"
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

#!/usr/bin/env bash
# `--termination-depth=N`, checked against real `agda` 2.9.0.
#
#   scripts/termination-depth-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  AGDA-MISMATCH (a fixture whose name the
# reference disagrees with) is reported first; OVER-REJECT is information,
# WRONG-ACCEPT and AGDA-MISMATCH fail the suite.
#
# # What it guards
#
# The option left `agda-cli`'s option gate (it was `Unhonoured(TypeCheck)`):
# `terminationDepthFlag` (Interaction/Options/Base.hs:1295) sets
# `CutOff (N-1)`, which `TerminationPolicy::from_options` hands to the
# termination checker as `terCutOff` and as the maximum of
# `runTerminationCheck`'s increasing-cutoff loop (Termination/TermCheck.hs:256).
#
# * `*Depth2`/`RejDepth1`/`AccDefaultDepthA`: f → g descends by 2, g → f
#   ascends by 1.  At depth 1 (`CutOff 0`) the ascent collapses to `Unknown`.
# * `AccDepth4`/`AccDepth1000`/`RejDefaultDepthB`/`RejDepth3B`: descend 4,
#   ascend 3; the default depth (3) is not enough.
# * `RejDeepLoop`: a genuine loop at depth 50, ending in a proof of Empty.
# * `RejMetaStillFails`/`AccMetaOptimism`: the `MetaV` arm of
#   `compare_term_inner`, which now returns upstream's optimistic order
#   (TermCheck.hs:1444, #1281) while still recording the hole.
#   `AccMetaOptimism` is Succeed/Issue1281 and is an expected OVER-REJECT
#   (86): the record keeps the optimism from ever making a block terminate.
#
# Must-fails (2026-10-31): `from_options` reading `DEFAULT_CUT_OFF` instead of
# `o.termination_depth` turns RejDepth1 into WRONG-ACCEPT and AccDepth4 /
# AccDepth1000 into OVER-REJECT.  The MetaV arm answering `Unknown` (its old
# form) makes AccMetaOptimism a 42 [TerminationIssue] agda does not report.
# Dropping the arm's record turns AccMetaOptimism into PASS (exit 0, as agda);
# the record is a guard against a meta this port leaves open and agda solves.
# RejMetaArgUnderSolved was written to be that witness, but this port solves
# its instance meta, so it is 42 with or without the record: no concrete
# under-solve witness is known yet.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/termination-depth-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for c in "$src"/*.agda; do
  stem="$(basename "$c" .agda)"
  rm -rf "${work:?}"/*
  cp -r "$src"/. "$work/"
  f="$work/$stem.agda"
  # Do NOT pass `-i .../lib/prim` to the reference binary; `ragda` needs it.
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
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
    # Documented over-rejects (header): known only while ragda refuses (86).
    if [[ "$verdict" == OVER-REJECT && $rr -eq 86 && " AccMetaOptimism " == *" $stem "* ]]; then
      verdict="KNOWN-OVER-REJECT"
    fi
  fi
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

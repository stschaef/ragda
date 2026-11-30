#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Does this port's polarity analysis ever call an argument `Nonvariant` where
# upstream's `getPolarity'` does not?
#
#   scripts/lossy-polarity-probe.sh [dir-of-Pol*.agda] [path-to-ragda]
#
# Why this matters, and why it is a *soundness* probe rather than a perf one.
#
# `conversion::lossy`'s first-order approximation compares the spines of
# `Def f es =?= Def f es'` under `getPolarity' cmp f`, and `compareElims`
# **skips** an argument whose polarity is `Nonvariant`.  So an argument this
# port wrongly believes is unused is an argument the approximation never
# compares -- and the approximation *succeeding* is an accept, with no
# fallback to the full comparison behind it.  That is the wrong-accept
# direction, and it is the one exposure the `--lossy-unification` port adds
# that its own rollback does not cover: the rollback protects a failed
# attempt, not a wrongly-successful one.
#
# Each `Pol*.agda` defines an `h : Bool -> Bool -> Bool` whose second argument
# genuinely determines the result when the first is `true`, then asks for
# `P (h true false) =?= P (h true true)`.  Both binaries must REJECT.  A ragda
# accept where `agda` rejects means the argument was skipped.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
dir="${1:-$here/scripts/lossy-polarity-probe}"
ragda="${2:-${RAGDA:-$here/target/release/ragda}}"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"

fail=0
for f in "$dir"/Pol*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$dir/_build"
  agda --no-libraries -i "$dir" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$dir/_build"
  "$ragda" -i "$agda_repo/src/data/lib/prim" -i "$dir" "$f" >/dev/null 2>&1; rr=$?
  v=PASS
  if [ $ra -eq 0 ]; then
    v="AGDA-MISMATCH (agda accepted; the case is wrong, not the port)"; fail=1
  elif [ $rr -eq 0 ]; then
    v="*** WRONG-ACCEPT: an argument was skipped ***"; fail=1
  fi
  printf '%-6s agda=%-3d ragda=%-3d  %s\n' "$stem" "$ra" "$rr" "$v"
done
exit $fail

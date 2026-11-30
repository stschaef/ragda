#!/usr/bin/env bash
# DISPLAY pragma forms reach the printer, also through interfaces.
#
#   scripts/display-form-oracle.sh [path-to-ragda]
#
# Each row is a test/Fail case whose golden `.err` shows a display form
# applied.  ragda runs it twice against a fresh interface cache: `cold`
# (imports checked from source, their images written) and `warm` (imports
# loaded).  A row is PASS when ragda rejects and its output is the golden,
# byte for byte, once the case's own path is cut down to its base name as the
# golden has it.
#
#   TrustMe    `{-# DISPLAY primEraseEquality unsafePrimTrustMe = primTrustMe #-}`
#              in Agda.Builtin.TrustMe, on a name of another module
#              (upstream's stImportsDisplayForms / iDisplayForms).
#   Issue6476  `{-# DISPLAY c m = m #-}` in the case itself: an ill-typed form
#              with an elimination left over (`c 0 0` displays as `0 0`).
#
# Must-fail: not merging an image's forms on import (serialise
# `Decoded::install_into`) prints `Agda.Builtin.Equality.Erase.primEraseEquality
# …` in both TrustMe rows; applying the left-over eliminations to the display
# term aborts on Issue6476.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
bad=0
for c in TrustMe Issue6476; do
  cache="$(mktemp -d)"
  for pass in cold warm; do
    out="$( cd "$agda" && RAGDA_IFACE_DIR="$cache" timeout 120 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      "$ragda" -v0 -i src/data/lib/prim -i test -i test/Fail "test/Fail/$c.agda" 2>&1 )"; rc=$?
    if [ "$rc" -ne 0 ] && [ "$rc" -ne 86 ] \
       && printf '%s\n' "$out" | sed -E "s|^.*/($c\.agda:)|\1|" | diff -q - "$agda/test/Fail/$c.err" >/dev/null; then
      verdict=PASS
    else
      verdict=BODY-MISMATCH; bad=1
    fi
    printf '%-12s %-4s ragda=(%3s)  %s\n' "$c" "$pass" "$rc" "$verdict"
  done
  rm -rf "$cache"
done
exit $bad

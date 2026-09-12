#!/usr/bin/env bash
# Run one corpus case the way the sweep does, and print its first line.
#
#   scripts/run-case.sh <Succeed|Fail> <Name> [ragda]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
suite="${1:?usage: $0 <suite> <name> [ragda]}"
name="${2:?usage: $0 <suite> <name> [ragda]}"
ragda="${3:-${RAGDA:-$here/target/release/ragda}}"
cd "$agda" || exit 1
timeout 20 "$ragda" -i "$agda/src/data/lib/prim" -i "$agda/test" \
    -i "$agda/test/$suite" "$agda/test/$suite/$name.agda" 2>&1 | head -3
echo "[exit ${PIPESTATUS[0]}]"

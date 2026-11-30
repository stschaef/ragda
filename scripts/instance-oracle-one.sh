#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Build one oracle case and show what `ragda` (default) or `agda` (-a) says.
#
#   scripts/instance-oracle-one.sh <Stem> [-a]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/instance-oracle"
stem="${1:?usage: $0 <Stem> [-a]}"
which="${2:-}"
work="${ORACLE_WORK:-$(mktemp -d)}"
cp "$src"/deps/*.agda "$work"/
{ printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$src/bodies/$stem.body"; } \
  > "$work/$stem.agda"
if [[ "$which" == "-a" ]]; then
  timeout 60 agda --no-libraries -i "$work" "$work/$stem.agda" 2>&1
else
  timeout 60 "${RAGDA:-$here/../target/release/ragda}" -i "$work" "$work/$stem.agda" 2>&1
fi
echo "[exit $?]"

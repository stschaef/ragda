#!/usr/bin/env bash
# iface-warm-cold.sh <File.agda> [ragda-flags...]
# Runs <File.agda> (in this directory) three ways against a fresh interface
# cache: cold (--ignore-interfaces), a write run, then warm with the file's own
# image deleted so that only its imports come from images.  Prints each exit
# code and first error line.  Found by the 2026-10-29 ccl census (IfaceLvEquiv).
here=$(cd "$(dirname "$0")" && pwd)
R=${RAGDA:-$here/../../../../target/release/ragda}
f=$1; shift
c=$(mktemp -d "${TMPDIR:-/tmp}/ragda-iwc.XXXXXX")
trap 'rm -rf "$c"' EXIT
cd "$here" || exit 1
run() {
  RAGDA_IFACE_DIR="$c" systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G -p RuntimeMaxSec=120 \
    "$R" "$@" -i . -i "${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}" "$f" > "$c/out" 2>&1
  local e=$?
  echo "$e $(grep -v '^ragda: -v' "$c/out" | head -1)"
}
echo "cold:  $(run --ignore-interfaces "$@")"
echo "write: $(run "$@")"
find "$c" -name "$(basename "$f" .agda)-*.agdai" -delete
echo "warm:  $(run "$@")"

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# run1.sh <file.agda> <outfile> [include-dir...]
# One ragda run under the census caps, timed from ~/ragda (never from the
# scratchpad: its bubblewrap mount inflates I/O).  Refuses to start when the
# machine has under 10 GB available.
# Prints: exit<TAB>wall<TAB>maxrss_kb<TAB>signal-line
here=$(cd "$(dirname "$0")" && pwd)
R=${RAGDA:-$here/../../target/release/ragda}
f=$1; out=$2; shift 2
incs=()
for d in "$@"; do incs+=(-i "$d"); done
cd "$here/../.." || exit 1
avail=$(free -g | awk '/^Mem:/{print $7}')
if [ "$avail" -lt 10 ]; then echo "LOWMEM avail=${avail}G" >&2; exit 99; fi
systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=6G -p RuntimeMaxSec=120 \
  "${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}" -v -o "$out.time" \
  "$R" "${incs[@]}" -i "${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}" "$f" > "$out" 2>&1
ec=$?
wall=$(grep 'Elapsed (wall' "$out.time" | awk '{print $NF}')
rss=$(grep 'Maximum resident' "$out.time" | awk '{print $NF}')
tex=$(grep 'Exit status' "$out.time" | awk '{print $NF}')
sig=$(grep 'terminated by signal' "$out.time" | head -1)
if [ -n "$sig" ]; then tex=$((128 + $(echo "$sig" | awk '{print $NF}'))); fi
printf '%s\t%s\t%s\t%s\n' "${tex:-$ec}" "$wall" "$rss" "$sig"

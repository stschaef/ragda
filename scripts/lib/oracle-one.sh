#!/usr/bin/env bash
# One oracle of scripts/gate.sh's parallel oracle loop.  Not meant to be run
# by hand.
#
#   oracle-one.sh <outdir> <oracle-script>
#
# (outdir first: scripts/lib/mempool.pl appends the job's payload, the
# oracle, as the last argument.)
#
# Runs the oracle in its own memory-capped scope under ragda.slice (cap
# $ORACLE_MEM, default 4G; CPU weight $RAGDA_CPU_WEIGHT), with the agda cache
# on PATH; writes its combined output to <outdir>/<name>.out, its exit code to
# <outdir>/<name>.rc and its wall milliseconds to <outdir>/<name>.ms.
#
# Isolation: the oracles run side by side, so each gets its own fresh TMPDIR
# (every `mktemp` in it lands there) and its own RAGDA_IFACE_DIR inside it.
# Before, every oracle shared ${TMPDIR:-/tmp}/ragda-iface-scripts, which also
# outlived the gate: an interface written by one oracle, or by an older
# binary of the same FORMAT_ID in an earlier gate, could be read by another.
# (Interfaces there are keyed by the source's full path, so two oracles only
# met on a path both use; now they cannot meet at all.)  The directory is
# removed afterwards.
#
# A scope that fails to start ("Failed to start transient scope unit") is
# retried twice; if it never starts, the rc stays non-zero, so the gate says
# ORACLE-FAIL rather than passing an oracle that never ran.
set -uo pipefail
outdir="$1"; s="$2"
n="$(basename "$s" .sh)"
iso="$(mktemp -d "${TMPDIR:-/tmp}/oracle-$n.XXXXXX")"
trap 'rm -rf "$iso"' EXIT
mkdir -p "$iso/tmp" "$iso/iface"
t0=$(date +%s%N)
for attempt in 1 2 3; do
  # The scope is named after the pool's MEMPOOL_UNIT, so the pool sees its
  # memory (scripts/lib/mempool.pl).
  TMPDIR="$iso/tmp" RAGDA_IFACE_DIR="$iso/iface" \
  systemd-run --user --scope -q --slice=ragda.slice \
    --unit="${MEMPOOL_UNIT:-oracle-$n-$$}-$attempt-$RANDOM" \
    -p MemoryMax="${ORACLE_MEM:-4G}" ${RAGDA_CPU_WEIGHT:+-p CPUWeight=$RAGDA_CPU_WEIGHT} -- \
    "$s" > "$outdir/$n.out" 2>&1
  rc=$?
  head -1 "$outdir/$n.out" | grep -q '^Failed to start transient scope' || break
  sleep 1
done
echo "$rc" > "$outdir/$n.rc"
echo $(( ($(date +%s%N) - t0) / 1000000 )) > "$outdir/$n.ms"

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Reference-Agda measurements, cheapest first, one at a time.
#
# ============================== SAFETY =====================================
# This machine has 32 GB of RAM and Cubical's own build declares `+RTS -M32G`.
# Every run below therefore goes inside a hard cgroup cap, applied by
# `ragda-bench` itself:
#
#     systemd-run --user --scope --slice=ragda.slice -p MemoryMax=10G -p MemorySwapMax=0 -- agda …
#
# `ragda-bench` refuses a cap above 12G. Runs are strictly sequential — never
# two capped Agda runs at once — and a run that exceeds the cap is killed
# inside its own cgroup and recorded as `status: oom-killed`, which is a
# result, not an accident.
# ===========================================================================
#
# Stages, in order (calibrate before committing an hour):
#   1  cubical-core        two modules: proves the toolchain end to end
#   2  cubical-subset      ~22 Cubical/Foundations modules: calibrates cost/module
#   3  stdlib              cold, with the declared -M4.0G
#   4  1lab                cold
#   5  ccl   (warm)        reads the 569 interfaces already on disk
#   6  gsa   (warm)        reads the 415 interfaces already on disk
#
# The whole-library Cubical run is deliberately *not* here: see
# scripts/bench-cubical-full.sh, which is the one that can take an hour and
# hit the cap.
#
# Usage: scripts/bench-agda.sh [OUT_DIR]
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
OUT="${1:-$ROOT/target/bench}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"
CAP="${RAGDA_BENCH_CAP:-10G}"
CUBICAL_SRC="${CUBICAL_SRC:-$HOME/cubical}"
SUBSET="$CUBICAL_SRC/RagdaBenchSubset.agda"

mkdir -p "$OUT" "$LOGS"

run() { # run WORKLOAD MODE TIMEOUT
  echo "=== agda: $1 ($2 mode, cap $CAP, timeout ${3}s)"
  "$BENCH" run --workload "$1" --subject agda --mode "$2" \
    --cap "$CAP" --timeout "$3" --log-dir "$LOGS" \
    --out "$OUT/agda-$1-$2.json"
}

run cubical-core cold 600

# The subset entry module has to live inside the library so that Cubical's own
# `.agda-lib` (`include: .`) resolves the imports; it is generated, measured,
# and removed, so nothing is left behind in the user's checkout.
"$BENCH" gen-everything --root "$CUBICAL_SRC" --prefix Cubical/Foundations \
  --module RagdaBenchSubset --out "$SUBSET"
run cubical-subset cold 1800
rm -f "$SUBSET"

run stdlib cold 3600
run 1lab cold 1800
run ccl warm 3600
run gsa warm 3600

echo "=== done; render with:"
echo "  $BENCH report --json $OUT/agda-cubical-core-cold.json"

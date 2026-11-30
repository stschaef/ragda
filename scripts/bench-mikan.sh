#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The `mikan` column.
#
# `mikan` has never been built on this machine. Running this script without a
# binary is *not* a no-op: it records, per workload, an explicit
# `status: skipped` with the reason, so the scoreboard says "not built" rather
# than silently dropping a column. When a binary appears:
#
#     scripts/bench-mikan.sh ~/mikan/dist-newstyle/.../mikan
#
# Mikan uses Agda's command line, so the harness drives it with exactly the
# same arguments as `agda` — including `-j1`, so that upstream Agda 2.9.0's
# `--parallel` (which Mikan's CHANGELOG claims as its own "~3x") cannot be
# credited to anyone by accident.
#
# Workloads are ordered to put the interesting case first: `agda` 2.9.0 cannot
# check 1lab at all (it wants the post-rename `Typeω`), so 1lab is where a
# mikan column has something to say that no other column can.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
MIKAN="${1:-}"
OUT="${2:-$ROOT/target/bench}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"
CAP="${RAGDA_BENCH_CAP:-10G}"

mkdir -p "$OUT" "$LOGS"

args=()
if [ -n "$MIKAN" ]; then
  args=(--mikan "$MIKAN")
  echo "mikan: $MIKAN"
  echo "NOTE: whatever this produces is, as far as anyone has established, the"
  echo "      first end-to-end Mikan-vs-Agda measurement in existence."
else
  echo "no mikan binary given: recording 'not built' for every workload"
fi

for w in 1lab cubical-core cubical-subset cubical ccl gsa stdlib; do
  "$BENCH" run --workload "$w" --subject mikan "${args[@]}" \
    --mode cold --cap "$CAP" --timeout "${RAGDA_BENCH_TIMEOUT:-7200}" \
    --log-dir "$LOGS" --out "$OUT/mikan-$w.json" 2>&1 | head -1
done

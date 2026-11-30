#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Front-end sweeps: `ragda` over every source file of every workload.
#
# Cheap (seconds to a couple of minutes per workload) and safe to run at any
# time: `ragda` is a Rust binary with a 2 GiB self-imposed RSS watchdog, and
# these runs do not go inside a cgroup scope because one `systemd-run` per file
# would cost more than the measurement.
#
# Three passes per workload, on purpose:
#   * default  — no `--dump-…` flag, so the port runs as deep as it can and the
#                depth label in the JSON upgrades itself as stages land. The
#                harness *verifies* that depth by probing which dumps the
#                binary can produce, rather than believing the
#                `unimplemented:` marker's implication about earlier stages;
#   * tokens   — `--dump-tokens`, which pins the depth at `lex` but makes the
#                output countable, giving tokens/second;
#   * cst      — `--dump-cst`, i.e. lex + parse, which is the deepest stage
#                the port can currently be shown to perform. `files_exit_zero`
#                in this pass is "how many files ragda parses".
#
# Usage: scripts/bench-frontend.sh [OUT_DIR]
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
RAGDA="$ROOT/target/release/ragda"
OUT="${1:-$ROOT/target/bench}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"

mkdir -p "$OUT" "$LOGS"

if [ ! -x "$BENCH" ]; then
  echo "build the harness first: cargo build --release --manifest-path crates/bench/Cargo.toml" >&2
  exit 1
fi
if [ ! -x "$RAGDA" ]; then
  echo "no ragda binary at $RAGDA; build it with:" >&2
  echo "  CARGO_BUILD_JOBS=2 cargo build --release -p agda-cli --features lexer,literate" >&2
  exit 1
fi

for w in gsa 1lab stdlib cubical ccl; do
  echo "=== $w: front end, full pipeline as far as the port goes"
  "$BENCH" run --workload "$w" --subject ragda --ragda "$RAGDA" \
    --log-dir "$LOGS" --no-curves --out "$OUT/frontend-$w.json"
  echo "=== $w: front end, --dump-tokens (throughput)"
  "$BENCH" run --workload "$w" --subject ragda --ragda "$RAGDA" \
    --ragda-dump tokens --log-dir "$LOGS" --no-curves \
    --out "$OUT/frontend-tokens-$w.json"
  echo "=== $w: front end, --dump-cst (lex + parse)"
  "$BENCH" run --workload "$w" --subject ragda --ragda "$RAGDA" \
    --ragda-dump cst --log-dir "$LOGS" --no-curves \
    --out "$OUT/frontend-cst-$w.json"
done

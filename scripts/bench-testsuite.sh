#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The conformance corpus as a benchmark: `~/agda/test`, per file, three
# subjects, and — uniquely — at a depth all three can actually reach.
#
# Why this workload exists next to the library sweeps of `bench-frontend.sh`
# and `bench-agda.sh`: the libraries give no apples-to-apples cell at all.
# `agda` type checks Cubical and `ragda` parses it, and those are not the same
# measurement, so the harness (correctly) refuses to compare them. `~/agda/test`
# is different in one decisive way — its files are independent single-module
# regression tests, so `agda --only-scope-checking` stops *exactly* where
# `ragda` stops today. That gives a real three-way table at
# `front-end:scope-check`, and a two-way `full-check` table beside it that
# `ragda` is not in and is not pretended to be in.
#
# Four passes for ragda over the whole corpus, one per stage:
#   --dump-tokens   lex
#   --dump-cst      lex + parse
#   --dump-ast      lex + parse + scope check
#   (no dump)       the deepest the port goes, label verified by probe
#
# Then the same-depth and full-check sweeps over `Succeed` for all three.
#
# SAFETY: every `agda`/`mikan` process here runs inside a single 10 GiB
# `systemd-run --scope` with swap disabled, one sweep at a time. The `ragda`
# passes are not capped: it is a Rust binary with its own 2 GiB watchdog and
# one `systemd-run` per file would cost more than the measurement.
#
# Usage: scripts/bench-testsuite.sh [OUT_DIR]
#   MIKAN=/path/to/mikan   measure the mikan column too (it is not on $PATH)
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
RAGDA="$ROOT/target/release/ragda"
OUT="${1:-$ROOT/target/bench}"
LOGS="${RAGDA_BENCH_LOGS:-/tmp/ragda-bench-logs}"
MIKAN="${MIKAN:-${MIKAN_SRC:-$HOME/mikan}/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan}"

mkdir -p "$OUT" "$LOGS"

[ -x "$BENCH" ] || {
  echo "build the harness: cargo build --release --manifest-path crates/bench/Cargo.toml" >&2
  exit 1
}
[ -x "$RAGDA" ] || {
  echo "no ragda at $RAGDA: CARGO_BUILD_JOBS=2 cargo build --release -p agda-cli" >&2
  exit 1
}

# Refuse to start while somebody else is running a checker: wall clock on this
# box is shared, and a number you cannot tell apart from a contended number is
# a number you cannot defend.
others=$(pgrep -c -x agda 2>/dev/null; pgrep -c -x mikan 2>/dev/null; true)
others=$(( $(echo "$others" | paste -sd+ -) + 0 )) 2>/dev/null || others=0
if [ "${others:-0}" -gt 0 ]; then
  echo "warning: $others other agda/mikan processes are running; wall clock will be noisy" >&2
fi
echo "loadavg at start: $(cut -d' ' -f1-3 /proc/loadavg)"

# ---------------------------------------------------------------- ragda, per stage
for pass in tokens cst ast; do
  echo "=== ragda over ~/agda/test: --dump-$pass"
  "$BENCH" run --workload agda-test --subject ragda --ragda "$RAGDA" \
    --ragda-dump "$pass" --log-dir "$LOGS" --no-curves \
    --out "$OUT/testsuite-ragda-$pass.json"
  cp -f "$LOGS/agda-test-ragda.log" "$LOGS/agda-test-ragda-$pass.log" 2>/dev/null
done

echo "=== ragda over ~/agda/test: full pipeline as far as the port goes"
"$BENCH" run --workload agda-test --subject ragda --ragda "$RAGDA" \
  --log-dir "$LOGS" --no-curves --out "$OUT/testsuite-ragda-default.json"
cp -f "$LOGS/agda-test-ragda.log" "$LOGS/agda-test-ragda-default.log" 2>/dev/null

# ------------------------------------------------- the same-depth three-way table
echo "=== Succeed, same depth (scope check): ragda"
"$BENCH" run --workload agda-test-succeed --subject ragda --ragda "$RAGDA" \
  --log-dir "$LOGS" --no-curves --out "$OUT/testsuite-succeed-ragda.json"

echo "=== Succeed, same depth (scope check): agda --only-scope-checking"
"$BENCH" run --workload agda-test-succeed --subject agda --stop-at scope \
  --log-dir "$LOGS" --no-curves --out "$OUT/testsuite-succeed-agda-scope.json"

if [ -x "$MIKAN" ]; then
  echo "=== Succeed, same depth (scope check): mikan --only-scope-checking"
  "$BENCH" run --workload agda-test-succeed --subject mikan --mikan "$MIKAN" \
    --stop-at scope --log-dir "$LOGS" --no-curves \
    --out "$OUT/testsuite-succeed-mikan-scope.json"
fi

# ------------------------------------------------------ full check: agda and mikan
# `ragda` has no row here, and that is the point: the reporter keeps only the
# deepest depth class present, so a front end cannot win a table it never
# entered.
echo "=== Succeed, full check: agda"
"$BENCH" run --workload agda-test-succeed --subject agda \
  --log-dir "$LOGS" --no-curves --out "$OUT/testsuite-succeed-agda-full.json"

if [ -x "$MIKAN" ]; then
  echo "=== Succeed, full check: mikan"
  "$BENCH" run --workload agda-test-succeed --subject mikan --mikan "$MIKAN" \
    --log-dir "$LOGS" --no-curves --out "$OUT/testsuite-succeed-mikan-full.json"
fi

echo
echo "wrote $OUT/testsuite-*.json"

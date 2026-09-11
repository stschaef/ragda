#!/usr/bin/env bash
# Assemble every per-run JSON in crates/bench/baseline/ into one scoreboard and
# print the two tables that go into docs/BENCHMARKS.md.
#
# Merge order matters only for collisions on `(workload, subject)`, where the
# later file wins; the glob is sorted, so `agda-*` < `frontend-*` < `mikan-*`
# and re-measuring one cell is a matter of overwriting its file and re-running
# this.
#
# Front-end sweeps come in three passes per workload. They do not collide:
# a dump pass records itself as `ragda[tokens]` / `ragda[cst]`, so all three
# survive the merge, and only the plain `ragda` row — the deepest verified
# pipeline — appears in the three-column table.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BENCH="$ROOT/crates/bench/target/release/ragda-bench"
OUT="${1:-$ROOT/crates/bench/baseline}"

inputs=$(ls "$OUT"/agda-*.json "$OUT"/mikan-*.json "$OUT"/frontend-*.json "$OUT"/testsuite-*.json 2>/dev/null)
if [ -z "$inputs" ]; then
  echo "no per-run JSON in $OUT" >&2
  exit 1
fi

# shellcheck disable=SC2086
"$BENCH" merge --out "$OUT/scoreboard.json" $inputs >/dev/null || exit 1

echo "### Scoreboard"
echo
"$BENCH" report --json "$OUT/scoreboard.json"
echo
echo "### Detail: peak RSS against both GHC figures, and the front-end sweeps"
echo
"$BENCH" report --json "$OUT/scoreboard.json" --details |
  sed -n '/| workload | subject | status |/,$p'

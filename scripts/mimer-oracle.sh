#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Differential oracle for Mimer (Cmd_autoOne / Cmd_autoAll): run each
# scripts/mimer-oracle/*.in through reference `agda --interaction` and through
# ragda, and compare the responses line for line.
#
# The two transcripts are diffed (highlighting and the load banner dropped):
#   MATCH         identical
#   REFUSED-ONLY  every ragda-side difference is a "not implemented" refusal
#   MISMATCH      ragda answered something else  <- the failure this catches
#
# Usage: scripts/mimer-oracle.sh [ragda binary]
# Runs both tools under ragda.slice.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
B=${1:-$HERE/../target/release/ragda}
B=$(cd "$(dirname "$B")" && pwd)/$(basename "$B")
D=$HERE/mimer-oracle
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
fail=0
for in in "$D"/*.in; do
  c=$(basename "$in" .in)
  f="$D/$c.agda"
  sed -e 's/cmd_/Cmd_/g' \
      -e 's/top_command/IOTCM currentFile None Indirect/g' \
      -e 's/goal_command \([0-9]\+\) (\([^)]\+\)) \("[^"]*"\)/IOTCM currentFile None Indirect (\2 \1 noRange \3)/g' \
      -e "s:currentFile:\"$f\":g" "$in" > "$T/in"
  ( cd "$D" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
      agda --interaction < "$T/in" ) 2>&1 | grep -v 'highlight\|Type-checking' | sed -E 's/^Agda2> //; s/" nil .*\)$/" nil)/' > "$T/agda"
  ( cd "$D" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
      "$B" -v0 --interaction < "$T/in" ) 2>&1 | grep -v 'highlight\|Type-checking' | sed -E 's/^Agda2> //; s/" nil .*\)$/" nil)/' > "$T/ragda"
  n=$(wc -l < "$T/agda"); m=$(wc -l < "$T/ragda")
  [ "$n" != "$m" ] && echo "$c: LINE COUNT agda=$n ragda=$m"
  diff "$T/agda" "$T/ragda" > "$T/diff"; if [ -s "$T/diff" ]; then echo "== $c: differences (agda <, ragda >)"; cat "$T/diff"; if grep "^>" "$T/diff" | grep -qv "is not implemented"; then echo "MISMATCH $c"; fail=1; else echo "REFUSED-ONLY $c"; fi; else echo "MATCH $c"; fi
done
[ $fail = 0 ] && echo "mimer-oracle: no mismatch" || { echo "mimer-oracle: MISMATCH"; exit 1; }

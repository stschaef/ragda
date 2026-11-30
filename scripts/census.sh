#!/usr/bin/env bash
# First-blocker census over a corpus directory.
#
#   scripts/census.sh <label> [Succeed|Fail]
#
# Runs ragda over every case and records the *first blocker*: the one-line
# `ragda: unimplemented: <stage>: <detail>` reason (exit 86), the
# `error: [Name]` tag (exit 42), or `ok`/`timeout`/`signal`.
#
# Writes target/census/<label>.<suite>.tsv with one
# `exit<TAB>basename<TAB>blocker` line per case, and prints the histogram of
# blockers, most frequent first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [suite]}"
suite="${2:-Succeed}"
ragda="${RAGDA:-$here/target/release/ragda}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-20}"
out="$here/target/census"; mkdir -p "$out"
tsv="$out/$label.$suite.tsv"

# Every case is run by scripts/sweep-parallel.sh (scripts/lib/sweep-case.sh),
# i.e. EXACTLY as scripts/sweep-corpora.sh runs it: the case's `.flags`,
# `--ignore-interfaces --no-write-interfaces`, the same include paths, its own
# 4G scope under ragda.slice, $JOBS (default 3) at a time.  Before this, the
# census ran without `.flags` or the interface options, and its Fail column
# listed 27 "exit 0" cases that only pass without their flags (`--safe`,
# `-W error`, `--compile`, ...).  The timeout is the sweep's: $TIMEOUT s of CPU.
case "$suite" in
  Succeed) tag=succeed ;;
  Fail)    tag=fail ;;
  *) echo "census: suite must be Succeed or Fail" >&2; exit 2 ;;
esac
tmpout="$(mktemp -d "${TMPDIR:-/tmp}/census-$label.XXXXXX")"
trap 'rm -rf "$tmpout"' EXIT
RAGDA="$ragda" AGDA_REFERENCE_REPO="$agda" TIMEOUT="$timeout_s" SUITES="$tag" \
  SWEEP_OUT="$tmpout" SWEEP_ORDER_FROM=none census=1 \
  "$here/scripts/sweep-parallel.sh" "$label" >/dev/null
cut -f1,2,6 "$tmpout/$label.$tag.metrics.tsv" > "$tsv"
cp "$tmpout/$label.$tag.metrics.tsv" "$out/$label.$suite.metrics.tsv"

echo "--- $suite first blockers ($(wc -l < "$tsv") cases)"
# Bucket: collapse the variable tail of each reason to its stable head.
cut -f3 "$tsv" \
  | sed -E -e 's/^unimplemented: typecheck: reported ([A-Za-z]+),.*/UNVETTED \1/' \
           -e 's/^unimplemented: typecheck: ([a-zA-Z_:]+) is not implemented.*/NOTIMPL \1/' \
           -e 's/^unimplemented: ([a-z]+): (.{0,60}).*/\1: \2/' \
           -e 's/[0-9]+/N/g' \
  | sort | uniq -c | sort -rn | head -40

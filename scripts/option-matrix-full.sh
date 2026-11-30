#!/usr/bin/env bash
# The full option matrix: every probe in scripts/option-matrix-oracle/cases
# under every pragma option singly (command line, the case's OPTIONS pragma,
# an imported helper's OPTIONS pragma) and every pair of the infective and
# coinfective options, against the reference agda 2.9.0.  About 31k rows,
# each two runs of a tiny file.  The gate runs the fast subset,
# scripts/option-matrix-oracle.sh.
#
#   scripts/option-matrix-full.sh [<ragda>] [<out.tsv>]
#
# AGDA names the reference agda (default: `agda` on PATH); JOBS the
# parallelism (default 6).  Rows (run-one.sh's format) go to <out.tsv>
# (default target/option-matrix.tsv); a count per class, and every
# WRONG-ACCEPT row, to stdout.  Exit 1 if any row is a WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="$here/option-matrix-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
out="${2:-$here/../target/option-matrix.tsv}"
agda="${AGDA:-$(command -v agda)}"
mkdir -p "$(dirname "$out")"
"$d/gen-rows.sh" "$d/cases" |
  xargs -d '\n' -P "${JOBS:-6}" -I{} "$d/run-one.sh" "$d/cases" "$agda" "$ragda" '{}' |
  sort > "$out"
echo "ROWS: $(wc -l < "$out")"
cut -f9 "$out" | sort | uniq -c
grep -P '\tWRONG-ACCEPT$' "$out" && exit 1
exit 0

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# For each basename on stdin, run ragda over $suite and print
# `<golden tag>  <basename>  <our exit-86 reason>` — the table a
# `GenericError` census needs in order to be acted on.
#
#   awk -F'\t' '$3 ~ /GenericError/ {print $2}' target/census/x.Fail.tsv \
#     | scripts/probe-generic.sh Fail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
suite="${1:-Fail}"
while read -r b; do
  s="${b%%.*}"
  f="$agda/test/$suite/$b"
  g=$(grep -oE '\[[A-Za-z]+\]' "$agda/test/$suite/$s.err" 2>/dev/null | head -1)
  o=$(timeout 20 "$here/target/release/ragda" \
        -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$agda/test/$suite" "$f" 2>&1 \
      | grep -oE 'GenericError\("[^"]*"\)' | head -1)
  printf '%-38s %-34s %s\n' "${g:-<none>}" "$s" "${o:-<not a GenericError any more>}"
done

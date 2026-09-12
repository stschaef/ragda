#!/usr/bin/env bash
# Which cases in a corpus pass (exit 42 with the golden's `[ErrorName]`) in two
# census runs, and what moved between them.
#
#   scripts/census-diff.sh <before-label> <after-label> [Fail]
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
a="${1:?usage: $0 <before> <after> [suite]}"
b="${2:?usage: $0 <before> <after> [suite]}"
suite="${3:-Fail}"
tmp=$(mktemp -d)

passes() { # $1 = label -> stdout: basenames that match their golden's first tag
  awk -F'\t' '$1==42 {print $2"\t"$3}' "$here/target/census/$1.$suite.tsv" \
  | while IFS=$'\t' read -r f o; do
      s="${f%%.*}"
      g=$(grep -oE '\[[A-Za-z]+\]' "$agda/test/$suite/$s.err" 2>/dev/null | head -1)
      if [ -n "$g" ] && [ "$g" = "${o#error }" ]; then echo "$f"; fi
    done | sort
}

passes "$a" > "$tmp/a"
passes "$b" > "$tmp/b"
echo "$a: $(wc -l < "$tmp/a") passes   $b: $(wc -l < "$tmp/b") passes"
echo "--- LOST (passed in $a, not in $b):"
comm -23 "$tmp/a" "$tmp/b" | sed 's/^/  /'
echo "--- GAINED:"
comm -13 "$tmp/a" "$tmp/b" | sed 's/^/  /'
rm -rf "$tmp"

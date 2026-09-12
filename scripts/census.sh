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

skip='^(Issue3859b|Issue1108-2|Issue3960i|Issue427|Issue655|Issue5801|Issue1108|Issue1904)$'

if [[ "${CENSUS_INNER:-}" != 1 ]]; then
  if command -v systemd-run >/dev/null 2>&1; then
    CENSUS_INNER=1 RAGDA="$ragda" AGDA_REFERENCE_REPO="$agda" TIMEOUT="$timeout_s" \
      exec systemd-run --user --scope -q -p MemoryMax=6G -- "$here/scripts/census.sh" "$label" "$suite"
  fi
fi

dir="$agda/test/$suite"
: > "$tsv"
for f in "$dir"/*.agda "$dir"/*.lagda "$dir"/*.lagda.*; do
  [[ -e "$f" ]] || continue
  b="${f##*/}"; stem="${b%%.*}"
  [[ "$stem" =~ $skip ]] && continue
  o=$(timeout "$timeout_s" "$ragda" \
        -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" 2>&1)
  rc=$?
  case $rc in
    0)  why=ok ;;
    86) why=$(printf '%s' "$o" | grep -m1 -oE 'unimplemented: [^:]+: .*' || echo 'unimplemented: ?') ;;
    42) why="error $(printf '%s' "$o" | grep -m1 -oE '\[[A-Za-z]+\]' || echo '[?]')" ;;
    124) why=timeout ;;
    *)  why="exit $rc" ;;
  esac
  printf '%s\t%s\t%s\n' "$rc" "$b" "$why" >> "$tsv"
done

echo "--- $suite first blockers ($(wc -l < "$tsv") cases)"
# Bucket: collapse the variable tail of each reason to its stable head.
cut -f3 "$tsv" \
  | sed -E -e 's/^unimplemented: typecheck: reported ([A-Za-z]+),.*/UNVETTED \1/' \
           -e 's/^unimplemented: typecheck: ([a-zA-Z_:]+) is not implemented.*/NOTIMPL \1/' \
           -e 's/^unimplemented: ([a-z]+): (.{0,60}).*/\1: \2/' \
           -e 's/[0-9]+/N/g' \
  | sort | uniq -c | sort -rn | head -40

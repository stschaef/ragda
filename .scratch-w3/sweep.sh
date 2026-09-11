#!/bin/bash
OUT="$1"
RAGDA="$2"
mkdir -p "$OUT"
TMP="$OUT/.tmp.out"
cd /home/steven/agda
export Agda_datadir=/home/steven/agda/src/data
: > "$OUT/results.tsv"
for f in test/Succeed/*.agda; do
  b=$(basename "$f")
  case "$b" in Issue1108.agda|Issue1904.agda|Issue1108-2.agda) continue;; esac
  "$RAGDA" --dump-ast -v0 -i test/Succeed -i test/ "$f" > "$TMP" 2>&1
  code=$?
  msg=$(grep -aE 'error:|unimplemented|panicked' "$TMP" | head -3 | tr '\n' ' ' | cut -c1-400)
  printf '%s\t%s\t%s\n' "$code" "$b" "$msg" >> "$OUT/results.tsv"
done
rm -f "$TMP"
cut -f1 "$OUT/results.tsv" | sort | uniq -c | sort -rn > "$OUT/summary.txt"
cat "$OUT/summary.txt"

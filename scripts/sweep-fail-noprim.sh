#!/usr/bin/env bash
# `scripts/sweep-corpora.sh`'s Fail column, run *without* `-i .../lib/prim`.
#
# The brief asks for the exit-0 list measured both ways: with the primitive
# library on the include path a case can fail for an unrelated
# `FileNotFound`, which would hide a genuine exit 0.  Only the exit codes are
# recorded; the histogram and the exit-0 list are printed.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
label="${1:?usage: $0 <label>}"
ragda="${RAGDA:-$root/target/release/ragda}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-20}"
out="$root/target/sweep"; mkdir -p "$out"
tsv="$out/$label.fail-noprim.tsv"
skip='^(Issue3859b|Issue1108-2|Issue3960i|Issue427|Issue655|Issue5801|Issue1108|Issue1904)$'

case_flags() {
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}

dir="$agda/test/Fail"
: > "$tsv"
for f in "$dir"/*.agda "$dir"/*.lagda "$dir"/*.lagda.*; do
  [[ -e "$f" ]] || continue
  b="${f##*/}"; stem="${b%%.*}"
  [[ "$stem" =~ $skip ]] && continue
  base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
  ( cd "$agda" && timeout "$timeout_s" "$ragda" \
      --ignore-interfaces --no-write-interfaces \
      -i "$agda/test" -i "$dir" "$f" $(case_flags "$base") ) >/dev/null 2>&1
  printf '%s\t%s\n' "$?" "$b" >> "$tsv"
done

echo "--- Fail, no -i prim ($(wc -l < "$tsv") cases)"
awk -F'\t' '{c[$1]++} END {for (e in c) printf "  exit %-4s %5d\n", e, c[e]}' "$tsv" | sort -k2 -n
echo "--- exit 0:"
awk -F'\t' '$1==0 {print "  " $2}' "$tsv" | sort

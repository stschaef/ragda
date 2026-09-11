#!/usr/bin/env bash
# One script, both columns: exit-code histograms for ~/agda/test/Fail and
# ~/agda/test/Succeed.
#
#   scripts/sweep-corpora.sh <label>
#
# Writes target/sweep/<label>.{fail,succeed}.tsv (one `exit<TAB>basename` line
# per case) and prints the two histograms.
#
# The include path is the load-bearing part.  `-i ~/agda/test` is NOT optional:
# corpus files import `Common.Level` & co. from ~/agda/test/Common/, and without
# it those become `FileNotFound`, i.e. exit 42 -- a *rejection*.  Omitting it
# inflates both the `Fail` rejection count and the `Succeed` false-reject count
# with pure artefacts.  See docs/NEXT-SESSION.md, "How to sweep the corpora".
#
# Re-executes itself inside a `systemd-run --user --scope -p MemoryMax=6G`
# cgroup (this box has 16 GB and two corpus cases peak over 4 GB).  The
# re-exec is by *path*, never by embedding the body in a `bash -c` string:
# `${f##*/}` inside a double-quoted argument is expanded by the outer shell,
# which silently produced a whole sweep of empty basenames once already.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label>}"
ragda="${RAGDA:-$here/target/release/ragda}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-20}"

out="$here/target/sweep"
mkdir -p "$out"

# Known-bad and not in scope for a warning-path change: the six that abort with
# a stack overflow (exit 134) and the two whose peak RSS is over 4 GB.  Excluded
# identically from every column so before/after stays comparable.
skip='^(Issue3859b|Issue1108-2|Issue3960i|Issue427|Issue655|Issue5801|Issue1108|Issue1904)$'

if [[ "${SWEEP_INNER:-}" != 1 ]]; then
  if command -v systemd-run >/dev/null 2>&1; then
    SWEEP_INNER=1 RAGDA="$ragda" AGDA_REFERENCE_REPO="$agda" TIMEOUT="$timeout_s" \
      exec systemd-run --user --scope -q -p MemoryMax=6G -- "$here/scripts/sweep-corpora.sh" "$label"
  fi
fi

sweep() { # $1 = suite dir name, $2 = output tsv
  local dir="$agda/test/$1" tsv="$2" f b stem
  : > "$tsv"
  # Literate files are included: the `*SpanningComment` cases are `.lagda.*`
  # and a `*.agda`-only glob silently drops them.
  for f in "$dir"/*.agda "$dir"/*.lagda "$dir"/*.lagda.*; do
    [[ -e "$f" ]] || continue
    b="${f##*/}"
    stem="${b%%.*}"
    if [[ "$stem" =~ $skip ]]; then continue; fi
    timeout "$timeout_s" "$ragda" \
      -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" \
      >/dev/null 2>&1
    printf '%s\t%s\n' "$?" "$b" >> "$tsv"
  done
}

hist() {
  echo "--- $1 ($(wc -l < "$2") cases)"
  awk -F'\t' '{c[$1]++} END {for (e in c) printf "  exit %-4s %5d\n", e, c[e]}' "$2" \
    | sort -k2 -n
}

sweep Fail    "$out/$label.fail.tsv"
sweep Succeed "$out/$label.succeed.tsv"

hist Fail    "$out/$label.fail.tsv"
hist Succeed "$out/$label.succeed.tsv"

echo "--- the three *SpanningComment cases"
grep -E 'SpanningComment' "$out/$label.fail.tsv" | sed 's/^/  exit /'

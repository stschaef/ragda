#!/usr/bin/env bash
# Name every case whose exit code moved between two `scripts/sweep-corpora.sh`
# runs.
#
#   scripts/sweep-diff.sh <before-label> <after-label> [fail|succeed]
#
# Prints `before -> after  Name` per moved case, then a histogram of the
# transitions.  The bar for a change is that the two `.tsv`s are byte-identical
# or that every moved case is named and justified; this is the tool that names
# them.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
b="${1:?usage: $0 <before> <after> [fail|succeed]}"
a="${2:?usage: $0 <before> <after> [fail|succeed]}"
suite="${3:-succeed}"
bf="$here/target/sweep/$b.$suite.tsv"
af="$here/target/sweep/$a.$suite.tsv"

awk -v BF="$bf" -v AF="$af" '
  BEGIN {
    FS = "\t"
    while ((getline line < BF) > 0) { split(line, f, FS); before[f[2]] = f[1] }
    while ((getline line < AF) > 0) { split(line, f, FS); after[f[2]]  = f[1] }
    for (n in after) {
      if (!(n in before)) { printf "  ---> %-4s %s\n", after[n], n; t["new"]++; continue }
      if (before[n] != after[n]) {
        printf "  %-4s -> %-4s %s\n", before[n], after[n], n
        t[before[n] " -> " after[n]]++
      }
    }
    print "--- transitions"
    for (k in t) printf "  %6d  %s\n", t[k], k
  }
' | sort

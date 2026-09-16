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

# The `.flags` file beside a case, as an argument list.
#
# `test/{Fail,Succeed}/Tests.hs` pass it to `runAgdaWithOptions`, which appends
# `words flags` to the driver's own options.  Leaving it out is not a harmless
# simplification: `Fail/Installed.agda` is nothing but `module Installed where`
# and only its `.flags` (`--library=standard-library`) makes it an error at all
# -- the real `agda` 2.9.0 exits 0 on it without them, as does this sweep.  The
# paths inside are relative to the Agda source root, which is why the run below
# happens with `cd "$agda"`.
#
# `+RTS ... -RTS` spans are dropped: the GHC runtime eats those before Agda's
# option parser sees them, so the reference binary's argv has no such argument
# either, and a Rust binary has no RTS to hand them to.
case_flags() { # $1 = case base name (no extension)
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}

sweep() { # $1 = suite dir name, $2 = output tsv
  local dir="$agda/test/$1" tsv="$2" f b stem base
  : > "$tsv"
  # Literate files are included: the `*SpanningComment` cases are `.lagda.*`
  # and a `*.agda`-only glob silently drops them.
  for f in "$dir"/*.agda "$dir"/*.lagda "$dir"/*.lagda.*; do
    [[ -e "$f" ]] || continue
    b="${f##*/}"
    stem="${b%%.*}"
    if [[ "$stem" =~ $skip ]]; then continue; fi
    # `dropAgdaExtension`, longest extension first: `X.lagda.md` names its
    # helper files `X.flags`, not `X.lagda.flags`.
    base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
    ( cd "$agda" && timeout "$timeout_s" "$ragda" \
        --ignore-interfaces --no-write-interfaces \
        -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" \
        $(case_flags "$base") ) >/dev/null 2>&1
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

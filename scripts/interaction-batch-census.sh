#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# First-blocker census over the *batch* (non-interaction) run of every simple
# `test/interaction` case.
#
#   scripts/interaction-batch-census.sh <label> [path-to-ragda]
#
# # Why this exists, separately from `scripts/census.sh`
#
# `census.sh` walks `test/Succeed` / `test/Fail` and passes
# `-i <agda>/src/data/lib/prim`.  Neither is right for this corpus:
# `test/interaction` is its own directory, and the interaction row of
# `score.sh` runs each case with exactly `-i . -i ..` plus the case's own
# `.flags`.  A census taken under different flags measures a different
# program, so this one copies `score.sh`'s invocation verbatim and only drops
# `--interaction`.
#
# The point of the batch column is the same as in
# `scripts/interaction-oracle.sh`: `Cmd_load` says `Checked` exactly when
# `ragda File.agda` exits 0, so what the *checker* does to a case is the
# ceiling on what the protocol can ever say about it.
#
# Writes target/census/<label>.interaction.tsv with one
# `exit<TAB>basename<TAB>blocker` line per case and prints the histogram.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [path-to-ragda]}"
ragda="${2:-${RAGDA:-$here/target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-60}"
IDIR="$agda/test/interaction"
out="$here/target/census"; mkdir -p "$out"
tsv="$out/$label.interaction.tsv"

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }

: > "$tsv"
for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
  b=$(agda_base "$f")
  # `score.sh`'s own filter: scripted cases go through the Makefile and ghc.
  { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
  flags=""
  [ -f "$IDIR/$b.flags" ] && flags=$(cat "$IDIR/$b.flags")
  o=$( cd "$IDIR" && timeout "$timeout_s" "$ragda" -v0 -i . -i .. \
         --ignore-interfaces --no-default-libraries --color=never $flags "$f" 2>&1 )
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

echo "--- interaction batch first blockers ($(wc -l < "$tsv") cases)"
cut -f1 "$tsv" | sort | uniq -c | sort -rn | sed 's/^/  exit /'
echo
cut -f3 "$tsv" \
  | sed -E -e 's/^unimplemented: typecheck: reported ([A-Za-z]+),.*/UNVETTED \1/' \
           -e 's/^unimplemented: typecheck: ([a-zA-Z_:]+) is not implemented.*/NOTIMPL \1/' \
           -e 's/^unimplemented: ([a-z]+): (.{0,60}).*/\1: \2/' \
           -e 's/[0-9]+/N/g' \
  | sort | uniq -c | sort -rn | head -40

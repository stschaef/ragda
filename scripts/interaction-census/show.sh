#!/usr/bin/env bash
# show.sh <outdir> <case>... : the commands, our transcript and the golden for
# one census case, side by side in that order (lines cut at 300 columns).
set -u
d=$1; shift
AGDA="${AGDA_REFERENCE_REPO:-$HOME/agda}"
for c in "$@"; do
  echo "=== $c: commands"
  cut -c1-200 -- "$d/$c.cmds"
  echo "--- ours (rc $(cat -- "$d/$c.rc"))"
  sed -e 's/\\n/ /g' -- "$d/$c.raw" | cut -c1-300
  echo "--- golden"
  cut -c1-300 -- "$AGDA/test/interaction/$c.out"
done

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The first blocker `ragda` reports on files from ~/cubical-categorical-logic.
#
#   scripts/ccl-first-blocker.sh [file ...]
#
# With no arguments it samples the `--lossy-unification` files.  These are
# **single files**, run one at a time: the library declares a 4-32 GB ceiling
# and this box has 16 GB, so a whole-library run is out of the question.
#
# `ragda` DOES need `-i $AGDA/src/data/lib/prim`; omitting it once made a whole
# library look broken.  (Reference `agda` must NOT get it -- it collides with
# its own bundled prim.)
#
# The output is the *stage* of the first blocker, which is the number that
# matters: an option gate fires at a named stage, so a file whose blocker is
# at `scope-check` was never stopped by a type-checking option in the first
# place.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ragda="${RAGDA:-$here/target/release/ragda}"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ccl="${CCL_REPO:-$HOME/cubical-categorical-logic}"
cub="${CUBICAL_REPO:-$HOME/cubical}"
timeout_s="${TIMEOUT:-90}"

# With no arguments, sample the flag's files.
#
# Two traps, both hit while writing this.
#
# 1. Sampling by `head` is wrong: 173 of the files live under
#    `Cubical/Categories/` and `grep -rl` yields the 19 `Gluing/` ones first,
#    so `head -n` measures an unrepresentative corner of the library.  Take
#    every STRIDE'th file of the *sorted* list instead.
# 2. A plain `grep -- --lossy-unification` counts files that only *mention*
#    the flag in a comment.  It finds 192; anchoring on the OPTIONS pragma
#    finds **191**.  The one difference,
#    `Cubical/Categories/Monad/Strength/Cartesian.agda`, is commented out from
#    top to bottom and its only match is the line
#    `-- ... this doesn't work with --lossy-unification`.  It is an empty
#    module, so it exits 0 under any build, which is exactly the kind of
#    "progress" a sloppy file list invents.
files=("$@")
if [ ${#files[@]} -eq 0 ]; then
  mapfile -t files < <(grep -rlE '^\{-# +OPTIONS[^#]*--lossy-unification' "$ccl" \
                         | grep '\.agda$' \
                         | sort | awk -v s="${STRIDE:-24}" 'NR % s == 1')
fi

for f in "${files[@]}"; do
  out="$(timeout "$timeout_s" "$ragda" --no-libraries \
          -i "$agda_repo/src/data/lib/prim" -i "$ccl" -i "$cub" "$f" 2>&1)"
  rc=$?
  stage=ok
  if [ $rc -ne 0 ]; then
    # `unimplemented: <stage>: ...` is the shape of an 86; a real Agda
    # diagnostic (42) is `file:line: error: [Tag]`.
    stage="$(printf '%s' "$out" | sed -n 's/^ragda: unimplemented: \([a-z-]*\):.*/\1/p' | head -1)"
    [ -z "$stage" ] && stage="$(printf '%s' "$out" | sed -n 's/.*error: \(\[[A-Za-z]*\]\).*/\1/p' | head -1)"
    [ -z "$stage" ] && stage="exit$rc"
  fi
  printf '%-4s %-14s %s\n' "$rc" "$stage" "${f#"$ccl"/}"
done

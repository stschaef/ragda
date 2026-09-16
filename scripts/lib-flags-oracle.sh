#!/usr/bin/env bash
# A library's `flags:` field, checked against real `agda` 2.9.0.
#
#   scripts/lib-flags-oracle.sh [path-to-ragda]
#
# Same contract as `scripts/cert-oracle.sh`: a case named `Acc*` must exit 0
# under both binaries, a case named `Rej*` must exit non-zero under both.  The
# exit *codes* may differ -- this port rejects many things with 86
# (`unimplemented`) where `agda` gives 42 -- because the question is what is
# accepted, not how it is worded.
#
# A verdict of AGDA-MISMATCH means the *case* is wrong, not the port, and it is
# reported before RAGDA-FAIL for exactly that reason.
#
# # Why this oracle is a directory *tree* per case
#
# `cert-oracle.sh` copies the `.agda` files of a case into one flat directory.
# That cannot express what this oracle is about: an `.agda-lib` file sits
# *above* the modules it governs, and half the questions here are about which
# directory a file is in relative to it.  So a case is `cases/<Name>/` copied
# **verbatim, subdirectories and all**, plus a one-line `cmd` file giving the
# argv tail (include paths and the entry file) relative to the case root.
# `%DIR%` in `cmd` and in `libraries.in` becomes the case's temporary root.
#
# # What must NOT be passed
#
# `--no-libraries`, which every other oracle and both sweeps pass, switches
# this entire feature off (`optUseLibs`, tested first in both halves of
# `setLibraryPaths` and in `getAgdaLibFilesWithoutTopLevelModuleName`).  So it
# is absent here.
#
# The installed-library set is pinned instead with a private `AGDA_DIR`, so
# that the answers do not depend on the caller's `~/.agda/libraries` — which
# on this machine registers `cubical`, `standard-library` and
# `cubical-categorical-logic`, every one of which carries a `flags:` field.
# `--library-file` would be the direct way to say it and is *not* used: this
# port records that option as unhonoured, so passing it would make every case
# exit 86 for a reason that has nothing to do with what is being measured.
# `AGDA_DIR` is read by both binaries (`getAgdaAppDir`).
#
# # The must-fails, and what each one catches
#
#   RejLibSafeTerminating  -- `flags: --safe` and a `{-# TERMINATING #-}` under
#                             it.  The base case: the flags are applied at all.
#   RejLibSafePostulate    -- the same with a `postulate`, so a fix that knows
#                             only about one `--safe` check does not pass.
#   RejLibConflictingPragma-- `flags: --safe` and the module's own
#                             `{-# OPTIONS --type-in-type #-}`.  This is the
#                             precedence question: the library's layer is in
#                             force *while* the file's own pragma is checked,
#                             so `warnSafeFlagPragma` fires.  A port that
#                             applied the file's pragma first, or that applied
#                             the two to separate records, accepts this.
#   RejOutsideIncludeRoot  -- a module inside the project but under **no**
#                             `include:` root, reached with an explicit `-i`.
#                             `getAgdaLibFilesWithoutTopLevelModuleName` walks
#                             *up* from the file's own directory; `include:`
#                             has nothing to do with it.  Measured against
#                             `agda` 2.9.0 before the case was written, because
#                             the brief that asked for this work stated the
#                             opposite.
#   RejConeLibSafe         -- the violation is in an **imported** module that
#                             lives in a different project, whose `.agda-lib`
#                             is the one carrying `--safe`.  The importing
#                             file's project has no flags at all.  A port that
#                             reads the library once per invocation instead of
#                             once per file accepts this.
#   RejLibUnknownFlag      -- `flags: --definitely-not-a-valid-flag`, which is
#                             `test/interaction/Issue6333/br.agda-lib` verbatim.
#                             An unrecognised flag must be an error, not a
#                             flag that is quietly skipped.  That corpus case
#                             is upstream's own regression test for this
#                             feature, and it is the **one scorecard row this
#                             work moved**: 971 -> 972, `interaction` 13 -> 14,
#                             matching the golden
#                             `Issue6333/br.agda-lib:1.1: error: [OptionError]`
#                             word for word, `1.1` included.
#
# The `Acc*` half is what stops an unconditional refusal from passing, and it
# is the half this port failed until 2026-09-16: `AccLibSafeClean` and
# `AccLibNoFlags` were both RAGDA-FAIL while `crate::libraries` refused any
# invocation that saw a non-empty `flags:`.
#
#   AccLibSafeClean            -- `flags: --safe` and a module that is fine
#                                 under it.  The direct twin of
#                                 `RejLibSafeTerminating`.
#   AccLibNoFlags              -- an `.agda-lib` with no `flags:` at all, and a
#                                 `{-# TERMINATING #-}` module under it.
#   AccNoLibAtAll              -- no `.agda-lib` anywhere above the file.
#   AccOutsideProject          -- the twin of `RejOutsideIncludeRoot`: a module
#                                 in a *sibling* directory of the project, so
#                                 no `.agda-lib` is above it, must NOT pick up
#                                 the flags.  This is the case the brief asked
#                                 for as "outside the include root"; the real
#                                 boundary is the project root, and this case
#                                 and `RejOutsideIncludeRoot` together are what
#                                 pin which of the two it is.
#   AccDependFlagsNotInherited -- library `user` `depend:`s on library `dep`,
#                                 which carries `flags: --safe`.  `user`'s own
#                                 module carries `{-# TERMINATING #-}` and is
#                                 accepted: a dependency's flags reach the
#                                 dependency's files and nothing else.
#                                 Measured; `crate::libraries` used to refuse
#                                 the whole invocation for this.
#   AccConeLibSafeClean        -- the twin of `RejConeLibSafe`: the same
#                                 two-project cone with the imported module
#                                 clean under `--safe`.
#
# # What this oracle caught, measured rather than argued
#
# Run against the binary built from the commit *before* `getLibraryOptions`
# landed (`git checkout HEAD~1 -- crates/ && cargo build --release`):
#
#   AccDependFlagsNotInherited  RAGDA-FAIL (86)  -- the old unconditional refusal
#   AccLibSafeClean             RAGDA-FAIL (86)  -- ditto
#   RejConeLibSafe              RAGDA-FAIL ( 0)  -- a **wrong accept** on the tip
#
# The third is the one that matters.  A module imported out of a
# `flags: --safe` library was scope-checked without `--safe`, and nothing
# refused the run: neither the working directory's project nor the
# command-line file's project carries a `flags:` in that layout, so the old
# refusal never fired.  Ablating only the per-module read in
# `FileImports::load` (leaving everything else in place) reproduces it
# exactly, which is what pins the per-file read as load-bearing rather than
# tidy.
#
# A RAGDA-FAIL here, and in particular any `Rej*` one, is a regression.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/lib-flags-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for d in "$src"/cases/*/; do
  stem="$(basename "$d")"
  case_dir="$work/$stem"
  mkdir -p "$case_dir"
  # The tree, verbatim: `.agda-lib` files and subdirectories are the point.
  cp -r "$d." "$case_dir/"

  # `libraries.in` -> `$AGDA_DIR/libraries`, with %DIR% resolved.  Absent
  # means an empty installed set.
  agda_dir="$case_dir/.agda-dir"
  mkdir -p "$agda_dir"
  if [[ -f "$case_dir/libraries.in" ]]; then
    sed "s#%DIR%#$case_dir#g" "$case_dir/libraries.in" > "$agda_dir/libraries"
    rm -f "$case_dir/libraries.in"
  else
    : > "$agda_dir/libraries"
  fi

  if [[ ! -f "$case_dir/cmd" ]]; then
    printf '%-28s NO-CMD (expected cases/%s/cmd)\n' "$stem" "$stem"
    fail=1
    continue
  fi
  # shellcheck disable=SC2207
  argv=($(sed "s#%DIR%#$case_dir#g" "$case_dir/cmd"))
  rm -f "$case_dir/cmd"

  # An optional `cwd` file names the directory to run *in*.  It is not a
  # convenience: `setLibraryPaths` reads `include:` and `depend:` from the
  # **working directory's** project, so a case about `depend:` can only be
  # expressed by starting the run inside the depending project.
  run_in="$case_dir"
  if [[ -f "$case_dir/cwd" ]]; then
    run_in="$(sed "s#%DIR%#$case_dir#g" "$case_dir/cwd")"
    rm -f "$case_dir/cwd"
  fi

  common=(--ignore-interfaces --no-write-interfaces)

  find "$case_dir" -name _build -type d -prune -exec rm -rf {} + 2>/dev/null
  ( cd "$run_in" && AGDA_DIR="$agda_dir" timeout 60 agda "${common[@]}" "${argv[@]}" ) >/dev/null 2>&1; ra=$?
  find "$case_dir" -name _build -type d -prune -exec rm -rf {} + 2>/dev/null
  ( cd "$run_in" && AGDA_DIR="$agda_dir" timeout 60 "$ragda" "${common[@]}" "${argv[@]}" ) >/dev/null 2>&1; rr=$?

  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  # AGDA-MISMATCH first: a case this script got wrong must be reported as the
  # case's error, not as the port being behind.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" == PASS && "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

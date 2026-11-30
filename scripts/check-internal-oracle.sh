#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for `Agda.TypeChecking.CheckInternal`, checked against
# real `agda` 2.9.0.
#
#   scripts/check-internal-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port refuses many things with 86 (`unimplemented`) where `agda` gives 42
# -- because the question here is what is accepted, not how it is worded.
#
# # Why this oracle exists
#
# `checkInternal` re-verifies a term that some *other* part of the checker
# built.  Every one of its jobs is therefore invisible to a corpus sweep until
# the exact case that exercises it happens to be in the corpus *and* is not
# already failing at exit 86 for some unrelated reason.  Twelve wrong accepts
# were found in this project in one day and not one of them moved the
# scorecard; every one came from an oracle aimed at the specific failure.
#
# # The three must-fails
#
#   * `RejWithFunTypeIllTyped` -- `test/Fail/Issue206`, self-contained.  The
#     generated with-function type `(w : I) (p : P w) (q : Q p) → Set₁` is
#     ill-typed, and *nothing* checked it before `noConstraints $ checkType
#     withFunType` existed.  Its sibling `AccWithFunTypeWellTyped` is the same
#     definition with-abstracting something harmless, so a `checkType` that
#     rejected on general principle would be caught too.
#
#   * `RejStrippedIllTyped` -- Agda issue #2998's own specification: a
#     with-clause may replace the parent's constructor pattern by a variable
#     *only because the instantiation is re-checked*
#     (`recheckStrippedWithPattern`, which is `checkInternal`).  Here the
#     instantiation is ill-typed after the abstraction.  Its siblings
#     `AccStrippedAsPattern` and `AccStrippedConToVar` are the well-typed
#     shapes, so "refuse every clause carrying a stripped pattern" fails them
#     and "accept them without re-checking" fails the Rej.
#
#   * `RejSetInSet` -- `A : Set; A = Set`.  `univ_type_of` applied `univSort`
#     once where `inferLeveledSort` applies it twice, so this port believed
#     `Set : Set`.  `AccSetAtSet1` is the other side of the same one-line fix:
#     `A : Set₁; A = Set`, which `agda` accepts and this port rejected.
#
# # The value pair
#
# `RejWithFunTypeValue` / `AccWithFunTypeValue` use the sharpest technique in
# this codebase: `T true = Unit`, `T false = Empty`, `S` the other way round,
# so `w : T e` typechecks iff `e` really reduced to `true`.  A with-function
# type that abstracted the *wrong* occurrence is still a perfectly well-formed
# type; only using the result can tell.  Aimed at the with-function type, where
# `scripts/with-oracle.sh`'s pairs are aimed at the with-clause body.
#
# # The layout
#
# `check-internal-oracle/bodies/X.body` is spliced onto
# `check-internal-oracle/prelude.inc` to make a single-file `X.agda` in a
# scratch directory: this port does not typecheck imports yet, so a two-file
# test would measure the wrong thing.  `scripts/with-oracle.sh` is the model.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/check-internal-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-26s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

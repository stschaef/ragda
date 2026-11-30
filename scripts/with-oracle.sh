#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for with-abstraction, checked against real `agda` 2.9.0.
#
#   scripts/with-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port refuses many things with 86 (`unimplemented`) where `agda` gives 42
# -- because the question here is what is accepted, not how it is worded.
#
# # Why an oracle suite and not just the corpus
#
# Two proofs of bottom were found in this project on a single day and *neither
# moved the scorecard*: one of them was invisible because the case it lived in
# was already failing at exit 86 for an unrelated reason.  The corpus can only
# see a wrong accept that some `test/Fail` case happens to name; an oracle can
# be aimed.
#
# # The cases that must FAIL are the point
#
# Accepting more with-clauses is the easy half.  The cases that decide whether
# with-abstraction is *sound* are:
#
#   * `RejMismatch` / `RejMismatchDeep` -- a with-clause whose left-hand side
#     is not an instance of its parent's.  `stripWithClausePatterns` is the
#     only thing standing between this and a clause that claims to cover a
#     case it does not.
#   * `RejPartial` / `RejPartialNested` -- a `with` that drops a case.  If the
#     generated with-function escaped coverage checking, a partial function
#     would become total.
#   * `RejValue` / `RejReorder` -- the swapped siblings of `AccValue` and
#     `AccReorder`.  A with-clause that binds the *wrong* branch, or a
#     `splitTelForWith` permutation that points at the wrong variable, still
#     produces a well-typed definition; the only way to see it is to use the
#     result.  `T true = Unit`, `T false = Empty`, `S` the other way round, so
#     `w : T e` typechecks iff `e` really reduced to `true` -- and the swapped
#     sibling must not.
#
# # The layout
#
# `with-oracle/bodies/X.body` is spliced onto `with-oracle/prelude.inc` to make
# a single-file `X.agda` in a scratch directory: this port does not typecheck
# imports yet, so a two-file test would measure the wrong thing.  This mirrors
# `scripts/lhs-unify-oracle.sh`, which is the model.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/with-oracle"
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
  printf '%-18s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

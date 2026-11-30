#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for the `rewrite` CLAUSE KEYWORD, checked against real
# `agda` 2.9.0.
#
#   scripts/rewrite-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port refuses many things with 86 (`unimplemented`) where `agda` gives 42
# -- because the question here is what is accepted, not how it is worded.
#
# NOT the `--rewriting` flag.  `REWRITE` pragmas, rewrite rules and confluence
# checking are a different feature entirely and are out of scope; nothing in
# this directory mentions them.
#
# # What each pair is for
#
#   * `AccProof` / `RejProof` -- one `.body` differing ONLY in which equality
#     proof is used (`b == true` versus `b == false`).  This is the row that
#     catches rewriting by an equality whose endpoints were never checked: if
#     the right-hand side were not really substituted into the goal, `RejProof`
#     would be accepted.
#   * `AccDirection` / `RejBackwards` -- `rewrite q` versus `rewrite sym q`.
#     `piAbstract` abstracts `_eqtLhs`; abstracting `_eqtRhs` instead swaps
#     which of these two is accepted, and both stay well-typed, so only a pair
#     can see it.
#   * `AccOccurrence` / `RejOccurrence` -- WHICH occurrence got rewritten,
#     pinned with the `T true = Unit ; T false = Empty` discriminator and its
#     mirror `S`.  Rewriting the wrong one of two independent terms still
#     leaves a well-typed goal, so a plain type error would not distinguish
#     them.  Also covers a chained `rewrite e | e'`.
#   * `AccPlusZero` / `RejPlusZeroSym` -- the idiom `rewrite` exists for, and
#     its turned-round sibling.
#   * `AccReflexive` -- the `isReflexive` branch (issue #1740): ONE
#     with-pattern, not two.
#   * `AccWhere` -- the `[]` base case of `rewriteEqnsRHS`, which is
#     `checkWhere wh $ handleRHS rhs`.
#   * `RejNonEquation` -- `CannotRewriteByNonEquation`.
#
# # The layout
#
# `rewrite-oracle/bodies/X.body` is spliced onto `rewrite-oracle/prelude.inc`
# to make a single-file `X.agda` in a scratch directory: this port does not
# typecheck imports yet, so a two-file test would measure the wrong thing.
# This mirrors `scripts/with-oracle.sh`, which is the model.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/rewrite-oracle"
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
  # AGDA-MISMATCH is reported BEFORE RAGDA-FAIL on purpose: a fixture this
  # script's own author got wrong must not be read as a port bug.
  verdict=PASS
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-18s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

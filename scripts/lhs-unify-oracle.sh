#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for the LHS unifier, checked against real `agda` 2.9.0.
#
#   scripts/lhs-unify-oracle.sh [path-to-ragda]
#
# A case named `Acc*` (or `A1`) must exit 0 under *both* binaries; a case named
# `Rej*` must exit non-zero under both.  The exit *codes* are allowed to differ
# -- this port rejects many things with 86 (`unimplemented`) where `agda` gives
# 42 -- because the question here is what is accepted, not how it is worded.
#
# # Why an oracle suite and not just `cargo test`
#
# A wrong unifier usually still typechecks.  `f b mk = b` where the split
# forces `b := true` produces a well-typed clause whichever value it binds, so
# the only way to see the difference is to *use* the result:
#
#     T true = Unit ; T false = Empty
#     w : T (h true mk)   -- checks iff the unifier really chose `true`
#     b : S (h true mk)   -- the swapped sibling, which must NOT check
#
# Every `Acc*`/`Rej*` pair below with an `S`/`T` in it is that shape.
#
# # Why the cases that must FAIL are the point
#
# Accepting more is the easy half of a unifier.  The cases that decide whether
# it is *sound* are `RejK` (a `refl` pattern that needs the K rule),
# `RejWeakK`/`RejWeakK2`/`RejInjIx` (the *other* half of the K rule: an
# `Injectivity` step at an indexed family, which upstream licenses only when
# the higher-dimensional unification succeeds), `RejHead`/`RejRefl` (indices
# that do not unify), `RejCycle` (a solution that mentions the variable it
# solves), and `RejPartial*` (a constructor that must *not* be refuted, or the
# coverage checker will call a partial function total).
#
# `RejWeakK` was a real wrong accept at the tip this case was written against,
# and it is worth saying why it survived so long: `unify::WITHOUT_K` was a
# `const true`, so the file *looked* like it enforced `--without-K` everywhere.
# It enforced it at `Deletion` only.  A constant is not greppable as a consumer
# of the option, and the second gate was never asked after.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file `X.agda`
# in a scratch directory: this port does not type-check imports yet, so a
# two-file test would measure the wrong thing.  A `Rej*.agda` sitting directly
# in `lhs-unify-oracle/` is a standalone case that brings its own prelude
# (the `RejPos*` positivity probes need their own `OPTIONS` pragma).
#
# `RejK`, `RejWeakK`, `RejWeakK2` and `RejInjIx` are run with `--without-K`
# on BOTH sides.  They used to pass it to `agda` only, because this port
# refused `Deletion` unconditionally; now that `Deletion` is ported, K is
# available by default here exactly as it is in `agda` 2.9.0, and a case that
# is a rejection only under the flag has to give the flag to both binaries.
# The with-K and option-interaction rows are in `scripts/k-rule-oracle.sh`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/lhs-unify-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done
cp "$src"/*.agda "$work"/ 2>/dev/null

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  extra=""
  case "$stem" in RejK|RejWeakK|RejWeakK2|RejInjIx) extra="--without-K" ;; esac
  rm -rf "$work/_build"
  agda --no-libraries $extra -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" $extra -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*|A1) want=ok ;;
    Rej*)    want=no ;;
    *)       want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-16s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

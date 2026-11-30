#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for `variable` declarations, checked against real
# `agda` 2.9.0.
#
#   scripts/generalize-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port rejects several of these with 86 (`unimplemented`) where `agda`
# gives 42 -- because the question here is what is accepted, not how it is
# worded.
#
# # Why an oracle suite and not just the corpus
#
# A wrong generalisation still typechecks.  `{A : Set} {n : N} {xs : Vec A n}`
# and `{n : N} {A : Set} {xs : Vec A n}` are both well-formed-looking
# telescopes, and every file in `~/agda/test/Succeed` that uses a `variable`
# leaves its implicit arguments to be inferred -- so a telescope in the wrong
# *order* is invisible to the corpus, and a generalised variable bound at the
# wrong position is a wrong accept rather than a missing feature.
#
# Two techniques make the choice visible:
#
#   * **positional implicits.** `p {N} {zero} {nil}` checks iff the telescope
#     really is `{A} {n} {xs}` (`AccOrder`), and its sibling `p {zero} {N}
#     {nil}` must not (`RejOrder`).
#   * **the `T`/`S` discriminator.** `T true = Unit`, `T false = Empty`, and
#     `S` is the swap, so `g {true} {false} unit unit` checks iff the first
#     implicit is `b` and the second is `c` (`AccTS`/`RejTS`).  Two variables
#     of the *same* type, so nothing but the position tells them apart.
#
# # The cases that must FAIL are the point
#
#   * `RejRHS`      -- a `variable` where its generalised binding would be
#                      ill-scoped: a right-hand side has no telescope at all.
#   * `RejCycle`    -- two `variable`s whose types depend on each other
#                      cyclically; the "right" order does not exist.
#   * `RejBound`    -- a `variable` that must NOT be generalised, because the
#                      name is already bound by an explicit binder.
#   * `RejFrozen`   -- a use may not *solve* a named generalisable meta
#                      (it is frozen); without the freeze the variable silently
#                      vanishes from the telescope.
#   * `RejEta`      -- a variable of eta-expandable record type cannot be
#                      generalised at all.  This one found a live `Fail`-at-0.
#   * `RejUseOrder` -- the telescope follows the first *use* of each
#                      variable, not its declaration.  A live wrong accept at
#                      aa760acd (the names were sorted by binding site).
#   * `RejDepOrder` -- `Fail/Issue3655b`: the order by use is wrong once the
#                      constraints are solved, and `doPrune`'s equalTerm arm
#                      must fail.  Skipping that comparison accepts it.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file `X.agda`
# in a scratch directory: this port refuses a module with an `import` in it
# (`certifiable_decl`'s `D::Import` arm), so a two-file test would measure the
# wrong thing.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/generalize-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  # A body's `{-# OPTIONS ... #-}` lines go before the module header.
  { grep '^{-# OPTIONS' "$b"; printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; grep -v '^{-# OPTIONS' "$b"; } \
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
  printf '%-16s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

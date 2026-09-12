#!/usr/bin/env bash
# Accept/reject pairs for the cubical interval, checked against real `agda` 2.9.0.
#
#   scripts/cubical-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port rejects a great deal with 86 (`unimplemented`) where `agda` gives
# 42 -- because the question here is what is *accepted*, not how it is worded.
#
# # Why an oracle and not `cargo test`
#
# A wrong interval lattice still typechecks.  `primIMin i0 x` reducing to `i1`
# instead of `i0` produces a perfectly well-formed term, and no unit test on
# the arena would notice, because both are interval expressions of the right
# type.  The only way to see the difference is to make the checker *decide*
# which one it got:
#
#     postulate Q : I → Set
#     f : Q (primIMin i0 x) → Q i0     -- checks iff it really reduced to i0
#     f : Q (primIMin i0 x) → Q i1     -- the swapped sibling, must NOT check
#
# `I` lives in `IUniv`, so no equality type applies to an interval expression
# directly; a family indexed by `I` is what turns the question into a
# conversion.  This is the `T true = Unit ; T false = Empty` technique of
# `lhs-unify-oracle.sh`, moved to the interval, and every `Acc*`/`Rej*` pair
# below is that shape.
#
# # Why the cases that must FAIL are the point
#
# Computing *something* is the easy half of an interval lattice.  The cases
# that decide whether it is right are:
#
#   * `RejMinAbsorb` / `RejMaxAbsorb` -- the unit and the absorber swap between
#     ∧ and ∨ (`primIBin IOne IZero` against `primIBin IZero IOne`), so a
#     lattice with one table for both accepts one of these.
#   * `RejDeMorgan` -- `~(x ∧ y)` is `~x ∨ ~y`.  A negation that recursed into
#     the operands but kept the connective accepts it.
#   * `RejNegStuck` -- `~x` on a variable must stay *distinct* from `x`; a
#     negation that fell through to the identity accepts it.
#   * `RejPartialTotal` -- `Partial i0 A` is not an `A`.  This is what the
#     `dIsFinite`/irrelevant domain in `pPi'` is for, and the case a
#     `primPartial` that dropped the `IsOne` binder would accept.
#   * `RejTranspWrong` -- `transp` at a constant family is not a coercion
#     between different fibres.  A `primTransp` approximated as "return the
#     argument" accepts it.
#
# # What this suite deliberately cannot tell apart
#
# A Kan operation that *refuses* (this port, today: exit 86) and one that
# computes correctly both make every `Rej*` here fail, which is why
# `AccTranspConst` is in the list: it is the case that separates them, and a
# port that cannot check it is over-rejecting.  Read the two together.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file
# `X.agda`.  The prelude is `Agda/Primitive/Cubical.agda`'s own text rather
# than an import of it: this port cannot yet load that module (`ISONEEMPTY`),
# and a two-file test would measure the import rather than the interval.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/cubical-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --cubical #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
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
  # A `Rej*` that this port refuses at 86 is still a rejection, and sound.
  # An `Acc*` it refuses is an over-rejection, reported as OVER-REJECT so that
  # it is not confused with the wrong-accept column, which is the fatal one.
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

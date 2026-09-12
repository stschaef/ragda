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
#     postulate Q : I -> Set
#     f : Q (primIMin i0 x) -> Q i0     -- checks iff it really reduced to i0
#     f : Q (primIMin i0 x) -> Q i1     -- the swapped sibling, must NOT check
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
#     /\ and \/ (`primIBin IOne IZero` against `primIBin IZero IOne`), so a
#     lattice with one table for both accepts one of these.
#   * `RejDeMorgan` -- `~(x /\ y)` is `~x \/ ~y`.  A negation that recursed into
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
# computes correctly both make every `Rej*` here pass, which is why
# `AccTranspConst` is in the list: it is the case that separates them, and a
# port that cannot check it is over-rejecting.  Read the two together.
#
# # What the Acc/Rej split says today, and the one thing in the way
#
# Every `Rej*` PASSes, and seven of them do it at **exit 42**, the same code
# `agda` gives -- so this port is getting far enough to make a real conversion
# decision about an interval expression, not refusing wholesale.
#
# Every `Acc*` is OVER-REJECT, and the reason is *not* the lattice.  Run one by
# hand and the message is
#
#     this module's own post-passes are all discharged, but it was checked
#     against an import cone with holes in it
#     ... Agda.Primitive.Cubical (3 decl(s) skipped, first: UnsolvedConstraints)
#
# "this module's own post-passes are all discharged" is the file *checking*:
# `primIMin i0 x` really did reduce to `i0`, `primINeg (primIMin x y)` really
# did become `primIMax (primINeg x) (primINeg y)`, and so on for every `Acc`
# case.  What refuses is the import cone, and the hole in it is one pragma:
#
#     {-# BUILTIN ISONEEMPTY isOneEmpty #-}
#
# `checkExpr isOneEmpty` against
# `{l : Level} {A : Partial i0 (Set l)} -> PartialP i0 A` inserts the two
# implicits; `_A` is solved against the expected codomain by pattern
# unification, and `_l` -- which occurs *only* in `_A`'s type, never in a term
# either side compares -- is left open, with a constraint stuck on it.
# `agda` inserts the same two and accepts, so the difference is in what
# happens to `_l` afterwards, not in the type this port builds for the
# builtin (which has been printed and checked against upstream's, binder for
# binder).
#
# So: one pragma stands between this suite and real evidence about the Kan
# operations.  Everything below `PARTIAL`/`PARTIALP` in the prelude already
# checks -- an inline copy of it reaches exit 0.
#
# # Why the bodies are all postulates
#
# **This constraint has been lifted, and the bodies have not been rewritten.**
#
# When the suite was written, `--cubical` implied `--without-K` and
# `TerminationPolicy::unreadable` refused any *definition* under `--without-K`,
# because `setResultMask` and `argumentMasksForPath` were unported and their
# absence would have made the checker more accepting.  Measured at the time:
# the identical file exited 0 without the flag and 86 with it.  A case written
# `f : Q a -> Q b ; f q = q` was therefore refused whatever the interval did.
#
# Those two functions are now ported (`termination::term_check::masks`), and
# `scripts/term-mask-oracle.sh`'s `AccStructuralCubical` — a `--cubical` file
# containing a function — reaches exit 0.  So a future case here *may* be
# written as a definition.  The existing `postulate ok : use <endpoint> q`
# bodies are kept because they force exactly the same conversion with no call
# graph at all, which is still the sharper instrument for measuring the
# interval; and because rewriting them would not move a single row, the nine
# `Acc*` over-rejections being the `ISONEEMPTY` hole in the import cone
# described above and not termination.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file `X.agda`.
# The prelude *imports* `Agda.Primitive.Cubical` rather than inlining it:
# `agda` loads that module for every file, so a second
# `{-# BUILTIN INTERVAL I #-}` is `[DuplicateBuiltinBinding]` and the suite
# would measure that instead of the interval.  Each binary uses its own prim
# library -- `agda` its data directory, `ragda` `-i $AGDA/src/data/lib/prim`,
# which is how `scripts/score.sh` runs it too.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/cubical-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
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
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  # A `Rej*` this port refuses at 86 is still a rejection, and sound.  An
  # `Acc*` it refuses is an over-rejection, reported as OVER-REJECT so that it
  # is never confused with the wrong-accept column, which is the fatal one.
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information, not a red build:
  # the ISONEEMPTY hole in the import cone makes every `Acc*` one today.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

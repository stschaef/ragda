#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `--guardedness`, checked against real `agda` 2.9.0.
#
#   scripts/guardedness-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 1 or 42, and the
# question here is what is *accepted*, not how it is worded.
#
# # Why this suite is the mirror image of `term-mask-oracle.sh`
#
# The masks are an input that makes the termination checker *reject* more:
# every consumer answers `Order::Unknown` when the mask is set, `Unknown` is
# the zero of the semiring, and so the safe move on any shape the port cannot
# work out is to mask.  `masks.rs` is written that way throughout, and its
# header says so.
#
# **`--guardedness` does not have that property.**  It is the one input to the
# criterion that licenses *acceptance*: with it on, a decrease in the (0,0)
# corner of an idempotent call matrix is evidence of termination all by itself,
# where otherwise `terminationCounterexample` splits that corner off the
# diagonal and ignores it.  So the discipline is the opposite one:
#
#   * granting LESS guardedness than upstream rejects more — an over-rejection,
#     visible here as an `Acc*` row going OVER-REJECT, and costly but sound;
#   * granting MORE guardedness than upstream accepts a **non-productive
#     corecursive definition**, and a non-productive corecursive definition at
#     the wrong type is a proof of `⊥`.
#
# `RejBottomFromInductiveGuard` is that second sentence written out to the end:
# its `Bot` has one constructor and no base case, `elim` turns an inhabitant of
# it into an inhabitant of anything, and the one line that must be refused is
# `bad = wrap bad`.
#
# # The must-fail cases, which are the point
#
# Every `Rej*` row is a program that must not be accepted, and between them
# they cover each of the four tests `TermCheck.hs:1181` walks before it grants
# guardedness to a constructor, plus the copattern route and the flag itself:
#
#   * `RejUnguardedCorecursion` — the recursive call is not under anything
#     guarding at all: `tl loop = tl loop` has `projsCaller - projsCallee = 0`.
#     `--guardedness` is ON, so this is not a row that passes by the flag being
#     ignored.
#   * `RejInductiveConstructorGuard` — guarded by a **non-coinductive**
#     constructor.  `constructor c ind args` multiplies by `Order.lt` only for
#     `CoInductive`; `IsData` merely preserves.
#   * `RejInductiveRecordGuard` — guarded by a record constructor whose record
#     is `inductive`.  The third of the three tests, and the one a port that
#     read `RecordData::induction`'s `None` as coinductive would fail.
#   * `RejCoinductiveConstructorGuard` — guarded by a genuine **coinductive**
#     record constructor, which 2.9.0 still rejects: `function`'s
#     `Order.decreasing guarded -> Order.le` arm ("only a delayed definition
#     can be guarded") throws the `lt` away again on the call to a *function*.
#     This is the row that catches a port which granted at the constructor and
#     forgot that arm.  Nothing else here would notice.
#   * `RejInductiveProjectionGuard` — issue #1209: `compareArgs` counts only
#     *coinductive* projections.  Count every projection instead and
#     `snd bad = bad` at an inductive record is accepted.
#   * `RejCopatternNoGuardedness` — `AccCopatternGuarded` with the flag
#     flipped.  See below.
#
# # The with/without pair
#
# `AccCopatternGuarded` and `RejCopatternNoGuardedness` are the same program
# with `--guardedness` and `--no-guardedness`, and upstream accepts the first
# and rejects the second.  A port gets both only by *reading* the option:
# granting unconditionally fails the `Rej` half, never granting fails the `Acc`
# half.  This is the shape `term-mask-oracle.sh`'s
# `RejVarArgNoK`/`AccVarArgWithK` pair has, for the same reason.
#
# # What this suite cannot tell apart
#
# A port that refuses everything (exit 86) passes every `Rej*` row.
# `AccStructuralGuardedness` is the row that separates refusal from
# correctness, and it is the headline question of the change that added this
# file: **does a `--guardedness` file containing a definition reach exit 0 at
# all?**  Before `term_function`, `TerminationPolicy::unreadable` named
# `--guardedness` and every one of these nine files exited 86.  Read the two
# columns together or not at all.
#
# # The standing over-rejection, and the four rows that stop early
#
# `AccCopatternGuarded` is exit 86 here and it is **not** the guardedness
# machinery that refuses it: `rules::lhs` does not accept a copattern
# projection on the left ("left-hand side pattern that eliminates a
# non-function type"), so no file in this port reaches the termination checker
# by that route.  Its three `Rej` counterparts written the same way —
# `RejCopatternNoGuardedness`, `RejUnguardedCorecursion`,
# `RejInductiveProjectionGuard` — stop at the same gate, so they are
# rejections for the wrong reason and are carried as documentation of the
# shape rather than as evidence.
#
# The rows that *do* carry evidence today reach a real exit 42, i.e. a real
# `[TerminationIssue]` from the ported criterion: `RejBottomFromInductiveGuard`,
# `RejInductiveConstructorGuard`, `RejInductiveRecordGuard` and
# `RejCoinductiveConstructorGuard`.  The last is the sharpest — it is a
# *coinductive* record constructor, so every test upstream walks before it
# grants guardedness is satisfied except the final
# `Order.decreasing guarded -> Order.le` arm.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/guardedness-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work/"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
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
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information: it is the sound
  # direction for an input that licenses acceptance.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-32s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

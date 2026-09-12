#!/usr/bin/env bash
# `--without-K`'s termination masks, checked against real `agda` 2.9.0.
#
#   scripts/term-mask-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 1 or 42, and the
# question here is what is *accepted*, not how it is worded.
#
# # Why an oracle and not `cargo test`
#
# `setResultMask` and `argumentMasksForPath` decide, per argument of every
# definition, whether that argument may provide structural descent.  A wrong
# mask does not crash and does not produce a malformed anything: it produces a
# *different verdict* from the termination checker, and only in one direction
# does that matter.
#
# A mask is `True` for "ignore this argument".  Every consumer of the mask
# answers `Order.Unknown` when it is set, where the unmasked answer would be
# `Le` or `Decr k`.  `Unknown` is the zero of the semiring, so:
#
#   * masking MORE than upstream rejects more — an over-rejection, visible in
#     this suite as an `Acc*` row going OVER-REJECT, and costly but sound;
#   * masking LESS than upstream accepts programs Agda rejects, and the
#     programs in question are non-terminating ones.
#
# The second is not an approximation.  `RejNooNoK` is issue #1023: if its
# third argument (of type `X`, a variable) is not masked, `noo` passes the
# termination check and the file's last line, `absurd : Zero`, is a closed
# inhabitant of the empty type.  That is why a unit test on the mask *list*
# would not be enough — the list has to be wired to a verdict, and the verdict
# has to be compared against the binary that gets it right.
#
# # The must-fail cases, which are the point
#
# Every `Rej*` row is a program that must not be accepted, and they fail for
# five different reasons:
#
#   * `RejVarArgNoK` — **the load-bearing one**.  The recursion descends on an
#     argument declared at type `X`, a *variable*; a `refl` match converts it
#     to a data type at the call site, but the mask is computed from the
#     declared type.  Unmask it and the recursion looks structural.  This is
#     the one shape this port can measure end to end today: it reaches a real
#     `[TerminationIssue]`, so the mask is demonstrated rather than merely
#     not-contradicted.
#   * `RejNooNoK` / `RejNooCubical` / `RejNooLocal` — issue #1023 itself, in
#     its `--without-K`, `--cubical` and `where`-bound forms
#     (`~/agda/test/Fail/Issue1023{,-MaskNonData}.agda`).  Same masked-variable
#     shape as `RejVarArgNoK`, but with `wrap`/`iso` arranged so that unmasking
#     makes the file's last line, `absurd : Zero`, a closed inhabitant of the
#     empty type.  These three currently stop at exit 86 rather than 42:
#     extraction hits two unsolved *sort* metas in the `mutual data WOne /
#     FOne` block and refuses (`Incompleteness::UnsolvedMeta`), which is a
#     pre-existing gap in call extraction, not in the masks.  They are still
#     rejections, and `RejVarArgNoK` is the row that carries the evidence.
#   * `RejCopatternNoK` — the same unsoundness behind a copattern projection
#     (`~/agda/test/Fail/WithoutK-CopatternNonterminating.agda`), so it is the
#     argument mask *after* the projection slot that has to hold.
#   * `RejSortPositionNoK` — the mask list is positional.  Argument 1 has type
#     `Set` (masked, and unlike a `Def` there is no reduction that could
#     rescue it), argument 2 is data (unmasked), and the recursion grows on
#     argument 2.  `AccSortPositionNoK` is its mirror, one token apart, with
#     the recursion shrinking.  Reverse the mask list, index it from the wrong
#     end, or build it from a type whose module telescope has been
#     instantiated, and the `Acc` half is rejected.  That defect class has
#     already shipped here once, in positivity's parameter environment.
#   * `RejPathArgCubical` — a recursive call under a path-indexed family whose
#     argument is not structurally smaller, i.e. the shape a cubical file is
#     actually written in.
#
# `RejSelfLoopCubical` and `RejGrowCubical` are the floor: `loop n = loop n`,
# and a call that grows.  No mask makes either terminate, so they say the
# refusal was *narrowed* rather than deleted — a port that had simply stopped
# running the termination checker under `--cubical` would pass every other
# `Rej` row here by accident and fail these two.
#
# # The with-K / without-K pair
#
# `RejVarArgNoK` and `AccVarArgWithK` are the same file with the dialect flag
# flipped, and upstream rejects the first and accepts the second.  A port gets
# both only by *reading* the option: masking unconditionally fails the `Acc`
# half, never masking fails the `Rej` half.  `RejNooNoK`/`AccNooWithK` are the
# same pair on the issue #1023 program; both halves stop at exit 86 here for
# the sort-meta reason above, so they are carried as documentation of the
# original and the measurable pair is the first one.
#
# # What this suite cannot tell apart, and the two standing over-rejections
#
# A port that refuses everything (exit 86) passes every `Rej*` row.
# `AccStructuralCubical` is the row that separates refusal from correctness,
# and it is also the headline question of the change that added this file:
# **does a `--cubical` file containing a function reach exit 0?**  Read the two
# columns together or not at all.
#
# Three `Acc*` rows are OVER-REJECT for reasons outside the masks, and are kept
# so that the reason is written down rather than rediscovered:
#
#   * `AccNooWithK` — the unsolved sort metas described above.
#   * `AccRecordArgNoK` — `rules::lhs` does not support a constructor pattern
#     at a record type ("constructor pattern at a non-`data` type ... is not
#     implemented"), so the file never reaches the termination checker.  Its
#     job in the suite is to be the row that would catch an `isDataOrRecord`
#     which looked only for `Datatype` and not `Record`; it will start doing
#     that job when the LHS gap closes.
#   * `AccRecordTelCycle` — the one row about `terSetTarget` rather than the
#     masks.  It is a deliberate refusal, added with this suite, closing a
#     *missing call*: without `termFunction` this port never sets
#     `TargetRecord`, so `termRecTel` never runs and a record's field-telescope
#     calls are absent from the graph.  Read its header.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/term-mask-oracle/cases"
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
  # `agda` finds `Agda.Primitive.Cubical` in its own data directory;
  # `ragda` is pointed at the same prim library `scripts/score.sh` uses.
  # `-i $agdarepo/test` is what lets a case `open import Common.*` if one ever
  # needs to; none do today, and it costs nothing.
  agda --no-libraries -i "$work" -i "$agdarepo/test" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" -i "$agdarepo/test" "$f" \
    >/dev/null 2>&1; rr=$?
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
  # direction, and this port has several deliberate ones (see
  # `termination/term_check/masks.rs`'s header for the list).
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-24s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

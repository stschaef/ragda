#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for the cubical `Partial` left-hand side (`splitPartial`
# and `checkSystemCoverage`), checked against real `agda` 2.9.0.
#
#   scripts/partial-lhs-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port rejects a great deal with 86 (`unimplemented`) where `agda` gives
# 42 -- because the question is what is *accepted*, not how it is worded.
#
# # What is under test
#
# A clause of a function into `Partial φ A` may constrain interval variables:
#
#     sys : (i : I) -> Partial (i ∨ ~ i) Set
#     sys i (i = i0) = Unit
#     sys i (i = i1) = Unit
#
# The clauses of such a definition are **not** tried in order.  They are
# simultaneous definitions, each on a face of the cube, and two things have to
# hold that no amount of type-checking the clauses individually implies:
#
#   1. the disjunction of the clause faces is *equal* to φ -- `AccSysCover`
#      against `RejSysCover` (a clause deleted) and `RejFaceNotBelow` (a clause
#      on a face φ does not imply);
#   2. where two clauses' faces overlap, their bodies agree **on the
#      intersection** -- `AccOverlapClauses`/`RejOverlapClauses` and their
#      pattern-lambda twins.
#
# # Why "it typechecks" is not evidence, for either of them
#
# Both failures produce perfectly well-typed terms.  `Partial` elements are
# *definitionally* extended, so a system whose two clauses disagree on
# `i = i1 ∧ j = i1` makes the two bodies convertible, and from
# `Set ≡ (Set → Set)` everything follows: the definition is **inconsistent**,
# not mistyped.  Nothing in a type error and nothing in a corpus sweep sees it.
# The `Acc`/`Rej` pair below is what sees it, and it is built so that the
# disagreement is the *only* difference between the two files.
#
# `AccOverlapDefEq`/`RejOverlapDefEq` pin the check from both sides at once:
# the agreement is **definitional**, so `D Set` (with `D A = A`) agrees with
# `Set` and must be accepted, while `D (Set → Set)` must not.  An
# implementation that compared clause bodies *syntactically* fails the `Acc`
# half; one that gave up and accepted whenever the bodies were not syntactically
# equal fails the `Rej` half.  Neither can pass both.
#
# `AccWhichBranch`/`RejWhichBranch` and `AccWhichFace2`/`RejWhichFace2` are the
# `T true = Unit ; T false = Empty` discriminator, moved to a system: the two
# clauses give *different* types, and `f i1 1=1` forces one of them, so the
# pair says **which face** the system computed at rather than merely that it
# computed something of the right type.  A `splitPartial` that got the
# endpoint backwards -- `i0` where `i1` was written -- produces a well-typed
# definition and only this pair notices.  `AccWhichFace2` uses two disjoint
# two-constraint faces, so no agreement check can mask a branch swap.
#
# # The guards, each with its own row
#
#   * `RejSplitOnPartial` -- a face pattern at a domain that is not `IsOne φ`
#     (`domIsFinite`).  Without the guard a face constraint in an ordinary
#     argument would be accepted and substituted into.  The domain here is
#     `Unit`; an earlier draft of this case used an *unbound* variable and
#     `agda` rejected it with `[NotInScope]`, a rejection for the wrong reason,
#     which is why the fixture binds `i` and moves the face to a `Unit`
#     argument.
#   * `RejFaceUnsatisfiable` -- `(i = i0) (i = i1)` in one clause.
#   * `RejFaceDisjunction` -- `(i ∨ j = i1)`: several substitutions correspond
#     to φ, so there is no single refinement to make.
#   * `RejExpectedIntervalLiteral` -- `(i = j)`, a face whose right-hand side
#     is not `i0`/`i1`.
#   * `AccAbsurdSystem` -- `sys3 : Partial i0 Set₁ ; sys3 = λ { () }`, the
#     empty system, which must be *accepted*.
#
# # Every `Acc*` row is an OVER-REJECT today, for one reason that is not this
#
# `pipeline.rs`'s `D::Import` arm refuses **any** explicit import whose module
# name starts with `Agda.Primitive`, and that includes
# `Agda.Primitive.Cubical`, which is the only route to `I`, `IsOne` and
# `Partial`.  So no cubical `Acc*` case in this repository can exit 0, here or
# in `scripts/cubical-oracle.sh` (whose 24 `Acc*` rows are red for exactly the
# same reason -- measured, not assumed: 24 OVER-REJECT / 33 PASS, identical
# before and after the work this suite was written for).
#
# That makes the `Acc*` half **blind**, and an all-`Rej` suite cannot tell a
# correct implementation from a blanket refusal.  So this runner adds a second
# section the blind half cannot swallow:
#
# # The DISCRIMINATION section
#
# For each `Acc`/`Rej` twin it checks that ragda's *outcome* differs between
# the two files.  The twins differ in one token, so if the checker refused the
# feature outright -- or accepted it outright -- both halves would come out
# identical.  A differing outcome is positive evidence that the check ran and
# decided, and it survives the import refusal, because the refusal is the same
# for both halves of a twin.  When the `Acc*` rows go green this section
# becomes redundant rather than wrong, and should stay: it is cheap, and it is
# the half that fails loudly if someone replaces the agreement check with
# `Ok(())`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/partial-lhs-oracle"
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
declare -A rcode
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >"$work/$stem.out" 2>&1; rr=$?
  rcode[$stem]=$rr
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # **AGDA-MISMATCH wins**, and is written last for that reason: a case whose
  # *name* is wrong -- `agda` rejecting something called `Acc*` -- must not be
  # reported as this port being behind.  See `scripts/cubical-oracle.sh`, where
  # two cases were mis-named exactly that way and the suite said nothing.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done

# The discrimination section.  See the header.
#
# The report is built into an array and printed afterwards rather than piped
# into `sort`: a pipeline runs its left-hand side in a **subshell**, so a
# `fail=1` set inside one is lost and the suite exits 0 with an
# INDISTINGUISHABLE row on the screen.  That is the same shape of defect as
# `cubical-oracle.sh`'s overwritten AGDA-MISMATCH -- a suite that prints a
# failure and does not fail.
#
# `blind` is the explicit list of twins that cannot discriminate today, each
# for a *named* refusal.  A twin on the list is reported and does not fail the
# suite; a twin **off** the list that goes indistinguishable does.  The list is
# here rather than the whole section being advisory because a suite that is red
# from the day it is written trains everyone to ignore it — which is what
# `cubical-oracle.sh`'s own comment says happened to its AGDA-MISMATCH row.
# When the refusal below is lifted, delete the entries; the section will then
# say PASS and the list will be empty, which is the end state.
#
# The list is EMPTY, and keeping it that way is the point.  It used to hold
#
#   OverlapLam, WhichBranchLam -- the pattern-matching-lambda spelling,
#
# whose interval variables `check_extended_lambda` lifts into the *ambient*
# context, so that `rules/lhs/partial.rs`'s `split_partial` refused them and
# both halves of each twin hit that one refusal.  `check_extended_lambda` now
# flattens Γ into the problem for a lambda whose clauses carry a face
# constraint (`def.rs`'s `flatten_gamma`), and the two twins discriminate.
#
# Measured in both directions, which is why the entries are gone rather than
# merely unused:
#
#   * stub `check_system_coverage` to `Ok(())` and `RejOverlapLam` stops
#     rejecting -- so the row is really carried by that check and not by some
#     incidental type error on the way;
#   * take the *cheap* fix instead -- have `split_partial` silently drop a face
#     constraint on an ambient variable rather than refuse it -- and both
#     halves of both twins come out at 42, INDISTINGUISHABLE.  With these two
#     names still on `blind` the suite exited **0** on that build.  An empty
#     list is what makes the cheap fix fail this suite.
blind=" "
echo
lines=()
for stem in "${!rcode[@]}"; do
  case "$stem" in Acc*) ;; *) continue ;; esac
  twin="Rej${stem#Acc}"
  [[ -v "rcode[$twin]" ]] || continue
  name=${stem#Acc}
  a=${rcode[$stem]} r=${rcode[$twin]}
  if [[ "$a" == "$r" ]]; then
    if [[ "$blind" == *" $name "* ]]; then
      lines+=("$(printf 'DISCRIMINATE %-24s %s/%s both exit %s  BLIND (known: pattern-lambda system refused)' \
        "$name" "$stem" "$twin" "$a")")
    else
      lines+=("$(printf 'DISCRIMINATE %-24s %s/%s both exit %s  INDISTINGUISHABLE' \
        "$name" "$stem" "$twin" "$a")")
      fail=1
    fi
  else
    tag=PASS
    # A twin on the blind list that starts discriminating is *progress*, and
    # the list should shrink; say so rather than staying quiet about it.
    [[ "$blind" == *" $name "* ]] && tag="PASS (no longer blind -- drop it from \$blind)"
    lines+=("$(printf 'DISCRIMINATE %-24s %s=%s %s=%s  %s' \
      "$name" "$stem" "$a" "$twin" "$r" "$tag")")
  fi
done
printf '%s\n' "${lines[@]}" | sort
exit $fail

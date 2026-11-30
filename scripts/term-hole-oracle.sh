#!/usr/bin/env bash
# Termination checking of a module that still contains a **hole**, checked
# against real `agda` 2.9.0.
#
#   scripts/term-hole-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ — this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 42 — and the
# question here is what is *accepted*, not how it is worded.
#
# # What this suite is the must-fail for
#
# `termination/term_check.rs`'s `ExtractCalls Term` used to record
# `Incompleteness::UnsolvedMeta("ExtractCalls Term: MetaV")` when call
# extraction met a metavariable, which made the enclosing block
# `CannotDecide`, which refused the module.  Upstream's arm is
#
#     -- Unsolved metas are not considered termination problems, there
#     -- will be a warning for them anyway.
#     MetaV x args -> return empty
#
# (`Agda/Termination/TermCheck.hs:1214`).  Returning `empty` is the
# *accepting* direction, so it needs the argument spelled out, and this suite
# is where the argument is checked rather than asserted.  The argument has
# three steps:
#
#   1. **The meta is unsolved.**  Both `extract` implementations open with
#      `instantiate t` (upstream `TermCheck.hs:1153`, here
#      `term_check.rs`'s `extract_one_term`), which follows every solved link,
#      so a `MetaV` that survives it has no solution to hide a call in.  (The
#      sort arm does not take this exception; see "The sort rows" below.)
#   2. **The meta can never acquire one.**  `rules::decl::check_mutual_block`
#      runs `in_declaration` — whose last act is `freeze_metas` — *before*
#      `mutual_checks`, which is what runs the termination checker.  That is
#      upstream's `void $ freezeMetas ... ; theMutualChecks` order, ported.  A
#      frozen meta is refused by `meta_vars.rs`'s assignment guard, so the
#      hole is still a hole when the module ends.
#   3. **A module with a hole in it is not certified.**  `agda-cli`'s
#      `typecheck.rs` `solved_metas` — the `checkSolvedMetas` row of the
#      `Ledger` — refuses `Verdict::Checked` when any meta is not `InstV`, or
#      any interaction point is unsolved.  So "I dropped the calls inside a
#      hole" cannot turn into "exit 0" *unless the file asked for it with
#      `--allow-unsolved-metas`*, which is the one branch of `solved_metas`
#      that returns `Ran` with `open > 0`.
#
# Step 3 is why **every case here carries `--allow-unsolved-metas`**.  The
# flag is not decoration: it is the only way to reach the state the suite is
# about, a module this port accepts although it still contains a live
# metavariable.  Without it every row would be rejected for a reason that has
# nothing to do with termination and the suite would measure nothing.  `agda`
# 2.9.0 honours the flag the same way (`checkPragmaOptions`'s
# `conformWarningsToOption unsolvedWarnings`, which removes
# `UnsolvedMetaVariables_`, `UnsolvedInteractionMetas_` and
# `UnsolvedConstraints_` and *only* those), and leaves `TerminationIssue_` in
# `errorWarnings` — which is exactly why the `Rej*` rows are still exit 42
# there.
#
# # 2026-10-21: the argument's step 3 was wrong, and every Acc row is now 86
#
# Step 3 assumes `agda` has the same meta open.  It need not: a meta this port
# leaves open and `agda` solves (an instance from `open import M {b = f x}`,
# whose instance unfolds to `f x`) hides a call `agda` sees, and the loop was
# exit 0 here (`scripts/soundness-leads-oracle.sh`, `RejOpenInstanceLoop`).
# The `MetaV` arm gives up again.  `rec_check::recursive`'s `OpenMetaGate`
# then won back the rows whose block is acyclic once the open meta is read as
# mentioning nothing (AccHoleNoRec, AccHoleCallArg, AccHoleMutual,
# AccSortHoleNoRec, AccSortLinkCall).  AccHoleRHS and AccSortHoleRec stay an
# honest OVER-REJECT (86): their block is recursive for another reason, so
# extraction meets the meta and gives up.  AccHoleCallArgMeta (42) was an
# over-reject before any of this.  Over-rejection does not fail this suite;
# the Rej rows are what it guards.
#
# # The rows
#
# `AccHoleNoRec` is the floor in the accepting direction: a module with a hole
# and **no recursion at all**.  A port that refuses on meeting a metavariable
# fails it, and that is the whole cost this change was paying.
#
# `AccHoleRHS`/`RejHoleRHS` and `AccHoleCallArg`/`RejHoleCallArg` are one
# token apart each.  `RejHoleCallArg` is the load-bearing one: the recursive
# call's *argument* is the hole, so the metavariable reaches both call
# extraction and the structural-order comparison against `suc n`.  A port that
# read a metavariable argument as "decreasing" would pass every other row here
# and fail that one.
#
# `RejHoleLoop`, `RejHoleGrow`, `RejHoleMutual` and `RejHoleInType` all end in
# a closed inhabitant of the empty type, so accepting one is a proof of false.
# They cover the four shapes separately because they are refused by different
# machinery: a self-loop, a growing call, `RecCheck`'s SCC partition, and a
# meta in a *type* rather than a clause body.
#
# `AccHoleMutual` is the row that separates "the mutual block terminates" from
# "the port refuses every mutual block with a hole in it"; read it with
# `RejHoleMutual` or not at all.
#
# # The sort rows
#
# `ExtractCalls Sort`'s `MetaS` arm (`TermCheck.hs:834`) is `return empty`
# upstream, but upstream's clauses have been through `instantiateFull`
# (`Rules/Def.hs:355`), so a sort meta solved during the clause is a concrete
# `Univ` to it.  This port's stored clauses keep `MetaS` links, so
# `term_check.rs`'s `extract_sort` follows every solved link and still gives
# up on an open one.
#
# `*SortHole*` rows put a `(x : _)` hole — an open type meta whose *sort* is
# a solved link — beside recursion.  The `Acc` pair was exit 86 before the
# follow was made unconditional; the `Rej` rows check that following (or
# giving up on) the sort never costs the call beside it.
#
# `RejSortLinkCall` is the must-fail for the follow itself: its only
# non-descending call is visible only inside a solved sort link.  Building
# `extract_sort` with the `MetaS` arm reading `return empty` and no follow
# (upstream's text without upstream's `instantiateFull`) turns it into
# WRONG-ACCEPT; `agda` 2.9.0 rejects it with `[TerminationIssue]`.
# `AccSortLinkCall` is its descending twin.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/term-hole-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# `term-hole-oracle/bodies/X.body` is spliced onto `term-hole-oracle/prelude.inc`
# to make `X.agda`, so that an Acc/Rej pair differs by exactly the tokens in
# its own body and nothing else.  The `OPTIONS` pragma has to precede the
# module header, so it is emitted here rather than living in either file.
for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --allow-unsolved-metas #-}\n'
    printf 'module %s where\n\n' "$stem"
    cat "$src/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  # Do NOT pass `-i .../lib/prim` to the reference binary: it dies with
  # `AmbiguousTopLevelModuleName` against its own data directory.  `ragda`
  # needs it.
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  # AGDA-MISMATCH is reported *before* OVER-REJECT on purpose: a case whose
  # own name disagrees with the reference binary is a broken fixture, and
  # reading it as an over-rejection of this port has wasted entire sessions.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$verdict" != "AGDA-MISMATCH" && "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information: it is the sound
  # direction.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

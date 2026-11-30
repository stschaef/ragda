#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The termination checker's remaining gaps, checked against real `agda` 2.9.0.
#
#   scripts/termination-gaps-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  Exit codes may differ (86 is a rejection).
# Only WRONG-ACCEPT and AGDA-MISMATCH fail the suite; OVER-REJECT is printed.
#
# # What each pair is about, and the must-fail that flips its `Rej` row
#
# Every `Acc` row below is a program this port used to refuse and `agda`
# accepts; every `Rej` row is a program of the same shape that `agda`
# rejects, and (where a mutation is named) was shown to go WRONG-ACCEPT
# under a cheap wrong version of the change.
#
#   * `AccInlineUnderapplied`, `RejInlineUnderapplied{NoPragma,Diag}` —
#     `unfoldInlined` of an *under-applied* `{-# INLINE #-}` function is a
#     lambda (`CompiledClause/Match.hs:87`, `m < n`), so `cong fun p` in a
#     HIT clause is `λ i → fun (p i)` and terminates (ccl
#     Cubical.HITs.SetTruncation.Properties, rec→Gpd.Helim.fun).  NoPragma:
#     the same without INLINE; Diag: the inlined call on a non-smaller
#     `sq x y p q k k`.  Must-fail (measured): unfolding every
#     under-applied function, INLINE or not -> RejInlineUnderappliedNoPragma
#     WRONG-ACCEPT.
#   * `{Acc,Rej}Reduce*` — `tryReduceNonRecursiveClause`
#     (`Termination/TermCheck.hs:1109-1144`): a call into the SCC is reduced
#     by a *non-recursive* clause and the calls are extracted from the
#     reduct.  Must-fail (measured): drop the reduct instead of extracting
#     it -> `RejReduceKeepsCall` WRONG-ACCEPT.  `RejReduceRecClause` pins that
#     a recursive clause does not fire; `RejReduceDataCopy` is
#     `Fail/Issue7751`, whose loop is visible *only* in the reduct.
#     `RejReduceCaseTreeStuck` pins case-tree (not first-match) reduction;
#     the first-match port also rejects it (this port's matcher answers
#     `DontKnow` for the first clause), so no mutant flips it yet.
#   * `{Acc,Rej}EtaExpandClause` — `etaExpandClause` in `termClause`.
#     Must-fail (measured): apply the body to the new variables in reverse
#     order ->
#     `RejEtaExpandClause` WRONG-ACCEPT.
#   * `{Acc,Rej}DotPattern*` — `subTerm`'s `equal t (DotP _ t')` is
#     structural equality, not arena-handle equality.  Must-fail (measured):
#     answer
#     `true` for every dot pattern -> `RejDotPatternLoop` WRONG-ACCEPT.
#   * `{Acc,Rej}SolvedMetaArgument` — `function`'s `instantiateFull` of the
#     call arguments.  Must-fail: answer a solved-meta argument with
#     upstream's unsolved-meta optimism (`Order.decr True (patternDepth p)`)
#     instead of instantiating it -> `RejSolvedMetaArgument` WRONG-ACCEPT
#     (not run here; `term-reduce-oracle.sh`'s `RejInstantiateFullCallArg`
#     carries measured mutants for the same port).
#   * `RejIrrelevantCall` — `agda` counts calls in irrelevant positions.  The
#     evidence for keeping `rec_check`'s open-meta gate condition M3; see the
#     case header.  Must-fail (measured): skip irrelevant `Apply` arguments in
#     `function` -> WRONG-ACCEPT.  (Skipping only `DontCare` does not flip it:
#     this port does not wrap the argument in `DontCare`.)
#   * `{Acc,Rej}CopatternModuleSelf` — not termination: `self` for a
#     copattern clause in a parameterised module (`Rules/LHS.hs:1120`), which
#     stood between this port and `Succeed/Issue906EtAl`.  No mutation of
#     `self` was found that turns the `Rej` row into an accept (a wrong
#     `self` makes nothing reduce, which rejects); the row is the floor.
#   * `{Acc,Rej}AbsurdLeafFirst` — not termination, though the case tree is
#     what `tryReduceNonRecursiveClause` now reduces with: `compile`'s leaf
#     takes the *first* clause and is `Fail` if it is absurd
#     (`CompiledClause/Compile.hs`).  This port took the first clause with a
#     body; `RejAbsurdLeafFirst` was exit 0 under that (measured, before the
#     fix): a WRONG-ACCEPT of `refl : g false t ≡ 0`.
#   * `AccReduceDataCopy` — also `rec_check`'s discharge of a copied data
#     type's `MaybeRecursive` clause when the copy is in no cyclic SCC (the
#     `copy_def_` ledger had no writer, so the audit refused every such file).
#     A copy in a cyclic SCC keeps the ledger; no mutant was run for it.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/termination-gaps-oracle/cases"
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

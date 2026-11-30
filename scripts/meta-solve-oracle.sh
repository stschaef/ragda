#!/usr/bin/env bash
# Meta solving (TypeChecking/MetaVars.hs, MetaVars/Occurs.hs, Constraints.hs).
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
# AccPruneSolution: the occurs check prunes a meta in the solution, and
#   `assign` must test the *pruned* solution's free variables (upstream's
#   `occursCheck` returns the rewritten term, Occurs.hs:576).
# AccProjectedVars: `expandProjectedVars` eta-expands record variables that
#   are projected inside a record constructor in the meta's spine.
# AccSucDecompose: `reduceNat` does not pass on the argument's blocker, so
#   `suc (_m x) = suc (suc x)` decomposes; `verify` pins `_m := suc`.
# AccProblemWake: a constraint parked on a problem wakes once the problem is
#   solved (`solvingProblem`), and the blocked term it guards is instantiated
#   under the meta's own telescope.
# RejBlockedCoerce: `coerce` must block its term (`blockTerm t2`); without
#   that, Fail/Issue1258 was accepted once problem wake-up existed.
# RejOutOfScope: a solution needing a variable outside the spine is refused
#   even after the solution has been instantiated.
# AccInvertUnique / RejInvertAmbiguous / RejInvertNoClause: `useInjectivity`
#   (Injectivity.hs).  One candidate clause solves the meta (`verify` pins
#   it); two candidates must postpone, leaving the meta unsolved; none is a
#   definite UnequalTerms.  Picking the first of two candidates turns
#   RejInvertAmbiguous into a WRONG-ACCEPT.
# RejIrrelevantIndex: Fail/IrrelevantIndexNotInconsistent.  An equation at an
#   irrelevant index is skipped by the LHS unifier, not solved
#   (`skipIrrelevantStrategy`); solving it accepts a closed proof of ⊥ once
#   injectivity can solve the `True _` metas in `bot`.
# AccNoMetaCycle: every row also runs with RAGDA_CHECK_META_CYCLES=1, and a
#   solution that reaches its own meta through solved metas is CYCLE.  This
#   row is Succeed/Issue234's signature, where the occurs check prunes
#   inside the solution and the unrewritten term used to be stored.
# RejBlockOnErrorLeak / AccBlockOnErrorRewind / RejIssue878: `blockOnError`
#   is `catchError` (Reduce.hs:162), so a TypeError under a blocked type
#   rewinds the assignments it made before the comparison is postponed.
#   Without the rewind RejBlockOnErrorLeak is a WRONG-ACCEPT (it was live at
#   66c4b3ff) and AccBlockOnErrorRewind an OVER-REJECT.
# AccSameMetaPure / RejSameMetaPure: `compareMetas` on one meta with
#   non-variable arguments falls back to `runPureConversion` (Conversion.hs:
#   804-822), so `_P _m =< _P false` blocks as a whole.  With assignment
#   merely switched off it parked `_m = false` instead (OVER-REJECT of Acc,
#   and Fail/Issue3340's wrong generalisation); believing a blocked pure
#   comparison makes Rej a WRONG-ACCEPT.
# AccSingletonOccurs / AccSingletonOccursSub / RejSingletonOccursField /
#   RejSingletonOccursSubPhi: the occurs check replaces a variable the meta
#   may not depend on by the unique inhabitant of its type (Occurs.hs Var
#   case, isSingletonType: eta records of singletons, and `Sub _ i1 _`).
#   Skipping a non-singleton record field turns RejSingletonOccursField into
#   a WRONG-ACCEPT; treating a neutral face like i1 does the same to
#   RejSingletonOccursSubPhi (both checked at d6baab22).
# AccDataSortPostponed / RejDataSortIUniv / RejRecordSortIUniv /
#   RejDataSortUnsolved: checkDataSort postpones a blocked sort as a
#   CheckDataSort constraint (Rules/Data.hs:237), re-run when a later mutual
#   member solves the sort meta.  It used to escape as a bare PatternErr
#   (Succeed/Issue2289, Issue2290).  Discharging the blocked check instead of
#   postponing it makes the IUniv rows WRONG-ACCEPTs.
# AccUsableModPostponed / RejUsableModUnsolved: usableAtModality' under
#   catchConstraint (Irrelevance.hs:314) files UsableAtModality on a
#   constructor type whose argument type is still a meta (--without-K).
# AccUsableModMetaArm: usableMod's MetaV arm (Irrelevance.hs:258) answers
#   from the meta's own modality before blocking (Succeed/Issue1111).
# AccPiSortInstantiate: Succeed/Issue4066.  A PiSort's occurrence blocker
#   that names an already-solved meta is re-decided after instantiating the
#   codomain (forceNotFree reduces, Free/Reduce.hs:16).
#   AccPiSortRigidAfterSolve / RejPiSortRigidAfterSolve: after instantiation
#   the occurrence is rigid, so the type is in Setω; treating an occurrence
#   under a solved meta as absent makes the Rej row a WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/meta-solve-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
tmp="$(mktemp)"
trap 'rm -f "$tmp"' EXIT
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  RAGDA_CHECK_META_CYCLES=1 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>"$tmp"; r=$?
  cyc=0; grep -q "\[meta-cycle\]" "$tmp" && cyc=1
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ $cyc -eq 1 ]; then verdict=CYCLE; bad=1
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

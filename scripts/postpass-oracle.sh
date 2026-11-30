#!/usr/bin/env bash
# The post-pass audit's two "could not discharge" buckets (checkSolvedMetas
# and Termination.TermCheck), and the wrong accept their fixes uncovered.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
# *TerminatingLoop / *NonTerminating*: `termMutual`'s pragma arms
# (TermCheck.hs:180-188) skip the size-change analysis; the termination row is
# certified as `Cancelled`, never `Ran`.  The Rej rows pin what must still
# fail: an unmarked neighbour (`RejUnmarkedNeighbour`,
# `RejUnmarkedSecondMutual` -- the cancellation is per block, not per file),
# `--safe` (`SafeFlag[Non]Terminating`), a NON_TERMINATING function unfolding
# (`RejNonTerminatingDoesNotUnfold`), and a TERMINATING one unfolding to the
# wrong value (`RejTerminatingThenFalse`).
#
# *UnascribedFunction / *PrunedSortMeta: sort metas `sortOf`/`reduceSort`
# used to leave open.  The Rej twins check the now-solved meta did not
# swallow a real mismatch.
#
# RejWithEtaModuleParam is ~/agda/test/Fail/Issue7148a: `with` over
# `λ x → a x` with `a` a module parameter is [WithOnFreeVariable] only modulo
# eta (`inferExprForWith`'s `instantiateFull`).  It was exit 0 once the sort
# fixes let the file get that far.
#
# *Singleton* / *NotSingleton* / *RecursiveEtaRecord / RejQuestionMark*:
# `etaExpandMetaSafe` solves `_` / an inserted implicit of hereditarily
# singleton eta-record type, and `compareTerm'` identifies two neutrals of
# such a type.  The Rej rows are records that are NOT singletons (a data
# field, no-eta-equality, a nested non-singleton, an inductive record with
# itself as a field) and a `?`, which upstream never eta-expands.
#
# *NamedLambda*: `splitImplicitBinderT` (issue #4481).  Without it
# `λ _ {B = B} → B` bound `{B = B}` to the first hidden domain, and
# RejNamedLambdaFakeProof -- ~/agda/test/Fail/Issue4481's fake inconsistency
# proof -- was a WRONG-ACCEPT once singleton metas were solved by eta.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/postpass-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-32s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

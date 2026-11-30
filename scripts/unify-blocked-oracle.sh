#!/usr/bin/env bash
# Index unification blocked on a metavariable, and stuck on a recursive
# equation (Rules/LHS/Unify.hs).  Acc* must exit 0 under ragda and agda
# 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# *UnifyBlocked*: `pureBlockOrEqualTerm` runs under `ePureConversion`
#   (Conversion/Pure.hs:22), so `suc n ≟ _` blocks on the meta instead of
#   solving it; `splitArg` raises the soft `UnificationStuck (Just block)`
#   (Rules/LHS.hs:1513) and `catchIlltypedPatternBlockedOnMeta` postpones the
#   definition (Rules/Def.hs:130-134) until a later declaration solves the
#   meta.  The re-check really runs (WrongIndex), really computes (Value), and
#   an index nothing solves stays an error (NeverSolved).
#   Must-fail: `deletion_step` answering Equal on Pure::Blocked (deleting an
#   equation that only a meta solution would make true) wrong-accepts
#   RejUnifyBlockedWrongIndex.
# *Cycle* / *RecursiveEq*: `x ≟ c x` is absurd only when the occurrence is
#   strongly rigid and relevant (`dataStrategy`'s `ifOccursStronglyRigid`
#   after `forceNotFree`, Unify.hs:361-372); otherwise `solutionStep` gives
#   `UnifyStuck [UnifyRecursiveEq]` (Unify.hs:913), and the absurd clause is
#   an unsolvable `IsEmpty` (exit 42, not a refusal: REFUSED fails the row).
#   Must-fail: `may_occur_relevantly` answering true always (no relevance
#   certification) makes FailCycleIrrelevant REFUSED; `recursive_eq_certain`
#   answering false makes RejRecursiveEqSplit REFUSED.
# *Cover*: a split every blocking variable fails on raises the last
#   SplitError (Coverage.hs:353-362, altM1).  Must-fail: treating the final
#   certified-stuck split as covered wrong-accepts RejCoverStuck.
# *TacticTrailingArg*: insertTrailingArgs True past a @tactic field (#5712).
#   Must-fail: not forcing makes AccTacticTrailingArg OVER-REJECT.
# *Infer*: inferMissingClause (Coverage.hs:692-727) for a missing instance
#   or @tactic copattern clause; the tactic sees this clause's own fields
#   (splitResultRecord's fieldSub).  Must-fail: treating the missing clause
#   as covered without inferring it wrong-accepts RejInferInstanceFieldNone.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/unify-blocked-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  # Fail*: agda 2.9.0's verdict is wrong (fixed upstream after the binary,
  # e.g. #8694, test/Fail/Issue8694); ragda must reject, agda is not run.
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  a=-
  if [ $stale -eq 0 ]; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ $stale -eq 0 ] && [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  # Every Rej/Fail row is one ragda must reject with agda's error, not
  # refuse: the point of this oracle is that the unifier's stuck/blocked
  # answers are upstream's (exit 42), where it used to refuse (86).
  elif [ "$want" = no ] && [ $r -eq 86 ]; then verdict=REFUSED; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

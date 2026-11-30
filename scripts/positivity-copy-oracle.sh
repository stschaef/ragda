#!/usr/bin/env bash
# The positivity checker's occurrence analysis of data/record type *copies*
# (issue #8696, `Positivity/OccurrenceAnalysis.hs:726` / `etaExpandCopyClause`)
# and its constructor-telescope normalisation (`addContext tel0 $ normalise
# tel1` under `mutualChecks`' `SmallSet.delete UnconfirmedReductions`,
# `Rules/Decl.hs:284`).
#
#   scripts/positivity-copy-oracle.sh
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A row whose first line is
# `-- ragda-error: Tag` must also make ragda print `[Tag]`.
#
# Fail* rows: the #8696 fix is newer than the installed agda 2.9.0, which
# *accepts* them (the Issue8696 tail turns each into a proof of ⊥).  ragda
# must reject; agda is run for information only and its verdict is not
# judged.  The binary only goes wrong when the copy is reached through a
# function of the block (`G = N.Neg`): used directly, the copy reduces while
# the constructor telescope is normalised, and the binary rejects too
# (Rej*Direct rows).
#
# Must-fail evidence (env-gated mutants, built, run and reverted):
#   copy planned as DefPlan::Nothing (every copy argument Unused)
#        -> FailCopyDataNeg, FailCopyRecordNeg, FailCopyIndexNeg,
#           FailCopyInterleaved WRONG-ACCEPT;
#   copy analysed without eta-expansion and without the Mixed residue
#        -> the same four WRONG-ACCEPT;
#   mutualChecks keeps UnconfirmedReductions around the positivity check
#        -> AccNonTermUnfoldUnused OVER-REJECT (exit 86) and
#           RejNonTermUnfold exit 86 instead of [NotStrictlyPositive];
#   preprocessMutuals' arity from un-expanded pattern counts
#        -> AccEtaReducedArity, AccCopyDataPos OVER-REJECT.
#
# *Hit* rows: a function out of a higher inductive type gets hcomp/transp
# clauses (`DefP` patterns) from the coverage checker, and the occurrence
# analysis skips exactly those clauses (`if hasDefP ps then pure ()`,
# Positivity/OccurrenceAnalysis.hs:584; in agda 2.9.0).  The Rej*Hit* rows put
# D negatively in the function's *user-written* point or path clause; the
# Acc*Hit* rows are their positive twins, and AccHitTruncFun is the
# Cubical.Relation.Nullary.Properties shape (`¬→¬∥∥` under generalised
# variables).  Must-fail evidence (env-gated mutants, built, run, reverted):
#   every clause of a function with a DefP clause skipped (the function
#   treated as Unused)
#        -> RejHitClauseNeg, RejHitPathClauseOnly, RejHitTruncNeg WRONG-ACCEPT;
#   the old behaviour, a DefP clause as an Incompleteness gap
#        -> AccHitClausePos, AccHitTruncFun, AccHitTruncPos OVER-REJECT (86),
#           the three Rej*Hit* rows exit 86 instead of [NotStrictlyPositive].
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/positivity-copy-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=10G -- timeout 120 agda "$@"
}
run_ragda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=4G -- timeout 60 "$ragda" "$@"
}
for f in "$work"/Acc*.agda "$work"/Rej*.agda "$work"/Fail*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  run_agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  out="$(run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  tag="$(sed -n '1s/^-- ragda-error: *//p' "$f")"
  if [ $stale -eq 1 ]; then
    if [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1; else verdict=PASS-AGDA-STALE; fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  if [ "$rv" = no ] && [ -n "$tag" ] && ! grep -qF "[$tag]" <<<"$out"; then
    verdict="$verdict WRONG-TAG(want $tag)"; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

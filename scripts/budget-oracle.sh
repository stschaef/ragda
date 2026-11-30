#!/usr/bin/env bash
# Bounds of the port that upstream does not have must not surface as an
# upstream error tag.  The termination checker (compareTerm, subTerm,
# parseDotP, stripCoCon) and positivity (etaExpandClause's raise of a
# pattern) used depth bounds whose conservative answer became
# [TerminationIssue] / [NotStrictlyPositive] where agda accepts; they grow
# the stack instead now.  Patterns here are 300-600 constructors deep.
# Likewise etaExpandMetaSafe / isSingletonRecord (MAX_ETA_META_DEPTH = 64
# left the meta open, or the record not a singleton): records 100 deep.
# AccGcDataTranspLoop / RejGcDataTranspLoop: a long closed cubical
# evaluation in constant space (16000 transports at a data type, each going
# under a binder) must not reach the reduction machine's live-heap budget:
# its collector promotes what long-lived state picked up instead of pinning
# everything allocated before (reduce::gc, "Long-lived state").  agda takes
# about 100 s on each of the two.
# AccShareEtaMatch / AccShareConProj (with Rej twins stating another value):
# call-by-need through a value that is taken apart again.  `k (a , b) =
# (a + a , b)` iterated 40 times is 40 additions when the pair's components
# stay shared and 2^40 when each occurrence of a decoded component is
# evaluated afresh (the step budget, exit 86): through an eta-record match,
# a data constructor match, and projections of a record value used twice.
# AccLongLoop / RejLongLoop: one closed reduction of tens of millions of
# steps in constant space (2^22 flips of a boolean; agda ~17 s, 140 MB).
# agda bounds no single reduction's work, and since 2026-11-26 neither does
# ragda (its 20M-step and 1 GiB allocation budgets refused this with 86).
# AccNatSucChain / RejNatSucChain: `k + n - k` for a neutral `n`, linear in
# `k` (Succeed/AgdaAbstractMachine): the `suc` chain is built once as values
# (Fast.hs NatSucK), not re-reduced at every step of `_-_` (agda 0.4 s; the
# port took 519 s).  With no work cap a slow row can only time out, so ragda
# runs under `timeout 600` here (124 is an OVER-REJECT).
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/budget-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    timeout 600 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

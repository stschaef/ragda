#!/usr/bin/env bash
# Meta listeners (`listenToMeta (CheckConstraint i cmp) x`, MetaVars.hs:600,
# :659): the comparison `alias = x es` that a postponed type-checking problem
# registers on its meta `x` runs when `x` is assigned, and not before.  In
# particular the end-of-declaration `wakeupConstraints_`
# (Constraints.hs:255-261) does not wake it.
#
# ragda keeps the listener as a constraint parked on `x`.  Woken early, the
# comparison assigned the alias `x es` while `x` was still the postponed
# problem, pruning `x`; `x`'s own `UnBlock` then met an `InstV`, upstream's
# `__IMPOSSIBLE__` (Constraints.hs:327; 1lab Cat.Functor.Dense and
# Logic.Propositional.Classical.SAT).
#
# ListenerBase.agda is the shared helper (not a row).  Acc* must exit 0 under
# both ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.
#
# Rows:
# * AccListenerPruned: a lambda postponed on an instance that is only found
#   at the end of the declaration, whose alias was pruned of a variable in
#   the meantime.
# * RejListenerWrongBody: the same, with a lambda that does not check
#   (UnequalTerms): the postponed problem really is run.
# * RejListenerPrunedVar: the same, with a lambda that uses the pruned
#   variable (MetaCannotDependOn): the listener really is run afterwards.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/listener-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" "$@"
}
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  ragda_run --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

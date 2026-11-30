#!/usr/bin/env bash
# A function in a NON_TERMINATING (TERMINATING) block starts with funTerminates =
# Just False (Just True): useTerPragma (Rules/Def.hs:479) at addConstant, from
# envTerminationCheck (Rules/Decl.hs:880).  A NON_TERMINATING function is
# therefore not unfolded even while its own later clauses are checked.
# AccNonTermCopattern: proj1 bla = proj1 bla, published, must not loop when the
# next clause is checked (Succeed/NonTerminatingClauseInDefByCopatterns).
# RejNonTermNeedsUnfold: a later clause that needs an earlier NON_TERMINATING
# clause to fire is rejected (agda: not unfolded); AccTermNeedsUnfold is the
# same block without the pragma, accepted.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/ter-pragma-oracle/cases"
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

#!/usr/bin/env bash
# The reduction machine's values: every row is an
# equation closed by refl whose reduction takes a value apart -- a
# constructor matched or projected, a `suc` chain, a partially applied
# clause and a function value applied again, an eta-expanded record, a
# stuck match that must keep its constructor.  A wrong value is a wrong
# ACCEPT.  Acc* must exit 0 under agda 2.9.0 and ragda, Rej* non-zero under
# both; AGDA-MISMATCH is reported first.  Common.agda holds the definitions.
#
# Must-fail (2026-11-27): taking the last constructor branch for a `Con`
# value node in `split_value` turns RejBranch into WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/values-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  timeout 120 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-22s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

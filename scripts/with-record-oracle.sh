#!/usr/bin/env bash
# Record patterns in with-clause patterns (TypeChecking/With.hs:567, the
# A.RecP arm of stripWithClausePatterns: isRecord d, insertMissingFieldsFail,
# stripConP).  Acc* exit 0 under both ragda and agda 2.9.0, Rej* non-zero
# under both; AGDA-MISMATCH is reported first.  RejWithRecPOrder is the row a
# positional (field-order-ignoring) strip would wrongly accept.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/with-record-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
  else
    agda "$@"
  fi
}
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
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
# agda 2.9.0 writes an interface beside each case; do not leave them behind.
rm -f "$cases"/*.agdai
exit $bad

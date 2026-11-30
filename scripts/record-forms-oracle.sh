#!/usr/bin/env bash
# Record forms ragda used to refuse: bodies that interleave declarations with
# field signatures (recordConstructorType's TLet entries, checkProjs'
# checkDecl in the record module's context), record patterns, and
# `record where` expressions.  Acc* must exit 0 under both ragda and agda
# 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# Most rows are equations closed by refl, so a wrong reduction or a wrong
# let/projection value is a wrong ACCEPT rather than a type error.
#
# RejInterleaveFieldType: a let before a field is a VALUE in the later field
# types; binding it to an opaque meta lets refl solve it.
# RejRecordModuleVisibleParam: body definitions take the record parameters
# hidden (modifyContextInfo hideOrKeepInstance), so a visible P is an error.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/record-forms-oracle/cases"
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

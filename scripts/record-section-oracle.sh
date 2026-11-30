#!/usr/bin/env bash
# Record modules and module applications (Rules/Record.hs checkRecDef's
# record section, Signature.hs applySection).  Acc* must exit 0 under ragda and
# agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# *GenModuleApp*: the generaliser's record (Generalize.hs createGenRecordType)
#   lives in the current module; rules::decl's short-record-section guard
#   mistook that module for a record module and refused (stdlib
#   Data.Maybe.Effectful's TraversableA).  Must-fail: counting the
#   generaliser's record again makes AccGenModuleApp OVER-REJECT.
# *RecordModule* / *CopiedField* / *EtaViaModule*: copies of projections
#   through a record module applied to a value, at the right value and type,
#   and no eta for a no-eta-equality record.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/record-section-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

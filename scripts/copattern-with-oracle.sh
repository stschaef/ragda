#!/usr/bin/env bash
# With-clauses under a copattern: the ProjP arm of stripWithClausePatterns'
# `strip` (TypeChecking/With.hs:467-486) and the `self` term it threads.
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# RejWrongProj, RejOtherRecord: the with-clause names a different projection
#   with the same field type, so only the projOrig comparison rejects it.
# AccAmbiguous: issue #2360, an ambiguous name disambiguated to the parent's.
# AccDepField, AccConSelf: the field's type is `F (self .fst)`, a pi only
#   when `self` is the parent applied to its patterns (through a constructor
#   pattern for AccConSelf, issue #1546).
# AccHiddenField: issue #1791, implicit patterns inserted after projection.
# AccFixityMismatch: issue #1963, prefix-vs-postfix is a warning only.
# Rej{Value,DepField,FixityMismatch,HiddenField}: T-trick twins that check
#   the with-clause body is the one that runs.
# RejMismatchAfterProj: a pattern after the projection does not match.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/copattern-with-oracle/cases"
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

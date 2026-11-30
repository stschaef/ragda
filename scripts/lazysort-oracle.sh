#!/usr/bin/env bash
# Lazy sorts: a Pi codomain's sort, a
# domain's sort and a type's sort are deferred under substitution and
# forced on read.  Every row reads such a sort after a substitution: a
# domain `Set l` / `Prop l` at an instantiated level, a codomain's sort
# after absApp, a constructor's domain sort against its data type's sort.
# A sort substituted wrongly is a wrong ACCEPT.  Acc* must exit 0 under
# agda 2.9.0 and ragda, Rej* non-zero under both; AGDA-MISMATCH first.
#
# Must-fail (2026-11-28): forcing a deferred `Univ u l` to `Inf u 0`
# (`Setω`) in `force_slow` turns AccCodSortApp, AccDataSize and AccPropIrr
# into OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lazysort-oracle/cases"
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

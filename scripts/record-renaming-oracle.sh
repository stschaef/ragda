#!/usr/bin/env bash
# Record fields after a renaming import.  `open import Setoid renaming (_≈_ to
# _~_)` respells the OCCURRENCES of the field (Scope/Monad.hs:397-399, :958);
# the record's own field names (recFields) keep the defining spelling, and
# record expressions, record patterns and record updates match what the user
# wrote against that one.  So after the renaming, `record { _≈_ = … }` is
# right and `record { _~_ = … }` is TooManyFields, while a copattern clause
# goes through scope and takes the new spelling only.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  The *WrongValue rows close an equation
# by refl, so matching the wrong field is a wrong ACCEPT there.
#
# cc4c7221 let a respelled occurrence overwrite the one spelling ragda stores
# per name: every Acc row but AccCopattern was refused (86, "The record type S
# does not have the field: _≈_", which took out agda-categories), and
# RejRecExprNewSpelling and RejRecPatternNewSpelling were WRONG ACCEPTS.
# *ViaImport: the respelling happens in an imported module (Mid).
# Setoid and Mid are helpers, not rows.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/record-renaming-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
rows=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  rows=$((rows + 1))
  printf "%-32s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
# Fail closed: no rows means the cases were not found, not that they passed.
if [ $rows -lt 16 ]; then echo "ROWS-MISSING: $rows of 16 rows ran"; bad=1; fi
exit $bad

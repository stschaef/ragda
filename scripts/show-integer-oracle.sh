#!/usr/bin/env bash
# primShowInteger, which EVALUATES: every row is a propositional equation
# between a primShowInteger application and a string literal, closed by refl.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first (it means the fixture is wrong).
#
# A wrong body is not a type error -- it makes a false equation typecheck --
# so a suite that only proves the module loads would catch nothing.  The pairs
# pin the `negsuc n = -(n+1)` offset (RejNegSucOffByOne), that the ARGUMENT is
# reduced before it is matched (f 2, an Int only a function call produces),
# that the SUBTERM of pos/negsuc is reduced before it is read (3 + 4, and a
# suc chain that only reduceNat turns into a literal), big integers, and that
# a neutral subterm stays stuck rather than being read as anything (RejNeutral).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/show-integer-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  # A known row must be refused by the AUDIT (86), not by the termination
  # checker (42).  86 means the constructor translation made the recursion
  # guarded and only the Record gate is left; 42 means the translation did not
  # fire.  Exit-code *class* alone ("no") cannot tell them apart.
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ $known -eq 1 ]; then verdict=TRANSLATION-DID-NOT-FIRE; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

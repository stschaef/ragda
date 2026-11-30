#!/usr/bin/env bash
# Natural-number literals (Terms::intern_literal).  A LitNat below 2^31 is an
# *immediate* LitId (LIT_IMM_BIT | n) with no table entry; anything else is a
# table entry.  LitId equality must stay Literal equality, because
# Case::lit_branch looks case-tree keys up by id: a non-canonical id for a
# computed `5` misses the `g 5` branch and falls to the catch-all.  Every row
# is a propositional equation closed by refl.  Acc* must exit 0 under both
# ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH first.
#
# AccLit / RejLit5 / RejLit20: literal-pattern branches reached through a
# computed natural (2 + 3, 4 * 5, 25 - 5).  AccLitBig / RejLitEq /
# RejLitSuc / RejLitBoundary: either side of 2^31, where immediates end;
# `0 ≡ 2147483648` because 2^31 is the immediate id of 0.
#
# Must-fail (47b64ee6): giving odd small naturals a fresh, non-canonical
# table entry turned AccLit into OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/literal-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

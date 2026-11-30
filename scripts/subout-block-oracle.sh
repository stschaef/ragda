#!/usr/bin/env bash
# primSubOut's NoReduction (Primitive/Cubical.hs:140) carries `reduced sphi`
# and `reduced sx`, and reducePrimitive's `blockAll` (Reduce.hs:791) makes a
# stuck `outS x` *blocked* on whatever φ and x are blocked on.  Acc* must exit
# 0 under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# AccSubOutBlockedOnMeta: `P (outS _x) =?= P w` comes before the argument
#   that solves `_x := inS w`.  Upstream postpones on _x; reading the stuck
#   outS as neutral fails at once ([UnequalTerms], 42).  This was 1lab
#   1Lab.Univalence `unglue-is-equiv`.
# RejSubOutWrongValue: the postponed `outS (inS w) = w2` must still fail.
# RejSubOutUnsolved: nothing solves _x; the postponed comparison stays.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/subout-block-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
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

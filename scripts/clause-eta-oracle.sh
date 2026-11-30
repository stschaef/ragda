#!/usr/bin/env bash
# Checked clauses are stored `instantiateFull`ed (`Rules/Def.hs:355`), and
# upstream's `instantiateFull'` on a term ends in `etaOnce`
# (`Reduce.hs:1629`): an eta-redex in a stored body is contracted.  That is
# observable through reflection's `normalise`, whose result head the cubical
# `CommRingSolver` matches on (`findRingNames`): `solve!` on
# `BooleanRing→CommRing`, whose `_+_` field is a `_` solved to
# `λ x y → B .+ x y`, failed in `Cubical.Algebra.BooleanRing.Base` and
# `Cubical.Algebra.CommAlgebra.AsModule.Instances.Unit`.
#
# Every row is `headIsPlus t ≡ b` by refl, so a wrong contraction (or a
# missing one) is a wrong verdict in one direction or the other.  Acc* must
# exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.  EtaCommon.agda is the shared module.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/clause-eta-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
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

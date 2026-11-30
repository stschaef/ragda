#!/usr/bin/env bash
# antiUnify (Conversion.hs:904-975): compareElims anti-unifies a dependent
# argument whose comparison got stuck, and the rest of the spine is compared
# at the codomain instantiated with that.  Acc* must exit 0 under both ragda
# and agda 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported
# first.  AUPrelude.agda is the shared prelude (1lab's strict-fibres).
#
# AccAntiUnifyPathFamily: PathP's family `λ _ → fibre sw (sw (_g b))` vs
#   `λ i → fibre sw b` is stuck on _g.  The Lam arm goes under the binder, so
#   the endpoints are compared at a known Σ type and solve _g; without it the
#   whole family is one blocked meta and the endpoint comparison parks on it
#   for good (UnsolvedConstraints, 42).
# AccAntiUnifySigmaAssoc: 1lab 1Lab.Type.Sigma's Σ-assoc standalone (the root
#   of 695 of 1lab's 728 modules); the family body is headed by a context
#   variable (Var arm, typeOfBV in the current context).
# Rej*: twins with a non-invertible map, a fibre over the wrong point, and
#   centre/paths from different fibres.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/antiunify-oracle/cases"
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

#!/usr/bin/env bash
# An `instance` definition before the last field of a record is a `let` in
# the constructor telescope (`Rules/Record.hs` `recordConstructorType`'s
# `mkLet`), and a let-bound instance is a candidate for the instance goals in
# the later field types (`InstanceArguments.hs:165`, "get let bindings").
# `Cubical.Algebra.CommAlgebra.Base`'s `CommAlgebraStr` is the library shape,
# `test/Succeed/Issue2117` upstream's.
#
# RejRecLetInstanceAmbig is the soundness row: a search that dropped the
# let-bound candidate would be left with one candidate and accept.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both, and AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/record-let-instance-oracle/cases"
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

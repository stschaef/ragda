#!/usr/bin/env bash
# `with` in a clause that has interval (path copattern) variables.  The
# with-function's type is `telePiPath_`'s (`Telescope/Path.hs:90`, used by
# `withFunctionType`, `TypeChecking/With.hs:145,169`): an interval variable of
# the parent clause is bound by a `PathP` whose endpoints are the parent at
# `i0`/`i1` (`Rules/Def.hs:1197`), so the with-function's clauses are checked
# against the parent's boundary.  `Cubical.Axiom.Omniscience`,
# `Cubical.Data.Nat.Lower`, `Cubical.HITs.FiniteMultiset.Properties`.
#
#   AccWithPathDelta2 / RejWithPathDelta2Boundary: the interval variable is in
#     Δ₂ (no with-expression mentions it); the endpoint `P x` is abstracted.
#   AccWithPathDelta1 / RejWithPathDelta1Boundary: it is in Δ₁ (`with p i`).
#
# The Rej rows are the boundary check itself: a with-function typed by a
# plain Π in `i` would not make it.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both, and AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/with-path-oracle/cases"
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

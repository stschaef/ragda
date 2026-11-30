#!/usr/bin/env bash
# Literal overloading: the C.Lit arm of ConcreteToAbstract (:879) and
# bindUntypedBuiltin (Rules/Builtin.hs:922).  A literal is `fromNat n`,
# `fromNeg |n|` or `fromString s` when the builtin is bound (and, for
# FROMNAT/FROMSTRING, its function is in scope unqualified, #4925); a
# negative literal with FROMNEG unbound is NoBindingForBuiltin.  Acc* must
# exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Most rows pin the elaborated value with a refl, so treating the literal as
# raw is a wrong ACCEPT (RejFromNatNotRaw, RejNoNatInstance,
# RejFromStringNotRaw, RejFromStringValue), and so is dropping the sign
# (RejNegIsNotPos, RejFromNegAbs) or the Constraint instance argument
# (RejConstraintFails, RejTransitiveBinding).  The Acc twins catch the
# over-reject directions: ensureInScope (AccFromNatNotInScope,
# AccTransitiveNotInScope), no ensureInScope for FROMNEG
# (AccFromNegNotInScope), pragma order (AccFromNatEarlyRaw), raw literal
# patterns (AccFromNatNotRaw), and a binding seen only through a transitive
# import (AccTransitiveBinding).  Helper modules live in cases/LitOv/.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/literal-overload-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() { systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"; }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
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

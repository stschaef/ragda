#!/usr/bin/env bash
# The primFloat* rows (TypeChecking/Primitive.hs:919-959) and Agda.Utils.Float,
# plus LitFloat equality in conversion and matching (doubleDenotEq,
# Literal.hs:60).  Every row is an equation closed by refl, so a wrong float
# answer is a wrong ACCEPT, not a type error.  Acc* must exit 0 under both
# ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported
# first.
#
# Each Rej row is one a plausible-looking wrong port accepts: IEEE vs
# denotational equality (RejEqNaNTrue, RejEqZeroFalse, RejLeNaN,
# RejLessNegZero, RejLitZero, RejMatchNegZero), Some(to_bits) for NaN
# (RejWordNaNBits), Rust's float formatting (RejShow*), half-away rounding
# (RejRound*), off-by-one bounds (RejSafeInteger2p53, RejEncodeNoRangeCheck),
# a missing normalise (RejDecodeUnnormalised), C's atan2 (RejATan2C), the
# negsuc decode (RejIntToFloatNegSuc), tie rounding (RejNatToFloatTieUp), and
# a literal transcription of Primitive.hs's ACosh row (RejACoshAsPrimitiveHs:
# the default fast reducer computes acosh, the slow one cosh).
#
# KNOWN_OVER_REJECT rows are ones agda accepts and ragda refuses on purpose,
# with exit 86 (a refusal, never a 42 verdict): primFloatACosh on a literal,
# whose upstream answer depends on which reducer runs.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/float-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" AccKnownACoshLiteral "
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
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

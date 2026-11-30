#!/usr/bin/env bash
# Absurd lambdas: `checkAbsurdLambda` / `makeAbsurdLambda` (Rules/Term.hs:865)
# and the conversion rule "all absurd lambdas are equal" (`bothAbsurd`,
# Conversion.hs:675 and :2365).
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# bothAbsurd compares neither spines nor types: two `.absurdlambda` heads whose
# definitions are a single body-less clause are equal outright.  That is sound
# because each is a function out of an empty type (`ensureEmptyType`), and
# the binary agrees (AccAbsurdLamAppliedDiffArgs, AccAbsurdLamDiffCtx).
# The guard that matters is the *generated name*: a user-written absurd
# clause is also body-less, and must still be compared by spine
# (RejUserAbsurdSpines, Issue2580's shape) and by head
# (RejAbsurdLamVsUserAbsurd).
#   Must-fail (Task 0): drop the name check in `both_absurd` ->
#   RejUserAbsurdSpines and RejAbsurdLamVsUserAbsurd turn WRONG-ACCEPT.
#   Must-fail (Task 1): skip `ensure_empty_type` -> RejAbsurdLamNotEmpty and
#   RejAbsurdLamProvesFalse turn WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/absurd-lambda-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

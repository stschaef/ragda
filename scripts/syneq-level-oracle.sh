#!/usr/bin/env bash
# Syntactic equality of levels (conversion/syn_eq.rs step_level).  The walk
# compares two levels whose summands do not pair up head for head as
# canonical `levelMax` views.  A level built by substitution is not
# canonical (`L a b = a ⊔ b` at `ℓ, lsuc ℓ` against `lsuc ℓ, ℓ`), so the Acc
# rows go through the canonical pairing; the Rej rows check that it still
# tells offsets and atoms apart (a canonical comparison that ignores offsets
# turns RejLevelOffset into a WRONG-ACCEPT).  Acc* must exit 0 under both
# ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/syneq-level-oracle/cases"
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
  printf "%-24s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

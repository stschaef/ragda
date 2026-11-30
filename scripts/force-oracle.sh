#!/usr/bin/env bash
# primForce / primForceLemma (Primitive.hs genPrimForce): fire only on a
# non-neutral whnf (con, lit, lam, pi, sort, level, datatype, record).
# refl, so a wrong desugaring is a WRONG-ACCEPT, not an error.  No helper
# module.  Acc* exit 0 under both, Rej* non-zero under
# both; AGDA-MISMATCH first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
cp "$here/force-oracle/cases/"* "$tmp/"
bad=0
for f in "$tmp"/Acc*.agda "$tmp"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  (cd "$tmp" && agda --ignore-interfaces --no-default-libraries -i "$tmp" "$f" >/dev/null 2>&1); a=$?
  (cd "$tmp" && RAGDA_IFACE_DIR="$tmp/ragda-if" "$ragda" --ignore-interfaces --no-write-interfaces -i "$tmp" -i "$prim" "$f" >/dev/null 2>&1); r=$?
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

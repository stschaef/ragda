#!/usr/bin/env bash
# Polarity of arguments used only under a record projection.  A projection is
# registered without its defining clause (rules/record.rs), so positivity
# found no occurrence of the arguments after the record and called them
# Unused; polarity then made them Nonvariant and compareElims skipped them:
# m × a ≡ m × b was accepted by refl.  Upstream's eta-expanded clause
# p (c xs) ys = x_i ys gives [StrictPos, Mixed, ...] (positivity/check.rs).
# Against real agda 2.9.0.
#
#   scripts/polarity-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
# Must-fail (measured, then reverted): without the stand-in projection clause
# RejPolProjViaFun is a WRONG-ACCEPT and AccPolMultCong is OVER-REJECT.
# RejPolProjDirect, RejPolProjFieldSet and RejPolProjCovContra are
# regression guards for the other shapes (a wrapper unfolded to the
# projection, a Set-valued field, a contravariant position); they reject
# with or without the fix.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/polarity-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

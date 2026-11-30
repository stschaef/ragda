#!/usr/bin/env bash
# Level summand order and merging (levelMax, Substitute.hs:1998, keyed by
# Ord Term, Substitute.hs:1652).  Acc* must exit 0 under both ragda and agda
# 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# Every row is a coercion `Set l1 → Set l2` by `X = X`, so it checks iff
# l1 = l2 (no cumulativity): a summand merged that should not be is a WRONG-
# ACCEPT, one not merged that should be (or paired with the wrong partner) an
# OVER-REJECT.  AccSysUserI1: `ℓ i1` written by the user and `ℓ i1` reduced
# out of `ℓ (φ ∨ i1)` differ only in ConInfo, which Ord Term ignores; by
# TermId they were two summands, ordered by allocation, which made a warm run
# reject what a cold run accepted (cubical census 2026-10-29).  The warm/cold
# half is crates/agda-cli/tests/interface_files.rs.
#
# Run under the slice:
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/level-order-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/level-order-oracle/cases"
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

#!/usr/bin/env bash
# The `hcomp` clause the coverage checker writes for a split on a higher
# inductive type when earlier patterns already bind interval variables
# (Coverage/Cubical.hs createMissingHCompClause's `alphab`: the clause's
# system carries the function's own reducts at i = i0 and i = i1 of each
# such variable), against real `agda` 2.9.0.
#
#   scripts/hcomp-sides-oracle.sh [ONLY=<substring>]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT and OVER-REJECT.
#
# Every row is an ≡-by-refl value test: the parity of a loop's winding number,
# read off by transporting `false` along the family `Flip` over the circle
# (`ua not` round the loop).  The function is cubical's `wedgeMapS¹`, whose
# `loop i` case splits on the second argument; the loops go through it at an
# `hcomp` value (`refl ∙ loop`, or a constant hcomp).  Without the clause
# the call is stuck and every Acc row is an [UnequalTerms]
# (Cubical.Experiments.ZCohomology.Benchmarks, S1-tests test₆).
#
# * the clause under one interval variable before the split variable
#   (AccLoopHBase, AccLoopReflLoop, each with a Rej twin of
#   the other parity);
# * its two faces (AccBaseReflLoop at i0, AccEndReflLoop at i1);
# * the interval variable bound after the split variable, so that it is one
#   of the transported Δ (AccDeltaHBase, AccDeltaReflLoop);
# * a later argument whose type mentions the split variable (AccDepHBase).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/hcomp-sides-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${ONLY:-}" ] && [[ "$n" != *"$ONLY"* ]]; then continue; fi
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    timeout 300 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai
rm -rf "$cases"/_build
exit $bad

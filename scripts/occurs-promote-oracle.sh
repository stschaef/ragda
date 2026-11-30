#!/usr/bin/env bash
# metaCheck's promotion of a meta at an unusable modality
# (MetaVars/Occurs.hs:223-296).  A meta made while checking a type has
# quantity 0; when it occurs in the solution of an ordinary meta it is
# promoted, unless the occurrence is flexible or unguarded -- and under
# --lossy-unification a flexible occurrence is promoted too (Occurs.hs:282,
# issue #6759).
#
# AccLossyFlexPromote, AccLossyFlexPromoteIndex, RejLossyFlexPromoteWrongIndex:
# the solution also mentions `big = pow 2 40`.  Promoting in the NoUnfold pass
# never looks inside it.  Without the lossy exception the occurs check
# postpones and its YesUnfold retry normalises `big`: these rows then run
# into the time limit (reported as OVER-REJECT for the Acc rows, and as
# TIMEOUT for the Rej row, which a time limit must not pass).
# Cubical.Algebra.CommRing.Quotient.IdealSum is the library instance: 1.3 GB
# to 8 GB in 40 s inside one such retry.
# AccFlexPostpone: no option, small `big`: the postponing path still works.
#
# Acc* must exit 0 under ragda and agda within the time limit, Rej* non-zero
# under both (and not by the time limit); AGDA-MISMATCH is reported first.
#
# Must-fail (measured): see the commit that added this oracle.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/occurs-promote-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
limit="${ORACLE_TIMEOUT:-60}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  timeout -k 5 "$limit" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  timeout -k 5 "$limit" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  # 124/137: the time limit (or the memory cap), which is not a verdict.
  slow() { [ "$1" -eq 124 ] || [ "$1" -eq 137 ]; }
  if [ "$av" != "$want" ] || slow "$a"; then verdict=AGDA-MISMATCH; bad=1
  elif slow "$r" && [ "$want" = no ]; then verdict=TIMEOUT; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai
rm -rf "$cases"/_build
exit $bad

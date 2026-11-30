#!/usr/bin/env bash
# The clauses the coverage checker writes for a `transpX-D` value of an
# indexed family under --cubical-compatible (Coverage/Cubical.hs
# createMissingIndexedClauses, with the left inverse of
# Rules/LHS/Unify/LeftInverse.hs), against real `agda` 2.9.0.
#
#   scripts/trx-oracle.sh [ONLY=<substring>]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT and OVER-REJECT.
#
# Every row is an ≡-by-refl value test along `pathToEq loop`, a transport at
# the inductive equality that reduces to `transpX-_≡_ p φ refl`; the family
# `Flip` over the circle is `ua not` round the loop, so the generated clause's
# outer `transp` is visible (`true` ↦ `false`).
#
# * trX-con for `transport C refl b = b` (AccTrXConFlip; not the identity,
#   RejTrXConFlipId), for `subst` with the family first and the value after
#   (AccTrXConSubst / RejTrXConSubstId), for J with a motive over the path
#   (AccTrXConJ / RejTrXConJId), for an equality with both sides indices
#   (two Solution steps, composeRetract: AccTrXConId2 / RejTrXConId2Id), and
#   for an argument after the path whose type mentions it (δ transported
#   back along the left inverse, covFillTele: AccTrXConDelta /
#   RejTrXConDeltaId).
# * Data.Equality.S1's winding numbers (AccTrXWinding; off by one,
#   RejTrXWindingOff).
# * A transport of a transport, of a transport with an argument after the
#   path, and of an hcomp (AccTranspTwiceFlip/Delta, AccTranspHCompFlip,
#   each with a Rej twin): trD's clauses put the hcomp outside, so these
#   run the indexed family's hcomp clause and then trX-con.
# * trX-trX (createMissingTrXTrXClause): no closed term reaches it; trD's
#   trX clause builds `transpX (…) (transpX (…) refl)` only in an hcomp
#   side at the transport's own face.  AccTrXTrXOpen(Delta) compare two
#   copies of a function on that value with the face free, which compares
#   the sides; without the clause they are two different stuck calls
#   (measured: [UnequalTerms]).  A wrong but uniform body is invisible to
#   such a row; the clause bodies were checked against agda's own
#   `-v tc.cover.trx.trx:20` / `tc.cover.trx.hcomp:20` print instead.
#   trX-hcomp has no row: no term, closed or under a face, reaches a
#   `transpX (…) (hcomp …)` value.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/trx-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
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

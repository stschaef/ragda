#!/usr/bin/env bash
# Path-applied metavariables (Conversion.hs assignE, MetaVars.hs assignMeta').
# Upstream's `allApplyElims` counts an `IApply` as an argument, so
# `_q Γ @ i = p @ i` is a Miller pattern; `assignMeta'` reads the meta's type
# with `telViewUpToPathBoundary` and blocks the solution on the path's
# endpoints (`blockOnBoundary`).  Acc* must exit 0 under both ragda and agda
# 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# RejPathMetaBoundary / RejPathMetaFun: the meta is declared a loop and its
#   applications force a path with a different end; only the boundary check
#   rejects.  Dropping `block_on_boundary` turns both into WRONG-ACCEPT.
# RejPathMetaEndpointValue: the boundary is also what solves `_x`; a wrong
#   endpoint (or a swapped face) makes `f u ≡ b` hold by refl.
# AccPathMetaFun: a binder after the dimension, so `fullBoundary` must apply
#   the endpoints to it.
# AccPrelCompPathPFiller: Cubical.Foundations.Prelude's compPathP-filler,
#   standalone (the 2026-10 census blocker, UnsolvedConstraints{UnBlock,
#   ValueCmp} before the port).
# AccFlipSlideSquare: Cubical.Foundations.Equiv.Properties.isPropIsHAEquiv's
#   flip/slide step (2026-10-30 census, [UnequalTerms]).  Needs both: an open
#   meta's own `IApply` is not reduced at an endpoint (reduce.rs meta_head,
#   `maybeFastReduceTerm`/`Fast.hs:1091`), and `compareAs` dispatches on
#   instantiated heads (`checkSyntacticEquality`'s continuation).  Undoing
#   the first is [UnequalTerms] (42), the second UnsolvedConstraints (86).
# RejFlipSlideSquareKnown / RejFlipSlideSquareSwapped: the same ill-named
#   `a₀₀` where agda does catch it (known type), and a transposed square.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/path-meta-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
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

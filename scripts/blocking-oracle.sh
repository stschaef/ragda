#!/usr/bin/env bash
# Blocking discipline: places where upstream runs a check as a problem of its
# own and hands back a term *blocked* on it (blockTerm / blockTermOnProblem),
# or postpones, and where this port once ran the check in place.  A blocked
# term is a fresh twin meta; the checked term reaches it only when the
# problem is solved.  So whatever is solved "through" the twin never reaches
# the metas of the term that was blocked.
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/blocking-oracle.sh [path-to-ragda]
#
# Rows:
#
# blockArg, the side conditions of the cubical primitives
# (Rules/Application.hs:1757-1921, blockArg at :1822):
#   RejHCompBaseBlocked     `hcomp u _` whose base is determined only by
#       unifying the application with `hcomp u x`: the side condition
#       `(λ _ → ?m) = u i0` stays blocked on ?m, the base argument is the
#       twin, `refl` solves the twin, ?m stays open.  Run on the finished
#       term (no blockArg), unification solved ?m itself: WRONG-ACCEPT
#   RejCompBaseBlocked      the same with `comp`
#   AccHCompBaseSolved     the base is a let-bound meta that a later
#       argument solves: the side condition goes through, the base is released
#   RejTranspFamilyBlocked  `transp _ i x` against `transp (λ _ → A) i x`:
#       the family argument is the twin
#
# noConstraints around the arguments of a module application
# (Rules/Decl.hs:1073, `k = locallyTCState stInstanceHack (const True) .
# noConstraints`):
#   RejModAppConstraint     `module N = M _ _ x (refl {x = n})`: `x` parks
#       `?a + ?b = m + n` blocked on ?a, the last argument solves ?b (which
#       does not wake it).  A constraint left by the arguments is an error;
#       without noConstraints the wake-up that ends the declaration retries
#       it and solves ?a: WRONG-ACCEPT
#   AccAppConstraintRetried the same spine as an ordinary application, where
#       that retry is what upstream does too
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/blocking-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/Acc*.agda "$work"/Rej*.agda; do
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

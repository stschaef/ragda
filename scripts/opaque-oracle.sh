#!/usr/bin/env bash
# `opaque` / `unfolding` blocks (TypeChecking/Opacity.hs saturateOpaqueBlocks
# and isAccessibleDef's `clarify`, ConcreteToAbstract.hs NiceOpaque,
# Rules/Decl.hs checkMaybeAbstractly).
#
# Opacity is about what is NOT allowed to unfold, so the Rej* rows are the
# soundness half: each is a program `agda` 2.9.0 rejects that a "just unfold
# it" port would accept -- a refl proof of an opaque body outside its block,
# in a sibling block without `unfolding`, through an `unfolding` whose block
# does not itself unfold the name (saturation is transitive over blocks, not
# over bodies), from a parent block into a nested one, through a polarity, a
# with-function, a pattern-matching lambda, a where-definition, a module copy
# without `unfolding`, a type signature inside the block (issue #7856:
# signatures are not under the block), and an opaque signature whose meta the
# body would solve.  Most Rej rows have an Acc twin.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/opaque-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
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

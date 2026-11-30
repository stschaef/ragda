#!/usr/bin/env bash
# Pattern matching on indexed higher inductive types (Rules/LHS.hs splitCon
# on a family with path constructors; Coverage.hs's hcomp branch and
# Coverage/Cubical.hs createMissingIndexedClauses), against real `agda`
# 2.9.0.
#
#   scripts/ixhit-oracle.sh            (ONLY=<substring> to filter)
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both, and a
# Rej* row must carry agda's error tag; AGDA-MISMATCH (the case is
# misnamed), WRONG-ACCEPT, OVER-REJECT and TAG-MISMATCH are failures.
#
# * AccIxHITFreeCat: cubical's Free.Category shape (an indexed HIT with
#   path constructors and an isSet squash), matched at variable indices,
#   checked by refl on constructors and along the paths.
# * AccIxHITIndexed: a variable-index match (Solution steps, transpX
#   clauses) and concrete-index matches (other constructors refuted).
# * RejIxHITConfluence: a path-constructor clause off its boundary
#   (IApply confluence over the covering clauses, which bind the path
#   constructor's interval arguments as IApplyP).
# * RejIxHITIndexMismatch: a path constructor at the wrong index
#   (ImpossibleConstructor from the indices under the path).
# * RejIxHITTranspProp: CannotGenerateTransportClause (covFillTele in the
#   generated transpX clauses, a Prop argument after the split).
# * RejIxHITHCompProp: SplitError.CannotCreateMissingClause (the hcomp
#   clause at a Prop target).
# * AccIxHITTransp* / RejIxHITTransp*: `transp` at an indexed higher
#   inductive type (Rules/Data.hs defineConClause with mtrX and a boundary:
#   the correction through transpX-D), as ≡-by-refl value tests.  A path
#   constructor without fields, read through the circle by the parity of the
#   winding number (Sq; SqLine along an index line that is an hcomp); a path
#   constructor with a field of the parameter, transported along `ua not`
#   (Field reads the field back under a free interval variable, FieldLoop
#   reads the loop); a point constructor of such a family (Point), and one
#   of a family indexed by the circle, transported round the loop and read
#   by a function into `Flip` (IxPoint: the function's transpX clause reads
#   the index line).  Each Rej twin states the other value.
# * AccIxHITNoTrD* / RejIxHITNoTrD*: a family with an index in `Prop` has no
#   transport function (defineTranspFun's toLType, Rules/Data.hs:863), and
#   its constructors no Kan operations, so `transp` at it is compData's last
#   equation (Primitive/Cubical.hs:686): it goes inside an hcomp (HComp, and
#   its Rej twin without the inner transports) and is stuck at a point or
#   path constructor (RejIxHITNoTrDCon / Path: not the constructor), except
#   at i1 (AccIxHITNoTrDStuck).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/ixhit-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
tag() { grep -o 'error: \[[^]]*\]' | head -1; }
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${ONLY:-}" ] && [[ "$n" != *"$ONLY"* ]]; then continue; fi
  rm -rf "$work/_build"
  at=$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" 2>&1); a=$?
  rt=$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    timeout 300 "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" 2>&1); r=$?
  atag=$(echo "$at" | tag); rtag=$(echo "$rt" | tag)
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" != "$want" ] && [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ "$rv" != "$want" ]; then verdict=OVER-REJECT; bad=1
  elif [ "$want" = no ] && [ "$atag" != "$rtag" ]; then verdict=TAG-MISMATCH; bad=1
  else verdict=PASS
  fi
  printf "%-26s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s) %-44s %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "${rtag:-}" "$verdict"
  [ "$verdict" = TAG-MISMATCH ] && echo "    agda tag: $atag"
done
exit $bad

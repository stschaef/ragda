#!/usr/bin/env bash
# Path types and higher inductive types, against real `agda` 2.9.0.
#
#   scripts/path-hit-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT.  OVER-REJECT is reported but does not fail the suite.
#
# What the rows pin, and why each is a *value* test rather than a typing one:
#
# * Path application and `reduceIApply`: `p i0` must be `x` for `p : x ≡ y`
#   (AccPathAppEndpoint) and must not be `y` (RejPathAppEndpoint).
# * `checkPath`: a lambda at a path type has its endpoints checked
#   (RejPathLamBoundary), and Path eta / the IApply spine comparison decide
#   `sym (sym p) ≡ p` (AccPathCombinators) but not `sym p ≡ p`
#   (RejSymNotId) nor a square with a wrong corner (RejSquareWrongCorner).
# * Interval patterns against a path-typed target (`p i = e`): the
#   IApply-confluence check is the only thing that compares `e[i0]`/`e[i1]`
#   with the path's endpoints.  Every RejClauseBoundary* row exits 0 if
#   `crate::iapply_confluence` is switched off -- measured: RejClauseBoundaryI0
#   was a WRONG-ACCEPT before it existed.  The rows cover i0 and i1, a clause
#   under a constructor split, a parameterised module (absolute clause
#   telescopes) and a pattern-matching lambda.
# * Higher inductive types: definitions, path constructors at their
#   endpoints (AccHITDefinitions, RejHITEndpoint), and a path constructor not
#   being the constant path (RejLoopIsRefl).
# * **Matching on a HIT.**  The Acc rows are eliminators that agda accepts,
#   each with ≡-by-refl rows that pin what they compute: on a point
#   constructor, on `loop i` for a variable `i`, and at `loop i0`/`i1`
#   (AccHITElimComputes, AccHITTruncElim -- recursion through `squash x y i`
#   -- and AccHITSquareElim, a two-dimensional constructor).  The Rej rows are
#   boundary mistakes agda rejects: wrong at `i0` only and at `i1` only
#   (RejHITBoundaryI0/I1), wrong on one side of a square (RejHITSquareSide),
#   `f (loop i) = false` against `f base = true` (RejHITElimNonConfluent), and
#   **RejHITElimCatchall**, `f base = true ; f x = false`, whose disagreement
#   exists only in the *covering* clause `f (loop i) = false`.  That last row
#   is the must-fail for `iapply_confluence.rs` checking the covering clauses:
#   checking the user's clauses instead turns it into a WRONG-ACCEPT
#   (measured).
# * **The hcomp clause.**  Coverage of a HIT split owes an inferred `hcomp`
#   clause; when it cannot be built agda rejects with
#   `SplitError.CannotCreateMissingClause` -- a Prop in the telescope after
#   the split (RejHITHCompPropTel, `test/Fail/CannotCreateMissingClause`) or
#   a Prop target (RejHITHCompPropTarget).  Both exit 0 if
#   `coverage::split::hcomp_clause_obligation` is skipped (measured).
# * The three checks that gated `import Agda.Primitive.Cubical`
#   (RejNoSplitInterval, RejCopyConstrainedPrim) and BUILTIN PATH's
#   verifyPath (RejPathBuiltinSwapped against AccPathBuiltinOwn).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/path-hit-oracle/cases"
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
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

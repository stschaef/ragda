#!/usr/bin/env bash
# Index unification's Deletion step -- the K rule -- and the options that gate
# it (Rules/LHS/Unify.hs:533-547).  Acc* must exit 0 under both ragda and
# agda 2.9.0, Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# The options are in each file's OPTIONS pragma, never on the command line,
# so that both binaries read them through the same path.
#
# What the rows pin:
#
# * the option table in `unify::KRule`: K is on by default; --without-K,
#   --cubical-compatible and --cubical turn it off; --with-K turns it back on
#   in either order, including against --cubical-compatible (which only
#   `setDefault`s optWithoutK).  RejKWithoutK is the must-fail row: a
#   Deletion that ignores the option accepts it.
# * `eSplitOnStrict`: K for an SSet equality checks under --without-K
#   (AccStrictWithoutK); --two-level alone does not do it
#   (RejFibrantWithoutKTwoLevel).
# * literals: `literalStrategy` proposes a Deletion for equal literals, so
#   `"a" =?= "a"` is refused under --without-K (RejWithoutKStringLit, a wrong
#   accept at eaff9d4) while `5 =?= 5 : Nat` is rescued by dataStrategy
#   (AccWithoutKNatLit).
# * the reflexivity check itself: RejDeleteNonReflexive is accepted by a
#   Deletion that skips `pureBlockOrEqualTerm`; the KeepsVar pair checks that a
#   Deletion refines nothing (`T true = Unit` / `S true = Empty`).
#
# The two `--cubical-compatible --with-K` rows (AccKCubicalCompatibleWithK,
# AccKWithKCubicalCompatible) were KNOWN-OVER-REJECTs while the coverage
# checker refused every split of an indexed family under --cubical-compatible;
# that split is now checked (`coverage::split::compute_neighbourhoods`), and
# the Deletion they rely on is performed (the unifier reads only optWithoutK).
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/k-rule-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  out="$("$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ $known -eq 1 ] && [ $r -eq 86 ] && [[ "$out" != *"K rule"* ]]; then verdict=KNOWN-OVER-REJECT
  elif [ $known -eq 1 ]; then verdict=KNOWN-ROW-WRONG-REASON; bad=1
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

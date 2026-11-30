#!/usr/bin/env bash
# compareAtom's both-blocked arm, checkDefinitionalEquality via pureCompareAs
# (Conversion.hs:614, Conversion/Pure.hs:90), against real `agda` 2.9.0.
#
#   scripts/pure-compare-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT.  OVER-REJECT is reported but does not fail the suite.
#
# The cubical shape of what generalize-oracle's AccBlockedPure/RejBlockedPure
# pin with an ordinary meta: here the shared blocker is a *frozen
# generalisable type* ?A under `hcomp`, which is how Cubical.Data.Int's cone
# met it (Cubical.Foundations.Path's Square→compPathΩ²).
#
# * AccBothBlockedGeneralized: both sides are hcomp at ?A, so both are
#   blocked on ?A.  Postponing on ?A alone never woke the constraint; it
#   reached computeGeneralization and left a pruned level meta unsolved
#   (exit 86 before 28bd75ee: the one unsolved meta of Data.Int's cone).  The
#   pure comparison parks it on the metas it needs.
# * AccBothBlockedSame: p ∙ q against itself at ?A.
# * RejBothBlockedGeneralized, RejBothBlockedSwapped (q ∙ p against p ∙ q):
#   the same shape where the two blocked sides are not equal.
# * **Must-fail.**  Treating a flexibly blocked pure comparison as equal
#   (`pure_compare_as`'s `Flex` arm answering true) turns
#   RejBothBlockedGeneralized and RejBothBlockedSwapped into WRONG-ACCEPTs
#   (measured on a mutant build, reverted).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pure-compare-oracle/cases"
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
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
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

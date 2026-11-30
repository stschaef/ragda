#!/usr/bin/env bash
# checkExpr's irrelevantIfProp (Rules/Term.hs:1514): a term whose type is a
# Prop is checked with the irrelevant variables usable
# (applyModalityToContext irrelevant) and comes back as DontCare.  The Acc
# rows use an irrelevant variable where only that makes it legal; the Rej
# rows check that it stays unusable outside a Prop, that the termination
# checker still looks under the DontCare, and that a DontCare argument does
# not make unequal relevant parts equal.  Acc* must exit 0 under both ragda
# and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=6G -- \
#     scripts/prop-irrelevance-oracle.sh [ragda]
#
# Must-fail (commit that added the oracle): with the irrelevant modality
# applied to every checkExpr, not only at a Prop type, RejIrrVarInSet,
# RejIrrVarSetField and RejPropEqWrong turn WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/prop-irrelevance-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) want=any ;; esac
  cp "$f" "$tmp/"
  (cd "$tmp" && timeout 120 agda --ignore-interfaces --no-default-libraries "$n.agda" >/dev/null 2>&1); a=$?
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i "$prim" "$n.agda" >/dev/null 2>&1); r=$?
  rm -f "$tmp/$n.agda"
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$want" = any ]; then
    if [ "$av" = "$rv" ]; then verdict=SAME
    elif [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1
    elif [ $r -eq 86 ] && [ $known -eq 1 ]; then verdict=KNOWN-OVER-REJECT
    else verdict=DIFFERENT; bad=1
    fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-24s want=%-3s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

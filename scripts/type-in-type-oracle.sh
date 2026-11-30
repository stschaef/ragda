#!/usr/bin/env bash
# --type-in-type: the `Levels` class of `etaExpandMetaSafe` (MetaVars.hs:747-757)
# and `equalLevel`'s `unlessM typeInType` (Conversion.hs:1714, 1811).
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# AccLevelMetaZero (Succeed/Issue1764, TypeInTypeAndUnivPoly): an unconstrained
# Level meta is solved with 0.  Its twin RejLevelMetaNoTypeInType is the same
# program without the option, where the level metas stay unsolved: dropping
# the `typeInType` test from the expansion turns it into a WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/type-in-type-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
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

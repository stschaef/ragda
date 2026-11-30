#!/usr/bin/env bash
# miMetaOccursCheck: `initOccursCheck` (MetaVars/Occurs.hs:122) looks into the
# bodies of the current mutual block's definitions only for a meta created
# with RunMetaOccursCheck.  The DontRunMetaOccursCheck metas (a postponed
# problem's meta and alias, a blocked term's twin, instance metas, inferred
# @tactic holes, generalisation metas) skip the look-in.
#
# AccAliasOccurs / RejAliasOccurs{Value,Loop}: a postponed alias that occurs
# in its own where-function's body is still assigned (Cubical.Foundations.
# Equiv.Dependent's compIsoOver, the root of the "termination call graph
# incomplete" cone).  RejOccursDefLoop / AccOccursDefLoop: Issue585t under
# {-# TERMINATING #-}: an ordinary meta whose solution loops through a
# definition of the mutual block stays unsolved, as agda leaves it.
#
# Acc* must exit 0 under ragda and agda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Must-fail (measured): see the commit that added this oracle.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/occurs-mode-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

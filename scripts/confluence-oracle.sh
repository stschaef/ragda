#!/usr/bin/env bash
# Confluence checking of rewrite rules: `--local-confluence-check` and
# `--confluence-check` (TypeChecking/Rewriting/Confluence.hs, Clause.hs).
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  The four confluence warnings are
# errorWarnings, so a Rej row needs no `refl`: agda fails the module on the
# warning itself.
#
# PENDING lists Acc rows ragda must refuse with exit 86 for now (reported
# KNOWN-OVER-REJECT).
#
# Must-fail (agda-tc, crate::confluence), each turning its row WRONG-ACCEPT
# against agda 2.9.0, then reverted:
#   constructor heads (makeHead's Constructor arm, getTypedHead's Con arm):
#   without the constructor's defMatchable from Rules/Record.hs:391, or
#   without the projection's rebuilt defining clause, RejGlobalConHeadRecordField
#   (Fail/Issue3538-2-record) is WRONG-ACCEPT; ragda before the port
#   (exit 86) makes AccLocalConHead, AccLocalConHeadJoinable OVER-REJECT.
#   moduleParamsToApply [] under inTopContext: without it AccLocalParamModuleSelf
#   is OVER-REJECT (86).
#   checkCriticalPair never warns            -> RejLocalTopNotJoinable,
#                                               RejLocalSubNotJoinable,
#                                               RejLocalStep3NotJoinable,
#                                               RejLocalRuleVsClause
#   RewriteMaybeNonConfluent raised under a
#   non-error name                           -> RejLocalMaybeTypeLevel
#   (ignoring the leftover constraints instead keeps the pair, which then
#   fails to join: still rejected, as RewriteNonConfluent)
#   step 2 (subpattern holes) skipped        -> RejLocalSubNotJoinable
#   step 3 (rules matching on the head)
#   skipped                                  -> RejLocalStep3NotJoinable
#   clause rules left out of getAllRulesFor  -> RejLocalRuleVsClause
#   RewriteAmbiguousRules under a non-error
#   name                                     -> RejGlobalAmbiguous
#   RewriteMissingRule under a non-error name -> RejGlobalMissingRule,
#                                               RejGlobalSortedRules,
#                                               RejGlobalLhsReducesKept
#   sortRulesOfSymbol skipped                -> RejGlobalSortedRules
#   checkNoLhsReduction not skipped under
#   the global check                         -> RejGlobalLhsReducesKept
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/confluence-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
PENDING=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  pending=0; [[ "$PENDING" == *" $n "* ]] && pending=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $pending -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $pending -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

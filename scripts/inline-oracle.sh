#!/usr/bin/env bash
# {-# INLINE #-}: function inlining (unfoldInlined) and constructor inlining
# (recordRHSToCopatterns).  Acc* must exit 0 under both ragda and agda 2.9.0;
# Rej* non-zero under both.  AGDA-MISMATCH is reported before anything else:
# it means the fixture is wrong, not the port.
#
# The Rej rows are the load-bearing ones.  RejNoInlineCon / RejNoInlineFun are
# the Acc bodies with the pragma removed, and RejInlineConOnlyFunOpaque inlines
# the constructor but not the helper, so the translation never sees a Con.
# All three must stay [TerminationIssue]: an implementation that inlined
# without being asked, or translated a non-INLINE constructor, fails them.
#
# KNOWN_OVER_REJECT: the constructor Acc rows pass termination but stop at the
# post-pass audit's Record arm, which holds recursive records to a strict
# termination footprint on purpose (see agda-cli/src/typecheck.rs, the
# `Defn::Record(r)` arm of termination_ran).  A plain coinductive copattern
# definition with no INLINE at all is refused the same way, so this is not an
# INLINE gap.  If one of these ever passes, the suite fails so the list is
# pruned rather than left stale.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/inline-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-/home/steven/agda/src/data/lib/prim}"
KNOWN_OVER_REJECT=" AccInlineCon AccInlineFunCon "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  # A known row must be refused by the AUDIT (86), not by the termination
  # checker (42).  86 means the constructor translation made the recursion
  # guarded and only the Record gate is left; 42 means the translation did not
  # fire.  Exit-code *class* alone ("no") cannot tell them apart.
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ $known -eq 1 ]; then verdict=TRANSLATION-DID-NOT-FIRE; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

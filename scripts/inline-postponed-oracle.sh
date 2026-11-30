#!/usr/bin/env bash
# unfoldInlined on the result of checkArguments' continuation
# (Rules/Application.hs:272, 440), including a spine postponed by
# postponeArgs and resumed later: an under-applied INLINE `comp size g`
# must reach the termination checker as `λ x → size (g x)`.  The Rej rows
# loop through the inlined function and must stay rejected.
#
# *OwnSpineResumed: the INLINE function's own spine is postponed (its type
# after two arguments is blocked on an instance meta), so check_expr returns
# the postponed meta and only the resumed continuation sees `comp size g 5`.
# Must-fail (throwaway build, reverted): application.rs check_arguments_
# without its unfold_inlined -> AccInlineOwnSpineResumed OVER-REJECT
# ([TerminationIssue]); every other row stays PASS, so this is the row that
# guards c0914b93.  (The *ResumedSpine/*LiteralSpine rows do resume through
# the continuation, but the inlined call is an *argument* there, which its
# own check_expr already unfolds.)
#
# Acc*/Rej* must exit 0 / non-zero under both ragda and agda 2.9.0;
# AGDA-MISMATCH is reported first.
#
# Run under ragda.slice, e.g.
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/inline-postponed-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/inline-postponed-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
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
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=PASS
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

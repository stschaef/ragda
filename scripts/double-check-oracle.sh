#!/usr/bin/env bash
# --double-check: re-check every clause body (Rules/Def.hs:769, `noConstraints
# $ withFrozenMetas $ checkInternal v CmpLeq trhs`) and every meta solution
# before it is assigned (MetaVars.hs:1409, checkSolutionForMeta) with the
# internal type checker.  The option only adds checks, so a well-typed program
# stays accepted, and what can go wrong in a port is a refusal: the re-check
# running in the wrong context or against the wrong type, or meeting a term
# check_internal cannot handle.
#
#   Acc*  elaboration-heavy programs that must NOT be refused: the re-check
#         runs on every body and solution in them (AccSmokeAll is the whole
#         lib-smoke library, which is why the option is on the command line);
#   Rej*  programs that stay rejected under the option.  RejIssue4283 is
#         test/Fail/Issue4283; agda 2.9.0 rejects it without the option too,
#         so no row here is decided by the option alone.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both.
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/double-check-oracle/cases"
smoke="$here/lib-smoke-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
want_rows=7
bad=0
rows=0
if [ ! -x "$ragda" ]; then echo "NO-RAGDA: $ragda is not an executable"; exit 1; fi
for f in "$cases"/*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  # On the command line too, so that the imports (the Smoke library) are
  # re-checked as well: a pragma covers its own module only.
  dc=(--double-check)
  agda --ignore-interfaces --no-default-libraries "${dc[@]}" -i "$cases" -i "$smoke" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces "${dc[@]}" -i "$cases" -i "$smoke" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  rows=$((rows + 1))
  printf "%-24s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
if [ $rows -ne $want_rows ]; then echo "ROWS-MISSING: $rows of $want_rows rows ran"; bad=1; fi
exit $bad

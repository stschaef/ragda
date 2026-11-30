#!/usr/bin/env bash
# The opt-out pragmas and flags agda honours, row by row: each must switch off
# EXACTLY the check agda switches off, for EXACTLY the declarations agda
# applies it to.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej*
# non-zero under both, and AGDA-MISMATCH is reported first.  Files whose name
# starts with neither (Helper*) are imported by rows and are not rows.
#
# Termination (Syntax/Concrete/Definitions.hs nicePragma, Termination/
# TermCheck.hs termMutual):
#   * NO_TERMINATION_CHECK is NON_TERMINATING plus the unsafe
#     PragmaNoTerminationCheck warning (Definitions.hs:572), so its function
#     does NOT reduce (RejNoTermCheckNoReduce) while TERMINATING's does
#     (AccTermReduces).
#   * a pragma covers its own mutual block (AccTermMutualSibling,
#     AccNoTermCheckMutualSibling: inferMutualBlocks combines the members'
#     checks) and the where-functions checked inside it (AccTermWhere), but
#     not a sibling outside the block (RejTermSibling, RejNoTermCheckSibling)
#     nor its enclosing function (RejTermInWhereOnly); in front of a data
#     type it is InvalidTerminationCheckPragma and covers nothing
#     (RejTermOnData).
#   * MEASURE is accepted by the nicifier and then read by nothing: the
#     function is still checked (RejMeasureLoop).
#   * --no-termination-check (termMutual's ifNotM) switches the check off
#     for the current file only (RejOptNoTermImport; agda's own
#     Fail/PragmasApplyOnlyToCurrentModule), leaves reduction alone
#     (AccOptNoTermReduces), switches off nothing else
#     (RejOptNoTermCoverage), and is SafeFlagPragma under --safe
#     (RejOptNoTermSafe).  In the module body it is UselessPragma and does
#     nothing (RejOptNoTermInBody, AccOptInBodyUseless; Rules/Decl.hs:849).
#
# Eta (Rules/Record.hs:200-213, Records.hs unguardedRecord), universe
# (Rules/Data.hs fitsIn, checkIndexSorts) and CATCHALL (Coverage.hs:237-246)
# rows: see the cases.
#
# NON_COVERING (Rules/Decl.hs:881 eCoverageCheck, Coverage.hs:207-212): the
# function keeps its partial case tree and no CoverageIssue is raised
# (AccNonCov); the covered cases reduce (AccNonCovReduces) and the missing
# ones are stuck, at the value and the type level, for the module and for an
# importer (RejNonCovStuck, RejNonCovTypeLevel, RejNonCovEquated,
# RejNonCovImportStuck; AccNonCovImport).  The pragma covers the next
# function or mutual block (AccNonCovMutual) and the extended lambdas checked
# under it (AccNonCovLambda), but not a sibling (RejNonCovSibling) nor a
# where block, which is its own mutual declaration (RejNonCovWhere); in
# front of a data type it is InvalidCoverageCheckPragma and covers nothing
# (RejNonCovOnData); under --safe it is SafeFlagNoCoverageCheck
# (RejNonCovSafe).
#
# --allow-incomplete-matches (Options/Base.hs:819: incompleteMatchWarnings
# leaves the warning mode; Coverage.hs:207-212): a partial function of the
# current file is accepted with nothing printed (AccOptAllowIncomplete,
# AccOptAllowIncompleteLambda), its covered cases reduce and its missing ones
# are stuck (AccOptAllowIncompleteReduces, RejOptAllowIncompleteStuck), for
# an importer too (AccOptAllowIncompleteImport,
# RejOptAllowIncompleteImportStuck); the option is the current file's and
# does not excuse an import (RejOptAllowIncompleteImport), switches off
# nothing else (RejOptAllowIncompleteTermination) and is SafeFlagPragma
# under --safe (RejOptAllowIncompleteSafe).  Must-fail, measured 2026-11-22:
# coverage_verdict never records CoverageIssue -> RejOptAllowIncompleteImport
# WRONG-ACCEPT (with RejCatchallMissingCase, RejNoCovPragmaMissing,
# RejNonCovOnData, RejNonCovSibling, RejNonCovWhere, RejOptNoTermCoverage).
#
# Must-fail, measured 2026-10-29 (each mutation widens one opt-out by one
# step; every listed Rej row went WRONG-ACCEPT, every other row stayed PASS):
#   * nicifier maps NO_TERMINATION_CHECK to TERMINATING, not NON_TERMINATING
#       -> RejNoTermCheckNoReduce
#   * with_termination_check_pragma does not restore term_chk (the pragma
#     leaks to the next declaration) -> RejTermSibling, RejNoTermCheckSibling
#   * NO_UNIVERSE_CHECK's uni_chk not restored -> RejNoUnivSibling,
#     RejNoUnivMutualSibling
#   * every record put in TCState::eta_from_pragma -> RejEtaUnguardedNoPragma,
#     RejEtaPragmaWrongRecord
#   * --no-termination-check applied to the (non-Agda.*) import cone too
#     -> RejOptNoTermImport
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/opt-out-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${ONLY:-}" ] && [[ "$n" != $ONLY ]]; then continue; fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-30s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

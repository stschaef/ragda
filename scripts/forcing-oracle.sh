#!/usr/bin/env bash
# The forcing analysis (TypeChecking/Forcing.hs: computeForcingAnnotations)
# and each of its readers.  Acc* must exit 0 under both ragda and agda 2.9.0,
# Rej* non-zero under both, and AGDA-MISMATCH is reported first.
#
# Readers and their rows:
#
# * the analysis itself: an occurrence under an irrelevant constructor
#   argument is not forced (#2819) -- RejForcedUnderIrrelevant, upstream's
#   Fail/Issue2819, a proof of Empty if `x` is forced;
# * conversion (`compareElims` skips a forced argument): two applications
#   differing only in a NON-forced argument stay unequal --
#   RejNonForcedArgDiffers / AccForcedArgSame;
# * fitsIn: a forced argument skips the sort check only under
#   --large-indices, which is off -- RejForcedTooBig / AccForcedFits;
# * the unifier (`flexForced`, `chooseFlex`, `patternBindingForcedVars`):
#   AccForcedBindingTermination (the binding is what makes the recursive
#   call a structural descent), AccForcedPatternBinding and
#   AccForcedChooseFlex (Issue1075's coverage shapes), and
#   RejForcedPatternBindingWrongField as a regression row.
# * termination keeps forced arguments (`--forced-argument-recursion`, on by
#   default; its negation is refused by the driver), so a mutation of the
#   analysis cannot change a termination verdict: no row.
#
# Must-fail evidence (env-gated mutants, built and reverted):
#   every candidate marked forced  -> RejNonForcedArgDiffers and
#                                     RejForcedUnderIrrelevant WRONG-ACCEPT;
#   #2819's modality test dropped  -> RejForcedUnderIrrelevant WRONG-ACCEPT;
#   fitsIn's --large-indices test  -> RejForcedTooBig WRONG-ACCEPT;
#   patternBindingForcedVars off   -> AccForcedBindingTermination OVER-REJECT;
#   chooseFlex fixed at ChooseRight -> no row here moves; only
#                                     Succeed/Issue1075 (CoverageIssue again)
#                                     shows it;
#   DontCare guard dropped (forcing
#     and parseDotP)               -> FailDotPatternPropDescent WRONG-ACCEPT;
#   parseDotP switched off         -> AccDotPatternDescent OVER-REJECT;
#   parseDotP descending irrelevant
#     arguments                    -> no row moves: FailDotPatternIrrelevant-
#                                     Descent stays rejected (the call
#                                     matrix's own comparison drops the
#                                     irrelevant field too).
#
# Fail* rows: upstream test/Fail cases fixed after the installed agda was
# built; the reference binary is not run on them (it accepts Issue8699 and
# loops on Issue8699Prop).
#
# Reference agda runs under a 10G cap and ragda under 4G with a timeout, per
# the project rules.
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/forcing-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -- agda "$@"
  else
    agda "$@"
  fi
}
run_ragda() {
  if command -v systemd-run >/dev/null 2>&1; then
    timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- "$ragda" "$@"
  else
    timeout 60 "$ragda" "$@"
  fi
}
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  # `Fail*` rows are upstream test/Fail cases fixed after the installed agda
  # 2.9.0 was built (it accepts one and loops on the other): ragda must
  # reject, and the reference binary is not run on them.
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  if [ $stale -eq 1 ]; then
    a=-
  else
    run_agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  fi
  run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ $stale -eq 1 ]; then
    if [ "$rv" = no ]; then verdict=PASS-AGDA-NOT-RUN; else verdict=WRONG-ACCEPT; bad=1; fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

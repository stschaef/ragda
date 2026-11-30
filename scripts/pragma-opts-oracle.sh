#!/usr/bin/env bash
# Pragma options honoured (or found vacuous) in the Phase-2 option tail.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
#   * --injective-type-constructors: injectiveTypeConStrategy
#     (Rules/LHS/Unify.hs:478-503) admits data, record, axiom heads
#     (AccInjTyConPostulate, AccInjTyConData), not functions
#     (RejInjTyConFunction) nor an AbstractDefn (RejInjTyConAbstract, #2250);
#     off by default (RejInjTyConOff); unsafe (RejInjTyConSafe).
#   * --no-copatterns: NeedOptionCopatterns at a copattern LHS
#     (ConcreteToAbstract.hs:3667; RejNoCopatterns, RejNoCopatternsWith),
#     nothing else (AccNoCopatternsPlain, AccCopatterns).
#   * --no-require-unique-meta-solutions: compareAs's funFirstOrder shortcut
#     (Conversion.hs:201-206) needs both the flag and INJECTIVE_FOR_INFERENCE
#     (AccInjForInference, RejInjForInferenceNoFlag,
#     RejInjForInferenceNoPragma).
#   * --experimental-lossy-unification is --lossy-unification
#     (renamedNoArgOption; AccExperimentalLossy, RejLossyOff,
#     RejExperimentalLossyWrong).
#   * --profile, --no-fast-reduce, --save-metas change no verdict
#     (AccProfile, RejProfileWrong, RejProfileBad's addProfileOption error,
#     AccNoFastReduce, RejNoFastReduceWrong, AccSaveMetas, RejSaveMetasWrong).
#
# Must-fail, measured 2026-11-27 (each reverted after):
#   * injective_type_con_strategy admits Function and AbstractDefn heads
#       -> RejInjTyConFunction, RejInjTyConAbstract WRONG-ACCEPT
#   * the NeedOptionCopatterns check removed
#       -> RejNoCopatterns, RejNoCopatternsWith WRONG-ACCEPT
#   * try_first_order ignores require_unique_meta_solutions
#       -> RejInjForInferenceNoFlag WRONG-ACCEPT
#   * check_positivity's policy never enabled
#       -> RejPositivityOff, RejNoPositivityImportOwn WRONG-ACCEPT
#   * the tc.proj.like.crash refusal in make_projection removed
#       -> RejCrashReached WRONG-ACCEPT
#   * a DISPLAY pragma's expandPatternSynonyms error dropped
#       -> RejDisplayPatSynArgs WRONG-ACCEPT
#   * try_insert_hidden_lambda without checkSizeLtSat (main at 93627dbc, a
#     real wrong accept there) -> RejSizeLtInsertedLambda WRONG-ACCEPT
#
# Hidden-lambda insertion checks `A.Lam … e` via useTargetType, whose
# checkSizeLtSat (Rules/Term.hs:671) rejects stepping under a possibly empty
# Size< i (RejSizeLtInsertedLambda = Fail/Issue1523a's error) and allows it
# when the context proves i non-zero (AccSizeLtInsertedLambda).
#
# Also:
#   * --no-positivity-check is NO_POSITIVITY_CHECK on every block of the
#     file (Positivity.hs:180-183; AccNoPositivity, RejPositivityOff); the
#     record half still runs (RejNoPositivityRecord); it is the file's own
#     (AccNoPositivityImport, RejNoPositivityImportOwn); unsafe
#     (RejNoPositivitySafe).
#   * __CRASH_WHEN__ (Monad/Debug.hs:423): agda exits 120 where the guarded
#     code runs and ragda refuses there (RejCrashReached,
#     RejIApplyCrashReached); elsewhere, or at another level, nothing
#     happens (AccCrashNotReached, AccCrashOtherLevel,
#     AccIApplyCrashNoCubical).
#   * bindBuiltinNoDef is inTopContext (AccBuiltinNoDefParam).
#   * a lone `data _ where` block is InvalidConstructorBlock and dropped
#     (AccLoneConstructor, RejLoneConstructorUse).
#   * DISPLAY pragmas expand pattern synonyms on the lhs, head included
#     (ConcreteToAbstract.hs:3227-3235; AccDisplayPatSyn,
#     RejDisplayPatSynArgs, RejDisplayPatSynWrong = Fail/Issue2132).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pragma-opts-oracle/cases"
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

#!/usr/bin/env bash
# Rewriting: `--rewriting`, `{-# BUILTIN REWRITE #-}` and `{-# REWRITE #-}`
# (TypeChecking/Rewriting.hs, Rewriting/{NonLinMatch,NonLinPattern}.hs,
# ConcreteToAbstract.hs:3090, Rules/Builtin.hs:274).
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# A REWRITE rule extends definitional equality, so every Rej row is a program
# that typechecks exactly when a rule is (wrongly) taken into account or a
# check is (wrongly) skipped.  Upstream's rule-validity failures are the
# *warning* IllegalRewriteRule (Monad/Context.hs:630, not in errorWarnings):
# the rule is dropped and the module goes on, so a validity Rej row is "an
# invalid rule plus a refl that only holds if the rule fires".
#
# PENDING lists Acc rows (reported KNOWN-OVER-REJECT, the gate convention) whose rule cannot be applied yet: ragda must refuse
# them with exit 86 (never 0 by accident, never 42).
#   Must-fail (path patterns): the PLam-at-path body applied at i0 instead of
#   the bound interval variable -> RejPLamPathNotRefl WRONG-ACCEPT; the IApply
#   pattern matched against i0 -> RejIApplyHITWrong WRONG-ACCEPT.
#   Must-fail (slice 1): make verify_builtin_rewrite return Ok(()) ->
#   RejBuiltinRewriteNotSort, RejBuiltinRewriteTooFewArgs and
#   RejBuiltinRewriteHiddenArg turn WRONG-ACCEPT.  Drop get_qname_from_term's
#   under-applied guard -> RejBuiltinRewriteNoName (Fail/Issue6011).
#   Must-fail (slice 2a): getBuiltinRewriteRelations with an empty default
#   -> RejRuleNoBuiltinRewrite.
#   Must-fail (slice 3, crate agda-tc, rewriting.rs):
#     skip tellSub's conversion check        -> RejNonLinearMismatch
#     skip checkPostponedEquations           -> RejLiteralPTermMismatch
#     a type-constructor head is legal       -> RejRuleHeadTypeConstructor
#     any 2-argument Def is the relation     -> RejRuleNotTargetRelation
#     no bound-variable checks, and holes in
#     makeSubstitution filled               -> RejUnboundVarFromEmpty
#     rules appended instead of prepended    -> RejRuleOrderNewestFirst
#     skip setNotInjective on rule addition  -> RejRuleHeadNotInjective
#     PBoundVar matches any variable         -> RejHOBoundVarOuter
#   each WRONG-ACCEPT against agda 2.9.0.  Dropping the reallyFree
#   bad-variable test does not turn RejHOConstFunctionDependent into a
#   wrong accept: the escaping variable becomes a dummy term, which no
#   conversion accepts, so the row stays rejected either way.
#   Must-fail (reallyFree, free/reduce.rs):
#     reallyFree's Left (blocked) reported as a plain mismatch
#                                            -> RejPLamConstBlockedDecomposes
#                                               WRONG-ACCEPT (and
#                                               AccPLamConstBlockedThenSolved
#                                               OVER-REJECT)
#     forceNotFree never reduces              -> AccPLamConstReallyFreeReduces
#                                               OVER-REJECT
#   Must-fail (eta-record pattern positions, rewriting.rs):
#     isDefSing's record arm answers NeverSing -> RejEtaUnitAlwaysSing and
#                                               RejEtaPairOfUnitAlwaysSing
#                                               WRONG-ACCEPT
#     isDefSing's record arm ignores the fields (AlwaysSing)
#                                            -> AccEtaPairMaybeSing OVER-REJECT
#     matcher eta arm pairs fields with patterns in reverse
#                                            -> RejEtaRecordMatchWrongField
#                                               WRONG-ACCEPT
#   Must-fail (PPi/PSort patterns, rewriting.rs):
#     PPi's domain not matched                -> RejPiPatternDomMismatch
#                                               WRONG-ACCEPT (AccPiPattern
#                                               OVER-REJECT)
#     PUniv ignores the universe              -> RejSortPatternUniv WRONG-ACCEPT
#     tellSub skips the comparison at Level   -> RejSortPatternLevelMismatch
#                                               WRONG-ACCEPT
#     patternFrom's eta arm is `done` (PTerm) -> AccEtaRecordConPattern,
#                                               AccEtaRecordMatchExpands
#                                               OVER-REJECT
#   Must-fail (rules in a where block, rewriting.rs clauses_started):
#     clauses_started answers true always    -> RejRuleInWhereFirstClause,
#                                               RejRuleBeforeFunctionDefinition,
#                                               RejRuleWhereBlockBeforeDefinition
#                                               WRONG-ACCEPT
#     clauses_started answers false always   -> AccRuleInWhereLaterClause
#     (the code before it)                      OVER-REJECT ([UnequalTerms])
#   Must-fail (patternFrom's lsuc/_⊔_ arm, NonLinPattern.hs:195):
#     the arm disabled (PDef _⊔_ [a, b])     -> AccRuleLevelMaxIsPTerm
#                                               OVER-REJECT ([CannotApply])
#     skip checkPostponedEquations           -> RejRuleLevelMaxPTermMismatch
#                                               WRONG-ACCEPT
#   Must-fail (the matcher's eta arms and permuted tellSub, rewriting.rs):
#     the eta arms' PTerm (var 0) not compared -> RejEtaPiDef, RejEtaPiBoundVar
#                                               WRONG-ACCEPT
#     mkField's ps' = ps for every constructor -> AccEtaRecordMkField,
#                                               AccEtaRecordBoundVar
#                                               OVER-REJECT
#     every field pattern projects the first
#     field                                  -> RejEtaRecordMkField,
#                                               RejEtaRecordBoundVar
#                                               WRONG-ACCEPT
#     a second higher-order binding not
#     compared at the permuted telePi        -> RejHONonLinearPermuted,
#                                               RejHONonLinearSubset
#                                               WRONG-ACCEPT
#   The Acc rows at a type that is a Pi or a record only at match time are
#   exit 86 before the eta arms (patternFrom eta-expands at known types).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/rewriting-oracle/cases"
lib="$cases/lib"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
PENDING=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" -i "$lib" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$lib" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

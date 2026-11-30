#!/usr/bin/env bash
# Wrong rejects found by the library comparison (agda 2.9.0 accepts the
# library module, ragda exited 42), minimised to standalone files, each with
# Rej twins.  Against real `agda` 2.9.0.
#
#   scripts/lib-wrong-reject-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH is checked first and is a failure, as is WRONG-ACCEPT.
# OVER-REJECT is a failure too: these rows exist because ragda rejected them.
#
# Why no row pins the deferred termination re-check
# (rules::decl::check_termination_, rows *TermDeferredMeta).  A block is
# deferred only when a meta in its clauses is still open when its termination
# check runs, and so is not one the block created: that block's own metas are
# frozen and solved, or left open for good, by the end of the block, in agda
# and here alike.  Agda runs the same check at the same point and treats an
# open meta as "no call" (TermCheck.hs:1214).  So a Rej row needs agda to see
# a call that ragda cannot see at the first check.  That only happens when
# agda has already solved a meta that ragda solves only later in the
# declaration, i.e. a difference in meta-solving order between the two. Every
# such difference is a solver bug to be fixed, not something to build a row
# from.  A call that only appears after the meta is solved later is one agda
# never sees (it accepts), and the re-check would reject it: a safe
# over-reject, not a Rej row.  The re-check is there against solver gaps not
# yet known (the RejOpenInstanceLoop family in soundness-leads-oracle), which
# is why skipping it flips no row here.
#
# * stdlib Data.Nat.Properties, [CoverageIssue] (m<1+n⇒m<n∨m≡n): a Nat
#   literal pattern is split as its suc/zero tower (expandLitPattern,
#   Rules/LHS.hs:224 and :1062), so `f {0}` beside `f {suc m}` is one
#   constructor split and the missing `{suc m} {0}` is seen to be absurd
#   (AccNatLitAbsurd, AccNatLitIndex; twins RejNatLitMissing,
#   RejNatLitNotAbsurd, RejNatLitValue, RejNatLitPred, RejNatLitIndex,
#   RejNatLitIndexAbsurd).
#   Must-fail (measured, then reverted): without the expansion in split_arg
#   AccNatLitAbsurd is OVER-REJECT; dropping a literal-vs-constructor
#   equation in updateProblemEqs instead of expanding it makes RejNatLitIndex
#   a WRONG-ACCEPT.
# * stdlib Data.Nat.Properties, [UnsolvedConstraints] (*-cancelʳ-≤):
#   isUnstableDef (Injectivity.hs:136) names six cubical primitives; ragda
#   called every primitive unstable, so a neutral `m * suc k` had no head and
#   `_ + m * suc k = suc k + m * suc k` was never solved by inverting _+_
#   (AccInjNatTimes, AccCancelNonZero; twins RejInjNatTimesSol,
#   RejInjNatTimesMismatch, RejCancelNonZeroSwap).
#   Must-fail (measured, then reverted): restoring the every-primitive rule
#   makes AccInjNatTimes and AccCancelNonZero OVER-REJECT.
# * stdlib Data.Nat.Properties ⊔≡⊔′ (exit 86 before): `with e in eq` and
#   `with p ← e in eq` -- piAbstract IdiomType (Abstract.hs:80), withArguments
#   (With.hs:212), insertInspects (Rules/Def.hs:514), invertEqnRHS IdiomType
#   (Rules/Def.hs:949) (AccWithIn, AccWithInRefl; twins RejWithInSwap,
#   RejWithInFlip, RejWithInValue, RejWithInSubst, RejWithInReflValue,
#   RejWithInReflSet).  AccWithInRefl is test/Succeed/Issue8312's shape,
#   which also needs noConstraints to ignore non-blocking constraints
#   (Constraints.hs:174).
#   Must-fail (measured, then reverted): building the equation as `w ≡ v`
#   makes AccWithIn OVER-REJECT; keeping non-blocking constraints in
#   no_constraints makes AccWithInRefl OVER-REJECT.
# * stdlib Data.List.Fresh [UnsolvedConstraints]/[UnsolvedMetaVariables]:
#   a generalisable meta solved by eta-expansion must pass its field metas
#   on (canGeneralize, Generalize.hs:356), which needs them made at the
#   parent meta's checkpoint (withMetaInfo' in etaExpandMetaTCM,
#   MetaVars.hs:719) (AccGenEtaFields; twin RejGenEtaFields).
#   Must-fail (measured, then reverted): making the field metas at the
#   rebuilt context's fresh checkpoint makes AccGenEtaFields OVER-REJECT.
# * stdlib Data.List.Fresh.Relation.Unary.{Any,All} (exit 86, doPrune
#   refusal): the GenRec record's telescope is abstracted over the context
#   from its creation (addConstant', instance Abstract Defn,
#   Substitute.hs:743), so pruneUnsolvedMetas' assignments can eta-expand
#   the record variable (AccGenPruneRecTel; twin RejGenPruneRecTel).
#   Must-fail (measured, then reverted): the fields-only telescope makes
#   AccGenPruneRecTel exit 86 (OVER-REJECT).
# * stdlib System.Environment / System.Process [UnsolvedConstraints]:
#   dropSameCandidates reduces the winning instance in its own state before
#   the fresh-meta test (InstanceArguments.hs:851), so two candidates that
#   both reduce to TrustMe are one solution (AccInstSameReduct; twin
#   RejInstDistinct, where they differ and agda reports the ambiguity).
#   Must-fail (measured, then reverted): treating every later candidate as
#   equal makes RejInstDistinct a WRONG-ACCEPT.
# * stdlib Data.W (and the modules behind it) [exit 86 "Generalize prune
#   permutation"]: a killArgs-pruned meta whose permutation keeps binders
#   after the GenRec (and arguments beyond its context) is pruned in its whole
#   creation context, as pruneMeta's enterClosure does (Generalize.hs:614;
#   getMetaContextArgs takeP), with doPrune's assign given the kept variables
#   (AccGenPrunePerm, AccGenPruneSolve = test/Succeed/Issue3519; twins
#   RejGenPrunePermBody, RejGenPrunePermValue, RejGenPrunePermGType,
#   RejGenPruneSolve).
#   Must-fail (measured, then reverted, env-gated build): passing the meta
#   every context variable instead of the kept ones makes AccGenPruneSolve
#   OVER-REJECT.
# * stdlib Data.Fin.Properties combine-surjective (exit 86, "with-abstraction
#   left a `hole` behind"; 317 stdlib + 494 agda-categories modules behind
#   it): `with … in eq` while the goal still has an open signature meta.
#   abstractTerm's leftover-`hole` check (rules::with, a port-only guard)
#   used rec_check::any_defs_term, which reads an open meta as mentioning
#   every name; it is now a syntactic walk through solved metas
#   (AccWithInOpenMeta; twins RejWithInOpenMetaValue, RejWithInOpenMetaEq,
#   RejWithInOpenMetaScope).
#   Must-fail (measured, then reverted): the old check makes
#   AccWithInOpenMeta OVER-REJECT (86); skipping the `refl w` abstraction
#   (returning `v`) makes AccWithInOpenMeta, AccWithIn and AccWithInRefl
#   OVER-REJECT (42).
# * stdlib Algebra.Properties.Semiring.Exp [AmbiguousName] (`helper zero n`
#   under `open Semiring S`, whose `zero` is a field): a pattern name
#   resolves among conLikeNameKinds only (Scope/Base.hs:508, PatName,
#   ConcreteToAbstract.hs:631); ragda also listed fields
#   (AccPatFieldConClash; twins RejPatFieldConClashValue,
#   RejPatFieldVarValue, RejPatFieldApplied).
#   Must-fail (measured): with FldName back in the kinds,
#   AccPatFieldConClash is OVER-REJECT (42).
# * stdlib Data.Char.Properties, Data.Word64.Properties, Reflection.AST.Meta
#   (exit 86, "primCharToNatInjective ... has no definition"; ~120-module
#   cone): the seven `*Injective` primitives, mkPrimInjective
#   (Primitive.hs:452), in primitive::injective (AccPrimInjective; twins
#   RejPrimInjectiveStuck, RejPrimInjectiveDistinct,
#   RejPrimInjectiveDirection).
#   Must-fail (measured, then reverted, env-gated build): firing on any
#   whnf proof rather than only a constructor makes RejPrimInjectiveStuck
#   a WRONG-ACCEPT.
# * stdlib Data.Fin.Permutation.Components [TooFewPatternsInWithClause]
#   (transpose-transpose; 56-module cone): `with e in eq` above a nested
#   `with`.  Two deviations: the scope checker built an ellipsis-expanded
#   with-clause's core nested instead of flattening it with lhsCoreWith
#   (ConcreteToAbstract.hs:3786), and insertInspects was applied to each
#   clause's own core only, not through mapLHSCores into its nested
#   with-clauses (Rules/Def.hs:498-510) (AccNestedWithIn; twins
#   RejNestedWithInValue, RejNestedWithInSwap, RejNestedWithInOuterEq).
#   Must-fail (measured): with only the mapLHSCores half, AccNestedWithIn is
#   OVER-REJECT ([ConstructorPatternInWrongDatatype]: `eq` lands after the
#   inner with-pattern); with neither, OVER-REJECT (TooFewPatternsInWithClause).
# * The same module, next: stripped patterns two with-functions deep
#   (updateRHS at every level, Rules/Def.hs:745; ragda refused below the
#   first) (AccNestedStripped, AccNestedStrippedExplicit; twins
#   RejNestedStrippedValue, RejNestedStrippedGoal, RejNestedStrippedEq,
#   RejNestedStrippedExplicit, RejNestedStrippedExplicitBool).
#   Must-fail (measured): the depth refusal makes both Acc rows exit 86
#   (OVER-REJECT).
#   NOT PINNED: skipping patSubst on the nested with-clauses' stripped
#   patterns.  Rows AccStrippedSubst, RejStrippedSubstValue,
#   RejStrippedSubstType, RejStrippedSubstRewrite try to observe it: repeated
#   parent variables renamed (`f c d | zero | k = d`), a goal over the outer
#   with-variable at its refined constructor, and the same two levels under
#   a `rewrite`.  An env-gated build that skips the substitution leaves all
#   of them PASS.  A trace shows the substitution does fire there (a stripped
#   `@2` becomes `@1` under a `rewrite`) and the result does not change, so
#   the renamed variable is not bound through that stripped term.  Why was
#   not traced; until it is, this substitution has no witness.
# * stdlib Data.List.Relation.Unary.Any.Properties [UnsolvedConstraints]
#   (map-cong; root of a 143-module cone): addConstraintTCM parks a
#   constraint reduced, `c <- reduce =<< instantiateFull c`
#   (Constraints.hs:85).  ragda parked `P x =< _∈_ {a} {ℓ} {A} x' P`
#   unreduced, so constraintMetas found the metas of P's own type in `_∈_`'s
#   implicit arguments, generalisation left them "constrained", and they
#   were neither generalised nor solved (AccGenReducedConstraint,
#   AccGenReducedMeta; twins RejGenReducedValue, RejGenReducedCong,
#   RejGenReducedUnsolved).
#   Must-fail (measured, env-gated twin RAGDA_TWIN_NO_REDUCE_CONSTRAINT,
#   since removed): parking unreduced makes AccGenReducedConstraint and
#   AccGenReducedMeta OVER-REJECT.
# * stdlib Text.Format.Generic [UnequalTerms] (`0 ⊔ 0ℓ ⊔ 0 = 0`): the whnf
#   memo (not upstream) was keyed on (term, allowed reductions) only, and
#   unfold_inlined's one-step `OnlyReduceDefs {f}` reduction of a copy
#   memoised the imported `0ℓ` as stuck; the entry was read back under
#   `Everything`.  The memo is now bypassed under a narrowed envReduceDefs
#   (AccCacheReduceDefs with helper AccCacheLib; twins
#   RejCacheReduceDefsLevel, RejCacheReduceDefsValue,
#   RejCacheReduceDefsSwap).
#   Must-fail (measured with the pre-fix binary): AccCacheReduceDefs is
#   OVER-REJECT.
# * stdlib Data.List.NonEmpty.Properties [UnequalTerms] (length-++⁺, a
#   `rewrite` under the module's hidden {a} {A}): abstractTerm's `abstr`
#   (Abstract.hs:184) applies `hole` to `getContextArgs`, Γ's ArgInfo; ragda
#   used visible arguments, checkInternal rejected `hole {a} {A} …` as a
#   hiding mismatch, and #2763's catchError_ dropped the whole abstraction
#   (AccWithHoleHiddenParam; twins RejWithHoleHiddenParamValue,
#   RejWithHoleHiddenParamSwap, RejWithHoleHiddenParamNoRw).
#   Must-fail (measured with the pre-fix binary): AccWithHoleHiddenParam is
#   OVER-REJECT.
# * stdlib Text.Pretty.Core [UnsolvedConstraints] (`String.length-replicate
#   l` at `replicate l ' '`): in `FromTerm [a]` (Primitive.hs:403) an element
#   that does not decode makes the list argument `notReduced`, so
#   reducePrimitive's mredToBlocked leaves `primStringFromList (_c ∷ cs)`
#   *not blocked*, and conversion solves `_c := ' '` structurally.  ragda
#   kept the element's blocker and postponed for good
#   (AccStringFromListMeta; twins RejStringFromListMetaValue,
#   RejStringFromListMetaLit, RejStringFromListMetaOther).
#   Must-fail (env-gated twin, reverted): keeping the element's blocker makes
#   AccStringFromListMeta OVER-REJECT.
# * stdlib Data.List.Relation.Unary.All.Properties
#   [SplitError.UnificationStuck] (filter⁻, `with P? x | ¬? (P? x)`; a
#   56-module root): checkWithRHS's `normalise vtys0` normalises each type's
#   sort too, instantiating its metas.  ragda whnf-ed the sort only, so the
#   second expression's `Set (_l Γ)` named all of Γ, splitTelForWith's
#   freeVars put every pattern variable into Δ₁, and `all⁺`'s type was never
#   with-abstracted (AccWithSortFreeVars; twins RejWithSortFreeVarsDrop,
#   RejWithSortFreeVarsSide, RejWithSortFreeVarsSwap).
#   Must-fail (measured with the pre-fix binary): AccWithSortFreeVars is
#   OVER-REJECT.
# * stdlib Data.Nat.Primality [InstanceNoCandidate] (prime?'s
#   `λ (composite d<n d∣n) → … recompute-nonTrivial …`): checkLetBinding'
#   LetPatBind (Rules/Term.hs:2083) adds a let binding for *every* variable
#   of the pattern telescope; ragda skipped the unnamed ones, and so lost the
#   record's `.{{nontrivial}}` instance field as a candidate
#   (AccLetPatInstanceField; twins RejLetPatInstanceFieldOther,
#   RejLetPatInstanceFieldRel).
#   Must-fail (measured, env-gated build, reverted): binding the slot at the
#   default modality makes RejLetPatInstanceFieldRel a WRONG-ACCEPT; the
#   pre-fix binary makes AccLetPatInstanceField OVER-REJECT.
# * agda-categories "module application at a record module" (exit 86,
#   152-module cone; Categories.NaturalTransformation.Hom's
#   `module CE = Category.Equiv C`, where `module Equiv {A B} =
#   IsEquivalence (equiv {A} {B})` sits inside the record): the
#   record-section assertion (ragda's, refuse_short_record_section) took the
#   module a copied record's fields live in for a record module.  When the
#   record value was applied, copyDef keeps no projection proper (isVar0), the
#   fields are plain functions, and the module is no record module
#   (AccRecordModuleAppliedCopy; twins RejRecordModuleAppliedCopyValue,
#   RejRecordModuleAppliedCopySym, RejRecordModuleAppliedCopyArity).
#   Must-fail (measured with the pre-fix binary): AccRecordModuleAppliedCopy
#   is refused (86, OVER-REJECT).
# * stdlib Data.Nat.DivMod (%-congˡ; exit 86 "a generalised meta whose
#   earlier solution disagrees with its pruned form", 292-module cone):
#   pruneMeta's `enterClosure mv` (Generalize.hs:591) makes the replacement
#   meta at the pruned meta's modality; ragda used the ambient one, so the
#   meta for an irrelevant instance argument came out relevant
#   (AccPruneIrrMeta; twins RejPruneIrrMetaValue, RejPruneIrrMetaRelevant,
#   RejPruneIrrMetaNoInst).
#   Must-fail (measured, then reverted, env-gated build): making every
#   replacement meta irrelevant turns RejPruneIrrMetaRelevant into a
#   WRONG-ACCEPT; the old ambient modality makes AccPruneIrrMeta exit 86.
# * stdlib Function.Properties [UnequalTypes] (Π↔Π): checkSolutionSort
#   compares the stuck PiSort of a speculative `{x : _} → _` with the meta's
#   rigid small sort (piSortEquals, MetaVars.hs:901), which solves the domain
#   sort so the occurs check can prune the lambda-bound variable out of it
#   (AccPiSortSolution; twins RejPiSortFromOnly, RejPiSortSwapped).
#   Must-fail (measured, then reverted, env-gated build): comparing only
#   against a sort meta, as before, makes AccPiSortSolution OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lib-wrong-reject-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

#!/usr/bin/env bash
# The Kan operations below φ = i1 (`primTransHComp`, `primComp`), against
# real `agda` 2.9.0.
#
#   scripts/kan-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT.  OVER-REJECT is reported but does not fail the suite.
#
# Every row is an ≡-by-refl *value* test: a Kan operation that lands on the
# wrong face still produces a well-typed term of the right type, so only a
# value test sees it.
#
# * What computes, pinned to its exact reduct: transp over a type with no
#   parameters (AccTranspNat), a field-less record (AccTranspUnitRecord), the
#   universe (AccTranspSort) and the constTransp builtins (AccTranspString);
#   transp and hcomp at a Pi type once applied (AccTranspFun, AccHCompFun);
#   comp through mkComp (AccCompDef); transp and hcomp at a path type once
#   applied (AccTranspPathP, AccHCompPath).
# * What does not: a transport at a variable or i0 φ over a postulated type
#   is stuck, not the identity (RejTranspConstVar, RejTranspConstI0), and the
#   Pi/path/comp reducts are not their bases (RejTranspFunNoDomain,
#   RejHCompFunBase, RejCompBase, RejTranspPathP, RejHCompPathBase, and
#   RejHCompNatVar for a data hcomp with a neutral base).
# * Records (defineCompKitR, computed at the projection): Σ from
#   Agda.Builtin.Sigma -- fst, a dependent snd whose line is the filler of
#   fst, hcomp's fst through comp, and eta with no projection in sight
#   (cubSkipOk) -- a no-eta copattern record, and a record with no
#   parameters.  An irrelevant field empties the kit (RejTranspIrrelevantField).
# * Case-tree fall-through (census B1): a system clause on a later
#   variable fires when an earlier one is neutral (AccSystemFallThrough,
#   AccHCompTwoFaces -- hfill's two-face hcomp), and a catch-all beside a
#   constructor branch is not taken by a neutral (RejCatchallNeutral).
#   OR-ing fallThrough instead of AND-ing it turns RejCatchallNeutral into
#   a WRONG-ACCEPT (measured); folding the cases from the left, as before
#   the fix, turns the two Acc rows into OVER-REJECTs.
# * Glue (doGlueKanOp, with Agda.Builtin.Cubical.Glue and a `ua` written as
#   Cubical.Foundations.Univalence writes it): transport along `ua e` is not
#   the identity (RejGlueTranspIdentity), not a constant transport
#   (RejGlueTranspConst), and not `e` without its transport
#   (RejGlueUaBetaNoTransp); and it *is* uaβ, by refl up to a transport along
#   refl (AccGlueUaBetaRefl) and verbatim as the library proves it, by
#   transportRefl (AccGlueUaBeta).  The fixture's idEquiv must be the
#   library's (copattern idIsEquiv): with idEquiv := pathToEquiv refl, agda
#   itself stops short of uaβ.  Treating Glue as a constant type (transp at a
#   Glue family returns its base) turns RejGlueTranspIdentity into a
#   WRONG-ACCEPT (measured).
# * Data types with parameters (defineTranspFun's trD, run at its
#   constructor clauses): List nil/cons over a line and over a constant,
#   a dependent field whose line is the previous field's filler
#   (AccTranspDataDependent / RejTranspDataDependentLine), and a neutral
#   base staying stuck (RejTranspListStuck).  Treating parameterised data as
#   a constant type turns RejTranspListConstId and RejTranspListStuck into
#   WRONG-ACCEPTs and the three cons rows into OVER-REJECTs; the same
#   mutation at Glue turns AccGlueUaBeta/AccGlueUaBetaRefl into
#   OVER-REJECTs (measured, together).
# * hcomp at a data type whose base is a constructor (defineCompData's
#   generated hcomp-D and the projections c-k): suc and _∷_ are rebuilt
#   from the field-wise compositions (AccHCompNatSuc, AccHCompListCons), []
#   is [] (AccHCompListNil), a literal base with every face that literal is
#   the literal (AccHCompNatLit), and none of them is its base
#   (RejHCompNatSucBase, RejHCompListConsBase).  Returning the base for a
#   constructor base turns both Rej rows into WRONG-ACCEPTs and both cons
#   rows into OVER-REJECTs (measured).
# * Higher inductive types with parameters (defineTranspFun's trD for a HIT,
#   Susp and ∥_∥): a point constructor's fields are transported
#   (AccTranspHitPoint, AccTranspSuspNorth; not the identity on a loop,
#   RejTranspHitPointId); a path constructor gets defineConClause's
#   boundary-correction hcomp, whose sides are the transported endpoints
#   (AccTranspMerid, AccTranspSquash) and which is not the bare constructor
#   (RejTranspMeridNoCorrection, RejTranspSquashNoCorrection,
#   RejTranspMeridId); and the hcomp clause transports the sides and the base
#   (AccTranspHitHComp; not the base alone, RejTranspHitHCompBase; not the
#   identity, RejTranspHitHCompId).  Returning cas1 without the boundary
#   correction turns both NoCorrection rows into WRONG-ACCEPTs and
#   AccTranspMerid/AccTranspSquash into OVER-REJECTs; an hcomp clause that
#   returns only the transported base turns RejTranspHitHCompBase into a
#   WRONG-ACCEPT and AccTranspHitHComp into an OVER-REJECT (both measured, together).
# * Indexed families (defineTranspIx's transpX-D and trD's clauses, Vec over
#   Nat): transport of a constructor is transpX-D of the constructor of the
#   transported fields, stuck at φ = i0 -- not the constructor, even over a
#   constant family (RejTranspIxNilId, RejTranspIxNilConst,
#   RejTranspIxConsBare), but the same reduct however φ = i0 is spelled
#   (AccTranspIxNilFace, AccTranspIxConsFace), and the filler along an index
#   line (AccTranspIxFill); the hcomp clause (AccTranspIxHComp,
#   RejTranspIxHCompBase); and c_trX, a transport of a transpX-D base, which
#   is neither the one transport (RejTranspIxTwiceOnce) nor the inner one
#   left alone (RejTranspIxTwiceInner) (AccTranspIxTwiceFace,
#   AccTranspIxTwiceLine).  Measured mutations: the constructor clause
#   returning cas1 and the hcomp clause returning the transported base turn
#   RejTranspIxNilId, RejTranspIxNilConst, RejTranspIxConsBare,
#   RejTranspIxHCompBase, RejTranspIxTwiceOnce and RejTranspIxTwiceInner into
#   WRONG-ACCEPTs and AccTranspIxHComp into an OVER-REJECT (together); c_trX
#   returning its base unchanged turns RejTranspIxTwiceInner into a
#   WRONG-ACCEPT.  A mutation that computes *more* (a bare constructor) can
#   only make more terms equal, so the constructor clause has no Acc row that
#   such a mutation over-rejects.
# * Coverage when splitting an indexed family under --cubical-compatible
#   (computeHCompSplit's hcomp branch; createMissingIndexedClauses is not
#   built, its absence leaves a call on a transpX-D value stuck): Vec and _≡_ split (AccCovIxHead,
#   AccCovIxRefl, AccCovIxCubical), a missing constructor case is still
#   reported (RejCovIxMissing, RejCovIxCubicalMissing), and the hcomp clause
#   upstream would have to build at a Prop target is an error
#   (RejCovIxHCompClauseProp; agda's CannotGenerateHCompClause, ragda's
#   CannotCreateMissingClause, both exit 42).  Measured: an empty covering for
#   an indexed split turns the three Rej rows into WRONG-ACCEPTs; refusing the
#   split turns the three Acc rows into OVER-REJECTs.
# * The generated hcomp clause (createMissingHCompClause, a DefP pattern
#   `hcomp {l} {D …} φ u u0`): a function on an indexed family or a HIT
#   computes on an hcomp value as the comp of its calls on the sides
#   (AccHCompClauseVec, AccHCompClauseSusp), a later argument transported
#   along the hfill (AccHCompClauseLaterArg), and not as the call on the base
#   (RejHCompClauseVecBase).  With a split, the generated clause takes
#   priority over a user catch-all (AccHCompClauseOverridesCatchall,
#   RejHCompClauseOverridesCatchall); with no split there is no hcomp clause
#   and the catch-all is taken (AccHCompCatchallOnly).  Measured, one mutation
#   per build: compiling without upstream's DefP rotation in expandCatchalls
#   turns RejHCompClauseOverridesCatchall into a WRONG-ACCEPT and
#   AccHCompClauseOverridesCatchall into an OVER-REJECT; a matcher that
#   ignores Def heads turns the four computing Acc rows into OVER-REJECTs; a
#   clause whose body is the call on the base turns RejHCompClauseVecBase into
#   a WRONG-ACCEPT and AccHCompClauseVec into an OVER-REJECT.
# * Eta for Glue (cmpDef, Conversion.hs:495): two elements of a Glue type
#   are equal when their ungluings are, so x = glue [φ ↦ x] (unglue x)
#   (AccGlueEta), and two variables are still distinct (RejGlueEtaOther; the
#   ungluings are compared atomically, compareEtaPrims, or the rule would
#   recurse into itself -- it ran out of memory before that was ported).
#   Measured: without the Glue case AccGlueEta exits 42 (OVER-REJECT); a
#   rule comparing one side's ungluing with itself turns RejGlueEtaOther into
#   a WRONG-ACCEPT.  cmpDef's hcompU case (the same rule through unglueU) is
#   NOT ported: it made GroupoidLaws' assocP run past 300 s.
#   AccAssocPTerminates is that module up to assocP, standalone; ragda runs
#   are capped at 60 s here, and with the hcompU case it times out (measured).
# * A copattern lambda's self is the lambda applied to its context
#   (freeVarsToApply after inFreshModuleIfFreeParams): `λ where .fst → … ;
#   .snd → …` at a dependent record checks its .snd clause against a type
#   that reduces through the .fst clause (AccExtLamCopatternSelf, from
#   Cubical.Foundations.HLevels' isContrDep∘), and a .fst clause that does not
#   fit is rejected (RejExtLamCopatternSelf).  Measured: self without the
#   context leaves AccExtLamCopatternSelf at 42 (OVER-REJECT); self with two
#   context variables swapped turns RejExtLamCopatternSelf into a
#   WRONG-ACCEPT.
# * isProblemSolved ignores non-blocking constraints (Monad/Constraints.hs:47,
#   isBlockingConstraint :251): an annotated binder whose level meta is left
#   as a LevelCmp is not kept blocked (AccProblemSolvedNonBlocking; counting
#   the LevelCmp leaves it unsolved, exit 86, measured), and a wrong level is
#   still rejected (RejProblemSolvedNonBlocking).  The predicate only decides
#   when a blocked term is released, never drops a constraint, so even "every
#   problem is solved" (measured) keeps the Rej row rejected: there is no
#   wrong-accept direction to measure.
# * Glue's boundary (Cubical.Core.Glue's glue-S): glue's implicit
#   equivalence is a meta over a finite (IsOne) domain, which etaExpandMeta
#   must not expand ("Eta expanding metas with a domFinite will just make
#   sure they go unsolved"), so the expected type solves it and check_glue's
#   boundary equation then holds (AccGlueSBoundary); a glue whose last
#   argument ignores the boundary is rejected (RejGlueBad).  Measured:
#   expanding such metas turns AccGlueSBoundary into an OVER-REJECT (86);
#   dropping check_glue's equation turns RejGlueBad into a WRONG-ACCEPT.
# * **Must-fail.**  Reducing transp at any φ as if φ were i1 turns
#   RejTranspConstVar, RejTranspConstI0, RejTranspFunNoDomain,
#   RejTranspFamPiWrongLine, RejTranspPathP and RejCompBase into
#   WRONG-ACCEPTs.  Treating every record field as a ClosedType (no
#   transport) and returning the base as hcomp-R's field body turn
#   RejTranspSigmaFstId, RejTranspSigmaNoProj and RejHCompSigmaFstBase into
#   WRONG-ACCEPTs.  Both measured on a mutant build and reverted.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/kan-oracle/cases"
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
  else verdict=OVER-REJECT
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

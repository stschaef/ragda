#!/usr/bin/env bash
# getDefinition of a function: `quoteDefn`'s `Function` arm, `quoteClause`,
# `quotePat`, `quoteTelescope` (TypeChecking/Quote.hs:199-241, 321-330), and
# quoteTerm's absurd-lambda pat-lam arm.
#
# Every row compares the *whole* reflected definition, printed by
# lib/ShowDef.agda, with the string agda 2.9.0 itself prints, by `refl`.
# So an Acc row passes only if ragda's clauses agree with upstream's stored
# `funClauses` exactly: telescope names, de Bruijn indices, pattern origins,
# eta-contraction. A Rej row is agda's string with one deviation this port
# had (or would have, without a refusal), and must not be provable.
#
# Acc* must exit 0 under ragda and agda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Must-fail:
#  * drop `mark_absurd_origins` -> RejAbsurdAsVar / RejAbsurdSecondAsVar /
#    RejNestedAbsurdAsVar WRONG-ACCEPT (the quoter's absurd-clause refusal off
#    too), or Acc rows with absurd clauses OVER-REJECT (refusal on);
#  * skip the eta-contraction in `quote_clause` -> RejLamNotContracted
#    WRONG-ACCEPT, AccLam OVER-REJECT;
#  * drop the issue-1848 `x` naming -> RejWildNameUnderscore WRONG-ACCEPT.
#  * reverse a pat-lam's quoted clause list (`quote_pat_lam`) ->
#    RejPatLamSwapped WRONG-ACCEPT, every two-clause AccPatLam* OVER-REJECT;
#  * build `apply_ext_lam_clause`'s substitution from the context arguments
#    without reversing them -> RejPatLamExtraArgVar WRONG-ACCEPT,
#    AccPatLamExtraArg / AccPatLamDep OVER-REJECT (both measured).
#  * proper projections (`projection_clause`, Rules/Record.hs:540): no
#    #5128 parameter restoration -> RejProjDefNoPars WRONG-ACCEPT, AccProjDef*
#    OVER-REJECT; body `var i` instead of `var (size ftel2)` ->
#    RejProjDefBody WRONG-ACCEPT (both measured).  AccProjDefNoCon also pins
#    the fresh record constructor's name `R.constructor`
#    (ConcreteToAbstract.hs:2527).
#
# `instance Apply Clause` in full (Substitute.hs:403-510; a refined
# lambda-lifted variable is a constructor pattern, taken apart with the data
# projections of Rules/Data.hs:303-318) and `defApp`/`canProject`
# (Substitute.hs:106-121, 216-223): the AccPatLam{Refined,ModRefined,
# OuterRefl,ForcedExplicit,EtaRecord,ParamData,ConParam,UnquoteTerminates}
# and AccModParam{Refined,ProjLike,Proj,Recons} rows.  Must-fail, measured
# 2026-11-22 on one build with all three:
#  * `substitute::def_app` never contracts -> RejPatLamConParamUncontracted
#    WRONG-ACCEPT, AccPatLamConParam and AccPatLamUnquoteTerminates
#    OVER-REJECT (Succeed/Issue5922: TerminationIssue);
#  * getDefinition of a projection(-like) function inside its parameterised
#    module does not lower projIndex by the applied parameters ->
#    RejModParamProjLikeRestored WRONG-ACCEPT, AccModParamProjLike and
#    AccModParamProj OVER-REJECT;
#  * `apply_clause` does not raise the substituted parameter over the
#    variables below it -> AccPatLamDep, AccPatLamOuterRefl and
#    AccModParamRecons OVER-REJECT (Succeed/QuotePatternLambda: UnequalTypes).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/quote-clause-oracle/cases"
lib="$here/quote-clause-oracle/lib"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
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
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai "$lib"/*.agdai
exit $bad

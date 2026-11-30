#!/usr/bin/env bash
# The full option matrix's rows, one '<case>|<cli>|<main>|<helper>' spec per
# line (see run-one.sh).  Not meant to be run by hand.
#
#   gen-rows.sh <cases-dir> [full|fast]
#
# full (the default):
#   * every case with no option;
#   * every pragma option singly, on the command line and in an OPTIONS
#     pragma of the case, over every case;
#   * every pragma option singly in an OPTIONS pragma of an imported helper
#     module, over Plain and the cases that carry an OPTIONS pragma of their
#     own (the helper's options reach the case only through the infective
#     and coinfective import checks, which read the importer's options);
#   * every unordered pair of the infective/coinfective options
#     (infectiveCoinfectiveOptions, Agda/Interaction/Options/Base.hs:940,
#     with the default-on ones in their --no- form) on the command line, over
#     every case;
#   * every ordered pair of them as (case pragma, helper pragma) over Plain,
#     and each of them in the helper with the other on the command line.
set -uo pipefail
cases="$1"
# The pragma options of `agda --help` (2.9.0), with each valued option at a
# small value and each --cubical variant.
opts=(
  --allow-unsolved-metas --no-allow-unsolved-metas --allow-incomplete-matches
  --no-allow-incomplete-matches --positivity-check --no-positivity-check
  --termination-check --no-termination-check --termination-depth=1 --safe
  --allow-exec --no-allow-exec --without-K --with-K --cubical --cubical=full
  --cubical=erased --cubical=no-glue --cubical=compatible --cubical-compatible
  --erased-cubical --type-in-type --no-type-in-type --omega-in-omega
  --no-omega-in-omega --cumulativity --no-cumulativity --irrelevance
  --no-irrelevance --prop --no-prop --level-universe --no-level-universe
  --two-level --no-two-level --universe-polymorphism
  --no-universe-polymorphism --large-indices --no-large-indices
  --import-sorts --no-import-sorts --load-primitives --no-load-primitives
  --erasure --no-erasure --erased-matches --no-erased-matches
  --erase-record-parameters --no-erase-record-parameters --cohesion
  --no-cohesion --flat-split --no-flat-split --guarded --no-guarded
  --polarity --no-polarity --occurrence-analysis --no-occurrence-analysis
  --irrelevant-projections --no-irrelevant-projections
  --experimental-irrelevance --no-experimental-irrelevance --sized-types
  --no-sized-types --guardedness --no-guardedness
  --forced-argument-recursion --no-forced-argument-recursion
  --pattern-matching --no-pattern-matching --copatterns --no-copatterns
  --exact-split --no-exact-split --hidden-argument-puns
  --no-hidden-argument-puns --injective-type-constructors
  --no-injective-type-constructors --inversion-max-depth=1
  --instance-search-depth=1 --backtracking-instance-search
  --no-backtracking-instance-search --qualified-instances
  --no-qualified-instances --experimental-lazy-instances
  --no-experimental-lazy-instances --rewriting --no-rewriting
  --local-confluence-check --confluence-check --no-confluence-check
  --local-rewriting --no-local-rewriting --eta-equality --no-eta-equality
  --lossy-unification --no-lossy-unification
  --require-unique-meta-solutions --no-require-unique-meta-solutions
  --no-syntactic-equality --syntactic-equality=0 --auto-inline
  --no-auto-inline --fast-reduce --no-fast-reduce --call-by-name
  --no-call-by-name --caching --no-caching --double-check --no-double-check
  --forcing --no-forcing --projection-like --no-projection-like
  --infer-absurd-clauses --no-infer-absurd-clauses --save-metas
  --no-save-metas --show-implicit --no-show-implicit --show-irrelevant
  --no-show-irrelevant --show-identity-substitutions
  --no-show-identity-substitutions --print-pattern-synonyms
  --no-print-pattern-synonyms --postfix-projections --no-postfix-projections
  --keep-pattern-variables --no-keep-pattern-variables
  --keep-covering-clauses --no-keep-covering-clauses
  --unicode --no-unicode
  -Werror -Wall -Wnone -WnoTerminationIssue -WnoCoverageIssue
  -WnoNotStrictlyPositive -WnoUnsolvedMetaVariables -WnoInfectiveImport
  -WnoCoInfectiveImport -WnoRewritingNotEnabled -WnoUnreachableClauses
)
ic=(
  --safe --without-K --with-K --cubical-compatible --no-universe-polymorphism
  --cumulativity --level-universe --cubical --cubical=no-glue --cubical=erased
  --erased-cubical --guarded --no-irrelevance --prop --two-level --rewriting
  --local-rewriting --sized-types --guardedness --flat-split --polarity
  --cohesion --erasure --no-erased-matches
)
all=(); for f in "$cases"/*.agda; do all+=("$(basename "$f" .agda)"); done
# The cases that use no feature an infective or coinfective option gates;
# the pairs skip them (the single options still cover them).
plain=" HiddenPun Instance Copatterns Eta PatternMatch Unreachable ExactSplit ExactSplitCatchall Incomplete Positivity NoPositivityPragma NonTerminating NonTerminatingPragma TerminatingPragma Unsolved "
paired=(); for c in "${all[@]}"; do [[ "$plain" == *" $c "* ]] || paired+=("$c"); done
if [[ "${2:-full}" == fast ]]; then
  # The gate's subset (scripts/option-matrix-oracle.sh): every case with no
  # option, every option singly in all three places over Plain, every
  # infective/coinfective option on the command line over every case, and
  # the rows that were wrong accepts when the full matrix was first run.
  for c in "${all[@]}"; do echo "$c|||"; done
  for o in "${opts[@]}"; do echo "Plain|$o||"; echo "Plain||$o|"; echo "Plain|||$o"; done
  for o in "${ic[@]}"; do
    for c in "${all[@]}"; do [[ $c == Plain ]] || echo "$c|$o||"; done
  done
  echo "Plain|--safe --with-K||"
  echo "Plain|--with-K --safe||"
  echo "MacroBinder|--erased-matches||"
  echo "MacroBinder||--erased-matches|"
  echo "Copatterns|--no-flat-split||"
  exit 0
fi
own=(Plain); for c in "${all[@]}"; do
  grep -q '^{-# OPTIONS' "$cases/$c.agda" && own+=("$c")
done
for c in "${all[@]}"; do echo "$c|||"; done
for o in "${opts[@]}"; do
  for c in "${all[@]}"; do echo "$c|$o||"; echo "$c||$o|"; done
  for c in "${own[@]}"; do echo "$c|||$o"; done
done
n=${#ic[@]}
for ((i = 0; i < n; i++)); do
  for ((j = i + 1; j < n; j++)); do
    for c in "${paired[@]}"; do echo "$c|${ic[i]} ${ic[j]}||"; done
  done
  for ((j = 0; j < n; j++)); do
    [[ $i == "$j" ]] && continue
    echo "Plain||${ic[i]}|${ic[j]}"
    echo "Plain|${ic[i]}||${ic[j]}"
  done
done

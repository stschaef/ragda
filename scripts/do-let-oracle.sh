#!/usr/bin/env bash
# `do` notation, `let` bindings and extended lambdas, checked against real
# `agda` 2.9.0.
#
#   scripts/do-let-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 42, and the
# question here is what is *accepted*, not how it is worded.
#
# `agda` disagreeing with the case's own name is reported FIRST, as
# `AGDA-MISMATCH`, and is not overwritten by what `ragda` did -- otherwise a
# fixture *this suite* wrote wrong shows up as the port being behind.  Three
# fixtures here were caught that way while the suite was being written:
# `AccDoWhichBind` and `AccDoWhichThen` in their first shape (see below) and
# `AccDoPatternBind` with the wrong bind type.
#
# # What this suite is guarding
#
# ## `do` notation resolves its operators IN THE SCOPE OF THE BLOCK
#
# `Agda.Syntax.DoNotation` desugars a `do` block into ordinary *concrete*
# syntax and lets the ordinary expression path resolve `_>>=_` and `_>>_`.
# So the operators are whatever is in scope where the block sits.  Binding the
# wrong one -- a builtin, or an outer definition that a local binding shadows
# -- changes what the program *means* while still typechecking, which is why
# no fixture here can be a plain type error.
#
#   * `AccDoWhichBind` / `RejDoWhichBind` -- **the headline pair.**  A
#     top-level `_>>=_` that adds 100 and a `let`-bound local one that adds 1.
#     The two files are identical but for the asserted value: 8 (local bind,
#     correct) and 107 (outer bind).  Both readings are well-typed.  A port
#     that resolves `_>>=_` anywhere but the block's scope rejects the first
#     and *accepts the second*.
#   * `AccDoWhichThen` / `RejDoWhichThen` -- the same pair for `_>>_`, which
#     upstream resolves separately.
#
#     The shadowing has to be a `let`.  Measured against `agda` 2.9.0 first:
#     redefining an in-scope `_>>=_` in a `where` block or in a nested module
#     is `[ClashingDefinition]`, and `open`ing a sibling module that defines
#     one makes the name AMBIGUOUS rather than shadowed.  Only a `let` binding
#     shadows -- and it is the strongest form of the test anyway, because the
#     winning bind is then a *local variable*, which is exactly what a port
#     that consulted a builtin table would fail to see.
#
#   * `RejDoNoThen` -- `_>>_` missing while a non-final `DoThen` needs it.
#     Upstream deliberately does not fall back on `_>>=_` here (Ulf's comment
#     in `DoNotation.hs` says so in as many words), so a port that desugared
#     `m ; k` to `m >>= λ _ → k` accepts this file.
#   * `RejDoNoBind`, `RejDoLastStmt` -- the two `DoNotationError`s.
#   * `AccDoSingleNameIsNotAPattern` -- `only ← only` where `only` is a
#     *constructor*.  Whether a single-name bind becomes a plain lambda or a
#     pattern lambda is a scope question, decided by looking the name up; a
#     port that skipped the lookup builds a plain lambda binding a variable
#     named `only` and shadows the constructor.
#   * `AccDoPatternBind` -- a constructor pattern with a `where` clause, i.e.
#     the `matchingBind` half.  Also the row that says the generated clause
#     left-hand sides were parenthesised: without that, `just y` inside the
#     pattern lambda reads as two arguments rather than one applied
#     constructor.
#   * `RejDoRefutableNoWhere` -- the same bind with the `where` block REMOVED.
#     Agda has no `MonadFail` path and `DoNotation.hs` has nothing resembling
#     one: `matchingBind` builds a pattern lambda out of the bind's pattern
#     plus the `where` clauses, and with none supplied the lambda does not
#     cover `nothing`.  `agda` 2.9.0 answers `[CoverageIssue]` naming
#     `.extendedlambda0` (measured), so the obligation is discharged by the
#     ordinary coverage check on the generated definition and by nothing else.
#     A port that desugared this to anything total -- a default, a catch-all
#     clause, a `MonadFail` -- accepts it.
#   * `RejDoShadowWrongType` -- the shadow with the WRONG TYPE.  A usable
#     `_>>=_` at the top level, and a `let` that shadows it with a plain `Tag`
#     -- not a function at all.  `RejDoWhichBind` catches a port that picks
#     the wrong one of two *usable* binds; this row catches one that ignores
#     an *unusable* shadow, which is what falling back on a builtin table
#     looks like from the outside.
#   * `AccDoQualified` / `RejDoQualified` -- the pair for a QUALIFIED block,
#     `M.do`.  `desugarDoNotation` scopes both operators to `M`, and
#     `qualifiedExpression` then wraps the result in `A.Qualified`.  A
#     `let`-bound unqualified `_>>=_` shadows at the use site and yields the
#     other value, so a port that drops the qualifier accepts the `Rej` half.
#     (Measured: this port refused the qualified case outright, on a comment
#     saying it had no `A.Qualified` constructor.  It has had one all along --
#     `rules::term::scoped_expr` already strips it -- so the refusal was a
#     built-and-not-wired, not a gap.)
#   * `RejDoQualifiedNoBind` -- `M.do` with no `M._>>=_`, but a perfectly good
#     unqualified `_>>=_` in scope.  `ensureInScope` must look up the
#     *qualified* name; a port that checked or fell back to the unqualified
#     one accepts this and then desugars with the wrong operator.
#   * `AccDoLet`, `AccDoBasic` -- the baselines.  Read every `Rej*` row above
#     with `AccDoBasic` or not at all: a port that refuses every `do` block
#     passes all of them.
#
# ## A pattern `let` is a single-clause match, and must be checked for it
#
#   * `RejLetPatRefutable` -- **the must-fail.**  `let just x = m` on `Maybe`.
#     The clause does not cover `nothing`, so the binding has no meaning.  A
#     port that treated every `let` pattern as irrefutable accepts it.
#   * `RejLetPatLiteral`, `RejLetPatAbsurd` -- ruled out by `allowedPat`
#     before any coverage question arises.
#   * `RejLetWhere` -- `NotAValidLetBinding.WhereClausesNotAllowed`.
#   * `AccLetPatRecord` -- the accepting half: a record pattern, which *is*
#     irrefutable.
#   * `AccLetFunArgs` -- `let f x = e`, which is NOT a pattern bind.  The two
#     are told apart by whether the left-hand side parses as a pattern, and
#     `f x` with `f` not a constructor does not.
#   * `AccLetFunTwoArgs` / `RejLetFunTwoArgsSwapped` -- a discriminating pair
#     for the ORDER the argument lambdas are nested in.  `g x y = x - y`
#     applied to `10 3` is 7 in order and 0 reversed (`Nat` truncates), and
#     both readings are well-typed.
#
# ## An extended lambda becomes a definition, with a definition's obligations
#
#   * `RejExtLamPartial` -- **the coverage must-fail.**  `λ { true → 1 }` on
#     `Bool`.  A port that generates the definition but routes it around the
#     coverage post-pass accepts it, and a partial function is then usable as
#     a total one.
#   * `RejExtLamNonTerminating` -- **the termination must-fail.**  The
#     generated definition recurses on itself with no descent, and inhabits
#     `Empty` if it is not checked.
#   * `AccExtLam`, `AccExtLamShadowedName` -- the accepting halves.  The
#     second one's asserted value says the generated definition's telescope
#     holds the enclosing clause's variable at the right index; both readings
#     are the same type, so only the value tells them apart.
#   * `AccExtLamWhichClause` / `RejExtLamWhichClause` -- the discriminating
#     pair for WHICH clause was selected.  `pick = λ { true → false ; false →
#     true }`, and both clause bodies are `Bool`, so a wrong selection is
#     still well-typed *inside the lambda* and no type error there catches it.
#     `T true = Unit`, `T false = Empty` is what sees it: the `Acc` file
#     asserts `T (pick false)` and the `Rej` file `T (pick true)`, so the pair
#     pins clause 1 |-> false and clause 2 |-> true.  A port that always
#     selected the second clause -- or reduced `pick` to its last clause's
#     body, or generated one clause instead of two -- ACCEPTS the `Rej` half.
#     `Bool`/`Unit`/`Empty` are declared in the files rather than imported:
#     `Agda.Builtin.Unit`'s OPTIONS pragma asks for
#     `--no-universe-polymorphism`, which this build records as unhonoured,
#     and importing it rejects the file for a reason that has nothing to do
#     with extended lambdas.
#
# # The rows that are expected NOT to say PASS today
#
# Most pattern-`let` rows are `OVER-REJECT` in this build, and the suite does
# not fail on an over-rejection -- it is the sound direction.
#
#   * `AccLetPatRecord` and `AccLetFunArgs` -- `rules/term.rs`'s
#     `a::LetBinding::LetPatBind` arm is `NotImplemented`.  The scope checker
#     produces the binding; the type checker refuses it.
#
# # What lifted, and what the ExtLam rows now say
#
# Every `ExtLam` row says PASS as of `rules/def.rs`'s `check_extended_lambda`.
# The `Acc` rows exit 0; the two must-fails exit 42 with the tags `agda` 2.9.0
# itself gives -- `[CoverageIssue]` for `RejExtLamPartial` and
# `[TerminationIssue]` for `RejExtLamNonTerminating` -- which is the evidence
# that both post-passes genuinely RAN on the generated definition rather than
# being skipped.  An exit 86 on either would have been a refusal, not a check.
#
# The route is upstream's `checkFunDef'` (this port's
# `rules::def::check_fun_def_s`), NOT `rules/decl.rs`'s `check_decls` as an
# earlier revision of this comment guessed.  `check_decls` reaches a `FunDef`
# through `check_fun_def`, which reconstructs the type from the enclosing
# MODULE's parameters via `instantiateDef`/`freeVarsToApply`; an extended
# lambda's context is those parameters PLUS the enclosing clause's pattern
# variables, so that route refuses every extended lambda under a binder --
# which is most of them, `AccExtLamShadowedName` included.  What the comment
# was reaching for holds either way: the coverage check runs from
# `compileClauses` inside `check_fun_def_s`, and the termination check from
# `mutualChecks` over the enclosing mutual block, which the generated
# definition joins through `add_definition`'s `setMutualBlock`.
#     are `Nat`, so only the value tells them apart.
#   * `AccExtLamUnderParams` / `RejExtLamUnderParams` -- the pair for the
#     deviation `checkExtendedLambda` rests on.  Inside a section, the
#     generated definition's type is abstracted over the section's parameters
#     PLUS the enclosing clause's pattern variables -- more than a
#     user-written definition is allowed (`Rules/Def.hs`'s `checkFunDef`
#     refuses that outright) -- and the one use site supplies all of them as
#     `getContextArgs`.  An off-by-|section| error there reads the WRONG
#     VARIABLE rather than failing, so only the value tells the two apart.
#
#     The lambda goes through a helper `ap : (Tag → Tag) → Tag → Tag` rather
#     than being applied directly.  Applied directly its type is a
#     metavariable and `agda` 2.9.0 itself gives up with
#     `[UnsolvedConstraints]` (measured) -- that is upstream's `ifBlocked t`
#     postponement case, which this port refuses outright, and it is not the
#     question these rows ask.
#   * `AccExtLamNested` / `RejExtLamNested` -- the same question at TWO levels
#     of nesting, which is where an off-by-one in the telescope shows up that
#     one level cannot: the inner lambda's definition is created in a context
#     that already holds the outer lambda's pattern variable, and it must land
#     in the same mutual block.
#
# # The rows that are expected NOT to say PASS today
#
# The remaining pattern-`let` rows are `OVER-REJECT` in this build, and the
# suite does not fail on an over-rejection -- it is the sound direction.  They
# are here so that the day the refusal lifts, the must-fails are already in
# place to catch a wrong accept rather than being written afterwards by
# whoever lifted it.  Concretely:
#
#   * `AccLetPatRecord` -- `rules/term.rs`'s `a::LetBinding::LetPatBind` arm
#     is `NotImplemented`; it needs `checkLeftHandSide` with `LetLHS` (this
#     port's `rules::lhs::check_left_hand_side` requires a `QNameId`, which a
#     `let` pattern has not got) plus `recordPatternToProjections`, which is
#     unported.  `RejLetPatRefutable` is therefore still a rejection for the
#     wrong reason (86, not 42) and stays a must-fail for whoever lands it.
#   * `AccLetFunArgs` -- `let f x = swap x` with no signature.  Not a refusal
#     at all: the binding's type meta is left unsolved and the post-pass audit
#     reports `checkSolvedMetas`.  A `let`-bound function whose type must be
#     inferred from its use is an inference gap, not a missing feature.
#
# The `Acc*ExtLam*` rows used to be in this list.  They are not any more:
# `rules/term.rs`'s `A.Expr::ExtendedLam` arm now runs
# `check_extended_lambda`, which routes the generated definition through
# `rules/def.rs`'s `check_fun_def_s` (coverage) and files it under the ambient
# mutual block (termination).  `RejExtLamPartial` and
# `RejExtLamNonTerminating` went from 86 to 42 -- `[CoverageIssue]` and
# `[TerminationIssue]`, `agda`'s own error names -- which is what says the
# obligations are discharged rather than merely dodged.  Both were verified as
# must-fails by stubbing: skip the coverage check and `RejExtLamPartial`
# becomes `WRONG-ACCEPT`.
#
# The `Acc*DoQualified*` rows were verified the same way: hand
# `desugar_do_notation` a `None` qualifier and `RejDoQualified` and
# `RejDoQualifiedNoBind` both become `WRONG-ACCEPT`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/do-let-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work/"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's
  # own bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`,
  # which is a rejection for the wrong reason.  `ragda` does need it.
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  if [[ "$ok_a" != "$want" ]]; then
    verdict="AGDA-MISMATCH"
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  else
    verdict=PASS
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-32s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

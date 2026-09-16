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
#     second one's value (9, not 0) says the generated definition's telescope
#     holds the enclosing clause's variable at the right index; both readings
#     are `Nat`, so only the value tells them apart.
#
# # The rows that are expected NOT to say PASS today
#
# Every extended-lambda row and most pattern-`let` rows are `OVER-REJECT` in
# this build, and the suite does not fail on an over-rejection -- it is the
# sound direction.  They are here so that the day the refusal lifts, the
# must-fails are already in place to catch a wrong accept rather than being
# written afterwards by whoever lifted it.  Concretely:
#
#   * `Acc*ExtLam*` -- `rules/term.rs`'s `A.Expr::ExtendedLam` arm is
#     `NotImplemented`.  The SCOPE CHECKER already desugars an extended lambda
#     into a generated private definition with the lambda's clauses (see
#     `concrete_to_abstract::scope_check_extended_lam`); what is missing is
#     the type checker checking that definition.  When it lands, it must route
#     through `rules/decl.rs`'s `check_decls`, which raises rather than
#     skipping -- `RejExtLamPartial` and `RejExtLamNonTerminating` are what
#     say whether it did.
#   * `AccLetPatRecord` and friends -- `rules/term.rs`'s
#     `a::LetBinding::LetPatBind` arm is `NotImplemented`.  The scope checker
#     produces the binding; the type checker refuses it.
#
# Neither file is owned by the agent that wrote this suite, which is why the
# gap is pinned here rather than closed.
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

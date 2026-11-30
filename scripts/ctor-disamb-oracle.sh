#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Ambiguous **constructor applications**, checked against real `agda` 2.9.0.
#
#   scripts/ctor-disamb-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port rejects
# a lot with 86 (`unimplemented`) where `agda` gives 42, and the question here
# is what is *accepted*, not how it is worded.
#
# # Why this suite exists
#
# Disambiguation picks **which constructor a name means**.  That is not like the
# rest of the type checker: picking the wrong alternative usually produces a
# *well-typed term*, so no type error fires, no corpus sweep sees it, and the
# scorecard does not move.  Over-rejection is the only safe direction, and this
# suite is how "safe" is checked rather than asserted.
#
# `disambiguateConstructor` (`Rules/Application.hs:1144`) is a **filter**, in
# three stages: drop the alternatives that are not concrete constructors; keep
# the ones whose data type is the expected type's; and, if more than one still
# stands, narrow by the head symbols of the visible arguments' types
# (`disambiguateByArgs`).  Getting "how many survive" wrong in *either*
# direction is a defect — two where upstream keeps one is a wrong accept, one
# where upstream keeps two is a wrong error.
#
# # The which-candidate-was-chosen twins
#
# `AccWhichData` / `AccWhichDataSwapped` differ **only** in which alternative is
# the correct one.  Both use `T true = Unit; T false = Empty`, so the file's
# exit code depends on *which* constructor the checker picked and not merely on
# whether it picked something:
#
#   * `AccWhichData` — the ambiguous `c` sits where an `A` is wanted, `f c`
#     reduces to `true`, and `T true = Unit` admits `unit`.
#   * `AccWhichDataSwapped` — the same file with the roles exchanged: `c` sits
#     where a `B` is wanted and it is `g c` that must reduce to `true`.
#
# `A.c` and `B.c` sort into the ambiguous name's key-ordered list in opposite
# positions, so a port that takes the *head* of the list — the single most
# likely way to get this wrong — passes exactly one of the pair.
#
# `RejWhichData` is `AccWhichData` with the reduced value flipped and nothing
# else, so that `AccWhichData`'s exit 0 means "`T (f c)` really reduced to
# `Unit`" and not "`T _` was never reduced at all".
#
# # What the suite establishes about the term-level wrong-accept risk
#
# At the **term** level a wrong pick is *not* silently well-typed, because the
# expected type is what pins the choice: pick `B.c` where an `A` was wanted and
# the very next step is a type error.  That is what `AccWhichData` shows.  The
# term-level wrong accept is a different shape — **deciding where upstream
# refuses to give the program a meaning at all** — and that is what the `Rej*`
# rows are for:
#
#   * `RejWrongTarget` — no alternative targets the expected type
#     (`[ConstructorDoesNotTargetGivenType]`).
#   * `RejBlockedTarget` — the expected type is a metavariable, so stage 2 has
#     nothing to filter on and upstream postpones for ever
#     (`_17 := ambiguous constructor c : _X_8 (blocked on _X_8)`).  A port that
#     picked the first alternative when the target says nothing accepts this.
#   * `RejCopySameTarget` — two module copies instantiated identically: same
#     type, same target, nothing can tell them apart
#     (`[CantResolveOverloadedConstructorsTargetingSameDatatype]`).
#   * `RejCopyAmbigArgs` — two copies with *different* parameters but the
#     argument written as a constructor application.  `visibleVarArgs` only
#     looks at `A.Var`s and `A.Def`s, so the skeleton is `[Nothing]`, both
#     candidates match, and `agda` refuses.  This row is the evidence that stage
#     3 is a narrow syntactic heuristic and **not** "try both and keep what
#     typechecks": a port that implemented the latter accepts this file.
#
# `AccCopyByArgs` is `RejCopyAmbigArgs` with the argument written as a named
# definition instead.  It was OVER-REJECT until stage 3 (`disambiguateByArgs`)
# was ported; it is PASS now, and with `RejCopyAmbigArgs` it is the
# same-target half of stage 3.
#
# # Stage 3 at a blocked target, and the postponement
#
# A blocked target is `disambiguateByArgs dcs args $ postpone b`: decide by
# the argument skeleton if that leaves one candidate, otherwise postpone the
# whole application as a `DisambiguateConstructor` problem.
#
#   * `AccBlockedByArgs` — a target nothing will ever solve; the skeleton
#     `[Nat]` keeps `B.c` alone.  A wrong pick is a type error on the argument.
#   * `RejByArgsBothMatch` — `A.c : {X : Set} → X → A` has skeleton
#     `[Nothing]`, which matches anything, so both survive and upstream
#     postpones for ever.  **Must-fail row** for "pick the first / most specific
#     survivor".
#   * `RejByArgsConApp` — the argument is a constructor, skeleton `[Nothing]`:
#     upstream postpones for ever.  Must-fail row for "try each alternative".
#   * `AccResumeBlocked` / `RejResumeBlocked` — the target unblocks *later*
#     (`?A` is solved by the next argument), so the postponed problem has to be
#     resumed; the pair differs only in the Boolean `T` reads, so exit 0 means
#     the resumed problem picked `Nat.suc` and the result reduced.
#
# # The remaining accepting rows, and why each is not redundant
#
#   * `AccWhichData` is the baseline as well as a twin; read the `Rej*` column
#     with it or not at all, since a port that refuses every ambiguous
#     constructor passes every must-fail row here.
#   * `AccArgPosition` — the ambiguous constructor is an *argument*, so the
#     expected type comes from the enclosing application's domain rather than
#     from a signature.
#   * `AccUnderPi` — the expected type is a *function* type, so
#     `resolveAmbiguousConstructor`'s `telViewPath` has to peel the `Pi`s and the
#     alternatives have to be filtered under that telescope.  A port that looked
#     at the unpeeled type finds `Pi`, not `Def`, and refuses.
#   * `AccRecordCon` — the ambiguity is between a **record** constructor and a
#     data constructor, which is `isDataOrRecord`'s second arm.  A port that
#     accepted only `Datatype` as the target's `Defn` refuses this.
#
# # The second half: a constructor pattern at a record type
#
# `Rules/LHS.hs`'s `splitCon` reaches the same question from the left-hand side,
# through `isDataOrRecordType`, and there the record case is not an extra arm but
# a different set of side conditions.  These rows are the ones that say the side
# conditions came across with it:
#
#   * `RejCoinductiveSplit` — **the headline must-fail row.**  Matching on a
#     *coinductive* record's constructor forces the value, which is precisely
#     what the guardedness checker's argument says cannot happen; upstream
#     refuses it in `checkMatchingAllowed` (`[SplitOnCoinductive]`) before the
#     split is attempted.  Widening `isDataOrRecordType` to records without
#     carrying that guard across makes this file check.
#   * `RejNoEtaSplit` / `AccNoEtaPatternSplit` — a second twin pair, differing
#     **only** by the `pattern` keyword.  `patternMatchingAllowed` is `True` for
#     `YesEta` and, for `NoEta p`, exactly when `p == PatternMatching`, so a port
#     that read only the `YesEta`/`NoEta` bit refuses the `Acc` row and one that
#     read only the payload accepts the `Rej` row.  `agda` 2.9.0 answers
#     `[SplitOnNonEtaRecord]` on the `Rej` row.
#   * `AccRecordSplitWhich` / `RejRecordSplitWhich` — the which-candidate twins
#     for the record half: `T true = Unit; T false = Empty` again, and the two
#     files differ only in which of the two fields the right-hand side projects.
#     The `Acc` row's exit 0 therefore means the match bound the fields in the
#     right order and the clause reduced, not merely that the split was allowed.
#   * `AccRecordParams` — a *parameterised* record.  A record's arguments are
#     **all** parameters (`pars = mustAllApplyElims es`, no indices); a port that
#     reused the `data` arm's `take n_pars` split hands
#     `disambiguateConstructor` a short parameter list and `piApply` then fails
#     to strip the constructor's binders.
# # What the `Acc*` record rows now show — the witness this suite was built for
#
# **This section used to say the opposite, and it was true when written.**
# `crates/agda-tc/src/coverage/split.rs` answered
# `Defn::Record(_) => "splitting a record type"`, so the coverage verdict was
# `CannotDecide`, nothing reached exit 0 through a record split, and the three
# record `Acc` rows read OVER-REJECT.  `is_datatype` grew its `IsRecord` arm and
# all three are green:
#
#   AccNoEtaPatternSplit  86 -> 0
#   AccRecordParams       86 -> 0
#   AccRecordSplitWhich   86 -> 0
#
# and — the load-bearing half — `RejRecordSplitWhich` moved 86 -> 42.  That pair
# is what this suite was built to be able to say: the two files differ only in
# which field the right-hand side projects, so `AccRecordSplitWhich` reaching
# exit 0 while `RejRecordSplitWhich` is rejected at 42 means `mk a b` bound `a`
# to the *first* field and `pick` really reduced.  Had the binding been the
# other way round the pair would have swapped verdicts, and had nothing reduced
# both would have failed.  The hand-measured stand-in this section used to
# describe — a record whose two fields have different types, read through
# `[UnequalTypes]` — is no longer needed and is not carried.
#
# `checkMatchingAllowed` is still checked by reading the message and not only
# the exit code, since the two `Rej` rows refuse with 86 either way, and both
# guards still fire where they should: `RejCoinductiveSplit` refuses with
# "matching on a coinductive record's constructor", `RejNoEtaSplit` with
# "matching on the constructor of a no-eta record that was not declared
# `pattern`", and `AccNoEtaPatternSplit` gets past both and now reaches exit 0
# with no coverage refusal at all.  That is what makes the `pattern`-keyword
# twin discriminate rather than merely agree.
#
# `AccCopyByArgs` used to be the one remaining OVER-REJECT row (unrelated to
# records; the stage-3 row documented above). It is PASS since stage 3 landed.
#
# # The five `Succeed` cases that moved 86 -> 42 when this landed
#
# Porting stage 2 let 22 `Succeed` cases reach exit 0 and moved five others from
# `unimplemented` to a confident rejection.  A confident rejection is exactly
# what a *wrong pick* looks like, so each of the five was checked by building an
# **ambiguity-free twin** — the same program with the clashing constructors
# renamed or qualified, so that disambiguation never runs — and measuring that
# twin under the binary from *before* this change.  All five twins are accepted
# by `agda` 2.9.0 and rejected by the before-binary with the very same error,
# so none of the five is a wrong pick; each is a pre-existing over-rejection
# that disambiguation merely made reachable.
#
#   InertFailure  [TerminationIssue]     twin: all of ℕ/Fin/_≤_'s zero,suc renamed
#   Issue3332     [UnequalTerms]         twin: every `refl` written `_≐_.refl`
#   Issue408      [UnequalTerms]         twin: Fin's and Vec's constructors renamed
#   Issue4704     [UnequalTerms]         twin: InitLast's [] and _∷ʳ′_ renamed
#   Issue585      [NotStrictlyPositive]  twin: the `data Ty` declaration alone
#
# Letting `splitCon` reach a record type moved three more the same way —
# `Issue2968` `[UnequalTypes]`, `Issue4408b` and `Issue959` `[UnequalTerms]`.
# All three now get *past* the split and fail on a definitional equation
# (`refl` against a `Σ`/`×` pattern, and `Issue959`'s copattern `map-id`), which
# is the same standing gap the `RecOrder` probe above is careful to step around:
# the split itself binds correctly, and what these three want is a reduction
# this port does not yet perform.  Over-rejections, in the safe direction.
#
# One case went the other way and reached exit 0: `Issue2894`, whose `no-eta`
# record constructor `tt` appears as a *data index*.  It is not a record split
# at all — `updateProblemEqs` decomposes the equation and discharges it, which
# is why `checkMatchingAllowed` is not consulted and `agda` accepts it too.
# That is upstream's own order: `updateLHSState` decomposes before `checkLHS`
# chooses something to split on.
#
# The twins are not carried as rows here: three of them need `-i ~/agda/test`
# for `Common.Prelude`, which this harness deliberately does not put on the
# path, and they are witnesses about *other* passes — termination, positivity,
# and the `nextSplit` split-order deviation `compiled_clause.rs` documents —
# rather than about disambiguation.
#
# # The eight `Succeed` cases that moved 86 -> 42 when the record *split* landed
#
# `is_datatype`'s `IsRecord` arm took 12 `Succeed` cases to exit 0 and moved
# eight others from `unimplemented` to a confident rejection.  Seven of the
# eight are accepted by `agda` 2.9.0 and are therefore over-rejections; the
# eighth is not an over-rejection at all.
#
#   Issue276              [UnequalTerms]   eta branch
#   Issue2434             [UnequalTerms]   eta branch
#   Issue2974             [UnequalTerms]   eta branch
#   RecordPatternMatching [UnequalTerms]   eta branch
#   Issue1650             [UnequalTerms]   eta branch
#   Issue3519             [UnequalTypes]   eta branch
#   Issue602-2            [NotStrictlyPositive]           positivity, another pass
#   Issue1760g            [RecursiveRecordNeedsInductivity]  *agrees with agda*
#
# "eta branch" is one gap, and it is *measured*, not assumed.  Upstream's
# `RecordPatterns.hs`'s `translateCompiledClauses` turns a single-constructor
# case at an eta record into an `etaBranch`, which eta-expands the scrutinee
# and so always matches; this port has no such translation, so a case tree that
# cases on a record constructor is stuck at a *neutral* scrutinee.  The
# minimal witness, self-contained, agda 2.9.0 exit 0 on both halves:
#
#   record P where constructor mk; field one two : Bool
#   f : P -> Bool ;  f (mk a b) = a
#   direct  : f (mk true false) == true ; direct  = refl   -- ragda 0
#   neutral : (p : P) -> f p == one p    ; neutral p = refl -- ragda 42
#
# `direct` is also the third, independent field-binding witness: had the split
# bound the fields the other way round it would be `false`.  Stuck reduction
# costs rejections and never acceptances, so all six are in the safe direction.
#
# **The translation has since landed** (`compiled_clause.rs`'s
# `translate_compiled_clauses`, guarded by `scripts/eta-record-oracle.sh`), so
# the paragraph above is history: `neutral` is exit 0 now.  The attribution of
# the six is what did *not* survive the measurement, and this is the correction.
# Four of them -- `Issue276`, `Issue2434`, `Issue2974`, `RecordPatternMatching`
# -- move 42 -> 86 rather than to 0: the eta branch really was a blocker, but it
# was not the only one, and each now stops at an unrelated gap (an explicit
# `Agda.Primitive` import, a non-BUILTIN pragma, `primTrustMe`, an absurd
# lambda).  The other two, `Issue1650` and `Issue3519`, do not move at all and
# were never blocked on this: both were reproduced self-contained, and the
# `Issue3519` shape goes 42 -> 0 with the translation while the `Issue1650`
# shape was already 0 without it, so what those two corpus cases are stuck on is
# somewhere else.  One `Succeed` case did reach exit 0: `Issue2308`, which is
# the inferred-eta mutual-block case `Rules/Decl.hs`'s
# `revisitRecordPatternTranslation` exists for.
#
# `Issue1760g` is the one that is *not* an over-rejection: real `agda` 2.9.0
# rejects it too, with the very same `[RecursiveRecordNeedsInductivity]`, and
# the case carries a `.warn` golden recording exactly that (`AGDA_UNEXPECTED_FAIL`,
# `ExitFailure 42`).  Getting past coverage let this port reach `Rules/Record.hs`'s
# own check and agree with upstream.
#
# Seven `Fail` cases moved 86 -> 42 at the same time, six of which now score.
# The seventh, `Issue7266`, rejects with `[CoverageIssue]` naming the right
# missing case (`f false (false , snd)`, a `Σ` split) where the golden's *first*
# error is `[TerminationIssue]` — an error-ordering gap, not a coverage one.
#
# Exit-0 on `Fail` stayed at 1 of 1849 under both sweeps, and stayed
# `Issue4723`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/ctor-disamb-oracle/cases"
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
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  # `AGDA-MISMATCH` is reported *ahead of* `OVER-REJECT` on purpose: if real
  # `agda` disagrees with the case's own name then the case is wrong, and it
  # must be read as this suite's bug and not as the port being behind.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information: it is the sound
  # direction.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

#!/usr/bin/env bash
# Accept/reject pairs for the cubical interval, checked against real `agda` 2.9.0.
#
#   scripts/cubical-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* are allowed to differ --
# this port rejects a great deal with 86 (`unimplemented`) where `agda` gives
# 42 -- because the question here is what is *accepted*, not how it is worded.
#
# # Why an oracle and not `cargo test`
#
# A wrong interval lattice still typechecks.  `primIMin i0 x` reducing to `i1`
# instead of `i0` produces a perfectly well-formed term, and no unit test on
# the arena would notice, because both are interval expressions of the right
# type.  The only way to see the difference is to make the checker *decide*
# which one it got:
#
#     postulate Q : I -> Set
#     f : Q (primIMin i0 x) -> Q i0     -- checks iff it really reduced to i0
#     f : Q (primIMin i0 x) -> Q i1     -- the swapped sibling, must NOT check
#
# `I` lives in `IUniv`, so no equality type applies to an interval expression
# directly; a family indexed by `I` is what turns the question into a
# conversion.  This is the `T true = Unit ; T false = Empty` technique of
# `lhs-unify-oracle.sh`, moved to the interval, and every `Acc*`/`Rej*` pair
# below is that shape.
#
# # Why the cases that must FAIL are the point
#
# Computing *something* is the easy half of an interval lattice.  The cases
# that decide whether it is right are:
#
#   * `RejMinAbsorb` / `RejMaxAbsorb` -- the unit and the absorber swap between
#     /\ and \/ (`primIBin IOne IZero` against `primIBin IZero IOne`), so a
#     lattice with one table for both accepts one of these.
#   * `RejDeMorgan` -- `~(x /\ y)` is `~x \/ ~y`.  A negation that recursed into
#     the operands but kept the connective accepts it.
#   * `RejNegStuck` -- `~x` on a variable must stay *distinct* from `x`; a
#     negation that fell through to the identity accepts it.
#   * `RejPartialTotal` -- `Partial i0 A` is not an `A`.  This is what the
#     `dIsFinite`/irrelevant domain in `pPi'` is for, and the case a
#     `primPartial` that dropped the `IsOne` binder would accept.
#   * `RejTranspWrong` -- `transp` at a constant family is not a coercion
#     between different fibres.  A `primTransp` approximated as "return the
#     argument" accepts it.
#
# # The computation-shaped must-fails
#
# The five above are *lattice*-shaped: they are about what an interval
# expression is.  The wrong accept the Kan operations threaten is a different
# animal, and needs a different case.  A `transp` or an `hcomp` that computes
# the **wrong face** produces a well-typed term of exactly the right type; no
# type error catches it, and no corpus sweep sees it.  The only thing that sees
# it is a test that asks *which value* it computed to:
#
#   * `AccHCompSide` / `RejHCompBase` -- `hcomp {φ = i1} u u0` is `u i1 1=1`,
#     the side at `i1`, **not** the base.  Both cases are `P (hcomp …)`
#     observed through `useP`, so the pair pins the value and not just the type.
#   * `AccTranspIdentity` / `RejTranspIdentity` -- `transp A i1 a` is `a`.
#   * `AccCompSide` / `RejCompBase` -- upstream short-circuits
#     `comp A i1 (λ _ .1=1 → u) u ==> u` rather than going through `mkComp`.
#   * `RejHCompEmpty` -- `hcomp {φ = i0} [] a` is **not** `a`.  The empty
#     system's composite equals its base up to a path and never definitionally,
#     so upstream is stuck here.  "Nothing to glue on, return the base" is the
#     shortcut that looks harmless and is a wrong face.
#
# Note what the *typing* of `hcomp` already does for you, because it cost a
# revision of these cases to find out: `agda` rejects
# `primHComp {φ = i1} (λ _ _ → a0) a1` with `[UnequalTerms] a1 /= a0`, because
# the system must agree with the base at `i0`.  So a case that asks which end
# the composite landed on cannot use two unrelated constants; it has to use one
# line `f : (i : I) → Q i0` and compare `f i1` against `f i0`.
#
# `Glue` **is** covered now, in `glue/` -- see "The third half" below.  The line
# that used to stand here said it was not, and gave two reasons: `primGlue`
# refused outright so a `Rej` would pass for the wrong reason, and the prelude
# would have to be `Agda.Builtin.Cubical.Glue`.  The first is fixed (the family
# computes); the second turned out to be avoidable -- `glue/prelude.inc`
# declares the primitives itself, which `agda` accepts too, so the comparison is
# real.  One half of the old worry survives and is recorded there: a `Glue`
# whose *equivalence is not an equivalence* is still not covered, because with
# `_≃_` postulated there is nothing for either binary to check.
#
# # What this suite deliberately cannot tell apart
#
# A Kan operation that *refuses* (this port, today: exit 86) and one that
# computes correctly both make every `Rej*` here pass, which is why the `Acc`
# half of each pair above is in the list: it is the case that separates them,
# and a port that cannot check it is over-rejecting.  Read the two together.
#
# # What the Acc/Rej split says today, and the one thing in the way
#
# Every `Rej*` PASSes -- no wrong accepts, including every computation-shaped
# one -- and eleven of them do it at **exit 42**, the same code `agda` gives,
# so this port is getting far enough to make a real conversion decision about
# an interval expression rather than refusing wholesale.
#
# Every `Acc*` is OVER-REJECT, and the reason is no longer the prelude.  Until
# 2026-09-12 it was: `{-# BUILTIN ISONEEMPTY isOneEmpty #-}`, `primComp` and
# `primTransp` were three holes in the import cone, and the message named them.
# All three are closed (`telescope::pi_apply_m`, `telescope::tele_view_up_to_m`,
# `sortOf`'s `Var` and `Pi` arms, and `solve_postponed` restoring `Env::vars`
# and passing `telToArgs`).
#
# The line that used to follow said `Agda/Primitive/Cubical.agda` "now checks
# to exit 0 on its own".  **It did not**, and measuring it is how that was
# found: at the time this was written the prelude exited 42 with six
# `[PragmaCompiled]` errors, because its own header is `--safe` and the
# nicifier was reading plain `optSafe` instead of upstream's
# `safeButNotBuiltin`.  That is fixed; the prelude now stops at exit 86 on
# `certifiable_decl`'s `D::Pragma` arm, whose comment records exactly what is
# left.
#
# **None of that moves a single row here, and the arithmetic is worth keeping
# in view before anyone treats the prelude as the blocker again.**  What
# refuses a case in this suite is one *different* line of the driver:
#
#     an import (crate::imports scope-checks the module, certifiable does not
#     run over what it loads, and load does not read the imported module's
#     OPTIONS pragma) is not fully handled by this build
#
# -- `pipeline.rs`'s `D::Import` arm, which refuses to certify *any* module
# with an `import` declaration.  Its own comment lists what discharges it, and
# the first item is the five flags on `Agda.Primitive`'s own header, one of
# which is `--cubical-compatible` and therefore `TermCheck.hs`'s
# `setResultMask` / `argumentMasksForPath`.  A cubical case cannot avoid the
# import: `--cubical` *loads* `Agda.Primitive.Cubical` but does not *open* it,
# and both binaries agree -- an otherwise identical file without the
# `open import` is `[NotInScope] I` under `agda` as well.
#
# # Why the bodies are all postulates
#
# **This constraint has been lifted, and the bodies have not been rewritten.**
#
# When the suite was written, `--cubical` implied `--without-K` and
# `TerminationPolicy::unreadable` refused any *definition* under `--without-K`,
# because `setResultMask` and `argumentMasksForPath` were unported and their
# absence would have made the checker more accepting.  Measured at the time:
# the identical file exited 0 without the flag and 86 with it.  A case written
# `f : Q a -> Q b ; f q = q` was therefore refused whatever the interval did.
#
# Those two functions are now ported (`termination::term_check::masks`), and
# `scripts/term-mask-oracle.sh`'s `AccStructuralCubical` — a `--cubical` file
# containing a function — reaches exit 0.  So a future case here *may* be
# written as a definition.  The existing `postulate ok : use <endpoint> q`
# bodies are kept because they force exactly the same conversion with no call
# graph at all, which is still the sharper instrument for measuring the
# interval; and because rewriting them would not move a single row, the
# thirteen `Acc*` over-rejections being the `D::Import` arm described above and
# not termination.  (Counted, 2026-09-12: thirteen, not nine, and the cause is
# the import arm — the `ISONEEMPTY` hole this line used to name is closed.)
#
# # The third half: `glue/`, and the one obligation this port skips
#
# `glue/bodies/*.body` spliced onto `glue/prelude.inc` covers `primGlue`,
# `prim^glue`, `prim^unglue` and `primFaceForall`.  Every case is a *value*
# test, because that is the only kind that can see the failure mode these
# operations have: a `Glue` that computed its base where the partial type
# belongs, an `unglue` that read the wrong slot off a `glue` spine, or one that
# applied the wrong equivalence, all produce a **well-typed term of exactly the
# right type**.  No type error catches any of them and no corpus sweep sees any
# of them.  `RejGlueOne`, `RejUnglueGlue`, `RejUnglueOneEquiv` and
# `RejForallVar` are the four that would.
#
# `AccUnglueHComp` / `RejUnglueHCompBase` are the Kan-operation pair
# (`doGlueKanOp`, reached through `prim^unglue`'s "case 3"): `unglue` of an
# `hcomp` in a `Glue` type is an `hcomp` in the base, and never the base.
# There is deliberately no `transp`-over-`Glue` row: upstream's `doGlueKanOp`
# fetches `EQUIVPROOF` (and `TRANSPPROOF`) before it decides anything, and this
# prelude binds neither, so `agda` would reject such a case for a reason that
# has nothing to do with the face it computes.  The same holds for `transp`/
# `hcomp` over an `hcomp` in the universe (`doHCompUKanOp`), which needs
# `prim^unglueU` and `TRANSPPROOF` from `Agda.Builtin.Cubical.HCompU`; those
# are covered by `reduce/kan.rs`'s unit tests instead.
#
# The prelude there declares the primitives itself rather than importing
# `Agda/Builtin/Cubical/Glue.agda`; its own header says why, and the short form
# is that the prim library's `Glue` is behind two unported things that have
# nothing to do with `Glue`.
#
# ## `RejGlueIntroIncoherent`, which is NOT passing for the reason it looks
#
# **Read this row's exit codes, not its verdict.**  `agda` rejects it at 42 with
# `[UnequalTerms] a /= equivFun ee b`; this port "rejects" it at **86**, and the
# 86 is the certification post-pass, not a type error.  Measured, 2026-09-15,
# the message reads
#
#     this module's own post-passes are all discharged, but the imported module
#     Agda.Primitive.Cubical is not certifiable by this build
#
# i.e. **the incoherent `prim^glue` type-checked**.  The case is a `Rej*` that
# passes today only because a gate upstream of it is shut.
#
# The gap is `Rules/Application.hs`'s `cubicalPrimitiveArgsCheck`, which is
# unported in full.  It dispatches on six heads and runs a side condition for
# each, and *none* of the six runs here:
#
# | head | upstream check | what it forbids |
# |---|---|---|
# | `primComp`  | `checkPrimComp`  | the system must meet the base at `i0` |
# | `primHComp` | `checkPrimHComp` | the same |
# | `primTransp`| `checkPrimTrans` | `φ ⊢ A i = A i0`, the family constant on `φ` |
# | `primPOr`   | `checkPOr`       | `u = v` wherever `φ₁ ∧ φ₂` |
# | `prim^glue` | `check_glue`     | `φ ⊢ a = e 1=1 (t 1=1)` |
# | `prim^glueU`| `check_glueU`    | `φ ⊢ a = transp (λ i → T 1=1 (~ i)) i0 (t 1=1)` |
#
# Four of those six heads were already declarable and computing in this port
# before `glue/` existed, so this is a **pre-existing** hole that landing the
# `Glue` family widened by two rather than opened.  It is written down here, and
# given a case, because the day the certification gate opens is the day it stops
# being latent, and a gap with no row is a gap nobody counts.  `equal_term` and
# `equal_term_on_face` are both ported (`conversion::mod`, `conversion::cubical`);
# what is missing is `blockArg` and the hook into the argument checker.
#
#
# # The second half: `--cubical-compatible`, which is a different flag
#
# Everything above is about `--cubical`: an interval, a lattice, and Kan
# operations that must compute the right *face*.  `cc/*.agda` is about
# `--cubical-compatible`, and the question there is the opposite one.
#
# `--cubical-compatible` adds **no** term formers.  It implies `--without-K`
# and it makes `agda` *stricter*: a module it accepts is a module plain `agda`
# would also accept, and a module plain `agda` accepts it may reject.  So the
# wrong-accept risk is not a wrong value, it is a **skipped obligation** -- and
# because the modules that carry the flag are `Agda.Builtin.Bool`, `Equality`,
# `List`, `Sigma`, `Unit` and `test/Common/Level`, every importer inherits it.
#
# `cubicalCompatibleOption` has eight readers in `agda` 2.9.0 and only three
# can reject anything:
#
# | reader | can it reject? | case here |
# |---|---|---|
# | `Rules/Data.hs:192` `defineTranspIx`/`defineTranspFun` | **yes, indirectly** -- `dataTranspIx` is read by `Positivity/OccurrenceAnalysis.hs:734`, which analyses the generated `transpX-D` as one more constructor | `RejTranspIxPos` / `AccWithKPos` / `AccTranspIxPosOk` |
# | `Rules/Data.hs:192` `checkNoLocalRewrites` | yes, but only under `--local-rewriting` | none: the flag is gated at the type-check stage |
# | `Rules/Data.hs:323` `defineCompData` | no -- it fills `conComp` | -- |
# | `Rules/Record.hs:387` `addCompositionForRecord` | **no** -- it fills `recComp`/`conComp`, and `defineCompKitR` returns `emptyCompKit` when the interval builtins are unbound | `AccRecordCC` (that it is not refused *instead*) |
# | `Rules/LHS.hs:1601` `conSplitModalityCheck` | yes, through `--without-K` | -- (needs `--erasure`) |
# | `Rules/LHS/Unify.hs:252` `buildLeftInverse` | no -- a missing left inverse is a term that does not compute | -- |
# | `Coverage.hs:906` `computeHCompSplit` | no for the *user's* clauses (`createMissingHCompClause` generates the branch) | `AccIxSplitCC` / `AccIxSplitWithK`: the price of refusing it |
# | `Coverage.hs:1082` | no -- `UnsupportedIndexedMatch` is not an `errorWarning` | -- |
#
# and the record-side strictness arrives from somewhere else entirely:
# `Rules/Record.hs:290` calls `Rules/Data.hs`'s `fitsIn`, whose
# `whenM withoutKOption $ usableAtModality' ... ConstructorType` the flag
# switches on (`RejRecordCC` / `AccRecordWithK`).
#
# **Every `Rej*` in `cc/` is paired with an `Acc*` that differs from it in one
# flag and nothing else**, so that a build which refused every
# `--cubical-compatible` module -- sound, and useless -- could not pass.  Two
# of the three pairs have an `Acc` half this port fails today, at exit 86 and
# for a *named* reason that is not the restriction (`--erasure` gated;
# `Deletion` unported); the suite prints those as OVER-REJECT and each case's
# header says which. That is the honest reading of a `Rej` row: it is evidence
# only as far as its twin is.
#
# # The layout
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file `X.agda`.
# The prelude *imports* `Agda.Primitive.Cubical` rather than inlining it:
# `agda` loads that module for every file, so a second
# `{-# BUILTIN INTERVAL I #-}` is `[DuplicateBuiltinBinding]` and the suite
# would measure that instead of the interval.  Each binary uses its own prim
# library -- `agda` its data directory, `ragda` `-i $AGDA/src/data/lib/prim`,
# which is how `scripts/score.sh` runs it too.
#
# `cc/X.agda` is a **complete module**, copied in as it stands: its OPTIONS
# line is the variable under test, so it cannot come from the runner, and it
# wants no prelude.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/cubical-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --cubical #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

# The `--cubical-compatible` half of the suite lives in `cc/` as **complete
# modules**, not bodies.  It has to: each case carries its own OPTIONS line
# (that is the variable under test -- `--cubical-compatible` against `--with-K`
# on otherwise identical text), and none of them wants the interval prelude,
# because the flag is about `data`, `record` and coverage and not about `I`.
# They are copied in beside the spliced ones and judged by the same `Acc*`/
# `Rej*` rule below.
for f in "$src"/cc/*.agda; do
  cp "$f" "$work/"
done

# The `Glue` half lives in `glue/` with a **second prelude**, and it has to be
# separate rather than folded into the one above.  `glue/prelude.inc` declares
# `primGlue`, `prim^glue`, `prim^unglue` and `primFaceForall` itself, and binds
# `EQUIV`/`EQUIVFUN` to postulates, because `Agda/Builtin/Cubical/Glue.agda` is
# unreachable — it re-exports `Equiv.agda`, which opens `HCompU.Helpers`, whose
# `hfill` is an extended lambda, and extended lambdas are unported.  Splicing
# those declarations onto the interval prelude instead would put them in front
# of all 37 cases next door and change what those measure.
for b in "$src"/glue/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --cubical #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/glue/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

# The Kan-operation half lives in `kan/`, with a third prelude that imports
# `Nat`, `Bool` and `Path`: these are value tests of `primTransHComp` and
# `primComp` (`reduce/kan.rs`) -- which face a `transp`/`hcomp`/`comp`
# computes to in `Nat`, `Bool`, `Set`, a Pi type and a path type, and that a
# Kan operation whose base is neutral stays stuck rather than returning its
# base.  The Pi cases pin their levels (`tr0`, `hc0`, `_≡0_`) because
# `f ≡ f` at a function type leaves its level meta unsolved in this build,
# which is a separate gap.  Stems are prefixed `Kan` so they cannot collide
# with the cases above.
for b in "$src"/kan/bodies/*.body; do
  base="$(basename "$b" .body)"
  stem="${base:0:3}Kan${base:3}"
  {
    printf '{-# OPTIONS --cubical #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/kan/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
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
  # A `Rej*` this port refuses at 86 is still a rejection, and sound.  An
  # `Acc*` it refuses is an over-rejection, reported as OVER-REJECT so that it
  # is never confused with the wrong-accept column, which is the fatal one.
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # **AGDA-MISMATCH wins**, and it is written after the two above rather than
  # before them for that reason.  It used to be first and was silently
  # overwritten by OVER-REJECT, so a case whose *name* was wrong -- `agda`
  # rejecting something called `Acc*` -- was reported as this port being
  # behind, and `fail` stayed 0.  Two new cases were mis-named exactly that way
  # when they were written (`agda` rejects `primHComp {φ = i1} (λ _ _ → a0) a1`
  # because the system must meet the base at `i0`), and the suite said nothing.
  # A suite that cannot tell "this port is behind" from "I wrote the case
  # wrong" is not an oracle.
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information, not a red build:
  # `pipeline.rs`'s `D::Import` arm makes every `Acc*` one today.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

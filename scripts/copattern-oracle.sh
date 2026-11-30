#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Copattern (projection) left-hand sides, checked against real `agda` 2.9.0.
#
#   scripts/copattern-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 1 or 42, and the
# question here is what is *accepted*, not how it is worded.
#
# # Why this suite exists, and what it is guarding
#
# A copattern left-hand side is a **coverage obligation**.  `Rules/LHS`'s
# `splitRest` accepts one projection at a time and says nothing about
# completeness; the claim "this definition defines all the record's fields" is
# made by `Coverage`'s `splitResultRecord`, which enumerates `_recFields` in
# full.  Get that wrong in the accepting direction and the record is inhabited
# by something that does not define all of its fields — the undefined
# projection is a stuck term at a type the record says is inhabited, which is
# an inconsistency.
#
# `Rules/LHS` is the most dangerous module in the project, and an LHS gap
# must not be papered over from above.  This suite is the from-below version
# of that instruction.
#
# # The must-fail cases, which are the point
#
#   * `RejMissingField` — two fields, one clause.  **The headline.**  Coverage
#     must report the missing case; `agda`'s own corpus has this exact shape in
#     `test/Fail/Issue3012`, where the missing `snd` is then used to "prove"
#     `partial x .snd ≡ x`.
#   * `RejPostfixMissing` — the same thing written postfix (`p .R.fst = …`).
#     Carried separately because the two forms reach `A.ProjP` by different
#     routes: the prefix form through `lhsCoreToSpine`'s `LHSProj`, the postfix
#     form through the scope checker's issue-#3130 reading of `.x`.  A port
#     that closed one and not the other passes half this suite.
#   * `RejWrongRecord` — `other p = zero` where `other` is a field of a
#     *different* record.  This is the row that pins
#     `disambiguateProjection`'s `List.find ((d ==) . unDom) fs`: without it
#     the clause defines a field the definition does not have, and the two real
#     clauses make the definition look complete.
#   * `RejBadRHS` — the right-hand side is checked against the **field's** type,
#     not the record's.  If `splitRest` did not replace the target with
#     `projType `piApplyM` self`, this would slip through.
#   * `RejWhichField` — the `T true = Unit; T false = Empty` technique, which
#     shows *which* field a clause defined.  `fst r = false` makes
#     `snd r : T false = Empty`, and `boom = snd r` is then a closed inhabitant
#     of the empty type.  A checker that computed the copattern's target from
#     the wrong field, or that failed to substitute `self` into `snd`'s type,
#     accepts this file.
#   * `RejDotNotProj` — the *opposite* mistake.  `.(zero)` in an argument
#     position is a dot pattern even where a field name is in scope
#     (issue #3130); parenthesising is how the user says so.  The file must be
#     rejected **for the dot pattern's own reason** — `agda` 2.9.0 says
#     `[UnequalTerms]`, "the terms zero and n" — and not for an elimination
#     error, which is what a port that read every `.x` as a projection would
#     give.
#
# # The accepting rows, and why each is not redundant
#
#   * `AccPair` — the baseline: does a copattern definition reach exit 0 at
#     all?  Read the `Rej*` column with this one or not at all; a port that
#     refuses every copattern passes every must-fail here.
#   * `AccPostfix` — the same, postfix.
#   * `AccWhichField` — `RejWhichField` with `fst r = true`, so `snd r : Unit`
#     and `unit` fits.  It is the row that needs `Rules/Def.hs`'s
#     *"Andreas, 2013-10-27 add clause as soon it is type-checked"*: the second
#     clause's target only reduces because the first is already in the
#     signature.  `test/Succeed/Issue907` says the same thing in its own
#     comment.
#   * `AccStructural` — structural recursion *through* a copattern
#     (`zero .fun (S n) = zero .fun n`, from `test/Succeed/Issue1680` minus its
#     `--without-K`).  It is the row that separates "the left-hand side checks"
#     from "the definition is usable": the termination checker has to see the
#     descent past the projection slot.  With `--without-K` this same file is a
#     standing OVER-REJECT — `argument_masks_for_path` has no `getDefType`, so
#     it masks everything from the projection slot onwards — which is what
#     `term-mask-oracle.sh`'s `RejCopatternNoK` header describes.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/copattern-oracle/cases"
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
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information: it is the sound
  # direction.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `where` blocks and record expressions, checked against real `agda` 2.9.0.
#
#   scripts/where-record-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ: this port
# rejects a lot with 86 (`unimplemented`) where `agda` gives 1 or 42, and the
# question here is what is *accepted*, not how it is worded.
#
# # What this suite is guarding
#
# Two things, which share a file only because they landed together.
#
# **A `where` block is a module whose parameters are the clause's pattern
# variables.**  `checkWhere` creates the section with `addSection`, which
# records `getContextTelescope` *as it stands at the call* -- so the whole
# correctness claim is "the call happens at the right moment", between
# `bindAsPatterns` and `checkRHS`.  Get the telescope wrong and a definition
# inside the block sees a variable it should not, or sees the right variable at
# the wrong de Bruijn index.  That second failure mode is why the `T true =
# Unit; T false = Empty` technique is used below rather than a plain type
# error: **a wrong index usually still yields a well-typed term**, so only a
# fixture in which the two readings have different *types* can tell them apart.
#
# **A record expression must not admit a missing field.**  `insertMissingFields`
# is where upstream decides what `record { … }` omits, and a field silently
# defaulted is a value that does not exist.
#
# # The must-fail cases, which are the point
#
#   * `RejWhereIndex` -- the de Bruijn row.  Differs from `AccWhereIndex` in
#     ONE LETTER (`T b` becomes `T c` in the signature).  A where-module
#     telescope off by one turns the block's `T b` into `T c` and accepts.
#   * `RejWherePerClause` -- two clauses whose `where` blocks define the same
#     name.  Differs from `AccWherePerClause` only in which clause holds the
#     use of the pattern variable.  A port that gave both clauses ONE
#     where-module accepts both.  (The obvious shadowing fixture -- shadowing a
#     top-level name -- cannot be written: `agda` calls it
#     `[ClashingDefinition]`, so it tests the scope checker, not this path.)
#   * `RejWhereUnbound` -- a `where` block referring to a variable bound by the
#     OTHER clause of the same function.  A port that built one where-module
#     per *function* rather than one per *clause* accepts this.
#   * `RejRecMissing` -- **the headline for the record half.**  A record
#     expression omitting a required visible field.  See the file's own header
#     for why this port refuses it where `agda` reaches the same verdict by
#     leaving an unsolved meta.
#   * `RejRecFieldType` -- a field given the wrong type: is the expression
#     checked against the FIELD's type at all?
#   * `RejRecDependent` -- `T`-discriminated.  `b = false` makes `p : T b`
#     empty, so `p = unit` must fail.  This is the row that says the field
#     telescope was instantiated with the first field's *written value* and not
#     with a meta.
#   * `RejRecParam` -- the same question for a record *parameter*.
#   * `RejRecHidden` -- the same question for a *named hidden* field, which is
#     Agda issue #2494's shape.
#   * `RejRecErased` -- an erased record's expression in a non-erased setting.
#     **This row caught a wrong accept that porting the `A.Rec` arm created**;
#     the file's header has the post-mortem.
#   * `RejWhereRefined` -- Agda issue #2897 itself: a NAMED where-module in a
#     context the clause refined, written as a proof of `⊥`.  This is the shape
#     `ensureNoNamedWhereInRefinedContext` exists to stop.  **It passes for
#     free today** -- see the pair below -- and the file's header says so.
#
# # The one row that is expected NOT to say PASS
#
#   * `AccWhereRefinedParam` -- `agda=ok  ragda=no (86)  OVER-REJECT`.
#     Refining a MODULE PARAMETER needs index unification, and this build's
#     `rules::lhs` refuses it ("index unification needs Deletion (the K rule)")
#     before `check_where` runs.  That is why `RejWhereRefined` above rejects
#     for the wrong reason, and it is pinned here rather than left as folklore:
#     the two rows are a pair, and the day this one turns PASS is the day
#     `RejWhereRefined` starts testing the guard instead of the unifier.  If
#     that day both flip -- this one to PASS and that one to WRONG-ACCEPT --
#     the guard is broken.  The suite does not fail on an over-rejection.
#
#     Until then the guard is held by exactly one thing:
#     `rules::decl::tests::is_weakening_matches_upstreams_equations`.
#
# # The accepting rows, and why each is not redundant
#
#   * `AccWhereBasic` -- does a `where` block reach exit 0 at all?  Read the
#     `Rej*` column with this one or not at all: a port that refuses every
#     `where` block passes every must-fail above.
#   * `AccWhereIndex`, `AccWherePerClause` -- the accepting halves of the two
#     discriminating pairs.  Neither is informative alone.
#   * `AccWhereInModule` -- a `where` block inside a parameterised module, so
#     the block's telescope has to hold a module parameter AND a pattern
#     variable, in that order.
#   * `AccRecBasic` -- the record baseline, including fields written out of
#     order and the empty record.
#   * `AccRecDependent`, `AccRecParam`, `AccRecHidden` -- the accepting halves.
#
# # Documented over-rejections: NOT in the table above, on purpose
#
# Two record shapes are `warning`s upstream and refusals here, so they cannot
# be `Rej*` rows -- `agda` exits 0 on both and the suite would report
# AGDA-MISMATCH.  Measured directly against `agda` 2.9.0:
#
#   * an ALIEN field (`record { f = a ; h = a }` where `h` is not a field):
#     `warning: -W[no]TooManyFields`, "The record type R does not have the
#     field: h", exit 0.
#   * a DUPLICATED field (`record { f = a ; f = a }`):
#     `warning: -W[no]DuplicateFields`, "Duplicate field in record: f", exit 0.
#
# `rules::record::insert_missing_fields` refuses both.  A `TCWarning` in this
# port is a bare string with no constructor, so the prose could not be matched
# against the `.warn` golden that every such case carries, and emitting an
# unmatched warning scores no better than refusing while being less safe.  The
# refusal messages carry `agda`'s own prose verbatim so that promoting them to
# warnings later is a rendering change and not a re-derivation.  The cost is
# measured, not guessed: it is the `Succeed` cases whose only blocker is one of
# these two warnings.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/where-record-oracle/cases"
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
  # `agda` disagreeing with the case's own name is reported FIRST and is not
  # overwritten by what `ragda` did.  `copattern-oracle.sh` (this script's
  # model) lets the second test clobber the first, so a fixture that `agda`
  # rejects but the name calls `Acc*` shows up there as a mere OVER-REJECT --
  # which is exactly how an invalid fixture in this suite (`AccWhereShadow`,
  # rejected by `agda` as `[ClashingDefinition]`) nearly got kept.
  if [[ "$ok_a" != "$want" ]]; then
    verdict="AGDA-MISMATCH"
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  else
    verdict=PASS
  fi
  # Only a wrong accept, or `agda` disagreeing with the case's own name, is a
  # failure of the suite.  An over-rejection is information: it is the sound
  # direction.
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-20s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

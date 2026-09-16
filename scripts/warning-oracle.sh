#!/usr/bin/env bash
# Warnings: the path from a raise site to stdout, and the two things that path
# must never do.  Checked against real `agda` 2.9.0.
#
#   scripts/warning-oracle.sh [path-to-ragda]
#
# # What this suite guards
#
# `TCState::warnings` used to have no reader that reached stdout: `st.warn()`
# recorded a warning and `verdict_with` took the count in a parameter spelled
# `_warnings_before` and did nothing with it.  Giving the sink a reader is a
# change that can *score while being wrong* in two distinct ways, and every row
# here is one of them.
#
#   1. **Printing a warning nothing raised.**  `scripts/score.sh` credits a
#      `test/Succeed` case by comparing its whole stdout against the `.warn`
#      golden, and credits a `test/Fail` case by comparing the warning *name*.
#      A renderer that emitted plausible text would be rewarded for output
#      rather than for computation -- the same failure mode the interaction
#      suite has.  So every row names the warnings that must appear, and
#      **also** the rows where none may: `AccNoWhere`, `AccAbsurdNoRHS`.
#      Those are the twins.  Each is the warning row's body with the single
#      declaration that warns replaced by the ordinary equivalent -- an empty
#      `where' block deleted, a right-hand side omitted -- so a renderer that
#      prints from the file's *shape* rather than from a `st.warn()` call fails
#      them while passing their partners.
#
#   2. **Printing a warning for a check that did not run.**  A warning is a
#      claim.  The certificate design exists precisely so that an unproven
#      claim is not stated, and `RejErrorThenAbsurd` is that row: the file has
#      a type error in its first declaration and a clause that *would* raise
#      `AbsurdPatternRequiresAbsentRHS` in its second.  Both engines stop at
#      the first, so neither may name the second's warning.
#
#      It has to be a *type checker's* warning, not a scope checker's: the
#      scope checker walks the whole file before type checking starts, so an
#      `EmptyWhere` after a type error really is raised and `agda` really does
#      print it.  Only a warning whose raise site is behind the failing
#      declaration tests the property.
#
# # And the one that is a wrong accept if it is ignored
#
# `-W error` / `--warning=error` turns every enabled warning into a rejection
# (`Agda/TypeChecking/Warnings.hs:140`, `warnings'`).  A build that accepted
# the flag and ignored it would exit 0 on a file `agda` rejects, which is the
# one unacceptable outcome.  `RejEmptyWhereWError{Long,Short,Sep}` are that
# row in the three spellings the option parser accepts, against the
# `AccEmptyWhere` twin that is the *same file without the flag* and must still
# be accepted -- so a build that "honours" `-Werror` by refusing everything
# fails just as loudly as one that ignores it.
#
# `RejAbsurdRHSWError` is the same demand on the type checker's side, and it is
# expected to be met by refusal rather than by promotion: `-W` is
# `Effect::Unhonoured(Stage::TypeCheck)` in `crate::options`, so a file that
# reaches type checking under `-Werror` without having been rejected for a
# warning exits 86.  Non-zero is non-zero; the row asserts "does not accept",
# which is the soundness claim, and its `warnings` column is `-` because a
# refusal prints a refusal and not a warning.
#
# # Verifying this suite is a must-fail, in both directions
#
# Run with the feature stubbed out and with the cheap wrong version:
#
#   * Delete the `.chain(tc.iter()...)` arm in `crate::warnings::on_success`
#     (i.e. return to the state where the type checker's sink had no reader):
#     `AccAbsurdRHS` reads MISSING-WARNING.  Measured.
#   * Drop the `severity(n.name) == Severity::Warning` filter on that arm:
#     nothing in this suite moves, but 0 of the `--allow-unsolved-metas` cases
#     in `test/Succeed` keep their pass -- see the note on `on_success`.  That
#     one is guarded by `scripts/score.sh`, not here.
#   * Remove the `-W` entry from `crate::options::SPECS` so the flag is
#     silently accepted: all three `RejEmptyWhereWError*` rows read
#     WRONG-ACCEPT.  Measured.
#   * Make `on_success` print a block for every declaration rather than for
#     every raised warning: `AccNoWhere` and `AccAbsurdNoRHS` read
#     UNEXPECTED-WARNING, and `RejErrorThenAbsurd` too.
#   * Replace `w.inner()` with `w` in `crate::warnings::fatal`'s
#     `unsafeDeclarationWarning` match -- i.e. forget that a warning raised
#     inside a declaration is wrapped in its `traceCall` frame:
#     `RejNestedUnsafePragmaSafe` reads **WRONG-ACCEPT**, ragda 0 against agda
#     42.  Measured, against a binary built in a separate `CARGO_TARGET_DIR`.
#     That row is the reason `ScopeWarning::inner()` exists and the reason the
#     `NO_TERMINATION_CHECK` pragma in its body is inside a `where` block.
#
# AGDA-MISMATCH is reported **before** OVER-REJECT and before the content
# verdicts: if real `agda` disagrees with `expect.tsv` then this file is what is
# wrong, not the port.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/warning-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# The `-W[no]NAME` and `error: [NAME]` tags in one output, comma separated, in
# first-appearance order with duplicates removed.  This is `score.sh`'s
# `golden_key` widened to *every* tag rather than the first: a row that must
# print nothing has to be able to say so about the whole transcript.
tags() {
  grep -oE 'warning: -W\[no\][A-Za-z]+' | sed 's/.*-W\[no\]//' | awk '!seen[$0]++' | paste -sd, -
}

fail=0
while read -r stem body flags want expect_a expect_r; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  [[ "$flags" == "-" ]] && flags=""
  # `-W:error` is this harness's spelling for the separated form `-W error`,
  # because `expect.tsv` is whitespace separated and the argument must survive
  # the read.
  [[ "$flags" == "-W:error" ]] && flags="-W error"

  b="$src/bodies/$body.body"
  if [[ ! -f "$b" ]]; then
    printf '%-26s MISSING BODY %s\n' "$stem" "$body"; fail=1; continue
  fi
  f="$work/$stem.agda"
  { printf 'module %s where\n\n' "$stem"
    cat "$src/prelude.inc"; printf '\n'
    cat "$b"
  } > "$f"

  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  # shellcheck disable=SC2086
  ao=$(agda --no-libraries -i "$work" "$f" $flags 2>&1); ra=$?
  rm -rf "$work/_build"
  # shellcheck disable=SC2086
  ro=$("$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" \
        --ignore-interfaces --no-write-interfaces "$f" $flags 2>&1); rr=$?

  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  ta=$(printf '%s\n' "$ao" | tags); [[ -z "$ta" ]] && ta="-"
  tr_=$(printf '%s\n' "$ro" | tags); [[ -z "$tr_" ]] && tr_="-"

  verdict=PASS
  # 1. The fixture first.  If `agda` does not do what `expect.tsv` says, the
  #    expectation is what is wrong and nothing below it means anything.
  if [[ "$ok_a" != "$want" ]]; then
    verdict="AGDA-MISMATCH(exit)"
  elif [[ "$ta" != "$expect_a" ]]; then
    verdict="AGDA-MISMATCH(tags:$ta)"
  # 2. Then the exit code, which is the soundness half.
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  # 3. Then the content.  A missing warning is a gap; an extra one is a claim
  #    this build had no right to make, so they are named separately.
  elif [[ "$tr_" != "$expect_r" ]]; then
    if [[ "$expect_r" == "-" ]]; then
      verdict="UNEXPECTED-WARNING($tr_)"
    elif [[ "$tr_" == "-" ]]; then
      verdict="MISSING-WARNING"
    else
      verdict="WRONG-WARNING($tr_)"
    fi
  fi
  [[ "$verdict" != "PASS" ]] && fail=1
  # A row whose two tag columns differ is a recorded divergence, not a pass by
  # accident: flag it in the output so it cannot go unnoticed in a green run.
  note=""
  [[ "$expect_a" != "$expect_r" ]] && note="  (divergence recorded in expect.tsv)"
  printf '%-26s want=%-2s agda=%-2s(%3d)/%-30s ragda=%-2s(%3d)/%-30s %s%s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ta" "$ok_r" "$rr" "$tr_" "$verdict" "$note"
done < "$src/expect.tsv"
exit $fail

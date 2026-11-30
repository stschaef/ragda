#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for instance search, checked against real `agda` 2.9.0.
#
#   scripts/instance-oracle.sh [path-to-ragda]
#
# Same contract as `scripts/lhs-unify-oracle.sh`: a case named `Acc*` must exit
# 0 under both binaries, a case named `Rej*` must exit non-zero under both.
# The exit *codes* may differ -- this port rejects many things with 86
# (`unimplemented`) where `agda` gives 42 -- because the question is what is
# accepted, not how it is worded.
#
# # Why an oracle and not just the corpus
#
# Two facts make `test/Succeed` and `test/Fail` blind to the interesting half
# of instance search:
#
#   * A wrong *choice* of candidate still typechecks.  If two instances both
#     have the right head, solving the goal with either one produces a
#     well-typed term, so nothing in the corpus notices which was picked.
#     Every `Acc*`/`Rej*` pair below with a `T`/`S` in it is the fix: `T true
#     = Unit`, `T false = Empty`, so `w : T (meth x)` typechecks iff search
#     chose the instance whose `method` returns `true`, and the swapped
#     sibling must not.
#
#   * A wrong *acceptance* is invisible while the case is already failing for
#     an unrelated reason.  Two closed proofs of the empty type were found on
#     this project in one day and neither moved the scorecard, because the
#     files containing them were exiting 86 somewhere earlier.
#
# # The four must-fails, and what each one catches
#
#   RejNoCand      -- no candidate at all.  The search must *report*, not
#                     postpone into an open meta that `check_solved`
#                     downgrades to a warning.  That downgrade is precisely
#                     the wrong accept this port carried for fifteen
#                     `test/Fail` cases.
#   RejAmbig(Use)  -- two equally applicable candidates.  Picking one is a
#                     wrong accept; upstream reports.
#   RejRecursive   -- a candidate that *would* apply (its head matches) but is
#                     ruled out by a constraint discovered while checking it.
#                     This is the `filterResetingState` case: checking a
#                     candidate mutates the state, and upstream rolls that
#                     back between candidates.  Without the rollback the goal
#                     meta can stay solved by a failed attempt.
#   RejDepth       -- an instance that applies to its own goal.  Must
#                     terminate with an error, not loop and not accept.
#
# `bodies/X.body` is spliced onto `prelude.inc` to make a single-file
# `X.agda`, the same layout as the LHS oracle and for the same reason.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/instance-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# `deps/*.agda` are imported modules for the rows that need more than one
# file (the scope rows: an instance that is in the signature but not in
# scope).  They are copied beside the cases and are not cases themselves.
cp "$src"/deps/*.agda "$work"/

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in InstDep*) continue ;; esac
  rm -rf "$work/_build"
  timeout 60 agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  timeout 60 "$ragda" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-18s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

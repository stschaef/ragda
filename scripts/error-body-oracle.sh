#!/usr/bin/env bash
# The *text* of a type error: ragda's output must equal agda 2.9.0's, word
# for word, as test/Fail's `.err` goldens are compared (Utils.textDiff:
# `T.words t1 == T.words t2`).
#
# ragda renders the body of a conversion error (`UnequalTerms`,
# `UnequalTypes`) by checking the failed declaration a second time, in place,
# with the printing material recorded (agda_tc::error_pretty::render_in_place;
# upstream keeps that material in every error's closure, TypeChecking/Errors.hs
# prettyError).  These rows pin what that second check has to get right.
#
# Rej* must be rejected by both, with the same words; Acc* (the twins) must
# exit 0 under both.  Verdicts: PASS; AGDA-MISMATCH (agda's verdict is not the
# row's: the row is wrong); WRONG-ACCEPT / OVER-REJECT (ragda's verdict);
# TEXT (both reject, the words differ; the first differing ones are shown).
#
# Rows:
# * RejShadowedPostulate / AccShadowedPostulate: the right-hand side is
#   checked in a scope where a variable shadows a postulate, and `setScope`
#   is not undone by the rollback: the second check has to start from the
#   scope the first started from, or the frame is printed in the inner scope
#   (`D RejShadowedPostulate.A` for `D A`).
# * RejMutualSibling / AccMutualSibling: the error is raised by a constraint
#   an earlier member of the mutual block left.  The member that fails is
#   checked again first; that check has no record of the constraint, so the
#   block is checked again, and the frame is the earlier member's.
# * RejSignature: the error is in a type signature, a declaration that had
#   no undo scope (Rules/Decl.hs checkTypeSignature under `meta`).
# * RejSecondOfTwo: earlier definitions are in the signature and their
#   metavariables solved; the second check of the failing one must see them.
# * RejPrimEraseSafe / AccPrimEraseUnsafe: an error warning the checker
#   records and goes on from (SafeFlagWithoutKFlagPrimEraseEquality) is
#   printed as agda prints it, with its range and its CheckPrimitive frame.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/error-body-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
words() { sed -e "s#$cases/##g" -e "s#(\`|‛|’|‘)#'#g" -E | tr -s '[:space:]' '\n' | grep -v '^$'; }
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i . "$f" ) >"$T/a" 2>&1; a=$?
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" ) >"$T/r" 2>&1; r=$?
  # agda prints `Checking M (path).` lines for the file and its imports;
  # so does ragda (with its own spelling of the path).  They are not part of
  # a `.err` golden (the suite
  # runs with -v0).
  grep -v -E '^ *Checking .*\)\.$' "$T/a" | words > "$T/aw"
  grep -v -E '^ *Checking .*\)\.$' "$T/r" | words > "$T/rw"
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" != "$want" ]; then
    if [ "$want" = no ]; then verdict=WRONG-ACCEPT; else verdict=OVER-REJECT; fi; bad=1
  elif [ "$want" = ok ] || cmp -s "$T/aw" "$T/rw"; then verdict=PASS
  else verdict=TEXT; bad=1
  fi
  printf "%-26s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
  [ "$verdict" = TEXT ] && diff "$T/aw" "$T/rw" | head -8 | sed 's/^/    /'
done
exit $bad

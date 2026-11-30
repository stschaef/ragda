#!/usr/bin/env bash
# Warnings (TypeChecking/Warnings.hs, Interaction/Options/Warnings.hs,
# Pretty/Warning.hs).  Two questions per row, both against agda 2.9.0:
#
#   * the verdict: Acc* must exit 0 under both, Rej* non-zero under both
#     (AGDA-MISMATCH is reported first).  A warning must never change an exit
#     code unless upstream makes it fatal, and an always-fatal warning
#     (`errorWarnings`) that is dropped is a WRONG-ACCEPT;
#   * on an Acc* row, the warnings: the sorted list of `-W[no]Name` headers
#     ragda prints must equal agda's (WARN-MISMATCH otherwise).  A row whose
#     warnings this build does not raise yet is listed in KNOWN_WARN_GAP and
#     reported, not failed.
#
# Rej rows come in twins with an Acc row wherever the warning is benign
# (RejUnreachableClause, RejWrongInstanceDeclaration,
# RejShadowingInTelescope): the program still has to mean what upstream says.
#
# RejMismatchedBrackets / RejMismatchedBracketsImported: the parser's
# warnings were dropped by `module_parser`, so `{{ a : A ⦄` -- an
# errorWarnings member -- exited 0.  Both were wrong accepts at fd8c2814.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/warning-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
# Rows whose verdict is right but whose warnings are not all raised yet.
KNOWN_WARN_GAP=" "
# Rows ragda refuses with 86 by design: -Werror over a benign enabled warning
# set cannot be certified clean (crate::pipeline::werror_promotion).
KNOWN_OVER_REJECT=" AccUnreachableClauseWnoerror "
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
names() { grep -oE 'warning: -W\[no\][A-Za-z]+' "$1" | sed 's/.*\]//' | sort | tr '\n' ' '; }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" ) >"$tmp/a" 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >"$tmp/r" 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  extra=""
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" != "$want" ] && [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  # A known over-rejection must be the 86 refusal, not a 42: a 42 would mean
  # a warning was promoted that upstream does not promote.
  elif [ "$rv" != "$want" ] && [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && [ $r -eq 86 ]; then
    verdict=KNOWN-OVER-REJECT
  elif [ "$rv" != "$want" ]; then verdict=OVER-REJECT; bad=1
  elif [ "$want" = ok ]; then
    aw="$(names "$tmp/a")"; rw="$(names "$tmp/r")"
    if [ "$aw" = "$rw" ]; then verdict=PASS
    elif [[ "$KNOWN_WARN_GAP" == *" $n "* ]]; then verdict=KNOWN-WARN-GAP
    else verdict=WARN-MISMATCH; bad=1; extra="agda[$aw] ragda[$rw]"
    fi
  else verdict=PASS
  fi
  printf "%-34s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict" "$extra"
done
exit $bad

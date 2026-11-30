#!/usr/bin/env bash
# The bodies of TerminationIssue and CoverageIssue (Pretty/Warning.hs:117,
# :159), word for word against agda 2.9.0.
#
# Rej* rows: both must reject (ragda exit 0 is WRONG-ACCEPT, reported after
# AGDA-MISMATCH), and the whole output (header, body, frame) must equal
# agda's.  A row with an `-- expect: bare` line is one ragda deliberately
# leaves without a body (the call is written twice in its clause, or sits
# under a binder): it must print agda's header line and nothing of the body.
# Acc* rows: both exit 0 and ragda prints no warning.
#
# Rows:
# * RejTermSelf, RejTermArgs (interaction/Warnings, Issue1169): the call
#   `prettyTCM callInfoCall` in the clause telescope and `(at r)`, r the
#   callee's name where it was written (Pretty/Call.hs:35).
# * RejTermMutual: two functions, calls sorted by range (`List.sortOn
#   getRange`).
# * RejTermWhere (Fail/Issue847): a `where` function is not one of
#   termErrFunctions (termDecl's getName), but its call is listed.
# * RejTermTwice, RejTermLambda: bare (see above).
# * RejCoverNat, RejCoverList (Fail/IncompletePatternMatching, Issue708b): the
#   missing cases as NamedClause f True, with the split variables' names
#   (computeNeighbourhood's `preserve`) and freshening order (the split
#   origins, AbstractToConcrete's binding passes).
# * RejCoverImplicit, RejCoverCopattern (Fail/Issue3012): hidden arguments
#   stripped (coverageCheck's `setOrigin Inserted`).
# * AccTermTwin, AccCoverTwin: the accepting twins.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/term-cover-text-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
words() { sed -e "s#$cases/##g" | tr -s '[:space:]' '\n' | grep -v '^$'; }
bad=0
rows=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  rows=$((rows+1))
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i . "$f" ) >"$T/a" 2>&1; a=$?
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" ) >"$T/r" 2>&1; r=$?
  grep -v -E '^ *Checking .*\)\.$' "$T/a" | words > "$T/aw"
  grep -v -E '^ *Checking .*\)\.$' "$T/r" | words > "$T/rw"
  case "$n" in
    Acc*)
      if [ $a -ne 0 ]; then verdict=AGDA-MISMATCH
      elif [ $r -ne 0 ]; then verdict=OVER-REJECT
      elif grep -q 'warning: -W' "$T/r"; then verdict=TEXT
      else verdict=PASS; fi ;;
    *)
      if [ $a -eq 0 ]; then verdict=AGDA-MISMATCH
      elif [ $r -eq 0 ]; then verdict=WRONG-ACCEPT
      elif grep -q '^-- expect: bare' "$f"; then
        # The header line, and no body.
        grep -v -E '^ *Checking .*\)\.$' "$T/a" | head -1 | words > "$T/ah"
        grep -v -E '^ *Checking .*\)\.$' "$T/r" | sed '/^$/q' | words > "$T/rh"
        if cmp -s "$T/ah" "$T/rh"; then verdict=PASS; else verdict=TEXT; fi
      elif cmp -s "$T/aw" "$T/rw"; then verdict=PASS
      else verdict=TEXT; fi ;;
  esac
  [ "$verdict" = PASS ] || bad=1
  printf "%-22s agda=%3s ragda=%3s  %s\n" "$n" "$a" "$r" "$verdict"
  [ "$verdict" = TEXT ] && diff "$T/aw" "$T/rw" | head -8 | sed 's/^/    /'
done
[ "$rows" -gt 0 ] || { echo "no rows ran"; exit 2; }
exit $bad

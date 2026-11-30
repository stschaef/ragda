#!/usr/bin/env bash
# Irrelevant record fields `.x : A` (Rules/Record.hs checkProjs and
# recordRelevance; Modalities.hs checkRelevance').  Acc* must exit 0 under
# both ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.  The last two columns are the error tags, for parity.
#
# The projection of an irrelevant field is an irrelevant definition, and
# without --irrelevant-projections any use of it is [ProjectionIsIrrelevant]:
# prefix, postfix, through `open R r`, even in an irrelevant position.  A
# pattern-bound irrelevant field is an irrelevant variable.  Eta for a record
# compares only its relevant fields.
#
# Must-fail (checked when this oracle was added): giving the projection
# default_modality() instead of the field's (the code before) turns the
# RejProj* rows into WRONG-ACCEPTs.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/irrelevant-field-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
ta="$(mktemp)"; tr="$(mktemp)"
trap 'rm -f "$ta" "$tr"' EXIT
tag() { grep -o 'error: \[[A-Za-z.]*\]' "$1" | head -1 | sed 's/error: //'; }
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >"$ta" 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >"$tr" 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-30s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %-13s %s / %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict" "$(tag "$ta")" "$(tag "$tr")"
done
exit $bad

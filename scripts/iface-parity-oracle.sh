#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# scripts/iface-import-parity.sh's default case list, as an oracle of
# scripts/gate.sh's oracle loop (which finds scripts/*-oracle.sh).
#
#   scripts/iface-parity-oracle.sh [path-to-ragda]
#
# Why it is in the gate: the sweeps run every case with --ignore-interfaces,
# so nothing else in the gate notices a module whose verdict depends on
# whether its imports were loaded from interface files.  27ef8c0a was such a
# hole: the writer dropped funInv/primInv, every imported definition read
# back NotInjective, and cubical Nat.Properties was 0 cold, 86 warm.
#
# The `cubical:` cases need CUBICAL_ROOT pointing at a SCRATCH copy of
# ~/cubical (never ~/cubical itself).  Without it they are left out, and the
# line `note: cubical cases skipped` says so; scripts/gate.sh reports that as
# IFACE-PARITY-CUBICAL-SKIPPED.
#
# Output: iface-import-parity.sh's rows, then one summary line
#   iface-parity: rows=<n> want=<m> fail=<k>
# where <m> is the number of cases asked for.  Exit 0 iff the script exited 0,
# every case printed a row and no row is a FAIL.  scripts/gate.sh checks the
# summary itself as well (fail closed: a missing summary fails the gate).
#
# Status words are kept lower-case outside the rows on purpose: in the gate's
# oracle-row diff (scripts/lib/oracle-rows.sh) any hyphenated upper-case word
# is a non-PASS row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
[[ $# -ge 1 ]] && export RAGDA="$1"
list="$here/iface-import-parity/cases.txt"
cases="$(mktemp)"; out="$(mktemp)"
trap 'rm -f "$cases" "$out"' EXIT
# CUBICAL_ROOT set: the cubical cases run, and iface-import-parity.sh itself
# refuses (BAD-CASE, so this oracle fails) a root that is ~/cubical or not a
# cubical checkout.  Unset: they are left out, and said so.
if [[ -n "${CUBICAL_ROOT:-}" ]]; then
  grep -v '^\s*#' "$list" | grep -v '^\s*$' > "$cases"
else
  grep -v '^\s*#' "$list" | grep -v '^\s*$' | grep -v '^cubical:' > "$cases"
  echo "note: cubical cases skipped (CUBICAL_ROOT unset)"
fi
want=$(wc -l < "$cases")
"$here/iface-import-parity.sh" -f "$cases" > "$out" 2>&1; rc=$?
cat "$out"
rows=$(grep -cE '^(PASS|FAIL\((write|warm|importable)\)) ' "$out")
fail=$(grep -cE '^FAIL\(|^BAD-CASE ' "$out")
echo "iface-parity: rows=$rows want=$want fail=$fail"
[[ $rc == 0 && $rows == "$want" && $want -gt 0 && $fail == 0 ]]

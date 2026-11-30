#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Option handling against the reference agda 2.9.0: the gate's subset of the
# option matrix.
#
#   scripts/option-matrix-oracle.sh [path-to-ragda]
#
# Each probe in option-matrix-oracle/cases exercises one feature an option
# gates or changes (postulates, K, coinduction, sized types, REWRITE,
# irrelevance, erasure, cubical, Prop, Setω, guarded, cohesion, two-level,
# instances, termination/positivity pragmas, unsolved metas, coverage,
# exact split, injective type constructors, type-in-type, a macro reading a
# binder name, and every Agda.Builtin module).  A row runs one probe under
# options given on the command line, in the probe's own OPTIONS pragma, or
# in the OPTIONS pragma of a helper module the probe imports (which is what
# reaches the InfectiveImport/CoInfectiveImport checks); see
# option-matrix-oracle/run-one.sh.  The subset (gen-rows.sh fast, ~1800 rows):
# every probe bare, every pragma option singly in all three places over
# Plain, every infective/coinfective option on the command line over every
# probe, and the rows that were wrong accepts when the full matrix first ran:
#
#   Plain|--safe --with-K||   agda: SafeFlagPragma ("--cubical=compatible and
#       --with-K"), from Agda.Primitive's own --cubical-compatible under the
#       command line (Imports.hs:1146 applies the command line to every
#       loaded interface, the primitive modules included); ragda exited 0.
#   MacroBinder|--erased-matches||   an explicit --erased-matches implies
#       --erasure (impliedPragmaOptions, Options/Base.hs:272/385); ragda
#       counted the flag vacuous (its field's default) and exited 0.
#   Copatterns|--no-flat-split||   on the command line --no-flat-split is
#       ambiguous between the dead (2.6.3) and the live option, exit 71;
#       ragda took the live one and exited 0.
#
# The full matrix (~31k rows, every pair of infective/coinfective options)
# is scripts/option-matrix-full.sh.
#
# option-matrix-oracle/rows.tsv pins each row: spec, agda exit, ragda exit,
# and its class (match / over-reject / diff-error, see run-one.sh).  A row
# prints PASS when both exits are as pinned; PASS-IMPROVED when agda is as
# pinned and the row is now a match where it was not; else WRONG-ACCEPT
# (ragda 0, agda not), AGDA-MISMATCH (agda's exit moved: the reference or its
# primitive library is not the one the rows were recorded with), or
# REGRESSED.  Exit 1 on any row that is not PASS or PASS-IMPROVED.
#
# AGDA names the reference (default: `agda` on PATH, which under the gate is
# the cache shim); JOBS the parallelism (default 4).
#
# Re-record the rows after a change that is meant to move them:
#   RECORD=1 scripts/option-matrix-oracle.sh [ragda]
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
d="$here/option-matrix-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
agda="${AGDA:-$(command -v agda)}"
rows="$d/rows.tsv"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

if [[ "${RECORD:-0}" == 1 ]]; then
  "$d/gen-rows.sh" "$d/cases" fast > "$work/specs"
else
  cut -f1 "$rows" > "$work/specs"
fi
xargs -d '\n' -P "${JOBS:-4}" -I{} "$d/run-one.sh" "$d/cases" "$agda" "$ragda" '{}' \
  < "$work/specs" > "$work/raw"
# Back to the spec each row was run from, "spec<TAB>agda-exit<TAB>ragda-exit<TAB>class".
awk -F'\t' '{ s = $1 "|" ($2 == "-" ? "" : $2) "|" ($3 == "-" ? "" : $3) "|" ($4 == "-" ? "" : $4)
              print s "\t" $5 "\t" $7 "\t" tolower($9) }' "$work/raw" > "$work/out"

if [[ "$(wc -l < "$work/out")" != "$(wc -l < "$work/specs")" ]]; then
  echo "ORACLE-INCOMPLETE: $(wc -l < "$work/out") of $(wc -l < "$work/specs") rows ran"
  exit 1
fi

if [[ "${RECORD:-0}" == 1 ]]; then
  sort "$work/out" > "$rows"
  echo "RECORDED $(wc -l < "$rows") rows to $rows"
  cut -f4 "$rows" | sort | uniq -c
  exit 0
fi

declare -A got
while IFS=$'\t' read -r spec ra rr cls; do got["$spec"]="$ra $rr $cls"; done < "$work/out"
fail=0; n=0; np=0
while IFS=$'\t' read -r spec wa wr _wc; do
  n=$((n + 1))
  name="${spec// /,}"
  read -r ra rr cls <<<"${got[$spec]:-x x missing}"
  if [[ "$cls" == missing ]]; then st=MISSING
  elif [[ "$cls" == wrong-accept ]]; then st=WRONG-ACCEPT
  elif [[ "$ra" != "$wa" ]]; then st=AGDA-MISMATCH
  elif [[ "$rr" == "$wr" ]]; then st=PASS
  elif [[ "$cls" == match ]]; then st=PASS-IMPROVED
  else st=REGRESSED
  fi
  case "$st" in PASS) np=$((np + 1)) ;; PASS-IMPROVED) ;; *) fail=1 ;; esac
  printf '%-60s agda=%s(want %s) ragda=%s(want %s) class=%-12s %s\n' \
    "$name" "$ra" "$wa" "$rr" "$wr" "$cls" "$st"
done < "$rows"
echo "option-matrix: $n rows, $np pass as pinned"
exit $fail

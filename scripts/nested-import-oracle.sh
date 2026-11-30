#!/usr/bin/env bash
# `import` inside a nested module (ConcreteToAbstract's NiceImport inside a
# `module … where`), against real `agda` 2.9.0.
#
#   scripts/nested-import-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH (the case is misnamed) is checked first and is a failure, as
# is WRONG-ACCEPT.  OVER-REJECT is reported but does not fail the suite.  The
# last column is ragda's error tag, which must be agda's for a Rej row.
#
# Helpers live in cases/NestedImport/ (Lib: D, x and an instance; Ty: just D).
#
# * What a nested import binds is bound in the *nested* module's scope and is
#   gone when it closes: L.x after N (RejNestedImportQualified), a name a
#   nested `open import` brought, even after `open N` (RejNestedImportOpened:
#   an import's open is private), and the alias itself after `open N`
#   (RejNestedImportAfterOpen: the alias is privateAccessInserted).  All
#   [NotInScope].  Inside N everything resolves (AccNestedImportInside), and
#   `open import … public` re-exports (AccNestedImportPublic).
# * The definitions stay in the signature, so instance search must filter by
#   scope (InstanceArguments.hs candidate's isNameInScope): the imported
#   instance is a candidate inside the module (AccNestedImportInstance) and
#   not after it (RejNestedImportInstance = test/Fail/Issue1913b's shape,
#   [InstanceNoCandidate]).
# * **Must-fail**, both measured on a mutant build and reverted:
#   - switching off instance search's isNameInScope filter
#     (`instance_arguments`'s `scope_in_scope` check) turns
#     RejNestedImportInstance and RejNestedImportInCone into WRONG-ACCEPTs;
#   - binding a nested `import … as L` alias with PublicAccess instead of
#     privateAccessInserted (`scope_check_import_plain`) turns
#     RejNestedImportAfterOpen, RejNestedImportInstance and
#     RejNestedImportInCone into WRONG-ACCEPTs.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/nested-import-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp -r "$cases"/. "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  find "$work" -name _build -type d -prune -exec rm -rf {} +
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" > "$work/a.out" 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" > "$work/r.out" 2>&1; r=$?
  at=$(grep -o 'error: \[[A-Za-z]*\]' "$work/a.out" | head -1)
  rt=$(grep -o 'error: \[[A-Za-z]*\]' "$work/r.out" | head -1)
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT
  fi
  printf "%-26s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %-12s %s | %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict" "$at" "$rt"
done
exit $bad

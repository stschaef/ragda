#!/usr/bin/env bash
# The options and the literate imports that kept TypeTopology (1004 literate
# LaTeX modules, library flags `--auto-inline --no-infer-absurd-clauses`) at
# the gate, against agda 2.9.0.  Acc* must exit 0 under both ragda and agda,
# Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
#   *InferAbsurd*  Coverage.hs:171 (optInferAbsurdClauses): off, a missing
#                  case with an empty telescope stays missing.
#   *AutoInline*   TypeChecking/Inlining.hs (shouldInline): Issue4702's
#                  termination shape, inlined only when the criterion holds;
#                  UsedTwice / AllUsed are the two ways it fails.
#   *LiterateImport*  an imported .lagda / .lagda.md is illiterated as the
#                  top-level file is; Rej's error is in the import's SECOND
#                  code block, so dropping later blocks is a wrong accept.
#
# Cases run from a temporary copy (agda writes _build next to them).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
cp "$here/lib-options-oracle/cases/"* "$tmp/"
bad=0
for f in "$tmp"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  (cd "$tmp" && agda --ignore-interfaces --no-default-libraries -i "$tmp" "$f" >/dev/null 2>&1); a=$?
  (cd "$tmp" && RAGDA_IFACE_DIR="$tmp/ragda-if" "$ragda" --ignore-interfaces --no-write-interfaces -i "$tmp" -i "$prim" "$f" >/dev/null 2>&1); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

#!/usr/bin/env bash
# Omissions read as information.  Upstream builds clauses, bodies or data for
# definitions that this port creates without them (projections, module
# copies, with-functions, extended lambdas, postponed definitions,
# forward-declared data and records, instances from unusual routes).  An
# analysis that reads such an absence as a fact (no occurrence = Unused =
# Nonvariant; no call = terminates; no candidate = a unique instance; no
# constructor = empty) accepts what agda rejects.  Each row puts one such
# definition under one such analysis: polarity (`f a ≡ f b` by refl),
# termination, injectivity, emptiness, eta and singleton records,
# reflection's getDefinition, instance ambiguity.  Against real agda 2.9.0.
#
#   scripts/omission-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
# Must-fail (measured, then reverted): without positivity's stand-in
# projection clause (positivity/check.rs plan_definition), RejPolProjArgRec,
# RejPolProjModRec and RejPolProjOpenWhereRec are WRONG-ACCEPT (a recursive
# function whose argument reaches the result only through a projection;
# the non-recursive RejPolProjModSq and RejPolProjLike reject either way).
# The other rows are regression guards; at 5629fcdc they found no further
# wrong accept (soundness audit 2026-10-30).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/omission-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  timeout 300 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

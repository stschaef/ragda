#!/usr/bin/env bash
# `normalise` collapses a one-atom level term: `Level l -> levelTm <$>
# normalise' l` (Reduce.hs:1390), `levelTm (Max 0 [Plus 0 a]) = a`.  A Kan
# operation builds the level line of a `transp` as `λ i → Level (Max 0 [Plus 0
# ℓ])` where the elaborator has `λ i → ℓ`; with-abstraction compares normal
# forms syntactically (`equalSy`), so uncollapsed the occurrence of a
# `rewrite`'s left-hand side was not found (1lab Homotopy.Space.Rose,
# `encode-loopˡ`).
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/normalise-level-oracle.sh [path-to-ragda]
#
# Rows:
#   AccRewriteKanTransp        the goal's `transp` is built by `List`'s Kan
#       operation, the equation's is elaborated; `g true y z = y` after it
#   RejRewriteKanTranspBranch  the same rewrite, claiming `g`'s `false` branch
#   RejRewriteKanTranspOther   the goal mentions the transport of another variable
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/normalise-level-oracle/cases"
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
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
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

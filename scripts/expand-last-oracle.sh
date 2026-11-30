#!/usr/bin/env bash
# Alias checking and `envExpandLast`: `checkDontExpandLast` (Rules/Term.hs:1924)
# switches off `ExpandLast` for an alias's top-level application only;
# `checkExpr'`'s `doExpandLast` (Rules/Term.hs:1500) restores it for every
# argument, and only `ReallyDontExpandLast` stops `tryInsertHiddenLambda`.
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# AccAliasArgHiddenLambda: `h : _; h = s ∘ s` with cubical's dependent `_∘_`:
#   `s` needs a hidden lambda against `{a : A} → (b : B a) → C a b`
#   (Cubical.Foundations.Equiv's `precomposesToId→Equiv`).  The twin at
#   04638ad1 (bit cleared around the whole alias body, insertion gated on
#   that bit) over-rejects it.
# AccAliasTopNoExpand: `k : _; k = idf` keeps `{A : Set} →`, so `k {N} z`.
#   Must-fail: checking the alias with plain `check_expr` (M4) gives 42.
# RejAliasArgTrailingImplicit / RejAliasArgTrailingImplicitFirst: an
#   argument of the alias's application is ExpandLast again, so `c` becomes
#   `c {_n}` with `_n` unsolved.  WRONG-ACCEPT on the twin (first row) and
#   with M4 plus no `doExpandLast` reset in `check_expr_cmp` (second row).
# RejAliasArgHiddenLambdaValue / RejAliasArgIllTyped /
#   RejAliasTopNoExpandUse: the inserted lambda and the kept implicit are
#   really checked.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/expand-last-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

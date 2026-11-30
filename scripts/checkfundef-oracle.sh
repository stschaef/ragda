#!/usr/bin/env bash
# Postponed function definitions (`CheckFunDef`, Rules/Def.hs:129): a where
# function whose type is a meta cannot have its patterns checked until a later
# declaration solves the meta; the definition is re-checked then.  Acc* must
# exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# AccCheckFunDefWhere: `g : _; g k = s k` with `g' : N → N; g' = g` fixing
#   the type; `f z ≡ s z` by refl (Cubical.Foundations.GroupoidLaws'
#   `lemma₁₀-back' : _`).
# RejCheckFunDefValue / RejCheckFunDefIllTyped: the late clauses are really
#   checked, and really compute.
# RejCheckFunDefNonTerminating: the late clauses are termination checked.
# *Unused: the late clauses are the only error, nothing computes with g.
#   Must-fail: the solver arm returning Ok without re-checking, with the
#   post-pass no-clauses audit also disabled, wrong-accepts both.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/checkfundef-oracle/cases"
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

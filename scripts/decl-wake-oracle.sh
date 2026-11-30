#!/usr/bin/env bash
# checkDecl's two wakeupConstraints_ (Rules/Decl.hs:232 and :236): every
# sleeping constraint not blocked on a problem is retried at the end of a
# declaration, twice.  The second round is not only for sizes: the first can
# prune a meta that a constraint retried earlier in the same round depended
# on, and that constraint is parked on its own meta, which nothing wakes.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.
#
# AccWakePrunesDependentMeta: TypeTopology Categories.Displayed.Pre's
#   `transport (λ - → _ ＝⟦ _ , - ⟧ _) (hom-is-set P _ _) inv-eq`, standalone.
#   `_y₀ Γ (lemma f) = g` cannot kill its `-` while its type mentions
#   `_Y Γ -`; the first round prunes `_Y`, the second kills `_y₀`'s `-`.
#   With one round: UnsolvedConstraints (42).
# RejWakeNeutralConstArg: the same with a closed `e` for `lemma f`: the
#   argument has no variable to prune by, and agda leaves it unsolved too.
# RejWakeSwappedEnds: the conclusion's ends swapped.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/decl-wake-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

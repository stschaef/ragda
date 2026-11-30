#!/usr/bin/env bash
# End-of-declaration constraint waking (`wakeupConstraints_`,
# `Constraints.hs:255`, run by `checkDecl` before freezing,
# `Rules/Decl.hs:232`) and the inverse a BUILTIN-bound function keeps
# (`primInv`, `Rules/Builtin.hs:819-828`; `defInverse`, `Monad/Base.hs:3861`).
# `wakeupConstraints_` wakes every sleeping constraint whose blocker names no
# problem, even if it still names an unsolved meta; this port only drained
# the awake queue, so Cubical.Data.Nat.Properties' `inj-m+` stayed
# UnsolvedConstraints (`_m + n = m + n`, which agda solves on the retry by
# useInjectivity on `_+_`).
#
#   scripts/wakeup-oracle.sh
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A row whose first line is
# `-- ragda-error: Tag` must also make ragda print `[Tag]`.
#
#   AccWakeInjPlus      -- the library's inj-m+, builtin _+_ (needs both).
#   AccWakeInjUserPlus  -- user-defined _+_ (needs the wake only).
#   RejWakeInjSwapped   -- the false twin: the woken constraint is
#                          `_m + l = m + n`, false once _+_ is inverted.
#   AccPropNoUnfold     -- Succeed/Issue4122: `unfoldDefinitionStep` does not
#                          unfold a definition whose type is in Prop
#                          (`prp == Right True`, Reduce.hs:741).  Ported with
#                          the wake, which exposed it: Succeed/Issue4120 went
#                          0 -> 86 (reduction budget) when its constraint was
#                          retried.  Without the guard (the branch point's
#                          binary): OVER-REJECT (86).
#   RejPropNoUnfold     -- its twin, ill-typed past the loop.
#
# Must-fail evidence (env-gated mutants, built, run and reverted):
#   no end-of-declaration wake and no primInv (the branch point's binary)
#        -> all three rows exit 86: both Acc rows OVER-REJECT;
#   woken constraints discarded instead of solved
#        -> AccWakeInjPlus, AccWakeInjUserPlus OVER-REJECT (86);
#   primInv not read by functionInverse
#        -> AccWakeInjPlus OVER-REJECT (86), the other two PASS.
#   No WRONG-ACCEPT mutant was found: comparing only the first argument
#   when inverting still rejects RejWakeInjSwapped, because solving _m
#   re-wakes the sibling constraint, which is then compared unblocked.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/wakeup-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=10G -- timeout 120 agda "$@"
}
run_ragda() {
  systemd-run --user --scope --slice=ragda.slice -q -p CPUWeight=50 -p MemoryMax=4G -- timeout 60 "$ragda" "$@"
}
for f in "$work"/Acc*.agda "$work"/Rej*.agda "$work"/Fail*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  run_agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  out="$(run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  tag="$(sed -n '1s/^-- ragda-error: *//p' "$f")"
  if [ $stale -eq 1 ]; then
    if [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1; else verdict=PASS-AGDA-STALE; fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  if [ "$rv" = no ] && [ -n "$tag" ] && ! grep -qF "[$tag]" <<<"$out"; then
    verdict="$verdict WRONG-TAG(want $tag)"; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

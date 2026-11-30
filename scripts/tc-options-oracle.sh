#!/usr/bin/env bash
# Pragma options that bound a search or a shortcut in the type checker:
# --instance-search-depth, --inversion-max-depth, --syntactic-equality[=N] and
# --no-syntactic-equality.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A Rej row with a `-- tag: X` line must
# also print `error: [X]` under BOTH.
#
# The depth rows come in pairs one unit apart, at agda's own threshold, so an
# off-by-one in either direction fails a row.
#
# --instance-search-depth (InstanceArguments.hs:926-931, checkDepth): the goal
# needs depth 6.
#   AccInstanceDepth6, RejInstanceDepth5
# ragda ignored the option, and its depth counter never grew past 1: the
# sub-goals of a candidate are FindInstance constraints made at depth d+1 and
# solved later, and a constraint was re-entered with the solver's depth, not
# its closure's (enterClosure restores the whole TCEnv, Monad/Closure.hs:14).
#
# --inversion-max-depth (Injectivity.hs:339-351): depth = max (number of
# active problems) (nested inversions).
#   AccInversionDepth4, RejInversionDepth3        -- four nested inversions
#   AccInversionOneDepth1, RejInversionOneDepth0  -- one inversion
#   AccInversionIn{Modules,Where,Mutual}Depth1    -- upstream has at most one
#     active problem there; ragda also counted the problem it opens per
#     declaration, so the same inversion needed depth 6 at top level and more
#     inside a module or a where block.
#
# --syntactic-equality / --no-syntactic-equality (SyntacticEquality.hs:72-89):
# the shortcut is an optimisation, so the rows pin only that a file is judged
# the same with any amount of fuel.
#   AccNoSyntacticEquality, AccSyntacticEqualityFuel{1,3},
#   AccSyntacticEqualityUnlimited, RejUnequal*
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/tc-options-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  # A file that is not a row (Acc*/Rej*/Opt*) is a helper module the rows
  # import; it is copied into the work directory but not run.
  case "$n" in Acc*) want=ok ;; Opt*) want=refused ;; Rej*) want=no ;; *) continue ;; esac
  tag="$(sed -n 's/^-- tag: \([A-Za-z.]*\)$/\1/p' "$f" | head -1)"
  aout="$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -p RuntimeMaxSec=60 \
    agda --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" "$f" 2>&1)"; a=$?
  rout="$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -p RuntimeMaxSec=60 \
    "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  atag=1; rtag=1
  if [ -n "$tag" ]; then
    grep -qF "error: [$tag]" <<<"$aout" || atag=0
    grep -qF "error: [$tag]" <<<"$rout" || rtag=0
  fi
  if [ "$want" = refused ]; then
    if [ "$av" != no ] || [ $atag -eq 0 ]; then verdict=AGDA-MISMATCH; bad=1
    elif [ $r -eq 86 ]; then verdict=PASS
    elif [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1
    else verdict=WRONG-REASON; bad=1
    fi
  elif [ "$av" != "$want" ] || [ $atag -eq 0 ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $rtag -eq 1 ]; then verdict=PASS
  elif [ "$rv" = "$want" ]; then verdict=WRONG-REASON; bad=1
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-34s want=%-7s agda=%-2s (%3s) ragda=%-2s (%3s) %-30s %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "${tag:--}" "$verdict"
done
exit $bad

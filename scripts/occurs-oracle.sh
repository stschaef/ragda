#!/usr/bin/env bash
# The occurs check (`MetaVars/Occurs.hs`): where it reduces, where it is
# rigid, and where it raises `MetaCannotDependOn`.
#
#   AccOccIrrLamReduce / RejOccIrrLamRigid: `underBinder` (`Occurs.hs:420`)
#   records a binder's modality for the bound variable only; the body of
#   `λ .x → u` stays a relevant position, reduced under YesUnfold and
#   strongly rigid.  Rej's tag is `[MetaCannotDependOn]` under both.
#
# Must-fail (throwaway builds, reverted):
#   * composing the binder's modality into the body again (the old port)
#     -> AccOccIrrLamReduce OVER-REJECT (42, [UnsolvedConstraints]) and
#     RejOccIrrLamRigid TAG-MISMATCH ([UnsolvedConstraints]).
#   * `variable_check` allowing every variable: still rejected, by
#     `assign`'s `fvs ⊆ boundVars` test (MetaVars.hs:1092), the second
#     guard.  With that test dropped too -> RejOccIrrLamRigid WRONG-ACCEPT
#     (exit 0, `_F := c (λ .y → x)` ill-scoped).
#
#   AccOccUnfoldShared / RejOccUnfoldShared: the YesUnfold pass meets one
#   handle under two contexts (`f a x` at the top and under `λ z`), and the
#   solution's normal form is built from the walk's reducts.  Must-fail:
#   keying the walk's reduct cache and `normalise`'s memo on a `Def`'s head
#   instead of the handle -> RejOccUnfoldShared WRONG-ACCEPT (exit 0: `f x a`
#   took `f a x`'s reduct `a`).
#
# Acc*/Rej* must exit 0 / non-zero under both ragda and agda 2.9.0;
# AGDA-MISMATCH is reported first.  For a Rej row the error tags are shown
# and a tag mismatch is TAG-MISMATCH.
#
# Run under ragda.slice, e.g.
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/occurs-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/occurs-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
tag() { grep -o 'error: \[[^]]*\]' <<<"$1" | head -1 | sed 's/error: //'; }
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ao="$(agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" 2>&1)"; a=$?
  ro="$("$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  at="$(tag "$ao")"; rt="$(tag "$ro")"
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ "$want" = no ] && [ -n "$at" ] && [ "$at" != "$rt" ]; then verdict=TAG-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s) %-22s %-22s %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "${at:--}" "${rt:--}" "$verdict"
done
exit $bad

#!/usr/bin/env bash
# A partially applied function whose case tree reaches `Done` reduces to a
# lambda over its missing arguments (`CompiledClause/Match.hs:86-87`:
# `| m < n -> yes $ applySubst (toSubst es) $ foldr lam t (drop m xs)`).
# This port used to leave it stuck (`Underapplied`), so the cubical library's
# `refl {x = x} _ = x` stayed `refl {A} {x}` where agda has `λ _ → x`, and
# `Cubical.Data.Nat.Properties`' `minSuc` (a `with` over a goal that unfolds
# to `(b , refl)`) failed [UnequalTerms].
#
#   scripts/partial-done-oracle.sh
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A row whose first line is
# `-- ragda-error: Tag` must also make ragda print `[Tag]`.
#
#   AccPartialDoneWith    -- the minSuc shape, standalone.
#   AccPartialDoneTwoArgs -- the partial application has two arguments before
#                            the missing one; the lambda's body is the second.
#   RejPartialDoneWith    -- AccPartialDoneWith's false twin.
#   AccPartialDoneRecordCopy -- the exception: a data/record type *copy* has
#                            no compiled clauses upstream and reduces through
#                            `appDefE''` (Reduce.hs:1024), where an
#                            underapplied clause does not reduce.  Giving the
#                            copy the lambda too -> OVER-REJECT (86, the
#                            `checkParameters` refusal); measured before the
#                            guard was added.
#
# Conversion eta-expands at Pi and PathP types, so the lambda is only seen
# by syntactic consumers of a normal form (with-abstraction here); a wrong
# lambda leads to a rejection, not an acceptance.  So the must-fails turn
# Acc rows into OVER-REJECT (env-gated mutants, built, run and reverted):
#   Done with too few arguments stuck again (the old behaviour)
#        -> AccPartialDoneWith, AccPartialDoneTwoArgs OVER-REJECT [UnequalTerms];
#   toSubst without the `reverse` (arguments substituted in the wrong order)
#        -> AccPartialDoneWith, AccPartialDoneTwoArgs OVER-REJECT (42), and
#           RejPartialDoneWith loses its [UnequalTerms] tag.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/partial-done-oracle/cases"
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

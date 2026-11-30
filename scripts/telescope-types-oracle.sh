#!/usr/bin/env bash
# The binder types of a module telescope are checked as types
# (`checkTelescope o = checkTelescope' (LamNotPi o)`, Rules/Term.hs:282, and
# `modEnv (LamNotPi _) = workOnTypes`, :375), so `unfoldInlined` leaves them
# alone ("Don't inline in types").  A copy made by a module application is
# `funInline`: unfolded in a telescope, `ty A` there is `P.ty pars A` while
# `ty X` in a type signature is the copy, and --lossy-unification's
# first-order shortcut (`(Def f es, Def f' es') | f == f'`) does not fire.
#
#   AccLossyCopyTel    anonymous module, `(φ : F (ty A))`; `use φ` needs
#                      `ty ?X = ty A` solved as `?X := A`.
#   AccLossyCopyNamed  the same in a named module.
#   RejCopyTelNoLossy  the same program without --lossy-unification: agda
#                      leaves the meta unsolved, and so must ragda.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both; AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/telescope-types-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -- \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-22s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

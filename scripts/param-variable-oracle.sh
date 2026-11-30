#!/usr/bin/env bash
# `variable` declarations inside a parameterised module: `addConstant`'s
# `abstract tel` on a `GeneralizableVar` (`abstract tel (SomeGeneralizableArgs
# n) = SomeGeneralizableArgs (size tel + n)`, Substitute.hs:686), its `apply`
# (`n - length args`, :307) through `createGenValue`'s `instantiateDef`
# (Generalize.hs:875) and through module-application copies (Signature.hs:756).
#
#   scripts/param-variable-oracle.sh
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A row whose first line is
# `-- ragda-error: Tag` must also make ragda print `[Tag]`.
#
# A wrong accept here is a generalised variable at the wrong type: the
# module parameters are de Bruijn variables, and applying the wrong ones
# (or none) retypes the variable silently.
#
# Must-fail evidence (env-gated mutants, built, run and reverted):
#   createGenValue does not apply the module parameters back off
#        -> RejVarInsideWrongParam WRONG-ACCEPT; AccVarInside,
#           AccVarDependsInside OVER-REJECT;
#   createGenValue applies them in reverse order
#        -> RejVarInsideWrongParam WRONG-ACCEPT; AccVarInside OVER-REJECT;
#   checkGeneralize's nGen without `size tel`
#        -> every Acc row OVER-REJECT;
#   the module-application copy does not subtract the argument count
#        -> AccVarCopy OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/param-variable-oracle/cases"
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

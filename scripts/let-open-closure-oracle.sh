#!/usr/bin/env bash
# envAnonymousModules (withAnonymousModule, Rules/Term.hs:2108) is part of the
# TCEnv a closure stores.  A pattern lambda under `let open R r`, postponed
# until its domain is known and resumed outside the let, must still apply the
# copies to `r` (getAnonymousVariables, Monad/Env.hs:39).  ragda's closures did
# not carry it: wrong reject (1lab 1Lab.Reflection.Induction,
# InstanceNoCandidate).  Acc* must exit 0 under ragda and agda 2.9.0, Rej*
# non-zero under both; AGDA-MISMATCH first.  Must-fail: the pre-fix twin
# (closure without the list) OVER-REJECTs both Acc rows; the Rej row pins
# which context variable the copy is applied to.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/let-open-closure-oracle/cases"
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

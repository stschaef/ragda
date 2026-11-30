#!/usr/bin/env bash
# Lambda binders with patterns: `λ (a , b) → e`.
#
# Scope (`ConcreteToAbstract.hs:1238-1259`): a pattern binder gets an inserted
# name and its pattern's variables are *bound* (`bindVarsToBind`).  Type
# checking (`Rules/Term.hs:446` `addTypedPatterns`): after the binder is in the
# context, its pattern is a `let` pattern binding of the bound variable.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH (the case is wrong) is reported first.  The ≡-by-refl rows pin
# which component each pattern variable is bound to: a binder that bound `b`
# to the first component, or the second binder's pattern to the first
# binder's value, turns a Rej row into WRONG-ACCEPT.
#
# *ModulePattern* (ccl census 2026-10-29, Cubical.Algebra.AbGroup.Base): the
# same binders in a module telescope, and in a *generalising* one, where
# generalizeTelescope carries the telescope's let bindings across the
# re-binding (Generalize.hs letbinds', #3470).  Must-fail evidence (a
# throwaway build, reverted): generalize.rs telescope_let_bindings not
# raising a let past the binders after it -> RejModulePatternGenLater
# WRONG-ACCEPT, AccModulePatternGen{,Later} OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lambda-pattern-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -p RuntimeMaxSec=60 \
    agda --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -p RuntimeMaxSec=60 \
    "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

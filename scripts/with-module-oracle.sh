#!/usr/bin/env bash
# Names from a parameterised module used inside a with-function's clauses.
# Upstream enters each with-function clause under `paramSub = patSub ∘
# weakSub ∘ withSub` from the parent clause's checkpoint (Rules/LHS.hs:680);
# rules::lhs::with_lhs_context does the same from ColdEnv::with_parent.
# Acc* must exit 0 under ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
#
# Rej{With,NestedWith,Rewrite}WhereModuleParam: live wrong accepts at
#   aa760acd and main 44f31869.  Under the clause's `where`, `X` (= a) was
#   applied to the wrong variables and came out as `b`, so `X ≡ b` checked
#   by refl.  Replacing paramSub with the identity makes the plain row
#   WRONG-ACCEPT again.
# Acc*ModuleParam: the same programs with `X ≡ a`; OVER-REJECT before
#   df7177b3.  AccWithWhereNoModuleName: parameters alone.
# {Acc,Rej}WithWhere{PatWild,Generalized,WildRefined}: a where block whose
#   module telescope has an unnamed slot (a `_` pattern, a generalised
#   variable), which rules::def::context_names_for_with names with a fresh
#   NameId.  Compacting the named ids to the front instead (dropping the
#   unnamed slot's position) turns both Rej rows WRONG-ACCEPT and all three
#   Acc rows OVER-REJECT.  {Acc,Rej}*UnderscoreParam, *AnonModuleSet: `_`
#   and anonymous-module parameters (already named by the scope checker).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/with-module-oracle/cases"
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
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

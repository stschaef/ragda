#!/usr/bin/env bash
# Library idioms.  The gate checks Agda's own test suites and a cubical
# sample; cc4c7221 broke record expressions after a renaming import, which
# took out most of agda-categories, and nothing in the gate noticed.  This is
# a small self-contained library (cases/Smoke/, nothing outside the repo) in
# the shape real ones have, and rows that compute through it:
#
#   Smoke.Base        a prelude of re-exports under new spellings, Setoid
#   Smoke.Category    agda-categories' Category, Equiv, HomReasoning, op
#   Smoke.Morphism    a module over a category; renaming imports, then record
#                     expressions (the idiom cc4c7221 broke)
#   Smoke.Functor     private module aliases, composition, pattern lambdas
#   Smoke.Instances   superclass instance fields, `open R {{...}}`, instances
#                     with instance arguments, FROMNAT, do-notation
#   Smoke.With        with, `with … in`, rewrite, `using`, telescope lets,
#                     pattern lets, where-modules
#   Smoke.Generalize  generalised levels, types and indices; data and record
#                     telescopes
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  Each Acc row closes equations by refl
# on values computed through the library and has a *WrongValue twin, so a
# library module that checks but computes wrongly is a wrong ACCEPT there.
#
# Fail closed: every row must run and all eight Smoke modules must be there
# (each is imported by an Acc row), or the oracle fails.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lib-smoke-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
want_rows=18
want_helpers=8
bad=0
rows=0
if [ ! -x "$ragda" ]; then echo "NO-RAGDA: $ragda is not an executable"; exit 1; fi
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  [ -e "$f" ] || continue
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  rows=$((rows + 1))
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
helpers=0
for f in "$cases"/Smoke/*.agda; do [ -e "$f" ] && helpers=$((helpers + 1)); done
if [ $rows -ne $want_rows ]; then echo "ROWS-MISSING: $rows of $want_rows rows ran"; bad=1; fi
if [ $helpers -ne $want_helpers ]; then echo "HELPERS-MISSING: $helpers of $want_helpers Smoke modules found"; bad=1; fi
exit $bad

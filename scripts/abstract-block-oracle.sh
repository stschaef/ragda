#!/usr/bin/env bash
# `abstract` blocks (TypeChecking/Opacity.hs isAccessibleDef,
# Monad/Signature.hs getConstInfo / alwaysMakeAbstract, Rules/Decl.hs
# checkMaybeAbstractly / checkTypeSignature' / whenAbstractFreezeMetasAfter).
#
# Abstraction is about what is NOT allowed to unfold, so the Rej* rows are the
# soundness half: each is a program `agda` 2.9.0 rejects that a "just unfold
# it" port would accept -- a refl proof of an abstract body outside its block
# (value, type, polarity of an unused argument, eta of an abstract record,
# a with-function, a where-block, a module-application copy, a sibling
# module), a split / absurd pattern / constructor use on a hidden data type,
# a positivity proof through a hidden identity function, an abstract type
# signature whose meta the body would solve, and a type signature *inside*
# the block that needs a sibling's body (issue #418: signatures are checked
# in ConcreteMode).  Every Rej row has an Acc twin that does the same thing
# where it is allowed.
#
# The *Import* rows run the same programs as a module of the import cone
# (helpers under cases/AbsImp/), where ragda checks declarations through its
# own walk rather than `checkSection`.  That walk used to give them no current
# module, so an imported module's abstract block could not unfold its own
# definitions (Cubical.Structures.Pointed's pointed-sip⁻-refl: exit 0 as the
# main module, 86 when imported).  AccImport* are the must-fail for dropping
# `withCurrentModule` there (OVER-REJECT); RejImport* for answering it with
# "ignore abstraction in imports" (WRONG-ACCEPT).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/abstract-block-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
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

#!/usr/bin/env bash
# Wrong accepts found by the 2026-10-20 soundness-leads hunt.  Acc* must exit
# 0 under both ragda and agda 2.9.0, Rej* non-zero under both, and
# AGDA-MISMATCH is reported first.
#
# RejStrayIndent*: a line indented between two layout columns.  Upstream's
# `close ::= vclose | error {% popBlock }` closes the module body there, and
# Happy then rejects because `File` is not followed by EOF.  ragda's
# `module_parser` never checked for EOF, so everything after the stray line
# was silently dropped, including the ill-typed `x = Set`.
#
# RejSolutionSortDependentPi: `_A : Set := (n : Nat) → Set (f n)`, whose sort
# upstream is Setω.  `check_solution_sort` skipped `checkSolutionSort`
# (MetaVars.hs:901) whenever `sort_of` had no answer; it now postpones.
# AccSolutionSortFun is the non-dependent control.
#
# RejErased*: `@0`/`@erased` without `--erasure`.  `checkAttributes`
# (ConcreteToAbstract.hs:4177, run by Imports.hs:1401 over the parser's
# srcAttributes) was never ported, so every site — function domain,
# constructor argument, implicit, module parameter, imported module — was
# exit 0.  AccPlentyAttribute: `@ω`/`@irr` need no flag.
#
# RejOpenInstanceLoop: under --allow-unsolved-metas, an instance meta this
# port leaves open and agda solves to `f x`.  The termination checker's
# `ExtractCalls Term` MetaV arm returned `empty`, dropping the call agda sees;
# it now gives up (86).
#
# {Acc,Rej}OpenMeta*: the refinement that wins back the --allow-unsolved-metas
# Succeed cases.  `rec_check::recursive` may read an open meta as mentioning
# nothing (SCC computation only) under `OpenMetaGate`; the argument is in its
# comment.  AccOpenMetaNoRec / AccOpenMetaHoleNoRec are what it is for.
# RejOpenMetaBesideLoop: a real loop beside the hole.  RejOpenMetaSolvedByMember
# and RejOpenMetaWhereCopy: the meta's solution names a block member (directly,
# or through a where-level module-application copy) — solved here as there.
# RejOpenMetaInstanceElsewhere: an instance meta whose *type* mentions an
# ordinary meta; agda's candidate solves it to `f x`, this port resolved it
# differently and left the ordinary meta open.  Must-fail, both measured:
# dropping the gate's (G4) "no solved instance reaches an open meta" turns
# RejOpenInstanceLoop and RejOpenMetaInstanceElsewhere into WRONG-ACCEPT, and
# so does making term_check's MetaV arm `return empty` again.  Gates (G1)-(G3),
# (M3) are defensive and have no witness row: a live constraint is already a
# rejection in rules::decl, and no relevant-vs-irrelevant shape was found.
#
# AccPruneNoAbsStrengthen: test/Succeed/Issue4005. It was a KNOWN_OVER_REJECT until the
# scratch-reclamation merge (72e7a72e) made it pass; formerly it was the one
# which
# panicked (134) in occurs::killed_type — a NoAbs codomain was built without
# `mkAbs`'s strengthening.  It is still 86 for an unrelated reason; a known row
# must be exactly 86 (the inherited verdict name TRANSLATION-DID-NOT-FIRE then
# means "not 86", i.e. the panic is back).  Overlap1 had the same panic.
#
# Known divergence, no row (agda bug): an abstract record copied with
# `module M = R` inside its own abstract block, then `M.f g = A` there, is
# agda 2.9.0 exit 120 (`__IMPOSSIBLE__`, Rules/LHS.hs:2082 checkParameters);
# ragda accepts it.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/soundness-leads-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  # A known row must be refused by the AUDIT (86), not by the termination
  # checker (42).  86 means the constructor translation made the recursion
  # guarded and only the Record gate is left; 42 means the translation did not
  # fire.  Exit-code *class* alone ("no") cannot tell them apart.
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ $known -eq 1 ]; then verdict=TRANSLATION-DID-NOT-FIRE; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

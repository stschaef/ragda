#!/usr/bin/env bash
# Module application, section copies and declarations under binders
# (Monad/Signature.hs applySection/copyDef', Rules/Record.hs checkRecDef's
# record-module context, Rules/Term.hs checkLetBinding's LetApply).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A wrong copy usually still
# typechecks, so the semantic rows are `T true = Unit / T false = Empty`
# twins: a copy applied to the wrong parameter, a copy that reduces
# differently from its original, or a record-body definition that reads the
# wrong field turns a Rej* row into WRONG-ACCEPT.
#
# Rows:
# * {Acc,Rej}InstCopy{Copattern,Use}, RejInstCopyWrongHiding: copyDef's
#   isVar0 disjunct (issue #1413); `open R {{...}}` copies are projections.
#   {Acc,Rej}OpenVarRec: its other shape, `open R r` with r the innermost
#   module parameter.
# * RejPostfixInstBraces: `f ⦃ .x ⦄ = …` is not a projection pattern
#   (issue #3289).  It exited 0 at 35558e3.
# * {Acc,Rej}RecBody{Def,Params}: definitions after the last field.
# * {Acc,Rej}LetOpenTwoVars, {Acc,Rej}LetModuleNested: let module
#   application and withAnonymousModule.
# * RejLetOpenLoop, RejLetDataLoop, RejTopOpenLoop: a copy whose clause
#   hides a call (Fail/Issue7751's shape).  RejCopyDataNonPos: a copied
#   datatype used non-positively.  {Acc,Rej}CopyPartial: a partial module
#   application must reduce exactly as the original does.
# * {Acc,Rej}CopyDataInParam*, {Acc,Rej}CopyRecInParam*,
#   {Acc,Rej}CopyDataNested: a data/record *copy* used from inside a
#   parameterised module, i.e. instantiateDef on a Defn with a
#   dataClause/recClause (Substitute.hs Apply Defn).  Exit 86 before
#   b903c1bc.  Must-fail: leaving the clause unapplied, or applying it with
#   liftS 0 (the Nested row), turns the Acc rows into OVER-REJECT through
#   instantiate_def's clause/type consistency check.
# * {Acc,Rej}QuoteDataParsInParam: getDefinition inside the data type's own
#   parameterised module quotes the instantiated dataPars; quote_definition
#   subtracted the module parameters a second time (a wrong accept).
# * {Acc,Rej}SectionArgEta: the module arguments get instantiateFull's
#   etaOnce (Rules/Decl.hs:1100): `M fe` with `fe : {A : Set} → A → A` is
#   elaborated `λ {A} → fe {_}` and stored as `fe`; getDefinition of the
#   copy shows which.  Without it Acc was OVER-REJECT and Rej WRONG-ACCEPT
#   (measured at bbe4e903).
# * {Acc,Rej}Refl*: the reflection readers of parameter counts under module
#   parameters (getType of a constructor/projection, getDefinition's
#   dataPars, quoteTerm's argument lists), inside `module M (A) (a)`, nested
#   `O (A) / M (a)`, and from top level; Acc = agda's value, Rej = value+1.
#   ReflKit.agda holds their macros and is not itself a row.
#
# Prelude0.agda is imported by the rows and is not itself a row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/module-app-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
agda_run() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
  else
    agda "$@"
  fi
}
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  agda_run --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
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

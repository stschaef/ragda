#!/usr/bin/env bash
# Warnings that used to be refusals: each construct below is a benign warning
# in agda 2.9.0 (exit 0), and ragda used to refuse the file (exit 86) because
# it could not raise the warning.  Raising it turns a refusal into an accept,
# so every Acc row has Rej twins that pin what the warning must NOT excuse.
# Acc* must exit 0 under both, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.  The warning *text* is scripts/warn-text-oracle.sh's.
#
# * COMPILE outside the definition's module (UselessPragma,
#   Rules/Decl.hs:817): AccCompileElsewhere; the check goes on
#   (RejCompileElsewhereThenError); a pragma on a variable is no such warning
#   (RejCompileUnknownDefinition).
# * INLINE on a data constructor (UselessPragma, Rules/Decl.hs:848):
#   AccInlineConstructor; RejInlineConstructorThenError; a name not in scope
#   is the scope checker's warning and exits 0 too (AccInlineNotInScope).
# * BUILTIN ZERO/SUC (OldBuiltin, Rules/Builtin.hs:905): AccOldBuiltin pins
#   by refl that the literal is NATURAL's; they bind nothing themselves
#   (RejOldBuiltinBindsNothing), and the literal's value is not changed
#   (RejOldBuiltinWrongLiteral).
# * Record fields (orderFields, Records.hs:63): a duplicate keeps the FIRST
#   assignment and drops the rest unchecked (AccDuplicateFieldSecondDropped,
#   by refl; RejDuplicateFieldFirstKept; RejDuplicateFieldFirstIllTyped;
#   RejUpdateDuplicateFirstKept); an alien field is dropped
#   (AccAlienFieldDropped, by refl) and stands in for nothing
#   (RejAlienFieldMissingReal), while the real fields are still checked
#   (RejAlienFieldRealIllTyped, RejUpdateAlienRealIllTyped).
# * `as` followed by a qualified name (IllformedAsClause,
#   ConcreteToAbstract.hs:2101): the clause is discarded (AccIllformedAs) and
#   binds nothing (RejIllformedAsNotBound).
# * OVERLAPS outside the instance's module (UselessPragma, Rules/Decl.hs:853):
#   no overlap mode is set, so the instances stay ambiguous
#   (RejOverlapOtherModuleIgnored; AccOverlapOwnModule is the twin).
# * TERMINATING / NON_COVERING before no function
#   (Invalid{Termination,Coverage}CheckPragma, the nicifier):
#   AccDanglingCheckPragmas; such a pragma excuses no later function
#   (RejDanglingNonCoveringExcusesNothing), while one that IS attached does
#   (AccNonCoveringAttached).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/warn-accept-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i . "$f" ) >/dev/null 2>&1; a=$?
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" ) >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-40s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

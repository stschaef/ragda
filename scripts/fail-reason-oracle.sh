#!/usr/bin/env bash
# Fail cases that ragda rejected for the wrong reason, and the checks ported to
# give agda's reason instead.
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A Rej row with a `-- tag: X` line must
# also print `error: [X]` under BOTH: rejecting for the wrong reason is
# WRONG-REASON.  An `Opt*` row must be rejected by agda with its tag and
# *refused* (exit 86) by ragda: the option it needs is out of this port's scope,
# and the row pins that ragda does not invent a reason for it.
#
# MissingTypeSignature.{Data,Record} (ConcreteToAbstract.hs:2559-2561,
# retrieveDataOrRecName): a `data`/`record` definition whose name is not a
# signature declared before it.  ragda reported NotInScope.
#   RejDataNoSignature, RejRecordNoSignature    -- Issue477, Issue477b
#   RejDataNameIsModuleParam                     -- Issue2576MissingData
#   RejDataNameIsConstructor                     -- the `DefinedName` filter:
#                                                   a constructor's name is not
#                                                   a signature either
#   AccDataWithSignature                         -- the twin
#
# --local-rewriting (Interaction/Options/Base.hs:1702): the option was missing
# from the driver's table, so `@rewrite` binders under it were rejected as
# AttributeKindNotEnabled ("use --local-rewriting to enable them").
#   OptLocalRewritingRefused  -- agda: its own error; ragda: refused (86)
#   RejRewriteAttrWithoutOption -- the real AttributeKindNotEnabled is kept
#
# `open M` resolves M *before* opening it (checkOpen, ConcreteToAbstract.hs:
# 413-415; the let form at :1803-1804).  ragda opened first, so a sub-module
# named like its parent (`module A where data A ...`) was already in scope and
# `A` came out AmbiguousModule.
#   AccOpenNestedSameName, AccLetOpenNestedSameName -- the over-rejects
#   RejConstructorFromClosedModule  -- Issue62, now its real reason
#   RejOpenStillAmbiguous           -- a real ambiguity is still reported
#
# CopatternHeadNotProjection (ConcreteToAbstract.hs:3773-3777): a copattern
# head is resolved at every kind; in scope but not a field is this error, and
# only an unknown name is NotInScope.  ragda resolved fields only and said
# NotInScope.
#   RejCopatternHeadIsLocalVar  -- CopatternWithoutFieldName
#   AccCopatternHeadIsField     -- the twin
#
# checkConstructorApplication (Rules/Application.hs:1034-1131): a constructor
# applied at its own data type takes its parameters from the expected type,
# and only the remaining arguments are checked.  ragda always took the general
# path, which inserts the parameters as implicits, so a bad named argument was
# WrongNamedArgument rather than CannotApply.
#   RejConArgNamesNoParameter  -- Issue799a
#   AccConParamsFromTarget     -- module parameters, records, `_`/named params
#
# insImp (Rules/LHS/Implicit.hs:100-104): a hidden pattern not found in the
# hidden prefix left is WrongHidingInLHS.  ragda inserted implicits to the end
# of the prefix and let the pattern fall through.
#   RejNamedPatternsOutOfOrder  -- Issue4482
#   AccNamedPatternsInOrder     -- the twin
#   AccInstanceProjectionCopattern -- a projection is never searched for
#                                     (Implicit.hs:84-86); test/Succeed/Copatterns
#
# inferExprForWith's instantiateFull (Rules/Term.hs:1950): eta-contraction is
# etaOnce at every node, records included, so `wrap (wrapped x)` is `x`.
#   RejWithOnEtaExpandedParam  -- Issue1342b, WithOnFreeVariable
#   AccWithOnEtaExpandedLocal  -- the twin, on a clause variable
#
# Lazy constructor patterns: `.c ps` is `A.ConP` with ConPatLazy
# (applyAPattern, ConcreteToAbstract.hs:3891-3896), and a split on one is
# ForcedConstructorNotInstantiated (Rules/LHS.hs:1407-1411).  ragda dropped
# the `ps` of an applied dot pattern.
#   RejDottedConstructorSplit   -- ForcedConstructorNotInstantiated
#   AccDottedConstructorForced  -- forced by a later split, so never split on
#
# inferMissingClause (Coverage.hs:326-336, :692-727): a missing instance
# or @tactic copattern clause is inferred; with no candidate, InstanceNoCandidate.
#   RejMissingInstanceField  -- Issue2288
#
# LHS disambiguateConstructor (Rules/LHS.hs:1885-2083): a candidate's source
# constructor must be one of the canonical data type's, its copy's fixed
# parameters must equal the target's (checkConstructorParameters), and the
# survivors are deduplicated by original constructor, first without and then
# with constraints.  ragda compared the copy's data name.
#   RejConPatternCopyWrongParams  -- Issue1975, UnequalTerms
#   AccConPatternCopyRightParams  -- the twin, pinned by refl
#   RejConPatternCopiesBothFit    -- Issue4135, CantResolveOverloaded...
#   AccConPatternCopiesOneFits    -- the twin, pinned by refl
#   RejConPatternTwoOriginals     -- AmbiguousConstructor
#   RejConPatternOtherDatatype    -- ConstructorPatternInWrongDatatype
#
# `[open] import M es [as N]` (ConcreteToAbstract.hs:2096-2152): M is imported
# under a fresh name and applied by a private module macro, so the names are
# fresh copies (copyScope) at `es`.  ragda dropped `es` and opened M itself.
# FrParamMod.agda is the imported helper, not a row.
#   AccImportWithArgs            -- the copies compute at `es`, pinned by refl
#   RejImportWithArgsWrongValue  -- UnequalTerms
#   RejImportWithArgsAmbiguous   -- AmbiguousNameFromImportParameterized
#   RejImportWithArgsIllTyped    -- the arguments are checked
#
# Expression-side disambiguateConstructor (Rules/Application.hs:1144-1214)
# reads an alternative's data type off its source constructor, and
# checkArgumentsE compares a rigid target with the expected type before the
# arguments (:695-797).  ragda read the copy's own data type and refused.
#   RejConExprCopyWrongParams  -- Issue279, UnequalTerms
#   AccConExprCopyRightParams  -- the twin, pinned by refl
#   RejConExprNoTarget         -- badCon, ConstructorDoesNotTargetGivenType
#
# An imported parameterless module gets its section (seed_decls now runs
# addSection), and an application of a module with no section is refused.
#   AccApplyImportedPlainModule -- helpers FrNest.agda, FrNestMid.agda
#
# The conversion-error zipper (Conversion/Errors.hs): a failure under an
# implicit argument of a neutral is reported, once `coerce` cuts it, as the
# terms at that application (UnequalTerms); visible arguments and Pi
# domains/codomains are dropped.  failConversion against a sort
# metavariable is ShouldBeASort.
#   RejConvErrHiddenArgDomain   -- ConvErrCtxDomain shape
#   RejConvErrHiddenArgCodomain -- under ConvCod
#   RejConvErrDomainOnly        -- the twin: stays UnequalTypes
#   RejShouldBeASortMeta        -- Issue892b
#
# Musical coinduction (Rules/Builtin/Coinduction.hs, checkSharpApplication):
# `♯ e` becomes a fresh copattern definition `♭ c = e` in the current mutual
# block, whose guardedness the termination checker decides.
#   RejSharpFlatLoop, RejSharpFlatLoopArg -- `♯ ♭ x` is not productive
#   RejFlatNotStructural                  -- Issue636, `♭ x` is not smaller
#   RejFlatNotDecreasing                  -- the same, `not-d` alone: WRONG-ACCEPT
#                                            if ♭ is not a coinductive projection
#   AccSharpStream                        -- guarded corecursion, pinned by refl
#   RejImportWithArgsNoFile      -- FileNotFound before the application
#   OptApplyRefusedModule        -- Fail/Issue964: applying a module whose checking
#                                   was refused is refused (helper FrUnsolvedMetas)
#
# prePrune (Generalize.hs:531-543): a meta a generalised field depends on,
# made in a refined context, is GeneralizationPrepruneErrorRefinedContext.
#   RejPrepruneRefinedContext    -- Fail/Issue8161's shape, other index
#   AccPrepruneExtension         -- the same without the refining lambda
# Must-fail: skipping the test prints [UnsolvedConstraints] (WRONG-REASON).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/fail-reason-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  # A file that is not a row (Acc*/Rej*/Opt*) is a helper module the rows
  # import; it is copied into the work directory but not run.
  case "$n" in Acc*) want=ok ;; Opt*) want=refused ;; Rej*) want=no ;; *) continue ;; esac
  tag="$(sed -n 's/^-- tag: \([A-Za-z.]*\)$/\1/p' "$f" | head -1)"
  aout="$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -p RuntimeMaxSec=60 \
    agda --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" "$f" 2>&1)"; a=$?
  rout="$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -p RuntimeMaxSec=60 \
    "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  atag=1; rtag=1
  if [ -n "$tag" ]; then
    grep -qF "error: [$tag]" <<<"$aout" || atag=0
    grep -qF "error: [$tag]" <<<"$rout" || rtag=0
  fi
  if [ "$want" = refused ]; then
    if [ "$av" != no ] || [ $atag -eq 0 ]; then verdict=AGDA-MISMATCH; bad=1
    elif [ $r -eq 86 ]; then verdict=PASS
    elif [ "$rv" = ok ]; then verdict=WRONG-ACCEPT; bad=1
    else verdict=WRONG-REASON; bad=1
    fi
  elif [ "$av" != "$want" ] || [ $atag -eq 0 ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $rtag -eq 1 ]; then verdict=PASS
  elif [ "$rv" = "$want" ]; then verdict=WRONG-REASON; bad=1
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-34s want=%-7s agda=%-2s (%3s) ragda=%-2s (%3s) %-30s %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "${tag:--}" "$verdict"
done
exit $bad

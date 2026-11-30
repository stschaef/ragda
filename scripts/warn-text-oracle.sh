#!/usr/bin/env bash
# Warning *text* on a successful run: ragda's stdout must equal agda 2.9.0's,
# word for word, as test/Succeed's `.warn` goldens are compared
# (Utils.textDiff: `T.words t1 == T.words t2`).
#
# Every row is a file both must accept (exit 0).  A row whose file raises a
# warning pins the header (range and name), the body and the `when …` frame;
# its twin raises none and pins that ragda prints none either.  The soundness
# rule for warnings: never print one agda would not.
#
# Verdicts: PASS; AGDA-MISMATCH (agda does not exit 0: the row is wrong);
# OVER-REJECT (ragda does not exit 0); TEXT (both exit 0, outputs differ; the
# first differing words are shown).  WT*.agda are helpers, not rows.
#
# Rows:
# * OverlapNonInstance / OverlapInstance: UselessPragma raised under
#   `traceCall (CheckPragma r p)` (Rules/Decl.hs:804): the pragma's range and
#   the frame `when checking the pragma OVERLAPPING [X]` (Pretty/Call.hs:155).
# * UselessImportApplied / UsefulImportApplied: UselessImport at the whole
#   statement (ConcreteToAbstract.hs:2123, :2130 fullRange).
# * AppliedImportDeprecated / AppliedImportPlain: a WARNING_ON_IMPORT warning
#   on an applied import is at `import M` (impStm, :2131).
# * RewriteOff / RewriteOn: "Ignoring REWRITE pragma since option --rewriting
#   is off" is printed at the declaration's range (warning'_, Warnings.hs:100),
#   not at the keyword's.
# * IndexedInjectivity / IndexedInjectivityPlain: UnsupportedIndexedMatch
#   (Coverage.hs:1084) with `PrettyTCM NoLeftInv`'s reason
#   (Unify/LeftInverse.hs:74), at the range of the live CheckFunDefCall and
#   with its frame; the twin has no --cubical-compatible.  IndexedK: the
#   `Illegal` (K rule) reason.  IndexedQualified: the constructor spelled as
#   the scope has it (`Nat.suc`), in a parameterised module and a `where`.
#   IndexedMutual: a mutual block, a private module, a record module.
#   IndexedExtLam: an extended lambda (`.extendedlambda0`).  IndexedAbsurd:
#   only the split that needs injectivity warns.  IndexedOff: -WnoX.
# * ClauseAbsurdRhs / ClauseAbsurdNoRhs: AbsurdPatternRequiresAbsentRHS under
#   `CheckClause` (Rules/Def.hs:776), with the frame `when checking that the
#   clause … has type …` (Pretty/Call.hs:47): the clause printed through
#   abstractToConcrete (AbstractToConcrete.hs:1236), the type through reify.
#   ClauseRewriteNothing / ClauseRewriteApplies: RewritesNothing, the same
#   frame with `rewrite` equations, at top level and in a submodule.
# * RewriteUnboundQualified: a rule not defined in the pragma's module is
#   spelled as the scope has it (`M.rew`; `rew2` after `open N`), in the body
#   and in the CheckPragma frame.  (Twin: RewriteBound.)
# * PolaritiesTooMany / PolaritiesExact: TooManyPolarities
#   (Rules/Decl.hs:689), at the postulate, the surplus counted, no frame.
# * InstanceExplicitArg / InstanceImplicitArg: InstanceWithExplicitArg
#   (InstanceArguments.hs:1212) for a postulate (at its name, `_` included,
#   no frame) and a record constructor (at the `instance` keyword,
#   Rules/Record.hs:281, under `when checking the definition of R`,
#   Pretty/Call.hs:125).
# * PrimEraseWithoutK / PrimEraseWithK: WithoutKFlagPrimEraseEquality under
#   `CheckPrimitive` (Rules/Decl.hs:747): at the declaration's range, with
#   `when checking that the type of the primitive function x is e`
#   (Pretty/Call.hs:159).
# * RewriteLhsReduces / RewriteLhsIrreducible: RewriteLHSReduces
#   (Rewriting.hs:420) with the left-hand side and its reduct printed in the
#   rule's telescope.  RewriteConParsSpecific / RewriteConParsGeneral:
#   RewriteConstructorParametersNotGeneral (Pretty/Warning.hs:490) with the
#   constructor as the scope has it and the parameters.
# * LetEmptyBlocks / LetPlainBlocks: a warning of a `let`'s declarations
#   (the nicifier's EmptyAbstract and friends) is under `ScopeCheckExpr`
#   (ConcreteToAbstract.hs:783, :999): the frame prints the `let`, or the
#   lambda whose binder the `let` is in.
# * LetUselessPrivate: `private` on a let binding (checkLetDefInfo,
#   ConcreteToAbstract.hs:1692), under the `let`'s ScopeCheckExpr.
#   WherePrivate / WhereModulePrivate: a `private` directly in an anonymous
#   `where` is useless (#7765), one in a module inside it is not (entering a
#   module clears eCheckingWhere, :1325).
# * FaceNamedHidden / FacePlain: FaceConstraintCannotBeNamed and
#   FaceConstraintCannotBeHidden (mergeEqualPs, :3735) under ScopeCheckLHS
#   (Pretty/Call.hs:201); a lone hidden face constraint is made visible.
# * ShadowsConstructor / ShadowsNothing: PatternShadowsConstructor
#   (noShadowingOfConstructors, Rules/LHS.hs:329) under CheckLHS
#   (Pretty/Call.hs:58), the constructor as the scope spells it; not for a
#   record constructor without `pattern`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/warn-text-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
words() { sed -e "s#$cases/##g" -e "s#(\`|‛|’|‘)#'#g" -E | tr -s '[:space:]' '\n' | grep -v '^$'; }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in WT*) continue ;; esac
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
      agda --ignore-interfaces --no-write-interfaces --no-default-libraries -i . "$f" ) >"$T/a" 2>/dev/null; a=$?
  ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
      timeout 60 "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" ) >"$T/r" 2>/dev/null; r=$?
  # Both print `Checking M (path).` lines for the file and its imports
  # (chaseMsg, verbosity 1).  They are not part of a `.warn` golden (the
  # suite runs with -v0), and agda prints one again each time a module that
  # raised a warning is imported again, which ragda does not; the warning
  # text is what is compared here.
  grep -v -E '^ *Checking .*\)\.$' "$T/a" | words > "$T/aw"
  grep -v -E '^ *Checking .*\)\.$' "$T/r" | words > "$T/rw"
  if [ $a -ne 0 ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ $r -ne 0 ]; then verdict=OVER-REJECT; bad=1
  elif cmp -s "$T/aw" "$T/rw"; then verdict=PASS
  else verdict=TEXT; bad=1
  fi
  printf "%-28s agda=%3s ragda=%3s warnings=%s  %s\n" "$n" "$a" "$r" "$(grep -c 'warning: -W' "$T/a")" "$verdict"
  [ "$verdict" = TEXT ] && diff "$T/aw" "$T/rw" | head -8 | sed 's/^/    /'
done
exit $bad

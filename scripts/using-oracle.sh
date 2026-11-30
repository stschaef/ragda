#!/usr/bin/env bash
# `using p ← e` clauses (Rules/Def.hs:934 usingEqnRHS): each equation is an
# `A.LetPatBind` checked by `checkLetBindings'`, and the rest of the clause
# (further equations, `with`, `rewrite`, the `where` block, the body) is
# checked under those let-bindings.  No with-function is generated: the
# pattern must be irrefutable (variables and eta-record constructors), and
# its variables are projections of e.
#
# Values are pinned by refl, so a wrong binding is a WRONG-ACCEPT and not an
# error.  UsingBase.agda is the shared helper (not a row).  Acc* must exit 0
# under both ragda and agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is
# reported first.
#
# Rows:
# * AccUsingPair / RejUsingPairSwapped, RejUsingNeutral, RejUsingNestedValue:
#   closed and neutral values of the bound variables, nested patterns, and
#   several equations where later ones see earlier variables.
# * AccUsingDependent / RejUsingDependentType, RejUsingEmpty: later pattern
#   variables' types mention earlier ones (stdlib Data.Tree.AVL.Indexed);
#   a `using` binds and never refines.
# * RejUsingData, RejUsingSuc: a data constructor is refused, however many
#   constructors the type has (LetLHS, ShouldBeRecordPattern).
# * AccUsingWith / RejUsingWithValue, RejUsingWhereValue: `using` followed by
#   `with`, `rewrite` and `where`, and under a with-clause.
# * RejUsingNoEta, AccUsingNoEtaPattern: a record without eta is no pattern
#   unless declared `pattern`; then the pattern is translated and
#   ShouldBeEtaRecordPattern is raised (RecordPatterns.hs:91).
# * AccUsingNoEtaPatternValue / RejUsingNoEtaPatternValue,
#   RejUsingNoEtaPatternEta: the variables of such a pattern are the
#   projections of the value, in field order, and binding them gives no eta.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/using-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
agda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G agda "$@"
}
ragda_run() {
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G "$ragda" "$@"
}
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  agda_run --ignore-interfaces --no-write-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  ragda_run --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

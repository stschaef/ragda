#!/usr/bin/env bash
# The termination checker's relaxations that make it ACCEPT more, each
# checked against agda 2.9.0.  Acc* must exit 0 under both ragda and agda,
# Rej* non-zero under both, and AGDA-MISMATCH is reported first.  Fail* rows
# (if any) are upstream test/Fail cases fixed after the installed agda was
# built: ragda must reject, and the reference binary is not run on them.
#
# * tryReduceNonRecursiveClause (Termination/TermCheck.hs:1109): a call into
#   the SCC is reduced away through a clause that mentions no member of the
#   SCC (AccReduceNonRecursiveClause), never through one that could be
#   recursive (RejReduceRecursiveClause: reducing there turns a
#   non-decreasing call into a decreasing one).
# * subTerm's `equal t (DotP _ t')`: a call argument syntactically equal to a
#   dot term is that subterm (AccDotSubtermEqual, and AccDotSubtermImplicit
#   where the argument is an inserted implicit, i.e. a solved meta); an
#   argument that merely has the same shape is not (RejDotSubtermDifferent).
# * etaExpandClause (TypeChecking/Functions.hs:40): a clause whose body has
#   function type is compared as if its missing arguments were patterns
#   (AccEtaExpandClause, Succeed/Issue2376's shape); the cycle stays rejected
#   when the call does not decrease (RejEtaExpandClause), the old patterns are
#   raised past the new variables (RejEtaExpandClauseRaise), and the new
#   variables come in telescope order (RejEtaExpandClauseOrder).
# * `function`'s instantiateFull on the call's arguments (TermCheck.hs:925):
#   a solved meta nested under an inserted implicit lambda is instantiated,
#   so the argument eta-contracts to a variable (AccInstantiateFullCallArg);
#   RejInstantiateFullCallArg is the looping twin.  That `instantiateFull`
#   ends in `etaOnce` (Reduce.hs:1629): `(fst y , snd y)` contracts to `y`
#   (AccEtaContractCallArg, Cubical.Algebra.Group.Free's shape); a pair that
#   is not an eta redex does not (RejEtaContractCallArg).  Without the
#   contraction AccEtaContractCallArg is OVER-REJECT (measured on the twin).
#
# Must-fail evidence (env-gated mutants, built and reverted):
#   reduction through a recursive clause allowed -> RejReduceRecursiveClause
#                                                   WRONG-ACCEPT;
#   tryReduceNonRecursiveClause switched off     -> AccReduceNonRecursiveClause
#                                                   OVER-REJECT;
#   dot-term equality answering "equal"          -> RejDotSubtermDifferent
#                                                   WRONG-ACCEPT;
#   dot-term equality as TermId identity (the
#     previous code)                             -> AccDotSubtermImplicit
#                                                   OVER-REJECT;
#   etaExpandClause switched off                 -> AccEtaExpandClause
#                                                   OVER-REJECT;
#   old patterns not raised (`raise 0 ps`)       -> RejEtaExpandClauseRaise
#                                                   WRONG-ACCEPT;
#   new variable patterns in reverse order       -> RejEtaExpandClauseOrder
#                                                   WRONG-ACCEPT;
#   call arguments not instantiateFull'd         -> AccInstantiateFullCallArg
#                                                   OVER-REJECT.
#
# Reference agda runs under a 10G cap and ragda under 4G with a timeout, per
# the project rules.
set -uo pipefail
KNOWN_OVER_REJECT=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/term-reduce-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
run_agda() {
  if command -v systemd-run >/dev/null 2>&1; then
    systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -- agda "$@"
  else
    agda "$@"
  fi
}
run_ragda() {
  if command -v systemd-run >/dev/null 2>&1; then
    timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -- "$ragda" "$@"
  else
    timeout 60 "$ragda" "$@"
  fi
}
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  # `Fail*` rows are upstream test/Fail cases fixed after the installed agda
  # 2.9.0 was built (it accepts one and loops on the other): ragda must
  # reject, and the reference binary is not run on them.
  stale=0
  case "$n" in Acc*) want=ok ;; Fail*) want=no; stale=1 ;; *) want=no ;; esac
  rm -rf "$work/_build"
  if [ $stale -eq 1 ]; then
    a=-
  else
    run_agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  fi
  run_ragda --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ "$a" = 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ $stale -eq 1 ]; then
    if [ "$rv" = no ]; then verdict=PASS-AGDA-NOT-RUN; else verdict=WRONG-ACCEPT; bad=1; fi
  elif [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

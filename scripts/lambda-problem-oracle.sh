#!/usr/bin/env bash
# A lambda checked against a function type compares its binder's ascribed
# domain in a problem of its own, and the term is blocked on that problem
# (useTargetType, Rules/Term.hs:672-680):
#
#   (pid, argT) <- newProblem $ isTypeEqualTo typ a
#   v <- lambdaAddContext ... $ checkExpr' cmp body btyp
#   blockTermOnProblem target (Lam info $ Abs (namedArgName x) v) pid
#
# newProblem ends with solveAwakeConstraints (Constraints.hs:199-205), also
# when the binder has no ascription: the awake constraints are solved before
# the body is checked.
#
# Acc* must exit 0 under both agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH, WRONG-ACCEPT and OVER-REJECT all fail the suite.
#
#   scripts/lambda-problem-oracle.sh [path-to-ragda]
#
# Rows:
#   AccLambdaAwake          `iso f g s r` against `Iso ?A ?B` with `?A`, `?B`
#       solved late: four postponed lambdas woken together.  Each is resumed
#       at the head of the one before it; resumed after the body instead,
#       `g (f a) = a` is retried between `g`'s solution and `f`'s and
#       injectivity of `g` refutes it (cubical's Data.Fin.LehmerCode)
#   AccLambdaAwakeCubical   the same with paths
#   RejLambdaAwake          the same with a `g` that is not an inverse
#   AccLambdaDomain         an ascribed domain equal to the expected one up
#       to reduction
#   RejLambdaDomain         an ascribed domain that is another type
#   RejLambdaDomainStuck    an ascribed domain whose comparison stays blocked:
#       the lambda is blocked on it, the constraint is reported
#
# A path lambda is blocked on its endpoint comparisons the same way
# (checkPath, Rules/Term.hs:484-487: `blockTerm ty $ do equalTerm ...`):
#   AccPathBlocked          `help : (λ i → ∣ loop i ∣ₕ +ₖ (-ₖ ∣ loop i ∣ₕ)) ≡ refl`
#       with a blocked body: the body of `help` solves the blocked path as a
#       whole.  Handed the bare lambda, conversion eta-expands down to the
#       blocked body's endpoint, and the anti-unified endpoints deadlock
#       (cubical's ZCohomology.GroupStructure, rCancelₖ)
#   RejPathBlocked          the same with a body proving another equation
#   RejPathEndpoint         `λ i → true : true ≡ false`
#
# Must-fail: see the commit that adds each row.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/lambda-problem-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/Acc*.agda "$work"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

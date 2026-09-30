#!/usr/bin/env bash
# Accept/reject pairs for clauses whose patterns bind the interval variables of
# a path-typed target (`refl i = x`, `sym p i = p (~ i)`, squares, with-clauses
# under an interval copattern), checked against real `agda` 2.9.0.
#
#   scripts/path-lhs-oracle.sh [path-to-ragda]
#
# A case named `Acc*` must exit 0 under *both* binaries; a case named `Rej*`
# must exit non-zero under both.  The exit *codes* may differ (86 is always an
# acceptable rejection here); the question is what is *accepted*.
#
# # What is under test
#
# `updateProblemRest` reads `PathP A x y` as `(i : I) → A i` and binds `i` with
# an `IApplyP` carrying `x` and `y`.  Type-checking the body at `A i` says
# nothing about its endpoints, and the reducer's `IApply` rule makes `f … i0`
# reduce to `x` *before* `f` unfolds, so the only thing that makes the two
# reductions agree is `checkIApplyConfluence` (`crate::i_apply_confluence`).
# Every `Rej*` row except `RejNoCover` is a well-typed clause with a wrong
# endpoint: a build that skips that check accepts all of them, and
# `RejTrueFalse` is then a proof of `true ≡ false`.
#
# # Every `Acc*` row is an OVER-REJECT today, for a reason that is not this
#
# `pipeline.rs` refuses to certify a module importing `Agda.Primitive.Cubical`,
# so no `Acc*` case can exit 0 yet (see `scripts/partial-lhs-oracle.sh`, which
# has the same blind half).  The DISCRIMINATION section below is the half that
# works regardless: each twin differs in one place, and it checks that ragda's
# outcome differs between them.  An `Acc*` row that is "discharged but not
# certifiable" is ragda's acceptance.
#
# `RejMixed` is deliberately a *later* clause going wrong: it is refused with
# 86, not 42, because this port checks the user clauses rather than upstream's
# covering clauses and only decides the first clause (see
# `crate::i_apply_confluence`'s deviation note).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/path-lhs-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
agda="${AGDA:-agda}"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --cubical --guardedness #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

accepted() { # $1 = exit code, $2 = output file
  [[ $1 -eq 0 ]] && return 0
  # The certification refusal for an Agda.Primitive.Cubical import, and
  # nothing else, counts as ragda's acceptance: the module's own checks ran.
  grep -q "this module's own post-passes are all discharged" "$2" 2>/dev/null
}

fail=0
declare -A rcode
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  "$agda" --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  Agda_datadir="$agdarepo/src/data" "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" \
    >"$work/$stem.out" 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$(accepted $rr "$work/$stem.out" && echo ok || echo no)
  rcode[$stem]=$ok_r
  verdict=PASS
  if [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$verdict" == "WRONG-ACCEPT" || "$verdict" == "AGDA-MISMATCH" ]] && fail=1
  printf '%-16s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done

echo
lines=()
for stem in "${!rcode[@]}"; do
  case "$stem" in Acc*) ;; *) continue ;; esac
  twin="Rej${stem#Acc}"
  [[ -v "rcode[$twin]" ]] || continue
  name=${stem#Acc}
  a=${rcode[$stem]} r=${rcode[$twin]}
  if [[ "$a" == "$r" ]]; then
    lines+=("$(printf 'DISCRIMINATE %-12s %s/%s both %s  INDISTINGUISHABLE' "$name" "$stem" "$twin" "$a")")
    fail=1
  else
    lines+=("$(printf 'DISCRIMINATE %-12s %s=%s %s=%s  PASS' "$name" "$stem" "$a" "$twin" "$r")")
  fi
done
printf '%s\n' "${lines[@]}" | sort
exit $fail

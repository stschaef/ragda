#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for `primEraseEquality` (`Agda.Builtin.Equality.Erase`)
# and `primTrustMe` (`Agda.Builtin.TrustMe`), checked against real `agda`
# 2.9.0.
#
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
#     scripts/erase-equality-oracle.sh [path-to-ragda]
#
# Same contract and runner as `scripts/prim-oracle.sh`: `Acc*` must exit 0
# under both binaries, `Rej*` non-zero under both; the codes may differ.
#
# # What this oracle is about
#
# `primEraseEquality {x = u} {y = v} p` reduces to `refl u` when `u` and `v`
# normalise to the same term, and is stuck otherwise; the proof `p` is never
# read (`TypeChecking/Primitive.hs:543`, `crate::primitive::erase`).  In 2.9.0
# `primTrustMe = primEraseEquality unsafePrimTrustMe`, so the same rule is the
# whole of `primTrustMe`'s computational content.  These are classic
# wrong-accept traps, so the `Rej*` half is the point:
#
#   RejTrustMeZeroOne   -- the soundness pin: `T (isRefl (primTrustMe {0} {1}))`
#                          by `tt`.  Accepts iff primTrustMe fires at unequal
#                          endpoints.  Must-fail: make the reduction return
#                          `refl` unconditionally and this goes WRONG-ACCEPT.
#   RejTrustMeFunext    -- same, at `λ n → n + 0` vs `λ n → n`: extensionally
#                          equal, different normal forms.
#   RejTrustMeSymSym    -- test/Fail/TrustMe.agda: `sym (sym eq) ≡ eq` by refl.
#   RejEraseIsNotId     -- stuck is not "returns the proof": `primEraseEquality
#                          p ≡ p` at unequal endpoints is UnequalTerms.
#   RejSafeWithoutKErase -- [SafeFlagWithoutKFlagPrimEraseEquality].
#   RejSafeWithoutKImportErase, RejSafeTrustMe -- [CoInfectiveImport]; ragda
#                          refuses these (86) in `crate::imports`.
#
# The `Acc*` half pins the other direction: `AccTrustMeOnePlusOne` is
# `RejTrustMeZeroOne` with endpoints that share a normal form (so "never
# reduce" fails here), `AccEraseEqualEnds` shows the proof is not inspected,
# `AccEraseMonoEq` exercises the dynamic arity (`1 + size eqTel` = 4 for a
# Set-monomorphic BUILTIN EQUALITY), `AccWithoutKErase` is the benign half of
# the without-K warning and `AccSafeImportErase` a --safe user of Erase.agda.
#
# A RAGDA-FAIL here, and in particular any `Rej*` one, is a regression.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/erase-equality-oracle"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

export Agda_datadir="$agda_repo/src/data"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

fail=0
for d in "$src"/cases/*/; do
  stem="$(basename "$d")"
  case_dir="$work/$stem"
  mkdir -p "$case_dir"
  cp "$d"*.agda "$case_dir/"

  entry="$case_dir/$stem.agda"
  if [[ ! -f "$entry" ]]; then
    printf '%-22s NO-ENTRY (expected %s.agda)\n' "$stem" "$stem"
    fail=1
    continue
  fi

  rm -rf "$case_dir/_build"
  timeout 60 agda --no-libraries -i "$case_dir" "$entry" >/dev/null 2>&1; ra=$?
  rm -rf "$case_dir/_build"
  timeout 60 "$ragda" -i "$case_dir" "$entry" >/dev/null 2>&1; rr=$?

  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  [[ "$ok_r" != "$want" ]] && verdict="RAGDA-FAIL"
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

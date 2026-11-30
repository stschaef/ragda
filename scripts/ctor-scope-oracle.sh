#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Constructor scoping inside one `data` block, checked against real `agda` 2.9.0.
#
#   scripts/ctor-scope-oracle.sh [path-to-ragda]
#
# # What this pins
#
# `scopeCheckDataDef` (`ConcreteToAbstract.hs:2389`) runs its constructors
# through the list instance of `ToAbstract`, which is `mapM`, and the
# `DataConstrDecl` instance (`:3013`) checks one constructor's *type* and only
# then binds its *name*:
#
#     t' <- toAbstractCtx TopCtx t
#     y  <- bindConstructorName m x i a p
#
# So there are exactly three cases, and this suite has a row for each:
#
#   * a constructor's type may mention an **earlier** constructor -- accepted;
#   * it may not mention a **later** one -- `NotInScope`;
#   * it may not mention **itself** -- `NotInScope`.
#
# This port used to check *every* constructor type in one loop and bind *every*
# name in a second, which rejected the first case.  That is a wrong *reject*
# (`data S : Set where base : S; loop : base ≡ base` is the ordinary higher
# inductive type idiom), but the fix moves in the wrong-*accept* direction:
# binding a name one step too early would make a constructor visible in its own
# type.  Hence the self-reference rows.
#
# # The discriminator, and why `Acc` rows alone would not be enough
#
# `LastRefA` and `LastRefB` differ in one character -- `Disc a` versus
# `Disc b` -- and `a` and `b` have the *same type* `D`.  A reference that
# resolved to the wrong one of the two would be invisible to a suite that only
# asked whether scope checking succeeded.  So `tails/Last.inc` pins
#
#     Disc a = Unit
#     Disc b = Empty
#
# and closes with `use = c unit`.  `LastRefA` is then accepted and `LastRefB`
# is a `UnequalTypes`, and an implementation that resolved either name to the
# other constructor swaps both verdicts.  `tails/Mid.inc` is the mirror: every
# `Disc` clause is `Unit` there, so `MidRefC` -- which points *forward* -- has
# nothing but the scope rule between it and exit 0, and no unrelated type error
# to pass on.
#
# # Verifying this suite is a must-fail, in both directions
#
# All three of these were built and run; the numbers below are measured, not
# predicted.  In `scope_check_data_def` (`crates/agda-syntax/src/translation/
# concrete_to_abstract.rs`):
#
# * **The state before this change** -- collect `(cr, ax, cfx, cy, ty)` for
#   every constructor in one loop, then bind every name in a second: 3
#   failures.  `LastRefA` and `MidRefA` read OVER-REJECT (`NotInScope`), and
#   `LastRefB` reads WRONG-ERROR(NotInScope) -- it is rejected, but for the
#   scope reason rather than the `UnequalTypes` the discriminator is there to
#   produce.
# * **Binding one step early** -- move the two `bind_name`s above
#   `to_abstract_ctx` inside the loop, so a constructor is in scope in its own
#   type: 3 failures, all WRONG-ERROR.  `LastRefC`, `MidRefB` and `HitRefSelf`
#   stop being `NotInScope`.
# * **Binding every name up front, then checking every type**: 5 failures, all
#   WRONG-ERROR -- the three self/forward rows plus `MidRefC` and
#   `HitRefLater`.
#
# Note what that last line does *not* say.  Neither wrong version reaches exit
# 0 on a row it should reject: `MidRefC` under the bind-all-first version fails
# at exit 86 with "the name MidRefC.D.c is in scope but has no definition in
# the signature", because the type checker has not reached `c` yet.  So an
# exit-code-only oracle -- the shape every other `*-oracle.sh` here uses --
# would have passed both wrong versions clean.  The `tag` column is the only
# thing that fails them, and it is the reason this suite has one.
#
# # The former XFAIL
#
# **`HitRefEarlier` passes now** (path constructors landed; see
# `scripts/path-hit-oracle.sh`) and is an ordinary `ok` row.  What follows is
# why it was an XFAIL until then.
#
# `HitRefEarlier` is the census's own seven-line repro:
#
#     data S : Set where
#       base : S
#       loop : base ≡ base
#
# Its `NotInScope: base` is gone, but `ragda` still refuses it at exit 86 with
#
#     The target of a constructor must be an application of its data type
#
# -- path constructors are not ported, and `Agda.Builtin.Cubical.Path` itself
# comes in with a skipped `BUILTIN`.  That is a *later* blocker, in the safe
# direction, and it is recorded as `ok-xfail` rather than dropped so that the
# row starts passing on its own when higher inductive types land.  An
# `ok-xfail` row that starts *passing* fails this suite, so it cannot rot
# silently.
#
# AGDA-MISMATCH is reported ahead of OVER-REJECT on purpose: if real `agda`
# disagrees with `expect.tsv` then the fixture is what is wrong, and that has
# to be read before the port is blamed.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/ctor-scope-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

tag_of() { grep -o '\[[A-Za-z]*\]' <<<"$1" | head -1 | tr -d '[]'; }

fail=0
while read -r stem family want tag _rest; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  b="$src/bodies/$stem.body"
  if [[ ! -f "$b" ]]; then
    printf '%-16s MISSING BODY\n' "$stem"; fail=1; continue
  fi
  f="$work/$stem.agda"
  case "$family" in
    Hit)
      { printf '{-# OPTIONS --cubical #-}\n'
        printf 'module %s where\n\n' "$stem"
        printf 'open import Agda.Builtin.Cubical.Path\n\n'
        cat "$b"
      } > "$f" ;;
    *)
      { printf 'module %s where\n\n' "$stem"
        cat "$src/disc-prelude.inc"; printf '\n'
        cat "$b";                    printf '\n'
        cat "$src/tails/$family.inc"
      } > "$f" ;;
  esac

  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda`: it collides with agda's own
  # bundled `prim` and every case dies on `AmbiguousTopLevelModuleName`, which
  # is a rejection for the wrong reason.  `ragda` does need it.
  out_a=$(agda --no-libraries -i "$work" "$f" 2>&1); ra=$?
  rm -rf "$work/_build"
  out_r=$("$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" 2>&1); rr=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  want_a=$([[ "$want" == no ]] && echo no || echo ok)

  verdict=PASS
  if [[ "$ok_a" != "$want_a" ]]; then
    verdict="AGDA-MISMATCH"
  elif [[ "$want" == ok-xfail ]]; then
    # Expected to over-reject for a documented, *later* reason.  If it starts
    # passing, say so loudly -- the note in the header is then stale.
    if [[ "$ok_r" == ok ]]; then verdict="XFAIL-NOW-PASSES"; else verdict="XFAIL"; fi
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  elif [[ "$want" == no && "$tag" != "-" ]]; then
    ta=$(tag_of "$out_a"); tr=$(tag_of "$out_r")
    if [[ "$ta" != "$tag" ]]; then
      verdict="AGDA-MISMATCH(tag=$ta)"
    elif [[ "$tr" != "$tag" ]]; then
      verdict="WRONG-ERROR($tr)"
    fi
  fi
  [[ "$verdict" != "PASS" && "$verdict" != "XFAIL" ]] && fail=1
  printf '%-16s want=%-8s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done < "$src/expect.tsv"
exit $fail

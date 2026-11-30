#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `--no-universe-polymorphism` flag twins, checked against real `agda` 2.9.0.
#
#   scripts/universe-polymorphism-oracle.sh [path-to-ragda]
#
# Every case is run **twice from one body**: once with
# `--no-universe-polymorphism` and once without.  That is the whole design.
# The flag exists to make the system *stricter* -- it forbids giving a sort a
# level argument -- so a case that only says "this is rejected" says nothing,
# and a case that only says "this is accepted" says nothing either.  What
# carries information is the *flip*: the same text, one pragma apart, two
# different verdicts.
#
#   Acc<Name>   exit 0 under both binaries, with AND without the flag.
#   Rej<Name>   `error: [NeedOptionUniversePolymorphism]` under both binaries
#               WITH the flag, and that tag absent from both WITHOUT it, where
#               `agda` also exits 0 without it.
#
# # Why the `Acc` half is load-bearing here and not decoration
#
# This flag is the one direction where the cheap wrong answer is *rejection*:
# an implementation that refused every `Set`-shaped expression under the flag,
# or that simply kept the old exit-86 refusal, would pass every `Rej` row of a
# badly built oracle.  So each `Rej` body has an `Acc` body next to it that is
# the same construct one argument short:
#
#   RejInferSetLevel  `F (Set lzero)`   vs  AccInferSet  `F Set`
#   RejSetLsuc        `Set (lsuc lzero)` vs AccSuffixUniverses `Set₁`, `Setω`
#
# and `AccBool` is `Agda.Builtin.Bool` itself, the module the change exists
# for.  `AccSortMetaInContext` and `AccDeepTelescope` cover the third reader
# (`MetaVars.hs:199`, the empty-context sort meta), where the failure mode is
# an over-restriction that only shows up under a non-empty context.
#
# # Why `Rej` keys on the error tag and not on the exit code
#
# The `Rej` bodies need a `Level` by name, which means `open import
# Agda.Primitive`, which `agda-cli`'s certifiable-declaration check refuses
# (`pipeline.rs`: an explicit import of `Agda.Primitive` can bring in a sort
# the options disabled, and `NeedOptionProp`/`NeedOptionTwoLevel`/
# `AmbiguousName` are unported).  So the *no-flag* twin exits 86 on these
# files whatever the type checker decided, and an exit-code test would be
# testing the refusal rather than the check.  Keying on the tag is what makes
# these must-fails: delete the two `has_universe_polymorphism` guards and the
# tag stops appearing with the flag, and every `Rej` line turns red.
#
# `agda` is deliberately NOT given `-i .../lib/prim`: it collides with its own
# bundled copy and every case dies on `AmbiguousTopLevelModuleName`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/universe-polymorphism-oracle"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
prim="$agda_repo/src/data/lib/prim"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# One body becomes two modules: `X` with the flag, `Xno` without.  The pragma
# is generated here rather than written into the body so that it cannot drift
# between the twins.
for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf '{-# OPTIONS --no-universe-polymorphism #-}\n'
    printf 'module %s where\n\n' "$stem"; cat "$b"; } > "$work/$stem.agda"
  { printf 'module %sno where\n\n' "$stem"; cat "$b"; } > "$work/${stem}no.agda"
done

run_agda()  { ( cd "$work" && timeout 60 agda --no-libraries -i "$work" "$1" 2>&1 ); }
run_ragda() { ( cd "$work" && timeout 60 "$ragda" -i "$prim" -i "$work" "$1" 2>&1 ); }

has_nup() { grep -q 'error: \[NeedOptionUniversePolymorphism\]' <<<"$1"; }

fail=0
for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"

  ao="$(run_agda "$work/$stem.agda")";       ac=$?
  an="$(run_agda "$work/${stem}no.agda")";   anc=$?
  ro="$(run_ragda "$work/$stem.agda")";      rc=$?
  rn="$(run_ragda "$work/${stem}no.agda")";  rnc=$?

  verdict=PASS
  case "$stem" in
    Acc*)
      want='0/0'
      # AGDA-MISMATCH first: a case written wrong is this script's bug, not
      # the port's, and reporting it as OVER-REJECT hides that.
      [[ $ac  -ne 0 || $anc -ne 0 ]] && verdict=AGDA-MISMATCH
      if [[ "$verdict" == PASS ]]; then
        [[ $rc -ne 0 || $rnc -ne 0 ]] && verdict=OVER-REJECT
      fi
      detail="agda[NUP $ac, no $anc] ragda[NUP $rc, no $rnc]"
      ;;
    Rej*)
      want='NUP/-'
      # `agda`: the tag with the flag, exit 0 without it.
      has_nup "$ao" || verdict=AGDA-MISMATCH
      [[ $anc -ne 0 ]] && verdict=AGDA-MISMATCH
      if [[ "$verdict" == PASS ]]; then
        # `ragda`: the tag with the flag, and *not* without it.  The exit
        # codes are not tested; see the header.
        has_nup "$ro" || verdict=RAGDA-FAIL
        has_nup "$rn" && verdict=WRONG-ACCEPT-DIRECTION
      fi
      a_nup=$(has_nup "$ao"  && echo NUP || echo -)
      a_nnup=$(has_nup "$an" && echo NUP || echo -)
      r_nup=$(has_nup "$ro"  && echo NUP || echo -)
      r_nnup=$(has_nup "$rn" && echo NUP || echo -)
      detail="agda[NUP $a_nup/$ac, no $a_nnup/$anc] ragda[NUP $r_nup/$rc, no $r_nnup/$rnc]"
      ;;
    *) want='?'; verdict=UNCLASSIFIED; detail="" ;;
  esac

  [[ "$verdict" != PASS ]] && fail=1
  printf '%-22s want=%-6s %-48s %s\n' "$stem" "$want" "$detail" "$verdict"
done
exit $fail

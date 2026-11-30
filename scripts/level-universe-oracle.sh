#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `--level-universe` flag twins, checked against real `agda` 2.9.0.
#
#   scripts/level-universe-oracle.sh [path-to-ragda]
#
# Every case is run **twice from one body**: once with `--level-universe` and
# once without.  That is the whole design.  `--level-universe` exists to make
# the system *stricter* about where `Level` may appear, so a case that only
# says "this is rejected" says nothing -- it could be rejected for any reason
# at all.  What carries information is the *flip*: the same text, one flag
# apart, two different verdicts.
#
#   Acc<Name>   exit 0 under both binaries, with AND without the flag.
#   Rej<Name>   `error: [InvalidTypeSort]` under both binaries WITH the flag,
#               and that tag absent from both WITHOUT it, where `agda` also
#               exits 0 without it.
#
# # Why `Rej` keys on the error tag and not on the exit code
#
# The `Rej` bodies need `Level` by name, which means `open import
# Agda.Primitive`, which `agda-cli`'s certifiable-declaration check refuses
# (`pipeline.rs`: the probe's own using-list cannot bring in a sort the options
# disabled, an explicit import can, and `NeedOptionProp`/`NeedOptionTwoLevel`/
# `AmbiguousName` are unported).  So `ragda` exits 86 on these files *whatever*
# the sort checker decides, and an exit-code test would pass whether or not the
# check exists at all.  Keying on `[InvalidTypeSort]` in the output is what
# makes these must-fails: delete `has_pts_rule` and the tag stops appearing
# with the flag, and every `Rej` line turns red.
#
# `agda` is deliberately NOT given `-i .../lib/prim`: it collides with its own
# bundled copy and every case dies on `AmbiguousTopLevelModuleName`.
#
# # What the Acc half is for
#
# `AccList` is `Agda.Builtin.List` itself.  Before this oracle existed, that
# module exited 42 `[InvalidTypeSort]` under `--level-universe` -- a claim of a
# real error, on Agda's own primitive library, for a program `agda` accepts.
# The isolating detail is in `AccNamedPi`: `c : A → D A` was always fine
# (a non-dependent `A.Fun` hands `hasPTSRule` a `NoAbs`), and `c : (x : A) → D A`
# was not.  `AccW` is the same shape with a nested telescope so that a fix that
# only handles the outermost binder does not pass.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/level-universe-oracle"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
prim="$agda_repo/src/data/lib/prim"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# One body becomes two modules: `X` with the flag, `Xno` without.  The pragma
# is the *only* difference, and it is generated here rather than written into
# the body so that it cannot drift between the twins.
for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf '{-# OPTIONS --level-universe #-}\n'
    printf 'module %s where\n\n' "$stem"; cat "$b"; } > "$work/$stem.agda"
  { printf 'module %sno where\n\n' "$stem"; cat "$b"; } > "$work/${stem}no.agda"
done

# Run one file, print its combined output, and leave the exit code in $rc.
run_agda()  { ( cd "$work" && timeout 60 agda --no-libraries -i "$work" "$1" 2>&1 ); }
run_ragda() { ( cd "$work" && timeout 60 "$ragda" -i "$prim" -i "$work" "$1" 2>&1 ); }

has_its() { grep -q 'error: \[InvalidTypeSort\]' <<<"$1"; }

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
      [[ $ac  -ne 0 || $anc -ne 0 ]] && verdict=AGDA-MISMATCH
      [[ $rc  -ne 0 || $rnc -ne 0 ]] && verdict=RAGDA-FAIL
      detail="agda[LU $ac, no $anc] ragda[LU $rc, no $rnc]"
      ;;
    Rej*)
      want='ITS/-'
      # `agda`: the tag with the flag, exit 0 without it.
      has_its "$ao" || verdict=AGDA-MISMATCH
      [[ $anc -ne 0 ]] && verdict=AGDA-MISMATCH
      # `ragda`: the tag with the flag, and *not* without it.  The exit codes
      # are not tested; see the header.
      has_its "$ro" || verdict=RAGDA-FAIL
      has_its "$rn" && verdict=RAGDA-FAIL
      a_its=$(has_its "$ao" && echo ITS || echo -)
      a_nits=$(has_its "$an" && echo ITS || echo -)
      r_its=$(has_its "$ro" && echo ITS || echo -)
      r_nits=$(has_its "$rn" && echo ITS || echo -)
      detail="agda[LU $a_its/$ac, no $a_nits/$anc] ragda[LU $r_its/$rc, no $r_nits/$rnc]"
      ;;
    *) want='?'; verdict=UNCLASSIFIED; detail="" ;;
  esac

  [[ "$verdict" != PASS ]] && fail=1
  printf '%-18s want=%-6s %-44s %s\n' "$stem" "$want" "$detail" "$verdict"
done
exit $fail

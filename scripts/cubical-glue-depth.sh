#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# How far does each `glue/` oracle case get *inside* this port?
#
#   scripts/cubical-glue-depth.sh [path-to-ragda]
#
# `scripts/cubical-oracle.sh` reports what is accepted, which is the right
# question and, for the `glue/` half today, an almost blind one: every `Acc*`
# there is OVER-REJECT at exit 86, because `pipeline.rs`'s `D::Import` arm
# refuses to certify any module with an `import` declaration and a `--cubical`
# case cannot avoid one.  Read on its own, that column cannot tell a port whose
# `Glue` computes correctly from one whose `Glue` does not compute at all.
#
# This script asks the narrower question the oracle cannot: did the **type
# checker** accept the term, with the 86 arriving only afterwards from the
# certification post-pass?  It reads that off the message, which says
#
#     this module's own post-passes are all discharged, but the imported module
#     Agda.Primitive.Cubical is not certifiable by this build
#
# and only says it when every declaration in the file checked.
#
# Why a script and not a line in a comment: a comment recording "measured on
# 2026-09-15, all eight Acc cases type-check" is true until it is not, and
# nothing tells you which day that was.  This is the same measurement, runnable.
#
# Expected reading, and it is a **pair**:
#
#   * every `Acc*`            -> TYPECHECKED   (the equation computes)
#   * every `Rej*` but one    -> REJECTED 42   (the wrong value was refused by a
#                                               real conversion, not by a
#                                               refusal that would refuse
#                                               anything)
#   * `RejGlueIntroIncoherent`-> TYPECHECKED   (the one known gap:
#                                               `cubicalPrimitiveArgsCheck` is
#                                               unported, so `prim^glue`'s
#                                               coherence obligation is skipped.
#                                               See `cubical-oracle.sh`'s "The
#                                               third half".)
#
# A `Rej*` that comes back TYPECHECKED and is *not* that one is a wrong accept
# waiting for the certification gate to open, and this script exits non-zero.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/cubical-oracle/glue"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

# The one `Rej*` this port is known to let through the type checker.  Adding a
# name here is a soundness-relevant change: it must come with the reason, in
# `cubical-oracle.sh`'s header, and with what would close it.
known_skipped_obligation='^RejGlueIntroIncoherent$'

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  {
    printf '{-# OPTIONS --cubical #-}\n\nmodule %s where\n\n' "$stem"
    cat "$src/prelude.inc"
    printf '\n'
    cat "$b"
  } > "$work/$stem.agda"
done

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  out=$( cd "$work" && "$ragda" -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" 2>&1 )
  rc=$?
  if printf '%s' "$out" | grep -q "this module's own post-passes are all discharged"; then
    depth=TYPECHECKED
  elif [[ $rc -eq 0 ]]; then
    depth=ACCEPTED
  else
    depth=REJECTED
  fi
  note=
  case "$stem" in
    Acc*)
      [[ "$depth" == REJECTED ]] && { note='  <-- the equation does NOT compute'; fail=1; }
      ;;
    Rej*)
      if [[ "$depth" != REJECTED ]] && ! [[ "$stem" =~ $known_skipped_obligation ]]; then
        note='  <-- WRONG ACCEPT once the certification gate opens'
        fail=1
      fi
      [[ "$stem" =~ $known_skipped_obligation ]] && note='  (known: cubicalPrimitiveArgsCheck unported)'
      ;;
  esac
  printf '%-26s rc=%-4s %s%s\n' "$stem" "$rc" "$depth" "$note"
done
exit $fail

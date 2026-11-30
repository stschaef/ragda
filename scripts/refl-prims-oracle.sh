#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Reflection TC primitives and the errors around them, checked against real
# `agda` 2.9.0: `quoteTerm` / `unquote` applied to nothing, `execTC` without
# `--allow-exec`, `runSpeculative` on a non-pair, a declared name that is never
# defined, `defineFun` of an undeclared name, `declarePostulate`,
# `declareData` / `defineData` and `unquoteData`.
#
#   scripts/refl-prims-oracle.sh [path-to-ragda]
#
# Same layout as scripts/reflection-oracle.sh, whose prelude it shares: each
# row is `refl-prims-oracle/bodies/<Stem>.body` appended to
# `reflection-oracle/prelude.inc`, as a module `<Stem>`.  A body may start
# with `{-# OPTIONS ... #-}` lines; they are moved above the module header.
# `expect.tsv` is `stem<TAB>want<TAB>tag`:
#
#  * `want` is `ok` (exit 0) or `no` (non-zero) and is what real `agda` says;
#    a disagreement is reported as AGDA-MISMATCH first.
#  * `tag`, if `known`, marks a documented over-reject: the row prints
#    KNOWN-OVER-REJECT while `ragda` refuses with 86, and PASS once it agrees.
#  * any other non-empty `tag` is the `error: [...]` name a `no` row must
#    carry.
#
# Rows come in Acc/Rej pairs, and the accepting ones are `≡` by `refl` or go
# through `catchTC`, so that an error raised under the wrong name, or raised
# where `catchTC` must not see it, changes a verdict.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/refl-prims-oracle"
prelude="$here/reflection-oracle/prelude.inc"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { grep '^{-# OPTIONS' "$b"
    printf 'module %s where\n\n' "$stem"
    cat "$prelude"; printf '\n'
    grep -v '^{-# OPTIONS' "$b" | sed "s/@MOD@/$stem/g"
  } > "$work/$stem.agda"
done

fail=0
while IFS=$'\t' read -r stem want tag; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  f="$work/$stem.agda"
  if [[ ! -f "$f" ]]; then
    printf '%-28s MISSING BODY\n' "$stem"; fail=1; continue
  fi
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda` (it collides with agda's own
  # bundled `prim`); `ragda` does need it.
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  rm -rf "$work/_build"
  out="$("$ragda" --no-libraries -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" 2>&1)"; rr=$?
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  got_tag="$(printf '%s' "$out" | grep -o 'error: \[[^]]*\]' | head -1 | sed 's/error: \[//; s/\]//')"
  verdict=PASS
  if [[ "$ok_a" != "$want" ]]; then
    verdict="AGDA-MISMATCH"
  elif [[ "${tag:-}" == known ]]; then
    if [[ "$ok_r" == "$want" && $rr -ne 86 ]]; then verdict=PASS
    elif [[ $rr -eq 86 ]]; then verdict=KNOWN-OVER-REJECT
    elif [[ "$want" == no ]]; then verdict=WRONG-ACCEPT
    else verdict="OVER-REJECT"; fi
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  elif [[ "$want" == no && $rr -eq 86 ]]; then
    verdict="OVER-REJECT"
  elif [[ -n "${tag:-}" && "$want" == no && "$got_tag" != "$tag" ]]; then
    verdict="WRONG-TAG(want=$tag got=${got_tag:-none})"
  fi
  [[ "$verdict" != PASS && "$verdict" != KNOWN-OVER-REJECT ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
  if [[ "$verdict" == OVER-REJECT || "$verdict" == AGDA-MISMATCH ]]; then
    printf '    %s\n' "$(printf '%s' "$out" | head -c 300 | tr '\n' ' ')"
  fi
done < "$src/expect.tsv"
exit $fail

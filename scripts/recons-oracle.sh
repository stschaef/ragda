#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `withReconstructed true`: the reflection primitives that run
# `reconstructParameters` (`TypeChecking/ReconstructParameters.hs`) before
# quoting, checked against real `agda` 2.9.0.  Same row format and verdicts
# as `scripts/reflection-oracle.sh`, whose driver this is a copy of.  Every
# `Acc` row pins agda's exact reconstructed term by `refl`; each `Rej` twin
# claims a different parameter or a different count.
#
#   scripts/recons-oracle.sh [path-to-ragda]
#
# Each row is `bodies/<Stem>.body` appended to `prelude.inc`, as a module
# `<Stem>` (the token `@MOD@` in a body is replaced by the stem, so a row can
# name its own module's names in a `primShowQName` string).  `expect.tsv` is
# `stem<TAB>want<TAB>tag`:
#
#  * `want` is `ok` (exit 0) or `no` (non-zero) and is what real `agda` says;
#    a disagreement is reported as AGDA-MISMATCH **first**, because then the
#    fixture is what is wrong.
#  * `tag`, if `refused`, marks a row whose primitive this port declares and
#    deliberately refuses to evaluate (`primQNameLess` and friends: they expose
#    fresh-name numbering this port does not reproduce).  Such a row passes
#    only while `ragda` exits 86; exit 0 is a WRONG-ACCEPT whichever way agda
#    answers, and exit 42 is a wrong *rejection* reason, also a failure.
#  * any other non-empty `tag` is the `error: [...]` name a `no` row must
#    carry.
#
# Almost every row is an `Acc`/`Rej` pair that differs in one constructor of a
# reflected term, and every one is a `≡` by `refl`: a `quoteTerm` that is
# merely *plausible* typechecks against the wrong right-hand side, so an
# accept-only suite would prove nothing.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/recons-oracle"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"
    cat "$src/prelude.inc"; printf '\n'
    sed "s/@MOD@/$stem/g" "$b"
  } > "$work/$stem.agda"
done

fail=0
while IFS=$'\t' read -r stem want tag; do
  [[ -z "${stem:-}" || "${stem:0:1}" == "#" ]] && continue
  f="$work/$stem.agda"
  if [[ ! -f "$f" ]]; then
    printf '%-22s MISSING BODY\n' "$stem"; fail=1; continue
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
  [[ "$ok_a" != "$want" ]] && verdict="AGDA-MISMATCH"
  if [[ "${tag:-}" == refused && "$verdict" != "AGDA-MISMATCH" ]]; then
    case "$rr" in
      86) verdict="PASS(refused)" ;;
      0)  verdict="WRONG-ACCEPT" ;;
      *)  verdict="REFUSAL-LOST(exit $rr)" ;;
    esac
  elif [[ "$ok_r" != "$want" && "$verdict" != "AGDA-MISMATCH" ]]; then
    if [[ "$want" == ok ]]; then verdict="OVER-REJECT"; else verdict="WRONG-ACCEPT"; fi
  fi
  if [[ "$verdict" == "PASS" && -n "${tag:-}" && "$want" == no && "$got_tag" != "$tag" ]]; then
    verdict="WRONG-TAG(want=$tag got=${got_tag:-none})"
  fi
  [[ "$verdict" != PASS* ]] && fail=1
  printf '%-22s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
  if [[ "$verdict" == OVER-REJECT || "$verdict" == REFUSAL-LOST* ]]; then
    printf '    %s\n' "$(printf '%s' "$out" | head -c 300 | tr '\n' ' ')"
  fi
done < "$src/expect.tsv"
exit $fail

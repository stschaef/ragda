#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Accept/reject pairs for the instance-search *options* and instance record
# fields, checked against real `agda` 2.9.0:
#
#   --backtracking-instance-search  (canDropRecursiveInstance, Monad/Constraints.hs:290)
#   --no-qualified-instances        (candidate's filterQualified, InstanceArguments.hs:365)
#   `instance` record fields        (Rules/Record.hs:630 addTypedInstance)
#
#   scripts/instance-options-oracle.sh [path-to-ragda]
#
# Same contract as scripts/instance-oracle.sh: `Acc*` must exit 0 under both
# binaries, `Rej*` non-zero under both.  A body whose first line is
# `--opts: <flags>` gets `{-# OPTIONS <flags> #-}` above its module header;
# then `prelude.inc` (the `T`/`S` discriminator and the `Cls` class) and the
# body follow.  `deps/*.agda` are imported modules, not cases.
#
# Must-fails (each turns a Rej row into WRONG-ACCEPT, see the report):
#   no rollback / no backtracking flag read -> RejBacktrackAmbig, RejBtPick
#   no qualification filter                 -> RejNoQualified, RejNoQualifiedImport
#   fields registered without `instance`    -> RejFieldNotInstance
#
# Run the whole script under ragda.slice (it starts agda and ragda itself):
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- scripts/instance-options-oracle.sh
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/instance-options-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/deps/*.agda "$work"/

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  first="$(head -n1 "$b")"
  {
    case "$first" in
      --opts:*) printf '{-# OPTIONS %s #-}\n' "${first#--opts: }"; tail -n +2 "$b" > "$work/.body" ;;
      *) cp "$b" "$work/.body" ;;
    esac
    printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$work/.body"
  } > "$work/$stem.agda"
done
rm -f "$work/.body"

fail=0
for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in InstOptDep*) continue ;; esac
  rm -rf "$work/_build"
  timeout 60 agda --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  timeout 60 "$ragda" -i "$work" "$f" >/dev/null 2>&1; rr=$?
  case "$stem" in
    Acc*) want=ok ;;
    Rej*) want=no ;;
    *)    want=?  ;;
  esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  verdict=PASS
  if [[ "$ok_a" != "$want" ]]; then verdict="AGDA-MISMATCH"
  elif [[ "$ok_r" != "$want" ]]; then
    if [[ "$want" == no ]]; then verdict="WRONG-ACCEPT"; else verdict="OVER-REJECT"; fi
  fi
  [[ "$verdict" != PASS ]] && fail=1
  printf '%-28s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

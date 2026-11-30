#!/usr/bin/env bash
# A module of a one-process build, once its interface is written, is taken
# back out of the type-checker state and installed from that image
# (`ConeCheck::check_module`, `TCState::restore_module_checkpoint`), so that
# its importers see it as upstream's do: decoded from its interface
# (`createInterfaceIsolated`'s `freshTCM`, `Interaction/Imports.hs:1218`).
# Whatever the module's own check left behind that the image does not
# carry is state an importer could read and a warm build would not have.
#
# For every fixture, two runs against one fresh interface cache:
#
#   cold   every cone module checked from source, written, dropped and
#          installed from its image
#   warm   the same file again (its own image deleted), every cone module
#          installed from the images the cold run wrote
#
#   j4     the same file at -j4 against another fresh cache: the -j
#          workers' sessions check the cone (`crate::chase::Session`, the
#          same module checkpoint), and must exit as the cold run does and
#          write byte-identical interfaces
#
# the first two with RAGDA_STATE_DIGEST=1, which prints one line per cone module
# summarising every table of the state once that module is in it
# (`TCState::module_digest`).  The two runs must print the same line for
# every module, and exit alike.  A table added to the state later that the
# module checkpoint does not restore shows up here as a FAIL row.
#
# Must-fail (2026-11-27): not restoring `Signature::rewrite_rules` in
# `restore_module_checkpoint` makes RewriteLib FAIL (`rew=1/2` cold against
# `rew=1/1` warm: the source-form rule and the image's both installed).
#
# Fixtures are scripts/iface-import-parity/cases/<Name>/Main.agda, plus this
# script's own under scripts/module-drop-oracle/cases/.  Every run is capped
# under ragda.slice; nothing is written outside a temporary directory.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
fixtures=(
  "$here/iface-import-parity/cases/Basic"
  "$here/iface-import-parity/cases/Chain"
  "$here/iface-import-parity/cases/Diamond"
  "$here/iface-import-parity/cases/Instances"
  "$here/iface-import-parity/cases/BuiltinNat"
  "$here/iface-import-parity/cases/BuiltinsImportable"
  "$here/iface-import-parity/cases/DisplayApply"
  "$here/iface-import-parity/cases/OpaqueUnfold"
  "$here/iface-import-parity/cases/OpaqueCopy"
  "$here/iface-import-parity/cases/Abstract"
  "$here/iface-import-parity/cases/Generalize"
  "$here/iface-import-parity/cases/PatSynLib"
  "$here/iface-import-parity/cases/PartialLib"
  "$here/iface-import-parity/cases/RewriteLib"
  "$here/module-drop-oracle/cases/Caches"
)
bad=0
run() { # cache file-dir out [flags]
  ( cd "$2" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G -- \
      env RAGDA_IFACE_DIR="$1" RAGDA_PRIM_IFACE_DIR="$1/prim" RAGDA_STATE_DIGEST=1 \
      "$ragda" "${@:4}" -i . -i "$prim" Main.agda >"$3.out" 2>"$3.err" )
  echo $?
}
for d in "${fixtures[@]}"; do
  n="$(basename "$d")"
  if [ ! -f "$d/Main.agda" ]; then
    printf '%-10s %-28s %s\n' BAD-CASE "$n" "no Main.agda"; bad=1; continue
  fi
  c="$work/$n"; mkdir -p "$c/src"; cp -r "$d"/. "$c/src/"
  a=$(run "$c/cache" "$c/src" "$c/cold")
  j=$(run "$c/cache4" "$c/src" "$c/j4" -j4)
  (cd "$c/cache" && find . -name '*.agdai' ! -name 'Main-*' | sort) >"$c/l1"
  (cd "$c/cache4" 2>/dev/null && find . -name '*.agdai' ! -name 'Main-*' | sort) >"$c/l4"
  if ! cmp -s "$c/l1" "$c/l4"; then ifdiff="the file sets differ"
  else ifdiff=$(while read -r f; do cmp -s "$c/cache/$f" "$c/cache4/$f" || echo "$f"; done <"$c/l1"); fi
  find "$c/cache" -name 'Main-*.agdai' -delete
  b=$(run "$c/cache" "$c/src" "$c/warm")
  grep '^\[digest\]' "$c/cold.err" | sort >"$c/cold.dig"
  grep '^\[digest\]' "$c/warm.err" | sort >"$c/warm.dig"
  modules=$(wc -l <"$c/cold.dig")
  if [ "$a" != "$b" ] || [ "$a" != "$j" ]; then
    verdict="FAIL exit cold=$a warm=$b j4=$j"; bad=1
  elif [ -n "$ifdiff" ]; then
    verdict="FAIL -j4 interfaces differ: $(echo $ifdiff | cut -c1-200)"; bad=1
  elif [ "$modules" -eq 0 ]; then
    verdict="FAIL no digest printed"; bad=1
  elif ! cmp -s "$c/cold.dig" "$c/warm.dig"; then
    verdict="FAIL $(diff "$c/cold.dig" "$c/warm.dig" | grep '^[<>]' | head -2 | cut -c1-300 | tr '\n' ' ')"; bad=1
  else
    verdict="PASS"
  fi
  printf '%-6s %-28s exit=%s modules=%s ifaces=%s\n' "${verdict%% *}" "$n" "$a" "$modules" "$(wc -l <"$c/l1")"
  [ "${verdict%% *}" = PASS ] || echo "       ${verdict#* }"
done
exit $bad

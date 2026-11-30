#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `checkLibraryFileNotTooFarDown` (TypeChecking/Monad/Options.hs:180): an
# .agda-lib file for module A.B.C has to sit at least size-1 = 2 directories
# above the file.  The check is differential against agda 2.9.0.
#
#   scripts/lib-too-far-down-oracle.sh [path-to-ragda]
#
# Before 2026-11-27 ragda left this check out (libraries.rs library_options,
# "Deviation").  That made Succeed/Issue1147, Issue723 and
# RecursiveInstanceSearchLevel exit 0 on the sweep's command line, where
# agda rejects all three with [LibTooFarDown].
#
# Each row is a directory layout written below (path<TAB>contents) plus a
# main file and extra flags.  Acc* rows must exit 0 under both checkers and
# Rej* rows non-zero under both.  On Rej rows where agda prints
# [LibTooFarDown], ragda must print it too, unless the offending module is an
# import: ragda then refuses with 86, which is still a rejection.
# AGDA_DIR is an empty directory, so no installed library or `defaults`
# file takes part.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
if [ ! -x "$ragda" ]; then echo "NO-RAGDA: $ragda is not an executable"; exit 1; fi
work="$(mktemp -d)"; trap 'rm -rf "$work"' EXIT
mkdir -p "$work/agda-dir"; export AGDA_DIR="$work/agda-dir"

# row <name> <main-file> <flags> <layout: lines "path|contents" with \n escapes>
bad=0; rows=0
row() {
  local n=$1 main=$2 flags=$3 layout=$4 d="$work/$1"
  rm -rf "$d"; mkdir -p "$d"
  while IFS='|' read -r p c; do
    [ -n "$p" ] || continue
    mkdir -p "$(dirname "$d/$p")"; printf '%b' "$c" > "$d/$p"
  done <<< "$layout"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  # shellcheck disable=SC2086
  a_out=$(cd "$d" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces $flags "$main" 2>&1); a=$?
  rm -rf "$d/_build"
  # shellcheck disable=SC2086
  r_out=$(cd "$d" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$prim" $flags "$main" 2>&1); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no); rv=$([ $r -eq 0 ] && echo ok || echo no)
  at=$(printf '%s' "$a_out" | grep -m1 -oE 'error: \[[^]]+\]'); rt=$(printf '%s' "$r_out" | grep -m1 -oE 'error: \[[^]]+\]')
  if [ "$av" != "$want" ]; then v=AGDA-MISMATCH; bad=1
  elif [ "$rv" != "$want" ] && [ "$want" = no ]; then v=WRONG-ACCEPT; bad=1
  elif [ "$rv" != "$want" ]; then v=OVER-REJECT; bad=1
  elif [ "$want" = no ] && [ $r -ne 86 ] && [ "$at" != "$rt" ]; then v="WRONG-REASON agda[$at] ragda[$rt]"; bad=1
  else v=PASS
  fi
  rows=$((rows + 1))
  printf '%-24s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n' "$n" "$want" "$av" "$a" "$rv" "$r" "$v"
}

LIB='x.agda-lib|name: x\ninclude: .\n'
# The library in the module's own directory, for a two-part name.
row RejSameDir A/B.agda "" "A/x.agda-lib|name: x\ninclude: ..\n
A/B.agda|module A.B where\n"
# Three-part name, library one directory up: above 1 < 2.
row RejOneUp A/B/C.agda "" "A/x.agda-lib|name: x\ninclude: ..\n
A/B/C.agda|module A.B.C where\n"
# Three-part name, library two directories up: above 2, fine.
row AccTwoUp A/B/C.agda "" "$LIB
A/B/C.agda|module A.B.C where\n"
# One-part name next to its library: size 1, never too far down.
row AccFlat M.agda "" "$LIB
M.agda|module M where\n"
# `module _`: parsedModName is the root name, one part.
row AccAnon M.agda "" "$LIB
M.agda|module _ where\n"
# The same layout as RejSameDir, with libraries off: no check.
row AccSameDirNoLibs A/B.agda "--no-libraries -i ." "A/x.agda-lib|name: x\ninclude: ..\n
A/B.agda|module A.B where\n"
# The offending module is an import: Main is fine, Sub.X has a library in
# its own directory Sub/.
row RejImported Main.agda "" "$LIB
Sub/y.agda-lib|name: y\ninclude: ..\n
Sub/X.agda|module Sub.X where\n
Main.agda|module Main where\nimport Sub.X\n"
# The same import with a library high enough: accepted.
row AccImported Main.agda "" "$LIB
Sub/X.agda|module Sub.X where\n
Main.agda|module Main where\nimport Sub.X\n"
echo "lib-too-far-down: rows=$rows"
exit $bad

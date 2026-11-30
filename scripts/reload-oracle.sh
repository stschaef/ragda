#!/usr/bin/env bash
# Differential oracle for an interaction load answered from the module's own
# interface: `ragda --interaction` against the reference `agda` 2.9.0, with
# interfaces on.
#
#   scripts/reload-oracle.sh [path-to-ragda]     (AGDA_BIN=<agda> for another agda)
#
# What is being held
# ------------------
# `Cmd_load` of a module whose interface is current does not check it:
# `getStoredInterface` merges the interface and `highlightFromInterface`
# prints its `iHighlighting` in one chunk (`Imports.hs:1157-1173`), and the
# warnings the interface records (`iWarnings`) are listed as the load's.  A
# load after an edit -- of the module or of an import -- checks again.  Each
# row is one session, and one fresh process after it, each compared word for
# word with `agda`'s.
#
# Rows
# ----
#   Acc*   every transcript must equal `agda`'s.
#   Warn*  the same, but for what this port sends for no load, checked or
#          not (`proj`): the `*Type-checking*` warning reports and the
#          annotations of an info buffer's text.
#   Rej*   the module is changed to one `agda` rejects: ragda must report the
#          error too (never `Checked`), whatever its transcript otherwise is.
#
# Must-fail, measured when this was written (each mutation, then reverted):
#   * `crate::iface::load` not comparing the source hash: AccEdit and
#     RejEditToError fail, the latter with WRONG-ACCEPT (the stale interface
#     answers `Checked`).
#   * `replay_highlight_log` leaving the left-over tokens out of
#     `stSyntaxInfo`: every Acc and Warn row fails.
#   * an import's image report not read (`crate::imports`' `image_report`
#     empty): WarnImported fails (`*All Warnings*` without W's warning).
#   * the build before this oracle (no answer from the interface): AccTwice
#     and AccEdit fail.

set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RAGDA="${1:-${RAGDA:-$here/target/release/ragda}}"
RAGDA="$(cd "$(dirname "$RAGDA")" && pwd)/$(basename "$RAGDA")"
AGDA="${AGDA_BIN:-${RAGDA_WORK:-$HOME/ragda-work}/agda-src/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Agda-2.9.0/x/agda/build/agda/agda}"
AGDA_REPO="${AGDA_REFERENCE_REPO:-$HOME/agda}"

command -v "$AGDA" >/dev/null 2>&1 || {
  echo "reload-oracle: no reference agda ($AGDA); skipping" >&2
  exit 0
}

D=$(mktemp -d)
[ -n "${KEEP:-}" ] && echo "keeping $D" || trap 'rm -rf "$D"' EXIT

filt() {  # $1 = the case directory
  sed -E -e 's/\\n/ /g' \
         -e 's/Agda2> //g' \
         -e "s#$1/##g" \
         -e 's/ +/ /g' \
  | tr -s '[:space:]' '\n' | grep -v '^$'
}

# session BIN DIR SCRIPT: run SCRIPT's lines in one session of BIN in DIR,
# each load answered before the next line (`session.pl`); a line
# `!edit F TEXT` appends TEXT to F.
session() {
  local bin=$1 dir=$2 script=$3
  ( cd "$dir" && Agda_datadir="$AGDA_REPO/src/data" RAGDA_IFACE_DIR="$dir/_ragda" \
      systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
      perl "$here/scripts/reload-oracle/session.pl" "$script" \
        "$bin" -v0 -i . --interaction --no-default-libraries --color=never ) 2>/dev/null
}

load() { printf 'IOTCM "%s" NonInteractive Direct (Cmd_load "%s" [])\n' "$1" "$1"; }

# proj NAME: a Warn* row is compared without what this port does not send for
# any load, checked or not: `reportWarningsForModule`'s `*Type-checking*`
# running info (the report blocks, which start with an empty line) and the
# annotations of an info buffer's text.  Every other row as it stands.
proj() {
  case $1 in
    Warn*) perl -ne 'next if /^(Agda2> )?\(agda2-info-action "\*Type-checking\*" "\\n/;
                     s/^((?:Agda2> )?\(agda2-info-action "[^"]*" ".*?(?<!\\)" (?:nil|t)) \x27\(.*\)$/$1)/;
                     print' ;;
    *) cat ;;
  esac
}

bad=0
# check NAME MAIN SCRIPT-LINES...: NAME's files are already in $D/src/NAME.
check() {
  local name=$1 main=$2; shift 2
  local out="$D/out/$name"; mkdir -p "$out"
  printf '%s\n' "$@" > "$out/script"
  local verdict=ok
  for who in agda ragda; do
    local dir="$D/run/$who/$name"
    rm -rf "$dir"; mkdir -p "$dir"; cp -r "$D/src/$name/." "$dir/"
    local bin=$AGDA; [ $who = ragda ] && bin=$RAGDA
    local s="$out/script.$who"
    sed -e "s#@MAIN@#$dir/$main#g" -e "s#@DIR@#$dir#g" "$out/script" > "$s"
    session "$bin" "$dir" "$s" | proj "$name" | filt "$dir" > "$out/$who.session"
    load "$dir/$main" > "$s.fresh"
    session "$bin" "$dir" "$s.fresh" | proj "$name" | filt "$dir" > "$out/$who.fresh"
  done
  for part in session fresh; do
    if ! cmp -s "$out/agda.$part" "$out/ragda.$part"; then
      case $name in
        Rej*) grep -q '"\*Error\*"' "$out/ragda.$part" || verdict=WRONG ;;
        *) verdict=WRONG ;;
      esac
      if [ $verdict = WRONG ]; then
        echo "WRONG-OUTPUT $name ($part)"
        diff "$out/agda.$part" "$out/ragda.$part" | head -12 | sed 's/^/    /'
      fi
    fi
  done
  case $name in
    Rej*) if tail -n 12 "$out/ragda.session" | grep -qx '"Checked")'; then
            echo "WRONG-ACCEPT $name"; verdict=WRONG
          fi ;;
  esac
  if [ $verdict = ok ]; then printf '  ok      %s\n' "$name"; else bad=$((bad+1)); fi
}

mk() {  # mk NAME FILE TEXT
  mkdir -p "$D/src/$1"; printf '%s' "$3" > "$D/src/$1/$2"
}

echo "--- Cmd_load answered from the module's interface vs agda 2.9.0"

N='module N where

data N : Set where
  z : N
  s : N → N

infixl 6 _+_
_+_ : N → N → N
z   + m = m
s n + m = s (n + m)
'
W='module W where

open import N

old : N
old = z
{-# WARNING_ON_USAGE old "old is deprecated" #-}

uses-old : N
uses-old = old + old
'

mk AccTwice A.agda 'module A where

open import N

double : N → N
double n = n + n

record R : Set where
  field x : N
'
mk AccTwice N.agda "$N"
check AccTwice A.agda "$(load @MAIN@)" "$(load @MAIN@)"

# The warnings of an import loaded from its interface are the load's too
# (`mergeInterface`'s `iWarnings`), checked or answered.  W is loaded first:
# a module whose import raised a warning while it was checked in the same
# load is refused by this port.
mk WarnImported A.agda 'module A where

open import N
open import W

y : N
y = old + uses-old
'
mk WarnImported N.agda "$N"
mk WarnImported W.agda "$W"
check WarnImported A.agda "$(load @DIR@/W.agda)" "$(load @MAIN@)" "$(load @MAIN@)"

# An edit makes the module's interface stale.  The edit is in front of the
# first declaration: upstream's per-declaration cache (`checkDeclCached`)
# replays an unchanged prefix of the file without its highlighting, which
# this port does not do.
mk AccEdit A.agda 'module A where

open import N

f : N → N
f n = s n
'
mk AccEdit A.v2 'module A where

open import N using (N; z; s)

g : N
g = z

f : N → N
f n = s (s n)
'
mk AccEdit N.agda "$N"
check AccEdit A.agda "$(load @MAIN@)" "!cp A.v2 A.agda" "$(load @MAIN@)" "$(load @MAIN@)"

mk AccEditImport A.agda 'module A where

open import N

f : N → N
f n = n + n
'
mk AccEditImport N.agda "$N"
check AccEditImport A.agda "$(load @MAIN@)" "!edit N.agda two : N" "!edit N.agda two = s (s z)" "$(load @MAIN@)" "$(load @MAIN@)"

mk RejEditToError A.agda 'module A where

open import N

f : N → N
f n = s n
'
mk RejEditToError N.agda "$N"
check RejEditToError A.agda "$(load @MAIN@)" "$(load @MAIN@)" "!edit A.agda bad : N" "!edit A.agda bad = Set" "$(load @MAIN@)"

echo
if [ "$bad" -ne 0 ]; then
  echo "reload-oracle: $bad row(s) failed"
  exit 1
fi
echo "reload-oracle: all rows hold against agda 2.9.0"

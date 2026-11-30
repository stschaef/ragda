#!/usr/bin/env bash
# The sources behind the Mikan columns of the README's timing table, fetched at
# the commits that were timed.  Usage: bench/mikan-sources/fetch.sh <dir>
#
# Agda and ragda were timed on the same sources as Mikan wherever Agda accepts
# them (TypeTopology, agda-categories, agda-stdlib).  The cubical and ccl ports
# set Mikan-only options, so there Agda and ragda were timed on the originals.
#
#   Mikan            https://codeberg.org/1lab/mikan               76a45405
#   agda-categories  https://codeberg.org/amyliao/agda-categories  a9dc647c  (Mikan port)
#   agda-stdlib      https://codeberg.org/amyliao/agda-stdlib      15bdbce3  (v2.4-mikan, partial port)
#   cubical          https://codeberg.org/1lab/agda-cubical        383f7e46  (Mikan port)
#   ccl              https://github.com/um-catlab/cubical-categorical-logic 82334ffb
#                    + cubical-categorical-logic.patch (9 files)
#   TypeTopology     https://github.com/martinescardo/TypeTopology (snapshot of 2026-10-29)
#                    + TypeTopology.patch: drops --no-guardedness/--no-two-level from the
#                    .agda-lib, adds --no-import-sorts to InfinitePigeon (whose `Type = Set`
#                    clashes with Mikan's primitive Type), and leaves out the three modules
#                    listed in MIKAN-DROPPED.txt, with their importers (996 modules remain).
set -euo pipefail
out=${1:?usage: $0 <dir>}
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$out"; cd "$out"
get() {  # get <dir> <url> <commit>
  [ -d "$1" ] || git clone -q "$2" "$1"
  git -C "$1" checkout -q "$3"
}
get mikan            https://codeberg.org/1lab/mikan               76a45405e7eb39bc9cad707244ca0561c9f737f7
get agda-categories  https://codeberg.org/amyliao/agda-categories  a9dc647c8aa3d3a4ae5790e4dd25ffef1cae7122
get agda-stdlib      https://codeberg.org/amyliao/agda-stdlib      15bdbce33989e3eddf3a8a276ec85a1529c16e70
get agda-cubical     https://codeberg.org/1lab/agda-cubical        383f7e46822309451e4277f80c98f664358aa116
get cubical-categorical-logic https://github.com/um-catlab/cubical-categorical-logic 82334ffb8328d5029489c108010e9a893adda660
git -C cubical-categorical-logic apply "$here/cubical-categorical-logic.patch"
[ -d TypeTopology ] || git clone -q https://github.com/martinescardo/TypeTopology TypeTopology
git -C TypeTopology checkout -q "$(git -C TypeTopology rev-list -n1 --before=2026-10-29T23:59 HEAD)"
git -C TypeTopology apply --3way "$here/TypeTopology.patch"
echo "sources in $out"

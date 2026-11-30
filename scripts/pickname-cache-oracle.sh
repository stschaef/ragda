#!/usr/bin/env bash
# The primitive library's interface images are cached per user and read by
# every run, even under --ignore-interfaces.  What a run writes into them
# must not depend on what else that run checked.
#
# pickName refuses to let a program read a binder name it chose from a name
# some occurrence of which was respelled, and "respelled" is a mark an image
# carries.  An image used to carry every mark of the run that wrote it: a
# cubical run (Cubical.Data.Nat respells Nat before Agda.Builtin.Reflection
# is first checked) left Nat marked in the cached image of
# Agda.Builtin.Reflection, and from then on every file that reads a
# pickName-chosen binder over Nat was refused (86), cold or warm, until the
# cache was cleared.  An image now carries only the marks its own module's
# check made (QNames::respelled_by_module).
#
# Each row: a FRESH prim cache (RAGDA_PRIM_IFACE_DIR), then the first file,
# which must check and whose run writes the prim images, then the second,
# whose exit code must be what it is against a cache it wrote itself.
# Verdicts: PASS, or CACHE-DEPENDENT.  The files are pickname-oracle's.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/pickname-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
if [ ! -x "$ragda" ]; then echo "NO-RAGDA: $ragda is not an executable"; exit 1; fi
run() { # $1 = cache dir, $2 = module
  RAGDA_PRIM_IFACE_DIR="$1" "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$cases" -i "$prim" "$cases/$2.agda" >/dev/null 2>&1
}
bad=0
rows=0
for pair in "HelperRenamerThenReflection AccPlain" "HelperRenamerThenReflection RejPlain" \
            "HelperRenamerThenReflection AccRenamedUnused" "AccRenamedUnobserved AccPlain"; do
  set -- $pair
  first=$1; second=$2
  rm -rf "$work/own" "$work/shared"; mkdir -p "$work/own" "$work/shared"
  run "$work/own" "$second"; want=$?
  run "$work/shared" "$first"; f=$?
  run "$work/shared" "$second"; got=$?
  n=$(find "$work/shared" -name '*.agdai' | wc -l)
  if [ $f -ne 0 ]; then verdict=FIRST-FAILED; bad=1
  elif [ "$n" -eq 0 ]; then verdict=NO-PRIM-IMAGES; bad=1
  elif [ $got -eq $want ]; then verdict=PASS
  else verdict=CACHE-DEPENDENT; bad=1
  fi
  rows=$((rows + 1))
  printf "%-46s alone=%3s after=%3s  %s\n" "$first/$second" "$want" "$got" "$verdict"
done
if [ $rows -ne 4 ]; then echo "ROWS-MISSING: $rows of 4 rows ran"; bad=1; fi
exit $bad

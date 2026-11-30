#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# census.sh <libroot> <outdir> <sample-file> [extra-include...]
#
# Runs ragda on every module named in <sample-file>, ONE AT A TIME, each under
# MemoryMax=6G / RuntimeMaxSec=120, and writes <outdir>/census.tsv with
#   module  exit  wall  maxrss_kb  signal  first-line-of-output
# plus <outdir>/<module>.out (full output) and <module>.out.time (time -v).
#
# Never run this in parallel with anything heavy; never point it at a whole
# library.  Delete any `_build/ragda-*` directories it leaves inside the
# library afterwards (ragda writes interfaces next to an accepted module).
#
# Re-running the 2026-10 cubical census:
#   pristine cubical:  census.sh ~/cubical OUT/pristine sample-cub.txt
#   pristine ccl:      census.sh ~/cubical-categorical-logic OUT/cclpristine sample-ccl.txt
#   peeled:            peel.sh target/cubical-peel target/ccl-peel
#                      census.sh target/cubical-peel OUT/peel2 sample-cub.txt
#                      census.sh target/ccl-peel OUT/cclpeel sample-ccl.txt target/cubical-peel
here=$(cd "$(dirname "$0")" && pwd)
root=$1; out=$2; sample=$3; shift 3
mkdir -p "$out"; : > "$out/census.tsv"
while read -r m; do
  [ -z "$m" ] && continue
  f="$root/$(echo "$m" | tr . /).agda"
  o="$out/$m.out"
  r=$(bash "$here/run1.sh" "$f" "$o" "$root" "$@")
  if [ $? -eq 99 ] || [ -z "$r" ]; then echo "STOP: low memory before $m" >&2; free -g >&2; exit 99; fi
  first=$(grep -v '^ragda: -v' "$o" | head -1 | cut -c1-400)
  printf '%s\t%s\t%s\n' "$m" "$r" "$first" | tee -a "$out/census.tsv"
done < "$sample"

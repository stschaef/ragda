#!/usr/bin/env bash
# Warnings print the same whether the imports were checked from source or
# loaded from their interface images.
#
# A warning is rendered where it is raised (crate::warning_pretty), and what
# the term printer may print depends on state the imports left behind.  One
# such piece is PrintSites::display_origins: the modules a parameterless
# module application copied from.  Upstream's addDisplayForms gives every
# copy a display form back to its original, which this port does not make in
# a batch run, so a name of such a module is not printed at all (the warning
# loses its frame).  An importer that loads the applying module's image must
# refuse the same names, or it prints `M.P` where agda prints the copy's
# name: the interface carries the list (the DISPLAY_ORIGINS section).
#
# Each row is one file of warn-warm-oracle/cases not named Warm*.agda, run
# three times with ragda:
#   cold   --ignore-interfaces --no-write-interfaces
#   write  every Warm*.agda (the imports) into a fresh interface cache
#   warm   the row with that cache: it is checked, its imports are loaded
# PASS iff all three exit 0 and cold and warm print the same text.  A row
# whose name starts with Frame also requires the warning's frame to be
# printed, and one whose name starts with NoFrame requires it not to be, so
# a row cannot pass by printing nothing in both runs.
#
#   scripts/warn-warm-oracle.sh        (RAGDA=<binary> to test another build)
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/warn-warm-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
run() { ( cd "$cases" && systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
            timeout 60 "$ragda" -v0 "$@" ); }
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Warm*) continue ;; esac
  cache="$T/$n.cache"; mkdir -p "$cache"
  run --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$f" >"$T/cold" 2>/dev/null; c=$?
  w=0; for i in "$cases"/Warm*.agda; do RAGDA_IFACE_DIR="$cache" run -i . -i "$prim" "$i" >/dev/null 2>&1 || w=$?; done
  RAGDA_IFACE_DIR="$cache" run -i . -i "$prim" "$f" >"$T/warm" 2>/dev/null; m=$?
  frames=$(grep -c '^when checking' "$T/cold")
  if [ $c -ne 0 ] || [ $w -ne 0 ] || [ $m -ne 0 ]; then verdict=OVER-REJECT; bad=1
  elif ! cmp -s "$T/cold" "$T/warm"; then verdict=WARM-DIFFERS; bad=1
  elif [[ "$n" == Frame* ]] && [ "$frames" -eq 0 ]; then verdict=FRAME-MISSING; bad=1
  elif [[ "$n" == NoFrame* ]] && [ "$frames" -ne 0 ]; then verdict=FRAME-PRINTED; bad=1
  else verdict=PASS
  fi
  printf "%-28s cold=%3s write=%3s warm=%3s warnings=%s frames=%s  %s\n" \
    "$n" "$c" "$w" "$m" "$(grep -c 'warning: -W' "$T/cold")" "$frames" "$verdict"
  [ "$verdict" = WARM-DIFFERS ] && diff "$T/cold" "$T/warm" | head -8 | sed 's/^/    /'
done
exit $bad

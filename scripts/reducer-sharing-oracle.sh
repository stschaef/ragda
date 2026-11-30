#!/usr/bin/env bash
# Reducer sharing and constant factors: programs agda 2.9.0 checks quickly
# where the port has been far slower.  A row passes when ragda gives agda's
# verdict (Acc: exit 0; Rej: non-zero) within TWICE agda's recorded wall time
# (rows.tsv, measured once with agda's imports warm); a run past that is
# killed and reported SLOW, which fails the oracle like a wrong verdict.
# agda is not re-run here: its time and verdict are the recorded columns.
#
# The qs/ rows are cut-down copies of the grammars library's
# Theory.Instances.Bags.Quicksort.Tests: transports at Cubical's `Acc`
# nest 17-18 deep there and the same bases are reduced again and again.
# They need the grammars library and
# its two dependencies: GRAMMARS_ROOT, CCL_ROOT, QS_CUBICAL_ROOT.
#
# Interfaces go to a cache per binary under target/reducer-sharing-oracle,
# so the imports are checked once (a warm-up run capped at WARM_CAP seconds,
# not a row) and every row is timed warm, as agda's column is.
#
# KNOWN_SLOW rows print KNOWN-SLOW while they time out, and PASS (with
# KNOWN-NOW-PASSES failing the oracle, so the list is kept honest) once
# they do not.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
dir="$here/reducer-sharing-oracle"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work_root="${RAGDA_WORK:-$HOME/ragda-work}"
grammars="${GRAMMARS_ROOT:-$work_root/libs/grammars}"
ccl="${CCL_ROOT:-$work_root/cubical-categorical-logic-clone}"
cubical="${QS_CUBICAL_ROOT:-$work_root/cubical-clone}"
tt="${TT:-$work_root/libs/TypeTopology}"
warm_cap="${WARM_CAP:-155}"
KNOWN_SLOW=" "

stamp="$(sha1sum "$ragda" | cut -c1-12)"
cache="$root/target/reducer-sharing-oracle/$stamp"
mkdir -p "$cache/iface" "$cache/prim" "$cache/agda-dir"
printf '%s\n' "$grammars/grammar.agda-lib" "$ccl/cubical-categorical-logic.agda-lib" \
  "$cubical/cubical.agda-lib" "$tt/typetopology.agda-lib" > "$cache/agda-dir/libraries"

run() { # run SECONDS CASE-DIR FILE: exit code of ragda on the file, killed past SECONDS
  local secs="$1" cdir="$2" file="$3"
  ( cd "$dir/$cdir" && AGDA_DIR="$cache/agda-dir" RAGDA_IFACE_DIR="$cache/iface" \
      RAGDA_PRIM_IFACE_DIR="$cache/prim" \
      systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=6G -p MemorySwapMax=0 -- \
      timeout "$secs" "$ragda" -i "$prim" "$file" >/dev/null 2>&1 )
}

# Warm the imports once per binary: QsImports is the qs/ rows' common
# header, SharingWarm the tt/ rows' (TypeTopology's Ordinals cone; agda
# takes ~300 s cold, so its cap is TT_WARM_CAP).
if [ ! -e "$cache/warm-qs" ]; then
  run "$warm_cap" qs QsImports.agda && touch "$cache/warm-qs"
fi
if [ ! -e "$cache/warm-tt" ]; then
  run "${TT_WARM_CAP:-600}" tt SharingWarm.lagda && touch "$cache/warm-tt"
fi

bad=0
while IFS=$'\t' read -r n want asecs cdir file; do
  case "$n" in ''|'#'*) continue ;; esac
  cap="$(awk -v a="$asecs" 'BEGIN { c = 2 * a; printf "%d", (c == int(c)) ? c : int(c) + 1 }')"
  # The row's own interface is removed so that the row is checked, not loaded.
  base="${file%.agda}"; base="${base%.lagda}"
  find "$cache/iface" -name "${base}-*.agdai" ! -name "*.import.agdai" -delete 2>/dev/null
  t0=$(date +%s.%N)
  run "$cap" "$cdir" "$file"; r=$?
  secs="$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN { printf "%.1f", b - a }')"
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  known=0; [[ "$KNOWN_SLOW" == *" $n "* ]] && known=1
  if [ $r -eq 124 ] && [ $known -eq 1 ]; then verdict=KNOWN-SLOW
  elif [ $r -eq 124 ]; then verdict=SLOW; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-20s want=%-2s ragda=%-2s (%3s) %6ss of cap %4ss (agda %5ss)  %s\n" \
    "$n" "$want" "$rv" "$r" "$secs" "$cap" "$asecs" "$verdict"
done < "$dir/rows.tsv"
exit $bad

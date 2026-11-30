#!/usr/bin/env bash
# Peak RSS + wall time for ragda / agda / mikan over a fixed sample.
# Each binary runs alone, sequentially, on the same case, cold.
set -u
D=${D:?set D to the directory holding bench-set.txt}
AGDA=${AGDA_REFERENCE_REPO:-$HOME/agda}
MIKAN=${MIKAN:-${MIKAN_SRC:-$HOME/mikan}/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan}
RAGDA=${RAGDA:-$(cd "$(dirname "$0")/.." && pwd)/target/release/ragda}
TIME=${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}
PRIM=$AGDA/src/data/lib/prim
out=$1; start=$2; count=$3
: > $out
n=0
while read -r base; do
  n=$((n+1))
  [ $n -lt $start ] && continue
  [ $n -ge $((start+count)) ] && break
  f="$AGDA/test/Succeed/$base.agda"
  [ -f "$f" ] || continue
  # ragda NEEDS -i prim; agda and mikan must NOT get it
  r=$( { "$TIME" -f "%M %e" $RAGDA --ignore-interfaces --no-write-interfaces \
          -i "$AGDA/test/Succeed" -i "$PRIM" "$f" >/dev/null; } 2>&1 | tail -1 )
  a=$( { "$TIME" -f "%M %e" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
          agda --ignore-interfaces --no-default-libraries -i "$AGDA/test/Succeed" "$f" >/dev/null; } 2>&1 | tail -1 )
  m=$( { "$TIME" -f "%M %e" systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
          "$MIKAN" --ignore-interfaces --no-default-libraries -i "$AGDA/test/Succeed" "$f" >/dev/null; } 2>&1 | tail -1 )
  printf "%s\t%s\t%s\t%s\n" "$base" "$r" "$a" "$m" >> $out
done < $D/bench-set.txt
echo "BENCH-CHUNK-DONE $start"

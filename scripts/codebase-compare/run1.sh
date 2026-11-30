#!/usr/bin/env bash
# run1.sh agda|ragda <cwd> <file> <out-prefix> <MemoryMax> <timeout-sec>
#
# One checker run on one module, in its own systemd scope under ragda.slice
# (CPUWeight=50, the given MemoryMax), timed with GNU time -v.  The caller
# sets AGDA_DIR (both checkers) and RAGDA_IFACE_DIR (ragda) in the environment.
#
# Writes <out-prefix>.out (stdout+stderr) and <out-prefix>.time, and prints
#   status<TAB>exit<TAB>cpu_s<TAB>maxrss_kb<TAB>wall_s
# status: ok | exit<N> | timeout | oom | sig<N>.
#
# Waits (never starts) while the machine has < 10G available or, for agda,
# while ragda.slice holds >= 6G (the shared slice is capped at 18G in total).
checker=$1; cwd=$2; file=$3; out=$4; cap=$5; tmo=$6
here=$(cd "$(dirname "$0")" && pwd)
RAGDA=${RAGDA:-$here/../../target/release/ragda}
AGDA=${AGDA:-$(type -P agda || echo /run/current-system/sw/bin/agda)}
TIME=${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}
PRIM=${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}
slice_mem=/sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/ragda.slice/memory.current
limit=$((6 * 1024 * 1024 * 1024))
waited=0
# Under run.sh's job pool (MEMPOOL_UNIT set) the pool has already admitted this
# run against the slice's memory (scripts/lib/mempool.pl), so no second wait.
while [ -z "${MEMPOOL_UNIT:-}" ]; do
  avail=$(free -g | awk '/^Mem:/{print $7}')
  cur=$(cat "$slice_mem" 2>/dev/null || echo 0)
  if [ "$avail" -ge 10 ] && { [ "$checker" != agda ] || [ "$cur" -lt "$limit" ]; }; then break; fi
  [ $waited -eq 0 ] && echo "run1: waiting for memory (avail=${avail}G slice=$((cur >> 30))G)" >&2
  # memory.current counts the slice's page cache, which these runs fill with
  # interface files and which nothing reclaims while the machine has room.
  # Ask the kernel to reclaim the excess (cgroup v2 memory.reclaim): with no
  # swap in the slice only clean cache can go, never a running job's memory.
  if [ "$checker" = agda ] && [ "$cur" -ge "$limit" ]; then
    echo $(( cur - limit + (512 << 20) )) > "${slice_mem%/memory.current}/memory.reclaim" 2>/dev/null
    cur=$(cat "$slice_mem" 2>/dev/null || echo 0)
    [ "$avail" -ge 10 ] && [ "$cur" -lt "$limit" ] && break
  fi
  waited=1; sleep 15
done
case $checker in
  agda)  cmd=("$AGDA" "$file") ;;
  ragda) cmd=("$RAGDA" -i "$PRIM" "$file") ;;
  *) echo "run1: unknown checker $checker" >&2; exit 2 ;;
esac
cd "$cwd" || exit 2
systemd-run --user --scope -q --slice=ragda.slice ${MEMPOOL_UNIT:+--unit=$MEMPOOL_UNIT-$RANDOM} -p CPUWeight=50 -p MemoryMax="$cap" -p MemorySwapMax=0 -- \
  "$TIME" -v -o "$out.time" timeout -k 10 "$tmo" "${cmd[@]}" > "$out.out" 2>&1
ec=$?
cpu=$(awk -F': ' '/User time/{u=$2} /System time/{s=$2} END{printf "%.2f", u+s}' "$out.time" 2>/dev/null)
rss=$(awk -F': ' '/Maximum resident/{print $2}' "$out.time" 2>/dev/null)
wall=$(awk '/Elapsed \(wall/{print $NF}' "$out.time" 2>/dev/null | awk -F: '{s=0; for(i=1;i<=NF;i++) s=s*60+$i; printf "%.2f", s}')
tex=$(awk -F': ' '/Exit status/{print $2}' "$out.time" 2>/dev/null)
sig=$(grep -o 'terminated by signal [0-9]*' "$out.time" 2>/dev/null | awk '{print $NF}')
[ -n "$tex" ] && ec=$tex
if [ -n "$sig" ]; then ec=$((128 + sig)); fi
st=ok
if [ "$ec" = 124 ]; then st=timeout
elif [ "$ec" = 137 ] && [ -z "$rss" ]; then st=oom   # the scope itself was killed
elif [ -n "$sig" ] || [ "$ec" -ge 128 ]; then
  capk=$(numfmt --from=iec "$cap" 2>/dev/null); capk=$((capk / 1024))
  if [ "${sig:-$((ec-128))}" = 9 ] && [ -n "$rss" ] && [ "$rss" -ge $((capk * 9 / 10)) ]; then st=oom
  else st=sig${sig:-$((ec-128))}; fi
elif [ "$ec" != 0 ]; then st=exit$ec; fi
printf '%s\t%s\t%s\t%s\t%s\n' "$st" "$ec" "${cpu:-NA}" "${rss:-NA}" "${wall:-NA}"

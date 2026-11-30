#!/usr/bin/env bash
# matrix.sh: build each library with ragda, Agda 2.9.0 and Mikan, at -j1 and
# -j4, and record wall / CPU / peak memory / interfaces.  See README at the
# bottom of this header for the measurement rules.
#
#   RAGDA=<binary> scripts/matrix/matrix.sh
#
# Environment (all optional except RAGDA when ragda is in CHECKERS):
#   LIBS      libraries, default: TypeTopology 1lab stdlib cubical ccl grammars categories
#   CHECKERS  default "agda mikan ragda" (this order: agda's wall times set the
#             2x timeouts of the other two)
#   JOBS      default "1 4"
#   LIMIT     N>0: only the first N modules of the library (and the dependency
#             modules they import): the small end-to-end test.  Default 0 = all.
#   RUN       output name, default <date>-<time>; MATRIX_ROOT/out/$RUN/
#   RESUME=1  skip rows already in $OUT/rows.tsv (restart an interrupted run)
#   FRESH=1   recopy the library sources
#   AGDA MIKAN RAGDA   binaries
#   AGDA_TIMEOUT (s, default 14400)  FALLBACK_TIMEOUT (s, default 7200: ragda/
#             mikan rows when agda's row for the same -j did not finish)
#   DEPS_TIMEOUT (s, default 7200)   ROW_MEM (default 16G)
#   QUIET_BUSY (% cpu busy over 5 s, default 8)  QUIET_WAIT (s, default 1800)
#
# MEASUREMENT RULES (one rule for all rows)
#  * One library build = one checker run on MatrixAll.agda, a generated file
#    that imports every module of the library (and nothing else), run from the
#    library's root in a private copy.  The same input for all three checkers.
#  * DEPENDENCIES are built beforehand by the SAME checker, outside the timed
#    row: MatrixDeps.agda imports exactly the dependency modules the library
#    reaches (modgraph.pl's closure); its run is recorded as jobs=deps and is
#    not part of any row.  The timed row then checks only the library's own
#    modules.  Interface counts/bytes are the library's own modules only.
#  * COLD: before each row the library's own interfaces are deleted (the
#    library root's _build; for ragda the interface dir is restored to the
#    state right after the dependency run).  Source files are warm in the page
#    cache.
#  * One row at a time; before each the machine must be idle (cpu busy below
#    QUIET_BUSY percent over 5 s, >= 10G available), else the row waits up to
#    QUIET_WAIT s, then runs and is flagged LOADED.  busy%, loadavg recorded.
#  * Every run is its own systemd scope in ragda.slice (MemoryMax=$ROW_MEM,
#    no swap), under GNU time -v (wall, user, sys, maxrss of the largest
#    process) and the scope's memory.peak (whole tree, page cache included).
#  * Timeout: agda up to AGDA_TIMEOUT; ragda and mikan 2 x agda's wall for the
#    same -j.  OOM is recorded as OOM.  -j4 for all three (-j4 flag).
#  * ragda -jN: until its --help lists --parallel the -j4 row is NOT-YET.
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
. "$here/libs.sh"
M=${MATRIX_ROOT:-$RAGDA_WORK/matrix}
RUN=${RUN:-$(date +%Y%m%d-%H%M)}
OUT=$M/out/$RUN
LIBS=${LIBS:-$ALL_LIBS}; CHECKERS=${CHECKERS:-"agda mikan ragda"}; JOBS=${JOBS:-"1 4"}
LIMIT=${LIMIT:-0}; RESUME=${RESUME:-0}; FRESH=${FRESH:-0}
AGDA=${AGDA:-$RAGDA_WORK/agda-src/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Agda-2.9.0/x/agda/build/agda/agda}
# Tuned GHC RTS for agda and mikan (user decision 2026-11-27): the system agda is
# a debug+profiling build and both default to a 1 MB allocation area.
HS_RTS=${HS_RTS:--A256M}
# Newest Mikan (codeberg 1lab/mikan main), non-debug non-profiling cabal build in $RAGDA_WORK/mikan-src.
MIKAN=${MIKAN:-$RAGDA_WORK/mikan-bin/mikan}
RAGDA=${RAGDA:-}
AGDA_TIMEOUT=${AGDA_TIMEOUT:-14400}; FALLBACK_TIMEOUT=${FALLBACK_TIMEOUT:-7200}
DEPS_TIMEOUT=${DEPS_TIMEOUT:-7200}; ROW_MEM=${ROW_MEM:-16G}
QUIET_BUSY=${QUIET_BUSY:-8}; QUIET_WAIT=${QUIET_WAIT:-1800}
PRIM=${PRIM:-${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}}
mkdir -p "$OUT"
ROWS=$OUT/rows.tsv; IFACES=$OUT/ifaces.tsv
HDR=$'library\tchecker\tjobs\tstatus\trc\twall_s\tuser_s\tsys_s\tcpu_s\tmaxrss_kb\tcgroup_peak_kb\tmodules\tiface_files\tiface_bytes\tcontent_check\tbusy_pct\tload1\treason'
[ -f "$ROWS" ] || echo "$HDR" > "$ROWS"
[ -f "$IFACES" ] || printf 'library\tchecker\tjobs\tmodule\tbytes\tfiles\n' > "$IFACES"
log() { echo "[$(date +%H:%M:%S)] $*" >&2; }

ragda_parallel() { [ -n "$RAGDA" ] && "$RAGDA" --help 2>&1 | grep -q -- '--parallel'; }

# ---- machine state ----------------------------------------------------------
BUSY=NA; LOAD1=NA; LOADED=""
cpu_busy() {  # percent busy over 5 s
  local a b
  a=($(awk '/^cpu /{print $2+$3+$4+$7+$8, $2+$3+$4+$5+$6+$7+$8}' /proc/stat)); sleep 5
  b=($(awk '/^cpu /{print $2+$3+$4+$7+$8, $2+$3+$4+$5+$6+$7+$8}' /proc/stat))
  awk -v a0=${a[0]} -v a1=${a[1]} -v b0=${b[0]} -v b1=${b[1]} 'BEGIN{ d=b1-a1; x = (d>0) ? 100*(b0-a0)/d : 0; printf "%.1f", x }'
}
wait_quiet() {
  local t0=$SECONDS avail
  LOADED=""
  while :; do
    avail=$(free -g | awk '/^Mem:/{print $7}'); BUSY=$(cpu_busy); LOAD1=$(cut -d' ' -f1 /proc/loadavg)
    if [ "$avail" -ge 10 ] && awk -v b="$BUSY" -v q="$QUIET_BUSY" 'BEGIN{exit !(b < q)}'; then return; fi
    if [ $((SECONDS - t0)) -ge "$QUIET_WAIT" ]; then LOADED=LOADED; log "machine not quiet (busy=$BUSY% avail=${avail}G): running anyway, row flagged"; return; fi
    sleep 15
  done
}

# ---- sources ---------------------------------------------------------------
src_hash() { (cd "$1" && find . -path ./.git -prune -o -path '*/_build' -prune -o -type f \( -name '*.agda' -o -name '*.lagda*' -o -name '*.agda-lib' \) -print0 | sort -z | xargs -0 sha1sum) | sha1sum | cut -c1-12; }
prep_lib() {  # fresh copies under $M/src/<lib>/<i>, the graph, the selection
  local lib=$1 roots i r s
  roots=($(lib_roots "$lib")); LIBFILE_EDIT=$(lib_edit "$lib")
  s=$M/src/$lib
  if [ "$FRESH" = 1 ] || [ ! -f "$s/.done" ]; then
    log "copying $lib sources"
    rm -rf "$s"; mkdir -p "$s"; : > "$s/sources.txt"
    i=0
    for r in "${roots[@]}"; do
      mkdir -p "$s/$i"
      rsync -a --exclude=.git --exclude=_build "$r/" "$s/$i/"
      printf '%s\t%s\t%s\n' "$i" "$r" "$(src_hash "$r")" >> "$s/sources.txt"
      i=$((i + 1))
    done
    if [ -n "$LIBFILE_EDIT" ]; then for lf in "$s"/*/*.agda-lib; do perl -pi -e "$LIBFILE_EDIT" "$lf"; done; fi
    touch "$s/.done"
  fi
  local rs=(); for i in $(seq 0 $((${#roots[@]} - 1))); do rs+=("$s/$i"); done
  perl "$here/modgraph.pl" "${rs[@]}" > "$s/graph.tsv" || return 1
  mkdir -p "$OUT/$lib"
  if [ "${MIKAN_VARIANT:-0}" = 1 ]; then   # modules Mikan lacks the features for, and their importers, are not part of the variant
    perl "$here/drop.pl" "$s/graph.tsv" "$OUT/$lib/variant-dropped.tsv" "$s"/*/MIKAN-DROPPED.txt > "$s/graph.f" && mv "$s/graph.f" "$s/graph.tsv"
  fi
  perl "$here/select.pl" "$s/graph.tsv" "$LIMIT" > "$OUT/$lib/select.tsv"
  INC=$(awk -F'\t' '$1=="INC"{print $2}' "$OUT/$lib/select.tsv")
  awk -F'\t' '$1=="OWN"{print $2}' "$OUT/$lib/select.tsv" > "$OUT/$lib/own.txt"
  awk -F'\t' '$1=="DEP"{print $2}' "$OUT/$lib/select.tsv" > "$OUT/$lib/dep.txt"
  NROOTS=${#roots[@]}
}

prep_work() {  # prep_work lib checker : the checker's private copy, helper modules, AGDA_DIR
  local lib=$1 ck=$2 w=$M/work/$1/$2 i
  W=$w; rm -rf "$w"; mkdir -p "$w"
  for i in $(seq 0 $((NROOTS - 1))); do rsync -a "$M/src/$lib/$i/" "$w/$i/"; done
  mkdir -p "$w/agda-dir"; : > "$w/agda-dir/libraries"
  for i in $(seq 0 $((NROOTS - 1))); do ls "$w/$i"/*.agda-lib >> "$w/agda-dir/libraries"; done
  export AGDA_DIR=$w/agda-dir
  { opts=$(perl "$here/infective.pl" "$M/src/$lib/graph.tsv" "$M/src/$lib" "$OUT/$lib/own.txt" "$ck"); [ -n "$opts" ] && echo "{-# OPTIONS $opts #-}"; echo "module MatrixAll where"; sed 's/^/import /' "$OUT/$lib/own.txt"; } > "$w/0/$INC/MatrixAll.agda"
  HAVE_DEPS=0
  if [ -s "$OUT/$lib/dep.txt" ]; then
    HAVE_DEPS=1
    { opts=$(perl "$here/infective.pl" "$M/src/$lib/graph.tsv" "$M/src/$lib" "$OUT/$lib/dep.txt" "$ck"); [ -n "$opts" ] && echo "{-# OPTIONS $opts #-}"; echo "module MatrixDeps where"; sed 's/^/import /' "$OUT/$lib/dep.txt"; } > "$w/0/$INC/MatrixDeps.agda"
  fi
  if [ "$ck" = ragda ]; then mkdir -p "$w/ifc"; export RAGDA_IFACE_DIR=$w/ifc; fi
  if [ "$ck" = mikan ]; then mikan_drop_flags "$lib"; fi
}
# Mikan flag rule (user-approved 2026-11-27; Mikan only): each `--no-X` flag of the
# library's .agda-lib that Mikan's option parser rejects on a one-line module is
# dropped from Mikan's private copy of the .agda-lib, one flag at a time.  Source
# code and every other flag stay untouched.  Dropped flags are listed in
# $OUT/<lib>/mikan-dropped.txt, in run.txt and (from there) in summary.md.
mikan_probe() {  # mikan_probe <flag> : exit 0 if Mikan accepts it; else prints its message
  local fl=$1 pd=$M/mikan-probe msg rc
  rm -rf "$pd"; mkdir -p "$pd/agda-dir"; : > "$pd/agda-dir/libraries"; echo 'module Probe where' > "$pd/Probe.agda"
  msg=$( cd "$pd" && AGDA_DIR=$pd/agda-dir systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=2G -- timeout 120 "$MIKAN" "$fl" Probe.agda 2>&1 ); rc=$?
  rm -rf "$pd"
  [ $rc = 0 ] || { echo "$msg" | tr '\n' ' ' | sed 's/  */ /g' | cut -c1-200; return 1; }
}
mikan_drop_flags() {  # mikan_drop_flags <lib> : edits the .agda-lib copies under $W
  local lib=$1 lf fl why n
  mkdir -p "$OUT/$lib"; : > "$OUT/$lib/mikan-dropped.txt"
  for lf in "$W"/*/*.agda-lib; do
    for fl in $(perl -0777 -ne 'if (/^flags\s*:(.*?)(?=^\S[^\n]*:|\z)/ms) { print "$_\n" for grep { /^--no-\S+$/ } split " ", $1 }' "$lf"); do
      why=$(mikan_probe "$fl") && continue
      FL=$fl perl -0777 -pi -e 's{(^flags\s*:.*?)(?=^\S[^\n]*:|\z)}{ my $b = $1; $b =~ s/(?<!\S)\Q$ENV{FL}\E(?!\S)//; $b }mse' "$lf"
      echo "$fl [$(basename "$lf")]: $why" >> "$OUT/$lib/mikan-dropped.txt"
    done
  done
  n=$(grep -c . "$OUT/$lib/mikan-dropped.txt")
  echo "mikan flag rule, $lib: dropped $n --no-X flag(s) from the .agda-lib: $(cut -d' ' -f1 "$OUT/$lib/mikan-dropped.txt" | sort -u | tr '\n' ' ')" >> "$OUT/run.txt"
}
wipe_own() {  # cold start for the library's own modules
  local w=$W
  case $CK in
    ragda) rm -rf "$w/ifc"; if [ -d "$w/ifc.deps" ]; then cp -a "$w/ifc.deps" "$w/ifc"; else mkdir -p "$w/ifc"; fi ;;
    *) rm -rf "$w/0/_build" ;;
  esac
}

# ---- one timed run --------------------------------------------------------
# run_timed <prefix> <timeout> <jobs|0> <target-module-file-rel>
# sets ST RC WALL USER SYS RSS PEAK
build_cmd() {  # build_cmd <jobs> <target>  -> CMD
  local j=$1 t=$2 jf=()
  [ "$j" != 1 ] && [ "$j" != 0 ] && jf=("-j$j")
  case $CK in
    agda)  CMD=("$AGDA" "${jf[@]}" "$t" +RTS $HS_RTS -RTS) ;;
    mikan) CMD=("$MIKAN" "${jf[@]}" "$t" +RTS $HS_RTS -RTS) ;;
    ragda) CMD=("$RAGDA" "${jf[@]}" -i "$PRIM" "$t") ;;
  esac
}
run_timed() {
  local p=$1 tmo=$2 cwd=$3; shift 3
  rm -f "$p".{out,time,peak,events}
  local t0=$(date +%s.%N)
  ( cd "$cwd" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax="$ROW_MEM" -p MemorySwapMax=0 -- \
      bash "$here/timed-inner.sh" "$p" "$tmo" "$@" ) > /dev/null 2>&1
  RC=$?
  local t=$p.time
  USER=NA; SYS=NA; WALL=NA; RSS=NA; PEAK=NA
  if [ -s "$t" ]; then
    USER=$(awk -F': ' '/User time/{print $2}' "$t"); SYS=$(awk -F': ' '/System time/{print $2}' "$t")
    WALL=$(awk '/Elapsed \(wall/{print $NF}' "$t" | awk -F: '{s=0; for(i=1;i<=NF;i++) s=s*60+$i; printf "%.2f", s}')
    RSS=$(awk -F': ' '/Maximum resident/{print $2}' "$t")
  fi
  [ "$WALL" = NA ] && WALL=$(awk -v a="$t0" -v b="$(date +%s.%N)" 'BEGIN{printf "%.2f", b-a}')   # killed scope: no GNU time report; driver-measured
  [ -s "$p.peak" ] && PEAK=$(( $(cat "$p.peak") / 1024 ))
  local oom=0; [ -s "$p.events" ] && oom=$(awk '{print $2}' "$p.events")
  if [ "$oom" != 0 ] && [ "$oom" != "" ] || { { [ $RC = 137 ] || [ $RC = 143 ]; } && [ ! -s "$t" ]; }; then ST=OOM; why_oom="killed at the $ROW_MEM cap"
  elif [ $RC = 124 ]; then ST=TIMEOUT
  elif [ $RC = 0 ]; then ST=OK
  else ST=REJECTED; fi
}
first_error() {  # first_error <out>  : the first error, one line
  local o=$1 e
  e=$(grep -m1 -n -E 'error:|unimplemented|panicked|^Error|Cannot read' "$o" 2>/dev/null | head -1)
  if [ -n "$e" ]; then
    local n=${e%%:*}
    sed -n "${n},$((n + 3))p" "$o" | tr '\n\t' '  ' | sed 's/  */ /g' | cut -c1-500
  else tail -2 "$o" 2>/dev/null | tr '\n\t' '  ' | cut -c1-300; fi
}
count_modules() {  # modules the run reported checking (Matrix helper modules excluded)
  grep -E "^ *(\( *[0-9]+/[0-9]+\) )?Checking " "$1" 2>/dev/null | sed -E "s/^ *(\( *[0-9]+\/[0-9]+\) )?Checking ([^ ]+).*/\2/" | grep -v "^Matrix" | sort -u | wc -l
}

# ---- one row -------------------------------------------------------------
emit() {  # emit <fields...> : append one row
  local IFS=$'\t'; echo "$*" >> "$ROWS"
}
have_row() { [ "$RESUME" = 1 ] && awk -F'\t' -v l="$1" -v c="$2" -v j="$3" '$1==l && $2==c && $3==j {f=1} END{exit !f}' "$ROWS"; }
agda_wall() { awk -F'\t' -v l="$1" -v j="$2" '$1==l && $2=="agda" && $3==j && $4=="OK" {print $6; exit}' "$ROWS"; }

do_deps() {  # the dependencies, by the same checker, outside the timed rows
  local lib=$1 tgt p=$OUT/$lib/logs/$CK-deps j=4
  [ "$HAVE_DEPS" = 1 ] || { DEPS_OK=1; return; }
  mkdir -p "$OUT/$lib/logs"
  [ "$CK" = ragda ] && ! ragda_parallel && j=1
  tgt=$INC/MatrixDeps.agda; tgt=${tgt#./}
  wait_quiet
  build_cmd "$j" "$tgt"
  log "$lib $CK deps (-j$j, $(wc -l < "$OUT/$lib/dep.txt") modules)"
  run_timed "$p" "$DEPS_TIMEOUT" "$W/0" "${CMD[@]}"
  local why=""; [ "$ST" != OK ] && why=$(first_error "$p.out")
  emit "$lib" "$CK" deps "$ST" "$RC" "$WALL" "$USER" "$SYS" "$(awk -v u="$USER" -v s="$SYS" 'BEGIN{printf "%.2f", u+s}')" "$RSS" "$PEAK" "$(count_modules "$p.out")" - - - "$BUSY" "$LOAD1" "$why"
  if [ "$ST" = OK ]; then
    DEPS_OK=1
    [ "$CK" = ragda ] && { rm -rf "$W/ifc.deps"; cp -a "$W/ifc" "$W/ifc.deps"; }
  else DEPS_OK=0; DEPS_WHY="[dependencies] $why ($ST)"; fi
}

do_row() {  # do_row lib jobs
  local lib=$1 j=$2 p=$OUT/$lib/logs/$CK-j$2 tgt tmo content="" why=""
  mkdir -p "$OUT/$lib/logs" "$OUT/$lib/content"
  if have_row "$lib" "$CK" "$j"; then log "$lib $CK -j$j: already recorded"; return; fi
  if [ "$CK" = ragda ] && [ "$j" != 1 ] && ! ragda_parallel; then
    emit "$lib" "$CK" "$j" NOT-YET - - - - - - - - - - - - - "ragda has no -j/--parallel yet"; return
  fi
  if [ "${DEPS_OK:-1}" != 1 ]; then
    emit "$lib" "$CK" "$j" REJECTED - - - - - - - - - - - - - "$DEPS_WHY"; return
  fi
  if [ "$CK" = agda ]; then tmo=$AGDA_TIMEOUT
  else
    local aw; aw=$(agda_wall "$lib" "$j")
    if [ -n "$aw" ]; then tmo=$(awk -v w="$aw" -v f="${TIMEOUT_FLOOR:-10}" 'BEGIN{t = 2*w; if (t < f) t = f; printf "%d", t + 1}'); else tmo=$FALLBACK_TIMEOUT; why="[timeout $FALLBACK_TIMEOUT s: no agda reference] "; fi
  fi
  tgt=$INC/MatrixAll.agda; tgt=${tgt#./}
  wipe_own
  wait_quiet
  build_cmd "$j" "$tgt"
  log "$lib $CK -j$j (timeout ${tmo}s, busy=$BUSY% load=$LOAD1)"
  run_timed "$p" "$tmo" "$W/0" "${CMD[@]}"
  [ "$ST" != OK ] && why+=$(first_error "$p.out")
  [ "$ST" = OOM ] && why="[OOM at $ROW_MEM] $why"
  [ -n "$LOADED" ] && why="[LOADED] $why"
  local nmod; nmod=$(count_modules "$p.out")
  # interfaces: the library's own modules
  perl "$here/ifaces.pl" "$CK" "$W" "$M/src/$lib/graph.tsv" "$OUT/$lib/own.txt" "$W/ifc" "$W/ifc.deps" > "$p.ifaces"
  awk -F'\t' -v l="$lib" -v c="$CK" -v j="$j" '{print l "\t" c "\t" j "\t" $0}' "$p.ifaces" >> "$IFACES"
  local nf nb; nf=$(awk -F'\t' '{s+=$3} END{print s+0}' "$p.ifaces"); nb=$(awk -F'\t' '{s+=$2} END{print s+0}' "$p.ifaces")
  # content, through the checker's own reader (not timed)
  case $CK in
    *)
      if [ "$nf" = 0 ]; then content="NO-INTERFACES"
      elif [ "${CONTENT:-1}" = 0 ]; then content="SKIPPED"   # CONTENT=0: correctness probes skip the content dump
      else
        grep -v "^?" "$p.ifaces" | cut -f1 > "$p.mods"
        local bin=$AGDA; [ "$CK" = mikan ] && bin=$MIKAN; local rdir=""
        # ragda: its interaction load writes interfaces, so it gets a scratch copy of the interface dir (the measured one stays as built)
        if [ "$CK" = ragda ]; then bin="$RAGDA -i $PRIM"; rdir=$W/ifc.content; rm -rf "$rdir"; cp -a "$W/ifc" "$rdir"; fi
        local c=$OUT/$lib/content/$CK-j$j
        [ -n "$rdir" ] && export RAGDA_IFACE_DIR=$rdir
        local res
        res=$( ( cd "$W/0" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -p MemorySwapMax=0 -- \
                  timeout -k 10 3600 perl "$here/content.pl" dump "$bin" "$W/0" "$INC" "$p.mods" "$c" ) 2>&1 | tail -1 )
        [ -n "$rdir" ] && { rm -rf "$rdir"; export RAGDA_IFACE_DIR=$W/ifc; }
        rm -f "$c.raw" "$c.cmds"; xz -f "$c.txt" 2> /dev/null
        # drop what the content run itself wrote
        rm -f "$W/0/_build/2.9.0/$CK/$INC/MatrixContents."* 2> /dev/null; find "$W/0/_build" -name 'MatrixContents.*' -delete 2> /dev/null
        case $res in
          OK*)
            if [ "$CK" = agda ] && [ "$j" = 1 ]; then content="REFERENCE n=${res#OK }"
            elif [ "$CK" = agda ]; then content="vs agda-j1: $(perl "$here/content.pl" compare "$OUT/$lib/content/agda-j1.tsv" "$c.tsv")"
            else content="vs agda-j$j: $(perl "$here/content.pl" compare "$OUT/$lib/content/agda-j$j.tsv" "$c.tsv")"; fi ;;
          *) content="DUMP-FAILED: ${res:0:200}" ;;
        esac
      fi ;;
  esac
  emit "$lib" "$CK" "$j" "$ST" "$RC" "$WALL" "$USER" "$SYS" "$(awk -v u="$USER" -v s="$SYS" 'BEGIN{printf "%.2f", u+s}')" "$RSS" "$PEAK" "$nmod" "$nf" "$nb" "$content" "$BUSY" "$LOAD1" "$why"
  log "$lib $CK -j$j $ST rc=$RC wall=${WALL}s cpu=$(awk -v u="$USER" -v s="$SYS" 'BEGIN{printf "%.0f", u+s}')s rss=${RSS}KB mods=$nmod ifaces=$nf"
}

# ---- main ----------------------------------------------------------------
case " $CHECKERS " in *" ragda "*) [ -x "$RAGDA" ] || { echo "matrix.sh: set RAGDA=<ragda binary>" >&2; exit 2; } ;; esac
{ echo "run $RUN  start $(date -Is)  LIMIT=$LIMIT  LIBS=$LIBS"
  echo "agda  $AGDA  $($AGDA --numeric-version 2>&1)  rts-way=$($AGDA +RTS --info 2>&1 | sed -n 's/.*"RTS way", "\([^"]*\)".*/\1/p')"
  echo "ghc-rts-options (agda and mikan): +RTS $HS_RTS -RTS"
  echo "mikan $MIKAN  $($MIKAN --version 2>&1 | head -1)"
  [ "${MIKAN_VARIANT:-0}" = 1 ] && echo "variant mikan-variant  sources: Mikan-patched copies under $V (checker rows below are <checker>@mikan-variant)"
  [ -n "$RAGDA" ] && echo "ragda $RAGDA  $(sha1sum "$RAGDA" | cut -c1-12)  parallel=$(ragda_parallel && echo yes || echo no)"
  echo "machine $(lscpu | awk -F: '/Model name/{gsub(/^ +/,"",$2); print $2}'), $(nproc) threads, $(free -g | awk '/^Mem:/{print $2}')G"; } >> "$OUT/run.txt"
for lib in $LIBS; do
  prep_lib "$lib" || { log "$lib: setup failed"; continue; }
  log "== $lib: $(wc -l < "$OUT/$lib/own.txt") own modules, $(wc -l < "$OUT/$lib/dep.txt") dependency modules"
  for CK in $CHECKERS; do
    prep_work "$lib" "$CK"
    DEPS_OK=1; DEPS_WHY=""
    do_deps "$lib"
    for j in $JOBS; do do_row "$lib" "$j"; done
  done
done
perl "$here/report.pl" "$OUT" > "$OUT/summary.md"
log "done: $OUT/rows.tsv $OUT/ifaces.tsv $OUT/summary.md"

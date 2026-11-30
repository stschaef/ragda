#!/usr/bin/env bash
# bench-libraries.sh: reproduce the README's timing table on another machine.
#
#   scripts/bench-libraries.sh [--ragda PATH] [--agda PATH] [--mikan PATH]
#       [--jobs "1 4 6"] [--libs "stdlib cubical ..."] [--work DIR] [--runs N]
#       [--method all|build-library] [--fetch-only]
#
# Defaults: ragda, agda and mikan from PATH (Mikan is optional and skipped if
# absent), --jobs "1 4", all seven libraries, --work ./bench-work, --runs 1,
# --method all.
# Libraries: TypeTopology 1lab stdlib cubical ccl grammars categories.
# Runs on Linux and macOS (bash 3.2, BSD userland); needs git, perl and,
# for peak memory, /usr/bin/time (BSD -l or GNU -v; without one only wall
# time is recorded).
#
# Sources, at the commits the README timed:
#   TypeTopology  https://github.com/martinescardo/TypeTopology              43157f4b
#   1lab          https://github.com/the1lab/1lab                            642561ae
#   agda-stdlib   https://github.com/agda/agda-stdlib                        317edd8d
#   cubical       https://github.com/agda/cubical                            92166033
#   ccl           https://github.com/um-catlab/cubical-categorical-logic     82334ffb  (needs cubical)
#   grammars      https://github.com/stschaef/grammars-and-semantic-actions  1ea1fe2c  (library root src/; needs ccl, cubical)
#   categories    https://github.com/agda/agda-categories                    d4a56565  (needs agda-stdlib)
# agda-categories' .agda-lib asks for standard-library-2.4; as in the timed
# runs it is edited to ask for standard-library, which resolves to the
# agda-stdlib above.  The grammars commit is a work-in-progress commit that
# was not on the public um-catlab/grammars-and-semantic-actions repository
# when this script was written; if it cannot be fetched, set GRAMMARS_URL to
# a repository that has it, or leave grammars out of --libs.
#
# Method (as in the README's runs):
#  * Before every timed build all _build directories under the work dir are
#    deleted, so both checkers start without any interfaces.
#  * AGDA_DIR points at a fresh directory whose `libraries` file lists just
#    the library and its dependencies, so no user configuration is read.
#  * Dependencies (cubical for ccl, ...) are checked first by the same
#    checker, untimed: a generated module BenchDeps imports exactly the
#    dependency modules the library reaches.  It is removed again before the
#    timed build.
#  * The timed build is `<checker> [-jN] <inc>/BenchAll.agda` run from the
#    library root, where the generated module BenchAll imports every module
#    of the library (as MatrixAll does in scripts/matrix/matrix.sh).  With
#    --method build-library it is `<checker> [-jN] --build-library` instead:
#    the same modules, but ragda checks them more slowly that way at -j1.
#    Agda and Mikan get `+RTS -A256M -RTS`.  -j1 passes no -j.
#  * Wall time is measured around the run, peak memory is the maximum
#    resident set size reported by time(1).
#
# Mikan (only when a mikan binary is given or on PATH): the sources of the
# README's Mikan table, fetched by bench/mikan-sources/fetch.sh.  The
# TypeTopology variant leaves out the modules in its MIKAN-DROPPED.txt and
# every module that imports one (996 modules remain); it is built through a
# BenchAll that imports exactly the remaining modules, whatever --method says.
# agda-categories' Mikan port is built like the main table.  Both are timed with Agda, Mikan and ragda.  The Mikan ports of
# cubical and of ccl are timed with Mikan only; the table puts them next to
# Agda and ragda on the originals, as the README does.
#
# Environment: RUN_PREFIX (prepended to every checker run, e.g. a systemd-run
# memory cap), RAGDA_ARGS (extra ragda arguments), HS_RTS (default -A256M),
# TIME_BIN (a time(1) to use), GRAMMARS_URL, Agda_datadir (for a ragda
# binary that is not the Nix package: a directory containing lib/prim).
#
# Output: <work>/results.tsv (every run, also kept as results-<date>.tsv),
# <work>/logs/, and a Markdown table on stdout (also <work>/results.md).
set -u

here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/.." && pwd)
ALL_LIBS="TypeTopology 1lab stdlib cubical ccl grammars categories"

RAGDA=""; AGDA=""; MIKAN=""; JOBS="1 4"; LIBS=$ALL_LIBS; WORK=./bench-work; RUNS=1; FETCH_ONLY=0; METHOD=all
usage() { sed -n '2,6p' "$0" | sed 's/^# \{0,1\}//' >&2; exit 2; }
while [ $# -gt 0 ]; do
  case $1 in
    --ragda) RAGDA=$2; shift 2 ;;
    --agda)  AGDA=$2; shift 2 ;;
    --mikan) MIKAN=$2; shift 2 ;;
    --jobs)  JOBS=$2; shift 2 ;;
    --libs)  LIBS=$2; shift 2 ;;
    --work)  WORK=$2; shift 2 ;;
    --runs)  RUNS=$2; shift 2 ;;
    --method) METHOD=$2; shift 2 ;;
    --fetch-only) FETCH_ONLY=1; shift ;;
    -h|--help) usage ;;
    *) echo "bench-libraries.sh: unknown argument $1" >&2; usage ;;
  esac
done
case $METHOD in all|build-library) ;; *) echo "bench-libraries.sh: --method is all or build-library" >&2; exit 2 ;; esac
for l in $LIBS; do
  case " $ALL_LIBS " in *" $l "*) ;; *) echo "bench-libraries.sh: unknown library $l (known: $ALL_LIBS)" >&2; exit 2 ;; esac
done

log() { echo "[$(date +%H:%M:%S)] $*" >&2; }
die() { echo "bench-libraries.sh: $*" >&2; exit 1; }

# binaries: an explicit path, else PATH; made absolute since runs change directory
resolve() {  # resolve <given> <name>
  local p=$1
  [ -n "$p" ] || p=$(command -v "$2" 2>/dev/null) || return 1
  case $p in /*) ;; */*) p=$(pwd)/$p ;; *) p=$(command -v "$p" 2>/dev/null) || return 1 ;; esac
  [ -x "$p" ] || return 1
  echo "$p"
}
MIKAN_GIVEN=$MIKAN
if [ "$FETCH_ONLY" = 0 ]; then
  RAGDA=$(resolve "$RAGDA" ragda) || die "no ragda binary (use --ragda PATH)"
  AGDA=$(resolve "$AGDA" agda) || die "no agda binary (use --agda PATH)"
fi
MIKAN=$(resolve "$MIKAN" mikan) || { [ -n "$MIKAN_GIVEN" ] && die "mikan binary $MIKAN_GIVEN not found"; MIKAN=""; }
HS_RTS=${HS_RTS:--A256M}
RAGDA_ARGS=${RAGDA_ARGS:-}
RUN_PREFIX=${RUN_PREFIX:-}
GRAMMARS_URL=${GRAMMARS_URL:-https://github.com/stschaef/grammars-and-semantic-actions}

mkdir -p "$WORK" || die "cannot create $WORK"
WORK=$(cd "$WORK" && pwd)
L=$WORK/libs; MS=$WORK/mikan-sources; G=$WORK/graph; LOGS=$WORK/logs
mkdir -p "$L" "$G" "$LOGS"

now() { perl -MTime::HiRes=time -e 'printf "%.2f\n", time'; }

# ---- sources ---------------------------------------------------------------
lib_src() {  # lib_src <lib> -> "dir url commit"
  case $1 in
    TypeTopology) echo "TypeTopology https://github.com/martinescardo/TypeTopology 43157f4b32b1fc272739596f2116878fbfca6760" ;;
    1lab)         echo "1lab https://github.com/the1lab/1lab 642561ae0d8ae00619c178bbdb876fdec0a90714" ;;
    stdlib)       echo "agda-stdlib https://github.com/agda/agda-stdlib 317edd8d0a57e2972ed78835d1bc89754a435ef7" ;;
    cubical)      echo "cubical https://github.com/agda/cubical 92166033326aa59800a580b428125f3c654b5e45" ;;
    ccl)          echo "cubical-categorical-logic https://github.com/um-catlab/cubical-categorical-logic 82334ffb8328d5029489c108010e9a893adda660" ;;
    grammars)     echo "grammars-and-semantic-actions $GRAMMARS_URL 1ea1fe2c3fcfe2ac414e3a7e44625244a09e4528" ;;
    categories)   echo "agda-categories https://github.com/agda/agda-categories d4a565650d0105945c3311b1e885b6b79fdcca73" ;;
  esac
}
lib_needs() {  # the libraries a library needs, its own first
  case $1 in
    ccl)        echo "ccl cubical" ;;
    grammars)   echo "grammars ccl cubical" ;;
    categories) echo "categories stdlib" ;;
    *)          echo "$1" ;;
  esac
}
fetch_repo() {  # fetch_repo <dir> <url> <commit>: shallow fetch of one commit, full fetch if the server refuses
  local d=$1 url=$2 c=$3
  # never stop for a password (credential helpers still apply)
  export GIT_TERMINAL_PROMPT=0; unset GIT_ASKPASS SSH_ASKPASS
  if [ ! -d "$d/.git" ]; then
    mkdir -p "$d" && git -C "$d" init -q && git -C "$d" remote add origin "$url" || return 1
  fi
  if ! git -C "$d" cat-file -e "$c^{commit}" 2>/dev/null; then
    log "fetching $url at ${c%"${c#????????}"}"
    git -C "$d" fetch -q --depth 1 origin "$c" 2>/dev/null || git -C "$d" fetch -q origin || return 1
  fi
  git -C "$d" checkout -q -f "$c"
}
FETCHED=" "
fetch_lib() {  # fetch_lib <lib>: the library at its commit, with the .agda-lib edit
  local dir url c
  case "$FETCHED" in *" $1 "*) return 0 ;; esac
  set -- "$1" $(lib_src "$1"); dir=$2; url=$3; c=$4
  fetch_repo "$L/$dir" "$url" "$c" || { log "could not fetch $1 ($url at $c)"; return 1; }
  if [ "$1" = categories ]; then
    perl -pi -e 's/standard-library-2\.4/standard-library/' "$L/$dir"/*.agda-lib
  fi
  FETCHED="$FETCHED$1 "
}
lib_root() {  # the directory holding the library's .agda-lib
  local dir; dir=$(lib_src "$1" | cut -d' ' -f1)
  case $1 in grammars) echo "$L/$dir/src" ;; *) echo "$L/$dir" ;; esac
}
fetch_mikan_sources() {
  [ -f "$MS/.fetched" ] && return 0
  log "fetching the Mikan sources (bench/mikan-sources/fetch.sh)"
  rm -rf "$MS"
  bash "$repo/bench/mikan-sources/fetch.sh" "$MS" >&2 && touch "$MS/.fetched"
}

# ---- targets -----------------------------------------------------------------
# A target is one library build: a key (a library name, or mk-* for the Mikan
# sources), its root and dependency roots, the checkers that build it, and
# the modules it leaves out (the TypeTopology variant).  target <key> sets
# T_ROOTS T_NROOTS T_CHECKERS T_DROP.
target() {
  local n
  T_ROOTS=""; T_DROP=""
  case $1 in
    mk-TypeTopology) T_ROOTS="$MS/TypeTopology"; T_DROP="$MS/TypeTopology/MIKAN-DROPPED.txt"; T_CHECKERS="agda mikan ragda" ;;
    mk-categories)   T_ROOTS="$MS/agda-categories $MS/agda-stdlib"; T_CHECKERS="agda mikan ragda" ;;
    mk-cubical)      T_ROOTS="$MS/agda-cubical"; T_CHECKERS="mikan" ;;
    mk-ccl)          T_ROOTS="$MS/cubical-categorical-logic $MS/agda-cubical"; T_CHECKERS="mikan" ;;
    *) for n in $(lib_needs "$1"); do T_ROOTS="$T_ROOTS $(lib_root "$n")"; done; T_CHECKERS="agda ragda" ;;
  esac
  set -- $T_ROOTS; T_NROOTS=$#
}
# graph <key>: the module graph (modgraph.pl), the variant drop (drop.pl) and
# the selection (select.pl) of scripts/matrix; sets INC and writes
# $G/<key>/own.txt, dep.txt.  Cached.
graph() {
  local k=$1 g=$G/$1 i=0 r roots=""
  if [ ! -f "$g/.done" ]; then
    rm -rf "$g"; mkdir -p "$g"
    for r in $T_ROOTS; do ln -s "$r" "$g/$i"; roots="$roots $g/$i"; i=$((i + 1)); done
    perl "$here/matrix/modgraph.pl" $roots > "$g/graph.tsv" || return 1
    if [ -n "$T_DROP" ]; then
      perl "$here/matrix/drop.pl" "$g/graph.tsv" "$g/dropped.tsv" "$T_DROP" > "$g/graph.f" && mv "$g/graph.f" "$g/graph.tsv" || return 1
    fi
    perl "$here/matrix/select.pl" "$g/graph.tsv" 0 > "$g/select.tsv" || return 1
    awk -F'\t' '$1=="OWN"{print $2}' "$g/select.tsv" > "$g/own.txt"
    awk -F'\t' '$1=="DEP"{print $2}' "$g/select.tsv" > "$g/dep.txt"
    touch "$g/.done"
  fi
  INC=$(awk -F'\t' '$1=="INC"{print $2}' "$g/select.tsv")
}
gen_module() {  # gen_module <key> <name> <modules-file> <checker>: writes <root>/<INC>/<name>.agda
  local k=$1 name=$2 mf=$3 ck=$4 root opts
  set -- $T_ROOTS; root=$1
  opts=$(perl "$here/matrix/infective.pl" "$G/$k/graph.tsv" "$G/$k" "$mf" "$ck")
  { [ -n "$opts" ] && echo "{-# OPTIONS $opts #-}"
    echo "module $name where"
    sed 's/^/import /' "$mf"; } > "$root/$INC/$name.agda"
}

# ---- measuring ---------------------------------------------------------------
TIME_FLAG=""
pick_time() {
  local t
  for t in ${TIME_BIN:-} /usr/bin/time "$(type -P time 2>/dev/null)"; do
    [ -n "$t" ] && [ -x "$t" ] || continue
    if "$t" -v true > /dev/null 2>&1; then TIME_BIN=$t; TIME_FLAG=-v; return; fi
    if "$t" -l true > /dev/null 2>&1; then TIME_BIN=$t; TIME_FLAG=-l; return; fi
  done
  TIME_BIN=""
  log "no usable time(1): peak memory will not be recorded"
}
measure() {  # measure <logprefix> <dir> <cmd...>: sets RC WALL RSS_KB
  local p=$1 dir=$2 t0 t1; shift 2
  t0=$(now)
  if [ -n "$TIME_BIN" ]; then
    $RUN_PREFIX "$TIME_BIN" $TIME_FLAG sh -c 'o=$1; cd "$2" || exit 97; shift 2; exec "$@" > "$o" 2>&1' sh "$p.out" "$dir" "$@" 2> "$p.time"
  else
    $RUN_PREFIX sh -c 'o=$1; cd "$2" || exit 97; shift 2; exec "$@" > "$o" 2>&1' sh "$p.out" "$dir" "$@" 2> "$p.time"
  fi
  RC=$?
  t1=$(now)
  WALL=$(awk -v a="$t0" -v b="$t1" 'BEGIN{printf "%.1f", b - a}')
  RSS_KB=NA
  case $TIME_FLAG in
    -v) RSS_KB=$(awk -F': ' '/Maximum resident set size/{print $2}' "$p.time") ;;
    -l) RSS_KB=$(awk '/maximum resident set size/{printf "%d", $1 / 1024}' "$p.time") ;;
  esac
  [ -n "$RSS_KB" ] || RSS_KB=NA
}
count_modules() {  # count_modules <out> <root>: the library's modules the run reports checking, generated modules excluded
  grep -E '^ *(\( *[0-9]+/[0-9]+\) )?Checking ' "$1" 2>/dev/null | grep -F "($2/" \
    | sed -E 's/^ *(\( *[0-9]+\/[0-9]+\) )?Checking ([^ ]+).*/\2/' | grep -v -E '^Bench(All|Deps)$' | sort -u | wc -l | tr -d ' '
}
checker_bin() { case $1 in agda) echo "$AGDA" ;; ragda) echo "$RAGDA" ;; mikan) echo "$MIKAN" ;; esac; }
# CMD for <checker> <jobs> [<target-file>]: --build-library unless a target is given
checker_cmd() {
  local ck=$1 j=$2 t=${3:-} jf="" what
  [ "$j" != 1 ] && jf="-j$j"
  what=--build-library; [ -n "$t" ] && what=$t
  case $ck in
    ragda) echo "$(checker_bin ragda) $jf $what $RAGDA_ARGS" ;;
    *)     echo "$(checker_bin "$ck") $jf $what +RTS $HS_RTS -RTS" ;;
  esac
}

wipe_builds() { find "$WORK" -name _build -type d -prune -exec rm -rf {} + 2> /dev/null; }

# ---- one row -----------------------------------------------------------------
run_row() {  # run_row <key> <checker> <jobs> <run>
  local k=$1 ck=$2 j=$3 r=$4 root p ad lf dstat=- dwall=- st mods
  set -- $T_ROOTS; root=$1
  p=$LOGS/$k-$ck-j$j-r$r; ad=$WORK/agda-dir/$k-$ck-j$j-r$r
  rm -rf "$ad"; mkdir -p "$ad"; : > "$ad/defaults"; : > "$ad/libraries"
  for lf in $T_ROOTS; do ls "$lf"/*.agda-lib >> "$ad/libraries"; done
  export AGDA_DIR=$ad; unset RAGDA_IFACE_DIR
  wipe_builds
  if [ "$T_NROOTS" -gt 1 ] && [ -s "$G/$k/dep.txt" ]; then
    gen_module "$k" BenchDeps "$G/$k/dep.txt" "$ck"
    log "$k $ck -j$j run $r: dependencies ($(wc -l < "$G/$k/dep.txt" | tr -d ' ') modules, untimed)"
    measure "$p-deps" "$root" $(checker_cmd "$ck" "$j" "$INC/BenchDeps.agda")
    dwall=$WALL; dstat=OK; [ "$RC" = 0 ] || dstat="FAIL($RC)"
    rm -f "$root/$INC/BenchDeps.agda"
    find "$root" -path '*/_build/*' -name 'BenchDeps.*' -exec rm -f {} + 2> /dev/null
    if [ "$RC" != 0 ]; then
      log "$k $ck: dependencies failed (exit $RC), see $p-deps.out"
      printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$k" "$ck" "$j" "$r" DEPS-FAILED "$RC" NA NA NA "$dstat" "$dwall" >> "$TSV"
      return
    fi
  fi
  if [ "$METHOD" = all ] || [ -n "$T_DROP" ]; then
    gen_module "$k" BenchAll "$G/$k/own.txt" "$ck"
    log "$k $ck -j$j run $r ($(wc -l < "$G/$k/own.txt" | tr -d ' ') modules through BenchAll)"
    measure "$p" "$root" $(checker_cmd "$ck" "$j" "$INC/BenchAll.agda")
    rm -f "$root/$INC/BenchAll.agda"
  else
    log "$k $ck -j$j run $r"
    measure "$p" "$root" $(checker_cmd "$ck" "$j")
  fi
  st=OK; [ "$RC" = 0 ] || st=FAIL
  mods=$(count_modules "$p.out" "$root")
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$k" "$ck" "$j" "$r" "$st" "$RC" "$WALL" "$RSS_KB" "$mods" "$dstat" "$dwall" >> "$TSV"
  log "$k $ck -j$j run $r: $st exit=$RC wall=${WALL}s maxrss=${RSS_KB}kB modules=$mods"
}

# ---- machine -----------------------------------------------------------------
machine() {
  local cpu mem
  echo "Machine: $(uname -a)"
  if [ "$(uname -s)" = Darwin ]; then
    cpu="$(sysctl -n machdep.cpu.brand_string 2>/dev/null), $(sysctl -n hw.physicalcpu 2>/dev/null) cores, $(sysctl -n hw.logicalcpu 2>/dev/null) threads"
    mem=$(sysctl -n hw.memsize 2>/dev/null | awk '{printf "%.0f GB", $1 / 1073741824}')
  else
    cpu="$(lscpu 2>/dev/null | awk -F: '/^Model name/{sub(/^ +/, "", $2); print $2; exit}'), $(getconf _NPROCESSORS_ONLN) threads"
    mem=$(awk '/^MemTotal/{printf "%.0f GB", $2 / 1048576}' /proc/meminfo 2>/dev/null)
  fi
  echo "CPU: $cpu"
  echo "RAM: $mem"
  echo "agda: $AGDA ($("$AGDA" --version 2>&1 | head -1))"
  echo "ragda: $RAGDA ($("$RAGDA" --version 2>&1 | head -1))"
  [ -n "$MIKAN" ] && echo "mikan: $MIKAN ($("$MIKAN" --version 2>&1 | head -1))"
  echo "time(1): ${TIME_BIN:-none} $TIME_FLAG; GHC RTS for agda/mikan: +RTS $HS_RTS -RTS; RUN_PREFIX: ${RUN_PREFIX:-none}; method: $METHOD"
}

# ---- report ------------------------------------------------------------------
# cell <key> <checker> <jobs>: "W s, G" of the median run by wall time
cell() {
  awk -F'\t' -v k="$1" -v c="$2" -v j="$3" '
    $1==k && $2==c && $3==j { n++; if ($5=="OK") { ok++; w[ok]=$7; m[ok]=$8 } else bad=$5 "(" $6 ")" }
    END {
      if (!n) { print "-"; exit }
      if (ok < n) { print "failed " bad; exit }
      for (a=1; a<=ok; a++) for (b=a+1; b<=ok; b++) if (w[b] < w[a]) { t=w[a]; w[a]=w[b]; w[b]=t; t=m[a]; m[a]=m[b]; m[b]=t }
      i = int((ok + 1) / 2)
      g = (m[i] ~ /^[0-9]+$/) ? sprintf(", %.1f", m[i] / 1048576) : ""
      printf "%.0f s%s\n", w[i], g
    }' "$TSV"
}
cell_wall() { cell "$@" | awk '/ s/{print $1; exit} {print "NA"}'; }
modules_of() { awk -F'\t' -v k="$1" '$1==k && $5=="OK" {print $9; exit}' "$TSV"; }
lib_title() {
  case $1 in
    TypeTopology) echo "[TypeTopology](https://github.com/martinescardo/TypeTopology)" ;;
    1lab)         echo "[1lab](https://1lab.dev)" ;;
    stdlib)       echo "[agda-stdlib](https://github.com/agda/agda-stdlib)" ;;
    cubical)      echo "[cubical](https://github.com/agda/cubical)" ;;
    ccl)          echo "[cubical-categorical-logic](https://github.com/um-catlab/cubical-categorical-logic)" ;;
    grammars)     echo "[grammars-and-semantic-actions](https://github.com/stschaef/grammars-and-semantic-actions)" ;;
    categories)   echo "[agda-categories](https://github.com/agda/agda-categories)" ;;
  esac
}
report() {
  local l j hdr sep line ta tr wa wr n
  echo "Whole-library builds from scratch, wall-clock seconds and peak memory in GB (2^30 bytes), median of $RUNS run(s)."
  echo
  hdr="| Library | Modules |"; sep="|---|---|"
  for j in $JOBS; do hdr="$hdr Agda \`-j$j\` | ragda \`-j$j\` |"; sep="$sep---|---|"; done
  echo "$hdr"; echo "$sep"
  for l in $LIBS; do
    line="| $(lib_title "$l") | $(modules_of "$l") |"
    for j in $JOBS; do line="$line $(cell "$l" agda "$j") | $(cell "$l" ragda "$j") |"; done
    echo "$line"
  done
  line="| **Total** | |"
  for j in $JOBS; do
    ta=0; tr=0; n=0
    for l in $LIBS; do
      wa=$(cell_wall "$l" agda "$j"); wr=$(cell_wall "$l" ragda "$j")
      [ "$wa" = NA ] || [ "$wr" = NA ] && continue
      ta=$((ta + wa)); tr=$((tr + wr)); n=$((n + 1))
    done
    if [ "$n" = 0 ]; then line="$line - | - |"
    else line="$line $ta s | **$tr s ($(awk -v a="$ta" -v b="$tr" 'BEGIN{printf "%.1fx", (b > 0) ? a / b : 0}'))** |"; fi
  done
  echo "$line"
  echo
  echo "Totals and speed-ups are over the libraries both checkers built at that \`-j\`."
  if [ -n "$MIKAN" ]; then
    echo
    hdr="| Sources | Checker |"; sep="|---|---|"
    for j in $JOBS; do hdr="$hdr \`-j$j\` |"; sep="$sep---|"; done
    echo "$hdr"; echo "$sep"
    mk_group "TypeTopology, the modules Mikan accepts (patched)" mk-TypeTopology mk-TypeTopology mk-TypeTopology
    mk_group "agda-categories, Mikan port" mk-categories mk-categories mk-categories
    mk_group "cubical, Mikan port; Agda and ragda on the original" cubical mk-cubical cubical
    mk_group "cubical-categorical-logic with a Mikan patch; Agda and ragda on the original" ccl mk-ccl ccl
  fi
}
mk_group() {  # mk_group <title> <agda-key> <mikan-key> <ragda-key>
  local t=$1 j line ck k first=1
  for ck in agda mikan ragda; do
    case $ck in agda) k=$2 ;; mikan) k=$3 ;; ragda) k=$4 ;; esac
    line="| $( [ $first = 1 ] && echo "$t" ) | $(case $ck in agda) echo Agda ;; mikan) echo Mikan ;; ragda) echo ragda ;; esac) |"
    for j in $JOBS; do line="$line $(cell "$k" "$ck" "$j") |"; done
    echo "$line"; first=0
  done
}

# ---- main --------------------------------------------------------------------
need=" "
for l in $LIBS; do for n in $(lib_needs "$l"); do case "$need" in *" $n "*) ;; *) need="$need$n " ;; esac; done; done
for n in $need; do fetch_lib "$n"; done
if [ -n "$MIKAN" ]; then fetch_mikan_sources || die "fetching the Mikan sources failed"; fi
[ "$FETCH_ONLY" = 1 ] && { log "sources in $WORK"; exit 0; }

probe_ragda() {  # ragda must find Agda's primitive library
  local d=$WORK/probe
  rm -rf "$d"; mkdir -p "$d/agda-dir"; : > "$d/agda-dir/libraries"
  printf 'module Probe where\nopen import Agda.Primitive\n' > "$d/Probe.agda"
  if ! ( cd "$d" && AGDA_DIR=$d/agda-dir "$RAGDA" $RAGDA_ARGS Probe.agda > "$d/out" 2>&1 ); then
    cat "$d/out" >&2
    die "ragda cannot load Agda.Primitive; set Agda_datadir to a directory containing lib/prim (e.g. an Agda checkout's src/data)"
  fi
  rm -rf "$d"
}
probe_ragda
pick_time
STAMP=$(date +%Y%m%d-%H%M%S)
TSV=$WORK/results-$STAMP.tsv
printf 'library\tchecker\tjobs\trun\tstatus\trc\twall_s\tmaxrss_kb\tmodules\tdeps_status\tdeps_wall_s\n' > "$TSV"
machine > "$WORK/machine-$STAMP.txt"
cat "$WORK/machine-$STAMP.txt" >&2

KEYS=""
for l in $LIBS; do case "$FETCHED" in *" $l "*) KEYS="$KEYS $l" ;; *) log "skipping $l: sources missing" ;; esac; done
[ -n "$MIKAN" ] && [ -f "$MS/.fetched" ] && KEYS="$KEYS mk-TypeTopology mk-categories mk-cubical mk-ccl"
for k in $KEYS; do
  target "$k"
  if [ "$METHOD" = all ] || [ "$T_NROOTS" -gt 1 ] || [ -n "$T_DROP" ]; then graph "$k" || { log "$k: module graph failed"; continue; }; fi
  r=1
  while [ "$r" -le "$RUNS" ]; do
    for ck in $T_CHECKERS; do
      for j in $JOBS; do run_row "$k" "$ck" "$j" "$r"; done
    done
    r=$((r + 1))
  done
done
wipe_builds
cp "$TSV" "$WORK/results.tsv"
{ machine; echo; report; } > "$WORK/results.md"
cat "$WORK/results.md"
log "rows: $TSV"

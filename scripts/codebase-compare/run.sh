#!/usr/bin/env bash
# run.sh <lib-name> <root> [<dep-root>...]
#
# Whole-library comparison of ragda against the reference agda 2.9.0.
#
#   (0) SETUP   <root> and every <dep-root> are copied (no .git, no _build) to
#               target/codebase-compare/<lib>/src/<n>/ -- the originals are
#               never written, and the runs happen off the scratchpad mount.
#               A private AGDA_DIR whose `libraries` file lists exactly those
#               copies' .agda-lib files makes both checkers resolve `depend:`
#               to them; each module runs from its own library's root, so
#               both honour that library's `flags:`.
#               modgraph.pl gives the modules (the library's own plus the
#               dependency modules it reaches) in dependency order.
#   (1) AGDA    one agda run per module, each started only once all of its
#               imports have finished, so they are already in agda's _build
#               (inside the copy): the module is checked once and the run
#               measures it alone (module.sh records any other module a run
#               checked in agda.extra-checked: a missed graph edge).
#               Cached as agda.tsv, keyed by the libraries' commits and a
#               hash of their sources; never recomputed when the key matches.
#   (2) RAGDA   the same per-module runs with a warm RAGDA_IFACE_DIR that is
#               emptied first (the binary may have changed).
#   (3) COMPARE compare.pl -> target/codebase-compare/<lib>-<date>.{txt,tsv}
#
# Scheduling: the modules are a DAG (modgraph.pl's imports), run by
# scripts/lib/mempool.pl: a module starts when all its imports are done, the
# longest remaining chain (by source size) first, at most AGDA_JOBS /
# RAGDA_JOBS (default: physical cores) at once, and only while ragda.slice -- all
# agents' work in it -- has room for the module's memory estimate (default
# AGDA_EST=1G for agda, 512M for ragda, raised to 1.25 x the largest measured
# peak among its imports; MEMPOOL_BUDGET, default 14G, bounds the slice's
# used memory).  Each run is still its own process in its own scope under
# ragda.slice (CPUWeight=50; agda MemoryMax=10G, ragda 4G), timed by GNU time,
# so its CPU time and peak RSS are its own.  The rows are written per module
# and assembled in graph order, so agda.tsv / ragda.tsv are the files the
# one-at-a-time loop wrote (AGDA_JOBS=1 RAGDA_JOBS=1 is that loop, in
# critical-path order).  Environment knobs:
#   AGDA_TIMEOUT (s, per module, default 1800)  RAGDA_TIMEOUT (default 600)
#   AGDA_BUDGET  (s, whole library, default 7200: modules not started by then
#                 are recorded `skipped-budget`; wall clock, so time spent
#                 waiting for memory counts)
#   AGDA_RESUME=1 (re-run only a cached agda.tsv's skipped-budget rows)
#   AGDA_JOBS RAGDA_JOBS AGDA_EST MEMPOOL_BUDGET MEMPOOL_FLOOR (see above)
#   ONLY=agda|ragda|compare   LIMIT=<n> (first n modules; for testing)
set -u
here=$(cd "$(dirname "$0")" && pwd)
repo=$(cd "$here/../.." && pwd)
lib=$1; root=$(cd "$2" && pwd); shift 2
deps=(); for d in "$@"; do deps+=("$(cd "$d" && pwd)"); done
W=$repo/target/codebase-compare/$lib
mkdir -p "$W"
AGDA_TIMEOUT=${AGDA_TIMEOUT:-1800}; RAGDA_TIMEOUT=${RAGDA_TIMEOUT:-600}
AGDA_BUDGET=${AGDA_BUDGET:-7200}; ONLY=${ONLY:-}; LIMIT=${LIMIT:-0}
log() { echo "[$(date +%H:%M:%S)] $*" >&2; }

# Commit of a checkout, read from .git without running git there.
commit_of() {
  local g=$1/.git h
  [ -f "$g" ] && g=$(sed -n 's/^gitdir: //p' "$g")
  # A tarball snapshot records its commit in .source-commit.
  [ -d "$g" ] || { if [ -f "$1/.source-commit" ]; then cat "$1/.source-commit"; else echo nogit; fi; return; }
  h=$(cat "$g/HEAD")
  case $h in
    ref:*) local r=${h#ref: }
           if [ -f "$g/$r" ]; then cat "$g/$r"; else awk -v r="$r" '$2==r{print $1}' "$g/packed-refs"; fi ;;
    *) echo "$h" ;;
  esac
}
src_hash() { (cd "$1" && find . -path ./.git -prune -o -path '*/_build' -prune -o -type f \( -name '*.agda' -o -name '*.lagda*' -o -name '*.agda-lib' \) -print0 | sort -z | xargs -0 sha1sum) | sha1sum | cut -c1-12; }

all=("$root" "${deps[@]}")
key=""
for r in "${all[@]}"; do key+="$(basename "$r")@$(commit_of "$r")+$(src_hash "$r") "; done
key=${key% }
# LIBFILE_EDIT='<perl s///>': applied to every copied .agda-lib, for BOTH
# checkers (e.g. a `depend:` version the available dependency does not carry).
# Part of the cache key; every summary records it.
[ -n "${LIBFILE_EDIT:-}" ] && key+=" libfile-edit:$LIBFILE_EDIT"
# The reference binary is part of agda.tsv's key (not of src.key: the
# copied sources do not depend on it): a cached agda.tsv from another agda
# build must not be read as this one's verdicts.
agda_bin=$(command -v agda); agda_bin=$(readlink -f "$agda_bin")
akey="$key agda:$(sha1sum "$agda_bin" | cut -c1-12)"
log "key: $key"

# ---- (0) setup -------------------------------------------------------------
if [ ! -f "$W/src.key" ] || [ "$(cat "$W/src.key")" != "$key" ]; then
  log "copying sources"
  rm -rf "$W/src" "$W/agda"
  mkdir -p "$W/src"
  i=0
  for r in "${all[@]}"; do
    mkdir -p "$W/src/$i"
    (cd "$r" && find . -path ./.git -prune -o -name _build -prune -o -type f -print0 | cpio -0pdm --quiet "$W/src/$i")
    i=$((i + 1))
  done
  if [ -n "${LIBFILE_EDIT:-}" ]; then
    for lf in "$W"/src/*/*.agda-lib; do perl -pi -e "$LIBFILE_EDIT" "$lf"; done
  fi
  echo "$key" > "$W/src.key"
fi
mkdir -p "$W/agda-dir"
: > "$W/agda-dir/libraries"
for i in $(seq 0 $((${#all[@]} - 1))); do
  ls "$W/src/$i"/*.agda-lib >> "$W/agda-dir/libraries"
done
export AGDA_DIR=$W/agda-dir
roots=(); for i in $(seq 0 $((${#all[@]} - 1))); do roots+=("$W/src/$i"); done
perl "$here/modgraph.pl" "${roots[@]}" > "$W/graph.tsv" || exit 1
nmod=$(wc -l < "$W/graph.tsv")
log "$nmod modules in dependency order"

modules() { if [ "$LIMIT" -gt 0 ]; then head -n "$LIMIT" "$W/graph.tsv"; else cat "$W/graph.tsv"; fi; }

# graph lines -> mempool.pl jobs: id = module, est 0 (the pool's default,
# raised by --dep-factor from the imports' measured peaks), weight = source
# size in KB (the critical-path priority: the longest chain starts first),
# deps = imports, payload = the graph line itself (module.sh reads it).
jobs_of() {
  perl -ne 'chomp; my @c = split /\t/, $_, -1;
            my $sz = -s "$ENV{W}/src/$c[3]/$c[2]" // 0;
            print join("\t", $c[1], 0, 1 + int($sz / 1024), ($c[4] eq "" ? "-" : $c[4]), $_), "\n"'
}
# assemble <rows-dir> <header> <tsv>: the rows module.sh wrote, in graph
# order -- the file the one-at-a-time loop wrote.  Fails (no tsv) if a row is
# missing.
assemble() {
  local d=$1 hdr=$2 out=$3 miss=0 m
  { echo "$hdr"
    while IFS=$'\t' read -r _ m _; do
      if [ -f "$d/$m" ]; then cat "$d/$m"; else miss=$((miss + 1)); echo "missing row: $m" >&2; fi
    done < <(modules)
  } > "$out.part"
  if [ "$miss" != 0 ]; then log "INCOMPLETE: $miss rows missing in $d; no $out written"; return 1; fi
  mv "$out.part" "$out"
}
# The job pool (scripts/lib/mempool.pl, see the header).
POOL=$repo/scripts/lib/mempool.pl
# Default jobs: the PHYSICAL cores (6 here, 12 hyperthreads).  The per-module
# CPU times are what this script reports, and a process whose sibling
# hyperthread is busy is billed more CPU for the same work: TypeTopology's
# agda at 10 jobs on a box at load ~18 measured a per-module CPU geomean of
# 1.53x its serial run's (verdicts identical).  Raise AGDA_JOBS for a faster
# answer when only the verdicts matter.
ncpu=$(lscpu -p=core,socket 2>/dev/null | grep -v '^#' | sort -u | wc -l)
[ "$ncpu" -ge 1 ] || ncpu=$(nproc)
AGDA_JOBS=${AGDA_JOBS:-$ncpu}; RAGDA_JOBS=${RAGDA_JOBS:-$ncpu}; AGDA_EST=${AGDA_EST:-1G}
V=""
export W here V AGDA_BUDGET AGDA_TIMEOUT RAGDA_TIMEOUT

# ---- (1) agda ----------------------------------------------------------------
if [ -z "$ONLY" ] || [ "$ONLY" = agda ]; then
  cached=0; declare -A prior=()
  if [ -f "$W/agda.tsv" ] && [ "$(head -1 "$W/agda.tsv")" = "# key: $akey" ] && [ "$LIMIT" = 0 ] \
     && [ "$(grep -vc '^#' "$W/agda.tsv")" -ge "$nmod" ]; then
    cached=1
    # AGDA_RESUME=1: re-run only the rows a past budget skipped, keeping
    # every other row and agda's warm _build.
    if [ "${AGDA_RESUME:-0}" = 1 ] && grep -q $'\tskipped-budget\t' "$W/agda.tsv"; then
      cached=0
      while IFS= read -r line; do prior[${line%%$'\t'*}]=$line; done < <(grep -v '^#' "$W/agda.tsv" | grep -v $'\tskipped-budget\t')
    fi
  fi
  if [ $cached = 1 ]; then
    log "agda: cached ($W/agda.tsv)"
  else
    log "agda: checking $nmod modules (${#prior[@]} kept from a budget-cut run)"
    if [ ${#prior[@]} = 0 ]; then
      rm -rf "$W/agda"; mkdir -p "$W/agda"
      find "$W/src" -name _build -prune -exec rm -rf {} +
    fi
    rm -rf "$W/agda.rows" "$W/agda.lane" "$W/agda.extra-checked"; mkdir -p "$W/agda.rows"
    for m in "${!prior[@]}"; do printf '%s\n' "${prior[$m]}" > "$W/agda.rows/$m"; done
    start=$(date +%s)
    # The DAG (see the header): a module starts once its imports are done.
    # Rows the budget-cut run kept are already in agda.rows and are not jobs.
    modules | awk -F'\t' -v R="$W/agda.rows/" '{ f = R $2; if ((getline x < f) > 0) { close(f); next } print }' \
      | jobs_of | ROWS=$W/agda.rows SRC=$W/src NMOD=$nmod start=$start \
        "$POOL" --dag -j "$AGDA_JOBS" --default-est "$AGDA_EST" --dep-factor 1.25 --max-est 10G \
          --peaks "$W/agda.pool.tsv" -- bash "$here/module.sh" agda
    assemble "$W/agda.rows" "# key: $akey" "$W/agda.tsv" || exit 1
    [ -s "$W/agda.extra-checked" ] && log "agda checked modules outside the graph's order (missed edges?): $(wc -l < "$W/agda.extra-checked") modules, see $W/agda.extra-checked"
  fi
fi

# ---- (2) ragda ---------------------------------------------------------------
# PEEL_FLAGS="--a --b": a DIAGNOSTIC variant.  ragda checks a copy whose
# .agda-lib files lack those flags (agda's verdicts stay those of the real
# library), to see past a library-wide first blocker.  Its results are
# labelled <lib>-peel; never read them as parity.
V=""; RSRC=$W/src
if [ -n "${PEEL_FLAGS:-}" ]; then
  V=-peel; RSRC=$W/src-peel
  rm -rf "$RSRC"; mkdir -p "$RSRC" "$W/agda-dir$V"
  (cd "$W/src" && find . -name _build -prune -o -type f -print0 | cpio -0pdm --quiet "$RSRC")
  : > "$W/agda-dir$V/libraries"
  for lf in "$RSRC"/*/*.agda-lib; do
    for fl in $PEEL_FLAGS; do perl -0pi -e "s/(?<=\\s)\\Q$fl\\E(?=\\s)//g" "$lf"; done
    echo "$lf" >> "$W/agda-dir$V/libraries"
  done
  export AGDA_DIR=$W/agda-dir$V
  log "peeled flags: $PEEL_FLAGS"
fi
if [ -z "$ONLY" ] || [ "$ONLY" = ragda ]; then
  R=${RAGDA:-$repo/target/release/ragda}
  log "ragda: $R ($(sha1sum "$R" | cut -c1-12))"
  rm -rf "$W/ragda$V" "$W/ragda-iface$V"; mkdir -p "$W/ragda$V" "$W/ragda-iface$V"
  export RAGDA_IFACE_DIR=$W/ragda-iface$V
  # RAGDA_RUN_CASCADE=0 (default): a module one of whose imports ragda did
  # not accept is not run but recorded `skipped-cascade` (module.sh).  It
  # could not exit 0 anyway (an accept against a cone with holes is a
  # refusal, 86), and running it re-checks every refused import from source
  # -- minutes per module, compounding down the import graph.  What is lost
  # is only the module's own blockers behind the import's; =1 runs
  # everything.
  rm -rf "$W/ragda$V.rows" "$W/ragda$V.lane"; mkdir -p "$W/ragda$V.rows"
  export R RAGDA_RUN_CASCADE=${RAGDA_RUN_CASCADE:-0}
  modules | jobs_of | ROWS=$W/ragda$V.rows SRC=$RSRC NMOD=$nmod \
    "$POOL" --dag -j "$RAGDA_JOBS" --default-est 512M --dep-factor 1.25 --max-est 4G \
      --peaks "$W/ragda$V.pool.tsv" -- bash "$here/module.sh" ragda
  assemble "$W/ragda$V.rows" "# key: $key ragda=$(sha1sum "$R" | cut -c1-12)${PEEL_FLAGS:+ PEELED: $PEEL_FLAGS}" "$W/ragda$V.tsv" || exit 1
fi

# ---- (3) compare ---------------------------------------------------------------
if [ -z "$ONLY" ] || [ "$ONLY" = compare ]; then
  mkdir -p "$here/../../target/codebase-compare"
  base=$here/../../target/codebase-compare/$lib$V-$(date +%Y-%m-%d)
  perl "$here/compare.pl" "$lib$V" "$W/graph.tsv" "$W/agda.tsv" "$W/ragda$V.tsv" "$base.tsv" > "$base.txt"
  log "wrote $base.txt and $base.tsv"
  head -60 "$base.txt"
fi

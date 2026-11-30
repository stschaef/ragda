#!/usr/bin/env bash
# module.sh agda|ragda "<graph line>"
#
# One module of run.sh's per-module runs, as a job of scripts/lib/mempool.pl
# (which starts it once every import in the graph has finished).  Not meant
# to be run by hand.  <graph line> is modgraph.pl's
#   M<TAB>module<TAB>relpath<TAB>root-index<TAB>imports
# Environment (exported by run.sh): W ROWS SRC here start AGDA_BUDGET
# AGDA_TIMEOUT RAGDA_TIMEOUT RAGDA_RUN_CASCADE V R AGDA_DIR RAGDA_IFACE_DIR.
#
# Writes the module's row (run.sh's tsv format) to $ROWS/<module>; run.sh
# assembles the rows in graph order afterwards, so the tsv is the same file
# the one-at-a-time loop wrote.
#
# Imports not accepted.  A module whose imports were all accepted only READS
# their interfaces (agda's _build, ragda's RAGDA_IFACE_DIR) and writes its
# own, so any number of such runs can share the caches.  A module with an
# import that was not accepted makes the checker re-check that import, and
# (for agda, e.g. after a timeout) possibly write its interface; such runs are
# serialised through one lock ($W/<checker>.lane), so two of them never
# rewrite the same interface at once.  (ragda by default does not run those
# modules at all: RAGDA_RUN_CASCADE=0, see run.sh.)
set -u
checker=$1
IFS=$'\t' read -r _ m rel ri imps <<< "$2"
row() { printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$m" "$ri" "$rel" "$@" > "$ROWS/$m.part" \
          && mv "$ROWS/$m.part" "$ROWS/$m"; }
log() { echo "[$(date +%H:%M:%S)] $*" >&2; }
progress() { echo "$(find "$ROWS" -maxdepth 1 -type f ! -name '*.part' | wc -l)/$NMOD"; }

# Output: agda error tag ("error: [Tag]") and whether the error's location is
# another file (an imported module's error -> `import`).
classify() {  # out-file module-file
  local o=$1 f=$2 loc tag
  tag=$(grep -m1 -o 'error: \[[A-Za-z.]*\]' "$o" | sed 's/error: \[\(.*\)\]/\1/')
  loc=$(grep -m1 -E "^.+:[0-9][0-9.,-]*: error: \\[" "$o" | sed -E "s/:[0-9][0-9.,-]*: error:.*//")
  if [ -n "$loc" ] && [ "${loc##*/}" != "${f##*/}" ]; then echo "import:${tag:-?}:${loc##*/}"; else echo "${tag:-?}"; fi
}

# The imports' rows (all present: the pool started this job after them).
bad=""
for i in $imps; do
  [ -f "$ROWS/$i" ] || continue   # not a module of this run (LIMIT)
  st=$(cut -f4 "$ROWS/$i")
  [ "$st" != ok ] && bad+=" $i"
done
lane() { if [ -n "$bad" ]; then flock "$W/$checker$V.lane" "$@"; else "$@"; fi; }

case $checker in
agda)
  if [ $(( $(date +%s) - start )) -gt "$AGDA_BUDGET" ]; then
    row skipped-budget NA NA NA NA ""; exit 0
  fi
  r=$(lane bash "$here/run1.sh" agda "$SRC/$ri" "$rel" "$W/agda/$m" 10G "$AGDA_TIMEOUT" </dev/null)
  IFS=$'\t' read -r st ec cpu rss wall <<< "$r"
  why=""
  [ "$st" != ok ] && why=$(classify "$W/agda/$m.out" "$rel")
  # A module agda checked besides this one is a missed graph edge (or a
  # rejected import): the run's CPU time includes it.  Recorded, not hidden.
  if [ -z "$bad" ] && grep -q '^ *Checking ' "$W/agda/$m.out" 2>/dev/null; then
    other=$(grep '^ *Checking ' "$W/agda/$m.out" | sed -E 's/^ *Checking ([^ ]+).*/\1/' | grep -vxF "$m" | tr '\n' ' ')
    [ -n "$other" ] && echo "$m	$other" >> "$W/agda.extra-checked"
  fi
  [ "$st" = ok ] && rm -f "$W/agda/$m.out"
  row "$st" "$ec" "$cpu" "$rss" "$wall" "$why"
  log "agda $(progress) $m $st ${cpu}s ${rss}KB $why"
  ;;
ragda)
  o=$W/ragda$V/$m
  # RAGDA_RUN_CASCADE=0 (default): see run.sh.
  if [ "${RAGDA_RUN_CASCADE:-0}" = 0 ] && [ -n "$bad" ]; then
    row skipped-cascade NA NA NA NA "imports not accepted:$bad"; exit 0
  fi
  export RAGDA=$R
  r=$(lane bash "$here/run1.sh" ragda "$SRC/$ri" "$rel" "$o" 4G "$RAGDA_TIMEOUT" </dev/null)
  IFS=$'\t' read -r st ec cpu rss wall <<< "$r"
  why=""
  if [ "$st" != ok ]; then
    why=$(grep -v '^ragda: -v' "$o.out" | grep -m1 -E 'unimplemented|error|panicked|ragda:' | cut -c1-2000 | tr '\t' ' ')
    # Not a `Checking M (file).` progress line, which ragda prints as agda does.
    [ -z "$why" ] && why=$(grep -v '^ragda: -v' "$o.out" | grep -v -E '^ *Checking .*\)\.$' | head -1 | cut -c1-2000 | tr '\t' ' ')
    [ "$ec" = 42 ] && why="$(classify "$o.out" "$rel") | $why"
  else rm -f "$o.out"
  fi
  row "$st" "$ec" "$cpu" "$rss" "$wall" "$why"
  log "ragda$V $(progress) $m $st ${cpu}s ${rss}KB ${why:0:120}"
  ;;
*) echo "module.sh: unknown checker $checker" >&2; exit 2 ;;
esac

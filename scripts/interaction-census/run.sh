#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Run every *simple* test/interaction case (an .in, no .sh -- the half of the
# interaction row that `scripts/score.sh` drives itself) and keep the raw
# transcripts, for `analyse.pl` to diff against the goldens.
#
#   scripts/interaction-census/run.sh <outdir> [binary]          # ragda
#   REF=1 scripts/interaction-census/run.sh <outdir> $(command -v agda)
#
# Per case it writes <outdir>/<case>.raw (stdout, unfiltered, prompts kept),
# <case>.stderr, <case>.rc and <case>.cmds (the expanded .in, one IOTCM per
# line, i.e. one `Agda2>` prompt each).
#
# The invocation, the `.in` expansion and the working directory are the ones
# `score.sh` uses (copied, not re-derived), so a case analyse.pl calls PASS is
# a case the scorecard calls a pass.  Keep them in sync.
#
# REF=1 runs the reference `agda` instead.  agda writes `.agdai` files next to
# the sources even under --ignore-interfaces, so the reference run happens in a
# *copy* of test/ (never in ~/agda), with Agda_datadir pointing at the source
# tree so that lib/prim offsets match the goldens (see score.sh's note on the
# ~27 primitive-offset "failures").  The reference transcript is used only to
# attribute each golden line to the command that produced it (the golden has
# its `Agda2>` prompts filtered away), and as a check that the golden is
# reproducible at all.
#
# Run the whole thing under ragda.slice:
#   systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=6G -p CPUWeight=50 -- \
#     scripts/interaction-census/run.sh <outdir>
# JOBS (default 2) cases run in parallel.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)"
outdir="${1:?usage: $0 <outdir> [binary]}"
B="${2:-$here/target/release/ragda}"
B="$(cd "$(dirname "$B")" && pwd)/$(basename "$B")"
AGDA="${AGDA_REFERENCE_REPO:-$HOME/agda}"
mkdir -p "$outdir"; outdir="$(cd "$outdir" && pwd)"
IDIR="$AGDA/test/interaction"
RUNDIR="$IDIR"
if [ "${REF:-0}" = 1 ]; then
  copy="$outdir/.corpus"
  rm -rf "$copy"; mkdir -p "$copy"
  cp -r "$AGDA/test" "$copy/test"
  RUNDIR="$copy/test/interaction"
  export Agda_datadir="$AGDA/src/data"
fi
printf '%s\n' "$IDIR" > "$outdir/.idir"
printf '%s\n' "$RUNDIR" > "$outdir/.rundir"

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }

# `expandInScript`, as in score.sh.  $2 is the path the *goldens* were made
# with, i.e. always under $IDIR's layout; in REF mode it is the copy's path,
# which the filter in analyse.pl strips the same way.
interaction_expand() {
  sed -e 's/ioTCM/IOTCM/g' \
      -e 's/cmd_give/(cmd_give WithoutForce)/g' \
      -e 's/cmd_/Cmd_/g' \
      -e 's/showImplicitArgs/ShowImplicitArgs/g' \
      -e 's/toggleImplicitArgs/ToggleImplicitArgs/g' \
      -e 's/top_command/IOTCM currentFile None Indirect/g' \
      -e 's/goal_command \([0-9]\+\) (\([^)]\+\)) \("[^"]*"\)/IOTCM currentFile None Indirect (\2 \1 noRange \3)/g' \
      -e 's/goal_command \([0-9]\+\) \([^ ]\+\) \("[^"]*"\)/IOTCM currentFile None Indirect (\2 \1 noRange \3)/g' \
      -e "s:currentFile:\"$2\":g" \
      -e "s+currentFullPath+\"$2\"+g" \
      "$1"
}

one() {
  local f=$1 b flags
  b=$(agda_base "$f")
  flags=""
  [ -f "$RUNDIR/$b.flags" ] && flags=$(cat "$RUNDIR/$b.flags")
  interaction_expand "$RUNDIR/$b.in" "$RUNDIR/$f" > "$outdir/$b.cmds"
  ( cd "$RUNDIR" && timeout "${TIMEOUT:-60}" "$B" -v0 -i . -i .. --interaction \
      --ignore-interfaces --no-default-libraries --color=never $flags \
      < "$outdir/$b.cmds" ) > "$outdir/$b.raw" 2> "$outdir/$b.stderr"
  echo $? > "$outdir/$b.rc"
}
export -f one interaction_expand agda_base
export outdir RUNDIR B

cases=()
for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
  b=$(agda_base "$f")
  { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
  [ -n "${ONLY:-}" ] && [ "$b" != "$ONLY" ] && continue
  cases+=("$f")
done
printf '%s\n' "${cases[@]}" | xargs -P "${JOBS:-2}" -I{} bash -c 'one "$@"' _ {}
echo "ran ${#cases[@]} cases into $outdir"

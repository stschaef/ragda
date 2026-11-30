#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# How much of `test/interaction` is blocked on a missing `Agda.Builtin.*`?
#
#   scripts/interaction-census.sh [path-to-ragda]
#
# # Why this exists
#
# The interaction row of `scripts/score.sh` runs each case with `-i . -i ..`
# and nothing else.  `agda` needs no third `-i` because it resolves the
# primitive library through its *data directory* (`Agda.Setup.getDataDir`, the
# `Agda_datadir` environment variable, `getPrimitiveLibDir = <datadir>/lib/prim`,
# appended to the include path by `setIncludeDirs`).  This port has no
# compiled-in data dir, so `import Agda.Builtin.Nat` is a missing file.
#
# A census reported "roughly 90 of 465" cases blocked on that.  The number was
# never independently confirmed, and "mentions `Agda.Builtin`" is not the same
# claim as "would pass if it could find it".  This measures the second one, the
# only way it can honestly be measured: run the *same* interaction row twice,
# once as `score.sh` runs it and once with `lib/prim` on the include path, and
# diff the pass sets.
#
# Three columns are printed:
#
#   baseline   cases that pass the golden transcript as `score.sh` runs them
#   withprim   cases that pass with `-i <datadir>/lib/prim` added
#   blocked    cases that *mention* `Agda.Builtin` and do not pass either way
#
# `withprim - baseline` is what a default data dir would be worth on the
# scorecard, and is therefore also exactly how much a default data dir would
# move the metric.  Nothing here changes the binary.
#
# # The measurement, 2026-09-12, at `0e8f4f6`
#
#     attempted            465
#     pass, as score.sh      6
#     pass, with lib/prim    6
#     gained by lib/prim     0
#     lost by lib/prim       0
#     mention Agda.Builtin 137
#       ... still failing with lib/prim on the path: 137
#
# **The bucket is 0, not ~90.**  137 of the 465 cases do import `Agda.Builtin.*`
# and every one of them is currently blocked on it -- but putting `lib/prim` on
# the include path moves the interaction row by *nothing*, because all 137 then
# fail for a further reason.  Spot-checked: `ExpandEllipsis` becomes
# "the termination checker could not extract the whole call graph ... the 3
# imported module(s) contributed 33 definition(s) and none of them is
# certified"; `Issue1169` becomes `[TerminationIssue]`.
#
# Two corrections to the brief that prompted this, both worth carrying forward:
#
#   1. `Agda_datadir` is **already** honoured -- `crate::imports::FileImports::new`
#      appends `$Agda_datadir/lib/prim` to the roots.  What is missing is only
#      the *default* `Paths_Agda.getDataDir` would supply, and this repo ships
#      no `lib/prim` to default to, so adding one means vendoring or embedding
#      the primitive library first.
#   2. The real blocker for the interaction row is not the include path.  It is
#      that `verdict_in_cone` revokes the certificate for any import cone with
#      holes in it, and the `Agda.Builtin.*` modules are themselves not
#      certifiable by this build -- so a module that imports one cannot be
#      `Checked` however it is found.  Any future attempt at this bucket has to
#      start there.
set -u
B=${1:-target/release/ragda}
AGDA=${AGDA_REFERENCE_REPO:-$HOME/agda}
PRIM="$AGDA/src/data/lib/prim"

ABS_B=$(cd "$(dirname "$B")" >/dev/null 2>&1 && pwd)/$(basename "$B")
IDIR="$AGDA/test/interaction"
IPARENT="$AGDA/test/"
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT

words() { tr -s '[:space:]' '\n' | grep -v '^$'; }

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }

# Verbatim from `scripts/score.sh`; kept as a copy rather than sourced because
# `score.sh` runs the whole scorecard on load.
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

interaction_filter() {
  sed -E -e 's/\\n/ /g' \
         -e 's/Agda2> //g' \
         -e "s#$IDIR/##g" \
         -e "s#$IDIR##g" \
         -e "s#$IPARENT#../#g" \
         -e 's#[^ ("]*lib.prim#agda-default-include-path#g' \
         -e 's#\(agda2-highlight-load-and-delete-action .*\)#(agda2-highlight-load-and-delete-action)#g' \
         -e 's/[.]hs:[0-9]+:[0-9]+/.hs:«line»:«col»/g' \
         -e 's/in Agda?-[.0-9]+(-[[:alnum:]]+)?/«Agda-package»/g' \
         -e 's/\(agda2-info-action "\*Agda Version\*" "Agda version [.0-9]+(-[[:alnum:]]+(-[[:alnum:]]+)?)?" nil\)/(agda2-info-action "*Agda Version*" "Agda version «Agda-version»" nil)/g' \
         -e 's/ +/ /g'
}

# One case, one include path.  Echoes `pass` or `fail`.
run_one() {  # $1 = base, $2 = file, $3.. = extra -i flags
  local b=$1 f=$2; shift 2
  local flags=""
  [ -f "$IDIR/$b.flags" ] && flags=$(cat "$IDIR/$b.flags")
  interaction_expand "$IDIR/$b.in" "$IDIR/$f" > "$T/in"
  ( cd "$IDIR" && timeout 60 "$ABS_B" -v0 -i . -i .. "$@" --interaction \
      --ignore-interfaces --no-default-libraries --color=never $flags \
      < "$T/in" ) > "$T/raw" 2>/dev/null
  interaction_filter < "$T/raw" | words > "$T/act"
  if [ -f "$IDIR/$b.out" ]; then
    words < "$IDIR/$b.out" > "$T/exp"
  else
    printf '<no-golden-out-file>\n' > "$T/exp"
  fi
  if cmp -s "$T/act" "$T/exp"; then echo pass; else echo fail; fi
}

total=0; base=0; with=0; gained=0; lost=0; mentions=0; blocked=0
: > "$T/gained.txt"
: > "$T/lost.txt"
: > "$T/blocked.txt"

for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
  b=$(agda_base "$f")
  # The same filter `score.sh` uses: scripted cases go through the Makefile
  # and ghc and are not attempted here either.
  { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
  total=$((total+1))
  r0=$(run_one "$b" "$f")
  r1=$(run_one "$b" "$f" -i "$PRIM")
  [ "$r0" = pass ] && base=$((base+1))
  [ "$r1" = pass ] && with=$((with+1))
  if [ "$r0" = fail ] && [ "$r1" = pass ]; then gained=$((gained+1)); echo "$b" >> "$T/gained.txt"; fi
  if [ "$r0" = pass ] && [ "$r1" = fail ]; then lost=$((lost+1));   echo "$b" >> "$T/lost.txt";   fi
  if grep -q 'Agda\.Builtin' "$IDIR/$f" 2>/dev/null; then
    mentions=$((mentions+1))
    [ "$r1" = fail ] && { blocked=$((blocked+1)); echo "$b" >> "$T/blocked.txt"; }
  fi
done

echo "attempted            $total"
echo "pass, as score.sh    $base"
echo "pass, with lib/prim  $with"
echo "gained by lib/prim   $gained"
echo "lost by lib/prim     $lost"
echo "mention Agda.Builtin $mentions"
echo "  ... still failing with lib/prim on the path: $blocked"
echo
echo "--- gained ---"; cat "$T/gained.txt"
echo "--- lost ---";   cat "$T/lost.txt"

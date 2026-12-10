#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# First-blocker census over the *interaction* run of every simple
# `test/interaction` case -- the run `scripts/score.sh`'s interaction row
# actually scores.
#
#   scripts/interaction-protocol-census.sh <label> [path-to-ragda]
#
# # Why this exists, and why it is not `scripts/interaction-batch-census.sh`
#
# `interaction-batch-census.sh` measures what the *checker* does to each file:
# it drops `--interaction` and reads the exit code.  That is the ceiling on
# what the protocol can say, but it is not what the scorecard measures.  The
# scorecard compares a *transcript*, and a transcript can diverge for reasons
# the batch run cannot see:
#
#   * a command after `Cmd_load` that is not ported (the file loaded fine);
#   * `Direct` highlighting, which the batch run never emits at all;
#   * an option in `Cmd_load`'s own `argv`, which the batch run is not given;
#   * a warning the golden carries and this build does not print.
#
# So this census classifies each case by what `ragda --interaction` *said*,
# which is the thing the comparison sees.  The three groups the classification
# is built to separate, in the order a reader should act on them:
#
#   LOAD/<why>   `Cmd_load` itself refused, for the reason <why>.
#
#                **This bucket is NOT "blocked on a `Succeed`-side feature",
#                and saying so is what kept this row still for a week.**  The
#                sentence that used to stand here said it was, a brief quoted
#                the sentence, and eight merges of `Succeed` work were spent
#                against a row that could not move.  Measured at tip
#                2026-09-16:
#
#                  399 LOAD, of which 362 have a golden that wants a
#                  `*All Goals*` block, and 360 contain a `?` or a `{!`.
#                  Only **34** are both hole-free and goal-list-free, i.e.
#                  reachable by `Succeed`-side work at all -- and they spread
#                  over 30 distinct blockers, at most 2 to a blocker.
#
#                A LOAD case names its *proximate* blocker; clearing that
#                blocker moves 91% of them onto the hole gate behind it, which
#                no `Succeed` feature touches.  The `LOAD-FAMILY` histogram
#                below is what separates the two, and it is the number to plan
#                from, never the raw LOAD count.
#   CMD/<name>   the load got through and a *later* command is unimplemented.
#                This is the "a command is missing" bucket.
#   HIGHLIGHT    nothing refused, but the golden carries
#                `agda2-highlight-add-annotations` (i.e. the `.in` asked for
#                `Direct` highlighting) and the transcript does not match.
#   TRANSCRIPT   nothing refused, no highlighting asked for, and the
#                transcript still differs -- a reifier or protocol defect,
#                which is the genuinely interaction-side bucket.
#   PASS         the transcript matches.
#
# The expansion and filter chains below are copied verbatim from
# `scripts/score.sh` so that `PASS` here means `PASS` there.  If they drift,
# this census stops measuring the scored program; check it by comparing the
# `PASS` count against the interaction row.
#
# Writes target/census/<label>.interaction-proto.tsv with one
# `bucket<TAB>basename<TAB>detail` line per case and prints the histogram.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [path-to-ragda]}"
B="${2:-${RAGDA:-$here/target/release/ragda}}"
B="$(cd "$(dirname "$B")" && pwd)/$(basename "$B")"
AGDA="${AGDA_REFERENCE_REPO:-$HOME/agda}"
IDIR="$AGDA/test/interaction"
IPARENT="$AGDA/test/"
out="$here/target/census"; mkdir -p "$out"
tsv="$out/$label.interaction-proto.tsv"

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }
words() { tr -s '[:space:]' '\n' | grep -v '^$'; }

# `expandInScript`, transcribed from test/Interaction/Simple/Tests.hs.
interaction_expand() {  # $1 = .in file, $2 = absolute path of the .agda file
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

# `filterOutput`, same source.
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

T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
: > "$tsv"

for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
  b=$(agda_base "$f")
  # `score.sh`'s own filter for the simple half.
  { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
  flags=""
  [ -f "$IDIR/$b.flags" ] && flags=$(cat "$IDIR/$b.flags")
  interaction_expand "$IDIR/$b.in" "$IDIR/$f" > "$T/in"
  ( cd "$IDIR" && timeout "${TIMEOUT:-60}" "$B" -v0 -i . -i .. --interaction \
      --ignore-interfaces --no-default-libraries --color=never $flags ${EXTRA_FLAGS:-} \
      < "$T/in" ) > "$T/raw" 2>/dev/null
  interaction_filter < "$T/raw" | words > "$T/act"
  if [ -f "$IDIR/$b.out" ]; then words < "$IDIR/$b.out" > "$T/exp"
  else printf '<no-golden-out-file>\n' > "$T/exp"; fi

  if cmp -s "$T/act" "$T/exp"; then
    printf 'PASS\t%s\t-\n' "$b" >> "$tsv"
    continue
  fi

  # The first `X is not implemented in this port` in the transcript names the
  # first command that refused.  `Cmd_load`'s own refusal carries the
  # checker's reason ("<stage>: <why>") between the lead-in and "No result
  # is reported"; a later command's does not.
  refusal=$(grep -m1 -oE '[A-Za-z_]+ is not implemented in this port of Agda:.*' "$T/raw")
  if [ -n "$refusal" ]; then
    cmd=${refusal%% *}
    if [ "$cmd" = Cmd_load ] || [ "$cmd" = Cmd_load_no_metas ]; then
      why=$(printf '%s' "$refusal" | sed -E 's/.* of Agda: ([a-z-]+: .*)\. No result is reported rather than a possibly incorrect one\..*/\1/')
      [ "$why" = "$refusal" ] && why="no detail"
      printf 'LOAD\t%s\t%s\n' "$b" "$why" >> "$tsv"
    else
      printf 'CMD\t%s\t%s\n' "$b" "$cmd" >> "$tsv"
    fi
    continue
  fi

  if [ -f "$IDIR/$b.out" ] && grep -q 'agda2-highlight-add-annotations' "$IDIR/$b.out"; then
    printf 'HIGHLIGHT\t%s\t-\n' "$b" >> "$tsv"
  else
    # First golden word that is not in the actual output, as a hint.
    hint=$(diff "$T/exp" "$T/act" | grep -m1 '^[<>]' | cut -c1-60)
    printf 'TRANSCRIPT\t%s\t%s\n' "$b" "${hint:--}" >> "$tsv"
  fi
done

echo "--- interaction protocol first blockers ($(wc -l < "$tsv") simple cases)"
cut -f1 "$tsv" | sort | uniq -c | sort -rn | sed 's/^/  /'

# --- LOAD-FAMILY: the split that says which LOAD cases `Succeed` work reaches.
#
# A LOAD row names its *proximate* refusal.  Two further facts decide whether
# clearing that refusal can ever make the case pass, and both are read off the
# corpus rather than off the transcript:
#
#   HASHOLE     the source contains `?` or `{!`.  `checkSolvedMetas` refuses a
#               module with an unsolved interaction point and
#               `agda-cli`'s `no_interaction_points` refuses to build
#               `LoadResult::Checked` for such a file, so the case falls
#               straight onto that gate the moment its named blocker is fixed.
#   WANTSGOALS  the golden carries a `*All Goals*` block or a non-empty
#               `agda2-goals-action`.  Then passing needs the port to
#               enumerate the interaction points *and reify their types*, and
#               no `Succeed`-side feature supplies either.
#
# `SUCCEED-REACHABLE` is the complement: no hole, no goal list wanted.  That
# count, not the LOAD total, is the ceiling on what `Succeed` work moves here.
echo
echo "--- LOAD-FAMILY (what a Succeed-side fix can actually reach)"
awk -F'\t' -v idir="$IDIR" '
  $1=="LOAD" {
    src=""
    # Indexed, not `for (i in ext)`: awk leaves that order unspecified and
    # `.lagda.md` must never be tried before `.agda`.
    n_ext = split(".agda .lagda .lagda.md .lagda.rst .lagda.tex .lagda.org .lagda.tree .lagda.typ", ext, " ")
    for (i = 1; i <= n_ext; i++) {
      p = idir "/" $2 ext[i]
      if ((getline line < p) >= 0) { close(p); src=p; break }
    }
    hole="NOHOLE"
    if (src != "") { while ((getline line < src) > 0) if (line ~ /\?/ || line ~ /\{!/) { hole="HASHOLE"; break }
                     close(src) }
    g="NO-GOALS"
    o = idir "/" $2 ".out"
    while ((getline line < o) > 0) if (line ~ /agda2-goals-action .\([0-9]/ || line ~ /\*All Goals\*/) { g="WANTSGOALS"; break }
    close(o)
    if (hole=="NOHOLE" && g=="NO-GOALS") { reach++; print $2 > "/dev/stderr" } else n[hole "/" g]++
    total++
  }
  END {
    for (k in n) printf "  %-22s %d\n", k, n[k]
    printf "  %-22s %d\n", "SUCCEED-REACHABLE", reach
    printf "  %-22s %d\n", "(LOAD total)", total
  }' "$tsv" 2>"$out/$label.interaction-succeed-reachable.txt"
echo "  the $(wc -l < "$out/$label.interaction-succeed-reachable.txt") reachable names are in"
echo "  $out/$label.interaction-succeed-reachable.txt; their blockers:"
awk -F'\t' 'NR==FNR{r[$1]=1;next} $1=="LOAD" && ($2 in r){print $3}' \
    "$out/$label.interaction-succeed-reachable.txt" "$tsv" \
  | sed -E 's/\(\/home[^)]*\)//g; s/[0-9]+/N/g; s/(.{0,62}).*/\1/' \
  | sort | uniq -c | sort -rn | head -12 | sed 's/^/    /'

echo
echo "--- LOAD, by proximate refusal (NOT a ranking; see LOAD-FAMILY above)"
awk -F'\t' '$1=="LOAD" {print $3}' "$tsv" \
  | sed -E -e 's/.*the termination checker could not extract.*/termination checker: incomplete call graph/' \
           -e 's/(.{0,64}).*/\1/' -e 's/[0-9]+/N/g' \
  | sort | uniq -c | sort -rn | head -25
echo
echo "--- CMD (the file loaded; a later command is unimplemented)"
awk -F'\t' '$1=="CMD" {print $3}' "$tsv" | sort | uniq -c | sort -rn
echo
echo "--- TRANSCRIPT (nothing refused; a reifier or protocol defect)"
awk -F'\t' '$1=="TRANSCRIPT" {printf "  %s\t%s\n", $2, $3}' "$tsv"

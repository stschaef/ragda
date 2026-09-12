#!/usr/bin/env bash
# The scorecard. The ONLY progress metric that counts.
#
#   Agda ships 4375 test cases. This reports how many ragda passes.
#
#   Succeed (2002): must exit 0. Anything else is a fail.
#   Fail    (1850): must exit 42 AND name the same [ErrorName] the golden
#                   .err names. Rejecting for the wrong reason is NOT a pass.
#   interaction (523): must match the golden transcript, word for word,
#                   under upstream's own harness (see `interaction_row`).
#
# Usage: scripts/score.sh [path-to-ragda]   (default: target/release/ragda)
#
# Environment (all for iteration only; a plain run measures everything):
#   SCORE_ONLY=succeed|fail|interaction   run one row only
#   SCORE_VERBOSE=1                       list the failing interaction cases
#   SCORE_VERBOSE=2                       ...and word-diff each against its golden
#   SCORE_ONE=NAME                        run one interaction case
#   SCORE_LIMIT=N                         stop after N interaction cases
set -u
B=${1:-target/release/ragda}
INC="-i $HOME/agda/src/data/lib/prim -i $HOME/agda/test"
ONLY=${SCORE_ONLY:-all}

sp=0; st=0
if [ "$ONLY" = all ] || [ "$ONLY" = succeed ]; then
for f in "$HOME"/agda/test/Succeed/*.agda "$HOME"/agda/test/Succeed/*.lagda*; do
  [ -f "$f" ] || continue; st=$((st+1))
  timeout 20 "$B" $INC -i "$HOME/agda/test/Succeed" "$f" >/dev/null 2>&1
  [ $? -eq 0 ] && sp=$((sp+1))
done
fi

fp=0; ft=0; frej=0
if [ "$ONLY" = all ] || [ "$ONLY" = fail ]; then
for f in "$HOME"/agda/test/Fail/*.agda "$HOME"/agda/test/Fail/*.lagda*; do
  [ -f "$f" ] || continue; ft=$((ft+1))
  err="${f%.*}.err"
  out=$(timeout 20 "$B" $INC -i "$HOME/agda/test/Fail" "$f" 2>&1); rc=$?
  [ $rc -eq 42 ] && frej=$((frej+1))
  [ $rc -eq 42 ] && [ -f "$err" ] || continue
  g=$(grep -oE '\[[A-Za-z]+\]' "$err" | head -1)
  o=$(echo "$out" | grep -oE '\[[A-Za-z]+\]' | head -1)
  [ -n "$g" ] && [ "$g" = "$o" ] && fp=$((fp+1))
done
fi

# --------------------------------------------------------------------------
# interaction
# --------------------------------------------------------------------------
#
# Upstream drives test/interaction two ways, and 523 is the two of them added
# up:
#
#   * 465 "simple" cases -- an .agda/.lagda with an .in next to it and no .sh
#     -- run by `Interaction.Simple.Tests` (test/Interaction/Simple/Tests.hs).
#     The .in is a script in a small shorthand, expanded by a fixed chain of
#     `sed` substitutions into IOTCM command lines, fed to
#     `agda --interaction` on stdin; stdout is normalised by a fixed chain of
#     regexes and compared against the .out golden.  The comparison is
#     `T.words t1 == T.words t2` (Utils.textDiffWithTouch), i.e. exact but
#     whitespace-insensitive.
#
#   * 58 scripted cases -- the ones with a .sh or .hs driver, or with no .in
#     at all -- run by test/interaction/Makefile, which shells out to ghc.
#     They are NOT attempted here: they need `runghc` and the Agda source
#     tree's mk/*.mk.  They are counted in the denominator anyway, because
#     they are real upstream test cases that this port does not pass.
#
# `interaction_expand` and `interaction_filter` below are transcriptions of
# `expandInScript` and `filterOutput` from Tests.hs, and `interaction_words`
# is `Utils.textDiffWithTouch`'s `T.words t1 == T.words t2`.  Nothing here is
# looser than upstream: if a case only half-works it does not pass.
#
# Checked by running this row against the real `agda` 2.9.0 binary, which is
# the only way to know the transcription is faithful.
# `crates/agda-driver/tests/interaction_golden.rs` has an independent Rust
# transcription of the same two functions; they agree.
#
# If you repeat that check: run the reference binary with
#
#     Agda_datadir=$HOME/agda/src/data scripts/score.sh $(command -v agda)
#
# Without it, ~27 cases "fail" for the reference binary too, every one of them
# only in a character offset into `lib/prim/Agda/Primitive.agda` and friends
# (e.g. `446` where the golden says `388`).  Those offsets are definition
# sites in the *primitive library*, and an installed `agda` resolves that
# library through its own data directory, not through `~/agda`, so it reads a
# different copy from the one the goldens were recorded against.  It is an
# environment mismatch, not a harness bug -- setting `Agda_datadir` makes them
# pass.

IDIR="$HOME/agda/test/interaction"
IPARENT="$HOME/agda/test/"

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

interaction_words() { tr -s '[:space:]' '\n' | grep -v '^$'; }

ip=0; it=0; isimple=0
if [ "$ONLY" = all ] || [ "$ONLY" = interaction ]; then
  ABS_B=$(cd "$(dirname "$B")" >/dev/null 2>&1 && pwd)/$(basename "$B")
  ITMP=$(mktemp -d)
  for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
    it=$((it+1))
    [ "${SCORE_LIMIT:-0}" != 0 ] && [ $isimple -ge "${SCORE_LIMIT:-0}" ] && continue
    # `dropAgdaExtension`: every extension `Agda.Interaction.FindFile`
    # accepts, longest first, so that `X.lagda.md` gives `X` and not `X.lagda`.
    b=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
    [ -n "${SCORE_ONE:-}" ] && [ "$b" != "$SCORE_ONE" ] && continue
    # Scripted case: driven by the Makefile through ghc, not attempted.
    { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
    isimple=$((isimple+1))
    flags=""
    [ -f "$IDIR/$b.flags" ] && flags=$(cat "$IDIR/$b.flags")
    interaction_expand "$IDIR/$b.in" "$IDIR/$f" > "$ITMP/in"
    ( cd "$IDIR" && timeout 60 "$ABS_B" -v0 -i . -i .. --interaction \
        --ignore-interfaces --no-default-libraries --color=never $flags \
        < "$ITMP/in" ) > "$ITMP/raw" 2>/dev/null
    interaction_filter < "$ITMP/raw" | interaction_words > "$ITMP/act"
    if [ -f "$IDIR/$b.out" ]; then
      # An *empty* golden is a real expectation (Token-highlighting-with-parse-error),
      # so this must not be folded into the test below: `interaction_words`
      # exits non-zero on empty input.
      interaction_words < "$IDIR/$b.out" > "$ITMP/exp"
    else
      # No golden value at all.  tasty-silver reports that as a failure (it
      # offers to create one), so make sure nothing can match it.
      printf '<no-golden-out-file>\n' > "$ITMP/exp"
    fi
    if cmp -s "$ITMP/act" "$ITMP/exp"; then
      ip=$((ip+1))
    elif [ "${SCORE_VERBOSE:-0}" != 0 ]; then
      echo "  interaction FAIL: $b" >&2
      [ "${SCORE_VERBOSE:-0}" = 2 ] && diff "$ITMP/exp" "$ITMP/act" >&2 | head -30
    fi
    rm -f "$ITMP/in" "$ITMP/raw" "$ITMP/act" "$ITMP/exp"
  done
  rmdir "$ITMP" 2>/dev/null
fi

tot=$((st+ft+it)); pass=$((sp+fp+ip))
printf '\n  Succeed      %5d / %4d\n' $sp $st
printf '  Fail         %5d / %4d   (%d rejected, %d with the wrong error)\n' $fp $ft $frej $((frej-fp))
printf '  interaction  %5d / %4d   (%d run by this harness, %d need ghc)\n' \
       $ip $it $isimple $((it-isimple))
printf '  ---------------------------\n'
[ $tot -gt 0 ] || tot=1
printf '  TOTAL        %5d / %4d   (%d%%)\n\n' $pass $tot $((pass*100/tot))

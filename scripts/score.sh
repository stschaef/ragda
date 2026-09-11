#!/usr/bin/env bash
# The scorecard. The ONLY progress metric that counts.
#
#   Agda ships 4375 test cases. This reports how many ragda passes.
#
#   Succeed (2002): must exit 0. Anything else is a fail.
#   Fail    (1850): must exit 42 AND name the same [ErrorName] the golden
#                   .err names. Rejecting for the wrong reason is NOT a pass.
#   interaction (523): must match the golden transcript.
#
# Usage: scripts/score.sh [path-to-ragda]   (default: target/release/ragda)
set -u
B=${1:-target/release/ragda}
INC="-i $HOME/agda/src/data/lib/prim -i $HOME/agda/test"

sp=0; st=0
for f in "$HOME"/agda/test/Succeed/*.agda "$HOME"/agda/test/Succeed/*.lagda*; do
  [ -f "$f" ] || continue; st=$((st+1))
  timeout 20 "$B" $INC -i "$HOME/agda/test/Succeed" "$f" >/dev/null 2>&1
  [ $? -eq 0 ] && sp=$((sp+1))
done

fp=0; ft=0; frej=0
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

it=$(ls "$HOME"/agda/test/interaction/*.agda 2>/dev/null | wc -l)
ip=0   # no Cmd_load yet; update when interaction runs

tot=$((st+ft+it)); pass=$((sp+fp+ip))
printf '\n  Succeed      %5d / %4d\n' $sp $st
printf '  Fail         %5d / %4d   (%d rejected, %d with the wrong error)\n' $fp $ft $frej $((frej-fp))
printf '  interaction  %5d / %4d\n' $ip $it
printf '  ---------------------------\n'
printf '  TOTAL        %5d / %4d   (%d%%)\n\n' $pass $tot $((pass*100/tot))

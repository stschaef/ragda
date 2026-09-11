#!/bin/bash
cd /home/steven/agda
export Agda_datadir=/home/steven/agda/src/data
R=/home/steven/ragda/.claude/worktrees/agent-ab1d9a4b689fd2b48/target/release/ragda
RES="$1"
while IFS=$'\t' read -r code b msg; do
  [ "$code" = "42" ] || continue
  out=$("$R" --dump-ast -v0 -i test/Succeed -i test/ "test/Succeed/$b" 2>&1 | grep -aA2 'error:' | head -3 | tr '\n' '|')
  echo -e "$b\t$out"
done < "$RES"

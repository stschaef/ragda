#!/bin/bash
cd /home/steven/agda
export Agda_datadir=/home/steven/agda/src/data
R=/home/steven/ragda/.claude/worktrees/agent-ab1d9a4b689fd2b48/target/release/ragda
for f in "$@"; do
  echo "== $f"
  "$R" --dump-ast -v0 -i test/Succeed -i test/ "test/Succeed/$f.agda" 2>&1 | grep -aA2 -E 'error:|unimplemented|panicked' | head -5
done

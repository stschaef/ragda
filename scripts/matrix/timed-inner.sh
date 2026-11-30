#!/usr/bin/env bash
# timed-inner.sh <prefix> <timeout-s> cmd...
# Runs INSIDE the systemd scope (matrix.sh starts it with systemd-run), so the
# scope's cgroup is ours to read: memory.peak (high-water mark of the whole
# process tree, page cache included) and memory.events (oom_kill).
# Writes <prefix>.out (stdout+stderr), .time (GNU time -v), .peak (bytes),
# .events.  Exits with the command's status (124 = timeout).
p=$1; t=$2; shift 2
"${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}" -v -o "$p.time" timeout -k 10 "$t" "$@" > "$p.out" 2>&1
ec=$?
cg=/sys/fs/cgroup$(sed -n 's/^0:://p' /proc/self/cgroup)
cat "$cg/memory.peak" > "$p.peak" 2>/dev/null
grep '^oom_kill ' "$cg/memory.events" > "$p.events" 2>/dev/null
exit $ec

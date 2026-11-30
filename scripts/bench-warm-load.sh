#!/usr/bin/env bash
# The same-module warm re-check.
#
#   scripts/bench-warm-load.sh [old-binary]
#
# With no argument it measures the current binary's cold check against its own
# warm load. Given a second binary (e.g. one built before a change to the
# interface path) it also prints that one's warm column, for an A/B.
#
# THE TRAP, and it has already cost one measurement: the option fingerprint
# includes `binary_identity` -- the binary's path, size and mtime -- so an
# interface written by one binary is `OptionsChanged` to another, and that
# other's "warm" run silently re-checks the module COLD. The artefact reads as
# "a warm load costs exactly what a cold check costs", which is indistinguishable
# from the finding this benchmark exists to test. Every binary populates the
# cache it then reads. Do not factor that `rm -rf _build` away.
#
# Timings are hyperfine's: GNU time's %e has 10 ms resolution and cannot see a
# 5 ms warm load. Peak RSS is GNU time's %M, which is the only thing that
# reports it -- and note there is no /usr/bin/time on this host.
set -u
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
NEW="${RAGDA:-$here/target/release/ragda}"
OLD="${1:-}"
T="${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}"
W="$here/target/bench-warm"
SIZES="${SIZES:-200 800 1600 3200}"

command -v hyperfine >/dev/null || { echo "hyperfine is not installed"; exit 1; }
[ -x "$T" ] || { echo "no GNU time at $T"; exit 1; }
[ -x "$NEW" ] || { echo "no binary at $NEW"; exit 1; }
# Absolute, both of them: the loop runs from a scratch directory, and a relative
# binary path silently becomes "not executable" there -- which skips the A/B
# column without saying so.
NEW=$(cd "$(dirname "$NEW")" && pwd)/$(basename "$NEW")
if [ -n "$OLD" ]; then
  [ -x "$OLD" ] || { echo "no binary at $OLD"; exit 1; }
  OLD=$(cd "$(dirname "$OLD")" && pwd)/$(basename "$OLD")
fi

rm -rf "$W"; mkdir -p "$W"; cd "$W" || exit 1

gen() { # $1 = N -- a chain of N definitions over a tiny Nat, no imports, so
        # nothing here measures the import cone.
  local n=$1
  { echo "module Gen$n where"; echo
    echo "data Nat : Set where"; echo "  zero : Nat"; echo "  suc  : Nat -> Nat"; echo
    echo "add : Nat -> Nat -> Nat"
    echo "add zero    m = m"
    echo "add (suc n) m = suc (add n m)"; echo
    echo "d0 : Nat"; echo "d0 = zero"
    for i in $(seq 1 "$n"); do
      echo; echo "d$i : Nat"; echo "d$i = add (suc d$((i-1))) (suc zero)"
    done
  } > "Gen$n.agda"
}

rss() { $T -f "%M" "$@" 2>&1 >/dev/null | tail -1; }

mean_ms() {
  local j=hf.$$.json
  hyperfine --style none --warmup 2 --min-runs 10 --export-json "$j" "$1" >/dev/null 2>&1 || { echo "?"; return; }
  awk 'match($0,/"mean": *[0-9.eE+-]+/){printf "%.1f", substr($0,RSTART+8,RLENGTH-8)*1000; exit}' "$j"
  rm -f "$j"
}

echo "load average at start: $(cut -d' ' -f1-3 /proc/loadavg)"
echo
printf '%-10s %9s %10s %10s %10s %10s %9s\n' \
   module image coldRSS_kB warmRSS_kB parseRSS_kB cold_ms warm_ms
for n in $SIZES; do
  gen "$n"; m="Gen$n"
  rm -rf _build
  cold=$(rss "$NEW" --ignore-interfaces --no-write-interfaces "$m.agda")
  cms=$(mean_ms "$NEW --ignore-interfaces --no-write-interfaces $m.agda")
  rm -rf _build
  "$NEW" "$m.agda" >/dev/null 2>&1
  img=$(stat -c%s _build/*/"$m"-????????????????.agdai 2>/dev/null || echo 0)
  warm=$(rss "$NEW" "$m.agda")
  wms=$(mean_ms "$NEW $m.agda")
  # --dump-cst stops after the parse, and the parse is the floor a warm load
  # cannot go below: the interface lookup needs the module name and the file's
  # own {-# OPTIONS #-}, and both take one.
  parse=$(rss "$NEW" --dump-cst "$m.agda")
  printf '%-10s %9s %10s %10s %10s %10s %9s\n' \
     "$m" "$img" "$cold" "$warm" "$parse" "$cms" "$wms"

  if [ -n "$OLD" ] && [ -x "$OLD" ]; then
    rm -rf _build
    "$OLD" "$m.agda" >/dev/null 2>&1          # its OWN cache: see the trap above
    printf '%-10s %9s %10s %10s %10s %10s %9s   <- %s\n' \
       "$m" "$img" "-" "$(rss "$OLD" "$m.agda")" "-" "-" \
       "$(mean_ms "$OLD $m.agda")" "$(basename "$OLD")"
  fi
done
echo
echo "load average at end:   $(cut -d' ' -f1-3 /proc/loadavg)"

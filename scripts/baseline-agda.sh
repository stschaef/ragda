#!/usr/bin/env bash
# Measure wall-clock time and peak RSS of the reference Haskell Agda on a set
# of inputs, so that the Rust port has concrete numbers to beat.
#
# Peak RSS is a headline metric of this project (see PORTING.md), so we record
# it for every case, not just the aggregate.
#
# Usage: scripts/baseline-agda.sh <output.tsv> <file.agda>...
set -uo pipefail

out=${1:?usage: baseline-agda.sh OUT.tsv FILE...}
shift
agda_bin=${AGDA_BIN:-agda}

printf 'file\tstatus\tseconds\tpeak_rss_bytes\n' > "$out"

for f in "$@"; do
  # /usr/bin/time -l reports maximum resident set size in bytes on macOS and
  # in kilobytes on Linux; normalise to bytes.
  tmp=$(mktemp)
  start=$(python3 -c 'import time;print(time.time())')
  # Upstream's runner puts the test directory (and test/Common, which many
  # cases import) on the include path; without it every case fails the
  # module-name check instead of exercising the type checker.
  dir=$(dirname "$f")
  /usr/bin/time -l "$agda_bin" --no-libraries --ignore-interfaces \
      -i "$dir" ${COMMON_INCLUDE:+-i "$COMMON_INCLUDE"} "$f" > /dev/null 2> "$tmp"
  status=$?
  end=$(python3 -c 'import time;print(time.time())')

  rss=$(grep -Eo '[0-9]+ +maximum resident set size' "$tmp" | grep -Eo '^[0-9]+')
  case "$(uname -s)" in
    Linux) rss=$(( ${rss:-0} * 1024 )) ;;
  esac

  secs=$(python3 -c "print(f'{$end-$start:.3f}')")
  printf '%s\t%s\t%s\t%s\n' "$f" "$status" "$secs" "${rss:-0}" >> "$out"
  rm -f "$tmp"
done

echo "wrote $out"
python3 - "$out" <<'PY'
import sys, statistics
rows = [l.split('\t') for l in open(sys.argv[1]).read().splitlines()[1:]]
ok = [r for r in rows if r[1] == '0']
if not ok:
    print('no successful runs'); raise SystemExit
t = [float(r[2]) for r in ok]
m = [int(r[3]) for r in ok]
print(f'{len(ok)}/{len(rows)} succeeded')
print(f'time   median {statistics.median(t):.2f}s  max {max(t):.2f}s  total {sum(t):.1f}s')
print(f'RSS    median {statistics.median(m)/1e6:.0f}MB  max {max(m)/1e6:.0f}MB')
worst = max(ok, key=lambda r: int(r[3]))
print(f'worst RSS: {worst[0]} at {int(worst[3])/1e6:.0f}MB')
PY

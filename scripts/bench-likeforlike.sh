#!/usr/bin/env bash
# The one comparison in this project that is like-for-like.
#
# Every other agda-vs-ragda number is apples-to-oranges, because the two
# binaries stop in different places: reference Agda type checks, and `ragda`
# reaches the type checker but has no success arm (`crates/agda-cli/src/
# typecheck.rs`: Rules/{Decl,Def,Data,Record,LHS} are not ported, so the only
# outcomes are `Error` and `Unsupported`). Comparing those two is comparing two
# different amounts of work, whatever the ratio comes out at.
#
# There is exactly one depth at which all three systems demonstrably do the
# same work: **scope checking**.
#
#   agda  --only-scope-checking     stop after scope checking the module
#   mikan --only-scope-checking     same flag, same fork
#   ragda --dump-ast                lex, parse, scope check, print, stop
#
# and the comparison is further restricted to the files on which **all three
# exit 0**, so no column is credited for a file another column rejected.
# Everything outside that intersection is reported separately and is NOT part
# of the comparison.
#
# SAFETY: every subject — including ragda, so the methodology is identical in
# all three columns — runs inside one `systemd-run --user --scope` with
# MemoryMax=10G and swap off, one subject at a time, one process per file with
# a 120 s per-file timeout.
#
# Output: one TSV per subject in $OUT, columns
#     index <TAB> file <TAB> wall_s <TAB> peak_rss_kb <TAB> exit
#
# Usage: scripts/bench-likeforlike.sh [OUT_DIR] [CORPUS_DIR]
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT="${1:-$ROOT/.scratch-bench2/lfl}"
AGDA_SRC="${AGDA_REFERENCE_REPO:-$HOME/agda}"
CORPUS="${2:-$AGDA_SRC/test/Succeed}"
TIME="${GNU_TIME:-$(type -P time || echo /run/current-system/sw/bin/time)}"
PRIM="$AGDA_SRC/src/data/lib/prim"
AGDA="${AGDA:-$(command -v agda)}"
MIKAN="${MIKAN:-${MIKAN_SRC:-$HOME/mikan}/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan}"
RAGDA="${RAGDA:-$ROOT/target/release/ragda}"
PER_FILE_TIMEOUT="${PER_FILE_TIMEOUT:-120}"
CAP="${CAP:-10G}"

# There is no /usr/bin/time on this host. A hard-coded one silently zeroes an
# entire RSS column, which has already happened once in this project.
[ -x "$TIME" ] || { echo "no GNU time at $TIME" >&2; exit 1; }

# STRIDE=k measures every k-th file of the sorted corpus. This is a *sample*,
# not a filter: taking every k-th name from a path-sorted list is independent
# of anything about the files, so it cannot select for easy ones the way
# "the first N" or "the small ones" would. It exists because this box is shared
# and a full sweep of three subjects costs over an hour of contended wall
# clock; the sample size is reported next to every number derived from it.
STRIDE="${STRIDE:-1}"

mkdir -p "$OUT"
find "$CORPUS" -maxdepth 1 -name '*.agda' | sort > "$OUT/files-all.txt"
awk -v k="$STRIDE" 'NR % k == 1 || k == 1' "$OUT/files-all.txt" > "$OUT/files.txt"
n=$(wc -l < "$OUT/files.txt")
echo "corpus: $n of $(wc -l < "$OUT/files-all.txt") files under $CORPUS (STRIDE=$STRIDE)"
echo "loadavg at start: $(cut -d' ' -f1-3 /proc/loadavg)"

# One sweep: $1 = subject name, $2 = binary, rest = flags before the file.
sweep() {
  local name="$1" bin="$2"
  shift 2
  local flags=("$@")
  if [ ! -x "$bin" ] && ! command -v "$bin" >/dev/null 2>&1; then
    echo "$name: not built at $bin -- recorded as absent, not omitted"
    : > "$OUT/$name.tsv"
    return
  fi
  local rus="$OUT/rusage-$name"
  rm -rf "$rus"
  mkdir -p "$rus"
  local script="$OUT/sweep-$name.sh"
  {
    echo 'set -u'
    echo 'i=0'
    echo 'while IFS= read -r f; do'
    echo '  i=$((i+1))'
    printf '  %q -f "%%e %%M %%x" -o %q/$i.r timeout %q %q' \
      "$TIME" "$rus" "$PER_FILE_TIMEOUT" "$bin"
    local a
    for a in "${flags[@]}"; do printf ' %q' "$a"; done
    printf ' "$f" >/dev/null 2>>%q || true\n' "$OUT/$name.stderr"
    printf 'done < %q\n' "$OUT/files.txt"
  } > "$script"

  echo "=== $name: $n files, one process per file, inside one $CAP scope"
  local t0=$SECONDS
  systemd-run --user --scope --slice=ragda.slice -q -p "MemoryMax=$CAP" -p MemorySwapMax=0 \
    -- bash "$script" >/dev/null 2>&1
  echo "    wall for the whole sweep: $((SECONDS - t0))s"

  # GNU time prepends "Command exited with non-zero status N" when the child
  # fails, and on a test corpus most children do; read the LAST line.
  : > "$OUT/$name.tsv"
  local i=0 r last
  while IFS= read -r f; do
    i=$((i + 1))
    r="$rus/$i.r"
    [ -s "$r" ] || continue
    last=$(grep -v '^Command' "$r" | tail -n 1)
    [ -n "$last" ] || continue
    printf '%s\t%s\t%s\n' "$i" "$f" "$last" | tr ' ' '\t' >> "$OUT/$name.tsv"
  done < "$OUT/files.txt"
  echo "    rows: $(wc -l < "$OUT/$name.tsv")"
}

sweep agda "$AGDA" -v0 --ignore-interfaces --no-libraries --only-scope-checking \
  "-i$CORPUS" "-i$(dirname "$CORPUS")"
sweep mikan "$MIKAN" -v0 --ignore-interfaces --no-libraries --only-scope-checking \
  "-i$CORPUS" "-i$(dirname "$CORPUS")"
# ragda needs `-i$PRIM` because it has no compiled-in data directory; agda and
# mikan must NOT get it, or they see two copies of Agda.Primitive and every
# file dies with [AmbiguousTopLevelModuleName] in 30 ms.
sweep ragda "$RAGDA" -v0 --ignore-interfaces --no-libraries --dump-ast \
  "-i$CORPUS" "-i$(dirname "$CORPUS")" "-i$PRIM"

echo
echo "wrote $OUT/{agda,mikan,ragda}.tsv"

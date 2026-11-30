#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# Regenerate (and optionally check against ragda) the reference token streams
# produced by the real Agda lexer.
#
#   scripts/oracle-tokens.sh                        # default corpus, cached
#   scripts/oracle-tokens.sh --corpus DIR --out DIR
#   scripts/oracle-tokens.sh --force                # ignore the cache
#   scripts/oracle-tokens.sh --check ./target/release/ragda
#
# Output layout (all under --out, default oracle-data/tokens):
#   <out>/data/<relpath>.tokens   one dump per corpus file
#   <out>/manifest.tsv            relpath, sha256(source), status, #tokens
#   <out>/errors.tsv              the subset with status != ok
#   <out>/mismatches.tsv          --check only: files where ragda disagrees
#
# The manifest is the cache: a file is re-lexed only when its content hash,
# the oracle format version, or the Agda version has changed.
set -euo pipefail

repo="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"

corpus="$agda_repo/test/Succeed"
out="$repo/oracle-data/tokens"
jobs="$( (command -v nproc >/dev/null && nproc) || sysctl -n hw.ncpu || echo 4)"
force=0
check_bin=""
oracle="$repo/tools/oracle/bin/agda-token-oracle"

usage() { sed -n '2,19p' "${BASH_SOURCE[0]}" | sed 's/^# \{0,1\}//'; exit "${1:-0}"; }

while [ $# -gt 0 ]; do
  case "$1" in
    --corpus)  corpus="$2"; shift 2 ;;
    --out)     out="$2"; shift 2 ;;
    --jobs|-j) jobs="$2"; shift 2 ;;
    --oracle)  oracle="$2"; shift 2 ;;
    --check)   check_bin="$2"; shift 2 ;;
    --force)   force=1; shift ;;
    -h|--help) usage 0 ;;
    *)         echo "unknown argument: $1" >&2; usage 1 ;;
  esac
done

[ -x "$oracle" ] || { echo "oracle not built; run tools/oracle/build.sh" >&2; exit 1; }
[ -d "$corpus" ] || { echo "no such corpus directory: $corpus" >&2; exit 1; }
corpus="$(cd "$corpus" && pwd)"

oracle="$(cd "$(dirname "$oracle")" && pwd)/$(basename "$oracle")"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
case "$out/" in
  "$corpus"/*) echo "refusing to write oracle data inside the corpus: $out" >&2; exit 1 ;;
esac

version="$("$oracle" --version)"
data="$out/data"
manifest="$out/manifest.tsv"
mkdir -p "$data"

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

# ---------------------------------------------------------------- discovery
# Every extension Agda.Syntax.Parser.parseFile accepts.  Paths are recorded
# relative to the corpus root so the generated data is machine independent.
( cd "$corpus" && find . \( -name '*.agda' -o -name '*.lagda' -o -name '*.lagda.md' \
      -o -name '*.lagda.tex' -o -name '*.lagda.rst' -o -name '*.lagda.org' \
      -o -name '*.lagda.typ' \) -type f -print ) \
  | sed 's|^\./||' | LC_ALL=C sort > "$tmp/all.txt"
total=$(wc -l < "$tmp/all.txt" | tr -d ' ')
echo "corpus:   $corpus  ($total files)"
echo "oracle:   $version"
echo "out:      $out"
echo "jobs:     $jobs"
[ "$total" -gt 0 ] || { echo "nothing to do"; exit 0; }

# ------------------------------------------------------------------- hashing
( cd "$corpus" && tr '\n' '\0' < "$tmp/all.txt" \
    | xargs -0 -n 256 -P "$jobs" shasum -a 256 ) \
  | sed 's|^\([0-9a-f]*\)  |\1\t|' | awk -F'\t' -v OFS='\t' '{print $2, $1}' \
  | LC_ALL=C sort > "$tmp/hashes.tsv"

# --------------------------------------------------------------- cache check
if [ "$force" = 0 ] && [ -f "$manifest" ] && \
   [ "$(head -1 "$manifest")" = "$(printf '#oracle\t%s' "$version")" ]; then
  tail -n +2 "$manifest" | cut -f1,2 | LC_ALL=C sort > "$tmp/cached.tsv"
else
  : > "$tmp/cached.tsv"
fi
# A file is up to date iff (path, hash) is unchanged *and* its dump still exists.
{
  LC_ALL=C comm -23 "$tmp/hashes.tsv" "$tmp/cached.tsv" | cut -f1
  LC_ALL=C comm -12 "$tmp/hashes.tsv" "$tmp/cached.tsv" | cut -f1 \
    | while IFS= read -r p; do [ -f "$data/$p.tokens" ] || printf '%s\n' "$p"; done
} | LC_ALL=C sort -u > "$tmp/todo.txt"
todo=$(wc -l < "$tmp/todo.txt" | tr -d ' ')
echo "to lex:   $todo  (cached: $((total - todo)))"

# -------------------------------------------------------------------- lexing
: > "$tmp/status.tsv"
if [ "$todo" -gt 0 ]; then
  mkdir -p "$tmp/chunks"
  chunk=$(( (todo + jobs - 1) / jobs )); [ "$chunk" -lt 1 ] && chunk=1
  split -a 4 -l "$chunk" "$tmp/todo.txt" "$tmp/chunks/c"
  start=$(date +%s)
  find "$tmp/chunks" -name 'c*' -type f -print0 \
    | xargs -0 -P "$jobs" -I{} sh -c \
        '"$1" --root "$2" --out-dir "$3" --files-from "$4" > "$4.status"' \
        _ "$oracle" "$corpus" "$data" {}
  cat "$tmp"/chunks/*.status > "$tmp/status.tsv"
  echo "lexed:    $todo files in $(( $(date +%s) - start ))s"
fi

# ------------------------------------------------------------------ manifest
if [ -f "$manifest" ]; then tail -n +2 "$manifest" > "$tmp/old.tsv"; else : > "$tmp/old.tsv"; fi
python3 - "$tmp" "$version" > "$tmp/manifest.new" <<'PY'
import sys, os
tmp, version = sys.argv[1], sys.argv[2]
def read(name, n):
    d, p = {}, os.path.join(tmp, name)
    if os.path.exists(p):
        for line in open(p, encoding='utf-8'):
            f = line.rstrip('\n').split('\t')
            if len(f) >= n:
                d[f[0]] = f[1:]
    return d
fresh  = read('status.tsv', 3)   # path -> [status, ntokens]
old    = read('old.tsv',    4)   # path -> [hash, status, ntokens]
hashes = read('hashes.tsv', 2)   # path -> [hash]
w = sys.stdout.write
w('#oracle\t%s\n' % version)
for p in sorted(hashes):
    if p in fresh:  st, n = fresh[p][0], fresh[p][1]
    elif p in old:  st, n = old[p][1], old[p][2]
    else:           st, n = 'missing', '0'
    w('\t'.join((p, hashes[p][0], st, n)) + '\n')
PY
mv "$tmp/manifest.new" "$manifest"
tail -n +2 "$manifest" | awk -F'\t' '$3 != "ok"' > "$out/errors.tsv" || true

# ------------------------------------------------------------------- summary
echo
awk -F'\t' 'NR>1 { c[$3]++; n += $4 } END {
  for (k in c) printf "  %-10s %6d files\n", k, c[k]
  printf "  %-10s %6d tokens\n", "tokens", n }' "$manifest"
echo "  manifest  $manifest"
echo "  dumps     $(du -sh "$data" | cut -f1) in $data"
nerr=$(wc -l < "$out/errors.tsv" | tr -d ' ')
[ "$nerr" -gt 0 ] && echo "  errors    $nerr (see $out/errors.tsv)"

# --------------------------------------------------------------------- check
if [ -n "$check_bin" ]; then
  [ -x "$check_bin" ] || { echo "no such ragda binary: $check_bin" >&2; exit 1; }
  echo
  echo "checking $check_bin --dump-tokens against the oracle ..."
  # Run from inside the corpus and pass the *relative* path, so that the
  # "#file" header line matches the oracle's byte for byte.
  tail -n +2 "$manifest" | cut -f1 | tr '\n' '\0' \
    | ( cd "$corpus" && xargs -0 -P "$jobs" -I{} sh -c '
          exp="$2/$3.tokens"; [ -f "$exp" ] || exit 0
          if ! "$1" --dump-tokens "$3" 2>/dev/null | diff -q - "$exp" >/dev/null 2>&1
          then printf "%s\n" "$3"; fi' \
          _ "$check_bin" "$data" {} ) \
    | LC_ALL=C sort > "$out/mismatches.tsv"
  ndiff=$(wc -l < "$out/mismatches.tsv" | tr -d ' ')
  echo "  mismatches $ndiff / $total  (see $out/mismatches.tsv)"
  [ "$ndiff" -eq 0 ] || exit 2
fi

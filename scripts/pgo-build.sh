#!/usr/bin/env bash
# Profile-guided build of ragda.
#
#   scripts/pgo-build.sh [profile]        # profile defaults to "release"
#
# 1. builds an instrumented ragda (-Cprofile-generate) in target/pgo-gen;
# 2. trains it by checking a TypeTopology prefix from scratch: the cones of
#    PGO_TRAIN (default below), none of which is a module the per-module
#    benchmark measures;
# 3. merges the raw profiles with llvm-profdata;
# 4. builds ragda with -Cprofile-use in target/pgo-use, and copies the
#    binary to target/pgo-use/ragda.
#
# Every heavy step runs under ragda.slice.  Needs llvm-profdata (LLVM >= 21
# reads the profiles rustc 1.98's LLVM 22 writes); set LLVM_PROFDATA.
set -euo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
profile="${1:-release}"
tt="${TT:-${RAGDA_WORK:-$HOME/ragda-work}/libs/TypeTopology}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
profdata="${LLVM_PROFDATA:-$(command -v llvm-profdata || echo /nix/store/djdwgbwx1zhjqrwd7zkpc43ml1yrxlli-llvm-21.1.8/bin/llvm-profdata)}"
train="${PGO_TRAIN:-Naturals.Binary Integers.Multiplication Games.TicTacToe1 Ordinals.Arithmetic}"
work="$root/target/pgo-work"
slice=(systemd-run --user --scope -q --slice=ragda.slice -p CPUWeight=50)

rm -rf "$work"
mkdir -p "$work/raw" "$work/iface" "$work/agda-dir"
printf '%s\n' "$tt/typetopology.agda-lib" > "$work/agda-dir/libraries"

echo "== instrumented build"
CARGO_TARGET_DIR="$root/target/pgo-gen" RUSTFLAGS="-Cprofile-generate=$work/raw" \
  "${slice[@]}" -p MemoryMax=6G -- cargo build --profile "$profile" -p agda-cli \
  --manifest-path "$root/Cargo.toml"
gen="$root/target/pgo-gen/$profile/ragda"
[ "$profile" = dev ] && gen="$root/target/pgo-gen/debug/ragda"

if [ "${PGO_CORPUS:-1}" = 1 ]; then
  # Default training set: agda's own test/Succeed corpus, which is in none
  # of the benchmarked libraries, so no library build time is measured on
  # code the profile was trained on.  Each case runs as the sweep runs it;
  # failures are ignored (only the profile matters).
  agda_src="${AGDA_SRC:-${AGDA_REFERENCE_REPO:-$HOME/agda}}"
  suc="$agda_src/test/Succeed"
  echo "== training: agda test/Succeed corpus"
  export gen prim suc work agda_src
  ls "$suc"/*.agda | xargs -P4 -I{} bash -c '
    f="$1"; b=$(basename "$f" .agda); fl=""
    [ -f "$suc/$b.flags" ] && fl=$(tr -s "[:space:]" " " < "$suc/$b.flags")
    d=$(mktemp -d "$work/c.XXXXXX")
    ( cd "$agda_src" && RAGDA_IFACE_DIR="$d" timeout 60 "$gen" -i "$prim" -i "$suc" "$f" --no-libraries $fl ) >/dev/null 2>&1
    rm -rf "$d"' _ {}
else
echo "== training: $train"
cd "$tt"
for m in $train; do
  rel="source/$(echo "$m" | tr . /)"
  if [ -f "$rel.lagda" ]; then f="$rel.lagda"; else f="$rel.agda"; fi
  RAGDA_IFACE_DIR="$work/iface" AGDA_DIR="$work/agda-dir" \
    "${slice[@]}" -p MemoryMax=6G -- "$gen" -i "$prim" "$f" > "$work/train-$m.out" 2>&1 \
    || { echo "training run $m failed (rc=$?); see $work/train-$m.out"; exit 1; }
done
cd "$root"
fi

echo "== merge"
"$profdata" merge -o "$work/merged.profdata" "$work"/raw/*.profraw

echo "== optimised build"
CARGO_TARGET_DIR="$root/target/pgo-use" \
  RUSTFLAGS="-Cprofile-use=$work/merged.profdata" \
  "${slice[@]}" -p MemoryMax=6G -- cargo build --profile "$profile" -p agda-cli \
  --manifest-path "$root/Cargo.toml"
out="$root/target/pgo-use/$profile/ragda"
cp "$out" "$root/target/pgo-use/ragda"
echo "== done: $root/target/pgo-use/ragda"

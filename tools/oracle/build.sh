#!/usr/bin/env bash
# Build tools/oracle/Main.hs against the *already built* Agda library in the
# reference checkout.  No part of the reference checkout is modified: we only
# read its package database and its compiled interface files.
#
#   ./build.sh            # build bin/agda-token-oracle and bin/agda-ast-oracle
#   ./build.sh tokens     # only the token oracle (Main.hs)
#   ./build.sh ast        # only the AST oracle   (AstMain.hs)
#   ./build.sh --check    # only report which GHC / package dbs would be used
#
# Environment:
#   AGDA_REFERENCE_REPO   reference Agda checkout (default: $HOME/agda)
#   CABAL_STORE           cabal store root       (default: $HOME/.cabal/store)
#   GHC                   force a particular ghc binary
set -euo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
cabal_store="${CABAL_STORE:-$HOME/.cabal/store}"
check_only=0
targets="tokens ast"
case "${1:-}" in
  --check)    check_only=1 ;;
  tokens|ast) targets="$1" ;;
  "")         ;;
  *)          echo "build.sh: unknown argument: $1" >&2; exit 1 ;;
esac

die() { echo "build.sh: $*" >&2; exit 1; }

# ---------------------------------------------------------------- package db
# cabal registers the in-place Agda library here after `cabal build lib:Agda`.
pkgdb=""
for d in "$agda_repo"/dist-newstyle/packagedb/ghc-*; do
  [ -f "$d"/Agda-*.conf ] && pkgdb="$d"
done
[ -n "$pkgdb" ] || die "no in-place Agda package db under $agda_repo/dist-newstyle/packagedb.
Build the library first (in the reference checkout, which this script never does for you):
    cd $agda_repo && cabal build lib:Agda"
ghcver="$(basename "$pkgdb" | sed 's/^ghc-//')"

# ------------------------------------------------------------------ compiler
# The in-place library records the exact unit ids of the boot packages it was
# compiled against.  A GHC whose global db has different unit ids cannot link
# it (this happens whenever the nix GHC is bumped), so pick the one that
# matches rather than whatever is first on PATH.
conf="$(echo "$pkgdb"/Agda-*.conf)"
want_base="$(tr ' ' '\n' < "$conf" | grep -o '^base-[0-9.]*-[A-Za-z0-9]*$' | head -1)"
[ -n "$want_base" ] || die "could not read the required base unit id from $conf"

has_base() { # $1 = ghc binary
  local libdir
  libdir="$("$1" --print-libdir 2>/dev/null)" || return 1
  [ -e "$libdir/package.conf.d/$want_base.conf" ]
}

ghc_bin=""
for cand in ${GHC:-} "$(command -v ghc || true)"; do
  [ -n "$cand" ] && has_base "$cand" && { ghc_bin="$cand"; break; }
done
if [ -z "$ghc_bin" ]; then
  # Fall back to scanning the nix store for the GHC that built the library.
  for d in /nix/store/*-ghc-"$ghcver"-with-packages /nix/store/*-ghc-"$ghcver"; do
    [ -x "$d/bin/ghc" ] || continue
    if has_base "$d/bin/ghc"; then ghc_bin="$d/bin/ghc"; break; fi
  done
fi
[ -n "$ghc_bin" ] || die "no ghc-$ghcver found whose global package db provides $want_base.
The Agda library in $agda_repo was built against a GHC that is no longer
installed (nix garbage collection?).  Rebuild it there, or set GHC=..."

# --------------------------------------------------------------- store db(s)
store_dbs=()
for d in "$cabal_store"/ghc-"$ghcver"*/package.db; do
  [ -d "$d" ] && store_dbs+=(-package-db "$d")
done
[ ${#store_dbs[@]} -gt 0 ] || die "no cabal store package db under $cabal_store for ghc-$ghcver"

echo "ghc:        $ghc_bin"
echo "agda pkgdb: $pkgdb"
echo "store dbs:  ${store_dbs[*]}"
[ "$check_only" = 1 ] && exit 0

mkdir -p "$here/bin"

# One build directory per target: the two programs share no modules, and a
# shared -outputdir would make them fight over Main.hi/Main.o.
build_one() { # $1 = source, $2 = binary name, $3 = build subdir
  mkdir -p "$here/build/$3"
  "$ghc_bin" -O1 -Wall -Wno-x-partial --make "$here/$1" \
    -o "$here/bin/$2" \
    -outputdir "$here/build/$3" \
    "${store_dbs[@]}" \
    -package-db "$pkgdb" \
    -package Agda
  echo "built:      $here/bin/$2"
  "$here/bin/$2" --version
}

for t in $targets; do
  case "$t" in
    tokens) build_one Main.hs    agda-token-oracle tokens ;;
    ast)    build_one AstMain.hs agda-ast-oracle   ast    ;;
  esac
done

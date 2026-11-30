#!/usr/bin/env bash
# importPrimitiveModules (Interaction/Imports.hs:729): Agda.Primitive and
# Agda.Primitive.Cubical are loaded before anything else in every run, so the
# interval builtins are bound while *every* module is checked, and
# defineCompData (Rules/Data.hs:323) generates hcomp-D for every
# --cubical-compatible data type -- also one checked before (or without) any
# import of the cubical primitives.  Against real `agda` 2.9.0.
#
#   scripts/prim-modules-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH is checked first and is a failure, as is WRONG-ACCEPT.
# OVER-REJECT is reported but does not fail the suite.  Every row is an
# ≡-by-refl value test.
#
# * Agda.Builtin.Nat imported *before* Agda.Primitive.Cubical (Succeed/Issue2845's
#   shape): hcomp/comp with suc sides computes to suc of the field-wise
#   composition (AccPrimNatFirstSuc, AccPrimNatFirstComp), and to nothing else
#   (RejPrimNatFirstSucBase, RejPrimNatFirstCompZero, RejPrimNatFirstCompBase).
# * A local --cubical-compatible module that never imports the cubical
#   primitives (lib/PrimLocalNat): its constructors get hcomp-D too
#   (AccPrimLocalSu, AccPrimLocalNode -- two fields, each composed), and the
#   kit is not the identity on fields or a confusion of constructors
#   (RejPrimLocalSuBase, RejPrimLocalNodeSwap, RejPrimLocalZeSu).
# * #8587 survives the preload: a module with no cubical option may not import
#   Agda.Primitive.Cubical even though it is already loaded
#   (RejPrimCubicalImportNoFlag, RejPrimCubicalImportCompat; agda says
#   CoInfectiveImport, ragda refuses, 86).
# * Plain modules are unaffected (AccPrimPlainNat, RejPrimPlainNat).
# * Must-fail (measured, then reverted): without the preload the four
#   computing Acc rows exit 42 (OVER-REJECT); without the per-edge
#   IsAgdaPrimitiveCubical check (FileImports::primitive_import_edge) the
#   implicit load is the only load, its check is skipped, and
#   RejPrimCubicalImportNoFlag / RejPrimCubicalImportCompat become
#   WRONG-ACCEPTs.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/prim-modules-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/lib"
cp "$cases"/*.agda "$work/"
cp "$cases"/lib/*.agda "$work/lib/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build" "$work/lib/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" -i "$work/lib" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$work/lib" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

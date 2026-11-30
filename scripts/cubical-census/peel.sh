#!/usr/bin/env bash
# Interfaces (the imports' too) go to a temp cache, never next to a library's
# sources (~/agda/src, ~/cubical, ...): see scripts/iface-import-parity.sh.
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# peel.sh <cubical-peel-dir> <ccl-peel-dir>
# Builds the "peeled" library copies used by the second census layer.  Each
# peel removes one blocker that would otherwise stop every module, so the next
# layer becomes visible.  The copies are NOT the libraries agda checks; read
# their results as "what blocks next", never as acceptance evidence.
#   PEEL-1  Cubical/Core/Primitives.agda: delete the private `sys3 = λ { () }`
#           (absurd lambda at `Partial i0`; ShouldBeEmpty, see repro/Abs.agda)
#   PEEL-2  cubical.agda-lib: drop --no-import-sorts (Type₁ unresolvable after
#           `renaming (Set to Type)`, see repro/TyE.agda)
#   PEEL-3  cubical-categorical-logic.agda-lib: drop --rewriting (out of
#           scope; used by one file) and `depend: cubical`, so the peeled cubical
#           copy is found through -i instead of ~/.agda/libraries
set -e
cp_=$1; cc=$2
CUBICAL_SRC=${CUBICAL_SRC:-$HOME/cubical}
CCL_SRC=${CCL_SRC:-$HOME/cubical-categorical-logic}
mkdir -p "$cp_" "$cc"
rsync -a --delete --exclude _build --exclude .git "$CUBICAL_SRC/" "$cp_/"
rsync -a --delete --exclude _build --exclude .git --exclude .claude --exclude result --exclude env \
  "$CCL_SRC/" "$cc/"
perl -0pi -e 's/  -- \(i0 = i1\) is actually absurd\.\n  sys3 : Partial i0 Type₁\n  sys3 = λ \{ \(\) \}\n/  -- PEEL-1 (ragda census): sys3 removed\n/' "$cp_/Cubical/Core/Primitives.agda"
grep -q 'PEEL-1' "$cp_/Cubical/Core/Primitives.agda"
sed -i 's/ --no-import-sorts//' "$cp_/cubical.agda-lib"
printf 'name: cubical-categorical-logic\ninclude: .\ndepend:\nflags: --cubical --postfix-projections --guardedness -WnoUnsupportedIndexedMatch --guarded\n' \
  > "$cc/cubical-categorical-logic.agda-lib"
echo "peeled copies ready"

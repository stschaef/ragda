#!/usr/bin/env bash
# The blockers a 2026-10 census found under every module of
# the agda/cubical library, plus the dependent-pair regression found on the
# way.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under
# both; AGDA-MISMATCH (the case is wrong) is reported first.
#
# B10, a sort suffix on a renamed sort (`Type₁` after `renaming (Set to Type)`)
# under `--no-import-sorts`.  `canHaveSuffixTest` (Scope/Monad.hs:408) asks the
# builtin table; this port's stand-in, `ScopeM::sort_names`, was filled only by
# the *implicit* primitive import, which `--no-import-sorts` skips.
#   AccRenamedSortSuffix          -- the library's `Cubical.Core.Primitives` idiom.
#   AccSortsSuffixThroughImport   -- the binding reaches the importer through
#                                    `AccSortsExport`'s public re-export, so
#                                    the sort builtins must travel with imports.
#   RejSuffixOnNonSort            -- must-fail: only the six sort builtins take a
#                                    suffix; a renamed `Level` does not.  A fix
#                                    that let any renamed name carry a suffix
#                                    accepts this.
#   RejRenamedSortSuffixWrongLevel-- the suffix is the level: `Type₁ : Type₁` is
#                                    rejected.
#   RejRenamedSortNoImport        -- no import, no `Set`.
#
# B3, an absurd lambda at `Partial i0` (`isDatatype`'s `IsOne` arm,
# Coverage.hs:763-767, and its use in `checkEmptyType` through `splitLast`).
#   AccPartialI0Absurd            -- `Cubical.Core.Primitives`' `sys3`.
#   RejPartialI1Absurd, RejPartialVarAbsurd, RejPartialNegAbsurd
#                                 -- must-fails: `IsOne φ` is empty only when
#                                    `decomposeInterval φ` is; at `i1`, a
#                                    variable or `i ∨ ~ i` agda reports
#                                    ShouldBeEmpty.  A fix that treated every
#                                    `IsOne` as empty accepts all three.
#   AccPartialMeetNegAbsurd       -- `i ∧ ~ i`: `decomposeInterval` (unprimed)
#                                    drops the inconsistent conjunct, so it is
#                                    empty.  Over-rejected until the arm used
#                                    the filtered decomposition.
#
# The regression (measured: passes at 71a13108, 42 UnequalTypes at ccdcfdcf
# and b60f831d, `AccCurryExplicit` panicked in `meta_vars::occurs::killed_type`
# there; passes again at 607487b6).
#   AccSigmaPairDependent, AccCurryExplicit, AccCurryGeneralised
#   RejSigmaPairSwapped, RejCurrySwapped -- the must-fail twins.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/cubical-census-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G -p RuntimeMaxSec=60 \
    agda --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G -p RuntimeMaxSec=60 \
    "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-32s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

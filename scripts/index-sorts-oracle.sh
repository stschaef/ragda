#!/usr/bin/env bash
# Data-type sort checks that depend on --without-K (Rules/Data.hs:179
# checkIndexSorts, :1755 fitsIn's usableAtModality') and the sort-meta
# solution that fitsIn reads (Sort.hs:202, sortOf's MetaV arm).
#
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both,
# and AGDA-MISMATCH is reported first.  A Rej row with a `-- tag: X` line must
# also print `error: [X]` under BOTH: rejecting for the wrong reason is not a
# pass (WRONG-REASON).
#
# AccLargeIndexWithK / AccLargeIndexWithKVec: checkIndexSorts is gated on
# --without-K; `rules::data::WITHOUT_K` was a `const true`, which rejected
# every with-K data type with a large index (26 test/Succeed files at
# 2026-10-20, all under a NotLeqSort agda-cli refused to name).
# RejLargeIndexWithoutK / RejLargeIndexCubicalCompatible / RejImportedWithoutK:
# the same check where the option IS on, including via --cubical-compatible's
# default and via an imported module's own pragma.
# RejForcedIndexArgTooLarge: Fail/LargeIndicesWithoutK.  Without sortOf's
# MetaV arm the unascribed binder's sort meta stayed open, fitsIn postponed,
# and the error surfaced later as NotLeqSort instead of
# ConstructorDoesNotFitInData.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/index-sorts-oracle/cases"
lib="$cases/lib"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
# Over-rejections with a known root cause outside this oracle's subject; a
# known row must be refused at exit 86 (KNOWN-OVER-REJECT), and one that starts
# passing is reported (KNOWN-NOW-PASSES) so the list gets pruned.
#
# AccForcedIndexArgFits, AccMetaSortSolvedFromMeta: `checkSolutionSort` equates
# the binder's sort meta `_s a A` with `Set (_a a A x)`; the occurs check
# prunes `x` from `_a` (PrunedEverything) but `meta_vars::occurs` returns its
# input unchanged, so `assign`'s `fvs ⊆ bound` test still sees `x` in the
# *uninstantiated* `_a a A x` and parks the SortCmp on `_s` itself, for ever.
# Upstream's `occurs` returns the rewritten term (`Occurs.hs:576`,
# `occurs =<< instantiate (MetaV m' es)`).  Meta-solving, not sort comparison.
# Measured 2026-10-20: `instantiateFull v` in `assign` when `fvs ⊄ args`
# passes both rows and gains 7 test/Succeed files (Filter, Issue441,
# Issue458b, Issue6211, Issue8218ListUtils, NoUniverseCheck, RawFunctor) with
# no Fail exit 0 — but moves Fail/Issue1209-4-2, Issue1209-5 and
# QualifiedDoOpen from their goldens to a new stuck SortCmp, so it was not
# landed; the solved sort meta exposes a second gap underneath.
#
# **Landed 2026-10-21, with the second gap closed.**  `meta_vars::assign_go`
# re-instantiates `v` when its free variables block, and switches to it only
# when that removes them.  The second gap was `generalize::inst_full_sort`,
# which stopped at `univSort`/`funSort`/`piSort` and at a `MetaS` spine, so
# `univSort (_8 y)` kept a pruned `_8 y`.  Measured: both rows below pass, the
# three Fail cases reach their goldens (TerminationIssue, TerminationIssue,
# UnequalTypes), and six of the seven Succeed files pass (Issue6211 stops on a
# generalisation refusal).
KNOWN_OVER_REJECT=" "
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  tag="$(sed -n 's/^-- tag: \([A-Za-z.]*\)$/\1/p' "$f" | head -1)"
  aout="$(systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" -i "$lib" "$f" 2>&1)"; a=$?
  rout="$("$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$lib" -i "$prim" "$f" 2>&1)"; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  atag=1; rtag=1
  if [ -n "$tag" ]; then
    grep -qF "error: [$tag]" <<<"$aout" || atag=0
    grep -qF "error: [$tag]" <<<"$rout" || rtag=0
  fi
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ] || [ $atag -eq 0 ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  elif [ "$rv" = "$want" ] && [ $rtag -eq 1 ]; then verdict=PASS
  elif [ "$rv" = "$want" ]; then verdict=WRONG-REASON; bad=1
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-32s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s) %-28s %s\n" \
    "$n" "$want" "$av" "$a" "$rv" "$r" "${tag:--}" "$verdict"
done
exit $bad

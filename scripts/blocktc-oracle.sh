#!/usr/bin/env bash
# `blockTC` and tactic postponement: `tcBlock` (Unquote.hs:752) raises
# `BlockedOnMeta`, `unquoteTactic` (Rules/Term.hs:1707) restores the state,
# strips the computation's fresh metas to neverUnblock and posts an
# `UnquoteTactic` constraint, which `solveConstraint_` (Constraints.hs:299)
# re-runs when a blocking meta is solved.
#
# Acc* must exit 0 under ragda and agda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  Each Acc row has a Rej twin.
#
# Must-fail (measured):
#  * `tc_catch_error` hands the block to the handler (catchTC catches it)
#    -> RejBlockNotCaught WRONG-ACCEPT, AccBlockNotCaught OVER-REJECT;
#  * blockTC returns `tt` instead of blocking -> RejBlockerAll,
#    RejBlockNotCaught, RejBlockThenFails, RejBlockThenWrongValue
#    WRONG-ACCEPT (the tactic never re-runs; `refl` solves the hole);
#  * `process` is instantiateFull without its etaOnce -> RejQuoteEta
#    WRONG-ACCEPT, AccQuoteEta and AccQuoteEtaCubical OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/blocktc-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  if [ -n "${SKIP_AGDA:-}" ]; then a=$([ $want = ok ] && echo 0 || echo 1); else
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  fi
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
rm -f "$cases"/*.agdai
rm -rf "$cases"/_build
exit $bad

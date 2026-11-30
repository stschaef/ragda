#!/usr/bin/env bash
# whenAbstractFreezeMetasAfter (Rules/Decl.hs:547) freezes `ms` from
# `metasCreatedBy m`, a set fixed *before* its wakeupConstraints_.  A
# postponed problem of an earlier declaration that the wake resumes and
# re-postpones gets a fresh meta that is not the signature's own and is not
# frozen.  Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero
# under both, and AGDA-MISMATCH is reported first.
#
# AccAbstractFreezeOnlyOwnMetas: `m`'s pattern lambda waits for its domain,
#   which only the parent clause `g m` supplies; `k`'s abstract freeze in
#   between re-postpones it.  Freezing every meta up to the count after the
#   wake leaves it frozen and unsolved (TypeTopology Locales.InitialFrame).
# RejAbstractFreezeSwapped: the same with `R b a`, which `g` does not accept.
# The leak direction (#418) is abstract-block-oracle RejMetaLeak.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/abstract-freeze-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-28s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

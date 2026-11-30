#!/usr/bin/env bash
# The whnf memo (reduce.rs's ReduceCache, which upstream does not have)
# against abstract and opaque blocks.  Against real `agda` 2.9.0.
#
#   scripts/abstract-memo-oracle.sh [path-to-ragda]
#
# Acc* must exit 0 under both binaries, Rej* non-zero under both;
# AGDA-MISMATCH is checked first and is a failure, as are WRONG-ACCEPT and
# OVER-REJECT.
#
# Whether a definition unfolds depends on abstract mode, the current module
# and the current opaque block (isAccessibleDef).  An abstract/opaque
# definition reduced inside its block and served back reduced outside it is
# an abstraction leak, a wrong accept (Rej rows: in sequence, inside a
# `where`, inside one mutual block, under `unfolding`, and positivity's
# per-definition mode switch); a stuck one served back inside is an
# over-reject (Acc rows).  The memo key carries the RedEnv (`red_env_key`).
#
# Must-fail (measured, then reverted, env-gated build): with the RedEnv out
# of the key *and* the generation never moving, RejMemoAbstractSeq,
# RejMemoAbstractWhere, RejMemoOpaqueWhere, RejMemoAbstractMutual and
# RejMemoOpaqueSeq are WRONG-ACCEPT and AccMemoAbstractReverse OVER-REJECT.
# Either guard alone keeps every row passing: the signature-change bumps
# separate the two modes in every shape found, and the key does not rely on
# that.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cases="$here/abstract-memo-oracle/cases"
root="$(cd "$here/.." && pwd)"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work/"
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-default-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  timeout 60 systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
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

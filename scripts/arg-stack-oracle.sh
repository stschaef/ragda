#!/usr/bin/env bash
# The reduction machine's argument stack (crates/agda-tc/src/reduce.rs,
# `Machine::args`): every spine the machine works on lives on one stack, the
# focus's on top, first elimination on top.  A spine is named by its base,
# never copied from step to step.  Equations closed by refl over the paths
# that push, pop and splice it: a data constructor's arguments spliced in
# order, splits on spliced arguments with a catch-all after them, the
# argument after a scrutinee left in place, a clause's function value
# applied to the rest (`Done` with a rest, an `Apply` frame), a partial
# application applied later, a field of function type projected and
# applied, a lambda chain applied to its arguments, a stuck match that keeps
# its original spine, a literal branch with an argument after it.  A wrong
# reduction is a wrong ACCEPT.
#
# Each row is `ASCommon` plus one `t : <equation>; t = refl` (rows.txt).
# Acc* must exit 0 under agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  Run it under ragda.slice.
#
# Must-fail (2026-11-28): a value node's arguments spliced first-to-last
# instead of last-to-first (`Machine::splice_node` without the `rev`) turns
# RejFstD, RejSndD and RejUnder into WRONG-ACCEPT, and AccFstD, AccSndD,
# AccUnder and AccPick1-3 into OVER-REJECT.  An environment cell taken to
# continue the run below it whether or not its tail is the cell right below
# (`EnvNode::run` in `Machine::push_env` without the contiguity test) turns
# RejEnvRun into WRONG-ACCEPT and AccEnvRun, AccTwice into OVER-REJECT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
dir="$here/arg-stack-oracle"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$dir/cases/ASCommon.agda" "$work/"
bad=0
while IFS=$'\t' read -r n eq; do
  case "$n" in ''|'#'*) continue ;; Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  printf 'module %s where\nopen import ASCommon\n\nt : %s\nt = refl\n' "$n" "$eq" > "$work/$n.agda"
  ( cd "$work" && agda --ignore-interfaces --no-default-libraries -i . "$n.agda" >/dev/null 2>&1 ); a=$?
  ( cd "$work" && timeout 120 "$ragda" --ignore-interfaces --no-write-interfaces -i . -i "$prim" "$n.agda" >/dev/null 2>&1 ); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf '%-20s agda=%-3s ragda=%-3s %s\n' "$n" "$a" "$r" "$verdict"
done < "$dir/rows.txt"
exit $bad

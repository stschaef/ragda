#!/usr/bin/env bash
# Open metas in the termination checker.  Acc* must exit 0 under both ragda and
# agda 2.9.0, Rej* non-zero under both; AGDA-MISMATCH is reported first.
#
# Upstream: an unsolved meta contributes no call (`ExtractCalls Term`'s
# `MetaV x args -> return empty`, Termination/TermCheck.hs:1214; `MetaS`,
# :834) and no name to the recursion pre-pass (`anyDefs` reads metas through
# `stSolvedMetaStore`, RecCheck.hs:170 and Syntax/Internal/Defs.hs:60); a
# solved one is followed (`instantiate`, TermCheck.hs:1153).  This port does
# the same.
#
# AccConstrainedMetaNoRec / AccConstrainedMetaWhere: an open meta that was
# constrained, while elsewhere a solved instance (`cI {_n}`) reaches an open
# meta.  The branch point eb76aed7 refused both (86) through its own
# OpenMetaGate.  AccInstanceArg*: the same instance shape with an
# unconstrained meta (controls).  Rej rows: a real loop beside an open meta
# (RejConstrainedMetaLoop, RejInstanceArgLoop), a loop through a meta solved to
# a member (RejInstanceArgMutualSolved), and a loop through a with-function
# (RejInstanceArgWithLoop).
#
# RejUnfrozenMetaSolvedTwice: the guard for a meta this port leaves open and
# agda solves.  agda solves `_x := 1` and rejects `x ≡ 2` (42).  Must-fail,
# measured 2026-11-27: a build whose `assign` always postpones (simulating the
# solver gap) gives 86, from agda-cli's "--allow-unsolved-metas: a
# declaration's unsolved constraints were carried on" refusal; removing that
# refusal as well makes it exit 0, a WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/term-meta-oracle/cases"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$cases"/*.agda "$work"/
bad=0
for f in "$work"/*.agda; do
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  rm -rf "$work/_build"
  # Do NOT pass `-i .../lib/prim` to the reference binary.
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=10G \
    agda --ignore-interfaces --no-libraries -i "$work" "$f" >/dev/null 2>&1; a=$?
  systemd-run --user --scope --slice=ragda.slice -q -p MemoryMax=4G \
    "$ragda" --ignore-interfaces --no-write-interfaces --no-libraries \
    -i "$work" -i "$prim" "$f" >/dev/null 2>&1; r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  else verdict=OVER-REJECT; bad=1
  fi
  printf '%-28s want=%s agda=%s (%3d) ragda=%s (%3d)  %s\n' "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

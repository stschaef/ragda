#!/usr/bin/env bash
# Verdicts decided after the declarations: the import cone's option clashes
# (Interaction/Imports.hs checkOptionsCompatible), unsolved metas and
# constraints under --allow-unsolved-metas, and the post-pass audit.
# Acc* must exit 0 under both ragda and agda 2.9.0, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  A Rej row ragda rejects with 42 must name
# agda's first error tag, else WRONG-REASON.  Post* files are imports only.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/post-oracle/cases"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
KNOWN_OVER_REJECT=" "
cap() { systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax="$1" -- "${@:2}"; }
tag() { grep -m1 -oE 'error: \[[A-Za-z]+\]' | grep -oE '[A-Za-z]+\]' | tr -d ']'; }
bad=0
for f in "$cases"/Acc*.agda "$cases"/Rej*.agda; do
  [[ -e "$f" ]] || continue
  n="$(basename "$f" .agda)"
  case "$n" in Acc*) want=ok ;; *) want=no ;; esac
  ao=$(cd "$cases" && cap 10G timeout 120 agda --ignore-interfaces --no-default-libraries -i "$cases" "$f" 2>&1); a=$?
  ro=$(cd "$cases" && cap 4G timeout 120 "$ragda" --ignore-interfaces --no-write-interfaces -i "$cases" -i "$prim" "$f" 2>&1); r=$?
  av=$([ $a -eq 0 ] && echo ok || echo no)
  rv=$([ $r -eq 0 ] && echo ok || echo no)
  at=$(printf '%s' "$ao" | tag); rt=$(printf '%s' "$ro" | tag)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && known=1
  if [ "$av" != "$want" ]; then verdict=AGDA-MISMATCH; bad=1
  elif [ "$rv" = "$want" ] && [ $known -eq 1 ]; then verdict=KNOWN-NOW-PASSES; bad=1
  elif [ "$want" = no ] && [ "$rv" = no ] && [ $r -eq 42 ] && [ "$at" != "$rt" ]; then
    verdict="WRONG-REASON ($rt, agda $at)"; bad=1
  elif [ "$rv" = "$want" ]; then verdict=PASS
  elif [ "$want" = no ]; then verdict=WRONG-ACCEPT; bad=1
  elif [ $known -eq 1 ] && [ $r -eq 86 ]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; bad=1
  fi
  printf "%-36s want=%-2s agda=%-2s (%3s) ragda=%-2s (%3s)  %s\n" "$n" "$want" "$av" "$a" "$rv" "$r" "$verdict"
done
exit $bad

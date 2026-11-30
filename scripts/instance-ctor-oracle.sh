#!/usr/bin/env bash
# A record's `instance constructor` is an instance (Rules/Record.hs:280-287;
# InstanceArguments.hs candidate's Constructor arm and applyDroppingParameters).
# Agda.Builtin.Unit's `instance constructor tt` is what every `{{_ : ⊤}}`, and
# every `fromNat` literal whose Constraint is ⊤ (Cubical.Data.Nat.Literals), is
# solved by.  Must-fails: a constructor not declared `instance`
# (RejInstanceConNotDeclared is a WRONG-ACCEPT if every record constructor is
# registered), a visible field (upstream's visible-quantifier guard), and the
# parameters really dropped (RejInstanceConParamsWrongType).
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/instance-ctor-oracle/cases"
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

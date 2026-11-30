#!/usr/bin/env bash
# --guarded (Guarded Cubical / Clocked Type Theory): the option and its
# constructs, against agda 2.9.0.  Acc* must exit 0 under both, Rej* non-zero
# under both; AGDA-MISMATCH means agda disagrees with the row's own name.
# Lib*.agda are helper modules imported by rows, not rows.
#
# The flag alone is not a no-op upstream (`univSortEquals`, Conversion.hs:1997):
# RejUnivSortNotInverted is the file AccUnivSortInverted with --guarded added,
# and agda rejects it with an unsolved `univSort _ = Set₁`.
#
# Rows copied from ~/agda/test/{Fail,Succeed} keep their upstream name after
# the prefix (Issue5034-1 -> RejIssue50341).  The tick rows (TickJoin: a tick
# used twice; TickVariableAfter*: a variable bound after the tick) are the
# ways a missing checkLockedVars proves ⊥ in guarded type theory.
#
# KNOWN_OVER_REJECT: Acc rows that need a construct this build refuses (none
# at present; lock checking is agda_tc::lock).
# primLockUniv itself is ported (RejLockUnivIsSet is its must-fail row: a
# reduction to the wrong sort makes `primLockUniv ≡ Set` hold).  They must exit 86; any
# other non-zero exit is reported as an OVER-REJECT and fails the suite, and
# exit 0 is reported as KNOWN-NOW-PASSES so the list gets trimmed.
#
# Every run is capped and in ragda.slice (agda 10G, ragda 4G).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/guarded-oracle/cases"
agdarepo="${AGDA_REFERENCE_REPO:-$HOME/agda}"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
KNOWN_OVER_REJECT=" "

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$src"/*.agda "$work/"

cap() { timeout 600 systemd-run --user --scope -q --slice=ragda.slice -p CPUWeight=50 -p MemoryMax="$1" -- "${@:2}"; }

fail=0
for f in "$work"/Acc*.agda "$work"/Rej*.agda; do
  stem="$(basename "$f" .agda)"
  rm -rf "$work/_build"
  # No `-i $agdarepo/src/data/lib/prim` for `agda` (AmbiguousTopLevelModuleName
  # against its bundled copy); `ragda` does need it.
  cap 10G agda --ignore-interfaces --no-libraries -i "$work" "$f" >/dev/null 2>&1; ra=$?
  cap 4G "$ragda" --ignore-interfaces --no-write-interfaces \
    -i "$agdarepo/src/data/lib/prim" -i "$work" "$f" >"$work/.r.out" 2>&1; rr=$?
  case "$stem" in Acc*) want=ok ;; *) want=no ;; esac
  ok_a=$([[ $ra -eq 0 ]] && echo ok || echo no)
  ok_r=$([[ $rr -eq 0 ]] && echo ok || echo no)
  known=0; [[ "$KNOWN_OVER_REJECT" == *" $stem "* ]] && known=1
  if [[ "$ok_a" != "$want" ]]; then verdict=AGDA-MISMATCH; fail=1
  elif [[ "$ok_r" == "$want" && $known -eq 1 ]]; then verdict=KNOWN-NOW-PASSES; fail=1
  elif [[ "$ok_r" == "$want" ]]; then verdict=PASS
  elif [[ "$want" == no ]]; then verdict=WRONG-ACCEPT; fail=1
  elif [[ $known -eq 1 && $rr -eq 86 ]]; then verdict=KNOWN-OVER-REJECT
  else verdict=OVER-REJECT; fail=1
  fi
  printf '%-30s want=%-3s agda=%-3s(%3d) ragda=%-3s(%3d)  %s\n' \
    "$stem" "$want" "$ok_a" "$ra" "$ok_r" "$rr" "$verdict"
done
exit $fail

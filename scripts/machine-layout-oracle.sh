#!/usr/bin/env bash
# The reduction machine's data layout:
# equations closed by refl over the paths the layout work touched.  A wrong
# reduction is a wrong ACCEPT.
#
# * natural-number literals against constructor patterns, immediate and
#   big (>= 2^31, the non-immediate path), and a literal branch that fails
#   deeper before the constructor form's branch (`g`);
# * a stuck match keeps the constructors it split on (`k true x` is not
#   `k false x`): the original spine is saved lazily, at the first split;
# * catch-alls taken after several splices (splices in place once the
#   original is saved);
# * a function value applied again (an `Apply` frame, now off the frame);
# * a thunk shared through a record and projected.
#
# Each row is `MLCommon` plus one `t : <equation>; t = refl` (rows.txt).
# Acc* must exit 0 under agda 2.9.0 and ragda, Rej* non-zero under both;
# AGDA-MISMATCH is reported first.  Run it under ragda.slice.
#
# Must-fail (2026-11-27): `MatchState::orig` returning the current spine
# turns RejStuckKeepsCon into WRONG-ACCEPT; an immediate natural's
# predecessor taken as itself (`LitId(imm | k)` in `nat_con_split`) turns
# AccLitDeep, AccCatchall2 and AccShareProj into OVER-REJECT and
# RejCatchall2 and RejShareProj into WRONG-ACCEPT.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
dir="$here/machine-layout-oracle"
ragda="${RAGDA:-$root/target/release/ragda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
cp "$dir/cases/MLCommon.agda" "$work/"
bad=0
while IFS=$'\t' read -r n eq; do
  case "$n" in ''|'#'*) continue ;; Acc*) want=ok ;; Rej*) want=no ;; *) continue ;; esac
  printf 'module %s where\nopen import MLCommon\n\nt : %s\nt = refl\n' "$n" "$eq" > "$work/$n.agda"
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

#!/usr/bin/env bash
# -j1 / -jN verdict parity over ~/agda/test/{Fail,Succeed}.
#
#   scripts/par-corpus-parity.sh <label> [N]
#
# Each case is run as scripts/sweep-corpora.sh runs it, except that the
# interface flags are left out, so that `-jN` really chases (crate::chase
# hands its workers' results over through the interface cache, and runs
# sequentially under --ignore-interfaces / --no-write-interfaces): once with
# no -j and once with -jN (default 4), each against a fresh RAGDA_IFACE_DIR.
#
# Writes target/par/<label>.tsv: `exit-j1<TAB>exit-jN<TAB>same-iface-bytes<TAB>case`
# and prints every case whose exit codes differ (VERDICT-DIFF) first, then
# the counts.  Exit 0 iff no exit code differs.
#
# Interface bytes are compared too and counted, but not gated: an image
# written inside a cone run depends on what that run checked before it (see
# crate::chase's module documentation), which -jN, checking each module on
# its own, does not reproduce.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [N]}"
n="${2:-4}"
ragda="${RAGDA:-$here/target/release/ragda}"
agda="${AGDA_REFERENCE_REPO:-$HOME/agda}"
timeout_s="${TIMEOUT:-20}"
out="$here/target/par"
mkdir -p "$out"
if [[ "${PAR_INNER:-}" != 1 ]]; then
  PAR_INNER=1 RAGDA="$ragda" exec systemd-run --user --scope --slice=ragda.slice -q \
    --unit="par-corpus-$label-$$-$RANDOM" -p MemoryMax=8G -- "$here/scripts/par-corpus-parity.sh" "$label" "$n"
fi
work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT
case_flags() {
  [[ -f "$1.flags" ]] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}
tsv="$out/$label.tsv"
: > "$tsv"
for suite in Fail Succeed; do
  dir="$agda/test/$suite"
  for f in "$dir"/*.agda "$dir"/*.lagda "$dir"/*.lagda.*; do
    [[ -e "$f" ]] || continue
    b="${f##*/}"
    base=$(printf '%s' "$f" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//')
    libs=$([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries)
    ex=()
    for j in 1 "$n"; do
      rm -rf "$work/c$j"; mkdir -p "$work/c$j"
      jflag=(); [[ "$j" != 1 ]] && jflag=(-j"$j")
      ( cd "$agda" && RAGDA_IFACE_DIR="$work/c$j" timeout "$timeout_s" "$ragda" "${jflag[@]}" \
          -i "$agda/src/data/lib/prim" -i "$agda/test" -i "$dir" "$f" \
          $libs $(case_flags "$base") ) >/dev/null 2>&1
      ex+=("$?")
    done
    same=yes
    if ! diff -rq "$work/c1" "$work/c$n" >/dev/null 2>&1; then same=no; fi
    printf '%s\t%s\t%s\t%s/%s\n' "${ex[0]}" "${ex[1]}" "$same" "$suite" "$b" >> "$tsv"
  done
done
awk -F'\t' '$1 != $2 { print "VERDICT-DIFF " $4 ": -j1 " $1 ", -j'"$n"' " $2 }' "$tsv"
awk -F'\t' '{t++; if ($1 != $2) d++; if ($3 == "no") b++}
  END { printf "%d case(s); verdict diffs %d; interface byte diffs %d\n", t, d, b }' "$tsv"
! awk -F'\t' '$1 != $2 { exit 1 }' "$tsv" && exit 1
exit 0

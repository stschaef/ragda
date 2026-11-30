#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The info buffers of goal and top-level commands, checked against real
# `agda` 2.9.0, buffer by buffer.
#
#   scripts/info-buffer-oracle.sh [path-to-ragda]
#
# Each case is `X.agda` with an `X.in` transcript of `IOTCM` commands in
# `scripts/info-buffer-oracle/`.  Both binaries run the transcript under
# `--interaction`; every `*Current Goal*`, `*Module contents*` and `*Error*`
# buffer is extracted in order (absolute paths cut to the file name) and
# compared:
#
#   PASS      ragda prints exactly what agda prints;
#   REFUSED   ragda says "not implemented" (allowed: cannot say is never a
#             wrong answer);
#   MISMATCH  ragda prints something else.  This fails the suite.
#
# What the cases pin:
#
# * SimplTest: `simplify` (`Reduce.hs:1129-1196`) under `Cmd_goal_type
#   Simplified` -- a constructor match unfolds, an alias (`id`, a `Done` at
#   the root) is kept with its arguments simplified, a neutral match stays,
#   a constructor that falls to the catch-all counts, a copattern projection
#   unfolds, a lambda returned by a match is applied.
# * Contents: `moduleContents` (`BasicOps.hs:1422-1504`) -- getRecordContents
#   on a non-record (`ShouldBeRecordType` at the hole's range), a module whose
#   parameters the hole does not bind (`instantiateDef` applies nothing), the
#   current module from inside a parameterised section (`instantiateDef`
#   applies `B b`: `test2 : B`), a record whose parameters are instantiated
#   (`fst : B`), and the top-level command: modules, a nested module,
#   `ShouldBeRecordType` with no range, `NotInScope` at a bare interval.
#
# Must-fail (run when this was written): `simplify` reporting
# YesSimplification for every Done turns SimplTest's `P (id (suc n))` into
# `P (suc n)`; dropping instantiateDef's arguments turns `test2 : B` into
# `test2 : (B : Set) (b : B) → B`.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/info-buffer-oracle"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
case "$ragda" in /*) ;; *) ragda="$root/$ragda" ;; esac
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

# The buffers, one per line, paths cut to the file name.
buffers() {
  grep -oE '"\*(Current Goal|Module contents|Constraints|Error)\*" "([^"\\]|\\.)*"' "$1" \
    | sed -E 's|/[^ "]*/([^/ "]+\.agda)|\1|g'
}

for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  cp "$f" "$cases/$n.in" "$tmp/"
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G \
    agda --interaction --ignore-interfaces --no-default-libraries < "$n.in" > "$n.agda.out" 2>&1)
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G \
    "$ragda" --interaction --ignore-interfaces --no-write-interfaces -i "$prim" < "$n.in" > "$n.ragda.out" 2>&1)
  buffers "$tmp/$n.agda.out" > "$tmp/$n.a"
  buffers "$tmp/$n.ragda.out" > "$tmp/$n.r"
  i=0
  while IFS= read -r a; do
    i=$((i + 1))
    r="$(sed -n "${i}p" "$tmp/$n.r")"
    if [ "$a" = "$r" ]; then v=PASS
    elif printf '%s' "$r" | grep -q "not implemented in this port"; then v=REFUSED
    else v=MISMATCH; bad=1
    fi
    printf "%-12s %2d  %s\n" "$n" "$i" "$v"
    if [ "$v" = MISMATCH ]; then
      printf "    agda : %s\n    ragda: %s\n" "$a" "$r"
    fi
  done < "$tmp/$n.a"
  if [ "$(wc -l < "$tmp/$n.a")" -ne "$(wc -l < "$tmp/$n.r")" ]; then
    printf "%-12s     buffer count differs: agda %s, ragda %s  MISMATCH\n" "$n" \
      "$(wc -l < "$tmp/$n.a")" "$(wc -l < "$tmp/$n.r")"
    bad=1
  fi
done
exit $bad

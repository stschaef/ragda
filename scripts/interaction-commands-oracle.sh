#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# What the interactive *commands* (give, refine, intro, make_case, the
# top-level infer/compute, ...) answer, checked against real `agda` 2.9.0.
#
#   scripts/interaction-commands-oracle.sh [path-to-ragda]
#
# Each case is a file `<Name>.agda` with a script `<Name>.in` of IOTCM
# commands (relative file names).  Both are run in interaction mode; the
# transcripts are cut at the `Agda2>` prompts into one block per command,
# highlighting responses and the text properties agda attaches to an info
# buffer are dropped, whitespace (and the escaped line breaks of agda's
# layout) is normalised as the scorecard's word comparison does, and every
# block is compared:
#
#   PASS      every block is agda's, word for word.
#   KNOWN-OVER-REJECT
#             a case in KNOWN_OVER_REJECT where ragda refuses (an exit-86
#             refusal, "is not implemented in this port") at some command
#             and agrees with agda on every block before it.  Refusing is
#             never a wrong answer; the blocks after it are not compared.
#   OVER-REJECT  the same for a case not in the list.  Fails.
#   MISMATCH  ragda answered, and differently.  Fails: this is the
#             interaction face of a wrong answer.
#
# Must-fail (see the commit that added each row): a cheap wrong version of
# the command turns a PASS row into MISMATCH.
set -uo pipefail
# Cases where ragda is expected to refuse (each with its reason in the case
# file's header comment).
KNOWN_OVER_REJECT=" IntroCubicalCompatible GiveIrrelevantRej PostponedGiveRej MakeCaseParamRigid LoopBesideTypeHole "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/interaction-commands-oracle"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
case "$ragda" in /*) ;; *) ragda="$root/$ragda" ;; esac
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

# One block per command: the text between two prompts, highlighting and
# agda's info-buffer text properties dropped, paths reduced to file names.
blocks() {
  sed -e 's/Agda2> /\nAgda2>\n/g' "$1" \
    | grep -v 'highlight' \
    | grep -v '"\*Type-checking\*" "Checking ' \
    | sed -E -e 's|/[^ "]*/([^/ "]+\.agda)|\1|g' \
             -e "s/ nil '\(.*\)\)\$/ nil)/" \
             -e 's/\\n/ /g' -e 's/  */ /g' \
    | awk 'BEGIN{n=0} /^Agda2>$/ {n++; next} NF {print n "\t" $0}'
}

for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  cp "$f" "$cases/$n.in" "$tmp/"
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- \
    timeout 120 agda --interaction --ignore-interfaces --no-default-libraries < "$n.in" > "$n.agda.out" 2>&1)
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G -- \
    timeout 60 "$ragda" --interaction --ignore-interfaces --no-write-interfaces -i "$prim" < "$n.in" > "$n.ragda.out" 2>&1)
  blocks "$tmp/$n.agda.out" > "$tmp/$n.a"
  blocks "$tmp/$n.ragda.out" > "$tmp/$n.r"
  ncmd=$(grep -c . "$cases/$n.in")
  row="PASS"; detail=""
  for i in $(seq 1 "$ncmd"); do
    a="$(awk -F'\t' -v i="$i" '$1==i {print $2}' "$tmp/$n.a")"
    r="$(awk -F'\t' -v i="$i" '$1==i {print $2}' "$tmp/$n.r")"
    if [ "$a" = "$r" ]; then continue; fi
    if printf '%s' "$r" | grep -q "not implemented in this port"; then
      row="REFUSED@$i"
      break
    fi
    row="MISMATCH@$i"; bad=1
    detail="$(printf '    agda : %s\n    ragda: %s' "$(printf '%s' "$a" | head -c 600)" "$(printf '%s' "$r" | head -c 600)")"
    break
  done
  case "$row" in
    REFUSED@*)
      if [[ "$KNOWN_OVER_REJECT" == *" $n "* ]]; then row="KNOWN-OVER-REJECT"
      else row="OVER-REJECT (${row#REFUSED})"; bad=1
      fi ;;
    PASS) [[ "$KNOWN_OVER_REJECT" == *" $n "* ]] && { row="KNOWN-NOW-PASSES"; bad=1; } ;;
  esac
  printf "%-28s %s\n" "$n" "$row"
  [ -n "$detail" ] && printf '%s\n' "$detail"
done
exit $bad

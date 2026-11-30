#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# What a give, refine or intro prints at a highlighting level, and what the
# info buffers carry, checked against real `agda` 2.9.0, highlighting and
# text properties included.
#
#   scripts/give-highlighting-oracle.sh [path-to-ragda]
#
# `give_gen` (`InteractionTop.hs:1069`) prints, for a *literal* give at a
# level other than `None`, the given string's token highlighting and
# `highlightExpr` of the abstract expression before `Resp_GiveAction`.  And
# unless `--color=never` (the corpus's setting), every `agda2-info-action`
# is followed by the text properties of its annotated document
# (`EmacsCommand.displayInfo`'s `processAnnotations`).
# `scripts/interaction-commands-oracle.sh` drops every highlighting response
# and the text properties, and the scorecard runs `--color=never`, so
# neither can see these; this suite keeps them.  Both sides run with the
# default `--color=auto`.
#
# Each case is `<Name>.agda` with a script `<Name>.in` (`@DIR@` stands for
# the directory the case runs in, for the absolute ranges agda2-mode sends).
# Both transcripts are cut at the prompts into one block per command; an
# `Indirect` response is replaced by the contents of the file it names;
# paths are reduced to file names; the `Checking` running-info lines are
# dropped.  Rows:
#
#   PASS       every block is agda's, word for word.
#   REFUSED@i  ragda refuses command i and agrees on every block before it.
#              Fails unless the case is in KNOWN_REFUSED.
#   MISMATCH@i ragda answered command i differently.  Fails.
#
# The cases use no library, so the definition sites they print are the
# same files for both, except the primitive library's (agda's own copy
# differs from the one ragda is given): there only the file is compared,
# not the position.
#
# Must-fail: dropping `highlightExpr`'s response (or printing it with the
# command's method rather than `Direct`) turns every PASS row into a
# MISMATCH; see the commit that added this suite.
set -uo pipefail
KNOWN_REFUSED=" "
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
root="$(cd "$here/.." && pwd)"
cases="$here/give-highlighting-oracle"
ragda="${1:-${RAGDA:-$root/target/release/ragda}}"
case "$ragda" in /*) ;; *) ragda="$root/$ragda" ;; esac
agda="${AGDA_REF:-${RAGDA_WORK:-$HOME/ragda-work}/agda-src/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Agda-2.9.0/x/agda/build/agda/agda}"
prim="${AGDA_PRIM:-${AGDA_REFERENCE_REPO:-$HOME/agda}/src/data/lib/prim}"
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
bad=0

# Inline every `agda2-highlight-load-and-delete-action` file, then delete it.
inline() {
  local line f
  while IFS= read -r line; do
    if [[ "$line" =~ \(agda2-highlight-load-and-delete-action\ \"([^\"]*)\"\) ]]; then
      f="${BASH_REMATCH[1]}"
      printf '%s\n' "${line/"(agda2-highlight-load-and-delete-action \"$f\")"/(INDIRECT $(tr '\n' ' ' < "$f" 2>/dev/null))}"
      rm -f "$f"
    else
      printf '%s\n' "$line"
    fi
  done
}

blocks() {
  sed -e 's/Agda2> /\nAgda2>\n/g' "$1" \
    | inline \
    | grep -v '"\*Type-checking\*" "Checking ' \
    | sed -E -e 's|"/[^ "]*/lib/prim/([^ "]+\.agda)" \. [0-9]+\)|"PRIM/\1" . N)|g' \
             -e 's|/[^ "]*/([^/ "]+\.agda)|\1|g' \
             -e 's/\\n/ /g' -e 's/  */ /g' \
    | awk 'BEGIN{n=0} /^Agda2>$/ {n++; next} NF {print n "\t" $0}'
}

for f in "$cases"/*.agda; do
  n="$(basename "$f" .agda)"
  cp "$f" "$tmp/"
  sed "s|@DIR@|$tmp|g" "$cases/$n.in" > "$tmp/$n.in"
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=10G -- \
    timeout 120 "$agda" --interaction --ignore-interfaces --no-default-libraries +RTS -A256M -RTS \
    < "$n.in" > "$n.agda.out" 2>&1)
  blocks "$tmp/$n.agda.out" > "$tmp/$n.a"
  rm -rf "$tmp/_build" "$tmp"/*.agdai
  (cd "$tmp" && systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=4G -- \
    timeout 60 "$ragda" --interaction --ignore-interfaces --no-write-interfaces -i "$prim" \
    < "$n.in" > "$n.ragda.out" 2>&1)
  blocks "$tmp/$n.ragda.out" > "$tmp/$n.r"
  ncmd=$(grep -c . "$tmp/$n.in")
  row="PASS"; detail=""
  for i in $(seq 1 "$ncmd"); do
    a="$(awk -F'\t' -v i="$i" '$1==i {print $2}' "$tmp/$n.a")"
    r="$(awk -F'\t' -v i="$i" '$1==i {print $2}' "$tmp/$n.r")"
    [ "$a" = "$r" ] && continue
    if printf '%s' "$r" | grep -q "not implemented in this port"; then
      row="REFUSED@$i"
    else
      row="MISMATCH@$i"
    fi
    detail="$(printf '    agda : %s\n    ragda: %s' "$(printf '%s' "$a" | head -c 1500)" "$(printf '%s' "$r" | head -c 1500)")"
    break
  done
  case "$row" in
    PASS) ;;
    REFUSED@*) [[ "$KNOWN_REFUSED" == *" $n "* ]] || bad=1 ;;
    *) bad=1 ;;
  esac
  printf "%-20s %s\n" "$n" "$row"
  [ -n "$detail" ] && printf '%s\n' "$detail"
done
exit $bad

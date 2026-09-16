#!/usr/bin/env bash
# What the 160 `Succeed` cases with a `.warn` golden are actually blocked on.
#
#   scripts/warn-pool-census.sh <label> [path-to-ragda]
#
# `scripts/score.sh` reports the pool as one number -- "160 of them have a
# `.warn` golden; N matched it" -- and that number cannot tell a warning
# renderer whether it is worth 9 cases or 150.  The two populations underneath
# it are completely different work:
#
#   RENDERER   the file already checks (exit 0) and this build already raises
#              a named warning for it; nothing is missing but the printing.
#              These are the cases a renderer moves.
#   NAME-GAP   the file already checks and this build raises *no* warning, or
#              raises one under a different name.  A renderer prints nothing
#              (or the wrong thing) for these: they need the *pass* that
#              detects the condition, not the printer.
#   BLOCKED    the file does not even reach exit 0.  A renderer is worth zero
#              here until the first blocker lifts, and the blocker is named.
#   PASS       already matching.
#
# The names this build raises are read out of `--dump-ast`'s own note
# ("note: N scope warning(s): A B C"), not inferred from the source: that note
# is produced by `crate::warnings::named`, the same function a renderer would
# call, so agreement here is agreement there.  Warnings raised during *type*
# checking are invisible to it -- `TCState::warnings` is `TCWarning { range,
# message }` with **no name field at all**, so no renderer can print
# `-W[no]Name` from that channel however it is wired.  That is reported
# separately, because it is a data-model gap and not a plumbing one.
#
# Columns of `target/census/<label>.warnpool.tsv`:
#   1 class    RENDERER | NAME-GAP | BLOCKED | PASS
#   2 base     case basename
#   3 want     the warning names the `.warn` golden asks for, comma separated
#   4 have     the warning names `--dump-ast` says this build raised
#   5 rc       exit code of the ordinary (scored) run
#   6 detail   first blocker when BLOCKED, else `-`
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [ragda]}"
B="${2:-${RAGDA:-$here/target/release/ragda}}"
ABS_B=$(cd "$(dirname "$B")" && pwd)/$(basename "$B")
AGDA="${AGDA_REFERENCE_REPO:-$HOME/agda}"
INC="-i $AGDA/src/data/lib/prim -i $AGDA/test"
out="$here/target/census"; mkdir -p "$out"
tsv="$out/$label.warnpool.tsv"

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }
words() { tr -s '[:space:]' '\n' | grep -v '^$'; }
case_flags() {
  [ -f "$1.flags" ] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next } $0 == "-RTS" { rts = 0; next }
    rts == 1 { next } NF { print }' | tr '\n' ' '
}

# Every `-W[no]Name` and `error: [Name]` the golden asks for, deduplicated in
# first-seen order.  A `.warn` golden is the *whole* expected stdout, so both
# headers can occur in one file.
wanted() {
  grep -oE 'warning: -W\[no\][A-Za-z]+|error: \[[^]]+\]' "$1" \
    | sed -E 's/^warning: -W\[no\]//; s/^error: \[//; s/\]$//' \
    | awk '!seen[$0]++' | paste -sd, -
}

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
: > "$tsv"
cd "$AGDA" || exit 1

for f in "$AGDA"/test/Succeed/*.agda "$AGDA"/test/Succeed/*.lagda*; do
  [ -f "$f" ] || continue
  base=$(agda_base "$f"); b=$(basename "$base")
  [ -f "$base.warn" ] || continue
  flags=$(case_flags "$base")

  timeout 20 "$ABS_B" $INC -i "$AGDA/test/Succeed" \
      --ignore-interfaces --no-write-interfaces "$f" $flags >"$T/out" 2>"$T/err"
  rc=$?

  want=$(wanted "$base.warn"); [ -n "$want" ] || want=-

  # What this build raised, from `--dump-ast`'s own note.
  timeout 20 "$ABS_B" $INC -i "$AGDA/test/Succeed" \
      --ignore-interfaces --no-write-interfaces --dump-ast "$f" $flags \
      >"$T/dump" 2>"$T/dumperr"
  have=$(grep -m1 -oE '^# note: [0-9]+ scope warning\(s\): .*' "$T/dump" 2>/dev/null \
           | sed -E 's/^# note: [0-9]+ scope warning\(s\): //' | tr ' ' ',')
  [ -n "$have" ] || have=-

  detail=-
  if [ "$rc" -eq 0 ]; then
    # `score.sh`'s own comparison.
    sed -E -e "s#$(basename "$ABS_B")#agda#g" \
           -e 's#[^ (]*test.Succeed.##g' -e 's#[^ (]*test.Common.##g' \
           -e "s#$AGDA.test#..#g" -e 's#[^ (]*lib.prim#agda-default-include-path#g' \
           -e "s#(\`|‛|’|‘)#'#g" < "$T/out" | words > "$T/act"
    words < "$base.warn" > "$T/exp"
    if cmp -s "$T/act" "$T/exp"; then class=PASS
    else
      # Does every name the golden wants appear among the ones we raised?
      miss=""
      IFS=, read -ra ws <<< "$want"
      for w in "${ws[@]}"; do
        [ "$w" = - ] && continue
        printf '%s\n' "$have" | tr ',' '\n' | grep -qxF "$w" || miss="$miss $w"
      done
      if [ -z "$miss" ] && [ "$have" != - ]; then class=RENDERER
      else class=NAME-GAP; detail="missing:${miss# }"; fi
    fi
  else
    class=BLOCKED
    detail=$(cat "$T/out" "$T/err" | grep -m1 -oE 'unimplemented: .*|error: \[[^]]+\].*' \
               | sed -E -e 's/ \(agda_[a-z_]+(::[a-z_0-9]+)*\)//g' \
                        -e 's/;? ?[0-9]+ metavariable\(s\) still open//g' \
                        -e 's/;? ?the [0-9]+ imported module\(s\) contributed .*$//' \
                        -e 's/[0-9]+/N/g' || echo "exit $rc")
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$class" "$b" "$want" "$have" "$rc" "$detail" >> "$tsv"
done

echo "--- .warn pool: $(wc -l < "$tsv") cases with a .warn golden"
cut -f1 "$tsv" | sort | uniq -c | sort -rn | sed 's/^/  /'
echo
echo "--- RENDERER: exit 0 and every wanted name already raised (a renderer moves these)"
awk -F'\t' '$1=="RENDERER"{printf "  %-34s want=%s\n", $2, $3}' "$tsv"
echo
echo "--- NAME-GAP: exit 0 but a wanted name this build never raises (needs the pass, not the printer)"
awk -F'\t' '$1=="NAME-GAP"{print $3}' "$tsv" | tr ',' '\n' | sort | uniq -c | sort -rn | head -30
echo
echo "--- BLOCKED: does not reach exit 0; the renderer is worth zero until these lift"
awk -F'\t' '$1=="BLOCKED"{print $6}' "$tsv" | sort | uniq -c | sort -rn | head -25

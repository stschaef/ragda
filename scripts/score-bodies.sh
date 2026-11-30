#!/usr/bin/env bash
# `scripts/score.sh`'s `Fail` row, scored on the **body** instead of the name.
#
#   scripts/score-bodies.sh [path-to-ragda]     (default: target/release/ragda)
#   BLAST_OUT=DIR scripts/score-bodies.sh ...   (keep the per-class lists)
#   ONLY_ERROR='UnequalTypes|UnequalTerms' scripts/score-bodies.sh ...
#                     (score only goldens whose error name matches the ERE)
#
# `score.sh` scores `Fail` by the bracketed error *name*, which is a deliberate
# proxy: our prose is not Agda's prose yet.  This script answers the question
# that proxy hides — *how far off is the prose* — by comparing the whole
# cleaned transcript word for word, the way upstream does, and bucketing the
# difference.  It reuses `score.sh`'s own `clean_output`, `golden_key`,
# `agda_base` and `case_flags` verbatim so the two agree on what a case is.
#
# Classification, per Fail case that has a `.err` golden scored by error name:
#
#   exact       our cleaned output == the golden, word for word.  This is the
#               only bucket upstream would call a pass.
#   trail-only  our words are a strict PREFIX of the golden's, and the first
#               golden word we are missing is `when`: we said everything the
#               golden says and stopped before its `when …` call trail.
#   name-only   the name matches and the body differs by more than that.  Two
#               sub-counts are printed, because they want different work:
#                 * `body agrees once the trail is removed from BOTH` — we
#                   printed a trail and it is the **wrong** one.  This number
#                   should be zero; a non-zero one is a regression, not
#                   progress.
#                 * `we printed only the error header, no body` — the error's
#                   `Pretty` instance is not ported (`agda-cli`'s
#                   `type_error_message` returns the empty string for every
#                   `TypeError`), so there is nothing to compare yet.
#   wrong-name  the name does not match, or the case was not rejected at all.
#
# Measured 2026-09-16 on `port/parser-reconciliation` + the scope-check trail:
# of 1835 name-scored goldens, 125 exact, 9 trail-only, 583 name-only (323 of
# them header-only), 1118 wrong-name.  Before the trail landed: 108 exact and
# 26 trail-only, and all 26 wanted `when scope checking …` — not one wanted the
# `agda_tc` `Call` stack.
set -u
B=${1:-target/release/ragda}
AGDA=${AGDA_REFERENCE_REPO:-$HOME/agda}
INC="-i $AGDA/src/data/lib/prim -i $AGDA/test"
ABS_B=$(cd "$(dirname "$B")" >/dev/null 2>&1 && pwd)/$(basename "$B")
BN=$(basename "$B")
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
OUTDIR=${BLAST_OUT:-$T/report}
mkdir -p "$OUTDIR"

agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }
case_flags() {
  [ -f "$1.flags" ] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}
run_case() {
  local f=$1 dir=$2; shift 2
  ( cd "$AGDA" && timeout 20 "$ABS_B" $INC -i "$dir" \
        --ignore-interfaces --no-write-interfaces "$f" "$@" ) \
      >"$T/out" 2>"$T/err"
}
clean_output() {
  local rename=()
  [ "$BN" != agda ] && rename=(-e "s#$BN#agda#g")
  sed -E "${rename[@]}" \
      -e 's#[^ (]*test.Fail.##g' \
      -e 's#[^ (]*test.Succeed.##g' \
      -e 's#[^ (]*test.Common.##g' \
      -e 's#[^ (]*test.Bugs.##g' \
      -e 's#[^ (]*test.LibSucceed.##g' \
      -e "s#$AGDA.test#..#g" \
      -e 's#/[^ ]*/MAlonzo/Code/#«path»/MAlonzo/Code/#g' \
      -e 's#\.hs(:[0-9]+){2}#.hs:«line»:«col»#g' \
      -e 's#Agda?-[.0-9]+(-[[:alnum:]]+)?#«Agda-package»#g' \
      -e 's#[^ (]*lib.prim#agda-default-include-path#g' \
      -e "s#(\`|‛|’|‘)#'#g"
}
words() { tr -s '[:space:]' '\n' | grep -v '^$'; }
golden_key() {
  awk '
    e == "" && match($0, /error: \[[^]]+\]/) { e = substr($0, RSTART + 8, RLENGTH - 9) }
    w == "" && match($0, /warning: -W\[no\][A-Za-z]+/) { w = substr($0, RSTART + 15, RLENGTH - 15) }
    END { if (e != "") print "error:" e; else if (w != "") print "warning:" w }' "$@"
}
golden_ret() {
  sed -n -E -e 's/^ret > ExitFailure ([0-9]+).*/\1/p' -e 's/^ret > ExitSuccess.*/0/p' "$1" | head -1
}

exact=0; trail=0; nameonly=0; wrongname=0; transcript=0; unscore=0; total=0
bodyless=0; bodymatch=0
: > "$OUTDIR/exact.txt"; : > "$OUTDIR/trail-only.txt"
: > "$OUTDIR/name-only.txt"; : > "$OUTDIR/wrong-name.txt"
: > "$OUTDIR/bodyless.txt"; : > "$OUTDIR/body-matches-modulo-trail.txt"

# Everything from the first top-level `when ` line to the end of the block,
# dropped.  Word-level: cut at the first word "when" that starts a line in the
# original text.  We work on the word stream and cut at the last run beginning
# with the token "when", which is how upstream lays the trail out (sayWhen
# appends exactly one Call, always last).
strip_trail() {  # reads word-per-line on stdin
  awk 'BEGIN{n=0} {w[++n]=$0} END{
    cut=0
    for (i=n; i>=1; i--) if (w[i]=="when") { cut=i; break }
    if (cut==0) cut=n+1
    for (i=1;i<cut;i++) print w[i]
  }'
}

for f in "$AGDA"/test/Fail/*.agda "$AGDA"/test/Fail/*.lagda*; do
  [ -f "$f" ] || continue
  base=$(agda_base "$f"); err="$base.err"; nm=$(basename "$base")
  [ -f "$err" ] || { unscore=$((unscore+1)); continue; }
  if [ -n "$(golden_ret "$err")" ]; then transcript=$((transcript+1)); continue; fi
  g=$(golden_key "$err"); [ -n "$g" ] || { unscore=$((unscore+1)); continue; }
  if [ -n "${ONLY_ERROR:-}" ] && ! printf '%s' "$g" | grep -qE "^error:(${ONLY_ERROR})\$"; then
    continue
  fi
  total=$((total+1))
  run_case "$f" "$AGDA/test/Fail" $(case_flags "$base"); rc=$?
  cat "$T/out" "$T/err" > "$T/both"
  o=$(golden_key "$T/both")
  if [ $rc -ne 42 ] || [ "$g" != "$o" ]; then
    wrongname=$((wrongname+1)); printf '%s\t%s\t%s\trc=%s\n' "$nm" "$g" "${o:-<none>}" "$rc" >> "$OUTDIR/wrong-name.txt"; continue
  fi
  clean_output < "$T/both" | words > "$T/act"
  words < "$err" > "$T/exp"
  if cmp -s "$T/act" "$T/exp"; then
    exact=$((exact+1)); echo "$nm" >> "$OUTDIR/exact.txt"; continue
  fi
  na=$(wc -l < "$T/act"); ne=$(wc -l < "$T/exp")
  if [ "$na" -lt "$ne" ] && head -n "$na" "$T/exp" | cmp -s - "$T/act" \
     && [ "$(sed -n "$((na+1))p" "$T/exp")" = "when" ]; then
    trail=$((trail+1))
    printf '%s\t%s\n' "$nm" "$(sed -n "$((na+1)),\$p" "$T/exp" | tr '\n' ' ')" >> "$OUTDIR/trail-only.txt"
    continue
  fi
  nameonly=$((nameonly+1)); echo "$nm" >> "$OUTDIR/name-only.txt"
  # Does the body proper (trail removed from both sides) already agree?
  strip_trail < "$T/exp" > "$T/expb"; strip_trail < "$T/act" > "$T/actb"
  if cmp -s "$T/actb" "$T/expb"; then
    bodymatch=$((bodymatch+1)); echo "$nm" >> "$OUTDIR/body-matches-modulo-trail.txt"
  fi
  # Did we print a header and nothing else?  (`type_error_message` is empty.)
  hdr=$(grep -n '^\]$\|\]$' "$T/act" | head -1 | cut -d: -f1)
  if [ -n "$hdr" ] && [ "$na" -eq "$hdr" ]; then
    bodyless=$((bodyless+1)); echo "$nm" >> "$OUTDIR/bodyless.txt"
  fi
done

printf 'Fail goldens scored by name/warning : %d\n' "$total"
printf '  body matches byte-for-byte        : %d\n' "$exact"
printf '  differs ONLY by a missing when    : %d\n' "$trail"
printf '  name matches, body differs else   : %d\n' "$nameonly"
printf '    ...of which body agrees once the trail is removed from BOTH: %d\n' "$bodymatch"
printf '    ...of which we printed only the error header, no body      : %d\n' "$bodyless"
printf '  name mismatch / not rejected      : %d\n' "$wrongname"
printf 'transcript-scored goldens (skipped) : %d\n' "$transcript"
printf 'unscoreable                         : %d\n' "$unscore"
printf 'lists in %s\n' "$OUTDIR"

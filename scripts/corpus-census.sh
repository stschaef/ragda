#!/usr/bin/env bash
# Full-transcript first-blocker census over `Succeed` and `Fail`.
#
#   scripts/corpus-census.sh <label> [Succeed|Fail] [path-to-ragda]
#
# # Why this exists next to `scripts/census.sh`
#
# `census.sh` runs each case as
#
#     ragda -i prim -i test -i <suite> <file>
#
# from the *repository* directory, with **no `--ignore-interfaces`, no
# `--no-write-interfaces` and no `.flags`**.  `scripts/score.sh` -- the only
# metric that counts -- runs it as
#
#     cd $AGDA && ragda -i prim -i test -i <suite> \
#                       --ignore-interfaces --no-write-interfaces <file> $(flags)
#
# Those are not the same program.  A census taken under the first set of
# options cannot be used to predict the second's score, which is what every
# census is actually used for.  This script runs `score.sh`'s command line,
# verbatim, so that a bucket here is a bucket there.
#
# It also keeps the **whole transcript** of every case under
# `target/census/<label>.<suite>.out/`, because the two numbers a plan needs
# are not both derivable from a histogram:
#
#   first-fire  how many cases this refusal stopped *first*  -- the ceiling on
#               what fixing it can move now;
#   cone        how many cases mention the feature anywhere  -- what it could
#               eventually be worth.
#
# Those have differed by 10x (one flag: 208 cone, 2 first-fire).  Bucketing a
# histogram by message *prefix* also silently splits a bucket whenever the
# message carries a variable tail ("... ; 3 metavariable(s) still open"),
# which hid 8 of 43 cases in one bucket and 36 of 41 in another.  Keeping the
# transcripts means the cone is a `grep` over files, not a re-run.
#
# Columns of `target/census/<label>.<suite>.tsv`:
#
#   1 rc        exit code
#   2 base      case basename
#   3 bucket    the refusal with its variable tail normalised away (see
#               `bucket_of`); the stable key to group by
#   4 golden    `golden_key` of the golden beside the case, or `-`
#   5 ours      `golden_key` of our own output, or `-`
#   6 verdict   PASS / FAIL-<why>, computed by `score.sh`'s own rules
#   7 raw       the refusal line, verbatim and unnormalised
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> [suite] [ragda]}"
suite="${2:-Succeed}"
B="${3:-${RAGDA:-$here/target/release/ragda}}"
ABS_B=$(cd "$(dirname "$B")" && pwd)/$(basename "$B")
BN=$(basename "$B")
AGDA="${AGDA_REFERENCE_REPO:-$HOME/agda}"
INC="-i $AGDA/src/data/lib/prim -i $AGDA/test"
TMO="${TIMEOUT:-20}"

out="$here/target/census"; mkdir -p "$out"
tsv="$out/$label.$suite.tsv"
odir="$out/$label.$suite.out"; rm -rf "$odir"; mkdir -p "$odir"

# --- transcribed from scripts/score.sh, unchanged -------------------------
agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }
words() { tr -s '[:space:]' '\n' | grep -v '^$'; }
case_flags() {
  [ -f "$1.flags" ] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next } $0 == "-RTS" { rts = 0; next }
    rts == 1 { next } NF { print }' | tr '\n' ' '
}
clean_output() {
  local rename=(); [ "$BN" != agda ] && rename=(-e "s#$BN#agda#g")
  sed -E "${rename[@]}" \
      -e 's#[^ (]*test.Fail.##g' -e 's#[^ (]*test.Succeed.##g' \
      -e 's#[^ (]*test.Common.##g' -e 's#[^ (]*test.Bugs.##g' \
      -e 's#[^ (]*test.LibSucceed.##g' -e "s#$AGDA.test#..#g" \
      -e 's#/[^ ]*/MAlonzo/Code/#«path»/MAlonzo/Code/#g' \
      -e 's#\.hs(:[0-9]+){2}#.hs:«line»:«col»#g' \
      -e 's#Agda?-[.0-9]+(-[[:alnum:]]+)?#«Agda-package»#g' \
      -e 's#[^ (]*lib.prim#agda-default-include-path#g' \
      -e "s#(\`|‛|’|‘)#'#g"
}
golden_key() {
  awk '
    e == "" && match($0, /error: \[[^]]+\]/)          { e = substr($0, RSTART+8,  RLENGTH-9) }
    w == "" && match($0, /warning: -W\[no\][A-Za-z]+/) { w = substr($0, RSTART+15, RLENGTH-15) }
    END { if (e != "") print "error:" e; else if (w != "") print "warning:" w }' "$@"
}
golden_ret() {
  sed -n -E -e 's/^ret > ExitFailure ([0-9]+).*/\1/p' -e 's/^ret > ExitSuccess.*/0/p' "$1" | head -1
}
prefix_block() {
  [ -s "$2" ] || return 0
  sed "s/^/$1 > /" "$2"; [ -n "$(tail -c1 "$2")" ] || printf '%s >\n' "$1"
}
# --------------------------------------------------------------------------

# The stable key of a refusal.  Every clause removed here is a *counter* the
# message appends, not a distinct reason:
#
#   (agda_tc::rules::decl)                      the Rust module that refused
#   ; N metavariable(s) still open              a count of the state, not a cause
#   ; the N imported module(s) contributed ...  an import-cone summary appended
#                                               to every typecheck refusal
#
# Leaving any of them in splits one reason across dozens of buckets -- which
# is exactly how a 41-case bucket was once reported as 5.
bucket_of() {
  sed -E -e 's/ \(agda_[a-z_]+(::[a-z_0-9]+)*\)//g' \
         -e 's/;? ?[0-9]+ metavariable\(s\) still open//g' \
         -e 's/;? ?the [0-9]+ imported module\(s\) contributed .*$//' \
         -e 's/[0-9]+/N/g' \
         -e 's/ +/ /g' -e 's/[;,] *$//' -e 's/^ +//; s/ +$//'
}

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
: > "$tsv"
cd "$AGDA" || exit 1

for f in "$AGDA"/test/$suite/*.agda "$AGDA"/test/$suite/*.lagda*; do
  [ -f "$f" ] || continue
  base=$(agda_base "$f"); b=$(basename "$base")
  timeout "$TMO" "$ABS_B" $INC -i "$AGDA/test/$suite" \
      --ignore-interfaces --no-write-interfaces "$f" $(case_flags "$base") \
      >"$T/out" 2>"$T/err"
  rc=$?
  cat "$T/out" > "$odir/$b.out"; cat "$T/err" > "$odir/$b.err"

  # The refusal line, verbatim.
  case $rc in
    0)   raw=ok ;;
    86)  raw=$(cat "$T/out" "$T/err" | grep -m1 -oE 'unimplemented: .*' || echo 'unimplemented: <no message>') ;;
    124) raw=timeout ;;
    *)   raw=$(cat "$T/out" "$T/err" | grep -m1 -oE 'error: \[[^]]+\].*' \
                 || cat "$T/out" "$T/err" | grep -m1 -v '^$' || echo "exit $rc") ;;
  esac
  bucket=$(printf '%s' "$raw" | bucket_of)

  cat "$T/out" "$T/err" > "$T/both"
  ours=$(golden_key "$T/both"); [ -n "$ours" ] || ours=-

  golden=-; verdict=UNKNOWN
  if [ "$suite" = Fail ]; then
    err="$base.err"
    if [ ! -f "$err" ]; then verdict=FAIL-no-golden
    else
      gret=$(golden_ret "$err")
      if [ -n "$gret" ]; then
        golden="transcript:ret$gret"
        if [ "$rc" -eq 0 ]; then printf 'AGDA_UNEXPECTED_SUCCESS\n\n'; printf 'ret > ExitSuccess\n'
        else printf 'ret > ExitFailure %d\n' "$rc"; fi > "$T/tr"
        prefix_block out "$T/out" >> "$T/tr"; prefix_block err "$T/err" >> "$T/tr"
        clean_output < "$T/tr" | words > "$T/act"; words < "$err" > "$T/exp"
        if cmp -s "$T/act" "$T/exp"; then verdict=PASS; else verdict=FAIL-transcript; fi
      else
        golden=$(golden_key "$err"); [ -n "$golden" ] || golden=-
        if [ "$golden" = - ]; then verdict=FAIL-unscoreable
        elif [ "$rc" -ne 42 ]; then verdict=FAIL-not-rejected
        elif [ "$ours" = "$golden" ]; then verdict=PASS
        elif [ "$ours" = - ]; then verdict=FAIL-no-name
        else verdict=FAIL-wrong-name
        fi
      fi
    fi
  else
    if [ -f "$base.warn" ]; then
      golden=warn
      if [ "$rc" -ne 0 ]; then verdict=FAIL-not-accepted
      else
        clean_output < "$T/out" | words > "$T/act"; words < "$base.warn" > "$T/exp"
        if cmp -s "$T/act" "$T/exp"; then verdict=PASS; else verdict=FAIL-warn-mismatch; fi
      fi
    else
      if [ "$rc" -ne 0 ]; then verdict=FAIL-not-accepted
      elif grep -q 'warning: -W\[no\]' "$T/out"; then verdict=FAIL-unexpected-warning
      else verdict=PASS; fi
    fi
  fi
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$rc" "$b" "$bucket" "$golden" "$ours" "$verdict" "$raw" >> "$tsv"
done

n=$(wc -l < "$tsv")
p=$(awk -F'\t' '$6=="PASS"' "$tsv" | wc -l)
echo "--- $suite: $p / $n pass; transcripts in $odir"
echo "--- exit codes"
cut -f1 "$tsv" | sort | uniq -c | sort -rn | sed 's/^/  /'
echo "--- verdicts"
cut -f6 "$tsv" | sort | uniq -c | sort -rn | sed 's/^/  /'
echo "--- first blockers (stable bucket, full message, NOT a prefix)"
awk -F'\t' '$6!="PASS"{print $3}' "$tsv" | sort | uniq -c | sort -rn | head -45

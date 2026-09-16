#!/usr/bin/env bash
# Re-bucket a `scripts/corpus-census.sh` TSV, and mark every bucket's Mikan
# scope.
#
#   scripts/census-buckets.sh <label> <Succeed|Fail> [N]
#
# `corpus-census.sh` stores the refusal **verbatim** in column 7 precisely so
# that the bucketing can be redone here without re-running the corpus.  Doing
# it in a separate pass is not tidiness; it is the only way to notice that the
# first attempt at normalising was wrong, which it was: the first run of this
# census split `--erasure` across three buckets of 28, 13 and 13 because the
# message embeds the *path of the case file* inside the parenthesis
#
#     --erasure (in an OPTIONS pragma at .../test/Fail/Issue1234.agda:3.1-20)
#
# and a per-case path is the purest possible variable tail.  That is the same
# defect the brief warns about -- a variable-length message tail silently
# moving cases into their own bucket -- committed by the script written to
# avoid it.  Which is the argument for keeping column 7.
#
# Every bucket is annotated with:
#
#   in   how many of the bucket's cases are IN Mikan scope
#   out  how many are out, per `docs/scope/mikan-out-of-scope.tsv`
#
# An out-of-scope case is worth zero under the Mikan dialect no matter how
# large its bucket, so a bucket that is mostly `out` must not be ranked by its
# raw size.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
label="${1:?usage: $0 <label> <suite> [top-N]}"
suite="${2:?usage: $0 <label> <suite> [top-N]}"
topn="${3:-40}"
tsv="$here/target/census/$label.$suite.tsv"
scope="$here/docs/scope/mikan-out-of-scope.tsv"
[ -f "$tsv" ] || { echo "no $tsv" >&2; exit 2; }

# The stable key.  Everything stripped here is per-case data the message
# happens to carry, never a distinct reason:
#
#   /abs/path/X.agda:3.1-20   the case's own file and position
#   (agda_tc::rules::decl)    the Rust module that refused
#   ; N metavariable(s) ...   a state counter
#   ; the N imported ...      the import-cone summary appended to every
#                             typecheck refusal
normalise() {
  sed -E -e 's#\(in an OPTIONS pragma at [^)]*\)#(in an OPTIONS pragma)#g' \
         -e 's#/[^ ]*\.l?agda[^ )]*#«file»#g' \
         -e 's/ \(agda_[a-z_]+(::[a-z_0-9]+)*\)//g' \
         -e 's/;? ?[0-9]+ metavariable\(s\) still open//g' \
         -e 's/;? ?the [0-9]+ imported module\(s\) contributed .*$//' \
         -e 's/[0-9]+/N/g' -e 's/ +/ /g' -e 's/[;,] *$//' -e 's/^ +//; s/ +$//'
}

T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
awk -F'\t' -v s="$suite" '$6!="PASS"' "$tsv" > "$T/fail"
awk -F'\t' -v s="$suite" '$1==s {print $2}' "$scope" | LC_ALL=C sort > "$T/oos"

# base <TAB> normalised-bucket, plus an in/out marker.
while IFS=$'\t' read -r rc base bucket golden ours verdict raw; do
  nb=$(printf '%s' "$raw" | normalise)
  if LC_ALL=C grep -qxF "$base" "$T/oos"; then m=out; else m=in; fi
  printf '%s\t%s\t%s\n' "$nb" "$base" "$m"
done < "$T/fail" > "$T/b"

tot=$(wc -l < "$tsv"); pass=$(awk -F'\t' '$6=="PASS"' "$tsv" | wc -l)
oosn=$(cut -f3 "$T/b" | grep -c '^out$' || true)
echo "=== $suite   $pass / $tot pass;  $(wc -l < "$T/b") not passing, of which $oosn are OUT of Mikan scope"
echo
printf '%6s %6s %6s   %s\n' total in out bucket
cut -f1,3 "$T/b" | sort | uniq -c \
  | awk '{c=$1; m=$NF; $1=""; sub(/[ \t]+[^ \t]+$/,""); sub(/^[ \t]+/,""); tot[$0]+=c; if(m=="out") o[$0]+=c; else i[$0]+=c}
         END{for(k in tot) printf "%6d %6d %6d   %s\n", tot[k], i[k]+0, o[k]+0, k}' \
  | sort -rn | head -"$topn"

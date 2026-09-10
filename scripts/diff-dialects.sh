#!/usr/bin/env bash
# diff-dialects.sh --- quantify how Mikan diverges from Agda.
#
# Mikan (https://codeberg.org/1lab/mikan) is a fork of Agda.  Its Haskell tree
# is the Agda tree with the module prefix `Agda.' renamed to `Mikan.', plus a
# set of real divergences.  To port one shared Rust core we need to know which
# of the ~420 shared modules are mechanically identical and which genuinely
# differ.  This script normalises away the *mechanical* differences and diffs
# what is left.
#
# Usage:
#   scripts/diff-dialects.sh [-a AGDA_REPO] [-m MIKAN_REPO] [-o OUTDIR]
#                            [-t TIER] [-v] [--tests]
#
#   -a  Agda checkout   (default $AGDA_REFERENCE_REPO, else ~/agda)
#   -m  Mikan checkout  (default $MIKAN_REFERENCE_REPO, else ~/mikan)
#   -o  output directory for the per-module diffs and the manifest
#       (default: a temp dir; printed at the end)
#   -t  highest normalisation tier to apply, 0..4 (default 4)
#   -v  also print the per-module table to stdout
#   --tests  additionally compare the test suites (test/) instead of src/full
#
# Normalisation tiers (cumulative):
#   0  none                     -- raw byte diff
#   1  branding                 -- Mikan/mikan/MIKAN -> Agda/agda/AGDA
#   2  + sort rename            -- Mikan renamed the sort `Set' to `Type'
#                                  (mikan a83929b912, 6b39d3dfda); map the
#                                  affected identifiers and strings back
#   3  + ImportQualifiedPost    -- `import X qualified as Y' (Mikan, forced by
#                                  -Werror=prepositive-qualified-module, mikan
#                                  a8a861c442/1effe5604f) -> `import qualified X as Y'
#   4  + code-only              -- strip Haskell comments, blank lines and
#                                  trailing whitespace, so that a module that
#                                  differs only in haddocks counts as identical
#
# Output: $OUTDIR/manifest.tsv with one row per shared module:
#     <bucket> <tier4-changed-lines> <tier0-changed-lines> <relative path>
# plus $OUTDIR/diffs/<path>.diff for every module that differs at the chosen
# tier, and $OUTDIR/{both,agda-only,mikan-only}.txt.
set -euo pipefail

AGDA_REPO=${AGDA_REFERENCE_REPO:-$HOME/agda}
MIKAN_REPO=${MIKAN_REFERENCE_REPO:-$HOME/mikan}
OUTDIR=
TIER=4
VERBOSE=0
MODE=src

while [ $# -gt 0 ]; do
  case "$1" in
    -a) AGDA_REPO=$2; shift 2 ;;
    -m) MIKAN_REPO=$2; shift 2 ;;
    -o) OUTDIR=$2; shift 2 ;;
    -t) TIER=$2; shift 2 ;;
    -v) VERBOSE=1; shift ;;
    --tests) MODE=tests; shift ;;
    -h|--help) sed -n '2,40p' "$0"; exit 0 ;;
    *) echo "diff-dialects.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done

[ -d "$AGDA_REPO" ]  || { echo "no such Agda checkout: $AGDA_REPO" >&2; exit 2; }
[ -d "$MIKAN_REPO" ] || { echo "no such Mikan checkout: $MIKAN_REPO" >&2; exit 2; }

OUTDIR=${OUTDIR:-$(mktemp -d "${TMPDIR:-/tmp}/diff-dialects.XXXXXX")}
mkdir -p "$OUTDIR/diffs"

if [ "$MODE" = src ]; then
  AGDA_ROOT=$AGDA_REPO/src/full/Agda
  MIKAN_ROOT=$MIKAN_REPO/src/full/Mikan
  FIND_ARGS=( -name '*.hs' -o -name '*.hs-boot' -o -name '*.x' -o -name '*.y' )
else
  AGDA_ROOT=$AGDA_REPO/test
  MIKAN_ROOT=$MIKAN_REPO/test
  FIND_ARGS=( -type f )
fi

# ---------------------------------------------------------------- normaliser
NORM=$OUTDIR/normalise.py
cat > "$NORM" <<'PY'
"""Normalise Haskell/golden files for cross-dialect comparison.

Usage: normalise.py TIER SRCROOT DSTROOT FILELIST
Reads every path listed in FILELIST relative to SRCROOT, normalises it at the
given tier and writes it to the same relative path under DSTROOT.
"""
import os, re, sys

tier = int(sys.argv[1])


def normalise(src, tier):

# --- tier 1: branding -------------------------------------------------------
# Mikan is Agda with the brand swapped, in module names, data-dir env vars,
# executable names, --help text and error messages alike.  Fold both onto
# "Agda" so that only real changes survive.
    if tier >= 1:
        src = src.replace('Mikan', 'Agda').replace('mikan', 'agda').replace('MIKAN', 'AGDA')

# --- tier 2: the Set -> Type sort rename -----------------------------------
# mikan a83929b912 renamed the sort Set to Type throughout, and 6b39d3dfda
# re-added Set as a deprecated alias.  On the Haskell side this is a fixed,
# enumerable set of identifier and string-literal renamings.
if tier >= 2:
    for a, b in [
        ('BuiltinAgdaSortType', 'BuiltinAgdaSortSet'),
        ('builtinAgdaSortType', 'builtinAgdaSortSet'),
        ('BuiltinTypeOmega',    'BuiltinSetOmega'),
        ('builtinTypeOmega',    'builtinSetOmega'),
        ('BuiltinType',         'BuiltinSet'),
        ('builtinType',         'builtinSet'),
        ('"AGDASORTTYPE"',      '"AGDASORTSET"'),
        ('"TYPEOMEGA"',         '"SETOMEGA"'),
        ('"Type"',              '"Set"'),
        ('"Typeω"',             '"Setω"'),
        ('"Prop/Type/SSet',     '"Prop/Set/SSet'),
        ('Prop/Type/SSet',      'Prop/Set/SSet'),
        ('@Type',               '@Set'),
        ('Typeω',               'Setω'),
    ]:
        src = src.replace(a, b)

# --- tier 3: ImportQualifiedPost -------------------------------------------
# Mikan builds with -Werror=prepositive-qualified-module (1effe5604f) and so
# writes `import X qualified as Y'; Agda writes `import qualified X as Y'.
if tier >= 3:
    src = re.sub(r'^(\s*import\s+)([\w.]+)(\s+)qualified\b',
                 r'\1qualified \2', src, flags=re.M)

# --- tier 4: code only ------------------------------------------------------
# Strip Haskell comments (nested {- -}, and -- to end of line outside string
# literals), blank lines, and trailing whitespace.  A module that differs only
# in its haddocks then compares equal.
def strip_comments(s):
    out, i, n = [], 0, len(s)
    depth = 0
    while i < n:
        c = s[i]
        if depth:
            if s.startswith('{-', i):
                depth += 1; i += 2; continue
            if s.startswith('-}', i):
                depth -= 1; i += 2; continue
            if c == '\n':
                out.append('\n')
            i += 1; continue
        if c == '"':                      # string literal
            j = i + 1
            while j < n:
                if s[j] == '\\': j += 2; continue
                if s[j] == '"': j += 1; break
                if s[j] == '\n': break
                j += 1
            out.append(s[i:j]); i = j; continue
        if s.startswith('{-', i):
            # keep GHC/Agda pragmas, they are semantically load-bearing
            if s.startswith('{-#', i):
                j = s.find('#-}', i)
                j = n if j < 0 else j + 3
                out.append(s[i:j]); i = j; continue
            depth = 1; i += 2; continue
        if s.startswith('--', i):
            j = i
            while j < n and s[j] == '-': j += 1
            # `-->' etc. are operators, not comments; `--' followed by a
            # symbol character continues an operator.
            if j < n and s[j] in "!#$%&*+./<=>?@\\^|~:":
                out.append(s[i:j]); i = j; continue
            j = s.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(c); i += 1
    return ''.join(out)

if tier >= 4:
    src = strip_comments(src)
    lines = [re.sub(r'\s+', ' ', ln).strip() for ln in src.split('\n')]
    src = '\n'.join(ln for ln in lines if ln)

sys.stdout.write(src)
PY

# --------------------------------------------------------- module inventory
( cd "$AGDA_ROOT"  && find . "${FIND_ARGS[@]}" | sed 's|^\./||' | LC_ALL=C sort ) > "$OUTDIR/agda-all.txt"
( cd "$MIKAN_ROOT" && find . "${FIND_ARGS[@]}" | sed 's|^\./||' | LC_ALL=C sort ) > "$OUTDIR/mikan-all.txt"
LC_ALL=C comm -12 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/both.txt"
LC_ALL=C comm -23 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/agda-only.txt"
LC_ALL=C comm -13 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/mikan-only.txt"

n_agda=$(wc -l < "$OUTDIR/agda-all.txt")
n_mikan=$(wc -l < "$OUTDIR/mikan-all.txt")
n_both=$(wc -l < "$OUTDIR/both.txt")
n_ao=$(wc -l < "$OUTDIR/agda-only.txt")
n_mo=$(wc -l < "$OUTDIR/mikan-only.txt")

# --------------------------------------------------------------- the diffing
: > "$OUTDIR/manifest.tsv"
while IFS= read -r rel; do
  a=$AGDA_ROOT/$rel
  m=$MIKAN_ROOT/$rel
  raw=$(diff <(python3 "$NORM" 0 < "$a") <(python3 "$NORM" 0 < "$m") | grep -c '^[<>]' || true)
  n=$(diff <(python3 "$NORM" "$TIER" < "$a") <(python3 "$NORM" "$TIER" < "$m") | grep -c '^[<>]' || true)
  if [ "$n" -eq 0 ];       then bucket=identical
  elif [ "$n" -le 10 ];    then bucket=trivial
  elif [ "$n" -le 100 ];   then bucket=moderate
  else                          bucket=substantial
  fi
  if [ "$n" -gt 0 ]; then
    mkdir -p "$OUTDIR/diffs/$(dirname "$rel")"
    diff -u <(python3 "$NORM" "$TIER" < "$a") <(python3 "$NORM" "$TIER" < "$m") \
      > "$OUTDIR/diffs/$rel.diff" || true
  fi
  printf '%s\t%s\t%s\t%s\n' "$bucket" "$n" "$raw" "$rel" >> "$OUTDIR/manifest.tsv"
done < "$OUTDIR/both.txt"

# ----------------------------------------------------------------- reporting
echo "diff-dialects.sh  (mode=$MODE, tier=$TIER)"
echo "  Agda : $AGDA_ROOT"
echo "  Mikan: $MIKAN_ROOT"
echo
printf '%-22s %6d\n' "files in Agda"  "$n_agda"
printf '%-22s %6d\n' "files in Mikan" "$n_mikan"
printf '%-22s %6d\n' "in both"        "$n_both"
printf '%-22s %6d\n' "Agda only"      "$n_ao"
printf '%-22s %6d\n' "Mikan only"     "$n_mo"
echo
echo "shared files by divergence bucket (tier $TIER):"
for b in identical trivial moderate substantial; do
  c=$(awk -F'\t' -v b=$b '$1==b' "$OUTDIR/manifest.tsv" | wc -l | tr -d ' ')
  pct=$(awk -v c="$c" -v t="$n_both" 'BEGIN{printf "%5.1f", t?100*c/t:0}')
  printf '  %-12s %5d  (%s%%)\n' "$b" "$c" "$pct"
done
echo
tot=$(awk -F'\t' '{s+=$2} END{print s+0}' "$OUTDIR/manifest.tsv")
totraw=$(awk -F'\t' '{s+=$3} END{print s+0}' "$OUTDIR/manifest.tsv")
printf '  changed lines, tier 0 (raw)     : %d\n' "$totraw"
printf '  changed lines, tier %d normalised: %d\n' "$TIER" "$tot"
echo
echo "top 25 shared files by normalised divergence:"
LC_ALL=C sort -t$'\t' -k2,2nr "$OUTDIR/manifest.tsv" | head -25 |
  awk -F'\t' '{printf "  %6d  %s\n", $2, $4}'

if [ "$VERBOSE" = 1 ]; then
  echo; echo "full manifest:"; LC_ALL=C sort -t$'\t' -k2,2nr "$OUTDIR/manifest.tsv" |
    awk -F'\t' '{printf "  %-12s %6d %6d  %s\n", $1, $2, $3, $4}'
fi

echo
echo "artifacts in $OUTDIR"

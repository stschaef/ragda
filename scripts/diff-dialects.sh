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
#   -o  output directory for the per-file diffs and the manifest
#       (default: a fresh temp dir, printed at the end)
#   -t  highest normalisation tier to apply, 0..4 (default 4)
#   -v  also print the whole per-file table
#   --tests  compare the test suites (test/) instead of the sources (src/full)
#
# Normalisation tiers (cumulative):
#   0  none                     -- raw byte diff
#   1  branding                 -- Mikan/mikan/MIKAN -> Agda/agda/AGDA
#   2  + sort rename            -- Mikan renamed the sort `Set' to `Type'
#                                  (mikan a83929b912, 6b39d3dfda); map the
#                                  affected identifiers and strings back
#   3  + ImportQualifiedPost    -- `import X qualified as Y' (Mikan, forced by
#                                  -Werror=prepositive-qualified-module,
#                                  a8a861c442 / 1effe5604f) -> Agda's
#                                  `import qualified X as Y'
#   4  + code only              -- strip Haskell comments (keeping {-# ... #-}
#                                  pragmas), blank lines and redundant
#                                  whitespace, so a module differing only in
#                                  its haddocks compares equal
#
# Outputs, in $OUTDIR:
#   both.txt, agda-only.txt, mikan-only.txt   the three-way file split
#   manifest.tsv    bucket <TAB> tier-N changed lines <TAB> raw changed lines
#                   <TAB> relative path,  one row per shared file
#   diffs/<path>.diff   normalised unified diff for every file that differs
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
    -h|--help) sed -n '2,50p' "$0"; exit 0 ;;
    *) echo "diff-dialects.sh: unknown argument $1" >&2; exit 2 ;;
  esac
done

[ -d "$AGDA_REPO" ]  || { echo "no such Agda checkout: $AGDA_REPO" >&2; exit 2; }
[ -d "$MIKAN_REPO" ] || { echo "no such Mikan checkout: $MIKAN_REPO" >&2; exit 2; }

OUTDIR=${OUTDIR:-$(mktemp -d "${TMPDIR:-/tmp}/diff-dialects.XXXXXX")}
mkdir -p "$OUTDIR"

if [ "$MODE" = src ]; then
  AGDA_ROOT=$AGDA_REPO/src/full/Agda
  MIKAN_ROOT=$MIKAN_REPO/src/full/Mikan
else
  AGDA_ROOT=$AGDA_REPO/test
  MIKAN_ROOT=$MIKAN_REPO/test
fi

# --------------------------------------------------------- file inventory
inventory () {  # $1 = root
  if [ "$MODE" = src ]; then
    ( cd "$1" && find . -name '*.hs' -o -name '*.hs-boot' -o -name '*.x' -o -name '*.y' )
  else
    ( cd "$1" && find . -type f -not -name '.DS_Store' )
  fi | sed 's|^\./||' | LC_ALL=C sort
}
inventory "$AGDA_ROOT"  > "$OUTDIR/agda-all.txt"
inventory "$MIKAN_ROOT" > "$OUTDIR/mikan-all.txt"
LC_ALL=C comm -12 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/both.txt"
LC_ALL=C comm -23 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/agda-only.txt"
LC_ALL=C comm -13 "$OUTDIR/agda-all.txt" "$OUTDIR/mikan-all.txt" > "$OUTDIR/mikan-only.txt"

n_agda=$(wc -l < "$OUTDIR/agda-all.txt"  | tr -d ' ')
n_mikan=$(wc -l < "$OUTDIR/mikan-all.txt" | tr -d ' ')
n_both=$(wc -l < "$OUTDIR/both.txt"      | tr -d ' ')
n_ao=$(wc -l < "$OUTDIR/agda-only.txt"   | tr -d ' ')
n_mo=$(wc -l < "$OUTDIR/mikan-only.txt"  | tr -d ' ')

# ------------------------------------------------------------- normaliser
cat > "$OUTDIR/normalise.py" <<'PY'
"""Normalise Haskell / golden-output files for cross-dialect comparison.

Usage: normalise.py TIER SRCROOT DSTROOT FILELIST

Every path in FILELIST is read relative to SRCROOT, normalised at TIER and
written to the same relative path under DSTROOT.
"""
import os, re, sys


def strip_comments(s):
    """Delete Haskell comments, keeping {-# ... #-} pragmas and newlines."""
    out, i, n, depth = [], 0, len(s), 0
    while i < n:
        c = s[i]
        if depth:                                   # inside {- -}
            if s.startswith('{-', i):  depth += 1; i += 2; continue
            if s.startswith('-}', i):  depth -= 1; i += 2; continue
            if c == '\n': out.append('\n')
            i += 1; continue
        if c == '"':                                # string literal
            j = i + 1
            while j < n:
                if s[j] == '\\':  j += 2; continue
                if s[j] == '"':   j += 1; break
                if s[j] == '\n':  break
                j += 1
            out.append(s[i:j]); i = j; continue
        if s.startswith('{-#', i):                  # pragma: load-bearing
            j = s.find('#-}', i)
            j = n if j < 0 else j + 3
            out.append(s[i:j]); i = j; continue
        if s.startswith('{-', i):
            depth = 1; i += 2; continue
        if s.startswith('--', i):
            j = i
            while j < n and s[j] == '-': j += 1
            # `-->', `--|' etc. are operators, not comments
            if j < n and s[j] in "!#$%&*+./<=>?@\\^|~:":
                out.append(s[i:j]); i = j; continue
            j = s.find('\n', i)
            i = n if j < 0 else j
            continue
        out.append(c); i += 1
    return ''.join(out)


# The Set -> Type sort rename (mikan a83929b912, 6b39d3dfda) touches a fixed,
# enumerable set of Haskell identifiers and string literals.
SORT_RENAMES = [
    ('BuiltinAgdaSortType', 'BuiltinAgdaSortSet'),
    ('builtinAgdaSortType', 'builtinAgdaSortSet'),
    ('BuiltinTypeOmega',    'BuiltinSetOmega'),
    ('builtinTypeOmega',    'builtinSetOmega'),
    ('BuiltinType',         'BuiltinSet'),
    ('builtinType',         'builtinSet'),
    ('"AGDASORTTYPE"',      '"AGDASORTSET"'),
    ('"TYPEOMEGA"',         '"SETOMEGA"'),
    ('Prop/Type/SSet',      'Prop/Set/SSet'),
    ('Typeω',               'Setω'),
    ('"Type"',              '"Set"'),
    ('@Type',               '@Set'),
]


# Comment stripping only makes sense for source files.  Golden outputs (.err,
# .out, .warn, .tex, .html) contain `--flag' text that is not a comment.
SOURCEY = ('.hs', '.hs-boot', '.x', '.y', '.agda', '.lagda',
           '.lagda.rst', '.lagda.md', '.lagda.tex', '.lagda.typ', '.lagda.tree')


def normalise(src, tier, rel=''):
    if tier >= 1:                                   # branding
        src = (src.replace('Mikan', 'Agda')
                  .replace('mikan', 'agda')
                  .replace('MIKAN', 'AGDA'))
    if tier >= 2:                                   # Set -> Type
        if rel.endswith('.hs') or rel.endswith('.hs-boot') or \
           rel.endswith('.x') or rel.endswith('.y'):
            for a, b in SORT_RENAMES:
                src = src.replace(a, b)
        else:
            # In Agda source and golden output, `Type' is the sort.  Fold it
            # onto `Set' on BOTH sides so the substitution stays symmetric and
            # cannot manufacture a spurious difference.
            src = src.replace('Type', 'Set')
    if tier >= 3:                                   # ImportQualifiedPost
        src = re.sub(r'^(\s*import\s+)([\w.]+)(\s+)qualified\b',
                     r'\1qualified \2', src, flags=re.M)
    if tier >= 4:                                   # code only
        if rel.endswith(SOURCEY):
            src = strip_comments(src)
        lines = (re.sub(r'\s+', ' ', ln).strip() for ln in src.split('\n'))
        src = '\n'.join(ln for ln in lines if ln)
    return src


def main():
    tier, srcroot, dstroot, filelist = (
        int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4])
    with open(filelist) as f:
        rels = [ln.rstrip('\n') for ln in f if ln.strip()]
    for rel in rels:
        try:
            with open(os.path.join(srcroot, rel), encoding='utf-8',
                      errors='surrogateescape') as f:
                src = f.read()
        except (IsADirectoryError, FileNotFoundError):
            continue
        dst = os.path.join(dstroot, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, 'w', encoding='utf-8', errors='surrogateescape') as f:
            f.write(normalise(src, tier, rel))


main()
PY

for side in agda mikan; do
  for t in 0 "$TIER"; do
    rm -rf "$OUTDIR/n$t-$side"; mkdir -p "$OUTDIR/n$t-$side"
  done
done
python3 "$OUTDIR/normalise.py" 0      "$AGDA_ROOT"  "$OUTDIR/n0-agda"      "$OUTDIR/both.txt"
python3 "$OUTDIR/normalise.py" 0      "$MIKAN_ROOT" "$OUTDIR/n0-mikan"     "$OUTDIR/both.txt"
python3 "$OUTDIR/normalise.py" "$TIER" "$AGDA_ROOT"  "$OUTDIR/n$TIER-agda"  "$OUTDIR/both.txt"
python3 "$OUTDIR/normalise.py" "$TIER" "$MIKAN_ROOT" "$OUTDIR/n$TIER-mikan" "$OUTDIR/both.txt"

# ------------------------------------------------------------- the diffing
rm -rf "$OUTDIR/diffs"; mkdir -p "$OUTDIR/diffs"
cat > "$OUTDIR/compare.py" <<'CMP'
"""Diff the two normalised trees and classify every shared file.

Usage: compare.py OUTDIR TIER
Writes OUTDIR/manifest.tsv and OUTDIR/diffs/<path>.diff.

Most files are byte-identical after normalisation, so we compare bytes first
and only shell out to diff(1) for the ones that actually differ.
"""
import os, subprocess, sys

outdir, tier = sys.argv[1], sys.argv[2]


def same(p, q):
    with open(p, 'rb') as f, open(q, 'rb') as g:
        return f.read() == g.read()


def changed(p, q):
    """Added + removed lines, i.e. what `diff | grep -c '^[<>]'` counts."""
    out = subprocess.run(['diff', p, q], capture_output=True).stdout
    return sum(1 for ln in out.split(b'\n') if ln[:1] in (b'<', b'>'))


with open(os.path.join(outdir, 'both.txt')) as f:
    rels = [ln.rstrip('\n') for ln in f if ln.strip()]

rows = []
for rel in rels:
    a0, b0 = f'{outdir}/n0-agda/{rel}', f'{outdir}/n0-mikan/{rel}'
    raw = 0 if same(a0, b0) else changed(a0, b0)
    if tier == '0':
        an, bn, n = a0, b0, raw
    else:
        an, bn = f'{outdir}/n{tier}-agda/{rel}', f'{outdir}/n{tier}-mikan/{rel}'
        n = 0 if same(an, bn) else changed(an, bn)
    bucket = ('identical' if n == 0 else 'trivial' if n <= 10 else
              'moderate' if n <= 100 else 'substantial')
    if n:
        dst = f'{outdir}/diffs/{rel}.diff'
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        with open(dst, 'wb') as f:
            subprocess.run(['diff', '-u', an, bn], stdout=f)
    rows.append(f'{bucket}\t{n}\t{raw}\t{rel}\n')

with open(os.path.join(outdir, 'manifest.tsv'), 'w') as f:
    f.writelines(rows)
CMP
python3 "$OUTDIR/compare.py" "$OUTDIR" "$TIER"

# ------------------------------------------------------------- the report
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
echo "shared files by divergence bucket (tier $TIER; buckets 0 / 1-10 / 11-100 / >100 changed lines):"
for b in identical trivial moderate substantial; do
  c=$(awk -F'\t' -v b="$b" '$1==b' "$OUTDIR/manifest.tsv" | wc -l | tr -d ' ')
  printf '  %-12s %5d  (%s%%)\n' "$b" "$c" \
    "$(awk -v c="$c" -v t="$n_both" 'BEGIN{printf "%.1f", t?100*c/t:0}')"
done
echo
printf '  changed lines, tier 0 (raw)      : %d\n' \
  "$(awk -F'\t' '{s+=$3} END{print s+0}' "$OUTDIR/manifest.tsv")"
printf '  changed lines, tier %s normalised : %d\n' "$TIER" \
  "$(awk -F'\t' '{s+=$2} END{print s+0}' "$OUTDIR/manifest.tsv")"
echo
echo "top 25 shared files by normalised divergence:"
LC_ALL=C sort -t$'\t' -k2,2nr "$OUTDIR/manifest.tsv" | head -25 |
  awk -F'\t' '{printf "  %6d  %s\n", $2, $4}'

if [ "$VERBOSE" = 1 ]; then
  echo; echo "full manifest (bucket, tier-$TIER lines, raw lines, path):"
  LC_ALL=C sort -t$'\t' -k2,2nr "$OUTDIR/manifest.tsv" |
    awk -F'\t' '{printf "  %-12s %6d %6d  %s\n", $1, $2, $3, $4}'
fi

echo
echo "artifacts in $OUTDIR"

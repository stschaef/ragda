#!/usr/bin/env bash
# ---------------------------------------------------------------------------
# Large-input memory baseline for the reference Haskell Agda.
#
# scripts/baseline-agda.sh establishes the *startup floor* on tiny files.
# This script establishes the *growth curve*: how peak memory scales with the
# size of the dependency cone being checked, which is the regime where Agda
# actually falls over (see PORTING.md, "Memory is a first-class goal").
#
# It measures, per case:
#   * wall clock
#   * peak RSS and macOS phys_footprint (/usr/bin/time -l)
#   * GHC RTS statistics (+RTS -t --machine-readable): total bytes allocated,
#     max_live_bytes (true maximum residency), max_mem_in_use_bytes (heap the
#     RTS held from the OS), copied bytes, GC counts, productivity.
#
# The RTS numbers are the informative ones: RSS on macOS includes ~125 MB of
# clean, file-backed pages from the 358 MB agda executable, which is fixed
# overhead and not heap.
#
# Phases:
#   ladder  compute dependency-cone sizes for the input ladder (cheap, no agda)
#   cold    --ignore-interfaces: recheck the whole cone in one process  (CI)
#   warm    all interfaces present: deserialise the cone, check nothing (IDE)
#   split   attribute memory: interfaces-only vs one-module-check vs full cold
#   iface   how big the .agdai cache is on disk, next to the heap it inflates to
#   knee    synthetic size-controlled blow-ups plus a real hard development;
#           deliberately pushes at the heap cap to find the failure mode
#
# Safety: cases run strictly sequentially (parallel runs make RSS meaningless),
# each under a wall-clock timeout and a GHC heap cap (+RTS -M) so that an
# exploding case gets a clean Haskell heap-overflow instead of wedging the
# machine on swap.
#
# Usage:
#   scripts/baseline-large.sh [options] [phase...]
# Options:
#   --budget SECONDS    total wall-clock budget; stop starting new cases past it
#                       (default 10800).  Use e.g. --budget 900 for a quick re-run.
#   --timeout SECONDS   per-case timeout (default 2700)
#   --heap-cap SIZE     GHC -M heap cap (default 12G; machine has 16 GB)
#   --reps N            repetitions per case (default 3; cases predicted to take
#                       longer than --rep-cutoff seconds are run once)
#   --rep-cutoff SEC    (default 120)
#   --data DIR          output directory (default docs/data/large)
#   --work DIR          scratch copy of the libraries (default under TMPDIR)
#   --force             ignore cached rows and re-measure
#   --list              print the plan and exit
# ---------------------------------------------------------------------------
set -uo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)
AGDA_BIN=${AGDA_BIN:-agda}

BUDGET=10800
TIMEOUT=2700
HEAPCAP=12G
REPS=3
REP_CUTOFF=120
DATA=$here/docs/data/large
WORK=${TMPDIR:-/tmp}/rustagda-baseline-large
FORCE=0
LIST=0
PHASES=()

# Upstream sources for the scratch copy.  Only .agda/.agda-lib are copied, so
# the measured tree is independent of whatever build state the originals are in.
SRC_CUBICAL=${SRC_CUBICAL:-$HOME/cubical}
SRC_CCL=${SRC_CCL:-$HOME/cubical-categorical-logic}

while [ $# -gt 0 ]; do
  case $1 in
    --budget)     BUDGET=$2; shift 2 ;;
    --timeout)    TIMEOUT=$2; shift 2 ;;
    --heap-cap)   HEAPCAP=$2; shift 2 ;;
    --reps)       REPS=$2; shift 2 ;;
    --rep-cutoff) REP_CUTOFF=$2; shift 2 ;;
    --data)       DATA=$2; shift 2 ;;
    --work)       WORK=$2; shift 2 ;;
    --force)      FORCE=1; shift ;;
    --list)       LIST=1; shift ;;
    -h|--help)    sed -n '2,/^# ---/p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
    -*)           echo "unknown option $1" >&2; exit 2 ;;
    *)            PHASES+=("$1"); shift ;;
  esac
done
[ ${#PHASES[@]} -eq 0 ] && PHASES=(ladder cold warm split iface knee)

mkdir -p "$DATA/rts"
export AGDA_BIN DATA WORK TIMEOUT HEAPCAP REPS REP_CUTOFF BUDGET FORCE LIST

# --------------------------------------------------------------------------
# 0. scratch copy of the libraries + a private AGDA_DIR, so that measurements
#    neither depend on nor disturb the user's own build trees.
# --------------------------------------------------------------------------
setup_work () {
  if [ -f "$WORK/.stamp" ]; then return; fi
  echo "== staging scratch libraries in $WORK"
  rm -rf "$WORK"; mkdir -p "$WORK"
  for pair in "cubical:$SRC_CUBICAL" "ccl:$SRC_CCL"; do
    name=${pair%%:*}; src=${pair#*:}
    [ -d "$src" ] || { echo "   (missing $src, skipping $name)"; continue; }
    rsync -a --include='*/' --include='*.agda' --include='*.agda-lib' \
          --exclude='*' --exclude='_build/' --exclude='result/' \
          --exclude='.*/' --exclude='dist-newstyle/' --exclude='output/' \
          "$src/" "$WORK/$name/"
  done
  find "$WORK" -type d -empty -delete
  mkdir -p "$WORK/agdadir"
  : > "$WORK/agdadir/libraries"
  for f in "$WORK"/*/*.agda-lib; do [ -e "$f" ] && echo "$f" >> "$WORK/agdadir/libraries"; done
  touch "$WORK/.stamp"
}

# --------------------------------------------------------------------------
# 1. the case runner
# --------------------------------------------------------------------------
# run_case LABEL DIR FILE EXTRA_AGDA_FLAGS...
#   appends a row to $TSV; honours the cache unless --force.
START_EPOCH=$(python3 -c 'import time;print(time.time())')

run_case () {
  local label=$1 dir=$2 file=$3; shift 3
  local reps=$REPS
  python3 - "$label" "$dir" "$file" "$@" <<'PY'
import json, os, subprocess, sys, time, signal, re, statistics

label, dirp, filep, *extra = sys.argv[1:]
DATA=os.environ['DATA']; WORK=os.environ['WORK']
AGDA=os.environ['AGDA_BIN']; TIMEOUT=float(os.environ['TIMEOUT'])
CAP=os.environ['HEAPCAP']; REPS=int(os.environ['REPS'])
CUT=float(os.environ['REP_CUTOFF']); BUDGET=float(os.environ['BUDGET'])
FORCE=os.environ['FORCE']=='1'; LIST=os.environ['LIST']=='1'
TSV=os.environ['TSV']; T0=float(os.environ['T0'])

cols=('label reps status wall_s wall_sd rss_bytes footprint_bytes '
      'max_live_bytes max_mem_in_use_bytes allocated_bytes copied_bytes '
      'major_gcs productivity note').split()

def load():
    if not os.path.exists(TSV): return {}
    rows={}
    for i,l in enumerate(open(TSV).read().splitlines()):
        if i==0: continue
        f=l.split('\t')
        if f: rows[f[0]]=l
    return rows

def save(rows):
    with open(TSV,'w') as fh:
        fh.write('\t'.join(cols)+'\n')
        for k in rows: fh.write(rows[k]+'\n')

rows=load()
if LIST:
    print(f'  plan  {label}: {AGDA} {" ".join(extra)} {filep}'); sys.exit(0)
if label in rows and not FORCE:
    print(f'  cached {label}'); sys.exit(0)
if time.time()-T0 > BUDGET:
    print(f'  SKIP {label}: over budget'); sys.exit(0)

env=dict(os.environ, AGDA_DIR=os.path.join(WORK,'agdadir'))

def one(rep):
    rts=os.path.join(DATA,'rts',f'{label}.{rep}.txt')
    err=rts+'.err'
    cmd=['/usr/bin/time','-l',AGDA,'-v0',*extra,filep,
         '+RTS',f'-t{rts}','--machine-readable',f'-M{CAP}','-RTS']
    t=time.time()
    with open(err,'w') as fe, open(os.devnull,'w') as dn:
        p=subprocess.Popen(cmd,cwd=dirp,stdout=dn,stderr=fe,env=env,
                           start_new_session=True)
        try: st=p.wait(timeout=TIMEOUT); note=''
        except subprocess.TimeoutExpired:
            os.killpg(p.pid, signal.SIGKILL); p.wait(); st=-9; note='timeout'
    wall=time.time()-t
    e=open(err,errors='replace').read()
    def g(pat):
        m=re.search(pat,e); return int(m.group(1)) if m else 0
    rss=g(r'(\d+)\s+maximum resident set size')
    fp =g(r'(\d+)\s+peak memory footprint')
    stats={}
    if os.path.exists(rts):
        for k,v in re.findall(r'\("([^"]+)",\s*"([^"]+)"\)',open(rts,errors='replace').read()):
            stats[k.strip()]=v
    if 'heap overflow' in e.lower() or 'Heap exhausted' in e:
        note=(note+' heap-overflow').strip()
    return dict(status=st,wall=wall,rss=rss,fp=fp,stats=stats,note=note)

r=one(0)
runs=[r]
if r['wall'] < CUT and r['status']==0:
    for i in range(1,REPS):
        if time.time()-T0 > BUDGET: break
        runs.append(one(i))
w=[x['wall'] for x in runs]
best=max(runs,key=lambda x:x['rss'])          # peak metrics: report the max seen
s=best['stats']
row='\t'.join(str(x) for x in [
    label, len(runs), r['status'],
    f'{statistics.mean(w):.2f}',
    f'{(statistics.stdev(w) if len(w)>1 else 0):.2f}',
    max(x['rss'] for x in runs), max(x['fp'] for x in runs),
    s.get('max_live_bytes','0'), s.get('max_mem_in_use_bytes','0'),
    s.get('allocated_bytes','0'), s.get('copied_bytes','0'),
    s.get('major_gcs','0'), s.get('productivity_wall_percent','0'),
    r['note'] or '-'])
rows[label]=row; save(rows)
print(f"  {label}: status={r['status']} {statistics.mean(w):.1f}s "
      f"rss={max(x['rss'] for x in runs)/1e6:.0f}MB "
      f"live={int(s.get('max_live_bytes',0))/1e6:.0f}MB "
      f"heap={int(s.get('max_mem_in_use_bytes',0))/1e6:.0f}MB "
      f"alloc={int(s.get('allocated_bytes',0))/1e9:.1f}GB {r['note']}")
PY
}

# --------------------------------------------------------------------------
# 2. the input ladder: a *nested* chain of dependency cones in the Cubical
#    library.  Each rung's cone is a subset of the next rung's, so "input size"
#    is a real, monotone quantity rather than an arbitrary file listing.
# --------------------------------------------------------------------------
LADDER_MODULES=(
  Cubical.Core.Primitives
  Cubical.Core.Glue
  Cubical.Foundations.Prelude
  Cubical.Foundations.Function
  Cubical.Functions.Fixpoint
  Cubical.Data.List.Base
  Cubical.Data.Sigma
  Cubical.HITs.Nullification
  Cubical.Tactics.NatSolver
  Cubical.Algebra.Group.ZAction
  Cubical.ZCohomology.RingStructure.CohomologyRing
  Cubical.Papers.CohomologyRings
)
# Heavier cases, outside the Cubical library, used to look for the knee.
KNEE_MODULES=(
  ccl:Cubical.Categories.Constructions.Free.CartesianCategory.Base
  ccl:Cubical.Categories.Displayed.Constructions.Reindex.Cartesian
)

modpath () { echo "$1" | tr '.' '/'; }

phase_ladder () {
  local out=$DATA/ladder-cubical.tsv
  if [ -s "$out" ] && [ "$FORCE" = 0 ]; then echo "  cached $out"; return; fi
  python3 - "$WORK/cubical" "${LADDER_MODULES[@]}" > "$out" <<'PY'
import os,re,sys
root=sys.argv[1]; mods=sys.argv[2:]
CMT=re.compile(r'\{-(?:[^-]|-(?!\})|)*?-\}',re.S)
IMP=re.compile(r'^[ \t]*(?:open[ \t]+)?import[ \t]+([^\s;{}()@]+)',re.M)
DEF=re.compile(r'^([A-Za-z_¡-￿][^\s:]*)[ \t]+:[ \t]',re.M)
files={}
for dp,dn,fn in os.walk(root):
    dn[:]=[d for d in dn if d not in ('_build','result','.git')]
    for f in fn:
        if f.endswith('.agda'):
            p=os.path.join(dp,f)
            files.setdefault(os.path.relpath(p,root)[:-5].replace(os.sep,'.'),p)
cache={}
def info(m):
    if m in cache: return cache[m]
    src=open(files[m],encoding='utf-8',errors='replace').read()
    body=re.sub(r'--[^\n]*','',CMT.sub(' ',src))
    d=[x for x in IMP.findall(body) if x in files and x!=m]
    cache[m]=(src.count('\n')+1,len(DEF.findall(body)),d); return cache[m]
def cone(m):
    seen,st=set(),[m]
    while st:
        x=st.pop()
        if x in seen or x not in files: continue
        seen.add(x); st+=info(x)[2]
    return seen
print('module\tcone_modules\tcone_lines\tcone_sigs')
for m in mods:
    c=cone(m)
    print(f'{m}\t{len(c)}\t{sum(info(x)[0] for x in c)}\t{sum(info(x)[1] for x in c)}')
PY
  column -t -s$'\t' "$out" | sed 's/^/  /'
}

phase_cold () {
  export TSV=$DATA/cold.tsv T0=$START_EPOCH
  echo "== cold (--ignore-interfaces): recheck the entire cone in one process"
  for m in "${LADDER_MODULES[@]}"; do
    run_case "cold:$m" "$WORK/cubical" "$(modpath "$m").agda" --ignore-interfaces
  done
}

phase_warm () {
  export TSV=$DATA/warm.tsv T0=$START_EPOCH
  echo "== warming interfaces for the whole ladder (untimed)"
  "$AGDA_BIN" -v0 "$WORK/cubical/$(modpath "${LADDER_MODULES[-1]}").agda" \
      >/dev/null 2>&1 || echo "   (warm-up returned $?)"
  echo "== warm: every interface present, agda deserialises the cone"
  for m in "${LADDER_MODULES[@]}"; do
    run_case "warm:$m" "$WORK/cubical" "$(modpath "$m").agda"
  done
}

phase_split () {
  export TSV=$DATA/split.tsv T0=$START_EPOCH
  local top=${LADDER_MODULES[-1]}
  local rel; rel=$(modpath "$top").agda
  echo "== split: attribute peak memory for $top"
  # (a) everything warm: cost is interface deserialisation of the cone alone.
  "$AGDA_BIN" -v0 "$WORK/cubical/$rel" >/dev/null 2>&1
  run_case "split:a-interfaces-only" "$WORK/cubical" "$rel"
  # (b) drop only the top module's interface: (a) + type-check one module.
  find "$WORK/cubical/_build" -name "$(basename "$rel")i" -path "*$(dirname "$rel")*" -delete 2>/dev/null
  run_case "split:b-plus-one-module" "$WORK/cubical" "$rel"
  # (c) nothing cached: full re-check of the cone.
  run_case "split:c-full-cold" "$WORK/cubical" "$rel" --ignore-interfaces
  # (d) full re-check but never serialise: isolates the serialiser's peak.
  run_case "split:d-cold-no-write" "$WORK/cubical" "$rel" --ignore-interfaces --no-write-interfaces
}

phase_knee () {
  export TSV=$DATA/knee.tsv T0=$START_EPOCH
  local gen=$WORK/knee
  mkdir -p "$gen"

  # ---- (a) normal-form size, controlled -----------------------------------
  # A unary natural of exactly 2^k constructors, forced to normal form by a
  # structurally recursive copy.  No libraries, no interfaces, no elaborate
  # elaboration: peak memory here is *the cost of holding a term of known
  # size*.  Dividing peak live bytes by 2^k gives Agda's bytes-per-constructor,
  # which is the number the Rust term representation is designed against.
  echo "== knee (a): normal form of 2^k unary constructors"
  for k in 16 17 18 19 20 21 22 23; do
    local f=$gen/Exp$k.agda
    { echo "module Exp$k where"
      echo 'data N : Set where'
      echo '  zero : N'
      echo '  suc  : N -> N'
      echo 'double : N -> N'
      echo 'double zero    = zero'
      echo 'double (suc n) = suc (suc (double n))'
      echo 'copy : N -> N'
      echo 'copy zero    = zero'
      echo 'copy (suc n) = suc (copy n)'
      echo 'data _==_ {A : Set} (x : A) : A -> Set where'
      echo '  refl : x == x'
      echo 'n0 : N'
      echo 'n0 = suc zero'
      for i in $(seq 1 "$k"); do
        echo "n$i : N"; echo "n$i = double n$(( i - 1 ))"
      done
      echo "test : copy n$k == n$k"
      echo 'test = refl'
    } > "$f"
    run_case "nf:2^$k" "$gen" "Exp$k.agda" --no-libraries --no-write-interfaces
  done

  # ---- (b) late meta-variable instantiation --------------------------------
  # benchmark/misc/LateMetaVariableInstantiation.agda, parameterised.  This is
  # the shape PORTING.md warns about: an unevaluated substitution that retains
  # its whole context.
  echo "== knee (b): late meta-variable instantiation, depth n"
  for n in 1000 2000 4000 8000 16000; do
    local f=$gen/Late$n.agda
    { echo "module Late$n where"
      echo 'data N : Set where'
      echo '  zero : N'
      echo '  suc  : (n : N) -> N'
      echo '{-# BUILTIN NATURAL N #-}'
      echo 'postulate yippie : (A : Set) -> A'
      echo 'slow : (A : Set) -> N -> A'
      echo 'slow A zero    = yippie A'
      echo 'slow A (suc n) = slow _ n'
      echo 'data _==_ {A : Set} (x : A) : A -> Set where'
      echo '  refl : x == x'
      echo "foo : slow N $n == yippie N"
      echo 'foo = refl'
    } > "$f"
    run_case "latemeta:$n" "$gen" "Late$n.agda" --no-libraries --no-write-interfaces
  done

  # ---- (c) a real hard development ----------------------------------------
  echo "== knee (c): cubical-categorical-logic"
  for spec in "${KNEE_MODULES[@]}"; do
    local lib=${spec%%:*} m=${spec#*:}
    [ -d "$WORK/$lib" ] || continue
    local rel; rel=$(modpath "$m").agda
    [ -f "$WORK/$lib/$rel" ] || { echo "  (no $WORK/$lib/$rel)"; continue; }
    "$AGDA_BIN" -v0 "$WORK/$lib/$rel" >/dev/null 2>&1     # warm-up, untimed
    run_case "knee-warm:$m" "$WORK/$lib" "$rel"
    run_case "knee-cold:$m" "$WORK/$lib" "$rel" --ignore-interfaces
  done
}

phase_iface () {
  # No agda run: how big are the interfaces on disk, next to the heap they
  # inflate to?  Answers "is the interface format or the in-memory
  # representation the thing that is too big?"
  local out=$DATA/interface-size.tsv
  echo "== interface sizes on disk"
  python3 - "$WORK/cubical" "$out" <<'PY'
import os,sys
root,out=sys.argv[1],sys.argv[2]
n=tot=0
big=[]
for dp,_,fn in os.walk(os.path.join(root,'_build')):
    for f in fn:
        if f.endswith('.agdai'):
            p=os.path.join(dp,f); sz=os.path.getsize(p)
            n+=1; tot+=sz; big.append((sz,os.path.relpath(p,root)))
big.sort(reverse=True)
with open(out,'w') as fh:
    fh.write('metric\tvalue\n')
    fh.write(f'agdai_files\t{n}\n')
    fh.write(f'agdai_total_bytes\t{tot}\n')
    for sz,p in big[:20]: fh.write(f'largest\t{sz}\t{p}\n')
print(f'  {n} interface files, {tot/1e6:.0f} MB total')
for sz,p in big[:5]: print(f'   {sz/1e6:8.1f} MB  {p}')
PY
}

setup_work
for p in "${PHASES[@]}"; do
  case $p in
    ladder) phase_ladder ;;
    cold)   phase_cold ;;
    warm)   phase_warm ;;
    split)  phase_split ;;
    knee)   phase_knee ;;
    iface)  phase_iface ;;
    *) echo "unknown phase $p" >&2; exit 2 ;;
  esac
done
echo "== data in $DATA"

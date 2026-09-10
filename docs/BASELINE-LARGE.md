# Reference baseline: large inputs

`docs/BASELINE.md` measures the *startup floor* — what Agda costs before it has
looked at any user code. This document measures the *growth curve*: how peak
memory scales with the size of the development being checked. That is the
regime PORTING.md is about ("Memory is a first-class goal"), because that is
where Agda goes from ~150 MB to gigabytes, and where users are OOM-killed.

Regenerate everything with [`scripts/baseline-large.sh`](../scripts/baseline-large.sh).
Raw data is in [`docs/data/large/`](data/large/).

## Method

**Machine.** MacBookPro18,3 (Apple M1 Pro), 8 cores, **16 GiB** RAM
(`hw.memsize = 17179869184`), macOS 26.5.2 / Darwin 25.5.0.

**Binary.** `agda` 2.9.0 from Nix, built with `optimise-heavily` (and
`enable-cluster-counting`, `debug`). The executable is **358 MB** on disk. Its
baked-in RTS options are `-I0 -N1 -qb0`, i.e. single-threaded with idle GC off.
`+RTS` is accepted, so RTS statistics are available; heap profiling is not (the
binary is not a profiling build).

**What is measured, per case.**

| metric | source | meaning |
|---|---|---|
| `wall_s` | wall clock around the process | |
| `rss_bytes` | `/usr/bin/time -l`, *maximum resident set size* | includes clean, file-backed pages of the 358 MB executable |
| `footprint_bytes` | `/usr/bin/time -l`, *peak memory footprint* | macOS `phys_footprint`: dirty anonymous memory only |
| `max_live_bytes` | `+RTS -t --machine-readable` | **true maximum residency**: live heap at the worst major GC |
| `max_mem_in_use_bytes` | ditto | heap the RTS actually held from the OS |
| `allocated_bytes` | ditto | total allocation over the run (churn, not footprint) |
| `copied_bytes`, `major_gcs`, productivity | ditto | GC pressure |

The three memory numbers are not interchangeable and the report gives all
three, because on this binary they differ by hundreds of megabytes:

```
RSS  ≈  (clean pages of the executable: __TEXT + __LINKEDIT)  +  phys_footprint
phys_footprint  ≈  max_mem_in_use (GHC heap)  +  ~25 MB non-GHC anonymous
```

Both identities are checked against the data below; they hold to within a few
MB across the whole ladder. **`max_live_bytes` is the number a Rust port should
actually be compared against**, since it is the one that measures retained data
rather than allocator or loader overhead. RSS is reported because it is what a
user's `top` shows and what the OOM killer acts on.

**Isolation.** The script `rsync`s only `*.agda` and `*.agda-lib` out of the
library checkouts into a scratch tree with its own `AGDA_DIR`, so measurements
neither depend on nor disturb whatever build state the originals are in, and
cold runs start from a genuinely empty interface cache.

**Safety.** Cases run **strictly sequentially** — parallel runs would make RSS
meaningless. Each case has a wall-clock timeout (`--timeout`, default 2700 s)
and runs under a GHC heap cap `+RTS -M12G`, so a case that explodes gets a
clean Haskell heap-overflow instead of driving a 16 GB machine into swap.

**Repetitions and noise.** Cases whose first run finishes within
`--rep-cutoff` (default 120 s) are repeated 3 times; the table reports mean
wall clock, its standard deviation, and the **maximum** of each peak-memory
metric over the repetitions. Cases slower than that are run once and are
labelled as such — extrapolation is never substituted for measurement. A
separate 6-repetition run of one mid-sized case (`variance.tsv`) establishes
the noise floor for every metric; see [Noise](#noise).

**One caveat about the environment.** A 25-hour-old `agda --interaction`
process (the author's Emacs session) was resident throughout, holding
**933 MB**. It is single-threaded and idle, so it does not perturb the
measured process's own RSS, but it does consume RAM. It is also a datum in its
own right — see [The interactive session](#the-interactive-session).

## The input ladder

A growth curve needs an input size that means something. Listing unrelated
files does not: Agda's cost is dominated by the *dependency cone* it has to
elaborate and hold in the signature, not by the file you name on the command
line.

So the ladder is a **nested chain of cones** in the [Cubical
library](https://github.com/agda/cubical) (commit `92166033`, `cubical-0.9`,
1192 modules). Each rung is a module that lies in the cone of the next rung, so
cone(rung *i*) ⊊ cone(rung *i*+1) and "input size" is monotone by construction.
Cone sizes are computed by static import analysis
([`ladder-cubical.tsv`](data/large/ladder-cubical.tsv)); `cone_sigs` counts
top-level `name :` type signatures in the cone, a rough proxy for the number of
definitions that end up in the signature.

| # | module | cone modules | cone lines | cone sigs |
|--:|---|--:|--:|--:|
| 1 | `Cubical.Core.Primitives` | 1 | 209 | 6 |
| 2 | `Cubical.Core.Glue` | 2 | 347 | 8 |
| 3 | `Cubical.Foundations.Prelude` | 2 | 866 | 81 |
| 4 | `Cubical.Foundations.Function` | 3 | 1042 | 101 |
| 5 | `Cubical.Functions.Fixpoint` | 5 | 1617 | 151 |
| 6 | `Cubical.Data.List.Base` | 22 | 3000 | 299 |
| 7 | `Cubical.Data.Sigma` | 32 | 5057 | 515 |
| 8 | `Cubical.HITs.Nullification` | 57 | 8662 | 872 |
| 9 | `Cubical.Tactics.NatSolver` | 93 | 14659 | 1409 |
| 10 | `Cubical.Algebra.Group.ZAction` | 153 | 25268 | 2005 |
| 11 | `Cubical.ZCohomology.RingStructure.CohomologyRing` | 239 | 42799 | 2741 |
| 12 | `Cubical.Papers.CohomologyRings` | 359 | 73408 | 3389 |

Rung 12 is the largest cone in the library. Two other developments are used
for the heavy cases: `cubical-categorical-logic` (459 top-level modules on top
of Cubical), and synthetic families where the input size is known exactly.

Two libraries were considered and rejected:

* **agda-stdlib** (`v1.7-729-g3b9f62b27`, `standard-library-2.2`) does **not
  type-check with Agda 2.9.0** — it fails in
  `Relation/Nullary/Recomputable.agda:48` with `[VariableIsIrrelevant]`. Nothing
  downstream of that is measurable with this binary, so stdlib is out.
* `agda/benchmark` was read first, as instructed. Its `Makefile` already does
  the right thing — `+RTS -s` per case, `--ignore-interfaces`, one log per run —
  and this script follows it (machine-readable `-t` instead of `-s`). Its
  *cases*, though, are 15-line micro-benchmarks with no dependency cone, so they
  measure the same floor `BASELINE.md` already measured. Two of them
  (`LateMetaVariableInstantiation`, and the normal-form blow-up idea behind
  `Ids`/`SlowOccurrences`) are reused here, parameterised by size.

## The interactive session

Before any benchmark: the single most representative number on this machine was
not produced by the harness at all. It is the Emacs `agda --interaction`
process that had been open for 25 hours on `cubical-categorical-logic`:

```
$ vmmap --summary 80731
Physical footprint:         933.6M
Physical footprint (peak):  933.6M
  VM_ALLOCATE  (dirty)      919.0M      # the GHC heap
  __TEXT       (resident)   127.9M      # clean, from the 358 MB executable
  __LINKEDIT   (resident)   252.8M      # clean
  TOTAL, minus reserved VM    3.1G  region size, 448.2M clean + 932.6M dirty
```

Three things to take from it, all of which the rest of this document confirms
in controlled conditions:

1. **Peak equals current.** GHC's heap grew to 919 MB and never gave any of it
   back; `phys_footprint (peak) == phys_footprint`. An interactive session is a
   ratchet.
2. **~380 MB of the resident set is the executable**, not data. That is the
   floor `BASELINE.md` measured, seen from the other side.
3. Nearly a gigabyte to hold one library's signature open in an editor, on a
   16 GB machine, is what "Agda runs out of memory" looks like in practice: not
   a crash, but four such sessions and the machine is swapping.

## Where the memory goes: the structural argument

The measurements below give the *sizes*; the Haskell sources give the *shapes*.
Both matter for the Rust design, so the reference points are recorded here.

**`Agda.TypeChecking.Monad.Base.Interface`** (`src/full/Agda/TypeChecking/Monad/Base.hs:1520`)
has 24 fields, and `instance EmbPrj Interface` serialises all of them. Two are
worth calling out:

* `iSource :: TL.Text` — **every interface carries the complete source text of
  its module**, kept "so that the HTML and LaTeX backends can generate their
  output without having to re-read the (possibly out of date) source code". For
  a cone of 359 modules that is the entire library's source, resident, for a
  feature almost no run uses.
* `iInsideScope :: ScopeInfo` and `iScope :: Map ModuleName Scope` — the full
  scope, retained for interactive use.

**`Definition`** (`Base.hs:2557`) is a 20-field record, of which exactly two
fields (`defLanguage`, `defMightContainMetas`) are strict. Everything else is a
boxed pointer to a possibly-unevaluated thunk. On a 64-bit GHC that is a
minimum of 21 words = **168 bytes of header and pointers per definition before
any content**, plus per-definition `[Polarity]`, `[Occurrence]`,
`[Maybe Name]`, `[LocalDisplayForm]` cons-lists (24 bytes per cell plus a boxed
element) and a `Set QName` (`defMatchable`), which is a balanced tree of 5-word
nodes even when it is empty-ish.

This is exactly the pattern PORTING.md's representation defaults are aimed at:
4-byte arena indices instead of 8-byte pointers, bitpacked flags instead of
sixteen separate boxed `Bool`s, `SmallVec` instead of cons-lists, interned
`Symbol` instead of `QName` chains. The measured *bytes per definition* below
is the number to hold that design to.

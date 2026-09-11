# Benchmarks: the three-way scoreboard

Implements the measurement methodology of `docs/TYPECHECKER-DESIGN.md` §6.2.
Harness: `crates/bench` (`ragda-bench`), drivers: `scripts/bench-frontend.sh`,
`scripts/bench-agda.sh`, `scripts/bench-cubical-full.sh`. Raw JSON, including
the 10 Hz RSS curves, is in `crates/bench/baseline/`.

Two questions are asked of every workload, in this order:

1. **which system has the smallest peak RSS?**
2. **which system is fastest?**

Memory comes first deliberately. The failure mode this port exists to fix is
not slowness — it is that `cubical.agda-lib`'s own build declares
`+RTS -M32G`, and a 32 GB declaration on a 32 GB machine is a development
environment that falls over.

---

## 0. Read this before reading any number below

Two of the three subjects type check. They do not type check the same
libraries — see §1.1, which is the most consequential result here.

* **`agda` 2.9.0** — nix build on `$PATH`, measured end to end.
* **`mikan` 2.9.0-3cfbd4e** — built during this session, measured end to end.
  Same GHC optimisation flags as the reference `agda` (§8), so the comparison
  is fair. These are, as far as anyone has established, the first end-to-end
  Mikan-vs-Agda measurements that exist.
* **`ragda`** — **has no type checker.** It lexes and parses, and stops. Its
  rows are labelled with a depth class (`front-end:parse`) and the harness
  *refuses* to declare it the winner of anything against a full type check,
  even though its numbers are three orders of magnitude smaller.

The mechanism for that refusal is described in §4; it is the single most
important thing in the harness. A 7 MB parser next to a 9 GB type checker is
not a 1000x win, it is two different programs doing two different amounts of
work, and a table that implies otherwise would be worse than no table.

§4 also covers the subtler half of the problem: the harness does not take
ragda's word for how far it got. A default `ragda` run prints
`unimplemented: typecheck`, whose contract implies scope checking succeeded —
but `pipeline.rs` walks past the scope checker without running it. So the
depth is **verified by probing which dumps the binary can actually produce**
(`--dump-ast`/`--dump-cst`/`--dump-tokens`) and the marker's claim is clamped
to that evidence. Today that yields `front-end:parse`, one stage shallower
than ragda's own message suggests.

---

## 1. Scoreboard

Peak RSS first, then wall clock, then the depth tag when it is not
`full-check`. Generated with `ragda-bench merge`; see §6 for the commands.

<!-- SCOREBOARD -->

### 1.1 The finding that reorganises the whole comparison

**At library scale, `agda` 2.9.0 and `mikan` have no workload in common.**

| workload | `agda` 2.9.0 | `mikan` 2.9.0-3cfbd4e | `ragda` |
|---|---|---|---|
| `cubical` (1192) | checks it (until the heap runs out, §1.2) | **rejects it** in 6.5 s — `Cubical.Reflection.Base:30` `[NoParseForLHS]`: Mikan deleted **modalities**, and that module matches on `R.modality R.relevant R.quantity-ω` | lexes + parses it |
| `agda-stdlib` (1221) | **rejects it** in 10 s — `Relation/Nullary/Recomputable.agda:48` `[VariableIsIrrelevant]` (a 2.7-era checkout) | **rejects it** in 0.4 s — `Data/Irrelevant.agda:30` `[ParseError]`: Mikan deleted **irrelevance**, so `.A` does not parse | lexes + parses it |
| `cubical-categorical-logic` (472) | checks it | **rejects it** in 15 ms — `[OptionError]`: "Option `--guarded` has been removed because Mikan does not support guarded type theory" (the library's `.agda-lib` asks for `--guarded` and `--rewriting`) | lexes + parses it |
| `grammars-and-semantic-actions` (389) | checks it | **rejects it** in 31 ms — the same `--guarded` `[OptionError]` | lexes + parses it |
| `1lab` (762) | **rejects it** in 0.16 s — `Prim/Type.lagda.md:13` `[NotInScope]`: `Typeω`, which is Mikan's (and Agda master's) spelling of `Setω` | **checks it** — 1889 module-checks deep in 2 minutes | lexes + parses 757 of 762 |
| `cubical-core` (2 modules) | checks it | checks it | lexes + parses it |

So of the five real-world workloads, `mikan` can check exactly one — the one
`agda` cannot — and it is knocked out of the other four by its own deletions:
modalities, irrelevance, and guarded type theory. Three of those four
rejections take under a second, which is why they were easy to miss: they look
like harness bugs and are not.

The `Cubical.Reflection.Base` rejection is not incidental either: that module
is imported by `Cubical.Foundations.Path` and `Cubical.Foundations.Univalence`,
i.e. by almost everything, so `mikan` cannot even check
`Cubical/Foundations/HLevels.agda` (it fails there in 8.3 s at 523 MiB).

Consequences for anyone reading a scoreboard:

* The only *apples-to-apples* Agda-vs-Mikan cell available today is
  `cubical-core`, and it is small enough to be startup-dominated.
* A big three-way table is therefore not on offer from the reference
  implementations, whatever a harness does. This is a dialect-compatibility
  fact, and it is exactly the case that `TYPECHECKER-DESIGN.md` §7's
  compile-time dialect flag is designed to make a *ragda* non-issue: one
  binary, both dialects, same measurement.
* It also makes `--dialect` support a benchmark requirement and not just a
  conformance one: without it, ragda inherits the same "can't measure the
  other library" problem.

---

### 1.2 The whole-library Cubical run: reference Agda runs out of heap

This is the measurement the project exists for, and it has a clean answer.

```
agda --build-library -j1 --ignore-interfaces --no-write-interfaces \
     +RTS -s… -M9216M -RTS          # inside MemoryMax=10G, MemorySwapMax=0
```

| | |
|---|---|
| outcome | **`agda: Heap exhausted; Current maximum heap size is 9663676416 bytes (9216 MB).`** |
| modules checked before dying | **686 of 1192** (58%) |
| wall clock to that point | 19 min 38 s |
| peak RSS | **9.69 GiB** |
| `maximum residency` (30 samples) | 8.59 GiB |
| `total memory in use` | 9.14 GiB |
| headroom ratio | 1.06x |
| bytes allocated | 316 GB |
| GC | Gen 0: 76019 collections, 27.7 s. **Gen 1: 30 collections, 160 s, max pause 15.5 s** |
| productivity | 84.0% |

Three things follow.

1. **Cubical's `-M32G` declaration is not paranoia.** 9 GiB does not get you
   through 58% of a cold check. The library's own build file is documenting a
   real requirement, on a machine that has 32 GB in total.
2. **Near the ceiling, the copying collector stops buying headroom and starts
   buying pauses.** The 2.40x headroom ratio measured on the subset (§2.1)
   collapses to 1.06x here — GHC has no room left — and the price appears as
   a 15.5-second maximum GC pause and 160 s of Gen-1 collection in a 19-minute
   run. Both numbers are *worse* than the memory figure for an interactive
   user.
3. **This is the shape of failure an arena is meant to remove**, not merely to
   shrink: the §1.5 two-tier design's promise is that scratch allocation is
   bump-and-truncate, so a deep elaboration cannot ratchet the live set for the
   rest of the build.

A complete cold run therefore needs more than 9 GiB and more than 35 minutes;
getting the exact figures needs either a bigger cap than the safety rules allow
here or a smarter measurement (e.g. per-directory slices). The bounded result
above is the honest statement of what was measured.

### 1.3 What `ragda` can honestly be measured doing today

`ragda` reads a file, runs the literate preprocessor, lexes, parses to a
concrete syntax tree — and then stops:

```
$ ragda ~/cubical/Cubical/Core/Primitives.agda
ragda: unimplemented: typecheck: there is no type checker yet (agda_tc; see docs/TYPECHECKER-DESIGN.md)
$ echo $?
86
```

That message names `typecheck`, but the harness reports
**`front-end:parse`**, because `--dump-ast` (scope checking) is unimplemented
and so the probe refuses to credit the stage (§4). The sweeps below are
therefore *not* a type check and are not comparable with any `agda` or `mikan`
row. What they do measure is real: literate preprocessing, lexing and parsing
over every source file of each workload, one process per file.

Three passes per workload: no dump (deepest verified pipeline), `--dump-tokens`
(countable lexer output), `--dump-cst` (lex + parse; `exit 0` here means
"ragda parsed this file").

<!-- FRONTEND -->

Two things in that table are worth more than the raw numbers:

* **Coverage.** `--dump-cst` exits 0 on **389 of 389** files of
  `grammars-and-semantic-actions` and **757 of 762** of 1lab — a library
  reference `agda` 2.9.0 cannot get three modules into, and which is 708
  literate-markdown files. Of the five 1lab failures one is
  `support/shake/LICENSE.agda`, which is a licence text with an `.agda`
  extension and *should* fail; the other four
  (`Cat/Univalent`, `Data/Nat/Prime`, `Homotopy/Space/Circle/Properties`,
  `Homotopy/Space/Sphere/Properties`) are real parser gaps, and are the most
  useful output of this exercise for whoever owns the parser.
* **Footprint.** Peak RSS per file is 3-8 MB, against 114 MB for `agda` on a
  nine-line module and 33 MB for `agda --version` alone. Note that the parser
  is given a **256 MB stack** (it needs it for upstream's own
  2500-deep-parenthesis regression tests, which SIGABRT at Linux's 8 MB main
  thread limit); that stack is *reserved, not committed*, and the numbers here
  confirm it — a harness that reported ~256 MB would be measuring virtual
  size, not resident. This is a *front-end* comparison and the harness will
  not let it be presented as anything else, but it is the right order of
  magnitude to be encouraging about §1.2's arena arithmetic.

## 2. Metrics

§6.2 asks for peak RSS, a 10 Hz curve, and — for Haskell subjects — both of
GHC's memory figures, reported separately. The harness records four memory
numbers per run because they measure different things:

| JSON field | source | what it includes |
|---|---|---|
| `peak_rss_bytes` | GNU `time -f %M` (`ru_maxrss`) | **the headline.** High-water resident set of the measured process. |
| `sampled_vmhwm_bytes` | `max` of `/proc/<pid>/VmHWM` | the kernel's own high-water mark; a cross-check, and the fallback if GNU `time` is missing. |
| `sampled_rss_curve` | `/proc/<pid>/VmRSS` summed over the cgroup's pids, at 10 Hz | the curve §6.2 asks for. A sampled **lower bound** on the peak — never reported as the peak. |
| `cgroup_peak_bytes` | the run's cgroup `memory.peak` | the whole cgroup, **page cache included**. Larger than `%M` for a workload that reads 1200 files. It is what the cap enforces, so it is what explains a kill. |

For Haskell subjects `+RTS -s<file>` is scraped for both numbers §6.2 wants
kept apart:

* `max_residency_bytes` — live heap after a major GC. This is what a future
  ragda **arena size** should be compared against: the *representation* win.
* `total_memory_in_use_bytes` — arena size including copying-collector
  headroom and fragmentation. This is what ragda's **peak RSS** should be
  compared against: the win a *user* feels.
* `headroom_ratio` = the second over the first, reported rather than assumed.
  §1.1 of the design doc predicts ~2x.

Upstream's own harness (`benchmark/Benchmark.hs`) scrapes only `total memory in
use`; adding `maximum residency` is the two-line change §6.2 recommends, and
`crates/bench/src/measure.rs::parse_rts_stats` does both.

### 2.1 The GC headroom factor, measured

§1.1 of the design doc asserts that GHC's copying collector needs roughly 2x
the live heap as headroom, and builds the "~5-6x cheaper in RSS terms"
argument on top of it. On the `cubical-subset` cold run (118 modules of
Cubical, `agda` 2.9.0) that assertion holds and is slightly conservative:

| | bytes | |
|---|---|---|
| `bytes allocated in the heap` | 77,417,117,024 | total churn, not a footprint |
| `maximum residency` (19 samples) | 1,548,025,544 | **1.44 GiB** live heap — the number a ragda arena must beat |
| `total memory in use` | 3547 MiB | **3.46 GiB** — arena + headroom + fragmentation |
| **headroom ratio** | | **2.40x** |
| peak RSS (`ru_maxrss`) | 3.57 GiB | `total memory in use` + binary, stacks, page cache in the RSS |
| productivity | 95.6% | GC cost 10.3 s of 237 s total |

So for this workload the two wins §6.2 asks to be kept apart differ by 2.4x,
and reporting only one of them would misstate the target by that factor. The
representation target is 1.44 GiB; the user-felt target is 3.57 GiB.

**But the ratio is not a constant, and that matters.** On the whole-library run
(§1.2), where `-M9216M` leaves the collector no slack, the same ratio is
**1.06x**: GHC gives up its headroom and pays in pause time instead
(15.5 s maximum pause, 160 s of Gen-1 collection). So "2x headroom" is what a
comfortable run costs; a run near its ceiling converts that 2x into latency.
Both failure modes are things an arena removes rather than shrinks, and both
have to be quoted with the run they came from.

### 2.2 The curve, and why §6.2 asks for it

§6.2 wants the 10 Hz curve because "the shape tells you whether the cost is
imports, scope checking or elaboration". Sampled every 24 s from the same
`cubical-subset` run (2387 samples in the JSON):

```
   0.0s       7 MiB
  24.0s     593 MiB
  48.1s     910 MiB
  72.1s    1436 MiB
  96.2s    1466 MiB
 120.2s    2297 MiB
 144.2s    2298 MiB
 168.3s    3334 MiB
 192.3s    3660 MiB
 216.3s    3660 MiB
```

The shape is a **staircase that never comes down**: flat stretches while a
heavy module elaborates, a step up when the next one's signature is retained,
and no reclaim anywhere. It is not a sawtooth, so this is not GC pressure that
a bigger nursery would absorb — it is live data accumulating with the number of
modules checked, which is exactly the growth §1.10 (interface/signature size)
is about. A cold whole-library run therefore cannot be extrapolated from a
small one by CPU time alone; memory grows with modules, not with seconds.

The whole-library run (§1.2) has the same shape, and then a second act
(sampled every 120 s from its 11,766 samples):

```
   0.0s       7 MiB
 120.2s    2428 MiB
 240.4s    4018 MiB
 360.5s    6467 MiB
 480.7s    8822 MiB
 600.9s    8823 MiB      <- pinned against -M9216M
 721.0s    8823 MiB
 841.2s    8823 MiB
 961.4s    9470 MiB
1081.5s    9745 MiB      <- heap exhausted at 1178 s
```

Eight minutes of climbing, then six minutes flat against the ceiling while the
collector fights for room (this is where the 15-second pauses live), then a
final creep and death. An RSS curve is the only view in which that middle
plateau is visible at all: the summary numbers show a peak, and the *staircase
then stall* is what actually tells you the run was doomed at minute eight.

### Timing

`wall_ms` is harness-observed (includes `systemd-run` scope setup and GNU
`time`'s fork); `child_wall_ms` is GNU `time`'s `%e`, the subject's own
lifetime. A per-file sweep prefers `child_wall_ms` — *unless* it has
underflowed: `%e` is printed with 10 ms resolution, so 389 runs of a 3 ms
lexer sum to "10 ms" rather than 1.1 s, and when the child sum is under half
the observed sum the observed sum is used instead. The waiter itself polls with
exponential backoff from 1 ms, because a fixed 50 ms poll quantises a 4 ms
lexer run to 50 ms and turns a 4-second sweep into a 60-second one.

### Machine conditions

Every run records `loadavg_1min`, `MemAvailable` before and after, and how many
*other* `agda`/`mikan` processes were running. This box is shared with other
agents; at several points during these measurements another agent was running
the Agda test suite. That does not move peak RSS, but it does move wall clock,
and a number you cannot tell apart from a quiet-machine number is a number you
cannot defend.

---

## 3. Safety: the cap

32 GB of RAM, and Cubical declares `-M32G`. Every reference-Agda run is
therefore executed inside a hard cgroup cap, applied by the harness itself:

```
systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0 --quiet \
  -- /run/current-system/sw/bin/time -f '…' -o RUSAGE \
     agda --build-library -j1 --ignore-interfaces --no-write-interfaces \
          +RTS -sSTATS -M9216M -RTS
```

* `ragda-bench` **refuses** `--cap` above 12 GiB. It is not a tunable.
* Runs are strictly sequential. Never two capped Agda runs at once.
* A run that exceeds the cap is killed inside its own cgroup (`memory.events`
  `oom_kill` is read *during* the run, because `--collect` removes the scope
  directory moments after the last process exits). It is recorded as
  `status: oom-killed` — a result, not an error. "Killed at 10 GiB" is
  publishable.
* `MemorySwapMax=0`: a swapping 10 GiB Agda run makes the wall clock
  meaningless and the machine unusable.
* `+RTS -M` is set to the workload's **declared** ceiling when it fits under
  the cap (stdlib's `-M4.0G` does), and otherwise to 90% of the cap
  (`-M9216M`). Cubical's declared `-M32G` cannot be honoured under a 10 GiB
  cap, so GHC is told 9 GiB and will either GC harder or die with a heap
  overflow — which is a *cleaner* data point than a SIGKILL, because it says
  "needs more than 9 GiB" in words. That is exactly how the whole-library run
  ended (§1.2), and it is why the cgroup cap never had to fire on it: the
  clamped `-M` is the inner fence, the cgroup is the outer one.

The harness verifies all of this before it is trusted:

```
$ ragda-bench selftest
ok   GNU time at /run/current-system/sw/bin/time
ok   512 MiB balloon measured at 514 MiB (gnu_time_ru_maxrss)
ok   RSS curve has 14 samples
ok   cgroup memory.peak readable
ok   the cap bites: 2 GiB under a 512 MiB cap -> exit None, oom_kill=1
selftest: all checks passed
```

> **NixOS trap, worth stating in bold: there is no `/usr/bin/time` on this
> machine.** GNU `time` is at `/run/current-system/sw/bin/time`.
> `crates/conformance/src/measure.rs` hard-codes `/usr/bin/time` and therefore
> silently reports every RSS and CPU number as unavailable here. `ragda-bench`
> probes `$RAGDA_BENCH_TIME`, the NixOS system profile, `/usr/bin/time`,
> `/usr/bin/gtime`, `/bin/time`, then every `time`/`gtime` on `$PATH`, and
> *executes* each candidate before accepting it — using its own `__nop`
> subcommand as the probe payload, because `/bin/true` does not exist here
> either.

---

## 4. Depth: how the harness stays honest

Every result carries a **depth**, and results are only ever compared within one
depth class:

| depth class | meaning |
|---|---|
| `full-check` | type checked. The only class comparable with reference Agda. |
| `front-end:lex` | tokenised every file and stopped (e.g. under `--dump-tokens`). |
| `front-end:parse` / `front-end:scope-check` | reached that stage and stopped. |
| `front-end:stops-at-<stage>` | nothing of the pipeline ran: `<stage>` is missing and it is at or before lexing. |

Three properties follow, and all three are enforced by code rather than by
authorial care (`crates/bench/src/report.rs`, tests included):

1. **A shallower result cannot win.** `winner_by` keeps only the *deepest*
   class present for a workload; everything shallower is excluded. With `agda`
   at `full-check` and `ragda` at `front-end:parse`, both winner columns read
   `agda — sole full-check result, not a comparison`. The unit test that
   asserts this is called
   `a_front_end_run_never_wins_against_a_type_check`, and it uses the real
   numbers from this document: a 600x wall-clock "win" and a 100x "memory win"
   for a run that did no type checking.
2. **The depth is read off the subject, not asserted by the harness — and
   then checked against evidence.** `ragda` prints one line on stderr,
   `ragda: unimplemented: <stage>: …`, a documented contract in
   `crates/agda-cli/src/pipeline.rs`, and `Depth::from_ragda_output` parses it.
   The label relabelled itself twice during this one session with no edit to
   the harness: `front-end:stops-at-lex` (the lexer would not build) →
   `front-end:lex` (lexer merged, parser missing) → `front-end:parse` (parser
   merged). When the type checker lands it becomes `full-check` and ragda's
   rows enter the same table as Agda's, still with no edit here. That is the
   "becomes apples-to-apples automatically" requirement, implemented rather
   than promised.

   The claim is nevertheless *clamped to evidence*, because the marker's
   contract can overstate. A default run today reports
   `unimplemented: typecheck`, which implies scope checking happened; in fact
   `pipeline.rs` falls through the scope-check stage without scope checking
   (it reports `scope-check` only when `--dump-ast` asks for abstract syntax).
   So `probe_ceiling` asks the binary for `--dump-ast`, then `--dump-cst`,
   then `--dump-tokens`, and takes the deepest dump that exits 0 as the
   ceiling: a stage that is silently skipped cannot produce its dump, so it
   cannot pass the probe. `min(claim, evidence)` is what gets reported —
   `front-end:parse`, not `front-end:stops-at-typecheck`.
3. **The regression gate refuses to compare across depths.** `ragda-bench
   compare` reports `depth changed X -> Y; not comparable, baseline must be
   re-taken` instead of celebrating a "40x improvement" that is really a
   changed measurement.

Two smaller honesty devices:

* A per-file sweep's aggregate is a **sum** of wall clocks and a **max** of
  per-file peaks, over one process per file. That is not the same shape of
  number as one whole-library process's peak, and the JSON field names
  (`max_per_file_peak_rss_bytes`, `aggregation`) say so.
* An unbuilt subject is `not built`, never omitted.

---

## 5. Workloads, and which of them the reference Agda can even check

Counts are the harness's own census, which excludes `.claude/` (agent scratch),
`_build/`, and — this cost two wrong numbers before it was fixed — **symlinked
directories**: `grammars-and-semantic-actions/src` and
`cubical-categorical-logic` each contain a Nix `result` symlink into
`/nix/store` holding a second copy of the library, which inflated them to 654
and 944 files. `find` does not follow symlinks; `Path::is_dir` does.

| # | workload | files | lines | declared `-M` | checkable by `agda` 2.9.0? |
|---|---|---|---|---|---|
| 1 | `agda-stdlib` | 1221 `.agda` (1143 under `src/`) | 147k | `-M4.0G -H3.5G` | **No.** See below. |
| 2 | `cubical` | 1192 `.agda` | 197k | **`-M32G`** | Yes. |
| 3 | `cubical-categorical-logic` | 472 `.agda` | 62k | `-M16G` | Yes. |
| 4 | `grammars-and-semantic-actions` | 389 `.agda` | 50k | none | Yes (depends on 2 **and** 3). |
| 5 | `1lab` | 708 `.lagda.md` + 54 `.agda` | 188k | none | **No.** See below. |

Calibration workloads, added because the safety rules require proving the
toolchain before committing 10 GiB and an hour: `cubical-core`
(`Cubical/Core/Glue.agda`, 2 modules) and `cubical-subset` (a generated entry
module importing the 37 `Cubical/Foundations` modules, which pulls in ~90
modules transitively).

### Two workloads the installed Agda cannot check, and four `mikan` cannot

`mikan`'s exclusions are listed in §1.1 and all follow from deletions it made
deliberately (modalities, irrelevance, guarded type theory, rewriting). The
`agda` side has two:

These are findings, not harness failures, and both are recorded in the JSON as
`status: failed` with the subject's own error in `output_tail`.

* **`agda-stdlib` is version-incompatible.** The checkout is 2.3-dev and its
  CHANGELOG says "tested using Agda 2.7.0 and 2.7.0.1". Under `agda` 2.9.0 it
  fails in `src/Relation/Nullary/Recomputable.agda:48.43-44` with
  `[VariableIsIrrelevant]`. So §6.2's workload 1 — the standard cold-check
  baseline — **cannot be run on this machine as it stands**; it needs a stdlib
  version matched to 2.9.0. (Note also that `doc/Everything.agda` *now* exists:
  another agent generated it during this session, which is why the census reads
  1221 rather than the 1219 in the task brief.)
* **`1lab` requires a post-rename Agda.** `src/Prim/Type.lagda.md:13` has
  `{-# BUILTIN TYPEOMEGA Typeω #-}` and 2.9.0 answers
  `Not in scope: Typeω … (did you mean 'Type'?)`. `Setω` → `Typeω` is exactly
  the rename listed as a **Mikan** divergence in `TYPECHECKER-DESIGN.md` §7.
  1lab is therefore a *mikan* workload, and measuring it confirmed that
  (§1.1): `mikan` walks straight past `Prim.Type` and keeps going, while
  `agda` is the column that reads "cannot check this".

### "Warm" is quantitative

`interfaces_present` in the JSON counts `_build/2.9.0/**/*.agdai`: Cubical has
285 of 1192, `cubical-categorical-logic` 569, `grammars-and-semantic-actions`
415. A warm run here is *partially* warm and the number says how much. Warm
mode passes `--no-write-interfaces` — it reads what exists and writes nothing,
because these are the user's research checkouts and a benchmark that leaves
100 MB of `_build` behind in them is a benchmark that gets run once.

---

## 6. Exact commands

```sh
# Build the harness (standalone crate: not a workspace member, so it builds
# even while agda-syntax does not).
CARGO_BUILD_JOBS=2 cargo build --release --manifest-path crates/bench/Cargo.toml

# Prove the measurement path before trusting a number.
crates/bench/target/release/ragda-bench selftest

# Inventory.
crates/bench/target/release/ragda-bench list

# Front end (ragda), all workloads, three passes each. Cheap, no cgroup scope.
./scripts/bench-frontend.sh

# Reference Agda, cheapest first, strictly sequential, every run capped.
./scripts/bench-agda.sh

# The mikan column. With no argument it records "not built" per workload
# instead of dropping the column.
./scripts/bench-mikan.sh \
  /home/steven/mikan/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan

# Who can check what (§1.1). Fast failures, each one still capped.
./scripts/bench-dialect-matrix.sh

# The whole-library Cubical run, separately, because it is the one that can
# take an hour and hit the cap. Refuses to start if another agda is running.
RAGDA_BENCH_TIMEOUT=7200 ./scripts/bench-cubical-full.sh

# Merge per-run JSON into one three-column scoreboard and print both tables.
./scripts/bench-scoreboard.sh

# Regression gate (5% peak RSS, 15% wall; refuses to compare across depths).
crates/bench/target/release/ragda-bench compare \
  --baseline crates/bench/baseline/scoreboard.json --current /tmp/new.json
```

A single cell, by hand:

```sh
crates/bench/target/release/ragda-bench run \
  --workload cubical --subject agda --mode cold \
  --cap 10G --timeout 7200 --out /tmp/cubical.json
```

---

## 7. The §6.2 self-reported counters, and the number that decides §1.4

§6.2 asks every run to emit JSON counters: persistent nodes allocated/live,
scratch high-water, slab sizes, `whnf_cache`/`conv_cache` hit rates, metas
created/solved — and the **intern table hit rate**, which is the number that
decides whether §1.4 (hash-consing the persistent tier) was worth building on.
The design doc's own threshold: *below ~30% on Cubical, revisit §1.4.*

The fields exist in the scoreboard schema **now**, as `counters`, and are
currently `null` with:

```json
"unavailable_reason": "ragda emits no §6.2 counters yet: no term arena, no
  intern table, so no intern hit rate. The harness passes --stats-json and
  ingests them the moment the binary accepts the flag."
```

The harness probes `ragda --help` for `--stats-json`; when the flag appears it
passes it and deserialises the file straight into `counters`. So the intern hit
rate gets measured on the first Cubical run after the arena lands, rather than
after a month of building on an unvalidated assumption. **Nothing in this
document reports an intern hit rate, because there is no intern table.**

---

## 8. The `mikan` column

`mikan` was built during this session and is measured here:

```
/home/steven/mikan/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan
mikan --version  ->  Agda version 2.9.0-3cfbd4e
```

**The comparison is fair, and here is why.** Both binaries are GHC builds of
the same lineage with the same optimisation flags:

| | cabal flags |
|---|---|
| `agda` 2.9.0 (nix, on `$PATH`) | `enable-cluster-counting`, `optimise-heavily`, `debug` |
| `mikan` 2.9.0-3cfbd4e | `optimise-heavily`, `debug` |

The only difference is `enable-cluster-counting`, which needs libicu and
affects the LaTeX backend's grapheme-cluster width calculation only. It costs
nothing in type checking. Neither binary is advantaged. Both are driven with
identical arguments, including `-j1`, so that upstream Agda 2.9.0's
`--parallel` — which Mikan's CHANGELOG claims as its own "~3x" — cannot be
credited to anyone by accident.

> There is a second Agda at `~/agda/dist-newstyle`, built `-f-optimise-heavily`
> for use as a conformance oracle. **It must never be used for timing.** Every
> number here comes from the nix `agda` on `$PATH`.

As far as anyone has established, the numbers in §1 are **the first end-to-end
Mikan-vs-Agda measurements that exist**. A parallel investigation found no
end-to-end benchmark anywhere in `~/mikan`, attributed only ~20-25% of Mikan's
claimed speed advantage to identified commits, and traced its largest
advertised win to upstream. A `hyperfine` run on a tiny warm-cache input
(mikan 19.7 ms vs agda 63.2 ms) was recorded elsewhere as evidence-of-life and
should be read that way here too: it is startup-dominated and says nothing
about Cubical.

`1lab` is the workload where the mikan column says something no other column
can: `agda` 2.9.0 cannot check it at all (§5).

---

## 9. Known limitations

* **Wall clock is noisy.** Shared machine; see `machine` in each result. Peak
  RSS is robust to this, which is another reason it is the headline.
* **The sampled curve is a lower bound**, by construction. The peak comes from
  `ru_maxrss`.
* **`cgroup_peak_bytes` includes page cache.** Useful for explaining a kill,
  not comparable with `%M`.
* **One sample per cell.** No repeats, no medians: a cold Cubical run costs too
  much wall clock to repeat casually. The 5%/15% gate is calibrated for
  single-sample noise on this box, not for publication-grade error bars.
* **Some runs are deliberately bounded.** Where a complete run costs an hour
  and the question is "how much RSS for how many modules", the harness is given
  a timeout and the result is recorded as `timed-out` with the module count in
  the log. Those rows are *not* completions and the winner columns ignore them
  (`Outcome::eligible` requires `status: ok`). Every bounded run is called out
  as such in §1.
* **`ragda` sweeps are one process per file** and therefore pay ~1-2 ms of
  `fork`+`exec` per file, which is included in the wall clock. That is the
  honest cost of *running ragda over a library today*, since it has no
  whole-library driver; it is not a claim about the lexer's intrinsic speed.

---

## 10. What to measure next, in order

1. **Finish the cold Cubical run.** It needs ~90 minutes and a quiet machine;
   the bounded run in §1.2 tells you the RSS trajectory but not the total.
   Run it with `RAGDA_BENCH_TIMEOUT=7200` and nothing else competing.
2. **The warm re-check** (§6.2's workload 4): touch one leaf module with
   interfaces present. This isolates interface-loading RSS from checking RSS
   and is the single biggest lever for interactive use. It needs a complete
   `_build` first, which means letting one library build to completion *with*
   interface writing — a deliberate decision, since it writes ~100 MB into the
   user's checkout.
3. **`agda/benchmark`'s micro suite and `benchmark/Create` import scaling**
   (§6.2 workloads 5 and 6). Cheap, already wired to `+RTS -s`, and workload 6
   has a non-Agda GHC control group.
4. **The synthetic sharing stress** (§6.2 workload 7): the case where
   hash-consing should show 10-100x. Needs a ragda type checker to be
   meaningful, but the Agda-side number can be taken now.
5. **A stdlib matched to 2.9.0**, so §6.2's workload 1 becomes runnable at all.
* **`--no-write-interfaces` changes the workload slightly**: cold runs do not
  pay serialisation cost. That is deliberate (it isolates checking RSS and
  keeps the user's checkouts clean) and it means these numbers are *not*
  directly comparable to a `make`-driven build that writes 100 MB of `.agdai`.

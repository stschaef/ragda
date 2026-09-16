# Benchmarks — 2026-09-11

Three subjects — `agda` 2.9.0, `mikan` 2.9.0-3cfbd4e, `ragda` — measured for
**peak resident memory first and wall clock second**, because the failure mode
this port exists to fix is not slowness: `cubical.agda-lib`'s own build declares
`+RTS -M32G`, and a 32 GB declaration on a 32 GB machine is a development
environment that falls over.

**Read §1 before quoting any number.** §1.2 is the only table here in which all
three systems demonstrably do the same work. Everything else is labelled with
what it does *not* cover, and most of it is not a comparison at all.

| | |
|---|---|
| `ragda` commit | `61d7ad8662d0a445db8614915d72f24a82aad5da` |
| workspace tests | 1863 passing, 0 failing, 13 ignored |
| `agda` | 2.9.0, nix, on `$PATH` (`/run/current-system/sw/bin/agda`) |
| `mikan` | `2.9.0-3cfbd4e`, `/home/steven/mikan/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan` |
| host | Linux 6.18.46, x86_64, 12 cores, 31 GiB. **Shared with four other agents**; load average 6.4 at the start of §1's run, peaking at 9.2. See §7. |
| GNU time | `/run/current-system/sw/bin/time`. **There is no `/usr/bin/time` on this host** and a hard-coded one silently zeroes an entire RSS column. |

Every figure below was taken after `61d7ad8`. **Nothing was carried forward.**
Measurements taken earlier the same day are void: until commit `85f34d9`,
`cargo tree -p agda-cli` listed only `agda-syntax` and `agda-utils`, so any
"ragda" number older than that was taken on a binary with **no type checker
linked into it**. Both this document and `docs/CONFORMANCE-BASELINE.md` were
rewritten rather than amended.

---

## 1. The like-for-like comparison

### 1.1 Why it took this long to have one

`agda` type checks. `ragda` does not, and — this is the part that matters —
`ragda` **cannot report success at all**. Its typecheck stage
(`crates/agda-cli/src/typecheck.rs`) has exactly two outcomes, `Error` (exit 42)
and `Unsupported` (exit 86), and no `Ok` arm, because
`Rules/{Decl,Def,Data,Record,LHS}` are not ported and every missing post-pass
(`checkSolvedMetas`, termination, positivity, coverage, confluence) is a member
of Agda's `errorWarnings`. So "ragda checked this file" is not yet a thing that
can be said, and any table putting a `ragda` wall clock beside an `agda` wall
clock over the same file is comparing two different amounts of work.

There is exactly one depth at which all three systems demonstrably do the *same*
work, and it exists because Agda ships a flag for it:

| subject | invocation | stops after |
|---|---|---|
| `agda` | `--only-scope-checking` | scope checking the module |
| `mikan` | `--only-scope-checking` | the same (same fork, same flag) |
| `ragda` | `--dump-ast` | lex, parse, scope check, print the abstract syntax |

and the comparison is restricted further, to the files on which **all three
exit 0**. No column is credited for a file another column rejected.

### 1.2 The table

Corpus: `~/agda/test/Succeed`, 1996 `.agda` files — independent single-module
regression tests, so "check the library" is not a question that can be asked of
them and one process per file is the only sensible shape. Driver:
`scripts/bench-likeforlike.sh`. One process per file, 120 s per-file timeout,
**every subject including `ragda`** inside one
`systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0`, one subject
at a time. Identical methodology in all three columns.

How far each subject gets on the corpus at all:

| subject | scope-checks | rejects |
|---|---:|---:|
| `agda` | **1993 / 1996** | 3 (exit 42) |
| `ragda` | 1528 / 1996 | 63 exit 42, 405 exit 86 (`unimplemented`) |
| `mikan` | 1355 / 1996 | 641 (exit 42) — see §1.4 |

**The like-for-like set is the 1143 files all three accept.**

| subject | total wall | total minus its own slowest file | median | p95 | max | peak RSS median | p95 | max |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `agda` 2.9.0 | 72.41 s | 71.58 s | 50 ms | 150 ms | 830 ms | 113.7 MiB | 122.0 MiB | **144.2 MiB** |
| `mikan` 2.9.0-3cfbd4e | **25.12 s** | **19.03 s** | 10 ms | 40 ms | 6090 ms | 61.3 MiB | 65.5 MiB | 4029.7 MiB |
| `ragda` | 70.72 s | 21.93 s | <10 ms | 30 ms | 48790 ms | **9.2 MiB** | **19.0 MiB** | 1817.2 MiB |

**Winners, stated explicitly:**

| question | winner | runners-up |
|---|---|---|
| fastest, total wall | **`mikan`** | `ragda` 2.82x, `agda` 2.88x |
| fastest, total excluding each subject's own worst file | **`mikan`** | `ragda` 1.15x, `agda` 3.76x |
| smallest peak RSS, **median** file | **`ragda`** | `mikan` 6.66x, `agda` 12.35x |
| smallest peak RSS, **worst** file | **`agda`** | `ragda` 12.60x, `mikan` 27.95x |

### 1.3 What those four rows actually say

They do not all say the same thing, and the disagreement is the result.

1. **`ragda`'s typical footprint is an order of magnitude smaller and its worst
   case is an order of magnitude larger.** 9.2 MiB at the median against
   `agda`'s 113.7 MiB is a 12.3x win; 1817 MiB at the maximum against `agda`'s
   144 MiB is a 12.6x loss. For a project whose stated purpose is to stop Agda
   running out of memory, **the second number is the one that matters**, and it
   currently points the wrong way. `agda`'s peak RSS over 1143 files spans
   113.7 to 144.2 MiB: flat and predictable. `ragda`'s spans 9.2 MiB to
   1817 MiB. A tail like that is the OOM failure mode in miniature — and §1.45
   is the same tail, two orders of magnitude further out.
2. **`ragda`'s total wall clock is one file.** 70.72 s total, 21.93 s without
   `Issue1108-2.agda`, which alone costs 48.79 s and which `agda` scope-checks
   in 0.20 s. A 244x gap on one input is a bug, not a measurement artefact. The
   mixfix parser is no longer the cubic one (§1.5), so this is downstream of the
   parser.
3. **`mikan` is genuinely fast here, and not by way of the exclusions**: it wins
   on the same 1143 files everyone else is measured on, by 2.8x on total wall
   and 3.8x with each subject's worst file removed, at roughly half `agda`'s
   median RSS. As far as this project has established, this is the first
   head-to-head Mikan-vs-Agda measurement on a corpus both accept.
4. **`mikan` also owns the single worst memory result in the table**: 4029.7 MiB
   on `Issue1108.agda`, which `agda` does in 0.20 s and 133 MiB. Both forks have
   a mixfix blow-up; they have it on different files.

`ragda`'s median wall clock is written `<10 ms` rather than `0 ms` because GNU
`time`'s `%e` has 10 ms resolution and 789 of the 1143 files fall under it. The
median is a **ceiling, not a measurement**. The totals and the p95s are
unaffected; fixing the median needs a finer clock in the harness.

### 1.4 What is NOT covered — read this before quoting anything above

* **This is scope checking. It is not a type check, and no number here says
  anything about the cost of one.** `agda`'s full check of the same corpus is a
  different and much larger number; `ragda` cannot produce one at all (§1.1).
* **The 853 files outside the like-for-like set are excluded from every figure
  in §1.2**, and the exclusions are not symmetric:
  * `ragda` misses 468, of which **405 are `unimplemented` (exit 86)** — a named
    missing feature, not a wrong answer — and 63 are diagnostics.
  * `mikan` misses 641, overwhelmingly for **dialect** reasons: this is `agda`'s
    corpus, written with `Set`, and Mikan renamed `Set` to `Type`. A `mikan`
    rejection here is `mikan` being right about a language it does not
    implement. It mirrors `docs/CONFORMANCE-BASELINE.md` §3.5, where `ragda`
    rejects 905 of Mikan's `Fail` corpus for the opposite reason.
  * So **the `mikan` column is not a fair reading of `mikan`**: the three-way
    set is biased towards files that dodge the divergence. The only honest fix
    is `--dialect` (`PORTING.md`; `TYPECHECKER-DESIGN.md` §7).
* **The corpus is `Succeed`: small single-module regression tests.** Median file
  cost is tens of milliseconds, so process startup is a visible share of every
  column. It says nothing about library scale, which is §2.
* **One sample per cell, on a shared box** (§7). Peak RSS is robust to that;
  wall clock is not defensible to better than a factor of two. The *ratios* are
  more robust than the absolutes, because all three subjects ran within minutes
  of each other under the same contention.
* **`ragda` re-reads and re-scope-checks every transitive import for every
  file**, because it has no interface cache. On `Succeed`, where imports are
  shallow, that is small. On a library it would not be.

### 1.45 The worst result in this document: a 16-line file that costs 10 GiB

> **Superseded, 2026-09-12.** `Issue3859b.agda` now costs **0.00 s / 10.9 MiB**
> against `agda`'s 0.05 s / 112.0 MiB and `mikan`'s 0.02 s / 62.8 MiB — a tenth
> of `agda`'s memory, not 57x it. Re-measured under the same 10 GiB cap and the
> same GNU `time`; the command below still reproduces it. So did the four files
> that used to time out beside it: `Issue3960i` 0.01 s / 15.8 MiB, `Issue427`
> 0.00 s / 11.7 MiB, `Issue655` 0.00 s / 14.4 MiB, `Issue5801` 0.09 s / 79.8
> MiB. **Nothing in `Succeed` times out at a 25 s cap any more**, and the
> slowest file in the corpus is 2.8 s.
>
> The blow-up was not fixed by anything aimed at it. It went away with the
> three scope-checking quadratics and the front-end rewrite, which is the case
> for re-measuring a headline number before acting on it: the diagnosis
> recorded below ("the meta solver or the level machinery") was never tested
> and the file never needed it.
>
> The tail did not disappear, it moved, and it is an order of magnitude
> smaller: see §1.55.

Found by sweeping `ragda` in its **default** mode — the whole pipeline,
elaborator included — rather than at `--dump-ast`. It is therefore outside
§1.2's same-depth table and is not part of that comparison; it is reported here
because it is the largest thing this session found.
`~/agda/test/Succeed/Issue3859b.agda` is sixteen lines, fifteen of them comment,
and one definition (a lambda with an implicit level argument).

| subject | wall | peak RSS | exit |
|---|---:|---:|---:|
| `agda` 2.9.0 | **0.05 s** | **117.6 MiB** | 0 |
| `mikan` 2.9.0-3cfbd4e | **0.02 s** | **64.2 MiB** | 0 |
| `ragda` | >60 s, killed | **6.54 GiB** and still climbing | 124 (timeout) |

Given 120 s instead of 60 s it reaches roughly **10 GiB** and is then held there
by the cgroup cap. Reproduced in isolation, outside any sweep, with all three
subjects under the same cap and the same GNU `time`:

```sh
cd ~/agda/test/Succeed
systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0 -- \
  /run/current-system/sw/bin/time -f '%e %M %x' timeout 60 \
  <subject> -v0 --no-libraries -i. -i.. Issue3859b.agda
# agda  wall=0.05  maxrss_kb=120428  exit=0
# mikan wall=0.02  maxrss_kb=65760   exit=0
# ragda wall=60.45 maxrss_kb=6693420 exit=124   (plus -i.../src/data/lib/prim)
```

This is the single most important number this session produced and it points the
wrong way. The project exists because Agda runs out of memory on hard
developments; here `ragda` uses **57x** reference Agda's memory, and more than
1200x its time, on a file with one definition in it. It is also exactly the
class of bug a median-only table hides: `ragda`'s median footprint in §1.2 is
9.2 MiB.

The file is a metavariable regression test — upstream's comment records that the
fix to issue #3859 once made it raise `Cannot instantiate the metavariable _6` —
so the suspicion is the meta solver or the level machinery, not the front end.
It is the first thing to fix.

### 1.55 Where the tail actually is (2026-09-12)

Measured properly for the first time: peak RSS for **every** one of the 1996
`~/agda/test/Succeed` files, one process at a time inside a single 8 GiB
cgroup, `/run/current-system/sw/bin/time -f '%M %e %x'`, 25 s cap.

| | before this session | after |
|---|---:|---:|
| median | 12.5 MiB | 12.6 MiB |
| p90 | 73.4 MiB | 73.6 MiB |
| p99 | 177.7 MiB | 178.0 MiB |
| **max** | **1690.3 MiB** (`Issue4122`) | **300.2 MiB** (`ImproveInertRHS`) |
| files over the 25 s cap | 0 | 0 |
| slowest file | 3.38 s (`Issue4122`) | 2.83 s (`ImproveInertRHS`) |

The median is the point: it does not move, because the tail is not a scaling
problem with the representation. Every one of the three peaks above 250 MiB was
a *runaway budgeted on the wrong resource* — a loop bounded by a step count or
a search depth, allocating monotonically until it hit that bound.

| file | before | after | `agda` | `mikan` | cause |
|---|---:|---:|---:|---:|---|
| `Issue4122` | 1690.3 MiB / 3.51 s | 288.7 MiB / 0.55 s | 113.4 MiB / 0.06 s | 62.7 MiB / 0.02 s | reduction `STEP_BUDGET`, fixed |
| `Issue3050` | 655.8 MiB / 2.91 s | 254.4 MiB / 1.03 s | 113.9 MiB / 0.07 s | 63.2 MiB / 0.02 s | reduction `STEP_BUDGET`, fixed |
| `ImproveInertRHS` | 299.8 MiB / 2.83 s | unchanged | 113.6 MiB / 0.07 s | 63.0 MiB / 0.02 s | `MAX_INSTANCE_SEARCH_DEPTH`, **not** fixed |

For the first two, `reduce.rs` now has a `HEAP_BUDGET_BYTES` beside its
`STEP_BUDGET`; see the commit for why 256 MiB is safe. The third is the same
bug in `instance_arguments.rs` and is untouched: at
`MAX_INSTANCE_SEARCH_DEPTH = 50` instead of 500 the file costs **17.8 MiB /
0.02 s** with the same exit code, so its memory is at least linear in the
search depth and the search is a runaway that exhausts the depth every time.
Lowering the constant is not the fix — 500 is upstream's
`optInstanceSearchDepth` default and lowering it changes what is accepted. The
fix is the one applied to `reduce.rs`: bound the bytes as well as the depth.

### 1.5 The two files that used to be excluded

`Issue1108.agda` and `Issue1904.agda` were dropped from every earlier sweep
because the mixfix parser was cubic in operand count: `Issue1108` did not finish
in 660 s and `Issue1904` took 33.9 s. They are ordinary rows now, and all three
subjects are shown because all three have something to say. Scope-check depth,
from the §1.2 run:

| file | `agda` | `mikan` | `ragda` |
|---|---|---|---|
| `Issue1108.agda` | 0.20 s / 133.1 MiB | 6.09 s / **4029.7 MiB** | 2.24 s / 1641.3 MiB |
| `Issue1904.agda` | 0.09 s / 119.5 MiB | 0.18 s / 91.3 MiB | 2.45 s / **1817.2 MiB** |
| `Issue1108-2.agda` | 0.20 s / 144.2 MiB | 0.21 s / 87.0 MiB | **48.79 s** / 106.2 MiB |
| `Issue5801.agda` | 0.36 s / 154.3 MiB | rejects (exit 42) | 9.60 s / 75.1 MiB |

The parser fix is real and large — 660 s to 2.24 s on `Issue1108` — and it is
also not finished: `ragda` is still 11x `agda`'s wall clock on that file and 12x
its memory, and `Issue1108-2` is 244x. These four rows are where the next
front-end performance work is.

**Finished, 2026-09-12** (full default pipeline, not `--dump-ast`, so not
directly comparable with the table above; all three subjects under the same cap
on the same afternoon):

| file | `agda` | `mikan` | `ragda` before | `ragda` after |
|---|---|---|---|---|
| `Issue1108.agda` | 0.16 s / 124.8 MiB | 0.07 s / 68.6 MiB | 0.16 s / 101.1 MiB | 0.16 s / 101.1 MiB |
| `Issue1904.agda` | 0.15 s / 124.9 MiB | 0.06 s / 68.6 MiB | 0.16 s / 103.7 MiB | 0.16 s / 103.7 MiB |
| `Issue1108-2.agda` | 0.22 s / 137.8 MiB | 0.08 s / 75.2 MiB | **33.03 s** / 160.8 MiB | **0.50 s** / 160.5 MiB |
| `Issue5801.agda` | 1.55 s / 182.0 MiB | rejects (exit 42) | **10.39 s** / 80.4 MiB | **0.09 s** / 79.8 MiB |

`Issue1108-2` was the deferred, fully-diagnosed one: `parse_application`
deep-copying its input. The diagnosis was right about the copy and incomplete
about how many there were — the same operand was copied four times per nesting
level, and removing one of the four bought 3.7x of the 118x. Commit "Share the
operator parser's input instead of copying it" has the breakdown.

`Issue5801` was not on anyone's list and got 115x from the same change, which
is the useful part: it is a `--syntactic-equality` stress test with no deep
paren nesting, so nobody had connected it to the parser. `ragda` is now 17x
faster than `agda` on it, though not at the same depth — `ragda` still exits 86.

The memory column did not move on any of these, before or after, which is the
tell that the copies were transient. `ragda` is under `agda` on memory in all
four rows and under `mikan` in none.

---

## 2. Library scale: the measurement this port exists for

**Not re-run today**, deliberately: it costs an hour of a contended machine and
10 GiB, the safety rules forbid repeating it, and nothing in it depends on
`ragda`. Quoted here, with one correction, because it is why the scoreboard is
memory-first.

```
agda --build-library -j1 --ignore-interfaces --no-write-interfaces \
     +RTS -s... -M9216M -RTS        # inside MemoryMax=10G, MemorySwapMax=0
```

| | |
|---|---|
| outcome | **`agda: Heap exhausted; Current maximum heap size is 9663676416 bytes (9216 MB).`** |
| module *checks* completed before dying | 686 |
| **distinct modules covered** | **155 of 1192 (13.0%)** |
| wall clock to that point | 19 min 38 s |
| peak RSS | **9.69 GiB** |
| `maximum residency` (30 samples) | 8.59 GiB |
| `total memory in use` | 9.14 GiB |
| headroom ratio | 1.06x |
| bytes allocated | 316 GB |
| GC | Gen 0: 76019 collections, 27.7 s. **Gen 1: 30 collections, 160 s, max pause 15.5 s** |
| productivity | 84.0% |

> **Correction to the previous edition.** It reported "modules checked before
> dying: **686 of 1192 (58%)**". That was wrong, and wrong in the flattering
> direction. 686 is the number of `Checking ...` lines; they name only **155
> distinct modules**. `Cubical.Tactics.NatSolver.HornerForms` and
> `Cubical.Data.Vec.Properties` were each checked **96 times**. Re-derived from
> the run's own log:
>
> ```
> $ grep -c '^ *Checking ' /tmp/ragda-bench-logs/cubical-agda-cold.log
> 686
> $ grep -o 'Checking [A-Za-z0-9._]*' /tmp/ragda-bench-logs/cubical-agda-cold.log \
>     | sort -u | wc -l
> 155
> ```
>
> The corrected reading is worse for Agda and better for the project's premise:
> reference Agda exhausted 9.69 GiB having covered **13%** of the library, not
> 58%. It is also a caveat on the workload: `--no-write-interfaces` makes a
> shared dependency be re-elaborated once per root that imports it, so
> `Mode::Cold` is an upper bound, and `crates/bench/src/workload.rs`'s
> `Mode::Build` exists for the number a user actually pays.

Three things still follow. Cubical's `-M32G` is not paranoia. Near the ceiling
the copying collector stops buying headroom (2.40x on the 118-module subset,
**1.06x** here) and starts buying 15-second pauses. And the RSS curve is a
staircase that never comes down — live data growing with modules, not with
seconds — which is the growth an arena is meant to remove rather than shrink.

### 2.1 At library scale, `agda` and `mikan` have no workload in common

Unchanged, and still the most consequential fact about three-way benchmarking
here. `mikan` rejects `cubical` (it deleted modalities), `agda-stdlib` (it
deleted irrelevance) and both `--guarded` libraries; `agda` 2.9.0 rejects `1lab`
(the `Setω` to `Typeω` rename) and this checkout of `agda-stdlib` (a 2.7-era
`[VariableIsIrrelevant]`). Of five real libraries `mikan` can check exactly
one — the one `agda` cannot. **§1.2 is the only three-way cell that exists**,
and it exists only because `~/agda/test/Succeed` is small and plain enough to
dodge most of the divergence.

---

## 3. `ragda` with the type checker linked

New since the last edition, and the reason every older number here is void.
`agda-tc` and `agda-driver` are now in `cargo tree -p agda-cli`, so the default
pipeline runs

> literate -> lex -> parse -> `{-# OPTIONS #-}` -> scope check -> **elaborate
> what `Rules/Term` and `Rules/Application` support** -> report

and then declines to call the result a success. A default run on a file it
handles completely still exits 86:

```
$ ragda -i... test/Succeed/Abstract.agda
ragda: unimplemented: typecheck: reported UnequalTerms, but it is not a verdict
  this build will stand behind (2 unchecked declaration(s) came first, the first
  being a non-variable pattern (Rules/LHS is not ported)) (agda_tc::rules)
$ echo $?
86
```

That is `PORTING.md`'s soundness rule implemented at the exit code: an error
downstream of a declaration we skipped is evidence about *us*, not about the
program. `crates/agda-cli/src/typecheck.rs` records that an earlier revision did
have an `Ok` arm guarded on "nothing was skipped", and that a sweep of
`~/agda/test/Fail` put **64 of 1850 cases at exit 0** under it — one for each
missing post-pass — which is why the arm was removed.

### 3.1 Where the default pipeline actually stops

`ragda` over all 1996 files of `~/agda/test/Succeed`, default mode, inside the
usual cap, with a **10 s per-file budget** (bounded because §1.45's file alone
would otherwise consume the whole sweep):

| exit | count | meaning |
|---:|---:|---|
| 86 | **1922** | a stage reported itself unimplemented |
| 42 | 69 | a real diagnostic about the file |
| 124 | 5 | exceeded the 10 s per-file budget |

and the 1922 break down by the stage named in the marker:

| stage | count |
|---|---:|
| `typecheck` | **1514** |
| `scope-check` | 406 |
| `lex` | 2 |

So on **76% of the corpus the pipeline reaches the elaborator and the elaborator
declines** — it is not the front end that stops. The 406 scope-check figure
agrees with the independent `--dump-ast` sweep in §1.2 (405), which is a useful
cross-check that the two measurements are of the same binary doing the same
thing.

The five files over 10 s are `Issue1108-2`, `Issue3859b` (§1.45), `Issue3960i`,
`Issue427` and `Issue655`. That is a complete list of `ragda`'s pathological
inputs on this corpus, and it is short.

This is also why `ragda` has **no `full-check` row anywhere in this document**.
`crates/bench`'s depth machinery keeps only the deepest depth class present for
a workload, so a front end cannot win a table it never entered; the unit test is
`a_front_end_run_never_wins_against_a_type_check`.

### 3.2 Two defects in the binary's self-description

Found while trying to *probe* capabilities rather than assert them. Both are in
`crates/agda-cli`, outside this session's scope to edit, and both would mislead
a harness that trusted the binary about itself.

* **`ragda --version` under-reports its own build by five features.**
  `Cargo.toml` has
  `default = ["lexer","literate","parser","scope","warnings","pragma-options","typecheck"]`
  and the binary demonstrably does all seven, but `build_flags()` prints only
  `literate` and `lexer`. A harness reading `--version` for capabilities would
  classify this build as a lexer. (`crates/bench` does not: it probes which
  `--dump-...` the binary can actually produce, which is why its depth label was
  right anyway.)
* **`Cargo.toml`'s comment on the `typecheck` feature contradicts
  `typecheck.rs`.** The comment says the stage "returns success only when every
  declaration in the file was checked"; the module says, in bold, "**There is no
  `Ok`**". The module is right — it is the code — and the comment is a leftover
  from the revision that was measured and removed.

---

## 4. Metrics, and which number is which

| field | source | what it includes |
|---|---|---|
| peak RSS | GNU `time -f %M` (`ru_maxrss`) | **the headline.** High-water resident set of the measured process. |
| sampled `VmHWM` | `max` of `/proc/<pid>/VmHWM` | cross-check, and the fallback when GNU `time` is missing. |
| 10 Hz RSS curve | `/proc/<pid>/VmRSS` over the cgroup's pids | a sampled **lower bound**. Never reported as the peak. |
| cgroup `memory.peak` | the run's cgroup | whole cgroup, **page cache included**. Explains a kill; not comparable with `%M`. |
| `maximum residency` | `+RTS -s` | live heap after a major GC — what a future `ragda` **arena size** should be compared against. |
| `total memory in use` | `+RTS -s` | arena plus copying-collector headroom — what `ragda`'s **peak RSS** should be compared against. |

Keeping the last two apart matters by 2.4x on a comfortable run (1.44 GiB live
against 3.46 GiB in use, on the 118-module Cubical subset) and collapses to
1.06x on a run pinned against its ceiling (§2), where the headroom is paid in
15-second pauses instead. Neither number alone describes the workload.

`ragda` still emits **no `--stats-json` counters** — no arena, no intern table,
so no intern hit rate, and nothing in this document reports one. `crates/bench`
probes `ragda --help` for the flag on every run and ingests the file the moment
it appears, so `TYPECHECKER-DESIGN.md` §1.4's "below 30% on Cubical, revisit"
test gets taken on the first run after the arena lands rather than a month
later.

---

## 5. Safety

32 GB of RAM and a library that declares `-M32G`.

* Every `agda` and `mikan` process runs inside
  `systemd-run --user --scope -q -p MemoryMax=10G -p MemorySwapMax=0`. In §1 and
  §3 so does `ragda`, because the methodology has to be identical in every
  column of a comparison — and §1.45 shows that treating `ragda` as inherently
  small would have been wrong anyway.
* `ragda-bench` **refuses** `--cap` above 12 GiB. Not a tunable.
* Sweeps are strictly sequential. Never two capped runs at once.
* A run that exceeds the cap is recorded as `status: oom-killed` — a result, not
  an error.
* `+RTS -M` is set to the workload's declared ceiling when it fits under the
  cap, otherwise to 90% of it, so GHC dies with a legible `Heap exhausted`
  inside the cgroup rather than taking a SIGKILL from outside it.
* **No whole-library benchmark was run today.** §2 quotes a previous run, with a
  correction; it does not repeat it.

`ragda-bench selftest` proves the measurement path before any of it is trusted:
GNU time located *and executed*, a 512 MiB balloon measured at 514 MiB, the RSS
curve non-empty, `memory.peak` readable, and the cap demonstrated to bite by
running a 2 GiB balloon under a 512 MiB limit.

---

## 6. Reproduction

```sh
# the harness (standalone crate: builds even when the workspace does not)
CARGO_BUILD_JOBS=2 cargo build --release --manifest-path crates/bench/Cargo.toml
crates/bench/target/release/ragda-bench selftest

# the subject
CARGO_BUILD_JOBS=2 cargo build --release -p agda-cli

# 1.2, the like-for-like table.  STRIDE=k samples every k-th file.
./scripts/bench-likeforlike.sh .scratch-bench2/lfl-full
node .scratch-bench2/analyse.js .scratch-bench2/lfl-full

# per-stage ragda sweeps and the three-way test-suite workloads
./scripts/bench-testsuite.sh

# library front ends (cheap, ragda only)
./scripts/bench-frontend.sh

# merge everything into one scoreboard and print both tables
./scripts/bench-scoreboard.sh
```

The regression gate refuses to compare across depth classes: it prints
`depth changed X -> Y; not comparable, baseline must be re-taken` rather than
celebrating a 40x "improvement" that is really a changed measurement.

---

## 7. Machine conditions, and what they invalidate

12 cores, shared with four other agents throughout. During §1's run two of them
were executing `cargo test --workspace`; load average was 6.4 at the start and
reached 9.2. Stated so nobody has to guess:

* **Exit codes, coverage counts and the composition of the like-for-like set are
  unaffected.** They are deterministic.
* **Peak RSS is essentially unaffected.** It is a high-water mark, not a rate,
  which is the main reason it is the headline metric here.
* **Wall clock is not defensible to better than a factor of two.** The ratios in
  §1.2 are more robust than the absolutes: all three subjects were measured
  within minutes of each other, and the contention was not correlated with which
  subject was running.
* One sample per cell. No repeats, no medians across runs, no error bars.

---

## 8. What to measure, and fix, next — in order

1. **`Succeed/Issue3859b.agda`: 10 GiB on sixteen lines** (§1.45). One
   definition, one metavariable, 57x `agda`'s memory. Nothing else in this
   document is close.
2. **`Succeed/Issue1108-2.agda`: 48.79 s against `agda`'s 0.20 s** (§1.3). It
   dominates `ragda`'s total in §1.2, and it is downstream of the parser, so it
   is a scope-checker problem.
3. **`ragda`'s memory tail generally.** Median 9.2 MiB is the result the project
   wants; the 1817 MiB max and the 10 GiB outlier are the result it exists to
   prevent.
4. **A finer clock in the harness.** 789 of 1143 files are under GNU time's
   10 ms resolution, so `ragda`'s median is a ceiling. `clock_gettime` around
   the child, or batching.
5. **`--dialect`**, which is what would make the `mikan` column mean anything
   (§1.4) and is already a conformance requirement.
6. **The warm re-check** (`TYPECHECKER-DESIGN.md` §6.2 workload 4), which
   isolates interface-loading RSS from checking RSS and is the biggest lever for
   interactive use. Needs a complete `_build` first.

---

## 9. The warm re-check: §1.10 phase 2 — 2026-09-15

§8 item 6 asked for this: "isolates interface-loading RSS from checking RSS and
is the biggest lever for interactive use." Here it is, for the **same-module**
warm path (an importing module is §9.5).

| | |
|---|---|
| `ragda` commit | the phase-2 commit on `worktree-agent-ab0ba3fd4f67d8e9e` |
| workspace tests | 2658 passing, 0 failing (2652 + 6 new), `--features arena-paranoia` 919 passing |
| scorecard | 950 / 4375, **unmoved** |
| host | load average 7.0–8.5 throughout; a concurrent session was running `agda --build-library -M16G`. See §9.6. |
| timings | `hyperfine`, 2 warmups, ≥10 runs, mean ± stddev. GNU `time`'s `%e` is 10 ms and cannot see a 5 ms warm load. |
| peak RSS | GNU `time` `%M`, `/run/current-system/sw/bin/time`. |

### 9.1 What changed

`iface::load` called `serialise::decode_module`, which relocates every node,
elim, dom, case tree and definition of the image into a fresh `Terms` arena —
and then read exactly two fields of the result, `certificate` and
`defs.len()`, letting the arena fall out of scope unread on the next line. The
whole relocation was dead.

`decode_module_lazy` runs the same prologue in the same order — format id,
shape hash, **every section checksum**, then the options section — which is
precisely the set of gates that mints a `CertificateRecord`. It adds
`ArenaImage::validate` (one pass, allocates nothing — verified, not assumed)
and a bounds check of the definition index against the blob, and stops. No
`Node` is built, so the tag validation and `NonZeroU32` guards that exist to
stop a corrupt image producing a bogus `&[Node]` have nothing left to guard.

### 9.2 Generated chain modules

`GenN.agda` is `data Nat`, `add`, and a chain `dN = add (suc d(N-1)) (suc
zero)`. Self-contained, no imports, so nothing here is measuring the import
cone. Peak RSS in kB.

| module | image | cold | warm φ1 | warm φ2 | parse-only | φ2 saves |
|---|---:|---:|---:|---:|---:|---:|
| `Gen200`  |  56 742 |    56 784 |  9 680 |  **7 856** |  6 856 | 18% |
| `Gen800`  | 222 318 |   219 728 | 14 808 | **10 664** |  9 988 | 27% |
| `Gen1600` | 447 526 |   469 056 | 21 120 | **14 364** | 13 536 | 31% |
| `Gen3200` | 895 526 | 1 062 732 | 34 432 | **22 320** | 21 312 | 35% |

**Read the last two columns together.** `parse-only` is `--dump-cst`: lex,
parse, stop. It is the floor a warm load cannot go below, because the interface
lookup needs the module name *and* the file's own `{-# OPTIONS #-}`, and both
take a parse. The interface load's own cost is the difference:

| module | φ1 load cost | φ2 load cost | ratio |
|---|---:|---:|---:|
| `Gen200`  |  2 824 kB | 1 000 kB |  2.8x |
| `Gen800`  |  4 820 kB |   676 kB |  7.1x |
| `Gen1600` |  7 584 kB |   828 kB |  9.2x |
| `Gen3200` | 13 120 kB | 1 008 kB | 13.0x |

Phase 1 cost **~29 bytes of resident memory per byte of image** and grew
without bound. Phase 2 costs a flat ~0.7–1.0 MB regardless of image size. That
is the result: the warm load is no longer a function of how big the module is.

### 9.3 Wall clock

Mean ± stddev, ms.

| module | cold | warm φ1 | warm φ2 | cold/φ2 |
|---|---:|---:|---:|---:|
| `Gen200`  |   69.3 ± 3.7 |  5.1 ± 0.5 |  4.6 ± 0.6 | **15.1x** |
| `Gen800`  |  310.0 ± 8.8 | 18.6 ± 1.7 | 15.8 ± 1.3 | **19.6x** |
| `Gen1600` | 694.0 ± 18.7 | 36.5 ± 3.7 | 32.4 ± 4.3 | **21.4x** |
| `Gen3200` | 1550.0 ± 85.4 | 71.2 ± 6.8 | 60.8 ± 4.6 | **25.5x** |

Phase 2 is also 10–15% faster than phase 1, which is the decode it no longer
does. The headline is the cold/warm ratio, and it **grows** with module size.

### 9.4 Real modules

The 136 `test/Succeed` modules `ragda` currently certifies and writes an
interface for. The six largest by image size:

| module | image | cold | warm φ1 | warm φ2 | parse-only | φ2 saves |
|---|---:|---:|---:|---:|---:|---:|
| `Issue6097-1` | 37 623 | 26 380 | 11 028 | **9 268** | 8 528 | 15% |
| `Issue4880` | 11 113 | 14 124 | 8 624 | **7 224** | 6 480 | 16% |
| `TerminationArgumentSwapping` | 9 101 | 14 572 | 8 552 | **6 980** | 6 372 | 18% |
| `Issue422` | 8 065 | 14 768 | 8 084 | **7 212** | 6 344 | 10% |
| `Positivity` | 6 332 | 15 832 | 8 572 | **7 084** | 6 384 | 17% |
| `Operators` | 4 805 | 13 736 | 8 616 | **7 276** | 6 028 | 15% |

**The honest caveat**: the largest interface `ragda` can currently write for a
real module is 37 KB, so in absolute terms phase 2 saves 1–2 MB here, not the
13 MB it saves on `Gen3200`. The generated modules are not a cheat — they are
where a real development already is, and `cubical-categorical-logic`'s `_build`
holds 711 `.agdai` averaging 152 KB — but on *today's* certified corpus the win
is a percentage, not a crisis averted.

### 9.5 Cross-module warm loading is NOT reachable

Stated plainly because the previous brief expected otherwise. `install_into`
exists and is tested, and `agda_driver::interaction::imports::install`
delegates to it — **and has no callers.** That is not the blocker.

**Superseded in part, 2026-09-15.** This section named the missing sections as
the blocker and named `SCOPE` as the one that has to come first. That was one
layer too high. Measured below the sections:

**The blocker was `ModuleNameHash`.** A `NameId` is `(module hash, counter)`
and is the *whole* identity of an `A.QName` — `Name`'s `PartialEq` is
`self.id == other.id` and nothing else. This build assigned the module half
from **load order**: `imports.rs` handed each loaded module `next_hash`,
`next_hash + 1`, …, and the file on the command line kept `ScopeM::new`'s
default of `ModuleNameHash::NONE`. So "the name `A.zero`" meant one thing when
`A` was the file being checked and another when `A` was reached through an
`import`, and worse, an import's counter-0 name compared *equal* to the
importing file's counter-0 name — `Signature::by_name` is keyed on exactly
that, so installing `A` into a run checking `B` would have overwritten one of
`B`'s definitions. No section could have fixed either.

`agda_syntax::top_level_module_name::hash_raw_top_level_module_name` —
upstream's `hashRawTopLevelModuleName`, a pure function of the dotted name —
had existed, documented and unit-tested, **with no caller in the workspace**.
It has two now. Score unmoved: 950 / 4375, 936 / 4017.

**And the section table was over-stated.** Of the seven:

| section | status |
|---|---|
| `INSTANCES` | **not needed.** `_sigInstances` is a *derived* index over `defInstance`, which is already in `DEFINITION_BLOB`; `Decoded::install_into` rebuilds it the way `monad::signature::copy_def_` does. A second copy on disk could disagree with the definitions beside it. |
| `REWRITE_RULES` | **nothing to write.** `TCState::add_rewrite_rules` has no caller — `--rewriting` is unported — so `sigRewriteRules` is always empty. |
| `DISPLAY_FORMS` | **already written.** `Definition::display` round-trips in `DEFINITION_BLOB`. Upstream keeps `iDisplayForms` as a separate map; here the forms hang off the definition. |
| `PATTERN_SYNS` | **not `agda-tc`'s.** `A.PatternSynDef` is a no-op in `rules/decl.rs`; synonyms are expanded by the scope checker and live in `agda-syntax`. |
| `SCOPE` | **not needed for this.** `imports.rs` re-parses and re-scope-checks every import from source, so the importer's scope is real either way. Warm *scope* loading is a separate project. |
| `SIG_SECTIONS` | **genuinely missing**, and the harder of the two: `Section` carries a `CheckpointId`, which is context-local, so it cannot simply be written down. |
| `BUILTINS` | **genuinely missing.** Serialisable (`PrimFun` is a `QNameId`, an arity and a list of `Occurrence`s), and a warm-imported `Agda.Builtin.Nat` without it leaves the importer unable to reduce. |

So two sections, not seven, and the pair the earlier text called "the
soundness-relevant one" (`INSTANCES`/`REWRITE_RULES`) is not either of them.
The argument it made is right and now applies to `BUILTINS`: a module that
imported warm without its builtins would reduce differently from one that
imported cold, and "differently" is not a property a cache may have.

`WARNINGS` was the eighth unwritten kind and is written as of the same date —
for the same-module path, not the cross-module one; see §9.7.

### 9.7 Warm and cold did not agree, and now do

Measured over the 142 `test/Succeed` modules that get an interface at all
(see §9.8), each run cold in a fresh cache and then warm, diffing the output:

| | before | after |
|---|---|---|
| same verdict, same exit code | 142 | 142 |
| byte-identical output | **131** | 141 |
| identical but for `-v` trace lines | 131 | **142** |

The 11 that differed each printed a warning block cold and **nothing** warm:
`emptyprimitive`, `Issue1346ModuleFixity`, `Issue1886-relevance`,
`Issue1886-type`, `Issue2177`, `Issue3361`, `Issue8206`, `Issue947`,
`ModuleDoesntExport`, `UselessHiding`, `Using`. Each has a `.warn` golden
recording the cold answer. `cached_interface` returned an empty stdout for
every hit and returns *before* the scope check, so a warm run never produced
them.

Three comments asserted this could not happen (`iface.rs`'s module doc,
`pipeline::write_interface`, and the test both pointed at) and all three had
stopped being true; the test's fixture warned with
`UnknownFixityInMixfixDecl`, which `warnings::on_success` filters out, so it
compared `""` with `""`. The fix is the `WARNINGS` section, holding the report
**rendered** — the property to preserve is that the warm run prints what the
cold run printed, and two renderers that must agree eventually will not.

The one case that is still not byte-identical is `Issue2177`, whose `.flags`
is `-v check.ranges:100`; its entire diff is `ragda: -v:` trace lines that
correctly describe the warm run ("loaded", each post-pass marked "(from the
interface)"). `agda -v` differs the same way.

### 9.8 Interface coverage, and why 86 modules lose theirs

Over all 1996 `test/Succeed` modules, each in a private `RAGDA_IFACE_DIR`:

| | count |
|---|---|
| certify **and** get an interface | 142 |
| certify and are **refused** one | 95 |
| do not certify | 1759 |

Of the 95 refusals: **86 a scratch-tier handle**, 8 a mixfix notation on a
serialised name, 1 `--no-write-interfaces` in its own `.flags`. So 36% of the
modules that certify get no interface, and the scratch-tier problem is 91% of
that.

`Error::ScratchHandle` now names the field, and over all 86:

| field | count |
|---|---|
| `recTel` (`RecordData::tel`) | 43 |
| `clausePats` (`Clause::named_pats`) | 31 |
| `funCompiled` (the case tree) | 7 |
| `clauseBody` (`Clause::body`) | 4 |
| `clauseTel` (`Clause::tel`) | 1 |

`Clause` is the hole in the `Persistent` discipline: `Definition`'s scalar term
fields are `Persistent<_>`, but `Clause::body` is a bare `Option<TermId>` and
`Clause::tel`'s entries hold bare `DomId`s, so a clause needs no
`Persistent::assume` to carry a scratch handle. `RecordData::tel` is the same.

`Persistent<Telescope>::assume_tele` used to be cited here as the fix's
hanging point. It is **gone**: it was `#[allow(dead_code)]` with no caller and
its doc claimed "a telescope's entries hold `DomId`s, which the arena checks on
allocation, so there is nothing extra to verify here", which is false —
nothing checks that a `DomId` is persistent. A constructor whose invariant is
unchecked and whose only effect is to assert that invariant in prose is worse
than none. The producer list it was supposed to guard now lives in
`serialise::defs::roots`, and there are **three**, not one:

* `rules::record`'s `recTel = Γ ++ telh ++ ftel`, stored unpromoted; the
  entries of `telh` come from `rules::data::hide_and_rel_tele`, whose loop ends
  in `alloc_dom(Tier::Scratch, ..)`. This is most of the 43.
* `monad::signature::copy_def_`, which re-instantiates `rec.tel` with
  `tele_apply_tele(.., Tier::Scratch, ..)` and writes *that* back — so
  promoting at creation alone does not close `recTel`.
* `Clause`, which has no `Persistent` field at all.

It is **latent, not live**: `TCState::reclaim_scratch`, the one thing that
would turn these into dangling handles, has no caller either. The serialiser is
the only thing in the program that notices. Fixing it is a type-checker change
on hot paths with memory and `TermId`-identity consequences — promotion
interns, so two entries that were distinct scratch `DomId`s become one
persistent id — and it is worth roughly +86 modules of interface coverage.

**Re-measured 2026-09-16** with `BUILTINS` written, on 1988 `test/Succeed`
modules (the 1996 less the eight-case sweep skip list): 142 write an interface,
95 are refused one, 1751 do not certify; of the 95, 86 are a scratch-tier
handle (`recTel` 43, `clausePats` 31, `funCompiled` 7, `clauseBody` 4,
`clauseTel` 1), 8 a mixfix notation on a serialised name, 1
`--no-write-interfaces` in its own `.flags`. Every figure above reproduces
exactly, and adding the `BUILTINS` section cost no module its interface.

### 9.9 What is NOT in this document

* **No reference-`agda` column.** A concurrent session held an
  `agda --build-library -j1 +RTS -M16G` for the whole window, and the standing
  rule is one reference-`agda` run at a time on this box. The four-way table
  against Agda's own `.agdai` is therefore **not taken**. It is not estimated
  either: an unmeasured column is better absent than guessed.
* **Load average 7.0–8.5**, never quiet. Peak RSS is a high-water mark and is
  not meaningfully affected; the wall clocks in §9.3 carry stddevs precisely so
  the contention is visible, and the *ratios* are far more robust than the
  absolutes.
* **A methodology trap, recorded because it cost a measurement.** The option
  fingerprint includes `binary_identity` — the binary's path, size and mtime —
  so an interface written by `target/release/ragda` is `OptionsChanged` to a
  copy of the binary at any other path, and that copy's "warm" run **silently
  re-checks the module cold**. The first φ1-vs-φ2 table taken here read
  `warm φ1 ≈ cold` at every size for exactly this reason. Every binary must
  populate the cache it then reads. Note what makes this trap expensive: the
  artefact's signature — "a warm load costs what a cold check costs" — is
  indistinguishable from the finding that motivated this whole work item.

---

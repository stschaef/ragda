# Conformance baseline — 2026-09-11 (second reading)

This replaces the first reading, taken earlier the same day. **Every number in
that version is stale**, and three of them were wrong rather than merely old;
§7 lists those separately, because "out of date" and "was never right" deserve
different treatment.

**The headline is still zero, and it is still the correct answer.** `ragda` has
no type checker. The goldens in `~/agda/test` are the output of a *complete*
one, so no case can reach the verdict it is judged on, and `ragda` says so
itself: it advertises no suite in the capability handshake, and the harness
credits an unadvertised suite with nothing. Nothing below was tuned to move
that zero and nothing should be.

What *has* changed is the **attribution**, and that is the whole content of
this document. In the first reading every one of the 4384 executed cases died
in option parsing with exit 71, having never opened a file. Today:

| | first reading | this reading |
|---|---:|---:|
| exit 71 — died in option parsing | **4384** | **0** |
| exit 86 — a pipeline stage is unimplemented | 0 | **3983** |
| exit 42 — a real, Agda-shaped diagnostic about the file | 0 | **401** |
| of those 401, byte-identical to the golden after normalisation | — | **99** |

The last row is measured with the handshake deliberately bypassed and is a
*diagnostic, not a score*; §5.4 explains why it may not be quoted as one.

`docs/BENCHMARKS.md` is the companion measurement (time and peak RSS);
`docs/TEST-SUITES.md` is the contract both implement; `docs/BASELINE.md` is an
older process-footprint floor taken on a Darwin host and is unrelated.

---

## 0. What the numbers are pinned to

| | value |
|---|---|
| `ragda` commit | **`61d7ad8662d0a445db8614915d72f24a82aad5da`** (`port/parser-reconciliation` merged into this worktree) |
| plus | uncommitted changes confined to `crates/bench/**`, `scripts/bench-*.sh` and these two documents. Nothing under `crates/agda-*` or `crates/conformance` was touched while measuring. |
| `ragda` binary | `target/debug/ragda` for the conformance runs (the harness builds it), `target/release/ragda` for `docs/BENCHMARKS.md` |
| workspace tests | **1863 passing, 0 failing, 13 ignored** (`CARGO_BUILD_JOBS=2 cargo test --workspace`) |
| `~/agda` | `0140ddcb52` |
| `~/mikan` | `3cfbd4e8ee`, and it is **built** now: `/home/steven/mikan/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan`, `Agda version 2.9.0-3cfbd4e` |
| oracle | `agda` 2.9.0 at `/run/current-system/sw/bin/agda`, built with `debug` (so `--fdebug` applies) |
| host | Linux 6.18.46, x86_64, 12 cores, 31 GiB RAM. **Shared with four other agents**; see §8. |
| rusage backend | `/run/current-system/sw/bin/time` (GNU), sampler `/proc` |

`~/agda/std-lib` and `~/agda/cubical` are still empty submodules. That still
costs the 25 `LibSucceed` cases and the 1 `CubicalSucceed` case.

---

## 1. Commands

Every number below comes from one of these, with no hand editing of results.

```bash
# 0. host sanity: RSS/timeout/kill machinery
CARGO_BUILD_JOBS=2 ./scripts/conformance.sh selftest

# 1. case inventory, both repositories
CARGO_BUILD_JOBS=2 ./scripts/conformance.sh list

# 2. the baseline itself  (writes target/conformance/{agda,mikan}.json)
rm -rf target/conformance
CARGO_BUILD_JOBS=2 JOBS=6 TIMEOUT=60 ./scripts/conformance.sh agda
CARGO_BUILD_JOBS=2 JOBS=6 TIMEOUT=60 ./scripts/conformance.sh mikan

# 3. the attribution diagnostic of §5.4 — NOT a score
./target/debug/conformance run --repo agda --suite runnable --jobs 6 \
    --timeout 60 --assume-capable --no-build --quiet \
    --json /tmp/diag-assume-capable.json
```

Exit-code histograms are read out of the JSON:

```bash
awk '/"cases": \[/{c=1} c' target/conformance/agda.json \
  | grep -o '"exit_code": [-0-9]*' | awk '{print $2}' | sort -n | uniq -c
```

**Do not** run `scripts/baseline-large.sh` or anything else that processes
agda-stdlib or the Cubical library as a whole on this machine; those declare
4–32 GB heap ceilings, and `docs/BENCHMARKS.md` §2 already records what
happens. Everything in this document runs on individual test *files*.

---

## 2. Case inventory

`./scripts/conformance.sh list`. Unchanged from the first reading, which is
itself worth recording: the corpus did not move under us.

| Suite | agda | agda skipped | mikan | mikan skipped |
|---|---:|---:|---:|---:|
| `Succeed` | 2069 | 0 | 1578 | 0 |
| `Fail` | 1857 | 6 | 1503 | 6 |
| `Bugs` | 14 | 0 | 10 | 0 |
| `LibSucceed` | 25 | 25 | — | — |
| `CubicalSucceed` | 1 | 1 | 1 | 1 |
| `UserManual` | 55 | 0 | 44 | 0 |
| `BuildSucceed` | 8 | 0 | 4 | 0 |
| `BuildFail` | 4 | 0 | 4 | 0 |
| `Interaction` | 520 | 55 | 428 | 0 |
| `Perf` | — | — | 3 | 0 |
| `Compiler` | 152 | 152 | — | — |
| `LaTeXAndHTML` | 92 | 92 | 92 | 92 |
| `Interactive` | 3 | 3 | — | — |
| `Internal` | 56 | 56 | 48 | 48 |
| **total** | **4856** | | **3715** | |
| **`--suite runnable`** | **4553** | | **3575** | |

---

## 3. The baseline: `ragda` today

### 3.1 agda suites — 0 / 4553

```
suite             total   pass   fail  error timeout  oom  unsupported   skipped
--------------------------------------------------------------------------------
Bugs                 14      0      0      0       0    0           14         0
BuildFail             4      0      0      0       0    0            4         0
BuildSucceed          8      0      0      0       0    0            8         0
CubicalSucceed        1      0      0      0       0    0            0         1
Fail               1857      0      0      0       0    0         1837        20
Interaction         520      0      0      0       0    0          465        55
LibSucceed           25      0      0      0       0    0            0        25
Succeed            2069      0      0      0       0    0         2001        68
UserManual           55      0      0      0       0    0           55         0
--------------------------------------------------------------------------------
TOTAL              4553      0      0      0       0    0         4384       169
```

`0 / 4553 passing (4384 unsupported, 169 skipped)`. There is still no
`pass / attempted` line, because `attempted` is still zero: the handshake
credits nothing.

The per-suite table is **identical to the first reading**, down to the last
digit, and that is the point of the rest of this document. A suite table alone
cannot see anything that happened this month.

Cost of the run: 62.3 s of child wall clock across 6 jobs, 26.4 s of CPU,
22.4 s of harness wall clock — against 22.8 s / 4.0 s before. The run got
**four times slower and that is progress**: the previous run measured the time
to reject a command line, this one measures the time to lex, parse and scope
check 4384 real files, and then run the elaborator over what it can.

Peak RSS over the 4384 measured cases: **median 10.7 MiB, p95 14.9 MiB, max
4.01 GiB** (`Bugs/LongList`). The first reading's *median 2.4 MiB, max 2.5 MiB*
was the footprint of printing an option error; this is the footprint of doing
front-end work, and the max is now a real datum rather than a tie. The five
heaviest cases:

| case | peak RSS | exit |
|---|---:|---:|
| `Bugs/LongList` | 4110 MiB | 86 |
| `Succeed/Issue5801` | 183 MiB | 86 |
| `Succeed/Issue1108-2` | 143 MiB | 86 |
| `Fail/TerminationFailureSlowerWithHigherCutoff` | 139 MiB | 86 |
| `Succeed/Issue6097-2…5` | 52 MiB each | 86 |

and the five slowest:

| case | wall | exit |
|---|---:|---:|
| `Bugs/LongList` | 15100 ms | 86 |
| `Fail/TerminationFailureSlowerWithHigherCutoff` | 1597 ms | 86 |
| `Succeed/Issue1108` | 1045 ms | 86 |
| `Succeed/Issue1904` | 1022 ms | 86 |
| `Succeed/Issue1108-2` | 200 ms | 86 |

`Issue1108` and `Issue1904` are in that list at 1045 ms and 1022 ms in a **debug**
build. They are the two cases that were *excluded from every earlier sweep*
because the mixfix parser was cubic in operand count: `Issue1108` did not
finish in 660 s and `Issue1904` took 33.9 s. They are ordinary rows now.

### 3.2 Exit-code histogram, agda suites

```
   3983  86     a pipeline stage is unimplemented
    401  42     a real diagnostic about the file
```

Two bars where there was one, and the one that was there is gone: **exit 71 is
now 0 of 4384.** Every executed case gets past the option table and opens its
input. 169 skipped cases were never executed and carry no exit code.

Per suite:

| suite | executed | exit 86 (unimplemented) | exit 42 (diagnostic) |
|---|---:|---:|---:|
| `Succeed` | 2001 | 2001 | 0 |
| `Fail` | 1837 | 1440 | **397** |
| `Interaction` | 465 | 465 | 0 |
| `UserManual` | 55 | 53 | 2 |
| `Bugs` | 14 | 12 | 2 |
| `BuildSucceed` | 8 | 8 | 0 |
| `BuildFail` | 4 | 4 | 0 |

### 3.3 Why `Succeed` is 2001/2001 exit 86, and what that is *not*

It would be easy to read "every `Succeed` case reports an unimplemented stage"
as "the front end cannot handle `Succeed`". It is not that. The `Succeed`
driver (`suite::plan`, from `Succeed/Tests.hs:167-180`) passes `--vim`, and
`ragda` answers:

```
$ cd ~/agda && ragda -v0 -itest/Succeed -itest/ test/Succeed/Abstract.agda \
      -vimpossible:10 -vwarning:1 --double-check \
      --ghc-flag=-outputdir=/tmp/od --no-libraries --ignore-interfaces --vim
ragda: -v: running the front end
ragda: unimplemented: scope-check: --vim: the option is accepted and recorded
       but the scope checker is not wired up yet
$ echo $?
86
```

That is an **option** refusal reported at the scope-check stage, not a pipeline
failure: the same file, run without `--vim`, goes through the literate layer,
the lexer, the parser and the scope checker and stops at `typecheck`. So the
`Succeed` column of §3.2 measures one missing flag, and the honest way to see
what the front end does on that corpus is `docs/BENCHMARKS.md` §1, which runs
the same files without it: **1528 of the 1996** `Succeed` files scope-check
clean, against `agda`'s 1993.

This is exactly the failure mode the exit-code histogram exists to expose. A
single number ("3983 unimplemented") hides it; the histogram plus one
reproduction does not.

### 3.4 mikan suites — 0 / 3575

```
suite             total   pass   fail  error timeout  oom  unsupported   skipped
--------------------------------------------------------------------------------
Bugs                 10      0      0      0       0    0           10         0
BuildFail             4      0      0      0       0    0            1         3
BuildSucceed          4      0      0      0       0    0            4         0
CubicalSucceed        1      0      0      0       0    0            0         1
Fail               1503      0      0      0       0    0         1482        21
Interaction         428      0      0      0       0    0          427         1
Perf                  3      0      0      0       0    0            3         0
Succeed            1578      0      0      0       0    0         1548        30
UserManual           44      0      0      0       0    0           44         0
--------------------------------------------------------------------------------
TOTAL              3575      0      0      0       0    0         3519        56
```

32.6 s of child wall clock, 5.7 s CPU, 6.3 s harness wall. Peak RSS median
10.7 MiB, p95 13.7 MiB, max 142.9 MiB (`Succeed/Issue1108-2`).

Exit-code histogram: `2598  86`, `921  42`. And **the 921 is the most
misleading number in this document if left unexplained**, because it looks like
ragda adjudicating more than twice as much of Mikan's suite as of Agda's.

### 3.5 The mikan diagnostics are a dialect mismatch, not a result

1353 `Fail` cases exist in both repositories under the same name. **532 of them
get a different exit code from ragda depending on which repository's copy is
read** — same test, same harness, same binary. The cause is visible in one
diff:

```
$ diff ~/agda/test/Fail/Abstract.agda ~/mikan/test/Fail/Abstract.agda
< data Bool : Set where
---
> data Bool : Type where

$ cd ~/mikan && ragda test/Fail/Abstract.agda
/home/steven/mikan/test/Fail/Abstract.agda:4.13-17: error: [NotInScope]
Not in scope: Type
$ echo $?
42
```

`ragda`'s scope checker implements the **Agda** dialect. Mikan renamed `Set` to
`Type` (`docs/TYPECHECKER-DESIGN.md` §7). So a large share of the 921 mikan
`exit 42`s are `ragda` correctly refusing to resolve a name that does not exist
in the dialect it implements — which, against a *mikan* golden, is a **wrong
answer**, not a right one. It is the mirror image of the finding in §9: point
`agda` at the mikan suite and it says `Not in scope: Type` too.

Read `ragda`'s mikan column as *unvalidated against the mikan dialect* until
`--dialect` exists (`PORTING.md`; `TYPECHECKER-DESIGN.md` §7). The 921 is not
progress and must not be reported as any.

### 3.6 The type checker is linked in now, and it still cannot pass anything

This is the change that voided every earlier measurement. Until commit
`85f34d9`, `cargo tree -p agda-cli` listed only `agda-syntax` and `agda-utils`:
the binary the first two readings measured **had no type checker compiled into
it at all**. It does now:

```
$ cargo tree -p agda-cli --depth 1
agda-cli
├── agda-driver
├── agda-syntax
├── agda-tc
└── agda-utils
```

It changes the attribution and not the headline, and the reason it cannot change
the headline is worth stating exactly. `crates/agda-cli/src/typecheck.rs` has
**two outcomes and no success arm**:

1. a unit failed *and everything before it was checked* → `Error`, exit 42;
2. otherwise → `Unsupported`, exit 86.

There is deliberately no `Ok`, because `Rules/{Decl,Def,Data,Record,LHS}` are
unported and each missing post-pass (`checkSolvedMetas`, termination,
positivity, coverage, the universe check, confluence) is a member of Agda's
`errorWarnings`. The module records that an earlier revision *did* have an `Ok`
arm guarded on "nothing was skipped", and that a sweep of `~/agda/test/Fail`
under it put **64 of 1850 cases at exit 0** — one for each row of that table —
which is why the arm was removed. So a `Succeed` case cannot pass, by
construction, and the capability handshake advertises nothing, by construction.

What it *did* change: exit 42 went 317 → **401** and the goldens matched went
53 → **99**. Measured end to end over all 1996 `Succeed` files in default mode,
inside a 10 GiB cap with a 10 s per-file budget (`docs/BENCHMARKS.md` §3.1):

| exit | count | |
|---:|---:|---|
| 86 | 1922 | `typecheck` 1514, `scope-check` 406, `lex` 2 |
| 42 | 69 | a real diagnostic |
| 124 | 5 | over the 10 s budget |

**On 76% of `Succeed` the pipeline now reaches the elaborator and the elaborator
declines.** The front end is no longer what stops it. That is the single most
useful sentence this document can offer about where the work is.

---

## 4. Skips

169 agda cases, 56 mikan cases, none of which enters any denominator.

| count | reason (agda) |
|---:|---|
| 54 | upstream-disabled `fdebug` patterns |
| 35 | `Interaction` driver is a shell script (`X.sh`) |
| 28 | upstream-disabled `exec` patterns |
| 25 | missing submodule `std-lib` (`LibSucceed`) |
| 20 | `Interaction` driver is a Haskell program (`X.hs`) |
| 6 | customised `Fail` driver (`Fail/Tests.hs:41-50`) |
| 1 | missing submodule `cubical` (`CubicalSucceed`) |

For mikan's 56: 37 `fdebug`, 7 always-disabled, 6 customised `Fail`, 5 `exec`,
1 missing `cubical` submodule.

---

## 5. Are the honesty properties still true?

All three. Each was re-checked by experiment on this build, not by reading the
code, and each reproduces the first reading's figure exactly. The stubs are in
`.scratch-bench2/stubs/` (gitignored) and none of them typechecks anything.

> One practical note, because it cost a confusing five minutes: **pass the stub
> as an absolute path.** The harness runs each case with the reference
> repository as the working directory, so a relative `--binary` is exit 127 and
> the probe silently measures "command not found" (40/40 `fail`, which happens
> to look like a meaningful result).

### 5.1 A pass requires the capability handshake — **HOLDS**

```bash
S=$PWD/.scratch-bench2/stubs
printf '#!/usr/bin/env bash\nexit 0\n' > $S/silent.sh; chmod +x $S/silent.sh

./target/debug/conformance run --repo agda --suite Succeed \
    --binary $S/silent.sh --no-build --limit 40 --quiet
# -> 0 / 40 passing (40 unsupported)

./target/debug/conformance run --repo agda --suite Succeed \
    --binary $S/silent.sh --no-build --limit 40 --quiet --assume-capable
# -> 37 / 40 passing (92.5%)          <-- the gate is load-bearing
```

A stub that *answers* the handshake (`conformance-capabilities 1` /
`suites: Succeed Fail`) and then does nothing at all scores the same 37/40. The
handshake is a declaration of intent and the harness takes the binary at its
word once given; refusing to give it is the only thing keeping a do-nothing
binary off the scoreboard.

### 5.2 "unimplemented" is counted separately from "wrong" — **HOLDS**

Same handshake answer in both stubs; only the behaviour after it differs.

```
# answers the handshake, then exits 86 in silence
Succeed  40 total:  0 pass,  0 fail, 40 unsupported

# answers the handshake, then prints "banana split error" and exits 42
Succeed  40 total:  0 pass, 40 fail,  0 unsupported
```

40/40 each way, in opposite columns. An unimplemented stage never inflates
`fail`; a wrong answer never hides in `unsupported`. `unsupported` is excluded
from the pass-rate denominator and `fail` is not.

### 5.3 Under `-v0` a passing test prints nothing — **HOLDS**

```bash
cd ~/agda && agda -v0 -itest/Succeed -itest/ test/Succeed/Abstract.agda \
    -vimpossible:10 -vwarning:1 --double-check --ghc-flag=-outputdir=/tmp/od \
    --no-libraries --ignore-interfaces --vim
# exit 0, 0 bytes on stdout, 0 bytes on stderr
```

Zero bytes. This is the property that makes §5.1 necessary rather than
paranoid, and it is why the harness's own console output never names an
individual case in either direction.

### 5.4 The attribution diagnostic, and why it is not a score

§3.2 says 401 cases produce a real diagnostic. It does not say whether those
diagnostics are *right*. To find out, the handshake is bypassed on purpose and
the goldens are compared anyway:

```bash
./target/debug/conformance run --repo agda --suite runnable --jobs 6 \
    --timeout 60 --assume-capable --no-build --quiet
```

```
suite             total   pass   fail  error timeout  oom  unsupported   skipped
Bugs                 14      0      2      0       0    0           12         0
Fail               1857     99    298      0       0    0         1440        20
Succeed            2069      0      0      0       0    0         2001        68
UserManual           55      0      2      0       0    0           53         0
...
TOTAL              4553     99    302      0       0    0         3983       169

99 / 401 of attempted cases passing (24.7%)
```

**99 of ragda's 401 real diagnostics are byte-identical to reference Agda's
after normalisation.** All 99 are `Fail` cases: the front end rejected a file
that upstream also rejects, at the same place, with the same words.

Three things about this number, in order of importance:

1. **It is not 99/4553 and it is not 2.2%.** The denominator is 401 — the cases
   that got far enough to have an opinion. Quoting it against the full suite
   would be a different and much more flattering-sounding claim about a much
   smaller achievement.
2. **It required `--assume-capable`, which the harness calls dangerous in its
   own `--help`.** The headline in §3.1 stays 0 precisely because ragda has not
   advertised `Fail`, and it should not advertise `Fail` until it can *decide*
   `Fail` rather than land on a few of its members' error messages by way of
   the parser. Note what did *not* happen here: the 3983 exit-86 cases stayed
   `unsupported` even with the handshake off, because §5.2's exit-code rule is
   independent of the handshake.
3. It is the one number here that can be gamed, and the obvious way to game it
   is to make every front-end rejection print the most common golden string.

The 302 mismatches are useful, and cluster:

| count | golden token | ragda's token |
|---:|---|---|
| 26 | `at` | *(output ended early)* |
| 19 | `[AmbiguousParseForApplication]` | `[OperatorError]` |
| 11 | `The` | *(output ended early)* |
| 11 | `[NoParseForApplication]` | `[OperatorError]` |
| 10 | `[NoParseForLHS]` | `[OperatorError]` |
| 6 | `module` | `such` |
| 5 | `pragma` | `pragmas` |
| 4 | `[AmbiguousParseForLHS]` | `[OperatorError]` |
| 4 | `A.` | `A` |
| 2 | `[ShadowedModule]` | `[AmbiguousModule]` |
| 2 | `[MissingTypeSignature.Function]` | `[MissingTypeSignature]` |

**44 of the 302 are one bug**: ragda collapses the four mixfix failure modes
onto a single `[OperatorError]` code where Agda distinguishes
`AmbiguousParseForApplication` / `NoParseForApplication` / `NoParseForLHS` /
`AmbiguousParseForLHS`. `docs/TEST-SUITES.md` §8.3 — "42 is not 'any failure'"
— applies one level down: the right *exit code* with the wrong *error code* is
still a wrong answer. That is the single highest-yield item on this list and it
belongs to whoever owns the parser's error reporting.

---

## 6. Harness validation against the real Agda binary

Unchanged since the first reading and not re-run: it costs ~16 minutes of a
machine four other agents are using, nothing in `crates/conformance` changed,
and the oracle's own verdicts do not drift. Reproduced here so this document
stands alone.

```
suite             total   pass   fail  error timeout  oom  unsupported   skipped
--------------------------------------------------------------------------------
Bugs                 14     12      1      0       0    1            0         0
BuildFail             4      4      0      0       0    0            0         0
BuildSucceed          8      8      0      0       0    0            0         0
CubicalSucceed        1      0      1      0       0    0            0         0
Fail               1857   1811     37      0       1    0            0         8
Interaction         520    375     90      0       0    0            0        55
LibSucceed           25      0      0      0       0    0            0        25
Succeed            2069   2022     19      0       0    1            0        27
UserManual           55     55      0      0       0    0            0         0
--------------------------------------------------------------------------------
TOTAL              4553   4287    148      0       1    2            0       115

4287 / 4438 of attempted cases passing (96.6%)
```

Per-suite, of attempted cases: `Succeed` 99.0%, `Fail` 97.9%, `Bugs` 85.7%,
`UserManual`/`BuildFail`/`BuildSucceed` 100%, `Interaction` **80.6%**.
`Interaction` is the weak spot by a wide margin and is where harness work would
pay off next.

The oracle's exit-code histogram is the shape §3.2 has to grow into:

```
   2570  0     success
      1  1     UnknownError
   1838  42    TCMError (an ordinary type/scope/parse error)
      8  71    OptionError
     16  120   internal error
      2  251   GHC RTS heap overflow
```

Oracle peak RSS over 4438 measured cases: median 127.6 MiB, p95 148.6 MiB, max
2.0 GiB (`Succeed/Issue1108`). Set that beside ragda's median of 9.1 MiB and
remember what the two columns are doing: one is type checking and one is not.
`docs/BENCHMARKS.md` §1 has the only comparison of the two that is currently
defensible, and it is a comparison at *scope-check* depth on both sides.

---

## 7. Corrections to the first reading

Stale is expected. These were **wrong**, and are recorded so the same mistake
is not made twice.

### 7.1 "`crates/agda-syntax` does not compile" — was true, is now false, and
was the document's stated top blocker

The first reading's §8 opened with it in bold and built a four-step plan on it.
`CARGO_BUILD_JOBS=2 cargo test --workspace` now reports **1863 passing, 0
failing**. All four steps of that plan are done: `agda-syntax` compiles,
`agda-cli` accepts every flag in `suite::plan` (exit 71 went 4384 → 0), it
answers `--conformance-capabilities`, and it exits 86 rather than 0 for an
unimplemented stage.

### 7.2 "Mikan has never been built on this machine" — contradicted by its own
companion document

§7 of the first reading said Mikan "has never been built on this machine" and
priced the consequences. The previous `docs/BENCHMARKS.md`, committed in the same
session, says Mikan "was built during this session" and gives the path and
version. Both cannot be true. The binary exists, runs, and reports
`Agda version 2.9.0-3cfbd4e`. Everything §7 said the missing oracle *costs* is
still unpaid — the mikan side of the harness is still unvalidated, because
`./scripts/conformance.sh reference mikan` has still never been run — but the
reason is now "nobody ran it", not "it cannot be run". Two documents written
in one session disagreeing about whether a binary exists is a process failure,
and the fix is that this one names its sources.

### 7.3 `rss_backend` reports a path that does not exist on this host — still
open

`crates/conformance/src/main.rs:665` writes the JSON provenance field as

```rust
rss_backend: format!("/usr/bin/time ({:?})", tw.flavor)
```

— a hard-coded literal. So every `*.json` this harness has ever written records
`"rss_backend": "/usr/bin/time (Gnu)"`, while `conformance selftest` on the same
host correctly prints `/run/current-system/sw/bin/time`. **The measurement is
right and the label is wrong.** It is cosmetic today and dangerous tomorrow:
the first reading's §6.1 is a whole section about a hard-coded `/usr/bin/time`
silently zeroing every RSS number, and the *fix* left a second hard-coded
`/usr/bin/time` behind in the field that says where the number came from. Not
changed here because `crates/conformance` is outside this session's scope; it
is two tokens (`tw.path.display()`).

### 7.4 Two defects the first reading raised as interface requests are fixed

* §6.3 "`ragda` and the harness disagree on the unimplemented exit code" —
  settled on **86**, which is what `ragda --help` documents and what all 3983
  cases now return.
* §6.4 "`ragda` exits 0 while reporting an unimplemented stage" — fixed;
  a default run exits 86.

### 7.5 What remains open from the first reading

`+RTS` blocks in per-case `.flags` files are still passed through verbatim (5
agda cases, 5 mikan), so those ten cases can never pass a Rust binary. Still
deliberate, still ten cases out of 4553, still a contract decision rather than
a bug.

---

## 8. Machine conditions

This box has 12 cores and was shared with four other agents throughout. Load
average during the conformance runs was 2.1 to 9.2, and at several points two
other agents were running `cargo test --workspace` at once. Consequences:

* **Case counts, exit codes and outcomes are unaffected** — they are
  deterministic, and two consecutive identical runs still diff to zero.
* **Peak RSS is essentially unaffected**; it is a high-water mark, not a rate.
* **Wall clock is not defensible to better than a factor of two.** The 62.3 s
  and 22.4 s figures in §3.1 are recorded because they are what happened, not
  because they are a benchmark. `docs/BENCHMARKS.md` is where timing lives, and
  it says the same thing about itself.

---

## 9. What the missing Mikan oracle still costs

Mikan is built (§0) but `./scripts/conformance.sh reference mikan` has still
never been run, so the mikan half of the harness — its 3575-case inventory, its
`cleanOutput` variant, its 428-case `Interaction` suite, its `Perf` suite — has
**never been confirmed against the implementation it models.** For the agda
half that confirmation is 96.6% (§6). For mikan it is absent, and §3.5 has just
shown that the mikan column can produce a large, plausible-looking number that
means nothing.

Substituting `agda` for `mikan` does not work, and the size of the gap is
measured rather than guessed:

```bash
./target/debug/conformance run --repo mikan --suite Fail,Bugs \
    --reference /run/current-system/sw/bin/agda --fdebug ...
# -> 6 / 1503 attempted passing (0.4%)

ln -sf /run/current-system/sw/bin/agda /tmp/mikan     # same binary, new name
./target/debug/conformance run --repo mikan --suite Fail,Bugs \
    --reference /tmp/mikan --fdebug ...
# -> 262 / 1503 attempted passing (17.4%)
```

against 97.9% for the matched agda pairing. The jump from 0.4% to 17.4% is not
a bug in either side: mikan's `cleanOutput` contains
`[ (agda, "mikan") | agda /= "mikan" ]` (`~/mikan/test/Utils.hs:318`), an
unanchored substitution of the binary's own name, so an oracle literally named
`agda` rewrites every `Foo.agda:3.1-5.14:` to `Foo.mikan:3.1-5.14:`. **Name the
oracle binary `mikan`.**

**Cost to fix, now that the binary exists:** one command.

```bash
AGDA_BIN=/home/steven/mikan/dist-newstyle/build/x86_64-linux/ghc-9.10.3/Mikan-2.9.0/x/mikan/build/mikan/mikan \
  CARGO_BUILD_JOBS=2 JOBS=4 TIMEOUT=60 MAX_RSS=2G \
  ./scripts/conformance.sh reference mikan
```

(the binary's filename is already `mikan`, so the §9 trap does not apply). It
was not run here because it costs ~16 minutes on a contended box and this
session's budget went to the timing work in `docs/BENCHMARKS.md`. It is the
single highest-value unrun command in the project.

---

## 10. The shortest route to the first non-zero digit

The first reading's blocker list is spent (§7.1). The new one is short:

1. **The five unported `Rules/` files** — `Decl`, `Def`, `Data`, `Record`, `LHS`
   — and the post-passes behind them (`checkSolvedMetas`, termination,
   positivity, coverage, confluence). `crates/agda-tc` elaborates *expressions*
   now and reaches the elaborator on 76% of `Succeed` (§3.6), but
   `typecheck.rs` has no success arm until those land, so no case can reach a
   verdict. This gates every suite and nothing else on this list can move the
   headline.
2. **`--vim`** (§3.3). One flag, and the entire `Succeed` column stops reporting
   an option refusal where it should report a pipeline stage. Emitting nothing
   would be wrong; emitting the `.vim` highlighting file upstream writes is a
   day's work and unblocks 2001 cases' worth of honest attribution.
3. **The four mixfix error codes** (§5.4). 44 of the 302 golden mismatches, one
   change, and the only item here that improves a *measured* number today.
4. **`--dialect`** (§3.5). Until it exists the mikan column is unvalidated in
   both directions and should be read as a smoke test, not a score.

Only (1) can move the headline off zero. (2), (3) and (4) move the
*attribution*, which is what the headline is made of.

And one item that is not about conformance at all but outranks (2)-(4) on
severity: `docs/BENCHMARKS.md` §1.45 records `ragda` consuming **10 GiB on a
sixteen-line file** that `agda` checks in 0.05 s and 118 MiB. A soundness-first
port that OOMs on one definition is not going to be judged on its pass rate.

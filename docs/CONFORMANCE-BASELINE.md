# Conformance baseline — 2026-09-11

The first scoreboard reading taken against real reference checkouts. Before
today `scripts/conformance.sh` could not be pointed at anything, because
`~/agda` and `~/mikan` were absent from this machine; this document is what it
says now that they are present.

**The headline is zero, and that is the correct answer.** `ragda` has no type
checker and its option table rejects the first flag every suite passes it, so
every case is `unsupported`. Nothing here was tuned to make the number look
better; the harness defects found along the way are recorded in §6, each with
what it cost and which direction it moved the number.

`docs/BASELINE.md` is a different measurement (process-footprint floor, taken on
a Darwin host). This document is the *suite* scoreboard. `docs/TEST-SUITES.md`
is the contract both implement.

---

## 0. What the numbers are pinned to

| | value |
|---|---|
| `ragda` commit | `a7b7f865cee34cbebe5972414e2f04a58e2a0851` (branch `port/parser-reconciliation`) |
| plus | uncommitted changes to `crates/conformance/src/{main,measure,suite}.rs` and `docs/{TEST-SUITES,BASELINE,NEXT-SESSION}.md` — the three fixes of §6, which affect what can be *measured* and how an unimplemented stage is *classified*, never whether an answer is right |
| `~/agda` | `0140ddcb52` |
| `~/mikan` | `3cfbd4e8ee` |
| oracle | `agda` 2.9.0 at `/run/current-system/sw/bin/agda`, built with `debug` (so `--fdebug` applies) |
| host | Linux 6.18.46, x86_64, 12 cores, 31 GiB RAM |
| rusage backend | `/run/current-system/sw/bin/time` (GNU), sampler `/proc` |

`~/agda/std-lib` and `~/agda/cubical` exist but are **empty** — the submodules
are not initialised. That costs the 25 `LibSucceed` cases and the 1
`CubicalSucceed` case (see §6.2).

---

## 1. Commands

Every number below comes from one of these. They are the whole reproduction
recipe; no hand-editing of results was involved.

```bash
# 0. host sanity: RSS/timeout/kill machinery
CARGO_BUILD_JOBS=2 ./scripts/conformance.sh selftest

# 1. case inventory, both repositories
CARGO_BUILD_JOBS=2 ./scripts/conformance.sh list

# 2. the baseline itself  (writes target/conformance/{agda,mikan}.json)
rm -rf target/conformance
CARGO_BUILD_JOBS=2 JOBS=6 TIMEOUT=60 ./scripts/conformance.sh agda
CARGO_BUILD_JOBS=2 JOBS=6 TIMEOUT=60 ./scripts/conformance.sh mikan

# 3. harness validation against the real Agda binary
#    (writes target/conformance/agda-reference.json; ~16 min wall)
CARGO_BUILD_JOBS=2 JOBS=4 TIMEOUT=60 MAX_RSS=2G ./scripts/conformance.sh reference agda

# 3b. the specific claim in docs/NEXT-SESSION.md, on its own
./target/debug/conformance run --repo agda --suite Fail,Bugs \
    --reference /run/current-system/sw/bin/agda --fdebug \
    --jobs 4 --timeout 60 --max-rss 2G --quiet

# 4. ours vs the oracle
CARGO_BUILD_JOBS=2 ./scripts/conformance.sh compare agda
```

Exit-code histograms are read out of the JSON:

```bash
awk '/"cases": \[/{c=1} c' target/conformance/agda.json \
  | grep -o '"exit_code": [-0-9]*' | awk '{print $2}' | sort -n | uniq -c
```

**Do not** run `scripts/baseline-large.sh` or anything else that processes
agda-stdlib or the Cubical library as a whole on this machine; those declare
4–32 GB heap ceilings. Everything in this document runs on individual test
*files*.

---

## 2. Case inventory

`./scripts/conformance.sh list`, after the base-name collapse of
`docs/TEST-SUITES.md` §1.4 and before the disable-filters of §1.8:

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

The mikan column matches `docs/TEST-SUITES.md` §7 exactly. The agda runnable
total is 4553, one less than the 4554 recorded there, because §7 was written
before the `CubicalSucceed` submodule probe was corrected (§6.2) — that case is
now `skipped` rather than attempted. §7's claim of "169 skipped under the
default filters" still holds, and is reproduced in §3.5.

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

`0 / 4553 passing (4384 unsupported, 169 skipped)`. There is no
`pass / attempted` line, because nothing was attempted: `attempted` is zero.

Cost of the run: 22.8 s of child wall clock across 6 jobs, 4.0 s of harness
wall clock. Peak RSS over 4384 measured cases: **median 2.4 MiB, p95 2.5 MiB,
max 2.5 MiB**. (The "case that produced the maximum" is a near-universal tie at
2.5 MiB and varies between runs; it carries no information.) That number is real
but means almost nothing yet — it is the footprint of parsing a command line and
exiting.

### 3.2 Exit-code histogram, agda suites

```
   4384  71
```

One bar. Exit 71 is `OptionError` (`docs/TEST-SUITES.md` §1.2). Every executed
case died in option parsing before opening a file; 169 skipped cases were never
executed and carry no exit code. This is why the run is fast and why the peak
RSS is 2.4 MiB.

### 3.3 mikan suites — 0 / 3575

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

Exit-code histogram: `3519  71`. Same single bar, same cause. Peak RSS median
2.4 MiB, max 2.5 MiB. 18.3 s of child wall clock, 3.2 s of harness wall clock.

### 3.4 Why every case is `unsupported` rather than `fail`

Two independent reasons, and either alone would be sufficient:

```
$ ./target/debug/ragda --conformance-capabilities
Error: Unrecognized option:
--conformance-capabilities
Run 'ragda --help' for help on command line options.
$ echo $?
71
```

1. `ragda` does not answer the capability handshake, so the harness credits it
   with nothing (`docs/TEST-SUITES.md` §9.2). The run log says so out loud:
   `binary does not answer --conformance-capabilities (exit Some(71), 109 bytes
   of output) -> all cases unsupported`.
2. Even with the handshake bypassed, every suite's argument list contains flags
   `ragda` does not have (`--ignore-interfaces`, `--no-libraries`,
   `--double-check`, `--vim`, `-vwarning:1`, `--ghc-flag=…`), so it exits 71
   before reading the input file.

### 3.5 Skip breakdown, agda suites

169 cases, none of which enter the pass-rate denominator:

| count | reason |
|---:|---|
| 35 | `Interaction` driver is a shell script (`X.sh`) |
| 25 | missing submodule `std-lib` (`LibSucceed`) |
| 20 | `Interaction` driver is a Haskell program (`X.hs`) |
| 6 | customised `Fail` driver (`Fail/Tests.hs:41-50`) |
| 1 | missing submodule `cubical` (`CubicalSucceed`) |
| 54 | upstream-disabled `fdebug` patterns |
| 28 | upstream-disabled `exec` patterns |

For mikan's 56: 37 `fdebug`, 7 always-disabled, 6 customised `Fail`, 5 `exec`,
1 missing `cubical` submodule. Passing `--fdebug` (as `scripts/conformance.sh reference` does, because the
installed binary *is* a debug build) moves most of the `fdebug` group back into
the denominator.

---

## 4. Harness validation against the real Agda binary

This is what makes the zero above trustworthy: the same plumbing, pointed at
`agda` 2.9.0, should reproduce upstream's own verdicts.

### 4.1 The documented claim, reproduced exactly

`docs/NEXT-SESSION.md:122` claims 97.9% on the 1871 `Fail`+`Bugs` cases.
Command 3b above:

```
suite             total   pass   fail  error timeout  oom  unsupported   skipped
Bugs                 14     12      1      0       0    1            0         0
Fail               1857   1811     37      0       1    0            0         8
TOTAL              1871   1823     38      0       1    1            0         8

1823 / 1863 of attempted cases passing (97.9%)
```

**Confirmed to the decimal.** Peak RSS over 1727 measured cases: median
115.5 MiB, p95 134.8 MiB, max 2.0 GiB (`Bugs/LongList`, which is the case whose
`+RTS -M` cap the harness translates into `--max-rss`, and which duly lands in
the `oom` column).

### 4.2 All runnable suites under the oracle

Command 3. This run predates the `CubicalSucceed` fix of §6.2, so its one
`CubicalSucceed` failure is the spurious one described there; everything else is
as measured.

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

Per-suite pass rate of attempted cases: `Succeed` 2022/2042 = 99.0%, `Fail`
1811/1849 = 97.9%, `Bugs` 12/14 = 85.7%, `UserManual` / `BuildFail` /
`BuildSucceed` 100%, `Interaction` 375/465 = **80.6%**. `Interaction` is the
weak spot by a wide margin and is where harness work would pay off next.

Cost: 1212.6 s of child wall clock across 4 jobs, 1050.4 s of child CPU,
304.1 s of harness wall clock. Peak RSS over 4438 measured cases: **median
127.6 MiB, p95 148.6 MiB, max 2.0 GiB** (`Succeed/Issue1108`). Set that beside
`ragda`'s 2.4 MiB median in §3.1 and remember that `ragda` is not doing any of
the work yet — the comparison becomes meaningful only when both columns
typecheck.

Exit-code histogram for the same run — the shape a working implementation
produces, and the thing §3.2 has to grow into:

```
   2570  0     success
      1  1     UnknownError
   1838  42    TCMError (an ordinary type/scope/parse error)
      8  71    OptionError
     16  120   internal error
      2  251   GHC RTS heap overflow (Succeed/Issue2147, Succeed/Issue2159; §6.5)
```

4435 codes for 4438 attempted cases: the three killed cases
(`Fail/Issue8699Prop` timed out, `Succeed/Issue1108` and `Bugs/LongList`
exceeded the RSS ceiling) died on a signal and have no exit code at all.

Two bars carry almost everything: 2570 cases exit 0 and 1838 exit 42.
`docs/TEST-SUITES.md` §8.3 — "42 is not 'any failure'" — is visible here as the
8 + 16 + 1 cases that upstream expects to fail some *other* way, and which a
port that mapped every rejection onto 42 would get wrong.

### 4.3 What the residual disagreement means

The oracle does not score 100% against its own suite, and should not be expected
to: the installed binary is a *release* of 2.9.0 while `~/agda` is a checkout
that has moved on, some upstream golden `.err` files are stale relative to the
code that generates them (`docs/NEXT-SESSION.md:106-109`), and 55 of the
`Interaction` cases have drivers the harness deliberately does not run. The
residual is the harness's own error bar, and it is the right thing to keep
watching: if a change to the harness *raises* our score and lowers the oracle's,
the change is wrong.

---

## 5. Are the honesty properties still true?

All three hold. Each was checked by experiment, not by reading the code. The
probes are five one-page shell scripts; the only things that vary between them
are whether they answer `--conformance-capabilities` and what they do
afterwards. None of them typechecks anything.

### 5.1 A pass requires the capability handshake — **HOLDS**

The decisive experiment is the same do-nothing stub run twice.

```bash
# a stub that exits 0 in silence and ignores --conformance-capabilities
printf '#!/usr/bin/env bash\nexit 0\n' > /tmp/stub-silent.sh; chmod +x /tmp/stub-silent.sh

./target/debug/conformance run --repo agda --suite Succeed \
    --binary /tmp/stub-silent.sh --no-build --limit 40 --quiet
# -> Succeed 40: 0 pass, 0 fail, 40 unsupported

./target/debug/conformance run --repo agda --suite Succeed \
    --binary /tmp/stub-silent.sh --no-build --limit 40 --quiet --assume-capable
# -> Succeed 40: 37 pass, 3 fail        <-- the gate is load-bearing
```

A stub that *does* answer the handshake (`conformance-capabilities 1` /
`suites: Succeed Fail`) and then does nothing at all scores identically to
`--assume-capable`, 37/40 — the handshake is a declaration of intent, and the
harness takes the binary at its word once given.

Scaled to the whole suite, that is the size of the lie the handshake prevents:

```
# do-nothing stub that answers the handshake, full Succeed+Fail+Bugs
suite             total   pass   fail  error timeout  oom  unsupported   skipped
Bugs                 14      0      0      0       0    0           14         0
Fail               1857      0   1837      0       0    0            0        20
Succeed            2069   1849    152      0       0    0            0        68
TOTAL              3940   1849   1989      0       0    0           14        88

1849 / 3940 passing (14 unsupported, 88 skipped)
1849 / 3838 of attempted cases passing (48.2%)
```

**1849 of 2001 attempted `Succeed` cases (92.4%) pass on silence alone**, for an
apparent **48.2%** across `Succeed`+`Fail`+`Bugs`. `docs/TEST-SUITES.md` §8.1
estimates 1908 for `Succeed`; the measured figure is 1849 — the estimate was
slightly pessimistic, but the order of magnitude of the temptation is exactly as
advertised. Note also that the stub advertised only `Succeed Fail`, and the
14 `Bugs` cases came back `unsupported` — the handshake is per-suite, not
all-or-nothing.

### 5.2 "unimplemented" is counted separately from "wrong" — **HOLDS**

Same handshake answer in both stubs; only the behaviour differs.

```
# stub answers the handshake, then exits 3 silently ("not implemented")
Succeed  40 total:  0 pass,  0 fail, 40 unsupported

# stub answers the handshake, then prints "banana split error" and exits 42
Succeed  40 total:  0 pass, 40 fail,  0 unsupported
```

Same handshake, same 40 cases; the only difference is exit 3 in silence versus
exit 42 with a line of wrong output — and the two land in different columns,
40/40 each way.

Clean separation, in both directions: an unimplemented stage never inflates
`fail`, and a wrong answer never hides in `unsupported`. `unsupported` is
excluded from the pass-rate denominator, `fail` is not. The inference is
disabled for `--reference` runs, so a genuine Agda message containing the words
"not implemented" cannot launder an oracle failure
(`crates/conformance/src/main.rs`, `if mode == "candidate"`).

### 5.3 Under `-v0` a passing test prints nothing — **HOLDS**

Checked against the oracle, using the exact argument list
`crates/conformance/src/suite.rs` builds for a `Succeed` case:

```bash
cd ~/agda && agda -v0 -itest/Succeed -itest/ test/Succeed/Abstract.agda \
    -vimpossible:10 -vwarning:1 --double-check --ghc-flag=-outputdir=/tmp/od \
    --no-libraries --ignore-interfaces --vim
# exit 0, 0 bytes on stdout+stderr
```

Zero bytes, exit 0. This is the property that makes §5.1 necessary rather than
paranoid.

The harness's own console output has the matching discipline: it never names an
individual case, whether the case passed or failed — only per-suite aggregate
counts, and per-case detail exclusively in `--json`. A 5-case all-pass run and a
5-case all-fail run produce byte-identical output apart from which column the 5
lands in.

### 5.4 Also checked

* `conformance selftest` passes on this host: peak RSS for a child with a known
  256 MiB footprint reads back as 259.3 MiB via the `time` wrapper; the timeout
  killer fires at 0.3 s; `time`'s own diagnostics are stripped from the child's
  stderr and do not leak into golden comparison.
* `cargo test -p conformance`: 47 passed, 0 failed.
* Two consecutive identical `./scripts/conformance.sh agda` runs produce
  `vs baseline: +0 newly passing, -0 regressions, 0 other changes, 0 added, 0
  removed`. The scoreboard is deterministic, so a future diff means something.
* Case ordering is by path, not mtime (`docs/TEST-SUITES.md` §9.5), which is
  what makes the previous point possible.
* `unsupported` cases cannot flatter the differential ratios.
  `./scripts/conformance.sh compare agda`, with today's all-`unsupported`
  candidate side and the 4287-pass oracle side, reports
  `(0 paired cases) — No case was executed by both runs, so there is nothing to
  compare yet` rather than inventing a favourable memory ratio out of 4384 cases
  that never ran.
* Exit code 86 alone is enough. A stub that answers the handshake, prints
  *nothing*, and exits 86 is scored 40/40 `unsupported` — the code is honoured
  on its own, without relying on the `"unimplemented"` text marker (§6.3).

---

## 6. Defects found in the apparatus

Reported rather than worked around. Three were fixed (§6.1–§6.3); two belong to
other crates or to a decision that is not ours (§6.4–§6.5) and are left alone.
None of the fixes can turn a wrong answer into a right one.

### 6.1 `time(1)` was looked for only at `/usr/bin/time` — fixed

`TimeWrapper::detect` hard-coded `/usr/bin/time`. This host is NixOS: there is
no `/usr/bin` at all, and GNU time lives at `/run/current-system/sw/bin/time`.
Detection therefore failed, and with the sampler unable to see a process that
lives less than its 25 ms polling interval, **every peak-RSS and CPU-time number
in a `ragda` run was `unavailable`** — including at a 1 ms sampling interval,
because `ragda` exits in ~5 ms. `crates/conformance/src/measure.rs` now probes
`$CONFORMANCE_TIME`, `/usr/bin/time`, `/usr/bin/gtime`, then `time`/`gtime` on
`$PATH`, and silences the BSD/GNU flavour probes so the rejected `-l` no longer
prints to the console. This is why §3.1 has RSS numbers at all.

No verdict changes: the wrapper contributes measurements only.

### 6.2 `CubicalSucceed` did not detect its missing submodule — fixed

`LibSucceed` probed `std-lib/src` (correct: an uninitialised submodule leaves an
*empty directory* behind). `CubicalSucceed` probed `cubical`, the mount point,
which exists. So its one case was not skipped, was attempted, and failed —
spuriously, since the Cubical library is not there to import. It now probes
`cubical/Cubical`.

Effect: agda `--suite runnable` goes from 4554 to 4553 attempted cases and that
one case moves from `fail` to `skipped(missing-submodule)`. This *raises* the
oracle's pass rate by one case (4287/4438 → 4287/4437), which is why it is
called out here rather than quietly absorbed: `ragda`'s score is unaffected
(0 either way). Verified after the fix:

```bash
./target/debug/conformance run --repo agda --suite CubicalSucceed \
    --reference /run/current-system/sw/bin/agda --fdebug --quiet
# -> CubicalSucceed 1: 0 pass, 0 fail, 1 skipped
```

### 6.3 `ragda` and the harness disagree on the "unimplemented" exit code — partly mitigated

`docs/TEST-SUITES.md` §9.2 and the harness said exit **3**. `ragda --help`
documents exit **86** for "a pipeline stage is not implemented yet". Neither
number appears in any golden file in either reference repository
(`grep -rho 'ExitFailure [0-9]*' ~/agda/test` yields only 1, 42, 71 and 120), so
the harness now accepts both — the failure mode worth avoiding is scoring an
unimplemented stage as a *wrong answer*. Before the change, a binary that exited
86 without also printing the word "unimplemented" was scored 40/40 `fail`; it is
now scored 40/40 `unsupported` (§5.4).

**Interface request to whoever owns `crates/agda-cli`:** pick one number and
say so. 86 is fine; it is already in `--help`.

### 6.4 `ragda` exits 0 while reporting an unimplemented stage — not fixed (not our crate)

```
$ ./target/debug/ragda -v0 -i ~/agda/test/Succeed ~/agda/test/Succeed/Abstract.agda
ragda: unimplemented: lex: the lexer is not in this build (…; rebuild with --features lexer)
$ echo $?
0
```

Exit **0** with an error on stderr, contradicting its own documented 86. The
harness still classifies this correctly, but only because `"unimplemented"` is
one of the textual markers in `UNSUPPORTED_MARKERS` — the exit-code path is
dead. A binary that printed nothing and exited 0 here would be scored as a
*pass* by any harness that trusted exit codes, which is the whole reason §5.1
exists. **Interface request to `crates/agda-cli`:** exit non-zero.

### 6.5 `+RTS` blocks in per-case `.flags` files are passed through verbatim — reported, deliberately not changed

`docs/TEST-SUITES.md` §8.12 says the harness translates upstream's `+RTS -M…`
heap caps into its own `--max-rss` accounting, because a Rust binary has no RTS.
That is true only for the caps the harness hard-codes per suite (`LibSucceed`,
`CubicalSucceed`, mikan's `Perf`). Caps that arrive from a per-case `.flags`
file are handed to the binary as written:

```
$ cat ~/agda/test/Succeed/Issue2147.flags
+RTS -M10M -A1M -RTS
```

Five agda cases and five mikan cases do this. Consequences:

* Under `--reference`, real `agda` honours the cap and exits **251** (GHC RTS
  heap overflow) — the two `251`s in the §4.2 histogram, counted as honest
  `fail`s rather than `oom`s, because the child enforced its own limit before
  the harness's post-hoc RSS check could classify it.
* Under a Rust binary these ten cases can **never** pass: `+RTS` is not an
  option `ragda` will ever have, so they will exit 71 forever.

Left alone on purpose. The consistent fix — translate `.flags`-sourced
`+RTS -M<n>` into `--max-rss` and strip the block — would change what the
*oracle* is asked to do, and so change reference numbers upward. That is a
semantic call about what "reproducing upstream" means, not a bug fix, and it
belongs to whoever owns the contract. The narrow version (translate for
candidate runs, keep pass-through for `--reference`) is 10 cases out of 4553 and
can wait until they are the ones in the way.

---

## 7. What the missing Mikan oracle costs

Mikan has never been built on this machine (`docs/MIKAN-DIVERGENCE.md:992`: "I
did not build either checker to confirm"), so §4 has no counterpart for the
mikan suites. Concretely, three things are lost.

**1. The mikan side of the harness is unvalidated.** The 3575-case mikan
inventory, its `cleanOutput` variant (`docs/TEST-SUITES.md` §6.1), its 428-case
`Interaction` suite and its `Perf` suite with a 32 MB ceiling are all
implemented from the Haskell sources and *nothing has ever confirmed they
reproduce upstream's verdicts*. For the agda suites that confirmation is 96.6%.
For mikan it is absent. A silent bug in mikan-specific normalisation would look
exactly like a port defect.

**2. Substituting `agda` does not work.** Measured, so the size of the gap is
known rather than guessed:

```bash
./target/debug/conformance run --repo mikan --suite Fail,Bugs \
    --reference /run/current-system/sw/bin/agda --fdebug --jobs 2 \
    --timeout 60 --max-rss 2G --quiet
# -> 6 / 1503 attempted passing (0.4%)

ln -sf /run/current-system/sw/bin/agda /tmp/mikan     # same binary, new name
./target/debug/conformance run --repo mikan --suite Fail,Bugs \
    --reference /tmp/mikan --fdebug --jobs 2 --timeout 60 --max-rss 2G --quiet
# -> 262 / 1503 attempted passing (17.4%)
```

Against **97.9%** for the matched agda pairing — a gap of **80 percentage
points**, i.e. four fifths of Mikan's `Fail` suite cannot be adjudicated by an
Agda oracle at all. The divergence is dominated by the
`Set`→`Type` rename (`agda` reports `Not in scope: Type` where the golden
expects the real error further down the file) plus error-message drift across
the 273 post-fork commits.

The jump from 0.4% to 17.4% is itself instructive, and the harness is *faithful*
in both readings. Mikan's `cleanOutput` contains
`[ (agda, "mikan") | agda /= "mikan" ]` (`~/mikan/test/Utils.hs:318`) — an
unanchored textual substitution of the binary's own name. Point it at a binary
literally named `agda` and every `Foo.agda:3.1-5.14:` in the output becomes
`Foo.mikan:3.1-5.14:`, so nothing matches. Upstream Mikan behaves identically;
it simply never names its binary `agda`. The lesson for anyone running
`--reference` against the mikan repo is: **name the oracle binary `mikan`**, or
the result is meaningless.

**3. No differential memory/time numbers for the mikan dialect.**
`conformance compare` needs both sides; for mikan there is only ours.

**Cost to fix:** build Mikan at `3cfbd4e8ee` once, install it as `mikan`, and
run `AGDA_BIN=/path/to/mikan ./scripts/conformance.sh reference mikan` —
`scripts/conformance.sh` uses `AGDA_BIN` for whichever repo you name, and the
binary's *filename* must be `mikan` for the reason above. Until then, treat
every mikan number in this document as measuring *our* behaviour only, with no
independent check that the expected behaviour is what the harness thinks it is.

---

## 8. The single biggest thing in the way

**`crates/agda-syntax` does not compile.**

```
$ CARGO_BUILD_JOBS=2 cargo build --workspace
error: could not compile `agda-syntax` (lib) due to 64 previous errors
```

`ragda` builds and runs only because `agda-cli`'s default feature set is empty
and does not depend on `agda-syntax`; its `literate`, `lexer` and
`driver-options` features are all off, and turning any of them on reproduces the
64 errors. So there is no path from a command line to a token stream in the
shipped binary at all.

That is upstream of everything else. The option table (being wired in parallel,
which will move the exit-code histogram off its single 71 bar) determines
whether a case gets *past* argument parsing; `agda-syntax` compiling determines
whether there is anything for it to get to. The shortest route to the first
non-zero digit is:

1. `agda-syntax` compiles (other agent's scope).
2. `agda-cli` accepts the flags in `suite::plan` — at minimum
   `--ignore-interfaces`, `--no-libraries`, `--double-check`, `--vim`,
   `-vwarning:1`, `-vimpossible:10`, `--ghc-flag=…`, and `-i` for multiple
   directories — and tolerates what it cannot act on yet rather than exiting 71.
3. `agda-cli` answers `--conformance-capabilities`, advertising only what is
   real. Advertising a suite it cannot do converts 1849 honest `unsupported`
   results into a fake 48.2%; see §5.1 for the exact size of that temptation.
4. `agda-cli` exits 86 (not 0) when a stage is unimplemented (§6.4).

Steps 2–4 are cheap and would let the scoreboard distinguish "parses" from
"typechecks" long before a type checker exists. Step 1 gates all of it.

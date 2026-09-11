# Reference baseline

Numbers the port has to beat. Measured with `scripts/baseline-agda.sh` against
the installed reference binary, on this machine (Darwin 25.5.0, aarch64, 8
cores).

This document is about *cost* (time and memory). For *correctness* — how many
of the 4553 agda and 3575 mikan test cases we pass — see
`docs/CONFORMANCE-BASELINE.md`.

```
$ agda --version
Agda version 2.9.0
Built with flags (cabal -f): enable-cluster-counting, optimise-heavily, debug
```

Note the reference binary is built with `optimise-heavily`, so these are
favourable numbers for it, not a debug build.

## Startup floor

A nine-line module defining `Nat` and `_+_`, with `--no-libraries`:

| metric        | Agda 2.9.0 |
|---------------|------------|
| wall clock    | 1.34 s (cold) |
| peak RSS      | **156 MB** |

Even a run that fails immediately on the module-name check costs ~148 MB. That
figure is the GHC runtime plus Agda's loaded state, and it is paid before any
user code is looked at. It is the clearest single illustration of why this port
treats memory as a primary goal: the floor is two orders of magnitude above what
the work requires.

## 40 cases from `test/Succeed`

Run with `--no-libraries --ignore-interfaces -i <testdir> -i test/Common`:

| metric              | Agda 2.9.0 |
|---------------------|------------|
| succeeded           | 38 / 40 (2 need flags the harness does not yet pass) |
| time, median        | 0.13 s |
| time, max           | 0.37 s |
| time, total         | 5.8 s |
| peak RSS, median    | **157 MB** |
| peak RSS, max       | **184 MB** (`AgdaAbstractMachine.agda`) |

Per-case data: [`baseline-agda-succeed.tsv`](baseline-agda-succeed.tsv).

## Reading these numbers

Peak RSS barely moves between a nine-line file and a real test case — the
variable part is small next to the fixed part. So there are two distinct wins
available, and they should be reported separately:

1. **The floor.** A Rust implementation with no managed runtime should start in
   single-digit megabytes. This is nearly free and worth 20-30x on small files.
2. **The growth.** The part that actually matters for hard developments, where
   Agda goes from ~150 MB to many gigabytes. Measuring this needs large inputs —
   the Cubical library and agda-stdlib checkouts — and it is where the term
   representation decisions in `docs/TYPECHECKER-DESIGN.md` are paid for.

The baseline above only establishes (1). A large-input baseline for (2) is being
measured separately; see `BASELINE-LARGE.md` when it lands.

## Reference numbers from the conformance harness

Measured by `crates/conformance` running the real `agda` 2.9.0 over the actual
suites, so these are per-case figures on the corpus we are graded against:

| metric | Agda 2.9.0 |
|---|---|
| peak RSS on `test/Fail`, median | **148 MiB** |
| peak RSS on `test/Fail`, p95 | 167 MiB |
| peak RSS, worst single case (`test/Bugs/LongList.agda`) | **4.2 GiB** |

The last row is the whole argument in one line: one 
test case, in the suite of *known bugs*, costs 4.2 GiB.

## What real developments already demand

The strongest evidence for (2) is what practitioners have *already* had to
declare. GHC heap ceilings found in the wild, in the build configuration of
developments on this machine:

| Development                  | Declared heap ceiling |
|------------------------------|-----------------------|
| agda-stdlib                  | `-M4.0G`              |
| cubical-categorical-logic    | `-M16G`               |
| Cubical                      | `-M32G`               |

A library that has to be given a 32 GB ceiling to check is not a library with a
performance problem; it is the failure mode this port exists to fix. These are
the numbers the Rust implementation is ultimately measured against, not the
157 MB figure above.

Two measurement notes for anyone re-running this:

* `~/cubical` and `~/Cubical` are the **same directory** — macOS's filesystem is
  case-insensitive. Do not count it twice.
* `cubical-categorical-logic/.claude/` holds 7802 `.agda` files of agent
  scratch. Exclude it from any corpus count or the input sizes are nonsense.

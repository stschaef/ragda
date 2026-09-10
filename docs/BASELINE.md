# Reference baseline

Numbers the port has to beat. Measured with `scripts/baseline-agda.sh` against
the installed reference binary, on this machine (Darwin 25.5.0, aarch64, 8
cores).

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

The baseline above only establishes (1). A large-input baseline for (2) is still
to be measured, and matters more.

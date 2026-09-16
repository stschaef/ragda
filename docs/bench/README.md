# Memory and time against `agda` and `mikan` — 2026-09-16

Regenerate with `scripts/bench-three-way.sh <out.tsv> <start> <count>`.
Raw data: `2026-09-16.rss-time.tsv`, columns
`case, ragda_kb ragda_s, agda_kb agda_s, mikan_kb mikan_s`.

## Method, and the controls that make it mean anything

- **Sample**: every 10th case of the 404 `test/Succeed` cases ragda passes at
  tip `9fb8b25` — 41 cases, chosen by position, not by hand.
- **Cold**: `--ignore-interfaces --no-write-interfaces` for all three, so no
  binary reads a cached interface the others do not have.
- **Sequential and alone**: one binary at a time, one case at a time. The box
  was otherwise idle (load < 1).
- **`ragda` gets `-i .../lib/prim`; `agda` and `mikan` must NOT** — passing it
  to them raises `AmbiguousTopLevelModuleName` and the run is meaningless.
  This mistake has cost three measurements in this project.
- **Control**: all three binaries were confirmed to exit **0** on a case from
  the sample before the numbers were believed. Without that, RSS is startup
  cost rather than work.
- Reference runs capped at `MemoryMax=10G` via `systemd-run`.

## Result

| | mean peak RSS | vs ragda |
|---|---|---|
| **ragda** | **15.6 MB** | — |
| `agda` 2.9.0 | 118.0 MB | **7.6× heavier** |
| `mikan` 2.9.0 | 64.1 MB | **4.1× heavier** |

ragda is lighter than `agda` on **41 of 41** cases and lighter than `mikan` on
**40 of 41**. Worst-case ragda peak in the sample: **88.8 MB**.

| | total wall, 41 cases | vs ragda |
|---|---|---|
| **ragda** | **0.44 s** | — |
| `agda` | 3.94 s | 9.0× |
| `mikan` | 1.73 s | 3.9× |

## What this does and does not establish

**The memory result is solid.** It is a per-case peak-RSS comparison on
identical inputs with a verified control, and the margin (4–8×) is far larger
than any plausible measurement noise.

**The time result is directional only.** `/usr/bin/time`'s `%e` has 10 ms
granularity and most ragda runs land at 0.00–0.01 s, i.e. at or below the
floor. The *sum* over 41 cases is meaningful; any individual multiple is not.
For a defensible speed number use `hyperfine` on a single larger case.

**It covers only cases ragda already passes**, which are by construction the
smaller and simpler end of the corpus. It says nothing about how the port
behaves on the 1598 `Succeed` cases it does not yet pass, and nothing about
whole-library loads — which must not be benchmarked here anyway (OOM risk on a
32 GB box).

---

# CORRECTION (same day): the speed claim does not survive `hyperfine`

The table above sums wall time over the sample and reports ragda 9.0× faster
than `agda` and 3.9× faster than `mikan`. **That aggregate is misleading and
should not be quoted.**

**95% of ragda's runs in the sample (39 of 41) land at or below `%e`'s 10 ms
floor.** What the sum actually compares is *process startup*: `agda` cannot go
below ~100 ms, `mikan` ~35 ms, ragda ~5 ms. That is a real user-visible
benefit, but it is not typechecking throughput, and presenting it as a speed
multiple overstates the result.

Measured with `hyperfine` (warmup 2, ≥10 runs, all three controlled to exit 0)
on the only two cases in the 404-case passing set where real work dominates:

| case | ragda | `agda` | `mikan` |
|---|---|---|---|
| `Issue2159` | 344.0 ms ± 2.2 | 370.1 ms ± 8.3 | **105.3 ms ± 2.9** |
| `Issue2147` | 189.4 ms ± 6.4 | 232.4 ms ± 12.4 | **69.5 ms ± 5.4** |

> **`mikan` is 2.7–3.3× FASTER than ragda on both.** ragda beats `agda` by only
> 1.1–1.2× once startup is excluded.

Memory reverses on the heaviest case too: on `Issue2159` ragda peaks at
**88.8 MB** against `mikan`'s **65.1 MB**. That is the 1 of 41 where ragda was
not the lightest, and it is the largest case in the sample — the direction that
matters.

## What to conclude

- **Memory: better, on typical corpus cases, against both.** 4–8× on the 40
  small cases. Not established at scale; the one large case goes the other way
  against `mikan`.
- **Startup: much better.** ~5 ms vs ~35/~100 ms. Real, but say "startup", not
  "faster".
- **Throughput: NOT better.** Roughly at parity with `agda`, and materially
  behind `mikan`.

`mikan` is the faster implementation on real work and this port is not close to
it. Any claim that ragda is "demonstrably faster" is, on this evidence, false
for throughput and true only for startup and for small-file memory.

## Why the sample could not show this

The 404 cases ragda passes are the *simple* end of the corpus — exactly two
have enough work to exceed `agda`'s startup floor. **A throughput comparison
cannot be made from cases this port already passes**, and will not become
meaningful until it passes substantially harder ones.

---

# MEASUREMENT HAZARD: `agda`'s cost depends on the working directory

Found while trying to build a scaling experiment. The **same** `agda`
invocation, on the **same** file, with the same flags and the same `-i` path,
differs by **13× in time and 20× in memory** depending only on `cwd`:

```
$ cd /home/steven/ragda
$ agda --ignore-interfaces --no-default-libraries \
       -i $AGDA/test/Succeed $AGDA/test/Succeed/Issue2159.agda
  0.39 s   123 MB      (3 runs, consistent)

$ cd /tmp && <the same command>
  4.91 s  1762 MB
```

No `_build` is written in either case, `AGDA_DIR` is unset, and a second run
in the slow configuration is still slow (so it is not cold-vs-warm). Copying
the file to a fresh directory reproduces the slow mode; adding
`test/Succeed` to the include path does not rescue it. **I did not identify
what `cwd` is a proxy for.**

## What this invalidates, and what survives

**Invalidated:** any claim about `agda`'s *absolute* resource use from this
harness, and therefore the ragda-vs-`agda` multiples in the table above. The
numbers there were taken with `agda` in its fast, low-memory mode; it has
another mode 13×/20× worse and the harness does not control which.

**Survives:** the ragda-vs-`mikan` comparison, which is the one that goes
against this port. All three binaries were run from the same `cwd`, in the
same configuration, in the same `hyperfine` invocation:

| case | ragda | `mikan` |
|---|---|---|
| `Issue2159` | 344.0 ms | **105.3 ms** |
| `Issue2147` | 189.4 ms | **69.5 ms** |

`mikan` being 2.7–3.3× faster than ragda on real work is **not** affected by
this hazard.

## Rule for future benchmarking here

Pin the working directory, and **report it**. A benchmark of this port against
`agda` that does not state `cwd` is not reproducible. Prefer `hyperfine` with
all three commands in one invocation, which at least guarantees they share
whatever the hidden variable is.

Related trap already known: `Issue2159.flags` is `+RTS -M10M -A1M -RTS`, a
10 MB heap cap — the test exists to prove `agda` checks it *within* 10 MB.
`scripts/score.sh` applies `.flags`; this bench harness does **not**. So these
runs are not the configuration the scorecard uses either.

---

# RESOLUTION: the comparison hinges on builtin-interface reuse, and ragda has no exemption

The two contradictory measurements above are both real and now explained.

**`agda`'s `--ignore-interfaces` exempts builtin and primitive modules** — it
re-checks everything *except* them, reusing their cached `.agdai`. `mikan`
inherits this. **ragda has no such exemption**: under `--ignore-interfaces` it
re-typechecks the whole prim library on every invocation.

Measured directly on `Issue2159`:

```
  ragda --ignore-interfaces (re-checks prim)   0.37 s   92.8 MB
  ragda warm (reuses interfaces)               0.00 s    7.2 MB
```

So ~370 ms and ~85 MB of every ragda run in this harness is prim re-checking
that `agda` and `mikan` skip.

## The two configurations, both with `hyperfine`, all three in one invocation

**A. Fresh directory — nobody has cached builtins, all three do the same work:**

| | mean | vs ragda |
|---|---|---|
| **ragda** | **514.5 ms ± 6.0** | — |
| `mikan` | 3.218 s ± 0.072 | 6.25× slower |
| `agda` | 5.108 s ± 0.164 | 9.93× slower |

**B. `test/Succeed` — `agda`/`mikan` reuse cached builtins, ragda cannot:**

| | mean | vs ragda |
|---|---|---|
| ragda | 344.0 ms | — |
| `agda` | 370.1 ms | 1.08× slower |
| **`mikan`** | **105.3 ms** | **3.27× FASTER** |

Both are honest; they measure different things. **B is the configuration the
scorecard uses**, and in it ragda is penalised for work the others skip.

## What this means

- The earlier conclusion "`mikan` is 2.7–3.3× faster than ragda on real work"
  is an **artifact of configuration B**, not a throughput result. Retracted.
- On equal terms (A), ragda is **6.25× faster than `mikan` and 9.93× faster
  than `agda`** on an evaluator stress test.
- **This is a missing feature, not just a benchmarking detail.** `agda`'s
  documented `--ignore-interfaces` semantics exempt builtin/primitive modules;
  ragda's does not match. Implementing the exemption is a parity fix *and*
  removes ~370 ms + ~85 MB from **every one of the 4375 cases**
  `scripts/score.sh` runs. **RETRACTED — see the correction below; this was an untested inference and is false.**

## Standing rule

State the configuration with every number. A ragda-vs-`agda` figure that does
not say whether builtins were re-checked is not a measurement. Prefer
`hyperfine` with all three commands in one invocation, and say which of A or B
it is.

---

# RETRACTION: the builtin exemption is a parity fix, not a performance fix

The section above claims porting `--ignore-interfaces`' builtin exemption
removes ~370 ms and ~85 MB from every scored case. **That was an untested
inference and it is false.**

The reasoning was: ragda cold is 0.37 s, ragda warm is 0.00 s, therefore the
difference is prim re-checking. Wrong — the warm run also skips checking the
*target* file, so the comparison charges the target's own cost to prim.

Disproved by two measurements:

- `Issue1055`, a trivial file importing the **same** builtins, under
  `--ignore-interfaces`: **0.00 s / 13 MB**. If prim re-checking cost 370 ms,
  this would pay it too.
- `Issue2159` with `n` cut from 100000 to **100** — same imports, no reduction
  work — still **0.39 s**. So it is neither prim nor the reduction.

And the exemption measures no faster: **0.35 s after versus 0.37 s before**.

The remaining cost is location-dependent in the same unexplained way `agda`'s
is (see the hazard section). The exemption was still worth porting — it is
upstream's documented semantics and this port had the two flags collapsed —
but it is a **parity fix with no demonstrated performance effect**.

---

# FINAL: the confound was the sandbox scratchpad, and the original result stands

Every number in this document taken with files under `/tmp/claude-1000/...`
is **invalid**. That path is the session scratchpad, bind-mounted through
bubblewrap, and it adds I/O cost wildly unevenly:

| | in the scratchpad | on the repo filesystem | inflation |
|---|---|---|---|
| ragda | 514 ms | 137 ms | **3.7×** |
| `agda` | 5.108 s | 160 ms | **32×** |

`agda` and `mikan` do far more file I/O than ragda, so the sandbox penalised
them disproportionately — which is what manufactured the "ragda 6.25× faster
than `mikan`" result. It also explains the earlier "`agda` costs 13× more
from a different cwd": that was not cwd, it was which filesystem the *file*
was on.

## The measurement, on the real filesystem, all three in one `hyperfine`

`S100000.agda` — `foo 100000 A ≡ A`, an evaluator stress test — with all three
controlled to exit 0:

| | mean | peak RSS | vs ragda |
|---|---|---|---|
| **ragda** | 137.4 ms ± 4.0 | **41.9 MB** | — |
| `agda` | 160.4 ms ± 2.0 | 116.2 MB | ragda 1.17× faster, 2.8× lighter |
| **`mikan`** | **52.6 ms ± 2.1** | 63.2 MB | **`mikan` 2.61× faster**; ragda 1.5× lighter |

Consistent with the `test/Succeed` runs (also on the real filesystem), which
gave `mikan` 3.27× and 2.73× faster on `Issue2159` and `Issue2147`.

## Conclusion

- **Memory: ragda is lighter than both**, ~1.5× vs `mikan` and ~2.8× vs
  `agda` on this stress case, and 4–8× on small files. This holds.
- **Throughput: `mikan` is 2.6–3.3× faster than ragda.** Confirmed on three
  separate cases, on the real filesystem, with `hyperfine`. ragda is
  marginally faster than `agda` (1.1–1.2×).

**So the project's "demonstrably faster" framing is wrong against `mikan`,
and that is the honest state.** `mikan` is the faster implementation on real
work by a wide margin, and closing that gap is unstarted work.

## Rule

**Never benchmark from the scratchpad.** Put fixtures on the same filesystem
as the repo. Any number in this project taken from `/tmp/claude-1000/...`
should be discarded.

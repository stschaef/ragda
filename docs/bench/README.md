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

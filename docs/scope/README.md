# Mikan scope

`mikan-out-of-scope.tsv` is the set of Agda test cases that **Mikan refuses
outright**, one `<suite>\t<name>` per line. Steven scoped ragda to Mikan's
feature set on 2026-09-12 ("we can cut out all of the same flags that mikan
does. ie no sized types"), so these cases leave both halves of the
scorecard — the denominator *and* any credited pass among them.

It was derived by running the Mikan binary over every `Succeed` and `Fail`
case and keeping those it rejects with its own **"has been removed because
Mikan does not support ..."** message, plus those it rejects on option
grounds (exit 71 — the compiler backends). It is checked in because a
scorecard nobody can re-derive is a scorecard nobody can check; an agent
had to *bound* the Mikan figure rather than measure it because this file
lived only in a scratchpad.

## Recomputing the Mikan-scope score

```sh
SCORE_PASSLIST=/tmp/pl.txt scripts/score.sh target/release/ragda
sort -u /tmp/pl.txt > /tmp/pass.txt
comm -12 /tmp/pass.txt docs/scope/mikan-out-of-scope.tsv | wc -l   # passes to drop
```

Then `(total - that) / (4375 - <lines in this file>)`.

**Key on suite AND name.** Five basenames exist in both `Succeed` and
`Fail`; keying on basename alone gets both numbers wrong, and did once.

## What Mikan removes, from its own messages

`--sized-types`, `--rewriting`, `--flat-split` (cohesion), `--erasure`,
`--irrelevant-projections`, `--type-in-type`, and the GHC/JS/MAlonzo
backends.

**It keeps `--cubical`, `--cubical-compatible` and `--guardedness`** — this
project once had cubical listed as a subsystem to drop, which was wrong.

## Traps, each of which produced a plausible wrong number here

- `mikan --help | grep` does not list every flag it accepts.
- Mikan says *"has been removed"*, not *"unrecognized option"*.
- Mikan prints `error: [OptionError]` to **stdout**, not stderr.
- Passing Agda's `src/data/lib/prim` alongside Mikan's own bundled `prim`
  makes every case die on `AmbiguousTopLevelModuleName`. The same trap
  applies to reference `agda`, and cost two measurements in one session.

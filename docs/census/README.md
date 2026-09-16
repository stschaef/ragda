# Census — 2026-09-16, tip `edd2856`

Measured with a release binary built from `edd2856` in this worktree. Every
number below is reproducible with the three scripts named; nothing here is
transcribed from an earlier brief.

| artefact | what it is |
|---|---|
| `2026-09-16.Succeed.tsv`, `.Fail.tsv` | `scripts/corpus-census.sh` — one row per case, full refusal text in column 7 |
| `2026-09-16.Succeed.buckets.txt`, `.Fail.buckets.txt` | `scripts/census-buckets.sh` — every bucket, each split in/out of Mikan scope |
| `2026-09-16.interaction.tsv` | `scripts/interaction-protocol-census.sh` |
| `2026-09-16.interaction-why.md` | **read this before planning any `interaction` work** — a re-census at `380b6ef` and the measured reason the row is still 14 |
| `2026-09-16.interaction.tip.tsv` | the re-census itself; differs from `.interaction.tsv` in one message string and no buckets |
| `2026-09-16.interaction.prim.tsv` | the same run with `-i lib/prim`, which moves 8 cases out of `LOAD` and 0 into `PASS` |
| `2026-09-16.interaction-succeed-reachable.txt` | the 34 `LOAD` cases `Succeed`-side work can reach, of 399 |
| `2026-09-16.warnpool.tsv` | `scripts/warn-pool-census.sh` — the 160 `.warn` cases |

## The scorecard, re-measured

```
  Succeed        355 / 2002
  Fail           802 / 1850   (900 rejected, 105 with the wrong error name)
  interaction     14 /  523   (9 simple + 5 scripted)
  TOTAL         1171 / 4375   (26.8%)

  Mikan-scoped  1135 / 3605   (31.5%)   -- DERIVED, see docs/scope/README.md
```

`355 + 802 + 14 = 1171` **agrees with `scripts/score.sh` exactly**, which is
the only reason to trust the buckets underneath it: `corpus-census.sh`
deliberately reproduces `score.sh`'s command line rather than `census.sh`'s.

> **`scripts/census.sh` does not measure the scored program.** It runs each
> case from the repository directory with **no `--ignore-interfaces`, no
> `--no-write-interfaces` and no `.flags`**; `score.sh` runs it from `$AGDA`
> with all three. Buckets taken from `census.sh` cannot be used to predict a
> score, which is the only thing a census is ever used for.

### `Fail` exit-0 — the subset invariant holds

Exit 0 on `Fail` is `{Issue2723, Issue4723}`, a subset of
`{Issue2723, Issue4723, Issue5929}`. **No wrong accepts.** Both are
`FAIL-transcript`: they exit 0 correctly and the transcript differs only
because their goldens want a `-W[no]UnreachableClauses` block this build does
not raise. `Issue5929` still exits 86, the safe direction.

## Corrections to the numbers in circulation

| claim | measured | note |
|---|---|---|
| `Fail`: 98 rejected with the wrong error name | **105** | 104 in Mikan scope, 1 out |
| `Fail` 795 / 1850 | **802 / 1850** | tip moved |
| "`where` blocks — 54 census cases" | **0** | no `where`-block refusal bucket exists any more |
| "record expressions — 50" | **9 + 6 + 3 = 18** | `record where` 9, `guessRecordType` 6, `expandModuleAssigns` 3 |
| "`TCState::warnings` has no reader reaching stdout, so `.warn` cannot move" | **half wrong** | see *The `.warn` pool* |
| "the warning renderer is being built" | **it landed** | `warnings::on_success`, `crates/agda-cli/src/warnings.rs:490` |
| `by warning name 16/28` | 16/28 confirmed | the 12 that fail all exit 86, not 42 |

## Cone and first-fire are different numbers

*First-fire* is the refusal that stopped the case — the ceiling on what fixing
it moves **now**. *Cone* is how many cases the feature touches at all. The
largest gap in the corpus:

| root | first-fire (largest proximate bucket) | cone | ratio |
|---|---|---|---|
| explicit import of `Agda.Primitive` | 58 (`Succeed`, via `Common.Level`) | **334** `Succeed` + **137** `Fail` | 5.8x |
| unhandled pragma, `DISPLAY` specifically | **2** | 30 files mention `DISPLAY` | 15x |
| `--sized-types` | 101 `Succeed` | 104 source-level | 1.0x |

The `DISPLAY` row is the trap in miniature: counting pragma *occurrences* over
the 36 files in the bucket says `DISPLAY` 30 and makes it look like the lever.
Counting *files whose first blocker is the pragma refusal and whose only
unhandled pragma is `DISPLAY`* says **2**. The real head of that bucket is
`NO_POSITIVITY_CHECK` at 8.

## Out of Mikan scope — worth zero however large

Of 1647 non-passing `Succeed` cases, **391 are out of scope**; of 1048
non-passing `Fail` cases, **343 are out**. The four largest refusal buckets in
the whole corpus are **100% out of scope**:

| bucket | `Succeed` | `Fail` | in scope |
|---|---|---|---|
| `--rewriting` | 123 | 65 | **0** |
| `--sized-types` | 101 | 42 | **0** |
| `--erasure` | 46 | 112 | **0** |
| `--ghc` / `--local-rewriting` | 24 / 22 | — / 17 | **0** |

That is **552 cases** at the top of the histogram that cannot be scored under
the target dialect. Any ranking taken off the raw histogram head starts with
them.

## The `.warn` pool — the renderer is worth 7, not 150

`score.sh` says "160 have a `.warn` golden; 9 matched". The split
(`scripts/warn-pool-census.sh`) is:

```
  136  BLOCKED    never reaches exit 0 at all
    9  PASS
    8  NAME-GAP   exit 0, but wants a warning this build never raises
    7  RENDERER   exit 0, and every wanted name IS already raised
```

**The renderer already exists and already reaches stdout.** `warnings::on_success`
prints each enabled `ScopeWarning` twice around the
`———— All done; warnings encountered ————` delimiter, exactly as upstream does.
Ragda's actual stdout for `Issue1346ModuleFixity` today is

```
warning: -W[no]FixityInRenamingModule

———— All done; warnings encountered ————————————————————————

warning: -W[no]FixityInRenamingModule
```

against a golden that wants the same shape **plus a range and a body**:

```
Issue1346ModuleFixity.agda:8.27-34: warning: -W[no]FixityInRenamingModule
Modules do not have fixity
when scope checking the declaration
  open import Agda.Builtin.Equality using ()
                                    renaming (module _≡_ to infix 4 _~_)
```

So the remaining work is not plumbing. It is three separate gaps in
`crate::warnings::named` (`crates/agda-cli/src/warnings.rs:65–115`):

* **no message body** on four of the seven `ScopeWarning` arms —
  `ShadowingInTelescope`, `ImportDirective`, `Fixity`, `Useless` all set
  `message: String::new()`;
* **no range** on two of those — `ImportDirective` and `Fixity` set
  `Range::None`. (`Useless` *does* carry its range: `Succeed/Issue947` prints
  all three `EmptyWhere` headers at the right positions and differs from its
  golden only in the missing body.)
* **no `when scope checking the declaration …` suffix** anywhere, which every
  one of the seven goldens carries.

**Ceiling: 7 cases.**

Two distinct channels, and only one of them is named:

* `ScopeWarning` (`agda-cli`) — carries upstream's `-W` name, **does** reach
  stdout. This is the one the seven cases need.
* `TCState::warnings` (`agda-tc`) — `TCWarning { range, message: Box<str> }`,
  **no name field at all** (`monad/state.rs:1225`). No renderer can print
  `-W[no]Name` from this channel however it is wired; it needs a field first.
  Six raise sites, none reaching stdout.

`UnreachableClauses` is worth ~4 across both suites: the two `Fail` exit-0
cases above plus `Succeed/Unreachable`, and it is a `NAME-GAP`, i.e. the
coverage checker must *detect* it — the printer is ready.

## Ranked: do these next

Expected gain is `in-scope first-fire × P(passes after the fix)`. `P` is
estimated from **measured cohort survival**, never assumed:

* a `Succeed` case that reaches a verdict (exit 0 or 42) passes **58%** of the time;
* a `Fail` case that reaches a verdict passes **88%** — a `Fail` case only has
  to be *rejected with the right name*, which is why `Fail` work converts
  roughly 1.5x better;
* but `--cubical` `Succeed` passes at **3%** (5 of 135) and `--guardedness`
  `Succeed` at **0%** (0 of 64). A cubical-cohort fix must be discounted hard.

---

### 1. The explicit-`Agda.Primitive` import refusal

```
unimplemented: typecheck: an explicit import of Agda.Primitive (it can bring a
sort into scope that the options disabled, and NeedOptionProp, NeedOptionTwoLevel
and AmbiguousName are not ported) is not fully handled by this build
```

* **Source**: `crates/agda-cli/src/pipeline.rs:3165`
* **First-fire (proximate)**: `Succeed` 58 via `Common.Level` + 18 direct + 13 via `Agda.Builtin.Sigma` + tail
* **Cone**: `Succeed` **334**, `Fail` **137** — 471 cases
* **Scope**: in
* **What else blocks the same cases — measured, not guessed.** The refusal
  message enumerates the cone's other holes itself, so this is exact:

```
              Succeed   Fail
  root cone       334    137
  ALSO a named second blocker  248    114
  root and NOTHING else named   86     23
```

  The second blockers are dominated by `primitiveFunctions` and `coreBuiltins`:
  `coreBuiltins` has-no-entry 194/86, `primIsLower` 153/60, `NoSuchName` 74/33,
  `primWordNToNat` 62/23, coverage-incompleteness 58/33, `primStringUncons`
  20/5.
* **Expected gain, this fix alone**: `86 × 0.58 + 23 × 0.88 ≈ 70`, and that is
  the optimistic end — it credits the 109 with no *unnamed* second blocker.
  Halve it for that and call it **35–70**.
* **Expected gain if `primitiveFunctions`' Char/String/Word rows land with it**:
  another ~250 enter the reachable set. This is the largest single lever in the
  corpus and the two halves should be planned together.

### 2. A constructor's type cannot mention an earlier constructor

* **Full refusal**: `error: [NotInScope]` / `Not in scope: base`
* **Source**: `crates/agda-syntax/src/translation/concrete_to_abstract.rs` —
  `scope_check_data_def` scope-checks **all** constructor types in the loop at
  **:4219** and binds **all** the names in the loop at **:4270**. Upstream's
  `ConstrDecl` instance binds each constructor *before* the next one's type is
  checked, so the split is the defect.
* **Reproduced in a 7-line twin**, verified against real `agda` 2.9.0:

```agda
{-# OPTIONS --cubical #-}
data S : Set where
  base : S
  loop : base ≡ base      -- ragda: Not in scope: base;  agda 2.9.0: exit 0
```

  The non-cubical control (`data P : Nat -> Set where p : P zero`) passes under
  both, so this is specifically *within one data block*, not cross-declaration.
* **First-fire**: 17 `Succeed` + 18 `Fail` = **35**, all in scope. (68 cases
  first-fire on `NotInScope` overall; 35 of them name a constructor declared in
  the same file. 37 of the 68 are `--cubical`.)
* **What else blocks them**: the 18 `Fail` cases are *already at a verdict*
  with the wrong name; their goldens want `UnequalTerms` (6),
  `UnsolvedConstraints` (2), `TerminationIssue` (2), `NotStrictlyPositive` (2)
  and a tail. The 17 `Succeed` cases are overwhelmingly `--cubical`, whose
  cohort passes at 3%.
* **Expected gain**: `17 × 0.10 + 18 × 0.35 ≈ 8`. Call it **6–10**.
* **Why it ranks second despite being smaller than several buckets**: it is a
  loop reorder, not a feature, and it is a *correctness* defect — ragda
  currently rejects a program real Agda accepts.

### 3. `NO_POSITIVITY_CHECK` and the unhandled-pragma tail

```
unimplemented: typecheck: a pragma other than BUILTIN, COMPILE or FOREIGN
(the scope checker and the nicifier drop it, so nothing acts on it and nothing
reports that nothing did) is not fully handled by this build
```

* **Source**: `crates/agda-cli/src/pipeline.rs:3399`
* **First-fire**: 36 `Succeed` + 3 `Fail`, **all in scope**
* **Head of the bucket**: `NO_POSITIVITY_CHECK` 8, `INLINE` 5, `POLARITY` 2,
  `OVERLAPS` 2, `INCOHERENT` 2, `DISPLAY` 2, then singletons.
* **What else blocks them**: unknown — the transcript names one thing only.
  Discount at the `Succeed` cohort rate.
* **Expected gain**: `NO_POSITIVITY_CHECK` alone `8 × 0.58 ≈ 5`; the whole
  bucket at most `36 × 0.58 ≈ 20`, spread over ~18 separate pragmas.
* **Caveat**: `NO_POSITIVITY_CHECK` suppresses a check. Suppressing it is
  the *unsound* direction, so it needs an `Acc`/`Rej` oracle proving the
  pragma's scope is respected, not a blanket accept.

### 4. The 105 `Fail` cases rejected with the wrong error name

* 104 in scope, 1 out. **This is not the cheap parity work it looks like.**
* The biggest single pair is `golden UnequalTerms → ours UnequalTypes`, 14
  cases, one-directional (never the reverse). But
  `crates/agda-tc/src/conversion/mod.rs:353` (`fail_conversion`) is **already
  faithful** — it keys on `CompareAs` exactly as upstream's `typeErrorName`
  does. So the 14 are call sites entering the comparison under `AsTypes` where
  upstream uses `AsTermsOf`, not a tag to rename.
* 31 of the 105 are `ours = NotInScope`, and **18 of those are item 2**. Fixing
  item 2 is the single largest bite out of this bucket.
* The remainder is a long tail: after the top two pairs, no pair exceeds 4.
* **Expected gain beyond item 2**: ~2–5 per targeted fix.

### 5. Finish `named()`'s ranges and message bodies

* **Source**: `crates/agda-cli/src/warnings.rs:65–115` — four of seven arms
  return `Range::None` and `String::new()`.
* **First-fire**: 7 (`Issue1346ModuleFixity`, `Issue4026`, `Issue4773`,
  `Issue947`, `ModuleDoesntExport`, `UselessHiding`, `Using`)
* **Cone**: 160 `.warn` goldens, but 136 of them never reach exit 0.
* **Expected gain**: **≤ 7**, and `Issue4026` needs only the body (its range is
  already printed and normalises correctly under `clean_output`).
* Ranked last of the five because the ceiling is hard and small — but it is
  also the cheapest, and it is the item most likely to be *over*-valued by a
  brief quoting "160".

---

### The one risk the scope file does not cover, checked per ranked item

`docs/scope/mikan-out-of-scope.tsv` keys on a case's *option set*, so a case
that uses a removed feature's **syntax** without naming its flag stays in
scope. `scripts/derive-mikan-scope.sh --unflagged` lists those 51 deliberately
in-scope cases, and they are where "in scope but the dialect rejects it
anyway" hides. Intersected against each ranked item:

| item | cases | in the unflagged risk set |
|---|---|---|
| 1 explicit `Agda.Primitive` import | 464 | **1** (`NeedOptionRewriting`) |
| 2 data-constructor scoping | 35 | **0** |
| 3 unhandled pragma | 36 `Succeed` | **4** — `InvalidPolarity`, `Issue7245`, `RewritingEmptyPragma`, `TooManyPolarities` |

Item 3's effective in-scope first-fire is therefore ~32, not 36, and all four
of the exclusions are `POLARITY`/`REWRITE` pragma cases — i.e. two of the
pragmas at the head of that bucket are the two most likely to be worthless.
Items 1 and 2 are clean.

### Explicitly NOT ranked

* **Anything in `interaction`.** 399 of 465 simple cases (86%) die in
  `Cmd_load`. **This line used to call them "`Succeed`-side blockers in
  costume" and that is wrong — see
  `docs/census/2026-09-16.interaction-why.md`, a re-census at `380b6ef` that
  found the row byte-identical after eight `Succeed` merges and measured
  why.** 360 of the 399 contain a `?` or `{!` and 362 have a golden wanting a
  `*All Goals*` block, so clearing a LOAD case's named blocker lands it on the
  hole gate behind it, which no `Succeed` feature touches. Only **34** are
  reachable by `Succeed`-side work at all, and they spread over 30 distinct
  blockers, at most 2 each. The genuinely interaction-side buckets are
  `TRANSCRIPT` 31, `HIGHLIGHT` 12, `CMD` 14, the `CMD` head being
  `Cmd_infer_toplevel` 4 / `Cmd_compute_toplevel` 4 — and the single
  dependency of 31 of those plus the 23 load-only hole cases is the
  **reifier**, which does not exist (`crates/agda-tc/src/pretty.rs` is 1155
  lines with no consumer in the workspace). `Direct` highlighting, 12 cases,
  is the only lever in the row that does not need it.
* **`--rewriting`, `--sized-types`, `--erasure`, `--ghc`, `--local-rewriting`,
  `--irrelevant-projections`, `--experimental-irrelevance`, `--cohesion`,
  `--guarded`, `--polarity`** — 552+ cases, all out of Mikan scope.
* **`by warning name 16/28`.** The 12 that fail all exit **86**, not 42; three
  are out of scope (`--erasure` ×2, `--rewriting`) and four
  (`ExactSplit{Berry,Min,Parity}`, `Issue7495`) share one blocker, an OPTIONS
  word that reaches no reader.

### Loose ends worth a look

* **A producer with no consumer, and a comment asserting what it does.**
  `crates/agda-cli/src/typecheck.rs:593` computes `warnings_before` and
  threads it through `verdict_in_cone` (`:661`) and `verdict` (`:688`) into
  `verdict_with` (`:831`), where the parameter is spelled `_warnings_before`
  and dropped. Its doc comment says *"`check_cone` passes the count the import
  cone left behind, so an imported module's warnings are not reported as this
  file's"* — but **no warning from that channel is reported at all**, so the
  property the sentence claims is vacuous rather than enforced. Four call
  frames carrying a value to a discard.
* `Succeed/TranspPiOnMeta` is the only case in either suite that times out
  (exit 124). Still unexamined.
* `Fail/{Impossible,ImpossibleVerbose,ImpossibleVerboseReduceM}` have
  transcript goldens wanting exit **120** (`__IMPOSSIBLE__`); ragda exits 86.

# Brief for the next session

You are continuing a Rust port of Agda and its fork Mikan, in this repository.
Read `PORTING.md` first — **it is the contract, and it outranks
`docs/TYPECHECKER-DESIGN.md` where they disagree, which they do.**

Work is on branch **`port/parser-reconciliation`**. `master` does not compile.

```sh
git checkout port/parser-reconciliation
CARGO_BUILD_JOBS=8 cargo test --workspace      # expect 2735 passing, 0 failing
scripts/score.sh                               # THE metric — see below
```

## The `--two-level` wrong accept is CLOSED (2026-09-16)

```agda
{-# OPTIONS --two-level #-}
data Unit : Set where unit : Unit
data SUnit : SSet where tt : SUnit
f : Unit → SUnit
f unit = tt
```
`ragda` now exits **42**, matching real `agda` 2.9.0's `[SortOfSplitVarError]`.
Fixed by `rules::lhs::check_fibrant_split` (`checkSortOfSplitVar`'s fibrant arm),
which gives `SortOfSplitVarError` its first raise site.

**Keep the lesson, not just the fix.** The sweeps could not see this: it is
synthetic, so it is in neither `test/Succeed` nor `test/Fail`, and the `Fail`
exit-0 subset invariant does not cover it. `importPrimitives` puts `SSet` in the
implicit using-list as soon as `isTwoLevelEnabled`, so no `Agda.Primitive` import
is needed to reach it. **The import refusal we treated as a soundness gate was not
gating this hole at all** — it was only hiding `Issue4951a`/`Issue4951b` from it.
A gate that refuses the *route* to a hole is not the same as a check that closes it.

## RESUME HERE — state at 2026-09-16, tip after the eta-record merge

> **The block below is superseded.** `docs/census/README.md` is a full
> re-measurement at `edd2856` — every suite, cone and first-fire separately,
> every bucket marked in/out of Mikan scope, and a ranked list with the
> expected-gain method spelled out. It corrects five figures that were still
> in circulation, including "`where` blocks, 54 cases" (there is no such
> bucket any more) and the `.warn` pool (the renderer landed; the ceiling is
> 7, not 150). Read it before planning anything.
>
> ```
>   Succeed        355 / 2002
>   Fail           802 / 1850   (900 rejected, 105 with the wrong error)
>   interaction     14 /  523
>   TOTAL         1171 / 4375   (26.8%)     Mikan-scoped 1135 / 3605 (31.5%)
> ```

```
  Agda  scope  1171 / 4375   (26.8%)   was 1067 at the start of the day
  Mikan-scoped 1123 / 3605   (31.2%)   -- DERIVED; see docs/scope/README.md
  Succeed       355 / 2002
  Fail          802 / 1850   (900 rejected, 98 with the wrong error)
  interaction    14 /  523   <-- 89% never gets past Cmd_load; see
                             scripts/interaction-protocol-census.sh
  workspace tests            2755 passing, 0 failing
                             (2759 with --features arena-paranoia)
  oracle suites              28 in scripts/*-oracle.sh
```

### The `Fail` exit-0 invariant is a SUBSET, not a count

`test/Fail` has exactly **three** goldens whose content is
`AGDA_UNEXPECTED_SUCCESS` — `Issue2723`, `Issue4723`, `Issue5929` — and real
`agda` 2.9.0 exits 0 on **all three** (measured 2026-09-16 against the reference
binary). Upstream records them as cases that unexpectedly succeed. So:

> exit-0 on `Fail` must be a **subset of** `{Issue2723, Issue4723, Issue5929}`.

Anything outside that set is a wrong accept — chase it immediately, after every
step, not at the end. It currently stands at **2**; we still exit 86 on
`Issue5929`, which is the safe direction, and reaching 3 would be full parity on
this row. **Do not state this as a number in a brief** — doing so told agents
that 1 → 2 was a regression when it was progress, and pointed one at "fixing"
`Issue2723`, which would trade Agda parity for a point.

### Two shared resources that are NOT per-worktree

Both bit multiple agents today, and both through a **name collision on a generic
name**:

1. **The `git stash` stack is shared across every worktree.** One agent popped
   another's work into its own tree. To build a baseline: commit on your own
   branch, `git checkout <sha> -- crates/`, build with a separate
   `CARGO_TARGET_DIR`, then `git checkout HEAD -- crates/`. Never stash.
2. **The scratchpad directory is shared.** An agent overwrote
   `ragda-before2` while another's `score.sh` was running against that path,
   mixing two binaries into one score. **Prefix every file with your worktree
   id.**

### What is blocked on what — measured, not guessed

`Agda.Builtin` now loads: `Bool`, `List`, `Unit`, `Maybe`, `Equality`, **`Nat`**, **`Char`**, **`Word`** (the last two verified at the tip 2026-09-16).
Still blocked, each with its single reason:

**This table said "all five blocked on `primitiveFunctions`" and that was
wrong.** `primitiveFunctions` was the *first* blocker on each, not the only
one. The 21 `mkPrimFunN` rows are now ported (`primitive/scalar.rs`), and
measured one file at a time this is what is left:

| module | blocker |
|---|---|
| `Char`, `Word` | **NOT BLOCKED — both load (exit 0), verified at the tip 2026-09-16.** The `Nat._+_` termination blocker they had was closed by the `PrimitiveData::terminates` merge. |
| `String` | `{-# BUILTIN SIGMA #-}` (unported), twice over: `Agda.Builtin.Sigma` is skipped, and `primStringUncons`' own type needs `getSigmaKit`. Every other row of `String` is ported. |
| `Float` | `BUILTIN SIGMA` **and** `BUILTIN INTEGER` (via `Agda.Builtin.Int`), **and** the `primFloat*` family, which is deliberately withheld — IEEE-754 NaN / `-0.0` / canonicalisation is `Agda.Utils.Float`'s hand-written logic and a plausible-looking float row is worse than a refused one. |
| `Reflection` | `BUILTIN SIGMA`, `BUILTIN INTEGER`, the explicit `import Agda.Primitive` refusal, **and** `quote`: its `primQName*`/`primMeta*` rows were left at outcome 2 on purpose, because with reflection unported there is no way to write a `Name` literal and so no way to *evaluate* those primitives in an oracle. A primitive body that no test can exercise is the thing this file must not grow. |
| `IO` | `{-# POLARITY #-}` |
| `Sigma`, `Int` | unported builtin rows (deliberately refused; a test names the list) |
| `From{Nat,Neg,String}` | also `_+_`'s termination now, not "module application at a record's instance module" — measured 2026-09-16 |

So the single highest-leverage builtin-module blocker left is **`BUILTIN
SIGMA`**: it alone gates `Sigma`, `String`, `Float`, `Int`, `FromString` and
`Reflection`.

#### `Agda.Builtin.Nat` closed, and it was worth **0** on the scorecard

Measured end to end: `1171 / 4375` before and after, 0 gained, 0 lost; both
corpus sweeps byte-identical; the whole `Succeed` first-blocker census
byte-identical. The brief that asked for it said *"almost nothing in the corpus,
`~/agda-stdlib` or `~/cubical` works without it"*. **That did not reproduce.**

- Only **4** of 1994 `Succeed` cases named `Agda.Builtin.Nat._+_` in their first
  blocker (`Issue7304b`, `Issue8443b`, `OpaqueCopy`, `RecursiveInstanceSearch`),
  and all four still stop at exit 86 — on `termination_ran`'s *other* gate,
  `if d.copy { return None; }`, which a module application trips before the
  primitive arm is ever reached.
- The 80-case import-cone bucket is not waiting on `Nat` either: 59 of it is
  `Common.Level`'s explicit `import Agda.Primitive`, 14 `Agda.Builtin.Sigma`.
- `~/agda-stdlib`'s `Data/Nat/Base.agda` dies in the **scope checker**
  (`Not in scope: Bool`, behind seven unloadable imports), nowhere near
  termination.

What it *was* worth is soundness. See the next block.

**The next measured step on this route is `termination_ran`'s `d.copy` gate.**
It is `if d.copy { return None; }` over the whole signature: one copied
definition anywhere and the entire `Ran` route declines, for every definition in
the file. That is a bigger hammer than the *coverage* audit uses on the same
hazard (which excludes copies one definition at a time), and it is what all four
remaining `Nat._+_` cases now stop at — verified individually. Narrowing it is
not a free win: `monad::signature::copy_def_` stamps a copy's synthesised clause
`ClauseRecursive::NotRecursive` as a **literal**, which is the `terminates:
Some(true)` bug in another costume, and `scripts/cert-oracle.sh`'s `RejCopyTerm`
and `RejCopyTermFun` are there because a module application *can* be recursive.
Whoever takes it needs the `PrimitiveData::terminates` construction applied to
`copy_def_` — an honest ledger at the one place the copy is made — not a
narrower `if`.

#### The audit was answering `Ran` over definitions it had never looked at

`termination_ran` recognised a footprint on a `Defn::Function` and on a
`Defn::Record` and **skipped a `Defn::Primitive` entirely**. `BuiltinPrim`
reclassifies a checked `Defn::Function` into a `Defn::Primitive` carrying the
same clauses, so `{-# BUILTIN NATPLUS _+_ #-}` made `_+_` invisible to the
route. In a file with no other function that showed up as a refusal
(`relevant` stayed 0 → the `Vacuous` route → the cycle `_+_ -> _+_`). In a file
with *any* ordinary non-recursive function beside it, it showed up as nothing at
all: the route answered `Ran` on the strength of that neighbour, having never
inspected the only interesting definition in the file.

Counting a `Defn::Primitive` with clauses as relevant closes that, and
`PrimitiveData::terminates` — the `PrimitiveData::covered` construction applied
to the other post-pass — is what lets it stay closed instead of refusing 21 real
cases. **Measured**: with the arm in place and the flag forced to `false`, 21 of
the 379 `ok` `Succeed` cases go to exit 86 (`AnonymousRecConstr*`, `Issue2034`,
`Issue2147`, `Issue2159`, `Issue2833`, `Issue2858-*`, `Issue2896`, `Issue294{4,5,7}`,
`Issue4704-nested-with`, `Issue4750`, `Issue707-Vec`, `ForcingRelevance`,
`InstanceExpensiveContext`, `OccurrenceAnalysis2`, `Parity`, `UnifyLiteral`).
Those 21 are exactly the cases that had been passing the audit without it.

**No oracle row can catch a hardcoded `terminates: true`, and this was checked.**
Every file `agda` rejects for non-termination is rejected by the real
size-change analysis at the definition, *before* the pragma reclassifies it;
and a `{-# BUILTIN #-}` inside a `mutual` block — the one shape that could
reorder the two — is already `[NotAllowedInMutual]` in both implementations
(verified against `agda` 2.9.0). So the flag is trustworthy only because of
*where* it is written, never because a test would notice. Do not move it.

#### The termination and coverage census buckets, re-measured

The brief's figures (~48 and ~58) were wrong in **both** directions, and the
`Termination.TermCheck` bucket is a grep trap:

| string | first-fire on `Succeed` (1994) |
|---|---|
| `the termination checker could not extract the whole call graph` | **18** (brief said ~48) |
| `the coverage checker met a definition it cannot analyse` | **69** (brief said ~58) |
| `the call graph has a cycle` | **28**, of which 4 are `Nat._+_`; the other 24 are the user's own recursion, and all but four of those name a *type* rather than a function (`_.R`, `_.Stream`, `Issue907.Glob`, `TerminationInfiniteRecord.Empty`, …) — unverified whether each is a record, but that is where to look first |
| `but the post-pass audit could not discharge Termination.TermCheck` | **29** |
| `Termination.TermCheck` **anywhere** in the message | **152** — but **101** of those are the `--sized-types` refusal, which only *mentions* `Termination/TermCheck.hs`'s `compareVarVar` |

`~/cubical` is **not** blocked on `rewrite`, on `COMPILE` pragmas, or on
`--lossy-unification` — all three measured and refuted today. Seven sampled files
die in the scope checker behind `Cubical/Core/Primitives.agda`'s `splitPartial`.

### Reflection: `quote` is in, the other four are not, and the cone is deeper than it looks

`quote x` works, in a term and in a pattern (`scripts/quote-oracle.sh`, 22 rows).
`quoteTerm`, `unquote`, `unquoteDecl`, `unquoteDef` and `unquoteData` are still
refused, now each with its own message instead of one shared `"reflection"`, so
a census can rank them.

**First-fire census over the 140 `test/Succeed` files that mention any
reflection syntax** (measured 2026-09-16, against the tip before `quote`
landed; `grep -w` on full text, not on a message prefix):

| first fire | files |
|---|---|
| `typecheck: reflection` (`quote`/`quoteTerm`/`unquote` bare) | 30 |
| `scope-check: `quote` pattern` | 21 |
| `typecheck: macro application` | 15 |
| `scope-check: `unquoteDecl`` | 7 |
| `typecheck: macro` | 5 |
| `scope-check: `unquoteDef`` | 5 |
| `typecheck: unquote` | 2 |
| `scope-check: `unquoteData`` | 2 |
| everything else (26 distinct reasons) | 53 |

The corresponding **file counts** (not first-fire) are: `quote` keyword 83
`Succeed` / 40 `Fail` / 44 cubical / 16 ccl; `quoteTerm` 23/10/0/0;
`unquoteDecl` 12/21/37/3; `unquoteDef` 7/8/6/12; `macro` 89/25/13/2. A stale
census in an earlier brief said "~22 Succeed cases on reflection and ~18 on
quote patterns"; the real numbers are above.

**What the next piece needs, in order of size:**

* `quoteTerm` — `Quote.hs`'s `quotingKit`, which is ~40 `getBuiltin` calls
  (`AGDATERM` + 11 constructors, `AGDASORT` + 6, `AGDALITERAL` + 8, `ARG`,
  `ARGINFO`, `ABS`, `HIDING`, `RELEVANCE`, `QUANTITY`, `MODALITY`,
  `AGDAPATTERN`, `AGDACLAUSE`). **None of those rows is in
  `rules::builtin`'s table**, and each needs its own transcribed check.
* `unquoteDef` — the above, *plus* `Unquote.hs`'s `TC` monad interpreter
  (`AGDATCM` and ~35 operations), plus `defineFun`. `unquoteDecl` adds
  `declareDef`/`freshName`.
* A macro is `unquote (f (quoteTerm a) (quote b) ...)`, so the 20 `macro` cases
  are downstream of both.

**Do not plan a cubical push around this.** `Agda.Builtin.Reflection` cannot be
loaded at all by this build, and the reason is nothing to do with quote or
unquote: it imports `Agda.Builtin.Sigma`, which is refused twice over (the
`BUILTIN SIGMA` row is withheld, and its `open import Agda.Primitive` hits the
explicit-import refusal), and it needs `primWord64ToNat`/`primIsLower` and the
rest of `primitiveFunctions`. Those three are in the table above and belong to
other work. The four `~/cubical` files an earlier trace named
(`Foundations/Univalence`, `Data/Sigma/Properties`, `Reflection/RecordEquiv`,
`Functions/FunExtEquiv`) *do* first-fire on `unquoteDef`/`unquoteDecl` — that
part of the trace reproduces, checked directly — but the `defStrictEquiv` and
`declareRecordIsoΣ` they call are `TC` computations, so nothing short of the
whole of `Unquote.hs` moves them.

### A pattern synonym in a left-hand side does not work at all

Unrelated to reflection, found by a twin while building the `quote` oracle:

```agda
pattern two = s (s z)
isTwo two = true
isTwo _   = false
```

`agda` 2.9.0 accepts this; `ragda` exits **86** with `reported Impossible`.
Same for a pattern synonym with arguments (`pattern ss n = s (s n)`). So it is
not the zero-argument case and it is not `quote`: the `quote` twin behaves
identically. Note the shape — a reachable `impossible()`, not the
`NotImplemented("pattern synonym that survived the scope checker")` that
`rules::lhs` has for it, so the refusal is coming from somewhere earlier and
`ScopeM` never expands the synonym (the `NicePatternSyn` arm says in so many
words that it does not store the definition). Two rows of
`scripts/quote-oracle.sh` are parked on this as `blocked:pattern-synonym-in-lhs`
and will fail the suite the moment it is fixed, which is the intended signal to
promote them.

This matters for reflection specifically: `pattern `Nat = def (quote Nat) []`
is how essentially every reflection-using corpus file writes a term pattern.

### `termination_ran`'s `d.copy` gate is gone, and what licensed upstream's literal

Established from the Haskell, with lines, because the brief for this asked the
wrong question ("does upstream re-check a copy, or inherit?"):

- `Monad/Signature.hs:771,787` — upstream **does** write `_funTerminates =
  Just True` and `clauseRecursive = NotRecursive` on a copy as literals.
- `Termination/TermCheck.hs:110` — `A.Apply {} -> return mempty`.  The
  termination checker never visits a module application as a declaration.

So upstream inherits and does not re-check — but **inheriting the source's
stamps is not the fix either**, because the source's stamps say nothing about
`ts'`, and everything interesting about a copy is in `ts'`.  What licenses
upstream's literal is somewhere else entirely: a copy is added under the
ambient `envMutualBlock`, so a module application *inside an open mutual
block* joins it, and `TermCheck.hs`'s `tryReduceNonRecursiveClause` **reduces
through** the copy's clause, putting the calls hiding in the arguments into
that block's call graph.  `test/Fail/Issue7751`'s error names the problematic
call at the `Bad` inside `open M Bad` — a position only the reduct contains.

`tryReduceNonRecursiveClause` is not ported, and the comment at
`termination/term_check.rs`'s `ExtractCalls Term` claimed skipping it is
"strictly more edges, strictly more rejection".  **That sentence was the bug.**
Its success continuation is `extract` on the *reduct*; skipping it loses every
edge that only the reduct mentions, which is exactly the arguments of a module
application.

The ledger that replaced the gate: `copy_def_` writes `NotRecursive` only when
the copy is **alone in its mutual block** (`env.cold.mutual_block.is_none()`,
the branch on which `add_constant` calls `new_mutual_block()`), where it is a
theorem about a freshly created name; `MaybeRecursive` otherwise.
`termination_ran` grew a copied-`Datatype` arm and a copied-`Record` clause
test that read it — `rec_check::mark_recursive` re-stamps only a
`Defn::Function`, so those two clauses carry the copier's stamp and no one
else's.

`funTerminates` is deliberately left at upstream's `Just True`: `reduce.rs`
reads it as permission to unfold (`None` means `UnconfirmedReductions`), so an
"honest" `None` there would stop copies computing.  It is not what the audit
reads.

Measured: Succeed exit-0 **378 -> 380** (`Issue242`, `Issue8443b`; nothing
lost), both `Fail` sweeps byte-identical, exit-0 on `Fail` unchanged at
`{Issue2723, Issue4723}`.  `Issue7304b` and `OpaqueCopy` moved off this
blocker and now stop at **"an opaque block is not fully handled"**;
`RecursiveInstanceSearch` has an independent import-cone blocker
(`Common.Level`'s explicit `import Agda.Primitive`).  So of the four
`Nat._+_` cases the last brief named, only one could ever have scored.

### A copied projection reduces again

`Monad/Signature.hs:783` dispatches the copy's clause body on the **original**
being a projection; this port dispatched on `(old_proj, new_proj)` both being
`Some`.  When `ts'` reaches `projIndex` the module parameters swallow the
record value, `new_proj` is `None`, and the port fell through to a `Def x ts'`
that is *stuck* — this port's field projections have no clauses.  Fixed by
transcribing `projDropParsApply`'s `dropCommon` branch, which is degenerate
here: `pars'` empty, `args' = drop (projIndex - 1) ts'`.
`scripts/cert-oracle.sh`'s `AccCopyProjApplied` / `RejCopyProjApplied` are the
`T true = Unit / T false = Empty` twin pair.

### Known holes with no reader (the signature defect class, 21 found)

- `TCState::warnings` has **no reader that reaches stdout** — `typecheck.rs`
  takes the count into `_warnings_before` and drops it. So the scorecard's
  "by warning name 16/28" cannot improve and five `.warn` goldens cannot pass
  until a renderer exists.
- `PrimitiveData::inv` has no writer anywhere.
- `Clause::where_module` is written `None` by every real producer.

### The `ExtractCalls Term: MetaV` gate fell, and the interaction row did not move

`termination/term_check.rs`'s `MetaV` arm now returns `empty`, as upstream
(+9 on the scorecard, 0 lost). **The brief that asked for it was wrong about
what it was blocking.** There are *three* gates on a file with a hole, not
two, and the binding one is the third:

1. `ExtractCalls Term: MetaV` — **lifted.** Argument at the arm, must-fail in
   `scripts/term-hole-oracle.sh` (10 cases).
2. `no_interaction_points` in `agda-cli/src/interaction.rs` — the `?`/`{!`
   text scan. It is **not** in `pipeline.rs`, and lifting it moves *nothing*:
   its own doc comment says it is a deliberately redundant second proof.
3. `solved_metas`, the `checkSolvedMetas` row of the `Ledger` in
   `agda-cli/src/typecheck.rs` — the sole gate on `Verdict::Checked`, which
   refuses any module with an unsolved meta or interaction point. **This is
   the backstop that makes gate 1 safe, and it must not be widened.**

Measured with `scripts/interaction-protocol-census.sh`: the termination
blocker went 156 -> **0**, `checkSolvedMetas` went 10 -> **150**, and PASS
stayed at 9. The refusal moved; it did not lift.

So the interaction row's real blocker is that `Cmd_load` has no
loaded-with-goals answer. The golden transcripts want
`(agda2-info-action "*All Goals*" "?0 : A" nil)` followed by
`((last . 1) . (agda2-goals-action '(0)))` — the goal types **reified and
pretty-printed**. That is goal enumeration plus a reifier, not a gate lift,
and `interaction.rs`'s header already explains why it must not be drawn from
`check_keeping_state`.

Landed since the last block: record splitting in `coverage/split.rs` (+18 —
and it needed neither eta-expansion nor `Rules/Record.hs`, the refusal's own
comment was simply wrong) and `--no-universe-polymorphism` (+3, blocker
string 208 -> 0 while the score moved 3, because only two cases had it
*first*).

**Seven agents are in flight**: extended lambdas (`rules/term.rs`,
`rules/def.rs`), `translateCompiledClauses`' eta branch
(`compiled_clause.rs`), wiring `do` notation, the ~168-case post-pass gate,
`--erasure`, module application at a record's instance module, and an
`interaction`-suite census. Expect merge contention in `rules/term.rs` and
`coverage/`.

### Two cases that must NOT be "fixed"

- `test/Succeed/Issue1760a`..`g` — all seven `AGDA_UNEXPECTED_FAIL` goldens in
  `test/Succeed`. Real agda 2.9.0 exits 42 on every one with
  `[RecursiveRecordNeedsInductivity]`, as ragda does. Verified 2026-09-26.

- `test/Fail/Issue4723` — real agda exits 0 on it; its golden says so.
- `test/Succeed/Issue1760g` — real agda 2.9.0 **rejects** it with the same
  `[RecursiveRecordNeedsInductivity]` ragda gives, and its `.warn` golden
  records `AGDA_UNEXPECTED_FAIL` / `ExitFailure 42`. Ragda already agrees
  with Agda here; it just cannot be credited.

### The next measured step

`compiled_clause.rs` has `Case::eta_branch` and `Case::eta_case` with **no
production caller** — every call site is in that file's own test module. Six
of the eight `Succeed` cases the record-split work moved from exit 86 to 42
are over-rejections waiting on exactly that branch. An agent owns it now.

**No known wrong accepts anywhere, for the first time.** The two that lived
outside the sweeps are both closed: `interaction/Issue6398` (the `Set : Set`
bug, closed by `CheckInternal`) and `interaction/Issue731` (closed by
porting `freezeMetas`), along with the unswept `with nil` shape.

Exit-0 on `Fail` is **1 of 1849** under both sweeps, and that one case is
`test/Fail/Issue4723`, which **real `agda` 2.9.0 also exits 0 on** — verified
by running the reference binary; its golden is literally
`AGDA_UNEXPECTED_SUCCESS` / `ret > ExitSuccess`. **Do not "fix" that 1 back
to 0**; doing so makes the port disagree with Agda.

"No *known* wrong accepts" is the honest phrasing. Sixteen were found today
and **not one moved the scorecard** — every one came from an oracle built
to look for that specific failure, or from re-checking the exit-0 list
mid-change. Ten oracles now live in `scripts/`. The sweeps still do not
cover `test/interaction`, so run the oracles, not just the sweeps.
Guard it: `scripts/sweep-corpora.sh` and `scripts/sweep-fail-noprim.sh`,
exit-0 count must stay 0. Check it **after every step**, not at the end;
that practice caught four wrong accepts today that the scorecard never saw.

### Paused 2026-09-12 with three agents mid-flight

All three were stopped cleanly, **no uncommitted work anywhere**. Resume
each with `SendMessage` to its task-id — a send resumes it from its
transcript, which holds the intent its worktree does not. Quote its own
last step back to it (below) and tell it what landed while it was stopped.

| task-id | branch | last step it reported | job |
|---|---|---|---|
| `aa6c2b4b8328d32c7` | **`wt-where-record`** (6 commits; its worktree HEAD is detached on `9c6844c` while it built a baseline binary) | *"Baseline confirmed at 862/4375. Let me prepare an oracle case from `Issue2897`'s ⊥-proof shape."* | `where` blocks (54 census cases) + record expressions (50) |
| `a749ea1317b7a4ea5` | `worktree-agent-a749ea1317b7a4ea5` | *"Fixing the wrong accept — fail-closed on a universe suffix this port cannot represent."* | `--cubical-compatible` at `Coverage.hs:906`/`1082`, `Rules/Data.hs:192`/`323`, `Rules/Record.hs:387` |
| `a9bf04af421b5699f` | **`port/lhs-projection-error-names`** | *"`RejWrongRecord` now reports a real name. Now the remaining oracles."* | five projection error constructors, 26 goldens |

**Two of the three used branch names that are not `worktree-agent-*`.** That
has happened four times today. Always merge by the worktree's actual HEAD:
`git -C .claude/worktrees/agent-<id> rev-parse --abbrev-ref HEAD`.

`a749ea13`'s tip `e52a098` is a **WIP commit made by the supervising
session, not by the agent** — it was mid-edit on a wrong accept it had just
found. It is not a coherent checkpoint; re-read the agent's transcript
rather than trusting it.

**The highest-value work left, in order:**

1. **`--cubical-compatible`** — ~480 of the ~500 remaining import-cone
   refusals. `Agda.Builtin.Bool/Equality/Unit/List/Sigma` and
   `Common.Level`. `Agda.Primitive` passes today by a *vacuity theorem*
   (no data, no record, no LHS, so it reaches none of the eight
   `cubicalCompatibleOption` readers), which those modules cannot use.
2. **`where` blocks (54) and record expressions (50)** — ordinary upstream
   machinery, already half-written on `wt-where-record`.
3. **26 `Fail` goldens** behind five projection constructors, already
   half-written on `port/lhs-projection-error-names`.
4. **One `Succeed` case now exits 124 (timeout)** — new, unexamined, and
   exactly the kind of number that gets assumed benign.

### What to do first

1. `ListAgents`, resume the three above.
2. As each reports: merge, **build and test the merge** (2605 passing, 0
   failing is the floor), re-sweep for exit-0, commit via `-F`.
3. Only then dispatch anything new.

**Merging is not the bottleneck — the refusal surface is.** 2780 of 3843
corpus cases exit 86. `Succeed` is 144 exit-0 / 191 exit-42 / 1659 exit-86.
The repeated blockers underneath most features: termination checker (~123),
missing `Agda.Builtin.*` (~90, no compiled-in data dir), `--cubical`,
`where` blocks. **Re-run `scripts/census.sh <label> Succeed` before
planning** — the last census predates four merges and stale census numbers
caused repeated wrong claims today.

## ragda type-checks Agda programs

As of 2026-09-16, `Succeed` is **282 / 2002**. The binary, end to end, on
Agda's own test suite. That row was structurally zero for the whole project
and the two reasons are both genuinely resolved, not worked around:

* `typecheck.rs` had no success arm, because post-passes were silent. Five of
  six now run; the sixth (`Rewriting.Confluence`) is vacuous without
  `--rewriting`.
* Every certificate was revoked, because every import cone contains
  `Agda.Primitive` and its `{-# BUILTIN #-}` declarations could not be
  checked. **`Agda.Primitive` now checks with zero skipped declarations** and
  appears zero times in the census.

```
  Succeed        282 / 2002   (160 have a .warn golden; 7 matched it)
  Fail           771 / 1850   (862 rejected, 91 with the wrong error)
  interaction     14 /  523   (517 attempted, 6 not)
  TOTAL         1067 / 4375   (24.4%)

  Mikan-scoped  1051 / 4017   (26.2%)  -- DERIVED, not measured  -- see "Scoped to Mikan" below
```

**Zero wrong accepts UNDER THE SWEEPS** -- see the caveat in the resume block: `test/interaction` is not swept and holds two. Under the sweeps: Exit-0
on `Fail` is **0 of 1849**, measured at `9929f2e` under both
`sweep-corpora.sh` (with `-i prim`) and `sweep-fail-noprim.sh` (without),
full sweeps, not partial:

```
                with -i prim    without
  exit 0                   0          0     wrong accepts
  exit 42                720        646     real rejections
  exit 71                  8          8     option errors
  exit 86               1121       1195     honest refusals
```

**The five that used to sit here were not benign, and this document said
they were.** Every brief written on 2026-09-12 described
`Interaction-and-input-file`, `MultipleFrontEnds`, `OnlyScopeCheckingEmacs`,
`OnlyScopeCheckingJSON` and `OptionInteractionWithBackend` as "front-end
flag-combination artefacts that real `agda` 2.9.0 also exits 0 on", and
moved past them. All five were **mode-selection errors**:
`Agda.Main.getInteractor` was never ported, so `ragda --interaction
File.agda` started a REPL, hit EOF, and exited 0. Porting `getInteractor`'s
refusals and `checkOpts`' `--vim` check turns all five into exit 71.

The lesson is about inherited framing, not about interaction. A constant
that appears in enough briefs stops reading as a finding and starts reading
as scenery. Nobody re-derived it for a whole session.


## Scoped to Mikan

Steven, 2026-09-12: *"we can cut out all of the same flags that mikan does.

**The Mikan figure is DERIVED, not measured, and this document has blurred
that.** `961 / 4017` is the Agda run rescoped against
`docs/scope/mikan-out-of-scope.tsv` — it is *not* a Mikan-corpus
measurement, and **nothing in the repo computes 4017**. An agent checked:
`AGDA_REFERENCE_REPO=~/mikan scripts/score.sh` gives **235 / 3026**, because
`~/mikan/test` has no `interaction` directory at all. Both numbers are
meaningful; they answer different questions. Say which one you mean.

ie no sized types."*

From the Mikan binary's own removal messages, not inferred from its module
tree:

| | |
|---|---|
| **removed** | 19 options, `--with-K` included; see `docs/scope/README.md` for the full table, read off Mikan's own `deadPragmaOptions` table |
| **kept** | `--cubical`, `--cubical-compatible`, `--guardedness`, `--two-level`, `--prop`, `--no-positivity-check` |

**`--cubical` and `--guardedness` stay in scope.** This document previously
listed cubical as a subsystem to drop alongside sized types; that was wrong,
and acting on it would have discarded work we need. **Cubical is now the
top feature priority.**

**770 cases leave the denominator** and **36 credited passes leave the
numerator with them** — rescoping only the denominator inflates the result.
Both halves move.  (The figures below are from the 2026-09-12 run against the
OLD 358-line set; the set was regenerated on 2026-09-16 and the current
numbers are in the resume block and in `docs/scope/README.md`.)

```
  Agda  scope   731 / 4375   (16.7%)
  Mikan scope   718 / 4017   (17.9%)
```

**The out-of-scope set is committed at `docs/scope/mikan-out-of-scope.tsv`**
(770 lines, `<suite>\t<name>`), regenerated by
`scripts/derive-mikan-scope.sh`, with the criterion in `docs/scope/README.md`. **Two agents in a row reported it "is not checked
into the repo" and inferred their Mikan figure instead of computing it** --
agent worktrees carry only the `.tsv`, so an agent looking for the README
finds nothing and concludes the set is absent. If you are in a worktree and
cannot find it, look in the main checkout at `~/ragda`.

To recompute after a change:

```sh
SCORE_PASSLIST=/tmp/pl-<unique>.txt scripts/score.sh target/release/ragda
sort -u /tmp/pl-<unique>.txt > /tmp/pass.txt
comm -12 /tmp/pass.txt docs/scope/mikan-out-of-scope.tsv | wc -l   # passes to drop
```

Then `(total - that) / (4375 - 358)`. **Key on suite AND name** -- five
basenames exist in both `Succeed` and `Fail`, and keying on basename alone
gets both numbers wrong, as it did once. **Use a unique passlist filename**:
one was contaminated by a concurrent agent writing the same shared path,
719 duplicated lines and entries from another binary; check for duplicates
before believing a diff.

**Five measurement errors were made establishing this**, every one
producing a plausible number, none caught by the output looking wrong:
`--help | grep` said Mikan drops `--cubical` (it does not, the flag is
merely unlisted); grepping for "unrecognized" said Mikan keeps everything
(it says *"has been removed"*); the first corpus sweep showed Mikan failing
1971 `Succeed` cases (the harness passed Agda's `prim` alongside Mikan's
own, so everything died on `AmbiguousTopLevelModuleName`); the candidate
sweep found zero removed cases (Mikan prints `[OptionError]` on **stdout**,
the script captured stderr); the first intersection found zero out-of-scope
passes (keyed on basename). Each was caught by a control — a bogus flag, a
known-good file, a total that had to reconcile with another total.

## CLOSED: we were accepting a proof of `Empty`

Fixed in `a6ce338`. Recorded because the *shape* of it will recur, and
because no scorecard would ever have caught it.

The pre-fix binary accepted this at exit 0:

```agda
bad  : D false
bad  = mk unit      -- mk : Unit → D true
boom : Empty
boom = out bad
```

**The cause was one missing rollback.** Upstream's
`orelse m h = catchError m (\_ -> h)` uses `catchError`, **not
`catchError_`**, and `catchError` restores the whole `TCState`. The port
implemented it as a plain `Err(_) => fallback`.

That rewind is load-bearing because **`assign` calls `wakeupConstraints`**: a
constraint parked earlier is re-run *inside* the shortcut. Here `Unit ≤ T ?b`
is parked; solving `?b := false` wakes it; it correctly reports
`Unit ≰ Empty` — and the old code discarded that error and retried **on a
state where `?b` was already `false`**, so the retry compared `D false` with
`D false` and agreed. The woken constraint was gone too, so `check_solved`
had nothing left to find.

### Three things worth carrying forward

1. **It was not in any corpus.** Scorecard and both sweeps are *identical*
   before and after — no change on any of 3843 cases. A soundness fix that
   moves no number is the expected shape, and it means **the scorecard cannot
   be your only safety signal.**
2. **The first diagnosis was wrong about the location** ("a dropped
   constraint in the clause path") and the agent sent there **proved it
   wrong** rather than forcing a fix: it traced the constraint, found it
   correctly filed and woken, then audited every all-errors catch in
   `agda-tc`. `compare_as` was the only non-transactional state-mutating one.
3. **Four shapes reached it**, not one. The entrance is: a conversion problem
   parked on a meta, that meta later solved by `compare_as`'s shortcut, and
   the parked constraint then fails. In source terms, any implicit argument
   determined by the result type while an earlier argument's type is a stuck
   computation on it — `T b`, `El c`, `Fin n`, `if b then A else B`.

**Still open, flagged by that agent:** `TCState::take_awake_constraint` is not
journaled. Rolling back across a wake-and-take restores the constraint only
because `move_queue_raw` sets the sleeping bit even when the id is absent from
the awake deque, and the `by_meta` entry is never removed. Correct today by a
margin of one `if let Some(p)`. A journal record would make it correct by
construction rather than by tolerance.

## THE TOP BLOCKER: 215 files check clean and are not certified

Measured at `7da7d08` over all 1994 `Succeed` cases, and **re-measure before
acting** — this table has reordered seven times today, and every agent that
re-measured found a different number from the one I quoted it.

| | files |
|---|---:|
| `certifiable_decl` refusals | **87** |
| declaration-before-header | 12 |
| dropped `OPTIONS` words | 10 |
| **front-end half** | **109** |
| post-pass audit | 102 |
| cone revocation | 4 |
| **audit half** | **106** |
| **total** | **215** |

`certifiable_decl`'s remaining 87: import 22, non-`BUILTIN` pragma 23, `open`
18, module application 15, abstract 6, and one each of primitive, opaque and
generalizable.

**Four of those were kept deliberately, each with what would discharge it
written at the site** — read the arm before trying to loosen one:

* **`open`** — `Fail/Issue8144Data` exits 0 without it. Cause found:
  `scope_check_data_or_rec_sig` does `create_module` + `bind_module` at the
  *signature*, where upstream binds only the name there and creates the module
  in `scopeCheckDataDef`.
* **`import`** — the cone is type-checked now, so the *audit* half is
  discharged. What is not: `certifiable` never runs over an imported module,
  and `scope_check_pragma` silently drops a `REWRITE`/`TERMINATING`/`OPTIONS`
  inside an import. Fix: have `imports::Imported` keep the concrete
  declarations so the walk can run per loaded file.
* **module application** — `Fail/Issue7751` exits 0 without it, and `-v1`
  shows the termination row reads `ran`, so the pass gave a copied datatype a
  non-recursive verdict. Fix: termination following a copy's clause.
* **non-`BUILTIN` pragmas** — three families, all *dropped* with nothing
  recording it. `scope_check_pragma` emits nothing for them, so
  `check_pragma`'s `REWRITE`/`COMPILE` refusals are unreachable from source
  and the audit's confluence row reads a `sigRewriteRules` a dropped
  `REWRITE` never wrote.

### The census after the unifier landed

`Solution` moved **109 files** out of index unification (125 → 16). They went
to certification (17), termination (12), with-clauses (11), rewrite/using (7),
where-blocks (6), and 5 became `ok`. **So every bucket below shifted** — run
`scripts/census.sh <label> Succeed` rather than trusting these.

Roughly: `--sized-types` ~81 · `--cubical` ~53 · `--rewriting` ~51 ·
with-clauses ~56 · instance search ~35 + ~24 · `checkGeneralize` ~37 ·
do-notation ~35.

`--sized-types`, `--cubical` and `--rewriting` are **genuine features**, not
wiring — ~185 files and the most expensive bucket to close. The 16 remaining
index-unification cases are named after exactly what was not ported:
`HDUfallback`, `InjectivePragma`, `PartiallyInstantiatedVariable`,
`NoAbsurdClause`, and four `Issue292` cases.

## The immediate goal, set by Steven 2026-09-11

> "I think we benefit from first getting a full system working so we can
> actually run most of the tests, and then we can also prioritize
> performance."
>
> "immediate goal is to get a full wired up system that is capable of doing
> pretty good on most of the tests"

**A working end-to-end system outranks performance.** Performance work is
deferred until a program can check end-to-end, even where the performance
defect is well diagnosed and the fix is ready to write.

This was a correction to how the work was being allocated: a performance
agent was dispatched on a precisely-diagnosed quadratic and stopped minutes
later, because optimising a pipeline that cannot yet accept a single valid
program is the wrong order.

### What "a full system" concretely means here

`Succeed` is **0 / 2002** and that is structural, not incidental.
`agda-cli/src/typecheck.rs` has **no success arm**: `Ok(())` out of
`check_decls` returns `Verdict::Unsupported`, because three of the six
post-passes `errorWarnings` covers do not run. The refusal is correct and
must stay correct — an earlier success arm guarded on "nothing was skipped"
silently accepted **64 `test/Fail` cases**, and was deleted rather than
repaired.

So the path to a working system is: make the missing post-passes run, then
earn a success arm. In dependency order:

1. **Termination** — `Termination/TermCheck.hs` is unported, so nothing
   builds a call graph. **106 `Fail` goldens** name a termination error, and
   `rules/def.rs` compensates for its absence with a guard that refuses any
   function calling something unchecked — which is why `checkFunDef` is the
   top blocker at **458 files** despite being fully ported.
2. **Coverage** — ported, 5121 lines, and until recently had no caller.
   **14 `Fail` goldens** name `[CoverageIssue]`.
3. **The success arm itself** — and the 87 files that already check clean
   and are refused only by its absence are the first target and the best
   early signal.

Everything else that moves files toward being *checkable* is on this path
too: the vetted-`TypeError` table (331 files), parameterised modules (141),
and the arena-handle audit, since that class of bug is pure over-rejection
and one instance alone was rejecting every universe-polymorphic definition.

### What is deferred, and stays diagnosed

~~Nested-paren chains `f t (f t (…))` are superquadratic in time:
`Issue1108-2` is 40.2 s against Agda's 0.22 s, memory fine at 111 MB vs
140 MB. Cause: `parse_application` deep-clones its whole input on the first
line, and the clone is retained **only** to populate two cold
`OperatorError` variants — Θ(n²) node copies freed immediately, which is why
memory stays flat. The fix needs the error to hold a shared handle or the
parser not to consume its input. Ready to dispatch once the system works.~~

**Done, 2026-09-12.** `Issue1108-2` is 0.50 s against Agda's 0.22 s; the
synthetic curve is `n^2.2–2.7 → n^1.06`. The diagnosis above was right about
the copy and wrong about it being *the* copy: the same operand was copied four
times per nesting level — `parse_application`'s, the token stream's, `mkArg`'s
`unExprView . exprView` round trip, and `force`'s — and removing only the named
one bought 3.7x of the 118x. Tokens are `Rc<E>` now and `force` moves the last
reference instead of copying it. `Issue5801` got 115x from the same change
without anyone having connected it to the parser. See `BENCHMARKS.md` §1.5.

## The scorecard is the only progress metric

Steven set this explicitly: report the **number of Agda test cases we pass**,
and whether we are faster and lighter than the system we are porting. Nothing
else. Not our own test count, not counts of cases that "moved", not
percentages of subsets.

`scripts/score.sh` is that measurement, in the repo. As of 2026-09-12, at
`7281ab6`:

```
  Succeed          0 / 2002   (160 of them have a .warn golden; 0 matched it)
  Fail           466 / 1850   (578 rejected, 112 with the wrong error)
                             by error name 466/1807, by warning name 0/28, by transcript 0/15, unscoreable 0
  interaction      3 /  523   (465 attempted here, 58 need runghc: not attempted)
  ---------------------------
  TOTAL          469 / 4375   (10%)
```

**A `Fail` case passes only if we are rejected for the same reason the golden
`.err` records.** Rejecting a broken program for the wrong reason is not a
pass. We catch 578 of the 1850 broken programs and name the right error for
466 of them.

The same binary scored 441 under the *previous* script; all 28 of the
difference is the script, none of it the binary, and every case is accounted
for: +18 goldens whose name the old regex could not extract (13 blocked by the
`[no]` of a `-W[no]` header, 5 dotted like `[Syntax.BadMacroDef]`), +7 that
need their `.flags` to fail at all, +4 literate cases whose `.err` was looked
up under the wrong base name, −1 (`Issue3131`) that we only "passed" because
its `--no-forcing` was being dropped.

**`Succeed` is 0 by design, not by accident.** The type checker never reports
"this program is fine", because termination and coverage do not run, and
claiming success while they are silent would be a lie. `typecheck.rs`'s
`Ok(())` deliberately returns `Unsupported`. That row stays at 0 until those
checks actually run — and making it non-zero by adding a success arm, without
making the checks run, is the single worst thing you could do to this project.
It has been attempted twice; the most recent attempt silently accepted **64**
`test/Fail` cases and was deleted rather than repaired.

*Update 2026-09-12.* The success arm landed at `b9ea835` with a certificate
that makes a false success unrepresentable, and that commit measured the row
at 47. It reads **0** again at `7281ab6`, and not because the arm was removed:
`Agda.Primitive` now has 11 declarations this build skips (`checkPragma`), so
*every* module that mentions `Set` is checked against a signature with a hole
in it, the certificate is revoked by `verdict_in_cone`, and the case exits 86.
That is the arm working as designed. The number to chase is the hole in the
cone, not the arm.

### Never make the scorecard lie

Two failure modes, both of which have nearly happened:

1. **Relabelling.** Converting a wrong-error case by giving our wrong reason
   the right name. The score climbs, the checker stays broken.
2. **A generous criterion.** Earlier reports in this project used looser
   measures and were misleading as a result. If a case half-works, it does not
   pass.

## Performance: the other half of the goal

Measured 2026-09-11, 60 files, **the same task on both sides** — name
resolution only (`agda --only-scope-checking` vs `ragda --dump-ast`), which is
the only task both systems can currently do:

| | total time | median RSS | worst file |
|---|---:|---:|---:|
| agda 2.9.0 | 2.47 s | 121,340 KB | 123,612 KB |
| **ragda** | **0.92 s** | **9,096 KB** | 98,420 KB |

**2.7x faster, 13.3x less memory on a typical file.**

The worst-file column is the standing risk. Agda's memory barely moves from
median to worst (121 -> 124 MB). Ragda's spans 9 MB -> 98 MB on *easy* files,
and the worst known case is 1.8 GB — down from 4.4 GB after the constraint-loop
fix, but still far above Agda's ceiling. **Agda's practical failure mode on
real developments is OOM, so the tail is the number that matters.** Until it
is flat, "smaller footprint" is true only on easy inputs.

Absolute times are not comparable across runs — the machine is often running
several agents. Only the within-run ratio means anything.

## What is wired, verified rather than recalled

Checked by grepping for callers outside each module's own directory, and
again from the binary. Do this check rather than trusting a memory of it —
my first two attempts at it were both wrong (broken path arithmetic in one,
a same-named field in another crate in the other), and both would have
answered "everything is wired".

| component | ported | has a caller | reachable from the binary |
|---|---|---|---|
| front end (lex/parse/scope) | yes | yes | yes |
| `Rules/{Term,Application,Decl,Data,Record,LHS,Def}` | yes | yes | yes |
| positivity | yes | yes | yes |
| serialisation | yes | yes | yes |
| interaction / `Cmd_load` | yes | yes | yes |
| **coverage** | yes | **no** | **no** |
| **termination** | yes | **no** | **no** |

Coverage's only reference from outside its own directory is a doc comment.
Termination has none at all.

Both have reasons, and both are deliberate:

* **Coverage** has a known call site — upstream invokes `coverageCheck` from
  `compileClauses`, and `compiled_clause.rs` documents the hole. Wiring it
  before its `NotImplemented` table shrinks would push every definition
  touching records, copatterns, indexed families or `Prop` splits to exit 86.
* **Termination** needs `Termination/TermCheck.hs`, which is unported.
  `termination/` has the complete size-change machinery and nothing builds a
  call graph to feed it.

**The cost of termination not running is visible in the census.**
`rules/def.rs` compensates by refusing any function that calls something
whose own body was not yet checked. That guard is why `checkFunDef` is the
**top blocker at 458 files** even though it is fully ported. The guard is
doing termination's job by over-refusing, and replacing it is the single
highest-value item in the project.

### Three directories in this project had never been compiled

`agda-driver/src/interaction/serialise/` (4234 lines),
`agda-driver/src/interaction/library/` (2298 lines), and the interaction
mode itself was never wired into `main.rs`. No `mod.rs` declaration, no
error, just silently absent. Declaring them added 67 and 19 passing tests
respectively, with zero edits.

**Check that a module is declared and called before believing it works.**

## "Over-rejection is safe" is about refusing, NOT about doing more work

This is written throughout this document and into every agent brief, and it
is right — but it was being applied as though *more checking* were always the
conservative choice. It is not, and the counterexample cost two wrong accepts.

`Definition::polarity` was **never written**. `conversion/elims.rs` already
skipped `Nonvariant` arguments and `conversion/atom.rs` already read the
field; nothing populated it, so it stayed `[]`, `nextPolarity []` is
`Invariant`, and every argument of every definition got compared.

> **Comparing an argument solves the metas in it.** Upstream declines to
> compare a `Nonvariant` argument *precisely so* those metas stay open and
> `[UnsolvedMetaVariables]` fires.

So the extra comparison **closed a meta Agda leaves open** and the file was
accepted. Doing more work was the unsound direction.

The rule, stated properly: **refusing is safe; computing is not.** When
upstream deliberately does *less* — skips a comparison, declines to reduce,
leaves a meta alone — reproducing that omission is part of the port, not an
optimisation to be added later.

A second bug hid the first, and the pairing is instructive.
`set_arg_occurrences` took its arity from `telescope::tele_view`, which does
**not** reduce, where upstream's `getDefArity` does. For
`FUN = Set → Set; ConstA : Unit → FUN` that is arity 1, not 2, so the
`Unused` argument was never even *asked* about. That is upstream issue #7669
itself, and this build was failing Agda's own regression test for it.

Verified the way these should be: `ConstA`'s polarity is
`[Invariant, Nonvariant]`, byte-identical to `agda -v tc.polarity.set:20`.

### The related trap: a field with consumers and no producer

This is now the **third** instance of the same shape, and it is worth
grepping for deliberately:

* `Terms::pattern_info` — reader present, writer absent, panicked on every id.
* `Dom::name` — `NamedNameId::NONE` at all ten construction sites, so named
  implicits could never match their domain.
* `Definition::polarity` — two correct consumers, no producer.

None of these fails loudly. Each is a plausible-looking field that is always
empty, and the code around it is correct. **A table with a reader and no
writer, or a field with consumers and no producer, is a live bug.**

## Soundness comes first

A wrong *accept* is the one unacceptable outcome. Over-rejection is always the
safe direction: if something cannot be checked correctly, raise
`TCErr::NotImplemented` and exit 86 rather than letting it pass.

This is not abstract. Twice now an agent has built a success arm that looked
reasonable and silently accepted `test/Fail` cases — most recently 64 of them
in the CLI, all gated on post-passes (`checkSolvedMetas`, termination,
positivity, coverage, the data universe check, confluence) that a
declaration-level guard structurally cannot see. The arm was deleted rather
than shipped. **Measure every change against `~/agda/test/Fail` and treat any
case moving to exit 0 as a bug you introduced, never as progress.**

Two related traps, both hit in practice:

* **A crash can hide a wrong answer.** Three `Fail` cases only started passing
  once an unrelated abort was fixed; `ensureNoLetStms` had never been ported.
* **A missing case in a "does this start X" predicate does not fail loudly, it
  truncates.** `starts_declaration` was missing `SymAs` and silently dropped
  the tail of layout blocks. Hit twice.

## The goal, unchanged

Pass the test suites shipped by both languages and behave the same or better
on time **and peak resident memory**. Memory is a first-class goal: Agda's
practical failure mode on hard developments is OOM, and the memory growth is
usually *why* it gets slow.

Steven's standing priorities, as of 2026-09-11:

* **Agda parity is primary.** Mikan parity is a secondary alternative
  definition to keep in mind, not a co-equal target yet.
* **Every benchmark reports all three systems** (agda / ragda / mikan) with
  explicit fastest and smallest-RSS winners.
* **Behaviour parity does not mean implementation parity.** Diverging from
  Agda's internal design to win memory is wanted, provided observable
  behaviour matches.
* **Order of work, set explicitly:** finish the type checker, then coverage,
  positivity, termination, serialisation, interaction.

## Where things actually stand

The scorecard above is the state. This section is the shape behind it.

**Ported, and actually runs on real source:** the whole front end (lexer,
parser, layout, literate, scope checker, options); the type checker's
`Rules/{Term,Application,Decl,Data,Record,LHS}`; **positivity**; and
serialisation, which writes and reads a real `.agdai`.

**Ported, and nothing calls it:** **coverage** and **termination**. Both are
complete and tested in isolation. Coverage has a known call site — upstream
invokes `coverageCheck` from `compileClauses`, and `compiled_clause.rs`
documents the hole — but wiring it before its `NotImplemented` table shrinks
would push every definition touching records, copatterns, indexed families or
`Prop` splits to exit 86. Termination is blocked on `TermCheck.hs`, which is
unported: `termination/` has the complete size-change machinery and nothing
builds a call graph to feed it.

**Not ported:** `Rules/Def.hs` (`checkFunDef`) — no clause-bearing
`Defn::Function` from a user `A.FunDef` reaches the signature at all, which is
why termination has nothing to check even in principle. And interaction's
`Cmd_load`, which gates 523 test cases.

### The pattern to watch for

This project has repeatedly finished a module that nothing then called.
`agda-driver/src/interaction/serialise/` — 4234 lines — turned out never to
have been **compiled**: no `mod.rs`, not declared anywhere. Declaring it added
67 passing tests with zero edits. Positivity sat finished and uncalled until
someone wired it, and wiring it immediately produced 16 correct rejections.

**Wiring is part of porting, not a follow-up.** If you finish a module with no
caller, say so in your first paragraph.

### Where Mikan sits

A three-way run over the **1143 files all three accept**. Absolute times here
are superseded by the top-of-file table (different machine load), but the
shape and the Mikan column are current. One process per file, identical
`systemd-run` cap on each, `agda`/`mikan --only-scope-checking` against
`ragda --dump-ast` — the same work in every column.

| subject | total wall | median | p95 | RSS median | RSS p95 | **RSS max** |
|---|---:|---:|---:|---:|---:|---:|
| `agda` 2.9.0 | 72.41 s | 50 ms | 150 ms | 113.7 MiB | 122.0 MiB | **144.2 MiB** |
| `mikan` | **25.12 s** | 10 ms | 40 ms | 61.3 MiB | 65.5 MiB | 4029.7 MiB |
| `ragda` | 70.72 s | <10 ms | 30 ms | **9.2 MiB** | **19.0 MiB** | 1817.2 MiB |

**ragda's typical footprint is 12x smaller than Agda's and its worst case is
12x larger.** Agda's RSS is flat from median to worst (113.7 -> 144.2); ragda's
spans two orders of magnitude (9.2 -> 1817). For a project whose purpose is to
stop OOM on hard developments, **the tail is the number that matters and it
currently points the wrong way.** Fixing that class of blow-up is the highest-
value performance work available.

Caveats that must travel with this table: fastest overall is **mikan**, but
641 of mikan's 641 rejections are `Set`-vs-`Type` dialect, so the three-way set
is biased toward files that dodge the divergence — the mikan column is not a
fair reading of mikan. 789 of 1143 files are under GNU time's 10 ms resolution,
so ragda's median wall clock is a ceiling, not a measurement. And **no
full-type-check row exists for ragda at all**, because `typecheck.rs` has no
success arm; the harness refuses to manufacture one.

### The worst single defect

> **Gone, and it was never diagnosed — 2026-09-12.** `Issue3859b.agda` now
> costs 0.00 s / 10.9 MiB against agda's 0.05 s / 112.0 MiB: a tenth of agda's
> memory rather than 57x it. So did all four of the files said below to "time
> out and probably be the same family" — `Issue3960i` 0.01 s / 15.8 MiB,
> `Issue427` 0.00 s / 11.7 MiB, `Issue655` 0.00 s / 14.4 MiB, and `Issue5801`,
> which was a *different* family and is dealt with above. No file in the 1996
> `Succeed` cases now exceeds a 25 s cap.
>
> The paragraph below hedged its own diagnosis ("that is not verified, and the
> last three confident diagnoses in this project were all wrong") and the hedge
> was right: nothing was ever done to the meta solver or the level machinery.
> The defect went away with work aimed elsewhere. The real tail is an order of
> magnitude smaller and lives somewhere else entirely — `BENCHMARKS.md` §1.55.

`~/agda/test/Succeed/Issue3859b.agda` — **16 lines, one definition**:

| | wall | peak RSS |
|---|---:|---:|
| agda | 0.05 s | 117.6 MiB |
| mikan | 0.02 s | 64.2 MiB |
| **ragda** | >60 s, killed | **6.54 GiB** |

57x agda's memory and >1200x its time. It is a metavariable regression test,
so the meta solver or level machinery is the suspicion — **but that is not
verified**, and the last three confident diagnoses in this project were all
wrong. Four more files time out at 20 s and are probably the same family:
`Issue1108-2` (finishes at ~40 s), `Issue3960i`, `Issue427`, `Issue655`.

### Figures that were wrong, not merely stale

* `BENCHMARKS.md`'s "686 of 1192 modules (58%)" counted `Checking` **lines**.
  They name **155 distinct modules (13.0%)** — `Cubical.Data.Vec.Properties`
  was checked 96 times. Progress was overstated 4.4x.
* `CONFORMANCE-BASELINE.md` §7 said Mikan had never been built on this machine
  while `BENCHMARKS.md` §8, committed the same session, gave its path and
  version.
* `crates/conformance/src/main.rs` hard-codes `rss_backend: "/usr/bin/time"`
  in every JSON it writes — a path that does not exist on this host.
* `ragda --version` under-reports its own build by five features.

### How to sweep the corpora — get this right or your numbers are fiction

```sh
for f in ~/agda/test/Fail/*.agda; do
  timeout 20 ./target/release/ragda \
    -i ~/agda/src/data/lib/prim -i ~/agda/test -i ~/agda/test/Fail "$f"
  echo "$? $(basename $f)"
done
```

**`-i ~/agda/test` is not optional.** Corpus files import `Common.Level`,
`Common.Bool` and friends from `~/agda/test/Common/`. Omit it and those become
`FileNotFound`, which is exit 42 — a *rejection* — so the false-reject count
inflates from 69 to 104 with pure artefacts and the `Fail` rejection count
inflates from 408 to 429. I made exactly that mistake and briefly believed a
merge had caused a 35-case regression. It had not.

The corollary is the rule that matters: **use one script for both columns of
any before/after**, and say which script. Two different methodologies produced
"4784 -> 4733" (an apparent loss) where the comparable measurement was
"4728 -> 4733" (a gain).

## The largest open gap: three checkers exist and none of them run

`positivity/`, `termination/` and `serialise/` are all ported, tested, and
**have no caller**. `rules/decl.rs` now calls `data`/`record`, but
`check_mutual` does not run `mutualChecks`, so `check_decls` returns `Ok(())`
for a module whose data types have **unverified positivity** — exactly the
wrong-accept shape this project forbids. And `agda-cli` does not call
`rules::decl` at all.

So the chain from a source file to a positivity verdict is broken in two
places, and closing it is the highest-value work available. Order matters:
`mutualChecks` first, then the CLI, never the other way round.

Two traps recorded by the authors of those modules:

* `check_strictly_positive` takes a **mutual block**, and
  `DatatypeData::mutual`/`RecordData::mutual` are still `None`. Calling it
  per-definition would silently miss every recursion cycle — the interesting
  half of positivity.
* `rules::data::warn_checks_not_run` emits one `TCWarning` per definition
  naming the checks that did not run. Do **not** drop it for a name that comes
  back `CannotDecide`. Drop it only for a check that genuinely ran and
  genuinely answered.

### The lesson from `Issue5920a`/`Issue5920b`

Worth reading before you trust a plausible-sounding fix. `Definition` gained a
`modality` field and `check_constructor_go` was made to thread the
constructor's quantity through it, with relevance repaired. That was correct,
it was necessary, and I recorded in a code comment that it *should* close
those two cases — marked unverified, because both still exited 86.

Wired up, `check_decls` **accepted both**. `usable_mod` had

```rust
Term::Def(..) | Term::Con(..) => usable_mod_elims(...)
```

so the head's own modality was never read. The threading was necessary and not
sufficient, and the only reason anyone found out is that someone ran it.
`data.rs`'s own doc comment had even named the blocker. **An unverified claim
in a comment is a liability, not a note.** Mark it, and settle it.

## ~~There are two independent serialisation formats~~ — RECONCILED AND WIRED

There is one format, it lives in `agda-tc/src/serialise/`, and `ragda` writes
and reads a real `.agdai`. The driver's container won (a `full_hash` in the
prefix, an open `SectionKind` space, per-section alignment); the payload,
the shared-region layout and the interning-identity argument came the other
way, along with the shape hash and a per-section checksum. `invalidation.rs`
stayed in `agda-driver`, mirroring `Agda.Interaction.Imports`.

**What a load checks, cheapest first**: the policy flags, `FORMAT_ID`, the
shape hash, the source hash, an option fingerprint (the `Debug` of the whole
`PragmaOptions` record, the `DialectPolicy`, the crate version **and the
executable's path/size/mtime**), the source hash of every module in the
recorded cone re-resolved *by name*, the fact that every module that failed to
resolve at write time still does, then every section checksum, then a
certificate. The certificate is not manufactured: it is replayed from an
`agda_tc::serialise::CertificateRecord`, whose only source is `decode_module`
after all of the above has passed.

**The binary's identity is in the fingerprint and that is not decoration.**
`scripts/score.sh`'s `run_case` does *not* pass `--ignore-interfaces`, so a
scored sweep writes and reads interfaces. Without it, an edit to
`agda-tc/src/rules/` followed by a rebuild and a sweep would be answered out of
the *previous* build's interfaces, and a regression would not appear in the
score.

Still refused at *encode* time, so no file is written rather than a wrong one:
`funSplitTree`, `funTreeless`, `primInv` (none populated by this build), a
named domain, a mixfix notation on a serialised name, and a **scratch-tier
handle**. Over `~/agda/test/Succeed`, 102 cases reach the writer: 75 write, 22
refuse on a scratch-tier handle, 5 on a mixfix notation. The 22 are worth a
look by whoever owns the elaborator — a `Definition` in a *checked* signature
holding a handle from the reclaimable tier is §8 risk 1, and the serialiser is
currently the only thing that notices.

## Known false accepts

An incomplete checker is fine and honest. An **unsound** one accepts false
proofs, and every coverage number measured above it is worthless. A wrong
accept is strictly worse than a crash, because a crash is visible.

Two rules follow, and they are not negotiable:

1. **A missing feature raises `Unsupported`/`NotImplemented`. It never
   silently succeeds.** That property is the only reason the coverage numbers
   in this document mean anything.
2. **`~/agda/test/Fail` is the soundness oracle.** 1904 cases that must all
   fail, each with a golden `.err`. *Any `Fail` case ragda exits 0 on is a
   candidate soundness bug.* When triaging one, separate **unsound** (we
   accept on a semantic ground Agda rejects) from **not-yet-reached** (the
   rejecting stage is unported and nothing claims success).

Known false accepts, all of which passed silently until something else
exposed them:

| | |
|---|---|
| `ensureNoLetStms` never ported | three `Fail` cases *passed* |
| `is_problem_solved` | silently **always true** |
| modality guards absent in `rules::inferHead` | irrelevant variable use accepted |
| `let` in a function telescope | bindings leak out; upstream says `NotInScope` |

**A crash can hide a wrong answer.** The `ensureNoLetStms` gap was invisible
until an unrelated abort was fixed, at which point three `Fail` cases started
exiting 0. Re-run the `Fail` suite after fixing any panic.

## Do these next

**Re-measure before you trust an ordering here.** Landing the unifier's
`Solution` step moved **109 files** between census buckets in one commit, so
every count below it shifted at once. Run `scripts/census.sh <label> Succeed`
and take your own baseline; do not quote this list's numbers back at me.

**Done since this list was last written** (verified at `0606db1`, not
recalled): `agda-cli` calls `rules::decl::check_decls` and `mutualChecks`
runs; coverage and termination both have callers; positivity's parameter
environment bug is fixed; `recordConstructorType`'s telescope is built;
`GenericError` is down from ~290 sites to 40; the `checkExpr`
non-termination reproducer checks clean and its `#[ignore]` is gone;
`Terms::intern_pattern_info` exists.

**A cheap, exactly-bounded bucket nobody has touched: warnings.**
`score.sh` reports `by warning name 0/28` and the full sweep at `eff5945`
shows `Succeed` exit-0 at **106** while `score.sh` credits **97**. The gap
is exactly 9, and they are exactly the nine exit-0 `Succeed` cases that
carry a `.warn` golden:

    AbsurdPatternRequiresAbsentRHS   HidingIsPartOfArgumentNameSince2-5-3
    Issue1452-warn                   Issue1886-relevance
    Issue1886-type                   Issue8206
    Issue8435                        LinearConstructor
    Unreachable

These **already type-check correctly**. They are not credited because ragda
emits no warning where Agda emits one, and the harness compares the warning
name. Together with the 28 on the `Fail` side that is ~37 cases whose only
missing piece is diagnostic output — no type theory involved.

Verify the claim before acting on it: exit-0 with a `.warn` golden is
necessary but not sufficient, since the golden's *name* still has to match.


1. **The 215-file certificate bucket** — files that check clean and are not
   certified, split 109 front-end / 106 audit. This is the top blocker and
   it has its own section above. The four kept `certifiable_decl` refusals
   each have their discharge recorded there: `open` needs
   `scope_check_data_or_rec_sig` to stop doing `create_module`/`bind_module`
   at the signature; `import` needs `imports::Imported` to keep concrete
   declarations; module application has a live wrong accept
   (`Fail/Issue7751` exits 0, and `-v1` shows the termination row reads
   `ran` on a copied datatype); non-`BUILTIN` pragmas are dropped by
   `scope_check_pragma` with nothing recording it.

2. **In flight as of 2026-09-12 — do not duplicate.** With-clauses
   (`Rules/With.hs`), instance search (`InstanceArguments.hs`), and
   `variable` declarations (`Generalize.hs`, `rules/decl.rs:370`). Check
   `git log` and `ListAgents` before starting any of the three.

3. **Genuine feature work, not started.** `--sized-types` (~81 files),
   `--cubical` (~53), `--rewriting` (~51). Each is a subsystem and wants its
   own session rather than a slot in a five-agent rotation.

4. ~~**The memory tail.**~~ **Re-measured 2026-09-12, and items 4 and 5 are
   both done.** `Issue3859b` is 10.9 MiB, not 6.54 GiB, and no file in
   `Succeed` times out. The corpus-wide worst case went 1690 MiB -> 300 MiB
   and `Issue1108-2` went 33 s -> 0.50 s. `BENCHMARKS.md` §1.55 has the whole
   distribution.

   What is **left** of the tail, diagnosed and not fixed, is one file:
   `Succeed/ImproveInertRHS.agda`, 300 MiB / 2.8 s against agda's 114 MiB /
   0.07 s, and now the largest peak in the corpus. It is the same bug that
   `reduce.rs` just had — a runaway bounded by a proxy instead of by bytes.
   `instance_arguments.rs`'s `MAX_INSTANCE_SEARCH_DEPTH` is 500 (faithfully,
   it is upstream's `optInstanceSearchDepth` default) and the search allocates
   monotonically until it reaches it: at 50 the same file costs **17.8 MiB /
   0.02 s** with the same exit code. Do **not** lower the constant, that
   changes what is accepted. Add a byte budget beside the depth budget, the
   way `reduce.rs`'s `HEAP_BUDGET_BYTES` sits beside its `STEP_BUDGET`, and
   raise the same graceful error. This is a small, self-contained job.

   The transferable lesson from both: **a budget on steps, or on depth, is not
   a budget on memory.** Where a loop allocates monotonically and is bounded
   by a counter, the counter's limit times the bytes-per-iteration *is* the
   memory ceiling, and nobody chose it. Grep for the other counters.

6. **Interaction: 3 / 523.** 461 of 465 cases gate on `Cmd_load`, which
   needs the full pipeline. The cheapest large bucket left, but it depends
   on everything above.

7. ~~**Reconcile the two serialisation formats**, then wire one in.~~ **Done.**
   See the section above. §6.2's benchmark 4 has been run: against Agda 2.9.0
   on the same module, ragda's uncompressed image is 1.1-2.7x Agda's zstd one,
   its cold check is 35-200x faster, its warm load is 30-300x faster, and its
   peak RSS is 25-120x smaller. What is **not** measured is a big module: this
   build certifies nothing over 1.2 kB in the corpus, so the only large numbers
   come from generated modules. Re-run when the certificate bucket shrinks.

8. **Finish splitting `TypeError::GenericError`** — 40 sites left of ~290.
   No `.err` in any `Fail` case contains `[GenericError]`, so the tag is a
   guaranteed golden mismatch and an unported construct is indistinguishable
   from a real type error. Do it when nothing else is editing `agda-tc`.

Flagged, diagnosed, unfixed — each is a real defect, none is a whole task:

* `TCState::take_awake_constraint` is not journaled, so a rollback across it
  loses the constraint.
* `anti_unify`'s `Pi` case reads `.body` unraised.
* `Succeed/SuperClasses` hangs.
* `Succeed/Issue3407` is rejected for the wrong reason — `checkEmptyTel` is
  unported.

Still-open soundness items, from `docs/SOUNDNESS-AUDIT.md`:

* ~~`MetaInstantiation::is_open` omits `PostponedTypeCheckingProblem`~~ — FIXED.
  It was the cause of the only three timeouts in the corpus: the port read
  "not open" as "solved", collapsed the blocker to `alwaysUnblock`, filed the
  constraint on the awake queue, and drained straight back into the same
  violation forever.
* 21 scope checks did not exist; most now do — re-audit before trusting this.
* `Issue1145` layout silently drops a declaration.
* `monad/state.rs`'s `Undo::DefAdded` removes `by_name` on rollback instead of
  restoring the previous `DefId`, so rolling back a re-registration **deletes**
  the signature entry. Over-rejects, but wrong.
* The remaining unsound cases are mostly `agda-syntax`'s:
  `AttributeKindNotEnabled`, `NotValidBeforeField`, `NoBindingForBuiltin`,
  plus `Infective`/`CoInfectiveImport` which need option infection across
  imports we do not load.

## Infrastructure that now exists (it did not before)

* `~/agda` @ `0140ddcb` and `~/mikan` @ `3cfbd4e8`, the pinned references.
* **Mikan builds**: `cd ~/mikan && cabal list-bin exe:mikan`, reports
  `2.9.0-3cfbd4e`, `optimise-heavily` — flag-comparable to the nix `agda`.
* **Agda built from source** at `~/agda/dist-newstyle`, for the oracle only.
  It is `-f-optimise-heavily`; **never use it for timing**.
* **Token oracle** at `tools/oracle/bin/agda-token-oracle`, `oracle-data/`
  regenerated (56 MB). This is per-case differential testing against real
  Agda and it works — it found 16 real divergences the day it was built.
* `~/agda-stdlib/doc/Everything.agda` generated (benchmark #1).
* Benchmark corpora: `~/cubical` (1192), `~/cubical-categorical-logic` (472),
  `~/1lab` (708 `.lagda.md`), `~/grammars-and-semantic-actions` (**389**, not
  4582 — the rest is `.claude` scratch), `~/agda-stdlib` (1219).

## Things that will bite you

* **This machine has 32 GB, not 16.** `.cargo/config.toml`'s `jobs = 2` is
  stale but harmless. Cap reference-Agda runs with
  `systemd-run --user --scope -p MemoryMax=10G -p MemorySwapMax=0` — the
  library benchmarks declare 4-32 GB ceilings.
* **There is no `/usr/bin/time`.** GNU time is `/run/current-system/sw/bin/time`.
  An agent lost every RSS number in a run to this.
* **`PORTING.md` beats `TYPECHECKER-DESIGN.md` on dialect handling.** §7 says
  compile-time `cfg`; PORTING.md rules 2-3 mandate a runtime `DialectPolicy`
  struct, ban `#[cfg]` on any struct/enum field, and explicitly reject
  compile-time-only features because the divergence is *bidirectional* —
  Mikan's `MaskP` rejects programs Agda accepts and its strict-positivity rule
  accepts programs Agda rejects. This mistake was made and reverted once.
* **Three other design-doc claims proved false**: the `arena-paranoia`
  generation counter cannot work (a stale handle below the new high-water mark
  aliases a live node and reads succeed with a wrong answer); §2.3's
  `Checkpoint` conflated the undo journal with Agda's `CheckpointId`, the
  second of which contains a quadratic worth 8% of a clean 1lab build; and
  `Agda.Syntax.Concrete.Pretty` was described as portable-by-routing when it
  had never been ported at all.
* **Node interning is conditional on spine canonicity.** A bug found here:
  persistent spines were not canonical, so `Def f [x]` did not hash-cons at
  all — silently gutting interning for every applied term. Use
  `elim_intern`/`plus_intern`/`dom_intern`.
* **Laziness was load-bearing for sharing.** The pretty-printer was 16 s and
  OOM-killed until sharing was restored at the `Union` nodes. Expect the same
  in `Reduce` and the constraint solver.
* **Some upstream golden `.err` files are stale.** When one disagrees with both
  the Haskell source and the installed `agda` 2.9.0, trust the sources.
* **`TermId` equality is structural equality ONLY in the persistent tier.**
  This is the sharpest trap in the codebase and it was found the hard way.
  `reduce::normalise` allocates into the bump-allocated **scratch** tier,
  which is deliberately not hash-consed, so two byte-identical `Var 2` nodes
  get different `TermId`s. Any code comparing handles by id after a
  `normalise`, `reduce`, `instantiate` or `whnf` is comparing *allocation
  identity*, not *term identity*.

  The confirmed instance cost us **all of universe polymorphism**:
  `subsumes`, `LevelView`'s **derived** `PartialEq`, `level_max_view`'s
  sort-and-merge and `level_max_diff`'s merge walk all compared by id, so
  `Set a ⊑ Set a` failed for a level variable and every universe-polymorphic
  data type was rejected. `Set a` is how essentially all real Agda is
  written. Upstream compares atoms with the structural `Eq Term`
  (`Conversion.hs:1619`).

  The failure mode is **silent and always directional**: ids differ, so the
  answer is "no". Pure over-rejection, invisible in soundness terms, which is
  exactly why it survived. A `#[derive(PartialEq)]` was one of the four
  guilty sites — you cannot see this by reading.

  Fix by restoring canonical identity (promote to the interned tier) or by
  comparing structurally. **Never** by making the comparison return equal
  without comparing. Run `--features arena-paranoia` on any such fix; it
  exists for precisely this.
* **A `#[derive]` can recurse where your hand-written code does not.**
  `OccursPath`'s derived `Drop`, `Clone` and `PartialEq` walked a `Box` chain
  recursively and overflowed the stack on a 200,000-step path. `steps()` and
  `depth()` were already loops, which is exactly why it hid: the three that
  recursed are the three nobody writes by hand. Path depth follows normalised
  type nesting, so it is user-controlled. Check derived impls on every
  recursive-shaped type.
* **`bytemuck::Pod` is not available for the arena's records, and that is a
  soundness fact rather than an inconvenience.** `NodeTag` is a fieldless enum
  with 24 of 256 valid bit patterns and `TermId`/`SortId`/`LevelId` wrap
  `NonZeroU32`; a `&[Node]` built from a corrupt file and then matched on is UB
  inside a crate that says `forbid(unsafe_code)`. Store plain `u32`/`u8` and
  validate on relocation. `Elim` and `Dom` are `repr(Rust)` besides, so their
  layout is not even stable across compilations.
* **A session rate limit kills every running subagent at once.** It has
  happened three times. The recovery is to resume each one with `SendMessage`
  using its task-id, not to read its worktree and finish the work yourself: the
  worktree has half-written code and none of the intent, while the transcript
  has both. Quote its own last step back to it, confirm its files are intact,
  and list what landed on the branch while it was stopped, because its base is
  now stale. Agents killed within a minute have no worktree — re-dispatch
  those instead. Fold a dead agent's scope into a survivor's brief so no crate
  silently loses its owner.
* **Agent worktrees branch from `master`, not the current branch.** Any
  subagent must first run
  `git merge port/parser-reconciliation --no-edit`, or, if a permission
  classifier refuses it,
  `git checkout port/parser-reconciliation -- crates/ docs/ scripts/ PORTING.md`.
  Several agents silently worked against the non-compiling `master` before
  this was noticed.

## How to know whether you are winning

`scripts/conformance.sh` is the scoreboard and is built not to flatter: it
requires a capability handshake before crediting any pass, counts
"unimplemented" separately from "wrong", and prints nothing for a passing
test under `-v0`. All three properties were verified experimentally with stub
binaries. It reproduces its own 97.9% validation figure against the oracle on
the 1863 Fail+Bugs cases.

`docs/CONFORMANCE-BASELINE.md` holds the measured floor. **It was taken on
`master`, before the option table landed, and its headline 0/4553 with a
single-bar 4384-x-exit-71 histogram is now stale — re-run it.** Option parsing
no longer blocks any case; the wall is now the absent type checker.

For memory, `docs/BENCHMARKS.md` (in progress) and §6.2's methodology. Today's
honest comparison is still the process floor: real `agda` needs **114 MB** to
check a nine-line module and 33 MB for `--version`; `ragda` lexes the whole
4827-file corpus at **7.6 MB** peak. Not the same work — ragda has no type
checker — but it is the floor being defended. Three declared ceilings make a
decent scoreboard: stdlib `-M4.0G`, ccl `-M16G`, cubical `-M32G`. "Checks
cubical under 4 GB" would be a headline.

## The `Agda.Builtin.*` wall came down, and four wrong accepts were behind it

Landed 2026-09-16. `{-# COMPILE #-}` and `{-# FOREIGN #-}` are backend
pragmas; this build has no backend, and neither does `agda` when it is
typechecking without one. **Measured first, because it settles the design**:
`agda` 2.9.0 with no backend loaded exits 0 *in silence* on `COMPILE JS`,
`COMPILE GHC`, `COMPILE NoSuchBackend` and `FOREIGN NoSuchBackend`. An
unrecognised backend is neither an error nor a warning. Only an unresolvable
*name* is remarked on, as a benign `NotInScope` warning, still exit 0.
`addPragma` is `modifySignature . addCompilerPragma` and validates nothing.

So `certifiable_decl`'s `D::Pragma` arm now lets both through, the scope
checker emits `A.CompilePragma`/`A.ForeignPragma` (running upstream's
`unambiguousConOrDef`), and `check_pragma` ports the `isInModule` guard.
`addPragma`/`addForeignCode` are deliberately not ported: their only readers
are backends.

`find_builtin_info` also gained the seven `builtinPostulate` rows — `WORD64`,
`FLOAT`, `CHAR`, `STRING`, `QNAME`, `AGDAMETA`, `IO` — and the three `MAYBE`
rows. `rules::term::lit_type` now asks the builtin table instead of scanning
the `QName` table for the path `Agda.Builtin.Char.Char`, which is what makes
`{-# BUILTIN CHAR #-}` mean anything.

### The numbers

Baseline and after on the same tip, same binaries, `scripts/sweep-corpora.sh`:

```
  Succeed exit-0   323 -> 363   (+40, none lost)
  Fail    exit-0     2 ->   2   (Issue4723, Issue2723; both agda-parity)
  Fail    exit-42  881 -> 888
  score          1111 -> 1157  (+46 gained, 0 lost)
```

The two blocker buckets this was aimed at, re-measured over Succeed+Fail
(3843 cases) before the change — the brief's figures were about right for
first-fire and an order of magnitude low for the cone:

```
  first-fire "a pragma other than BUILTIN"     41
  first-fire "BUILTIN ... has no entry ported" 38
  cone (mentions it anywhere)                 447 / 350 / 615 (either)
```

### What now loads, one file at a time

`./target/release/ragda -i ~/agda/src/data/lib/prim <file>`:

```
  Agda.Builtin.Bool      exit 0
  Agda.Builtin.List      exit 0
  Agda.Builtin.Unit      exit 0
  Agda.Builtin.Maybe     exit 0
  Agda.Builtin.Equality  exit 0   (already did)
  Agda.Builtin.Nat       86  termination + coverage on `_+_` (post-passes, not builtins)
  Agda.Builtin.Char      86  primIsLower           -- TypeChecking/Primitive.hs
  Agda.Builtin.String    86  primStringUncons      -- TypeChecking/Primitive.hs
  Agda.Builtin.Float     86  primFloatInequality   -- TypeChecking/Primitive.hs
  Agda.Builtin.Word      86  primWord64ToNat       -- TypeChecking/Primitive.hs
  Agda.Builtin.Reflection 86 primQNameEquality     -- TypeChecking/Primitive.hs
  Agda.Builtin.IO        86  {-# POLARITY #-}, dropped by `definitions::nice_pragma`
  Agda.Builtin.Sigma     86  BUILTIN SIGMA, still unported (needs runNamesT's type)
  Agda.Builtin.Int       86  BUILTIN INTEGER/INTEGERPOS/INTEGERNEGSUC, still unported
  Agda.Builtin.From{Nat,Neg,String} 86  module application at a record's instance module
```

**The next wall for `Char`, `String`, `Float`, `Word` and `Reflection` is one
thing: `TypeChecking/Primitive.hs`'s `primitiveFunctions` table.** Not the
builtin table, not pragmas. That is the measured follow-up.

`~/cubical` did **not** move. Eight files probed one at a time
(`Core/Primitives`, `Foundations/Prelude`, `Data/{Bool,Nat,Empty,Unit,Maybe,Sigma}/Base`)
have byte-identical blockers before and after: cubical `Partial` patterns,
path-typed targets in `pi_view`, generalisable variables, and names whose
definitions the cone skipped. Nothing in that library is waiting on a
`COMPILE` pragma.

### Four wrong accepts were hiding behind the refusal

Every one is a *pre-existing* defect that reproduces on the unmodified
baseline binary; the pragma refusal was keeping the corpus cases that would
have exposed them at exit 86. This is exactly the failure mode
`scripts/with-oracle.sh`'s header warns about, and the sweep caught all four
within one run of opening the arm.

1. `Fail/Issue4631AsPatternShadowsConstructor` — `concrete_to_abstract`'s
   `C.AsP` arm bound the `@`-variable unconditionally, i.e. the pre-#4631
   behaviour. `test true@_ = true` therefore had a *variable* of type `Set` on
   the right where `agda` has the constructor and reports `[UnequalTypes]`.
2. `Fail/Issue2580` — **two** bugs, and `both_absurd`'s own doc comment
   asserted the false one ("a function whose only clause has no body is an
   absurd lambda whatever it is called").
   - `conversion::atom::both_absurd` had dropped upstream's
     `isAbsurdLambdaName` guard, so every user-written absurd match took the
     "all absurd lambdas are equal" arm and `Def f es == Def f es'` returned
     `Ok(())` **without comparing the spines at all**.
   - `positivity`'s `add_clause_arg_matches` saw no match in an absurd clause,
     because `rules::lhs` does not split on an absurd pattern and leaves a
     `VarP`. The argument read `Unused`, hence `Nonvariant`, hence skipped by
     `compare_elims`. `agda -v tc.polarity.set:20` gives `[_, *]` where this
     build gave `[_, _]`.
   A/B tested: fixing either alone still accepts the repro.
3. `Fail/LiteralTooBig` — `expandLitPattern`'s `n > 20` and `n < 0` guards had
   nowhere to fire, because this port splits on the literal instead of
   expanding it into a `suc`/`zero` tower. Ported into `split_arg`'s `LitP`
   arm.
4. `Fail/Issue1296` — an imported module with an interaction point is
   `[SolvedButOpenHoles]` upstream (`tcWarningsToError`), and nothing here
   asked. `imports::load` now refuses one, gated on that module's own
   `--allow-unsolved-metas` exactly as the audit gates this file's holes.

`scripts/builtin-pragma-oracle.sh` (29 rows) pins the new behaviour, reports
`AGDA-MISMATCH` ahead of `OVER-REJECT`/`WRONG-ACCEPT`, and was verified as a
must-fail by stubbing: 9 rows go `OVER-REJECT` and two go `WRONG-ACCEPT`.

## `INLINE` — done 2026-09-26, and what still blocks its constructor half

Ported: the scope-checker arm (`ConcreteToAbstract.hs:3124` — until now the
concrete pragma was **silently dropped** there, so the typechecker's arm was
unreachable), `checkPragma`'s `InlinePragma` (`Rules/Decl.hs:842`, writing
`FunctionFlags::INLINE` / new `ConstructorData::inline`), `unfoldInlined`
(`Reduce.hs:926`, called from `check_expr_cmp` as upstream's `checkExpr'`
does, with a new `ColdEnv::working_on_types`), and `recordRHSToCopatterns`
(`RecordPatterns.hs:249`) plus a clause-level `etaExpandClause`. Serialise
format 7 -> 8.

`test/Succeed/Issue4702` now passes. `scripts/inline-oracle.sh` has 6 rows,
must-fail verified both ways (stub either mechanism and it fails).

**Update, same day: the constructor half now reaches exit 0.** The audit's
`Defn::Record` arm was demanding `recTerminates == Some(true)`, an obligation
upstream does not have ("records types need not" terminate, `TermCheck.hs`).
It now uses upstream's rule (`is_some()`). A previous attempt at that was
reverted for three wrong accepts; re-measured, two had since been closed and
the third was a real gap — `unguardedRecord` still had pre-2.9 behaviour
(silently disable eta) where 2.9.0 raises `[UnguardedEtaRecord]`. Ported.
Coinductive records can now be certified at all (`tl ones = ones`: agda 0,
ragda 0).

Also open: `Issue6660-Stream` declares `coinductive; pattern`. Upstream warns
and **discards** `pattern` on a coinductive record, so the constructor is
copattern-matchable and `INLINE` applies. This port keeps `pattern`, so the
`INLINE` arm refuses it as "not a copattern-matchable record constructor".
`Issue6660-greet` is additionally blocked in its import cone by
`Agda.Builtin.String` (`primStringFromList` unported).

## `primStringFromList` — done 2026-09-26; `Agda.Builtin.String` now loads

`reduce.rs` has a new `Frame::ListWalk`: upstream's `mkList` for
`FromTerm [Char]` (`Primitive.hs:383`), reducing each cell and each element
before reading it, iteratively. `scripts/string-from-list-oracle.sh` evaluates
(9 rows); must-fail verified both ways, including the cheap wrong version
(stuck list read as empty) which is a WRONG-ACCEPT on `RejNeutral`.

**Cheap next step:** `primShowInteger` is withheld in `primitive/mod.rs`'s
`WITHHELD_WITH_A_REASON` for *the same* missing frame — it decodes `pos u` /
`negsuc u` and then runs `FromTerm Nat` on the subterm. `Agda.Builtin.Int` is
blocked on exactly it. The same force-a-subterm-then-resume shape applies.

Still blocked: `Float` (the `primFloat*` family, withheld deliberately),
`Reflection` (`primQNameEquality`), `FromString` (an unhandled pragma),
`Strict` (`primForce`).

## Two case-tree wrong accepts closed, reduceNat ported — 2026-09-26

Both were present at `3a644b2` and are pinned by `scripts/match-oracle.sh`
(must-fail verified: WRONG-ACCEPT on a HEAD twin):

* **`clausePerm` renaming was missing from `compile_clauses`.** A `Done`
  leaf binds one value per pattern *slot*, dot patterns included; the body is
  scoped over the telescope. Upstream's `unBruijn` applies
  `renamingR (clausePerm c)`; this port did not, so `f x (c {.n} m) = x`
  returned the forced `n`. Ported as `telescope::renaming_r` (tiered: compiled
  bodies must be persistent — a scratch renaming panicked on Issue422).
* **Stuck matches rebuilt from the spliced spine.** `MatchState::orig` now
  keeps the entry spine; every stuck exit uses it (upstream's `patch`).
  `g true n` and `g false n` had both become `g n`.

**Lesson worth keeping:** both surfaced only because reduceNat moved three
Succeed cases and each was chased to the root instead of accepted as noise.
Unit fixtures had pattern-variable indices that were not a permutation —
the invariant the bug violated was never exercised by the tests.

reduceNat itself: `zero`/`suc` whnf to literals (`Frame::SucInc`);
`update_problem_eqs` applies `constructorForm` for ConP only. It revealed two
more with-abstraction wrong accepts (`check-internal-oracle`
`RejStrippedIllTyped{Def,Lit}`): `normalise` did not go under Π, and
`normalise_ty` did not reduce the sort (a sort meta dragged a pattern variable
into Δ₁).

**Open, over-reject:** `test/Succeed/Issue745b` needs upstream's *typed*
`abstractTerm` for constructor with-expressions (`Abstract.hs:169`, #745):
make a temporary `hole` axiom, run `checkInternal'` with a `preAction` that
replaces type-correct occurrences, then `absTerm` the hole. `check_internal.rs`
already has the `Action` enum with a `pre` hook to extend.

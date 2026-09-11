# Brief for the next session

You are continuing a Rust port of Agda and its fork Mikan, in this repository.
Read `PORTING.md` first — **it is the contract, and it outranks
`docs/TYPECHECKER-DESIGN.md` where they disagree, which they do** (see the
dialect note below). Then `docs/HANDOFF.md`.

Work is on branch **`port/parser-reconciliation`**, 24+ commits ahead of
`master`. `master` does not compile. Start with:

```sh
git checkout port/parser-reconciliation
CARGO_BUILD_JOBS=8 cargo test --workspace      # expect 1454+ passing, 0 failing
```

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

## Where things actually stand

The **front end is done and measured**, not merely written:

| | |
|---|---|
| workspace tests | **1454 passing, 0 failing** |
| lex, `~/agda/test` | 4813 / 4827 exit 0 (the 14 are correct rejections; 4 match golden `.err` byte-for-byte) |
| parse (`--dump-cst`), `~/agda/test` | **4679 / 4827** exit 0 |
| literate vs real Agda 2.9.0, `~/1lab` | **708 / 708 byte-exact**, all three position components |
| option parsing | 214 long names, **0 unrecognised**, exit-71 failures 4384 -> **0** |
| `Token` / `Literal` | 352 -> **64** bytes / 320 -> **32** bytes |

The **type checker has Waves 0 through 3** (`docs/TYPECHECKER-DESIGN.md` §5):
`free`, `compiled_clause`, `positivity::occurrence`, `pretty`, the **TCM monad
+ undo journal**, `substitute`, `telescope`, `dialect::DialectPolicy`, the
`arena-paranoia` mode, **`reduce`** (one explicit-stack machine),
`patterns::match`, and the solver core —
`conversion/{mod,atom,elims,sorts,levels,cubical}`, `meta_vars`,
`meta_vars::occurs`, `constraints`. **269 tests** (273 with paranoia).

The **scope checker works**: `scope/monad.rs` and
`translation/concrete_to_abstract.rs` produce `TopLevelInfo { decls, scope }`.
916 of 1959 parsed `Succeed` files scope-check (46.8%), or **89.5%** of those
not blocked by an unresolvable import (the sweep runs with `NoImports`).

**Nothing type-checks an Agda program yet** — Wave 4 (the rule files) is what
remains, and §5 says it is the highly parallel wave: one agent per file over
`Rules/{Term,Application,LHS,LHS/Unify,Def,Data,Record,Builtin,Decl}.hs`, then
`Coverage`, `Positivity`, `Termination/*`, `InstanceArguments`, `Serialise`,
`Interface`.

## Soundness comes first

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

1. **Wave 4, the rule files** — §5 calls this the highly parallel wave, one
   agent per file. Start with `Rules/Term.hs` and `Rules/Application.hs`, and
   do §3.6's defunctionalisation of `TypeCheckingProblem` FIRST: §5 lists it
   under "start early, do not leave to the end" because it constrains
   `Rules/Application.hs`'s signature. Then `LHS`, `LHS/Unify`, `Def`, `Data`,
   `Record`, `Builtin`, `Decl`, then `Coverage`, `Positivity`,
   `Termination/*`, `InstanceArguments`, `Serialise`, `Interface`.
2. **`Monad/Builtin.hs`** — several Wave 2/3 features are implemented but
   inert without it: the nat literal/`suc` duality needs
   `set_nat_constructors`, the cubical shortcuts need `set_cubical_names`, and
   the `Level` primitives need the builtin table.
3. **§3.2's meta path compression** — the chains pruning creates (`?0 := ?1
   args`) are still walked rather than compressed. `instantiate` is in
   `reduce.rs` and already iterates with a `MAX_META_CHAIN` cap; the undo
   record exists and `TCState::set_instantiation` already journals it and
   bumps `reduce_generation`, so rollback safety is free.

   **But it is not the small fix it looks like, and §3.2 understates it.** The
   doc says to "rewrite `?a`'s instantiation to point at the composed result".
   The composed result of *this* walk is spine-dependent, whereas an
   `Instantiation { tel, body }` must be spine-independent — it is applied to
   whatever elims a future occurrence carries. So compression means
   instantiating the solved metas *inside* `?a`'s body while keeping `tel`,
   which is a deep traversal, not a pointer swap.

   That traversal carries the sharing hazard that OOM-killed the pretty
   printer and that made Wave 3 decline to port `occursCheck` as specified:
   rebuilding every node on every path is what you must not do. Rebuild only
   changed paths, and measure on a dag before believing it.


4. **Import resolution** — the scope checker runs with `NoImports`, which is
   the whole difference between its 46.8% and 89.5% figures. A resolver that
   finds a module on the include path, with a cycle guard and a cache, closes
   that gap.
5. **The mixfix parser does not memoise.** `Issue1108.agda` and
   `Issue1904.agda` (2000-4000 element operator chains) do not finish in ten
   minutes in release; upstream uses `Agda.Utils.Parser.MemoisedCPS` and the
   port does not. `Issue1108-2.agda` (one 37 kB line) overflows the parser
   stack separately.


Beyond the type checker, **858 test cases sit behind three subsystems nobody
has touched**: interaction mode (585 cases, ~8.5k lines), the compiler
backends (160), and LaTeX/HTML (92). "Feature parity" includes an editor
protocol and two code generators.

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

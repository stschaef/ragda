# Brief for the next session

You are continuing a Rust port of Agda and its fork Mikan, in this repository.
Read `PORTING.md` first — **it is the contract, and it outranks
`docs/TYPECHECKER-DESIGN.md` where they disagree, which they do** (see the
dialect note below). Then `docs/HANDOFF.md`.

Work is on branch **`port/parser-reconciliation`**, 73+ commits ahead of
`master`. `master` does not compile. Start with:

```sh
git checkout port/parser-reconciliation
CARGO_BUILD_JOBS=8 cargo test --workspace      # expect 1863 passing, 0 failing
```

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

**The type checker is now reachable from the binary.** Until commit `85f34d9`
it was not: `cargo tree -p agda-cli` listed only `agda-syntax` and
`agda-utils`, so every claim that "ragda type-checks expressions" was true of
the library and false of the product. All four crates are now linked.

| | |
|---|---|
| workspace tests | **1863 passing, 0 failing** |
| `test/Fail` rejections (exit 42) | 353 -> **393** |
| `test/Fail` **unsound** (silently accepted) | 149 -> **85** |
| rejections carrying the golden's own `[ErrorName]` | 169 -> **228** |
| `test/Succeed` false rejects | 94 -> **69** |
| `test/Fail` exit 0 | **0**, in both sweep modes |
| literate vs real Agda 2.9.0, `~/1lab` | **708 / 708 byte-exact** |
| scope-only, 51 files: agda vs ragda | 3.56 s / 124,008 KB vs **0.18 s / 14,448 KB** (19.8x faster, 8.6x smaller) |

That last row is the only genuinely like-for-like performance number we have
(`agda --only-scope-checking` against `ragda --dump-ast`). **It says nothing
about type checking.** Do not generalise it.

## The largest open gap

`rules/decl.rs`, `rules/data.rs` and `rules/record.rs` all exist, and
**`decl` does not call `data`/`record`**. A `data` or `record` declaration
reaching `decl` raises `NotImplemented`. Wiring them is the single highest-
value integration step, and it is what makes `Fail/Issue5920a` and
`Issue5920b` reachable at all — both currently exit 86.

remains, and §5 says it is the highly parallel wave: one agent per file over
`Rules/{Term,Application,LHS,LHS/Unify,Def,Data,Record,Builtin,Decl}.hs`, then
`Coverage`, `Positivity`, `Termination/*`, `InstanceArguments`, `Serialise`,
`Interface`.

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

Ordered by value. Items 1-6 are running as agents as of 2026-09-11; check
`git log` before starting one, it may already have landed.

1. **Wire `decl` -> `data`/`record`.** The largest open gap, described above.
   `DataSig`/`RecSig` must register as `Defn::DataOrRecSig { n_pars }` (use
   `data::sig_n_pars`), `checkMutual` must set `tc.env.cold.mutual_block`, and
   `check_data_def` must run inside an undo scope because a failure leaves a
   partially built `Datatype` in the signature.

2. **`Rules/LHS`** — pattern matching. **Coverage is blocked on this** and
   cannot start until it lands. It is also what caps the elaborator: five of
   the six new `Succeed` false rejects are implicit-argument insertion.

3. **Five `agda-syntax` front-end gaps**, each with a measured cost:
   * `HiddenArg`/`InstanceArg` do not know argument position, so
     `HiddenNotInArgumentPosition` fires on legal code. Worth **32 `Succeed`
     files**, and lets `agda-cli`'s `warnings.rs::UNRELIABLE` suppression list
     be deleted.
   * `recordConstructorType` is dropped (`RecDef::ty = underscore()`), so
     **every dependent record** parks on `NotImplemented("projection
     application")`. This is what caps record coverage at 71.6%.
   * `bind_def_params` drops parameter names and modalities, making
     `NoParameterOfName` undetectable. `rules/term.rs`'s `mk_dom` never sets
     `Dom::name` either, so the match fails from both sides.
   * `OverlappingTokensWarning` is never *detected*; promotion is already
     wired, so three `*SpanningComment` cases land the moment it fires.
   * The useless-`import M args` short-circuit (`Issue2579UselessImport`).

4. **Split `TypeError::GenericError`.** It is `agda-tc`'s catch-all for ~290
   upstream constructors, and **no `.err` in all 1850 `Fail` cases contains
   `[GenericError]`** — so the tag is a guaranteed mismatch, and an unported
   construct is currently indistinguishable from a real type error. This is
   why 26 otherwise-good rejections had to be dropped. Needs a real error
   variant and a separate `NotImplemented`. ~290 sites: do it when nothing
   else is editing `agda-tc`.

5. **Positivity, termination, serialisation** — running. `data.rs`/`record.rs`
   currently emit one `TCWarning` per definition naming the checks that did
   not run, and leave `mutual` as `None`. Nothing pretends.

6. **Coverage** — blocked on item 2. Dispatch it the moment `Rules/LHS` lands.

7. **Interaction** — ported as far as it can be; 461/465 cases gate on
   `Cmd_load`, which needs the full pipeline.

Still-open soundness items, from `docs/SOUNDNESS-AUDIT.md`:

* `MetaInstantiation::is_open` omits `PostponedTypeCheckingProblem`.
* `check_mutual` does not run `mutualChecks`.
* 21 scope checks do not exist.
* `Issue1145` layout silently drops a declaration.
* The remaining 85 unsound cases are mostly `agda-syntax`'s:
  `AttributeKindNotEnabled` 10, `NotValidBeforeField` 6, `NotInScope` 6,
  `NoBindingForBuiltin` 5, `InvalidDottedExpression` 4, plus
  `Infective`/`CoInfectiveImport` 11 which need option infection across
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

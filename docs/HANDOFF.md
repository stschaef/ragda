# Continuing on another machine

## What this repo needs that is not in it

The port is written *against* the Haskell sources, and several tools link or
diff against them. Clone both at the commits this work was done against:

```sh
git clone https://github.com/agda/agda ~/agda
git -C ~/agda checkout 0140ddcb527bbf29f80c3f9970efd0ae2a37e096

git clone git@codeberg.org:1lab/mikan.git ~/mikan
git -C ~/mikan checkout 3cfbd4e8ee4c497184ad6ca63edbfc3b7e2e72c8
```

Override the locations with `AGDA_REFERENCE_REPO` / `MIKAN_REFERENCE_REPO`
(the dev shell sets both, defaulting to `$HOME/agda` and `$HOME/mikan`).

A built reference `agda` is also needed for the oracle and the conformance
harness's `--reference` mode. On this machine it came from nix
(`agda` 2.9.0 on PATH). Mikan has **never** been built here, so there is no
Mikan oracle yet — `cabal build lib:Mikan` in `~/mikan` would enable one.

## Build

```sh
nix develop          # pinned toolchain via rust-toolchain.toml
cargo check --workspace
cargo test --workspace
```

## Read this before running anything heavy

`.cargo/config.toml` caps `jobs = 2` **deliberately**. This work was done on a
16 GB machine with many concurrent agents and it swapped hard. If your machine
is bigger, raise it; if you are running agents in parallel, do not.

Never run the large-library memory benchmarks alongside builds. The
developments involved declare heap ceilings of 4-32 GB (see `docs/BASELINE.md`).

## Regenerating derived data

Not committed, all reproducible:

* `oracle-data/` (54 MB) — `scripts/oracle-tokens.sh`
* `tools/oracle/bin/` (78 MB) — `tools/oracle/build.sh`; links against
  `~/agda/dist-newstyle`, so it is machine-specific and must be rebuilt
* `target/` — cargo

## State at the time of this push

* `cargo test -p agda-utils` — **185 pass**.
* `agda-syntax` — **746 tests pass**, 1 fails (`parser::tokens::token_stays_small`,
  which is RECONCILE item 20 and is *correctly* failing: `Token` is 352 bytes
  against a 128-byte bound).
* `cargo check --workspace` — **65 errors, all in exactly two files**:
  `parser/grammar.rs` (40) and `parser/helpers.rs` (25). Everything else in the
  workspace compiles. Those two were written against a `concrete` module that
  has since grown `is_pattern`, `expr_to_pattern`, `expr_to_pattern_with_holes`
  and `span_allowed_before_module`; the errors are name-resolution disagreements
  about which module owns those, not logic errors. RECONCILE item 21 has the
  full list.

So: the tree does **not** build end to end yet. Fixing item 21 is the first job.

## Where to pick up

1. `docs/RECONCILE.md` is the live list of cross-module items, with rulings
   already adjudicated against the Haskell. Start there.
2. The largest open memory item is #20: `abstract_syntax::name::QName` is 320
   bytes, which inflates `Literal` (320) and `Token` (352). Boxing
   `LitQName` alone takes `Literal` to 32 bytes.
3. `ragda` is not yet wired to the landed lexer — it is behind the
   off-by-default `lexer` cargo feature. The harness's
   `--conformance-capabilities` handshake is now implemented
   (`crates/agda-cli/src/conformance.rs`) and the exit-code conflict is settled
   at 86 (RECONCILE item 19), but the handshake still advertises *no* suite:
   every case exits 71 on unported flags before the pipeline runs. Wiring the
   lexer, porting the option table, and then flipping
   `front_end_reaches_a_verdict()` is what turns `0 / 4554` into a real
   conformance number.
4. The type checker is designed (`docs/TYPECHECKER-DESIGN.md`) and its core
   datatypes are written (`crates/agda-tc/src/syntax_internal.rs`), but no
   type checking is implemented.

## Orientation

| Document | What it is |
|---|---|
| `PORTING.md` | the conventions every contributor and agent follows |
| `docs/BASELINE.md` | reference Agda's measured time and memory |
| `docs/TYPECHECKER-DESIGN.md` | term representation, TCM replacement, memory strategy |
| `docs/MIKAN-DIVERGENCE.md` | all 19 semantic forks, and the dialect design |
| `docs/TEST-SUITES.md` | what each upstream suite means and how passing is judged |
| `docs/DIFFERENTIAL-TESTING.md` | the token oracle and its format |
| `docs/RECONCILE.md` | open cross-module items |

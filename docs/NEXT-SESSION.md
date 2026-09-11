# Brief for the next session

You are continuing a Rust port of Agda and its fork Mikan, in this repository.
Read `PORTING.md` first — it is the contract every contributor works from — then
`docs/HANDOFF.md` for what this repo needs that is not in it (the reference
Haskell checkouts, pinned to exact SHAs).

## The goal, unchanged

Pass the test suites shipped by both languages (~4554 runnable Agda cases,
~3575 Mikan), and behave the same or better on time **and peak resident
memory**. Memory is a first-class goal, not a nice-to-have: Agda's practical
failure mode on hard developments is OOM, and the memory growth is usually
*why* it gets slow.

## Where things actually stand

The **front end is ported**: position, the lexer and layout algorithm, the
concrete syntax tree, the grammar parser, the mixfix operator parser, the
declaration nicifier, scope, abstract syntax, `Syntax.Common`, the
pretty-printer, builtins, and the `Agda.Utils` data structures. About 97k lines
of Rust, ~930 tests passing.

The **type checker is designed but not implemented**. `docs/TYPECHECKER-DESIGN.md`
is the plan; `crates/agda-tc/src/syntax_internal.rs` has the core datatypes.

Nothing type-checks an Agda program yet. `ragda` reads a file and stops.

## Do these first, in this order

1. **Make the workspace build.** `cargo check --workspace` reports **64 errors,
   all in `parser/grammar.rs` and `parser/helpers.rs`**, and they are all name
   resolution — imports and ambiguous globs, no logic. But fixing them does
   **not** take you to 0: it takes you to **~185**, because `rustc` aborts
   before type checking when resolution fails, so those 64 are *gating* ~185
   latent type errors. Plan for both layers in one pass; a session that fixes
   only the imports will look like it tripled the error count.

   **Layer 1 (64 errors, import-only).** Verified fixable last session — the
   exact recipe, name by name, is in `docs/RECONCILE.md` item **21**, "Layer 1".
   The headline: 42 of them are one glob collision (both files glob
   `crate::common::*` *and* `crate::concrete::*`, which both legitimately export
   `ImportDirective`/`Using`/`Renaming`/`ImportedName`/`RewriteEqn` — the
   generic and its instantiation, exactly as `Common.hs` and `Concrete.hs` do).
   Neither module is wrong; add explicit imports to shadow the globs. Do not
   move anything.

   **Layer 2 (~185 errors, the real work).** One disagreement:
   `concrete::Expr`/`Pattern`/`Declaration` were ported with **boxed payload
   structs** — `Expr::App(Range, Box<App>)` — because PORTING.md asks for it and
   it is what keeps those enums at 48 bytes. But `grammar.rs`/`helpers.rs` were
   transcribed from `Parser.y` against Haskell's **flat multi-argument
   constructors** — `App Range Expr (NamedArg Expr)`. So every construction site
   passes 3-4 arguments to a 2-argument variant and every `match` destructures
   3 fields out of 2. That is 57 `E0061`, 14 `E0023` and most of 85 `E0308`.
   The tail is small API drift (`E0599`/`E0609`), functional-vs-`&mut` lens
   calls (`E0631`), and `Expr`/`Pattern` printed with `{}` when they implement
   `Pretty`, not `Display` (`E0277` — and those strings are compared against the
   golden `.err` files, so the formatting is not a free choice).

   `docs/RECONCILE.md` item **21** has the per-class checklist for both layers.
   This is mechanical and large; do **not** redesign either side to fix it. In
   particular do not un-box `concrete` — the boxing is correct and load-bearing
   for memory. Update the parser to the boxed shapes.

   Nothing found so far implicates the grammar port itself — across all 249
   errors seen, not one is about a production, a token, or a precedence
   decision. Preserve the `Parser.y` logic exactly; the edits are re-spellings
   of constructor calls.

2. **Wire `ragda` to the lexer.** The lexer is written and tested (it lexed 2.73M
   tokens across agda-stdlib and the Cubical library with zero errors) but sits
   behind an off-by-default `lexer` cargo feature because `agda-syntax` did not
   compile. Turn it on.

   RECONCILE item 19 is **done**: the exit-code conflict is settled at **86**
   (the harness moved; `ragda` did not), and `ragda --conformance-capabilities`
   is implemented in `crates/agda-cli/src/conformance.rs`.

   What is still needed to turn `0 / 4554 unsupported` into a real conformance
   number, in order:

   a. **The option table.** Every suite passes `--ignore-interfaces`,
      `--no-libraries`, `--double-check` and (for `Succeed`) `--vim`, none of
      which `options::parse` knows, so every case exits **71** with an option
      error before the pipeline runs. Until this is fixed, advertising any
      suite in the handshake would score ~4554 `fail`s for cases that are
      really "not ported yet".
   b. **The pipeline reaching a verdict** (lexer on, then parser).
   c. Then flip `front_end_reaches_a_verdict()` in
      `crates/agda-cli/src/conformance.rs`, which is the single place the
      advertised suite list comes from.

   This is the highest-value item after (1), and it also lets the token oracle
   diff us against real Agda across the whole corpus.

3. **Shrink `Name` and `QName`.** `abstract_syntax::name::Name` is **296 bytes**
   (two whole concrete names plus a `Fixity_`, inline) and `QName` is **320**.
   That inflates `Literal` to 320 and `Token` to 352 — `token_stays_small` is
   failing correctly because of it. Boxing `LitQName` alone takes `Literal` from
   320 to 32 bytes. The type-checker design additionally wants a 4-byte `QName`
   handle in `agda-tc` (RECONCILE items 14 and 20). This is the largest memory
   lever left in the front end.

4. **Then start the type checker**, following `docs/TYPECHECKER-DESIGN.md`'s
   dependency-ordered plan. Build the `--features arena-paranoia` validation
   mode *first*: a scratch-tier arena id leaking into long-lived state produces
   a silently wrong term, not a crash.

## Things that will bite you

* **This machine has 16 GB of RAM.** `.cargo/config.toml` caps `jobs = 2`
  deliberately. Never run the large-library benchmarks alongside builds — those
  developments declare 4-32 GB heap ceilings and will swap the machine to a
  halt. This has already happened once.
* **Colocated jj does not move the git branch.** `jj commit` advances the
  working-copy commit; `master` stays put. Run `jj bookmark set master -r @-`
  before pushing, and verify with `git rev-list --count origin/master` — a short
  push reports success.
* **Some upstream golden `.err` files are stale** relative to the code that
  generates them (found independently by three agents: the mixfix, nicifier and
  pretty-printer ports). When a golden disagrees with `Errors.hs` and with the
  installed `agda` binary, trust the sources.
* **Agda prints diagnostics to stdout, not stderr**, and exit code 42 is
  load-bearing — it selects "compare stdout only" in the test runner.
* **Laziness is sometimes load-bearing for performance, not just semantics.**
  The pretty-printer port was 16 seconds and OOM-killed until sharing was
  restored explicitly at the `Union` nodes. Expect the same hazard in `Reduce`
  and the constraint solver.

## How to know whether you are winning

`scripts/conformance.sh` is the scoreboard, and it is built not to flatter us:
under `-v0` a passing test prints nothing, so it requires a capability handshake
before crediting any pass, and it counts "unimplemented" separately from
"wrong". It has been validated against the real Agda binary at **97.9%** on the
1871 `Fail`+`Bugs` cases, so it can be trusted about us.

`docs/BASELINE.md` holds the numbers to beat. The honest comparison so far is
the process floor: **51.1 MB for `agda --version` against 1.7 MB for `ragda`**.
Everything past that is unearned until the type checker exists.

# rustagda

A Rust implementation of [Agda](https://github.com/agda/agda) and its fork
[Mikan](https://github.com/mikan-lang/mikan).

## Why

Agda is a dependently typed language and proof assistant. Its reference
implementation is ~172k lines of Haskell; Mikan is a ~149k-line fork. Both are
excellent, and both hit the same wall on serious developments:

* **Memory.** Large proofs balloon in memory, and the growth is usually *why*
  they get slow. Bad proofs OOM outright. A trivial nine-line module already
  costs ~156 MB peak RSS under Agda 2.9.0 on this machine.
* **Speed.** Beyond the memory effects, the front end and the evaluator leave
  constant factors on the table.
* **Safety.** `__IMPOSSIBLE__` is reached in practice.

This port targets all three, with memory footprint treated as a primary goal
rather than a nice-to-have. See [PORTING.md](PORTING.md) for the design rules
that follow from that.

## Success criteria

The port is judged against the reference implementations, not against itself:

1. Pass the test suites shipped by both languages — ~4800 `.agda` cases across
   `Succeed`, `Fail`, `interaction`, `Compiler` and the rest, with golden
   outputs compared the way upstream compares them.
2. Behave the same or better on time **and peak RSS**, measured per case
   against the installed reference binaries.

`crates/conformance` measures (1) and (2) continuously; `scripts/baseline-agda.sh`
records the reference numbers we have to beat.

## Layout

One crate per top-level Haskell namespace, so Rust module paths mirror the
original module tree:

| Crate            | Haskell namespace                            |
|------------------|----------------------------------------------|
| `agda-utils`     | `Agda.Utils.*`                               |
| `agda-syntax`    | `Agda.Syntax.*` (positions, lexer, parser, CST/AST) |
| `agda-tc`        | `Agda.TypeChecking.*`, `Agda.Termination.*`  |
| `agda-driver`    | `Agda.Interaction.*`, `Agda.Compiler.*`      |
| `agda-cli`       | `Main` — the `ragda` binary                  |
| `conformance`    | the test harness (no upstream counterpart)   |

`Agda.Syntax.Parser.Lexer` is `agda_syntax::parser::lexer`, and so on. The one
exception is `Agda.Syntax.Abstract`, which becomes `abstract_syntax` because
`abstract` is a reserved word in Rust.

Agda and Mikan are ported as one core with the divergences behind a dialect
switch rather than as two trees; see `docs/MIKAN-DIVERGENCE.md`.

## Building

```sh
nix develop          # pinned toolchain, or use rustup with rust-toolchain.toml
cargo build
cargo test
```

## Status

Early. The front end is under construction; the type checker is not started.
`ragda` reports `unimplemented` for stages that are not ported yet, and the
conformance harness counts those separately from wrong answers, so the pass
rate it prints is honest.

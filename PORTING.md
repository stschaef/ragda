# Porting conventions

This repository is a port of Agda (`$AGDA_REFERENCE_REPO`, default `~/agda`,
Haskell sources under `src/full/Agda/`) and its fork Mikan
(`$MIKAN_REFERENCE_REPO`, default `~/mikan`, sources under `src/full/Mikan/`)
to Rust.

Mikan is a fork of Agda (fork point `a96a39205d`, 2026-04-19; Mikan is 273
commits past it, Agda 161). We port the shared core once and factor the
divergences out, rather than duplicating the tree — 51.9% of the 422 shared
modules need no dialect awareness at all.

**The divergence is bidirectional**: neither language is a subset of the other.
Mikan's `MaskP` patterns *reject* programs Agda accepts; its strict-positivity
rule for matched arguments *accepts* programs Agda rejects. So a dialect is a
behavioural parameter, not a feature subset. See `docs/MIKAN-DIVERGENCE.md` for
all 19 semantic forks, each pinned to a commit.

The strategy, in one line per layer:

1. **Union the core datatypes.** `Agda ∪ {CofUniv, MaskP}`. Keep all five
   `ArgInfo` fields even though Mikan deleted modalities; pack `Modality` into a
   `u32` so Mikan pays 4 bytes for what it does not use. Enforce "always
   default" with a constructor, not with the type.
2. **`DialectPolicy`** — a plain struct of ~20 named behavioural switches, one
   per semantic fork, each doc-commented with its Mikan SHA, built once and
   threaded through the type-checker state. Greppable and testable. Explicitly
   *not* scattered `if dialect == Mikan` tests.
3. **Cargo features only for the 63 genuinely detachable modules** (sized types,
   rewriting, backends, musical coinduction). Hard rule: a feature may gate a
   `pub mod` and a call site, **never a field inside a `struct` or `enum`** —
   otherwise rule 2 above stops holding and the trees stop diffing.
4. **Options as a data table**, transcribed from Mikan's own `deadPragmaOptions`,
   which already encodes the taxonomy as data.
5. **One message catalogue keyed by `(ErrorName, Dialect)`.** Of the 1961 shared
   golden outputs, 318 genuinely differ and 274 of those are Mikan's own change;
   100 differ in the error *code*, not just the prose. That is a rendering
   problem, so keep it in the renderer.

Rejected, with reasons: compile-time-only features (kills the single binary and
the language server, and puts `#[cfg]` inside core enums) and generic
parameterisation `Term<D>` (infects all 150k lines).

## Ground rules

1. **No `unsafe`.** Every crate carries `#![forbid(unsafe_code)]`. Do not
   remove it. If you think you need `unsafe`, you need a different data
   structure.
2. **Mirror the module tree.** `Agda.Syntax.Parser.Lexer` becomes
   `agda_syntax::parser::lexer`, in `crates/agda-syntax/src/parser/lexer.rs`.
   Do not merge or re-shuffle modules. The one licence to subdivide is when a
   Haskell module is over ~1500 lines: then make it a directory with private
   submodules and re-export from `mod.rs`, so the *public* path is unchanged.
3. **Deviate only for a reason, and write the reason down.** Where the Rust
   representation differs from the Haskell one, say so in a `# Deviation from
   the Haskell original` doc-comment section, stating what is preserved
   (behaviour) and what is gained (memory, time, safety). See
   `crates/agda-syntax/src/position.rs` for the intended style.
4. **Port the invariants, not just the types.** Where the Haskell has an
   `xInvariant` predicate or a comment stating a precondition, encode it as a
   constructor that cannot produce a bad value, or as a `fn invariant()` plus
   a test, or both.

## Naming

Mechanical, so that independently written modules agree:

| Haskell                          | Rust                                    |
|----------------------------------|-----------------------------------------|
| type/constructor `Foo`           | `Foo`                                   |
| data constructor `Bar` of `Foo`  | variant `Foo::Bar`, name kept verbatim  |
| record field `fooBarBaz` of `Foo`| field `bar_baz` (drop the type prefix)  |
| field `bar` with no prefix       | field `bar`                             |
| function `fooBar`                | `foo_bar`, as a method when it takes the type as its first argument |
| class `HasRange` / `KillRange`   | trait `HasRange` / `KillRange`          |
| `Foo' a` (range-polymorphic)     | `Foo<A>`                                |
| `Maybe a`                        | `Option<A>`                             |
| `List1 a`                        | `agda_utils::List1<A>`                  |
| `String` / `Text` for identifiers| `agda_utils::Symbol` (interned)         |
| `String` for user-facing message text | `String`                           |

Keep Haskell's constructor spelling even when it is not idiomatic Rust
(`Hiding::NotHidden`, not `Hiding::Visible`): the point is that a reader can
diff the two trees.

## Representation defaults

* Identifiers are `agda_utils::Symbol` (4 bytes, interned, integer equality),
  never `String`.
* Ranges are `agda_syntax::position::Range` — 32 bytes, `Clone` is a memcpy in
  the common case. Every syntax node should carry one where the Haskell does.
* Prefer `Box<T>` over `Rc`/`Arc` for tree-shaped data with one owner; use
  `Arc<T>` only for genuinely shared, immutable structure.
* Prefer `Vec<T>` to linked lists. Where the Haskell relies on laziness for
  performance (infinite lists, knot-tying), use an iterator, and say so.
* Enums with a payload only on some variants: box the payload if it makes the
  enum more than ~3x the size of its smallest variant.

## Tests

Every module you port ships with unit tests in a `#[cfg(test)] mod tests` at
the bottom of the file. Test the invariants and the interesting equations
(associativity of range fusion, round-tripping, precedence of fixity
resolution), not the trivial getters. Where the Haskell has a QuickCheck
property in `test/Internal/`, port it as a test.

## Ownership while the port is in progress

Each agent owns a disjoint set of files and writes **only** those. Module
wiring (`lib.rs`, `mod.rs` files) is owned by the coordinator. If you need a
new module directory, create your own file inside it, and report the `pub mod`
line you need rather than editing a `mod.rs` you do not own.

If a type you need from another module does not exist yet, `use` it at the
path the table above dictates and write your code against it. A reconciliation
pass fixes up any mismatch; do not invent a local duplicate.

## Memory is a first-class goal

Agda's practical failure mode on hard developments is not that it is slow, it
is that it **runs out of memory**, and the memory growth is usually *why* it is
slow. We take Mikan's stance: minimising the memory footprint of a proof is a
primary design goal, ranked alongside correctness, and ahead of raw
single-threaded speed where the two conflict.

Concretely, when you make a representation choice:

1. **Share structure aggressively.** The blow-up in a large development comes
   from normal forms that repeat the same subterms thousands of times. Prefer
   representations that let identical subterms *be* one object (hash-consing,
   interning, arena indices) over ones that copy. A design where
   `normalise` can duplicate a subtree is a design that OOMs.
2. **Prefer 4-byte arena indices to 8-byte pointers** for anything that appears
   in the millions (terms, names, ranges). Half the reference size, better
   cache density, and no per-object allocator header.
3. **Do not retain what you can recompute**, and do not let a small live object
   pin a large dead one. In particular, watch closures and explicit
   substitutions: an unevaluated substitution that retains an entire context is
   exactly the leak that kills the Haskell implementation.
4. **Bound the peak, not just the total.** Streaming and incremental processing
   beat build-then-consume. Interface files should be decoded lazily rather
   than inflated wholesale into the heap.
5. **Fail gracefully rather than being OOM-killed.** Long term we want a
   configurable memory budget that produces a real Agda error with the
   offending goal, instead of the kernel killing the process. Keep allocation
   paths in a shape where that is possible: no unbounded recursion on
   user-controlled depth without a check.
6. **Do not reproduce the failure on the dev machine.** This box has **16 GB
   of RAM**. Agda developments that need `-M12G`/`-M16G`/`-M32G` ceilings must
   be measured somewhere with the headroom, or with a ceiling this machine can
   actually survive, and **never** alongside a dozen concurrent builds. Cap
   `cargo` parallelism (see `.cargo/config.toml`) and run memory benchmarks
   sequentially and alone. Swapping the machine to a halt teaches us nothing we
   did not already know from the declared ceilings.
7. **Measure it.** Any claim that the port is better must come with numbers for
   *peak RSS* on the benchmark developments, not only wall-clock time. Peak RSS
   is a headline metric of this project, not a footnote.

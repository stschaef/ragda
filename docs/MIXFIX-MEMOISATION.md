# When memoising a parser is not enough: values have to be cheap too

A parser that memoises correctly can still be cubic. This is a write-up of a
case where it was, what the real cause turned out to be, and the general shape
of the mistake — which has nothing to do with Rust, or with Agda's mixfix
grammar in particular.

## The symptom

`ragda`'s mixfix operator parser did not terminate on two files in Agda's own
test suite:

| file | shape | before |
|---|---|---|
| `test/Succeed/Issue1108.agda` | 3803 operands, right-associative | **killed at 660 s, unfinished** |
| `test/Succeed/Issue1904.agda` | comparable, left-associative | 33.9 s |

Real Agda parses both without trouble. `Issue1108.agda` is, pointedly, Agda's
own regression test for a stack overflow in this area, so the grammar is known
to be hostile.

## The wrong diagnosis

The obvious hypothesis — and the one I handed the agent — was that the port had
simply not implemented memoisation. Agda's mixfix parser is
`Agda.Utils.Parser.MemoisedCPS`, and the module name is load-bearing: the
operator grammar is ambiguous, and a naive backtracking parser over it is
exponential in chain length. "We didn't port the memoisation" is a tidy story
that fits the symptom.

It was wrong. The port *does* memoise, faithfully: the table is keyed on
`(position, MemoKey)`, consulted check-then-insert-then-run, and it memoises
exactly upstream's set of parsers — `TopK`, `AppK`, `NonfixK`, `NodeK`,
`PostLeftsK` — with `PreRightsK` deliberately excluded, because upstream's
`memoiseIfPrinting` is the identity when parsing rather than printing.

Measuring the table settled it: entries grew as `6n+3`, and results grew
linearly. **The memo table was linear in `n` all along.** The search was being
shared correctly. Something else was cubic.

## The actual cause

Memoisation shares the *search*. It does not, by itself, share the *results*.

Upstream's memoised values are Haskell thunks whose subterms are shared, so
when a memoised result becomes an operand of a larger result, that costs a
pointer. The port's memoised values were fully-constructed syntax trees
(`Rc<Expr>`, where `Expr` is a tree of boxes). Making one an operand of a
larger result meant **copying it**.

So every *delivery* of a memoised result cost the size of what it carried,
rather than O(1). Multiply that by how many times results are delivered:

| chain shape | results delivered | cost per delivery | total |
|---|---|---|---|
| left-associative | `Θ(n)` | `Θ(n)` | **`Θ(n²)`** |
| right-associative | `Θ(n²)` | `Θ(n)` | **`Θ(n³)`** |

The right-associative case is worse because `preRights` is entered at every
position and has `Θ(n−i)` parses at position `i`. That `Θ(n²)` delivery count
is upstream's too — it is not a porting defect. Upstream simply pays O(1) per
delivery, so `Θ(n²)` deliveries cost `Θ(n²)`, not `Θ(n³)`.

**The lesson in one line: memoisation buys you the complexity you expect only
if handing back a memoised result is O(1).**

## The fix

Stop storing built trees. Store a node that *records the build without
performing it*:

```rust
enum Val<E> {
    Done(E),                                   // a token from the input
    Op { sect, kind, m, left, right },         // a deferred OpMatch::build
    App { head, args },                        // a deferred appP fold
}
type V<E> = Rc<Val<E>>;
```

`V<E>` is what the memo table stores, so a delivery is a pointer copy. A
separate `force` walks the structure and performs the builds — **once**, and
only for the results that reached the end of the input. Those are exactly the
thunks Haskell would have forced.

Two details mattered:

* The nodes form a **DAG**, not a tree. A shared operand is one node with many
  parents, which is the entire point; forcing must not re-expand it per path.
* Some decisions must be made **without** forcing. Deciding whether an argument
  is hidden or instance is structural — `build` and `app` only ever produce
  certain constructors — so that test reads the `Val` shape directly rather
  than forcing to find out.

## The result

Measured in release, on synthetic chains of `n` operands:

| n | infixr before | infixr after | infixl before | infixl after |
|---:|---:|---:|---:|---:|
| 400 | 16.5 s | 13.1 ms | 153 ms | 2.4 ms |
| 800 | — | 50.0 ms | — | 5.4 ms |
| 1600 | — | 206 ms | — | 12.0 ms |
| 3200 | — | 846 ms | — | 27.2 ms |

Fitted exponents: infixr `n^3.06 → n^2.02`, infixl `n^2.07 → ~linear`. The
`n^2.02` is upstream's own delivery count, so that is the floor without
changing which parses are found.

On the real files: `Issue1108.agda` **660 s unfinished → 1.45 s**;
`Issue1904.agda` **33.9 s → 0.415 s**, an 82× improvement.

## How we knew the results did not change

A performance change to a parser is worthless if it quietly changes what
parses. The check was a **digest**: a hash of the `Debug` rendering of every
parsed `RawApp`, summed over the whole corpus.

```
raw_apps 12502, parsed 12444, no_parse 0, ambiguous 0
mixfix_digest 17919345730323113463    ← identical before and after
```

Identical before and after, with per-file digests matching in both debug and
release. That is much stronger evidence than a passing test suite, because it
covers every operator expression in 1996 real files rather than the handful
anyone would think to write a test for.

## Transferring this

The mistake is representation-level and language-agnostic. It applies to any
memoised or chart parser — Earley, CYK, packrat, a CPS parser with a table —
whenever the memo table stores *semantic values* rather than *references to
them*.

Questions worth asking of such a parser:

1. **What is the cost of delivering a memoised result?** If the stored value is
   an eagerly-built tree and delivery copies it, you have multiplied your
   delivery count by the tree size. Measure the growth curve on synthetic
   inputs of doubling size; do not reason about it.
2. **How many deliveries are there?** This is a property of the grammar, not
   the implementation. For an ambiguous operator grammar it can be quadratic
   even when everything is memoised. That is a floor, and it is fine — as long
   as each delivery is O(1).
3. **Can the semantic action be deferred?** A parser that builds its result
   eagerly is choosing, at every intermediate step, to pay for results that may
   never reach an accepting state. Deferring the action and forcing only
   complete parses is the fix, and it is exactly what a lazy host language does
   for free.
4. **How will you prove the results are unchanged?** A digest over a real
   corpus beats a test suite for this class of change.

Point 3 is the one that generalises furthest. In a formalised setting where
semantic actions are explicit — a grammar paired with an interpretation into
terms — the same separation appears as a choice about *when* the action runs.
Keeping the parse forest as a shared structure and applying the semantic action
only at the root is the same idea, stated where it can be reasoned about rather
than benchmarked.

## Provenance

`crates/agda-syntax/src/concrete/operators/{mod,parser,monad}.rs`, commit
"Make memoised mixfix values lazy shared DAG nodes". Upstream reference:
`Agda.Utils.Parser.MemoisedCPS` and `Agda.Syntax.Concrete.Operators.Parser` at
Agda 2.9.0 (`0140ddcb`).

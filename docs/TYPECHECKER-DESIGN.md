# The type checker core: architecture

Status: design, agreed. Implementation agents build from this document.
Reference: Agda 2.9.0, `~/agda/src/full/Agda/`, git `5ec4625`.

This document specifies the Rust representation of the type checker core:
`Agda.Syntax.Internal`, `Agda.TypeChecking.Monad.Base`, `Substitute`, `Reduce`,
`Conversion`, `MetaVars`, `Constraints`. It is opinionated on purpose. Where it
says "do X", do X; where you disagree, argue it in a PR against this file
rather than diverging silently, because a dozen modules are being written in
parallel against these types.

Two things drive every decision below.

1. **Peak RSS is a headline metric** (PORTING.md, "Memory is a first-class
   goal"). Agda's failure mode on hard developments is OOM, and the memory
   growth is usually why it is also slow. We rank a 2x RSS win above a 20%
   CPU win.
2. **A reader must be able to diff the two trees.** Names, module paths and
   constructor spellings mirror the Haskell. Every representation change
   carries a `# Deviation from the Haskell original` note.

---

## 0. Executive summary

| Question | Answer |
|---|---|
| `Term` representation | Arena of uniform 20-byte nodes, 4-byte `TermId` handles, `Type` inlined as an 8-byte pair, spines in a side slab. Two tiers: a hash-consed **persistent** arena and a bump-allocated **scratch** arena reset per problem. |
| `size_of::<TermId>()` | 4 (and `Option<TermId>` is 4 — niche optimisation on `NonZeroU32`). |
| Node size | 20 bytes, `#[repr(C)]`, POD. |
| Hash-consing | Yes, but **only in the persistent tier**. Reduction garbage never enters the intern table. |
| Explicit substitutions | `Substitution` stays a first-class datatype exactly as upstream, arena-allocated with flattened cons-runs. There is **no** `Term::Subst` constructor; substitution application is eager but O(1) on closed subterms thanks to a cached free-variable bound. |
| TCM | `&mut TCState` + `TCEnv` by value (cheap `Clone`) + `Result<T, TCErr>`. No monad transformers, no traits for `MonadReduce`/`MonadConversion`/`PureTCM`. |
| Backtracking | A typed **undo journal** with `Checkpoint` tokens. Not whole-state snapshots, not persistent maps. |
| Metas | Dense `Vec<MetaVariable>` indexed by `MetaId(u32)`, with journaled instantiation and journaled path compression. |
| Constraints | Arena + wake-up **index** keyed by blocker, so solving a meta is O(constraints blocked on it) instead of upstream's O(all sleeping constraints). |
| Evaluators | **One.** A CEK-style machine with an explicit control stack over compiled clause trees. No second "slow" reducer. |
| Interfaces | POD arena image, `mmap`ped, relocated per `Definition` on first demand. |

---

## 1. Term representation

### 1.1 What upstream costs

`Agda.Syntax.Internal.Term` is an ordinary boxed Haskell sum with a cons-list
spine:

```haskell
data Term = Var' {-# UNPACK #-} !Int Elims
          | Lam ArgInfo (Abs Term)
          | Lit Literal
          | Def QName Elims
          | Con ConHead ConInfo Elims
          | Pi (Dom Type) (Abs Type)
          | Sort Sort | Level Level
          | MetaV {-# UNPACK #-} !MetaId Elims
          | DontCare Term
          | Dummy DummyTermKind Elims
```

Count the heap for the single application `f x` (`Def f [Apply (Arg i x)]`) on
64-bit GHC:

| object | bytes |
|---|---|
| `Def` constructor (header + 2 fields) | 24 |
| `(:)` cons cell | 24 |
| `Apply` | 16 |
| `Arg` (header + info + payload) | 24 |
| `[]` | shared |
| **total, excluding `x` and the `QName`** | **88** |

plus, on any path that has not been forced, one 16–24 byte thunk per field.
GHC's copying collector then needs roughly 2x the live heap as headroom, so
88 bytes of live term costs ~180 bytes of RSS. This is the arithmetic behind
`agda +RTS -M6G` in every Cubical user's shell history.

Upstream is aware. `Syntax/Internal.hs` already carries two hand-rolled
mitigations:

```haskell
{-# NOINLINE varTable #-}
varTable :: AL.Array Term
varTable = unsafePerformIO $ do
  !c <- Compact.new 4096
  let !tbl = AL.fromList [Var' i [] | i <- [0..(varTableSize - 1)]]
  Compact.add c tbl
```

a 128-entry table of pre-allocated `Var i []` nodes in a *compact region* (a
GHC heap region that the GC does not traverse or copy), aliased behind a
bidirectional pattern synonym so `Var i []` transparently returns the shared
node. That is hash-consing, done by hand, for exactly one constructor, because
`Var i []` is the most-allocated term in the system. We should read that as
evidence, not as a curiosity: the maintainers measured this and it paid.

A naive Rust `Box` tree does *not* fix this. `enum Term` with a `Vec<Elim>`
spine is ~40 bytes inline; `Elim` holding an `ArgInfo` and a `Term` is ~48;
the malloc header plus size-class rounding adds 16–24 per node. `f x` lands at
~110 bytes with no sharing at all and worse locality than the Haskell, because
every `Box` is an independent allocation. **Porting the datatype shape
literally would be a regression.**

### 1.2 The representation

One arena of uniform, POD, 20-byte nodes; 4-byte handles.

```rust
#[repr(C)]
pub struct Node { tag: NodeTag, flags: u8, len: u16, a: u32, b: u32, c: u32, d: u32 }
// 1 + 1 + 2 + 4*4 = 20 bytes, align 4.
```

* `TermId`, `SortId`, `LevelId` are distinct newtypes over `NonZeroU32`
  indexing the same node array. `size_of::<Option<TermId>>() == 4`.
* `Type` is **not** a node: it is `struct Type { sort: SortId, term: TermId }`,
  8 bytes, `Copy`, stored inline wherever it appears. Upstream's `El` costs a
  constructor and two pointers.
* Elimination spines live in a side slab `elims: Vec<Elim>` (`Elim` is 16
  bytes, POD). A node stores `b = start`, `len = count`. The empty spine costs
  nothing.
* `Dom` is a 24-byte record in a side arena addressed by `DomId(u32)`: it is
  common in telescopes but rare in the reduction hot path, and keeping it out
  of the hot array keeps that array at 20 bytes.
* Everything that is "a big cold record referenced by identity" is interned
  into a side table and referenced by a 4-byte id: `ArgInfo` (a program has a
  few dozen distinct ones), `Literal`, `ConHead`, `NamedName`, `PatternInfo`,
  the `Dummy` string.

`f x` now costs: one 20-byte `Def` node + one 16-byte `Elim`, in two
contiguous arrays. **36 bytes against upstream's 88, with no per-object
allocator header, no pointer chasing, and 3 nodes per cache line.**

A worked count on a realistic term — `Pi (x : A) → B x` where `A`, `B` are
already present:

| | upstream | here |
|---|---|---|
| `Pi` | 24 | 20 |
| `Dom` (5 fields) | 48 | 24 |
| `El` (domain) | 24 | 0 (inline) |
| `Abs` | 24 | 0 (folded into the `Pi` node) |
| `El` (codomain) | 24 | 0 (inline) |
| `B x` spine | 88 | 36 |
| **total** | **232** | **80** |

2.9x, before sharing and before the GC headroom factor. With the ~2x copying-
collector headroom removed, the arena is ~5–6x cheaper in RSS terms for the
same live term graph.

### 1.3 Why 4-byte indices and not `Box` or `Rc`

* **Half the reference size.** A term that is 40% references (it is) shrinks by
  ~20% from this alone, and cache density improves by the same factor.
* **No allocator header.** `Box<T>` via the system allocator costs 8–16 bytes
  of metadata plus size-class rounding per node; a `Vec<Node>` costs zero per
  node.
* **No refcount traffic.** `Rc<Term>` adds 16 bytes of counters per node and a
  non-atomic increment/decrement on every clone. Terms are cloned constantly.
  `Arc` would additionally put a lock-prefixed instruction on the hottest path
  in the system.
* **O(1) bulk deallocation.** `Vec::truncate` reclaims a million reduction
  nodes with one store. `Box`/`Rc` drop is a recursive traversal — and a
  recursive `Drop` on a deep term is itself a stack-overflow hazard we would
  have to write a manual drop loop to avoid.
* **POD, therefore serialisable and mmap-able.** See §1.8.
* **Cheap `Copy`.** `TermId` is `Copy`; no borrow-checker friction threading
  terms through the checker. This matters more than it sounds: a `Box`-tree
  design forces either cloning or lifetime-parameterising the entire checker.

The cost is the loss of `Drop`-based reclamation for individual terms. We
manage lifetime by tier (§1.5), not per node. That is the right trade for a
system whose allocation pattern is "burst, then discard everything".

### 1.4 Hash-consing: yes, in one tier only

**Recommendation: hash-cons the persistent tier; do not hash-cons the scratch
tier.**

The case *for*:

* Structural equality becomes `id1 == id2`, one compare. Conversion checking's
  syntactic fast path currently costs a full traversal.
* It makes two *caches* possible that upstream cannot have at all (§4.6): a
  whnf memo keyed on `TermId`, and a conversion memo keyed on `(TermId,
  TermId)`. Agda has neither — the subagent survey of `Reduce.hs` is explicit:
  "no memo table keyed on `Term`, no normal-form cache, no interning of `Term`
  nodes, no structural sharing across `reduce` calls". Sharing inside one
  weak-head reduction exists (the `Fast.hs` heap) but "sharing is not
  maintained between different reductions" (2.5.4 release notes). In a Cubical
  development the *same* `isEquiv`/`transport` subterm is normalised and
  compared thousands of times. Turning those into hash lookups is the single
  biggest CPU *and* memory lever available.
* Normal forms in a large development repeat subterms enormously. Interned,
  they are one object.

The case *against*, and it is real:

* **A global intern table is a permanent leak.** Every intermediate node ever
  constructed stays live. Normalising a unary numeral or unfolding a Cubical
  `hcomp` produces millions of nodes that are garbage one microsecond later.
  A naive global hash-cons is *worse* than the copying representation. This
  objection alone kills unrestricted hash-consing.
* **Hashing on every construction.** ~10–15 ns for hash + probe + possible
  insert, against ~3 ns for a bump allocation. On the reduction path, which is
  allocation-dominated, that is a 2–4x slowdown.
* **De Bruijn indices defeat naive sharing.** The same subterm at two depths
  has different indices and will not share. Interning helps most for *closed*
  and *shallow* terms — which, fortunately, is exactly what the persistent
  tier holds (definition types, clause bodies, meta solutions).

So: split by lifetime.

### 1.5 Two tiers

```
TermId = u32.  Bit 31 selects the arena:  0 = persistent, 1 = scratch.
Bits 0..30 index it.  Index 0 of each arena is a reserved sentinel, so
every valid TermId is non-zero and Option<TermId> is 4 bytes.
```

**Persistent arena.** Hash-consed. Holds everything that outlives a single
type-checking problem: types and bodies of definitions, clause bodies,
telescopes, meta solutions, terms embedded in constraints and errors. Grows
monotonically within a module. Capacity: 2^31 nodes = 43 GB of term space,
so the index space is not a constraint.

**Scratch arena.** Bump-allocated, not interned, not free-variable-annotated
beyond what the machine needs. Holds every intermediate the evaluator and the
conversion checker produce. Reset by `truncate(mark)` at problem boundaries:
after each constraint is solved, after each clause is checked, after each
top-level conversion problem completes. **This is where 95%+ of all allocation
goes, and reclaiming it is one store.**

Promotion is explicit and is the only way to get a persistent id from a
scratch one:

```rust
fn promote(&mut self, t: TermId) -> Persistent<TermId>;   // deep copy, memoised, interning as it goes
```

`Persistent<T>` is a newtype constructible only by `promote` (and by reading
from the persistent arena). **Every `TCState` field that stores a term stores
`Persistent<TermId>`.** That makes "a scratch id escaped into long-lived
state" a type error rather than a debugging session. Debug builds additionally
stamp a generation counter on the scratch arena and validate scratch reads
against it, which catches use-after-truncate inside a single problem.

This is the concrete answer to PORTING.md rule 3 ("do not retain what you can
recompute"): the cost of retention is proportional to what you actually
retain, and it is charged at an explicit call.

Known limitation: one very large single problem (checking one enormous
definition) accumulates scratch with no reset point. Mitigation is to place
reset points inside the clause checker as well as between clauses, and to fail
against the budget (§6) rather than swap. Say so in the code where the reset
points are.

### 1.6 No explicit-substitution term constructor

**Recommendation: keep `Substitution` as a first-class datatype, exactly as
upstream, and do not add a `Term::Subst` node.**

Upstream's `Substitution'` is *not* an explicit substitution in the term
language: it is a meta-level object that `applySubst` pushes through a term
eagerly. Adding a suspended-substitution node would be the classic memory
hazard PORTING.md warns about — "an unevaluated substitution that retains an
entire context is exactly the leak that kills the Haskell implementation".
A `Subst(σ, t)` node keeps σ (which can be a `parallelS` over the whole
context) alive for as long as `t` is reachable.

Eager substitution is only affordable if the common cases are O(1). They are,
because of one addition upstream does not have:

**Every node carries a cached free-variable bound**, in a parallel array
`loose: Vec<u32>` (struct-of-arrays, so it does not pollute the node cache
line when unused):

```
loose[t] = 1 + (largest free de Bruijn index in t),  0 if t is closed,
           u32::MAX = "not computed / too large" (never wrong, only imprecise).
```

Consequences:

* `raise n t` when `loose[t] == 0` returns `t`. Closed terms are the majority
  of what gets raised (types of top-level definitions, constructor arguments,
  everything imported).
* `applySubst (Lift k ρ) t` when `loose[t] <= k` returns `t`.
* `Abs` vs `NoAbs` is decidable in O(1) when building a binder.
* The occurs check gets a free pruning rule.
* `Free.hs`'s `freeIn` for the common "is variable 0 free" question is O(1).

Cost: 4 bytes per node, +20%. It buys turning the most common substitution
operations from O(size) copies into pointer returns, which is both a CPU and
an allocation win. Take the trade.

Upstream has a weaker version of this — `FreeVariables` inside `ArgInfo` — but
it is only on `Dom`s, is computed lazily, and is not consulted by `raise` in
general. We drop it from `ArgInfo` (§1.9) precisely because the arena's copy
subsumes it.

### 1.7 Substitution representation

Substitutions are arena-allocated too, `SubstId(u32)` into a `substs` array,
with the upstream constructors and one change:

```rust
pub enum Subst {
    IdS,
    EmptyS,
    Cons { terms: TermSliceId, tail: SubstId },   // a *run* of upstream's `:#`
    Strengthen { n: u32, tail: SubstId },
    Wk { n: u32, tail: SubstId },
    Lift { n: u32, tail: SubstId },
}
```

**Deviation: `Cons` carries a slice, not a single term.** Upstream's `:#` is a
cons cell, so `parallelS [t1..tn]` for a 100-argument telescope is 100 heap
cells and `lookupS ρ i` walks `i` of them. Here it is one node plus 400 bytes
of contiguous `TermId`, and `lookupS` inside a run is index arithmetic.
Cubical and the categorical libraries routinely have 20–40 argument
telescopes; this is not hypothetical.

`IdS` is `SubstId(0)`, so "no substitution" is free and the `applySubst IdS t
= t` short-circuit is a single compare.

**Deviation: the `Impossible` witnesses in `EmptyS` and `Strengthen` are
dropped.** They exist to give `__IMPOSSIBLE__` a call site for error
reporting; we get the same from `#[track_caller]` on the constructors.

**Deviation: `PatternSubstitution` (`Substitution' DeBruijnPattern`) is a
separate plain enum with `Box` tails, not arena-allocated.** It is used only
by the LHS unifier and the with-abstraction machinery; it is cold, it is not
`Term`-shaped, and giving it its own arena would be machinery for nothing.

### 1.8 What retains memory upstream, and what we do instead

This is the list to check the design against. Each item is a real retention
path in the Haskell.

1. **`Closure a` captures the whole `Signature`.**
   ```haskell
   data Closure a = Closure { clSignature :: Signature, clEnv :: TCEnv
                            , clScope :: ScopeInfo, clModuleCheckpoints :: ModuleCheckpoints
                            , clValue :: a }
   ```
   Every `MetaVariable` holds one (`miClosRange :: Closure Range`), and every
   `ProblemConstraint` holds one (`theConstraint :: Closure Constraint`). With
   10^5 live metas that is 10^5 pinned signature *versions*: structurally
   shared, but every superseded delta is retained and unreclaimable.
   **Here:** `Closure` stores `(ContextId, CheckpointId, ScopeId, value)` —
   four 4-byte handles into shared, append-only tables. It pins nothing. This
   is the single most important item on this list.

2. **`TCEnv.envContext :: Context` is a cons list of `Dom (Name, Type)`,
   captured by every closure.**
   **Here:** the context is an `Rc`-linked persistent stack (O(1) push, O(1)
   clone) *and* it is interned to a `ContextId` when it is stored anywhere
   long-lived.

3. **Unforced `applySubst σ t` thunks retain both σ and t.** σ is often the
   whole-context `parallelS`.
   **Here:** no thunks. Substitution is eager and O(1) on closed terms.

4. **Instantiated metas are never removed and retain their solutions**
   (upstream moves them from `stPostOpenMetaStore` to
   `stPostSolvedMetaStore`, but never drops them: the solution is needed for
   `instantiateFull` before serialisation).
   **Here:** same semantics, but the solution is a 4-byte id into the
   persistent arena, and the arena shares it with every other occurrence.

5. **`TCErr::TypeError` and `IOException` each carry a whole `TCState`
   snapshot** (`tcErrState :: TCState`). Any caught-and-discarded error pins
   a version of the entire state.
   **Here:** errors carry ids. See §2.5.

6. **The interface of every transitively imported module is deserialised and
   forced into the heap** (`stPreImports :: Signature`, `stDecodedModules`).
   For a module importing Cubical, this dominates RSS before a single
   definition of the user's own is checked.
   **Here:** §1.10.

7. **Monotone growth:** `stPostStatistics`, `stAccumStatistics`,
   `stPostTCWarnings`, `stPostConcreteNames`, `stPostUsedNames`,
   `stPostShadowingNames`, the benchmark map.
   **Here:** statistics and benchmarking behind a compile-time feature *and* a
   runtime flag, default off. Name-printing tables cleared per top-level
   declaration.

8. **`MetaVariable.mvListeners :: Set Listener`** where
   `CheckConstraint Nat ProblemConstraint` embeds a whole constraint (whose
   `Eq`/`Ord` ignore it, so duplicates accumulate silently).
   **Here:** listeners are `ConstraintId`s in the wake-up index (§3.3); the
   separate listener set disappears.

### 1.9 `ArgInfo` and `QName`: interning, not packing

`ArgInfo` is 5 fields (hiding, modality, origin, free-variables, annotation)
and its `Quantity`/`Cohesion` sub-fields carry provenance `Range`s. Packing it
into a `u32` would be lossy. Instead **intern it**: a whole development
contains a few dozen distinct `ArgInfo` values, so `ArgInfoId(u32)` into a
`Vec<ArgInfo>` is 4 bytes with full fidelity and near-perfect dedup.

The `FreeVariables` field is dropped from what we store, because the arena's
`loose` array subsumes it. Note that in a doc comment where `ArgInfo` is
interned.

**`QName` must be a 4-byte `Copy` handle.** It appears in every `Def`, `Con`
and `Proj`; nothing else in the design is allowed to make it bigger. The
internal syntax needs `QName` for identity and for printing, both of which a
handle into a global name table serves. `syntax_internal.rs` carries

```rust
const _: () = assert!(core::mem::size_of::<QName>() == 4);
```

so that a violation is a loud build failure at reconciliation time rather than
a silent 40% growth of the node array. If `abstract_syntax::name` cannot meet
this, the fallback is a `QNameId(u32)` interned in the arena and a `qname()`
accessor — but ask for the handle first.

### 1.10 Interface files

Upstream inflates the whole `Interface` onto the heap on import. Because our
arena is a flat array of POD 20-byte records, we can do better:

* **Serialise the arena, not a tree.** A module's interface image is
  `[header][nodes][elims][doms][substs][name tables][definition index]`, all
  POD.
* **`mmap` it and read through `bytemuck::cast_slice`** — a safe API over a
  `&[u8]`, so `#![forbid(unsafe_code)]` holds in our crates (the `unsafe` is
  in `memmap2`/`bytemuck`, which is where it belongs).
* **Relocate per `Definition`, on first demand.** Ids in an image are
  module-local; a `Definition` occupies a contiguous node range (the
  serialiser lays them out that way), so touching a definition relocates just
  that range into the live arena and caches the result in
  `Vec<Option<Definition>>`. A module that imports Cubical and uses forty
  definitions from it pays for forty definitions, not for Cubical.

Phase 1 may relocate the whole image on load — simple, correct, still no
per-object allocation and no GC. Phase 2 is the per-definition version; do not
design the serialiser in a way that forecloses it.

For `Signature`, this means: `Definitions` is not a `HashMap<QName,
Definition>` of owned records. It is

```rust
struct Signature {
    defs: Vec<DefSlot>,                 // dense, indexed by a DefId
    by_name: FxHashMap<QName, DefId>,
    ...
}
enum DefSlot { Undecoded { module: ModuleId, range: NodeRange }, Decoded(Box<Definition>) }
```

### 1.11 Cross-checking against Mikan

Mikan is the fork that already takes the memory-first stance. Its
representation divergences are folded in where they exist; see §7.

---
### 1.12 Prior art we are copying, and the one we are extending

Upstream already builds, on the *serialisation* side, almost exactly the
representation this document proposes for memory. `Agda/TypeChecking/Serialise.hs`:

```haskell
type Encoded =
  ( Word32, AL.Array Node, AL.Array String, AL.Array TL.Text
  , AL.Array T.Text, AL.Array Integer, AL.Array VarSet, AL.Array Double )
```

and `Agda/TypeChecking/Serialise/Node.hs`, compiled `{-# LANGUAGE Strict #-}`:

```haskell
data Node = N0 | N1# !Word32 | N2# !Word64 | N3# !Word64 !Word32
          | N4# !Word64 !Word64 | N5# !Word64 !Word64 !Word32
          | N6# !Word64 !Word64 !Word64 !Node
```

That is: a flat array of fixed-size records, each holding up to five `Word32`
*indices* into the same array, hash-consed on write, with a reserved index
range at the top of `Word32` meaning "`Var i []`". `Serialise/Base.hs`
documents the scheme explicitly:

> The unit of hash-consing is generally `Word32` [...] For most types, the
> `Word32` is an index into the corresponding hashtable. For
> `Syntax.Internal.Term`, the range `[(maxBound - varTableSize) .. (maxBound -
> 1)]` is used to represent terms of the form `Var i []`.

and `encodeFile` throws away the in-memory interface after writing and replaces
it with the decoded one, because the decoded one is smaller:

> A hash-consed and compacted interface is returned.

**The Agda maintainers already concluded that a hash-consed `Word32`-indexed
node array is the right representation for a term graph. They just cannot use
it as the *runtime* representation, because Haskell's `Term` is a boxed sum
and the decoder has to inflate it back into one.** In Rust we do not have to.
The proposal in §1.2 is upstream's own interface format, promoted to be the
only format. That also means §1.10 is nearly free: the on-disk form and the
in-memory form become the same bytes.

Two more upstream facts worth internalising:

* `Agda/Utils/VarSet.hs` carries an instrumented measurement of free-variable
  set sizes across three libraries:

  | library | var-sets allocated | sets too big for one word |
  |---|---|---|
  | 1lab | 118,198,551 | 0 |
  | agda-stdlib | 38,960,049 | 2,178 |
  | cubical | 82,751,805 | 0 |

  A free-variable set fits in a single machine word more than 99.9999% of the
  time. So: `FreeVars` is a `u64` bitmask for indices 0..62 plus an overflow
  bit, with a `Box<[u64]>` fallback behind a rarely-taken branch. Do not
  reach for a `HashSet<u32>`.
* Mikan's `perf: fuse weakenings in lookupS` (`71d306c075`) replaces
  ```haskell
  Wk n rho -> applySubst (raiseS n) (lookupS rho i)
  ```
  with a shift accumulator:
  ```haskell
  weakenLookupS !wk rho i = case rho of
    IdS      -> deBruijnVar (wk + i)
    Wk n rho -> weakenLookupS (wk + n) rho i
    u :# rho | i == 0 -> raise wk u
    Lift n rho | i < n -> deBruijnVar (wk + i)
               | otherwise -> weakenLookupS (wk + n) rho (i - n)
  ```
  **Adopt this.** `lookup_subst` carries a `shift: u32` accumulator and never
  materialises an intermediate raised term. With the flattened `Cons` runs of
  §1.7 the whole function is a loop over at most a handful of nodes.

---

## 2. The TCM monad

### 2.1 What upstream actually is

Despite the folklore, `TCM` is not `ReaderT TCEnv (StateT TCState (ExceptT
TCErr IO))`. It is:

```haskell
newtype TCMT m a = TCM# { unTCM :: Strict.IORef TCState -> TCEnv -> m a }
type TCM = TCMT IO
```

— a reader over `(IORef TCState, TCEnv)`, with errors as GHC exceptions
(`throwError = liftIO . E.throwIO`). This matters, because it means the
*direct* Rust translation is already the obvious one:

```rust
fn f(st: &mut TCState, env: &TCEnv, args...) -> Result<T, TCErr>
```

`getTC`/`putTC` become field access. `localTC f m` becomes "build a modified
env, call with `&env2`". The ~40 mtl-style classes (`MonadTCState`,
`ReadTCState`, `MonadReduce`, `MonadConversion`, `MonadMetaSolver`,
`MonadConstraint`, `PureTCM`, `HasConstInfo`, `MonadBlock`, …) exist to make
one implementation usable at several monads. **In Rust they all become plain
functions. Do not port them as traits.** Rust modules may be mutually
recursive within a crate, so upstream's `.hs-boot` files and class-based
indirection between `Reduce`, `Conversion`, `MetaVars` and `Constraints`
simply disappear.

There are two exceptions worth keeping as traits, and only two:
`Subst`-style generic traversal (`applySubst` over `Term`/`Type`/`Sort`/
`Clause`/`Telescope`/…) and `Instantiate`/`Normalise`/`InstantiateFull`, where
upstream's `default ... = traverse` idiom is genuinely load-bearing. Model
them as one trait with the container instances written out.

### 2.2 The signature convention

```rust
pub struct Tc<'a> {
    pub st:  &'a mut TCState,
    pub env: TCEnv,          // by value: Clone is a ~96-byte memcpy
}
```

`TCEnv` has 53 fields upstream, of which roughly 20 are `Bool`. Upstream
(#8473) and Mikan both pack those into a `Flags64`:

```haskell
newtype Flags64 = Flags64 Word64
mkFlag :: Int -> Lens' Flags64 Bool
```

**Do the same**: one `bitflags!`-style `EnvFlags(u64)`. With that, plus a hot/
cold split (Mikan's `TCEnv` is `{ context, active_problems, let_bindings,
allowed_reductions, flags, cold: Rc<ColdEnv> }`), `TCEnv` lands at ~96 bytes
and is `Clone`-by-memcpy. Then:

```rust
impl Tc<'_> {
    pub fn scoped<R>(&mut self, f: impl FnOnce(&mut TCEnv),
                     k: impl FnOnce(&mut Self) -> R) -> R {
        let saved = self.env.clone();
        let r = k_with(f, self);       // env restored on both Ok and Err
        self.env = saved;
        r
    }
}
```

Environment restoration is unwind-unsafe by construction, which is fine: the
release profile is `panic = "abort"`. Say so where it matters.

The context (`envContext`) is the one field that must not be memcpy'd: it is a
stack that grows under every binder. Represent it as a persistent cons stack
(`Rc`-linked), so `add_context` is O(1) and `clone` is a refcount bump.

### 2.3 Backtracking: an undo journal

This is the load-bearing decision of §2. Get it wrong and everything else is
academic.

**What upstream does.** All of it, everywhere, is "snapshot the whole
`TCState` record and restore it":

```haskell
catchError m h = TCM $ \ r e -> do
    oldState <- liftIO $ Strict.readIORef r
    unTCM m r e `catchIO` \err -> do
      case err of
        PatternErr{} -> return ()          -- NOTE: no rollback for PatternErr
        _            -> liftIO $ do
            newState <- Strict.readIORef r
            Strict.writeIORef r oldState { stPersistentState = stPersistentState newState }
      unTCM (h err) r e

localTCState = bracket_ getTC putTCPreservingStats

speculateMetas fallback m = do             -- MetaVars.hs, TCM instance
  (a, s) <- localTCStateSaving m           -- "Right now we roll back the full state
  case a of                                --  when aborting. TODO: only roll back
    KeepMetas     -> putTC s               --  the metavariables."
    RollBackMetas -> fallback
```

`tryConversion' m = tryMaybe $ noConstraints m` gets its rollback purely from
`catchError`. This is only affordable because `TCState` is a record of
persistent (immutable, structurally-shared) Haskell maps, so `readIORef` +
`writeIORef` is two pointer copies. **In Rust, with `HashMap` and `Vec`
fields, that translation is catastrophic**: cloning a meta store of 10^5
entries per `tryConversion` attempt, and `tryConversion` is called from
`coerceSize` and `leqConj` in the inner loop of conversion checking.

The three candidate replacements:

| | snapshot-and-restore | persistent maps (`im`/`rpds`) | **undo journal** |
|---|---|---|---|
| read | O(1) | O(log n), pointer-chasing | **O(1), flat `Vec`** |
| write | O(1) | O(log n) + allocation | **O(1) + one journal push** |
| checkpoint | O(state size) | O(1) | **O(1)** |
| rollback | O(state size) | O(1) | **O(changes since checkpoint)** |
| memory | 1 copy per live checkpoint | 8-byte pointers + tree nodes everywhere | **one `Vec<Undo>`** |

**Recommendation: the undo journal.** It is what SMT solvers, backtrackable
union-find and Coq's trail all use, for the same reason.

```rust
pub struct Checkpoint { journal: u32, persistent_nodes: u32, scratch_nodes: u32,
                        metas: u32, constraints: u32 }

enum Undo {
    MetaCreated,                                 // pop the meta
    MetaInstantiation(MetaId, MetaInstantiation),// restore the old one
    MetaFrozen(MetaId, Frozen),
    MetaInfoModality(MetaId, Modality),          // Occurs.hs promotes this
    ConstraintAdded(ConstraintId),
    ConstraintBlocker(ConstraintId, Blocker),
    ConstraintMoved { c: ConstraintId, from: Queue, to: Queue },
    DefAdded(DefId),
    DefField(DefId, Box<DefnPatch>),             // funCompiled, funTerminates, ...
    InstanceAdded(QName, DefId),
    InteractionPoint(InteractionId, InteractionPointPatch),
    Flag(StateFlag, bool),
    Fresh(Counter, u32),
    ...
}

impl TCState {
    pub fn checkpoint(&self) -> Checkpoint;
    pub fn rollback(&mut self, cp: Checkpoint);
    pub fn commit(&mut self, cp: Checkpoint);    // discard the undo records
}
```

Every mutation of a backtrackable field goes through an accessor that pushes
an `Undo`. **The fields of `TCState` are private; the accessors are the API.**
That is how you stop an implementation agent from silently bypassing the
journal in month three.

Journaling can be skipped entirely when no checkpoint is live
(`journal_depth == 0`), which is the common case at the top level; that turns
the cost into one predictable branch.

**What must be journaled.** Concretely, from the survey of the three files:

*Backtrackable (journal these):*
`stPostOpenMetaStore` / `stPostSolvedMetaStore` (creation, instantiation,
`mvFrozen`, `mvInfo` modality promotion in `Occurs.metaCheck`, `mvTwin`,
listeners), `stPostAwakeConstraints` / `stPostSleepingConstraints` (add, move
between queues, `constraintUnblocker` refinement by `wakeConstraints`),
`stPostSignature` (definitions added while checking a mutual block, and every
later-filled `Defn` field: `funCompiled`, `funTerminates`, `funMutual`,
`funInv`, `dataCons`, `recComp`, …), `stPostInteractionPoints`,
`stPostPendingInstances` / `stPostTemporaryInstances`,
`stPostMutualBlocks`, `stPostModuleCheckpoints`,
`stPostLocalPartialDefs`, `stPostOccursCheckDefs`, all seven `stPostFresh*`
counters, and the post-scope boolean flags.

*Monotone (do NOT journal; reclaim by watermark or not at all):*
the persistent term arena (rolling back a checkpoint leaves dead nodes; that
is fine and is *required*, see §2.5), the scratch arena (watermark),
`stAccumStatistics`, `stPostStatistics`, benchmark counters, the intern
tables, `stPersistentState` in its entirety (upstream explicitly preserves it
across `catchError`), `SessionState`.

*Restored-then-reapplied:* `stPostTCWarnings`. Upstream has an explicit
`localTCStateSavingWarnings` for this; port it as `rollback_keeping_warnings`.

**The `PatternErr` asymmetry must be preserved.** Upstream's `catchError` does
*not* roll back on `PatternErr`, and `catchPatternErr` uses `catchError_`,
which never rolls back at all. This is deliberate and load-bearing:
`attemptPruning` commits pruning side effects and *then* throws
`PatternErr`; `compareMetas` relies on the first assignment attempt's pruning
surviving into the second, which is why it re-checks `isInstantiatedMeta`
(issue #2978). There is even a comment in `Base.hs` recording that restoring
state on pattern violations cost +20% on the standard library.

So the Rust API has two distinct combinators and they are not
interchangeable:

```rust
fn try_speculative<T>(tc: &mut Tc, f: impl FnOnce(&mut Tc) -> Result<T, TCErr>) -> Option<T>;
//   checkpoint; on Err(TypeError) rollback; on Err(PatternErr) *keep* state and return None.
fn catch_pattern_err<T>(tc: &mut Tc, f: ..., h: impl FnOnce(&mut Tc, Blocker) -> Result<T,TCErr>) -> Result<T,TCErr>;
//   no checkpoint at all.
```

Write that asymmetry into the doc comments with the issue numbers, or someone
will "fix" it.

### 2.4 What laziness was doing, and what replaces it

The survey of `Monad/Base.hs` is unambiguous: in this codebase laziness is
mostly an accident that the maintainers keep fighting (bang patterns, `useR`'s
forcing to fix space leak #1829, strict lenses, `modifyTC'`, Mikan deleting
the lazy setters entirely). There is no knot-tying and no `fix` anywhere in
`Base.hs`. Four places where it is doing real work, and their replacements:

1. **`Maybe`-as-"not yet computed" in `Defn`.** `funCompiled :: Maybe
   CompiledClauses`, `funMutual :: Maybe [QName]`, `funTerminates :: Maybe
   Bool`, `dataMutual`, `clauseUnreachable :: Maybe Bool`. This is *staged
   filling-in*, not laziness — later passes write these. Port as `Option<T>`
   with the same semantics, and journal the write (§2.3). Where the value is
   computed on demand rather than by a pass, use an explicit memo function on
   `&mut TCState`, not a `OnceCell` (the computation needs the state).
2. **`ReduceM` as a pure reader over an immutable `TCState` snapshot.**
   ```haskell
   newtype ReduceM a = ReduceM { unReduceM :: ReduceEnv -> a }
   data ReduceEnv = ReduceEnv { redEnv :: TCEnv, redSt :: TCState, ... }
   ```
   This exists because reduction must not mutate state, and Haskell's cheapest
   way to say that is "hand it an immutable copy". In Rust the type system says
   it: reduction takes `&TCState`. The whole `ReduceM`/`MonadReduce`/`PureTCM`
   layer collapses into a borrow. Note the knock-on: `MonadAddContext ReduceM`
   fakes fresh names by bumping the counter *in the local snapshot only*
   (`withFreshR`); in Rust, hand the reducer a small pre-allocated name supply
   or a `&mut` fresh counter, whichever the call site can offer.
3. **`pseq`-controlled evaluation order around `unsafePerformIO` debug output**
   (`apReduce`, `thenReduce`, `beforeReduce`, and the `E.evaluate` in
   `runReduceM`, all with long comments about issue #5379). Vanishes entirely:
   debug output is an eager side effect on `&mut TCState`.
4. **Lazily-built error messages.** Upstream constructs `TypeError` values
   holding whole terms and a whole `TCState`, and usually never prints them.
   See §2.5.

Also worth noting as a *non*-issue: upstream's `Definition` is 18 fields with
17 of them lazy; that is not knot-tying, it is just Haskell's default. Make
them all strict.

### 2.5 Errors

```rust
pub enum TCErr {
    TypeError(Box<TypeErrorData>),   // 8 bytes
    ParserError(Box<ParseError>),
    GenericException(Box<str>),
    IOException(Box<IoErrData>),
    PatternErr(Blocker),             // 24 bytes, no allocation
}
```

`size_of::<TCErr>()` must stay at 32 bytes so that `Result<(), TCErr>` is 32
and `Result<TermId, TCErr>` is 32. Assert it in a test. `PatternErr` is thrown
and caught in the innermost loop of conversion checking; it must not allocate.

`TypeError` has ~290 constructors upstream. Box the payload; the enum itself
should be one pointer.

**Deviation: errors do not carry a `TCState`.** Upstream's `tcErrState ::
TCState` exists so the error can be pretty-printed later against the state
that produced it. Two rules replace it:

* **The term arena is never rolled back.** A checkpoint rollback restores the
  *meta store and signature*, but leaves arena nodes in place (they become
  garbage, reclaimed at the next scratch reset or not at all in the persistent
  tier). So term ids inside an error stay readable.
* **Fatal errors are formatted at the catch that will report them, before the
  rollback.** `try_speculative` never formats (it discards). The top-level
  declaration handler formats first, then rolls back. This gives upstream's
  observable behaviour with the cost paid only on the reporting path.

---

## 3. Metavariables and constraints

### 3.1 The meta store

Upstream keeps three maps: `stPostOpenMetaStore` and `stPostSolvedMetaStore`
(both `Map MetaId MetaVariable`) plus `stPreImportedMetaStore` (`HashMap
MetaId RemoteMetaVariable`), and `updateMetaVarTCM` *moves* a meta between the
first two when its `isOpenMeta` status changes.

`MetaId`s are allocated from a dense counter. So:

```rust
pub struct MetaStore {
    local:  Vec<MetaVariable>,                 // indexed by MetaId within this module
    remote: FxHashMap<MetaId, RemoteMetaVariable>,
    open:   BitSet,                            // replaces the two-map split
}
```

A dense `Vec` beats upstream's balanced `Map` on every axis: O(1) instead of
O(log n) lookup, no tree nodes, no hashing, and rollback of "meta created" is
`truncate`. The open/solved *partition* upstream maintains by moving records
between maps is a bitset here; the queries it serves (`isOpenMeta`, iterating
unsolved metas for the "unsolved metavariables" report) are a bit test and a
bitset scan.

Keep `MetaVariable` small. Upstream's is 8 fields, but `mvPermutation` and
`mvListeners` are absent or empty on the overwhelming majority, and
`mvInfo.miClosRange` is the `Closure` disaster of §1.8.

```rust
pub struct MetaVariable {          // target: <= 48 bytes
    pub info: MetaInfo,            // { ctx: ContextId, cp: CheckpointId, range: Range-id, ... }
    pub judgement: Judgement,      // { cmp: Comparison, ty: Type }  -- 12 bytes
    pub instantiation: MetaInstantiation,
    pub priority: i16,
    pub frozen: Frozen,
    pub kind: MetaKind,
    pub twin: Option<MetaId>,
    pub aux: MetaAuxId,            // 0 = none: permutation + name suggestion, side table
}

pub enum MetaInstantiation {
    OpenMeta(MetaKind),
    InstV(InstantiationId),        // { tel: Box<[Arg<Symbol>]>, body: Persistent<TermId> }
    BlockedConst(Persistent<TermId>),
    PostponedTypeCheckingProblem(ProblemClosureId),
}
```

`mvListeners` disappears into the constraint wake-up index (§3.3); upstream's
`Listener` is `EtaExpand MetaId | CheckConstraint Nat ProblemConstraint`, and
both are expressible as index entries.

### 3.2 Instantiation, chains, and path compression

Upstream's `instantiate'` follows `InstV` links transitively by recursion and
**does not compress**: the store is never rewritten to shortcut a chain, and
there is no union-find. Chains do occur (pruning solves `?0 := ?1 args`, and
`compareMetas` solves one meta with another).

Note the shape of the solution — it is *not* a closed lambda:

```haskell
data Instantiation = Instantiation { instTel :: [Arg String], instBody :: Term }
```

and `instantiate'` handles both under- and over-application:

```haskell
    cont i = instantiate' inst where
      (es1, es2) = splitAt (length (instTel i)) es
      vs1 = reverse $ map unArg $ fromMaybe __IMPOSSIBLE__ $ allApplyElims es1
      rho = vs1 ++# wkS (length vs1) idS
      inst = applySubst rho (foldr mkLam (instBody i) $ drop (length es1) (instTel i)) `applyE` es2
```

Port that exactly; it is subtle and there is a `-- specification:` comment
giving the equation it must satisfy. Write that equation as a test.

**Recommendation: add path compression, and journal it.** When
`instantiate` walks `?a -> ?b -> u`, rewrite `?a`'s instantiation to point at
the composed result. This is semantically neutral *except* under rollback: if
`?b`'s solution is undone, a compressed `?a` would be wrongly solved.
Therefore push a `MetaInstantiation` undo record for the compression too.
Compression is cheap, the undo record is cheap, and the alternative (only
compress at `journal_depth == 0`) is a footgun.

### 3.3 The constraint queue and the wake-up index

Upstream:

```haskell
type Constraints = [ProblemConstraint]         -- a plain list
data ProblemConstraint = PConstr
  { constraintProblems  :: Set ProblemId
  , constraintUnblocker :: Blocker
  , theConstraint       :: Closure Constraint }

wakeConstraintsTCM wake = do
  c <- useR stSleepingConstraints
  let (wakeup, sleepin) = partitionEithers $ map checkWakeUp c    -- scans ALL of them
  modifySleepingConstraints $ const sleepin
  modifyAwakeConstraints (++ wakeup)
```

and `assignTermTCM'` calls `wakeupConstraints x` on **every meta assignment**.
That is O(#sleeping constraints) per solved meta — quadratic in the number of
metas in a hard elaboration problem, and it shows up in profiles.

**Recommendation: index the sleeping queue by blocker.**

```rust
pub struct Constraints {
    arena:    Vec<ProblemConstraint>,           // ConstraintId(u32)
    awake:    VecDeque<ConstraintId>,
    sleeping: BitSet,                           // membership, for the rare full scan
    by_meta:    Vec<SmallVec<[ConstraintId; 2]>>,   // indexed by MetaId
    by_problem: FxHashMap<ProblemId, SmallVec<[ConstraintId; 2]>>,
    by_def:     FxHashMap<QName, SmallVec<[ConstraintId; 2]>>,
}
```

A constraint is registered under every meta in `allBlockingMetas(blocker)`,
every problem in `allBlockingProblems`, every name in `allBlockingDefs`.
Solving meta `x` visits `by_meta[x]` only. For each, recompute the residual
blocker with `unblock_meta(x, b)` (which is upstream's `unblockMeta`:
substitute `alwaysUnblock` for `x`, then renormalise); if it collapses to
`alwaysUnblock`, move to `awake`; otherwise store the *simplified* blocker —
upstream already does this (`DontWakeUp (Just u')`) and it is what keeps
`UnblockOnAll` sets shrinking. Reindex only if the meta set changed.

This subsumes `mvListeners` entirely: `EtaExpand m` becomes an index entry,
`CheckConstraint` becomes an ordinary constraint blocked on the meta.

Preserve upstream's precondition that a blocker must be `updateBlocker`ed
before `addConstraint` (`addConstraintTCM` asserts `__IMPOSSIBLE__` if any
blocking meta is already instantiated) — as a `debug_assert!`.

### 3.4 `Blocker`

```rust
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Blocker {
    UnblockOnAll(BlockerSet),
    UnblockOnAny(BlockerSet),
    UnblockOnMeta(MetaId),
    UnblockOnProblem(ProblemId),
    UnblockOnDef(QName),
}
pub struct BlockerSet(Arc<[Blocker]>);   // sorted, deduplicated: a `Set Blocker`
```

24 bytes, and the overwhelmingly common `UnblockOnMeta` uses 8 of them with no
allocation. `Arc` rather than `Box` because the same blocker is attached to a
`Blocked`, a `PatternErr` and a `ProblemConstraint` simultaneously.

**The smart constructors are semantically load-bearing and must be ported
exactly**, including the asymmetry:

```haskell
unblockOnAll us = case allViewS us of      -- flatten nested UnblockOnAll, collapse singleton
    us | [u] <- Set.toList us -> u
    us                        -> UnblockOnAll us
unblockOnAny us = case anyViewS us of      -- flatten, collapse singleton,
    us | [u] <- Set.toList us        -> u  -- AND absorb alwaysUnblock
    us | Set.member alwaysUnblock us -> alwaysUnblock
       | otherwise                   -> UnblockOnAny us
```

`alwaysUnblock = UnblockOnAll {}` and `neverUnblock = UnblockOnAny {}`. Note
`unblockOnAll` does *not* absorb `neverUnblock`. Every `b == alwaysUnblock`
test in the codebase depends on this normalisation being exact; make
`Blocker::all`/`Blocker::any` the only constructors and test the normal form.

### 3.5 Pattern unification

Port `assign` step for step; it is the most delicate function in the system.
The spine-legality classification (`inverseSubst'` / `isVarOrIrrelevant`) is:

| argument shape | outcome |
|---|---|
| `Var i []` | invertible: record `i := t` |
| `Var i es`, all `es` projections | `ProjVar` — try eta-expanding the projected variable |
| fully applied eta-record `Con c ci es` | recurse, mapping field `f` to `t .f` |
| irrelevant argument, not an irrefutable pattern | dropped from the substitution |
| `Var{}` applied to non-projections | `NeutralArg` — cannot invert, but pruning is sound |
| `Def primINeg [Var i []]` | invertible (definitional involution) |
| `Def{}`, `Pi{}`, `Sort{}`, `Level{}` | `NeutralArg` |
| `Lam`, `Lit`, `MetaV`, non-eta `Con` | `CantInvert` — matchable, nothing is sound |

and the non-pattern case is **never** guessed: it always throws
`PatternErr` with a blocker, and the enclosing `catchConstraint` in
`compareAtom`/`compareTerm'` re-adds the `ValueCmp`/`ElimCmp` constraint.
There is a large commented-out block in `assign` (labelled "attempt #4159")
explaining why `assign` must *not* install its own `catchConstraint`; port the
comment.

Two Rust-specific wins in the occurs check (`MetaVars/Occurs.hs`):

* **Visited set.** The occurs check re-traverses shared subterms; with arena
  ids it can carry an `FxHashSet<TermId>` (or a generation-stamped
  `Vec<u32>`) of nodes already cleared at the current `FlexRig`/`Modality`.
  Upstream cannot, because it has no term identity.
* **`loose` pruning.** A subterm whose free-variable bound is below the
  binder depth cannot mention the offending variables at all; skip it.

Keep the two-pass structure (`NoUnfold`, then retry with `YesUnfold` on
`PatternErr`) and the fact that `occursCheck` *returns a rewritten term*
(irrelevant subterms dropped, metas pruned) rather than a boolean.

`prune`/`killArgs`/`performKill`: note that pruning is implemented by solving
the old meta with a *fresh smaller one* (`assignTerm m tel (MetaV m' vars)`),
so it interacts with §3.2's chains. And note that `attemptPruning` commits its
mutation and then throws — see the `PatternErr` asymmetry in §2.3.

### 3.6 Postponed type-checking problems

`TypeCheckingProblem` carries **Haskell continuations**:

```haskell
| CheckArgs Comparison ExpandHidden A.Expr [NamedArg A.Expr] Type Type
            (ArgsCheckState CheckedTarget -> TCM Term)
```

This is the single hardest thing in the port. `Box<dyn FnOnce(&mut Tc, _) ->
Result<Term, TCErr>>` works but is a retention hazard (the closure captures
whatever it captures, invisibly) and cannot be serialised.

**Recommendation: defunctionalise.** There are six `TypeCheckingProblem`
constructors and `checkTypeCheckingProblem` dispatches on them by name:

```haskell
checkTypeCheckingProblem = \case
  CheckExpr cmp e t                -> checkExpr' cmp e t
  CheckArgs cmp eh hd args t0 t1 k -> checkArguments cmp eh hd args t0 t1 k
  CheckProjAppToKnownPrincipalArg ... -> ...
  CheckLambda cmp args body target -> checkPostponedLambda cmp args body target
  DoQuoteTerm cmp et t             -> doQuoteTerm cmp et t
  DisambiguateConstructor bcd k    -> disambiguateConstructor' bcd k
```

Only two of the six carry a continuation, and in both cases the continuation
comes from a small, enumerable set of call sites. Make the continuation an
explicit `enum ArgsContinuation { ... }` with the captured data as fields.
Then the whole `TypeCheckingProblem` is plain data, is storable in the arena,
is `Debug`-printable, and does not pin the heap. Budget a day for this and do
it early — retrofitting it later means touching every application-checking
call site.

---
## 4. Reduction

### 4.1 One evaluator, not two

Upstream has two: `Reduce.hs` (the reference semantics, in `ReduceM`) and
`Reduce/Fast.hs` (a 1477-line call-by-need abstract machine over compacted
case trees, entered only at `Def`/`Con`/instantiated-`MetaV` heads, and only
when `--fast-reduce` is on).

**Recommendation: build exactly one evaluator, an explicit-stack abstract
machine, from day one.** The reasons, in order of weight:

1. **Two evaluators means two copies of the same thirty reduction rules**, and
   in Agda they have measurably drifted. The reduction-permission gate is
   implemented twice (`unfoldDefinitionStep` vs `compactDef`) and the copies
   disagree: the slow path uses the *reducing* `isPropM`, the fast path uses
   the *syntactic* `isProp (getSort (defType def))`, with the comment
   `-- WARNING: don't use isPropM here because it relies on reduction, which
   causes an infinite loop.` Case-tree matching is implemented twice (`match'`
   vs `runAM'`'s `Match`/`CaseK`). Incomplete-match reporting is implemented
   twice. `--no-fast-reduce` exists as an escape hatch *for when they
   disagree* (see `test/Succeed/Issue4909.agda`, from release note "#4909:
   Rewrite rule not accepted with `--no-fast-reduce`"), and three internal
   errors specific to the machine appear in the release notes (#3012, #3407,
   #3805). There is **no differential test and no property test comparing the
   two**. For a from-scratch port written by several agents in parallel, this
   is exactly the liability not to inherit.
2. **The reason for the split does not exist in Rust.** `ReduceM` is a pure
   reader over an immutable state snapshot; it cannot update thunks, so
   `Fast.hs` had to build its own `ST`-based heap. We have `&mut` on an arena
   everywhere.
3. **An explicit control stack is required anyway.** PORTING.md forbids
   unbounded recursion on user-controlled depth, and §6 requires that deep
   terms produce an error rather than a stack overflow. A recursive reducer
   cannot give that; a machine with a `Vec<Frame>` can, with one `if
   stack.len() > limit` check.
4. `simplify'` needs a `Simplification` flag that upstream's fast machine
   cannot produce, so upstream is stuck running the slow reducer for goal
   display. One machine that threads the flag serves both.

The `Reduce`/`Simplify`/`Normalise`/`InstantiateFull` *interfaces* stay: they
become modes over the same machine, not separate implementations.

| upstream | here |
|---|---|
| `instantiate' :: t -> ReduceM t` | `instantiate(&TCState, t) -> t` — follow meta links only, no reduction |
| `reduce' / reduceB'` | `whnf(&mut Tc, TermId, AllowedReductions) -> Blocked<TermId>` |
| `simplify'` | same machine with `Simplification` threading and unfoldings undone when `NoSimplification` |
| `normalise'` | `whnf` + normalise arguments, driven by a `NormaliseK` frame |
| `instantiateFull'` | deep meta substitution without delta, plus `etaOnce` |

### 4.2 Sketch of the machine

Agda's `AM` is the model to copy; it is a good design. Two states, an implicit
heap of `STRef` thunks, and a control stack:

```haskell
data AM s = Eval (Closure s) !(ControlStack s)
          | Match QName FastCompiledClauses (Spine s) (MatchStack s) (ControlStack s)
data Closure s = Closure IsValue Term (Env s) (Spine s)
data IsValue   = Value Blocked_ | Unevaled
data Pointer s = Pure (Closure s) | Pointer !(STRef s (Thunk (Closure s)))
data Thunk a   = BlackHole | Thunk a
newtype Env s  = Env [Pointer s]
```

In Rust, everything the machine touches lives in the **scratch arena**, which
makes the whole heap disappear at the next reset:

```rust
pub struct Machine<'a> {
    tc:      &'a mut TCState,
    focus:   Focus,
    ctrl:    Vec<Frame>,          // explicit control stack, depth-checked
    thunks:  Vec<Thunk>,          // scratch; ThunkId(u32)
    envs:    Vec<ThunkId>,        // env slabs; EnvId = (start, len)
    spines:  Vec<Elim>,
}

enum Focus { Eval { term: TermId, env: EnvId, spine: SpineId },
             Value { term: TermId, blocked: BlockedTag, spine: SpineId },
             Match { f: QName, cc: CCId, spine: SpineId, catchalls: SmallVec<[Catchall; 2]> } }

enum Thunk { Unevaluated { term: TermId, env: EnvId }, BlackHole, Value(TermId) }

enum Frame {
    Case { f: QName, info: ArgInfoId, branches: CCId, before: SpineId, after: SpineId },
    Arg  { ctx: SpineCursor },       // normalising an argument in place
    Normalise,
    Force { f: QName, before: SpineId, after: SpineId },
    Erase { .. },
    NatSuc(u64),                     // packed run of `suc`
    PrimOp { f: QName, op: PrimOpId, lits: SmallVec<[LitId; 4]>, rest: SpineId, cc: Option<CCId> },
    UpdateThunk(SmallVec<[ThunkId; 4]>),
    Apply(SpineId),
}
```

Points to carry over verbatim from `Fast.hs` because they are measured wins:

* **`BlackHole` on force.** Detects reduction loops and turns them into an
  error rather than a hang — which is also what §6 wants.
* **Packing runs.** `NatSucK n` accumulates consecutive `suc`s into one frame;
  `UpdateThunk ps` batches consecutive updates. Do the same.
* **Literal/constructor duality for naturals.** `Lit (LitNat 0)` matches a
  `zero` branch, `Lit (LitNat n)` matches `suc` by subtracting one and pushing
  a literal onto the spine. Without this, `1000000 + 1` unary-expands.
* **`MaybeReduced` on the spine.** This is not an optimisation, it is
  *required for correctness*: when matching gets stuck, the `NoReduction`
  result must carry the already-reduced arguments back out, or the caller
  re-reduces them and the blocker is wrong. Model it as a two-bit tag on each
  `Elim` slot in the spine (`NotReduced | Reduced(blocked)`).
* **`CompactDef`.** Memoising `getConstInfo` and precompiling the case tree
  per definition is, per the `Fast.hs` header, "a big win" because "any
  long-running reduction will use only a handful of definitions". Here it is
  simply: `Definition` holds its compiled tree in the arena already, so there
  is nothing to memoise — one more argument for a single evaluator.

What we do *not* copy: the `COther` fallback path. Because there is no second
evaluator to fall back to, every construct the machine meets it must handle —
including `Level`, `Sort`, `Dummy`, all primitives, and rewrite rules. That is
more work up front and less work forever after. Where upstream falls back, we
add a machine rule.

### 4.3 Compiled clauses

Port `CompiledClauses` with the arities and `QName` keys intact (upstream's
`FastCompiledClauses` strips them only because it is a second copy):

```rust
pub enum CompiledClauses {
    Case { arg: u32, proj_patterns: bool, branches: Box<Branches> },
    Done(Box<CCDone>),                       // { clause_no, recursive, bound_vars, body }
    Fail(Box<[Arg<Symbol>]>),                // free vars kept, for #4280
}
pub struct Branches {
    con:        Box<[(QName, u32 /*arity*/, CCId)]>,   // sorted; linear scan <= 8, else binary
    suc:        Option<CCId>,                          // Fast.hs's stripSuc, kept
    eta:        Option<(ConHeadId, u32, CCId)>,
    lit:        Box<[(LitId, CCId)]>,                  // sorted
    catch_all:  Option<CCId>,
    fall_through: bool,
    lazy_match:  bool,
}
```

Trees live in a per-signature arena addressed by `CCId(u32)`, so a definition's
whole case tree is contiguous.

Generation (`CompiledClause/Compile.hs`) is unchanged in structure: coverage
check to a `SplitTree`, then follow the split tree, then left-to-right
`nextSplit` after the tree runs out, with `expandCatchalls` duplicating
catch-all clauses into each concrete branch. Port `expandCatchalls`'s four
worked examples (#1650, #2168, #3628) as tests — they encode the subtle part.

### 4.4 `AllowedReductions` and `ReduceDefs`

```rust
bitflags! { pub struct AllowedReductions: u16 {
    const PROJECTION = 1; const INLINE = 2; const COPATTERN = 4; const FUNCTION = 8;
    const RECURSIVE = 16; const LEVEL = 32; const TYPE_LEVEL = 64;
    const UNCONFIRMED = 128; const NON_TERMINATING = 256; } }
pub enum ReduceDefs { OnlyReduceDefs(Arc<FxHashSet<QName>>), DontReduceDefs(Arc<FxHashSet<QName>>) }
```

Both live in `TCEnv`. Upstream's permission gate is one `or` of six
conditions; there must be exactly one copy of it in the tree.

### 4.5 Blocking

The reducer's only channel for "I need more information" is `Blocker`.
Preserve:

* A bare instantiated-`MetaV` head is the *only* thing that becomes
  `Blocked` from plain reduction; everything else is `NotBlocked` with a
  `NotBlocked'` reason.
* `NotBlocked'` is a `Monoid` where `ReallyNotBlocked` is the unit and
  `MissingClauses` is absorptive, and `stuckOn` propagates `StuckOn`/
  `MissingClauses` but *not* `Underapplied`/`AbsurdMatch`. Port the comment;
  the lhs/coverage checker reads `StuckOn (Apply (Arg _ (Var i [])))` to
  decide what to split on.
* `reduceIApply` reduces the interval argument and propagates its blocker, so
  that `someNeutralPath ?0 = a` is postponed rather than failed.

### 4.6 Two caches upstream cannot have

This is where hash-consing pays for itself.

```rust
whnf_cache: FxHashMap<(TermId, AllowedReductions), Blocked<TermId>>,
conv_cache: FxHashSet<(TermId, TermId, Comparison)>,     // pairs already found equal
meta_generation: u64,                                    // bumped on every meta assignment
```

Both are keyed on *persistent* (interned) ids only, and both are invalidated
by bumping `meta_generation` — store the generation alongside each entry and
treat a stale entry as a miss, or clear the maps at generation change,
whichever measures better. Signature changes bump it too.

Upstream has neither. Its only sharing is (a) `MaybeReduced` within a single
function application and (b) the `Fast.hs` thunk heap within a single
weak-head reduction, and the 2.5.4 release notes state plainly that "sharing
is not maintained between different reductions". In a Cubical development the
same `isEquiv`/`transport`/`Iso` subterm is reduced and compared thousands of
times across different problems. Interning plus these two caches is the reason
to accept the interning cost at all; measure the hit rate and report it (§6).

Also keep upstream's cheap wins: `guardPointerEquality` (here, `id1 == id2` —
which is *complete* in the persistent tier, not just sound) and
`SynEq.checkSyntacticEquality` before any type-directed work in
`compareAs`/`equalSort`/`equalLevel`.

---

## 5. What to build first

Rust has no `.hs-boot` problem: modules in one crate may be mutually
recursive. That collapses upstream's class-based indirection and lets us
schedule purely by *data* dependency. The waves below are what an agent needs
to *compile against*, not what it needs to be correct.

**Wave 0 — no dependency on anything in `agda-tc`. Fully parallel.**

| module | Haskell source | notes |
|---|---|---|
| `syntax_internal` | `Syntax/Internal.hs`, `Internal/{Blockers,Elim,Univ}.hs` | **done, this PR.** Everything else waits on it. |
| `syntax_internal::arena` | (new) | the two-tier arena, interning, `loose`, promotion |
| `free` | `TypeChecking/Free.hs` + `Utils/VarSet.hs` | `VarSet` = `u64` bitmask + `Box<[u64]>` overflow (see §1.12) |
| `compiled_clause` (types only) | `TypeChecking/CompiledClause.hs` | |
| `positivity::occurrence` | `TypeChecking/Positivity/Occurrence.hs` | |
| `monad::base` (types only) | `Monad/Base.hs` | `TCState`, `TCEnv`, `TCErr`, `TypeError`, `Definition`, `Defn`, `Signature`, `MetaVariable`, `Constraint`, `Closure`. Declarations and the journal API; **no operations** |
| `pretty` skeleton | `TypeChecking/Pretty.hs` | everything constructs errors; stub it early or every wave blocks on it |

Wave 0 is where the coordination risk is. `monad::base`'s type declarations and
`syntax_internal` must agree, and everything downstream depends on both.
Freeze both before starting Wave 1.

**Wave 1 — needs Wave 0. Parallel among themselves.**

| module | depends on | notes |
|---|---|---|
| `substitute` (`Substitute/Class.hs`, `Substitute.hs`) | `syntax_internal`, `free` | includes `weakenLookupS`'s shift accumulator (§1.12) |
| `monad::signature`, `monad::context`, `monad::env`, `monad::state`, `monad::debug`, `monad::options`, `monad::statistics`, `monad::builtin`, `monad::trace` | `monad::base` | the journaled accessors live here |
| `monad::meta_vars`, `monad::constraints` | `monad::base` | store/queue operations only, no solving |
| `telescope` (partial) | `substitute` | |
| `errors` | `pretty`, `monad::base` | |

**Wave 2 — the evaluator. Mostly one agent; it is one coherent piece.**

| module | depends on |
|---|---|
| `patterns::match` | `substitute`, `monad::*` |
| `compiled_clause::compile` | `patterns::match`, `coverage::split_tree` |
| `reduce` (the machine, §4.2) | all of Wave 1 + `compiled_clause` |
| `levels`, `records`, `datatypes`, `primitive` | `reduce` |

`reduce` is on the critical path for everything after it. Give it the
strongest agent and start it as soon as `substitute` compiles, using stubs for
`records`/`primitive`.

**Wave 3 — the solver core. These four are mutually recursive; one agent, or
one agent per file with a shared design review.**

| module | notes |
|---|---|
| `meta_vars`, `meta_vars::occurs` | creation, `assign`, occurs, pruning, eta-expansion |
| `constraints` | queue, wake-up index, `solveConstraint` dispatch |
| `conversion` | `compareAs`/`compareTerm'`/`compareAtom`/`compareElims`/`compareSort`/`compareLevel` |
| `sorts`, `injectivity`, `irrelevance`, `polarity` | |

Split `Conversion.hs` (2324 lines) into a directory per PORTING.md rule 2:
`conversion/{mod,atom,elims,sorts,levels,cubical}.rs`, public path unchanged.

**Wave 4 — the rules. Highly parallel, one agent per file.**

`TypeChecking/Rules/{Term,Application,LHS,LHS/Unify,Def,Data,Record,Builtin,
Display,Decl}.hs`, then `Coverage`, `Positivity`, `Termination/*`,
`InstanceArguments`, `Forcing`, `ProjectionLike`, `Inlining`, `With`,
`RecordPatterns`, `Serialise`, `Interface`.

**Cross-cutting, start early, do not leave to the end:**

* the defunctionalisation of `TypeCheckingProblem` (§3.6) — it constrains
  `Rules/Application.hs`'s signature;
* the interface format (§1.10) — it constrains the arena layout;
* the benchmark harness (§6) — a memory design with no measurement is a story.

---

## 6. Memory budget, graceful failure, and measurement

### 6.1 Failing with an error instead of being OOM-killed

Four things make "out of memory while checking `<goal>`" possible:

1. **One allocation point.** Every node goes through `Arena::alloc`. One
   predictable branch there (`if self.nodes.len() >= self.budget`) turns
   exhaustion into `Err(TCErr::OutOfMemory { .. })`. The same for the elim,
   dom, thunk and constraint arenas. With `Box`/`Rc` scattered through the
   tree there is no such point — this is another argument for the arena.
2. **`try_reserve` on every large `Vec`.** `Vec::reserve` aborts on allocation
   failure; `try_reserve` returns a `Result`. Use it in the arenas and in the
   serialiser.
3. **Bounded recursion.** The machine's control stack is a `Vec` with a depth
   limit (§4.1). The remaining deep recursions — `applySubst`, the occurs
   check, pretty-printing — get an explicit depth counter in `TCEnv` and
   return `TCErr::DepthExceeded`. A stack overflow is a SIGSEGV, not an error
   message.
4. **A live call stack to name the goal.** `TCEnv.envCall` already carries
   what we are doing; keep it as ids (§1.8) so it costs nothing, and format it
   into the error.

Precedent: Mikan already ships a checked-in memory budget as a regression
gate. `test/Perf/Tests.hs`:

```haskell
-- | Tests for performance regressions introduced when @--cubical@ was
-- made the only language mode. These are run with a small heap size
-- limit to bound their resource consumption.
rtsArgs = [ "+RTS", "-M32M", "-RTS" ]
```

on `Issue1108`, `Issue3554`, `Issue3621`, `UnifyLiteral`. Port those four as
the first budget tests, with `--max-heap 32M` as a real CLI flag producing a
real Agda error.

### 6.2 The measurement methodology

**Metric.** Peak RSS, not "total memory in use". On macOS, `/usr/bin/time -l`
reports "maximum resident set size" in bytes; on Linux, `VmHWM` from
`/proc/self/status` or `/usr/bin/time -v`. Sample RSS at 10 Hz as well, so we
get a curve and not just a peak — the shape tells you whether the cost is
imports, scope checking or elaboration.

**Comparing against the Haskell.** `agda +RTS -s` prints both `maximum
residency` (live heap after a major GC) and `total memory in use` (arena size
including GC headroom and fragmentation). Report both and report the ratio:

* our arena bytes vs their `maximum residency` — the representation win;
* our peak RSS vs their `total memory in use` — the win a user feels, which
  includes the ~2x that GHC's copying collector needs as headroom.

Note that upstream's own harness reads `total memory in use`:
`benchmark/Benchmark.hs` has
```haskell
memoryInUse <- skipSpaces *> megaBytesP <* skipSpaces <* string "total memory" <* lineP
```
so extending it to also scrape `maximum residency` is a two-line change and
gives us a directly comparable historical series.

**Self-reported counters.** Every run emits JSON: persistent nodes allocated /
live, scratch high-water mark, elim/dom/subst slab sizes, intern table size
and **hit rate**, `whnf_cache`/`conv_cache` hit rates, promotion bytes, peak
control-stack depth, metas created / solved, constraints added / woken. The
intern hit rate is the number that tells us whether §1.4 was worth it; if it
is below ~30% on Cubical, revisit.

**Workloads.** In rough order of how much they will teach us:

| # | workload | how | why |
|---|---|---|---|
| 1 | `agda-stdlib` `Everything.agda`, `--ignore-interfaces` | `cabal run GenerateEverything`, then `agda -i. -isrc doc/Everything.agda +RTS -s`. This is already the `std-lib-test` target in `agda/Makefile`. 1219 files, 141k lines. Declares `-M4.0G -H3.5G`. | the standard cold-check baseline |
| 2 | `cubical` | `agda --build-library` off `cubical.agda-lib`. 1192 files, 197k lines. Declares **`-M32G`**. Pin `-j1` for reproducible residency. | the memory hog; the reason this project exists |
| 3 | `cubical-categorical-logic` | `make check`; 472 files, ~62k lines, `depend: cubical`. Declares `-M16G`. | the hardest *import* load: its `_build` holds 711 `.agdai` totalling 108 MB (~152 KB/module, against 86 KB for cubical and 32 KB for stdlib). This is the workload that measures §1.10. |
| 4 | warm re-check of 2 and 3 (interfaces present, touch one leaf module) | | isolates interface-loading RSS from checking RSS — the single biggest lever for interactive use |
| 5 | `agda/benchmark` micro suite | `make -C benchmark`; 45 files across `ac/`, `categories/`, `cwf/`, `Syntacticosmos/`, `nofib/N-queens`, `proj/`, `monad/`, `misc/` | fast signal, already wired to `+RTS -s` and to a `--profile=metas,constraints` counter dump |
| 6 | `benchmark/Create` import scaling, `imp-300` | generates *n* modules with quadratic imports; already has a **GHC control group** (`hs-imp-%`) | a synthetic knob for interface/signature growth with a non-Agda baseline |
| 7 | synthetic sharing stress | normalise a term with a deeply duplicated subterm (a `Vec` of *n* copies of one proof; Church-numeral exponentiation) | the case where hash-consing should show 10–100x, not 2x. If it does not, §1.4 is wrong |

Note: `/Users/stevenschaefer/cubical` and `/Users/stevenschaefer/Cubical` are
the same directory (case-insensitive filesystem, inode 15190966). One library,
not two. And exclude `cubical-categorical-logic/.claude/` from any file count
— it holds 7802 `.agda` files of agent scratch that will otherwise inflate the
numbers by 10x.

**Reporting and gating.** Check the harness into `crates/conformance` (or a
sibling `bench` crate), emit JSON, keep a baseline file in the repo, and fail
CI when peak RSS regresses by more than 5% on workloads 1, 2, 5. Wall-clock
gets a looser gate (15%). Peak RSS is the headline number in every PR
description that touches the arena, `Substitute`, `Reduce` or `Serialise`.

Three declared heap ceilings already exist in the wild and make a decent
scoreboard: stdlib `-M4.0G`, ccl `-M16G`, cubical `-M32G`. "Checks cubical
under 4 GB" would be a headline.

---

## 7. Mikan divergences and the dialect flag

Mikan forked from Agda master at `55c3be6c25` (2026-04-20). Most of the
representation work visible in a naive `diff` — the compact regions, the
`MinimalArray` serialiser, `Flags64`, the `TCEnv` hot/cold split, `VarSet` —
is **upstream Agda**, not Mikan, and is already folded into this design.
Mikan's own divergences that touch the internal syntax are:

| | Agda 2.9 | Mikan | port |
|---|---|---|---|
| `ArgInfo` | 5 fields (`Hiding`, `Modality`, `Origin`, `FreeVariables`, `Annotation`) | 3 (`Hiding`, `Origin`, `FreeVariables`) | interned `ArgInfoId` either way (§1.9), so the dialect costs nothing in the node |
| `ConHead.conFields` | `[Arg QName]` | `[QName]` | keep `Arg` in the shared core; Mikan's `Arg`s are trivial |
| `Sort'` | `SizeUniv \| LockUniv \| LevelUniv \| IntervalUniv` | `LevelUniv \| IntervalUniv \| CofUniv` | `CofUniv` behind the dialect flag; `isProp` must return `true` for it |
| `Pattern'` | — | extra `MaskP` (termination checker only) | **do not** put `MaskP` in the shared `Pattern` enum — it costs a variant in every pattern and is `__IMPOSSIBLE__` outside the termination checker. Give the termination checker its own pattern type or a side table |
| `Definition` | + `defMatchable :: Set QName`, `defLanguage` | removed | make both optional fields under the dialect flag; `defMatchable` is a `Set` per definition and is worth dropping when rewriting is off |
| `Defn` | + `_funTreeless`, `_conErased`, `_conErasure`, `FunStatic` | removed | ditto |
| rewriting, sized types, modalities, cohesion, erasure, polarity, guardedness, backends | present | deleted wholesale (31 compiler files, 6 rewriting, 7 sized-types, …) | in the shared core these are `cfg`-gated modules plus optional `Defn`/`Signature` fields, not runtime branches |
| `Set` / `Setω` | | renamed `Type` / `Typeω`, `Set` kept as a deprecated alias in `Agda.Primitive` | **printer and prelude only.** `Sort' t = Univ Univ (Level' t)` is byte-identical. Zero cost in the term representation. |

The dialect flag is therefore a compile-time `cfg` for whole subsystems plus a
handful of `Option` fields, not a pervasive runtime branch. Design
`Definition`/`Defn` so those fields can vanish.

One more Mikan practice worth adopting: `Utils/Trace.hs` emits eventlog
markers per file load. The Rust equivalent is `tracing` spans around module
load, scope check, and each top-level declaration, feeding the JSON of §6.2.

---

## 8. Risks

Ranked by how much they would cost to discover late.

1. **The arena discipline leaks.** A scratch id stored into `TCState`, or an
   arena truncated while an id is still live, gives a *wrong term* rather than
   a crash — the worst failure mode there is. Mitigations: the
   `Persistent<TermId>` newtype (§1.5), private `TCState` fields, a
   generation-stamped debug check, and a `cargo test` that runs a
   representative check with `--features arena-paranoia` validating every
   read. Build the paranoia mode in Wave 0, not later.
2. **`QName` is not 4 bytes.** It is being ported in parallel by another
   agent. If it lands at 40 bytes the node array doubles and §1.10 gets much
   harder. The `const _: () = assert!(size_of::<QName>() == 4)` in
   `syntax_internal.rs` makes this a build failure at reconciliation rather
   than a silent regression, but the conversation should happen now.
3. **The journal is bypassed.** One `pub` field or one `pub fn
   metas_mut(&mut self)` and speculative execution silently stops rolling
   back, producing solved metas that should not be solved. The symptom is a
   wrong `_ != _` error weeks later. Private fields plus a
   `#![deny(missing_docs)]`-style review rule on `monad::base`.
4. **The `PatternErr`-does-not-roll-back asymmetry gets "cleaned up".**
   It looks like a bug. It is not; `attemptPruning` and `compareMetas` depend
   on it, and upstream measured +20% on stdlib from getting it wrong.
   Comment it at both combinators with the issue numbers.
5. **Interning is a net loss.** Plausible: if the intern hit rate on Cubical
   is low, we pay hashing on every persistent construction and get little
   sharing back. Mitigation: make interning a runtime flag from day one,
   measure the hit rate (§6.2), and be willing to keep only the always-shared
   prefix (the `Var i []` table, sorts, small levels) — which is what upstream
   does, and which is a guaranteed win.
6. **Defunctionalising `TypeCheckingProblem` is harder than it looks.**
   `CheckArgs`'s continuation is a real closure over the application checker's
   local state. If it turns out to need more than an enum, the fallback is
   `Box<dyn FnOnce>` — which works but forfeits serialisation and reintroduces
   an invisible retention path. Prototype this in Wave 1, not Wave 4.
7. **One evaluator is more work than it looks.** Upstream's fast machine gets
   to punt (`COther`, `fallbackAM`) on `Level`, `Sort`, `Dummy`, rewrite
   rules, `primErase`, and every primitive not expressible as `[Literal] ->
   Term`. We have to handle all of it. The mitigation is scheduling: give
   `reduce` a whole agent and a long runway, and land the primitives
   incrementally behind a `todo!()` that is a real `TCErr::NotImplemented`,
   never a panic.
8. **Cubical is not optional.** `--cubical` is Mikan's only language mode, and
   the Cubical library is our headline benchmark. `transp`/`hcomp`/`Glue`/
   `IApply`/partial elements touch the reducer, the conversion checker, the
   unifier and the coverage checker. Do not schedule Cubical support as a
   Wave 5 extra; the machine (§4.2) must have `IApply` and interval reduction
   from its first commit.
9. **Peak RSS could be dominated by something else entirely.** Scope checking,
   the concrete syntax, the highlighting info and the interface *writer* are
   all outside this document's scope and are all plausible RSS hogs. Measure
   the phase breakdown (§6.2) before optimising the term representation
   further than this design already does.

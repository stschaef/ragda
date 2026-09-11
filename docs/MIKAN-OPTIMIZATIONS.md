# Mikan's performance divergences, and which of them ragda should take

Companion to `docs/MIKAN-DIVERGENCE.md` (which catalogues *behavioural* and
*structural* divergence) and `docs/TYPECHECKER-DESIGN.md` (which this document
cross-references throughout). Scope here is narrow: **why is Mikan faster than
Agda, and which causes transfer to a Rust port that must also match Agda.**

## Method and provenance

Fork point re-derived independently and it agrees with `MIKAN-DIVERGENCE.md`:

```
merge-base(~/mikan@3cfbd4e8, ~/agda@0140ddcb) = a96a39205d4b423c494124cfaee586cd336e674d
  ~/mikan  = a96a3920 + 273 commits
  ~/agda   = a96a3920 + 161 commits
```

Mikan's own README confirms it: *"the last commit that is part of upstream
history is `a96a3920`"*. Every claim below is sourced to one of those **273**
commits, or to a file-level diff between `~/agda/src/full/Agda/...` and
`~/mikan/src/full/Mikan/...`.

> **Correction to `TYPECHECKER-DESIGN.md` §7**, line 1465: it says Mikan forked
> at `55c3be6c25`. `55c3be6c25` is Mikan's first *rebranding* commit; the
> merge-base is `a96a3920`. Cosmetic, but §7's "31 compiler files, 6 rewriting,
> 7 sized-types" inventory was computed from the right base, so the table is
> sound.

Both projects build with the same GHC optimisation flags
(`Mikan.cabal:229-235` vs `Agda.cabal:293-299`: `-fexpose-all-unfoldings
-fspecialise-aggressively -fstg-lift-lams` under `optimise-heavily`, default
`True` in both). **Mikan's advantage is not a build-flag artefact.**

---

## 0. What is NOT a Mikan win — do not chase these

Read this section before anything else. A naive `diff` of the two trees shows a
great deal of performance machinery in Mikan that is **also in Agda 2.9.0**,
inherited through the shared base. Attributing any of it to Mikan would send
work down a dead end.

| Apparent Mikan feature | Actually | Evidence |
|---|---|---|
| **`--parallel` / `-j`, "~3x speedup on large libraries, ~2x max residency"** | **Upstream Agda 2.9.0.** This is the single largest quantified speedup in Mikan's `CHANGELOG.md:12-23` and it is *verbatim* in `~/agda/CHANGELOG.md:14-16`. | `parallelismFlag` at `~/agda/.../Options/Base.hs:1138` and `~/mikan/.../Options/Base.hs:811` are byte-identical |
| Shared/compacted `varTable` for `Var i []` | Upstream | `~/agda/src/full/Agda/Syntax/Internal.hs:381-405` |
| `unsafeComparePointers` fast path in syntactic equality | Upstream | imported by both `SyntacticEquality.hs` |
| `Dom'`/`DomInfo` split with `Dom` pattern synonym | Upstream (`295c60c79c` "Make Agda go faster", #8473) | in shared base at mikan depth 296 > 273 |
| `VarSet` as a single machine word | Upstream (#8383) | `Agda/Utils/VarSet.hs` instrumentation table |
| `TCEnv` hot/cold (`TCContext`) split, `Flags64` | Upstream (#8473) | `~/agda/.../Monad/Base.hs:4295` |
| `MinimalArray` / `Node` / compact-region serialiser | Upstream | `TYPECHECKER-DESIGN.md` §1.12 already quotes it |
| `oneShot` on `TCMT` arguments | Upstream (#8417) | |
| Module checkpointing improvements (#7951) | Upstream | |
| `optimise-heavily` GHC flags | Both | above |

`TYPECHECKER-DESIGN.md` §7 and `MIKAN-DIVERGENCE.md:637-640` already say this
about the subset they cover. **The `--parallel` case is new here and it is the
important one**, because it is the biggest number anywhere in Mikan's docs and
it is not Mikan's.

---

## 1. Bucket (a) — representation/algorithmic wins ragda should adopt

Ordered by expected payoff. "Magnitude" is quoted only where Mikan states one;
`1lab` and `cubical` are the two libraries they benchmark on.

### A1. One context checkpoint per telescope, not one per binder — **highest payoff**

* **Evidence:** `c731dd51` (`f4007d5d28`) "fuse telescope-related traversals".
  `~/mikan/src/full/Mikan/TypeChecking/Monad/Context.hs:461-482` (`addContextTele`)
  replaces `~/agda/src/full/Agda/TypeChecking/Monad/Context.hs:534-540`.
* **Magnitude (stated):** *"shaves off ~8% off the total runtime of a 1Lab clean
  build [...] total runtime goes from 324.954s to 298.190s."* Single largest
  quantified Mikan-only win.
* **Bucket:** (a). Purely algorithmic; no behaviour change.
* **Why it is quadratic upstream.** In Agda:
  ```haskell
  -- Monad/Context.hs:369
  updateContext !sub !f !act = unsafeModifyContext f (checkpoint sub act)
  -- Monad/Context.hs:146 (and mikan:146, unchanged)
  localTC (  set eCurrentCheckpoint chkpt
           . over eCheckpoints (Map.insert chkpt IdS . fmap (applySubst sub)) )
  ```
  `checkpoint` applies `sub` to **every substitution already in
  `eCheckpoints`**. `addContext (tel :: Telescope)` upstream is `n` nested
  `underAbstraction'` calls, hence `n` calls to `checkpoint`, hence
  `O(n × |eCheckpoints|)` substitution applications — and `|eCheckpoints|` is
  itself growing as `n` binders are pushed. Mikan computes the whole context
  extension and *one* `raiseS n` first, then does a single `updateContext`, so
  one checkpoint.
* **Safe Rust:** yes, trivially. It is a control-flow restructuring.
* **Interaction with TYPECHECKER-DESIGN: THIS IS A GAP.** The design's
  "checkpoint" (§2.3, table at line 661) is the **undo journal**, a completely
  different object from Agda's `CheckpointId` / `eCheckpoints :: Map
  CheckpointId Substitution`. The latter appears in the design only as an opaque
  handle (`Closure` stores a `CheckpointId`, line 355; `stPostModuleCheckpoints`
  listed at line 716) with **no statement of how the context-checkpoint
  substitution map is maintained**. If someone ports `checkpoint` literally,
  ragda inherits the `fmap (applySubst sub)` quadratic and loses 8% before it
  starts. Add a §2.x specifying: (i) `add_context` over a telescope pushes
  exactly one checkpoint; (ii) `checkpoints` is not eagerly re-substituted —
  store each checkpoint's substitution *relative to its parent* and compose
  lazily on lookup (`checkpointSubstitution` is consulted far less often than
  checkpoints are pushed), which removes the `fmap` entirely.

### A2. Accumulate parallel substitutions instead of iterated `absApp`

* **Evidence:**
  * `762870af` (`f4f518d929`): `piApply`, `~/mikan/.../TypeChecking/Substitute.hs:591-608`
    vs `~/agda/.../Substitute.hs:639-643`.
  * `c731dd51`: `piApplyM''` and `teleApply'`, `~/mikan/.../TypeChecking/Telescope.hs:765-840`.
* **Magnitude (stated):** part of the 2% (7 s on 1lab) in `762870af`, and part
  of the 8% in `c731dd51`.
* **Bucket:** (a).
* **The change.** Upstream:
  ```haskell
  piApply (El _ (Pi _ b)) (a:args) = lazyAbsApp b (unArg a) `piApply` args
  ```
  Each `absApp` is a *full substitution traversal of the remaining body*. For
  `k` arguments that is `k` traversals of a body that shrinks slowly — the
  classic `O(k · |t|)`. Mikan threads an accumulator:
  ```haskell
  loop rho (El _ (Pi _ (Abs _ b))) (a:args) = loop (unArg a :# rho) b args
  loop !rho !t [] = applySubst rho t
  ```
  one traversal total. It also bails out early on heads that can never become a
  `Pi` (`Lam`/`Con`/`Lit`/`Sort`/`Level`) *before* forcing the substitution.
* **Safe Rust:** yes. With §1.7's flattened cons-runs this is even cheaper than
  in Haskell: `unArg a :# rho` is an append into the run.
* **Interaction with TYPECHECKER-DESIGN:** **complementary and not yet stated.**
  §1.7 makes `parallelS` cheap to *represent*; A2 is about not *building n of
  them*. Worth an explicit rule in §1.7: "any function that eliminates a
  telescope or a Pi-spine argument-by-argument must build one substitution and
  apply it once; `absApp` in a loop is a bug." Candidate call sites to audit at
  port time: `piApply`, `piApplyM`, `teleApply`, `instantiateDef`, `telView*`.

### A3. `lookupS` weakening fusion

* **Evidence:** `0673b2c9` (`71d306c075`) "perf: fuse weakenings in lookupS".
  `weakenLookupS` at `~/mikan/.../TypeChecking/Substitute/Class.hs:283-320`
  vs `~/agda/.../Substitute/Class.hs:288-299`.
* **Magnitude:** none stated. Asymptotic: upstream's `Wk n rho -> applySubst
  (raiseS n) (lookupS rho i)` performs a *term traversal per `Wk`/`Lift` layer*;
  Mikan's accumulator does zero traversals when the result is a variable and one
  `raise` otherwise.
* **Bucket:** (a).
* **Safe Rust:** yes.
* **Interaction with TYPECHECKER-DESIGN: already planned.** §1.12 (lines
  523-541) quotes this commit and says "**Adopt this**". No change needed. Note
  only that Mikan also added the `EmptyS err` case to the front of the match,
  which upstream had last.

### A4. Cache the telescope's size in the telescope

* **Evidence:** `762870af`. `~/mikan/src/full/Mikan/Syntax/Internal/Telescope.hs:46-59`:
  ```haskell
  data Tele a = EmptyTel | ExtendTel# a !Int {-# UNPACK #-} !(Abs (Tele a))
  pattern ExtendTel a b <- ExtendTel# a _ b where
    ExtendTel a b = case b of Abs !_ !t -> ExtendTel# a (1 + size t) b
                              NoAbs{}   -> __IMPOSSIBLE__
  ```
  vs `~/agda/src/full/Agda/Syntax/Internal.hs:471`. `size` and `length` become
  `O(1)`; `Eq (Tele a)` short-circuits on the cached length before comparing
  elements (`Internal/Telescope.hs:67-70`).
* **Magnitude (stated):** bundled into the 2% / 7 s of `762870af` together with
  the `piApply` fusion.
* **Bucket:** (a), **but ragda likely gets it for free.**
* **Interaction with TYPECHECKER-DESIGN:** the design does not fix a
  `Telescope` representation. If `Telescope` is a `Vec<Dom<Type>>` (or an arena
  slice) then `size` is `O(1)` and the length-first `Eq` is natural. **Record
  this as a constraint**: a cons-list telescope is disallowed, because `size
  tel` is called pervasively (every `raiseS (size tel)`, `liftS (size tel)`,
  `abstract`) and upstream walks the spine each time. Also worth taking: Mikan
  made `ExtendTel ... NoAbs{}` an `__IMPOSSIBLE__` and found a real upstream bug
  doing so (the "de Bruijn index not in scope" printer constructed one) — in
  Rust the equivalent is simply not having a `NoAbs` case in the telescope type.

### A5. `Teletype`: quantify meta types over a telescope, not over iterated `Pi`

* **Evidence:** `0e04904f` (`66d95a2506`) "represent metavariable types under a
  telescope", fixes Mikan `!133`. `data Teletype` at
  `~/mikan/src/full/Mikan/Syntax/Internal/Telescope.hs:191-197`;
  `Judgement.jMetaType :: Teletype` at `~/mikan/.../Monad/Base.hs:1886`
  vs `:: Type` at `~/agda/.../Monad/Base.hs:1909`.
* **Magnitude:** none stated, but the commit states the *asymptotics*:
  > "each `Pi` `Type` must store its overall sort, in addition to the sorts of
  > its domain and codomain, meaning iterated quantification picks up
  > **quadratic** `piSort` annotations. The `Teletype` representation does not
  > store the sorts of intermediate arrows."
* **Bucket:** (a).
* **Safe Rust:** yes — `Teletype = (Telescope, Type)` with the `Type` living
  under the telescope. In ragda this is the natural shape anyway.
* **Interaction with TYPECHECKER-DESIGN: NEW, and it touches §3.1.** The design
  gives the meta store `MetaVariable` with an `info: MetaInfo` and a type
  (line 857 area) but does not say the meta's type is stored as a
  `(Telescope, Type)` pair. It should. Two consequences worth writing down:
  * `PiSort`/`FunSort` annotations are the hidden quadratic in *every*
    representation that encodes "closed over the context" as nested `Pi`. Agda's
    `Type = El Sort Term` inlined as an 8-byte pair (§1.2) makes each
    intermediate sort *cheap*, but there are still `O(n)` of them per meta and
    `O(n)` metas per telescope. Storing the telescope avoids constructing them
    at all.
  * Conversion checking and `CheckInternal` in Mikan still convert
    `Teletype -> Type` on demand (to handle eliminations), so the pair
    representation is an optimisation of the common path, not a new invariant to
    thread everywhere.

### A6. Copy trimming — do not generate copies (or display forms) for names nobody used

* **Evidence:** `9141c2fe` (`039534c5ab`) "reintroduce copy trimming"; new
  module `~/mikan/src/full/Mikan/Syntax/Scope/Trimming.hs` (200 lines), plus
  hooks in `Scope/Monad.hs`, `Monad/Signature.hs`, `Monad/Caching.hs`.
* **Magnitude (stated):** *"in the 1lab, copy trimming saves an additional **33
  seconds** on top of the changes to telescope handling [...] the ApplySection
  benchmark point basically evaporates, but /most/ of the type checker gets
  faster."* On a ~300 s baseline that is **~11%**, the biggest single
  Mikan-only number.
* **Bucket:** (a) — it is a laziness/liveness algorithm, not a feature removal.
  Semantics are preserved except for display-form quality, which Mikan guards
  explicitly (below).
* **The algorithm:** each copied module gets an `IORef` holding a live-name
  bucket, propagated via `stCopiedNames`. Every scope-checker lookup of a copied
  name adds it to its bucket. Exported and `open public` copies get a sentinel
  `AllLiveNames`. At module-application time the `using`/`hiding`/`renaming`
  renaming is intersected with the live set and copy generation is *skipped* for
  dead names.
* **Guards Mikan itself imposes (port these too):** trimming does **not** run in
  modules containing interaction points (goal display would degrade), and does
  **not** run on the main module at all (that is the module likely to have
  errors, and it avoids interactions with caching).
* **Safe Rust:** yes. `IORef` bucket → `RefCell<FxHashSet<QName>>` or, better,
  a `Vec<bool>` / bitset indexed by the copied module's name table, with a
  `AllLive` variant. No unsafe.
* **Interaction with TYPECHECKER-DESIGN: NEW and important.** The design has
  nothing on parametrised-module instantiation cost. `applySection` is the thing
  that makes 1lab expensive (Mikan's own words: the ApplySection benchmark point
  "evaporates"), and it generates a `Definition` *and* a `DISPLAY` form per
  copied name. Given that 1lab/Cubical are ragda's headline benchmarks and both
  are built on deep module parametrisation, **this belongs in §5 "What to build
  first" as a first-class item, not an afterthought.** It also interacts with
  §1.10: fewer copies means smaller interface images.
* **Entanglement warning:** the *display forms* trimming suppresses are
  observable in goal/error output, which is why Mikan disables trimming in
  modules with interaction points. Two of ragda's golden-output suites
  (`Interaction`, and any `.err` mentioning a copied name) are sensitive. Mikan
  itself had to update `test/Interaction/Impossible.out` and
  `test/Interaction/Issue2447e.out` in this commit. **This is a
  performance win entangled with observable behaviour** — see §4.

### A7. Interning tables: insertion-ordered open-addressing sets, one dictionary per *byte representation*

* **Evidence:** `d2592d2f` (`9387a7e986`, MR #127). New module
  `~/mikan/src/full/Mikan/Utils/HashSet/Ordered.hs`; `Dict` at
  `~/mikan/.../TypeChecking/Serialise/Base.hs:180-235`.
* **Magnitude (stated, for the whole MR):** see A8 for the itemised claims;
  the MR says serialisation of `Text`/`ShortText` was "heavily optimised" and
  "some latent memory explosions triggered by compacting `Text`" were fixed.
* **Bucket:** (a).
* **Two separable ideas:**
  1. Replace `vector-hashtables`' `HashTableLU k Word32` with a bespoke
     insertion-ordered set: a `MutableByteArray` of hash→index, a dense array of
     hash codes, and a dense array of entries. This *is* the interning table
     ragda needs, and in safe Rust it is `indexmap::IndexSet` (or a hand-rolled
     `Vec<T>` + `HashMap<T, u32>`), which gives you insertion order and
     `index -> value` in one structure without the separate `Word32` payload.
  2. Collapse the four textual dictionaries (`String`, `Data.Text`,
     `Data.Text.Lazy`, and the `Double` bit-pattern table) into **one
     `ByteArray` dictionary**. The lesson for ragda: there should be exactly one
     interned-bytes table, and every string-ish type (`RawName`, `ArgName`,
     `BackendName`, literals) resolves into it.
* **Safe Rust:** yes, and *more* naturally than in Haskell — Mikan needed
  `MagicHash`/`UnliftedDatatypes`/`MutableByteArray#` to get this; `IndexSet` is
  safe and already idiomatic.
* **Interaction with TYPECHECKER-DESIGN:** §1.12 already identifies upstream's
  `Node`-array/hash-consing scheme as the model. A7 refines it: the *dictionary*
  side wants an ordered index-set, and there should be one bytes table rather
  than four typed ones. Add to §1.10.

### A8. Text-typed lexer/parser and `ShortText` names everywhere

* **Evidence:** `d2592d2f` (`9387a7e986`, MR #127), 48+ files. `type ArgName =
  ShortText` and `type RawName = ShortText` at
  `~/mikan/src/full/Mikan/Syntax/Common.hs:1109,1170` (both `String` upstream).
  New `Utils/ShortText.hs`, `Utils/Text.hs`. Happy in `--strict` mode.
* **Magnitude (stated, itemised in the commit body):**
  > "I've replaced a really expensive `not . null . inverseScopeLookupName x <$>
  > getScope` with `isNameInScope`: **this alone saves 7 seconds (!!)**"
* **Bucket:** mostly (c) for the `String → ShortText` part (Rust has no
  `[Char]`), but the `isNameInScope` item is squarely **(a)**: it is an
  *existence* query answered by building and discarding an entire inverse scope
  map. That is a pattern, not a Haskell artefact, and it recurs. Generalise it:
  **never answer a membership question by materialising a map or a list and then
  testing emptiness.**
* **Safe Rust:** yes; `ShortText` ≈ ragda's interned symbol ids.
* **Interaction with TYPECHECKER-DESIGN:** §1.9 already commits to interned
  `ArgInfoId`/`QNameId`. Extend the same rule to `ArgName`/`RawName`: they must
  be interned ids, not `String`. Also: `Utils/Parser/MemoisedCPS.hs` diverges by
  199 lines (from `0ede2b7f` "better printing for operator grammars") — the
  mixfix-operator parser is memoised in both; not a Mikan win, noted so nobody
  re-derives it.

### A9. Drop the free-variable *sledgehammer* in the occurs checker

* **Evidence:** `4e23a2fc` (`b168a06b76`) "perf: remove `instantiateFull` in
  `killArgs`". `~/mikan/.../TypeChecking/MetaVars/Occurs.hs`,
  `~/mikan/.../TypeChecking/Free/Reduce.hs` (the `El s t` case now uses
  `forceNotFreeR` on the sort). Regression test
  `test/Succeed/OccursCheckInstantiate.agda` with `+RTS -M64M -RTS`.
* **Magnitude (stated):** fixes *"a pretty bad case of **quadratic**
  type-checking time for long telescopes"* — `instantiateFull` was
  re-traversing the whole telescope prefix (including every meta-valued sort) to
  decide which variable to prune.
* **Bucket:** (a).
* **Safe Rust:** yes.
* **Interaction with TYPECHECKER-DESIGN:** the design's §3.5 covers pattern
  unification but not pruning/`killArgs`. Add the rule: **pruning must use the
  precise free-variable machinery (`ForceNotFree`), never `instantiateFull`
  followed by a scan.** With §1.2's cached free-variable bound per node this is
  even cheaper for ragda than for Mikan. Related: `373a4280` removed the
  `FreeEnv` indirection and put `OccursM` on a strict reader; and
  `599a60d7` added a `Bench` point specifically for `metaOccurs` — occurs
  checking is evidently a measured hot spot for them.

### A10. Cache source-file reads and hashes; make "visit" cheaper than "decode"

* **Evidence:** `09587e29` (`353001595f`) "perf: skip per-worker recompilation
  avoidance"; new module `~/mikan/src/full/Mikan/Interaction/ReadFile.hs`
  (`readFileTCM`, `hashSourceFile`, era-stamped cache);
  `97b2c316` "properly share agda-lib state in -j";
  `deca6aa4` removed `stImportedModulesTransitive`.
* **Magnitude (stated):** *"we lost an **absurd** amount of time running the
  recompilation avoidance code for each (transitive) import of each module in
  each worker [...] we can basically legislate it out of existence and get a
  **massive speedup** in parallel loading."* No number.
* **Bucket:** (a) for the read/hash cache. **(b) with a behavioural caveat** for
  the contract change: Mikan gave up supporting "a module changes on disk in the
  middle of a batch run", which upstream nominally supports (and handled badly).
* **Safe Rust:** yes.
* **Interaction with TYPECHECKER-DESIGN:** §1.10 covers interface *images*; it
  does not cover recompilation avoidance. The transferable rules are: (i) source
  text and its hash are read at most once per session, keyed by path with an
  invalidation era; (ii) resolving an import should *visit* (record the
  dependency) rather than *decode*, with decoding demand-driven — which is
  exactly what §1.10's `DefSlot::Undecoded` already enables. Write the second
  point into §1.10 explicitly: the win is not just lazy decoding, it is that the
  *validity check* must not recurse into decoding.

### A11. Fuse duplicated traversals in clause evaluation

* **Evidence:** `49ae5631` (`d479733cf4`) "deduplicate traversal of elims in
  clause-eval", `~/mikan/.../TypeChecking/Reduce.hs`, plus a new fused helper in
  `Utils/List.hs`. Author calls it "just a code style thing".
* **Magnitude:** none stated. Listed for completeness; low priority.
* **Bucket:** (a). **Safe Rust:** yes.
* **Interaction:** §4.3 (compiled clauses). Nothing to change.

---

## 2. Bucket (b) — wins that come from Mikan dropping or changing features

**These do not transfer.** For each I state what the *cost in Agda* actually is,
and — where one exists — the **transferable form**: a way to make the feature
cost nothing *when unused*, which is what ragda needs since it must keep the
feature for Agda parity.

### B1. Rewrite rules removed — and their cost is a lookup in the hottest loop

* **Evidence:** `3fe4b71b` (MR #68). Deletes `TypeChecking/Rewriting.hs`,
  `Rewriting/{Clause,Confluence,NonLinMatch,NonLinPattern}.hs`.
* **Why it makes Mikan faster.** In `~/agda/.../TypeChecking/Reduce.hs:727`,
  *every* `Def` reduction step does:
  ```haskell
  rewr <- getAllRewriteRulesForDefHead f
  ```
  and every `Var` application goes through `localRewritingOption >>= \case True
  -> reduceIApply (rewriteVarApp x es) es; False -> ...`. `RewriteRules` is then
  threaded through `reducePrimitive`/`reduceNormalE`/`appDefE_` as an extra
  argument and pattern-matched (`case (def, rewr) of`). Mikan deletes all of it:
  `~/mikan/.../Reduce.hs` `Var x es -> reduceIApply done es`, and
  `reduceNormalE ... mcc` with no `rewr`. The commit also notes dead-code
  detection was doing "a very conservative approximation of liveness, as rewrite
  rules made computing a more precise liveness graph extremely expensive".
* **Bucket:** (b), strictly. A speedup from not implementing something is not
  one we can take.
* **Transferable form:** make the check a null test on data already in hand.
  Store rewrite rules *inline in the `Definition`* (`rewrite_rules:
  Option<RewriteRulesId>`, or a flag bit in the already-loaded `Definition`), so
  the hot path is a discriminant test on a struct it has just read rather than a
  signature lookup. Plus one global "any rewrite rules anywhere in this
  signature?" bit, checked once, that short-circuits the `Var`-head path
  entirely. Also: keep `defMatchable :: Set QName` out of `Definition` when
  `--rewriting` is off (`TYPECHECKER-DESIGN.md` §7 already says this).
* **Suite impact:** ragda must pass Agda's `--rewriting` tests; Mikan has none.

### B2. Sized types removed — and `unlessSubtyping` disappears from meta assignment

* **Evidence:** `7e29add3`. Deletes 6 `SizedTypes*` modules,
  `Monad/SizedTypes.hs`.
* **Why it makes Mikan faster.** `~/agda/.../TypeChecking/Conversion.hs`
  guards *every* non-`CmpEq` meta assignment behind
  ```haskell
  unlessSubtyping cont = if cmp == CmpEq then cont else
    ifBlocked a (\_ _ -> fallback) $ \_ a -> caseMaybeM (isSizeType a) cont (\_ -> fallback)
  ```
  i.e. a *blocking* check plus `isSizeType` (which reduces) before
  `assign dir x us v`. Mikan's `Conversion.hs` is simply `(MetaV x us, _) ->
  assign dir x us v \`orelse\` fallback`. Likewise `compareTerm'` upstream does
  `propIrr <- isPropEnabled; isSize <- isJust <$> isSizeType a'` before the
  `isProp` dispatch; Mikan does `_ | isProp s -> compareIrrelevant a' m n`.
* **Bucket:** (b).
* **Transferable form:** the lesson generalises even though the feature does
  not — **no reducing or blocking query on the meta-assignment fast path.**
  `isSizeType` can be answered from a precomputed bit on the `Definition` of the
  type's head (or a single `Option<QName>` for `Size`, compared by id), and
  `isPropEnabled` is a pragma flag that should live in an already-loaded options
  word, not behind a monadic lookup. Structure `compare_term` so that when
  sized types are off the check is one branch on a `u32` flag.

### B3. Modalities removed — `ArgInfo` shrinks from 5 fields to 3

* **Evidence:** `8c1df482` + `1f767552`.
  `~/mikan/src/full/Mikan/Syntax/Common.hs:753-757` (`Hiding`, `Origin`,
  `FreeVariables`) vs `~/agda/src/full/Agda/Syntax/Common.hs:2638-2646`
  (+ `Modality`, + `Annotation`). Deletes `TypeChecking/Modalities.hs`,
  `Monad/Modality.hs`, `Lock.hs`.
* **Why it makes Mikan faster.** Two distinct effects, and only one is
  representation: (i) `ArgInfo` is smaller, so `Arg`/`Dom` are smaller; (ii)
  *many* hot paths lose a relevance test. Concretely
  `~/agda/.../Reduce.hs` had `reduce' a = case getRelevance a of Irrelevant{}
  -> return a; _ -> traverse reduce' a` — Mikan is just `reduce' = traverse
  reduce'`; `Conversion.hs` loses `areVars (Apply u) v | isIrrelevant u` and
  `convError`'s `viewTC eRelevance` check; `Reduce.hs`'s `reduceNat` loses
  `&& isRelevant a`.
* **Bucket:** (b). Effect (ii) in particular is *not* available to us — those
  tests implement irrelevance, and Agda's suite tests it.
* **Transferable form:** effect (i) is already neutralised by
  `TYPECHECKER-DESIGN.md` §1.9 — `ArgInfo` is interned to a 4-byte `ArgInfoId`,
  so the dialect costs nothing in the node. **§7's table already says exactly
  this and it is correct.** For effect (ii), keep `Relevance`/`Quantity` in the
  interned `ArgInfo` payload so `is_irrelevant(id)` is a table lookup on a
  small, cache-resident table rather than a pointer chase — and pre-extract the
  common predicates into bits of the `ArgInfoId`'s payload record.

### B4. `isPropM` → syntactic `isPropish` in `Def` reduction

* **Evidence:** `~/mikan/.../TypeChecking/Reduce.hs:686,720-724`:
  ```haskell
  -- determines whether the 'ultimate codomain' of the sort is
  -- irrelevant, to skip unfoldings without isPropM.
  isPropish s = isProp s || case s of
    PiSort _ _ a -> isPropish (unAbs a)
    FunSort _ a  -> isPropish a
    _            -> False
  ```
  replacing `~/agda/.../Reduce.hs:729`: `prp <- runBlocked $ isPropM $ defType info`.
* **Why it matters.** Upstream runs a *reducing, blockable* sort computation on
  every `Def` unfolding decision. Mikan replaces it with a pure syntactic walk.
* **Bucket:** **(b)/(a) hybrid, and entangled with behaviour** — `isPropish` is
  an under-approximation of `isPropM`, so there exist terms Agda refuses to
  unfold and Mikan unfolds (or vice versa). It is only sound for Mikan because
  irrelevance/modalities are gone.
* **Transferable form:** compute the "ultimate codomain is `Prop`" bit **once,
  when the `Definition` is created**, and store it. That gets the speed with
  Agda's semantics, because the expensive `isPropM` runs once per definition
  rather than once per unfolding. **This is a genuinely new idea for ragda and
  it is cheap.** It fits `TYPECHECKER-DESIGN.md` §4.4 (`AllowedReductions`):
  precomputed per-`Definition` reduction-eligibility bits.

### B5. Coinduction, cumulativity, backends, `STATIC`/`MEASURE`, `--syntactic-equality=N`

* **Evidence:** `f9932d43` (musical coinduction), `dfec3118` (`--cumulativity`),
  `8744249b`+`23adb4b2` (GHC/JS backends, `FOREIGN`/`COMPILE`),
  `353b8a06`/`2370dbbe` (`STATIC`, `MEASURE`), `0ebab2b5`
  (`--syntactic-equality={N}`, `--no-syntactic-equality`).
* **Bucket:** (b). Backend removal costs *zero* type-checking time (it is
  post-hoc), so do not credit it. `--cumulativity` removal does remove
  subtyping from conversion (see B2's `unlessSubtyping`), which is real.
* **Note on `--syntactic-equality=N`:** removing the fuel mechanism removes a
  `syntacticEqualityFuelRemains` check and a `localTC decreaseFuel` per failed
  comparison — a small win — but the fuel existed to *cap* pathological syneq
  cost. Mikan judged the flags "buggy, essentially untested, and seemingly never
  used". ragda needs the flags for Agda parity; implement the fuel as a plain
  counter field, not a `TCEnv` lens + `localTC`.

### B6. `cycle rule` deleted from the LHS unifier; `DefP` matching deleted from clause evaluation

* **Evidence:** `41f8fd93` (cycle rule, breaking), `f71f4b8d` (`DefP`).
* **Bucket:** (b), **behavioural** — `41f8fd93` is flagged `(**BREAKING**)` in
  the changelog; `f71f4b8d` changes which clause is taken (upstream issue 8700).
  Both are documented divergences in `MIKAN-DIVERGENCE.md`. Not perf-motivated
  and not available to us; listed so nobody mistakes them for optimisations.
* `51e07f78` "expand argument lists in clause-based matching" is the opposite
  of an optimisation: it makes clause matching *do more work* (padding argument
  lists with fresh variables, and strengthening them back down when the clause
  is rejected) in order to take under-saturated clauses. It is a
  behaviour/correctness change with a likely *cost*. Do not port it as a perf
  item; it belongs to the dialect flag.

---

## 3. Bucket (c) — Haskell-specific, or free in Rust

None of these require action beyond "do not re-derive them". They are listed
because they are the majority of commits with `perf:` in the subject, and
someone reading the log without this section will overweight them.

| Item | Commit | Stated magnitude | Rust status |
|---|---|---|---|
| Unboxed `SynEqM` → `SynEqA# :: ReduceEnv -> Int# -> (# a, a, Int# #)` | `bd3ee74f` (`040eeece60`), `SyntacticEquality.hs:76-100` | **"~2 GB off total allocations building cubical, ~500 MB off a 1lab build"** | **Free.** A Rust `fn(&ReduceEnv, ...) -> (T, T, bool)` returns by value with no boxing. The 2 GB is GHC thunk/box allocation ragda never incurs. |
| Specialise `SynEq Elims` | `5441aa03` (`ea98b80350`) | "~3 s on a full build of cubical, ~500 MB fewer allocations" | Free (monomorphisation). |
| Pull `synEq'` out of the `SynEq` class (1-field dictionary → no indirection) | `836e3c9e` (`f9e6201828`) | "~2 s on cubical" | Free (static dispatch). |
| `checkSyntacticEquality` `INLINE` | `195d8fcf` (`db0d18d0d0`) | "~1 s on cubical, ~1% off max RSS" | Free-ish (`#[inline]`). |
| `synEq'` in lambda bodies | `221032d7` (`7e13839906`) | "~1% on cubical, a wash for 1lab" | N/A. |
| Fix over-eager strict list `SynEq` instance from #8473 | `04c7d2db` (`37326b13ff`) | regression fix | N/A — and a *warning*: the commit records that a "short-circuit on length mismatch" variant measured **slower** on 1lab. Do not assume the length check is free. |
| Levity-polymorphic `ExpandCase` | `41acf425` | enabler for the above | N/A. |
| Strict reader/state/writer/endo `Utils/Strict*` | `373a4280`, `41acf425` | — | Free. |
| Remove "lazy" `TCState` setters; `modifyTCLens` → `modifyingTC` | `6d5a65cc`, `b643fbe1` | — | Free (no thunks). |
| Build with kmett `lens` (deletes 203 lines of `Utils/Lens.hs`) | `09c57ff6` | — | N/A. |
| `literateMd` → hand-rolled zero-copy unboxed mangler | `6a3fa8fb` (`1664e2dc14`) | *"completely eliminates `literateMd` from the flamegraph"* | Mostly free; the *algorithmic* content (don't build an intermediate layer list) is worth keeping in mind for the literate-mode front end. |
| Happy `--strict` mode, `Text` through the lexer | `d2592d2f` | — | N/A (see A8 for the transferable part). |
| `newArgsMetaCtx` no longer builds a `Pi` type to discard the sorts | `917e7a8a` (`d77a0e73e3`) | *"100 MB of allocations across the 1lab and time savings get lost in the noise"* | Small (a); listed here because the stated magnitude is negligible. |

---

## 4. Performance wins entangled with behavioural divergence

ragda must pass **both** suites (4827 Agda cases, 3716 Mikan cases), so where
behaviour genuinely differs both paths must be selectable. These are the items
where a speed decision and a behaviour decision are the same decision — flagged
so they are not silently resolved in one direction by whoever implements them.

| # | Win | Entangled behaviour | How to keep both |
|---|---|---|---|
| A6 | Copy trimming (~11% on 1lab) | Display forms for trimmed copies are not generated, changing goal and error text. Mikan updated `test/Interaction/Impossible.out` and `Issue2447e.out`. | Mikan's own guards are the answer: disable trimming in modules with interaction points and in the main module. Make trimming a runtime flag so the Agda golden suite runs with it off and the Mikan suite with it on. |
| B4 | `isPropM` → `isPropish` in `Def` unfolding | Under-approximates; changes *which definitions unfold*, therefore changes conversion results and error text. | Take the transferable form (precompute the exact `isPropM` answer per `Definition`), which is fast *and* Agda-correct. Do not port `isPropish`. |
| B2 | `unlessSubtyping` removal from meta assignment | Only sound because `--cumulativity` and sized types are gone. | Flag-gated: with both off, the branch is a flag test. |
| B6 | Cycle rule, `DefP` clause matching, under-saturated clause expansion | Documented breaking changes; `51e07f78` likely *costs* time | Dialect flag, not a perf item. |
| A10 | Skipping per-worker recompilation avoidance | Gives up mid-run source mutation detection | Keep the read/hash cache (pure win); make the "trust the visit" contract the default and the strict revalidation a flag. |
| §0 | `--parallel` | Import errors and warning attribution differ between sequential and parallel modes (`8a5a4da3` "parallel: report errors from every import", `d40f8ffa` "prevent workers ending w/ error-warnings") | Mikan needed 4 follow-up commits to make parallel and sequential agree on diagnostics. Expect the same; do not treat `-j` as diagnostically transparent. |

---

## 5. Practices worth copying (not optimisations, but how they found them)

1. **A performance-regression test suite with a hard heap ceiling.**
   `~/mikan/test/Perf/Tests.hs:20` runs its cases with `+RTS -M32M -RTS`;
   `test/Succeed/OccursCheckInstantiate.flags` is `+RTS -M64M -RTS`. A test that
   fails when a quadratic returns is worth more than a benchmark nobody reads.
   ragda's equivalent is a memory-limit harness per case. **Note also that these
   7 `Perf/` files are Mikan-only test cases ragda must pass** — see
   `MIKAN-DIVERGENCE.md:675`.
2. **A microbenchmark suite for the utility layer.** `690a0997` +
   `e76f186b`: `~/mikan/src/microbench/` benchmarks `VarSet`, `List`, `List1`,
   `HashSet/Ordered`. This is what let them justify A7 and the `VarSet`
   representation with numbers. Rust: `criterion` on the same structures.
3. **Bench points where you suspect cost, before optimising.** `599a60d7` adds
   a `Bench` point for `metaOccurs` specifically. `TYPECHECKER-DESIGN.md` §6.2
   already specifies a phase breakdown; add occurs-checking, `applySection`, and
   checkpoint pushes as named counters.
4. **Eventlog / trace markers per file load.** `29f18823` + `abbfc913`,
   `~/mikan/src/full/Mikan/Utils/Trace.hs`. §7 already says "the Rust
   equivalent is `tracing` spans"; agreed.
5. **Quarantine, don't delete, tests that regress.** `0a93e2d6` "chore:
   quarantine tests with perf regressions".

---

## 6. Prioritised action list

| # | Item | Bucket | Stated magnitude | Safe Rust | TYPECHECKER-DESIGN status |
|---|---|---|---|---|---|
| 1 | A1 one checkpoint per telescope; don't `fmap applySubst` the checkpoint map | a | **8% of 1lab** (324.9 s → 298.2 s) | yes | **GAP — add to §2** |
| 2 | A6 copy trimming | a | **~33 s / ~11% of 1lab** | yes | **NEW — add to §5 build order** |
| 3 | A2 accumulate parallel substitutions in `piApply`/`piApplyM`/`teleApply` | a | part of 8% + part of 2% | yes | complementary to §1.7; **state the rule** |
| 4 | A5 `Teletype` for meta types (kills quadratic `piSort`) | a | asymptotic only | yes | **NEW — add to §3.1** |
| 5 | A9 no `instantiateFull` in pruning; precise `ForceNotFree` | a | fixes a quadratic | yes | **NEW — add to §3.5** |
| 6 | B4-transferable: precompute `isPropM` per `Definition` | a (from b) | — | yes | **NEW — fits §4.4** |
| 7 | A4 `O(1)` telescope size; length-first `Eq` | a | part of 2% | yes | free if `Telescope` is a slice; **record as a constraint** |
| 8 | A3 `lookupS` weakening fusion | a | asymptotic | yes | **already planned (§1.12)** |
| 9 | A7 one ordered index-set per interned byte-string table | a | — | yes (`IndexSet`) | refines §1.10/§1.12 |
| 10 | A10 source read/hash cache; visit-not-decode on import | a (+b caveat) | "massive" for `-j` | yes | extends §1.10 |
| 11 | B1/B2-transferable: rewrite rules and sized types inline in `Definition`, flag-gated, zero cost when unused | b→a | — | yes | §7 covers `defMatchable`; extend to the reduce/conversion fast paths |
| 12 | A8-transferable: interned `ArgName`/`RawName`; never answer membership by building a map | a | 7 s from one call site | yes | extends §1.9 |
| 13 | A11 fuse clause-eval elim traversals | a | none stated | yes | §4.3, no change |
| 14 | §5 practices: heap-capped perf suite, microbenches, named counters | — | — | yes | extends §6.2 |

---

## 7. Honest attribution accounting

**What I can attribute to a specific Mikan-only cause, with a number Mikan
itself states**, all on a clean sequential 1lab build:

| Cause | Stated | Share of a ~325 s baseline |
|---|---|---|
| A1+A2 fused telescope traversals (`c731dd51`) | 324.954 s → 298.190 s | **8.2%** |
| A6 copy trimming (`9141c2fe`) | "33 seconds [...] on top of" the above | **~11%** |
| A4+A2 telescope size + `piApply` fusion (`762870af`) | "another 2% (7 s)" | **2%** |
| A8 `isNameInScope` (`d2592d2f`) | "7 seconds (!!)" | **~2%** |
| Syneq series (`5441aa03`+`836e3c9e`+`195d8fcf`) | "~3 s", "~2 s", "~1 s" on *cubical* | **~2% of cubical**, not 1lab |

Summing the 1lab-denominated items gives roughly **20-25%** of a clean 1lab
build accounted for by five identified commits. Allocation-side: `bd3ee74f`
alone claims 2 GB (cubical) / 500 MB (1lab) of total allocations, plus ~500 MB
from `5441aa03` and ~100 MB from `917e7a8a`.

**What I could not determine:**

1. **The total.** There is no published Mikan-vs-Agda end-to-end measurement
   anywhere in `~/mikan` — no README claim, no CHANGELOG claim, no benchmark
   results file. `~/mikan/benchmark/` is upstream Agda's benchmark suite,
   unchanged in content. The premise "Mikan is already faster than Agda" is
   consistent with everything I found but **I cannot independently size it**,
   and `docs/BASELINE.md`/`BASELINE-LARGE.md` measure only Agda. Establishing
   the delta would need a Mikan build and a run — which I did not do (the
   constraints forbid large-library runs, and that is the only input where the
   difference would be visible).
2. **How much comes from feature removal.** B1-B5 remove work from the hottest
   loops — a `getAllRewriteRulesForDefHead` per `Def` unfold, an `isSizeType`
   per subtyping meta assignment, a `getRelevance` test per `Arg` reduce, a
   `runBlocked . isPropM` per unfolding decision. **Not one of these has a
   number attached**, and none of the removal commits is framed as a
   performance commit. This is the largest unquantified block and it is
   *precisely* the block that does not transfer. It is entirely possible that
   feature removal is a bigger share of Mikan's advantage than all the `perf:`
   commits combined; I have no evidence either way. Anyone tempted to infer
   "ragda can be as fast as Mikan while keeping Agda parity" should treat that
   as unproven.
3. **Whether the allocation reductions translate to wall-clock.** The syneq
   series' headline numbers are *allocations*, and GHC allocation reduction buys
   GC time that ragda does not spend in the first place. Their wall-clock
   components (1-3 s each on cubical) are small.
4. **Cache/branch-level effects of the `ArgInfo` shrink (B3).** Smaller `Arg`
   and `Dom` mean better locality throughout, which is exactly the sort of win
   that does not show in any single commit's measurement. §1.9's interning makes
   it moot for ragda's node array, but not for the side tables.
5. **`-j` interaction.** All of Mikan's quoted figures are "clean sequential"
   except the `-j` commits. Since `-j` is upstream's and gives ~3x, the
   *practical* Mikan-vs-Agda gap on a library build is whatever the ~20-25%
   sequential gap becomes after both run in parallel — likely less, since A1/A2
   savings are per-module and parallelise identically.

**One thing Mikan's evidence suggests ragda's current design gets wrong:**
`TYPECHECKER-DESIGN.md` uses "checkpoint" for the undo journal and treats
Agda's `CheckpointId`/`eCheckpoints` as a mere handle. They are different
objects, and the second one contains an `O(binders × live checkpoints)`
substitution-application loop that is the largest measured Mikan-only win in the
whole fork. The design needs a section on context checkpointing, and the answer
is *not* the undo journal.

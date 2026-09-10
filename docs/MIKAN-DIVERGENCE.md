# How Mikan diverges from Agda

**Purpose.** This document is the evidence base for the decision to port *one*
Rust core rather than two. It answers: what exactly is shared between Agda and
Mikan, what is not, which of the differences are semantic (they change what
typechecks or what is printed), and where the dialect switch should live.

**Reproduce it** with `scripts/diff-dialects.sh` (see §2.1).

## 0. Measurement basis

Both reference checkouts move under you — they were both updated by an
upstream pull in the middle of this analysis. Every number below is pinned to:

| | commit | date |
|---|---|---|
| Agda | `0140ddcb52` "Add `--constraint='zlib +bundled-c-zlib`" | 2026-09-10 |
| Mikan | `3cfbd4e8ee` "style: use (:@) consistently in Rules.Cubical" | 2026-09-10 |
| **fork point** (`git merge-base`) | `a96a39205d` "Fix #8521 by remembering PossiblyProjectionPattern in DotP parsing" | 2026-04-19 |

The two repositories are separate clones with no shared object store, but their
histories *do* share 24 047 commits. To get authoritative cross-repo diffs I
built a scratch clone of `~/agda` and fetched `~/mikan` into it as a second
remote (neither reference repo was modified). In that joint repo:

```
git rev-list --count a96a39205d..mikan/main   ->  273   # Mikan's own work
git rev-list --count a96a39205d..origin/master ->  161   # upstream Agda drift
```

So **Mikan = Agda@`a96a39205d` + 273 commits**, and Agda has moved on 161
commits since. Two consequences:

1. Mikan is a *live* fork (first rebranding commit `55c3be6c25`, 2026‑04‑20),
   not a snapshot. Any dialect abstraction has to survive Mikan continuing to
   move.
2. A naive HEAD-vs-HEAD diff conflates *dialect divergence* with *ordinary
   version skew*. Both are reported below; the skew is about 8 % of the total.

Sizes (`.hs`, `.hs-boot`, `.x`, `.y` under `src/full/`):

| | files | lines |
|---|---|---|
| Agda `src/full/Agda/` | 485 | 178 241 |
| Mikan `src/full/Mikan/` | 447 | 154 504 |

## 1. Module-level correspondence

Mikan renames the `Agda.*` module prefix to `Mikan.*` and otherwise mirrors the
tree. Matching by path relative to `src/full/{Agda,Mikan}/`:

| | files | lines |
|---|---:|---:|
| present in **both** | **422** | — |
| **Agda only** | **63** | 15 481 |
| **Mikan only** | **25** | 4 909 |

### 1.1 Agda-only modules (63) — whole subsystems Mikan deleted

Grouped, with line counts:

| group | modules | lines | what it is |
|---|---:|---:|---|
| GHC (MAlonzo) backend | 10 | 3 228 | `Compiler/MAlonzo/*`, `Compiler/CallCompiler.hs` |
| JS backend | 4 | 1 599 | `Compiler/JS/*` |
| Treeless IR | 18 | 3 064 | `Compiler/ToTreeless.hs`, `Compiler/Treeless/*`, `Syntax/Treeless.hs` |
| sized types | 7 | 3 217 | `TypeChecking/SizedTypes*`, `TypeChecking/Monad/SizedTypes.hs` |
| rewrite rules | 6 | 2 560 | `TypeChecking/Rewriting*` (incl. `Confluence.hs` 965 lines) |
| modalities / locks | 3 | 501 | `TypeChecking/Modalities.hs`, `Monad/Modality.hs`, `Lock.hs` |
| musical coinduction | 2 | 200 | `TypeChecking/Rules/Builtin/Coinduction.hs{,-boot}` |
| interactive REPL | 1 | 358 | `Interaction/CommandLine.hs` |
| level solver | 1 | 71 | `TypeChecking/Level/Solve.hs` |
| utilities now unused | 10 | 676 | `Utils/{Bag,Cluster,Fail,IArray,IO,IO/Binary,IORef,IntSet/Infinite,Haskell/Syntax,Lens/Examples}` |
| moved, not deleted | 1 | 7 | `TypeChecking/Conversion/Errors.hs-boot` |
| **total** | **63** | **15 481** | |

Every one of these is a *clean seam*: the module either exists or it does not,
and nothing in Mikan imports it.

### 1.2 Mikan-only modules (25)

Only four carry genuinely new functionality; the rest are **refactors of shared
code** (Mikan split large modules and hoisted error rendering out of the
checker), which the Rust port would do anyway per `PORTING.md` rule 2.

New behaviour:

* `TypeChecking/Rules/WithApp.hs` (+`.hs-boot`, 363 lines) — with-application,
  a surface feature Agda does not have. See §3.16.

* `Termination/Masking.hs` (280 lines) — typed pattern masking; `maskNonDataArgs`
  at `Termination/Masking.hs:254`. See §3.10.
* `Utils/Trace.hs` (171) — eventlog / `traceMarker#` instrumentation (perf tooling).
* `Utils/CallStack/Exception.hs` (25) — strips GHC 9.10 call stacks from `IOException`.

Refactor-only (Agda has the same code, elsewhere):

* `Syntax/Internal/{Term,Dom,Telescope,Clause}.hs` (1 587 lines) — Mikan split
  `Syntax/Internal.hs` (commit `09bcfc3446`). This is why `Syntax/Internal.hs`
  shows 1 227 changed lines: most of it moved, it did not change.
* Error-rendering modules hoisted out of the checkers: `Interaction/Errors.hs`,
  `Syntax/Scope/Errors.hs`, `TypeChecking/Coverage/Errors.hs`,
  `TypeChecking/InstanceArguments/Errors.hs`, `TypeChecking/Unquote/Errors.hs`,
  `TypeChecking/Errors/Deferred.hs`, `TypeChecking/Monad/Diagnostic.hs`.
* `TypeChecking/Rules/Cubical.hs` (250) — cubical rules extracted from
  `TypeChecking/Rules/*`.
* `Utils/{HashSet/Ordered,IntVar,ShortText,Text}.hs`, `Syntax/Scope/Trimming.hs`,
  `Interaction/ReadFile.hs` — performance/plumbing.

### 1.3 `Packaging/` — the premise in the brief is wrong

`src/full/Mikan/Packaging/` **does have an Agda counterpart**:
`src/full/Agda/Packaging/{Config,Database,Monad,Types}.hs` exists in Agda too,
is exactly 321 lines in both, and is **byte-identical after the prefix rename**
(`diff <(sed s/Mikan/Agda/g mikan/.../Database.hs) agda/.../Database.hs` is empty).

It is **dead code in both repos**:

* it is not listed in `Agda.cabal` or `Mikan.cabal` (`grep -c Packaging` → 0 in both);
* nothing imports `Agda.Packaging`/`Mikan.Packaging` anywhere in either tree;
* `src/full/Makefile:106` in Agda explicitly excludes it from linting:
  `ignore = $(shell find ./Agda/Compiler/JS ./Agda/Packaging -name '*.hs' ...)`;
* `git log --reverse -- src/full/Agda/Packaging` bottoms out at `9d910cf75d`
  (2010-02-03, "initial commit for cabal stuff") — an abandoned experiment at
  reading GHC package databases.

**Port recommendation: skip it entirely, in both dialects.** It is 321 lines of
2010-era Cabal package-DB reading with no callers.

## 2. Quantified diff of the 422 shared modules

### 2.1 The script

`scripts/diff-dialects.sh` normalises away the mechanical differences and diffs
what is left, in four cumulative tiers:

| tier | normalisation |
|---|---|
| 0 | none — raw byte diff |
| 1 | branding: `Mikan`/`mikan`/`MIKAN` → `Agda`/`agda`/`AGDA` |
| 2 | the `Set`→`Type` sort rename (mikan `a83929b912`, `6b39d3dfda`) — a fixed identifier list in `.hs`, and a symmetric `Type`→`Set` fold in Agda source and golden outputs |
| 3 | `ImportQualifiedPost`: Mikan builds with `-Werror=prepositive-qualified-module` (`1effe5604f`) so writes `import X qualified as Y`; fold to Agda's `import qualified X as Y` |
| 4 | code only: strip Haskell comments (keeping `{-# … #-}` pragmas), blank lines and redundant whitespace |

Files are bucketed by tier-4 changed lines: `identical` (0), `trivial` (1–10),
`moderate` (11–100), `substantial` (>100).

```
scripts/diff-dialects.sh -a <agda> -m <mikan> [-o OUT] [-t TIER] [-v] [--tests]
```

Note: run it against clean checkouts. Running against `~/agda` directly picks up
`test/**/_build/*.agdai` artifacts and, on this machine, a case-folded
`test/interaction` directory left behind by a git checkout on APFS, which
corrupts the test-suite comparison. All numbers here come from pristine
worktrees of the pinned SHAs.

### 2.2 Real output — sources, Agda HEAD vs Mikan HEAD

```
diff-dialects.sh  (mode=src, tier=4)

files in Agda             485
files in Mikan            447
in both                   422
Agda only                  63
Mikan only                 25

shared files by divergence bucket (tier 4):
  identical      139  (32.9%)
  trivial         80  (19.0%)
  moderate       123  (29.1%)
  substantial     80  (19.0%)

  changed lines, tier 0 (raw)      : 52803
  changed lines, tier 4 normalised : 26249

top 25 shared files by normalised divergence:
    1301  Syntax/Common.hs                          403  TypeChecking/Monad/Signature.hs
    1238  TypeChecking/Monad/Base.hs                382  TypeChecking/Rules/Application.hs
    1227  Syntax/Internal.hs                        352  TypeChecking/Rules/Term.hs
     760  TypeChecking/Errors.hs                    346  TypeChecking/Rules/Builtin.hs
     571  Interaction/Options/Base.hs               338  TypeChecking/Substitute.hs
     534  TypeChecking/Serialise/Instances/Errors.hs 327  TypeChecking/Positivity/OccurrenceAnalysis.hs
     492  TypeChecking/MetaVars/Occurs.hs           321  TypeChecking/Rules/Data.hs
     467  TypeChecking/MetaVars.hs                  310  Syntax/Concrete/Definitions.hs
     465  TypeChecking/Rules/LHS.hs                 301  Syntax/Internal/Pattern.hs
     456  Syntax/Translation/ConcreteToAbstract.hs  294  TypeChecking/Rules/LHS/Unify/LeftInverse.hs
     423  Termination/TermCheck.hs                  273  TypeChecking/SyntacticEquality.hs
     406  TypeChecking/Reduce.hs                    269  TypeChecking/Monad/Builtin.hs
     403  TypeChecking/Pretty/Warning.hs
```

### 2.3 What each normalisation tier buys

Measured on the same 422 shared modules (earlier run, same conclusion holds):

| tier | identical | changed lines |
|---|---:|---:|
| 0 raw | 0 (0 %) | 52 803 |
| 1 branding | 102 (24 %) | ~35 800 |
| 2 + sort rename | 103 (24 %) | ~35 700 |
| 3 + `ImportQualifiedPost` | 142 (34 %) | ~34 300 |
| 4 + comments/whitespace | 139–164 (33–39 %) | 26 249 |

**Half of the apparent divergence is mechanical.** Branding alone accounts for
~17 000 changed lines; comments and import style for another ~8 000. What is
left — 26 249 lines across 203 modules — is real code.

### 2.4 Isolating dialect divergence from version skew

Same script, baseline = the fork point `a96a39205d` instead of Agda HEAD:

```
in both        422        identical    144  (34.1%)
Agda only       63        trivial       88  (20.9%)
Mikan only      25        moderate     119  (28.2%)
                          substantial   71  (16.8%)
  changed lines, tier 4 normalised : 24137
```

So of the 26 249 changed lines, **24 137 (92 %) are Mikan's own work** and
~2 100 (8 %) are 161 commits of ordinary upstream Agda drift. The dialect
problem is essentially all of the problem.

### 2.5 How much of the shared tree needs to be dialect-aware

Of the 422 shared modules, **115 (27 %)** mention at least one Mikan-removed
feature in the Agda source:

| feature mentioned | shared modules |
|---|---:|
| modality / erasure / relevance / cohesion / polarity / lock | 55 |
| sized types | 50 |
| cumulativity / language modes / `Cubical` | 37 |
| backends / Treeless | 21 |
| rewriting | 20 |
| musical coinduction | 7 |

The other **219 modules (51.9 %: 139 identical + 80 trivial) can be ported once,
with no dialect awareness at all.**

## 3. The semantic divergences

Ordered roughly by how invasive each one is for a shared Rust core.
"Difficulty" is the cost of supporting both dialects from one core.

### 3.1 Modalities deleted — `ArgInfo` genuinely has a different shape ★ hardest

Commit `4a4011eec5` "Remove modalities" (+ `82bd06f86d`). This is the single
most invasive divergence: `ArgInfo` is embedded in `Arg`, `Dom`, every binder,
every application, every telescope entry.

```haskell
-- agda/src/full/Agda/Syntax/Common.hs:2638
data ArgInfo = ArgInfo
  { argInfoHiding        :: Hiding
  , argInfoModality      :: Modality      -- REMOVED in Mikan
  , argInfoOrigin        :: Origin
  , argInfoFreeVariables :: FreeVariables
  , argInfoAnnotation    :: Annotation    -- REMOVED in Mikan (locks/ticks)
  }

-- mikan/src/full/Mikan/Syntax/Common.hs:753
data ArgInfo = ArgInfo
  { argInfoHiding        :: Hiding
  , argInfoOrigin        :: Origin
  , argInfoFreeVariables :: FreeVariables
  }
```

`Modality` (agda `Syntax/Common.hs:620`) bundles `Relevance`, `Quantity`,
`Cohesion` and `PolarityModality`. Mikan deletes **all four**, plus
`Annotation`/`Lock`, plus every `Lens*` class, composition/addition monoid and
`UnderAddition`/`UnderComposition` wrapper — 1 977 of the 2 025 changed lines in
`Syntax/Common.hs`.

Irrelevance is **not** gone from Mikan; it is *re-based on sorts*.
`TypeChecking/Irrelevance.hs` survives but is about `isPropM`/`Prop`, not about
`Relevance` annotations. `Term.DontCare` survives. See §3.2.

Surface-syntax consequences (all in `Syntax/Concrete.hs` / `Syntax/Abstract.hs`):

* `Attribute` (mikan `Syntax/Concrete/Attribute.hs:33`) keeps only
  `TacticAttribute`; Agda has `RelevanceAttribute`, `QuantityAttribute`,
  `CohesionAttribute`, `PolarityAttribute`, `LockAttribute`, `RewriteAttribute`.
  So `@0`, `@ω`, `@erased`, `@irr`, `@♭`, `@++`, `@lock`, `@tick`, `@rew` are all
  rejected at attribute resolution.
* `C.Expr` loses `DoubleDot` and the lexer loses `SymDotDot` — the shape-irrelevance
  `..A` syntax no longer lexes at all.
* An `Erased` field is dropped from `C.Declaration`'s `DataSig`, `Data`,
  `RecordSig`, `Record`, `ModuleMacro`, `Module`, `SomeWhere`, and from
  `C.Expr.ExtendedLam`; `FunClause` loses its leading `ArgInfo`. Same in
  `A.Declaration` (`Section`, `Apply`, `DataSig`, `RecSig`, `LetApply`,
  `LetPatBind`, `ExtendedLam`) and `A.Axiom` takes an `Origin` where Agda takes
  an `ArgInfo`. `A.Primitive` takes `Type`, not `Arg Type`.
* `ConHead.conFields :: [QName]` in Mikan vs `[Arg QName]` in Agda.
* `Syntax/Internal.Dom` keeps its shape (the `DomInfo` split is upstream Agda).

Error/warning surface: 50 `TypeError` constructors and 22 `Warning`
constructors vanish, most of them modality-related (`UnusableAtModality`,
`VariableIsErased`, `QuantityMismatch`, `RelevanceMismatch`,
`SplitOnUnusableCohesion`, `WrongQuantityInLambda`, `FixingRelevance`, …).

**Difficulty: high.** This is not a front-end-only change; `Modality` is read by
the conversion checker, the coverage checker, the LHS unifier, the free-variable
analysis (`FreeEnv.feModality`, `VarOcc.varModality`), the meta machinery
(`MetaInfo.miModality`, `RemoteMetaVariable.rmvModality`), the reader environment
(`TCEnv.envModalEnv`, dropped in Mikan), `CheckInternal.Action.modalityAction`,
`ConstructorData.{_conErased,_conErasure}`, `FunctionFlag.FunErasure` and
serialisation.

### 3.2 Sorts: `SizeUniv`/`LockUniv` out, `CofUniv` in ★ genuinely bidirectional

```haskell
-- agda/src/full/Agda/Syntax/Internal.hs:486        -- mikan/src/full/Mikan/Syntax/Internal/Term.hs:304
data Sort' t                                        data Sort' t
  = Univ Univ (Level' t)                              = Univ Univ (Level' t)
  | Inf Univ !Integer                                 | Inf Univ !Integer
  | SizeUniv        -- gone                           | LevelUniv
  | LockUniv        -- gone                           | IntervalUniv
  | LevelUniv                                         | CofUniv          -- NEW
  | IntervalUniv                                      | PiSort … | FunSort … | UnivSort …
  | PiSort … | FunSort … | UnivSort …                 | MetaS … | DefS … | DummyS String
  | MetaS … | DefS … | DummyS String
```

`CofUniv` (mikan `Syntax/Internal/Term.hs:316`, commit `a87a75c045` "fix: put
IsOne in an irrelevant sort") is *a definitionally-irrelevant small non-fibrant
sort inhabited by the `IsOne` predicate*, and `isProp CofUniv = True`. In Agda,
`IsOne` lives in a strict `SSet`-flavoured sort and is not definitionally
irrelevant. **This changes what typechecks**: it restores "only throw weak errors
under `DontCare`" in the occurs check, which makes `test/Succeed/Issue4152Eta.agda`,
`OccursCheckIsOne.agda` and `OccursCheckIsOneEta.agda` succeed in Mikan.

Note this is the one place where Mikan is *not* a subset of Agda: the union of
the two `Sort` types is Agda's plus `CofUniv`.

`BuiltinSort` correspondingly gains `SortCofUniv`; `BuiltinId` gains
`BuiltinCofUniv`.

**Difficulty: medium.** One extra enum variant plus a dialect-dependent
`is_prop` and a dialect-dependent sort for `primIsOne`.

### 3.3 The `Set` → `Type` sort rename

Commits `a83929b912` (rename) and `6b39d3dfda` (re-add `Set` as a deprecated
alias). This is the *cheapest* semantic divergence and the *widest* textual one.

What actually changed on the Haskell side is tiny:

* `showUniv UType = "Type"` (mikan `Syntax/Internal/Univ.hs:101`) vs `"Set"`
  (agda `Syntax/Internal/Univ.hs:99`).
* Builtin identifiers renamed: `BuiltinSet`→`BuiltinType`,
  `BuiltinSetOmega`→`BuiltinTypeOmega` (string `"SETOMEGA"`→`"TYPEOMEGA"`),
  `BuiltinAgdaSortSet`→`BuiltinAgdaSortType` (`"AGDASORTSET"`→`"AGDASORTTYPE"`).
  `Syntax/Reflected.Sort` renames `SetS`→`TypeS`.
* The implicit prelude becomes `open import Agda.Primitive using (Type; Prop)`.
* `Set` is re-exported from `Agda.Primitive` as an alias with a
  `WARNING_ON_USAGE`, and the warning logic in `TypeChecking/Warnings.hs` was
  changed to fire only when the *same concrete name* is used, so `Type` does not
  warn. Suffixes (`Set₁`) keep working because it is an alias, not a copy.

**`Set`/`Type` is not a lexer keyword in either dialect** — the lexer diff
between the two is 8 lines and mentions neither. It is a library-level name.

Textually it is enormous: it is the single largest source of test-suite diffs
(§4) and it shifts every source column after a `Set` by one character.

**Difficulty: trivial.** One `&'static str` in the pretty-printer, one builtin
name table, one prelude import list.

### 3.4 Sized types removed

Commits `2847e68c15`, `46444bc458`. 7 modules / 3 202 lines deleted.
`Sort.SizeUniv` gone, `CompareAs.AsSizes` gone,
`UnifyStep.StripSizeSuc` gone, `TerEnv` loses `terSizeSuc`, `terUseSizeLt`,
`_terSizeDepth`, `terUsableVars`, `terSharp`, `terMaskArgs`.
`Interaction/Base.OutputConstraint` loses `SizeLtSat`.
Builtins `BuiltinSize`, `BuiltinSizeLt`, `BuiltinSizeSuc`, `BuiltinSizeInf`,
`BuiltinSizeMax`, `BuiltinSizeUniv` deleted.
`--sized-types` is a hard error; `--no-sized-types` is accepted and ignored.

**Difficulty: low.** Pure deletion with a clean seam. One core-type change
(`Sort`), the rest is module-level.

### 3.5 Rewrite rules removed

Commit `fed26adc57` "Remove global and local rewrite rules (#68)". 6 modules /
2 560 lines. `Signature._sigRewriteRules` gone, `Builtin.BuiltinRewriteRelations`
gone, `Reduce/Fast.CompactDef.cdefRewriteRules` gone, `Call.CheckConfluence` gone,
`OtherAspect.ConfluenceProblem` (highlighting) gone.
Surface: `RewritePragma` removed from `C.Pragma` and `A.Pragma`; the lexer drops
the `REWRITE` pragma keyword and `Tokens.Keyword` drops `KwREWRITE`; the
`@rew` attribute is gone. `--rewriting`, `--local-rewriting`,
`--confluence-check`, `--local-confluence-check` are hard errors.

Note Mikan *inherited* upstream Agda's local rewrite rules (`9340ecafb6`,
`a47349c4e7`) at the fork point and then deleted both kinds together.

**Difficulty: low.** The reducer needs a `if dialect has rewriting` branch on the
`Def` case; everything else is module-level.

### 3.6 Compiler backends and the Treeless IR removed

Commits `675a7e5cba` (codegen compilers), `8baf815f9a` (FOREIGN/COMPILE for
JS/GHC), `671ab2c58b` (`--compile-dir`). 30 modules / 7 171 lines.

```haskell
-- mikan/src/full/Mikan/Compiler/Builtin.hs:15
builtinBackends = [ dotBackend, htmlBackend, latexBackend ]
-- agda:            [ ghcBackend, jsBackend, dotBackend, htmlBackend, latexBackend ]
```

`Compiler/Backend.hs` and `Compiler/Backend/Base.hs` survive — Mikan keeps the
backend *interface* for the three highlighting backends. `FunctionData._funTreeless`
and `FunctionFlag.FunStatic` are gone; `CompactDefn.CErase`, `ControlStack.EraseK`
gone; `Literal.LitWord64` and the `PrimWord64*`/`PrimFloatToWord64*` primitives
gone (`bcf0c7ccb5` "chore: remove word64"); `BuiltinIO` gone (`8f6e75083f`).

**`COMPILE` and `FOREIGN` still lex and parse.** `C.Pragma.CompilePragma` and
`ForeignPragma` are still in Mikan's concrete syntax and
`ConcreteToAbstract.hs:3024,3026` still processes them; they simply fail at
backend lookup because no `ghc`/`js` backend is registered. `STATIC` is gone
entirely (`KwSTATIC`, `C.StaticPragma`, `A.StaticPragma`, `FunStatic`).

**Difficulty: low**, and the port should probably not implement backends at all
in the first pass.

### 3.7 Musical coinduction removed

Commits `21e387d196`, `789d997023`, `3c57b062a9`, `175de6e0ce`, `ff894c0770`.
Builtins `BuiltinInf`, `BuiltinSharp`, `BuiltinFlat` gone with their
`Rules/Builtin/Coinduction.hs`. `Termination/Order.Mat` (the matrix order used
for guardedness bookkeeping) is gone. `TerminationError.termErrGuardednessHelps`
gone. `--guardedness` is accepted-and-ignored, `--no-guardedness` is a hard error
(commit `103d62c7d0`).

**Difficulty: low.**

### 3.8 Cumulativity and the language modes

Commits `a313749481` (`--cumulativity`), `4ce2507cc3` ("remove language mode
options"). `Syntax/Common` loses `data Language = WithoutK | WithK | Cubical Cubical`
and `data Cubical = CWithoutGlue | CErased | CFull`; `Definition.defLanguage` is
gone; `SigError.SigCubicalNotErasure` gone; `Mimer/Types.SearchOptions.searchBuiltinFlat`
gone.

**Mikan hard-wires one language: De Morgan cubical, without-K, non-cumulative,
universe-polymorphic, no `--type-in-type`, no `--omega-in-omega`.**
`--cubical`, `--cubical-compatible`, `--without-K`, `--two-level`,
`--guardedness`, `--no-cumulativity`, `--universe-polymorphism`,
`--no-type-in-type`, `--no-omega-in-omega` are all accepted-and-ignored;
`--with-K` is a hard error ("because Mikan only supports cubical type theory").

**Difficulty: low as a flag, but it changes defaults everywhere.** A single
Rust core must know that in the Mikan dialect certain `PragmaOptions` fields are
*constants*, not settings — and the checker paths that branch on them collapse.

### 3.9 The option surface, and Mikan's own divergence taxonomy

This is the most useful artefact in the whole fork: Mikan has already written
down its divergences as data.

* `PragmaOptions` — Agda 73 fields (`Interaction/Options/Types.hs:106`),
  Mikan 49 (`:102`). **24 removed, 0 added:** `_optCohesion`, `_optConfluenceCheck`,
  `_optCubical`, `_optCubicalCompatible`, `_optCumulativity`,
  `_optEraseRecordParameters`, `_optErasedMatches`, `_optErasure`,
  `_optExperimentalIrrelevance`, `_optFlatSplit`, `_optForcedArgumentRecursion`,
  `_optGuarded`, `_optGuardedness`, `_optInjectiveTypeConstructors`,
  `_optIrrelevantProjections`, `_optLargeIndices`, `_optOmegaInOmega`,
  `_optPolarity`, `_optRewriting`, `_optSizedTypes`, `_optTwoLevel`,
  `_optUniverseCheck`, `_optUniversePolymorphism`, `_optWithoutK`.
* `CommandLineOptions` — Agda 33, Mikan 31: removed `optCompileDir`,
  `optInteractive`, `optPrintAgdaAppDir`, `optPrintAgdaDataDir`, `optProgramName`;
  added `optOverrideDefaultsFile`, `optPrintAppDir`, `optPrintDataDir`.
* `deadPragmaOptions` (mikan `Interaction/Options/Base.hs:1431`) partitions the
  dead flags into exactly two classes, and adds a new `OptionWarning` constructor
  `OptionRedundant`:
  * **25 hard errors** via `removedOption` (`:1516`), each with a Mikan-specific
    reason string: `--sized-types` "because Mikan does not support sized types",
    `--erasure` "because Mikan does not support erasure",
    `--irrelevant-projections` "because Mikan does not support irrelevant record
    fields", `--with-K` "because Mikan only supports cubical type theory", etc.
  * **26 accepted-and-warned no-ops** via `redundantOption` (`:1510`) — the
    negative forms whose behaviour is now the only behaviour.

**This table is the dialect switch, already written.** Port it verbatim as data.

New in Mikan: `--defaults-file` (`d9f1937ebd`) making the `defaults` file
overridable like `libraries`, plus `LibError.DefaultsFileNotFound`.
Removed in Mikan: the interactive REPL front end (`a0cc13dd15`;
`Main.FrontendType.FrontEndRepl` gone), `--compile-dir`, and (very recently,
`feaf89ed43`) `--syntactic-equality`.

### 3.10 Typed pattern masking (Mikan-only, changes what typechecks)

Commit `99bb36c1e1` "feat: typed pattern masking" (56 files), refined by
`deaf3ca0e5` (#115, forced data parameters), `88addd3f95` (parameters from their
own telescope) and `5fd3212d21` (#118 revision: forbid anything *containing* a
`DotP` subpattern, not just anything *being* one).

Core-type impact: `Pattern'` gains a constructor.

```haskell
-- mikan/src/full/Mikan/Syntax/Internal/Pattern.hs:79
  | MaskP (Pattern' x)
```

`Termination/Masking.hs:254 maskNonDataArgs :: Type -> [DeBruijnPattern] -> TerM [DeBruijnPattern]`
masks out pattern positions whose *type* makes structural descent unsound
(computed types, forced data parameters, boxes containing dot patterns), so the
termination checker cannot use them for descent. This **rejects programs Agda
accepts** — new failing tests: `test/Fail/MaskingComputedType.agda`,
`MaskingForcedBox.agda`, `MaskingForcedBoxRecord.agda`,
`Issue1023-MaskNonData.agda`, `MikanIssue115{,B..H}.agda`.

**Difficulty: medium.** One extra `Pattern` variant everywhere `Pattern` is
matched (Agda's core must at least ignore it), plus a dialect-gated pass in the
termination checker.

### 3.11 Positivity / occurrence analysis reworked

Mikan owns four behavioural changes on top of upstream Agda's occurrence-graph
rewrite (`b737b52ddc`, which is *upstream* and is in both):

* `21fcc92e44` **"make pattern matching strictly positive"** — matched arguments
  now get a `StrictPos` occurrence, not `Mixed`. The commit message is explicit
  that this "makes it possible to derive a contradiction from the assumption of a
  *strictly positive* witness of excluded middle". This **accepts data
  declarations Agda rejects** (`test/Succeed/Issue602-3.agda`).
* `0a47c001b4` always analyse functions mutual with data types.
* `c8cb2ce333` only use `ArgNode` within the declared arity.
* `fefba4a8f0` eta-expand data/record clauses before positivity checking;
  `acbeece384` extend occurrence analysis to sorts.

`OccursPath`/`Where` lose `UnderInf`, gain `InLevel`. `OccEnv` loses `inf`, gains
`analyseFunctions`, `topDef`. New Mikan-only failing tests `PositivelyFalse{,B}.agda`,
`PositivityFunctionBody.agda`, `PositivityMutualPrimitive.agda`,
`PositivityOpaque.agda`, `PositivityUnconfirmedReduction.agda`.

**Difficulty: medium.** The occurrence lattice itself is dialect-dependent.

### 3.12 `data` in `Propωᵢ` may have indices in `Typeωᵢ`

Commit `3fb336b50b`, 5 lines in `TypeChecking/Rules/Data.hs`. Moves
`test/Fail/Issue3437.agda` to `test/Succeed/`. Accepts programs Agda rejects.
Also `bbe74a9eb8` adds a `Call.CheckIndexSort` for a better message.

**Difficulty: trivial** (one comparison), **but it is a real typing rule change.**

### 3.13 LHS unifier: the cycle rule deleted

Commit `a1fe41ce41` "fix: delete the cycle rule from the LHS unifier".
`UnifyStep` loses the `Cycle` constructor and its five fields. This **rejects
unifications Agda accepts** (Mikan's changelog records it; regression tests
`0447b4f8aa` reference agda#8694/#8695).

Also `TypeChecking/Monad/Base.UnificationFailure` loses `UnifyUnusableModality`;
`SplitError` loses `ErasedDatatype`; `LHSState` gains `_lhsParamSub` from the
`checkParameters` rewrite (`514f3dfc4b` #72, `c89758f65f`, `0513ea707f`).

**Difficulty: medium** — the unifier's strategy list is dialect-dependent.

### 3.14 `where`-modules: `AnyWhere`/`SomeWhere` → `LocalWhere`/`NonLocalWhere`

```haskell
-- agda/Syntax/Concrete.hs:447,450        -- mikan/Syntax/Concrete.hs:445,448
  | AnyWhere Range decls                    | LocalWhere Range decls
  | SomeWhere Range Erased Name Access decls| NonLocalWhere Range Name Access decls
```

Not just a rename: `A.WhereDeclarations` changes from
`{whereAnywhere, whereDecls, whereModule}` to `{whereDecl, whereLocal}`, the
error `NamedWhereModuleInRefinedContext` becomes
`NonLocalWhereModuleInRefinedContext`, and `Call.CheckNamedWhere` becomes
`CheckNonLocalWhere`. Commits `688303b490`, `f6e15c1e49` ("stricter weakening
detection in `checkWhere`"), `63d0c5544d`, `0549d863fb` ("do not with-abstract in
module parameters"). Programs with `where` under `with` behave differently.

### 3.15 Display forms

Commits `de0111bdcf` (#29: reject `VarName`-headed `DISPLAY` LHSes — a new
*rejection*), `239fd27170` (support underscores in `DISPLAY` RHSes — a new
*acceptance*), `921f0a6f25`, `6993a951bd`, `a2b0cfeb0b`, `84aa2c6148`,
`0f415fe6d1`, `208ac8ca35` (a rewrite of display-form matching: implicit
insertion, outside-in spine inversion, always reconstruct the head term).
`test/Succeed/InvalidDisplayForm.warn` is one of the largest golden diffs (112 lines).

### 3.16 With-application (Mikan-only surface feature)

Commit `30b38b78d8` "feat: with-application", `TypeChecking/Rules/WithApp.hs`
(352 lines) + `Monad/Base.TypeCheckingProblem` gains `CheckWithApp`,
`CheckWithAppHead`; `Call` gains `CheckWithFunctionLet`. Agda's
`WithApplicationNotImplemented` error becomes a working feature. Tests:
`test/Fail/WithApp*.agda` (10 files), `test/Succeed/WithApp*.agda`.
This is **new syntax that Agda does not accept**.

### 3.17 Pragma scoping

Commit `a7d52e48cb` "fix: only allow pragmas in the same file" — `INLINE`,
`NOT_PROJECTION_LIKE`, `INJECTIVE_FOR_INFERENCE` etc. may no longer be attached
to imported names. New failing tests `InlineImport.agda`,
`NotProjImport.agda`, `InjectiveInferenceImport.agda`.

### 3.18 Smaller behavioural forks

* `9d6d39fa6c` don't solve concrete metas in abstract mode.
* `f4a6910745` allow record constructor references in patterns;
  `6c14df7937` always look up record constructors in the signature.
* `039534c5ab` copy trimming (`Scope.scopeIsCopy`, `ScopeCopyInfo.renTrimming`,
  `Syntax/Scope/Trimming.hs`) — changes what is in scope after a module copy.
* `2f7dce1579` stop at `DontCare` for dot-pattern termination.
* `55c8a33aa8`/`bbc95ebecf` double-check path boundaries and Kan operations
  under `--double-check`.
* `DoGeneralize` collapses `YesGeneralizeMeta`/`YesGeneralizeVar` into
  `YesGeneralize`; `NumGeneralizableArgs` loses `NoGeneralizableArgs`
  (`709779376a`).
* `TerminationCheck` loses `TerminationMeasure`; the `MEASURE` pragma
  (`KwMEASURE`) is gone (`e88afda0b4`); `DeclarationException.InvalidMeasureMutual`
  becomes `InvalidTerminationCheckMutual`.
* `Definition` loses `defLanguage` and `defMatchable`, gains `defMightContainMetas`.
* `Interface` loses `iDefinitionHashes`, `iUsedImportedDefs`.
* Split errors are re-namespaced under `SplitError.*` in the error-code table.

### 3.19 Non-semantic but structurally large

These will look like divergence in any diff but do not change behaviour. They
matter only because they inflate the numbers:

* Mikan builds with the kmett `lens` package (`241c3ae677`) instead of Agda's
  hand-rolled `Utils/Lens.hs`.
* `ImportQualifiedPost` everywhere (`a8a861c442`, `1effe5604f`).
* Mikan removed `MEASURE`/`STATIC`/`{-# MEASURE #-}` and various dead helpers
  (`fst3`/`snd3`/`thd3`, lazy `TCState` setters, `updateDefinition`).
* Mikan split `Syntax/Internal.hs` and hoisted error rendering into 8 new modules.
* Upstream-inherited perf work that is in *both* (`295c60c79c` "Make Agda go
  faster"): the `Dom'`/`DomInfo` split with a `Dom` pattern synonym, the
  `TCEnv → {TCContext, ColdEnv, Flags64}` hot/cold split, the
  `PostScopeState` split, `Compact`-allocated `varTable`. Do **not** attribute
  these to Mikan.

## 4. Test suites

`scripts/diff-dialects.sh --tests`, pinned worktrees, tier 4:

```
files in Agda            8833          in both      6493
files in Mikan           6899          Agda only    2340
                                       Mikan only    406

shared files by divergence bucket (tier 4):
  identical     4800  (73.9%)
  trivial       1466  (22.6%)
  moderate       220  (3.4%)
  substantial      7  (0.1%)

  changed lines, tier 0 (raw)      : 43139
  changed lines, tier 4 normalised : 11448
```

### 4.1 Per-directory split

| directory | shared | Agda-only | Mikan-only |
|---|---:|---:|---:|
| `Fail` | 2809 | 1066 | 316 |
| `Succeed` | 1689 | 650 | 48 |
| `Interaction` | 1462 | 191 | 6 |
| `LaTeXAndHTML` | 384 | 0 | 0 |
| `Compiler` | 8 | 330 | 0 |
| `Internal` | 50 | 8 | 0 |
| `Bugs` | 31 | 5 | 0 |
| `LibSucceed` | 0 | 35 | 0 |
| `Emacs` | 0 | 0 | 28 |
| `Perf` | 0 | 0 | 7 |
| `Interactive` / `lib-interaction` / `api` / `features` | 0 | 37 | 0 |
| `BuildSucceed` / `BuildFail` / `Common` / others | 49 | 18 | 1 |

"Test case" = a `.agda`/`.lagda*` input. By that measure there are **1 322
Agda-only** and **212 Mikan-only** cases.

### 4.2 The `Set`→`Type` rename dominates the raw test diff

Before folding `Type`/`Set` together, only 1 869 of 6 493 shared test files were
identical. After the fold, 4 800 are. **The sort rename alone accounts for 2 931
differing files (63 % of all differing shared test files).** It also shifts every
source column after a `Set`, so it perturbs almost every position in every
golden output.

### 4.3 Golden outputs — the ones that matter

There are **1 961 shared golden files** (`.err` 1 365, `.out` 480, `.warn` 116).
Normalising branding, `Set`/`Type`, and source *positions* (which shift purely
because `Type` is one character longer than `Set`):

| | count | share |
|---|---:|---:|
| identical modulo positions | 1 643 | 83.8 % |
| **genuinely different** | **318** | **16.2 %** |

Split by directory: `Fail` 183, `Interaction` 109, `Succeed` 21, `Bugs` 4,
`BuildFail` 1.

**Attribution** (three-way against the fork point: did Mikan change it, or Agda?):

| | count |
|---|---:|
| **Mikan changed it — real dialect divergence** | **274** |
| both changed it | 29 |
| Agda changed it (upstream drift) | 8 |
| no fork-point file (new test) | 7 |

So **274 golden outputs are cases where one shared Rust core would produce the
wrong answer for one dialect.**

By cause (first match wins):

| cause | files | examples |
|---|---:|---|
| error / warning **text** reworded | 270 | `Fail/ExactSplitBerry.err`, `Bugs/MisspelledKeywordInRecord.err`, `Fail/Optimised-open.err` |
| sort / universe printed or checked differently | 11 | `Fail/FunSortOmegaLevelUniv.err`, `Fail/Issue2285.err`, `Fail/AmbiguousSet1.err` |
| with-abstraction / `where`-module rework | 9 | `Fail/Issue2897{,b,c}.err`, `Fail/Issue1035.err`, `Fail/Issue1371.err` |
| erasure / relevance / cohesion / polarity removed | 14 | `Fail/IrrelevantData.err`, `Fail/Issue2480-experimental-irrelevance.err`, `Bugs/Issue4251.err` |
| musical coinduction removed | 8 | `Fail/EtaData.err`, `Fail/FakeProjectionsDoNotPreserveGuardedness.err` |
| rewriting removed | 5 | `Succeed/ImportWarnings.warn`, `Interaction/Warnings.out`, `Fail/Issue8698.err` |
| cumulativity / language-mode flag removed | 1 | `Interaction/QuickLaTeX-with-existing-interface.out` |

100 of the 318 have a different **error code**, not just different prose. The
most common code changes:

```
+SplitError.CannotEliminateWithPattern  (11)   -CannotEliminateWithPattern   (10)
+SplitError.CannotEliminateWithProjection (8)  -CannotEliminateWithProjection (8)
+SplitError.SplitInProp                  (8)   -SplitInProp                   (7)
+UnequalTerms                           (12)   -UnequalSets                   (8)
+UnsolvedConstraints                     (7)   -UnsolvedConstraints           (4)
+NotLeqSort                              (4)   -SortOfSplitVarError           (4)
+NonLocalWhereModuleInRefinedContext     (2)   -NamedWhereModuleInRefinedContext (2)
+Syntax.InvalidTerminationCheckMutual    (1)   -Syntax.InvalidMeasureMutual   (1)
```

Concrete example (`test/Fail/ExactSplitBerry.err`):

```
- Exact splitting is enabled, but the following clauses could not be
- preserved as definitional equalities in the translation to a case tree:
+ Exact splitting is enabled, but the clauses
    maj x true false = x
    maj false y true = y
+ will not compute definitionally in the translation to case trees.
```

**The message catalogue is dialect-dependent. Design for that.**

Other golden formats: `.tex` 168 shared / 163 identical; `.html` 85 shared /
only 11 identical (highlighting spans move because of `Set`→`Type`); `.flags`
96 shared / 95 identical.

### 4.4 `.in` files: version skew, not dialect

438 shared `.in` interaction scripts, only **1** identical. This is *not* a
Mikan divergence: upstream Agda (since the fork) replaced the raw `IOTCM …`
protocol in test scripts with a `top_command`/`goal_command` DSL. Mikan still
uses `IOTCM`. Example (`Interaction/Issue3491.in`):

```
- top_command (cmd_load currentFile [])            (Agda HEAD)
+ IOTCM "Issue3491.agda" None Indirect (Cmd_load "Issue3491.agda" [])   (Mikan)
```

Port against the Agda form and treat this as a test-harness detail.

### 4.5 Agda-only test cases by feature

Of 1 322 Agda-only `.agda`/`.lagda*` inputs, classified by filename:

| feature | cases |
|---|---:|
| compiler / backends | 157 |
| rewriting | 104 |
| erasure / quantity | 72 |
| irrelevance | 68 |
| sized types | 47 |
| library tests (`LibSucceed`, `lib-interaction`) | 29 |
| polarity | 17 |
| guarded / lock / tick | 15 |
| musical coinduction | 13 |
| cohesion / flat | 11 |
| cumulativity | 5 |
| without-K / two-level | 4 |
| interactive mode | 2 |
| not classifiable by name | 778 |

The 778 unclassified are mostly `Succeed`/`Fail` regressions Mikan simply
dropped when it removed the corresponding subsystem, plus Agda's 161 commits of
new regression tests since the fork.

### 4.6 Mikan-only test cases

212 inputs. The named clusters are exactly the semantic divergences of §3:

* pattern masking — `Fail/Masking{ComputedType,ForcedBox,ForcedBoxRecord}.agda`,
  `Fail/Issue1023-MaskNonData.agda`, `Fail/MikanIssue115{,B..H}.agda`
* with-application — `Fail/WithApp*.agda` (10), `Succeed/WithApp*.agda`
* positivity — `Fail/Positive{lyFalse,lyFalseB}.agda`,
  `Fail/Positivity{FunctionBody,MutualPrimitive,Opaque,UnconfirmedReduction}.agda`
* `checkParameters` — `Fail/CheckParameters1.agda`, `Fail/CheckParametersRefined2.agda`
* pragma scoping — `Fail/{Inline,NotProj,InjectiveInference}Import.agda`
* impredicativity — `Fail/ImpredicativeData{,B,C}.agda`
* a Mikan-only `Emacs/` tasty suite (28 files) and a `Perf/` suite (7)
* Mikan issue regressions — `MikanIssue{29,115,137,142,146,163,170,172,181}`

### 4.7 `test/Internal/` — the QuickCheck suite the Rust port should port

50 shared files, **30 byte-identical after normalisation**, 20 differ (16 of them
trivially: 1–10 lines). Only 4 are `moderate`:
`Internal/Syntax/Common.hs` (81 — the modality generators/properties),
`Internal/TypeChecking/Generators.hs` (23),
`Internal/TypeChecking/Positivity/Occurrence.hs` (19),
`Internal/Tests.hs` (14).
8 Agda-only files: `Internal/TypeChecking/SizedTypes{,/Syntax,/WarshallSolver}.hs`,
`Internal/TypeChecking/Irrelevance.hs`, `Internal/Compiler/MAlonzo/Encode.hs`,
`Internal/Utils/{Bag,Cluster,IntSet}.hs`.

**This is the best news in the document**: the property suite is ~94 % shared,
so `PORTING.md`'s "port the QuickCheck properties as Rust tests" rule needs
almost no dialect handling.

## 5. Recommendation: where to put the dialect switch

### 5.1 The shape of the problem

The divergences are **not confined to the front end**. They are, in decreasing
order of blast radius:

1. **Two core datatypes genuinely differ in shape** — `ArgInfo` (5 fields vs 3)
   and `Sort` (Agda has `SizeUniv`/`LockUniv`, Mikan has `CofUniv`), plus
   `Pattern` (+`MaskP`) and `ConHead.conFields`. These are read by essentially
   every module.
2. **~24 whole subsystems exist only in Agda** — 63 modules, 15 481 lines, with
   clean module boundaries.
3. **~20 places where the same code takes a different decision** — positivity
   lattice, unifier strategies, termination masking, `IsOne`'s sort, `Propωᵢ`
   index sorts, `where`-module locality, pragma scoping, display-form matching.
4. **The message catalogue differs in 274 golden outputs.**
5. **The option table differs in 24 `PragmaOptions` fields + 51 dead flag names**
   — and Mikan has already written the table down as data.

Anything that puts the switch in one place is wrong, because the divergence is
in five different *kinds* of place.

### 5.2 Options considered

**(a) Compile-time Cargo feature (`--features mikan`).** Zero runtime cost;
`ArgInfo` can literally be three fields in the Mikan build. But: `#[cfg]` inside
core datatypes destroys the diff-against-Haskell readability that `PORTING.md`
rule 2 exists to protect; you get a combinatorial `cargo check` matrix; you can
never have one binary that reads both dialects' interface files or serves both
in an LSP; and every `match` on `Sort` needs `#[cfg]` arms. Rejected as the
*primary* mechanism.

**(b) Trait / generic parameterisation (`Term<D: Dialect>`).** Monomorphisation
gives zero cost and full type-safety: `D::Modality = ()` for Mikan. But it
infects every type in `agda-syntax` and everything downstream (`Sort<D>`,
`Pattern<D>`, `Dom<D>`, `TCState<D>`), roughly doubles compile time, and makes
every signature in a 150 kLOC port harder to read than its Haskell original.
Rejected.

**(c) Runtime enum threaded through the front end.** One binary, both dialects,
readable types. Cost: the union representation. Rejected *alone*, because on its
own it means compiling and linking 15 kLOC of sized-types/rewriting/backend code
into a Mikan-only build and paying for `Modality` on every `Arg`.

### 5.3 Recommendation — a layered hybrid

**Use a runtime `Dialect` for the core, Cargo features only for the detachable
subsystems, and data tables for the option and message surfaces.**

1. **Union the core datatypes, with the union being `Agda ∪ {CofUniv, MaskP}`.**
   Keep `ArgInfo` with all five fields in both dialects. Represent `Modality` as
   a packed `u32` (four small enums: `Relevance`, `Quantity`, `Cohesion`,
   `Polarity` — each ≤ 4 inhabitants, so 8 bits is generous), so the Mikan cost
   is 4 bytes per `ArgInfo`, and `ArgInfo` as a whole can later be bit-packed
   into a single word. In the Mikan dialect these fields are *invariantly*
   `default`, enforced by construction: expose only
   `ArgInfo::new(hiding, origin)` plus a `with_modality` constructor that is a
   no-op-and-debug-assert under Mikan. This is `PORTING.md` rule 4 (port the
   invariants) applied to the dialect.
   `Sort::CofUniv` and `Pattern::MaskP` are Mikan-only *additions*; Agda's paths
   must treat them as `unreachable!()` guarded by the same invariant.

2. **`DialectPolicy`: a plain struct of ~20 named behavioural switches**,
   constructed once from `Dialect` and stored in the TC state next to
   `PragmaOptions`. One field per fork in §3.10–§3.18, each with a doc comment
   citing the Mikan commit:
   ```rust
   pub struct DialectPolicy {
       /// mikan a87a75c045: `IsOne φ` lives in a definitionally irrelevant sort.
       pub is_one_sort: IsOneSort,
       /// mikan 21fcc92e44: matched arguments get StrictPos, not Mixed.
       pub matched_args_strictly_positive: bool,
       /// mikan 99bb36c1e1 + 5fd3212d21: mask non-data args in termination.
       pub typed_pattern_masking: bool,
       /// mikan a1fe41ce41: the LHS unifier has no cycle rule.
       pub unifier_cycle_rule: bool,
       /// mikan 3fb336b50b: data in Propωᵢ may be indexed by Typeωᵢ.
       pub prop_omega_indices_in_type_omega: bool,
       /// mikan a7d52e48cb: pragmas only apply to names in the same file.
       pub pragmas_are_file_local: bool,
       // … ~15 more
   }
   ```
   Why a struct of named policies rather than `if dialect == Mikan` at each site:
   it is greppable (`rg matched_args_strictly_positive` finds every consumer), it
   is testable (construct a policy directly and run the checker), it documents
   the divergence list *in the code*, and it lets a future third dialect or an
   experimental flag reuse a single switch without touching the enum.

3. **Cargo features for the 63 detachable modules only.**
   `feature = "sized-types"`, `"rewriting"`, `"backends"`, `"modalities-checking"`,
   `"musical-coinduction"`, `"repl"`. These gate *modules*, never fields of core
   types. Default = all on = the binary can be either dialect at runtime;
   a Mikan-only distribution can turn them off and drop 15 kLOC. The rule is:
   **a feature may gate a `pub mod` and a call site; it may never appear inside
   a `struct` or `enum` definition in `agda-syntax`.** That keeps the core tree
   diffable against the Haskell.

4. **Options as data, ported from Mikan's own table.** One `PragmaOptions` with
   all 73 fields. A static table maps each dialect to the three classes Mikan
   already defined: *available*, *removed* (hard error, with Mikan's reason
   string), *redundant* (accepted, emit `OptionWarning::OptionRedundant`), plus
   *forced* (Mikan's `--cubical --without-K` etc. are constants). This is
   `Interaction/Options/Base.hs:1431–1541` transcribed. Roughly 100 table rows and
   no branching code.

5. **Diagnostics through one catalogue keyed by `(ErrorName, Dialect)`.**
   The renderer takes `&DialectPolicy`; the default arm is Agda's text and Mikan
   supplies overrides for the ~270 messages that differ. Do **not** scatter
   dialect tests through the checkers — the divergence is in *rendering*, and it
   should stay in the renderer. The error-code namespacing difference
   (`SplitError.CannotEliminateWithPattern` vs `CannotEliminateWithPattern`) is a
   property of the catalogue, not of the checker.

6. **Two golden-test corpora, one runner.** The test harness takes `--dialect`
   and picks `test/agda/` or `test/mikan/` golden files. Given §4.3, expect
   ~1 640 shared goldens and ~320 dialect-specific ones — do not try to make one
   golden file serve both.

### 5.4 What this costs and what it buys

* **Buys:** one core. 219 of 422 shared modules (52 %) need no dialect awareness
  at all; another ~90 need only the option table or the message catalogue. Only
  ~115 modules touch a removed feature, and of those most touch it in one or two
  places.
* **Costs:** 4 bytes per `ArgInfo` in the Mikan dialect (recoverable by
  bit-packing); two extra enum variants that are `unreachable!()` in one dialect;
  one `&DialectPolicy` threaded through the checker (which already threads
  `&TCState`).
* **The risk to watch:** Mikan is a *live* fork, 273 commits and five months
  deep, still adding surface features (with-application landed in the most recent
  87 commits). `DialectPolicy` must be cheap to extend — hence a plain struct of
  named fields rather than anything clever.

### 5.5 Sequencing for the port

1. Port the 219 dialect-free shared modules first. No switch needed; do not
   design one yet.
2. Land `Dialect` + `DialectPolicy` + the option table before touching
   `Syntax/Common` or `Syntax/Internal`, so `ArgInfo` and `Sort` are only written
   once.
3. Port `test/Internal/` properties (94 % shared) alongside, as `PORTING.md`
   requires.
4. Defer backends entirely. `Compiler/{MAlonzo,JS,Treeless}` is 7 171 lines of
   Agda-only code with no bearing on typechecking either dialect.

## 6. Confidence and open questions

Stated explicitly, per the brief:

* **High confidence:** all file counts, line counts, bucket counts and datatype
  constructor/field diffs — these are mechanically derived and reproducible with
  `scripts/diff-dialects.sh` and the pinned SHAs. The option taxonomy is read
  directly out of `deadPragmaOptions`.
* **High confidence:** the `Packaging/` finding (present and identical in both,
  dead in both).
* **Medium confidence:** the *classification* of golden-output differences in
  §4.3. The classifier is a first-match-wins regex over diff hunks; the large
  "text reworded" bucket certainly contains some cases that belong in a more
  specific bucket. The 318/274 counts themselves are exact.
* **Medium confidence:** the claim that §3.11's positivity change *accepts*
  programs Agda rejects. The commit message says so and `test/Succeed/Issue602-3.agda`
  is new, but I did not build either checker to confirm.
* **Not verified by execution:** nothing in this document was checked by
  compiling or running Agda or Mikan. All behavioural claims are read from
  source, commit messages, and the direction of test-file moves
  (`test/Fail/X.agda` → `test/Succeed/X.agda` is strong evidence of a loosened
  rule; e.g. `3fb336b50b` and `99bb36c1e1` both move files this way).
* **Open:** I did not audit `Syntax/Parser/Parser.y` (211 changed lines) line by
  line. The attribute and pragma-keyword deltas are established from
  `Tokens.hs`/`Lexer.x`/`Concrete.hs`, but there may be further grammar
  divergences I have not enumerated.
* **Open:** the exact semantics of Mikan's with-application (§3.16) — I
  established that it exists, has 352 lines of implementation and 15 tests, but
  not its typing rule.
* **Caveat:** both reference repositories were updated by an upstream pull
  *during* this analysis (Mikan gained 87 commits, Agda 161). Re-run the script
  before relying on any number; the fork point `a96a39205d` is stable.

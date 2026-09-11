# Soundness audit against `~/agda/test/Fail`

`test/Fail` is 1850 case files that **must all fail**, each with a golden
`.err`.  Any case `ragda` accepts is a candidate soundness bug.  This document
records one full sweep of that suite, the classification of every case that
`ragda` does *not* reject, and the patch each finding needs.

Measured on `master` at `7b46df6` (= `port/parser-reconciliation` HEAD),
release build, `CARGO_BUILD_JOBS=2`.  Workspace tests: 1652 passed, 0 failed.

Scripts and raw data: `.scratch-audit/` (gitignored, not committed).

---

## 1. The headline number, and why it is not the interesting one

**Of 1850 Fail cases, `ragda` exits 0 on zero of them.**

That is true and worthless, because it is true *by construction*.
`pipeline::run` ends with

```rust
Outcome::unsupported(Stage::TypeCheck, TYPECHECKER_MISSING)
```

unconditionally, and `agda-cli`'s dependency graph does not contain `agda-tc`
at all — `agda-driver` is optional behind the non-default `driver-options`
feature, and it is the only crate that depends on `agda-tc`.  Verified with
`cargo tree -p agda-cli`.

Two consequences:

* No file `ragda` is given can exit 0 today.  `--conformance-capabilities`
  correctly advertises no suite.  Nothing is *presently* being accepted.
* **The `rules/` work is unreachable from the binary.**  `crates/agda-tc/src/rules/`
  compiles and has tests, but nothing in the shipped pipeline calls it.  The
  brief's "some cases newly exit 0 because `rules` landed" cannot happen on
  this branch, and a diff confirms it: a binary built from `b7f041d` (the merge
  immediately before the two most recent scope-check commits) produces a
  **byte-identical** sweep — 1850/1850 files, same exit code, same stage.
  **Zero cases newly pass.**

So the useful question is the *latent* one:

> Which Fail cases pass `ragda`'s entire wired front end silently, and will
> become exit-0 false accepts the moment the typecheck stage stops hard-failing?

That is what the rest of this document measures.

## 2. Method

Each case was run exactly as `test/Fail/Tests.hs` runs it:

```
ragda -v0 -vwarning:1 -i<testdir> -itest/ -i<prim> \
      --ignore-interfaces --no-libraries --double-check [<case>.flags] <case>
```

with a 60 s timeout and nothing excluded.  `<prim>` is
`~/agda/src/data/lib/prim`: Agda always puts its bundled primitive library on
the include path (`--no-libraries` only suppresses the `.agda-lib`
machinery) and `ragda` has no default lib dir, so it has to be passed with
`-i`.  **This matters enormously.**  A first sweep without it put 691 cases at
`scope-check: unimplemented` and 836 at the typecheck gate; with it, 125 and
1364.  566 cases were being masked by a missing `Agda.Primitive`, and two
findings (`Issue8465`, `Issue3331`) evaporated once it was supplied — `ragda`
rejects both correctly.  Any future sweep that omits `-i<prim>` will understate
the problem by a factor of two.

Results:

| outcome | cases | sound? |
|---|---|---|
| exit 42, a real Agda-shaped diagnostic | 353 | yes, we reject |
| exit 86, `scope-check: <construct> not ported` | 125 | yes, honest |
| exit 86, `interaction` / `read` / `lex` | 8 | yes, honest |
| exit 86, `typecheck: there is no type checker yet` | **1364** | **the question** |
| exit 0 | 0 | — |
| crash / timeout / internal error | 0 | — |

Each of the 1364 was then classified by the **golden's own** ground for
rejection: the `[ErrorName]` tag, and where Agda 2.9.0 raises that constructor
(`Syntax/**` and `Interaction/FindFile.hs` are front end; `TypeChecking/**` and
`Termination/**` are not).  Where a name is raised at both stages, the golden's
call-stack suffix decides — Agda states its own stage there, `when scope
checking …` versus `when checking that the expression …`.  Those case-level
decisions are recorded in `.scratch-audit/overrides.txt`.

## 3. The three counts

Of the **1364** cases that pass `ragda`'s front end without a word:

| bucket | count | meaning |
|---|---:|---|
| **unsound** | **157** | golden's ground is a check at a stage `ragda` has wired and claims to run |
| **not-yet-reached** | 1191 | golden's ground is type checking, termination, positivity, coverage, unification, instance search, rewriting — `ragda` says `typecheck: unimplemented` and means it |
| **harness artefact** | 16 | needs a backend (`--compile`, `--js`), a deliberate `__IMPOSSIBLE__`, or is an upstream `AGDA_UNEXPECTED_SUCCESS` case |

The 157 split by owner:

| sub-bucket | count | owner |
|---|---:|---|
| `U-scope` | 79 | `agda_syntax::translation::concrete_to_abstract`, `agda_syntax::scope::monad` |
| `U-import` | 32 | `agda_cli::imports`, and the `FindFile`/`Imports` checks that have no port |
| `U-options` | 24 | `agda_cli::options` / `pipeline` — the file's `{-# OPTIONS #-}` pragma |
| `U-nicify` | 17 | `agda_syntax::concrete::definitions` |
| `U-parse` | 5 | `agda_syntax::parser` (layout, attributes, literate lexing) |

These 157 are a **lower bound**.  The classification is driven by the golden's
first error; a case whose golden leads with a type error can still hide a
front-end check we also miss.

## 4. The single largest cause: `errorWarnings` is never applied

Agda keeps a set of warnings that are *always* fatal, regardless of `-W`:
`Agda.Interaction.Options.Warnings.errorWarnings`.  `MissingDefinitions`,
`NotAllowedInMutual`, every `SafeFlag*`, `InfectiveImport`,
`UnknownNamesInFixityDecl`, `AbstractInLetBindings`,
`HiddenNotInArgumentPosition`, `OverlappingTokensWarning` and 30 more are in it.
They are *warnings* in the data type and *errors* in effect.

`ragda` ports the set — `error_warnings()` in
`crates/agda-driver/src/interaction/options/warnings.rs:225`, faithfully, with
the 2024-02-15 demotion noted — but **`agda-cli` does not link `agda-driver`**,
so it is compiled out.  The scope checker's warnings are collected into
`Checked::warnings`, and `crates/agda-cli/src/dump.rs:532` prints

```
# note: N scope warning(s), not rendered by this build
```

and the pipeline carries on.

**62 of the 157 unsound cases (40%) are this one missing promotion.**  Once the
type checker lands the same mechanism gates **440** of the 1364 verdicts,
because `TerminationIssue`, `NotStrictlyPositive`, `UnsolvedMetaVariables`,
`UnsolvedConstraints` and `CoverageIssue` are all in the same set: a Fail case
whose only ground is "termination checking failed" is *reported as a warning*
and is fatal only because of `errorWarnings`.  A type checker that produces the
warning and no promotion accepts every one of them.

### Patch

* **File** `crates/agda-cli/src/pipeline.rs`, function `run`, after
  `scope_check` returns `Ok(checked)`.
* **Change** turn on the `driver-options` feature (or move
  `error_warnings()`/`WarningName` down into `agda-utils`), map each collected
  `ScopeWarning`/`DeclarationWarning` to its `WarningName`, and if any is in
  `error_warnings()` — or if the warning mode has `warn_as_error` — render it
  as `error: [Name]` and return `Outcome::Failed { error: AgdaError::TCMError }`
  instead of noting it.  This mirrors `Agda.Interaction.Imports`'s
  `getAllWarnings`/`NonFatalErrors` step.
* **Goldens that prove it** `MissingDefinition.err` (`error: [MissingDefinitions]`,
  plain `f : A` with no definition), `ModuleInMutual.err`
  (`error: [NotAllowedInMutual]`), `Issue329.err`
  (`error: [UnknownNamesInFixityDecl]`), `MdSpanningComment.err`
  (`error: [OverlappingTokensWarning]`).

## 5. The second largest: `{-# OPTIONS #-}` is never read

`ragda`'s command-line option table is complete and its "accepting is not
honouring" discipline is good: `ragda --safe X.agda` correctly refuses with

```
ragda: unimplemented: scope-check: --safe: the option is accepted and recorded
but the scope checker is not wired up yet
```

But `{-# OPTIONS --safe #-}` *in the file* has no effect whatsoever.  Nothing in
`crates/agda-cli/` reads `Pragma::OptionsPragma` — the parser produces it
(`crates/agda-syntax/src/concrete/mod.rs:2458`) and no consumer exists.  So
`Issue3983.agda`, whose first line is `{-# OPTIONS --safe #-}` and which uses a
`TERMINATING` pragma to smuggle in a non-terminating function, walks straight
through.

This is the worst instance because the entire point of `--safe` is soundness,
and because the guard is already implemented one call away: `--safe` on the
command line hits `Invocation::first_unhonoured_upto` and stops the run.

24 cases, plus it is what makes several `errorWarnings` cases fire upstream.
It also accounts for 8 `OptionError` cases where Agda rejects the *pragma
itself* (`Issue424`: `{-# OPTIONS --no-unreachable-check #-}`, an option that
does not exist; `Issue1918`: an option removed in 2.5.1), and one
`--warning=error` case (`Erased-modules-11`).

### Patch

* **File** `crates/agda-cli/src/pipeline.rs`, function `run`, between
  `parse_module` and `scope_check`.
* **Change** walk the parsed `Module` for top-level `Pragma::OptionsPragma`,
  feed each through the existing option-spec parser in
  `crates/agda-cli/src/options.rs`, merge into `inv.agda.pragma_options`, and
  re-run `gate(inv, Stage::ScopeCheck)` against the merged options.  An
  unrecognised or removed option in the pragma must become
  `error: [OptionError]`, not silence.  Upstream does this in
  `Agda.Interaction.Imports.parseSource` → `setPragmaOptions` →
  `checkPragmaOptions`.
* **Goldens that prove it** `Issue3983.err` (`SafeFlagTerminating`, in-file
  `--safe`), `Issue424.err` (`OptionError`, unrecognised option in the pragma),
  `Issue2880.err` (`PragmaCompiled`, `COMPILE` under in-file `--safe`).

## 6. Imports that fail to load are silently empty modules

`crates/agda-cli/src/imports.rs` records a failed import in
`FileImports::failures` and hands the scope checker an **empty module**.
`pipeline::blames_the_port` then uses those failures to *suppress* any scope
error that follows — which is the sound direction, and well reasoned in the
comments.  But the converse is not handled: when a failed import produces **no**
scope error, nothing is reported at all and the file is accepted.

So `FileNotFound.agda`, whose only content is an import of a module that does
not exist, passes.  So do all four `CyclicModuleDependency*` cases: the loader
declines the cycle and carries on.

This is the most dangerous *shape* of bug in the audit, because it is silent and
scales: every name the missing module would have provided becomes absent rather
than wrong, and a downstream `NotInScope` that is itself then excused by
`blames_the_port`.

32 cases: `FileNotFound` 2, `CyclicModuleDependency` 4, `ModuleDefinedInOtherFile` 2,
`ModuleNameDoesntMatchFileName` 2, `ModuleNameUnexpected` 3, `InvalidFileName` 4,
`AmbiguousTopLevelModuleName` 1, `InfectiveImport` 8, `CoInfectiveImport` 6.

### Patch

* **File** `crates/agda-cli/src/imports.rs` and `pipeline.rs`'s `scope_check`.
* **Change** on the `Ok` arm of `scope_check_module`, if `blameable` is
  non-empty, do **not** return `Ok`.  An import that could not be loaded is
  either `error: [FileNotFound]` (Agda's `Interaction/FindFile.hs`) or, if the
  port cannot yet tell the two apart, `Outcome::Unsupported` — never success.
  `InvalidFileName` and `ModuleNameDoesntMatchFileName` are pure name/path
  checks with no port at all; they belong in `imports.rs` next to the include-path
  walk (`Agda.Interaction.Imports` lines ~240, `Agda.Interaction.FindFile`).
* **Goldens that prove it** `FileNotFound.err`, `CyclicModuleDependency.err`,
  `_.err` (`InvalidFileName`, the file name `_.agda` is not a module name).

## 7. Scope-checker gaps (79 cases)

Grouped by the check that is missing.  Every one of these has a golden whose
call stack says `when scope checking`.

| check | cases | notes |
|---|---:|---|
| `AttributeKindNotEnabled` | 11 | `@♭`/`@lock`/`@0` used without `--cohesion`/`--guarded`/`--erasure`.  **Zero occurrences of the name anywhere in `crates/`.**  `Issue4927-*`, `Issue5034-*`, `Issue6349-1`, `LocalRewriteNotEnabled` |
| `UnknownNamesInFixityDecl` | 7 | `Issue329{,a,b,c}`, `Issue1204`, `FixityOutOfScopeInRecord{,1}` |
| `NotValidBeforeField` | 6 | a declaration before the last `field` in a record.  Zero occurrences in `crates/`.  `Issue779{data,module,postulate,record,with}`, `Issue1720-1` |
| `NotInScope` | 6 | `TelescopingLet1/2` (a `let` in a function telescope leaks its bindings), `Issue484` (constructors of a `private` data type are not made private), `Issue476c` (constructors of an `abstract` data type stay visible), `Issue3457`, `AnonymousImport` |
| `UnknownNamesInPolarityPragmas` | 4 | all four `Polarity-pragma-*` / `Unknown-name*` cases |
| `AmbiguousName` | 4 | `AmbiguousSet1{,b}`, `Issue4520`, `AmbiguousNameFromImportParameterized` |
| `WARN:UselessAbstract` | 5 | `abstract` where it has no effect; fires via `--warning=error` |
| `InvalidDottedExpression` | 3 | `Issue2167`, `Issue7954{,a}` |
| `WARN:NotAffectedByOpaque` | 3 | `OpaqueData`, `OpaqueRecord`, `OpaquePrimitive` |
| `InvalidPun.{Constructor,PatternSynonym}` | 3 | `Issue6325-{1,2,3}` |
| `NoSuchModule` | 2 | `Issue481a`, `Issue8144Data` |
| `ShadowedModule` | 2 | `Issue481`, `Issue719` |
| `AbstractInLetBindings` | 2 | `Issue381`, `LetAbstract` |
| `GeneralizeNotSupportedHere` | 2 | `GeneralizeRHS`, `Issue7575` |
| `NamedWhereModuleUnderWith` | 2 | `Issue3824`, `Issue8698` |
| `WARN:UselessOpaque` | 2 | `OpaqueUseless`, `OpaqueWhereOpaqueData` |
| one case each | 15 | `ClashingDefinition` `Issue2576`; `DuplicateConstructors`; `DuplicateFields` `Issue2642`; `HiddenNotInArgumentPosition` `Issue4880`; `MacroInLetBindings`; `IllegalDeclarationBeforeTopLevelModule` `Issue1077`; `IllegalHidingInPostfixProjection` `Issue3289-rhs`; `InvalidCharacterLiteral` `Issue4999`; `DefinitionInDifferentModule` `Issue2862`; `GeneralizedVarInLetOpenedModule` `Issue3292b`; `NeedOptionCopatterns`; `BuiltinMustBeDef`; `NoBindingForBuiltin` `NegativeIntegerLiteral`; `NotAValidLetBinding.WhereClausesNotAllowed` `Issue4586WhereInLet`; `WARN:EmptyRewritePragma` `Issue2596a` |

Eighteen of the constructors Agda's `ConcreteToAbstract.hs` and
`Scope/Monad.hs` raise have **zero occurrences anywhere in `crates/`**:

```
AsPatternInPatternSynonym        AttributeKindNotEnabled
CopatternHeadNotProjection       DefinitionInDifferentModule
DotPatternInPatternSynonym       DuplicateConstructors
DuplicateFields                  GeneralizedVarInLetOpenedModule
GeneralizeNotSupportedHere       IllformedProjectionPatternConcrete
InvalidDottedExpression          InvalidPattern
InvalidPun                       NamedWhereModuleUnderWith
NeedOptionCopatterns             NotAllowedInDotPatterns
NotAValidLetExpression           NotValidBeforeField
PrivateRecordField               RepeatedVariablesInPattern
UnboundVariablesInPatternSynonym
```

That list is the scope checker's to-do list, and it is worth working through
even where no Fail case currently exercises it: `RepeatedVariablesInPattern` and
`NotAllowedInDotPatterns` are pattern-level checks whose absence is a soundness
hole the moment pattern matching is checked.

## 8. Parser and lexer (5 cases)

These are the most surprising, because the parser is the most thoroughly
measured part of the port.

### `AttributeConflict.agda` — conflicting modalities silently merged

```agda
postulate
  @0 @ω A : Set
```

Golden: `AttributeConflict.agda:4.3: error: [ParseError] / Conflicting attributes: @0 @ω`.
`ragda` parses it and produces a `Postulate`.

The machinery is present and correct — `check_for_unique_attribute`,
`apply_attr`, `set_pristine_quantity` in
`crates/agda-syntax/src/parser/helpers.rs` and
`crates/agda-syntax/src/concrete/attribute.rs` — and it *works for telescope
binders*: `(@0 @ω x : Set) → Set` is correctly rejected with the exact
upstream message.  It is the **type-signature-in-a-postulate-block** production
that never calls it.  Probed with two one-line files; only the binder form
errors.

This is a modality soundness bug, not a cosmetic one: whichever attribute
silently wins decides whether `A` is erased.

* **Patch** `crates/agda-syntax/src/parser/grammar.rs`, the `TypeSig` /
  `TypeSignatures` production.  It must route its attribute list through
  `apply_attrs` the way the `TypedBinding` productions at
  `grammar.rs:784`, `:1952`, `:2224` already do.

### `Issue1145.agda` — layout accepts, and silently drops a declaration

The file is upstream's regression test for "confirm tentative layout columns on
the first newline": three nested `private` blocks at columns 9/17/25, then a
`private` at column 17 whose body is at column 3.  Agda: `ParseError` at
`8.3`.  `ragda --dump-ast` exits 0 — and its output contains only
`Axiom "_.A"` and `Axiom "_.B"`.  **`Bad : Set` is gone from the tree.**

Accepting is bad; accepting *and discarding a declaration* is worse, because
the file that type-checks is not the file that was written.  This deserves a
targeted hunt for other inputs where the layout algorithm drops rather than
errors.

* **Patch** `crates/agda-syntax/src/parser/` layout handling: a tentative
  layout column must be confirmed on the first newline, and a token that
  dedents below every open block must be a parse error rather than a dropped
  declaration.

### `MdSpanningComment.lagda.md`, `RsTSpanningComment.lagda.rst`, `TeXSpanningComment.lagda.tex`

`OverlappingTokensWarning`: a `{- -}` comment spanning a literate text block.
In `errorWarnings`, so §4's patch covers the promotion; the *detection* still
has to exist in `agda_syntax::parser::literate`/`lexer`.

## 9. Nicifier (17 cases)

`MissingDefinitions` 11, `MissingDataDeclaration` 1, `NotAllowedInMutual` 2,
`WARN:InvalidTerminationCheckPragma` 2, `WARN:PolarityPragmasButNotPostulates` 1.

The nicifier *is* wired (`concrete_to_abstract.rs:344` calls
`nice_declarations`) and it *does* produce the right warning — `check_lone_sigs`
at `crates/agda-syntax/src/concrete/definitions/monad.rs:270` raises
`DeclarationWarning_::MissingDefinitions`, and `turn_lone_signatures_into_axioms`
does the right recovery.  All 17 are downstream of §4: the warning is produced
and then thrown away.  No nicifier change is needed; fix §4 and these follow.

## 10. Ranked by how easily they are triggered by accident

1. **`{-# OPTIONS --safe #-}` ignored** (§5).  One line at the top of a file,
   written by anyone who wants a soundness guarantee, silently does nothing.
2. **`errorWarnings` never promoted** (§4).  Gates 440 of the 1364; a type
   checker landed on top of this accepts every non-terminating and every
   non-positive definition, because upstream reports both as warnings.
3. **Lone type signatures accepted** (§9).  `f : A` with the definition
   forgotten is an everyday typo; 11 cases.
4. **Unloadable imports treated as empty modules** (§6).  A typo in an import
   path degrades to "a module with no names" instead of an error.
5. **`let` in a function telescope leaks its bindings** (`TelescopingLet1/2`),
   and `private`/`abstract` constructors stay visible (`Issue484`,
   `Issue476c`).  These are scope-visibility bugs: they make names reachable
   that should not be.
6. **Conflicting modality attributes silently merged** (§8).  `@0 @ω` decides
   erasure; requires writing two attributes, so rarer, but the failure is
   invisible.
7. **Layout drops a declaration** (§8, `Issue1145`).  Rare shape, but the
   failure mode — checking a file other than the one on disk — is the worst in
   the report.

## 11. What was checked and found clean

* No case exits 0, crashes, panics, or times out.  1850/1850 accounted for.
* The `Unsupported` contract holds: every `86` came with exactly one
  `ragda: unimplemented: <stage>: …` line on stderr.
* `--conformance-capabilities` advertises nothing, which is correct and is the
  reason none of the above is *presently* a false accept.
* 353 cases are rejected with a real diagnostic and exit 42.
* The two most recent commits (`9d8945f`, `7b46df6`, "scope-check gap work")
  change nothing on this suite: the sweep is byte-identical to `b7f041d`.

## 12. Caveats

* The 157 is a lower bound; see §2.
* Thirteen cases' classification was re-verified with the primitive library on
  the include path; two of them (`Issue8465`, `Issue3331`) turned out to be
  correctly rejected and were removed from the unsound list.  The remaining
  sixteen `U-import` cases with unloadable imports are *findings about* the
  import loader, not artefacts of it.
* `Issue8119` (`InvalidDottedExpression`) is genuinely ambiguous: the
  constructor is raised in `ConcreteToAbstract` but its golden's call stack is
  `when checking that the expression .Set has type Agda.Primitive.Level`.  It
  is counted as not-yet-reached, not as unsound.

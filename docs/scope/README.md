# Mikan scope

`mikan-out-of-scope.tsv` is the set of Agda test cases **Mikan cannot be
given at all**, one `<suite>\t<name>` per line. Steven scoped ragda to
Mikan's feature set on 2026-09-12 ("we can cut out all of the same flags that
mikan does. ie no sized types"), so these cases leave both halves of the
scorecard — the denominator *and* any credited pass among them.

Regenerate it with **`scripts/derive-mikan-scope.sh`**. That script is the
specification; this file is the summary. Read the script's header before
changing either.

## The criterion

> A case is out of scope iff its **effective option set** names a long option
> that **Agda 2.9.0 accepts and Mikan rejects at its option layer**.

The effective option set is the union of every `{-# OPTIONS … #-}` pragma in
the case file and the whole of its `.flags` file (which upstream appends to
the command line verbatim — see the header of `scripts/score.sh`).
"Rejects at its option layer" means one of two things, both decided before a
line of the program is looked at:

* Mikan's `deadPragmaOptions` removes it — *"Option --X has been removed
  because Mikan does not support …"*; or
* Mikan has no such option at all — *"Unrecognized option --X"*.

Three things this criterion is careful about, each of which a simpler rule
gets wrong:

* **"Mikan rejects it" is not the test.** Mikan rejecting a `Fail` case is
  the *correct* answer, not an out-of-scope signal. Keying on exit code
  would move all 1850 `Fail` cases out of the denominator.
* **"Mikan prints `[ParseError]`" is not the test either.** A genuinely
  malformed `Fail` case parse-errors under real `agda` too.
* **"…and Agda accepts it" is load-bearing.** It is what keeps
  `Fail/UnrecognizedOption`, `Fail/GuardednessPreservingTypeConstructors`,
  `Fail/Issue1918` and friends *in* scope: their golden output **is** an
  option error, Agda 2.9.0 produces it, and so must ragda. Agda's own
  removals (`guardedness-preserving-type-constructors`, `no-coverage-check`,
  `no-sort-comparison`, `subtyping`, `no-subtyping`, `no-flat-split`) are
  therefore excluded from the table.

Two checks are applied on top, and **both can only ever remove a case from
the set, never add one**:

* Mikan was **run on all 770** of them. It accepts none.
* For every `Fail` row, Mikan's own error name was compared against the
  golden's, using `scripts/score.sh`'s `golden_key`. If Mikan rejects the
  case with exactly the error the golden records, the case is still winnable
  and stays in scope. Over all 372 `Fail` rows there is **exactly one**:
  `Fail/TabsInPragmas`, whose golden is a `ParseError` for a tab *inside* the
  `{-# OPTIONS --type-in-type #-}` pragma — the lexer fires before the option
  layer, so Mikan reports the same thing. `--refine` re-derives that list.

### What is deliberately left IN scope

Cases that *use* a removed feature without *naming* its flag — `@0` with no
`--erasure`, a `{-# REWRITE #-}` with no `--rewriting`, `@♭` with no
`--cohesion`. `scripts/derive-mikan-scope.sh --unflagged` lists them: 51
cases (18 POLARITY/INJECTIVE_FOR_INFERENCE pragmas, 11 erasure, 8 cohesion,
7 REWRITE, 5 guarded, 2 sized).
Including them needs an argument per case, and **over-including is the
dangerous direction**: every case added here shrinks the denominator and
raises the reported score. When in doubt, leave a case in scope.

## Why the previous derivation was wrong

The file used to be built by running Mikan over every case and keeping the
ones it rejected **with its own message**, *"has been removed because Mikan
does not support …"*. That is blind to exactly the cases that lean hardest
on a removed feature, because **Mikan's parser does not know the surface
syntax of the features Mikan removed**, and parsing happens before an
`OPTIONS` pragma is ever applied:

```
$ mikan test/Succeed/HeterogeneousRewriting.agda     # {-# OPTIONS --rewriting #-}
…:14.5: error: [ParseError]
REWRITE<ERROR>  resize-id #-}

$ mikan test/Fail/Erased-data-1.agda                 # {-# OPTIONS --erasure #-}
…:3.6: error: [ParseError]
@<ERROR> 0 D : Set where
```

Neither run ever prints "has been removed", so neither was ever collected.
**111 `Succeed` and 62 `Fail` `--rewriting` cases** went missing this way,
along with the 29 `Fail` erasure cases (`Erased-data-*`, `Erased-modules-*`,
`Erased-record-*`, `TranspErasedPi-*`, `Issue7146`, `Issue7944`,
`EraseRecordParametersFail1`). Keying on the *option set* instead of the
message is immune: the pragma is in the source text whether or not Mikan can
get far enough to read it.

The old derivation also **recursed into subdirectories and keyed on
basename**, so eight helper modules that are not test cases at all
(`Succeed/Erased`, `Succeed/Cubical`, `Succeed/Cubical-again`, `Succeed/DR`,
`Succeed/Infective`, `Succeed/RewriteB`, `Succeed/Spans`, `Fail/S` — they
live in `test/Succeed/Erased-cubical/`, `test/Succeed/Issue2639/`, …) were
subtracted from a denominator they were never in.

## The set, and what regenerating it cost

**770 cases** (399 `Succeed`, 371 `Fail`), against 358 in the message-keyed
file it replaces: **427 added, 15 removed**. The 15 removals are the 8
phantom subdirectory rows above plus 7 `Fail` cases —
`Interaction-and-input-file`, `MultipleFrontEnds`, `OnlyScopeChecking{Emacs,
JSON,Vim}`, `OptionBuildLibraryWithBackend`, `OptionInteractionWithBackend` —
that use `--interaction`, `--interaction-json`, `--vim`, `--build-library`
and `--html`, all of which **Mikan has**. Mikan exited 71 on them because
the flag *combination* is the error the golden expects, which is the
in-scope answer, not an out-of-scope signal.

Which option fires, per case (`--explain`; a case can name several):

```
190 rewriting   176 erasure       152 sized-types  68 confluence-check
 41 local-rewriting  32 type-in-type  27 ghc       26 irrelevant-projections
 24 experimental-irrelevance  21 cohesion  20 polarity
 20 local-confluence-check    18 guarded   17 erased-cubical
 14 large-indices  11 cumulativity  10 omega-in-omega  10 no-irrelevance
  9 with-K   6 no-guardedness  6 flat-split  6 -c  5 no-universe-polymorphism
  4 js-es6   4 js   4 ghc-dont-call-ghc  4 erase-record-parameters  4 compile
  3 injective-type-constructors  3 forced-argument-recursion  3 erased-matches
  2 ghc-flag  1 no-two-level  1 interactive
```

## Recomputing the Mikan-scope score

```sh
SCORE_PASSLIST=/tmp/pl-$$.txt scripts/score.sh target/release/ragda
sort -u /tmp/pl-$$.txt > /tmp/pass.txt
comm -12 /tmp/pass.txt docs/scope/mikan-out-of-scope.tsv | wc -l   # passes to drop
```

Then `(total - that) / (4375 - <lines in this file>)`. **Both halves move.**
Rescoping only the denominator inflates the result, and a score that goes up
because the denominator shrank is not progress.

At tip `72931f1`, `target/release/ragda`, measured 2026-09-16:

```
  Agda  scope   1088 / 4375   (24.9%)   measured
  Mikan scope   1052 / 3605   (29.2%)   derived from this file
                                        (36 credited passes drop with it)
```

The figure this replaces was `1072 / 4017` (26.7%), from the 358-line file.
**The 2.5-point rise is entirely denominator**: not one case started passing.
412 more cases left the denominator than left the numerator. Read the
`1088 / 4375` row for progress; this row only says how much of the corpus the
target dialect can even express.

**Key on suite AND name.** Five basenames exist in both `Succeed` and
`Fail`; keying on basename alone gets both numbers wrong, and did once.

## What Mikan removes

Transcribed from `deadPragmaOptions` in
`$MIKAN_REFERENCE_REPO/src/full/Mikan/Interaction/Options/Base.hs`, minus
Agda 2.9.0's own removals:

| kind | options |
|---|---|
| **removed** (`"has been removed because Mikan does not support …"`) | `--with-K` · `--sized-types` `--no-guardedness` `--forced-argument-recursion` · `--rewriting` `--local-rewriting` `--confluence-check` `--local-confluence-check` · `--erasure` `--erased-cubical` `--erased-matches` `--erased-record-parameters` · `--irrelevant-projections` `--experimental-irrelevance` · `--cohesion` `--flat-split` · `--guarded` · `--polarity` · `--injective-type-constructors` |
| **absent** (`"Unrecognized option"`) | the GHC/JS backends and `--interactive`; `--type-in-type` `--cumulativity` `--omega-in-omega` `--large-indices`; `--no-irrelevance` `--no-two-level` `--no-universe-polymorphism`; `--erase-record-parameters` |
| **redundant** (accepted, ignored, warns) | `--cubical` `--cubical-compatible` `--without-K` `--guardedness` `--two-level` `--universe-polymorphism` and every `--no-…` of a removed option |

`--with-K` is on the removed list ("because Mikan only supports cubical type
theory") and was missing from every earlier transcription of the table in
this repo.

**`--cubical`, `--cubical-compatible` and `--guardedness` stay in scope** —
Mikan accepts them as redundant because it is *always* cubical. This
project once listed cubical as a subsystem to drop, which was wrong.

The **absent** row is the one to re-litigate if anyone wants to argue the
denominator. Each entry is a feature Mikan deleted outright rather than an
option it retired, but they are judgement calls in a way the removed row is
not; `scripts/derive-mikan-scope.sh --explain` prints which option fired for
every row of the tsv, so any bucket can be subtracted back out.

## Traps, each of which produced a plausible wrong number here

- Mikan's `--help` does not list every flag it accepts, and grepping output
  for "unrecognized" misses the removal message, which says *"has been
  removed"*.
- Mikan prints `error: [OptionError]` to **stdout**, not stderr.
- Passing Agda's `src/data/lib/prim` alongside Mikan's own bundled `prim`
  makes every case die on `AmbiguousTopLevelModuleName`. The same trap
  applies to reference `agda`. `ragda` *does* need that `-i`.
- `earlyoom` on this machine is configured to prefer killing `agda` and
  `mikan`; a long sweep that silently stops short has probably been reaped.

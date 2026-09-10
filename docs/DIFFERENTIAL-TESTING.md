# Differential testing against the real Agda

The port is checked against the implementation it is a port *of*. For every
stage of the front end we build an **oracle**: a small Haskell program that
links against the `Agda` library and dumps that stage's result in a stable,
line-oriented, byte-comparable text format. The Rust side emits the same
format, and the harness diffs the two over Agda's own ~4900-file test corpus.

Hand-written examples find the bugs you thought of. The corpus finds the ones
you did not: unpaired surrogates in character literals, tabs in pragmas,
`{-# ... #-}` inside a string, `.lagda.org` markup interleaving.

Stage 1 — the token stream — is implemented and described below. Stages 2 and
3 (concrete syntax, type-checking outcome) are planned; see
[Where this goes next](#where-this-goes-next).

---

## 1. The token oracle

### What it actually runs

`tools/oracle/Main.hs` calls

```haskell
runPMIO $ do
  txt <- readFilePM rangeFile
  ((toks, _attrs), fileType) <- parseFile False tokensParser rangeFile (TL.unpack txt)
  return (toks, fileType)
```

from `Agda.Syntax.Parser`. That is exactly the path Agda's own LaTeX/HTML
backends take. Two consequences worth internalising:

* `tokensParser` uses `parseFlags = withComments`, so **comments, pragmas and
  literate markup are in the stream**; nothing is dropped.
* `parseFile` starts the lexer in `layoutLexState = [layout, normal]`, so the
  stream contains the **virtual braces and semicolons the layout algorithm
  inserts**. The oracle therefore tests the offside rule, not just the
  regular-expression lexer.
* `parseFile` also dispatches on the extension, so `.lagda`, `.lagda.tex`,
  `.lagda.md`, `.lagda.rst`, `.lagda.org` and `.lagda.typ` go through
  `Agda.Syntax.Parser.Literate` first and yield `tex`/`markup` tokens.

### Building it

```sh
tools/oracle/build.sh            # produces tools/oracle/bin/agda-token-oracle
tools/oracle/build.sh --check    # just print the toolchain it would use
```

`build.sh` does **not** compile Agda. It reuses the library that
`cabal build lib:Agda` already produced in the reference checkout
(`$AGDA_REFERENCE_REPO`, default `~/agda`), reading, read-only:

| what | where |
|---|---|
| in-place package registration | `$AGDA_REFERENCE_REPO/dist-newstyle/packagedb/ghc-<ver>/Agda-*.conf` |
| compiled `.hi` / `libHSAgda*.a` | `$AGDA_REFERENCE_REPO/dist-newstyle/build/<arch>/ghc-<ver>/Agda-<v>/build` |
| Agda's dependencies | `~/.cabal/store/ghc-<ver>-*/package.db` |

Compiling and linking `Main.hs` takes a couple of seconds.

#### The GHC unit-id trap (read this when the build breaks)

The in-place `Agda-*.conf` records the exact *unit ids* of the boot libraries
Agda was compiled against, e.g. `base-4.20.2.0-bdcd`. Those ids are per-GHC-
installation, not per-version: on this machine the nix GHC was updated after
Agda was built, so `ghc` on `PATH` (`base-4.20.2.0-5d2a`) cannot link the
library and reports

```
cannot satisfy -package Agda:
  Agda-2.9.0-inplace is unusable due to missing dependencies:
    ... base-4.20.2.0-bdcd ...
```

`build.sh` handles this: it reads the required `base` unit id out of the
`.conf`, tries `$GHC` and then `ghc` on `PATH`, and finally scans
`/nix/store/*-ghc-<ver>*` for the installation whose global package db
actually contains that unit id. If nix has garbage-collected that GHC, the
only fix is `cd $AGDA_REFERENCE_REPO && cabal build lib:Agda` — which is a
multi-hour rebuild, so it is never done automatically.

Building through `cabal` instead is possible but only worth it if you point it
at the same prebuilt library; see `tools/oracle/cabal.project.sample`. A naive
`cabal build` in `tools/oracle` would rebuild all of Agda from source.

### Running it

```
agda-token-oracle [--root DIR] [--out-dir DIR] [--files-from FILE|-] [FILE...]
```

* `--root DIR` — `chdir` there first, so all paths (and hence the `#file`
  header of every dump) are relative to the corpus root and the generated data
  is machine independent. `--out-dir` and `--files-from` are resolved *before*
  the `chdir`.
* `--out-dir DIR` — write each input `P` to `DIR/P.tokens` and print one TSV
  status line (`path`, `status`, `#tokens`) per file on stdout. Without it,
  every dump goes to stdout, concatenated.
* Many files per process: process start-up dominates otherwise.

---

## 2. The canonical dump format: `agda-tokens 1`

**This is normative.** `ragda --dump-tokens FILE` must produce, on stdout, the
same bytes the oracle produces for that file. The harness compares with
`diff`, not with a fuzzy matcher.

### Framing

* UTF-8, no BOM, `\n` line endings, one trailing `\n`.
* Every line is a sequence of fields separated by a single **TAB**.
* Field 1 is the record kind. Lines whose kind starts with `#` are metadata;
  all others are tokens.
* Field count is fixed per kind except for `qid` and `qual`, which are
  variadic (one trailing field per name part).

### Structure

```
#agda-tokens<TAB>1
#file<TAB><path>                  path exactly as given on the command line
#filetype<TAB><FileType>          success only
<token line>*
#warn<TAB>...*                    zero or more, after the tokens
#end<TAB>ok<TAB><ntokens>         XOR
#end<TAB>error
```

On a lexer error the dump is header + `#error` + `#end<TAB>error`: no partial
token list. `ragda` must do the same (do not emit the tokens lexed so far).

`<FileType>` is the Haskell constructor name:
`AgdaFileType`, `MdFileType`, `RstFileType`, `TexFileType`, `OrgFileType`,
`TypstFileType`, `TreeFileType`.

### Positions

A position is `offset:line:column`, all three counting from **1**, and
`offset` counts **Unicode scalar values, not bytes** — Agda's lexer runs on a
Haskell `String`. In Rust that is `chars().count()`, never `str::len()`.

An interval is `start-end` with **`end` exclusive**, so `iLength = end.offset
- start.offset`. Zero-width intervals are normal: every virtual layout token
has `start == end`. A missing range prints as a single `-`.

### Token lines

| kind | fields | Haskell constructor |
|---|---|---|
| `kw` | interval, keyword | `TokKeyword` |
| `id` | interval, name | `TokId` |
| `qid` | span, `part`… | `TokQId` |
| `qual` | span, qualifiable, interval, `part`… | `TokQual` |
| `lit` | range, literal-kind, value | `TokLiteral` |
| `sym` | interval, symbol | `TokSymbol` |
| `str` | interval, text | `TokString` (pragma payload) |
| `tex` | interval, text | `TokTeX` |
| `markup` | interval, text | `TokMarkup` |
| `comment` | interval, text | `TokComment` |
| `dummy` | `-` | `TokDummy` |
| `eof` | interval | `TokEOF` |

* **keyword** and **symbol** are the Haskell constructor names from
  `Agda.Syntax.Parser.Tokens`, verbatim: `KwLet`, `KwOPTIONS`, `SymDot`,
  `SymVirtualSemi`. Constructors carrying a `Bool` print it Haskell-style with
  a space: `SymDoubleOpenBrace True`, `SymOpenIdiomBracket False`. This
  matches the port's naming rule (PORTING.md keeps Haskell spellings), so a
  Rust `Debug`-style formatter over the ported enum reproduces it directly.
* **`part`** is `<interval>=<name>`. For `A.B.x` there are three parts whose
  *intervals* cover `A.`, `B.` and `x` (i.e. include the trailing dot) but
  whose *names* are `A`, `B`, `x`.
* **span** is the convex hull of all the parts' intervals, printed like an
  interval.
* **literal-kind / value**:

  | kind | value |
  |---|---|
  | `LitNat` | decimal digits (`0x1F` in the source dumps as `31`) |
  | `LitWord64` | decimal digits |
  | `LitFloat` | the IEEE-754 double **bit pattern**, 16 lowercase hex digits |
  | `LitString` | the decoded string, escaped (see below) |
  | `LitChar` | the decoded character, escaped |

  Floats are dumped as bits deliberately: `show :: Double -> String` in
  Haskell and `{}` on `f64` in Rust disagree on exponent formatting, and the
  point of the oracle is to compare the *value*. Rust emits
  `format!("{:016x}", bits)`.

### Metadata lines

```
#warn<TAB><ParseWarning constructor><TAB><range>[<TAB><message>]
#error<TAB>ParseError<TAB><position><TAB><message><TAB><previous token>
#error<TAB>OverlappingTokensError<TAB><range>
#error<TAB>InvalidExtensionError<TAB><file><TAB><ext>…
#error<TAB>ReadFileError<TAB><message>
#error<TAB>Exception<TAB><message>
```

`<message>` is whitespace-collapsed to a single line before escaping. The
corpus root is stripped from messages that embed a file name (the UTF-8
`DecodingError` does), so dumps do not depend on where the corpus lives.

`Exception` is the catch-all: anything the `Agda` library throws outside the
`PM` monad. Today the only corpus instance is the UTF-8 decoding failure on
`test/Fail/Issue4506.agda`.

### Escaping

Applies to every payload field that comes from the source text (`id`, `part`
names, `str`, `tex`, `markup`, `comment`, `LitString`, `LitChar`, messages):

| input | output |
|---|---|
| `\` | `\\` |
| newline / CR / tab | `\n` / `\r` / `\t` |
| other C0 control, DEL | `\xHH` (two **lowercase** hex digits) |
| lone surrogate `U+D800..U+DFFF` | `\uHHHH` (four lowercase hex digits) |
| anything else | literal UTF-8, unescaped |

Ordinary non-ASCII is *not* escaped: `→` and `⦃` appear as themselves, which
keeps the dumps readable and diffable.

The surrogate case is real, not defensive: `test/Fail/Issue4999.agda` contains
`'\xD800'`, and Agda's lexer decodes it into a Haskell `Char` that has no
UTF-8 encoding at all (before this escape existed, the oracle died with
`commitBuffer: invalid argument (cannot encode character '\55296')`). **This
is a design constraint on the Rust lexer**: `char` cannot hold a surrogate, so
the value of a character literal must be carried as `u32`, and
`primNatToChar`-style escapes must not be validated away at lex time.

### Example

`Ex.agda`:

```agda
module Ex where
-- greeting
open import A.B

f : Set → Set
f x = x
```

dumps as (tabs shown as `<TAB>`):

```
#agda-tokens<TAB>1
#file<TAB>Ex.agda
#filetype<TAB>AgdaFileType
sym<TAB>1:1:1-1:1:1<TAB>SymOpenVirtualBrace
kw<TAB>1:1:1-7:1:7<TAB>KwModule
id<TAB>8:1:8-10:1:10<TAB>Ex
kw<TAB>11:1:11-16:1:16<TAB>KwWhere
comment<TAB>17:2:1-28:2:12<TAB>-- greeting
sym<TAB>29:3:1-29:3:1<TAB>SymOpenVirtualBrace
sym<TAB>29:3:1-29:3:1<TAB>SymCloseVirtualBrace
sym<TAB>29:3:1-29:3:1<TAB>SymVirtualSemi
kw<TAB>29:3:1-33:3:5<TAB>KwOpen
kw<TAB>34:3:6-40:3:12<TAB>KwImport
qid<TAB>41:3:13-44:3:16<TAB>41:3:13-43:3:15=A<TAB>43:3:15-44:3:16=B
sym<TAB>46:5:1-46:5:1<TAB>SymVirtualSemi
id<TAB>46:5:1-47:5:2<TAB>f
sym<TAB>48:5:3-49:5:4<TAB>SymColon
id<TAB>50:5:5-53:5:8<TAB>Set
sym<TAB>54:5:9-55:5:10<TAB>SymArrow
id<TAB>56:5:11-59:5:14<TAB>Set
sym<TAB>60:6:1-60:6:1<TAB>SymVirtualSemi
id<TAB>60:6:1-61:6:2<TAB>f
id<TAB>62:6:3-63:6:4<TAB>x
sym<TAB>64:6:5-65:6:6<TAB>SymEqual
id<TAB>66:6:7-67:6:8<TAB>x
#end<TAB>ok<TAB>22
```

Note `→` at `54:5:9-55:5:10`: one character, three bytes.

### Behaviours the Rust lexer must reproduce

These are properties of `tokensParser`, established by reading
`Agda/Syntax/Parser/{Lexer.x,LexActions.hs,Layout.hs,Parser.y}` and confirmed
over the whole corpus. They are easy to get wrong.

1. **No `eof` token, and no closing virtual braces at end of file.** Happy's
   `Tokens : TokensR Token | {- empty -}` production stops at `TokEOF`, which
   is the parser's end marker, and `returnEOF` does not unwind the layout
   stack (the `}` at EOF is produced by the *grammar*'s `vclose`, via
   `popLayout` on parse error, not by the lexer). So a well-formed file's dump
   simply ends with its last real token. The `eof` and `dummy` kinds are
   specified for completeness; they do not occur in this stream.
2. **Virtual braces from the offside rule *are* present** — `{` when a layout
   block opens, `;` at each entry, `}` when a line dedents. See the
   `SymOpenVirtualBrace`/`SymCloseVirtualBrace`/`SymVirtualSemi` triple at
   `29:3:1` in the example, which closes the empty `where` block of `module Ex`.
3. **Attributes are not lexed as a unit.** `@0` is `SymAs` followed by
   `LitNat 0`; the parser assembles attributes afterwards. Likewise
   `@(tactic t)` is `SymAs`, `SymOpenParen`, …
4. **ASCII `}}` is two `SymCloseBrace`.** There is a `SymDoubleOpenBrace
   False` for `{{` but no `SymDoubleCloseBrace False`; the Unicode `⦃`/`⦄`
   pair does produce both with `True`. (Corpus: 730 `SymDoubleOpenBrace
   False`, 0 `SymDoubleCloseBrace False`, 314 of each `True`.)
5. **Numeric literals are evaluated**, not kept as source text: `0x1F` is
   `LitNat 31`.
6. Warnings, not errors, for overlapping literate/code tokens; they land in
   `#warn` lines after the token list.
7. **`to` is an identifier, not a keyword.** `KwTo` is produced only in the
   `imp_dir_` lex state, and that state is pushed by the *grammar*
   (`beginImpDir : {- empty -} {% pushLexState imp_dir }` in `Parser.y`), not
   by the lexer. `tokensParser` runs no such action, so in this token stream
   `open Foo renaming (Bar to Baz)` lexes as
   `KwRenaming SymOpenParen id(Bar) id(to) id(Baz) SymCloseParen`. Emitting
   `KwTo` from `ragda --dump-tokens` is a bug. (`imp_dir_` is the only
   parser-pushed state that changes tokenisation; `pragma_`/`fpragma_`,
   `bol_`, `layout_` and `empty_layout_` are all entered by the lexer itself
   and *are* exercised.)

---

## 3. The driver: `scripts/oracle-tokens.sh`

```sh
scripts/oracle-tokens.sh                        # default corpus, cached
scripts/oracle-tokens.sh --corpus DIR --out DIR
scripts/oracle-tokens.sh --force                # ignore the cache
scripts/oracle-tokens.sh -j 16
scripts/oracle-tokens.sh --check ./target/release/ragda
```

Defaults: corpus `$AGDA_REFERENCE_REPO/test/Succeed`, output
`oracle-data/tokens`, jobs = CPU count.

Output layout:

```
<out>/data/<relpath>.tokens   one dump per corpus file
<out>/manifest.tsv            #oracle <version>, then relpath, sha256, status, ntokens
<out>/errors.tsv              the rows with status != ok
<out>/mismatches.tsv          --check only, one relpath per disagreement
```

**Caching.** The manifest is the cache. A file is re-lexed only if its
sha256 changed, its dump is missing, or the manifest's `#oracle` line
(format version + Agda version) differs from the current oracle's. Bumping
`formatVersion` in `Main.hs` therefore invalidates everything, which is what
you want when the format changes.

**Parallelism.** The to-do list is split into `--jobs` chunks and each chunk
is handed to one oracle process via `--files-from`, so process start-up is
paid once per core rather than once per file.

**Safety.** `--out` is made absolute and refused if it lies inside the corpus;
the reference checkout is only ever read. (This was a real bug during
development: a relative `--out-dir` combined with the oracle's `chdir` wrote a
directory into `~/agda/test`.)

**Comparing `ragda`.** `--check BIN` runs, from inside the corpus,
`BIN --dump-tokens <relpath>` for every manifest entry and diffs stdout
against the stored dump. Relative paths are used so the `#file` header matches
byte for byte. The script exits 2 if anything differs. The contract for
`ragda --dump-tokens`:

* one file argument; the dump goes to stdout;
* `#file` is the argument **as given**, escaped;
* exit status 0 even when the file does not lex — a lexer error is reported
  *in* the dump as `#error` + `#end<TAB>error`, because that is data we want
  to compare, not a harness failure.

### Regenerating from scratch

```sh
tools/oracle/build.sh
scripts/oracle-tokens.sh --force                                    # Succeed
scripts/oracle-tokens.sh --corpus ~/agda/test --out oracle-data/tokens-all --force
```

`oracle-data/` is generated; it should be gitignored (it is 19 MB for
`test/Succeed`, 35 MB for all of `test/`) and regenerated on demand. It is
byte-for-byte reproducible: two `--force` runs over `test/` produce identical
trees.

---

## 4. Corpus results

Reference: Agda 2.9.0 (`~/agda`), oracle format 1, 8 jobs, M-series laptop.

### `~/agda/test/Succeed`

| | |
|---|---|
| files | 2069 |
| lexed successfully | 2069 (100%) |
| tokens | 445 162 |
| wall clock (cold, 8 jobs) | < 1 s |
| cached re-run | 0.3 s |
| dump size | 19 MB |

### All of `~/agda/test`

| | |
|---|---|
| files | 4923 (`.agda` and every `.lagda*` flavour) |
| lexed successfully | 4916 |
| lexer errors | 6 |
| exceptions | 1 |
| tokens | 751 132 |
| wall clock, 8 jobs | 1 s |
| wall clock, 1 job | 2 s (≈ 2500 files/s, ≈ 375 k tokens/s) |
| dump size | 35 MB |

By file type: 4820 `AgdaFileType`, 76 `TexFileType`, 10 `MdFileType`,
5 `RstFileType`, 5 `OrgFileType`.

Token kinds over the whole corpus: 331 233 `sym`, 328 416 `id`, 53 308 `kw`,
17 538 `comment`, 6666 `qid`, 6420 `str`, 5246 `lit`, 1697 `tex`, 600
`markup`, 8 `qual` — plus 5 `#warn OverlappingTokensWarning`. Literals split
4127 `LitNat`, 827 `LitString`, 219 `LitFloat`, 73 `LitChar`.

Constructor coverage: 74 of the 78 `Keyword` constructors and 29 of the 31
distinct `Symbol` values occur. The absentees are `KwCoData`,
`KwETA_EQUALITY`, `KwLINE`, `KwTo` (the last is unreachable here — property 7
below), `SymDoubleCloseBrace False` (unreachable — property 4) and
`SymEndComment`. So a Rust lexer that passes this corpus has had essentially
every token constructor exercised.

### The seven files Agda's own lexer rejects

These are the interesting ones — each is a `Fail` test that fails *at lexing*,
so the Rust lexer must reject them too, ideally at the same position.

| file | oracle output |
|---|---|
| `Fail/Issue1125.agda` | `#error ParseError 107:6:4` (empty message, prev token `A-}`) — misplaced `-}` |
| `Fail/Issue2870.agda` | `#error ParseError 103:5:3 Lexical error (unprintable character):` |
| `Fail/Issue3962.agda` | `#error ParseError 268:12:8 Unterminated '{-'` |
| `Fail/Tabs.agda` | `#error ParseError 61:5:1 Lexical error (you may want to replace tabs with spaces):` |
| `Fail/TabsInPragmas.agda` | `#error ParseError 5:1:5` same, inside `{-# OPTIONS`|
| `interaction/Token-highlighting-with-parse-error.agda` | `#error ParseError 1:1:1` (empty message, prev token `#-}`) |
| `Fail/Issue4506.agda` | `#error Exception DecodingError "Fail/Issue4506.agda"` — the file is not valid UTF-8; the failure is in `Agda.Utils.IO.UTF8.readTextFile`, before the lexer |

Everything else in `test/Fail` lexes fine and fails later, in the parser, the
scope checker or the type checker — i.e. it is corpus for stages 2 and 3, not
stage 1.

---

## 5. Where this goes next

The oracle generalises along two axes: deeper stages, and wider corpora.

### Stage 2 — concrete syntax (`agda-cst 1`)

Add a `--mode cst` to the same program, swapping `tokensParser` for
`moduleParser` (`Agda.Syntax.Parser.moduleParser :: Parser Module`). Every
type in `Agda.Syntax.Concrete` derives `Show`, so a faithful structural dump
is cheap to produce; the work is in making it *stable and comparable*:

* Do **not** use derived `Show` directly. It is a single enormous line, it
  bakes in Haskell record syntax, and it would force the Rust side to imitate
  GHC's `showsPrec` parenthesisation. Emit an indented s-expression instead —
  one node per line, `<indent><Constructor>\t<range>\t<scalar fields>` with
  children on following lines — which diffs *locally*: a wrong precedence
  decision shows up as a few changed lines, not one changed 200 kB line.
* Ranges use the same `offset:line:column` grammar as the token format, so
  the two dumps are cross-checkable.
* `Agda.Syntax.Concrete` names are `Name`/`QName` with `NameParts`; dump the
  parts, not the pretty-printed form, or you lose the operator-section
  information that fixity resolution depends on.
* Parse *errors* matter as much as parse trees here: `test/Fail` has 1850
  `.err` golden files that Agda's own suite already diffs. Stage 2's error
  lines should carry position + message so we can compare against those.
* Corpus split: `test/Succeed` (2069) should parse; the `Fail` cases that
  currently lex fine but do not parse give us the negative cases for free —
  the oracle labels them, so the harness never needs a hand-maintained
  expected-failure list.

Two extra knobs worth having at that point: `--mode cst-after-fixity` (run
`Agda.Syntax.Concrete.Operators` so operator parsing is exercised
separately from the Happy grammar), and a `--kill-ranges` flag to compare
tree shape alone when a range discrepancy is known and not yet fixed.

### Stage 3 — scope checking and type checking

Here the oracle stops being a library call and becomes the `agda` binary,
because the interesting output is the *outcome*, not a data structure:

* Run `agda --no-libraries --ignore-interfaces --no-default-libraries FILE`
  and record exit status, the error's position and its message, plus the
  warnings. Agda's own suite already has the goldens: 1850 `.err` files in
  `test/Fail`, 160 `.warn` files in `test/Succeed`, 523 `.out` files in
  `test/interaction`.
* Compare in tiers, because message text will differ long before behaviour
  does: (a) accepted vs rejected — must match; (b) error *class* and position
   — should match; (c) exact message text — aspirational.
* For a finer-grained oracle than pass/fail, `agda --interaction` +
  `Cmd_load` yields the highlighting info (aspect + range per identifier),
  which is effectively a dump of the scope checker's name resolution and can
  be compared per-range without depending on message wording.
* Serialised interfaces (`.agdai`) are the wrong oracle: the format is
  version-locked and full of hashes.

### Wider corpora

`--corpus` takes any directory, so the same harness runs over
`~/agda/std-lib`, `~/cubical`, `~/cubical-categorical-logic` and
`~/agda/test/LibSucceed`. Those are the ones with the deep operator sections
and the big literate files; run them before believing a green `test/`.

### Mikan

`~/mikan` is a checkout but has **no `dist-newstyle`** — the library is not
built, so there is no Mikan oracle yet. Once `cabal build lib:Mikan` has been
run there, `build.sh` generalises with a module-prefix substitution
(`Agda.Syntax.Parser` → `Mikan.Syntax.Parser`) and a `--dialect` flag on both
the oracle and `ragda`; the dump format needs no change, since the divergences
(`Set` → `Type`, the extra `Packaging` keywords) are new constructor names in
the same `kw` lines.

---

## 6. Maintenance notes

* **Bump `formatVersion` in `tools/oracle/Main.hs` for any format change.**
  It is written into `manifest.tsv`, so every dump is regenerated
  automatically and nobody diffs v1 data against a v2 `ragda`.
* The oracle never writes into the reference checkout, and `build.sh` never
  builds it. If you are told to rebuild Agda, that is a real multi-hour
  rebuild — say so before starting it.
* A single pathological file cannot take down a batch: both the dump and the
  write are wrapped, yielding `#error Exception` / status `writefail`.
* Determinism is a property we rely on and should keep testing: two `--force`
  runs over `test/` must produce identical trees (`diff -r`).

# The upstream test suites, precisely

This document is the specification that `crates/conformance` implements and that
the rest of the port is graded against. Every claim here carries a `file:line`
reference into the reference repositories:

| Symbol | Default path | Env var |
|---|---|---|
| `$AGDA` | `~/agda` | `AGDA_REFERENCE_REPO` |
| `$MIKAN` | `~/mikan` | `MIKAN_REFERENCE_REPO` |

References of the form `test/Utils.hs:305` are relative to `$AGDA` unless the
path is prefixed with `mikan:`. Line numbers are for the checkouts present on
this machine (both at version 2.9.0, `$AGDA/Agda.cabal:3`, `$MIKAN/Mikan.cabal:3`).

Third-party references are to `tasty-silver-3.3.2`
(`~/.cabal/packages/hackage.haskell.org/tasty-silver/3.3.2/`), which supplies the
golden-test machinery.

---

## 1. How upstream runs at all

`make test` builds `agda` and runs a single `tasty` binary, `test/Main.hs`, plus
two Makefile-driven suites (`test/interaction`, `test/lib-interaction`) that are
*not* part of the tasty tree (`$AGDA/Makefile:513-516`, `:586-589`).

The tasty tree is assembled in `test/Main.hs:68-91`:

```
all/
  BuildFail  BuildSucceed  Succeed  Fail  Bugs  Interactive
  UserManual  LaTeXAndHTML  Internal  Compiler  LibSucceed  CubicalSucceed
```

### 1.1 The binary under test

`getAgdaBin` (`test/Utils.hs:189-197`) reads `$AGDA_BIN`, falling back to the
name `agda` on `$PATH`. `$AGDA_ARGS` is word-split and *prepended* to every
argument list (`test/Utils.hs:123,126`). Sub-processes are spawned with
`create_group = True` and an explicit `cwd` (`test/Utils.hs:90-98`); the cwd for
the tasty suites is the repository root, which is why every test path in the
sources begins with the literal `test/`.

### 1.2 Exit codes

`Agda.Interaction.ExitCode` (`src/full/Agda/Interaction/ExitCode.hs:13-25`):

| Code | Meaning |
|---|---|
| 0 | success |
| 1 | `UnknownError` |
| 42 | `TCMError` — an ordinary type/scope/parse error |
| 71 | `OptionError` |
| 113 | `CommandError` |
| 120 | `ImpossibleError` — `__IMPOSSIBLE__` |

The distinction 42-vs-anything-else is load-bearing for the `Fail` suite
(§3.2). Any other non-zero code (including a signal death) is `AgdaFailure code
Nothing` (`test/Utils.hs:178`).

### 1.3 Per-case side files

`helperExtensions` (`test/Utils.hs:199-207`) — `.flags`, `.warn`, `.err`,
`.in`, `.out`. In addition the drivers use `.vars`, `.options`, `.compile`,
`.dot.orig`.

* **`X.flags`** — read whole, `words`-split, appended to the argument list
  (`test/Utils.hs:149-151,160`). Absent file = no extra flags.
* **`X.vars`** — one `NAME=value` per line, *added to* (not replacing) the
  environment (`test/Utils.hs:153-158,181-183`). A line without `=` sets the
  variable to the empty string.

### 1.4 Discovery and ordering

`getAgdaFilesInDir` (`test/Utils.hs:223-263`):

1. Find files with an Agda extension, recursively (`Rec`) or at depth 0
   (`NonRec`) (`test/Utils.hs:252`).
2. Agda extensions are `agdaFileExtensions = ".agda" : literateExts`
   (`src/full/Agda/Syntax/Parser.hs:183-184`), i.e.
   `.agda .lagda .lagda.rst .lagda.tex .lagda.md .lagda.org .lagda.tree .lagda.typ`
   (`src/full/Agda/Syntax/Parser/Literate.hs:98-114`). Longest suffix wins
   (`stripAnyOfExtensions`, `src/full/Agda/Utils/FileName.hs:169-170`).
3. Key the result on the extension-stripped path. **Two Agda files whose paths
   differ only by extension collapse into one test case** (`Map.fromList`,
   `test/Utils.hs:230-232`).
4. Order: cases whose `.agda`/`.err`/`.in`/`.out`/`.warn` mtime is younger than
   7 days come first, youngest first; the rest alphabetically
   (`test/Utils.hs:244-249,262-263`). Purely a heuristic to surface interesting
   tests early — **we do not reproduce it**; the harness sorts by path so that
   runs are deterministic and diffable.

Test names: `asTestName` (`test/Utils.hs:266-268`) = path relative to the test
dir, extension dropped, directory separators replaced by `-`. So
`test/Succeed/OpaqueImport/A.agda` is named `OpaqueImport-A`, and its full tasty
path is `/all/Succeed/OpaqueImport-A`.

### 1.5 Output normalisation (`cleanOutput`)

This is the single most important thing to get right. `cleanOutput'`
(`test/Utils.hs:305-345`) applies these regex substitutions **in order** with
`foldl`, to stdout and stderr separately, before any comparison. Regexes are
POSIX (`regex-tdfa`), so matching is leftmost-**longest**, and `.` matches any
character including `/`.

| # | Pattern | Replacement | Note |
|---|---|---|---|
| 1 | `<basename of $AGDA_BIN>` | `agda` | only when that basename is not already `agda` (`:313`) |
| 2 | `[^ (]*test.Fail.` | `` | `:314` |
| 3 | `[^ (]*test.Succeed.` | `` | `:315` |
| 4 | `[^ (]*test.Common.` | `` | `:316` |
| 5 | `[^ (]*test.Bugs.` | `` | `:317` |
| 6 | `[^ (]*test.LibSucceed.` | `` | `:318` |
| 7 | `\\` | `/` | backslash → slash, *before* the `$PWD` rule (`:319-322`) |
| 8 | `<$PWD, slashified>.test` | `..` | `:323` |
| 9 | `/[^ ]*/MAlonzo/Code/` | `«path»/MAlonzo/Code/` | `:324` |
| 10 | `\.hs(:[[:digit:]]+){2}` | `.hs:«line»:«col»` | `:325` |
| 11 | `at .+[(]node:internal[^)]+[)]` | `at «NodeJS internals»` | `:327` |
| 12 | `Node[.]js v[0-9.]+` | `Node.js «NodeJS version»` | `:328` |
| 13 | `Agda.Version.package` (literal) | `«Agda-package»` | the cabal unit-id, e.g. `Agda-2.9.0-inplace` (`:329`, `src/setup/Agda/Version.hs:25-26`) |
| 14 | `Agda?-[.0-9]+(-[[:alnum:]]+)?` | `«Agda-package»` | catches `Agd-…` too (`:341`) |
| 15 | `[^ (]*lib.prim` | `agda-default-include-path` | `:342` |
| 16 | `‛` `’` `‘` `` ` `` | `'` | `:343` |

Notes that matter for a reimplementation:

* **`multiline` is on.** `mkRegex` (`test/Utils.hs:301-303`) compiles with
  `regex-tdfa`'s `defaultCompOpt`, which sets `multiline = True`
  (`regex-tdfa-1.3.2.2/lib/Text/Regex/TDFA/Common.hs:160-165`); per that
  module's own documentation (`:92-96`), "inverted bracket expressions `[^` and
  `.` never match newline". So `[^ (]*` and `.` stop at a line break. Getting
  this wrong is not academic: without it, rule 2 applied to an error message
  containing two absolute paths deletes everything between them, and about 280
  `Fail` cases silently mis-compare. Since no pattern uses `^`, `$` or an
  explicit newline, applying the whole list line by line is equivalent, and that
  is what `crates/conformance/src/normalise.rs` does.
* Rules 2-6 and 15 eat a whole maximal run of non-`space`, non-`(` characters —
  i.e. an absolute path — up to and including the character after
  `Fail`/`Succeed`/`prim`/…. The `.` in `test.Fail.` is a wildcard, so it
  matches `test/Fail/` on Unix and `test\Fail\` on Windows.
* Rule 13 cannot be reproduced faithfully without knowing the cabal unit-id of
  the binary under test. The harness exposes `--package-name <s>` for it and
  defaults to skipping the rule; rule 14 catches the common shapes anyway.
* The replacement text contains real Unicode guillemets (U+00AB/U+00BB).

### 1.6 Golden comparison (`textDiff`)

`textDiff` (`test/Utils.hs:361-367`) compares `T.words golden == T.words actual`.
That is: **all whitespace is insignificant** — leading, trailing, runs, and line
breaks alike. Two outputs are equal iff their whitespace-delimited token
sequences are equal (Haskell `isSpace`, so Unicode spaces count too).
`textDiffWithTouch` (`:372-383`) is the same predicate plus an mtime `touch` on
mismatch, which only feeds the ordering heuristic of §1.4.

`goldenVsAction'` (`test/Utils.hs:392-406`) is the same word-wise comparison for
suites that use it (Compiler, LaTeXAndHTML).

If a golden file **does not exist**, tasty-silver reports the test as such
(interactive mode offers to create it); it is not a pass. The harness reports
`error(no-golden)`.

### 1.7 `printProgramResult`

Several golden files embed a whole program result. The format is tasty-silver's
`printProcResult` (`tasty-silver-3.3.2/Test/Tasty/Silver.hs:137-146`):

```
ret > ExitFailure 120
out > first line of stdout
out > second line of stdout
err > first line of stderr
```

Precisely: `T.unlines` of `"ret > " <> show exitcode`, then, if stdout is
non-empty, each line of `T.splitOn "\n"` prefixed with `"out > "` (bare `out >`
for an empty line), then likewise `err >`. `show` of the exit code is
`ExitSuccess` or `ExitFailure <n>`. Example golden: `test/Fail/ImpossibleVerbose.err`.

### 1.8 Disabling tests

`test/Main.hs:57-63` computes a list of `RegexFilter`s and passes it to
`TM.defaultMain1` (`tasty-silver-3.3.2/Test/Tasty/Silver/Interactive.hs:92-97`),
which uses `checkRF False filters` (`.../Filter.hs:100-122`) as the *is-disabled*
predicate. So an `RFInclude p` in one of these lists means **disable every test
whose tasty path matches the unanchored POSIX regex `p`**.

| List | Applied when | Source |
|---|---|---|
| `fdebugTestFilter` | binary not built with `-fdebug` | `Main.hs:96-101`; per-suite lists at `Succeed/Tests.hs:43-89`, `Fail/Tests.hs:104-123`, `Compiler/Tests.hs:110-124` |
| `execTestFilter` | `$AGDA_NO_EXEC` set | `Main.hs:103-108`; `Succeed/Tests.hs:100-127`, `Fail/Tests.hs:127-132` |
| `testsWithSystemDeps` | not run from the Makefile | `Main.hs:114-119` (LaTeX, ICU, stdlib compiler tests) |
| `makefileDependentTests` | not run from the Makefile | `Main.hs:123-124` (`Succeed/ExecAgda`) |
| `alwaysDisabledTests` | always | `Main.hs:126-132`; `Compiler/Tests.hs:79-106`, `LibSucceed/Tests.hs:21-23`, `LaTeXAndHTML/Tests.hs:50-51` |

A Rust port has no `-fdebug` build flag and (for now) no GHC/node backends, so
the harness applies `fdebugTestFilter` and `execTestFilter` by default and counts
those cases as `skipped`, with the matching pattern recorded. `--fdebug` and
`--exec` turn them back on.

---

## 2. `test/Succeed` — must typecheck

Driver `test/Succeed/Tests.hs:135-205`. Discovery: **recursive** over
`test/Succeed` (`:29`).

Invocation (`:167-180`), in order:

```
-v0 -i test/Succeed -itest/ <file>
-vimpossible:10 -vwarning:1 --double-check
--ghc-flag=-outputdir=<fresh system temp dir>
--no-libraries          # --no-default-libraries for the single test Issue481
--ignore-interfaces --vim
<contents of X.flags>
```

`--ignore-interfaces --vim` come from `extraOpts` at `:31`. The temp dir is
per-test and removed afterwards (`:165`).

Verdict (`:182-198`, `:200-205`), where `warn` = stdout contains the literal
`warning: -W[no]` (`test/Utils.hs:186-187`):

| Condition | Actual text |
|---|---|
| exit 0, no `X.warn` file, no warning | `AGDA_SUCCESS\n\n` |
| exit 0, and (`X.warn` exists or warning printed) | cleaned **stdout**, verbatim |
| exit ≠ 0 | `AGDA_UNEXPECTED_FAIL\n\n` + `printProgramResult` |
| `Issue481` only: dot output differs from `Issue481.dot.orig` | `AGDA_WRONG_DOT_OUTPUT\n\n` + the dot file |

Golden (`:158-161`): the contents of `X.warn` if that file exists, otherwise the
synthetic string `AGDA_SUCCESS\n\n`.

Consequences worth stating plainly:

* A `Succeed` case with no `.warn` file passes iff the binary exits 0 **and**
  prints nothing that contains `warning: -W[no]`; under `-v0` a clean run prints
  nothing at all, so *a program that always exits 0 in silence passes every such
  case*. This is why the harness will not accept a pass from a binary that has
  not declared what it implements (§6.2).
* A `Succeed` case *with* a `.warn` file is a genuine golden test on stdout.
* `Issue481` (`:174-176,183-191`) additionally reads `Issue481.dot` from the cwd.

Counts: 2069 cases in `$AGDA` (after the base-name collapse of §1.4), of which
161 have a `.warn` golden and 101 have a `.flags` file; 1578 in `$MIKAN`.

## 3. `test/Fail` — must be rejected

Driver `test/Fail/Tests.hs:56-84`, `:278-293`. Discovery: **non-recursive** over
`test/Fail` (`:29`), plus one hard-coded case in a subdirectory,
`test/Fail/Issue7678/Issue7678.agda` (`:32,40`), plus six "customised" tests
(`:41-50`, §3.3).

Invocation (`:79-83`):

```
-v0 -vwarning:1 -i test/Fail -itest/ <file>
--ignore-interfaces --no-libraries --double-check
<contents of X.flags>
```

Verdict (`expectFail`, `:283-293`):

| Condition | Actual text |
|---|---|
| exit 0 | `AGDA_UNEXPECTED_SUCCESS\n\n` + `printProgramResult` |
| exit 42 (`TCMError`) | cleaned **stdout**, verbatim |
| any other non-zero exit | `printProgramResult` (i.e. `ret > …` / `out > …` / `err > …`) |

Golden: `X.err` (`:73,75`), compared word-wise per §1.6.

**Note the two corrections to the folklore description of this suite.** The
error text is taken from **stdout**, not stderr — Agda prints diagnostics on
stdout — and stderr only ever appears in a golden file for the *non-42* exit
codes, via `printProgramResult`. Of the 1850 `.err` goldens in `$AGDA`, 15 begin
with `ret >`, i.e. record a non-`TCMError` failure; the rest are bare error
messages.

Counts: 1850 files at the top level of `test/Fail`, plus `Issue7678` and the six
customised tests of §3.3 = **1857** cases (`$MIKAN`: 1503).

### 3.1 What a `.err` file looks like

```
$ cat test/Fail/Issue1146.err          # a TCMError, exit 42
Issue1146.agda:8,10-11: error: [UnequalTerms]
…
```
Paths have been shortened by rule 3 of §1.5 (`[^ (]*test.Fail.` → nothing).

### 3.2 Exit-code sensitivity

Because 42 selects "stdout only" and everything else selects the full
`printProgramResult` dump, our implementation has to reproduce Agda's exit-code
taxonomy (§1.2) to pass this suite, not merely fail.

### 3.3 The customised `Fail` tests

`test/Fail/Tests.hs:41-50` — six cases in `test/Fail/customised/` that are not
plain single-file runs:

| Name | What is special | Source |
|---|---|---|
| `Issue7953` | loads `customised/Issue7953/Test.agda`, `--no-default-libraries` | `:135-158` |
| `Issue6465` | two include paths | `:160-183` |
| `Issue4671` | golden depends on filesystem case-sensitivity: `Issue4671.err.case-{in,}sensitive` | `:88-99,185-204` |
| `iSSue5508` | same, `iSSue5508.err.case-{in,}sensitive` | `:206-228` |
| `Issue2649` | runs Agda three times; only the third is compared | `:230-247` |
| `NestedProjectRoots` | runs three times (no interfaces / build interface / with interface) and concatenates all three outputs into one golden | `:249-276` |

## 4. `test/Bugs` — known-bad, pinned

Driver `test/Bugs/Tests.hs:34-79`. Non-recursive (`:26`).

```
-v0 -i test/Bugs -itest/ <file> --ignore-interfaces --no-libraries -vwarning:1
<contents of X.flags>
```

Three-valued golden (`:50-56`): if `X.warn` exists → expect `TestWarning` with
that text; else if `X.err` exists → expect `TestFailure` with that text; else
expect success. Both files at once is an error (`:53`). Actual (`:64-67`):
success with no warning / success with warning (cleaned stdout) / failure
(`AGDA_FAILURE\n\n` + `printProgramResult`). Comparison is `textDiff` on the
*printed* form of both sides (`:41`), so a case with an `.err` golden **passes
when Agda fails in exactly the pinned way**. 15 cases in `$AGDA`, 10 in `$MIKAN`.

## 5. The remaining suites

### 5.1 `test/LibSucceed` (25 cases, agda only)

`test/LibSucceed/Tests.hs:54-93`. Recursive; four path fragments are excluded as
being imported helpers rather than tests (`:26-35`). Like `Succeed` but:
`-i std-lib/src`, **no** `--ignore-interfaces` (the Makefile deletes the
interfaces instead, `:76-78`), and GHC RTS options `+RTS -H1G -M1.5G -RTS`
(`:47-48`). Golden is always the synthetic `AGDA_SUCCESS` — there is no golden
file and no `.warn` handling (`:71-72,91-93`). Requires the `std-lib` submodule.

### 5.2 `test/CubicalSucceed` (1 case)

`test/CubicalSucceed/Tests.hs:47-88`. Identical in shape to LibSucceed, with
`-i cubical --cubical` and the same RTS caps (`:40-41,72-79`). Requires the
`cubical` submodule. **Disabled wholesale in Mikan**
(`mikan:test/CubicalSucceed/Tests.hs:21-26`).

### 5.3 `doc/user-manual` (`UserManual`, 54 cases)

`test/UserManual/Tests.hs:31-49`. Reuses `mkSucceedTest` with `--ignore-interfaces`
as the *only* extra option — notably **not** `--vim`, and deliberately not
re-checking interfaces (`:40-45`). Recursive over `doc/user-manual`, skipping
`.tex` files (they belong to the LaTeX suite, `:35`) and anything under `_build`
(`:36-37`).

### 5.4 `test/Compiler` (137 simple + 10 stdlib + 1 special, per backend)

`test/Compiler/Tests.hs`. The suite is a *product*: for each enabled backend
(`MAlonzo Lazy`, `MAlonzo StrictData`, `MAlonzo Strict` when GHC ≥ 9, and
`JS {CJS,ES6} × {NonOptimized,Optimized,MinifiedOptimized}` when `node` is on
`$PATH`) it runs every case (`:66-69,134-161`). So the nominal case count is
137 × (3 + 6) ≈ 1233 plus stdlib and special.

Per case (`:271-330`): compile with `--ignore-interfaces --no-libraries
--compile-dir <tmp> -v0 -vwarning:1` plus the backend flags (`:311-325`), then,
unless the `.options` file says otherwise, **execute the produced program** with
the `.inp` file on stdin (`:243-268`) and concatenate its output. Golden is
`X.out` (`:283`), prefixed with `COMPILE_FAILED` / `COMPILE_SUCCEEDED` /
`EXECUTED_PROGRAM` and `printProgramResult` (`:355-358`). `X.options` is a
Haskell `read` of a `TestOptions` record (`:332-336`) — a Haskell value literal,
which any reimplementation has to parse.

Out of scope for the Rust port until there is a backend; the harness discovers
the cases and reports them as `skipped(no-backend)` unless `--suite Compiler` is
requested explicitly.

### 5.5 `test/LaTeXAndHTML` (1 fail + 91 succeed, × 3 kinds)

`test/LaTeXAndHTML/Tests.hs:69-264`. For every input, an `HTML` test; for
`.lagda`/`.lagda.tex` inputs additionally `LaTeX` and `QuickLaTeX`
(`--only-scope-checking`) (`:85-97,155-160`). The golden is the *generated file*
(`X.html`, `X.tex`, `X.quick.tex`, or `X.md`/`.rst`/`.org`/`.tree` depending on
the input's prefix, `:141-152`), compared word-wise. LaTeX kinds additionally run
`pdflatex`/`xelatex`/`lualatex` unless `$DONT_RUN_LATEX` is set (`:206-224`),
and `X.compile` narrows that list (`:167-169`).

### 5.6 `test/Interactive` (3 cases)

`test/Interactive/Tests.hs:21-51`. Drives `agda -I` (the plain REPL) with a
`.in` file on stdin and asserts that **every line** of `X.stdout.expected` is a
*substring* of stdout (`:44-51`) — a much weaker check than the golden suites,
because `-I` interleaves prompts.

### 5.7 `test/Internal`

`test/Internal/Tests.hs` — 53 QuickCheck/HUnit modules testing Haskell functions
in-process. Not runnable against a binary at all; PORTING.md rule 5 says to port
these as Rust `#[cfg(test)]` unit tests in the corresponding module. The
harness reports the module list under `--suite Internal` for tracking and counts
every one as `skipped(in-process)`.

### 5.8 `test/BuildFail`, `test/BuildSucceed` (4 + 4 directories)

`test/BuildFail/Tests.hs:20-67`, `test/BuildSucceed/Tests.hs:23-86`. One test per
*immediate subdirectory* (`:23-27`), run with cwd set to that directory and
`--build-library -vimpossible:10 -vwarning:1 --double-check --ignore-interfaces
--vim` (`:52-61` / `:64-74`). `BuildSucceed` runs each directory twice, the
second time with `-j` (`:30-31,75`). Golden files sit *next to* the directory:
`<dir>.err` / `<dir>.warn` (`:44` / `:49`); the `.flags`/`.vars` files are looked
up one level up (`:42-43`).

### 5.9 `test/interaction` (521 cases) and `test/lib-interaction` (3)

Not part of the tasty binary: `test/interaction/Makefile` drives it, one target
per file matching the glob `*agda` (`:29-33`), i.e. `.agda` and `.lagda` only —
literate Markdown/reST files in that directory are *not* tests. 521 files match;
the driver is chosen by the first of `.in`, `.hs`, `.sh` that exists
(`Makefile:55-73`), giving 465 + 20 + 36.

Three shapes of driver (`:54-74`):

1. **`X.in` present (465 cases).** The `.in` file is rewritten by a pipeline of
   `sed` scripts (`:57-67`) and fed to
   `agda -v0 -i . -i .. --interaction --ignore-interfaces --no-default-libraries
   --color=never $(RTS_X)` with stderr merged into stdout. The rewrites are:
   | sed | effect |
   |---|---|
   | `s/ioTCM/IOTCM/g` | |
   | `s/cmd_give/(cmd_give WithoutForce)/g` | |
   | `s/cmd_/Cmd_/g` | |
   | `s/showImplicitArgs/ShowImplicitArgs/g` | |
   | `s/toggleImplicitArgs/ToggleImplicitArgs/g` | |
   | `s/top_command/IOTCM currentFile None Indirect/g` | |
   | `s/goal_command N (c) "s"/IOTCM currentFile None Indirect (c N noRange "s")/` | two variants, `:64-65` |
   | `s/currentFile/"X.agda"/g` | the *relative* file name |
   | `s+currentFullPath+"$(pwd)/X.agda"+g` | absolute |
2. **`X.hs` present (20 cases).** `runghc X.hs $AGDA_BIN` — a Haskell driver
   program that speaks the interaction protocol itself (`:70-71`).
3. **`X.sh` present (36 cases).** `bash ./X.sh $AGDA_BIN $RUNGHC` (`:72-73`).

Three files (`Issue6261a/b/c.agda`) match the glob but have no driver; they are
auxiliary modules for `Issue6261.sh` and the Makefile's rule for them is
vacuous. The harness does not count them as cases.

Normalisation is a **different, weaker** pipeline than `cleanOutput`
(`Makefile:42-51` then `clean.sh:7-12`):

| # | sed | effect |
|---|---|---|
| 1 | `s"$(pwd)/""g`, `s"$(pwd)""g` | strip absolute cwd |
| 2 | `s" \"$TMPDIR.*\"""` | strip the highlighting temp file argument |
| 3 | `s"[^ (\"]*lib.prim"agda-default-include-path"g` | |
| 4 | agda-version line → version suffix stripped (`Makefile:46`) | |
| 5 | `s/\(\\n\\| \)\+/ /g` | **collapse runs of spaces and the two-character sequence `\n` into one space** |
| 6 | `s/^ //g` | |
| 7 | `/Linking /d` | delete such lines |
| 8 | `s/Agda2> //g` | strip the prompt |
| 9 | `clean.sh`: `s/[^ (]*test.interaction.//g`, `[^ (]*lib.prim`, `[^ (]*test.Common.`, `s/:[[:digit:]]\+:$//`, `.hs:N:M` → `.hs:«line»:«col»`, `in Agda-<ver>` → `«Agda-package»` | |

Comparison is `diff -q -b` (`Makefile:141`) — `-b` ignores *amount* of
whitespace but, unlike §1.6, not its presence or line structure.

Per-case setup/cleanup and RTS options are Makefile variables
(`Makefile:78-95`): e.g. `RTS_Issue637 = +RTS -K10000 -RTS`,
`RTS_Issue639 = --safe`, `setup_Auto = agda -v0 Auto/Prelude.agda`,
`cleanup_Issue373 = rm -rf Issue373 MAlonzo`. `$TMPDIR` is forced to
`test/interaction/highlighting-tmp` (`:37`) and `$BUILDDIR` to `_build/`.

`test/lib-interaction` (`test/lib-interaction/Makefile`) is the same machinery
against the standard library, with one extra normalisation
(`[^ ("]*std-lib` → `agda-default-standard-library-path`, `:42`) and no
`Agda2> ` stripping.

---

## 6. Mikan's divergences

`$MIKAN` is the same tree with `Agda.` → `Mikan.`, `Set` → `Type`, plus:

| Difference | Source |
|---|---|
| No `Compiler` suite, no `LibSucceed` suite (removed from `Main.hs`) | `mikan:test/Main.hs:63-79` |
| New `Perf` suite | `mikan:test/Perf/Tests.hs` |
| Interaction tests moved *into* tasty as `Interaction` | `mikan:test/Interaction/Tests.hs:79-87` |
| `CubicalSucceed` disabled wholesale (needs the `cubical` submodule) | `mikan:test/CubicalSucceed/Tests.hs:21-26` |
| Extra `Fail` filter `pathMangleTestFilter` (7 tests) | `mikan:test/Fail/Tests.hs:102-113` |
| `mkFailTest` takes extra args (used by `Perf`) | `mikan:test/Fail/Tests.hs:56-84` |
| No temp `--ghc-flag=-outputdir` in `Succeed` | `mikan:test/Succeed/Tests.hs:164` |
| `AGDA_BIN` need not come from the Makefile | `mikan:test/Main.hs:38` |
| Interface files are `.mki`, under `_build/<version>/mikan/` | `mikan:test/Interaction/Tests.hs:1544` and passim |

### 6.1 Mikan's `cleanOutput` (`mikan:test/Utils.hs:295-333`)

Same list as §1.5 minus rules 6 (`test.LibSucceed.`), 9 (`MAlonzo`), 11 and 12
(NodeJS), with rule 1 replaced by "binary basename → `mikan`" and **moved after**
the `$PWD` rule, because the pwd is likely to contain the string `mikan`
(`mikan:test/Utils.hs:308-313`). Rule 13 uses `Mikan.Version.package`; rule 14 is
unchanged (`Agda?-…` — it does *not* match `Mikan-…`, which appears to be an
upstream oversight).

### 6.2 Mikan's `Perf` suite (3 cases)

`mikan:test/Perf/Tests.hs:16-22`: ordinary `Fail`-style golden tests run with
`+RTS -M32M -RTS`, i.e. **the test is that the checker stays under a 32 MB
heap**. This is the closest thing upstream has to a memory-regression test, and
it is a direct target for this port.

### 6.3 Mikan's `Interaction` suite (428 cases)

`mikan:test/Interaction/Tests.hs:79-87`: recursive discovery, filtered to files
that have a sibling `.in` file — 428 of the 439 `.in` files in that tree pair
with an Agda file of the same base name. The `.in` files have been re-snapshotted into
expanded `IOTCM …` form, so **none of the `sed` rewriting of §5.9 applies**
(`mikan:test/Interaction/Tests.hs:1474-1490`). Arguments:
`-v0 -i . -i .. --interaction --ignore-interfaces --no-default-libraries
--color=never` plus `X.flags`. Golden: `X.out`, compared with `textDiff`.

Normalisation is `sanitizeInteraction` (`mikan:test/Interaction/Tests.hs:1493-1551`),
a hand-port of the Makefile pipeline:

| Pattern | Replacement |
|---|---|
| `<pwd>/test/Interaction/`, `<pwd>/test/Common/` (escaped literal) | `` |
| `[^ ("]*lib.prim` | `agda-default-include-path` |
| `\(agda2-highlight-load-and-delete-action "[^"]*"\)` | `(agda2-highlight-load-and-delete-action)` |
| `\(agda2-info-action "\*Agda Version\*" "[^"]*"` | `… "«Agda-version»"` |
| `(\\n| )+` | ` ` |
| `^ ` | `` |
| `Agda2> ` | `` |
| `Mi?ka?n-[.0-9]+(-[[:alnum:]]+)?` | `«Mikan-package»` |

Plus ~58 hand-written "script" tests (`mikan:test/Interaction/Tests.hs:99-150`)
that drive the interaction loop programmatically; those are in-process Haskell
and cannot be reproduced by an external harness. The harness counts them as
`skipped(in-process)`.

---

## 7. Case counts

Produced by `conformance list --repo <r> --suite all` against the checkouts on
this machine. "Cases" is after the base-name collapse of §1.4 and after removing
upstream's `notTests` fragments and driver-less files, but *before* the
disable-filters of §1.8.

| Suite | agda | mikan | Harness support |
|---|---:|---:|---|
| `Succeed` | 2069 | 1578 | full |
| `Fail` | 1857 | 1503 | full (6 customised cases skipped, §3.3) |
| `Bugs` | 14 | 10 | full |
| `LibSucceed` | 25 | — | full; needs the `std-lib` submodule |
| `CubicalSucceed` | 1 | 1 | full; needs the `cubical` submodule (disabled upstream in Mikan) |
| `UserManual` | 55 | 44 | full |
| `BuildSucceed` | 8 (4 dirs × {serial, `-j`}) | 4 | full |
| `BuildFail` | 4 | 4 | full |
| `Interaction` | 521 (465 `.in`, 20 `.hs`, 36 `.sh`) | 428 | `.in` cases only; the rest are `skipped` |
| `Perf` | — | 3 | full (Fail semantics + a 32 MB ceiling) |
| `Compiler` | 152 (×9 backends upstream) | — | discovery only |
| `LaTeXAndHTML` | 92 (×1-3 kinds upstream) | 92 | discovery only |
| `Interactive` | 3 | — | discovery only |
| `Internal` | 56 modules | 48 modules | discovery only; port as Rust unit tests |
| **runnable total** | **4554** | **3575** | |
| **including discovery-only** | **4857** | **3715** | |

The default `--suite runnable` selection is the first block: 4554 cases for
`--repo agda`, 3575 for `--repo mikan`. Of the agda selection, 169 are `skipped`
under the default filters (56 `.sh`/`.hs` interaction drivers, 25 `LibSucceed`
for the missing submodule, 6 customised `Fail` cases, and 82 disabled by
upstream's own `fdebug`/`exec`/system-dependency lists).

---

## 8. What is awkward to reproduce, and what we do about it

1. **Silence means success.** Under `-v0`, a passing `Succeed` case produces no
   output at all, so a do-nothing binary scores 100% on 1908 of the 2069
   cases. The harness therefore refuses to award a pass to a binary that has not
   answered the capability handshake (`--conformance-capabilities`, see
   `crates/conformance/README` section in `main.rs`), classifying every case as
   `unsupported` instead. `--reference` and `--assume-capable` bypass it.
2. **Errors go to stdout, not stderr.** §3. Any Rust implementation must print
   diagnostics on stdout to match `.err` goldens.
3. **Exit codes are part of the golden data.** §1.2, §3.2. 42 is not "any
   failure".
4. **`printProgramResult` is a golden format.** §1.7 — it embeds the literal
   Haskell `show` of `ExitCode`.
5. **Whitespace-insensitive comparison hides real formatting differences.**
   §1.6. Our error messages can differ in line breaking and still pass; that is
   upstream's choice and we keep it, but it means "passing `Fail`" is a weaker
   statement than it sounds.
6. **`cleanOutput` rule 13 needs a cabal unit-id** we do not have (§1.5).
7. **Two files, one test.** `X.agda` and `X.lagda.md` in the same directory
   collapse to one case, and which one survives depends on `Map.fromList` order
   (§1.4). We resolve deterministically by extension order and report the
   collision.
8. **Ordering is time-dependent upstream** (§1.4); we sort by path instead, so
   run-to-run diffs are meaningful.
9. **`.options` files are Haskell value literals** (§5.4) and `.vars` files
   mutate the environment (§1.3).
10. **26 `.hs` + 34 `.sh` interaction drivers** are arbitrary programs that link
    against, or shell out to, the binary under test (§5.9); ~58 more are
    in-process Haskell in Mikan (§6.3). These cannot be ported mechanically.
11. **Submodules.** `LibSucceed`, `CubicalSucceed` and `Compiler/with-stdlib`
    need `std-lib`/`cubical` checkouts; the harness reports
    `skipped(missing-submodule)` rather than a spurious failure.
12. **RTS options in the argument list.** Upstream passes `+RTS -M1.5G -RTS`
    (§5.1, §5.2) and Mikan's `Perf` suite passes `-M32M` (§6.2). A Rust binary
    has no RTS; the harness translates these to its own `--max-rss` accounting
    so that the *intent* (a heap cap) is preserved and measured
    (`Case::rts_heap_cap`; `--no-rts-caps` turns it off).
13. **The disable patterns are unanchored and over-match.** `Succeed/Issue296`
    also disables `Issue2960`…; `Fail/FileNotFound` (a Mikan pattern) also
    disables the *BuildFail* library called `FileNotFound`. Upstream's
    `matchTest` behaves the same way, so we reproduce it rather than fix it —
    but it means "disabled test" counts are slightly larger than the lists
    suggest (82 of 4554 agda cases, not the 71 patterns).
14. **Peak RSS is not measurable the same way everywhere.** `getrusage` needs
    `unsafe`, which PORTING.md rule 1 forbids, so the harness runs each case
    under `time(1)` and parses `ru_maxrss` — **bytes** on macOS/BSD,
    **kilobytes** for GNU `time`'s `%M`. The wrapper is looked for at
    `$CONFORMANCE_TIME`, then `/usr/bin/time`, `/usr/bin/gtime`, then `time` or
    `gtime` anywhere on `$PATH`; the `$PATH` step matters on NixOS, which keeps
    GNU time at `/run/current-system/sw/bin/time` and has no `/usr/bin` at all.
    Without a wrapper the sampler is the only source, and the sampler cannot see
    a process that lives less than one sampling interval — so a fast candidate
    binary reports `rss_source: unavailable` for every case.
    Live sampling for `--max-rss`
    enforcement needs `/proc` (Linux) or `ps -o rss` (macOS ≤ 14); macOS 15+
    refuses the latter without an entitlement, so on current macOS `--max-rss`
    classifies a case as `oom` after the fact but cannot kill it. The harness
    prints that caveat in its summary, and `conformance selftest` verifies the
    measurement against a child with a known 256 MiB footprint.

---

## 9. The harness

`crates/conformance` implements the above. `scripts/conformance.sh` records the
standard invocations.

```
conformance run      --repo agda|mikan --suite … [--binary P | --reference P]
conformance list     --repo agda|mikan --suite all
conformance compare  --ours ours.json --reference ref.json [--top N]
conformance selftest
```

### 9.1 Outcomes

| Outcome | Meaning |
|---|---|
| `pass` | golden matched under the suite's comparison rule |
| `fail` | ran, produced a *wrong* answer |
| `error` | could not be executed, or the golden file is missing |
| `timeout` | exceeded `--timeout` (default 60 s); the process group is killed |
| `oom` | exceeded `--max-rss` (killed where the platform allows, else flagged) |
| `unsupported` | the implementation says it has not implemented this |
| `skipped` | upstream disables it, or the harness cannot drive it |

`unsupported` and `skipped` are excluded from the pass-rate denominator; the
summary prints both `pass / total` and `pass / attempted`.

### 9.2 The capability handshake

Upstream `Succeed` cases pass on silence (§8.1). To keep the score honest, the
harness asks the binary what it implements before crediting it with anything:

```
$ ragda --conformance-capabilities
conformance-capabilities 1
suites: Succeed Fail
```

A binary that does not answer gets every case classified `unsupported` — it is
still executed, so the run still carries real time and peak-RSS numbers, unless
`--fast-unsupported` is given. `--reference` and `--assume-capable` bypass the
handshake. Per-case, `unsupported` is also inferred from exit code 3 or 86, or
from "not implemented"-style text in the output; that inference is *never*
applied to a `--reference` run.

Two exit codes because the two sides of the contract disagree: this document
said 3, `ragda --help` documents 86, and neither number appears in any golden
file in either reference repository. Until one wins, the harness accepts both —
mis-scoring an unimplemented stage as a *wrong answer* is the failure mode worth
paying a little redundancy to avoid. See `docs/CONFORMANCE-BASELINE.md` §6.

### 9.3 Measurements

Every executed case records wall time, user and system CPU time, peak RSS and
the source of that number (`time_wrapper`, `sampler`, `unavailable`). The
summary reports the median, p95 and maximum peak RSS with the case that produced
the maximum, plus total CPU. `--json` writes all of it per case.

### 9.4 Differential testing

`--reference <agda>` runs the upstream Haskell binary through exactly the same
plumbing, which (a) validates the harness — upstream should pass its own suite —
and (b) produces the reference side of `conformance compare`. The comparison
report is markdown: aggregate wall/RSS ratios (total, geometric mean, median),
the worst memory regressions, the best improvements, the worst time regressions,
and every outcome disagreement. Only cases that *both* runs actually executed are
paired, so an `unsupported` case can never flatter the ratios.

### 9.5 Deviations from upstream, on purpose

* Cases are ordered by path, not by mtime (§1.4), so two runs are diffable.
* Comparison for the interaction suite is line-wise-ignoring-whitespace-amount
  (upstream's `diff -b`) rather than `textDiff`'s whitespace-blind word compare.
* `cleanOutput` rule 13 (the cabal unit id) is off unless `--package-name` is
  given; rule 14 covers the usual shapes (§1.5).
* Upstream's interactive "accept this new golden value?" prompt is not
  reproduced: the harness never writes to the reference repositories.

# ragda

ragda is a port of [Agda](https://github.com/agda/agda) 2.9.0 from Haskell to Rust.
It aims to be faster and use less memory.

It doesn't support every Agda feature. If an unsupported feature is
encountered, ragda exits with code 86.

> **Note:** ragda is an experiment, written with substantial help from AI
> coding tools. It is not yet meant to replace Agda or other well-engineered,
> well-maintained proof assistants. Currently this is a proof of concept that
> may at best speed up the development process. I recommend using Agda or
> Mikan for greater assurance.

## Installation

With Nix:

```sh
nix profile install github:stschaef/ragda
```

The Nix build uses profile-guided optimisation: it builds ragda, runs it over
Agda's `test/Succeed` suite to record which code is hot, and builds it again
using that profile. This takes 10-15 minutes.

With Cargo, using Rust 1.98 (pinned in `rust-toolchain.toml`):

```sh
cargo build --profile fat -p agda-cli     # target/fat/ragda
```

This build has no profile and is 12-22% slower than the Nix one.

## Usage

ragda takes Agda's command line and finds libraries the same way
(`~/.agda/libraries`, `defaults`, `AGDA_DIR`):

```sh
ragda Main.agda                # check a file and everything it imports
ragda -j4 Main.agda            # check independent modules in parallel
ragda --build-library          # check every module of the .agda-lib here
```

Agda 2.9.0's primitive library is bundled. A Cargo build reads it from the
checkout; set `Agda_datadir` to use another copy.

Interface files use ragda's own format, which Agda can't read. They are
written to `_build/ragda-<format-id>/` in the project root (the directory
holding the `.agda-lib`), or beside the source for a file in no project,
separate from Agda's `_build/2.9.0/`; `RAGDA_IFACE_DIR` overrides the
location.

| Exit code | Meaning |
|---|---|
| 0 | success |
| 42 | error in the program (parse, scope or type) |
| 71 | invalid option |
| 86 | unsupported feature, named on stderr |
| 87 | `--max-heap-mb` exceeded |

### Emacs

Use Agda 2.9.0's agda-mode with

```elisp
(setq agda2-program-name "ragda")
```

Supported: load with highlighting, goals, goal type and context, give,
refine, intro, auto, solve, case split, helper function, infer, normalise,
why in scope, module contents and search.

Not yet supported (ragda answers "not implemented"):

- auto, when the search would revisit constraints that predate it
- case split on a clause that uses `with`, in a parameterised module, or on a
  path pattern
- display of constraints involving cubical or sized types
- the `Interactive` highlighting level (agda-mode's default is
  `NonInteractive`)

## Compatibility

ragda checks every module of the seven libraries in [Performance](#performance)
with the same result as Agda, at `-j1`, `-j4` and `-j6`.

Results on Agda's test suite (`test/` at agda/agda `0140ddcb`):

| Suite | Cases | Accepted | Rejected | Unsupported | Output identical to Agda's |
|---|---|---|---|---|---|
| `Succeed` | 2002 | 1800 | 9 | 193 | 1792 |
| `Fail` | 1850 | 3 | 1632 | 215 | 1631 |
| `interaction` | 523 | | | | 371 |

The 9 rejected `Succeed` cases and the 3 accepted `Fail` cases cover changes
made to Agda after 2.9.0; Agda 2.9.0 gives the same verdicts as ragda on them.

Unsupported:

| Kind | Items |
|---|---|
| Options | `--erasure`, `--erased-matches`, `--erase-record-parameters`, `--cohesion`, `--flat-split`, `--cumulativity`, `--polarity`, `--local-rewriting`, `--large-indices`, `--keep-covering-clauses`, `--experimental-irrelevance`, `--call-by-name`, `--allow-exec`, `--no-forced-argument-recursion`, `-Werror` |
| Backends | `--compile`, `--js`, `--ghc`, `--latex`, `--html` |
| Modes | `-I`, `--vim` |

## Performance

### Results

Wall-clock time to build each library from scratch:

| Library | Modules | Agda `-j1` | ragda `-j1` | Agda `-j4` | ragda `-j4` | Agda `-j6` | ragda `-j6` |
|---|---:|---:|---:|---:|---:|---:|---:|
| [TypeTopology](https://github.com/martinescardo/TypeTopology) | 1004 | 245 s | 130 s | 131 s | 49 s | 111 s | 40 s |
| [1lab](https://1lab.dev) | 729 | 318 s | 160 s | 158 s | 65 s | 132 s | 53 s |
| [agda-stdlib](https://github.com/agda/agda-stdlib) | 1185 | 92 s | 52 s | 70 s | 24 s | 58 s | 19 s |
| [cubical](https://github.com/agda/cubical) | 1192 | 373 s | 202 s | 219 s | 68 s | 185 s | 62 s |
| [cubical-categorical-logic](https://github.com/um-catlab/cubical-categorical-logic) | 472 | 278 s | 91 s | 162 s | 34 s | 139 s | 31 s |
| [grammars-and-semantic-actions](https://github.com/stschaef/grammars-and-semantic-actions) | 389 | 224 s | 112 s | 163 s | 46 s | 141 s | 52 s |
| [agda-categories](https://github.com/agda/agda-categories) | 537 | 249 s | 108 s | 137 s | 41 s | 113 s | 32 s |
| Total | | 1778 s | 855 s | 1040 s | 328 s | 880 s | 289 s |
| Speed-up | | | 2.1x | | 3.2x | | 3.0x |

Peak memory, in GB:

| Library | Agda `-j1` | ragda `-j1` | Agda `-j4` | ragda `-j4` | Agda `-j6` | ragda `-j6` |
|---|---:|---:|---:|---:|---:|---:|
| TypeTopology | 3.4 | 2.4 | 6.7 | 3.8 | 7.2 | 5.3 |
| 1lab | 4.6 | 4.6 | 8.5 | 8.9 | 8.3 | 11.9 |
| agda-stdlib | 2.6 | 2.3 | 4.8 | 3.8 | 5.3 | 4.8 |
| cubical | 4.4 | 2.6 | 9.0 | 4.8 | 9.5 | 5.9 |
| cubical-categorical-logic | 3.7 | 2.3 | 8.4 | 5.2 | 9.5 | 6.8 |
| grammars-and-semantic-actions | 6.4 | 6.5 | 9.8 | 10.2 | 9.2 | 12.1 |
| agda-categories | 5.5 | 3.1 | 11.1 | 5.7 | 11.1 | 7.2 |

Each `-j` worker keeps its own copy of the interfaces it loads, so ragda's
memory grows faster with `-j` than Agda's; it exceeds Agda's on 1lab and
grammars-and-semantic-actions at `-j4` and `-j6`.

Comparison with [Mikan](https://codeberg.org/1lab/mikan), a fork of Agda,
wall-clock time and peak memory:

| Sources | Checker | `-j1` | `-j4` | `-j6` |
|---|---|---:|---:|---:|
| TypeTopology, 996 modules (patched) | Agda | 246 s, 3.5 GB | 129 s, 6.9 GB | 109 s, 7.6 GB |
| | Mikan | 201 s, 3.7 GB | 87 s, 5.7 GB | 72 s, 6.2 GB |
| | ragda | 129 s, 2.3 GB | 50 s, 3.7 GB | 39 s, 5.6 GB |
| [agda-categories, Mikan port](https://codeberg.org/amyliao/agda-categories) | Agda | 293 s, 12.4 GB | out of memory | 134 s, 14.0 GB |
| | Mikan | 191 s, 11.1 GB | 89 s, 12.4 GB | 74 s, 14.8 GB |
| | ragda | 109 s, 3.4 GB | 42 s, 6.1 GB | 32 s, 8.5 GB |
| [cubical](https://codeberg.org/1lab/agda-cubical) | Mikan (its port) | 248 s, 4.0 GB | 112 s, 6.2 GB | 92 s, 6.8 GB |
| cubical-categorical-logic | Mikan (patched) | 145 s, 4.5 GB | 68 s, 7.5 GB | 61 s, 9.0 GB |

In the first two groups the three checkers read identical files. Agda and
ragda can't build Mikan's cubical port; their numbers for cubical and
cubical-categorical-logic on the original sources are in the tables above.

### Method

- Machine: Intel Core i5-11600K (6 cores, 12 threads), 32 GB RAM, Samsung 970
  EVO Plus NVMe, NixOS 26.05, Linux 6.18.
- ragda: the Nix build. Agda: 2.9.0, release build. Mikan: commit `76a45405`.
  Agda and Mikan run with `+RTS -A256M -RTS`; other runtime settings tried
  were no faster.
- Each build ran alone, from empty interface caches, under a memory cap of
  16 GB at `-j1` and `-j4` and 22 GB at `-j6`.
- `-j6` is one worker per physical core. Higher values don't help on this
  machine: at `-j12`, the value `-j0` picks, ragda builds 1lab in 67 s
  against 53 s at `-j6`.

To reproduce on another machine (Linux or macOS):

```sh
scripts/bench-libraries.sh --ragda path/to/ragda --agda path/to/agda --jobs "1 4 6"
```

It fetches each library at the commit timed, builds it from scratch with each
checker, and prints these tables; `--mikan` adds the Mikan comparison, whose
sources and patches are fetched by `bench/mikan-sources/fetch.sh`.

## Development

One crate per top-level Haskell namespace; module paths within a crate follow
Agda's.

| Crate | Haskell namespace |
|---|---|
| `agda-utils` | `Agda.Utils.*` |
| `agda-syntax` | `Agda.Syntax.*` |
| `agda-tc` | `Agda.TypeChecking.*`, `Agda.Termination.*` |
| `agda-driver` | `Agda.Interaction.*` |
| `agda-cli` | `Main`, the `ragda` binary |
| `conformance` | test harness |

`cargo test --workspace` runs the unit and integration tests. The tests
against Agda's suites need an Agda checkout (`AGDA_REFERENCE_REPO`, default
`~/agda`) and are run by `scripts/score.sh`.

## License

MIT (`LICENSE`). Derived from Agda, also MIT; Agda's notice is in
`LICENSE-Agda`.

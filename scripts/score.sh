#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# The scorecard. The ONLY progress metric that counts.
#
#   Agda ships 4375 test cases. This reports how many ragda passes.
#
#   Succeed (2002): must exit 0, and must produce the warnings the `.warn`
#                   golden beside it records -- or none at all if there is no
#                   `.warn`.  See `Succeed: exit 0 is not the whole golden`.
#   Fail    (1850): must be rejected for the *same reason* the golden `.err`
#                   records.  See `Fail: what the golden records`.
#   interaction (523): must match the golden transcript, word for word,
#                   under upstream's own harness (see `interaction`).
#
# Usage: scripts/score.sh [path-to-ragda]   (default: target/release/ragda)
#
# Environment (all for iteration only; a plain run measures everything):
#   SCORE_ONLY=succeed|fail|interaction   run one row only
#   SCORE_VERBOSE=1                       list the failing interaction cases
#   SCORE_VERBOSE=2                       ...and word-diff each against its golden
#   SCORE_ONE=NAME                        run one interaction case
#   SCORE_LIMIT=N                         stop after N interaction cases
#   SCORE_MEMORY_MAX=SIZE                 per-invocation memory cap (default 4G;
#                                         10G when the binary is `agda`)
#   SCORE_NO_SCOPE=1                      run the binary directly, uncapped
#
# Exit status: 0 when every row that was asked for ran to its end; 3, with a
# `SCORE INCOMPLETE` line, when the script stopped early or the interaction
# loops attempted fewer cases than the corpus lists.  A run with no `TOTAL`
# line is not a score.
set -u
B=${1:-target/release/ragda}
AGDA=${AGDA_REFERENCE_REPO:-$HOME/agda}
INC="-i $AGDA/src/data/lib/prim -i $AGDA/test"
# The goldens were recorded against the reference tree's own primitive
# library, whose headers differ from the one Agda 2.9.0 installs (and ragda
# bundles).  The Succeed/Fail rows pass it with `-i` above; the interaction
# rows run `-i . -i ..` as upstream does, so they reach it through the data
# directory instead.
export Agda_datadir="$AGDA/src/data"
ONLY=${SCORE_ONLY:-all}

ABS_B=$(cd "$(dirname "$B")" >/dev/null 2>&1 && pwd)/$(basename "$B")
BN=$(basename "$B")
T=$(mktemp -d)
# Fail closed: anything that ends the script before the summary is printed
# (a signal, a `set -u` error) says so and exits non-zero.
SCORE_DONE=0
trap 'rc=$?; rm -rf "$T"; if [ "$SCORE_DONE" != 1 ]; then echo "SCORE INCOMPLETE: stopped before the summary (status $rc)" >&2; [ $rc -ne 0 ] || rc=3; fi; exit $rc' EXIT
trap 'exit 143' TERM
trap 'exit 130' INT

# Every invocation of the binary gets its own systemd scope under
# `ragda.slice`, with its own memory cap.  The whole loop used to be run under
# ONE scope by its caller; a case that outgrew the cap
# (`interaction/Issue1110b`: 4 GB in 7 s) then had the kernel kill the scope,
# script and all, and the run ended silently after 51 cases with no summary.
# With one scope per case only that case dies, and it is counted as a failure.
#
# It is a wrapper *file* and not a shell function because the Makefile-driven
# interaction cases hand the binary's path to a `.sh` or `.hs` driver.  The
# wrapper keeps the binary's own basename; `exec` keeps its argv[0].
RUN=$ABS_B
if [ "${SCORE_NO_SCOPE:-0}" != 1 ] && command -v systemd-run >/dev/null 2>&1; then
  cap=${SCORE_MEMORY_MAX:-4G}
  [ -z "${SCORE_MEMORY_MAX:-}" ] && [ "$BN" = agda ] && cap=10G
  mkdir -p "$T/bin"
  RUN="$T/bin/$BN"
  printf '#!/bin/sh\nexec systemd-run --user --scope -q --slice=ragda.slice -p MemoryMax=%s -- %q "$@"\n' \
         "$cap" "$ABS_B" > "$RUN"
  chmod +x "$RUN"
fi

# --------------------------------------------------------------------------
# Running one corpus case, the way upstream runs it
# --------------------------------------------------------------------------
#
# `test/Fail/Tests.hs` and `test/Succeed/Tests.hs` both end in
#
#     runAgdaWithOptions testName agdaArgs (Just flagFile) (Just varFile)
#
# and `Utils.runAgdaWithCWD` turns that into
#
#     agdaArgs = opts ++ words flags        -- flags = contents of `X.flags`
#
# i.e. the *whole* `.flags` file, newlines and all, split on whitespace and
# appended after the options the driver supplies.  Two consequences that were
# wrong here for the whole project:
#
#   * The paths inside a `.flags` file are relative to the Agda source root
#     (`~/agda`), which is the directory tasty runs the suite from -- not to
#     the corpus directory.  `Fail/Installed.flags` is
#     `-itest/Fail --library-file=test/Succeed/installed-libs/libraries
#      --library=standard-library`.  Hence the `cd "$AGDA"` in `run_case`.
#
#   * Without them, at least 11 `Fail` cases are not failures at all: the
#     `.agda` beside them is nothing but `module X where`, and the real
#     `agda` 2.9.0 exits 0 on them too.  Verified, before and after, by
#     running the reference binary over the same command line:
#     Installed, Interaction-and-input-file, MultipleFrontEnds,
#     OnlyScopeChecking{Emacs,GHC,JS,JSON,Repl,Vim},
#     OptionBuildLibraryWithBackend, OptionInteractionWithBackend.
#
# `.vars` (extra environment variables) is *not* applied.  Only two cases have
# one -- `Fail/DuplicateExecutable` and `Succeed/ExecAgda` -- and upstream
# excludes both from its own runs (`execTestFilter`, `makefileDependentTests`)
# because they shell out.  They stay in the denominator as honest failures.
#
# `-v0` is passed, as upstream does (and before the `.flags`, so a case's own
# `-v` still wins): at the default verbosity 1 the binary prints
# `Checking M (file).` for every module it checks (chaseMsg), which no golden
# contains.
#
# The library flag is passed as upstream passes it: `--no-libraries`
# (Succeed/Tests.hs:174-176, Fail/Tests.hs:80), `--no-default-libraries` for
# Succeed/Issue481.  Still not passed, and a deliberate deviation: upstream
# also supplies `-vwarning:1`, `--double-check` and (for Succeed) `--vim`.
# Adding them is a separate change with its own before/after.

# `dropAgdaExtension` (Agda.Interaction.FindFile): every extension it accepts,
# longest first, so that `X.lagda.md` gives `X` and not `X.lagda`.  The golden
# (`.err`), the `.flags` and the `.warn` are named after *that* base.  Using
# `${f%.*}` instead made five `Fail` cases -- BadCode.lagda.tree and the four
# *SpanningComment files -- look for a `.err` that does not exist, so they
# could never be scored.
agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }

# The `.flags` file as an argument list.
#
# `+RTS ... -RTS` spans are dropped: those are consumed by the GHC runtime
# before Agda's own option parser ever sees them, so the reference binary's
# argv does not contain them either.  A Rust binary has no RTS, and passing
# them through would make it reject four otherwise-fine cases for a reason
# that has nothing to do with the language.  (What is lost is the heap cap
# `-M10M` imposes; this harness does not enforce a memory bound.)
case_flags() {
  [ -f "$1.flags" ] || return 0
  tr -s '[:space:]' '\n' < "$1.flags" | awk '
    $0 == "+RTS" { rts = 1; next }
    $0 == "-RTS" { rts = 0; next }
    rts == 1     { next }
    NF           { print }' | tr '\n' ' '
}

# Run one case; stdout to $T/out, stderr to $T/err, exit code returned.
run_case() {  # $1 = absolute .agda path, $2 = suite include dir, $3.. = flags
  local f=$1 dir=$2; shift 2
  ( cd "$AGDA" && timeout 20 "$RUN" $INC -i "$dir" \
        -v0 --ignore-interfaces --no-write-interfaces "$f" \
        $([[ "$f" == */Succeed/Issue481.agda ]] && echo --no-default-libraries || echo --no-libraries) "$@" ) \
      >"$T/out" 2>"$T/err"
}

# `Utils.cleanOutput'`, transcribed.  Applied to our output only: a golden is
# already the output of this function.
clean_output() {
  local rename=()
  [ "$BN" != agda ] && rename=(-e "s#$BN#agda#g")
  sed -E "${rename[@]}" \
      -e 's#[^ (]*test.Fail.##g' \
      -e 's#[^ (]*test.Succeed.##g' \
      -e 's#[^ (]*test.Common.##g' \
      -e 's#[^ (]*test.Bugs.##g' \
      -e 's#[^ (]*test.LibSucceed.##g' \
      -e "s#$AGDA.test#..#g" \
      -e 's#/[^ ]*/MAlonzo/Code/#«path»/MAlonzo/Code/#g' \
      -e 's#\.hs(:[0-9]+){2}#.hs:«line»:«col»#g' \
      -e 's#Agda?-[.0-9]+(-[[:alnum:]]+)?#«Agda-package»#g' \
      -e 's#[^ (]*lib.prim#agda-default-include-path#g' \
      -e "s#(\`|‛|’|‘)#'#g"
}

# `Utils.textDiff`'s `T.words t1 == T.words t2`.
words() { tr -s '[:space:]' '\n' | grep -v '^$'; }

# --------------------------------------------------------------------------
# Succeed: exit 0 is not the whole golden
# --------------------------------------------------------------------------
#
# `Succeed.Tests.mkSucceedTest` reads its golden as
#
#     if the `.warn` file exists then its contents else "AGDA_SUCCESS\n\n"
#
# and renders the run as `TestSuccessWithWarnings (stdOut res)` whenever a
# `.warn` exists *or* the run printed a warning (`hasWarning` = the stdout
# contains "warning: -W[no]").  So there are three ways to pass, and only the
# first one used to be checked here:
#
#   * exit 0, no `.warn` golden, no warning printed;
#   * exit 0, a `.warn` golden, and stdout matching it word for word;
#   * (exit 0, no `.warn` golden, but a warning printed) -- this one FAILS
#     upstream, because "AGDA_SUCCESS" is not the warning text.
#
# 160 of the 2002 cases have a `.warn`.  Counting them as passes on exit code
# alone is the same kind of lie as item 1 in the other direction, so it is
# checked.

sp=0; st=0; swarn=0; swarnp=0
# Succeed cases the 2.9.0 binary rejects and ragda accepts on purpose, because
# it follows newer upstream (scripts/perf/known-version-skew.txt, category
# version-skew; user decision 2026-10-30).  They count as passes, as the corpus
# expects, and are printed as a separate count, never folded in silently.
SKEW_FILE="$(cd "$(dirname "$0")" && pwd)/perf/known-version-skew.txt"
skew=" $(awk -F"\t" "\$2 == \"version-skew\" { print \$1 }" "$SKEW_FILE" 2>/dev/null | tr "\n" " ")"
sfollow=0
if [ "$ONLY" = all ] || [ "$ONLY" = succeed ]; then
for f in "$AGDA"/test/Succeed/*.agda "$AGDA"/test/Succeed/*.lagda*; do
  [ -f "$f" ] || continue; st=$((st+1))
  base=$(agda_base "$f")
  [ -f "$base.warn" ] && swarn=$((swarn+1))
  run_case "$f" "$AGDA/test/Succeed" $(case_flags "$base") || continue
  if [ -f "$base.warn" ]; then
    clean_output < "$T/out" | words > "$T/act"
    words < "$base.warn" > "$T/exp"
    cmp -s "$T/act" "$T/exp" || continue
    swarnp=$((swarnp+1))
  else
    grep -q 'warning: -W\[no\]' "$T/out" && continue
  fi
  [[ "$skew" == *" $(basename "$f") "* ]] && sfollow=$((sfollow+1))
  sp=$((sp+1)); [ -n "${SCORE_PASSLIST:-}" ] && printf "Succeed\t%s\n" "$(basename "$base")" >> "$SCORE_PASSLIST"
done
fi

# --------------------------------------------------------------------------
# Fail: what the golden records
# --------------------------------------------------------------------------
#
# Upstream compares the whole cleaned transcript, word for word.  We cannot:
# our prose is not Agda's prose yet.  So for the cases where Agda rejected the
# file with a type error we compare the *name* of the error instead -- a
# proxy, but a strict one: rejecting for the wrong reason is not a pass.
#
# The question is where that name lives in the golden, and the answer is not
# "the first thing in square brackets".  Agda prints exactly two things that
# name a rejection, and upstream's own coverage scripts
# (`test/test-suite-covers-errors.sh`, `test/test-suite-covers-warnings.sh`)
# key on precisely these two forms:
#
#     ... error: [Some.Error.Name]        -- the error that stopped the file
#     ... warning: -W[no]SomeWarning      -- under --warning=error, the warning
#                                            *is* the rejection
#
# and nothing else.  The old `grep -oE '\[[A-Za-z]+\]' | head -1` matched
# neither reliably:
#
#   * 103 goldens print a warning before the error, and `[no]` -- the literal
#     inside `-W[no]` -- is the first bracketed text in the file, so the
#     comparison could never succeed.  Those cases were unscoreable *by
#     construction*, not failing.
#   * 163 more have a dotted error name (`[Syntax.BadMacroDef]`,
#     `[SplitError.UnificationStuck]`), which `[A-Za-z]+` does not match.
#   * 28 of those 163 are `--warning=error` cases whose golden has no `error:`
#     line at all: the warning name is the only name there is.
#
# `golden_key` below anchors on `error: [` and on `warning: -W[no]`, so it
# cannot pick up the `[no]`, and an error outranks a warning because the error
# is the reason for the rejection.  It is applied unchanged to our own output,
# so the comparison stays symmetric.  This is not a looser match -- it is the
# same match upstream uses to decide which error a golden covers.
#
# Upstream's regex is `[A-Z][a-z\.]+[A-Z][A-Za-z\.]+`; we accept any name
# because that shape misses seven real goldens whose name starts with two
# capitals (`[GHCBackend.WrongTypeOfMain]`, `[JSBackend.BadCompilePragma]`).
# Since the two sides are compared for equality, a wider *character class*
# cannot admit a wrong answer.
#
# 15 goldens have no name of either kind, because Agda did not exit 42 on them
# and tasty-silver therefore recorded the whole process transcript:
#
#     ret > ExitFailure 71
#     out > Error: Cannot mix --interaction with backend HTML
#
# (three of them record `ret > ExitSuccess` under an `AGDA_UNEXPECTED_SUCCESS`
# banner: Issue2723, Issue4723, Issue5929 are upstream tests whose golden was
# updated to say that Agda no longer rejects them).  For those there is no tag
# to compare, so they are scored by upstream's own criterion instead: rebuild
# `printProcResult` for our run, normalise it with `cleanOutput`, and require
# word-for-word equality.  That is strictly stronger than the tag proxy.
#
# Every one of the 1850 goldens falls into one of those three buckets; the
# `unscoreable` counter in the output is there so that a future golden in none
# of them is reported rather than silently counted as a failure.

golden_key() {  # $1 = file; prints `error:NAME` or `warning:NAME`, else nothing
  awk '
    e == "" && match($0, /error: \[[^]]+\]/) {
      e = substr($0, RSTART + 8, RLENGTH - 9)
    }
    w == "" && match($0, /warning: -W\[no\][A-Za-z]+/) {
      w = substr($0, RSTART + 15, RLENGTH - 15)
    }
    END {
      if (e != "")      print "error:" e
      else if (w != "") print "warning:" w
    }' "$@"
}

golden_ret() {  # $1 = file; the exit code a transcript golden records, else nothing
  sed -n -E -e 's/^ret > ExitFailure ([0-9]+).*/\1/p' \
            -e 's/^ret > ExitSuccess.*/0/p' "$1" | head -1
}

# tasty-silver's `printProcResult`: `ret > <code>`, then the stdout block, then
# the stderr block, each line prefixed.  Haskell splits on "\n", so a stream
# that ends in a newline contributes a final empty chunk, printed as a bare
# `out >`; `sed` alone does not produce that line.
prefix_block() {  # $1 = "out"|"err", $2 = file
  [ -s "$2" ] || return 0
  sed "s/^/$1 > /" "$2"
  [ -n "$(tail -c1 "$2")" ] || printf '%s >\n' "$1"
}

our_transcript() {  # $1 = exit code
  if [ "$1" -eq 0 ]; then
    # `Fail.Tests.expectFail`: a success is reported with this banner.
    printf 'AGDA_UNEXPECTED_SUCCESS\n\n'
    printf 'ret > ExitSuccess\n'
  else
    printf 'ret > ExitFailure %d\n' "$1"
  fi
  prefix_block out "$T/out"
  prefix_block err "$T/err"
}

fp=0; ft=0; frej=0
fname=0; fwarn=0; ftrans=0; funscore=0
fnamep=0; fwarnp=0; ftransp=0
if [ "$ONLY" = all ] || [ "$ONLY" = fail ]; then
for f in "$AGDA"/test/Fail/*.agda "$AGDA"/test/Fail/*.lagda*; do
  [ -f "$f" ] || continue; ft=$((ft+1))
  base=$(agda_base "$f")
  err="$base.err"
  run_case "$f" "$AGDA/test/Fail" $(case_flags "$base"); rc=$?
  [ $rc -eq 42 ] && frej=$((frej+1))
  if [ ! -f "$err" ]; then funscore=$((funscore+1)); continue; fi
  gret=$(golden_ret "$err")
  if [ -n "$gret" ]; then
    ftrans=$((ftrans+1))
    our_transcript "$rc" | clean_output | words > "$T/act"
    words < "$err" > "$T/exp"
    if cmp -s "$T/act" "$T/exp"; then fp=$((fp+1)); ftransp=$((ftransp+1)); [ -n "${SCORE_PASSLIST:-}" ] && printf "Fail\t%s\n" "$(basename "$base")" >> "$SCORE_PASSLIST"; fi
    continue
  fi
  g=$(golden_key "$err")
  if [ -z "$g" ]; then funscore=$((funscore+1)); continue; fi
  case $g in
    error:*)   fname=$((fname+1)) ;;
    warning:*) fwarn=$((fwarn+1)) ;;
  esac
  cat "$T/out" "$T/err" > "$T/both"
  o=$(golden_key "$T/both")
  if [ $rc -eq 42 ] && [ "$g" = "$o" ]; then
    fp=$((fp+1)); [ -n "${SCORE_PASSLIST:-}" ] && printf "Fail\t%s\n" "$(basename "$base")" >> "$SCORE_PASSLIST"
    case $g in
      error:*)   fnamep=$((fnamep+1)) ;;
      warning:*) fwarnp=$((fwarnp+1)) ;;
    esac
  fi
done
fi

# --------------------------------------------------------------------------
# interaction
# --------------------------------------------------------------------------
#
# Upstream drives test/interaction two ways, and 523 is the two of them added
# up:
#
#   * 465 "simple" cases -- an .agda/.lagda with an .in next to it and no .sh
#     -- run by `Interaction.Simple.Tests` (test/Interaction/Simple/Tests.hs).
#     The .in is a script in a small shorthand, expanded by a fixed chain of
#     `sed` substitutions into IOTCM command lines, fed to
#     `agda --interaction` on stdin; stdout is normalised by a fixed chain of
#     regexes and compared against the .out golden.  The comparison is
#     `T.words t1 == T.words t2` (Utils.textDiffWithTouch), i.e. exact but
#     whitespace-insensitive.
#
#   * 58 scripted cases -- the ones with a .sh or .hs driver, or with no .in
#     at all -- run by test/interaction/Makefile's `run_test`.  These used to
#     be skipped with the note "they need `runghc` and the Agda source tree's
#     mk/*.mk".  **Measured, 2026-09-15, that was wrong for 55 of the 58**:
#
#       35  a .sh driver, which the Makefile runs as `bash ./X.sh $(AGDA_BIN)
#           "$(RUNGHC)"`.  Only two of the 35 use the second argument at all;
#           the rest just pipe IOTCM commands into the binary.  No ghc needed.
#       17  a .hs driver that imports only `RunAgda` (base + process), i.e. it
#           drives the *binary* over a pipe.  Needs `runghc` on PATH and
#           nothing from the Agda Haskell package.
#        3  a .hs driver that also imports `Agda.Version` -- Issue1232,
#           Issue720, Issue983.  These need the Agda Haskell package on ghc's
#           package path, which is the library this port replaces, so they are
#           genuinely out of reach.
#        3  no driver and no .out golden at all (Issue6194, Issue6261c,
#           Issue8634): unscoreable for either binary.
#
#     So both halves are attempted here now.  `run_test`'s output filter is a
#     *different* chain from `interaction_filter` above -- it is the Makefile's
#     `filter` piped through `test/interaction/clean.sh` -- and is transcribed
#     as `makefile_filter` below.  Checked against `agda` 2.9.0: it passes 28
#     of the 35 .sh cases and 13 of the 17 .hs cases, which is what says the
#     transcription is faithful rather than vacuous.
#
#     The corpus is COPIED to a scratch tree first.  The drivers write .agdai
#     files, a highlighting-tmp/ and sometimes MAlonzo/ next to the sources,
#     and $AGDA is the reference corpus.  The copy keeps the `test/interaction`
#     tail of the path because `clean.sh` matches on it.
#
#     The .hs half is attempted only when `runghc` is on PATH -- the same test
#     the Makefile makes -- and is skipped, counted as not attempted, when it
#     is not.
#
# `interaction_expand` and `interaction_filter` below are transcriptions of
# `expandInScript` and `filterOutput` from Tests.hs, and `interaction_words`
# is `Utils.textDiffWithTouch`'s `T.words t1 == T.words t2`.  Nothing here is
# looser than upstream: if a case only half-works it does not pass.
#
# Checked by running this row against the real `agda` 2.9.0 binary, which is
# the only way to know the transcription is faithful.
# `crates/agda-driver/tests/interaction_golden.rs` has an independent Rust
# transcription of the same two functions; they agree.
#
# If you repeat that check: run the reference binary with
#
#     Agda_datadir=$HOME/agda/src/data scripts/score.sh $(command -v agda)
#
# Without it, ~27 cases "fail" for the reference binary too, every one of them
# only in a character offset into `lib/prim/Agda/Primitive.agda` and friends
# (e.g. `446` where the golden says `388`).  Those offsets are definition
# sites in the *primitive library*, and an installed `agda` resolves that
# library through its own data directory, not through `~/agda`, so it reads a
# different copy from the one the goldens were recorded against.  It is an
# environment mismatch, not a harness bug -- setting `Agda_datadir` makes them
# pass.

IDIR="$AGDA/test/interaction"
IPARENT="$AGDA/test/"

interaction_expand() {  # $1 = .in file, $2 = absolute path of the .agda file
  sed -e 's/ioTCM/IOTCM/g' \
      -e 's/cmd_give/(cmd_give WithoutForce)/g' \
      -e 's/cmd_/Cmd_/g' \
      -e 's/showImplicitArgs/ShowImplicitArgs/g' \
      -e 's/toggleImplicitArgs/ToggleImplicitArgs/g' \
      -e 's/top_command/IOTCM currentFile None Indirect/g' \
      -e 's/goal_command \([0-9]\+\) (\([^)]\+\)) \("[^"]*"\)/IOTCM currentFile None Indirect (\2 \1 noRange \3)/g' \
      -e 's/goal_command \([0-9]\+\) \([^ ]\+\) \("[^"]*"\)/IOTCM currentFile None Indirect (\2 \1 noRange \3)/g' \
      -e "s:currentFile:\"$2\":g" \
      -e "s+currentFullPath+\"$2\"+g" \
      "$1"
}

interaction_filter() {
  sed -E -e 's/\\n/ /g' \
         -e 's/Agda2> //g' \
         -e "s#$IDIR/##g" \
         -e "s#$IDIR##g" \
         -e "s#$IPARENT#../#g" \
         -e 's#[^ ("]*lib.prim#agda-default-include-path#g' \
         -e 's#\(agda2-highlight-load-and-delete-action .*\)#(agda2-highlight-load-and-delete-action)#g' \
         -e 's/[.]hs:[0-9]+:[0-9]+/.hs:«line»:«col»/g' \
         -e 's/in Agda?-[.0-9]+(-[[:alnum:]]+)?/«Agda-package»/g' \
         -e 's/\(agda2-info-action "\*Agda Version\*" "Agda version [.0-9]+(-[[:alnum:]]+(-[[:alnum:]]+)?)?" nil\)/(agda2-info-action "*Agda Version*" "Agda version «Agda-version»" nil)/g' \
         -e 's/ +/ /g'
}

interaction_words() { words; }

ip=0; it=0; isimple=0
if [ "$ONLY" = all ] || [ "$ONLY" = interaction ]; then
  ITMP=$(mktemp -d)
  for f in $(cd "$IDIR" && ls *.agda *.lagda* 2>/dev/null); do
    it=$((it+1))
    [ "${SCORE_LIMIT:-0}" != 0 ] && [ $isimple -ge "${SCORE_LIMIT:-0}" ] && continue
    b=$(agda_base "$f")
    [ -n "${SCORE_ONE:-}" ] && [ "$b" != "$SCORE_ONE" ] && continue
    # Scripted case: driven by the Makefile through ghc, not attempted.
    { [ -f "$IDIR/$b.in" ] && [ ! -f "$IDIR/$b.sh" ]; } || continue
    isimple=$((isimple+1))
    flags=""
    [ -f "$IDIR/$b.flags" ] && flags=$(cat "$IDIR/$b.flags")
    interaction_expand "$IDIR/$b.in" "$IDIR/$f" > "$ITMP/in"
    ( cd "$IDIR" && timeout 60 "$RUN" -v0 -i . -i .. --interaction \
        --ignore-interfaces --no-default-libraries --color=never $flags \
        < "$ITMP/in" ) > "$ITMP/raw" 2>/dev/null; irc=$?
    # 124 is `timeout`, 137 a SIGKILL (the memory cap): never silent.
    case $irc in 124|137) echo "  interaction KILLED (status $irc): $b" >&2 ;; esac
    interaction_filter < "$ITMP/raw" | interaction_words > "$ITMP/act"
    if [ -f "$IDIR/$b.out" ]; then
      # An *empty* golden is a real expectation (Token-highlighting-with-parse-error),
      # so this must not be folded into the test below: `interaction_words`
      # exits non-zero on empty input.
      interaction_words < "$IDIR/$b.out" > "$ITMP/exp"
    else
      # No golden value at all.  tasty-silver reports that as a failure (it
      # offers to create one), so make sure nothing can match it.
      printf '<no-golden-out-file>\n' > "$ITMP/exp"
    fi
    if cmp -s "$ITMP/act" "$ITMP/exp"; then
      ip=$((ip+1)); [ -n "${SCORE_PASSLIST:-}" ] && printf "interaction\t%s\n" "$b" >> "$SCORE_PASSLIST"
    elif [ "${SCORE_VERBOSE:-0}" != 0 ]; then
      echo "  interaction FAIL: $b" >&2
      [ "${SCORE_VERBOSE:-0}" = 2 ] && diff "$ITMP/exp" "$ITMP/act" >&2 | head -30
    fi
    rm -f "$ITMP/in" "$ITMP/raw" "$ITMP/act" "$ITMP/exp"
  done
  rmdir "$ITMP" 2>/dev/null
fi

# --------------------------------------------------------------------------
# interaction, the Makefile-driven half
# --------------------------------------------------------------------------

# `test/interaction/Makefile`'s `filter`, piped through its `clean.sh`.
# `$1` is the copied corpus directory, which stands in for the Makefile's
# `$(pwd)`; `$2` is its `$(TMPDIR)`.
makefile_filter() {  # $1 = corpus dir, $2 = tmpdir
  sed -e "s\"$1/\"\"g" \
      -e "s\"$1\"\"g" \
      -e "s\" \\\"$2.*\\\"\"\"" \
      -e 's"[^ ("]*lib.prim"agda-default-include-path"g' \
      -e 's/\((agda2-info-action "\*Agda Version\*" "Agda version \([[:digit:]]\+\.\)\+[[:digit:]]\+\)\(-[[:alnum:]]\+\(-dirty\)\?\)\?\(" nil)\)/\1\5/g' \
      -e 's/\(\\n\| \)\+/ /g' \
      -e 's/^ //g' \
      -e '/Linking /d' \
      -e 's/Agda2> //g' \
  | bash "$1/clean.sh" sed
}

imp=0; imt=0; imskip=0
# `clean.sh` is half of `makefile_filter` and is read out of the corpus, not
# transcribed, so a corpus that does not ship one cannot be scored this way.
# Every case then falls into "not attempted", which is what the row prints.
if { [ "$ONLY" = all ] || [ "$ONLY" = interaction ]; } && [ -f "$IDIR/clean.sh" ]; then
  MTMP=$(mktemp -d)
  mkdir -p "$MTMP/test"
  cp -r "$IDIR" "$MTMP/test/interaction"
  MDIR="$MTMP/test/interaction"
  # The Makefile's `export TMPDIR=$(PWD)/highlighting-tmp`.  `$(PWD)` is the
  # directory `make -C test/interaction` was *started* from, the source root,
  # so the directory is NOT under the corpus directory -- and it must not be:
  # `makefile_filter` strips the corpus directory first, and its third rule,
  # which deletes the temporary file's name from
  # `(agda2-highlight-load-and-delete-action "...")`, matches the absolute
  # name only.  With `$MDIR/highlighting-tmp` here that rule never fired and
  # the ten goldens with that response could not be matched by any binary
  # (measured with `agda` 2.9.0: Issue641, Issue3082, Issue2447, Issue2447b,
  # Issue2447c, Issue2447d, Issue2174a, Issue2937 and Issue2728-2 fail before
  # and pass after).
  MTD="$MTMP/highlighting-tmp"
  mkdir -p "$MTD"
  have_runghc=0; command -v runghc >/dev/null 2>&1 && have_runghc=1
  for f in $(cd "$MDIR" && ls *.agda *.lagda* 2>/dev/null); do
    b=$(agda_base "$f")
    # The complement of the `.in`-driven set above: this is exactly the
    # Makefile's `AgdaFilesWithoutIn`.
    { [ -f "$MDIR/$b.in" ] && [ ! -f "$MDIR/$b.sh" ]; } && continue
    [ -n "${SCORE_ONE:-}" ] && [ "$b" != "$SCORE_ONE" ] && continue
    if [ -f "$MDIR/$b.hs" ]; then
      # `if test -f $*.hs then $(RUNGHC) --ghc-arg=-v0 --ghc-arg=-w ./$*.hs $(AGDA_BIN)`
      if [ $have_runghc = 0 ]; then imskip=$((imskip+1)); continue; fi
      ( cd "$MDIR" && rm -f "$b.agdai"; TMPDIR="$MTD" BUILDDIR=_build/ \
          timeout 120 runghc --ghc-arg=-v0 --ghc-arg=-w "./$b.hs" "$RUN" \
          </dev/null 2>&1 ) > "$MTMP/raw"
      # A driver that cannot even be compiled because the Agda Haskell
      # package is missing has not been *attempted*; saying otherwise would
      # count a toolchain gap as a port failure.
      if grep -q "Could not find module .Agda\." "$MTMP/raw"; then
        imskip=$((imskip+1)); continue
      fi
    elif [ -f "$MDIR/$b.sh" ]; then
      # `else bash ./$*.sh $(AGDA_BIN) "$(RUNGHC)"`
      ( cd "$MDIR" && rm -f "$b.agdai"; TMPDIR="$MTD" BUILDDIR=_build/ \
          timeout 120 bash "./$b.sh" "$RUN" runghc </dev/null 2>&1 ) > "$MTMP/raw"
    else
      # No driver at all; the Makefile has no rule that produces output.
      imskip=$((imskip+1)); continue
    fi
    imt=$((imt+1))
    makefile_filter "$MDIR" "$MTD" < "$MTMP/raw" | words > "$MTMP/act"
    if [ -f "$MDIR/$b.out" ]; then
      words < "$MDIR/$b.out" > "$MTMP/exp"
    else
      printf '<no-golden-out-file>\n' > "$MTMP/exp"
    fi
    if cmp -s "$MTMP/act" "$MTMP/exp"; then
      imp=$((imp+1)); [ -n "${SCORE_PASSLIST:-}" ] && printf "interaction\t%s\n" "$b" >> "$SCORE_PASSLIST"
    elif [ "${SCORE_VERBOSE:-0}" != 0 ]; then
      echo "  interaction FAIL: $b (Makefile-driven)" >&2
      [ "${SCORE_VERBOSE:-0}" = 2 ] && diff "$MTMP/exp" "$MTMP/act" >&2 | head -30
    fi
    rm -f "$MTMP/raw" "$MTMP/act" "$MTMP/exp"
  done
  rm -rf "$MTMP"
fi
ip=$((ip + imp))
isimple=$((isimple + imt))

tot=$((st+ft+it)); pass=$((sp+fp+ip))
printf '\n  Succeed      %5d / %4d   (%d of them have a .warn golden; %d matched it)\n' \
       $sp $st $swarn $swarnp
printf '                             follows newer upstream (%d): passes the 2.9.0 binary rejects\n' $sfollow
printf '  Fail         %5d / %4d   (%d rejected, %d with the wrong error)\n' \
       $fp $ft $frej $((frej-fp))
printf '                             by error name %d/%d, by warning name %d/%d, by transcript %d/%d, unscoreable %d\n' \
       $fnamep $fname $fwarnp $fwarn $ftransp $ftrans $funscore
printf '  interaction  %5d / %4d   (%d attempted here, %d not attempted: no driver, or the Agda Haskell package)\n' \
       $ip $it $isimple $((it-isimple))
printf '  ---------------------------\n'
[ $tot -gt 0 ] || tot=1
printf '  TOTAL        %5d / %4d   (%d%%)\n\n' $pass $tot $((pass*100/tot))

# Fail closed on the interaction row.  The corpus is listed a second time,
# independently of the loops above, and every listed case must have been
# either attempted or deliberately skipped.  (`SCORE_ONE`/`SCORE_LIMIT` runs
# are partial by request.)
if { [ "$ONLY" = all ] || [ "$ONLY" = interaction ]; } \
   && [ -z "${SCORE_ONE:-}" ] && [ "${SCORE_LIMIT:-0}" = 0 ]; then
  ilisted=$(find "$IDIR" -maxdepth 1 \( -name '*.agda' -o -name '*.lagda*' \) | wc -l)
  iseen=$((isimple + imskip))
  # No Makefile half (no `clean.sh`): only the first loop ran.
  [ -f "$IDIR/clean.sh" ] || iseen=$ilisted
  if [ "$ilisted" -ne "$it" ] || [ "$iseen" -ne "$ilisted" ]; then
    echo "SCORE INCOMPLETE: interaction lists $ilisted cases, the loops saw $it and accounted for $iseen" >&2
    exit 3
  fi
fi
SCORE_DONE=1

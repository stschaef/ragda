#!/usr/bin/env bash
# Regenerate `docs/scope/mikan-out-of-scope.tsv`.
#
#   scripts/derive-mikan-scope.sh              # write docs/scope/mikan-out-of-scope.tsv
#   scripts/derive-mikan-scope.sh -            # write to stdout
#   scripts/derive-mikan-scope.sh --explain    # add a third column: the options that fired
#   scripts/derive-mikan-scope.sh --probe      # re-derive the option tables from the
#                                              # two binaries and diff them against the
#                                              # tables baked in below (slow: ~25 min)
#
# ---------------------------------------------------------------------------
# THE CRITERION
# ---------------------------------------------------------------------------
#
# A case is out of scope when **Mikan cannot be given it at all** -- not when
# Mikan rejects it.  Mikan rejecting a `Fail` case is the *correct* answer and
# must stay in the denominator, so "mikan exits non-zero" and "mikan prints a
# ParseError" are both unusable as the test.
#
# The test used here is on the case's *effective option set*: the union of
#
#   * every `{-# OPTIONS ... #-}` pragma in the case file, and
#   * the whole of the case's `.flags` file (which upstream appends to the
#     command line verbatim -- see the header of `scripts/score.sh`),
#
# and the case is out of scope iff that set names a long option that
#
#     **Agda 2.9.0 accepts and Mikan rejects at its option layer**
#
# -- either because Mikan's `deadPragmaOptions` removes it ("Option --X has
# been removed because Mikan does not support ...") or because Mikan has no
# such option at all ("Unrecognized option").  Both are decided before a line
# of the program is looked at, so neither can be confused with Mikan passing
# judgement on the program.  The "and Agda accepts it" half is what keeps
# `Fail/UnrecognizedOption`, `Fail/GuardednessPreservingTypeConstructors` and
# the other cases whose *golden output is itself an option error* in scope:
# there ragda must reproduce Agda's error, and it can.
#
# Deliberately NOT part of the criterion, because each would over-include, and
# over-including is the dangerous direction (it shrinks the denominator and
# inflates the reported score):
#
#   * `mikan` exit != 0            -- makes every `Fail` case out of scope.
#   * `mikan` prints `[ParseError]`-- a genuinely malformed `Fail` case
#                                     parse-errors under real agda too.
#   * `mikan`'s removal message    -- the OLD criterion; see below.
#
# And deliberately NOT included, because it would UNDER-include, which is the
# safe direction: a case that uses a removed feature without naming its flag.
# `scripts/derive-mikan-scope.sh --unflagged` prints the 51 cases that
# mention erasure/cohesion/guarded/rewrite *syntax* while naming no removed
# option.  They are left IN scope on purpose.  If a later session wants them,
# each has to be argued individually.
#
# ---------------------------------------------------------------------------
# WHY THE PREVIOUS DERIVATION WAS WRONG
# ---------------------------------------------------------------------------
#
# The file used to be built by running mikan over every case and keeping the
# ones it rejected with its own *message* -- "has been removed because Mikan
# does not support ...".  That is blind to exactly the cases that use a
# removed feature hardest, because **Mikan's parser does not know the surface
# syntax of the features Mikan removed**, and parsing happens before the
# OPTIONS pragma is ever applied:
#
#   $ mikan test/Succeed/HeterogeneousRewriting.agda      # {-# OPTIONS --rewriting #-}
#   ...:14.5: error: [ParseError]
#   REWRITE<ERROR>  resize-id #-}
#
#   $ mikan test/Fail/Erased-data-1.agda                  # {-# OPTIONS --erasure #-}
#   ...:3.6: error: [ParseError]
#   @<ERROR> 0 D : Set where
#
# Neither run ever prints "has been removed", so neither was ever collected.
# 111 `Succeed` and 62 `Fail` `--rewriting` cases went missing this way, as did
# the 29 `Fail` erasure cases (`Erased-data-*`, `Erased-modules-*`,
# `Erased-record-*`, `TranspErasedPi-*`, `Issue7146`, `Issue7944`,
# `EraseRecordParametersFail1`).  The old derivation also recursed into
# subdirectories and keyed on basename, which put eight helper modules that
# are not test cases at all (`Succeed/Erased`, `Succeed/Cubical`, ...) into the
# file and so subtracted eight phantom rows from the denominator.
#
# Keying on the *option set* rather than on the message is immune: the OPTIONS
# pragma is in the source text whether or not Mikan can get far enough to read
# it.
#
# ---------------------------------------------------------------------------
# PROVENANCE OF THE TWO TABLES
# ---------------------------------------------------------------------------
#
# REMOVED: `deadPragmaOptions` in
#   $MIKAN/src/full/Mikan/Interaction/Options/Base.hs (`removedOption` entries)
#   minus the same list in $AGDA/src/full/Agda/Interaction/Options/Base.hs --
#   i.e. the options Mikan removes *and Agda still has*.  Agda 2.9.0's own
#   removals (guardedness-preserving-type-constructors, no-coverage-check,
#   no-sort-comparison, subtyping, no-subtyping, no-flat-split) are excluded:
#   ragda must reproduce Agda's removal message for those, so they stay in
#   scope.
#
# ABSENT: options that appear in the corpus, that `agda` accepts and that
#   `mikan` answers with "Unrecognized option".  Measured, not transcribed;
#   `--probe` re-measures.  These are whole subsystems Mikan deleted rather
#   than options it politely retired.
#
# Every case this script emits was additionally checked by *running* mikan on
# it: zero of them are accepted by mikan.  That check is a filter only -- it
# can remove a case from the set, never add one.
set -uo pipefail

AGDA=${AGDA_REFERENCE_REPO:-$HOME/agda}
MIKAN_REPO=${MIKAN_REFERENCE_REPO:-$HOME/mikan}
here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT=$here/docs/scope/mikan-out-of-scope.tsv

# --- the two tables -------------------------------------------------------
#
# Mikan removes these and Agda 2.9.0 does not.  `removedOption` in Mikan's
# deadPragmaOptions; every one carries a "because Mikan does not support ..."
# remark except `with-K` ("because Mikan only supports cubical type theory").
REMOVED='
with-K
sized-types  no-guardedness  forced-argument-recursion
rewriting  local-rewriting  confluence-check  local-confluence-check
erasure  erased-cubical  erased-matches  erased-record-parameters
irrelevant-projections  experimental-irrelevance
cohesion  flat-split
guarded
polarity
injective-type-constructors
'

# Agda has these, Mikan has no such option at all ("Unrecognized option").
# Measured, not transcribed: every one of the 122 long options that occur
# anywhere in the corpus was put to both binaries (`--probe`), and these are
# the ones agda accepts and mikan does not know.  Whole subsystems Mikan
# deleted, rather than options it politely retired.
#   compile ghc ghc-dont-call-ghc ghc-flag js js-es6  -- no backends
#   interactive                                       -- no REPL
#   the rest                                          -- absent language features
ABSENT='
compile  ghc  ghc-dont-call-ghc  ghc-flag  js  js-es6
interactive
type-in-type  cumulativity  omega-in-omega  large-indices
no-irrelevance  no-two-level  no-universe-polymorphism
erase-record-parameters
-c
'
# `-c` is the short spelling of `--compile`; agda takes it, mikan answers
# "Unrecognized option: -c (did you mean --css ?)".  Five `Fail` cases spell
# the backend that way and no other.  It is the only short option in the
# corpus that is a gap: `-v`, `-W…` and `-RTS` are all fine under both.
#
# DELIBERATELY NOT in ABSENT, though the probe reports them as gaps:
#
#   --syntactic-equality / --no-syntactic-equality  (4 cases)
#
# Mikan dropped the syntactic-equality shortcut, but it is a *fuel knob* with
# no semantic content -- the programs are perfectly expressible, and a ragda
# that accepted and ignored the flag would be right.  That is a judgement
# call, and the direction of the judgement is the safe one: those 4 cases
# stay IN the denominator.

# ---------------------------------------------------------------------------
agda_base() { printf '%s' "$1" | sed -E 's/\.l?agda(\.(md|rst|tex|org|tree|typ))?$//'; }

# The case's effective option set: every OPTIONS pragma in the source plus the
# whole `.flags` file.  Long options are normalised to a bare name
# (`--foo=bar` -> `foo`); short options are kept with their dash (`-c`), which
# is why they cannot collide with a long name.
opts_of() {  # $1 = base (no extension), $2 = source file
  { tr '\n' ' ' < "$2" | grep -oE '\{-#[[:space:]]*OPTIONS[^#]*#-\}'
    cat "$1.flags" 2>/dev/null
  } | tr -s '[:space:]' '\n' \
    | sed -nE 's/^--([a-zA-Z][^=]*)(=.*)?$/\1/p; s/^(-[a-zA-Z])$/\1/p'
}

each_case() {  # emits: suite \t name \t file \t base
  for suite in Succeed Fail; do
    for f in "$AGDA"/test/$suite/*.agda "$AGDA"/test/$suite/*.lagda*; do
      [ -f "$f" ] || continue
      b=$(agda_base "$f")
      printf '%s\t%s\t%s\t%s\n' "$suite" "$(basename "$b")" "$f" "$b"
    done
  done
}

gap_re() { printf '%s\n' "$REMOVED" "$ABSENT" | tr -s '[:space:]' '\n' | grep -v '^$' \
             | sort -u | paste -sd'|' - | sed 's/^/^(/; s/$/)$/'; }

# One last filter, and it can only ever REMOVE a case from the set.
#
# A `Fail` case is scored on the *name* of the error in its golden, so if
# Mikan happens to reject it with exactly that error anyway, the case is still
# winnable under the Mikan dialect and must stay in scope -- naming a removed
# option is then beside the point.  That happens when the golden's error is
# raised before the option layer runs.  `--refine` re-derives this list by
# running mikan over every `Fail` row and comparing `score.sh`'s `golden_key`
# of its output against the golden's.  Over all 372 `Fail` rows there is
# exactly one:
#
#   Fail/TabsInPragmas  --  golden error:ParseError (a tab inside the OPTIONS
#   pragma).  The lexer fires before `--type-in-type` is ever looked at, and
#   mikan reports the same ParseError.
KEEP_IN_SCOPE='
Fail	TabsInPragmas
'

derive() {  # $1 = "explain" to add the third column
  local re; re=$(gap_re)
  each_case | while IFS=$'\t' read -r suite name f b; do
    hits=$(opts_of "$b" "$f" | grep -E "$re" | sort -u | paste -sd, -)
    [ -z "$hits" ] && continue
    keep=$(printf '%s\n' "$KEEP_IN_SCOPE" | grep -xF "$suite	$name")
    [ -n "$keep" ] && continue
    if [ "${1:-}" = explain ]; then printf '%s\t%s\t%s\n' "$suite" "$name" "$hits"
    else                            printf '%s\t%s\n'     "$suite" "$name"; fi
  done
}

# Re-derive KEEP_IN_SCOPE: run mikan over every `Fail` row of the set and
# print the ones where its error name equals the golden's.
refine() {
  local MIKAN=${MIKAN_BIN:-}
  [ -n "$MIKAN" ] || MIKAN=$(find "$MIKAN_REPO/dist-newstyle" -type f -name mikan | head -1)
  [ -x "$MIKAN" ] || { echo "no mikan binary; set MIKAN_BIN" >&2; return 1; }
  local T; T=$(mktemp -d); trap 'rm -rf "$T"' RETURN
  golden_key() {
    awk '
      e == "" && match($0, /error: \[[^]]+\]/)          { e = substr($0, RSTART+8,  RLENGTH-9) }
      w == "" && match($0, /warning: -W\[no\][A-Za-z]+/) { w = substr($0, RSTART+15, RLENGTH-15) }
      END { if (e != "") print "error:" e; else if (w != "") print "warning:" w }' "$@"
  }
  case_flags() {
    [ -f "$1.flags" ] || return 0
    tr -s '[:space:]' '\n' < "$1.flags" | awk '
      $0=="+RTS"{r=1;next} $0=="-RTS"{r=0;next} r==1{next} NF{print}' | tr '\n' ' '
  }
  local re; re=$(gap_re)
  each_case | while IFS=$'\t' read -r suite name f b; do
    [ "$suite" = Fail ] || continue
    opts_of "$b" "$f" | grep -qE "$re" || continue
    g=$(golden_key "$b.err" 2>/dev/null); [ -n "$g" ] || continue
    ( cd "$AGDA" && timeout 25 "$MIKAN" --ignore-interfaces --no-write-interfaces \
        -i "$AGDA/test/$suite" "$f" $(case_flags "$b") ) >"$T/o" 2>"$T/e"
    [ "$g" = "$(golden_key "$T/o" "$T/e" 2>/dev/null)" ] && printf '%s\t%s\t%s\n' "$suite" "$name" "$g"
  done
}

# Cases that use the *syntax* of a removed feature while naming no removed
# option.  Reported, never emitted: leaving them in scope is the safe error.
unflagged() {
  local re; re=$(gap_re)
  each_case | while IFS=$'\t' read -r suite name f b; do
    # Not `opts_of ... | grep -q`: under `pipefail` the SIGPIPE `grep -q`
    # sends upstream makes the whole pipeline exit 141, and the test never
    # fires.  That bug once reported 451 unflagged cases instead of 51.
    hits=$(opts_of "$b" "$f" | grep -E "$re" | head -1)
    [ -n "$hits" ] && continue
    why=""
    grep -qE '@0|@erased|@ω|@plenty' "$f"                  && why="$why erasure-syntax"
    grep -qE '@♭|@flat|@♯|@⊤'        "$f"                  && why="$why cohesion-syntax"
    grep -qE '@lock|@tick'            "$f"                  && why="$why guarded-syntax"
    grep -qE '\{-#[[:space:]]*REWRITE' "$f"                 && why="$why REWRITE-pragma"
    grep -qE 'Agda\.Builtin\.Size|BUILTIN SIZE' "$f"        && why="$why size-builtin"
    grep -qE '\{-#[[:space:]]*(POLARITY|INJECTIVE_FOR_INFERENCE)' "$f" && why="$why pragma"
    [ -n "$why" ] && printf '%s\t%s\t%s\n' "$suite" "$name" "${why# }"
  done
}

# Re-measure both tables against the two binaries.  Slow.
probe() {
  local MIKAN=${MIKAN_BIN:-}
  [ -n "$MIKAN" ] || MIKAN=$(find "$MIKAN_REPO/dist-newstyle" -type f -name mikan | head -1)
  [ -x "$MIKAN" ] || { echo "no mikan binary; set MIKAN_BIN" >&2; return 1; }
  local W; W=$(mktemp -d); trap 'rm -rf "$W"' RETURN
  printf 'module Empty where\n' > "$W/Empty.agda"
  kind() {  # $1 = binary, $2 = option
    local o rc
    o=$(cd "$W" && timeout 60 "$1" --ignore-interfaces --no-write-interfaces "$2" Empty.agda 2>&1); rc=$?
    if   printf '%s' "$o" | grep -qF 'has been removed';    then echo removed
    elif printf '%s' "$o" | grep -qF 'Unrecognized option'; then echo unrecognized
    elif [ $rc -eq 0 ]; then echo ok
    else echo "err$rc"; fi
  }
  echo "# option<TAB>agda<TAB>mikan<TAB>gap?  (gap = mikan removed/unrecognized, agda neither)"
  each_case | while IFS=$'\t' read -r _ _ f b; do opts_of "$b" "$f"; done | sort -u |
  while read -r opt; do
    a=$(kind agda "--$opt"); m=$(kind "$MIKAN" "--$opt")
    g=no
    case "$m" in removed|unrecognized) case "$a" in removed|unrecognized) ;; *) g=GAP;; esac;; esac
    printf '%s\t%s\t%s\t%s\n' "$opt" "$a" "$m" "$g"
  done
}

case "${1:-}" in
  --explain)  derive explain ;;
  --unflagged) unflagged ;;
  --probe)    probe ;;
  --refine)   refine ;;
  -)          derive ;;
  "")         derive | LC_ALL=C sort > "$OUT.new" && mv "$OUT.new" "$OUT"
              echo "wrote $OUT ($(wc -l < "$OUT") cases)" ;;
  *)          echo "usage: $0 [- | --explain | --unflagged | --probe | --refine]" >&2; exit 2 ;;
esac

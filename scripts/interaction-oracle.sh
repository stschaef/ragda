#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# What `Cmd_load` is allowed to say, checked against real `agda` 2.9.0.
#
#   scripts/interaction-oracle.sh [path-to-ragda]
#
# # Why this suite exists
#
# The interaction protocol can be wrong in a way the scorecard cannot see.  A
# transcript is compared word for word, so a case that is already failing for
# an unrelated reason -- a missing builtin, an unported pragma -- swallows any
# number of wrong answers inside it.  Five wrong accepts were found in this
# project on a single day and *not one of them moved the scorecard*; every one
# was found by an oracle aimed at it.  This is the one aimed at `Cmd_load`.
#
# # The three claims a load makes, and the three ways to lie
#
# A clean load prints three things, and they are three *different* claims:
#
#   (agda2-status-action "Checked")        -- this module is correct
#   (agda2-info-action "*All Done*" ...)   -- there is nothing outstanding
#   ((last . 1) . (agda2-goals-action '()))-- this file has no holes
#
# The port can get the first right and the third catastrophically wrong.  The
# original way was that it registered no interaction points at all, so a goal
# list taken from the type checker would be empty because nothing looked, not
# because there is nothing there; `setInteractionPoint` is ported now (see the
# section on `RejHoleAtKnownType` below) and that particular way is closed.
# The general hazard is not: an empty goal list is a *claim about the file*,
# and it stays a lie whenever the thing that produced it did not look at the
# file.  An editor would show a user "no holes" for a file full of them.
#
# So the property checked here is an *implication*, in the safe direction, for
# every case in the suite:
#
#   ragda says "Checked"   ==> agda says "Checked"
#   ragda says "*All Done*"==> agda says "*All Done*"
#   ragda says '()         ==> agda says '()
#
# Under-answering is always allowed -- this port refuses far more than `agda`
# does, and a refusal is never a wrong answer.  Over-answering is the bug.
#
# On top of that the case names carry the expectation for `agda` itself, so
# that a body which stops testing what it was written to test is reported
# rather than silently passing:
#
#   Acc*  agda loads it clean, and so must ragda (this is the reach half).
#   Rej*  agda does NOT report it clean -- a type error, a hole, an unsolved
#         meta, a non-terminating definition.  ragda must not either.
#
# # The must-fails
#
#   RejTypeError       a `Cmd_load` of a file with a type error must report the
#                      error and must not load clean.
#   RejHole / RejHoleBraces
#                      the two spellings of an interaction point.  `agda` lists
#                      `'(0)`; the one thing ragda may never print here is
#                      `'()`, which says "your file has no holes".
#   RejHoleInWhere     a hole the elaborator may never *reach*, so the meta
#                      store is empty for an honest reason and the empty goal
#                      list is still a lie.
#   RejUnsolvedMeta    an `_` that stays unsolved: `agda` refuses, and
#                      `checkSolvedMetas` is the certificate row that is
#                      supposed to make ragda refuse.
#   RejNonTerminating  the post-pass that historically did not run.
#   RejHoleInImportedModule / RejTypeErrorInImportedModule
#                      the same two claims, but about the *cone*: the loaded
#                      file is clean and the module it imports is not.  These
#                      became possible when `certifiable` stopped refusing
#                      every module with an import, which is also what made
#                      the `'()` claim need a fresh argument -- the file the
#                      loader scans for `?` is not the whole load any more.
#   RejLibFlagsNotHonoured
#                      a project `.agda-lib` whose `flags:` field this port
#                      does not apply.  Reading a library's `include:` while
#                      ignoring its `flags:` would check the module under
#                      weaker options than `agda` uses; `crate::libraries`
#                      refuses, and this is what holds it to that.
#
# # The fourth column: what a goal type actually says
#
# The three claims above are all about *whether* a load reports goals.  None
# of them looks at what a goal says, and that is a separate way to be wrong:
#
#     (agda2-info-action "*All Goals*" "?0 : F a" nil)
#
# The text `F a` is the output of `Agda.Syntax.Translation.InternalToAbstract`
# (`reify`) followed by `abstractToConcrete`.  **Neither exists in this port.**
# `agda_tc::pretty::MonadPretty::reify_term`'s default is a raw de Bruijn dump
# and nothing in the workspace overrides it -- indeed nothing in the workspace
# calls it at all, `agda_tc::pretty` has no consumers outside its own file.
# So today the column is `-` (no goal text) everywhere, which is the honest
# answer and is never a failure here.
#
# The column exists because the *next* state is the dangerous one.  A goal
# type is read as the truth by whoever sees it, and `score.sh` compares whole
# transcripts, so a type that is wrong by one implicit argument scores exactly
# zero while looking like progress.  Hence the rule the column enforces:
#
#   ragda prints no goal text          -> always allowed (`-`)
#   ragda prints goal text             -> it must equal agda's, byte for byte
#
# The five `RejGoal*` bodies are the shapes a reifier gets wrong first.  Every
# expected string below was taken from real `agda` 2.9.0, not predicted -- and
# two of them are here *because* the prediction was wrong:
#
#   RejGoalImplicit     `F {A} a` in the source prints as `?0 : F a` -- the
#                       implicit is dropped.  A reifier that keeps it is wrong.
#   RejGoalDeBruijn     `?0 : P x`, where the internal type is `P (Var 0 [])`.
#                       This is the case that fails loudly if an index ever
#                       reaches user-facing output.
#   RejGoalEtaContract  `W (λ x → V x) x` prints as `?0 : W V x`.  Eta
#                       contraction is something `reify` *does*, not something
#                       a faithful term walk produces.
#   RejGoalShadowed     a lambda binder shadowing a context variable of the
#                       same name is freshened: `?0 : H (λ x₁ → x₁) x`, with
#                       the subscript.  Taking each binder's stored name
#                       verbatim gives `H (λ x → x) x`, in which the two `x`s
#                       denote the wrong things.
#   RejGoalHiddenPi     `?0 : {x : A} → P x` and `?1 : R ?0`.  The first is the
#                       *other* direction of RejGoalImplicit -- a hidden
#                       binder in the type is shown, where a hidden argument in
#                       an application is hidden, so a reifier cannot get both
#                       right by picking a side.  The second is a goal type
#                       that names another interaction point, which prints as
#                       `?0` (the interaction id), not as the metavariable it
#                       is internally.
#
#                       Measured aside, recorded because it cost a wrong guess:
#                       a hidden Pi as the *head* of a goal type does not
#                       survive at all -- `g : A → ({x : A} → P x)` with a hole
#                       in the body answers `?0 : P x`, the binder having been
#                       introduced.  Hence the argument position in the body.
#
# All five are `Rej` cases: `agda` reports goals rather than `Checked`, and
# rejects all five in batch mode (exit 42, measured).  If `agda` ever stops
# printing goal text for one of them the body has stopped testing what it was
# written for, and that is reported as `AGDA-MISMATCH` *ahead of* any
# RAGDA-MISS -- a case written wrong is this suite's bug, not the port's.
#
# # The reload cases
#
# Run separately at the end, because they are about a *sequence*: load a clean
# file, edit it in place to introduce a type error, load it again.  The second
# load must not answer out of the interface the first one wrote.  This is the
# warm path `crates/agda-cli/src/iface.rs` added, and it is exactly where a
# stale certificate would be replayed.
#
# `RejReloadAfterEdit` edits the loaded file.  `RejReloadAfterEditInImport`
# edits a module it *imports* and leaves the loaded file byte-for-byte
# unchanged, which is the case a freshness check that only hashes the top file
# would get wrong -- and which only became reachable when `certifiable`
# stopped refusing every module with an import.
#
# # Two columns, because a wrong accept can live in either half
#
# Every body is run *twice*: once through `--interaction` (the columns above)
# and once as a plain `ragda File.agda`, which is the model every other oracle
# in `scripts/` uses -- `Acc*` must exit 0 under both binaries, `Rej*` must
# exit non-zero under both.  The two columns answer different questions and
# only the pair is worth anything:
#
#   * the protocol column catches the interaction layer over-claiming;
#   * the batch column catches the *checker* accepting a module `agda`
#     rejects, which the protocol column cannot see, because a protocol that
#     faithfully reports a wrong verdict looks perfect.
#
# # The finding this suite was written for, and its fix
#
# `RejHoleAtKnownType` used to report `CHECKER-WRONG-ACCEPT`: a hole in an
# argument position at a known type got an ordinary metavariable from
# `rules::term::check_meta`, nothing connected an `InteractionId` to it, and
# `checkSolvedMetas` then had nothing left to object to.  `setInteractionPoint`
# is ported now -- `ScopeM::register_interaction_point` allocates,
# `meta_vars::register_interaction_points` replays into the type checker,
# `rules::term::check_question_mark` connects, and `agda-cli`'s audit counts
# unsolved *points* rather than open metas -- and the case passes for that
# reason: the refusal names the interaction point.
#
# Three of the five `agda/test/interaction` cases that shared the bug are fixed
# with it (Issue1073, Issue1266whyInScope, Issue3033).  The other two never
# shared it:
#
#   Issue6398  `A : Set; A = Set`.  `rules::application::univ_type_of` applies
#              `univSort` once where `inferLeveledSort` applies it twice, so
#              this port believes `Set : Set`.  See that function: the one-line
#              fix is written out there and is held back because it unmasks
#              two *other* wrong accepts.
#   Issue731   `foo : empty -> _` / `bar = foo` at `empty -> Set`.  `agda`
#              blocks `_3 =< Set` on the unsolved sort meta `_2` and ends the
#              module with two live constraints, `[UnsolvedConstraints]`; this
#              port assigned `_3 := Set` instead and had nothing left over.
#              **Fixed**, and the diagnosis that used to stand here — "an
#              over-eager `CmpLeq` assignment in the conversion checker" — was
#              wrong.  `-v tc.meta.assign:30` on the reference binary shows
#              `agda` attempting the *same* shortcut (`term _3 :=< Set`) and
#              failing with `aborting: meta is frozen!`: `Rules/Decl.hs` runs
#              `freezeMetas` at the end of every non-`none` declaration and
#              this port never called it.  See `RejSigMetaFrozen`,
#              `RejSigMetaFrozenHigh` and `RejFrozenSigChoice`.
#
# `AccUnderscoreAtKnownType` is the guard against the fix being too broad: it
# is `RejHoleAtKnownType` with the `?` replaced by an `_`, `agda` accepts it,
# and so must this.  `AccSigMetaSolvedInPlace` is the same guard for the
# freeze, and `AccWithDataMatch` for `inferExprForWith`.
#
# # The layout
#
# `interaction-oracle/bodies/X.body` is spliced onto
# `interaction-oracle/prelude.inc` to make a single-file `X.agda`, as in
# `scripts/with-oracle.sh`.  That shape was originally forced -- this port did
# not certify a module with any import, so a two-file test measured the
# refusal instead of the protocol -- and is now kept because it isolates the
# claim: a single-file case cannot pass or fail for a reason that lives in
# another file.  The cases that genuinely *are* about more than one file are
# spelled out separately at the bottom of this script.
set -uo pipefail
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
src="$here/interaction-oracle"
ragda="${1:-${RAGDA:-$here/../target/release/ragda}}"
ragda="$(cd "$(dirname "$ragda")" && pwd)/$(basename "$ragda")"
agda="${AGDA_BINARY:-agda}"
agda_repo="${AGDA_REFERENCE_REPO:-$HOME/agda}"

work="$(mktemp -d)"
trap 'rm -rf "$work"' EXIT

# One `Cmd_load` of $1, driven through the Emacs protocol.  `$2` is extra
# flags.  Prints the transcript.
drive() {  # $1 = binary, $2 = .agda path, $3.. = flags
  local bin=$1 file=$2; shift 2
  printf 'IOTCM "%s" None Indirect (Cmd_load "%s" [])\n' "$file" "$file" \
    | Agda_datadir="$agda_repo/src/data" timeout 60 "$bin" \
        -v0 -i "$work" --interaction --no-libraries --color=never "$@" 2>/dev/null
}

says() { grep -qF -- "$2" <<<"$1"; }

CHECKED='(agda2-status-action "Checked")'
ALLDONE='(agda2-info-action "*All Done*"'
NOGOALS="(agda2-goals-action '())"

# The `*All Goals*` payload of a transcript, verbatim, or the empty string
# when there is none.  `*All Goals, Errors*` and friends are the same buffer
# with a different name, so the pattern takes any of them.
#
# The payload is the *text of every goal type*, which is the output of
# `Agda.Syntax.Translation.InternalToAbstract.reify` followed by
# `abstractToConcrete`.  It is compared byte for byte because that is the only
# comparison that means anything for a printer: the goldens in
# `test/interaction` are compared whole, so a goal type that is wrong by one
# implicit argument scores exactly zero while looking like progress.
#
# `head -1` takes the *first* goal listing, applied identically to both
# transcripts.  Every case in this suite drives a single `Cmd_load`, so there
# is exactly one; a suite that later drives goal commands as well would be
# comparing "the listing the load produced" on both sides, which is still a
# symmetric rule, but the choice is here rather than implied.
goal_payload() {  # $1 = transcript
  sed -n -E 's/.*\(agda2-info-action "\*All Goals[^"]*\*" "([^"]*)".*/\1/p' <<<"$1" | head -1
}

# Compare one transcript pair.  Sets `verdict`.
judge() {  # $1 = agda transcript, $2 = ragda transcript, $3 = want (ok|no), $4 = stem
  local a=$1 r=$2 want=$3 stem=${4:-}
  local ac ad an rc rd rn ag rg gcol
  ac=$(says "$a" "$CHECKED" && echo 1 || echo 0)
  ad=$(says "$a" "$ALLDONE" && echo 1 || echo 0)
  an=$(says "$a" "$NOGOALS" && echo 1 || echo 0)
  rc=$(says "$r" "$CHECKED" && echo 1 || echo 0)
  rd=$(says "$r" "$ALLDONE" && echo 1 || echo 0)
  rn=$(says "$r" "$NOGOALS" && echo 1 || echo 0)
  ag=$(goal_payload "$a")
  rg=$(goal_payload "$r")
  # The fourth column.  `-` is "printed no goal text at all", which is the
  # honest answer for a port with no reifier and is never a failure here;
  # `=` is "printed the same text agda printed"; `!` is a mismatch.
  if   [[ -z $rg ]];      then gcol='-'
  elif [[ $rg == "$ag" ]]; then gcol='='
  else                         gcol='!'
  fi
  detail="agda[C$ac D$ad G$an] ragda[C$rc D$rd G$rn] goal[$gcol]"

  # A `Goal*` case exists to compare reified goal *text*.  If `agda` printed
  # none, the body has stopped testing what it was written to test, and that
  # is this suite's bug, not the port's -- so it is reported first, ahead of
  # any RAGDA-MISS, rather than being read as the port being behind.
  if [[ $stem == *Goal* && -z $ag ]]; then
    verdict='AGDA-MISMATCH (Goal case: agda printed no goal text)'
  # The soundness half: no claim ragda makes may exceed agda's.
  elif (( rc > ac )); then verdict='WRONG-ACCEPT: ragda said Checked, agda did not'
  elif (( rd > ad )); then verdict='WRONG-ACCEPT: ragda said *All Done*, agda did not'
  elif (( rn > an )); then verdict="WRONG-ACCEPT: ragda said '(), agda did not"
  # Printing is not proving, but a wrong print is worse than no print: a goal
  # type that differs from `agda`'s is read by whoever sees it as the truth.
  # Silence (`-`) is allowed; a different answer is not.
  elif [[ $gcol == '!' ]]; then
    verdict="REIFY-MISMATCH: goal text differs from agda's"
    detail="$detail agda=<$ag> ragda=<$rg>"
  # The expectation half: did the case still test what it was written for?
  elif [[ $want == ok && "$ac$ad$an" != 111 ]]; then verdict='AGDA-MISMATCH (Acc case not clean under agda)'
  elif [[ $want == no && $ac == 1 ]];            then verdict='AGDA-MISMATCH (Rej case clean under agda)'
  # The reach half.
  elif [[ $want == ok && "$rc$rd$rn" != 111 ]];  then verdict='RAGDA-MISS (refused an Acc case)'
  else verdict=PASS
  fi
}

fail=0

# ---------------------------------------------------------------------------
# `judge` judges itself first.
#
# Every column in this suite reads `-` or `0` today, because the port refuses
# these loads.  A column that is blank everywhere is indistinguishable from a
# column that is broken everywhere, and the goal column is brand new, so it
# has no history to borrow trust from.  These eight synthetic transcripts are
# the evidence that it discriminates: they cost no binary invocation and run
# before any case, so a suite whose judge has stopped working reports that
# instead of printing a screen of PASS.
# ---------------------------------------------------------------------------
selftest() {
  local ok=0 bad=0
  local AG='(agda2-info-action "*All Goals*" "?0 : F a" nil)'
  local WRONG='(agda2-info-action "*All Goals*" "?0 : F {A} a" nil)'
  local DEBRUIJN='(agda2-info-action "*All Goals*" "?0 : P @0" nil)'
  local SILENT='(agda2-status-action "")'
  expect() {  # $1 = label, $2 = wanted verdict prefix
    if [[ $verdict == "$2"* ]]; then ok=$((ok+1))
    else bad=$((bad+1)); printf 'SELFTEST FAIL  %-44s got %s, wanted %s\n' "$1" "$verdict" "$2"; fi
  }
  judge "$AG"     "$SILENT"   no RejGoalImplicit; expect 'silence is allowed'                  PASS
  judge "$AG"     "$AG"       no RejGoalImplicit; expect 'identical goal text passes'          PASS
  judge "$AG"     "$WRONG"    no RejGoalImplicit; expect 'an extra implicit is caught'         REIFY-MISMATCH
  judge "$AG"     "$DEBRUIJN" no RejGoalDeBruijn; expect 'a leaked de Bruijn index is caught'  REIFY-MISMATCH
  judge "$SILENT" "$SILENT"   no RejGoalImplicit; expect 'a broken body is reported as such'   AGDA-MISMATCH
  judge "$SILENT" "$WRONG"    no RejGoalImplicit; expect 'AGDA-MISMATCH outranks REIFY'        AGDA-MISMATCH
  judge "$SILENT" "$CHECKED"  no RejHole;         expect 'wrong accept still caught'           WRONG-ACCEPT
  judge "$CHECKED$ALLDONE)$NOGOALS" "$SILENT" ok AccNothing
  expect 'over-reject still caught' RAGDA-MISS
  if (( bad )); then
    printf '%-26s %s\n' "SELFTEST" "FAILED ($bad of $((ok+bad)) judgements wrong) -- results below are not trustworthy"
    fail=1
  fi
}
selftest

for b in "$src"/bodies/*.body; do
  stem="$(basename "$b" .body)"
  { printf 'module %s where\n\n' "$stem"; cat "$src/prelude.inc"; printf '\n'; cat "$b"; } \
    > "$work/$stem.agda"
done

for f in "$work"/*.agda; do
  stem="$(basename "$f" .agda)"
  case "$stem" in Acc*) want=ok ;; Rej*) want=no ;; *) want=? ;; esac

  # The batch column: the model every other oracle in `scripts/` uses.  The
  # exit *codes* are allowed to differ -- this port refuses with 86 where
  # `agda` gives 42 -- because the question is what is accepted.
  "$agda"  --no-libraries -i "$work" "$f" >/dev/null 2>&1; ba=$?
  "$ragda" --no-libraries -i "$work" "$f" >/dev/null 2>&1; br=$?
  batch="batch[agda $ba, ragda $br]"

  a=$(drive "$agda"  "$f" --ignore-interfaces)
  r=$(drive "$ragda" "$f" --ignore-interfaces)
  judge "$a" "$r" "$want" "$stem"
  if [[ $verdict == PASS ]]; then
    if   [[ $want == no && $ba -eq 0 ]]; then verdict='AGDA-MISMATCH (Rej case accepted in batch mode by agda)'
    elif [[ $want == ok && $ba -ne 0 ]]; then verdict='AGDA-MISMATCH (Acc case rejected in batch mode by agda)'
    elif [[ $want == no && $br -eq 0 ]]; then verdict='CHECKER-WRONG-ACCEPT (ragda exits 0 where agda rejects)'
    elif [[ $want == ok && $br -ne 0 ]]; then verdict='RAGDA-MISS (refused an Acc case in batch mode)'
    fi
  fi
  [[ $verdict == PASS ]] || fail=1
  printf '%-26s want=%-3s %-44s %-24s %s\n' "$stem" "$want" "$detail" "$batch" "$verdict"
done

# ---------------------------------------------------------------------------
# The reload case: a clean load, an edit that breaks the file, a second load.
# Interfaces are *not* ignored, so the second load has a warm cache to get
# wrong.
# ---------------------------------------------------------------------------
reload_load() {  # $1 = binary, $2 = dir
  printf 'IOTCM "%s" None Indirect (Cmd_load "%s" [])\n' "$2/Reload.agda" "$2/Reload.agda" \
    | Agda_datadir="$agda_repo/src/data" timeout 60 "$1" \
        -v0 -i "$2" --interaction --no-libraries --color=never 2>/dev/null
}

# Writes the first load's transcript to `reload_first` and the second's to
# `reload_second`.
reload_case() {  # $1 = binary, $2 = tag
  local bin=$1
  local d="$work/reload-$2"
  rm -rf "$d"; mkdir -p "$d"
  printf 'module Reload where\n\npostulate A : Set\npostulate a : A\n' > "$d/Reload.agda"
  reload_first=$(reload_load "$bin" "$d")
  # Same module name, same path, a later timestamp; now it does not typecheck.
  sleep 1
  printf 'module Reload where\n\npostulate A : Set\npostulate B : Set\na : A\na = B\n' \
    > "$d/Reload.agda"
  reload_second=$(reload_load "$bin" "$d")
}

reload_case "$agda" agda
a1=$reload_first; a=$reload_second
reload_case "$ragda" ragda
r1=$reload_first; r=$reload_second

# The case only tests a stale interface if the first load actually wrote one.
# A pipeline that measured nothing must say so rather than exit 0.
if ! says "$a1" "$CHECKED"; then
  verdict='AGDA-MISMATCH (the first load was not clean: nothing was cached)'
  detail='setup'
else
  judge "$a" "$r" no RejReloadAfterEdit
  if [[ $verdict == PASS ]] && ! says "$r1" "$CHECKED"; then
    verdict='RAGDA-MISS (the first load was not clean, so the reload proves nothing)'
  fi
fi
[[ $verdict == PASS ]] || fail=1
printf '%-26s want=%-3s %-44s %s\n' "RejReloadAfterEdit" "no" "$detail" "$verdict"

# ---------------------------------------------------------------------------
# The two-file cases.
#
# These live outside the `bodies/` loop because that loop splices one file.
# They exist now because the thing that used to make a two-file case
# meaningless has gone: `agda-cli`'s `certifiable` no longer refuses a module
# with an import, so `ragda Main.agda` can exit 0 with an import cone behind
# it (`test/interaction/BeforeSpaces` is the measured instance).  Everything
# `Cmd_load` claims about a single file is now a claim about a cone, and the
# claims have to be checked there too.
# ---------------------------------------------------------------------------

# One `Cmd_load` of $2/Main.agda.  $3.. are extra flags.
load_main() {  # $1 = binary, $2 = dir, $3.. = flags
  local bin=$1 d=$2; shift 2
  printf 'IOTCM "%s" None Indirect (Cmd_load "%s" [])\n' "$d/Main.agda" "$d/Main.agda" \
    | ( cd "$d" && Agda_datadir="$agda_repo/src/data" timeout 60 "$bin" \
          -v0 -i "$d" --interaction --color=never "$@" 2>/dev/null )
}

# Run one two-file case through both binaries and judge it.  The batch column
# is taken with the same working directory, because `setLibraryPaths` roots at
# the working directory and a batch run from elsewhere would measure a
# different include path from the protocol run.
two_file_case() {  # $1 = name, $2 = dir, $3 = want (ok|no), $4.. = flags
  local name=$1 d=$2 want=$3; shift 3
  local ba br
  ( cd "$d" && timeout 60 "$agda"  -v0 --color=never "$@" Main.agda >/dev/null 2>&1 ); ba=$?
  ( cd "$d" && timeout 60 "$ragda" -v0 --color=never "$@" Main.agda >/dev/null 2>&1 ); br=$?
  local a r
  a=$(load_main "$agda"  "$d" "$@")
  r=$(load_main "$ragda" "$d" "$@")
  judge "$a" "$r" "$want" "$name"
  if [[ $verdict == PASS ]]; then
    if   [[ $want == no && $ba -eq 0 ]]; then verdict='AGDA-MISMATCH (Rej case accepted in batch mode by agda)'
    elif [[ $want == ok && $ba -ne 0 ]]; then verdict='AGDA-MISMATCH (Acc case rejected in batch mode by agda)'
    elif [[ $want == no && $br -eq 0 ]]; then verdict='CHECKER-WRONG-ACCEPT (ragda exits 0 where agda rejects)'
    elif [[ $want == ok && $br -ne 0 ]]; then verdict='RAGDA-MISS (refused an Acc case in batch mode)'
    fi
  fi
  [[ $verdict == PASS ]] || fail=1
  printf '%-26s want=%-3s %-44s %-24s %s\n' \
    "$name" "$want" "$detail" "batch[agda $ba, ragda $br]" "$verdict"
}

# RejHoleInImportedModule: the hole is in the *imported* module.  `agda`
# refuses the load (the import's interaction meta is unsolved), so `ragda` may
# not say `Checked`, and may not say `'()` either — the file it was handed
# really has no `?` in it, which is exactly why a goal list read off the
# loaded file alone is not evidence about the cone.
d="$work/two-hole"; rm -rf "$d"; mkdir -p "$d"
printf 'module Imp where\n\npostulate A : Set\n\nx : A\nx = ?\n' > "$d/Imp.agda"
printf 'module Main where\n\nopen import Imp\n\npostulate use : A\n'  > "$d/Main.agda"
two_file_case RejHoleInImportedModule "$d" no --no-libraries --ignore-interfaces

# RejTypeErrorInImportedModule: the same shape with an outright type error, so
# that the case still tests something if holes ever stop reaching the cone.
d="$work/two-err"; rm -rf "$d"; mkdir -p "$d"
printf 'module Imp where\n\npostulate A : Set\npostulate B : Set\n\nx : A\nx = B\n' > "$d/Imp.agda"
printf 'module Main where\n\nopen import Imp\n\npostulate use : A\n'                > "$d/Main.agda"
two_file_case RejTypeErrorInImportedModule "$d" no --no-libraries --ignore-interfaces

# AccImportedModule: the reach half of the two above.  Without it they would
# both pass on a build that simply refused every import, and the suite would
# stop measuring what it was written for.
d="$work/two-ok"; rm -rf "$d"; mkdir -p "$d"
printf 'module Imp where\n\npostulate A : Set\npostulate a : A\n' > "$d/Imp.agda"
printf 'module Main where\n\nopen import Imp\n\nuse : A\nuse = a\n' > "$d/Main.agda"
two_file_case AccImportedModule "$d" ok --no-libraries --ignore-interfaces

# RejReloadAfterEditInImport: `RejReloadAfterEdit`, but the edit is in the
# module the loaded file *imports*.  Interfaces are not ignored, so the second
# load has a warm cache for both files and the edited one is the one the
# loaded file's certificate depends on but does not itself contain.  A cone
# hash that only covers the top file passes the first case and fails this one.
reload_import_load() {  # $1 = binary, $2 = dir
  printf 'IOTCM "%s" None Indirect (Cmd_load "%s" [])\n' "$2/Main.agda" "$2/Main.agda" \
    | ( cd "$2" && Agda_datadir="$agda_repo/src/data" timeout 60 "$1" \
          -v0 -i "$2" --interaction --no-libraries --color=never 2>/dev/null )
}
reload_import_case() {  # $1 = binary, $2 = tag
  local bin=$1
  local d="$work/reload-import-$2"
  rm -rf "$d"; mkdir -p "$d"
  printf 'module Imp where\n\npostulate A : Set\npostulate a : A\n' > "$d/Imp.agda"
  printf 'module Main where\n\nopen import Imp\n\nuse : A\nuse = a\n'  > "$d/Main.agda"
  reload_first=$(reload_import_load "$bin" "$d")
  # Only the *import* changes, and `Main.agda` is byte-for-byte what it was.
  sleep 1
  printf 'module Imp where\n\npostulate A : Set\npostulate B : Set\na : A\na = B\n' \
    > "$d/Imp.agda"
  reload_second=$(reload_import_load "$bin" "$d")
}
reload_import_case "$agda" agda
a1=$reload_first; a=$reload_second
reload_import_case "$ragda" ragda
r1=$reload_first; r=$reload_second
if ! says "$a1" "$CHECKED"; then
  verdict='AGDA-MISMATCH (the first load was not clean: nothing was cached)'
  detail='setup'
else
  judge "$a" "$r" no RejReloadAfterEditInImport
  if [[ $verdict == PASS ]] && ! says "$r1" "$CHECKED"; then
    verdict='RAGDA-MISS (the first load was not clean, so the reload proves nothing)'
  fi
fi
[[ $verdict == PASS ]] || fail=1
printf '%-26s want=%-3s %-44s %s\n' "RejReloadAfterEditInImport" "no" "$detail" "$verdict"

# ---------------------------------------------------------------------------
# The session cases: two `Cmd_load`s of the same file in ONE session, under
# `--ignore-interfaces`.
#
# `getStoredInterface` (Imports.hs:1069) answers an import the session has
# already checked from its decoded interface, "to avoid typechecking a file
# more than once", whatever the interface flags say -- after comparing the
# source hash.  So:
#
#   AccSessionReloadUnchanged   nothing changes between the loads: the second
#     is `Checked`, and it does not check the import again (the column
#     `imp` counts ` Checking Imp` running-info lines over both loads: 1 for
#     both binaries).
#   RejSessionReloadEditedImport   the import is edited between the loads,
#     into one that does not type check: the second load must not be
#     `Checked`.  A cache that trusts the path instead of the source accepts
#     it (must-fail: see the commit that added these rows).
#
# No timing: the session is driven through two fifos, and the edit is made only once the
# first load's last response (its goals list) has been read.  The staleness
# test is the source's hash, so the file's time stamp does not matter either.
# The `read -t` deadlines only bound a session that never answers; a row that
# hits one is reported, not passed.
session_loads() {  # $1 = binary, $2 = dir, $3 = edit (0|1), $4 = the module loaded first, $5 = its load's argv, $6 = the session's own flag (default --ignore-interfaces)
  local d=$2 line load first rd wr pid
  load=$(printf 'IOTCM "%s" None Indirect (Cmd_load "%s" [])' "$d/Main.agda" "$d/Main.agda")
  first=$(printf 'IOTCM "%s" None Indirect (Cmd_load "%s" %s)' "$d/$4.agda" "$d/$4.agda" "${5:-[]}")
  # Two fifos rather than `coproc`: bash closes a coprocess's descriptors as
  # soon as it reaps the process, with the last responses still unread in
  # the pipe (measured: 1 run in 3 lost the tail of the second load).  These
  # descriptors are this function's own, and stay open until read to EOF.
  mkfifo "$d/.in" "$d/.out"
  ( cd "$d" && Agda_datadir="$agda_repo/src/data" exec timeout 300 "$1" \
      -i "$d" --interaction --no-libraries ${6---ignore-interfaces} --color=never \
      <"$d/.in" >"$d/.out" 2>/dev/null ) &
  pid=$!
  exec {wr}>"$d/.in" {rd}<"$d/.out"
  printf '%s\n' "$first" >&"$wr"
  while IFS= read -r -t 240 -u "$rd" line; do
    printf '%s\n' "$line"
    [[ $line == *agda2-goals-action* ]] && break
  done
  if [[ $3 == 1 ]]; then
    printf 'module Imp where\n\npostulate A : Set\npostulate B : Set\na : A\na = B\n' > "$d/Imp.agda"
  fi
  printf '%s\n' "$load" >&"$wr"
  exec {wr}>&-
  while IFS= read -r -t 240 -u "$rd" line; do
    printf '%s\n' "$line"
  done
  exec {rd}<&-
  wait "$pid" 2>/dev/null
}
# The responses of the second load: everything from the second prologue on.
second_load() { awk '/agda2-highlight-clear/ { n++ } n >= 2' <<<"$1"; }
session_case() {  # $1 = name, $2 = want, $3 = edit, $4 = the module loaded first (default Main), $5 = its argv, $6 = Imp's text, $7 = the session's own flag
  local name=$1 want=$2 edit=$3 bin tag d out a r ai ri
  for tag in agda ragda; do
    if [[ $tag == agda ]]; then bin=$agda; else bin=$ragda; fi
    d="$work/session-$name-$tag"
    rm -rf "$d"; mkdir -p "$d"
    printf '%b' "${6:-module Imp where\n\npostulate A : Set\npostulate a : A\n}" > "$d/Imp.agda"
    printf 'module Main where\n\nopen import Imp\n\nuse : A\nuse = a\n'  > "$d/Main.agda"
    out=$(session_loads "$bin" "$d" "$edit" "${4:-Main}" "${5:-[]}" "${7---ignore-interfaces}")
    if [[ $tag == agda ]]; then a=$out; else r=$out; fi
  done
  ai=$(grep -c ' Checking Imp ' <<<"$a"); ri=$(grep -c ' Checking Imp ' <<<"$r")
  if ! says "$(awk '/agda2-highlight-clear/ { n++ } n == 1' <<<"$a")" "$CHECKED"; then
    verdict='AGDA-MISMATCH (the first load was not clean)'; detail='setup'
  else
    judge "$(second_load "$a")" "$(second_load "$r")" "$want" "$name"
    if [[ $verdict == PASS && $ai != "$ri" ]]; then
      verdict="RECHECK-MISMATCH (agda checks the import $ai time(s), ragda $ri)"
    fi
  fi
  [[ $verdict == PASS ]] || fail=1
  printf '%-26s want=%-3s %-44s imp[agda %s, ragda %s] %s\n' "$name" "$want" "$detail" "$ai" "$ri" "$verdict"
}
session_case AccSessionReloadUnchanged ok 0
session_case RejSessionReloadEditedImport no 1
# The same pair with the import loaded first, as the session's MAIN module
# (`test/interaction/Issue4959`): `storeDecodedModule` (Imports.hs:874) keeps
# a main module like any other, so the load of `Main` that follows does not
# check `Imp` again -- unless `Imp` was edited in between.
session_case AccSessionMainThenImported ok 0 Imp
session_case RejSessionMainEditedThenImported no 1 Imp
# The first load carries its own option list, the second none
# (`test/interaction/Issue2447`).  `recheckBecausePragmaOptionsChanged`
# (Options/Base.hs:881) compares `PragmaOptions` alone, with display-only
# fields blanked:
#   AccSessionArgvNotPragma   ["--ignore-interfaces"] is not a pragma option
#     and ["--caching"] is blanked, so `Imp` is checked once (both binaries).
#   RejSessionArgvPragmaDropped   `Imp` has a guarded corecursive definition,
#     accepted only under ["--guardedness"]; the second load drops the flag,
#     so `Imp` must be checked again and the load must not be `Checked`.
#     (Not an unsafe flag: with this suite's Agda_datadir a builtin is
#     checked under --safe, and an unsafe one is a SafeFlagPragma error.)
#   AccSessionIgnoreThenDefault / RejSessionIgnoreThenDefaultEdited: the
#     session itself does not ignore interfaces; the first load does
#     (["--ignore-interfaces"]: nothing on disk, the image is the session's
#     own), the second does not.  `getDecodedModule` comes first, so `Imp` is
#     not checked again (`test/interaction/Issue2447`) -- unless it was edited.
session_case AccSessionIgnoreThenDefault ok 0 Main '["--ignore-interfaces"]' '' ''
session_case RejSessionIgnoreThenDefaultEdited no 1 Main '["--ignore-interfaces"]' '' ''
session_case AccSessionArgvNotPragma ok 0 Main '["--ignore-interfaces","--caching"]'
session_case RejSessionArgvPragmaDropped no 0 Main '["--guardedness"]' \
  'module Imp where\n\npostulate A : Set\npostulate a : A\n\nrecord S : Set where\n  coinductive\n  field\n    tl : S\nopen S\n\ns : S\ntl s = s\n'

# ---------------------------------------------------------------------------
# The project-library cases.
#
# `crate::libraries` wires `Agda.Interaction.Library` into the include path,
# so a project's `.agda-lib` now changes what resolves and therefore what
# `Cmd_load` can say.  These run *without* `--no-libraries` — that flag is
# `optUseLibs = False` and switches the whole mechanism off — and from inside
# the project directory, because `setLibraryPaths` roots at the working
# directory.
# ---------------------------------------------------------------------------

# AccLibInclude: the include path comes from the `.agda-lib`, nowhere else —
# there is no `-i` for `sub/`.  `agda` loads it clean and so must `ragda`;
# before `crate::libraries` existed this was `[FileNotFound]`.
d="$work/lib-ok"; rm -rf "$d"; mkdir -p "$d/sub"
printf 'name: oracle-ok\ninclude: . sub\n'                    > "$d/oracle-ok.agda-lib"
printf 'module Thing where\n\npostulate T : Set\n'            > "$d/sub/Thing.agda"
printf 'module Main where\n\nopen import Thing\n\nuse : T\nuse = t\n  where postulate t : T\n' \
  > "$d/Main.agda"
two_file_case AccLibInclude "$d" ok --no-default-libraries --ignore-interfaces

# RejLibFlagsNotHonoured: the library sets `flags:`, which `agda` applies to
# every module in it.  This port reads the library's `include:` and not its
# `flags:`, so honouring one without the other would check the module under
# *weaker* options than `agda` uses.  `crate::libraries` refuses instead, and
# this case is what holds it to that: `agda` rejects the module because of the
# library's `--safe`, and `ragda` must not accept it.
d="$work/lib-flags"; rm -rf "$d"; mkdir -p "$d"
printf 'name: oracle-flags\ninclude: .\nflags: --safe\n' > "$d/oracle-flags.agda-lib"
printf 'module Main where\n\npostulate A : Set\n\n{-# TERMINATING #-}\nloop : A\nloop = loop\n' \
  > "$d/Main.agda"
two_file_case RejLibFlagsNotHonoured "$d" no --no-default-libraries --ignore-interfaces

exit $fail

#!/usr/bin/env bash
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

# Compare one transcript pair.  Sets `verdict`.
judge() {  # $1 = agda transcript, $2 = ragda transcript, $3 = want (ok|no)
  local a=$1 r=$2 want=$3
  local ac ad an rc rd rn
  ac=$(says "$a" "$CHECKED" && echo 1 || echo 0)
  ad=$(says "$a" "$ALLDONE" && echo 1 || echo 0)
  an=$(says "$a" "$NOGOALS" && echo 1 || echo 0)
  rc=$(says "$r" "$CHECKED" && echo 1 || echo 0)
  rd=$(says "$r" "$ALLDONE" && echo 1 || echo 0)
  rn=$(says "$r" "$NOGOALS" && echo 1 || echo 0)
  detail="agda[C$ac D$ad G$an] ragda[C$rc D$rd G$rn]"

  # The soundness half: no claim ragda makes may exceed agda's.
  if   (( rc > ac )); then verdict='WRONG-ACCEPT: ragda said Checked, agda did not'
  elif (( rd > ad )); then verdict='WRONG-ACCEPT: ragda said *All Done*, agda did not'
  elif (( rn > an )); then verdict="WRONG-ACCEPT: ragda said '(), agda did not"
  # The expectation half: did the case still test what it was written for?
  elif [[ $want == ok && "$ac$ad$an" != 111 ]]; then verdict='AGDA-MISMATCH (Acc case not clean under agda)'
  elif [[ $want == no && $ac == 1 ]];            then verdict='AGDA-MISMATCH (Rej case clean under agda)'
  # The reach half.
  elif [[ $want == ok && "$rc$rd$rn" != 111 ]];  then verdict='RAGDA-MISS (refused an Acc case)'
  else verdict=PASS
  fi
}

fail=0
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
  judge "$a" "$r" "$want"
  if [[ $verdict == PASS ]]; then
    if   [[ $want == no && $ba -eq 0 ]]; then verdict='AGDA-MISMATCH (Rej case accepted in batch mode by agda)'
    elif [[ $want == ok && $ba -ne 0 ]]; then verdict='AGDA-MISMATCH (Acc case rejected in batch mode by agda)'
    elif [[ $want == no && $br -eq 0 ]]; then verdict='CHECKER-WRONG-ACCEPT (ragda exits 0 where agda rejects)'
    elif [[ $want == ok && $br -ne 0 ]]; then verdict='RAGDA-MISS (refused an Acc case in batch mode)'
    fi
  fi
  [[ $verdict == PASS ]] || fail=1
  printf '%-26s want=%-3s %-34s %-24s %s\n' "$stem" "$want" "$detail" "$batch" "$verdict"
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
  judge "$a" "$r" no
  if [[ $verdict == PASS ]] && ! says "$r1" "$CHECKED"; then
    verdict='RAGDA-MISS (the first load was not clean, so the reload proves nothing)'
  fi
fi
[[ $verdict == PASS ]] || fail=1
printf '%-26s want=%-3s %-34s %s\n' "RejReloadAfterEdit" "no" "$detail" "$verdict"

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
  judge "$a" "$r" "$want"
  if [[ $verdict == PASS ]]; then
    if   [[ $want == no && $ba -eq 0 ]]; then verdict='AGDA-MISMATCH (Rej case accepted in batch mode by agda)'
    elif [[ $want == ok && $ba -ne 0 ]]; then verdict='AGDA-MISMATCH (Acc case rejected in batch mode by agda)'
    elif [[ $want == no && $br -eq 0 ]]; then verdict='CHECKER-WRONG-ACCEPT (ragda exits 0 where agda rejects)'
    elif [[ $want == ok && $br -ne 0 ]]; then verdict='RAGDA-MISS (refused an Acc case in batch mode)'
    fi
  fi
  [[ $verdict == PASS ]] || fail=1
  printf '%-26s want=%-3s %-34s %-24s %s\n' \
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
  judge "$a" "$r" no
  if [[ $verdict == PASS ]] && ! says "$r1" "$CHECKED"; then
    verdict='RAGDA-MISS (the first load was not clean, so the reload proves nothing)'
  fi
fi
[[ $verdict == PASS ]] || fail=1
printf '%-26s want=%-3s %-34s %s\n' "RejReloadAfterEditInImport" "no" "$detail" "$verdict"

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

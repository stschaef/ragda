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
# The port can get the first right and the third catastrophically wrong: it
# does not register interaction points at all (`setInteractionPoint` is
# unported), so a goal list taken from the type checker would be empty because
# nothing looked, not because there is nothing there.  An editor would show a
# user "no holes" for a file full of them.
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
#
# # The reload case
#
# Run separately at the end, because it is about a *sequence*: load a clean
# file, edit it in place to introduce a type error, load it again.  The second
# load must not answer out of the interface the first one wrote.  This is the
# warm path `crates/agda-cli/src/iface.rs` added, and it is exactly where a
# stale certificate would be replayed.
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
# `scripts/with-oracle.sh`: this port does not certify a module with imports,
# so a two-file test would measure the wrong thing.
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
printf '%-20s want=%-3s %-34s %s\n' "RejReloadAfterEdit" "no" "$detail" "$verdict"

exit $fail

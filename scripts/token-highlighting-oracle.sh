#!/usr/bin/env bash
# An interaction load writes its imports' interfaces: to a temp cache, never
# next to the reference corpus's or a library's sources (see scripts/gate.sh).
export RAGDA_IFACE_DIR="${RAGDA_IFACE_DIR:-${TMPDIR:-/tmp}/ragda-iface-scripts}"
# `Cmd_tokenHighlighting`, checked word for word against real `agda` 2.9.0.
#
#   scripts/token-highlighting-oracle.sh [path-to-ragda]
#
# # Why this suite exists, and why it is not an exit-code suite
#
# `Cmd_tokenHighlighting` cannot reject a program; it answers with an Emacs
# response or with nothing.  So "exit 0 under both binaries" says nothing here
# and the property has to be the *transcript*: for every body below, `ragda`'s
# filtered output must equal `agda`'s, byte for byte, after `score.sh`'s own
# `filterOutput` chain.  That is the same comparison the interaction row of the
# scorecard makes, which is what makes a green row here mean something there.
#
# # The defect it was written for
#
# `printHighlightingInfo` (`Agda.TypeChecking.Monad.Trace`) is
#
#     unless (null info) $ appInteractionOutputCallback $
#       Resp_HighlightingInfo info remove method modToSrc
#
# and the `unless` was not ported.  It is not cosmetic: a file whose tokens
# carry *no aspect at all* — a file that is one bare identifier — has
# highlighting information, and it is empty.  `agda` prints nothing for it.
# The unguarded port printed `(agda2-highlight-add-annotations 'remove)`: a
# well-formed response with no annotations in it, in a transcript where
# upstream has no line at all.  `AccBareName` and `AccBareNames` are that row.
#
# The guard belongs *only* to `printHighlightingInfo`.  `handleErr` builds its
# `Resp_HighlightingInfo` with `putResponse`, not `printHighlightingInfo`, so
# an error with no highlighting still sends the response, and this suite does
# not touch that path.
#
# # Why the accepting rows are not optional
#
# The cheap wrong implementation of the fix above is "never send a token
# highlighting response".  It passes every empty row.  `AccKeywords`,
# `AccSymbol`, `AccPragma`, `AccComment` and `AccString` are the rows that
# catch it: each has a non-empty golden that `agda` produces and that a
# blanket-silent port cannot.  Verify that by stubbing the command out and
# confirming those five flip.
#
# # The misplaced end-comment, which this suite used to record as unfixable
#
# `test/interaction/Token-highlighting-with-parse-error` is a file containing
# only `#-}`.  `agda`'s `generateTokenInfo` raises on it and `interpret` turns
# the raise into "no highlighting", so `agda` prints nothing.  This suite used
# to carry that as `RejLexError`, a row asserted to *differ*, on the diagnosis
# that the port "lexes `#-}` outside a pragma as an ordinary symbol".
#
# **That diagnosis was wrong, and the note is kept here because it was wrong
# in an instructive way.**  The port's lexer is faithful: `#-}` matches
# `Lexer.x`'s `@ident "-}"` rule and comes out as `SymEndComment`, exactly as
# upstream.  What diverged was the *parser*.  Upstream's `tokensParser` is a
# grammar rule over the `Token` nonterminal (`Parser.y:263`), an explicit
# terminal alphabet, and `SymEndComment` is the one lexer output missing from
# it — so `tokensParser` fails.  This port's `tokens_parser` was a drain loop
# with no alphabet at all, so it succeeded and this command dutifully
# highlighted a file upstream refuses to lex.  Fixed in
# `agda_syntax::parser::grammar::Parser::tokens_parser`; the rows below are
# what hold it.
#
# The four `AccEndComment*` rows are the whole of the `-}` rule:
#
#   AccEndCommentBare     `-}`, the `"-}"` half of the lexer rule.
#   AccEndCommentIdent    `#-}`, the `@ident "-}"` half — the corpus case.
#   AccEndCommentInBody   a stray `-}` inside an otherwise well formed module,
#                         so the row cannot pass by the file being too short.
#   AccMatchedComment     `{- c -}`.  This is the must-not-over-reject row: it
#                         *contains* `-}`, but the `-}` closes a comment and
#                         the lexer never emits `SymEndComment` for it, so the
#                         highlighting must still appear.  A fix that rejects
#                         on the two characters rather than on the token fails
#                         here — verified by making that wrong version.
set -uo pipefail

here="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
RAGDA="${1:-${RAGDA:-$here/target/release/ragda}}"
RAGDA="$(cd "$(dirname "$RAGDA")" && pwd)/$(basename "$RAGDA")"
AGDA="${AGDA_BIN:-agda}"
AGDA_REPO="${AGDA_REFERENCE_REPO:-$HOME/agda}"

command -v "$AGDA" >/dev/null 2>&1 || {
  echo "token-highlighting-oracle: no reference \`agda\` on PATH; skipping" >&2
  exit 0
}

D=$(mktemp -d)
trap 'rm -rf "$D"' EXIT

# `score.sh`'s `filterOutput`, minus the corpus-path rewrites, which cannot
# fire on a scratch directory.
filt() {
  sed -E -e 's/\\n/ /g' \
         -e 's/Agda2> //g' \
         -e "s#$D/##g" \
         -e 's/ +/ /g' \
  | tr -s '[:space:]' '\n' | grep -v '^$'
}

run_one() {  # $1 = binary, $2 = module file
  local bin=$1 f=$2
  printf 'IOTCM "%s" NonInteractive Direct (Cmd_tokenHighlighting "%s" Keep)\n' "$f" "$f" \
    > "$D/in"
  ( cd "$D" && Agda_datadir="$AGDA_REPO/src/data" timeout 60 "$bin" -v0 -i . \
      --interaction --ignore-interfaces --no-default-libraries --color=never \
      < "$D/in" ) 2>/dev/null | filt
}

mismatch=0
check() {  # $1 = row name, $2 = body
  local name=$1 body=$2 f="$D/$1.agda"
  printf '%s' "$body" > "$f"
  run_one "$AGDA"  "$f" > "$D/agda.out"
  run_one "$RAGDA" "$f" > "$D/ragda.out"
  if cmp -s "$D/agda.out" "$D/ragda.out"; then
    case "$name" in
      Rej*) echo "UNEXPECTED-MATCH $name: this row is documented as a known"
            echo "  divergence and now agrees; promote it to Acc and delete the"
            echo "  note in this script's header."
            mismatch=$((mismatch+1)) ;;
      *)    printf '  ok   %s\n' "$name" ;;
    esac
  else
    case "$name" in
      Rej*) printf '  xfail %s (known lexer divergence, see header)\n' "$name" ;;
      *)    echo "AGDA-MISMATCH $name"
            echo "    agda : $(tr '\n' ' ' < "$D/agda.out")"
            echo "    ragda: $(tr '\n' ' ' < "$D/ragda.out")"
            mismatch=$((mismatch+1)) ;;
    esac
  fi
}

echo "--- Cmd_tokenHighlighting vs agda 2.9.0"

# --- empty-information rows: `unless (null info)` ---------------------------
# One bare name.  `token_highlighting` gives `TokId` no aspect, so the info is
# well formed and empty and upstream prints nothing at all.
check AccBareName  'x'
# Several, so that the row cannot pass by the file being too short to lex.
check AccBareNames 'x y zzz'
# A name that starts with a symbol character but is still just a name.
check AccOperatorName '#-'

# --- non-empty rows: the blanket-silent implementation must fail these ------
check AccKeywords 'module M where'
check AccSymbol   '}'
check AccPragma   '{-# OPTIONS --safe #-}
module M where'
check AccComment  '-- a comment
module M where'
check AccString   'module M where
s = "hello"'
check AccHole     'module M where
f = ?'
check AccMixed    'module M where

data D : Set where
  c : D
'

# --- the misplaced end-comment, `Lexer.x:124-125` ---------------------------
# Both halves of the rule, and one of each in a file long enough that a row
# cannot pass by accident.  `agda` prints nothing for the first three because
# `tokensParser` has no production for `SymEndComment`.
check AccEndCommentBare  '-}'
check AccEndCommentIdent '#-}'
check AccEndCommentInBody 'module M where
x : Set
x = Set -} Set
'
# The guard against rejecting on the *characters* rather than on the token:
# this file contains `-}` and must still be highlighted, by both binaries.
check AccMatchedComment 'module M where
{- a comment -}
x : Set
'

echo
if [ "$mismatch" -ne 0 ]; then
  echo "token-highlighting-oracle: $mismatch row(s) disagree with agda 2.9.0"
  exit 1
fi
echo "token-highlighting-oracle: all rows agree with agda 2.9.0"
